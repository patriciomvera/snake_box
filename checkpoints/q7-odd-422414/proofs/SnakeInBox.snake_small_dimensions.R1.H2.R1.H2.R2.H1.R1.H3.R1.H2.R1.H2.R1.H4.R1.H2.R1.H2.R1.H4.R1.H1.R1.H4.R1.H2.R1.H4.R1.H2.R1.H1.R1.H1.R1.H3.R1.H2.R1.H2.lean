import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2546947 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 96768768688294) (lf 1695823) (lf 1666395641519685682)) (node (node (lf 7674638256168252833928) (lf 128657491050586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170901) (lf 6241820755) (lf 3482023)) (node (lf 1302559) (lf 35738221977629) (lf 53332555816989) (lf 3260741)) (node (lf 89464347826477860678582280) (lf 127008023109831) (lf 128108608643239) (lf 3359091))) (node (node (node (lf 13355786375) (lf 100067235512366) (lf 13355786375) (lf 13355786375)) (lf 4362477585) (lf 5436465229) (lf 8121131061)) (node (lf 47832446984211) (lf 101717107957927) (lf 48934106587159) (lf 3195173)) (node (lf 53328528777233) (lf 864795044384964764) (lf 123709890863261) (lf 3162451)) (node (lf 32438747488267) (lf 13490512009) (lf 8121032745) (lf 3441021))) (node (node (node (lf 1400971) (lf 128655075131446) (lf 1400971) (lf 1400971)) (lf 32439150206995) (lf 123709085573265) (lf 1693419987324829752)) (node (lf 963870386419851398) (lf 66524816023605) (lf 118211594469526) (lf 3522863)) (node (lf 1417385) (lf 35737953509409) (lf 1843297) (lf 3318163)) (node (lf 837765199746654346) (lf 12175328519691929477130) (lf 130307900137643) (lf 105562780467216))) (node (node (node (lf 43432789794823) (lf 128655746220096) (lf 43432789794823) (lf 43432789794823)) (lf 133603213598867) (lf 12470512453668838203410) (lf 778303)) (node (lf 14698373259) (lf 11584834534455804051498) (lf 1794139) (lf 3473723)) (node (lf 127005338443943) (lf 1745101) (lf 1013430876934635680) (lf 3539303)) (node (lf 12685025453) (lf 6241755211) (lf 15906472108) (lf 1753174)))) (node (node (node (node (lf 1204363) (lf 95668115193886) (lf 1204363) (lf 1204363)) (lf 11745444006) (lf 12322848423588720623686) (lf 133605898215603)) (node (node (lf 5570224147) (lf 128657893703776) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 5973385237) (lf 3211529)) (node (lf 86441664369572614550765582) (lf 4362575901) (lf 6510321749) (lf 3211591)) (node (lf 15637749927) (lf 963883583378350214) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 891803995751907463) (lf 117659421818926) (lf 891803995751907463) (lf 891803995751907463)) (lf 97318524493969) (lf 53331750412305) (lf 136905641320629)) (node (lf 47832446984199) (lf 828762948696850582) (lf 103366625961301253300994070) (lf 3326245)) (node (lf 106113677910173) (lf 4362592287) (lf 995415378645057692) (lf 3408215)) (node (lf 10994520702001000833034) (lf 15638143177) (lf 136355080093896) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 63225610002451) (lf 1008921229187940496) (lf 16712016089)) (node (lf 14698143901) (lf 106115288719541) (lf 53332287348809) (lf 3359031)) (node (lf 1368103) (lf 11806208975238511067168) (lf 53332287299617) (lf 3473761)) (node (lf 1417261) (lf 129207314784459) (lf 1062978719843958954) (lf 123154966773776))) (node (node (node (lf 44532435656719) (lf 119860592590926) (lf 44532435656719) (lf 44532435656719)) (lf 1089973376620322962) (lf 133605361361107) (lf 1843393)) (node (lf 981886983952547978) (lf 12685107371) (lf 12765570287955625001034) (lf 3277117)) (node (lf 127005875364007) (lf 56630687899719) (lf 194621209362531) (lf 3391851)) (node (lf 15906218125) (lf 7315529805) (lf 7047094321) (lf 1917034)))) (node (node (node (node (lf 1543626759) (lf 113260301500446) (lf 1543626759) (lf 1543626759)) (lf 3288719401) (lf 114912858300615) (lf 1099011914909499570)) (node (node (lf 1466515) (lf 133056342933606) (lf 1466515) (lf 1466515)) (lf 34638441930803) (lf 14832804051) (lf 3490077)) (node (lf 1318945) (lf 106115557187765) (lf 6510321693) (lf 3244363)) (node (lf 12416524425) (lf 5436416071) (lf 127008761233574) (lf 3424633))) (node (node (node (lf 1138699) (lf 136351119769646) (lf 1138699) (lf 1138699)) (lf 864788446912544936) (lf 6510223433) (lf 136355885252788)) (node (lf 100615985488007) (lf 101167352037526) (lf 119311441748167) (lf 3326247)) (node (lf 123708011454623) (lf 4228309039) (lf 6510338127) (lf 3539287)) (node (lf 96218878664843) (lf 1663051) (lf 1925227) (lf 3506559))) (node (node (node (lf 17043571204107) (lf 128655343566906) (lf 17043571204107) (lf 17043571204107)) (lf 102816619602099) (lf 63228026200147) (lf 1121530463204868280)) (node (lf 14698127499) (lf 136901614297257) (lf 66526963769417) (lf 3506487)) (node (lf 30239724199943) (lf 106115288670369) (lf 12986944728738332016672) (lf 3162467)) (node (lf 4094042157) (lf 129206509461643) (lf 893035) (lf 136349106503696))) (node (node (node (lf 97317584773257) (lf 133054732320846) (lf 97317584773257) (lf 97317584773257)) (lf 7852171315) (lf 133605092909203) (lf 3195139)) (node (lf 10478164998020239958028) (lf 35738222026805) (lf 14832853203) (lf 3440961)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 16242229475) (lf 3285391)) (node (lf 26941189316623) (lf 14832738507) (lf 202317119488048) (lf 95667980976156)))) (node (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 4362477613) (lf 13960339654) (lf 66528306159701)) (node (node (lf 99516339626131) (lf 136355683172466) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835947558) (lf 16443449557) (lf 3473695)) (node (lf 35736342749201) (lf 103916399599773) (lf 123709890977949) (lf 3457359)) (node (lf 1400875) (lf 7047159881) (lf 7047274537) (lf 3219847))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 864788446778294416) (lf 123709085573325) (lf 66527500640313)) (node (lf 819742003734659206) (lf 66524279136309) (lf 118761685926086) (lf 3309867)) (node (lf 1008911880453079196) (lf 35738356260913) (lf 6376087583) (lf 3473755)) (node (lf 102816082649227) (lf 50033081278475) (lf 1630362445917470794) (lf 86871082516496))) (node (node (node (lf 25840603750411) (lf 117660629778496) (lf 25840603750411) (lf 25840603750411)) (lf 133602810945683) (lf 63227757748243) (lf 208914994790492)) (node (lf 12550660235) (lf 1116998273120780456) (lf 123709622509769) (lf 3309881)) (node (lf 10847144907794660253702) (lf 869298094524989600) (lf 15101272273) (lf 3408231)) (node (lf 11879686315) (lf 1053962173263995018) (lf 893005) (lf 1490998))) (node (node (node (lf 936836693155217544) (lf 128657222615126) (lf 936836693155217544) (lf 936836693155217544)) (lf 7852236853) (lf 1089990970819895442) (lf 3293443)) (node (lf 12684861581) (lf 33539064504349) (lf 1810525) (lf 3547567)) (node (lf 7046766631) (lf 127007486189767) (lf 1612345848116297766) (lf 3457393)) (node (lf 11142112670088899641358) (lf 15906611405) (lf 64329148424243) (lf 113260167282716))))) (node (node (node (node (node (lf 141838208024582) (lf 128653330300956) (lf 141838208024582) (lf 141838208024582)) (lf 96768768688294) (lf 44535523139599) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 7852433491) (lf 3514795)) (node (lf 18144022421519) (lf 4362575925) (lf 6241869909) (lf 3293509)) (node (lf 11879653543) (lf 118211393151111) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 106114751783085) (lf 53331750412361) (lf 66528305913909)) (node (lf 30238650327047) (lf 101717107957911) (lf 48934106488855) (lf 3227941)) (node (lf 53330676293661) (lf 4362592315) (lf 1008927827197329612) (lf 3277139)) (node (lf 58827831894059) (lf 14564335817) (lf 13282196222757367775272) (lf 3473789))) (node (node (node (lf 1663115) (lf 136351656640566) (lf 1663115) (lf 1663115)) (lf 63225878454323) (lf 123709085556881) (lf 16712114393)) (node (lf 10671595667) (lf 66524816023593) (lf 1777753) (lf 3162419)) (node (lf 1482921) (lf 11806208975238779568176) (lf 53332555800657) (lf 3375457)) (node (lf 1053937981860438154) (lf 120410416455883) (lf 129207851638955) (lf 113259361976336))) (node (node (node (lf 43433863667727) (lf 133053792796736) (lf 43433863667727) (lf 43433863667727)) (lf 837769598330101906) (lf 120410953392339) (lf 25636356158)) (node (lf 837756402579685514) (lf 1414164371881812018) (lf 52233044189267) (lf 3506491)) (node (lf 100616656707719) (lf 14228750536) (lf 1859683) (lf 3211625)) (node (lf 11879686285) (lf 7315497035) (lf 7315726417) (lf 1785946)))) (node (node (node (node (lf 9799024774) (lf 100066161770526) (lf 9799024774) (lf 9799024774)) (lf 1450033) (lf 12322848423588720623630) (lf 134156727894226)) (node (node (lf 1237139) (lf 133055940280416) (lf 1237139) (lf 1237139)) (lf 16443154581) (lf 7852499029) (lf 3244303)) (node (lf 10551960982613777367054) (lf 4094074909) (lf 53332555767837) (lf 3342663)) (node (lf 12416589993) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 1188989885118226438) (lf 119858445107246) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 106114751783057) (lf 5436465169) (lf 136355885498580)) (node (lf 100615985488019) (lf 101167352135846) (lf 12617996333166656897046) (lf 3162407)) (node (lf 123705863954589) (lf 4228341815) (lf 1008927826794610844) (lf 3424599)) (node (lf 10994736874783114616842) (lf 14564270217) (lf 136355080093864) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 11289668611578937106450) (lf 1728595) (lf 16712016057)) (node (lf 12550643859) (lf 136901614297269) (lf 66526963769431) (lf 3408183)) (node (lf 30239724216359) (lf 11806208974138999439392) (lf 12986944728738600517712) (lf 3490145)) (node (lf 3288703019) (lf 120410282221707) (lf 129758144315562) (lf 126453501706256))) (node (node (node (lf 44533509529617) (lf 123159127523406) (lf 44533509529617) (lf 44533509529617)) (lf 1482805) (lf 133604958691475) (lf 16644833472)) (node (lf 1286173) (lf 12550824107) (lf 1558297154291458130) (lf 3350935)) (node (lf 127005338427527) (lf 56630687948871) (lf 194621209395299) (lf 3457387)) (node (lf 1433647) (lf 5436448781) (lf 202317388120144) (lf 1982578)))) (node (node (node (node (lf 2617368583) (lf 117658348077086) (lf 2617368583) (lf 2617368583)) (lf 35737416622097) (lf 114363102478534) (lf 133605831098546)) (node (node (lf 1728659) (lf 136354877866086) (lf 1728659) (lf 1728659)) (lf 31339772796967) (lf 16443416787) (lf 3359007)) (node (lf 18144022470673) (lf 106115557187757) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 15637881001) (lf 5973286983) (lf 1908841) (lf 3449251))) (node (node (node (lf 1006739467) (lf 102266795671606) (lf 1006739467) (lf 1006739467)) (lf 797232803100295312) (lf 5436416017) (lf 2039929)) (node (lf 118208171532423) (lf 100617260679318) (lf 119311441748119) (lf 3424553)) (node (lf 106113677893777) (lf 4228309023) (lf 6510338079) (lf 3211609)) (node (lf 129204361732267) (lf 50033081294923) (lf 59930565173323) (lf 3539327))) (node (node (node (lf 25840603766799) (lf 133053390143546) (lf 25840603766799) (lf 25840603766799)) (lf 100617462112403) (lf 63227623530515) (lf 7852630109)) (node (lf 14698373277) (lf 864792845495992488) (lf 12691900403601495457864) (lf 3522871)) (node (lf 56628540203047) (lf 12953526449) (lf 15101305049) (lf 3309923)) (node (lf 3288702989) (lf 129207314768011) (lf 7315742797) (lf 1277980))) (node (node (node (lf 114910844559497) (lf 136353267253326) (lf 114910844559497) (lf 114910844559497)) (lf 4094107701) (lf 133605361344659) (lf 3227907)) (node (lf 12684894365) (lf 35738222026797) (lf 14832853195) (lf 3473729)) (node (lf 1035927981128999046) (lf 12027664488512367419398) (lf 16242262243) (lf 3375473)) (node (lf 25841409253391) (lf 15906480331) (lf 1990771) (lf 100066027552796)))) (node (node (node (node (lf 4765048839) (lf 128653464518686) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 13893189830) (lf 66528306159669)) (node (lf 1237015) (lf 11437260579666835947542) (lf 16443482325) (lf 3490079)) (node (lf 53328528793617) (lf 106115557138589) (lf 121510733455517) (lf 3490127)) (node (lf 32438747504683) (lf 14027399367) (lf 66527500755017) (lf 3375485))) (node (node (node (lf 1155211) (lf 119858981978166) (lf 1155211) (lf 1155211)) (lf 1466419) (lf 114912858316945) (lf 1693419988130267224)) (node (lf 963857191810515078) (lf 35737953558569) (lf 972895731106496662) (lf 3326251)) (node (lf 1008911880453062800) (lf 35738222010417) (lf 6376054863) (lf 3490139)) (node (lf 129205167055019) (lf 58829979607051) (lf 1630362445917470762) (lf 95667175669776))) (node (node (node (lf 43432789794827) (lf 119859653066816) (lf 43432789794827) (lf 43432789794827)) (lf 102816619585683) (lf 63228026183699) (lf 208914994790460)) (node (lf 14698143883) (lf 1116998273120764072) (lf 136904298930391) (lf 3326265)) (node (lf 10847144912192706764806) (lf 178126521466952) (lf 123709622460577) (lf 3424615)) (node (lf 12684992683) (lf 1053962173398212746) (lf 892973) (lf 1523770))) (node (node (node (lf 936845489248239752) (lf 136353804124246) (lf 936845489248239752) (lf 936845489248239752)) (lf 93091568025198314593337364) (lf 1089990970954113170) (lf 3326211)) (node (lf 14832345229) (lf 4094124085) (lf 53332555817045) (lf 3178821)) (node (lf 3825606697) (lf 113812943986823) (lf 1612345848116068390) (lf 3482023)) (node (lf 11142112669538808283150) (lf 14832738445) (lf 63228563054643) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 11812593834) (lf 44535523106831) (lf 134706483716307)) (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 12685090997) (lf 6241853525) (lf 3547567)) (node (lf 10551960982613844549654) (lf 35738221912093) (lf 6241869901) (lf 3342661)) (node (lf 12416524455) (lf 127007486173319) (lf 127008828350631) (lf 3424627))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (lf 97318524526737) (lf 5436465225) (lf 13724918087124272185396)) (node (lf 47830836371463) (lf 101717107859607) (lf 47834326425623) (lf 3260709)) (node (lf 53330676293649) (lf 4362592311) (lf 1008927827197329564) (lf 3342675)) (node (lf 58827026554891) (lf 15638077641) (lf 136904835915977) (lf 3539325))) (node (node (node (lf 13624500363) (lf 105565599039546) (lf 13624500363) (lf 13624500363)) (lf 32439284424723) (lf 123709085524113) (lf 16712114361)) (node (lf 10671595659) (lf 11511056563710617616424) (lf 53332287348821) (lf 3277107)) (node (lf 1482925) (lf 11806208975238779568160) (lf 53332555800609) (lf 3408225)) (node (lf 1053944578930204810) (lf 129206509478091) (lf 129758144512202) (lf 117657408552976))) (node (node (node (lf 81605370723237347941498886) (lf 136352327729216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1089971177462849682) (lf 133605092925651) (lf 2040033)) (node (lf 981871590655541386) (lf 1414164371881812010) (lf 51133398278219) (lf 3522875)) (node (lf 127005875314855) (lf 1630279) (lf 63229100089443) (lf 3342697)) (node (lf 15906250925) (lf 5167996941) (lf 7315726385) (lf 1835104)))) (node (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (lf 3288719405) (lf 12322848423588720590862) (lf 134156727894194)) (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 7852433429) (lf 3490065)) (node (lf 10805829783) (lf 4094009373) (lf 6510321741) (lf 3162443)) (node (lf 11879653513) (lf 1035945575462789254) (lf 1044962122311188646) (lf 3375481))) (node (node (node (lf 92368641532038) (lf 123156980039726) (lf 92368641532038) (lf 92368641532038)) (lf 106114751766673) (lf 6510223437) (lf 136355885498548)) (node (lf 118208171532435) (lf 101167352135830) (lf 12617996333166656798742) (lf 3211559)) (node (lf 106113677910161) (lf 4228341807) (lf 6510338139) (lf 3473751)) (node (lf 10994736881380184383498) (lf 15638012041) (lf 128108541313192) (lf 3441023))) (node (node (node (lf 774704907479523466) (lf 123157785346106) (lf 774704907479523466) (lf 774704907479523466)) (lf 11289920813158069854226) (lf 50033618231379) (lf 16711884985)) (node (lf 14698127507) (lf 106115288719529) (lf 66526426882121) (lf 3424567)) (node (lf 56628003282983) (lf 12953559217) (lf 12986944728738600517664) (lf 3514795)) (node (lf 4094009387) (lf 129207314800843) (lf 129207784521898) (lf 128652524994576))) (node (node (node (lf 82209907429036952849055752) (lf 126457662455886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3825639475) (lf 133605361377491) (lf 3162371)) (node (lf 51131384602653) (lf 103366643826858) (lf 1558297154291458122) (lf 3375425)) (node (lf 127005875298439) (lf 47834057990151) (lf 133606435250403) (lf 3506539)) (node (lf 26941189349415) (lf 7315628109) (lf 202317388120112) (lf 2031736)))) (node (node (node (node (lf 4764852231) (lf 119857371365406) (lf 4764852231) (lf 4764852231)) (lf 4362477615) (lf 114363102478534) (lf 2007157)) (node (node (lf 14161436819) (lf 133056611369066) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 14295916693) (lf 3408159)) (node (lf 35736342749213) (lf 106115557187741) (lf 123709890978005) (lf 3359055)) (node (lf 15637749897) (lf 5973352521) (lf 8121032807) (lf 3539321))) (node (node (node (lf 2885804043) (lf 105565330604086) (lf 2885804043) (lf 2885804043)) (lf 864788446912544912) (lf 6510223377) (lf 66528306077785)) (node (lf 118209782210711) (lf 1515577) (lf 119311441649815) (lf 3162411)) (node (lf 123705863938193) (lf 4228243487) (lf 6376087639) (lf 3359067)) (node (lf 102815948431499) (lf 58829979623499) (lf 59930564976683) (lf 1179664))) (node (node (node (lf 43432789811215) (lf 136351925076026) (lf 43432789811215) (lf 43432789811215)) (lf 133602945179827) (lf 63228026216531) (lf 7852630077)) (node (lf 12550660243) (lf 1116998273120780468) (lf 123709622509781) (lf 3211577)) (node (lf 56628003266567) (lf 12953526433) (lf 15101305041) (lf 3342691)) (node (lf 7315267629) (lf 981897982156300426) (lf 7315742765) (lf 1294366))) (node (node (node (lf 114910844690577) (lf 119861129461846) (lf 114910844690577) (lf 114910844690577)) (lf 3825639445) (lf 981902380739747986) (lf 3260675)) (node (lf 14832378013) (lf 35738222026781) (lf 14698569931) (lf 3506497)) (node (lf 1384489) (lf 12027736546106405347334) (lf 1892455) (lf 3408241)) (node (lf 11142112670088899674150) (lf 14832771277) (lf 64329148555347) (lf 102265050841116)))) (node (node (node (node (lf 10134560903) (lf 133051511095326) (lf 10134560903) (lf 10134560903)) (lf 4362477609) (lf 1712209) (lf 7852679253)) (node (lf 30238650327059) (lf 11437260579666835849238) (lf 1761367) (lf 3522847)) (node (lf 53330676293663) (lf 106115557073053) (lf 121510733389981) (lf 3539279)) (node (lf 58827026571307) (lf 14564270279) (lf 66527500754985) (lf 3391869))) (node (node (node (lf 11476770955) (lf 123157516910646) (lf 11476770955) (lf 11476770955)) (lf 32439284441139) (lf 123709085573321) (lf 1693419988130267192)) (node (lf 963870386419851410) (lf 66524816023607) (lf 118761685926038) (lf 3359023)) (node (lf 434221) (lf 35738222010401) (lf 6376054815) (lf 3539291)) (node (lf 129204361715851) (lf 12175256455500821782538) (lf 1630362445917274154) (lf 100065222246416))) (node (node (node (lf 43433863536651) (lf 123158187999296) (lf 43433863536651) (lf 43433863536651)) (lf 133603213631667) (lf 12470404365078758055954) (lf 208914994659388)) (node (lf 14698373279) (lf 1531963) (lf 136903762043081) (lf 3359035)) (node (lf 100617059377319) (lf 1679561) (lf 15101272225) (lf 3457383)) (node (lf 11611234445) (lf 1679437) (lf 130307900154029) (lf 1572928))) (node (node (node (lf 936845490254913676) (lf 123159932829786) (lf 936845490254913676) (lf 936845490254913676)) (lf 12416622771) (lf 1744981) (lf 3350935)) (node (lf 14832607389) (lf 4094124077) (lf 53332555817037) (lf 3195205)) (node (lf 3825541129) (lf 127008023060679) (lf 1612345298024710182) (lf 3506545)) (node (lf 97318524510375) (lf 15906480269) (lf 1666395641519816786) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 11812593830) (lf 43435743043599) (lf 134706483716275)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 7852466261) (lf 3383707)) (node (lf 10551960982613844549646) (lf 4362575917) (lf 6241869853) (lf 3162439)) (node (lf 11342766217) (lf 127008023044231) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 13356032135) (lf 113261375242286) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 6510223439) (lf 136905641320661)) (node (lf 47832447049751) (lf 100617327796375) (lf 12617996333166656897094) (lf 3309861)) (node (lf 88521357631633) (lf 4362592303) (lf 1008927827197264028) (lf 3359063)) (node (lf 58827831861259) (lf 14027399305) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 86321394720907) (lf 113262180548666) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 1008921229322191048) (lf 136905641107641)) (node (lf 12550660253) (lf 11511308765289750364200) (lf 66526426882133) (lf 3391797)) (node (lf 12081004712) (lf 11806208975238779502624) (lf 53332555735073) (lf 3440993)) (node (lf 1053944579064422538) (lf 113813212455051) (lf 129758144512170) (lf 119856431841296))) (node (node (node (lf 1187857) (lf 117661569302606) (lf 1187857) (lf 1187857)) (lf 1089973376486105234) (lf 118211795902611) (lf 2040001)) (node (lf 981886983818330250) (lf 1414164371814629418) (lf 12765570287955625001034) (lf 3244349)) (node (lf 100617059360903) (lf 47834058006599) (lf 194620672491619) (lf 3359083)) (node (lf 15906349229) (lf 6241787981) (lf 7315529777) (lf 1884262)))) (node (node (node (node (lf 1006706695) (lf 105563719991326) (lf 1006706695) (lf 1006706695)) (lf 35737416622121) (lf 12322848423038629232654) (lf 134156727763122)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 14564368595) (lf 3375389)) (node (lf 10738720918) (lf 95507501207548606221221916) (lf 53332555702301) (lf 3195211)) (node (lf 15637815465) (lf 1646665) (lf 127558852591782) (lf 3408249))) (node (node (node (lf 109962438189190) (lf 133052584837166) (lf 109962438189190) (lf 109962438189190)) (lf 106114751733905) (lf 5436448785) (lf 134706416484532)) (node (lf 118209782145171) (lf 828762948696850582) (lf 12617996332616565440534) (lf 3309863)) (node (lf 123705863954577) (lf 4228341791) (lf 6510338135) (lf 3490135)) (node (lf 102816082665643) (lf 8560262142083443769480) (lf 136355079848104) (lf 3473791))) (node (node (node (lf 918828892453707914) (lf 126456320278586) (lf 918828892453707914) (lf 918828892453707914)) (lf 11289920815357093109778) (lf 63227757764691) (lf 136904835801273)) (node (lf 12550643851) (lf 136902151184567) (lf 66526963769429) (lf 3473719)) (node (lf 56628540153895) (lf 12953559201) (lf 12986944728738600452128) (lf 3539297)) (node (lf 7315234859) (lf 120410416439435) (lf 1941613) (lf 133050571571216))) (node (node (node (lf 114910844559501) (lf 128656685744206) (lf 114910844559501) (lf 114910844559501)) (lf 4094074931) (lf 120410953375891) (lf 3187075)) (node (lf 10478164998020239958036) (lf 1548349) (lf 1558297154224275530) (lf 3408193)) (node (lf 819750800968704134) (lf 56630151012359) (lf 15705358563) (lf 3539307)) (node (lf 26941189349391) (lf 14027432139) (lf 202317387923504) (lf 86871887822876)))) (node (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 13960339658) (lf 8121131123)) (node (node (lf 46732801122323) (lf 136355146301546) (lf 46732801122323) (lf 46732801122323)) (lf 30239992635415) (lf 14832836821) (lf 3440927)) (node (lf 53328528793629) (lf 103916399665309) (lf 123709890977997) (lf 3440975)) (node (lf 8560118009301034123400) (lf 7047094345) (lf 7047274569) (lf 3187075))) (node (node (node (lf 5033287691) (lf 113261912113206) (lf 5033287691) (lf 5033287691)) (lf 864788446912512144) (lf 101553310987325458780586000) (lf 66528306077753)) (node (lf 118209782145159) (lf 35737953558581) (lf 118211661586583) (lf 3244331)) (node (lf 1008894837821505680) (lf 1581121) (lf 6376087631) (lf 3391835)) (node (lf 129205167038635) (lf 58829979639883) (lf 58830516477995) (lf 85771570872336))) (node (node (node (lf 43433863553039) (lf 113262583201856) (lf 43433863553039) (lf 43433863553039)) (lf 133603213615283) (lf 50033618214931) (lf 7315628093)) (node (lf 14698143891) (lf 1116994424628740264) (lf 136903762043093) (lf 3277113)) (node (lf 10846928735012546469894) (lf 12953460897) (lf 15101304993) (lf 3359079)) (node (lf 7315365933) (lf 1053955576194228362) (lf 7315742765) (lf 1425454))) (node (node (node (lf 792721505079361672) (lf 123159664394326) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852204085) (lf 1089988771796639890) (lf 3285391)) (node (lf 14832345237) (lf 4362575931) (lf 120960977617098) (lf 3522881)) (node (lf 3825541159) (lf 118211393167559) (lf 1612345848116297798) (lf 3441009)) (node (lf 11142112670088899674126) (lf 15906513101) (lf 64329148555315) (lf 105563585773596)))) (node (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (lf 3288670225) (lf 53331750412365) (lf 8121131093)) (node (lf 47830836371475) (lf 11437260579116744491030) (lf 48934106587207) (lf 3178789)) (node (lf 35736342732817) (lf 851282596235411612) (lf 123709890928797) (lf 3244369)) (node (lf 58827831877675) (lf 15638012103) (lf 8121032777) (lf 3416479))) (node (node (node (lf 13624254603) (lf 126456051843126) (lf 13624254603) (lf 13624254603)) (lf 63225610018867) (lf 114912858284177) (lf 1693419988130136120)) (node (lf 963870385950048390) (lf 66524279136297) (lf 118761685827734) (lf 3457327)) (node (lf 160532187676712) (lf 35738221944865) (lf 6375989279) (lf 3244381)) (node (lf 129205167022219) (lf 12175328513094859710474) (lf 1630361895557480490) (lf 102264245534736))) (node (node (node (lf 25840603750407) (lf 126456722931776) (lf 25840603750407) (lf 25840603750407)) (lf 133602945163411) (lf 12470512451469814947858) (lf 208914457788476)) (node (lf 14698373267) (lf 33539064487979) (lf 1117015867454554312) (lf 3391803)) (node (lf 96218610196615) (lf 1745097) (lf 15101206689) (lf 3506535)) (node (lf 15906218155) (lf 5436448843) (lf 15906717868) (lf 1687630))) (node (node (node (lf 936845490254913672) (lf 126458467762266) (lf 936845490254913672) (lf 936845490254913672)) (lf 12685058227) (lf 5973385299) (lf 3449251)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 6510321755) (lf 3227973)) (node (lf 7046897705) (lf 118210990497927) (lf 128108608643271) (lf 3539313)) (node (lf 96768768688294) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20b63e482171059 0x226e10b82211049 0x226c3dd82150f81 0x109c29884088f77) (w 0x22761d183629137 0x227e20d839b082d 0x1bb4450c7a90ead 0x1a4e3d486929147)) (q (w 0x165444648a58dda 0x16543f348a7910e 0x22ae3d486ec9153 0x1bda456c43b082d) (w 0x1a0c37a46f78d0a 0x1e42457c69b0692 0x22ce37888b18f26 0x22d63c887930eed))) (q (q (w 0x137a45bc2210691 0x15b42c348b98746 0x22f6238800a9177 0x1af245fc3a50831) (w 0x230e3c688c18f52 0x231619383251041 0x1e463c887930e8d 0x1d0a463c5950c75)) (q (w 0x232e08488c98d26 0x1a0c466c7b10cc5 0x234608488cf8d36 0x234e34387a70cc5) (w 0x1e9a46ac7a90e85 0x23663a188d78f52 0x23762a888db8cc6 0x1b7246fc8a10f19)))) (q (q (q (w 0x23863a186dd8f52 0x1ee2471c4350f95 0x1a043ae48e5886a 0x2a474c57d11cf) (w 0x235c3c648eb84be 0x23b646388d78cc6 0x13da35ec8ab0d79 0xad415648ef879a)) (q (w 0x23ce1d285ae91e3 0x227247ac1890b5d 0x23e620c88f787de 0x1e9c47dc7a90ee5) (w 0x10ec21f836291fb 0x106c44f838c91ff 0x1a76342869c9203 0x822346c74d0d19))) (q (q (w 0x24160b389038376 0xab2483c15303e9 0x23043b9490984ba 0x243612e82ec9217) (w 0x18fa487c2150691 0x1dec34c491191ae 0xd9420c49138d7e 0x245e045810e922b)) (q (w 0x5ca48cc43f0831 0x246e10282090306 0xaca48ec09b0559 0x209248fc57d0292) (w 0xccc4074921865a 0x14bc43a4923906a 0x23e420d49258a5a 0x163c0c982aa91f3))))) (q (q (q (q (w 0x68c0fb492782ca 0x47408c87c89253 0xc9c19188229257 0x154426587e09047) (w 0x18e42f8492d8222 0x24be0b5858e8c73 0x1062498c2610015 0x4bc08749338882)) (q (w 0x1b0e3cb86c2926b 0x93609f824d0d3e 0x119425e84990c15 0x24e617b8342926f) (w 0x196a49dc2870c61 0x17b249ec62105f6 0x12fa49fc2110b42 0x41a4a0c39b0746))) (q (q (w 0x9f413149439226 0x251e36e86ec928b 0x43a4a4c355021d 0x1a9409f494b8262) (w 0x123c47b494d8cee 0x1bfe3c586fe91ef 0x144e289835b0e7e 0x42239fc1690b11)) (q (w 0x253e1948347114a 0x1c0633b870106b5 0x1d124a8c1b90015 0x1e6a4a9c79d0f3e) (w 0xc8c1a349558d0e 0x25663a6874a92af 0x1dec38c495b8dea 0x1c6e3a6871a8e33)))) (q (q (q (w 0x153a366c67f0d99 0x1e7c377495d9192 0x25861a3895f8f3a 0x2a4b1c5351029) (w 0x259e066896581a2 0x32c4b4c0cf0015 0x25b63d4873492d7 0x1a0c371496f8e86)) (q (w 0x1b7e3cf86de92e3 0x25c439d49738d2a 0x25ac4b3884a92e3 0x25de4b6879a92eb) (w 0x30c4bcc0c50015 0xd6c33e870492f7 0x10f41b1497d8d52 0x26061c0841292ff))) (q (q (w 0x2a4bfc51712fd 0x1eb4331498388de 0x261623684b88f5b 0x261e29b853b10e9) (w 0x7e44c4c6810d7d 0x10e41b1498b8de6 0x204429e8866931b 0x14fc29d8812931f)) (q (w 0x36c005498f931e 0x1b224c9c0d71323 0x22cc31f46c98f52 0x1b2636486ec9167) (w 0x8ec1714995853a 0xa7434186d0932f 0x1e4c39546d18d36 0x1c9a4ccc6970e57)))))) (q (q (q (q (q (w 0x1b3434b499b8f52 0xc8c197880e933b 0x1afc3bd87ae933f 0x26860fc86bf8cc6) (w 0x812360c6850d81 0x5a415949a38362 0x20e42658842934b 0x266c3a14839907a)) (q (w 0x26a63cf879c934f 0x223234dc6830d35 0x26ae41e885d057a 0x4fc36a87990d41) (w 0x1a0c3a5854e8dab 0x26b611181468d07 0x1a9412786770d89 0x1a9637d835a8cef))) (q (q (w 0x19f609f867d0d51 0x9d61ad82750e0a 0x26b2354c3251015 0x1a8409f49ad844e) (w 0x26be25b841a8d43 0x1d0a4d8c04105d9 0xd1a4d9c1f91182 0x11bc25e495b92b6)) (q (w 0x26de06a800a936b 0xcc441249b981b2 0x26f60dd85ca9377 0x26fe42e83251079) (w 0x1faa4e0c0910015 0x1b7c36549c384ba 0x2a365c29f05c6 0x15943f349c5879e)))) (q (q (q (w 0x272629887de938f 0x2a4e5c0410015 0x15b42e349cd84b6 0x27463d48714939f) (w 0x1e7c39b49d38e86 0x275e2b6861293ab 0x1a624ecc75b0af5 0x19fc4ec49db8e32)) (q (w 0x15ec473872c8cff 0x14f441449d9895a 0x14fc40448299012 0x258c4094827904e) (w 0x14f429c88749027 0xf3c27b48139026 0x27760b4858e92c7 0x21fa4efc1690411))) (q (q (w 0x22ac3d349e188aa 0xc24455c663068e 0x213c17a880093c7 0x19942ca886493cb) (w 0x216c22a886293cf 0x1fc618487f093d3 0x20224f5c3091005 0x20924f6c80f064e)) (q (w 0x20964f68329066a 0x21ca4f6c5950af5 0x4224f7c81f0a7e 0xb1a457c329115e) (w 0x159440d46d58daa 0x22224f9c81d13e3 0x6e410249f58aca 0x7e4489810893ef))))) (q (q (q (q (w 0x17742e449f9866a 0x12f22e4c3c50366 0x1d343d849fb88ce 0xc4412882ec8f63) (w 0x27fe1f7844893fb 0x15ca500c6810ef1 0x21f2501c0430b96 0x1782502c7ff0a0e)) (q (w 0xd842244a0787ee 0x1ea43b3444986be 0x282e1c284189413 0x283617f81a305c9) (w 0xb5616c814305a9 0xb660a0814505ad 0x1984109898b0691 0xbb404882649317))) (q (q (w 0x1e163c9878484cb 0x1d9a507c3ef07b1 0x1ea43c0476791f6 0xa2508c6ed11f7) (w 0x257c1a24a138706 0x21fa50bc65d142b 0x1f5250cc83b02a6 0x28243cd4a1b8a66)) (q (w 0x287e47d8772943b 0x1f923c0c9550f01 0x1e3432049559436 0x2886056800a9437) (w 0x2cc4c84a238166 0x1e3e4d4878e944b 0x26e2513c63d0cb2 0x28ae0878a298166)))) (q (q (q (w 0xb8a516c1d9028d 0x28c61a28a2f928e 0x6bc519c18b028d 0x19b251ac2070412) (w 0xc34f8a378f2e 0x6740d28a39827e 0x28ee29787e0833b 0x1e0a51ec617103d)) (q (w 0x5242be47838f3e 0x28ee51d87e4947f 0x290644b82bd10c1 0x19b6337866d0005) (w 0x19be05880ab0015 0x10623bac9a90ee9 0x185c3004a43804a 0x81c0ec81c4948b))) (q (q (w 0xaf43f64a478412 0x292e4a382e49493 0x293642a81a31061 0x1f8a4e4c9c90fc9) (w 0x29463f28a4f8a5a 0x2a25dc3650975 0x1a143724a538116 0x1b9630b865c8d0b)) (q (w 0x1e6a52ac1530af9 0x144432c4a578dba 0x1b3e34086ce94b3 0x296e02080430b99) (w 0xd2252ec3cd0835 0x16543204a5f857a 0x1a0634086f294c3 0x524531c1990411))))))) (q (q (q (q (q (q (w 0x1a06340877894cb 0x4ea3bcc4350be1 0xaf44074a67818e 0x29ae02081c094d3) (w 0xa6a536c0250015 0x1daa364c3450d92 0x1b86370876b8ef6 0x1dee0ed81e10409)) (q (w 0x1d72537c1830409 0x91c17146cf8d9e 0x16f437082e48ebb 0x1da63cf87688dc3) (w 0x7da538c68505c1 0x1e5c390490b9216 0x1c32539c6fb0e43 0x14f43ea470d8f2e))) (q (q (w 0x25fe28a897e94eb 0x65a45bc661116d 0x197a53bc3a1073e 0x18c43064a798ba2) (w 0xddc26a836294f7 0xe2a53ec4c1097a 0x29fe26084bd073a 0x12fa540c0930015)) (q (w 0x17ba541c4d906ee 0x1e4c3ad4a858ba2 0x2a1e13382ac8eb7 0xd8a544c3810835) (w 0xbfc3fb4a8b8a2e 0x2a3e0208204951b 0x2a4601180270981 0x12f4549c49706c5)))) (q (q (q (w 0xd8a54ac3f51282 0x51411c4a978786 0x23de47b84be9533 0x2a6e24c83ab06c5) (w 0x2a7626a84d906c5 0xaca54fc3830981 0x50416d4aa18476 0x2a9654e84be9547)) (q (w 0x2a2a553c49106c5 0x50411a4a8b8a2a 0x15944304235846e 0x104425c423790be) (w 0x2aae02184169553 0x1b3e2bd86cf0539 0x16f2556c1bd0411 0x10f44c64aaf8ed6))) (q (q (w 0x2ac60c28170931b 0x2ad61598ab3855a 0x2ade3ef85370fc5 0x1a1e343879b0cbd) (w 0xd6c0018a370df5 0x8f41228a388df7 0x2ae61448630946f 0x2aee43985371109)) (q (w 0x219a55ec25d0565 0x261e4c388690a6a 0x1f8a55fc2b50555 0x11141b14ac18a6a) (w 0x1f7c29d87e09587 0x25f64be813e958b 0x1f9a563cac10fc1 0x141c32f4ac982a6))))) (q (q (q (q (w 0x23c05f4acb8ba2 0x2b3e1ce8388959b 0x149a4adc95b0a99 0x1542292c52506c2) (w 0x1d343be4527886a 0x2b4e23684bc95a3 0x255a56ac49b0c15 0xf342094a2f945e)) (q (w 0x13041ce84bc95af 0x208402987bc95b3 0x19de33b813e95b7 0x2bc56ec0b70015) (w 0x2b8624c863095bf 0x2b8e10582050f75 0x15c2572c25d0c25 0xb244d64ae78b0a))) (q (q (w 0x2bae12982ac95d3 0x2442576c79f0d29 0x236c2a64aef8c2e 0x2bc64ea87aa91b7) (w 0x13fc579c66309ce 0xee437d4af58a5a 0xe6c2c743b38766 0x10c1eb4af7874a)) (q (w 0xc241a243d789ee 0x22ce459834495f3 0x1a1e27386870e69 0xba39ac5d10b71) (w 0x41257dc0210742 0x2bb439b4afd865e 0xd6c37f871e8e6f 0x113437d4437886e)))) (q (q (q (w 0xedc27646ff88ae 0xa0c14482ec8e3f 0x2bfe093891695db 0x2c061b1846307a9) (w 0x2c0e3da81130fa5 0x13b2582c3810981 0x29bc1044b0789fe 0x2c26334832094df)) (q (w 0x2c2e275896f0a99 0xefc33d86eb0e25 0x2b443a54b0d8006 0x2c3e10e85ec95a3) (w 0x134a588c25d0c19 0xd6c37e87990e66 0x165c21885ea89a7 0x2c3e2d08b0e8e67))) (q (q (w 0x1022589c23b0c1d 0x183a58ac55113a6 0xa6a58bc28704fa 0x109c2f54b19933a) (w 0x2c7621185509637 0x2c7e3a9856b0aed 0x1ec633187b10e5d 0x1eac3314b21895a)) (q (w 0x2c960ef81c09647 0x236a593c51111b5 0x1e7c3d54b2989fe 0x1eae331879d8f3a) (w 0x1c141ad4b2b8cb2 0x2cb63cd865a8e0b 0x197a410c3331041 0x77c2e64b2f92be)))))) (q (q (q (q (q (w 0x23542a54b318bc2 0x1d3439747a78f4e 0x198c3ce865e8e5f 0x29c1998b208f3b) (w 0x2cce0df89309643 0x2cd613180090381 0xb9c59bc6850f65 0xf440054b398cc6)) (q (w 0x1b4e37c86d29677 0x1be6331829b0f66 0x2cf625c80250979 0xb8a59fc3830835) (w 0x5142f04b4185fe 0x2d16369829e9687 0x2d1e59e838b0971 0x5c25a4c4c30971))) (q (q (w 0x2d2e15582ad0046 0x4125a6c96f0a9d 0x23f43314b4f814e 0x2d46168814691fb) (w 0xaaa5a9c5950aed 0x23c1564b55859a 0x2d6601282b296af 0x18325adc1650b11)) (q (w 0xe225aec62904aa 0x161c5afc589004e 0x2d8e1c2859096c3 0x23d62c388f50b21) (w 0x105a323c6470559 0xd8c4c68b65878a 0xf2428b84f696cf 0x165c3a08b1e96d3)))) (q (q (q (w 0x4400186ff0cf2 0x129c25683b908ae 0x1c54393889b081a 0x1d0c3a687a90ebe) (w 0xdac297854b0e96 0x6242d64715884e 0xf0601b83c08e4f 0x198a381c70306b5)) (q (w 0x158c305474b8a72 0x184c14186308f53 0x1e4431d4b1f8c16 0x1e1e3c386248f23) (w 0x153a3d3c7a70cc5 0x274e02a840b13a6 0x113622b844d0765 0x1cea539ca7306b5))) (q (q (w 0x2cdc331473b8e9a 0x2dae00283d4966f 0x2d1a5b6c0a70535 0x19bc0874b6f89aa) (w 0x171402283d496e3 0x2cdc1714b738b8e 0x20264108808966f 0x153a3abc8d50ead)) (q (w 0x1d2e27f874b11b2 0x20863318af109d5 0x102246ac51511dd 0xdac44d48d986d6) (w 0x2dd6046800a95e3 0x12f25bbc3810971 0x5242bc4b7996ea 0x2df602a810696f7))))) (q (q (q (q (w 0x1eea4f3c66913cd 0x126c55c4b7f866e 0x2e0e29c8afc9703 0x24e2583c52d160d) (w 0xcdc57149398646 0x2d3e1998b4e95c7 0x1b2a492c9251259 0x14c458a46cb8656)) (q (w 0x2c562968b28925b 0x1d2a585c52d1615 0x19e4001474b8a66 0x19ee33d80028cf3) (w 0xa338c6710005 0x19d400146738ce6 0x19d634f813e8007 0x4fa34fc6a3027d))) (q (q (w 0x1acc0c0413f8d4e 0x9ee363827a8303 0x198a1adc6fd06b5 0x1ebc33146a38f66) (w 0x9ee3cf827a8cc7 0x1a420c0c7930301 0x1e5c3a846918e9a 0x1ace3cb87068d4f)) (q (w 0x1ad2355c7970d55 0x1e6438746b58f2e 0x19c63cc86708d8f 0xd6a350c7990d41) (w 0x1e2c339435b8f32 0x1a7e3c5869e8ce7 0x19e2001c7710005 0x1d0438146798e82)))) (q (q (q (w 0x1ac637586b08dfb 0x1b6a35dc6eb0d75 0x1bac33d46db8dd6 0x1bae29e8b4e8cf7) (w 0x280a381c32d1419 0x14f459047078082 0x133426386fc8e1f 0x1d3614681468e83)) (q (w 0x13ba3a8c3650825 0x51a3b8cb2313aa 0x9c005478b8c52 0x1e5e1db88d88f27) (w 0x18f23ccc2a31289 0x1e342f6865b0676 0x2c8c4698a011352 0x7c0b8479f8cc6))) (q (q (w 0x1ebe1ca897c803f 0x2ad23d9c0410385 0x1bb246cc007011e 0x23f42f74a0391a6) (w 0x2c8634085ee941b 0x2b52594c3c3082d 0x124c3094ad58922 0x27c33d4b4f8c1a)) (q (w 0x19f25c3c0a5170b 0x3640054b89860e 0xdb41b386fa9717 0x2e3e0b6800a971b) (w 0x1ea25c8c9d51645 0x28042f747a98896 0x2e5604784749727 0x11d25cbc5630e69)))))))) (q (q (q (q (q (q (q (w 0x18c43074b99812a 0x2e7633d87549737 0x2c841a34b9f8ad2 0x2e8650183489643) (w 0x39a5d1c44b0c1d 0x67c4be4ba5800e 0x1e762e8879c974f 0x2ea612f80ab0559)) (q (w 0x23c25d5c0b10015 0x174450648f18476 0x2eb61c3800a941b 0x13da5d7c1830555) (w 0x11c42604bb187de 0x2ed61c384c09767 0x2ede466869b0209 0x1d625dcc45b0765))) (q (q (w 0x25dc27547599352 0x17441db86869777 0x2ef650183448d0f 0x2eee17f8bbb0cb9) (w 0xd2e3d286f70695 0x19745a085f909d5 0x2f061168146977f 0x17125e1c1df0bc1)) (q (w 0x8ec48e4bc59662 0xdb41b383b2923b 0x245648a84ac978f 0x43a5e4c4f5082d) (w 0x141c5dd4bcb9486 0x176c2ec897c9777 0x2f3e47e85ea979b 0x2f125e8c5d10bd5)))) (q (q (q (w 0x112c25e4bd3879a 0x2efe2838bbe97ab 0x198418489611595 0x2b2e28384ea92c3) (w 0x130246cc09511b1 0x29cc22f4bd786ca 0x2bce1db8af294e7 0x1c2a5ecc4270f4d)) (q (w 0x112c2734bdb8cf6 0x17c40bd863c97bb 0x174432c4bdf8b42 0x12e4047847897c3) (w 0x158c2ff4be3897e 0x2f9e1be858697cb 0x103a5f4c56d163d 0x2fae1b684ad0022))) (q (q (w 0x17125f6c61f0cb1 0xf842044bef8ada 0x4433d4bf187ce 0x2fce2068409006e) (w 0x2a5fac255028d 0x1d4c2b34bf7811e 0x10341e0840897f3 0x2ed605b8bb48783)) (q (w 0x12fa5fdc39d09bd 0xf842dc4bfd86ca 0x19f43b24bff87da 0x30061be84b88ecb) (w 0x300e32e89530a99 0x1832602c61717c1 0xe7c2c44c078c2a 0xd7c3184c098b22))))) (q (q (q (q (w 0x2fbc1f88b729817 0xe1c25f4c0d8ada 0x30461bf8362981f 0xd22609c95d0209) (w 0x24c23b4c158dda 0x305e04882ac88ef 0x24e260cc9970c1d 0x255a60dc21d0586)) (q (w 0x2f72501c2f71406 0x2941d94bdd8762 0x307e1b584a6983b 0x2f34161821d0685) (w 0x197c32e86210c3e 0x17140db85e09843 0x17642f54c238b9a 0x2f8a613c421184b))) (q (q (w 0x2f52614c35f06fa 0x159c2fe4bd58136 0x30b612e82aa9857 0x2a603c563180d) (w 0x146c1b14c2f8166 0xfe45e14c318a3a 0x6aa5e1c5c50b9a 0x30d634f8c338d6e)) (q (w 0x12fa61bc0b3181d 0x1c343524c398166 0xdfc25f4c3b8782 0x1a0e34188cc86ff) (w 0x153c4a9c9530cbd 0x5ba61ec51105fe 0x30fe2c48587004e 0xacc158827d04cd)))) (q (q (q (w 0x310e058816d1883 0x311622c809f095d 0x135e26e84d706c5 0x17142e685dd14d5) (w 0x311e2d2858689bb 0x303a5f3c5a517cd 0xe745b04c49816e 0xfd444e4b618b0e)) (q (w 0x11dc27b489d892e 0x312e17b834488ef 0x1aba626c2f712ad 0x1ad40d446af8cf2) (w 0x1e142fe4c4f8cea 0x164c2c34c518f5a 0x2ee62288bb898a7 0x59462ac251028d))) (q (q (w 0x15344b784ec98af 0x1ec422a8c1e98b3 0x191e323860c8f63 0xab260fc4730c25) (w 0xfcc27b4c5b8966 0x109c5e84c5d87f2 0x18a412b860e98bf 0x318e473857698c3)) (q (w 0x1832632c5991799 0x2d2a5ccc60b1732 0x15b45f34c6784ba 0x31a600280b897cf) (w 0x11da5dfc2ff177d 0x11de5e98bc306c2 0xd8a635c3810b0d 0x15942bb4c6d878a)))))) (q (q (q (q (q (w 0xe0c20c4c6f86ca 0x1a9438683be98e3 0x126c24988ee8e1b 0x10d4090854e98e7) (w 0x185415a865098eb 0x11de1e6847698ef 0xdd263ccad10bdd 0x6625584a70032)) (q (w 0x31ee1af837717c5 0x104a63ec3d1082d 0x2f244774c7f86f2 0x6c38483729793) (w 0x1c22640c57906b6 0x87433e470986b6 0x53c2bc4c838432 0x29c084459d8b3a))) (q (q (w 0x321e136824c990b 0x322606f80e10015 0x1e1a645c3b1082d 0x9e424387878dfa) (w 0x11c405784bc84f3 0x189e313860a890f 0x9e432c4c8d88ca 0xf1445642798cbe)) (q (w 0x32461e28412991f 0x1062649c4710979 0x10c20d4c958702 0x32660538b82992f) (w 0x2a9a64dc3b10835 0x19cc6194c9d87e2 0x8ec3014c33839a 0x32861c2841a993f)))) (q (q (q (w 0x2d8a364c2470d91 0xe142c74ca382da 0x11e2653c16d194b 0x23c5bb4ca9891e) (w 0x2c12655c381097e 0x23d2656c0930116 0x1542657c5870752 0xde462347918f22)) (q (w 0x32c61fb8362988f 0x154432085e90691 0x234c4ac88b10dda 0x17c2659c8cd0f5a) (w 0x10d42938cb595a2 0x32e61bd8418996f 0x129a65dc4550955 0x16542f84cbd88aa))) (q (q (w 0x330630b88b2997f 0x330e1bb84710971 0xb92662c23b0555 0x254c2a64cc78d0a) (w 0xc440a349538a22 0x10d463c85269993 0x300e2888c0298f3 0x17fc22982910495)) (q (w 0x1d5436185670bfa 0x92e5e6867d0cea 0xa461d4818f0b5d 0x114e310861f1799) (w 0xbfc2d0859f0495 0x18ec463830d0616 0x197460286590c7e 0x26a43a188fb0c2e))))) (q (q (q (q (w 0x92e3a388b10e8a 0x18c2186c56d11e9 0x8c5fb46c39686 0x81c0b5856e9687) (w 0xe0c25f4ccb8376 0x19d435a81ac999b 0xfac2448274999f 0x3c4077817b03a6)) (q (w 0xc24288895a83a7 0x1226011800a84eb 0x81a668c56d0b99 0x10ec1ec4cd38456) (w 0xec0054cd58836 0x336617f865e99af 0x2a7c1c184f50835 0x12fc24788f899b7))) (q (q (w 0x2f3266eca9f0706 0x313266fc59f0b42 0x1a045424b2f965e 0xb0418183448d03) (w 0xd1413b865c99c3 0x292c6264ce38606 0x822672c2f71497 0x339e0b585910b86)) (q (w 0x33a6290851f06c5 0x33ae29083090fe5 0x314a676c5011615 0x123c3054c538ac6) (w 0xc740a34cef8932 0x33ba679c31b19e3 0x185c31d4cf58ada 0x33e601b8b0c99ef)))) (q (q (q (w 0x2b9a67dc0270411 0x24c27b4ae78be6 0x33fe0b0858899fb 0x2e52680c8b10c75) (w 0x95c1764b95891e 0x171c1f983d49a07 0x63457d4d058b9a 0x15ea57dc07900fa)) (q (w 0x2cc246fc64111be 0xd8a598cbef0ada 0x15b467a8b610752 0x95c314860c96c3) (w 0x342631a86589a0f 0x8023d4c7a90e69 0xc4c6644d0b82c2 0x343604882ec9993))) (q (q (w 0xd8a687c539020d 0x5241044d1186f2 0x345609087ee9a27 0xbfc3818a5714f1) (w 0x34660a485909a2f 0x106a68dc75b0af1 0x287c2f54d1d879e 0x348634f87109a3f)) (q (w 0x12fa691c5cf0bdd 0x242a692c4b91686 0xd22485ca850346 0x32a425f4995932a) (w 0x182c14182629a4f 0x283c20c4d298c26 0x51a695c41b141f 0x1045234d2d83be))))))) (q (q (q (q (q (q (w 0x23de47b84189a5f 0x43a2ebc5d70cb5 0x11bc53f4a25944a 0x34ce23686129a63) (w 0x11b430582830c25 0x34de0e68a389a6b 0x11b469a82630c25 0x8843408c4c9a73)) (q (w 0x34f60b482b09a77 0x246a69fc0b319b9 0x106420b8381008a 0x16440c4816e9a83) (w 0x2e742b5416f8b0e 0x350e059810e973b 0x351617a811f12ad 0xe0c54f848f097d))) (q (q (w 0x173459285c49a8f 0x35261d4858e964b 0x16426a5ca210fc1 0xd942be4d4d8702) (w 0x35461c0816e9a9f 0x28ec512c0d71449 0x2a1a51dc95514a2 0x31040b88143030a)) (q (w 0x25544c987e294a3 0x17f2543c7e50a5a 0x336c5274d538aca 0x28ec4aa810d150e) (w 0x173c2e549558fca 0x1ad433a4a3b8762 0x1c263848372949f 0x7d2543c7830c01)))) (q (q (q (w 0x91c14c4cdb8d82 0x2a2447b8b049aab 0x12c447c48f78702 0x1af40fa4d57891e) (w 0x35661c0858e8d7b 0x356e1d4839f097d 0x7e24aac9551391 0x130c5fe49c980ae)) (q (w 0x357e1be84be9abb 0x255629789550fc1 0x2fa6b0c0250b21 0x1f926b1c0050012) (w 0x1074645495592aa 0x66c0d08a389acb 0x35a626e8bd29acf 0x33126b5c0270561))) (q (q (w 0x1a140fa82e10292 0x2c45ba4d6d8d82 0x196a6b7c2b10556 0x54c443478f8f1e) (w 0x35ce047860e9ae3 0xcac11e82fb05c1 0x35de1bc8d489aeb 0x196a550c1491541)) (q (w 0xe741c64d798ba2 0x35f62b285fe9af7 0xfce2e383f30b99 0x35fe02b80630f71) (w 0x35fc40880530f85 0x36061b5840c9aff 0x7ea6c1c42b0be1 0x26ec41a4d858d7e))))) (q (q (q (q (w 0xcc440548c5918a 0x18c46849bb866a 0x26860a989a09b0f 0x20f26c4cb1510b5) (w 0xcc43ec4d719ae2 0x363605384aa9b17 0x1f026c7c3090ffd 0x364642e880f0236)) (q (w 0x15326c9c4ff0fc5 0x10d43da4d958a22 0x3666213840a9b2f 0xbdc538ca710d45) (w 0x215c031880e9b37 0x14045a684ec9b3b 0x19e435c4b4d8cc2 0x115458546b98352))) (q (q (w 0x2d361db8b4c9b3f 0x812404c9bb1011 0x1aa24ddc147035e 0x29e2354c9230652) (w 0xc2408f85070696 0x1e3e3c7863c8697 0x248e3068b4f1275 0xe22490c9211089)) (q (w 0x15b42c84da19812 0x217c1b588589b47 0x369e2b685889b4b 0x8026d4c28505d9) (w 0x16426d5c18b030a 0x34bc1044dad86ca 0x36be04882b29a5f 0x36c610481b3148d)))) (q (q (q (w 0x21326d4c27d1b51 0xb240a34db39372 0x36de19187da9b6b 0x1f726dcc32d0fad) (w 0x252605a89491b6e 0xaca411c8231241 0x208c16d816704fa 0x248610387d69047)) (q (w 0x1f626dbcdb1028d 0x1f6c4a4832b8656 0x19f43aa85689293 0x36f61db84089b77) (w 0x25226dfc47114fd 0x370e0868dc19456 0x349e54880271a4d 0x215c43084271699))) (q (q (w 0xc944df885b0fee 0x36a40dd87d90cca 0x31c06e81111a7e 0x37044a480d90016) (w 0x61410349bf85aa 0x26fc1698b4d8316 0xb4c09687b485a7 0xbac10449bf9b82)) (q (w 0x371e0b382b31b8b 0x370c06c89bf0016 0xc640a349bf9292 0x252406a89be9b87) (w 0x37260b382b2937f 0x26dc6e4866505a9 0x6e44df80670276 0xb564a482eb021a)))))) (q (q (q (q (q (w 0xb524dfc5650fd5 0x28ac4a480c706aa 0x59c10442d59292 0x364169800b1b97) (w 0x37041aa894905aa 0xb4c06a894885a7 0xb56233836285a7 0x1f5c233c3270fb9)) (q (w 0x18026e6c2d31b83 0xedc3f4460191f6 0x20ac198883a9b9f 0x36d61668db49ba3) (w 0x37326e9cd8b0fad 0x14443fe4dcd86aa 0x185c4384dd589fe 0x376630b87ce9baf))) (q (q (w 0x2c7a6e6cdcd1a85 0x37344dc4ddb99de 0x62c51649499292 0x37762b2883e9b9b) (w 0x48463cc5d118f1 0x1ed4265820b0fd2 0x81c0dd87ed0fca 0x199c3348cd30fc2)) (q (w 0x1f4c05980230412 0x1f6408783250fba 0x1f526e9cdd30cc2 0x37863ec8ddf8666) (w 0x2e2c6f04dd39ba6 0x374e6f089171ba6 0x1f6419980c70fa9 0x6ec6824dd39ba6)))) (q (q (q (w 0x378e0dd85cc9a0b 0x51a5d1c6151745 0xc9442d4de59b56 0xd7c2944de79076) (w 0x37545024de986ba 0x37ae049860e940b 0x2e26f6c5d11035 0x81a6f7c4bd167a)) (q (w 0x57c1034df182d6 0x6e400581471be7 0x7fa6fac205035e 0x2b0a0afc22902be) (w 0xe942234ac38886 0x8c1034df787ee 0x9cc1f387ae9bf3 0x19642f581d102f6))) (q (q (w 0x17123d7c5ed0cb6 0x153a6fdc5c7008a 0x16542f64dfd884e 0x38a700c2151bff) (w 0x1c1c540e38086 0x2f3a5f1c47917c6 0xea42d74bcf8ba2 0x381632781931c07)) (q (w 0x2052703c1a30b75 0xe7445d4e0989fe 0x169c2c44e0b8752 0x383e2d78c3e9c1b) (w 0x11d2708c1410366 0x2a709c389000e 0xf3420b4e1587a6 0x386667e800a9c2f))))) (q (q (q (q (w 0x13a70dc441082d 0x1fc03d8133007a 0x198a03dc35d0742 0x252a1d0c56511d2) (w 0x132c3f248e98cde 0x36ba70fc7ed1c3b 0xc8c3ee4e218156 0x389670f87e09c47)) (q (w 0x2a169c2d3059e 0x1e0432d4e27815e 0x38a619787d48f03 0x99a3acc7590af1) (w 0x38ae15882ab011a 0x43c716c3570409 0x24c0b3800b0082 0x389405a84bd0562))) (q (q (w 0x1f74261866705a6 0x38be33487dc85a7 0xcbc19187d505a6 0xb4e19687d70656) (w 0x81a718c1bd0409 0x43a719c18f0312 0xf6444f4e358abe 0x49440b4e3786ba)) (q (w 0x20da495c92b0f72 0x16433d4e39884e 0x12cc5ca4e3b8e0a 0x38f619287d8972b) (w 0x1f82495c92b1b21 0x15545554d919c3a 0x38fe29c84ec9c3b 0x32ea6c6c53d1b19)))) (q (q (q (w 0x2dc6e44cbb8a6a 0x1c7e29b871e9b93 0x2b2a3cbc5370f2d 0x14fc5be4acb8a72) (w 0x311629e8c4496fb 0x310a642c53d1909 0x14dc3d84c43800e 0x33961918ce48f63)) (q (w 0x9d26a0c0051a81 0x14ec5f542758246 0x280e1918a0297d7 0x1dc26cdc3231b35) (w 0xcb46b647718a7e 0x2f400380c09adb 0x3061978d0e817b 0x321265ec5351979))) (q (q (w 0x14c46cc4c858666 0x37f62988dfc9b33 0x2f626f5c2611bd5 0x14dc5794bd98a62) (w 0xd2e110834a95e7 0x192720c2f51155 0x29ea721c6730d16 0x59c6204a7b969e)) (q (w 0x391e011810e9c8b 0x2d7e45d856d16bd 0x51a724c1d712f9 0xb4c6cf4e4b9c66) (w 0x39362b285789b3f 0x25f25d2c0051749 0x19844a9497d8ba6 0x1edc21487f892a7))))))))) (q (q (q (q (q (q (q (q (w 0x39461b5857a9c9f 0x15aa575c0ab15d5 0x25453f4e538eaa 0x39564a482ad0016) (w 0x300a72bc38b097d 0xb2c5a84c038cc2 0x1c561f1871496a3 0xaca72cc6671c45)) (q (w 0x16ea72dc0ab04be 0x2ac4e54e5d8ba2 0xe3272fc99f0656 0x240271bcd2b1c6e) (w 0x14046cf4e61808a 0x398e4e582049b3f 0xab4158809102ce 0x19844ec4e659292))) (q (q (w 0x162460485ae93b3 0x39a633782b29ccf 0x51a735c4270819 0x2ac60b4e6d95d6) (w 0x81c0b38e63182f 0x39c6714832b1cdf 0x38a473882a5021d 0x21f2738c2070656)) (q (w 0x399406b8877197a 0x2ea4055872f1116 0x15ec00582b50ebe 0x8141b2804511be) (w 0x10ac4358419082e 0x223445388870f92 0x59c0a48e5905a6 0x4c4195820702d2)))) (q (q (q (w 0x10747388e23025a 0x35c28087c691bf 0x2c3af89590a9a 0x8141b280450af6) (w 0x1edc2ca8419082e 0x109c21a87d10f86 0xb4c33088df11c6 0x5a40b381491cb2)) (q (w 0x4a4088832b040e 0x10747388e23025a 0x237e05a8e648ebf 0x19041b4817b08a5) (w 0x27b446385f10bd6 0x280445887e70b2a 0x1d0c3a487471142 0xb4c33087e50aa2))) (q (q (w 0x4c43af81110292 0x81c0b48e231ce2 0x1d7e72c87ed0656 0x1d7c3f088df0655) (w 0x114a3afc32f0faa 0x1f5a46fc5eb06d2 0x2f22196c32d0ebe 0x1140e0475f883a)) (q (w 0x55a72cc5c70b8a 0x1d942d14e658d5a 0x43c0218baa8ecb 0x1f0c60b84171ce3) (w 0x8ac1a983570f72 0x35bc0b3800a9ce7 0x216c2808c589ceb 0x49c3fb8e75079e))))) (q (q (q (q (w 0x19845758e710222 0x267c42b832b05a6 0x36e41148225028e 0x2bae1d88323065a) (w 0xcac16e80b11045 0x367c4314823933e 0x35c049885b0c1e 0x245c57f81110fee)) (q (w 0x216455588230016 0xb2c13e8949050e 0x89420b814715d6 0x267c3e088570452) (w 0xcac191832f1ce6 0x10d42138db9065a 0x23a43e04823883a 0x39b473a48638f92))) (q (q (w 0x89c337810f06a2 0xf3452343518446 0x23a600580e702ce 0x8e40a2866505b5) (w 0x24415682b3030a 0x19bc087812b11d2 0xd4442b885d082e 0xc8c16e88630856)) (q (w 0x10746dc832d0656 0x4bc5b843519046 0xc8c1a8822b10ba 0x208c6dc832d0656) (w 0xeac6f4856086a3 0x1f041148079005e 0xec20b88570856 0x107402180db018a)))) (q (q (q (w 0x2aac42b43ab800a 0xeac09787c10856 0x1074196832310ba 0x19a41d5cdb91046) (w 0x2aac435486386a2 0x8ac43187c90856 0x36e419683510756 0x21aa1a8c823083a)) (q (w 0x1f521d5c7c90856 0x1dda197c32f06a2 0xfcc2f043519a02 0x165444b47778b8e) (w 0xd442f84823911e 0xcbc196820b05a6 0x59c05882a886a3 0x23a66d0859090c7))) (q (q (w 0x1f724cfc66510b9 0xcb4195832315d2 0xf444804ae99b72 0x305c73a4aeb800a) (w 0x105c0f28a0695ff 0x1d409d4c598b96 0x43c55580c51c6a 0x2402680caff016a)) (q (w 0x146808d9f8086 0xcb4195885715fe 0x34061918e291b72 0x1e5c4e887731509) (w 0x3686197832d0416 0x112c3fb8ced133d 0x395453f8111018a 0x2d41588167021e)))))) (q (q (q (q (q (w 0x36e4195832305a6 0x1c542f7499f9c52 0x266c5008af1197a 0x152c3a1874913a2) (w 0x1984332885d09fe 0xcbc196820b05a6 0x348a38ac36b0646 0x368438a4ced9402)) (q (w 0x3404200899f10b2 0x1c56191885b0aea 0x34f40588e5f13bd 0xcac191871510be) (w 0x39d238ace291b72 0x1c5406d8993000e 0x36e4195832310ca 0x21da191cae91c52))) (q (q (w 0x1c56445887d1976 0xc8e3f686670645 0x38a41968357021d 0x2ba61db84ee933f) (w 0x1faa4cfc99f1c45 0x15e42b185f50c22 0x228419582a70292 0x1dcc4cd84ab0896)) (q (w 0xb4c330899f0136 0x1f9c19183510c2a 0x22a41958db902d2 0xcac6dc81690646) (w 0xb4c45485f085a7 0x5a4191832f0416 0x1f841958db9065a 0x38a4195899f016a)))) (q (q (q (w 0x2c020820885a7 0x267c05880ab1b72 0xb4e169832b1c52 0xab2191c3b70b7d) (w 0x22c072432b9292 0xcbe04580b8865b 0x2a1a8c3ad005d 0xb4c3ed45f58196)) (q (w 0x5143d989fc8c23 0x267e19a87d49337 0x15ba4fec25d1245 0x2a72680ca7b02ca) (w 0x1d6432d4d238a42 0x2ea3acc5d10aca 0x60c6164da1804a 0x124c3174db998ce))) (q (q (w 0x201c28388849c47 0x17fc50f85ec9c53 0x313a50fc5650b2a 0x1b9c1874c4f839a) (w 0xec4276469f8d3e 0x1254249828c8dcf 0x343402180e48927 0x38d62ca863c892b)) (q (w 0x182a72ac1bb0409 0x11b459e4e5f88da 0x31d63308c749cdb 0x1dd653c87751509) (w 0x39c6116822f18a9 0xac2739c24b0a99 0x8c1564e77804a 0xab273cc25d185a))))) (q (q (q (q (w 0x39ee011816318aa 0x1c1273ecad11509 0xe745494e7f9906 0x389a549c4bd0982) (w 0xe1c2c74e279b92 0xdec20a4e818ade 0x974128862e86f7 0x3a0e3bd82ec8c5f)) (q (w 0x1d6630b85950eb1 0x171a742c7830bfd 0x1ee2743c77703ca 0x2bc1564e89842e) (w 0x3a360b482aa9d17 0x315e1568c570561 0x19723d5c7ab0dc9 0x1e6c5d1c4eb1746))) (q (q (w 0x3a3e46688d30e76 0x27cc748c5950af1 0x342e1138d0a9d27 0x18ea74ac36b1021) (w 0x3a5e5e68cdf099a 0xa6a74cc0b51a79 0x1e042ff4e9b848e 0x37966d48de48f03)) (q (w 0x3a761698dd30fb5 0x2a74fc9170015 0x19943f64ea19956 0x3a9633289549d47) (w 0x105a753c5d10fd1 0x352c54944f389e6 0x3aa61f88c9d07a2 0xf447548d4b1505)))) (q (q (q (w 0x2b1c5608c71082e 0x13cc3f185390faa 0x38741ec4ea992aa 0x2554754841707e2) (w 0x19844ca44f389e6 0x25542aa84f2932b 0x13cc2788ab689e7 0x2cf406d8d4a89e3)) (q (w 0x1f5454e84f1097a 0x14ec29f85170fc2 0x255427987df156e 0x13ce0d78d0c89e3) (w 0x15564368153106d 0x1f626a5c2530555 0x68c3704ea9814e 0xedc43e46e185a6))) (q (q (w 0xcc44194eab90d6 0x2a9c59e4ead85a6 0x3abe05387e0954f 0x2102367c1530d9d) (w 0x12f2758c8330346 0x4843da4eb38136 0x35561698d548243 0x3ad629b85391021)) (q (w 0x16f2757ceaf0fb1 0x14c3da4eb78ed2 0x3aee1d885bc9d73 0x224a66dccdb0d45) (w 0x261275ec84302a6 0x26121d4c39f0752 0x232a75fc39b0746 0x198a760cdfd00c6))))))) (q (q (q (q (q (q (w 0x29c14e4ec385a6 0x7d401a8d369d8b 0xad41ac4d3783f2 0x2cde1698b369d8f) (w 0x3b264fe86451621 0x1baa765c1b71219 0x126449d4ecd914a 0x11b454889029d9f)) (q (w 0x3b4e10a83469da3 0xa7a76ace7b0561 0x35cc1564ed7848a 0x2dd46b94ed984be) (w 0xff61fe85e09ae7 0x1c524fcc06313f1 0xedc44747158e5e 0x3b6e206840b06d6))) (q (q (w 0x24a44208153111d 0x17447034edd83f2 0x1e40c682309dbf 0xaf45d0423180fa) (w 0xc4c0da890c9743 0x3b8e12e860e9dc3 0x254772c08d0979 0x2a8e0a28aa29dcf)) (q (w 0x1f5a774c1491ccd 0x14c0834a6f94de 0x235e46b863c9dd7 0x2e22776c5090df9) (w 0x10b46124b898606 0x105c0cc8eba984b 0x320c3c44ebb840a 0x3bc61308c1e9ddf)))) (q (q (q (w 0x6b2779c04115d9 0x8a40a341ad806a 0x14243824ef5844a 0x3bbc3124ef78a1a) (w 0xf4c2e64eef84ee 0x7d40d681f89df3 0x2d0c0df8aec835b 0x2b944848c2d14f6)) (q (w 0x3bee4fe8b1104ba 0x3bb258ec4d11639 0x17cc7154eed8a1a 0x3bfe3a985689dfb) (w 0x3c0630b86211b75 0x81a5b1c16b16c5 0x5fc3b24f0382d2 0x7dc009815a8ecb))) (q (q (w 0x63c7814f0583ea 0x3c1e39f81691cce 0x399a784c01702b1 0x152a785c5891c66) (w 0x3c367768d099a12 0x19f275dc22b1d75 0x1962787c2bf0572 0x38944884f119dda)) (q (w 0x298e53185ba9e27 0x2a741c1b91d05 0x18dc32d4f159a1a 0x19542f64f178bda) (w 0x1aac7824f198c7a 0x54c2bc4f058cea 0xbbc1ac4f1b8b2a 0x3c7e3b585ba9e3b))))) (q (q (q (q (w 0x3662790c4ff0a9d 0x64c73b4f238762 0x1624733859111d2 0x1bf47768bec9e4b) (w 0x1dcc2f58c250862 0x167c7864bed8f36 0x17a63cd8bed0bd2 0x17a45f6c93d027d)) (q (w 0x1db450489590f36 0x17a610685d11dbe 0x81a786c9b114a5 0xf3c5a14f2782ce) (w 0x3cae71288da9e53 0x15b4706c1611c19 0x174478f8ec29e5b 0x331e66386a29e5f))) (q (q (w 0x360a798c3930aed 0x2d3c23a4f338442 0x16d42764f358c26 0x27545d145b58cbe) (w 0x28047614ba39352 0x3c8621a8f209e6f 0x21dc21a85110d05 0x28c336487792aa)) (q (w 0x80e0cc82029e73 0x21400883950df5 0x19741f58033091a 0x41c082854d0a9e) (w 0x25643cd80f101de 0x1b8c36e86910d36 0xb4c17f851105c6 0x13fc60940338a66)))) (q (q (q (w 0x39fa042c53305a6 0xb4c46940f1885a 0x39fe28084ea87d7 0x17ba789c9551e25) (w 0xb4c3ae4f3b886a 0x233e4678b7c8ebb 0x3cf616985010d05 0x3cfe15f814b0531)) (q (w 0x196a59cc2d31671 0x3ce2603ce07180e 0x13442a54f39813a 0x3d0e27f865c9e83) (w 0x29c616981a314e1 0x17fa7a2c01d00ed 0x1d4c09f85670c36 0x17c02c86789e8f))) (q (q (w 0x244e48981f69e93 0xab27a5c4ff1745 0x15b44744f4d9246 0x3d4602085cc9e9f) (w 0x265e16989971e95 0x172a7a5c38f09a5 0xb820f2c1d903ca 0x9545a54f538346)) (q (w 0xb4c1724f55828e 0x3d5e2b28f2e85cb 0x2d6a7acc5650c05 0x1da42df4b5b8326) (w 0xaaa7adc5651646 0x280a7aec27f050a 0x18c0604f5f842a 0x3d8e0ae8e2a9ec3)))))) (q (q (q (q (q (w 0x22127b2c6171009 0x232c2a84f6789fe 0x5240f889209ed3 0x86c1a441f18416) (w 0x29c58c86ea8437 0x3dae029894e9633 0x1fe22eec5dd0b95 0xdac52a4f6d8612)) (q (w 0x3dc60db85dc9edf 0x1f0a109c2131ed5 0x1a0a7b5c435084e 0x10d42a74f73886a) (w 0x3dde2d3858e9eeb 0x8127bcc49b0c5d 0x3df60d78f7b844a 0x1f727bfca490fb1))) (q (q (w 0x3abc3ea4a499492 0x3e0e03181089f03 0x8a47c2c15d040d 0x3e2610a88aa9f0f) (w 0x3e2e39d84a109d5 0x38ea47ec8fd0be1 0x116c23f83df00be 0x1a7427584ed1a1e)) (q (w 0x1a8c46d89d5072a 0x116e2808b230d06 0x236c4668f8b176d 0x1f4415e87bc9c77) (w 0x215c02b87c09f17 0x109c65a8dfc9f1b 0x3e3e27f87c6996b 0x142e287850b0e09)))) (q (q (q (w 0x2cda287c4cf0d49 0x5947154f918476 0x1a6c0f780c09f27 0xbdc4668a03198e) (w 0x21d4053883a9f2b 0x27541ef84ec9f2f 0x3e6627e8b230d06 0x3927cdc41d1825)) (q (w 0x171a7cec005000e 0x2e2477b4f9f836e 0x3e8e18488069f43 0x3e96002800701d1) (w 0x1e1a526ca4d112d 0x8545d04787872e 0x3ea666f85f09f4f 0x38027cac3291f29))) (q (q (w 0x16142b74fab8b9e 0x3ebe1238b369f5b 0x3d025c7c0d5171d 0x2ee42754f418846) (w 0x54c7284bb989da 0x21cc2658cf69ca3 0x17444374cf790e2 0x20dc15e88729f63)) (q (w 0x91c22a86029f67 0x7e0c3801e9f6b 0x1f27dbc4ff1101 0xd741864fb9883a) (w 0x1bee22786fa9f77 0xb9a7dec1170fed 0x14043fb42e78346 0x3f061dd84ee9f7f))))) (q (q (q (q (w 0x41a7e1c1531c99 0x20543fe8063022e 0x68c44b4fc590d2 0x46c3db4fc790aa) (w 0x343c7e24fc9822e 0x3f2468a87b89a1f 0x211c031880c9a2b 0x3f2e10b87c29f93)) (q (w 0x1ffa7e6c11715f9 0x15947034fcf8226 0x3bae08d8eea9fa3 0x1cec34d8e3f1f1e) (w 0x3f4e08e87dc9c7f 0x1ed27eac11d0fa9 0x1f4a5e0c11b1782 0x3f663ea8fd7822e))) (q (q (w 0x1f1a7edc08d1b41 0x153a7eec7bf1ec2 0x4843e94fdf9ed6 0x33440ef8bee8243) (w 0x20347e48d0e83bf 0x3f8628887d29a1f 0x1fe27f1c511100d 0x18c3ef4fe58a22)) (q (w 0x3fa627f8fde9fcf 0x3fae06981071029 0x153c7f6c4270fbd 0x1ed408d87d49fdf) (w 0x3fce1508e669fe3 0x1f7a3d3c41d0f4d 0x92c4414ff597b2 0x197a125c8850ffa)))) (q (q (q (w 0x5b405d4ff79f62 0x3fe65a582ab055a 0x3fee099822d06b1 0x24563d6872b1229) (w 0x22c459585e30c75 0x107448a45e38f5a 0x3dac7b4491591ba 0x31e27b4c99f1afe)) (q (w 0x15b477d4c79842e 0x3ff61898eca9df7 0x16427ffce711695 0x15b415882ab1fb6) (w 0xa9c6994fdb82ca 0x15b47338be9126e 0x9c53f500188da 0x3fba801c2b10982))) (q (q (w 0x13dc27c81051192 0x4cc24b852a9193 0x1e42a084c31ed2 0xf5c54d8f691172) (w 0xf2c01f84c30932 0x161400588c9130a 0xaac309860f0136 0x267c2a082ad1d16)) (q (w 0x2322295c46d176a 0x2ed4005899f0086 0x376a54dc25f08da 0xac456984c10b0a) (w 0x11b42958a9b0136 0x109c46e452b8cce 0x2bc70a88c89537 0x2326801809b016e)))))))) (q (q (q (q (q (q (q (w 0xac45ba80410eed 0x5945da856d16aa 0x232423682cd0282 0x242a464c46d059a) (w 0x242e0298435042e 0x2dd404d8f9b1555 0x38560b88b4b0562 0x2aaa639cc731275)) (q (w 0x97c151800b152a 0x13e470a8c730c1e 0x23bc59f86672002 0x2a54ac46d079a) (w 0x2c141c080af1a3a 0x2dd46994c73976a 0x24dc56a8e6d12c6 0x31cc2b78b1f19de))) (q (q (w 0x2a562368a950cce 0x1a746878b831f89 0x15045028fef0e9e 0x85c7ee4c73933e) (w 0x25b42758fc49a1f 0x3fbc3a787430d3a 0x34764cf8541140a 0x38563ed80850fc5)) (q (w 0x1b0a7b4cfe90fc5 0xab430684b71f76 0x3da27cdc56d08ca 0x232e4cf8d7f1196) (w 0x27e41058cf306b1 0x52446581330fbe 0x27e615682ab0136 0x16427ddc31d1ff5)))) (q (q (q (w 0x15427e2c609096e 0x39aa7eec4c31f72 0x3f147ee84b906ca 0x1a6434987190e86) (w 0x11c03181330212 0x1f7c6398b75045e 0x26c5aa899f1196 0xb340b282b1016e)) (q (w 0x4cc02380769cd7 0x8bc5aa818718e6 0x13fc4ba4fdd9196 0xd6417782e31fd3) (w 0x8ec7f78c730266 0x1a4c36f87431fba 0x8bc03181090d2a 0x2bc46587df0016))) (q (q (w 0xb344cf809b016e 0x7e46878fca9197 0x3da43a786c10d3a 0x395a639c99f1afe) (w 0x11c04089411172 0x2c68e8c730266 0x58c0c1844b08ca 0x400c12f8149030e)) (q (w 0x150446582ad0562 0x11e3338e6b059a 0x1f4a040c4351f1d 0x2dda465c7db1f9a) (w 0xd8c232860f0932 0x2a2420c83ef087e 0x380c5bb443f8702 0x10fc1538fc50b1e))))) (q (q (q (q (w 0x32bc25f443f8702 0x2c141c086091283 0x112425b8b9a98e7 0x2e6e1e88c7d0836) (w 0x2d560a18d0116a9 0x304c03b8b9b1ed5 0xc54070803b140a 0x26c40a18187069e)) (q (w 0x3bec0058b4b1b72 0x26c3f086671d16 0x36d46168e79055a 0x61e12e85411ffa) (w 0x16140b688bd0981 0x51c7708adf157a 0x1f843338a7b0ade 0x22f612e81871336))) (q (q (w 0x201a5cdc5111a2d 0x3f92680c8550066 0x343e2a68551084e 0x20024a0c3811281) (w 0x221268bcf65118e 0x13fc7f18d1d81a2 0x39ae47984189b73 0x2ddc6148f291301)) (q (w 0x31ac65788f511e6 0x35a2794ce670702 0x29347ab4d69879a 0x215444c8893112e) (w 0x31040138a509f8b 0x3f2e25f88d991b2 0x3f427c9c1431f25 0x1f343e787bf0ba2)))) (q (q (q (w 0x238c6ec88c69fa3 0x4cc1ac4fdd8fa2 0x281c2e54ffb862a 0x40161c084be9ffb) (w 0x286a803c1bf0b99 0x2fec2604a1b91a6 0x165450d4bfb897a 0x402e1c088f8a013)) (q (w 0x248a7ffc22f1ffd 0xbf47804ff39fe6 0x3b7c49f8a790cb2 0x1d145048a011352) (w 0x17442a687430e92 0x10fc63982aca01b 0x25642f1854a887f 0x15bc4fe45e3919a))) (q (q (w 0xc6c7ec4ecb9d96 0x85c4d9500f828e 0x2ea4d9c0530a4e 0xab430980091f36) (w 0x1ddc72c82550382 0x15b4733816d028e 0x1f4c11d80329f37 0x3e6c0a28fbb14f6)) (q (w 0x399c0a489b30f6a 0x1f6c4cf81eb0ada 0x3fe454a852a9367 0x1f8c0a380cd04aa) (w 0x1ed43e984ff1f76 0x1fa44858b9b201a 0x15d44cf81eb1366 0x26ce33387ed0fb6)))))) (q (q (q (q (q (w 0x3f6c6a688c9008d 0x11e0b2899f0ada 0xd64464c2ef14e1 0x242c3da822f0266) (w 0xcc3e980470fd2 0x26cc0b282ab0476 0x336a4d9c7db133e 0x82c15581a30292)) (q (w 0x3e6c1ac82550fd2 0x267c0f5900f028e 0x3f647dd81110fb6 0xf46fb807c952b) (w 0x35342c48e590382 0x5942b68fdb0eee 0x37dc53887e89bef 0xaac1ac823b05de))) (q (q (w 0x3eec54a8165045e 0x44408d8fd90f6a 0x15040f587db1366 0x158c77449b38cce) (w 0x3ba60d18f2f19b6 0x1e6c3b4823b180d 0x301e4698b2314e2 0x3d1a18fc31f06b1)) (q (w 0x4f449e82430ba2 0x168477686d9058a 0x1e6c3c1863b0b3e 0x234c59185e30f1a) (w 0x1fac3f6861715de 0x3ea42f7413d8fb6 0x1b661218f468bc7 0xa3c4d986670279)))) (q (q (q (w 0x26ce2ba899f066e 0x3ea634a86df0e05 0x77c3f183b11c7d 0x17bc7cd90010efa) (w 0x46c21a8217008e 0x173c4cf81eb0f6a 0x3124243800b1bf6 0x130c2a086671c4a)) (q (w 0x37da023c56d1366 0x3eec0998f9b045e 0x15040f58667008e 0x233434d8eea808f) (w 0x32ac59d89808efb 0x2cec2a48fee9677 0x82c2f1841d0a86 0x51c135831b06b2))) (q (q (w 0x1df43da8fbb0266 0x312446987430ee6 0x199c3f68e25099e 0x267c2a080471f26) (w 0x2eda023c9b30986 0xcc11d82ad0136 0x1f6c0238fd70fa6 0x3dcc3e84047933e)) (q (w 0x242c3da477d9fc6 0x27e2485c7db0fd2 0x51c54a852b04aa 0x3eec2a08e25087e) (w 0x1fa43ed8b9b0fa6 0x267c4d986671216 0x8ec464443f808e 0x10fc1178b5506b2))))) (q (q (q (q (w 0x1fa45cd87d30266 0x11c333890b0fb6 0x3bb45f6443f933e 0x2cac108820d0f36) (w 0x134430b8ee911a6 0x1fa43f687eb0ba2 0x10fc7c9899f0fb6 0x11e4d980470cce)) (q (w 0x165421a82170be1 0x1f9c4698773087f 0x14ae4cf87ed0f6a 0x3a1a464c02702e1) (w 0x33cc1ac823303b2 0x199c023852a8467 0x1c042ed87328a57 0x188416286d7129a))) (q (q (w 0x1e344638a1b0c3e 0x234c3b98595184a 0x39b42438964858b 0xb143f184c31c4a) (w 0x8bc1ac82ef132e 0x3eec0998f5502ea 0x2c8c19b8541051e 0x1fb43f386a30d0a)) (q (w 0xcc48e8fcc858b 0x396236bcfd70fa6 0x18f426787af0b9e 0x1fac2ca861711da) (w 0x1b5c7dd82c50ae2 0x1dcc3c6879b0d36 0x1fb43f388d3119a 0x11c4cf81eb0fb6)))) (q (q (q (w 0x23f2162c52b0cce 0x45c68047018b2a 0x8bc18f47af900e 0x301a18fc1430282) (w 0x3d542e8822f1e3a 0x7ac2958fbb0266 0xb143f487db133e 0x3ea436b452b808e)) (q (w 0x3d5c3f546d78fa6 0x1f9c0d186d70a56 0x11c16287db0fd2 0x1f342e88dfe808f) (w 0x213c0198800858b 0x223c30b8d788067 0x10d4542452b9122 0x11e02387d48daf))) (q (q (w 0x24fc49e85e91e09 0x282436087730f36 0x68c2e88edf0ede 0x3fcc2b1856d0fd2) (w 0x1fb44cf828f0aea 0xb240a381c9059e 0x17a602387db059a 0x6040fc800f0055)) (q (w 0x1a2409f814d0422 0x18f41ad86fd0c42 0x133c268843f184a 0x286c3b9878d0d82) (w 0x165446986a30f5a 0xad44cf85e90fce 0x51c0e482cf0fda 0x3e02382cd0592))))))) (q (q (q (q (q (q (w 0x196c77686d91799 0x234c3cd86170f56 0x3c42015cb230f06 0xaa0a6c13f179a) (w 0x53417d893d0ba2 0x1e6c31e85950b42 0x234c26784d10f1a 0x3c3f5861715de)) (q (w 0xb3c3f682b5133e 0xb3416481470392 0x1fb2007c0470fb6 0x1d0c687402b8cce) (w 0x1744595404791a6 0x14c7908fea8303 0x122415545e9933e 0x3eec7388c570116))) (q (q (w 0x1d0c2f487b51ff6 0x3c466869b11a6 0x122600780cf133e 0x2d5445e8e1f11b5) (w 0x15040f5825d1df6 0xac319800f133e 0x3fbc1e689808bd3 0x1d0c20e8e250fd2)) (q (w 0x1a0c46d81810fc6 0x1fac30b845b11a6 0x12243e985110bd2 0xac319899f0a82) (w 0x1ed47ff8ffa8913 0x7ac4698773087e 0x1a263f3800f133e 0x387c2bc87570a99)))) (q (q (q (w 0x2d5453d81870ac6 0x30b463381490286 0x17120c3c54104ba 0x173c3f48fef079a) (w 0x2cac0c087e30e86 0x15c430b845b11a6 0x1f4c28881870fd6 0x12243f385950d12)) (q (w 0x18cc007899f03d6 0x34c3e941878056 0x13fc28887e308b7 0x3c52244c00f0bd2) (w 0x6022f4c0cf036e 0xb742f487e91fd2 0x144418587aa8bd3 0x16840a685e90fa6))) (q (q (w 0x1e343cd8c490c7a 0x3c4c26184cf09a2 0x1fac30b8aef11a6 0x18cc4cf85410912) (w 0xc4c0e482b50056 0x61c16482cd028e 0x185c46b414d801e 0xc2e76581c98fd6)) (q (w 0xc4c0a687e70b2a 0xad416482cd028e 0x18cc007899f030e 0x3d1455e414d8056) (w 0x51c005804902da 0x2d5406780cb1782 0x44412e8efb1336 0x1267eb811b0f6a))))) (q (q (q (q (w 0xaac4d8802314a5 0xd647dd8e7118ae 0x31242f44187862a 0x2bbc78981470986) (w 0x61c15a82c9059a 0x150402487eb0c2e 0x44408d87b50c66 0x51a024cfd7062a)) (q (w 0xad416482cd0616 0x1243f385950d12 0x7ac0a68fd7062a 0xac319800f133e) (w 0x5940c78588801f 0x53616287ca8093 0x3f720c3c94303ed 0x234c3c688dd086a))) (q (q (w 0x1f1443b87fa8617 0x18cc2a0830b0996 0x17a64718a848913 0x1f52344cf3b0fa1) (w 0x2814795400f801e 0x271420b46d98a82 0x23742888e4e8eaf 0x3f847ef476f91b6)) (q (w 0x1fee46987430242 0x3daa43bc4350f6d 0x21da448c41d0832 0x389445ec8dd164e) (w 0x2a1246bc1210a82 0x23f63db8803042e 0x1f8c73f89711681 0x250e21f87b49217)))) (q (q (q (w 0x22f243bc87711f9 0x29ac3bb48fd8242 0x8ce09482330282 0x4a408780b112f1) (w 0x28124b2c00f1752 0x15043b788db1ad2 0x51c02181de8edf 0x9540b681650016)) (q (w 0x2ea405a82ad0562 0x15b40f5876e83bf 0x3c2a081df1c4a 0x77e4b281210cce) (w 0x11243b7cc7d0015 0x2d48018bfb153e 0x26ce4b288fc9337 0x2b4c225823b1215))) (q (q (w 0x389405a899b055a 0x26cc26187d30fb6 0x3c5d4854103be 0x1d5a0efc9650cce) (w 0x237420e8f6b1416 0x1b6609086670db2 0x8ec3ed8b4110ed 0x1d245008685055a)) (q (w 0x31cc7b585510e9e 0x199c36c80b5055a 0x2594090800f1752 0x23845a046d983be) (w 0x2b4c11d8c731ed2 0x1f6c71280b5055a 0x150436c84c30fa6 0x25940908667001e)))))) (q (q (q (q (q (w 0x2d044b884ea8db3 0x28143ed87d30fc6 0x2c7c11d844b08da 0x15bc05a8937055a) (w 0x25940ef86d911ae 0x1844333800f0a82 0x1b6605a810e83bf 0x4a436c8e250279)) (q (w 0x199c19b8541051e 0x21de0ef800f0aea 0x37ec7b585cf1879 0x3b9c2c283810016) (w 0x2d415682b1097e 0x130c3e987db1c4a 0x310c3338541117a 0x21dc090800f03be))) (q (q (w 0x2d44a087fa91af 0x235c2b988fd1c4a 0x199c007854110ee 0x10fc09e47fb83be) (w 0x21dc7e887ca90ef 0x8cc36c8fc51c4a 0xcdc2a0828f0252 0x1dac5008571001e)) (q (w 0x7ac3fd86670cc6 0x250c3f341df83be 0x28040ef81210efa 0x184433387fb0cc6) (w 0x2ea45d5810e83bf 0x2f62119c12d018a 0x2aaa3bec541140a 0x1df43ef80e70f4e)))) (q (q (q (w 0x18442a08a051c4a 0x2c0b68d6e8f4f 0x43c05a87a68ff7 0x8cc5d487fb01b6) (w 0x199c0ef800f025a 0x21de058810e8f4f 0x1504712877d0fbd 0xac405a89010c22)) (q (w 0x2c0b880db0086 0x8cc18f86670f4e 0x4b443b81eb1752 0x25ea0b8c00f03be) (w 0x77c096823390ee 0xcdc09e431f801e 0x4f630885411c4a 0x281448086111fe9))) (q (q (w 0x2c2ba80db0086 0x199c36c8e25027a 0x21dc2a0828f182e 0x3c096831f02e2) (w 0x30c005413d83be 0x31443b800f02e3 0x22f20efc00f0252 0x163218fc7db05a6)) (q (w 0xd5409e458d8c12 0x1504712831e8efb 0x4f40ef8121059e 0x77e3be800f0db2) (w 0x2dc218fc0d70015 0x1df600781df025a 0x1dc03e83a7005d 0xec6da822d074f))))) (q (q (q (q (w 0x21dc09e82cd0efa 0x4f600781df025a 0xff20efc19506a1 0x2d419541e983d2) (w 0xd460f587ba8657 0xb8a1fec2251345 0xb4c17042e385a6 0x1df6169892885c3)) (q (w 0x36f229dc53b1b01 0x14cc7e647a78a6e 0x235e29c8fc08f77 0x35ca470c5311639) (w 0x14b479048fd800e 0x24a65e08fd29217 0x2c6203dc39b00f5 0xcc44d0439b8666))) (q (q (w 0x84e08c8212926f 0x304a4a1c3311f4d 0xb4c76e45338a66 0x1b3e19886ce92cb) (w 0x2e8229ac5351db5 0x14c47604971864a 0x268629f8d869337 0x3dd24d9c2d3198d)) (q (w 0xb4c5df452f8a5e 0x2a561698e4093f3 0x3062467c53f119d 0x14b44cb4b1985a6) (w 0x265e2b6860a8a5b 0x3a6a58ec3331d89 0xc9c4874b3b85a6 0x2d561988f3e9683)))) (q (q (q (w 0x2db2298c5311e81 0xb4c7a94b6d8666 0xb9e16982e69737 0x26824cdc3351335) (w 0x14dc5dc49a1866a 0x97408682ac9743 0x375c4634bab86aa 0x31e444a4bb990da)) (q (w 0x92c58584550f9e 0x1f8471288bd0a9a 0x2eac09681110cce 0x4a409e80dd140a) (w 0x92a5dfc541001e 0x22f42e6896d0dce 0x1fec2a685710e86 0x199c1568e2505d6))) (q (q (w 0x36406a8a05177e 0x4a4088810d01ba 0x3c09e8bab025a 0x26e2125c3550a82) (w 0x92c09e800f10ee 0x37469389b88497 0xab412d86e7816a 0x3c1aa80b50562)) (q (w 0x2d4087824b027a 0x3b2a1aac00f0496 0xb3c1898ee1171e 0x97455e82ad1b6a) (w 0x4f412580b506aa 0x165465b400f801e 0x92e0a482a8827b 0xb3e20c89ff0835)))))))))) (q (q (q (q (q (q (w 0x21fc3e3843f1109 0xd562e888888627 0x206221fc00f0fc9 0x97c07148bd9d2a) (w 0x1f4a071c61309ee 0x2c0c3ea49ff8a0e 0x10fe334843e9607 0x36ea5c7c6690fc9)) (q (w 0x174476f893f127a 0x2efe215853a9757 0x1f5a0f3c1e70eed 0x33143c04bc1844e) (w 0x185c2e885650292 0x22d446347598eb2 0x5a473347819bfe 0x1efc09e884c916b))) (q (q (w 0x213209ec2d3109e 0x4f45f6c8490996 0x364446e413d85a6 0x722603c1111ed6) (w 0x1f5a0e4c7e70b2a 0x17444a94c13916a 0x212442687f50996 0x300a4a9c2d310a2)) (q (w 0x21343fa84cb0c2e 0xb4c664884910a6 0x2c9c3f2484985de 0x3066469878d1a2e) (w 0x205a639cf030fad 0x31e668a87c91f9e 0xeaa655c9ad0fad 0x10d41b283af059e)))) (q (q (q (w 0x16542f8857b083a 0x187c38242cf858a 0x213429387be875f 0x1d0c29387b4998f) (w 0x254c42a4d0191a6 0x2dec155495385a6 0x343e3b9823b1142 0x1f2a68ace7b0015)) (q (w 0x59c4dc4d17842e 0x2d44a482b11a4f 0x35ce745800a9293 0x37fa6bcce931031) (w 0x16542e88a1f1a1e 0x214442786170aca 0xdca50fc2d310a6 0x10743ab470b8e16))) (q (q (w 0x37fc6c185f11f62 0x1d6442747578b2a 0x1d66169885310a2 0xa9c04a8bd70af5) (w 0x9fc71582670292 0x343e57e885097af 0x10141c8861f0e11 0x29e45e7865b07ce)) (q (w 0x234468780150ba2 0x2d40a48d790af6 0x2f5c15682ab0136 0x1a8c34e849d0b2a) (w 0x1eb43ad88d30f36 0x14ac5ebc2ef0eb2 0xbbc3ac88d30f36 0x2da454e8b468a57))))) (q (q (q (q (w 0x50c7b1475988da 0x25040c48f289a1f 0x13da4a0cc6b1a9a 0xbfc1714c6b88da) (w 0x38142c682b29af3 0x300660083628b1b 0x2c7a6c0c2271e05 0x11b40718d8795aa)) (q (w 0x1ab4000815a81c7 0x343a0adc6a1049a 0x2ebc5a54d91859a 0xb4c09e8854975f) (w 0xbbc0cc82e0827b 0x142c028867a85c3 0x14bc08380a5013e 0x207c3e884c90f76))) (q (q (w 0x14be43d8855100e 0x51a1b9cbdb06e5 0x2fb442a47bb9f0e 0x2f6e280888490f7) (w 0x12fc3f58c6f0fd1 0x2ff42bb4bed816a 0x1fa457e85650136 0x2fb426187d50fd6)) (q (w 0x1a6c08884c30b2a 0xb4c3d6875b119a 0x15f25fec7e717db 0x112c1b286031542) (w 0x3a2a550c4bd097e 0x10fc3eb4c6f84b6 0x36d62888e72887f 0x36d26ddc11b0a4d)))) (q (q (q (w 0xd945a94db5822e 0x3c9c4a88e2c9b7b 0xb244dd4df786ae 0xbb2164c2cd06a6) (w 0x89c62a82ab03fa 0x3c3415642cd8446 0xd647938df704b6 0x3e1466442cd859a)) (q (w 0x10fc16482cd069a 0x48409e830a8593 0x287c42a42cd9c4a 0x36ec0a649bb85a6) (w 0x1744344414d8996 0x31473a4a1f912e 0x280450f814d0faa 0x26ec466866312b2))) (q (q (w 0x8ac1058669059a 0x37de3f082c9087e 0x22441698ff111b9 0x2c01287db1c4a) (w 0x37dc74381bd0cde 0x10fc1158669011a 0x287a6fbc5710592 0x198c4ac8a01029a)) (q (w 0x1ddc3ea89bb119a 0x82c15881fd021e 0x10fc115822306ae 0x1f846fb85710592) (w 0x23344ac814c9bef 0x19ba0a6c6631402 0x287c0a687d5018a 0xb344dd86631402)))))) (q (q (q (q (q (w 0xab415581fd0eee 0x82c33487e11bee 0xb2421f822b0446 0x1de4162414d8ae2) (w 0x17a444742cd8b2a 0x198c5008a1f059a 0x2dc5ba42cd9376 0x3a1c0de81fd0562)) (q (w 0x1de62b8820b059a 0xaac0fe87770599 0xb242b8814d0ef2 0x10fc11582230416) (w 0x213c3ab87be829b 0x1cbc50088cd05a6 0xb3626584ab0e5a 0xb3442a8f37143d))) (q (q (w 0x112c047847502ce 0x2d3c30982ab0136 0x1f844d682551e9a 0x10fc115820b0592) (w 0x223a166c56f029a 0x1d6c5008a85059e 0x8ac10587ad0cc6 0x22443ed82d30fda)) (q (w 0xb45ca84b70292 0x372415686130556 0xb344d682551a6a 0x8ac16486690ade) (w 0x53421f82270b56 0x89c1118bf4805b 0x19bc0628120859b 0x3fc0458cd6859f)))) (q (q (q (w 0x152c27c82cf18f2 0x183c448828b11ba 0x12ac256844b06ca 0x19a4466872f12b2) (w 0xd5c30882cf8136 0x51c0b382ad0456 0xb240a682cd0556 0x132c21f82270446)) (q (w 0x31942f8472d8fc2 0x280426284c90d12 0xb4c21a8ec3059e 0x1cb444988550fa2) (w 0xaac0b3814704d6 0xb243f082cd055a 0x8ac11183570416 0xb3e0a6843f044e))) (q (q (w 0x1a2620e8c7d1ed5 0x1d6c3f388a90af1 0x1a0c6dc872d8f5a 0x31f23abc7db05a6) (w 0x1d5a3bcc3d11ffa 0x1ddc2b186891fe2 0xaac005814903fa 0x1b641668dc91d16)) (q (w 0x8ac0a6802d059e 0xb2421f83570446 0x444265830a805b 0x1f447128526829b) (w 0x4444668959029a 0x53633487e10c22 0x5340888bfd0615 0xc2a0fec2c905a6))))) (q (q (w 0x38c40058ee70986 0x1f6c1698f2703fa 0xb41ac8111029a 0x2a820fec2c9087e) (w 0x38c415388970aca 0x130c773800b040e 0x7f444988990616 0x2c8c3d687830eb6)) (w 0x10fc79387db05a6 0xb41ac814d0222 0x1fd8592 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,869295339906777135),(12,6937391252185562137352696987500616),(15,126455515504777),(21,1581176),(22,5030607092461293141005893016232030),(25,569508638877730578199262527519),(35,62265435531205246685003808),(36,1040455771018895529),(61,60755865109067949080404113),(64,981863890114289745),(66,29319808793396580555415574),(94,117659959279767),(96,10551947470165694996494),(113,5030639288877096410459539196067996),(120,29319550543490297289408561),(144,85771571437601),(158,41210733378203053938252637999710208032),(159,222104838832168),(166,41210976781973578488165893720874164318),(173,282281158557949450902709796903),(175,788223404620783751),(183,8523413684433464967302),(184,87421711630470),(192,522476386956050494),(195,232751467506954641783738589198),(206,32340684347767820887670790),(214,6126025544605040431963892701560870),(228,8929260026116480417848),(233,47189460052425859839010432891090108445),(239,15637487750),(242,129206173704365),(243,1067482319471222954),(244,1941645),(248,3288653839),(254,337600321797875559982174052993710494064734),(257,96768768655403),(265,28412155107915186093342737),(269,96716463925153882192478225),(280,62871226953405925453602956),(281,100616052662429),(282,105564995960976),(283,8634112159971199967296),(293,828762948696719399),(294,34456378341592113233592338),(306,8929070911221921120426),(314,29319919509893120379977757),(316,940870701837821535947617566792),(317,126034796609696959604080660),(328,136355079987377),(354,111229809129357253850562576),(356,106115422937182),(361,516155),(362,968389932053233811),(364,136351858475181),(368,1414234198319259698),(369,172627352576050),(370,172627352576042),(371,1414189110826254383),(389,5030636814203176116227222199058464),(390,9150679564477508681926),(393,911198830801340127131095220271),(399,120407194681478),(401,13355924648408021327914),(405,968374537145278527),(406,981871590655582346),(407,100066162565254),(421,3948013095077820997649),(424,105562780344367),(426,128657893728352),(429,216059672625224),(441,25994783138088232987738118),(445,936862535504175239),(447,972895730502123655),(461,3209985700644520198175),(464,34760565381074805980643366),(467,6494010606653822566534),(468,1094502817254269129),(469,1008919575893114961),(471,1837535176273002568),(473,27506161805062804009533446),(480,6775141880085588885621298107613254),(491,8634067138824709456076),(501,27716730939),(505,129207784546474),(510,96218878451851),(539,29017319088589939268976656),(543,106115154427998),(548,123159598211216),(550,27506272503543844001349638),(553,544999883657510952),(557,14698373148),(563,12885418031),(571,8929282601847367581903),(579,1094493471136735379),(580,40213812356588035273852681751800299552),(585,7859263338288086687922),(586,65893947393870761792094364),(605,972895731106103367),(617,4427619445341766123592),(619,136903762043084),(622,8670987640872774353070),(632,1810527),(633,846779546028318867),(645,1837521980522823709),(647,14315218390085811142728),(649,29017651170518961222123548),(658,123160135155868),(659,12986944728738331623441),(661,329432215763831721607213961726132577091616),(662,126042102344531422933909563),(663,263423798193675654651641288030486932106554329954500640),(664,12987052816778924777545),(665,29319845686886377241960470),(666,827014676888993628745944915982),(669,12322888959833724805134),(682,8486430115490425069607),(710,4929197527577516890613366943694998),(718,13208413748962376736809),(730,940939005888312295069405642795),(740,8670987641972487217325),(747,1711431637256339501),(750,1058458625931321514),(753,13577348619989999321136),(756,111229661555396967526047792),(762,102814874419334),(768,1860050425496617010),(776,1523775),(787,1121529913046376658),(791,1103498469489172659),(796,13577348622738778431536),(803,75264598406563314047271062),(817,28454928446),(822,213856219643910),(823,100615985488010),(824,216055242899462),(825,218254266155014),(826,213308745809960),(827,34456525915544702910005266),(828,222652312666118),(829,224851335921670),(830,224853617901608),(831,1896072624640409638),(832,176478797561904),(833,3579091739247529934880),(834,3547451),(835,32342234076958386819817532),(836,1058425086598193233),(838,3514641),(840,3514653),(841,3383583),(845,3514655),(846,3547423),(847,19345063877848428003524636),(848,216057524879400),(849,28991799358),(850,213310893555784),(851,3187043),(852,105565331374143),(853,3186983),(855,162179173138438),(856,3350823),(857,3187015),(858,3186987),(860,17531121683048928624328710),(861,3350827),(862,11843088944889862635558),(863,20334755902),(864,3547439),(865,1117027413668823244),(867,3219787),(868,2332638055365613277248436169867286),(869,2213875031463086571542),(870,3449143),(871,31435871654542306642878486),(872,10588710352276196474902),(873,3547447),(874,4427475312559356477480),(875,1657383493254381585),(876,118209782218911),(877,3350841),(878,3383611),(879,3416379),(880,3984978645767349035055),(882,1711434386572542012),(883,73147945028910507017625746),(885,1288077325875019807),(891,3547457),(892,3468267139824309649430),(893,284752506234715910802440798214),(894,222656742391880),(895,27506272503542194532073478),(896,4464575988281746374704),(897,1414189110826229789),(898,224306009833544),(899,133056746512523),(900,25995004526041467670028294),(901,15052930516600733884422),(902,32039633624114613744893962),(903,396364600662482975),(906,1062225701984066208323351543830),(908,3481935),(909,3514703),(911,1558304301117038671),(912,3187027),(915,128108541313191),(917,3449175),(918,8486047263343684075558),(919,3514711),(921,1657384043413250121),(922,199018786078794),(923,2842911),(925,3514715),(927,1044962122311065775),(928,1824024375511933004),(933,3579078221850369851423),(934,73751411801024293963628692),(936,114363102478407),(940,601709891971112877298493800648),(941,3449191),(942,1414193508939948087),(943,1058466873409658961),(946,36271648864101102483046444),(947,3023211),(948,3416427),(949,3481963),(951,1058460275534086278),(952,3357676760020258635807),(954,481935743032721456),(955,129207784276138),(956,1058459723429658763),(957,12685009069),(958,11142315338119512449038),(960,4464634542775027302448),(961,3416435),(962,3449203),(963,297140974715045566830726447156),(965,1121531013698519208),(967,4464634542775094181944),(968,299616552193190518950048956448),(969,109412615340170),(971,100949254004974105169363023),(972,837771247530205330),(974,481936843349671996),(975,36574286174413573820260414),(979,12322906976431257542726),(980,13356541721272637874250),(981,4464630031478080127036),(982,28186492990),(983,74960263707529947862417439),(984,34760417753075723381891134),(985,128654538801323),(989,824257699600760977),(1016,783712101432008750),(1021,8523224525001234464906),(1028,100067236364351),(1033,119861130018911),(1040,423388948615282750),(1041,1117021365884239977),(1042,105564794503231),(1043,927837191353917486),(1044,963865988372881454),(1046,1008901983707070513),(1052,9150593984536427307062),(1060,40213690662141597588080241641909641248),(1073,6789226075725204021383),(1083,100616052662407),(1085,9150593984536695742522),(1096,108861315620945),(1101,1504255607157899334),(1102,14832836817),(1103,13893189833),(1104,3383655),(1105,2941249),(1106,2629919),(1107,1117019166458323040),(1108,15436030057),(1109,3468280653922062172192),(1110,113813212446865),(1111,232752374496471756036974493710),(1112,3449209),(1113,299616551602750575809202159648),(1114,9150625516330956480680),(1115,11806344084876599492625),(1116,1117015867454554321),(1117,1094503917638443206),(1118,8486430102296889712670),(1119,128106997817542),(1120,3383599),(1121,3088687),(1122,105565331505215),(1123,1693419988130259032),(1124,1035937327380496551),(1125,86445058993856280436924438),(1126,28723363902),(1127,355818457570467857),(1128,3468267126628559273998),(1129,27716730942),(1130,8670983144970466771151),(1131,12765628834200420605963),(1132,599232500034174211926862971030),(1133,3579091739248066805792),(1134,3579091737048506679328),(1135,7464226350998239388452944752468008),(1136,12987052816778052313120),(1137,1035907085978312785),(1138,711647912471961630),(1139,3481959),(1140,8523413693231168536710),(1141,1094475326778589318),(1142,4464634540025644253246),(1143,1058466873409683663),(1144,100615380738099),(1145,136355079921832),(1146,1117019716349132998),(1147,127008023109782),(1148,119311240388806),(1149,3383667),(1150,1099011909875818634),(1151,116562259992721),(1152,1035945575932575878),(1153,129205167055014),(1154,1058448729051619463),(1155,91277699689437103546294314),(1156,1094477526137757846),(1157,1585320401255530513),(1158,1094478076094898346),(1159,11806208975238511058976),(1160,4464634535077439062072),(1161,10588710347877613125646),(1162,512536496183657339023245180950),(1163,10738720915),(1164,113812943978641),(1165,1035927981598785670),(1166,101167351095319),(1167,108205613165563492789141574),(1168,11812519982),(1169,1117026313418776754),(1170,106393515870362343802937424),(1171,1040440377856114857),(1172,6641625096034969722911),(1173,1008911880251637793),(1174,29319698112943136233275424),(1175,1044962120431952007),(1176,1094477525801844870),(1177,123708951281809),(1178,123705729663121),(1179,3800452647788931833870),(1180,1441187618846343216),(1181,136355885252793),(1182,1711434386102509621),(1183,1657391190573965353),(1184,9150675058678522634447),(1185,4464535439940503592992),(1186,837771247731761298),(1187,2629947),(1188,7932942225442484772927),(1189,123708011438230),(1190,220455571390504),(1191,232752374644045708626650906638),(1192,842269349062525062),(1193,5030617005351741765745649406935072),(1194,1835103),(1195,11806208974139200765984),(1196,3514721),(1197,1967626492090138453476072975892512),(1198,10588867999156358742048),(1199,3121473),(1200,32342270965928638678302749),(1201,990912328639307915),(1202,747786514375139103323181146126),(1203,14698127494),(1204,102814874484870),(1205,12550643846),(1206,3383643),(1207,2892123),(1208,4464535439940503601184),(1209,2580767),(1210,86320656105530),(1211,3121499),(1212,87421711696006),(1213,10671595654),(1214,32947176566072373462532136),(1215,1013431426891784399),(1216,1040449725382910154),(1217,986406530055225478),(1218,1094495120471548102),(1219,119861130412127),(1220,3481903),(1221,235228254575038016285747322894),(1222,123709286916303),(1223,117661569892447),(1224,120407194747014),(1225,14698143878),(1226,235228254575074050580727201814),(1227,1099011915513651410),(1228,2810143),(1229,29319845682374531277381654),(1230,2547999),(1231,10603716655),(1232,355810211233259542),(1233,96768768712843),(1234,1040432131183337622),(1235,2892119),(1236,3416445),(1237,9150593972441799458873),(1238,106114953126063),(1239,968389932254576791),(1240,103366643826827),(1241,51681073520682),(1242,986407080079573139),(1243,102815008637062),(1244,12550660230),(1246,1062978718233223343),(1247,133048088453219),(1248,12013617286),(1249,102816619585650),(1250,986402131471908998),(1251,126451555590243),(1252,91276814245717717129936913),(1253,11476811910),(1254,842273747645841542),(1255,1094504467595583658),(1256,3383631),(1257,1967626492089843368627883596832785),(1258,3416411),(1259,1094503917571162290),(1260,257522661258232982507863982102),(1261,2744607),(1262,1044962120432017583),(1263,127005875364010),(1264,8486484121853924925523),(1265,3468280653921256734749),(1266,8486340029205837258813),(1267,123702105399360),(1268,8929206021953145167936),(1269,1053928081825734717),(1270,1612355193964904486),(1271,1117005967889727583),(1272,8633787858466026315806),(1273,8929278060856559296542),(1274,8634085096041432768608),(1275,102816149790859),(1276,940939013525358918276846411805),(1277,972895731307430035),(1278,9150679559526753444023),(1279,10469744731),(1280,3481969),(1281,423374103060545568),(1282,123159933321309),(1283,15906513068),(1284,3383659),(1285,127007553347719),(1286,481936842544365616),(1287,8634058125027915120778),(1288,3039553),(1289,7933032288087505436807),(1290,14056711752231344865312),(1291,35062243262501873290510368),(1292,8486484158686758821927),(1293,4464580491881910616120),(1294,3121515),(1296,968361341193633926),(1297,118208171532426),(1298,120410952958111),(1299,4464634542775094444088),(1300,118210050646167),(1301,118210050654367),(1302,98967926169768),(1303,19647332235251280664461344),(1304,19647332235251281067130912),(1305,101716906614956),(1306,842274847224881318),(1307,17833685210871661313736710),(1308,1918659564040838266886),(1309,129204025663563),(1310,1116979576859156510),(1311,1612380482732572742),(1312,9150639008432972570679),(1313,114363102060679),(1314,1666398390298755122),(1315,1053944579131490442),(1316,136352327213111),(1317,19647332235251280530194464),(1318,9150639005139001606187),(1319,164380478373928),(1320,599232499111764944048062873734),(1321,10134569094),(1322,13208332681418425950255),(1323,3121467),(1324,1711431637323751453),(1325,15772434571),(1326,129207314800838),(1327,96718529974004236018909216),(1328,1693419987257720888),(1329,13356230930567218946146),(1330,11744403495),(1331,8265006138965477286032),(1332,7084261359569871495198),(1333,102266259734699),(1334,109411541598346),(1335,11409891374),(1336,3948026603128125538351),(1337,34457559077345613054541842),(1338,10603978839),(1339,7416487435123968778406),(1340,208914390679612),(1341,1117026313418735794),(1342,8302003222551797006486),(1343,8486470663288824971398),(1344,14161100934),(1345,1013428127551529110),(1346,202317320814640),(1347,1878064824006098994),(1348,127008023109834),(1349,123709890977992),(1350,864776894657568827),(1351,11812593803),(1352,118211594215559),(1353,995413729243398294),(1354,3468280652271989293085),(1355,986404880519880904),(1356,864790646137094288),(1357,3579091737048439570464),(1358,123709622509772),(1359,968389382498336903),(1361,136352328261805),(1362,1013428127350177942),(1363,8154433776310325674119),(1364,7969961829225159319755),(1365,13960339595),(1366,129204361674891),(1367,1914089222441615402),(1368,1035929630799093894),(1369,69519986937908557633470598),(1370,8486326530506415587462),(1371,14631419999),(1372,136355885252797),(1373,1117012568180719711),(1374,1094477526070509718),(1375,100617260679225),(1376,14630510679),(1377,123709286916241),(1378,14362984543),(1379,14631485535),(1380,126447528566823),(1381,1558295504352436253),(1382,963886330949066886),(1383,977398780709625990),(1384,3023201),(1385,1094495120471548054),(1386,133605831188693),(1387,1058466322915647686),(1388,118211594494102),(1389,6715398548333900587023),(1390,968374535333232778),(1391,118209782145162),(1392,136355885293748),(1393,93468152569905),(1394,1094498968359362743),(1395,124807925784691),(1396,12765628835850292445263),(1397,1058472370632253579),(1398,134702725243050),(1399,4464630031477811691576),(1400,12322888965331752706122),(1401,3948017612972844769342),(1402,436899197137535038),(1403,127007620407462),(1404,11806208975238510936093),(1405,936858134638633100),(1406,10551960980964577107990),(1407,828762948495466634),(1408,64987548258139110620332170),(1409,86871888756769),(1410,1040449725517127830),(1411,190222021910602),(1412,1013413832088191132),(1413,3579082731499056414752),(1414,32039412254177976394006534),(1415,1657391190574112809),(1416,1099011914909311159),(1417,134156727762995),(1418,436899197540089888),(1419,133604757151925),(1420,11585654290203432943675),(1421,1657384043480358991),(1422,11437373169657520111647),(1423,1117026313418997970),(1424,32643948901414845911793696),(1425,27918057534),(1426,8670987639222433071242),(1427,3579091737047298474013),(1428,120410483581133),(1429,522476936711864382),(1430,226507180834876),(1431,32644391623271515362295840),(1432,1094503917571113162),(1433,8966176068551625236614),(1434,56221766037669437796352171),(1435,51681073520690),(1436,51681006338090),(1437,11437499272096421175318),(1438,118761685926023),(1439,118211393175687),(1440,1441187618644942880),(1441,116009685147786),(1442,15975159621249294188566),(1443,8486475169637500305608),(1444,118211594469465),(1445,8486331036855090659496),(1446,12416573609),(1447,133605831123122),(1448,136901614297260),(1449,1612355193965133894),(1450,11437526291494759424041),(1451,950360688727310483),(1452,896316943107408007),(1453,1040455771153162409),(1454,1121529913046130869),(1455,73450914556265487358607560),(1456,73450914551754191149842636),(1457,1040455772629491847),(1458,129206576603341),(1459,1058469621718966472),(1460,1058469622188753101),(1461,981897982156300423),(1462,11437373169657520209951),(1463,69521536631065378811396296),(1464,100616052662410),(1465,8707921672962785788108),(1466,98416425255046),(1467,1040450275608510671),(1468,7969961829223145488518),(1469,1612380482799722594),(1470,10551893428619433992209),(1471,95667175825457),(1472,136355885326525),(1473,10551947470165694996502),(1474,15089828482505968271366),(1475,1842020078430904330),(1476,224854490456104),(1477,102815008702598),(1478,26297235985448724523532298),(1479,1581152),(1480,23287545918),(1481,233653469315120),(1482,119861331779735),(1483,199026839216202),(1484,9003105606939157643476),(1485,11585037196439035723823),(1486,4206335084793312657414),(1487,4206317070394803175430),(1488,104576326562183575608295430),(1489,126039482614137331198419004),(1490,119859250954375),(1491,264944558653512676857186967592),(1492,1094475876803010707),(1493,63145794622822810432645099556249657388),(1494,1040449724778430602),(1495,8486331036855090684078),(1496,990912328639324365),(1497,1094492920239800467),(1498,1040449725516931207),(1499,423372451981025302),(1500,113647956303847989959131214),(1501,4280068013498871275549),(1502,3468280653922062237728),(1503,12322888959833657188366),(1504,106114751733806),(1505,129207784677578),(1506,129207784538314),(1507,27506272508047443628711954),(1508,1058466873409667279),(1509,936862532685258887),(1510,490938543704014888),(1511,481942341042176062),(1512,202317321011280),(1513,1058470171944542412),(1514,118761684885527),(1515,2698708711537309463406296774460478072139005984),(1516,436899747296043070),(1517,9150566911255912357917),(1518,12766097270135124099163),(1519,13873608934620693921833),(1520,208914994782300),(1521,4908912642396202648349303235002568),(1522,1666456664482406450),(1523,9187573052624927908041),(1524,9150679564477508780242),(1525,103375480398456633684475911),(1526,40213893488710490835576838642192818235),(1527,1094504467595583690),(1528,12322848430735546228806),(1529,1012735900909727103666564030482),(1531,116008611299462),(1532,222108463186019),(1533,9150593985088197378198),(1535,1630361895557636173),(1536,8523368657785053659340),(1537,35062427833525951571165213),(1538,1711434386572664924),(1539,4543789651820408528051851391385662),(1540,127008761258150),(1541,136355885162676),(1542,73450951463264434129682638),(1543,1040450275608019079),(1544,968390481809039495),(1545,9150625516330956423214),(1546,15200409884801068564512),(1547,101167351980179),(1548,4908912644207377345079157436432416),(1549,1441218405574598697),(1550,1845914700889494800027447644577810),(1551,1094498968963268755),(1552,940931148386984615847521665084),(1553,1058470170937868475),(1554,202317119627341),(1555,202317119479885),(1556,8929264583050610270409),(1557,111838699131638170830815314),(1558,1094477526137757862),(1559,968361341193699466),(1560,121510733349021),(1561,32038784929753889262092294),(1562,32038452888361113923944458),(1563,1040450275608092807),(1564,972895730300870791),(1565,55497418992198156086805039802011418694),(1566,32644576221327636767703069),(1567,8560329705972183711912),(1568,8929061901822569136274),(1569,8929264565456209174663),(1570,12618090908207934595091),(1571,1121523315976560841),(1572,1040450275608289415),(1573,11806208975238712459296),(1574,1441187618846277664),(1575,18438258805648117498970122),(1576,4280162592940142247998),(1577,127006881423459),(1578,842273747646120104),(1579,8523238036351483216022),(1580,1058459725442982058),(1581,8006855317920656318642),(1582,130306826453197),(1583,1657383493724545103),(1584,1121529911972421813),(1585,1914087023150121030),(1587,73450729886136926427529384),(1588,819742003734659211),(1589,1094495670428688586),(1590,1058462474557808840),(1591,968376736571383955),(1592,118211460325511),(1593,127005875372078),(1594,12986944727637142249489),(1595,1121523865060548665),(1596,1008893188419747873),(1597,8929206035155875651785),(1598,129206576603275),(1599,1040445877025063113),(1600,59485062437019035034756677438475403335),(1601,224854490382385),(1602,10551929453568162258958),(1603,34456489031063754745643026),(1604,14698373254),(1605,13960339531),(1606,1121529913046393045),(1607,129206509478033),(1608,1058460275534569670),(1609,1094493471136465043),(1610,127008023118031),(1611,13893157003),(1612,86441553801713007995387935),(1613,13893156939),(1614,121510196502728),(1615,1666430276136091730),(1616,127007486197895),(1617,1040455772629557383),(1618,1044962121035858055),(1619,1044962121035997319),(1620,1089990971155439762),(1621,106114953125934),(1622,127008023109779),(1623,1117019716349272262),(1624,130306356682952),(1625,299610809426571919645968105504),(1626,3837359667078278545440),(1627,31435650401717404901310481),(1628,114363102470279),(1629,12618090910408166268950),(1630,12618090910408166268998),(1631,1657391190238691376),(1632,299616249371295672151908483104),(1633,8966090515553747280019),(1634,101167352037427),(1635,871577494365643498212014112800),(1636,106115557187752),(1637,8375664079363223412871),(1638,972895730904776839),(1639,32038674276311596202786826),(1640,1094503917571096746),(1641,106114617491601),(1642,70730204169238078947467402),(1644,1711427238203187229),(1645,3468267135425726201894),(1646,118211392749703),(1647,544995485342662708),(1648,11806461178467313950752),(1649,114859759193963849717293088),(1650,292766414593671200),(1651,8671010157771131052167),(1652,123709890822301),(1653,68010231737541454230691894),(1654,233662126358576),(1655,133605831155925),(1656,869298644012302493),(1657,106115557032093),(1658,1094503917571219669),(1659,931005871872574004112749420622),(1660,32039412254177976394047494),(1661,109413152407687),(1662,120960977551507),(1663,1044962122311000233),(1664,5313099194075158396960),(1665,1094478076094881962),(1666,71032730812578761746538634),(1667,1121529913046163637),(1668,7708187195749282681807231766986832),(1669,1040437628540108969),(1670,103366643761299),(1671,8929061902373466005673),(1672,1040448076048335047),(1673,11745443879),(1674,56524071293056340049674378),(1675,1035907085977919535),(1676,127008761233447),(1677,1896072624640639014),(1678,1116979028579778650),(1679,203966655561808),(1680,181972664418344),(1681,1013431426757615773),(1682,972895730300936330),(1683,842273747377643679),(1684,8966135548799832473746),(1685,1053962173465280650),(1686,130304208887976),(1687,128655344132262),(1688,69521315270132641979064454),(1689,1094498968963571890),(1690,1094498968963571893),(1691,50179614501320403205255507223513284614),(1692,73450582456316567458594962),(1693,3947963555482121273361),(1694,1040432681274695830),(1695,118211392823431),(1696,7933036814229268979851),(1697,118208238706823),(1698,11806208973588706598929),(1699,968391031765778567),(1700,1040450824424702118),(1701,828762948898177171),(1702,1040455773166624934),(1703,1612398074918617126),(1704,69823804979453883109982342),(1705,13651113095330943262802),(1706,11437499272096421175334),(1707,119311441748175),(1708,1044962121573064870),(1709,128107534688406),(1710,118207567044679),(1711,1040450275608436886),(1712,1040455769877831815),(1713,117659959222411),(1714,13892198475),(1715,17833574512392270791196678),(1716,8670987648569691291822),(1717,896317493198635143),(1718,1072111691360620170398830813226),(1719,828762947891486858),(1720,8486511180284925698087),(1721,7932928714643803816070),(1722,1414162722278776874),(1723,1040450824827379878),(1724,172627285393437),(1725,1035947225669755014),(1726,13651113095330943262770),(1727,927828394320977935),(1728,1040437629077020841),(1729,1657381842778980369),(1730,3468267134875634810894),(1731,1117026313419071698),(1732,65893541155619141151342624),(1733,12214329391),(1734,12617969311018801094687),(1735,1008892084880941117),(1736,8929093428670369226921),(1737,14630527069),(1738,12986944728738331623453),(1739,9664471121),(1740,1504255607157899278),(1741,423374103060561962),(1742,7600923336362504347663),(1743,1035945575932059782),(1744,963879732268687506),(1745,1094503917571063974),(1746,8486466149785069477952),(1747,1094503917638443174),(1748,102816753819818),(1749,101716571013289),(1750,127008760971335),(1751,100616455241875),(1752,837765749569536138),(1753,1008893736698773562),(1754,299616249703467684161726439453),(1755,6862999539571422969994),(1757,12986944728738331615249),(1758,1612398076126617698),(1759,73450730012249808406995078),(1760,12886327359),(1761,851283145991192733),(1762,102816351117478),(1763,842273747377504391),(1764,968374537145409671),(1765,100617059385479),(1766,101716906614955),(1767,128648968003659),(1768,981884786002575423),(1769,102816552321087),(1770,119857237205085),(1771,1089984367642452046),(1772,1089950282781990928),(1773,1117026313419038930),(1774,8486321992267675230262),(1775,10603716663),(1776,12215107647),(1777,1058470170803527855),(1778,842274846889312426),(1779,981890284097585215),(1780,121510666248348),(1781,134156727574675),(1782,128653464543262),(1783,7969961829223346978962),(1784,127005405601927),(1785,96768768680071),(1786,842272098177376402),(1788,96768768532615),(1790,1585320401323024416),(1791,1657391190574424112),(1792,13577348633185682464815),(1793,136355079987368),(1794,15638143161),(1795,13355929156955920621615),(1796,981871586695684126),(1797,1094503917571219657),(1798,1121523315976298665),(1799,74961924229792541808378024),(1800,614089292400864661346956189867),(1801,65894353330339971014918343),(1802,65893319794685856442474518),(1803,129207314809039),(1804,990912328101871750),(1805,123708951314577),(1806,123709890879627),(1807,136354474958935),(1808,100616455315603),(1809,134706416476340),(1810,136354475982937),(1811,7932924208295196156042),(1812,1117012564825276509),(1814,106114617524385),(1815,1843264),(1816,129204428857483),(1817,15637799081),(1818,1693419988130259000),(1819,70730646931632093517660294),(1820,927841585306673206),(1821,240188780772735502077600727071),(1822,12214345791),(1825,23575750664013640577925126),(1826,73146875099735434166681735),(1827,91819959640199),(1828,32946327979816186408239144),(1829,128105185665196),(1830,13208386729564038815782),(1832,108202698242195238399959087),(1833,224308023345251),(1834,129205167063215),(1835,69521204589668203077222534),(1836,8707921672960638042284),(1837,1094475325906346131),(1838,199018786078762),(1839,1099011914909573335),(1840,8486466158037581258886),(1841,96768768491654),(1842,14462490573459618586630),(1843,1117019716348870822),(1844,824256599485046922),(1845,1117020814585675944),(1846,1094495120471548039),(1847,828762948562706591),(1850,6789226074074862731402),(1851,896317493198766215),(1852,1094477526137757831),(1853,6899911046515666509959),(1854,194070983606320),(1856,8634121186418619629703),(1857,842270998598623371),(1858,1878064824006230066),(1859,129207784317098),(1860,711647909250457630),(1861,968375087236792467),(1862,1040432681274720431),(1863,73448811005867911578894396),(1864,1612355193965133862),(1867,930967483828784874551069016104),(1868,8523364137141049614495),(1870,12215124031),(1871,87971601662086),(1872,8523368657784717525126),(1873,1843320),(1874,2039903),(1875,1917037),(1876,100061396852759),(1877,8265123242997524987979),(1878,102266795712559),(1879,117659958239255),(1880,8633913996085943459883),(1881,118761685925911),(1882,113260301639771),(1883,1878060425422651434),(1884,79167991570447),(1885,896331460223056617204886634603),(1886,9150620988537844391975),(1887,1094495120404390089),(1889,28454928443),(1891,869298093987987513),(1892,1094498966815842487),(1894,1445703312832987167),(1895,136355885293753),(1896,73450914497709894297575559),(1897,11806208975238779494432),(1898,6899911046515666370695),(1899,93694038682141518159069203),(1900,1099011912090706067),(1903,1630361895557357615),(1905,1099011913835569335),(1906,972895731106341011),(1907,118761685672083),(1910,222657614946376),(1911,36272091640008664647409713),(1912,1094498968963342483),(1913,134702725243019),(1914,98967926202513),(1915,224306882388040),(1916,1058470171944239243),(1918,6863017558368784269427),(1919,222109000056931),(1920,4464639043075850993704),(1921,127005875372207),(1922,50180425800181033961131493015947657256),(1923,1117019716348993711),(1924,10847144907794660253719),(1925,1117019716348928166),(1927,1842038771873669164),(1931,114861530212022954393804848),(1932,113652604392406126262943792),(1933,13208413748962376736815),(1934,869295894964731965),(1935,1914089222441812010),(1937,1504313882482171918),(1938,74961924229800240000458918),(1939,100617126535303),(1942,9187573052624927580329),(1943,481939042507120682),(1944,13208337187768711716937),(1945,1657381842779119633),(1946,8966135553199758000274),(1948,1751930493697449994),(1950,29319919523412165397839901),(1953,1711431636585504828),(1955,8195009592078595304595239553302568),(1956,1823983689688825871),(1957,7416131598520563695692),(1958,9150679559526484951190),(1959,73450914551752541345202310),(1960,129207784521867),(1963,4243233078744483061802),(1964,13651108587333000773682),(1965,34760565381074806249078826),(1966,103916131229862),(1967,423374103060537376),(1968,86441553765684210439553055),(1970,1089956879851757596),(1971,1117012562409168989),(1972,106393515834324199324500000),(1973,113259362132049),(1974,927827290380312637),(1975,108202661326189092844003375),(1976,1058458625931436205),(1979,1121523314097201318),(1980,1103503417291497651),(1981,96218878656657),(1982,102816082665617),(1983,136351656190009),(1984,117659959279639),(1985,708130115142863273691581767702),(1987,100617059377297),(1988,3468280653922062164000),(1989,9150404794861318774800),(1990,7600923328665922953231),(1991,981863890114289680),(1992,98412599410747),(1993,8929264565456276480169),(1994,28413114361131615270469663),(1995,8043744286519219970071),(1996,3579091738697572794400),(1998,119857371906183),(1999,1062978719843836077),(2000,3579087224651779645480),(2001,1116978477548445757),(2002,119859250970759),(2005,13577871057889283022895),(2006,128658095792295),(2007,517965638221127735),(2008,128656685768782),(2009,9150512902143969075257),(2010,111829881506892948957519927),(2011,1053962166686457949),(2012,792721505079361617),(2013,869295894763380881),(2014,7084252339176946802719),(2015,7084252339178893434944),(2017,108203104088588605979025455),(2019,9150639005135377129515),(2020,7600896314764337471503),(2021,4908912641791702827025147188592790),(2025,105559626096671),(2026,86867928686625),(2028,86871888371745),(2033,1116978477548707933),(2034,927827291655610446),(2035,113252852031503),(2038,13825220689),(2039,12987435622747385593888),(2040,86871083065377),(2042,927794855727005758),(2043,14020579451587936239676),(2045,7121285486749087408273),(2049,69521167673662056447795350),(2050,1040450275608486038),(2051,1058470170803527819),(2052,4464575988282283245624),(2053,1040450825364340943),(2055,58337644440377225378537505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546947,get4 s2546947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c4298db50fe9 0x1062166ce251832 0x130c24780471172 0x15ec1b284bf0982) (w 0xa9c30887ad0eb6 0x165416682070292 0x4b43ea87af0066 0x19a411d81fd0266)) (q (w 0xb41ac8111087e 0x2fb418540338592 0xb4c164814d0222 0x22647ab889683fb) (w 0x1f9c102819903fa 0x3a2c0058e310fb6 0xd6421f8f27029a 0x53601982c9005a))) (q (q (w 0x1844466869b1195 0x534099812d0faa 0xb2401982ad0136 0x51a019c02d06b2) (w 0x389446e41339346 0x21543e882d3086a 0x105c0228204829b 0xb3620e8f6b03fb)) (q (w 0x954103815d0265 0xcc793825f0016 0x237a099c43f005a 0x1d244ec87911402) (w 0x331c10f8595086a 0xb4c09e884f0f7e 0x2454603413d8996 0x19a409e84cb0222)))) (q (q (q (w 0xb41ac81110592 0xaac0a482ad0136 0x19a40a687e10266 0xb41ac81110592) (w 0x158c6998e14827b 0x87e308872d0faa 0x215440f80851a39 0x4dc00582cd043e)) (q (w 0x52409e8e8b016a 0x4cc15682ab0136 0x10fc79382c90cd2 0xcc01683590222) (w 0x2c1fe81468267 0x2ea09bc25f04aa 0x57409b82ad0116 0xcc099812d040e))) (q (q (w 0x10fc0168f2706b2 0x4f47458e62827b 0x4cc103815d026e 0x10fc0168f270066) (w 0xce6798848805b 0x19a40198cf30911 0x33cc29741339b22 0x23343a1830b0d36)) (q (w 0x215473783eb05a6 0x4ce6c8834d0266 0x4cc7378cf318f1 0xd3416486691b22) (w 0x2142099c43f005a 0x3b642e8800b1c62 0x1e4450086150bd6 0x331c2ca84350e92))))) (q (q (q (q (w 0x3c9c169884f0f7e 0x1f8426582c91a02 0x10fc016834d0266 0xb24334814d0cd2) (w 0xb41a68e6f1fe2 0x3343e94133887e 0x38c428887e30016 0x365c5eb86830e96)) (q (w 0x1b6479387d50fce 0x4cc3ed82d3069e 0x10fc164802d069a 0x1a0c6798fe2826f) (w 0xb4c09b87d1086a 0xb2421f8d910fb6 0xb243084137805a 0x53612f8e8a827b))) (q (q (w 0x4dc0a68f271cc5 0x10fc016834d0266 0xd3c09986d91fe2 0xf47dc4133805a) (w 0xe3209bc20511ba 0x8143bd841900f6 0x1ec679804680f7 0x132c01988dd083a)) (q (w 0xb243348d910fda 0x10fc016834d1e4e 0x254a019c7e10266 0x51c102831b037a) (w 0xd34177866907fa 0x51c18e87f4843f 0x3b6430a82891806 0xbbc169821f0016)))) (q (q (q (w 0xd34103815d1e4e 0xa246788046843f 0x2c20e8ed900f6 0x3c9c1a7813711ba) (w 0x132c1a6820702ba 0x1f84265821f0fc2 0xb2401681330066 0x51a019c7ed087e)) (q (w 0x11e745827f0ef6 0x14aa03dce310016 0x574793807b0592 0xb41a68033040e) (w 0x6647ab407b887e 0x4de7188205112e 0x9fc0a3831d0f5d 0x4dc0058e8b0476))) (q (q (w 0x224c44c8855103e 0x1b6479382c900f6 0xcc103815d069e 0x1ee21f802d069a) (w 0x2c102803d074d 0x57403d814d007b 0x3c9c1a78033040e 0x4cc21f802d069a)) (q (w 0x1ee1fe900e8067 0xc747b288ed1001 0x45c3ed82d3201e 0xb41a68e6f0faa) (w 0x10fc1648d910066 0x4de3f687e10996 0x3b641448cf11fb1 0x87c03d800a843f)))))) (q (q (q (q (q (w 0x4dc737820702ba 0x10fc016834d1e4e 0xf2019c0330266 0x574793834f008e) (w 0x4cc019834d040e 0xb65c7843f005a 0x9542b98aad0015 0x3c0c69e808d135a)) (q (w 0x10fc0b48f070556 0x360c6ec4033805a 0x15443a48a010f22 0xf465b87d0807b) (w 0x105c3a388b119ee 0x22442a8859311e6 0x38943f089dd19ce 0x310c05b80251fe2))) (q (q (w 0x360416486690066 0x9542b9822b0416 0xaac7818d3d135a 0xb421f81691e0e) (w 0x17fc3c18b228067 0x223444582d30c2e 0x26b412a8033109a 0x3c1c781823b0ac6)) (q (w 0x19a401681690556 0x722016c2c9087e 0xb415a82c90c22 0x248c2b1872c8067) (w 0x10fc10381490542 0x4f4019802d06a6 0xf605789b48067 0x3c0a019c0330fd9)))) (q (q (q (w 0xb421f803306a6 0x3f4c7ea880e805b 0x1f5419487dc8067 0x9745598abc808f) (w 0x305c5588e2080f7 0xb42a0866a8267 0xf4462c8204826f 0xf3467e413d837a)) (q (w 0xacc04a8c408393 0x36406787ee843f 0xa8635e834684ff 0xb2616182c11c91) (w 0x1f4a166cfbd101d 0x2e0c3f142cf818a 0xc760de8ef88617 0x216a1a6c4650c1d))) (q (q (w 0x4743f7434f9f7e 0x2042166c2cd0246 0x20621a9c857023a 0x215a1d3c85f023a) (w 0xff6430885b15d2 0xe2a21fc2f30cf9 0xe2e04d84bf1e96 0x2402244c25f183d)) (q (w 0x130c759452b879a 0xd7c2478e568a5f 0x11547ac46bd88f2 0x1af635e8a7e8e5b) (w 0x1fa210dc2c30435 0x38c23a3c7df15e6 0x2a3a4c1bd1d0e 0xe442bd40838106))))) (q (q (q (q (w 0x1e4604f8a388eaf 0x37023d7c05f00b2 0x2545ab48499292 0x214e6d28856812b) (w 0x184a44cc5110fed 0x13da45cc0910126 0x4943da48cb89f2 0x206c38f8810824b)) (q (w 0x245640a8e0911bf 0x92a4a4cad50a45 0x116437d424b856a 0xd1447882e28df7) (w 0x28ba371c6f50dc6 0x4bc43b48f18cc2 0x4ac087495392aa 0x25540738fa51347))) (q (q (w 0x2e6a4dac007000a 0x1bb415986dd0476 0x198415083470292 0x14f443c42a18346) (w 0x14fc43449bb9036 0x25524ecceb5102a 0x157c70b4a1f8cd2 0xbd43e94a2f92aa)) (q (w 0x2b8c3f487db0542 0x25544a580dd0fba 0x1451781c70fae 0x43c095811112a6) (w 0x25540588ac501ba 0x36c40c58238838f 0x140b38e75040e 0x25544a58953000e)))) (q (q (q (w 0x71e0e380b101ba 0x1f5c3ed81a319c9 0x1f82150cb7f0fd2 0x71e0e38a2f94ea) (w 0x18c24fec9fd1cf1 0x39b469a8e5f09aa 0x29d60e38ea512aa 0x2552550c3c30829)) (q (w 0x10e45504ab3953a 0xe0c25f89551566 0x291a550c1c7016e 0x118c6084ae382ce) (w 0x255454e8b3d097e 0x174410a878095d3 0x1f5429f886f1bae 0x206429f886c8f03))) (q (q (w 0x38bc261878096af 0x3f2c59e4b9b92aa 0x3a944f780b71736 0x1f7a5cdc82716ae) (w 0x39145cd4bd78a7e 0x71c05b80071542 0x1f725cdc56f14ea 0x255441386690f02)) (q (w 0x35f23c0cb5713de 0x2fb640e881b147a 0x21bc4388dd71af9 0x1e3447d8bed0a7e) (w 0xac411d82b514c2 0x130c3c081671b92 0x2d5c75289ef016e 0x18f429f8dd68f03))))))) (q (q (q (q (q (q (w 0x1bc447d88b117da 0x27bc2ca8b410dda 0x2b0c0698b028a7f 0x145c1b081110ac2) (w 0x14fc717487192aa 0x28d45ab8955104e 0x8ec12882b510e2 0x12fc01382b30562)) (q (w 0x2e6c5508ae90f02 0x29d40e380b71d4a 0x13d420a453f8ade 0x2a7c08784bf0ab6) (w 0x71c05b89550706 0x59c06e8c40882b 0x43a2adc0b7000e 0x2dc4aa87818aba))) (q (q (w 0x9c25f4871838e 0x37462088711543 0x71c05b80070a7e 0x1f5229fc56f14ea) (w 0x1fc4660487197ae 0x15cc2c847f1905e 0x5b45da838708da 0x2ba229fc1c70a7e)) (q (w 0x20be4aa846d16d2 0x2ba426ec3c909b9 0x2dc29f882f0ae2 0x263420b4a75838e) (w 0x17725ebc9551737 0x2dc1568e7b05d6 0xacc17587768bbb 0x230c0fa47779ee2)))) (q (q (q (w 0x36a426181990c82 0x17740a384bf056a 0x1ddc0a48163004e 0x3dc450f87dd042a) (w 0x2d5c4f788270b2a 0x2ba41b083c917ae 0x15c4752866114ea 0x71c05b853f105e)) (q (w 0x31040dd83f28bbb 0x1c2ee816715d2 0x2dc29f882f0ae2 0xbdc47845dd838e) (w 0x15c6ec47778fb6 0x1fc45dc863f03f2 0x1bc445886ed1182 0x1fc65bf86610692))) (q (q (w 0x21cc41880571315 0xab415a87f10fa2 0x130c08887770476 0x310425f8149021e) (w 0x2da406e80c911b2 0x287c3ee8b7f15d2 0x17744a984150ab6 0x20bc752800712aa)) (q (w 0x10560e380b70a7e 0x5041578c5704cd 0x13642d78e050286 0x5b462483870b1e) (w 0x2dc29f882f082a 0x3a940038955038e 0x304220acac7038f 0x2a7459e84bf08ca))))) (q (q (q (q (w 0x14e43f1453f92aa 0x27f44da45398faa 0x105405b81c71d4a 0x2dc0e389b48ab7) (w 0x14dc43645dd882a 0x71c55b453790fe 0x156e2b7855a8eef 0x1c6a38479153d)) (q (w 0x105405b8ab70fe3 0x2f5a2adc55b038e 0x14fc3bb8361078a 0x14fe2ad8415016e) (w 0x28046ff85cf0b8d 0xad417583490de6 0x34146b782b316fe 0x177437387dd0222))) (q (q (w 0x14dc4a5810f12a6 0x15c43f88abb13b2 0x2554330855b0a7e 0x71c7528007000a) (w 0x291229bc415016e 0x3814157453f9422 0xabe6a686090b1e 0xabc4ec858d0ff5)) (q (w 0xe1c0b680b7000a 0x255462484d508f2 0x14dc5da8007038e 0x2dd460f41c7882a) (w 0x15bc0e38d9f0016 0x19944758f4c855f 0x15bc0e389551b3e 0x71c00542af855e)))) (q (q (q (w 0xabe1578ac4882b 0xabe15781c70a55 0x263a295c0db0cdd 0xabe0e382af1326) (w 0x13dc28a8665163d 0x12240e38955138a 0x344071453788da 0x11b457289550cca)) (q (w 0x2d40e384890016 0x11b40e3853714fe 0x5142f085ca81c7 0x1043078ea50c62) (w 0x2c1e984f70a2a 0x2da454e81c7090e 0x11b44aa80e30ade 0x3eac3ee4537855e))) (q (q (w 0x2d5c4aa86690b96 0x8243eb455b86ee 0x22843b9855b0b1b 0xa8c32889ef16a6) (w 0x158c29b8607054e 0x2d5c1d4804106ca 0x13dc28a836306ee 0x71c243800b07a6)) (q (w 0x2a7425e80b5130a 0x2554071856f16d2 0xd0a071c2af08da 0x1bdc3b9878d1e32) (w 0x14e2157c7611142 0xea60718ac7016a 0x29f228ac0e30a71 0x14de21c898d08ca)))))) (q (q (q (q (q (w 0x184a2adc4d51275 0x2a2eec25f08e2 0x2b1c2ee87619556 0x25523bbc1c701c6) (w 0xea408787770abe 0x156c30747778a2a 0x97c23884871752 0x14dc332876f12aa)) (q (w 0x71c4aa87770ade 0x14540718ac70752 0x29f2071c0e3156e 0x2d2216aca8305aa) (w 0x354c31d83650896 0x228447d88b116a6 0x16542b2879b0f42 0x118c55484f68753))) (q (q (w 0xb522adc98d0a2b 0x145c559476f8786 0xf453f876f19fa 0x255420a80af08de) (w 0x105629c8a2f038e 0x25544b184631735 0x145e20a83cf145e 0x25521d4c3a91809)) (q (w 0x105628b84151c3a 0x21c228bc3cb09ed 0x185c1d44415882a 0x105620a85388753) (w 0x1f5a3b7c2050fad 0x1d9c2f547779a26 0x347c6a947678b72 0x71c4c947a18ba2)))) (q (q (q (w 0x2b1c417c415104f 0x24c3c084bc9063 0x71c00580b512aa 0x105a3c0c831082a) (w 0x43c460c0430abe 0x255441880b50f02 0x35745304781882a 0x1bb445085950af6)) (q (w 0x1af2378c6f11162 0x261c05a8a7f0126 0x38c20a882f0f02 0x12c427b40e3838e) (w 0x1e060578d30882b 0x7e2417caab1c31 0x209c5174831842a 0x2b7c5d948a1958e))) (q (q (w 0x38a461c5730016 0x21c446cc8a1192a 0x145e28b83d691d7 0x23aa478c2150bd9) (w 0x236646c8ab7104e 0x23ae1eb83d309ed 0x85c744853d0f89 0x15cc1e88a88842f)) (q (w 0x2a7475086651282 0x255446c8439038e 0x14f651780e310e2 0x263454e846516ed) (w 0x21c421c80e30f8b 0x254e29e895511b2 0x1dcc41482171509 0x16e42c98a0913ba))))) (q (q (q (q (w 0x174424485630ece 0x26ec00583b10822 0x11a446a896309ee 0x254c409898d12fe) (w 0x255443884410a7a 0x236420e80e3038e 0x85e55b8827038f 0x85c21c83811549)) (q (w 0x23640718955016a 0x2d6c7c940e3838e 0x38e07188a0838f 0x196a10bc6610d91) (w 0x1802208c661142a 0x18fc5b4878d0896 0x14f64aa84c3153a 0x12f447d844b1489))) (q (q (w 0x85c1a2809b0dda 0xbdc29e85610222 0x185c4aa8661048e 0x28442fe4217857a) (w 0x18060dd87d68a7b 0x24e231fcbb107ad 0x14fe15e82470a7e 0x1f62364c3c31539)) (q (w 0x54c4ca4767857a 0x22c16a4813857a 0x20bc1e189550016 0x28bc4388aab18e2) (w 0x10e4559855a904f 0x28bc4aa8871104e 0xe1400545398a72 0x14e627885388ab7)))) (q (q (q (w 0x2f0a413c97f12a9 0x20a656a8b1f193a 0x54c10a82af0af1 0x21c615e85950cc2) (w 0x1bcc21582211725 0x22cc1a28dd71bb2 0x47c3da48a18cc2 0x2366511810e9167)) (q (w 0x2a47dc0db0a72 0x77402649539a86 0x14e2026c5cb07fe 0x2adc4aa855d11f6) (w 0x1f740718f7e83bb 0x185c2084985943e 0x1fa43f585d10612 0x10ac34049878222))) (q (q (w 0x261c0868ad28d03 0x25542b0812b0fa6 0x261450f87dd0a72 0x261e4aa8a8b03ba) (w 0x1f4457c82210d01 0x444095812f100e 0x14e44aa86610ac2 0x26145458a1f0fba)) (q (w 0x25544c38873112e 0x3ccc6ec468183ba 0x228420886351bae 0x255429c812f0222) (w 0x36c1e4804c8823 0x43425e404d8a72 0x1341b148a18a72 0x1bcc50084110b9e)))))))) (q (q (q (q (q (q (q (w 0x2614330830915f2 0x118c097812b0222 0x255429c85611142 0x77450f87dd0d02) (w 0x85c06e87f48823 0x287c3ee8411100a 0x14e409580e30fb2 0x77434089550ac2)) (q (w 0x25542b088a108da 0x85e4aa8a8b03ba 0xd8c3798ced0099 0x118c57c82210856) (w 0x4bc45088070fa2 0x19842b081110256 0x287c3ee853912aa 0x85c4398a8b130a))) (q (q (w 0x2adc0ee89550d02 0xd8423483d6809b 0x1360268ac483bb 0x1bc210bc34b0f95) (w 0x220a208c8130136 0x185c6ec88950696 0x165451346819eca 0xc2440188010ba2)) (q (w 0x1bc63308681142e 0x85e43f82171001 0x38c3eb8d410015 0xd442088b40900b) (w 0x1f7407187d902a6 0x324a208c9550cd2 0x220e29c8813815a 0x1f742088217111d)))) (q (q (q (w 0x2924097812b0222 0x19a407185390fb2 0x201a208c955192a 0x1044442889712c2) (w 0x1f74441880506a2 0x4bc09581110cd2 0x25542ae8c710a72 0x141c3784411809a)) (q (w 0x1bdc45b87b68de3 0x18f43c787950612 0x85c2ca85d10d02 0x85e4aa86690fba) (w 0x85c40186f11101 0x85e4aa86690fba 0x225c403834b0fa1 0x32542088217110a))) (q (q (w 0x444095812f1492 0x38c29c87d9009a 0x85e4aa86690fba 0x85c1a5c4f10ac1) (w 0x22cc3e9441192aa 0x43c25a88f88d03 0x10444aa84d50a72 0x2a10bc217009a)) (q (w 0x2b416a44119106 0x2d9425ac53912aa 0x85c63e8c710016 0x2a5c4174217809a) (w 0x2a2c2b088a108c6 0x1346388955042e 0x1b2420a84128de3 0x255410b8a8b0de2))))) (q (q (q (q (w 0x282c0054217809a 0x37452382a0882b 0x35c0058419004e 0x4440978417079a) (w 0x255406d86690fba 0x13410b87e11582 0x2f2c00542a18a72 0x14e406d82a101ae)) (q (w 0x85c3f08ac1009a 0x1f841bb8418809b 0x85e55b8ac1009a 0x264a086c10d0a71) (w 0x14e41ae810d15d2 0x13641a5804d042e 0x436562804d12aa 0x1e403f81e3009d))) (q (q (w 0x1fe1848a78809f 0x36c06b8cb90015 0x14e4086804d042e 0x4361c18c38809b) (w 0x1c0c41941e38a72 0x1f3210bc8410fe6 0x1fc42842a19e66 0xbdc3ed434b8fea)) (q (w 0x136752804c8d93 0x255402684390f89 0x104406c8d288de3 0x11940f1853901c6) (w 0x10e44c68a9d096a 0x1bc42b7804d12aa 0x138c3d04411956e 0x1fac2ca86170752)))) (q (q (q (w 0x1fb43f387e30fd2 0x1342b98941083a 0x1f721d4cab70822 0xea43f04411943e) (w 0x1f4a1d4cea51582 0x1bdc1a384b58612 0x10743308a850efe 0x246a271c221009a)) (q (w 0x2a2c31f46618372 0x1344aa8ebf08da 0x14fc3ed478f8752 0x38c3ec87b50442) (w 0x201c08f8d3a8a7f 0x14fc44b87d110aa 0x2b0c3f580dd0192 0x13c431f844b08c6))) (q (q (w 0x13420e853912aa 0x1046208878f0752 0x1452278c8270099 0x10f421c8363153a) (w 0x1044278804d12aa 0x2b144aa86650752 0x1f4c08f84e28823 0x255422080c90f6a)) (q (w 0x10443f48539009a 0xea650f87dd0752 0x10460d0819b146d 0x14e44aa855f11f5) (w 0x138e55b8ac5009a 0x158c3f688710fcd 0x2c09e87d714b6 0x15643ec888303c6)))))) (q (q (q (q (q (w 0xea4026895501c6 0x138c50f87dd0de2 0x2352071c9550cca 0x1f845608b6708d2) (w 0x138c21e83a901c6 0x296a071c04d12aa 0xea41e88a890ae2 0x15642af81e31d3e)) (q (w 0x1f8402689550a72 0x78e07184e31582 0x2c278c38514b9 0x15c454580db19fa) (w 0x38c0f183cd17a6 0x10f421c83a90a72 0x136026895509c6 0x1f5a071c3f70b89))) (q (q (w 0x292441a41e393be 0x138e0d187e88753 0x27542758a791101 0x1eda28ac04d1352) (w 0x206a29cc119022a 0x14fe40a881115e6 0x1f9231fc04d09d5 0x18c49b46f19fe2)) (q (w 0xd4e1a9886a8f1f 0x1e56444811d10c1 0x1f923d0c11d10b5 0xb4c62547c58066) (w 0x1e863d08814900b 0x1c7a413c7951035 0x1345c8482f92da 0x205408a87fc90e3)))) (q (q (q (w 0x233439d871e9107 0x228602682d3112b 0x3a3a459c0b316e9 0x22de02682d31f22) (w 0x15b41fc8ad50a51 0x13450148fb981a 0xd741af852292ab 0x49609287e492c3)) (q (w 0x1c7a4c2c2f7116d 0x54c6c247378e6e 0x1e8443e4987809a 0x15b41fc89488f43) (w 0x1a4c7b04949981a 0x2df24c5c7d70dda 0x2576026842912ba 0x18fa4c7c5631b0d))) (q (q (w 0x2741ca84cf14e6 0x1d2c58a8f9913aa 0x1341698b23176e 0x215c17b8ff6932b) (w 0x1c7c17b8860936b 0xb4c59189d5116e 0x228443049bb809a 0x26a44dd89b4938b)) (q (w 0x13427c82d31646 0x1a1e02686869377 0x1f8a4ecc1190f69 0xbfc45b49bb9376) (w 0x280e33489ba93df 0x204c0948d4312f1 0xd6477389449423 0x44408d87c30456))))) (q (q (q (q (w 0xb7424e8837132a 0x5a44d68200932b 0x1f5c0cc899504aa 0x158c2b78e071e5e) (w 0x18fc225860b0c1e 0xbbc30a8a111022 0x21bc4398ff71656 0x27542f9886b1f62)) (q (w 0xb4c59189a90ed2 0x22843f4460b809a 0x13e450185250c16 0x18d45e7460b9376) (w 0x1342138bd90302 0x2204334887d1143 0x26ec3058869110a 0x1fda305c2d309f2))) (q (q (w 0x265627c89ef130a 0x1345f48bdd1661 0x280e27c88b69377 0x2c7c1b2856316a5) (w 0x18fc42f844b0972 0x148450182f71376 0x182c27c89950a3e 0x1eb43ad8b2313aa)) (q (w 0x21924cac04d05a6 0x261627c8995130a 0x133c5e6865517bd 0x109c5ec85311636) (w 0x215c42f885d0b2a 0x1e3445b82f705f6 0x233446989590ee6 0x37f2298c04d05a6)))) (q (q (q (w 0x14c43f648b78e8a 0x182c27c89851292 0x112c27545318cd2 0x25844c2c4f9168e) (w 0x14c44a48b2313aa 0x14c602682d30c16 0x1f8a305cb17028d 0x3a9c32f45318a62)) (q (w 0x2c8c4d489c505ee 0x26a44da804d05a6 0x13416984f91646 0x23ec6748948932b) (w 0x2656298899517ce 0xb4c59189d51309 0x14c44ca866512c2 0x112c31f4985809a))) (q (q (w 0x317c1b28c52932b 0x282450087a70b72 0x109c3cd87a313a2 0x1e8e1db8a790ba2) (w 0x1c7a3ccc08d0f31 0xfaa4bbca7912ee 0x1b7c29643eb809a 0x14c433389848a5b)) (q (w 0x37243eb45318fc6 0x26d608a87d2930b 0x2f624ddc5530a61 0x1f9426182d309f2) (w 0x14c629889bb0fbe 0x1cd24ddc42710d1 0x3fd43f249c5876e 0x28462ca8f329407))))))) (q (q (q (q (q (q (w 0x215c40881190f85 0x287e0268fee942b 0x21743ff8115102d 0x23430942cd859a) (w 0x412513c4bd1a52 0x2042368c04d0da2 0x2dc1bf4a2f884e 0x29860de87d686ff)) (q (w 0xd6253ac2150685 0x8c0b74a7d85b2 0x2a5e1be8c09097e 0x2d4c40c4a9f8ada) (w 0x2aa67bf8348954b 0x2ace439871f112d 0x33ac376897112da 0x13427c8f7f0692))) (q (q (w 0x215c44a8860956f 0x26d43ea4895809a 0x158c4e249b58fba 0x2b065048b1f1577) (w 0xd2c343879b0896 0x21443fa88450612 0x3dfc5de434b908e 0x1e744304ac5809a)) (q (w 0x3e8a3cec04d158a 0x2b160268ceb1286 0x8541a38ba30ddd 0x25dc4304ac7809a) (w 0x26e24bbcac710ae 0x3adc5914ac7986e 0xc2440183b70ba2 0x1f5c10281991eda)))) (q (q (q (w 0x1e7455b8ac50416 0x13427c8dd3112a 0x3a0c7ae8b088f3b 0x25da44ac9b102d2) (w 0xbbc44a87d7104a 0x312412e800b1362 0x14a4563879d090e 0x155c27c85310696)) (q (w 0x2a44ac5250aa6 0x27f45888a7b1de6 0x2d1c238879d04ba 0x14a46f488950ade) (w 0x155c27c85310696 0x26d23cec5250aa6 0x14942ab879d1456 0xd2e27c85310696))) (q (q (w 0x2bcc3b486150f51 0x1e761db8b230302 0x21144e28a1d00fd 0x1ea642388510fea) (w 0x37ba44ac5570a49 0x2343d48ee3158e 0x2a4c5a3860f0ac6 0x124424d8ad509aa)) (q (w 0x14c427c834b06c2 0x1f6a1a5c5251bd2 0x12445b747a98a62 0x2af4550807a92ef) (w 0x172c0df895280f7 0x14a41fc83f101aa 0xd4435f81f692a7 0x3dc40cc82311afe))))) (q (q (q (q (w 0x1f5c1fd83f50b96 0x1ea44de8825112a 0x25dc29483f907e2 0xd2c6f4852511f6) (w 0x25dc3d48953009a 0x37a4292834b11f6 0x3b4a118c7e3112a 0x1343ce434b864e)) (q (w 0x149433482308a53 0x1afe78d87e68463 0x1e763fc8acb1021 0x20963e581530f79) (w 0x367442f89871069 0x19941184895933e 0x10a44e942318a4a 0x23ee7728dee8a4b))) (q (q (w 0x1d0a4a9cdf9181d 0x10a42a78977905e 0x1342924429809a 0x206c21487b88a4b) (w 0x2a8c0dc8de48853 0xacc61680af0016 0x267e12e81691b92 0x257408387370f99)) (q (w 0x275448a4737809a 0x2af248ac04d1646 0x17d24aec16d016e 0x22224e9c90d0082) (w 0x1e3c40b4a1d95e6 0x1e3e0268887107a 0x3c02323cb950c8d 0x1e6c4e28659161e)))) (q (q (q (w 0x1ce44b68a010ed6 0xedc34384e7060e 0x3002550c04d0ba2 0x2ade28f85211a46) (w 0x1dcc3cd8d0918bd 0x17443b68a0912b2 0x2712562c04d084e 0x2adc4268ac5131e)) (q (w 0x211442a8aa10896 0x15d427c884710a2 0x20860268820931f 0x3004550c44b09f2) (w 0x267c2ab85531ba6 0x2a8228fc5210a3e 0x33c4614557918a 0x2adc1be855712ba))) (q (q (w 0x33a22abc51f19d2 0x155c28f8d23152e 0x2c445c089d28a3f 0x147e2ab851f12ba) (w 0x155e4d08915102d 0x137a461c5291111 0x147c3354915892e 0x147e2988231131e)) (q (w 0x1dcc6fe833f1509 0x109c3b68a0912b2 0x2a1441787728edb 0x1cd42b487551906) (w 0x1e8c21383030eda 0x2144422884d076e 0x25aa417c575108e 0x169c3a6498f967a)))))) (q (q (q (q (q (w 0x24bc07b81af0c96 0x3f44b582ed070e 0x20bc4c786090c0a 0x3de27c85f30cca) (w 0x25ac302c387125d 0x199441780f70c92 0x16ea07bc4f90be6 0x10a23a6c86f1f62)) (q (w 0x3dda39bc7e50e6e 0x5ac2c8498f82c2 0x3dc4b5899f870e 0x14c42f984f9105e) (w 0x3de118851f0cca 0x854213876d0ee9 0x211442687d7138a 0x24c23b6c84710a2))) (q (q (w 0x17d23bac2ed019e 0x33c0e141b5836a 0x1db459e8775036a 0x8c433280f70ac6) (w 0x6d628f84f90a62 0x1cda0e1c3230fd1 0x3d403c892b1afe 0x271440d45f589f2)) (q (w 0x1f5c2fa87de8e6f 0x130446280b3003a 0xfec4b5838712ba 0x1db40da84d7113a) (w 0x147c33280f70ac6 0x6d627c85310462 0x1a740838429102d 0x1e439e892b1afe)))) (q (q (q (w 0x13427c80f509d6 0x30dc607801d0fbe 0x1532214c8c50fae 0xedc2dc83550066) (w 0x25b43b587430fd2 0x13406384eb0e72 0x257421484c30fbe 0x148c1fa83fb12d6)) (q (w 0x1db40da844b0922 0x147c33280f70ac6 0x3f427c85310462 0x85465a41b58462) (w 0x10a64b587da87f7 0x141c38d250b21 0x231450144298852 0x1cf64e984c30beb))) (q (q (w 0x13e439e895d0be9 0x2b922fac4c30cca 0x17d2323c25d0c8e 0x6d43ed842901fa) (w 0x8c4298851f01ee 0x3ab429440f78fc6 0x6d642388510fae 0x1aec00580310351)) (q (w 0x2c7c4cf875508e2 0x158c2b481cd15aa 0x1e8c56287350b7a 0x215442683b70ba2) (w 0x17cc27c884710a2 0x16ba214c1eb0aea 0xe1c0b5858f1c66 0x10a6334842912d6))))) (q (q (q (q (w 0x21343eb800f0369 0x10a44b581b5809a 0x13e4298866912c2 0x3fc228fc23101ee) (w 0x26c00e855700f2 0x25845538c0f07ea 0x3ec48a84f91186 0x3d63ef896101ea)) (q (w 0x1f5a07dc9151679 0x6d44ae880901ea 0x6d406384f90a62 0x8c433489610852) (w 0x147c27c853101ee 0x6d60cc820481eb 0x158c2d785bb044e 0x25ac0b5899f1d02))) (q (q (w 0x3c6e888a08853 0x21f456284291056 0x22142e8866912c2 0x3d4434884b1102) (w 0x3dc118853109f2 0x46c292400f809a 0x3dc333800e81eb 0x21343348844801f)) (q (w 0x28046ff8c5f0672 0x165457984e70e72 0x213c1db85d10d0e 0x13e4423885110aa) (w 0x37843a340f7809a 0x31c2b7896b13fa 0x8c429884f901ee 0x15bc56a8b1f0896)))) (q (q (q (w 0x199407bc7e3001e 0x10a635485288673 0x130c2148bd91111 0x1aa457944298d52) (w 0x1e54213874a89cf 0x112c50e853f09ce 0x31c3548429168e 0x1f6c19c87df12c2)) (q (w 0x13e4118800f0a62 0x372407e89d28673 0x2dc4b4442984ba 0x15bc2ee842900f6) (w 0x3dc3ed83390c8e 0x3c2b785310462 0x3e3f180f70cce 0x341207bc20b0409))) (q (q (w 0x33c1768b3d0c12 0x2a7407e81bb12d6 0x3f600782310a42 0xce61fc83f11379) (w 0x10a62488497168d 0x25844a483390a46 0x3f63d4800f01fa 0x15b44148d23153d)) (q (w 0x139e2ca8f18892f 0x21b47d98c21042a 0x1dcc3768b231352 0x147e02688d30f1a) (w 0x207c75e80631061 0x158c35f452590e6 0x8c406783d51786 0x1343d6875b001e))))))))) (q (q (q (q (q (q (q (q (w 0x3c6419e81068a53 0x202c610859500c6 0x147c10a8529107e 0xe3c29087a909f2) (w 0x2c8c4d487d719d2 0x1dcc37688cd0d36 0x3f424b88d30f1a 0x14940268231001e)) (q (w 0x125c33189890fae 0x134118800f01fa 0x2f0c06783d48a3f 0x279c0a985790ac6) (w 0x31c28f885f106a 0x14843d487ad0eb6 0x1f5c118800f092e 0x19a402680fd118a))) (q (q (w 0x33a41bf896a892f 0x1ea411884971a46 0x13ac22580fa86ff 0x275402684f912d6) (w 0x13406388091646 0x8c43d4837f12c2 0x137c03d40fb81fa 0xfc42e581bf15be)) (q (w 0x2584214852307f2 0xdfc07d800f1292 0x199403dc7a901fa 0x155410a8cda81f7) (w 0x4740c340fd809a 0x8543c787d500c6 0x1f5c063889501fa 0x172c0268199118a)))) (q (q (q (w 0xfe411887a90672 0x2524214852307e2 0x199c07d8961001e 0x372400540fd80f6) (w 0x2d4456f8908830f 0x172c3d48f71037e 0x10a429183f907e2 0x3ec4a4896100f6)) (q (w 0x3e3f180fd001e 0x1f7203dc04d0f59 0x27433d40fb864a 0x8c6026894281fb) (w 0x1ee219cc1111455 0xd221bfc7ef023e 0x47440f40f781ee 0x13446943f1911a))) (q (q (w 0x125e020890c87f3 0x2f8a1bfc53906fd 0x10a60078b470852 0x30a226fcdd710e5) (w 0x1b92275cce91a46 0xaca28fc2e314ae 0x8ec51845219c4e 0x5a469e82b3056a)) (q (w 0x41602681048a47 0x129a084c04d0211 0x1342a844a7809a 0x14a6026854c8a4b) (w 0x42a083c04d020d 0x134276410b809a 0x13a602684e889db 0x152a298c04d0a9d))))) (q (q (q (q (w 0x1342564539809a 0x12be02684ae895b 0x13ba255c04d0955 0x13425444ef809a) (w 0x102e026840a8953 0x1022206c04d0819 0x1342074409809a 0x14fe026894e881f)) (q (w 0x22ba2a5c04d11a1 0x1344f1454d809a 0x154602688da8a9f 0x149a2aac04d12b5) (w 0x1345774527809a 0x17760268afc8aaf 0x2eea2fac04d0df1 0x1344884647809a))) (q (q (w 0x1aee026879e8d53 0x2c8a351c04d0d45 0x13446646bf809a 0x198e02686628dcb) (w 0x2fca1e0c04d0781 0x13459c46f9809a 0x1cf60268bb68e73 0x2fc23a3c04d13f1)) (q (w 0x13461e474b809a 0x1dd60268c3a8edb 0x237200cc04d0031 0x1346cd478f809a) (w 0x9d602682748f2b 0xe823cfc04d179d 0x13462843a1809a 0x1ea60268a948f47)))) (q (q (q (w 0x23b2341c04d0d05 0x13459547ad809a 0x1eae02687aa9013 0x3a3a414c04d166d) (w 0x1344b8482b809a 0x20c60268ec2905f 0x16d244ac04d1e5d 0x13453845b5809a)) (q (w 0x22be0268a0c9143 0x22aa461c04d1ebd 0x1345d148ab809a 0x23360268d08918b) (w 0x3d6a468c04d1e79 0x13466d48d3809a 0x23760268e3a91b7 0x3e62476c04d126d))) (q (q (w 0x1344d94911809a 0x84e0268212922b 0x3e2249bc04d1f29 0x1347d74943809a) (w 0x253e02690089293 0x36520c0c04d0301 0x1347b4495b809a 0x25860268a1a92bb)) (q (w 0xb24b4c04d164d 0x13409b402d809a 0xff602683fc826f 0x32ca4b8c04d1535) (w 0x13438049b3809a 0x274e0268f828e03 0x10a2026c04d1b75 0x1cbc25644299516)))))) (q (q (q (q (q (w 0x279e1b587e693c7 0x10644fcc0271ced 0x1e2e3c58b989407 0x213a4ccc999095d) (w 0x1f8a506c80105fe 0x1e7250dc4af08aa 0x1e76433886908aa 0x14d61db853510f1)) (q (w 0x14d443f853b10e9 0xec427445358816 0x28ae02a8108943b 0x28c60dd84950b99) (w 0x1032275c51909d5 0x82c6394a5786ca 0x3a2a538c3470696 0x2bc4fd425384a6))) (q (q (w 0x14c41f685ee93f7 0xfb621687430ee6 0x103254ac0b71999 0x13f42984a9780c6) (w 0xa0c7114a9b883e 0x16b2141c2ad097a 0x244c0844a9f9ab6 0x1400480ba9227)) (q (w 0x1a4c3a185249543 0x7d2553c9d3084e 0x1a740834ab782ee 0x2ade55b8f04958b) (w 0xd0a141c2830ca1 0x19e409f82b705e2 0x52c0a8819b0342 0x1bdc36081f903ee)))) (q (q (q (w 0x256429c419b864a 0x3fa563c4cb0dca 0x1a74351406f80de 0x172a56fc10b1597) (w 0x1e6c61043f787ee 0xbdc35183f90dee 0x26a435f4ae985a6 0x250e193894295df)) (q (w 0xd2a57ec1a30e71 0x8542aa4b0f8612 0xe8c1ce8ad68aab 0x2b5e4ea84ee8747) (w 0x2732588cdcb0175 0x2c5e15882ad02ce 0x1642591c6450c1d 0x5ac4dc4b2782d2))) (q (q (w 0x39e437382b09657 0x374a373c0b301aa 0x11544104b378db2 0x2d2620e84089673) (w 0x1c725abc45509dd 0x147304b5b958a 0x8043eb4b65838a 0x75c0e782e496cf)) (q (w 0xea67bf83a896df 0x1f5a5c8c73f0fad 0x276c5be4b939206 0x2d6c20549db8816) (w 0x2df61fc8c1496b7 0x20ca5cac053020d 0x25964b2884f11da 0x12ba5cdc4550c7d))))) (q (q (q (q (w 0xfe43764ba388aa 0x21725d9c3451763 0x14c2092c121024a 0x6ec07b4bb589f2) (w 0x2ede500866281ef 0x215a5dcc30319bd 0x8842f74bbb9f66 0x2df45008638977b)) (q (w 0x141c4f746398cc6 0x2f0e110882e93df 0x3dea462c5071189 0x1cbc2574bcb8366) (w 0x42c252840e979f 0x8545be44a58e36 0x2a1e54386be97af 0x1dc25eecad70d7d))) (q (q (w 0x42a3b8c455076e 0x101c2574bdf80c6 0x19ba203c4ef0216 0x2abc3314be381b2) (w 0x2f9e27f8528955f 0x318207ac3b701e9 0x88c1024a819502 0x1dac3314223835e)) (q (w 0x17441fc8b2c97db 0x10641e18d10965b 0x14c25f8c8ff082e 0x9bc33b4bf3886a) (w 0x2ff6213852497eb 0x1b5a600c16b0411 0x1c6c37246d78442 0x2abe1db8aae9807)))) (q (q (q (w 0xff23d9c7b305d9 0xedc27749e993d2 0x2104606c455180f 0x2072608c83b106e) (w 0x204440a881b181a 0x3056577865e981b 0x217a60cc3df0779 0x67c51c4c1f96a6)) (q (w 0x41c17280350022 0x1b7c372869b0e7a 0x1c1251cc2d30d7e 0x276a614c4c50992) (w 0x300c3cb49db80aa 0x30ee28886828f2f 0x47e08f82f51155 0x1b92323c6170c8d))) (q (q (w 0x30524f1c36b13c6 0x185c4044c1585ee 0x312e37f84a6987b 0x153a628c0470d7d) (w 0x220c42d4c53822a 0x315e28388029107 0x20522dfcbed0b7d 0x2fb665e84ad1f2e)) (q (w 0x316642a82bd1089 0x31960238b7d101d 0x1a8a016c6670059 0x185c2ff4b45968a) (w 0x32ce1238738993b 0x35e265ac21503e9 0x11fc230497392e6 0x1892230c4ad095e))))))) (q (q (q (q (q (q (w 0xbdc60a865b0916 0x1a8a23fc3f90f36 0xbc433a4625958a 0x28dc39e8f3905c6) (w 0x173265bc6a30d0a 0x32da65cc3d1037a 0xbcc15d805b00c2 0x1bb41a383490c4a)) (q (w 0xf347a84cc187f2 0x3336376834a998f 0x366252bca57097d 0x60c4814cd780c6) (w 0x2afa0c1c1bb040a 0x16543674abf98aa 0x1be03a806e8d9f 0x248266dc53110f9))) (q (q (w 0x1ea672c20b042a 0x109c4574ce79a36 0x308e2b88c2299d7 0x3d0a4fac9f5110d) (w 0x2042676c34712be 0x2a1262fc81b18be 0xcc39e4cf1842a 0x26c3f287d5008e)) (q (w 0xce01689cd0162 0x2e8a679cded0bd9 0xfbc1fb4ba386d6 0x33de5db85f087ef) (w 0x822019c6650065 0x119c3724d018372 0x21741aa88f09a13 0x344606c803291e3)))) (q (q (q (w 0x344e3fc8b0f10ad 0x204440b83fb101d 0x1a4c666885c87f7 0xfea553c9d3154e) (w 0x215a1fdc8171c12 0x111a4cdc99b1286 0x382440b43f787ee 0x205410a8cec888f)) (q (w 0x33360238817101e 0x33b6023809b0e79 0x203c3f783091999 0x344433380cf19da) (w 0xd8447586650c2a 0xcc1288e230c5e 0xb32317c25d1ef2 0xa9c68048eb819e))) (q (q (w 0x15544074ccd8066 0x21aa2aac047102e 0x11c2aa899b154e 0x266e27f88688aab) (w 0x3fd4553cd8f10b9 0x33c50282cd0aaa 0x11c332809b01c2 0x15563eb84c30cce)) (q (w 0x199401988eb0c5d 0x34443338ccd0fae 0x33b67b583aa8c5f 0x1e4105841d0be1) (w 0xeac2f84d0180ee 0x4e468083511bfa 0x1bb43a18d1303be 0x41434c86931402))))) (q (q (q (q (w 0xec0678a0507f6 0x26c2c988eb01c2 0x1f5c3328033000a 0x34443338047199a) (w 0xfec2aa865087f7 0x333468880330546 0x85473e42a38c5e 0x111c34143fb8a62)) (q (w 0x203c1fd881a8aab 0x1dcc47843fb902e 0x29e2317c3f90d06 0x107455548f195de) (w 0x18be2c980470c5e 0x340607080cf1409 0x199c3eb86650c5e 0x15c42bf841a8c5f))) (q (q (w 0x97431783d1200e 0x33341518d110066 0x163c1c080ba8c5f 0x9741e890070ae2) (w 0xcc00282a704b6 0x18be3178d110546 0x340420e873d07f5 0x1f5c31780471556)) (q (w 0xa8c3338665199a 0x23ac04d80331a22 0x344401986670cca 0x27cc7428c508067) (w 0x1f2a151c81d1032 0x84e42f88190426 0x1cf2060cacb0181 0x13fc07a43fb85a6)))) (q (q (q (w 0x18be09786d881eb 0x1f5a475c4ff11b9 0xe5c3b249f3844a 0x33361d887349597) (w 0x5a447480051b61 0x4046ef8ade9a23 0x344e1ab820695bf 0x36406a800b004e)) (q (w 0x1f541478dd30836 0x346e30883250fba 0x1d0c3e98c750f69 0x1f943f184ed12da) (w 0x38b263ac3b1140a 0x37463a4d1d8376 0x374c09681290262 0x184419287dd051e))) (q (q (w 0x240a63ac7d51a36 0x31d43ef4d1b9656 0x119a63ac3310fae 0x31d43eb87d9005a) (w 0x31d663a87d89a3f 0x240a691c2eb0565 0x6f44ef4d279a4e 0x34c605a866f15d6)) (q (w 0x38da4e0c9c11349 0x2c06b80910656 0x8e40c588628657 0x81c52381af05d6) (w 0x2692431c1670412 0x218c005832b0122 0xb4c3ed8d270cde 0x1842195c10f1182)))))) (q (q (q (q (q (w 0xb4195866f01b2 0xcae68f87d518ea 0x1f6c3ea8be318e9 0x146cf486385a6) (w 0x43c53386109183 0xb419587d510c6 0x8ac547432b98ea 0x1044ef8d9e90c7)) (q (w 0x2c405a866f14cf 0x2a3c03a8aaa97c7 0x59c4dc87da9a4f 0x36bc0054d3b85a6) (w 0x2d941e680e69a83 0x350400382091a46 0x34ec6a083831a76 0x2d9450589c096cb))) (q (q (w 0x89403a84170832 0x2f8c0878d27024e 0x1d469d820680eb 0x31d468f87d50656) (w 0x5a43eb40758fbe 0x40401680468657 0x1d40808de100ea 0x106c1f7841880eb)) (q (w 0x25ce4b985dc87df 0x3d0a4e0c8c90831 0x20a22fcc63f0bf2 0x1c9a48ec73d123a) (w 0xcc15845838b06 0x11c405784c08067 0x24c77147278702 0x145b8892a96cb)))) (q (q (q (w 0x9455e4be38222 0x192c2d74abd804e 0x249e493858f15ee 0x2bde73c856f1d91) (w 0xcb418c8b510cd5 0x297479a85c3121a 0x106420d892715ee 0x97401180b70162)) (q (w 0x2af473c8007000a 0x25642748cda865b 0x112c37686f512da 0x1f747718111121e) (w 0x3e745028645021e 0x36a40a383190cd6 0x39e415a85c3121a 0xec40b387d702c6))) (q (q (w 0x2af412e82b314ba 0x106c57b841d1d92 0x58c0b3816d1382 0x39e412e832d0566) (w 0x370c7ce432d957a 0x974159810f02c6 0x243e5d883428deb 0x21925d8c7d706a2)) (q (w 0xd441098bb10e02 0x26c0588b110fae 0x24346d482ef0dea 0x1c52e856d0b86) (w 0x84e73c82b5157a 0x84c57b816d124d 0x10742af8559152a 0x97420c841b1266))))) (q (q (q (q (w 0xcb47648665157a 0x1d401687df1cf2 0x41446286948427 0xcb6407885b0fee) (w 0x82c54782150fad 0x1bb4493c3470deb 0x2c4646286ee95ef 0x249a5d8ca8f0fad)) (q (w 0x41413f88151622 0x9744da8af70d26 0x364067849705de 0x11043e0427f81c2) (w 0x1fdc1968113059a 0x364070827f101e 0x2aac24b82ef019e 0x2ac213fc09b04ba))) (q (q (w 0x3b242c281471d06 0x61414280430836 0x125c13f82b3055a 0x191416d427f84ba) (w 0x9fc0058b65050e 0x97415982ad030a 0xcb67e987e4850b 0x1f7c13f8a530509)) (q (w 0x84e01680750426 0x106a13fc2e90409 0x14a2142c3830786 0xcc15542e98996) (w 0x19160b182d10067 0x2b0c220846307ad 0x11cc23680ba88c7 0x203c08987c0924f)))) (q (q (q (w 0x23f2089c37f0fee 0xcd44e948fd8012 0xb3e167866e93a7 0x241a3c0c0070f01) (w 0x125c52949078662 0x145e4b18516892f 0x11a193c3271969 0xcd408249639372)) (q (w 0x4ce00381329563 0x244a199c3330da1 0xb4c08f4335866a 0x1b461948c52823f) (w 0x2372489c2d31829 0x12745f648dd85a6 0x1b8e16986e295ef 0x2b12291c2d30a45))) (q (q (w 0xcc44c343298652 0x299e0028a66930f 0x1dba00ec01d032d 0x26c25541978416) (w 0x37c40c78e6a958b 0x202a497c385125e 0x7c458e4a6994d2 0x51c7198cfe9623)) (q (w 0x130406b8bac96cb 0x32ba5d6c46d01b6 0x2a5f6cc37070e 0x402c6924c158a2e) (w 0x35446a68381000a 0x227c658841698a7 0x175e17e85d698eb 0x13ba5a4c3b11691)))))))) (q (q (q (q (q (q (q (w 0x5743eb4cb19b9e 0xe7e1cf858282bb 0x160e3e4882d1391 0x1f4a4e4c5d10ed9) (w 0x300c5df4cb59876 0x14d66018534977f 0x1f723ccc7990c1d 0x364c2984cdb805a)) (q (w 0x347e7ec87e499ff 0x34ee023802d1bc1 0x8126a0c5e116e5 0x3df43eb4d479d0e) (w 0x354632281469a9b 0x98623882610c25 0x2aba2aacde10aa9 0x21f4435888906aa))) (q (q (w 0x21145c1885a9aa7 0x1b94455869b101e 0x22a431e4d5b808e 0x2192454c07b1162) (w 0x29a440f43f187e2 0x316662c88329adf 0x35e640c8e35103d 0x21ac3e483ab13b5)) (q (w 0x21ac44483b7102e 0x8843dc43ab90fa 0x205a6bfc80f13b7 0x88445545558aaa) (w 0x129e1b584a69b03 0x3ec26c1c12710ed 0x36162f885ed084e 0x1732597c2f7165d)))) (q (q (q (w 0x1e4a696c5c51a5a 0x20623c9c90301aa 0x215a41fc83f014e 0x294c25e4d87884e) (w 0x31ac2368b3d07a6 0x1dd61f087749b1f 0x3bda6c8cb7f1155 0x365629485250846)) (q (w 0xad415680b50fa9 0x74e1ca81d29b37 0x184a6cec08d04d1 0x97c23887270ade) (w 0x367e4ed88aa8e4f 0x1f62518ca310fad 0x146954da5805a 0x210452f88969b5f))) (q (q (w 0x32fc4324a5f90c2 0x25f444b4cbf90be 0x17bc2ca85990b2e 0x21c438f497d8be2) (w 0x36e61db840a9b6b 0x36ee1b5856516a5 0x370e3fc82f510ad 0x27a26e7c1a310dd)) (q (w 0x1a6c252487190e2 0x27a60d18914894b 0x374642d81190f8d 0x1f5a6ebce330fad) (w 0x367c4074dd99caa 0x64c2c74d9f808e 0x1f5a6f0c165185a 0x1dac2dc4de98306))))) (q (q (q (q (w 0xdb42304df78cc6 0x207c45e8aa49bf7 0x34242528ad6917b 0x18c02383b718a2) (w 0x2a9610a85ee894b 0x220443a8dbb10fd 0x4c46e94875910a 0x15da56bc02d1bbe)) (q (w 0x25c44464c819902 0x1c6df4ddf90e6 0x2860508ed69b7f 0xf7e1ef83e90b71) (w 0x38160bf81770af1 0x385612f808b1349 0x302270cc56d1171 0x15b41be8e0b1a4a))) (q (q (w 0x2d3c6778b789c3b 0xa4c49c4b7988ca 0xfe445088db0dda 0x1f72149c2f70346) (w 0x48e3e987e50246 0x22864288565109d 0x1e3a6eecddd1081 0x9c6d74e218996)) (q (w 0x241a6d7c2091236 0x1c6c2074e238346 0x2584251829c9c4f 0x15e42b587551e1e) (w 0x1a8c369866311ce 0x340e1888d029c57 0x1f72716cc550565 0x19246574e3393b2)))) (q (q (q (w 0x382c1b145878b0e 0x13fc5634cf599ea 0x44443b87c49c17 0xb43e24e3b805a) (w 0x34c1bf8b7c9c7f 0x3906103820b056a 0x106c17580250551 0x1f9a724c1670412)) (q (w 0x10742f8882311a6 0xfe43b98ed51486 0x8240d7819900ea 0x15cc65182070416) (w 0xcc2008213120a 0x39241d887eb02ce 0x59c06e80751c82 0xef2720c4010426))) (q (q (w 0x34861f181d71a42 0x159455b83051001 0xdc0bb8d210b76 0x1a8c36081f711b6) (w 0x9cc03a86630ed6 0x1f2c1f2806c860b 0x38140be8c19077a 0x116433d819d0e26)) (q (w 0x694176823b0c06 0x239c18281990b6e 0x9cc35f87830cc6 0x1d445582ef16fa) (w 0x5f6029832880db 0x1b40d2c81d0f9e 0x1b61bf80750d46 0x6741768459193d)))))) (q (q (q (q (q (w 0x15944698e050332 0x1afc3c1866311ce 0x6740be8818833b 0xbbc5be82730d46) (w 0x6743e543059156 0x1f8435181a5060a 0x22ac1778b7d04e6 0x3743f0837f00da)) (q (w 0xa3c03a84e101a6 0x328c684868d001a 0x336c72087d70ae6 0x1b62008213005a) (w 0x1b20cec0591709 0x336c72087d7042a 0x206c08c817c80db 0x374351806d0f9a))) (q (q (w 0x1d466d8e410fae 0x15c423b406d8802 0x1004109806d09e2 0x9469185cc80db) (w 0x13c452e8571004e 0x6962008213079a 0xac40c8825105b5 0xc1601680290566)) (q (w 0x1d420e80d31969 0x6646e5437f8802 0x27d455285bb0fae 0x328c1aa888b1112) (w 0x38ec1bf43e58ae6 0x1dcc331876b07ca 0x1074220807507f2 0x6960d284010426)))) (q (q (q (w 0xb41bfc0d31369 0x8420c43e581ba 0x290c6b589328043 0x1bdc3eb8b41056a) (w 0x11de20080750d46 0x2df415a8c550551 0x3df452182290416 0x1d423b8167040e)) (q (w 0x336c03681a50802 0x4e402742a987ca 0x8406e802d1652 0x13e18488008043) (w 0x8209cc51100fd 0x336c0d282a901a6 0x33da010c06d000a 0x164c016841d06a2))) (q (q (w 0x15cc48287d71416 0x84c03a8ca71946 0x192c2d5406d8802 0x16b20d2c06d0326) (w 0x1ff2154c5a90c8a 0xaa21f2cb570a9e 0x6944fc8419074a 0x173c55241a580da)) (q (w 0x336c62a8f9f0553 0x1f5c20c841d0ae2 0x84c03a83f90ee6 0xf644828b4b0802) (w 0x27e420d802107de 0x3b5223bc06d000a 0x11dc0a08163003a 0x24140d2802d046a))))) (q (q (q (q (w 0x106c01083ef07b2 0x2d6200ec00513f2 0x241451a8d2b04a2 0x2f8a0b1c00502ce) (w 0x28f46bc41a5805a 0x1f4427387ca846b 0xd0c43b82350232 0x1dcc3c681110fd6)) (q (w 0x1a8c1fc8b7d0dee 0xb4200807506a2 0x2df433281a484a3 0x58c3eb8b7f04a2) (w 0x336c03a801d056a 0x1b401084010426 0x1b943c78714803b 0x58e71987d480db))) (q (q (w 0xb220d2c4010425 0x250c70089b30862 0xf9c3f187ed09f6 0x336c3f2878f0aa2) (w 0x100403a83f90ee6 0x1f9c7128e3b0042 0xfa430c843684a3 0x1c0470088c706d2)) (q (w 0x1f843f58cbd042a 0x1cbc03387ed0fc6 0xfe43c687731a12 0x1f9c00e82510a82) (w 0x100403a802d0042 0xfa421b42c999b6 0x131c10a87011c02 0x1fb403a87e1099a)))) (q (q (q (w 0x19c66d87e70592 0x100403a83f90ee6 0x1f5c00e82510a82 0x378403641a5834a) (w 0x11044798e3b1c4a 0x100403a8021083a 0x5b4182809b194e 0x282c00e81a5070a)) (q (w 0x2afc5be406d834a 0x82c7be8cdb1c76 0x1b40b38f87040e 0x6962008075003a) (w 0x3e1c2208a431c59 0x740d28f7d02ce 0x1dcc154406d80da 0x10741ec83f91f3e))) (q (q (w 0x39ec4e083ef0836 0x39e401989f90ae2 0x1914010800519b6 0x100403a87d700da) (w 0x6963328e3a8043 0x946200807517ad 0x84154c2b517ad 0x100403a87d719b6)) (q (w 0x942010c06d034a 0x840b68033056a 0x1f5c0368cdb034a 0xcc1658ef48043) (w 0x1b40108167040e 0x146db801d803a 0x1b246c0402182ce 0x1d40108f870f6a))))))) (q (q (q (q (q (w 0x38ec00e8cdb0802 0x27e452e8fa48043 0xb2c73a8167148e 0x7400280070042) (w 0x1b61e28b248043 0x21320bec17d0d45 0x2f5c3eb41a59186 0x1f6a164c2b504a3)) (q (w 0xbdc1714305803a 0x2c4156823b07d3 0x1d4351868519b6 0x67419444778802) (w 0xfb43ea87050e7a 0xfe435184c50992 0x1e3c20e8a02833b 0xcec0ce840100ea))) (q (q (w 0x1f5c3f08cdb001a 0x11dc20080750042 0xc1412887e51286 0x1d401087d719b6) (w 0x8466d82c90802 0x2e0a010c40100ea 0x39120cec805114a 0x19940104251800e)) (q (w 0xb2605b8cdc8043 0x863328e3b0042 0x1f5a182c00515c5 0x24c79a44779e4e) (w 0x2a273c25d15ca 0x120422f44f181be 0x16ae00286608b53 0x121a2d6c02d1369)))) (q (q (q (w 0x244a0a6c14d0c9a 0x16de4aa86830bce 0x179e10582150edd 0x2a62322c8fd1925) (w 0x18e43c7464b8286 0x119e10a833708ce 0x2cf231ccb3d0fc1 0x8c6b0464d9bb6)) (q (w 0x1a360b58f0a8cc3 0x1c562c481931ccd 0x6561d681950b5d 0x1b4c1a48b111909) (w 0x19621d6c6f70d3a 0x1c1430f86a9090a 0x1e6c37683431712 0x1dcc2f6859f07f2))) (q (q (w 0x132c31c465987f2 0x1bf47a346398986 0x1e0e2258a868d53 0x1f3e1a185e50cb5) (w 0x171a136c26d1e8d 0x3d2477f41e783ce 0x20760d1877d120e 0x1a9c7a489870ad1)) (q (w 0x8341088675027e 0x20760d18edf103a 0x222e0b784b71a51 0x218247ec643132d) (w 0x3372482c7cd0442 0x1d2400549c18046 0x13a64b784e893f3 0x1e8a3ccc7990ca1))))) (q (q (q (w 0xecc3a9861d0ace 0x19e61dc83b70cf2 0x310a4b7ce3d0fb9 0x2c9c47480251b8e) (w 0x36469d4a0382d2 0x6e451088e8946b 0x2a662c88209004a 0x258a55bc0c70fb5)) (q (w 0x19ba4b1c2b302ce 0x34ea51acd3b146a 0x37144b14abf936e 0x36451a8abf02ce) (w 0x3704308896f1a76 0x258c0168d8a92c7 0x296c0734a358fae 0x184255fc56d1c32))) (q (q (w 0x1f9c51a8d3b1a36 0x43c0948ba495c7 0x4b448b4b118166 0x351c6818570964f) (w 0x26b60dd8e55135a 0x258c57185750c22 0x28144bb4a35946a 0x374c09884e10252)) (q (w 0x258c69d802d0c22 0x1f943f4853100ea 0x4a45028111146a 0x10040968ced09c2) (w 0x18446e9813100ea 0x4c64b18d3b005a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,1094496220117393614),(12,846849518089030855946956030024),(14,963884132261617799),(15,126455515504777),(16,136903090692231),(21,1581176),(22,1581239),(25,1121499123901980838),(30,986407080079843475),(35,12886196287),(36,1040455771018895529),(38,1585320401054195729),(39,1035913683047817277),(54,71032730763038616022532234),(55,66498631664601462463430801),(58,639039),(61,3440702),(63,1711426688447422493),(64,981863890114289745),(65,9262120979),(66,29319808793396580555415574),(74,116010826260627),(80,93694961032858202682998803),(94,117659959279767),(96,3357586677029776121870),(113,1058470171273437386),(120,29319550543490297289408561),(122,3948040130970779901969),(123,792352656434416184639904743456),(125,12885418039),(126,15089684367317892415494),(130,1288063580436160534),(131,1288063580436160526),(132,10551816850933027094542),(133,1288063580368977934),(134,972895730904850567),(137,864778000343892001),(143,292766414593564689),(144,85771571437601),(145,123158188490785),(146,1008911880117420065),(152,745535),(153,1035928531287400595),(155,16644497505),(156,1711426688782966813),(158,129206509232267),(159,222104838832168),(166,1121529912307933331),(173,282281158557949450902709796903),(174,100616656707630),(175,788223404620783751),(177,105563720646689),(183,8523413684433464967302),(184,87421711630470),(190,2398355978599809671185),(192,63778855813182),(193,129205167055017),(195,7932924208295196115082),(202,16644907145),(203,11408908334),(205,1072075721242671580855396352014),(206,27505460738705562454450198),(210,8264979067333490630688),(214,6126025544605040431963892701560870),(218,11812593707),(225,13356496605560697380906),(227,8929264587446643253417),(228,1058466873409659027),(233,5760432135305891039584357900877853),(238,8966171583096624423118),(239,15637487750),(241,127005875322926),(242,129206173704365),(243,129207784415402),(244,1941645),(248,3288653839),(254,936862533759131787),(257,96768768655403),(265,133603213631566),(267,94909310753744483003056175),(269,96718529974004235079254033),(271,8929174493463661822102),(273,106115422871725),(280,544971292731105312),(281,100616052662429),(282,113648177664750485791768606),(283,8634112159971199967296),(293,824256598410469415),(294,34456378341592113233592338),(296,8929061901823173116039),(297,968375087236817043),(304,1094498968694907027),(306,8929070911221921120426),(310,67133518578307852735244206269549346856),(314,3579064702805150662685),(316,940870701837821535947617566792),(317,126034796609696959604080660),(319,103916399624367),(321,616567288136468207895427080342),(322,986406529787338887),(328,136355079987377),(329,32341164030676528846471215),(336,111229809129349007580717121),(337,599233709660938560761948946462),(340,833201669352579104),(343,108505556890888905677013040),(354,111229809129357253850562576),(356,118211393020039),(358,1008911880251736097),(359,100615985487900),(361,516155),(362,8302003220902327795859),(364,136351858475181),(368,1414234198319259698),(369,172627352576050),(370,172627352576042),(371,1414189110826254383),(372,12987052816778924843040),(386,1053944579668435079),(389,10552519427318371049494),(390,9150679564477508681926),(393,911198830801340127131095220271),(398,1058470171944280203),(399,120407194681478),(401,13355924648408021327914),(403,1360122824748253222),(404,1950094374927065102),(405,127005875298350),(406,123158187483167),(407,100066162565254),(409,2066283055127843823638),(410,14508844018487257410486286),(412,118210050646049),(421,1441187618913378336),(422,1099011914171326642),(423,8043645193034236928064),(424,105562780344367),(425,8265069192108837552161),(426,128657893728352),(429,216059672625224),(441,25994783138088232987738118),(445,936862535504175239),(447,986393884061057057),(453,313095671084377715699610335985190908297239),(461,3209985700644520198175),(463,15637995687),(464,4243233078742872473638),(465,1058466323519627465),(467,8486367051903113371681),(468,136352328237113),(469,4746638510286148668770382370029600),(470,1072082370556071919796346945567),(471,1837535176273002568),(473,27506161805062804009533446),(480,827043686533867342118183862342),(491,8634067138824709456076),(495,1630361895557537869),(498,57493532769263259651661413151381258272),(500,172627688120370),(501,3383355),(502,1855536377958367264),(503,13893214406),(504,9150593972440189042721),(505,129207784546474),(507,8670978635872811417770),(508,3383358),(509,32437740757014),(510,104580717454789901032243264),(515,57496048109911269118111202802865004566),(516,1504246261309063238),(517,1504246261309063182),(518,1504246261309030414),(519,1504245711217672206),(520,17833685210873310782750726),(522,1040445877024604298),(532,69521536658088626178605256),(539,29017319088589939268976656),(543,15089729419809256800296),(547,1008926173902381086),(548,123159598211216),(550,27506272503543844001349638),(553,544999883657510952),(557,14698373148),(560,846853145309220564801958363154),(561,579423948580465090505991618705),(563,4464548958986394001440),(571,100617126207534),(575,921063661209255436704012525620),(579,1094493471136735379),(580,1094498968963309715),(585,7859263338288086687922),(586,65893947393870761792094364),(587,8965964399369407094918),(594,475416731603473910587657150495),(595,12618036865563303231567),(596,12617969311018801217558),(597,1540279456911474710),(598,1540279456911376406),(599,1540278906820018198),(602,10469515325),(605,972895731106103367),(617,4427619445341766123592),(619,136903762043084),(622,8670987648569557074094),(623,1117025762320228430),(625,128646820257835),(627,8966135553199758074039),(628,1589821252104241226),(629,8929264586899236511901),(630,190221686366282),(631,190221619183690),(632,120409073729670),(633,846779546028318867),(645,1837521980522823709),(647,14315218390085811142728),(649,29017651170518961222123548),(650,15385638519639512858684),(651,1053963273782313099),(655,4464630030376420991026),(656,7932924208295196278922),(657,571983612963129057768741756960),(658,1585320401054597152),(659,1585320401054203921),(660,1585320401323098144),(661,120408805466263),(662,15385678985515638423611),(663,118211593576471),(664,1585320401323032608),(665,29319845686886377241960470),(666,579425459663930040273724751886),(667,8966131047950527881366),(668,1585320401323098192),(669,12322888959833724805134),(670,1445719259778662482),(671,19647258394216945615552526),(677,279240771163570190),(678,19647110820264355939139598),(679,292768063861030941),(680,436899747295903776),(682,67707889498577370117046302),(683,544998782736515128),(685,1040445326731919498),(705,6125842350033990566313821244612646),(707,127008761389254),(710,11409866798),(718,13208413748962376736809),(724,12470512455318239862802),(725,1035930730847658123),(726,100615918420001),(730,114860718492224522377723947),(731,3579082717203660234784),(735,481939041164967978),(740,8670987641972487217325),(747,1711431637256331309),(750,1288061931168718870),(753,13577348619989999321136),(755,11409039409),(756,111229661555396967526047792),(762,279253966913945622),(764,940939006183473711047640580147),(768,129205167022126),(770,1044962121572802695),(773,1094490170588496040),(786,34087008198670),(787,1121529913046376658),(791,1013428125940572305),(796,945830146903646297),(799,190221686366290),(802,1099011914238451859),(803,4464630029828141572125),(805,105565264421008),(806,9150679559528632696967),(812,299614133308389488781555007528),(816,127008760848519),(817,3473470),(822,213856219643910),(823,100615985488010),(824,216055242899462),(825,218254266155014),(826,213308745809960),(827,34456525915544702910005266),(828,19109721470517611187540152245624651782),(829,224851335921670),(830,224853617901608),(831,1896072624640409638),(832,85771571175457),(833,436899746759032864),(834,3547451),(835,3948017612972844769340),(836,1058425086598193233),(838,1117019716348928135),(840,3514653),(841,3383583),(845,3514655),(846,3547423),(847,19345063877848428003524636),(848,216057524879400),(849,3539006),(850,213310893555784),(851,3187043),(852,503638009949164751317350483943600819634216),(853,3186983),(855,162179173138438),(856,3350823),(857,3187015),(858,3186987),(860,17531121683048928624328710),(861,4464634542775094222910),(862,599232500292500697545736077446),(863,3407934),(864,3547439),(865,1117027413668823244),(867,3219787),(868,12482781245),(869,2213875031463086571542),(870,3449143),(871,36573806387904480635379734),(872,35737349382173),(873,3547447),(874,4427475312559356477480),(875,1657383493254520849),(876,118209782218911),(877,3350841),(878,3383611),(879,3416379),(880,3984978645767349035055),(881,129361814882671981649944608),(882,3506238),(883,7932942225992777457799),(885,1288077325875019807),(888,123155906691105),(890,9328664625),(891,3547457),(892,123624987840968476690931730),(893,34759827421229969580310534),(894,222656742391880),(895,27506272503542194532073478),(896,544992185129877552),(897,1414189110826229789),(898,224306009833544),(899,133056746512523),(900,25995004526041467670028294),(901,15052930516600733884422),(902,32039633624114613744893962),(903,396364600662482975),(906,1117019716349010086),(908,3481935),(909,3514703),(911,1558304301117038671),(912,3187027),(915,8966171580347039801491),(917,3449175),(918,111829881547431942942285874),(919,3514711),(921,1657384043413250121),(922,199018786078794),(923,109416420462973059682918430),(924,3959832618),(925,3514715),(926,34087008198678),(927,1044962122311065775),(928,1824024375511933004),(931,114860719424482289627127837),(932,129207784300683),(933,1504253408134668358),(934,13356496664934795034666),(936,114363102478407),(939,13208337187767570735142),(940,601709891971112877298493800648),(941,3449191),(942,1414193508939948087),(943,1058466873409658961),(944,114363102019718),(946,36271648864101102483046444),(947,100063678832697),(948,3416427),(949,3481963),(950,3984933613069542883357),(951,11812552750),(952,34760565327027762765479967),(954,55497418989722276008234279252146061382),(955,11408883751),(956,1058459723429658763),(957,12685009069),(958,11142315338119512449038),(960,8486488680436113793171),(961,950323300767612978),(962,3449203),(963,297140974715045566830726447156),(965,616567590146571189319584022696),(967,436897547735777312),(968,215417284494804797527227973638),(969,8670866033785418539146),(970,35738087735338),(971,32342566113845914806902846),(972,616567893005278442977163165847),(974,856720401538786439463030382670),(975,58830852063294),(976,8265123235304366096417),(977,522480785270915134),(979,12322906976431257542726),(980,292766414593589277),(981,544998783004950588),(982,544999333499174974),(983,215417284605503281316334067727),(984,34760417753075723381891134),(985,8633923006042299809964),(989,824257699600760977),(994,123158188507169),(999,940931148202575718057089925176),(1016,8929206034605582499975),(1021,8523224525001234464906),(1026,1441187618846343200),(1028,63778922922046),(1033,1094493471136538771),(1038,60153692379250415953070222822686842898),(1040,50583642456126),(1041,1117021365884239977),(1042,8486322008206566809616),(1043,8634085138376321482785),(1044,4027015218),(1045,8965919311140156325948),(1046,1008901983707070513),(1047,544971292731113504),(1048,3473467),(1052,9150593984536427307062),(1055,8486322015906839584791),(1060,7932964745640181751871),(1065,8486466157489234174016),(1073,106114617319563),(1080,599233709218279772077454524478),(1082,7261716727097430492021553269260367),(1083,100616052662407),(1085,9150593984536695742522),(1089,8043645194137707954209),(1093,40379986168199147558125788063388024966),(1096,108861315620945),(1098,58830449238058),(1100,864776896872423488),(1101,1504255607157899334),(1102,14832836817),(1103,13893189833),(1104,8634112156672665083962),(1105,2941249),(1106,2629919),(1107,1117019166458323040),(1108,1035894442533830712),(1109,292768064666468384),(1110,113813212446865),(1111,58829241303088),(1112,3449209),(1113,968372336846889098),(1114,9150625516330956480680),(1115,1873550777474736160),(1116,16309305491),(1117,1094503917638443206),(1118,886440030015578486134232768542),(1119,128106997817542),(1120,126458200187019),(1121,35738087710752),(1122,15385679030045859348509),(1123,1693419988130259032),(1124,1035937327380496551),(1125,120410617757789),(1126,940940819793613608619046830160),(1127,355818457570467857),(1128,3579078221850168524829),(1129,4243233078743140909098),(1130,8670983144970466771151),(1131,12765628834200420605963),(1132,118208238706826),(1133,279249568330498086),(1134,29319845736439718850330655),(1135,104580717400720310513917982),(1136,12987052816778052313120),(1137,1035907085978312785),(1138,711647912471961630),(1139,3481959),(1140,8523413693231168536710),(1141,3579078225698660548639),(1142,463901001410535438),(1143,1058466873409683663),(1144,58830046609468),(1145,136355079921832),(1146,1117019716349132998),(1147,127008023109782),(1148,119311240388806),(1149,7969961829223347151006),(1150,9187573052624927924434),(1151,116562259992721),(1152,1035945575932575878),(1153,129205167055014),(1154,1053947875585507377),(1155,11142297321521979711530),(1156,1094477526137757846),(1157,1585320401255530513),(1158,1094478076094898346),(1159,292768064666533936),(1160,436899196801892384),(1161,59379802447931),(1162,4027015210),(1163,10738720915),(1164,113812943978641),(1165,1035927981598785670),(1166,55617339489860085937864735),(1167,108205613165563492789141574),(1168,11812519982),(1169,1117026313418776754),(1170,106393515870362343802937424),(1171,8966104024150317392006),(1172,6641625096034969722911),(1173,1008911880251637793),(1174,29319698112943136233275424),(1175,1117019715073859719),(1176,1094477525801844870),(1177,123708951281809),(1178,123705729663121),(1179,3357600187829664874527),(1180,1441187618846343216),(1181,136355885252793),(1182,1711434386102509621),(1183,1657391190573965353),(1184,9150675058678522634447),(1185,35738154819616),(1186,837771247731761298),(1187,2629947),(1188,63225945612343),(1189,123708011438230),(1190,220455571390504),(1191,544992185666748472),(1192,842269349062525062),(1193,8523368657782637453447),(1194,35738087718944),(1195,11806208974139200765984),(1196,3514721),(1197,1585320401054203933),(1198,12987489725869653237792),(1199,3121473),(1200,544992735422562360),(1202,747786514375157185341655736334),(1203,14698127494),(1204,436897546527571997),(1205,12550643846),(1206,3383643),(1207,12886392895),(1208,436897547668668448),(1209,2176940998273362272278),(1210,86320656105530),(1212,87421711696006),(1213,10671595654),(1214,7464540823129261119710281981100076),(1215,1013431426891784399),(1216,1040449725382910154),(1217,986406530055225478),(1218,968374537145081902),(1219,463901001343385614),(1220,3481903),(1221,97022716900882642953830431),(1222,123709286916303),(1223,1121523314097250473),(1224,120407194747014),(1225,14698143878),(1226,190229672329307),(1227,1099011915513651410),(1228,1292580927314640918),(1229,981897974974750798),(1230,2547999),(1231,1040455773166362759),(1232,355810211233259542),(1233,123705729720470),(1234,1040432131183337622),(1235,2892119),(1236,3416445),(1237,9150593972441799458873),(1238,1058472369222803631),(1239,968389932254576791),(1240,103366643826827),(1241,36573585108045337685590048),(1242,105563720744993),(1243,102815008637062),(1244,12550660230),(1245,981897974974726225),(1246,1062978718233223343),(1247,133048088453219),(1248,118211392888967),(1249,102816619585650),(1250,1630361895557619791),(1251,126451555590243),(1252,3948040124922123780125),(1253,11476811910),(1254,842273747645841542),(1255,1094504467595583658),(1256,3383631),(1257,10551893420373096783894),(1258,3416411),(1259,1094503917571162290),(1260,79169199546399),(1261,711647910324215838),(1262,1044962120432017583),(1263,127005875364010),(1264,8486484121853924925523),(1265,3800425643785434152982),(1266,8486340029205837258813),(1267,126449676312647),(1268,58827899101231),(1269,1053928081825734717),(1270,1612355193964904486),(1271,133596770164765),(1272,8633787858466026315806),(1273,97318390079534),(1274,8634112177563386011744),(1275,102816149790859),(1276,1058470168991252614),(1277,972895731307700371),(1278,9150679559526753427591),(1279,10469744731),(1280,3481969),(1281,599232802819099002784970039455),(1282,123159933321309),(1283,15906513068),(1284,3383659),(1285,127007553347719),(1286,1035930179346415677),(1287,8634058125027915120778),(1288,13577348630435292782609),(1289,7933032288087505436807),(1290,7600923336367873310753),(1291,35062243262501873290510368),(1292,8486484158686758821927),(1293,12618554794363857715222),(1294,1558357077675171922),(1295,1585380325042389024),(1296,968361341193633926),(1297,118208171532426),(1298,120410952958111),(1299,73450582442805770187129014),(1300,118210050646167),(1301,86441110967250403264217105),(1302,98967926169768),(1303,927828391167139870),(1304,581900130816564151433211117614),(1305,101716906614956),(1307,17833685210871661313736710),(1308,264937304471315608136763826194),(1309,129204025663563),(1310,1116979576859156510),(1311,1612380482732572742),(1312,9150639008432972570679),(1313,114363102060679),(1314,1666398390298755122),(1315,1053944579131490442),(1316,136352327213111),(1317,19647332235251280530194464),(1318,9150639005139001606187),(1319,164380478373928),(1320,599232499111764944048062873734),(1321,10134569094),(1322,13208332681418425950255),(1323,100953275899617767240359950),(1324,1711431637323751453),(1325,15772434571),(1326,129207314800838),(1327,6490985162157264901172992024117280),(1328,129204093018158),(1329,13356230930567218946146),(1330,11744403495),(1331,963884131993116811),(1332,7084369466306188484638),(1333,102266259734699),(1334,109411541598346),(1335,11409891374),(1336,96722588789126857887285280),(1337,34457559077345613054541842),(1338,11806208975238779568175),(1339,7416487435123968778406),(1340,208914390679612),(1341,1117026313418735794),(1342,74960522106096258035064992),(1343,8486470663288824971398),(1344,9187573026233292767366),(1345,1013428127551529110),(1346,202317320814640),(1347,522480784197009458),(1348,127008023109834),(1349,123709890977992),(1350,864776894657568827),(1351,11812593803),(1352,118211594215559),(1353,995413729243398294),(1354,972895730905047175),(1355,12322785372643577421855),(1356,571996610059554741268828643479),(1357,12986944727088460570656),(1358,123709622509772),(1359,1049465171444301974),(1360,117658348609675),(1361,136352328261805),(1362,1657384041869484079),(1363,1008911880117026877),(1364,96723215973921764384571424),(1365,13960339595),(1366,129204361674891),(1367,3984978655114472964138),(1368,1288055334098952214),(1369,104581234035681554105860187),(1370,8486326530506415587462),(1371,10671595578),(1372,136355885252797),(1373,1630427866859266127),(1374,1094484123408851079),(1375,8966176092743498416284),(1376,1022613434816612712475255332943),(1377,123709286916241),(1378,1540314091594899538),(1379,4464548965584940433470),(1380,126447528566823),(1381,36271648864106050285371436),(1382,963886330949066886),(1383,977398780709625990),(1384,3023201),(1385,1094495120471548054),(1386,133605831188693),(1387,1013416031580315703),(1388,118211594494102),(1389,6715398548333900587023),(1390,968374535333232778),(1391,30238650318862),(1392,136355885293748),(1394,1094498968359362743),(1395,124807925784691),(1396,544986137279078459),(1397,1058472370632253579),(1398,134702725243050),(1399,3121214),(1400,12322888965331752706122),(1401,3948017612972844769342),(1402,436899197137535038),(1403,846816880043695580120248672326),(1404,11806208975238510936093),(1405,936858134638633100),(1406,58827831918639),(1407,828762948495466634),(1408,64987548258139110620332170),(1409,86871888756769),(1410,1040449725517127830),(1411,190222021910602),(1412,1013413832088191132),(1413,3579082731499056414752),(1414,32039412254177976394006534),(1415,1441187618040840221),(1416,8043748796172604792967),(1417,134156727762995),(1418,436899197540089888),(1419,6899911046515867697290),(1420,11585654290203432943675),(1421,1657384043480358991),(1422,11437373169657520111647),(1423,1117026313418997970),(1424,32643948901414845911793696),(1425,1121529911972405426),(1426,8670987639222433071242),(1427,106113543594129),(1429,1040434330005201055),(1430,63778855567420),(1431,3984911086825068953632),(1432,1094503917571113162),(1433,8966176068551625236614),(1434,56221766037669437796352171),(1435,968376734960574527),(1436,517964540790104126),(1437,11437499272096421175318),(1438,118761685926023),(1439,118211393175687),(1440,1441187618644942880),(1441,116009685147786),(1442,279253416822489110),(1443,8486475169637500305608),(1444,1504317188130594886),(1446,12416573609),(1447,133605831123122),(1448,136901614297260),(1449,1612355193965133894),(1450,11437526291494759424041),(1451,1558308699096408138),(1453,24181431311156689036894222),(1454,1121529913046130869),(1455,73450914556265487358607560),(1456,73450914551754191149842636),(1457,1040455772629491847),(1458,1040455770817552556),(1459,96768433111086),(1460,1058469622188753101),(1461,981897982156300423),(1462,11437373169657520209951),(1463,172630640910381),(1464,100616052662410),(1465,8707921672962785788108),(1466,98416425255046),(1467,1040450275608510671),(1468,8966135551550423122054),(1469,1612380482799722594),(1470,292768064398032928),(1472,136355885326525),(1473,10551947470165694996502),(1475,1842020078430904330),(1476,224854490456104),(1477,102815008702598),(1478,26297235985448724523532298),(1479,1581152),(1480,1044962122311065646),(1481,129205166981166),(1482,10551816859179431485457),(1483,199026839216202),(1484,9003105606939157643476),(1485,1558308699163549783),(1486,4206335084793312657414),(1487,4206317070394803175430),(1488,104576326562183575608295430),(1489,103367400792108542871592982),(1490,119859250954375),(1491,264944558653512676857186967592),(1492,1094475876803010707),(1493,63145794622822810432645099556249657388),(1494,8966158071747717619862),(1495,8486331036855090684078),(1496,11812298798),(1497,292768064666533920),(1498,1585388571379499040),(1499,3022910),(1500,4464603015927093010493),(1501,9150512907648506642489),(1502,1657384041869484049),(1503,3800421135786619052046),(1504,106114751733806),(1505,544971292730982417),(1506,129207784538314),(1507,27506272508047443628711954),(1508,1058466873409667279),(1509,129204361732241),(1510,490938543704014888),(1511,1932092074401251350),(1512,202317321011280),(1513,1058470171944542412),(1514,118761684885527),(1515,292768064398024736),(1516,436899747296043070),(1517,9150566911255912357917),(1518,50033282596926),(1519,10551893428620440625174),(1520,208914994782300),(1522,1666456664482406450),(1523,1585320401255989280),(1524,9150679564477508780242),(1525,103375480398456633684475911),(1526,9150625516333103833223),(1527,1094504467595583690),(1528,1040451924674601105),(1529,1585320401322639377),(1530,34456636623030742931537938),(1531,116008611299462),(1532,222108463186019),(1533,9150593985088197378198),(1534,1585320401054588960),(1535,1630361895557636173),(1536,127005338452103),(1537,2744382),(1538,1711434386572664924),(1539,1558304301049856079),(1540,127008761258150),(1541,136355885162676),(1542,856727655831627959770402185246),(1543,1040450275608019079),(1544,856725237389638863760793460790),(1545,9150625516330956423214),(1546,8634067138824708964486),(1547,101167351980179),(1549,1441218405574598697),(1550,1845914700889494800027447644577810),(1551,108207347222540873015803968),(1552,940931148386984615847521665084),(1553,8929282604045384106171),(1554,202317119627341),(1555,202317119479885),(1556,1837521980254511180),(1557,111838699131638170830815314),(1558,1094477526137757862),(1559,968361341193699466),(1560,121510733349021),(1561,32038784929753889262092294),(1562,32038452888361113923944458),(1563,1040450275608092807),(1564,972895730300870791),(1565,436893148481060893),(1566,544998784078938174),(1567,8560329705972183711912),(1568,8929061901822569136274),(1569,8929264565456209174663),(1570,12618090908207934595091),(1571,1121523315976560841),(1572,1040450275608289415),(1573,6936809416135599331503817682403334),(1574,1441187618846277664),(1575,18438258805648117498970122),(1576,27918860446),(1577,69823804979456633566838958),(1578,842273747646120104),(1579,1053928081825964123),(1580,9150449853955188408377),(1581,8006855317920656318642),(1582,130306826453197),(1583,111229809408600771780157470),(1584,1121529911972421813),(1585,1914087023150121030),(1586,7084261323835139424286),(1587,73450729886136926427529384),(1588,819742003734659211),(1589,1094495670428688586),(1590,1058462474557808840),(1591,968376736571383955),(1592,118211460325511),(1593,127005875372078),(1594,130306356666570),(1595,1121523865060548665),(1596,1008893188419747873),(1597,8929206035155875651785),(1598,129206576603275),(1599,1040445877025063113),(1600,7261360160768925175141195976376392),(1601,224854490382385),(1603,34456489031063754745643026),(1604,14698373254),(1605,13960339531),(1606,1121529913046393045),(1607,129206509478033),(1608,1058460275534569670),(1610,127008023118031),(1611,13893157003),(1612,86441553801713007995387935),(1613,13893156939),(1614,1666398390298886194),(1616,127007486197895),(1618,1044962121035858055),(1620,1089990971155439762),(1621,106114953125934),(1622,127008023109779),(1623,1117019716349272262),(1624,1558374120038219855),(1625,63225878470698),(1626,702614873552961568),(1627,10801235121241416860097930749408264198),(1628,1058470171138973835),(1629,12618090910408166268950),(1630,12618090910408166268998),(1631,111230326025539916791283760),(1632,195614173539320828915941113887),(1633,8966090515553747280019),(1634,101167352037427),(1635,1058470171944542347),(1636,106115557187752),(1637,8375664079363223412871),(1638,199025228603490),(1639,32038674276311596202786826),(1640,1094503917571096746),(1641,106114617491601),(1642,70730204169238078947467402),(1643,12322861933837511155743),(1644,1711427238203187229),(1645,1499200),(1646,118211392749703),(1647,544995485342662708),(1648,11806461178467313950752),(1649,114859759193963849717293088),(1650,11140603953),(1651,468430992672538662),(1652,123709890822301),(1653,481938491744698416),(1654,123159127916625),(1655,133605831155925),(1656,1657383492113670191),(1657,13577857567431432994846),(1658,1094503917571219660),(1659,57179973861424),(1660,32039412254177976394047494),(1661,109413152407687),(1662,120960977551507),(1663,1585386922112057376),(1664,123157852807261),(1665,1094480824873951402),(1666,71032730812578761746538634),(1667,1121529913046163637),(1668,28724166703),(1669,1040437628540108969),(1670,103366643761299),(1671,8929061902373466005673),(1672,571996610354788220889556443309),(1673,106114617491617),(1674,56524071293056340049674378),(1675,1035907085977919535),(1676,127008761233447),(1677,1058472918575866015),(1678,1058452027854938273),(1679,123155906789409),(1682,972895730300936330),(1683,932341340938838155),(1684,8966135548799832473746),(1685,1053962173465280650),(1686,1058470170803470504),(1687,128655344132262),(1688,8670902060383414247575),(1689,1094498968963571890),(1690,1094498968963571893),(1691,50179614501320403205255507223513284614),(1692,73450582456316567458594962),(1693,1294399),(1694,1040432681274695830),(1695,118211392823431),(1696,8670987648019868516524),(1697,118208238706823),(1698,11806208973588706598929),(1700,1040450824424702118),(1701,828762948898177171),(1702,102815948218414),(1703,1612398074918617126),(1704,9187320822455069933703),(1705,70730425570698803506823210),(1706,11437499272096421175334),(1707,119311441748175),(1708,1044962121573064870),(1709,539799892430667699206052118550),(1710,118207567044679),(1711,1040450275608436886),(1713,117659959222411),(1714,13892198475),(1715,17833574512392270791196678),(1716,8670987648569691291822),(1718,1072111691360620170398830813226),(1719,9150449851754554531870),(1720,8486511180284925698087),(1721,7932928714643803816070),(1722,1414162722278776874),(1723,1040450824827379878),(1724,113648177664750485858877470),(1725,1035947225669755014),(1726,13651113095330943262770),(1727,864777999537807390),(1728,292768064666337297),(1729,824246153520488583),(1730,13577857593819712462896),(1731,927847082864812096),(1732,65893541155619141151342624),(1734,12617969311018801094687),(1735,8966176086696251818199),(1736,6420115491735554457632),(1737,14630527069),(1738,15054128484548048707616),(1739,9664471121),(1740,1504255607157899278),(1741,968374537144442910),(1742,1089973376620322967),(1743,7084261372214456352798),(1744,963879732268687506),(1745,1094503917571063974),(1746,1581110),(1747,1094503917638443174),(1748,102816753819818),(1749,101716571013289),(1750,127008760971335),(1751,70730646931628243549544618),(1752,837765749569536138),(1753,1008893736698773562),(1754,481935743771074622),(1756,12322906976431257542670),(1757,108203325485547936780312655),(1758,1612398076126617698),(1759,8966153565948462940307),(1761,7600923335263932358715),(1763,842273747377504391),(1764,968374537145409671),(1766,101716906614955),(1767,8634004010904221769771),(1768,8043645186436696907807),(1770,119857237205085),(1771,15637749806),(1772,129205167063086),(1774,8634112154473641828406),(1775,74961665885259530552983584),(1776,8966158060200966676649),(1777,1058470170803527855),(1778,842274846889312426),(1779,981890284097585215),(1780,129205167005742),(1781,134156727574675),(1782,128653464543262),(1783,7969961829223346978962),(1784,127005405601927),(1785,96768768680071),(1786,842272098177376402),(1787,486447590205374526),(1788,96768768532615),(1789,6937420966373134866862590713282567),(1790,1585320401323024416),(1791,1657391190574424112),(1793,136355079987368),(1794,1612345298024603689),(1795,13355929156955920621615),(1796,981871586695684126),(1797,4464548965035184619582),(1798,1121523315976298665),(1799,74961924229792541808378024),(1800,614089292400864661346956189867),(1801,65894353330339971014918343),(1802,1094501715326394515),(1803,129207314809039),(1804,133606435250323),(1805,123708951314577),(1806,8966176092743297212554),(1807,136354474958935),(1808,4464548962835691454496),(1809,91277847448039477437923375),(1810,136354475982937),(1811,1932087675817869326),(1812,1117012564825276509),(1813,164715609238867092015760521618361269190694),(1815,1843264),(1816,129204428857483),(1817,105562780213279),(1818,1693419988130259000),(1819,70730646931632093517660294),(1820,927841585306673206),(1823,123157584527393),(1825,23575750664013640577925126),(1827,91819959640199),(1829,128105185665196),(1830,13208386729564038815782),(1832,108202698242195238399959087),(1833,224308023345251),(1834,129205167063215),(1836,8707921672960638042284),(1837,1094475325906346131),(1838,199018786078762),(1839,1099011914909573335),(1842,14462490573459618586630),(1843,1117019716348870822),(1844,824256599485046922),(1846,1094495120471548039),(1850,6789226074074862731402),(1852,1094477526137757831),(1853,6899911046515666509959),(1859,129207784317098),(1862,1040432681274720431),(1864,1612355193965133862),(1867,930967483828784874551069016104),(1868,8523364137141049614495),(1870,12215124031),(1873,1843320),(1876,100061396852759),(1877,8265123242997524987979),(1879,117659958239255),(1880,8633913996085943459883),(1884,79167991570447),(1885,896331460223056617204886634603),(1887,1094495120404390089),(1891,869298093987987513),(1892,1094498966815842487),(1894,1445703312832987167),(1895,136355885293753),(1896,73450914497709894297575559),(1903,1630361895557357615),(1905,1099011913835569335),(1910,222657614946376),(1911,36272091640008664647409713),(1912,1094498968963342483),(1914,98967926202513),(1915,224306882388040),(1918,6863017558368784269427),(1920,4464639043075850993704),(1923,1117019716348993711),(1924,10847144907794660253719),(1925,1117019716348928166),(1927,1842038771873669164),(1931,114861530212022954393804848),(1934,869295894964731965),(1935,1914089222441812010),(1937,1504313882482171918),(1938,74961924229800240000458918),(1939,100617126535303),(1942,9187573052624927580329),(1944,13208337187768711716937),(1945,1657381842779119633),(1946,8966135553199758000274),(1948,1751930493697449994),(1953,1711431636585504828),(1956,1823983689688825871),(1958,9150679559526484951190),(1959,73450914551752541345202310),(1968,86441553765684210439553055),(1971,1117012562409168989),(1974,927827290380312637),(1975,108202661326189092844003375),(1983,136351656190009),(1984,117659959279639),(1989,9150404794861318774800),(1990,7600923328665922953231),(1991,981863890114289680),(1995,8043744286519219970071),(2000,3579087224651779645480),(2006,128658095792295),(2008,128656685768782),(2010,111829881506892948957519927),(2011,1053962166686457949),(2013,869295894763380881),(2017,108203104088588605979025455),(2019,9150639005135377129515),(2020,7600896314764337471503),(2026,86867928686625),(2028,86871888371745),(2033,1116978477548707933),(2034,927827291655610446),(2035,113252852031503),(2038,13825220689),(2042,927794855727005758),(2045,7121285486749087408273),(2049,69521167673662056447795350),(2050,1040450275608486038),(2053,1040450825364340943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c05388f70fc1 0x22246da886a8c23 0x25de27f868292c7 0x17dc23fc78908fd) (w 0x35d42dd87951906 0x1a14418876b0ba2 0xb4c17b8b2d0d46 0xb4c641847e8f13)) (q (w 0x28d611e882888ff 0x1e242fb87870bd9 0x28046ba85bb0f2a 0x1a8c34288310ed6) (w 0xb4c17b8b2d0916 0x17de2e8891307ce 0xf9c2fb8397174d 0x24e445785ed0576))) (q (q (w 0x1a8c37b88311402 0xb4c17b8b2d0916 0x1f5a2fbc5d11226 0x82c10a8789036a) (w 0x28d442a88970bee 0x178a2fbc85505ee 0x350c4bd45e3976e 0x6ec7438e548f0f)) (q (w 0x256e265895a8f13 0x13ba51ac02514b9 0x1b9439d873d0112 0xdac26584ac95c7) (w 0x1d0c5da84f69653 0x41c5ad86930762 0x2ecc34881d29697 0x144437289691876)))) (q (q (q (w 0x1a46011890283a7 0x101a5acc4271875 0x30a2203c457013e 0x9f44d24b5b8e96) (w 0x106c0228d2a96ff 0x2cb413b8bb2970b 0x32425d3cc831712 0x37925daca9d0872)) (q (w 0x18dc5d94bb783c2 0x3a345db82ec8c6f 0x1eb25dbc1690402 0x318a5f1c7ed0c2e) (w 0x1fac58f86630ac6 0x12c43f3859517c6 0xf14648898106ca 0x1fb426a8a9d0986))) (q (q (w 0x2f8e3ef807509b6 0x1c9c3eb83050015 0x27b41d481ed0426 0x4fc37e83910cd2) (w 0x9dc30f817b0396 0x253c3cf85ed0b7a 0x130c2ca85d10f5a 0x239c1fc877307ba)) (q (w 0x1d43f486630ed6 0xf1c1d884db0fda 0xf1e3f38a9d0fbe 0x136c26a84b1163d) (w 0x1f7c4c683c70826 0x2d4a1e3c56f09aa 0x1d433188e70ea2 0x1fb426a87df131a))))) (q (q (q (q (w 0x7b45b3441389b6 0x5241c8897d0416 0x2d4c2dc8199039e 0x1dac64085bf0af2) (w 0x18641d8877311ce 0x104c1fc86630c36 0x1fac2b285950f5a 0x130c24e87e7078e)) (q (w 0x2a741ee84db0fda 0x32ba0f6c7e900ea 0x136c331876b172e 0xec41c087e900ea) (w 0x13544c681ed1302 0x1f7c4c68be30fbe 0x27643ea41ed89aa 0x1f6c06e87e2878f))) (q (q (w 0x104e16981311a76 0x1fb43f586170f5a 0x24242598ee28c33 0x8ec62d860e8e4f) (w 0x1c9c3ed82f705c6 0x1a1430a82b51efe 0x4c435187ad129e 0x1d643f186690fba)) (q (w 0x100426c84c30c32 0x136c3f687e703da 0x11443538c2a8c33 0x185c0eb8cdf0cea) (w 0x1c145c48e2e8d4f 0x9cc3538c3d0a06 0x167c0bf807b0f0a 0x337c37e826c8d4f)))) (q (q (q (w 0x197432d85030bb6 0xfe43cd86170d4e 0x167c0bf807b0f0a 0x17f42b18cae84db) (w 0x1f8c5b4844b0962 0x1e343c2863b04da 0x185c2ab83f900f6 0x2a741ee84c30fd6)) (q (w 0x1fb430c85750b62 0x12c45f445fd89b6 0x136426d85fd061a 0x11a258c61909aa) (w 0x1f6c334855d166e 0x12c625885fd85a6 0x2c6230cc1310fc5 0x1c643d346a788da))) (q (q (w 0x10ac47a866306ca 0x1c9c3b58aba8e4f 0x2bec2c347278cc6 0x198c3b589c50ac6) (w 0x2b043f547518096 0x1a1c61e879b0896 0x1744283830900fe 0x1d4439387b480ff)) (q (w 0x2a7426c807f0fa6 0x7b426d87ed09aa 0x1f742ae85590bfa 0x1fe25887e90cd2) (w 0x1b8426cca470fad 0xec41e5800b1522 0x1fa4635846d019a 0x185c59643cb8fb6)))))) (q (q (q (q (q (w 0xbdc1e587eb0ab3 0x1fb454e80d30fb6 0x1f742a985fd09b6 0x12c43f485d10cd2) (w 0x37da1e5c07f0fc6 0x11b41d88b1f0ac6 0xc242ac87eb18d6 0x1fc3f183cb0fa6)) (q (w 0x19a42a987dd0ba2 0x136c3f684d50bfa 0x38ba03fc4b10fd2 0x187c3828dff1906) (w 0x1eb4212877304ee 0x17443cf83f912c2 0x1fa454e83dd0986 0x1fb42ca84b103da))) (q (q (w 0x1fe03f87e709b6 0x1f6c1928ad70fb9 0x17f403f41ed85a6 0xc9602b88ec80ff) (w 0xf2e24d84910c1d 0x1e9a248c23b1d19 0x212402344b19806 0x7b43ed87d9005a)) (q (w 0x371c4dc41ed85a6 0x196226dc7d9016a 0x1fa42e888af085e 0x2d4c0a785630f12) (w 0x24d41b287b50af6 0x7b4157807f097e 0x165426d8a490fba 0x26da0a7c6650fda)))) (q (q (q (w 0x8840a787e7186e 0x28a406c89350f6a 0x1f7a0a7c7dd00fe 0x1f7410a8383064a) (w 0x30dc3f387d9097e 0xaa4373432580fe 0x53c3eb81ed064a 0x35400587dd0672)) (q (w 0x350c4db414f9446 0x3640a787b5025e 0xaa64e787ea829f 0x1faa192c2210f51) (w 0xbd44a4833993de 0x36c06287e30fa6 0x53c3ed87dd0fb2 0x25b4283863e885f))) (q (q (w 0x1f4c1108d450dda 0x3143da844b0fc6 0x2d431784bd01b6 0x53c3ed87dd085e) (w 0x47c3e9442f80fe 0x288c49a44db8256 0x136c0874553885e 0x53c2178a230fb6)) (q (w 0x1f742a987b50442 0x88408c8954829f 0x8ec7938d72885f 0xb8c15a83a91c62) (w 0x22ac5d987d70416 0x1f743f482f71286 0x18f41a085f089b7 0x1f3c13685128aa7))))) (q (q (q (q (w 0x11f42a985950b3e 0x4542b0841d1586 0x196c2ec84db0222 0x1e343cd86df09f2) (w 0x1eac50087b50dda 0x20c421783eb18a2 0x1fb417b85590c2e 0x1fc2a087eb0cca)) (q (w 0x53c3ea87dd03da 0x1824155426d8fb6 0xd942bc84b90292 0x15ac3f38b530b2a) (w 0x6643aa89cf0b8e 0x1fa42f982e50cfa 0x3c5c2e785db056a 0x1fb41a083a90582))) (q (q (w 0x239c50087dd05ee 0x2d4c3f344db9062 0x2c3aa89530ad6 0x114c3228c830726) (w 0x18f432086150c42 0x82c2f987dd0bca 0x8ec1a68ac28a27 0x13e430a82e30ac2)) (q (w 0x38c428989130cb6 0x24e410582150fae 0xbdc13687e909b6 0x26a436f883111ce) (w 0x306c1fc878d18a2 0x1f6c0f686a30dee 0x1ed408886650fda 0x1fc3ee87d50232)))) (q (q (q (w 0x2c4c414434d829e 0x13e42b08ac308ca 0xd345968a790c2a 0x9b40f68c511352) (w 0x4643da82f70222 0x1f6c0a7807f0faa 0x26c1fd434d8fba 0xea45d944db981e)) (q (w 0x15b43f445138fba 0x63c2f688b50ba2 0x1bcc1038a010416 0xbdc2898a7102d2) (w 0x7b40c7c5930fba 0x19943ed826d069a 0xec463587e28bcb 0x1fa43ef8735138a))) (q (q (w 0x369c6ac85631412 0x29c40b4873f0dda 0x1f742f282f70a26 0x7b4136834d0fb6) (w 0x2a2c00745e58cca 0x5a44ee8d5906fa 0x7b417b818f0a26 0x1f743ed826d069a)) (q (w 0x2b4a0c7c5e50cca 0x3d844e987e30136 0x26c493830a8bcb 0x17943ef900516ee) (w 0x85462686ed0d26 0x1f7426d818f0fae 0xd343ed814f0faa 0xfe20c7c07f04da))))))) (q (q (q (q (q (q (w 0x1bb4626430b83da 0x1f6c3ee82150616 0x7f400544db869a 0x1ed42438a950882) (w 0x255421785130416 0x53c3ea87dd05ee 0x1fc136834d0fb6 0x19940f684db0fae)) (q (w 0x2cb464183ae83fb 0x309c17b8ce1084a 0x1fb42ca895517a2 0xd343ed87dd0cca) (w 0x1bb40c787e703da 0xc2c0fe87df0ee6 0x16c61a82e4875f 0x338460d86df0432))) (q (q (w 0x31444aa80c105ee 0xd343ee87ed1186 0x7f43ef86ed03da 0x1fa46c787e30616) (w 0x1f5403f826d075e 0xebe33287db029e 0x3bc610848d1ddd 0x1b2462688050cba)) (q (w 0x3c1c785190fa6 0x7f41d784f90852 0xc2c376868f0f36 0x9b42f9834d031e) (w 0x1f740f6807f0fb6 0x1f5c1058e5481df 0x29e41a583470fd2 0x1a5434989a90dda)))) (q (q (q (w 0x146404d89b5020a 0x1f740f6807f15a6 0x13e4077814f0faa 0x20ac22588fa831f) (w 0x3c20082131042 0x7b403f818f0fc6 0x63e27c80ef029e 0x13e40f687ab1d45)) (q (w 0x1f5a0c7c18f0fd6 0x28741bd41fd8d22 0x2e422586e50e76 0x330c54182130972) (w 0x3c2008377087a 0x1fc28c8ce90fc6 0x13e4077814f03da 0x1f740c783090fa6))) (q (q (w 0xc2e2b289c484db 0x18c0fc81551741 0x1fa43c487d7042a 0x1cec36087690616) (w 0x1f7c37286a318a2 0x13ac63d87e70ae2 0x1f8c1c7826d0fd6 0xc243e9851919d2)) (q (w 0x1f740f6807f031e 0x13e4077814f0faa 0x1f9c692858e82ab 0x12c42c9859506ca) (w 0x8543eb89f70f3e 0x118c3f188af0416 0x7b422084430fbe 0x1fc0aa80ef0fba))))) (q (q (q (q (w 0x63e2d886650fda 0x9740c3c9f7030d 0x8543f587d7090e 0x2c8428985590416) (w 0x44409a87d30612 0x1f742e8818f0ac2 0x1fc0aa81ed01de 0x37620c7c6650fda)) (q (w 0x22ac136c20b042a 0x4d43e9834d8612 0x7b407787dd0222 0x308a1bbc18f0fd2) (w 0x2cf462484651602 0x1f4a1bdc9fb0016 0xdee1bd86d1019e 0xd0c2f78bb90be1))) (q (q (w 0x1a8c1fc86f70ee6 0x1fb43ee837b0752 0x1114221826d08fa 0xddc2b084411586) (w 0x7b403f818f0fd2 0x3bc0a787d50fba 0x17b20c7c66502aa 0x1bcc32d8a010c6e)) (q (w 0x1f5a136c34715de 0x9b41058215030e 0x15643f5848704ba 0x144c1a687e90ba2) (w 0x44409a87d30612 0x1f740c7841d0ac2 0x1fc0aa81ed01de 0x2c5a03fc6650fda)))) (q (q (q (w 0xad43eb8c6f15ba 0x1f640678b7d02fa 0x4643f68221105e 0x88408c88ab096a) (w 0x3bc332807f0f6a 0x7b43ee814f0faa 0x1faa077c66900ff 0x113420441359b46)) (q (w 0x278c25784c90a92 0x1b94397871b06d6 0x245419f88da829f 0x13ec27e86a482ab) (w 0xb4c006814e82fb 0x43c3ed800b0136 0x48c06280c70186 0x4443f28fd5066e))) (q (q (w 0x25ec0888d42829f 0x48c0a787e1030f 0x53e3f28fd5066e 0x63e0a582f3146d) (w 0x3f5419b87870245 0x24520f6c1110fca 0x1740d0819b067e 0x13f420f853880bb)) (q (w 0x3f5402e8ab68337 0x8c6d18a4680bb 0x31c061810f0016 0x66c37f805d0fae) (w 0xd941b3836d093e 0x1fac22b8fd50222 0x151c276405d88aa 0x312a0cdc3b90812)))))) (q (q (q (q (q (w 0x108c20f854917d6 0x1854404425d8812 0x1fa45f789970b9e 0x9741d883b709ca) (w 0x1cec062805d0336 0x1b943a1871b0e5e 0x1f6474e86a307f2 0x1f947ea83370246)) (q (w 0x53c3f3844b0222 0x7b43f084550fd6 0x43c56287e080bb 0x208439785450f0e) (w 0x3f541198e9d0dca 0x57c3eb414f8222 0x8cc02e814e82bf 0x1f947ea83370246))) (q (q (w 0x12c57d405d8222 0x2c1a0a7c43b07de 0x9420d819b8762 0x31408780c30016) (w 0x1743ef86e50e76 0xcdc09182331d3a 0x17608887e51faa 0x48c02e80c90fc5)) (q (w 0x1763f28fd5066e 0x26c091c06315bd 0xd9452e84c10fbe 0x15b43f381530afa) (w 0x1f640038d390ac6 0x7b633188e708da 0x9761d88cd70fbd 0x7b4136c0cd0015)))) (q (q (q (w 0x91440e41ed805a 0x1b043b58247047a 0xb4e351866315fa 0x97219fcd330fd5) (w 0x17fc2b18b251ad2 0x1b9403d871b0f0a 0xb5c1ac425d8fae 0xd3601681111252)) (q (w 0x1c642e580631e45 0x31c441887e90fbe 0x1f5c0e0800b05a6 0x8ac06880cd03d2) (w 0xd6407f806f0fb6 0x514143828b01a6 0x7a60168e9d0fb2 0x11b406684991bdd))) (q (q (w 0x7a431686310517 0x1e1c3ea802d0cce 0x1f9402e87dd0222 0x2ae4145862c83d3) (w 0xb40f4831b0cce 0x1743ee81110f0e 0xa2e3338b8083d3 0x6043f480d103d9)) (q (w 0xd64069822b0fae 0xa2c333893b0c56 0x18540f484f90a36 0x1e1c3ea802d1d3a) (w 0x7a602e87dd0222 0x2e45ec8c710fbd 0x183c47d808d0986 0x3a742368ebf1526))))) (q (q (q (q (w 0x2fea046c4f9005a 0x9a66ce826908de 0xa3404d82b50be9 0x147423780991526) (w 0x130c1d18ff48133 0x2643c18dee8517 0x146c3ed824704d2 0x13e4618828b0fd6)) (q (w 0x1fa406987e50fb2 0x2343f586170302 0x1fb43f287871d3a 0x147461884f9005a) (w 0x133c66f88cc811b 0x155c31e85490a8a 0x1e6c3c687430c2e 0x91c12e409987f2))) (q (q (w 0x2534374830f05ba 0x20243f481d701a2 0x1f6407581810f56 0x97630b87dd005a) (w 0x9742a385090bc5 0xafc1ac820b0456 0x44474e8099056a 0x1f743f5802d0fb2)) (q (w 0xf5a12ec7e500ba 0x31c402587d703da 0x2c07f806f0456 0x2514068828106b2) (w 0x11b4066860f01a6 0x3a743f6808d04ba 0x7a43c387d5005a 0x9ac02e87dd0222)))) (q (q (q (w 0x1be02e87dd0cce 0x183c06680d31289 0x2f942c4408d88da 0x2644548785047e) (w 0x2343f5861700f6 0xd6415a81850326 0x199c3f6834d045e 0xb474e87d900de)) (q (w 0x1f7408887870faa 0x1be0f487e500ba 0x1faa046c2ef0d4d 0x1a8c342808d1292) (w 0x1bc17783150fb6 0xb474e87d903d2 0x1be02e87dd0222 0x1be03780c90de1))) (q (q (w 0x4440378a251fb1 0x82c67b406f8fca 0x77c03c8077083a 0x2360168e9d0b26) (w 0x10741fb84b10fd1 0x163c1b2837d15f6 0x3fe3ef802d1d3a 0x3fc0a482ff0d95)) (q (w 0x1f643f582471512 0x2bf43f440ff805a 0x15c443187d70b9a 0x26c020804301fe) (w 0x3643ed8247021e 0xb43ec87eb011a 0x1f6a046cd430076 0x246c3eb40ff93de)))))))) (q (q (q (q (q (q (q (w 0x2c06c80fe83bf 0x350c00587e3011a 0x234056810e811b 0x1f7408887d31fb2) (w 0x23603787e500ba 0x130c04d84bb152d 0x2f6456f844b0e36 0x18c21388210dca)) (q (w 0x3fe3ea802d0fb2 0x106c1b289ed0055 0xec454487e702a6 0x1b943ad873b09da) (w 0xb474e87d900f6 0x1f8c02e87dd0222 0x1f9407f87df00de 0x1743ee802d1d3a))) (q (q (w 0x1e1c03787e30222 0x1faa015c111011a 0x7a64a480ff8a5a 0x1fac3058b4d0fad) (w 0xd6415a82d90132 0x112c0f482ef05f6 0x1f5c11584ff1042 0x1fb403787e30d7e)) (q (w 0x3a743f287d90cce 0x44402e87dd005a 0x7a427f802a83d3 0xae03787e30fca) (w 0x7a64b68b9b0fc5 0x7b63de8055106d 0x9763e8805510e5 0x2232134cfed0d05)))) (q (q (q (w 0xa0640f87d10236 0x1f82145c12d021d 0x184c3f5428d81de 0x112c2b185fb061f) (w 0xd9e1cd828c869b 0xb8a1b6c0a70519 0x16fa17cc2f90486 0x15bc5c28d33137e)) (q (w 0x6640dd82eb112e 0xec420080751126 0x8221bbc3830836 0x3a21bbc3771382) (w 0x1c0028a5d1a7e 0x19542ff40e98706 0x198c3c2876b0b72 0x91c2b2894900f6))) (q (q (w 0xc1469c88430fd6 0x224c44b856f1a56 0x1c002840100ea 0x21541c1841b0762) (w 0x822074c37701d2 0x36fc3f543779522 0xe8e2ac886086f7 0x35bc40789db18c9)) (q (w 0xb0c5e68f16875f 0x1c1464183430582 0x60008dfa87af 0x1f721f7c0630c49) (w 0x24e4406405d80ba 0x185c3d143f7901e 0x1764404442988aa 0x2f1c205443d8a0a))))) (q (q (q (q (w 0x110e04d85f48817 0x32cc12381f31689 0x11b43f544458662 0x99e2f9826688c7) (w 0x1faa12ac2550fd5 0x9643f5425784ae 0x11b631487ea84b3 0x1faa23ec60d0fd5)) (q (w 0x15b43f544878c1e 0x12d649887ea891b 0x1faa25dc5f30ae5 0x18243f544db8c0e) (w 0x11e62f9847889d7 0x1faa232c4650fd5 0x11ac3f5446988d2 0x11ee2f9847a88d7))) (q (q (w 0x1faa239c4730fd5 0x97c3f5447188e2 0x144e2f9870684bf 0x1faa28ec5f30ae1) (w 0x2ccc3f5452d95ca 0x15c65f487ea8adb 0x1faa2b9c8bb0fd5 0x2b543f545d99752)) (q (w 0x17965a787ea8bc7 0x1faa2fdcc8d0fd5 0x17cc62145fd97de 0x18265cc87ea8c0f) (w 0x1faa305cc670fd5 0x33bc3f5430d861a 0x183e69c87ea8c1b 0x1faa309c5f314a1)))) (q (q (q (w 0x17cc62046259a6a 0x18ae59887ea8c53 0x1faa316cd070fd5 0x37ac3f5462f96c2) (w 0x190649187ea8c6f 0x1faa322ca7b0fd5 0x39b43f5465596be 0x1a9e72f87ea8d1f)) (q (w 0x1faa365ce790fd5 0x30b43f546e1921a 0x1ba663087ea8dcf 0x1faa379cd290fd5) (w 0x3b243f547079da2 0x1cfe77887ea8e4f 0x1faa3a8cb5d0fd5 0x33443f547839e6a))) (q (q (w 0x1ea67a687ea8f4f 0x25023d6cf2d0fd5 0x1d643f548098be6 0x20762f98d0e8eb3) (w 0x87a244c4890fd5 0x17cc3f8421f8be6 0x14de29b87ea8fe3 0x1faa35ec5f30d79)) (q (w 0x17cc0e3482b93fa 0x212645c87ea838f 0x1faa007c00f0fd5 0x7743f54863944e) (w 0x22a663587ea83bb 0x137a409c8130fd5 0x17cc14144df8be6 0x9962f982648507)))))) (q (q (q (q (q (w 0x1faa45ccb230fd5 0x2a043f5478b8f16 0x23364eb87ea9177 0x3032484cda70fd5) (w 0x84c3f5490d8be6 0x231646287ea8427 0x32a224bc4970fd5 0x2eb43f549138be6)) (q (w 0xa8e2f982a29247 0x1faa493cabd0fd5 0x37843f546278c4e 0x21c62f988709253) (w 0x1faa498cd8f0fd5 0x38743f5426184c2 0x250668187ea9277 0x1faa4a6ce190fd5))) (q (q (w 0x2afc3f5497d99ea 0x222e44587ea9303 0x1faa128c5f304a1 0x17cc50147998f32) (w 0x265e5bc87ea8be7 0x1faa4dbcad30fd5 0x5343f549bf9c2a 0x193632687ea829b)) (q (w 0x1faa273c4e70fd5 0x396c3f548fd91fa 0x27167a787ea9383 0x1f021e5c3cb0fd5) (w 0x69442e47eb9f16 0x275409886be939f 0x21f44448eab09de 0x4c46f349d781ba)))) (q (q (q (w 0x276e098887c93b3 0x1d0c4b6863f0fc5 0x112c41049dd943e 0x1a0c26189bb097a) (w 0x371a4f7cd530aa2 0x284c4f749f78166 0x2764088823900e2 0x8a409d40718332)) (q (w 0x81c48181af00e2 0x2814059810f0412 0x3744fb8665018e 0x1544410887c80e3) (w 0x27ee27582ec93df 0x112c4ec811113dd 0x349454884c313b3 0x19945028071004e))) (q (q (w 0x43c06e80c7000a 0x2762038c9f70166 0x43c2ae84c313ee 0x349406e8a910166) (w 0x15745028005004e 0x31c00280271a4a 0x2766059810f01ba 0x21724f7cbdb1119)) (q (w 0x1f4c4f7882f069e 0x2084225863893fb 0x217442d88650aa2 0x22140748ab29407) (w 0x3a6372882f0e76 0x284e00283831a55 0xa4661b82910c09 0x3ec4fe80e91405))))) (q (q (q (q (w 0x12f422583fc81d3 0xa44074855d1552 0xfe437286ed0e76 0x81c481820b1426) (w 0x1f6403880fb13b2 0x43c08880dd018e 0xc8a038c9f70166 0x217c42d88570aca)) (q (w 0x30e44898a9081d3 0x3ee01380dd000e 0x112c50289dd13ad 0x81417580fb061e) (w 0x5ac2b780c70222 0x252c06e8a13021e 0x1c41ab80b300e2 0x1c468980b3021e))) (q (q (w 0x1c468e80b3021e 0x20ea038c0b3021e 0x141c6da40fb8262 0x1c45c541318262) (w 0x185c31e407181aa 0xbfc2da82e48523 0x185432e455d8a0e 0x140de891a8b6b)) (q (w 0x27667bf8b7c93af 0x277633185651e3d 0x27de03a886d10de 0x27f643e84cb1109) (w 0x280e04d89a51f2d 0x284e40b88e50bdd 0x2876360877d0fd1 0x17b2511c5951c99)))) (q (q (q (w 0x20ca513c5ef1596 0x28a6428884f1f86 0x24b2078c43101e1 0x25c4423492d884e) (w 0x91c2fa4a51909a 0x2a061238afc94f7 0x2a0e65d872b00f5 0x2632548c03716ad)) (q (w 0x2a4e25c841908ca 0x30fa54bc1990bcd 0x12343c44a9d8f12 0x5ac2b18a629553) (w 0x185431e4a638d1a 0x21c13886769567 0xa62138c299053a 0x253a33bc29b1e12))) (q (q (w 0x2cec3ed4ab78996 0xe761ce8d489577 0x347a222c44515bd 0x2afe4da8abd8cd2) (w 0x21f2560c1210fc9 0x7e2562c7fd022e 0x3ce433a814b0422 0x21243074acb8206)) (q (w 0x113c24587a28c1f 0xe5c1b48576889f 0x1acc22a8018872f 0x276c6a9401982fa) (w 0x3ee19880fa8aef 0x185c2ab8295150d 0x1f8c3f684551506 0x240c25d42958fb2))))))) (q (q (q (q (q (q (w 0x28141348d528663 0x276e7b3888c8f47 0x26e2569c2bd0689 0x2b5668d84bb16c6) (w 0x12ec4dc816b1531 0x1a444dc4a99821e 0x2b541ab810f1532 0x186630c8cb48d23)) (q (w 0x1a4454ccb2b040d 0x2a1e22a8a868d23 0x219256bc3a9121d 0x82c54c43a38746) (w 0x2a664b787dd15ae 0x1cac06e8dad1435 0x12ec4b787e100f6 0xedc4424ad79a36))) (q (q (w 0x297c41783e51eda 0x31c08888711822 0x1afc4ea810f01ba 0x2b5a1f2c6a30dee) (w 0x25bc3f083e50136 0x2cac103820b1a36 0xf963488ad51532 0x24d402e80dd0f45)) (q (w 0x66411c8025018e 0x82410388e90b22 0x12ec706896f15aa 0x1a441f28d1b1656) (w 0x5a419885f28d23 0xcc63eb8ad50d22 0x2772348c6c91519 0x132c4d947a38ba2)))) (q (q (q (w 0x2dc128496f857a 0x2a3621a8bbc84a3 0x100410980e108f5 0x13a627485309533) (w 0x211256ac41d0bdd 0x325c0054ad797ae 0x23c2598a9515bb 0x3ae42208e248967)) (q (w 0x152c03d872b0956 0x1f8452e83050fae 0x2ec010801d1486 0x112c04d840100ea) (w 0x2a5625987d5011e 0x1d4372869b1561 0x356a558c7d70802 0x2ac4103820b0d92))) (q (q (w 0xb404d80bb003a 0x23c66d8b430faa 0xf1a05dc4b3152a 0x336c05d87c51266) (w 0x2ee2598aa1005a 0x3682259cbcf0dc9 0x2ee04780bb096e 0x1a4634886c91089)) (q (w 0x1b263e48f8f0a61 0x106c20e83b109d1 0x2f2274c0251486 0x13fc27440bd8176) (w 0xec457a44e98fc6 0x106c20080750fc6 0x2a5622580bd096e 0xec454a8bdd10f9))))) (q (q (q (q (w 0x112c20080750836 0x12dc52e80bd096e 0x26bc05e4a95817a 0x16e40e786b8935f) (w 0x26be27a89ae9563 0x31a2572ce090301 0x1f3205dc0bb011e 0x1f1a577c7bf05a6)) (q (w 0x12dc6954afb8c7e 0x2f405d8a95135e 0x2ec07780bc8177 0x2cc25b8adc8177) (w 0x106a05ec0bb011e 0x36c00584f5004a 0x2ec04780bd08f6 0x6ec1318644817b))) (q (q (w 0x106c695864b0b86 0x2d0c01282070412 0x19120ddc08f0016 0x192c10482630b0a) (w 0x325c54780411182 0x19a433281bb01b2 0x119405d8441011e 0x2f64c680bd08d2)) (q (w 0x1b4c2778a190539 0xea437286a30e76 0x106c1d883d9026a 0x26c3ec8665192e) (w 0x2f43eb84390896 0x2634234840100ea 0x2f464b8b42817b 0x6ee1b284b2817b)))) (q (q (q (w 0x26c2008075017a 0x11943f086690896 0x13bc3f140bd931a 0x2cc06e847a8873) (w 0x23c06c800b011e 0x2aea4d7c0bd0176 0x26c35186d31492 0x325a524c40100ea)) (q (w 0x19945244a95896e 0x19a405e89af0fb2 0x106425b80be817b 0x2f605e808f1486) (w 0x2f4058808f0ec1 0x1a046c847618176 0x3143488a670fba 0x100403a800b01b2))) (q (q (w 0x1f824d7c441005a 0x1d82524c0bb016a 0x2f405880b5135e 0x2a05ec0bb011e) (w 0x2d4058808f14ce 0x272442247618176 0x216a4d7c85d10c2 0x1bdc4b6834b0c7e)) (q (w 0xd2e02e874f0e86 0x222410a81a31495 0xd2c67f885d1b66 0x11ec3d38691140a) (w 0x36c46080430082 0x2f422580c500ba 0x1d843eb80b1005a 0x2a6420e840100ea)))))) (q (q (q (q (q (w 0xd2e04780bb016a 0xd2e1a5866f0175 0x11ee29289a70951 0x112c04d81bb0831) (w 0xd2c20080751492 0xd2e05e87e48377 0x12a605d80b317ed 0x1d42258af50fc5)) (q (w 0x2b4448540758802 0xf3c03a463f950a 0x1d61a583b10952 0x1d46b184f507b1) (w 0xf0c23a44a98376 0xf34274476186c2 0x1d405f87610952 0x6ec047844b0696))) (q (q (w 0x23e1238a4480eb 0x6ec01284b71599 0x17203ac0750836 0x1d405e8e250cce) (w 0x10e203ac0bb0166 0x1d4255872913aa 0x2cc3f0844b0136 0x106c27a83b10176)) (q (w 0x358a03acbf7004a 0x1d603a81bb152a 0x1f9205dc4350c7d 0x3ec14a40bd92ba) (w 0x6ee13e864081f7 0x2ecc455848b1ddd 0x103214acb2d11e2 0x35fc4ab434b8816)))) (q (q (q (w 0x39ec019440b901e 0x401221ac1450596 0x135c21ccb7700ea 0x12ae2c98ab28953) (w 0x35a2274c1cd199d 0x1834629463f891a 0x23e2306c48d0872 0x135447c47298706)) (q (w 0x354226ac3810872 0x11d42b84435886a 0x161c1868d2506be 0x1409a848d0cca) (w 0x10641ea4587800e 0x16bc479835d0c56 0x15cc0c486650e92 0x161c246816f026a))) (q (q (w 0xc341af85708ec3 0x199418648f38cca 0x1b0c23e48f986be 0xd8c25f85a5054e) (w 0x25f447988f908ea 0x4d424682a907e6 0x23ce00487610ae6 0x16bc47cc35d0c55)) (q (w 0x23cc0228d2d0ea2 0x4d42b98189091a 0x51432241898ec2 0x139c00581c104be) (w 0x161c2468caf1a4a 0x62409a876102d2 0x97c00541c18cca 0x1b0c30448f38bca))))) (q (q (q (q (w 0xfcc1ea897d1526 0x19940e082a90f4e 0x161c3b0818911e6 0x19942b84189891a) (w 0xdf41ea800908ea 0xfcc3d3836306f2 0x19520e0c189091a 0x16bc013800b07a2)) (q (w 0x12342f081411cce 0xaa4235846506fb 0xd7c0c483f30f4e 0x161e332848d0382) (w 0x16bc1538a9d0de5 0xdf40a084bd1cce 0x25f43d382a90bc2 0x17941af818907e6))) (q (q (w 0x161c332848d0382 0x8140a08e0e854f 0xa9c12f85e11d0e 0x17941af83f30552) (w 0x706332848d0382 0x98a153c37918d9 0x11c400545878562 0x15c470983870c13)) (q (w 0xa9c5b9835d0cca 0x17f40228189091a 0x2d9459a42a78382 0x199412f82591c22) (w 0x2dcc1c2856d0016 0xa9c1af83610bca 0x62424685fd008a 0xd8431542a78382)))) (q (q (q (w 0x15b60e082a70b82 0x12340a18255187d 0x34b40b282628cab 0x59624689090caa) (w 0x16bc38a81430b0d 0x5962468165073e 0x19143d481431c1d 0x2c3a481bf02ca)) (q (w 0x384c25b838708e2 0x62424686650ae2 0x15b40e082a70b82 0xa9c2e088f882cb) (w 0x31d40b241898382 0x70415385c10312 0x169c31841658ada 0x16c08341898286))) (q (q (w 0xa9e09387868383 0xe7e0618d8312f1 0x15b608288a50689 0x1dc66d83c71765) (w 0x51c15a818b0322 0xc5c18c896b0d96 0x1b8417780f301f2 0x11e01680c7008e)) (q (w 0x7fa079c87110b1 0x4645be40f9844a 0x14642b0418b8442 0xf340718e168323) (w 0x107c29840e397a6 0x6fc0db8d1483ff 0x240c0c18172836f 0x49c36c41838fae))))))))) (q (q (q (q (q (q (q (q (w 0x8963d687d6837f 0x15422c3c96b154d 0xfe43a185250102 0x1f24217884c8103) (w 0x1f5a2e0c85d102e 0x1c3c3f042298452 0x11f2322c3650702 0x25f46af44ab8956)) (q (w 0x303c304465586c6 0x19241864609897a 0x303c1c3893b0ae6 0x14044dd46c3800a) (w 0x15c236cc5510f1e 0x12340048471132e 0x195423284bc8e2b 0x1c544e5465592fa))) (q (q (w 0x123432a83f30d86 0x1c562468a5a8cab 0x2c304847111f9 0x182636186550e2a) (w 0xca232acbbb17ad 0x2f5a3b0c6a300c6 0x23da3d6c3370752 0x1c43eb48598136)) (q (w 0x131c1d984ee90e3 0x9e21d9c455099a 0x104c67348a59352 0x104c710881e91e7) (w 0x23f620986e491f3 0x5f2351c4130d45 0x1a6c21181c11e72 0x104c372878f0aa2)))) (q (q (q (w 0x5f41c984b09277 0x2a2a1c4130a86 0x352c77e497d8912 0xa6c4ce8104932f) (w 0xe1c09a499d8826 0x2a22361c6c30046 0xe0465749a7941e 0x272e34282e49393)) (q (w 0x8ec4d485b5090d 0x29c2ee89730d2a 0xa5c25745b585fe 0xd622eec4130742) (w 0xd2a170c20105c2 0xd2e20986e50e36 0x1822372c1691381 0x53476740ad815a))) (q (q (w 0x204c2ec825f090e 0x10741a5447188e2 0x7e620981f88697 0x7d20fbc41303ed) (w 0x104c0fd41f58826 0xd26209834883f7 0xd0a1a3c413068d 0x104c08243438826)) (q (w 0x4262098108820b 0x42a083c413020d 0x104c14d410b8826 0xa76209829c8537) (w 0xa621a2c4130689 0x104c14f42998826 0x152e209854a853f 0x15422a7c4130a9d))))) (q (q (q (q (w 0x104c57a45518826 0x29262098af8941f 0x2c522abc4130aad 0x104c2fa4a4b8826) (w 0xfe620983f88beb 0x2f6235dc4130d75 0x104c03d4a938826 0x1afe20986be80f7)) (q (w 0x2bca331c4130cc5 0x104c39e4a958826 0x285e2098a168e7b 0x338a3d8c4130f61) (w 0x104c3c74a998826 0x9d620982748f1f 0xe823cfc4130f3d 0x104c34143a18826))) (q (q (w 0x14ce20985328d07 0x34da0d6c4130359 0x104c3d54a9d8826 0x22be20988ae8f57) (w 0x233a455c4131155 0x104c46948cf8826 0x236e20988da91a7 0x253a488c4131221)) (q (w 0x104c0c0494f8826 0x258620989608303 0x3fd24b4c41312d1 0x104c4b84ab38826) (w 0x26ce20989b292e3 0x3622380c4130e01 0x104c4104abb8826 0x2b362098b389043)))) (q (q (q (w 0x29c2515c4131455 0x104c5634a718826 0x2b462098b7c958f 0x30f256ec413196d) (w 0x104c10d4af38826 0x278e20989e28437 0x1dc257ac4131981 0x104c59647718826)) (q (w 0x16fe20985be95f3 0x3da557c413155d 0x104c61d40f78826 0x1e5e20987969603) (w 0x2472475c41311d5 0x104c2c1491d8826 0x2c4e2098cb48b07 0x14d258ac413177d))) (q (q (w 0x104c6ef45358826 0xeae20983aa962f 0x3602134c41304d1 0x104c5d94b198826) (w 0x2c862098b20963f 0x302050c4130141 0x104c52f40c18826 0x258e209896294bf)) (q (w 0x16da591c41317ad 0x104c5ca45b78826 0x2cb62098e0a9657 0x1f3a598c41319ed) (w 0x104c32c47cf8826 0x19e620986788cb3 0x74a149c4130525 0x104c1d641d38826)))))) (q (q (q (q (q (w 0x2cce2098b4a875b 0x38aa571c41315c5 0x104c1574b358826 0x2cde2098b58855f) (w 0x33aa169c41305a5 0x104c21e4b398826 0x5562098154887b 0x2e9a1f7c41307dd)) (q (w 0x104c1eb4b438826 0x110e209844287af 0x10a2258c4130961 0x104c71044298826) (w 0x101e2098406968b 0x156204cc4130131 0x104c53a45598826 0x276620989d894eb))) (q (q (w 0x2b4a4b7c41312dd 0x104c55b4ad38826 0x1e8e20987a2956f 0x12ca572c41315c9) (w 0x104c53d44b38826 0x2a0e2098a8294f7 0x25da528c41314a1 0x104c5ef49778826)) (q (w 0x23c620988f09697 0x9c24eec41313b9 0x104c56542718826 0xe8e20983a29597) (w 0x19da487c413121d 0x104c57746778826 0x113e209844e95df 0xa5256bc41315ad)))) (q (q (q (w 0x104c0e042958826 0x15b6209856c8383 0x62a079c41301e5 0x104c040418b8826) (w 0x1b6620986d88103 0x1d8232ac4130ca9 0x104c3d647618826 0x104e2098a868f5b)) (q (w 0x347a543c0090171 0x4042d64b4d8202 0x2d660588dc6969f 0x37d25aec0711621) (w 0x1c41f24b5f9dea 0x10e44898b0480e3 0x2c1634e86a287cb 0x2d86684869b020d))) (q (q (w 0x2a3c10588ab0fb9 0x250c3eb4b65805a 0x336c016869116ca 0x2d9601680db136a) (w 0x2d92457c41d115d 0x1f625b2c0e101a2 0x10448d4b679292 0x2d941e78a89000a)) (q (w 0x3e0470f847a96d3 0x11ee3f086670fca 0x1a4c7c081050fa9 0x1a444d783470dda) (w 0x11ec63c87d3135f 0xfd463c84f70896 0xd9444f836311fe 0x3840688417083a))))) (q (q (q (q (w 0x2a3c1058b6501b6 0x1041048585198e 0x145b489010836 0xb344d743f5879e) (w 0x10741fa84490456 0x2d9406d80e1082e 0x2a3c10580d10fa6 0x1041048585198e)) (q (w 0x145b489010836 0xea42b643f5879e 0x367c23483a31d5e 0x19a427b86910226) (w 0x386c3328a8b131a 0x8242c28cc707ea 0x240420b889f0836 0x3840688041079e))) (q (q (w 0x2da45b2800501b6 0x29c4cc86ea8227 0x112657787b887eb 0x281a23dc41d0d05) (w 0x22a41e58263028a 0x385c575851d18ea 0xf3c0048cc70b96 0xf2e070804116ca)) (q (w 0x15b640b8b010fdd 0x1a6c0538adb020d 0x26be7c0873c9333 0xf2c2b780db0c1e) (w 0xef2547cb6501c2 0x381c2df87130ba6 0x210475888330cf6 0x1da4053809f1bba)))) (q (q (q (w 0x34410b43bd8d7e 0x2d9407086a30d0a 0x85e08987d70796 0x19ec2cb870b0741) (w 0x2a044278a2902a6 0x85c04e87e90e17 0x1d6c0838011077a 0x23f403d873d0d36)) (q (w 0xc42708401151e 0x3841e581130fae 0x44230421796ca 0x19d451b872106e2) (w 0x74439782110fc2 0x236c307826f048a 0x1ce44f488fd130e 0x20340d181531502))) (q (q (w 0x1384405881b1032 0x183c46042118ade 0x2d9407083cb0ade 0x29c22287da84df) (w 0x1f5c10887d90fc2 0x36c0188b650226 0xef607083cb04de 0x54c3858249053d)) (q (w 0x2b7c427885100be 0x1d6c35186d3088a 0xbe4565424980f6 0x25944288803041a) (w 0x27405181030e16 0x1d6c1de849d0492 0x1a8c03d86c10d0a 0x84410b87d904de))))))) (q (q (q (q (q (q (w 0x2d9401884010796 0x38406881130fae 0x34468f421181b6 0x1104581421781b6) (w 0x105c06d80d1042e 0x36c3ea4217879e 0x23f44cc873c8493 0x2a243f0811317e2)) (q (w 0x85c5b283cf0422 0x16d4401426f8492 0x213217ccafd1082 0x194417c887b0aa2) (w 0x126c243823b128a 0x15fc27c8a8b113a 0x9bc23486f30a2e 0x34408987d70012))) (q (q (w 0x105c20d889f01c2 0x85c5b28a890fc2 0x1041e787a70492 0xbfc48a426f8422) (w 0x1f5c75887f31066 0xef6053873c85f3 0x384068811305f2 0x2a243f08249042e)) (q (w 0xbe65b283cf0422 0x1ffc426824712e5 0x23bc46a84f90a66 0x34405383f50896) (w 0x107420d836501c2 0x9bc1248217082e 0x172c63a8a890fc2 0x8441e782f90082)))) (q (q (q (w 0x9be58281068423 0x20f21e5c44115b6 0x1fcc41983cb0eda 0xbe42e585cf0422) (w 0x105c20e82170492 0x44c02080d101c2 0x2a089c3cf16ca 0x12b20e4c1130392)) (q (w 0xfe43a14211880a 0x9262cd8756842f 0x103217cc2610c1d 0x2ac419143cb9aba) (w 0x239c33143cf876e 0xfbc3ef43f59c9a 0x1b2c24b82ac880b 0x314348440d9386))) (q (q (w 0x28cc158446181b2 0xad46624497840e 0x1bb43ed89390f2a 0x66401687dd07f2) (w 0x240c103820b0412 0x250c66d449b82ce 0x126c3eb802d136a 0x157c70b8ba48aff)) (q (w 0x157e2bf80b1021e 0x8222bfc563123d 0x6f43a48563147e 0x97c2bf87a88b37) (w 0x9ea2bfc59b0016 0xb0431180970482 0x19c41ad86a105e2 0x197a04bc1570d5a))))) (q (q (q (q (w 0x2a4a0abc2fd16de 0x482120c7e309fe 0xad455b427b8192 0xac18d87e106b2) (w 0x43c3f386f11a3e 0x2c3ed8df902d6 0x81c1028e55037a 0x166e02e81110fca)) (q (w 0x9f404c848d0c81 0x5cc18d8359056a 0x1f9448b82071a3e 0x4441358143005a) (w 0x1fb42cd800700ba 0x166e723800a82e7 0x20322dac48d0de5 0x2b32311c845023a))) (q (q (w 0x109c599464189f2 0x1ab604d8ba28ce3 0x40c65d85451599 0xc240e988aa8d97) (w 0x1c2e0a483a083a7 0x1c4e1b58e2711f9 0x2ff413983990ec9 0x1bb43a183470692)) (q (w 0x1d5e5bf8d3c8e43 0x1d963ae894715a5 0x17c42f781d70e41 0x1e565e587d68edb) (w 0x103e030836f081d 0x15423d4c4ff15e5 0x143c49d480b899e 0x23f434d81c11e72)))) (q (q (q (w 0x2276366807a8a1f 0x1b0417d81a11595 0x111435189491966 0x25220d0c02d0fb2) (w 0xb43ec81a105fa 0xb416c8fba8343 0xbbc07f86be85b3 0x8bc7fd83590fb6)) (q (w 0x120c410489f8fc6 0x10b400a8709118e 0x9242a48547084e 0x1654380857b11da) (w 0x1d6c1fc878d02a6 0x22bc64a424980f6 0x1526016860d0fd2 0xec42e785fd0fd1))) (q (q (w 0x109c6cc85ef1b72 0x1f9c2a487df00c6 0x23f43b9871b0492 0x82c3f1849d07f2) (w 0xc6c1ac822b0fae 0x1f643f6889f028e 0x44403787d5005a 0x3f64378866705b2)) (q (w 0x9f4243431b8a82 0xac3ed4549850e 0x9c2015c5410de2 0x54c1248e35041a) (w 0x64c0c28d590fce 0x1bc3f1849d02ea 0x2082106c2b50a82 0x9c62a482498896)))))) (q (q (q (q (q (w 0xac16e820d05ae 0xfe4351878d0da6 0x1f6433387ed0fae 0x1f8c27f831b005a) (w 0x2e12015c54100de 0x9f40b9847d1f5a 0x81c0c282d7050e 0xb4015822b040a)) (q (w 0x199c2a086f100de 0x302c243402b8636 0x242412488fb168e 0x9c40a38193030a) (w 0x130c39d871f0fd2 0xac3ef824111fa 0x3f6433382d9005a 0x1f8c27f831b0de2))) (q (q (w 0x147a015c54100de 0xc543ed824709fe 0x38d4354417385de 0x176c11f84d1099e) (w 0x10f42ab878d0f0a 0xfe403d87a90132 0xad427f86170302 0x1bc3f187ed0056)) (q (w 0x51c0ba802d0fb2 0x1bc47ec866705b2 0x51c11783590a82 0x5cc37882d90222) (w 0x3f6433387ed0056 0x1f642a0806f0fc6 0x176c34f4181805a 0x2643d587a9057e)))) (q (q (q (w 0x3f64075833709fe 0x1f5c0d0802d0fb2 0x1bc408883590456 0x3f643ea81730a82) (w 0x1f5a075c02d0fb2 0xad404c4173925e 0x1fb4015826b01d6 0x60403787e30cce)) (q (w 0x234090402b8a82 0xae01581870a82 0x36ca037c0ef0fc9 0x2452046cd4305ba) (w 0x1a8c34282e30822 0x3ae4ff87aa8133 0x30fa0c0cb5d0015 0xac0374187891a))) (q (q (w 0x11147e48ade8057 0x155c2978b3a8327 0x9264b38c78841b 0x9c608d8f8f15f5) (w 0x130213ecd710b05 0x172143c4bf1226 0x221a015c02b01de 0x188c42642d7874e)) (q (w 0x81c6e682088637 0x10462618438874f 0x1e403e818d005d 0x20344f4881a805f) (w 0x252419e8a7a80f3 0x63610e867480fb 0x35ba21ec7cf0c79 0x25c2222c7eb0232))))) (q (q (q (q (w 0x217442b8d870796 0xf2e47e871b0056 0x1302194c3290d45 0x1ea28fc4bf1aae) (w 0x197a297cb350cfe 0x17b409f854703a2 0x309422986fd0bd6 0x194c2f545418c3e)) (q (w 0x18ec2a08431158e 0x1dcc3c682bf0572 0x1afc1fc89611352 0xe1466a42b98996) (w 0x43a2a0c0051416 0x2f54410454780ea 0x2a6c28745db8e7a 0x143e1fc874307f6))) (q (q (w 0xdd635286b306e9 0x17b600980150741 0x21f22fec247053d 0x9d63fe885b04ea) (w 0x5ee0bd817703e9 0x7d604f84a30df1 0x1f5a111c2230fad 0x263c3eb41af835e)) (q (w 0xa7c11d834c8947 0x255a1a6c1531ede 0x1a343eb461f85e6 0x152c39782108c47) (w 0x21ca108c78f11fa 0x221444b881f0ee2 0x19ec72983968c77 0x2aa43eb4397889a)))) (q (q (q (w 0x19fe17b8a70889b 0x6207bc0f70fad 0x1e3c3978cbd0722 0x1e3a00cc8fd0aa2) (w 0x70437d4391883a 0x1c643a58423094e 0x1e3c052869d0e56 0x1a8c03d86630aa2)) (q (w 0x1f5a211c36b13c6 0x82c568469f9bc6 0xcec3ae46a9856a 0x71e0e388b48677) (w 0x1dd22fec0a70bf9 0x37f421384c50992 0x26ca359caf106d6 0x1c06407881f1ade))) (q (q (w 0x1cf44888b871851 0x25c443640198032 0x7d45ad8dfc8e13 0x1dd6218878e8ebb) (w 0x20543e3842f1095 0x255419d8804885f 0x1afc36f83f90dda 0x130c32085608677)) (q (w 0x23f43978111197a 0x6454880c08c83 0x23f439d883d1066 0x1f8447e869b0dd6) (w 0x1f3e43d8a508033 0x3042323c4550c8d 0x149c3e347eb8dd6 0xe9c69e452793fa)))))))) (q (q (q (q (q (q (q (w 0x22be17b8294913f 0x16da45ac5950571 0xd741c448d5888e 0x225c213879691f7) (w 0x1e5e43988851126 0x15b2481ca9510e5 0xba44394913945e 0x112c187491f9bfa)) (q (w 0x30a24a2c4b30476 0x7e20fac71b03ea 0x1d5c44f4965842a 0x100c276475782d2) (w 0xfbc3eb44038d06 0x1cf404d8756913f 0x24ec79c854292cf 0x1a6c0e08843112e))) (q (q (w 0x13fc201497391fa 0x100e47e869b020e 0x24524c3cae30cd9 0xdb43ec498f8332) (w 0x148a514c3fb1333 0x3aa422f45238136 0x2b8c24080030e46 0x117e1db8c070e3e)) (q (w 0x6741f482b50921 0x148c5c186950dbe 0x91c1b3419d85ee 0x18243f044818fb2) (w 0x1f82248c09b014e 0x21641fd44118822 0x1a5637b83468a47 0x216649b819d0fad)))) (q (q (q (w 0x1f7c44fc967113d 0x28ce4cd85b6926f 0x28fe426842712ed 0x134449d4a8f908e) (w 0x1cec201450f8a1e 0x24ee3ef840391fa 0x20bc02d821d15b9 0x267417980a30182)) (q (w 0x26ac44682470eca 0x2a3c49d886b107a 0x1f6a3b2c7e3126e 0x1d963b289371452) (w 0x1a8c37b867f1095 0x130c21c887a9277 0x28a62e189de933b 0x2a3e70d81c70976))) (q (q (w 0x2a463f188590fb5 0x215462c89b31099 0x10e42618523152b 0x1d9420085750032) (w 0x267454a40199522 0xaf420889b28a47 0x221443e883b12de 0x6654887650032)) (q (w 0x210c12383a906cd 0xe045da436790aa 0xeb439844118872 0x1f8422a80a7095e) (w 0x110420c84d506ca 0x20cc62c818b0f7e 0x1cc63b28a910032 0x1cc4240876706cd))))) (q (q (q (q (w 0x663f180191522 0x19ec3aa85670851 0x71c2b1842886cf 0x5426383748903) (w 0x12cc541810b0726 0xf84351869d1696 0x115447e873b09de 0xe41b34375959a)) (q (w 0x29404f81f70efa 0x1f5c10a83750206 0x1cec27787ed0902 0x115435188fd0d82) (w 0x6401587e10fb6 0x1f6a01cc7e30aea 0xac3f080a700fa 0x120615e8a7a86cf))) (q (q (w 0x6401c83670fb1 0x29c26a87e08033 0x643ee403987f6 0xd9e28783fa8033) (w 0x143e21387210be1 0x1f5c390c48d1e0d 0x210c24889728e63 0x12f42258cb08ecb)) (q (w 0x1d945a287e10c12 0x109c4b88dfd0986 0xfe43a183fb0136 0x6323b2c8fd0e76) (w 0x2b4479c82f305e2 0x1d944d5883d163e 0x28fc06083fb00b6 0x390a0c6c019126e)))) (q (q (q (w 0x29cc39d886f11ae 0x62c0088491013a 0x3041fd891111fa 0x26cc26884cf108e) (w 0x20dc32a8bbb12de 0x24dc0c6887310d6 0xbdc58f418d8032 0x20ec15e884b0ecb)) (q (w 0x24dc0c68767910a 0x227c42c8846831b 0x28c357477d9276 0x2b8c5fa85f50cee) (w 0x8c41db8219043a 0x3164428882f15a6 0x1b4c37b88551066 0x1abe351869d0382))) (q (q (w 0x117c46bc36d1081 0x1abc06083fb00c2 0x1cec351869d0382 0x1df43b3445f91fa) (w 0x1abc22f87de8d5f 0x15d40c681650efa 0x272421c418d8032 0x1d5c5508a4688bf)) (q (w 0x26c3ab8a4c8d5f 0x1a4c36e8b8305ca 0x1d9e17b8a710dda 0x13ec0be870d130d) (w 0x17c02c842d0862 0x1f5c19484670aa2 0x2154426899d0e42 0x1f5a0bec5b10802)))))) (q (q (q (q (q (w 0x5f60be87211186 0x21343bec99d1495 0xbcc178815a926f 0xb9c10a88db02f6) (w 0x1f5c5268a711682 0x259c37b86c10d0a 0xa3c2ba88970d46 0x23dc3c887e082f7)) (q (w 0xb0416182f30136 0x2d8402f805907f6 0x259c3eb8b231286 0x640be893702f6) (w 0x1ebc3f0417b831a 0xb0416182f309aa 0x2c8c4a18b6107f6 0x1f6c3b389670fae))) (q (q (w 0x63400c817b02ca 0x2a1c4d3417b8fc6 0x6320bec54111ee 0x640b2817b0a46) (w 0x1d9e0bd8f7e85cf 0x5ec421849107f5 0x26ca3c8c2e70032 0x12aa3d7c83d1072)) (q (w 0x1a5c11d89091162 0xccc64c839b0292 0x1f8424687af0922 0xb9c3c8845f0ece) (w 0x63400c8165091a 0x2fd45b642e782f6 0xec426a8ae30fc2 0x86410e87bf1c36)))) (q (q (q (w 0x20bc58f818b0da6 0x20cc62c85230d46 0x5ec0c6801910aa 0xe6e30883fa8667) (w 0x62c3e4445f9086 0x130c7bf89b302fa 0x5f608084390702 0x27c382843f1471)) (q (w 0xfec48884fb0862 0xb0c42088dd168a 0x10fe15e89ab0582 0x10fc3d780a707f5) (w 0x63422f817d0fc2 0x5f619982e702f6 0xccc0be80390fb1 0x3e5a01cc17b031a))) (q (q (w 0xe439e809b11ee 0x16a201cc18d02f6 0x19ec1fe871f0e4a 0x124404e80a711ae) (w 0x217439d806100b6 0xd9c47e80c107f6 0x6442b8cdb106a 0xe4432884510b6)) (q (w 0x5f601c8cda82f7 0x5ec0be839b1069 0x2daa01cc039108a 0x6644e287a707e6) (w 0x1b040fc81f70292 0x1f5c10a80630d46 0x594246872106a6 0x1aba0bdc02b0202))))) (q (q (q (q (w 0x636015817d82d2 0xe400c810102f6 0x1fa425287de85cf 0x1f840bd82e70fae) (w 0xe400c81010056 0x1c4e2417b8fc6 0x8ec58e87830292 0x26ac35185f50da6)) (q (w 0x29c00c8165091a 0xe401587e10fb2 0x2454105820285cf 0x1a8c37b82f71272) (w 0x1f5c10a82928407 0xaf458e81490406 0x1f643ed87e90bee 0xac35186d30fc2))) (q (q (w 0xe408e817b05ce 0x10ec555806c82f7 0x4040b287c48407 0x10da149c0390032) (w 0x2cc42e984cd098e 0x56c2d0893f12c2 0x55419e82f305e2 0x8540d18afd13d2)) (q (w 0xfe43b9817d0fae 0x15d418d83f1104e 0x64080802b0fc2 0x100401c8119023a) (w 0x66149817b051e 0xde4017803f07b1 0x282c499814f082e 0x6401fce330882)))) (q (q (q (w 0x4044da81110526 0x291a00cc17b0072 0x53e0f58e430062 0x1f5c53a8059031d) (w 0x2c740a48013029e 0x17d437b86d3048a 0xc6c4d58adf0d46 0x29c08c811d0202)) (q (w 0x53e01587e10fb2 0x4044da8111007d 0x100400c8293029e 0x23d200cc03902f6) (w 0x1f7201cc6451232 0x143429840198032 0x28a40e3403f883e 0x143a0a7c0630fae))) (q (q (w 0x109c233415b8ee6 0x5f619d884282f7 0x25c20c7c1c70fad 0x18456e42938996) (w 0x152c10c821d00b6 0x187c0ad42e795ea 0x296c5ba42f18dda 0x123430486c3067e)) (q (w 0x269404886288637 0x24bc529433382d2 0x722199c1130666 0x1fc33541c99942) (w 0x29c44af865c86cf 0x1464348889f09be 0x277a1cdc01909f2 0xf6624d800b0082))))))) (q (q (q (w 0x33f41ec84050fad 0xe6e00c866b0736 0x2c10086a9132d 0x71c0b4849b0b86) (w 0x8045b087d68403 0x641cd83d3029e 0x5f442a42018fbe 0x1f64053848082fb)) (q (w 0x5f41b387e10fb6 0x50472c417d8402 0x4d46048e6706fa 0x2c9400583c902da) (w 0x1c8424684890636 0x123400c8a5b026b 0x25342da416d82fa 0x3aa439e420188d2))) (q (q (w 0x1234307831b8fc2 0x5b600c817d02da 0x724545897f18fd 0x64335816d079a) (w 0x4043e2816d8fba 0x113c1218e9682fb 0xfac3c686170bfe 0x7da121c07b0f0a)) (q (w 0x1f5c0a78199042a 0x158c0e385c50b8e 0x306c32d85cf0486 0x1a8c376879b0d82) (w 0xbdc30b87ab07d6 0x5b401587e10fda 0xa7c7db0fbe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,220453289410566),(7,995415378846400626),(12,9150625511933514039327),(14,963884132261617799),(15,126455515504777),(16,136903090692231),(21,1761313),(22,1581239),(23,7674746342559309725830),(25,1121499123901980838),(28,614088083290492007344886964255),(30,986407080079843475),(31,1585320400450592800),(35,842273747042017394),(36,1040455771018895529),(38,1585320401054195729),(39,1035913683047817277),(46,15033958433),(54,71032730763038616022532234),(55,1761376),(56,74961924054142260266393715),(58,14161666199),(60,8633913982892206579742),(61,420),(62,4243043903368260231190),(63,15101255872),(64,981863890114248736),(65,9262120979),(66,29319808793396580555415574),(70,8265109721756839698528),(71,13651135613327402033207),(74,116010826260627),(75,38091735721478972322813673483535752210114934816774),(76,2213875031462885261318),(80,11437373171306787553299),(86,8671010164365583343730),(93,3948040130968699535377),(94,12987516754068648362016),(96,409860003831472142),(113,129207784661199),(116,7342801794834034060705374474338346),(117,702628070041542716),(119,1843415),(120,3579046697202935562289),(121,70730204191755526925606976),(122,3948040130970779901969),(123,96722736381093845670412320),(124,788225053955506321),(125,74961444416241506202607663),(126,15089684367317892415494),(127,15385098021163707629627),(130,157232310509590),(131,157232310509582),(132,1288047087694561294),(133,157232243326990),(134,972895730904850567),(137,14698537099),(143,292766414593564689),(144,85771571437601),(145,355814610286403606),(146,1008911880117420065),(152,58829979639837),(153,1035928531287400595),(154,614089292400833128453050024050),(155,16644497505),(156,1711426688782966813),(158,129206509232267),(159,222104838832168),(166,1121514516997365874),(167,41210834807579815116510981326826381343),(170,2398342467801598705697),(171,1711540487900848173),(173,8356649893145104130275694839431200),(174,100616656707630),(175,765704855117422638),(177,105563720646689),(178,1058472921126355058),(182,74962071826258731842404383),(183,8523413684433464967302),(184,87421711630470),(185,1117019715073531950),(189,4464548958436638187552),(190,74962071826276324432363551),(192,65894390138239931150123146),(193,8671005645374336581678),(195,71032952232041246404968562),(196,1103510017314291881),(197,35737886253073),(198,70730683680988008283357217),(199,74961924229784845293609006),(200,8302021240248908120221),(201,510087517065877825004153069590),(202,16644907145),(203,11408908334),(205,190229135499355),(206,571983612962863345390659567647),(208,7120961158847781937183),(210,8264979067333490630688),(214,747805852612901954708832616486),(215,102815948431406),(218,11812593707),(219,71031291813405979613388946),(221,1117016964818444402),(223,968374535870193809),(224,1288072926284996619),(225,13356496605560697380906),(228,8671010167118389436618),(233,53330676285469),(238,8634067138824910782578),(239,1035927981262946350),(241,127005875322926),(242,129206173704365),(243,129207784415402),(244,1860106500589715543),(246,7600878292668978028559),(248,3288653839),(250,8701393907235997555872431830458391),(251,1360113478899417102),(252,1360113478899384334),(253,1360112928808026126),(254,1058448726903808046),(255,12986944727638216384544),(256,71032915284526946693070962),(257,71032730763038616022532241),(262,767587811867917566494399463479),(264,29319698144468330805977110),(265,102816619053134),(267,353),(269,11806461178465904492561),(271,7785363769252576936051),(273,106115422855214),(274,9187537021624724111406),(276,97318121644078),(280,544971292731105312),(281,100616052662429),(282,113648177664750485791768606),(283,8634112159971199967296),(288,119853277708367),(292,8265127720211356631073),(293,824256598410469415),(294,34456378341592113233592338),(296,7932937721842857205875),(297,968375087236817043),(298,100617462112370),(299,102816485367922),(300,99517816004722),(302,9150512881256066441231),(303,100617327632498),(304,1017931725836279922),(306,6936818044912748806259),(307,837768498751094899),(308,113256207974432),(310,120407060463750),(311,2147737614),(312,104580126825653239135084575),(314,67707889543612267550670896),(316,940870701837821535947617566792),(317,986375739233017889),(318,6125857220427437039926093988618287),(319,103916399624367),(320,9150593953747551846433),(321,616564265231618840321659682931),(322,986406529787338887),(323,8043748798918967836787),(325,106113543618705),(326,1843286),(328,1693419988063158328),(329,544988887064895520),(330,4427732046876047278112),(332,1396146674501828646),(333,1396146674501828630),(334,1396146674501730326),(335,1396146124410372118),(336,111229809129349007580717121),(337,579425458704447166655320440862),(339,118208171581585),(340,1062978720179241074),(343,13245307237657337069616),(348,4464580493531110891553),(354,111229809129357253850562576),(356,118211393020039),(358,1008911880251736097),(359,100615985487900),(361,481917599413035039),(362,8302003220902327795859),(363,8486511185786645037089),(364,1116998822071083153),(368,6369154516018870414313640757256242),(369,172627352576050),(370,172627352576042),(371,23878683279861125174517782),(372,12987052816778924843040),(376,8356649893145104130275695577661472),(380,8338914727844826472562),(386,1053944579668435079),(389,13355960682153648021583),(390,9150643533479386071154),(391,124258908258418),(393,911198830801340127131095220271),(397,117659958247455),(398,1058470171944280203),(399,120407194681478),(401,13355924648408021327914),(402,292766413519822865),(403,1360122824748253222),(404,35736275640334),(405,127005875298350),(406,123158187483167),(407,100066162565254),(408,69823362131476081516896302),(409,614088083032237612859317936243),(410,14508844018487257410486286),(412,62678270173213),(413,517949695235383328),(415,1017933926738837618),(417,1441187618913452080),(418,1441187618913452064),(419,1441187618913386528),(420,1441187618644951072),(421,63169731774145141888139278),(422,7261870192064704909931283600498710),(423,8043645193034236928064),(424,105562780344367),(425,8265069192108837552161),(426,128657893728352),(429,216059672625224),(435,16644759744),(438,123698749366295),(441,25994783138088232987738118),(442,299616249887921613549110288406),(443,968389380351017095),(445,8486470661086043594866),(447,986393884061057057),(453,313095671084377715699610335985190908297239),(456,114905475383328),(459,32702370422052108271164855555639993704510256136198),(462,127008157278374),(463,100615985537169),(464,517972787932479526),(465,9150639008433576607804),(467,101716906598566),(468,136352328237113),(469,579423646275164632418259566624),(470,130869429999517199419834399),(471,74960485185573316563566622),(473,7018013339112960050922479337750534),(478,47832447057951),(480,827043686533867342118183862342),(483,86871082803233),(485,67707778926218015312183310),(487,60149737269758787654810196241998233606),(491,63145794518835846025728883961429983284),(495,1630361895557537869),(498,69823509831548701609443443),(500,172627688120370),(501,3383355),(502,1855536377958367264),(503,43433863675935),(505,129207784546474),(506,517972787999858726),(507,96721149956651034312310814),(508,413),(509,32437740757014),(513,436899196935864351),(514,113252852039711),(515,856757880895007686586643243027),(516,1504246261309063238),(517,792339659411804556763693580318),(518,846779546632380530),(519,12322888955435275247623),(520,1058472921126330575),(521,522480784801194034),(522,1040445877024604298),(529,284757342454557254828966543391),(532,544998783407841367),(535,8043618172539138424897),(538,1121499123834781831),(539,29017319088589939268976656),(540,127008090284239),(542,940948080690393990570818633784),(545,83016886444082),(546,614076294640216609290952581153),(547,1008926173902381086),(548,70729023347899136326623248),(550,1058472918575366190),(553,544999883657510952),(557,14698373148),(560,105563787714621),(561,120410953375858),(562,118211795902578),(563,4464548958986394001440),(564,120410819158130),(565,117112149532786),(566,136905640812658),(568,968374535870111858),(569,120410684416114),(571,100617126207534),(572,981901281160478835),(573,114905475416096),(574,134155586650226),(575,36271980932512178862719025),(579,134154512908402),(580,1017933924591100018),(582,129208120270962),(584,8671010108833265868823),(585,7859263338288086687922),(586,65893947393870761792094364),(587,6752319075129434095766),(589,129204898619527),(593,1121523314097201198),(594,475416731603473910587657150495),(595,12618036865563303231567),(596,1121523315238363340),(598,1540279456911376406),(599,1540278906820018198),(600,481935193277063238),(601,47834259308566),(602,842271545871089778),(605,15705333875),(617,4427619445341766123592),(619,136903762043084),(620,1053944578527281198),(621,134705409581170),(622,8670987648569557074094),(623,1117005965138223182),(625,128646820257835),(627,8338910223695779127410),(628,32038784983802034270830602),(629,124808731189362),(630,190221686366282),(631,190221619183690),(632,120409073729670),(633,846779546028318867),(645,1837521980522823709),(649,129757606928499),(650,15385638519639512858684),(651,1053963273782313099),(654,15436898419),(655,118211393142934),(656,7932924208295196278922),(658,1585320401054597152),(659,7140022266452762865252832262152224),(660,1585320401323098144),(661,120408805466263),(662,1017928977057505394),(663,2454453844411180794473893188698150),(664,1585320401323032608),(665,3579082725447983947798),(666,70730646931632084994351118),(667,8302003222002040750194),(668,1585320401323098192),(669,12322888959833724805134),(670,1445719259778662482),(671,19647258394216945615552526),(672,8634116677870652891271),(673,117269752542751101043810383),(675,116012369576095),(676,115461137539186),(677,17594266599438),(678,19647110820264355939139598),(679,35737349390365),(680,53332488683552),(681,931042135182645053182674739233),(682,67707889498577370117046302),(683,66528171720760),(684,66528171876412),(685,1040445326731919498),(686,114860719424477891580616733),(687,581899828179271868755894919228),(694,8264852999530279600158),(696,9150643533480191475826),(697,1058473471284658290),(699,8634085152673193787434),(703,59487983430843824204122642770574499910),(705,747783489994383614051980009510),(707,8265006138963664830525),(710,11409866798),(717,752189109372600458),(718,13208413748962376736809),(725,1035930730847658123),(726,100615918420001),(730,71032915243979706371031154),(731,436899745752375328),(735,58830449360938),(736,8265006138415520022624),(740,8670987641972487217325),(747,1711431637256331309),(748,828762947421626482),(749,7969961764346053001247),(750,6936868843000473018281953585455155),(753,124259646742642),(754,124259109585010),(755,11409039409),(756,111229661555396967526047792),(758,517972787932028935),(761,571996610354788219239751999603),(762,30790016974870),(763,9150639005135377276983),(764,940939006183473711047640580147),(765,1121520566459342962),(766,93695994163116321102151711),(768,129205167022126),(770,1044962121572802695),(771,8523233532200489115763),(772,1058472920454709362),(773,69520134538887693346340978),(774,71032915266509249380204658),(775,8338914727845095194738),(776,1040445317067300887),(777,569508639874179046496250413171),(780,981870487183949856),(785,1117019716348600366),(786,1017933926738862194),(787,1121520566325100658),(788,6863013045421294633075),(789,1058472919716937842),(790,1121520564580032626),(791,71032915275520298536501362),(795,134152969150578),(796,945830146903646297),(797,614088989689704316686761353303),(799,71032915284523648158122098),(800,68009751716821545016410145),(802,8523328116583991533599),(803,4464630029828477116445),(805,105565264421008),(806,9150602992287317287026),(810,614080526249628192074428178464),(812,36573990882371763364560936),(816,127008760848519),(817,424),(822,213856219643910),(823,100615985488010),(824,66196436693304502038814734),(825,218254266155014),(826,213308745809960),(827,767611684168065468537604784168),(828,2332729671694044334416522490560518),(829,224851335921670),(830,224853617901608),(831,11806956639297712119840),(832,85771571175457),(833,53332488618016),(834,3547451),(835,3948017612972844769340),(836,1058425086598193233),(838,1117019716348928135),(839,986407080079450226),(840,105565599793213),(841,3383583),(842,1950094376806252576),(845,3514655),(846,3547423),(847,1058470170803527726),(848,216057524879400),(849,432),(850,213310893555784),(851,1099002568590942322),(853,3186983),(854,103368729011731642826022991),(856,3350823),(857,58492806401818339813118527214350622752),(858,3186987),(860,17531121683048928624328710),(861,544999333834850369),(862,569518312461471699435135221875),(863,416),(864,3547439),(865,1058472920454586482),(867,3219787),(868,106393737249296278226206736),(869,846785747067592254316488155151),(870,3449143),(871,36573806387904480635379734),(872,35737349382173),(873,3547447),(874,4427475312559356477480),(875,1657383493254520849),(876,8043708210992822616093),(877,3350841),(878,3383611),(879,3416379),(880,846779546565165170),(881,129361814882671981649944608),(882,8523220017003560591474),(883,842274297670320242),(884,1121511768487010418),(885,1288077325875019807),(888,123155906691105),(889,8338874179505261527154),(890,9328664625),(891,3547457),(892,123624987840968476690931730),(893,34759827421229969580310534),(894,222656742391880),(895,27506272503542194532073478),(896,614076294640216583453972627486),(897,1414189110826229789),(898,224306009833544),(899,71032472544640484764606578),(900,8486430071511235362848),(901,752164366870962246),(902,32039633624114613744893962),(903,396364600662482975),(905,463918595677175822),(906,129208119550066),(908,3481935),(909,3514703),(911,1558304301117038671),(915,1017916332539568242),(916,977399330868158599),(917,3449175),(918,111829881547431942942285874),(919,3514711),(920,9150643533478244532270),(921,1657384043413250121),(922,199018786078794),(923,109416420462973059682918430),(924,3959832618),(925,3514715),(926,2147737622),(927,1017933924859535474),(928,1824024375511933004),(931,114860719424482289627127837),(932,129207784300683),(933,1504253408134668358),(934,13356496664934795034666),(936,1121520564311597170),(939,127005875363990),(940,581901340000777810079152406642),(941,3449191),(942,479173069861119487972418421513345460068375),(943,1058466873409658961),(944,355820107844550687),(946,35738087784480),(948,3416427),(949,3481963),(950,560846487607654415443412557148736283082784),(951,11812552750),(952,4243233072146943696927),(954,53332220125216),(955,11408883751),(956,1058459723429658763),(957,12685009069),(958,5030609577711247799014534364479520),(960,8486488680436113793171),(961,8338910223695174844530),(962,3449203),(963,118208238706845),(964,129207784399023),(965,616562451916671906465533198450),(967,53332220182560),(969,8670866033785418539146),(970,129204227285038),(971,614088990132480244039597957207),(972,616567892599378012461369319538),(974,856720401538786439463030382670),(975,7181500496),(976,8265123235304366096417),(977,63229100089386),(980,544998784078979163),(982,1116992767508471840),(984,4243215057748501389391),(985,8633923006042299809964),(989,824257699600760977),(994,123158188507169),(999,74961665921335613148577824),(1013,57494912166266088324436146942078353439),(1016,8043748803866770071667),(1021,8523224525001234464906),(1026,1441187618846343200),(1028,9150625516333104226419),(1029,544988887400488992),(1033,972895727683526770),(1038,6863017558368448749683),(1040,6174761042),(1041,1117021365884239977),(1042,8486322008206566809616),(1044,4027015218),(1045,9150602976892342558834),(1046,1008901983707070513),(1047,544971292731113504),(1048,3473467),(1052,9150593984536427307062),(1055,8486322015906839584791),(1060,15167807602),(1065,8486466157489234174016),(1068,69822218000939116713476127),(1073,68312278770055771986509938),(1080,118210050646062),(1082,7261716727097430492021553269260367),(1083,100616052662407),(1085,9150593984536695742522),(1089,8043645194137707954209),(1093,38386042735230309766337391595998986354),(1096,108861315620945),(1098,58830449238058),(1100,864776896872423488),(1101,1504255607157899334),(1102,311),(1104,8634112156672665083962),(1105,2941249),(1106,1032478264744939676290152759368),(1107,1117019166458323040),(1108,990912328974811250),(1109,35738154827808),(1110,113813212446865),(1111,4427732046876047269920),(1113,968372336846889098),(1114,4464575989931483521057),(1115,1873550777474736160),(1116,1121511768352768114),(1117,9187320821352739422322),(1118,886440030015578486134232768542),(1119,128106997817542),(1120,126458200187019),(1121,35738087710752),(1122,15385386260885708177437),(1123,1693419988130259032),(1124,1035937327380496551),(1125,120410617757789),(1126,1058472920119394418),(1127,43432857034769),(1128,3579078221850168524829),(1129,517972787932512298),(1130,554663029886627372638989975582),(1132,118208238706826),(1134,29319845736439718850330655),(1135,104580717400720310513917982),(1136,12987052816778052313120),(1137,1035907085978312785),(1138,711647912471961630),(1139,3481959),(1140,8523413693231168536710),(1141,436899197472735263),(1142,463901001410535438),(1143,1058466873409683663),(1144,7181402172),(1145,57181517660198),(1148,74959230424131299029811230),(1149,963883583713894534),(1150,428),(1151,116562259992721),(1152,1035945575932575878),(1153,74961001415156162498355282),(1154,1053947875585507377),(1155,11142297321521979711530),(1157,1585320401255530513),(1158,856725237389638850566653927454),(1159,35738154893360),(1160,53332421484576),(1161,67707446668632111660138526),(1162,4027015210),(1163,10738720915),(1165,1035927981598785670),(1166,6789226010846232313887),(1167,106394622638942783038742560),(1168,11812519982),(1169,8523382168580378509426),(1170,106393515870362343802937424),(1171,896319142465953906),(1172,8523287577596651708530),(1173,1008911880251637793),(1174,3579064710502537543712),(1175,1117019715073859719),(1176,8670960626972531286130),(1177,123708951281809),(1178,123705729663121),(1180,1441187618846343216),(1181,69823509700931114248970272),(1182,1711434386102509621),(1183,1657391190573965353),(1184,869297544567799922),(1185,35738154819616),(1186,8338441779507691413526),(1187,2629947),(1188,63225945612343),(1189,123708011438230),(1190,129208119615602),(1191,66527366414392),(1192,842269349062525062),(1193,8523368657782637453447),(1194,35738087718944),(1195,11806208974139200765984),(1196,3514721),(1197,12987052816778588848157),(1198,12987489725869653237792),(1200,66527433523256),(1201,8634085146068742013019),(1202,1360122824748220430),(1203,1040432130980839455),(1204,53332219789341),(1205,12550643846),(1206,3383643),(1207,4464548962834684764192),(1208,53332220174368),(1210,86320656105530),(1211,53332421509152),(1212,87421711696006),(1213,10671595654),(1214,8338914710249687531634),(1216,8671010166016662798450),(1217,986406530055225478),(1218,968374537145081902),(1220,3481903),(1221,97022716900882642953830431),(1222,123709286916303),(1223,11476107323),(1224,120407194747014),(1225,14698143878),(1226,190229672329307),(1227,6863017558367844589683),(1228,123707272192023),(1229,981897974974750798),(1230,74961924220789191112073274),(1231,1040455773166362759),(1232,355810211233259542),(1233,123705729720470),(1236,3416445),(1237,9150593972441799458873),(1238,1058472369222803631),(1239,963870386418876447),(1240,103366643826827),(1242,105563720744993),(1243,986407080079573106),(1244,12550660230),(1245,981897974974726225),(1246,1062978718233223343),(1247,1040432130981781618),(1248,824250001945419890),(1249,102816619585650),(1250,71032915262005098922950770),(1251,126451555590243),(1253,238048294428714),(1254,842273747645841542),(1255,8265006138411358478368),(1256,3383631),(1257,10551893420373096783894),(1258,3416411),(1259,1058472368484507787),(1260,1116992767508480032),(1261,1117015867520909405),(1262,517973337956999210),(1264,8486484121853924925523),(1265,463919145969901590),(1266,8486340029205837258813),(1267,126449676312647),(1268,58827899101231),(1269,1053928081825734717),(1270,1612355193964904486),(1271,9150593986731289845789),(1272,8633787858466026315806),(1273,97318390079534),(1274,8634112177563386011744),(1275,70730646877534465519370282),(1276,1058470168991252614),(1277,8375772172352155369586),(1278,9150593986729276547159),(1279,10469744731),(1280,3481969),(1281,571994192503022884788084400151),(1282,123159933321309),(1283,15906513068),(1284,3383659),(1285,127007553347719),(1286,1035930179346415677),(1287,53332421525578),(1288,13577348630435292782609),(1289,111229440257538819161980958),(1290,7600923336367873310753),(1291,4280058992004488953888),(1292,8486484158686758821927),(1293,12618554794363857715222),(1294,15975934242584091025422),(1295,1585380325042389024),(1296,968361341193633926),(1297,13208413755560050876454),(1298,120410952958111),(1299,911160140673584439623822999596),(1301,10551893412126692392977),(1302,98967926169768),(1303,927828391167139870),(1304,581900130816564151433211117614),(1305,65894057664447707527733280),(1306,1058466322848080007),(1307,17833685210871661313736710),(1309,129204025663563),(1310,1116979576859156510),(1312,9150639008432972570679),(1313,114363102060679),(1314,1666398390298755122),(1316,1441187618644819997),(1317,53332421574688),(1319,164380478373928),(1320,8265069188805604884512),(1321,10134569094),(1322,13208332681418425950255),(1323,100953275899617767240359950),(1324,1711431637323751453),(1325,15772434571),(1326,129207314800838),(1327,792356587177400500631468638240),(1328,129204093018158),(1329,109416937300612230499106923),(1330,11744403495),(1331,963884131993116811),(1332,7084369466306188484638),(1333,102266259734699),(1334,109411541598346),(1335,11409891374),(1336,11806956639297712128032),(1338,1441187618913452079),(1339,7416487435123968778406),(1340,208914390679612),(1341,517946396499173398),(1342,74960522106096258035064992),(1343,8486470663288824971398),(1344,517972784979566639),(1345,517963990832963606),(1346,202317320814640),(1348,127008023109834),(1350,1657384043010334737),(1351,5030609578013479253965476296007795),(1353,53332488683599),(1355,4362477611),(1356,14020966698481915174944),(1357,12986944727088460570656),(1358,6125438744705404038538038238920710),(1359,1049465171444301974),(1361,136352328261805),(1362,1657384041869484079),(1363,1008911880117026877),(1365,13960339595),(1366,129204361674891),(1367,486447589735653418),(1369,113256207974488),(1370,8486326530506415587462),(1372,136355885252797),(1373,8043645160598039691296),(1374,106113476558881),(1375,10604478497),(1376,123155772473377),(1377,123709286916241),(1378,8265123215508592926751),(1380,126447528566823),(1382,63228093358167),(1383,977398780709625990),(1384,35737886392352),(1386,202324166148144),(1387,7084387425724754419744),(1388,118211594494102),(1390,1318502717786347765770226384322566),(1391,30238650318862),(1392,136355885293748),(1393,409868250168680467),(1394,8043492048657344897054),(1395,124807925784691),(1396,544986137279078459),(1397,1058472370632253579),(1398,134702725243050),(1399,70729023284799812738998288),(1401,66528171884636),(1402,23878683279861126248267807),(1403,846816880043695580120248672326),(1404,7785504828),(1406,58827831918639),(1407,828762948495466634),(1408,53331682918429),(1411,190222021910602),(1412,1013413832088191132),(1413,3579082731499056414752),(1414,32039412254177976394006534),(1415,1441187618040840221),(1416,8043748796172604792967),(1417,85768417181728),(1418,463918595676708878),(1419,9150593980134220038176),(1420,35738154696721),(1421,1657384043480358991),(1422,11437373169657520111647),(1423,35738154893344),(1424,3984857043629607616544),(1425,35737886384160),(1426,8670987639222433071242),(1427,106113543594129),(1428,103367622153040725921095702),(1429,1288055334098952209),(1430,544988887333396560),(1431,3984911086825068953632),(1432,6979977264),(1435,53331615809565),(1436,58830382293040),(1437,11437499272096421175318),(1438,118761685926023),(1439,118211393175687),(1440,1441187618644942880),(1441,15089918573191958429728),(1442,544988887064903712),(1443,8486475169637500305608),(1444,1504317188130594886),(1445,1288072927291629590),(1446,123155771564063),(1447,100615783194655),(1448,136901614297260),(1449,1612355193965133894),(1450,11437526291494759424041),(1451,1558308699096408138),(1452,842273747377578119),(1454,8043748796171866595463),(1455,842272098110029969),(1456,864716969126125582),(1457,1040455772629491847),(1459,100063276138555),(1464,100616052662410),(1466,98416425255046),(1469,1612380482799722594),(1473,10551947470165694996502),(1474,1053962173465280683),(1476,224854490456104),(1478,26297235985448724523532298),(1479,1581152),(1480,1044962122311065646),(1481,129205166981166),(1485,1558308699163549783),(1486,4206335084793312657414),(1487,4206317070394803175430),(1489,103367400792108542871592982),(1493,63145794622822810432645099556249657388),(1495,8486331036855090684078),(1496,11812298798),(1499,8523238035801391882410),(1504,106114751733806),(1505,544971292730982417),(1506,129207784538314),(1508,1058466873409667279),(1509,129204361732241),(1510,490938543704014888),(1512,202317321011280),(1520,208914994782300),(1523,1585320401255989280),(1526,9150625516333103833223),(1528,1040451924674601105),(1529,1585320401322639377),(1532,222108463186019),(1534,1585320401054588960),(1535,1630361895557636173),(1536,127005338452103),(1538,1711434386572664924),(1543,1040450275608019079),(1545,9150625516330956423214),(1546,8634067138824708964486),(1547,101167351980179),(1549,1441218405574598697),(1550,1845914700889494800027447644577810),(1551,108207347222540873015803968),(1554,202317119627341),(1555,202317119479885),(1556,1837521980254511180),(1559,968361341193699466),(1561,32038784929753889262092294),(1570,12618090908207934595091),(1571,1121523315976560841),(1574,1441187618846277664),(1575,18438258805648117498970122),(1576,27918860446),(1578,842273747646120104),(1579,1053928081825964123),(1582,130306826453197),(1583,111229809408600771780157470),(1593,127005875372078),(1595,1121523865060548665),(1598,129206576603275),(1600,7261360160768925175141195976376392),(1601,224854490382385),(1603,34456489031063754745643026),(1604,14698373254),(1605,13960339531),(1607,129206509478033),(1611,13893157003),(1613,13893156939),(1614,1666398390298886194),(1618,1044962121035858055),(1621,106114953125934),(1622,127008023109779),(1623,1117019716349272262),(1625,63225878470698),(1628,1058470171138973835),(1630,12618090910408166268998),(1631,111230326025539916791283760),(1636,106115557187752),(1637,8375664079363223412871),(1638,199025228603490),(1641,106114617491601),(1644,1711427238203187229),(1645,1499200),(1646,118211392749703),(1650,11140603953),(1652,123709890822301),(1654,123159127916625),(1656,1657383492113670191),(1657,13577857567431432994846),(1660,32039412254177976394047494),(1661,109413152407687),(1663,1585386922112057376),(1664,123157852807261),(1666,71032730812578761746538634),(1668,28724166703),(1669,1040437628540108969),(1670,103366643761299),(1672,571996610354788220889556443309),(1675,1035907085977919535),(1676,127008761233447),(1679,123155906789409),(1683,932341340938838155),(1685,1053962173465280650),(1687,128655344132262),(1688,8670902060383414247575),(1695,118211392823431),(1696,8670987648019868516524),(1697,118208238706823),(1702,102815948218414),(1703,1612398074918617126),(1706,11437499272096421175334),(1714,13892198475),(1715,17833574512392270791196678),(1716,8670987648569691291822),(1718,1072111691360620170398830813226),(1719,9150449851754554531870),(1720,8486511180284925698087),(1721,7932928714643803816070),(1723,1040450824827379878),(1724,113648177664750485858877470),(1725,1035947225669755014),(1726,13651113095330943262770),(1727,864777999537807390),(1730,13577857593819712462896),(1731,927847082864812096),(1734,12617969311018801094687),(1737,14630527069),(1738,15054128484548048707616),(1739,9664471121),(1741,968374537144442910),(1746,1581110),(1748,102816753819818),(1749,101716571013289),(1751,70730646931628243549544618),(1752,837765749569536138),(1753,1008893736698773562),(1756,12322906976431257542670),(1757,108203325485547936780312655),(1758,1612398076126617698),(1761,7600923335263932358715),(1764,968374537145409671),(1767,8634004010904221769771),(1768,8043645186436696907807),(1770,119857237205085),(1771,15637749806),(1772,129205167063086),(1774,8634112154473641828406),(1780,129205167005742),(1782,128653464543262),(1784,127005405601927),(1785,96768768680071),(1788,96768768532615),(1790,1585320401323024416),(1791,1657391190574424112),(1793,136355079987368),(1794,1612345298024603689),(1795,13355929156955920621615),(1796,981871586695684126),(1798,1121523315976298665),(1805,123708951314577),(1807,136354474958935),(1809,91277847448039477437923375),(1810,136354475982937),(1812,1117012564825276509),(1816,129204428857483),(1819,70730646931632093517660294),(1820,927841585306673206),(1823,123157584527393),(1825,23575750664013640577925126),(1829,128105185665196),(1832,108202698242195238399959087),(1836,8707921672960638042284),(1838,199018786078762),(1842,14462490573459618586630),(1843,1117019716348870822),(1844,824256599485046922),(1850,6789226074074862731402),(1859,129207784317098),(1862,1040432681274720431),(1864,1612355193965133862),(1868,8523364137141049614495),(1876,100061396852759),(1877,8265123242997524987979),(1879,117659958239255),(1885,896331460223056617204886634603),(1891,869298093987987513),(1894,1445703312832987167),(1903,1630361895557357615),(1910,222657614946376),(1915,224306882388040),(1920,4464639043075850993704),(1925,1117019716348928166),(1927,1842038771873669164),(1931,114861530212022954393804848),(1934,869295894964731965),(1938,74961924229800240000458918),(1944,13208337187768711716937),(1945,1657381842779119633),(1953,1711431636585504828),(1956,1823983689688825871),(1968,86441553765684210439553055),(1974,927827290380312637),(1984,117659959279639),(1990,7600923328665922953231),(1991,981863890114289680),(1995,8043744286519219970071),(2000,3579087224651779645480),(2008,128656685768782),(2010,111829881506892948957519927),(2011,1053962166686457949),(2017,108203104088588605979025455),(2019,9150639005135377129515),(2020,7600896314764337471503),(2028,86871888371745),(2033,1116978477548707933),(2034,927827291655610446),(2035,113252852031503),(2045,7121285486749087408273),(2049,69521167673662056447795350),(2053,1040450825364340943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546947 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c3ed83a914f5 0xac3f0814f0fb2 0xf340e4414f82da 0x4044da8519029e) (w 0x53e00c816d02fa 0x1b341b28d191639 0x1234222807b0966 0xac3f08ea90fb2)) (q (w 0x34409a85b50896 0x4040b689b5019a 0x13720e3c14f0032 0x2b0c2b0862f0d1a) (w 0x4d4100800b038e 0x334068802b0222 0x5b40be89b50a32 0x53c24680190202))) (q (q (w 0x2f24234898c826b 0x14640a7813511de 0x64080817d136a 0x87a09ac7dd02da) (w 0x5ec426414f896e 0x18c5b0416d908e 0x1c142678d9482f7 0x19da0bec03f11c2)) (q (w 0x3c3c31e8d5502f2 0x175c57e817d0d62 0x2a0bcc2470c2e 0x17f20b4c169132e) (w 0x28c08441c79a32 0x453a81588213 0x320c33a87250d56 0x1bb44878219043a)))) (q (q (q (w 0xbdc47e872f07f2 0x72620e8a428003 0x3f639e80a301f9 0xca210fc09b0e79) (w 0x230c121c1011f92 0xdf666d89670fae 0x5521cdcfc912c9 0xe6c4b280631b9e)) (q (w 0xe6e35186c10202 0x108432c833d1e2d 0x174410a8cf1127e 0x1dcc423885510a2) (w 0x225a19ec3f90f36 0x287435143d39dbe 0x7cc3a643d9842a 0x31443b483d900c6))) (q (q (w 0x6343eb839b067a 0xcf609a837d0202 0x52419e85631e49 0xac0c687d70736) (w 0x336c09a810106fa 0x2a942e887cc867b 0x29c21bec41d0882 0xe6e34883f90dda)) (q (w 0x1f5c1ecc8c30fb5 0x10521f8ccdb12ce 0x6343b987d706fa 0x44c0668cdb07f2) (w 0xfc45a78cdb0232 0x4d400c8101067a 0xdb439e418d8cd6 0x19ac1bec7d9067b))))) (q (q (q (q (w 0x156442843f1831a 0xaf42fb43fd90aa 0x10861de87e0883f 0x29c20f8a7b0fb5) (w 0x6343ec802b0fc2 0x2b7a21dc13507e2 0x19d435581590026 0x17d436682bf0bfa)) (q (w 0xb4c17d82fd00f6 0x219443083a3048e 0x4d42ba843b108a 0x1f6401587e1014e) (w 0x28520acc18d07e2 0x601587e10002 0x163c24381890b5d 0x1c3c6c683650896))) (q (q (w 0x2b0c0c884c3073a 0x5243ed823d0002 0x1cbc366823b163a 0x77447e807b0bea) (w 0x107c05384e10aea 0x56408089b50a32 0x44401587e10fb2 0x63400c866b07e2)) (q (w 0x5cc0054001826a 0x3342b0844115de 0x1f6408089b50a32 0x4d4335818d0222) (w 0x408983f10232 0x50c57041898032 0x163c22585af090e 0x5246bb86451b1a)))) (q (q (q (w 0x1cbc366823b163a 0x29c47e807b0bea 0x24bc00542bf8986 0x415f818885f7) (w 0x1f843ec8159083e 0x4d40c683f10056 0x1f0402a8ade8003 0x33320c4c0a71586)) (q (w 0x112c65784f70ac6 0x130c3878d8d06ca 0x7740c48856873b 0x62408982fa8313) (w 0x1dac397839d0ac2 0xb4c41888fd0fae 0x334000884510c2 0x1f640ac89b50a32))) (q (q (w 0xfc4088802b0fc2 0x6409a866b031a 0x258c43e40018202 0x1bf428581fe8033) (w 0x566180813f0cfa 0x27c22a83b3094d 0x27c1f08cf88313 0x6360088acd16ae)) (q (w 0xc41d88ae31c85 0x10040f58d2b0836 0x26a42fc83e88063 0x1bb437786dd12da) (w 0x1ccc77b41dd85ee 0x67c0ea85ba83ff 0x2d4c00d8e64833f 0x288c0cf82150d42)))))) (q (q (q (q (q (w 0xb0c3f487e70aca 0x174c2f5401b8582 0x9541d3419f87be 0x2dc0b38dc90562) (w 0x87410c8adc816f 0x24720eacaf500b6 0x440ea42c3856a 0xc065e587ba85f7)) (q (w 0x2a182c3050fad 0x13e4498439d863a 0xf7e5fe8dfd0986 0x2a1f0c4cb17f9) (w 0x105c1e883c505aa 0xb0c58f42d58a6e 0xf160438c868587 0xdac3eb849b0afd))) (q (q (w 0x26c03d875b07de 0xbdc16143d18e7a 0x176a1f8c7db0587 0x13fc525843b8986) (w 0x1f6c1d48804887f 0xfc61f883f90dda 0x51a222c6910abd 0x3fc377444f8a92)) (q (w 0xfc61f887dc88bf 0x1d6216accdd05a9 0xeca240c46315b2 0x1ec42038ba3014a) (w 0x23f439d872f0d36 0xcb619683f08957 0x190424281030695 0x2b345d184070f62)))) (q (q (q (w 0x224c442887306d6 0x1cec397869b0fc2 0x1f9a1a5c02b11fa 0x12ac3f144b78002) (w 0xd2c01587e1096e 0x1f7c00083f1065a 0x40470d8162899f 0xac3f08b570762)) (q (w 0x133c3f188fd0e76 0x197a267c32d07e2 0x1bfa26ac4ed1476 0x16c4f184dd899a) (w 0x13bc389810300c2 0x3072285c02b0fc2 0x139425384b3099a 0x101c28285030a16))) (q (q (w 0x23f439d869b0e5e 0x139601587e106d6 0x1c7c1db874b0a15 0x142e01587e106d6) (w 0x27b21f3c3e70bd5 0x127c08586ff0026 0x37fa009c4a1099a 0x231c4a786530682)) (q (w 0xb04310843c8217 0x2941cb853a8583 0x142c4f183b90206 0x1d6c47e873b0e36) (w 0xac3f0845700f6 0x1f8461383b90026 0x1a6c1fc87730056 0x208403d875b0b2a))))) (q (q (q (q (w 0x1f7c47e873b09da 0xfc426784b70fda 0xbdc16083d68027 0x13940858847099a) (w 0x1f8400985050a06 0x1e6c3c687730dda 0xac25b87ed07f2 0x1c3c126401387e2)) (q (w 0x55c1608369099a 0xbdc60d83e915d2 0x1bb441084570fb6 0x1a141fc879b0f1a) (w 0x194c2a941578d46 0x42c26684370bd6 0x1f840ab85050a06 0x1e343b9811d0232))) (q (q (w 0x1654200802b07f2 0x12dc26787ed0026 0x13da009c7e307e2 0x130c22581911692) (w 0x46628c84ad095e 0x13dc261844b094d 0x1c4c20e83b10322 0xdac08c81030a76)) (q (w 0x1c6c01587e10222 0x1f7c28c88fd0e5e 0xcb408089b5096e 0x29e208cc01307e2) (w 0x1f6c3f482f70216 0x11040c88bc90986 0x4643f387ed02c6 0x1e6c19689b50a32)))) (q (q (q (w 0x4041fc87730f1a 0x4c1f880010222 0x4e11b8c1e8003 0x134a000c0010fb9) (w 0xbec060410b890a 0x75208cc83d05ce 0x46443e411d80c2 0x29c208cc84d10d6)) (q (w 0x211c4cd82f703ba 0x6744c58a7082af 0x2134435887d05ee 0x77610e83488323) (w 0x8547b0869305e1 0x15d4319819d0fae 0x21a20cec7db0fc6 0x55e0c8819d02ae))) (q (q (w 0x1a14423824707d1 0x67671c86a3084e 0x2d9a126c9771095 0x4640ce824d05ee) (w 0x211a08cc00102ae 0x26ec42c8157884e 0xe645e883c0833b 0xbc6363835b0726)) (q (w 0x6440ce89771275 0x55c2138a328323 0x77615d81dc833b 0x25da084c0610211) (w 0x22220cec7e3033a 0xfec24882fb915e 0x6440ce884d107a 0x46600086330232))))))) (q (q (q (q (q (q (w 0x1b8a0c8c2cb04a5 0xdea0cec09b12b2 0x55c4bb40af815e 0x130c27d838a84a7) (w 0x1e3c34183fb1222 0x12743198251084e 0x37f40ce8084865b 0xcb43eb4085884e)) (q (w 0x6763ef825307de 0xdbc57181c10cd9 0x1a0c1db869b0a86 0x214447e878f0962) (w 0xcb6427884702ae 0x67600081190339 0x2e3433d8c291979 0xdc008809f031a))) (q (q (w 0xfec060891109f6 0x16c412988dd16ae 0x63647e873b0e5e 0x30a438483691979) (w 0x4404f867b0e0a 0x30448884fb006e 0xcb446e8b5707f6 0x23f4397873b031a)) (q (w 0x30608c819d0fc2 0x2be4402859318ed 0x212a0c6c2f70f3e 0x179a060c0c10586) (w 0x2dc626800b037a 0x2bc17b80ff0dde 0xbdc22f8c4c81ff 0x3fe07f87d7042a)))) (q (q (q (w 0x23f41fd81f512e1 0x1f7c46e84fd084e 0x46412980ff0fc2 0x13fc04240ff8182) (w 0xfa2042c25305ee 0x1a144028b83078a 0x87410c86f70d3a 0x3ec453c8b2f0f4a)) (q (w 0x214437899b05ee 0x30407f8253051e 0x932042c7e50fc6 0x3aa41fd40c182ae) (w 0x3fe060843f0fc2 0x26c7cb81d514ad 0xb9c05184c30e36 0x21a441d878f11fa))) (q (q (w 0x21406080ff1376 0x34440a340858fca 0x1642060c7510fae 0x19fc3ed40ff829e) (w 0x53e1fc86ed0233 0x20720cecc290845 0x6343f441f585a2 0x1bb421389710986)) (q (w 0x1474128839d07f2 0x2140a787db0f02 0x5ec3eb424d8002 0xfc0ce417b849a) (w 0x9bc030805b0cf6 0xfe43a1836b188a 0x1f843f388fd0e5e 0x1863ef814f02f6))))) (q (q (q (q (w 0x13e4261868f1829 0x118c4b88dfd07be 0x1840a780af02f7 0x1861fc8743010a) (w 0xdac39e875d12e1 0xfe43a1884f02ae 0x1f8416188fd0e36 0x272a030c14f00c2)) (q (w 0x230c10587d7036a 0x53e35182f712aa 0x1863f28061108e 0xfe43b9876d1155) (w 0x8240de8a52836b 0x12f459e84b915ce 0x22c25e41bd8976 0x82618e800b08de))) (q (q (w 0x260a126c0610fb1 0x82c06881bd1be2 0x130c0da87d70fea 0x29440ab8243166e) (w 0x12f2068c5750c66 0xf2446541bd843e 0x6f426184d70a52 0x1d0c12386030896)) (q (w 0x158c03d878507f2 0x34442341bd8976 0xe642d140d1837a 0x1d8c10488510f3e) (w 0x1f5c284899f05e2 0xfc26181dd1bfa 0x18cc52881570486 0x1d0c376857509c2)))) (q (q (q (w 0x23f438d83f90ee6 0x934000808501a2 0x3463ef824d0676 0xc6a0dec6eb0fb1) (w 0x134a068c06101a2 0x13d42e285cf0e66 0x12741fc8773168e 0x165c3cf88510986)) (q (w 0x37f4242810b071e 0x213c5288157007e 0x12741fc87430c66 0x8263ec833b0a3a) (w 0x211a0ffcb4303fd 0x8263ec82090676 0x1a6c10481bd0fc1 0x21400080d111fa))) (q (q (w 0x75433840d180c2 0x118c47e869b0212 0x2143ec87db0fbe 0x18418d80d100c2) (w 0x21bc2ae87f8810b 0x14945f389ba81a3 0x5f40e080fc8213 0xfe43a18403110a)) (q (w 0x5f63f288fd0d36 0x5f4434843f10d5 0x211a0bec6670cd2 0xfec43d884d0422) (w 0x199c0be87e1014e 0x9720becda50cd2 0x1adc11581ab02f2 0x73401a8673040a)))))) (q (q (q (q (q (w 0x32cc4a481070332 0x1e343a180a3013a 0x23f434d83eb0f36 0x15d43eb807b0d9a) (w 0x1cf45c787db07de 0x25c43f241798fbe 0x19a404d89b70986 0x29c3f0817902fa)) (q (w 0x5e6333873d0fbe 0x5f642683551c0d 0x14ca0bcc1791b49 0x18440bc41ab8a22) (w 0x6f61b2893282f3 0x1cf20bcc1790e79 0x5e46d241d58c22 0x68c5cf85be82f3))) (q (q (w 0x1d45ba830e8413 0x275436f80d08423 0x389432240d19352 0x5e43ec802b0b22) (w 0x12ec2fe8149005a 0xac3f0807b0d9a 0x1f6c01681790fb2 0x11544fe421f8cd2)) (q (w 0x29c1b286450966 0x212c4ce8a828487 0x9dc6b38cb2849b 0x17fc0a8814b08b2) (w 0x1b343c285fd0c06 0x29c123807b0bea 0x26743228a5c8297 0xac3f0814b0fb2)))) (q (q (q (w 0x35a42b186690fb2 0x87c3eb8179005a 0x1ec36681c68297 0x5e43ec802b0fc2) (w 0x6840bc41c7805a 0xb43ec80a7049a 0x19a40bc802b0fc2 0x52e33387d70296)) (q (w 0x92210fc22b0de1 0x17f40a4892f19a6 0x1f64080807b0d9a 0x5e401587e1005a) (w 0x19a433387db0296 0x17fc30b88848297 0x91c0e385631f6a 0x1ec1218785049a))) (q (q (w 0x1f8401687d9014e 0x199c0a581790056 0x4040c9414b8cd2 0x1f8401687d9014e) (w 0x52e0a581790056 0x399c14085631939 0x52417082270456 0x1e1434282b50bfa)) (q (w 0x1ec35185f50d9a 0x29c0888101048e 0xac3f0802d0fb2 0x52c3eb81790fb6) (w 0x1fa20a5c6690cce 0x158c35f87690e6a 0x33427b86f30762 0x18fc5f884690a36))))) (q (q (q (q (w 0x9b20c9c02d0296 0x199c0898193125e 0x71e5a681788327 0x18fc224805315bd) (w 0x1f8405381010fae 0x24bc12442278056 0x4040e38193044e 0x52c01681790fb2)) (q (w 0xf8c61441938cce 0x106c0be8e070c8a 0x8243a983b10ad2 0x2bf41228f490cf6) (w 0x17c35f87690aea 0x71e0538adf00b2 0xec458683dd0c55 0x1f841388b0708ae))) (q (q (w 0x1fa2104c5b10056 0x1f6401587e1038e 0x276c28284dc838f 0xe44fe84ed09de) (w 0x1cec101862b0762 0x16402f848d11fa 0xe63eb80a715be 0x14c3e382090f91)) (q (w 0x2b7c02f80590072 0x199c47e873b038e 0xb43ec80a70fae 0x52c0bc802b0fc2) (w 0x251201cc1930802 0x2e1414f83650b0a 0x8ac10382050292 0x2242029c07b0d9a)))) (q (q (q (w 0x1f1c59684cb0c8a 0x46c33380530502 0x1f6405381010fca 0x5e401587e1005a) (w 0x14e0c9814b0072 0x9641ac828908f9 0x2f2c0b081470376 0x199c246822b040e)) (q (w 0x1d245b1800b0de2 0x40401c8053091a 0xe60a581790222 0x29c029cb4b0fbd) (w 0x23f434d87d70072 0x5e43ec802b0fc2 0x38946c64193805a 0x1a6c02941bb8896))) (q (q (w 0x14e3ec80a711fa 0x82c1158ced1509 0x80e15a8f1c838f 0x5240cc829d05ca) (w 0x29c0888207040a 0x1a8c342807b0d9a 0xb43ec802b0fc2 0xfe43b981c70413)) (q (w 0x64c01c81790fd2 0x8ec0dd88cc838f 0x1ec39786cd053e 0x1a344e2814911fa) (w 0x64c0e3848d0cce 0x1f8401687d9014e 0xe40a581790056 0x52e15a85f48073)))))))) (q (q (q (q (q (q (q (w 0xe633480390fb5 0x36943eb82d30fd1 0x82c763829c82f3 0x246a0c9ce2302a6) (w 0x11720ddc41b19f6 0x71e30185ff0906 0x71a113c42d04f1 0x69c0018723138e)) (q (w 0x138430782471966 0x1f8403d8785005a 0x71e21f887e834f 0x3bdc6fe8bf300c9) (w 0x196339867b0d16 0x19401b80350b79 0x1dcc3a185d10e66 0x41c35f876907f2))) (q (q (w 0x1fa4032c8fd0d36 0x28c04e87e503d6 0x28c0d381c70e7a 0x1bac39e87e1013a) (w 0x5e43f287e90ade 0xe46d288fd0d36 0x90e1d888d2834f 0x1b346598a650bf9)) (q (w 0xb143e8424580f6 0x199c104820b0456 0x46c3f383f90ee6 0xe40bc81a70fca) (w 0x27401a8c328237 0x5e600889491966 0x23f434d81070fb2 0x46c2d881eb0e7a)))) (q (q (q (w 0xddc53f41a7805a 0x13e445488ef0b86 0x118c4db84c30aa2 0x1cf404d8eaf0c1e) (w 0x46c01c802d034e 0x158c6de84c08413 0x5e4446860f08c6 0x26c3f081070cce)) (q (w 0x1cf4053869b0eb6 0x20f444388fd00f6 0x16c401c802d0412 0x1f8a0bcc11b03d6) (w 0x5e405387e1087e 0x10fc3f042098e7a 0x82441d824991d6 0x2dea0bcc179005a))) (q (q (w 0x1f243aa8cd30ad6 0x1d6c0e088cf01fa 0x20f447e869b00f6 0xa5c39c40fd805a) (w 0x246c1b2819913da 0x3f44358cdd0a3e 0x223445380a70fc2 0x26c0bc883d110e)) (q (w 0x199c03d873d0eb6 0x16c401c802d034e 0x35a420240fd8236 0x147407e87d70236) (w 0xefc58341798072 0x359a0d3c88507da 0x9cc33381a716aa 0x7bc3398d550e22))))) (q (q (q (q (w 0x274051805903e6 0x1cf408389491966 0x16c4123817907de 0x1a6c1fc87d70236) (w 0x1ec36688fd0e76 0x54c6a7417981fa 0x2e7420287e70a3e 0x27405180590fc2)) (q (w 0x1cf408386eb0136 0x1f5c08d85b102f2 0x1ec3ad88fd0d36 0x3f63f2803901fa) (w 0x36920bcc4d10ee9 0x22d43f040fd81fa 0x68412287d6834f 0x3f401587d90fc2))) (q (q (w 0x80c14e41a1805a 0x81c0cc8149122a 0x7be03d86cd040a 0x7ba0d3c02b034d) (w 0x29c0888101043e 0xb43ec802b0fc2 0x28dc0e88a9c83e7 0x8f45ce8e050132)) (q (w 0x54c14f829d0142 0x1f5c02f80590fce 0x1b040d08adf03e6 0x1ec35186cd0eb6) (w 0x29c01c811b0b62 0xb43ec802b0fc2 0xdca01cc7db01fa 0x28605380a3013a)))) (q (q (q (w 0x1ccc1da86ff1041 0x1dcc2e88b0709fe 0x3f647e873b07f2 0xe208dc69d0209) (w 0x34443440398cd2 0x68601c87d481a3 0xa2c0458a6d14b9 0xd620e8c1130342)) (q (w 0xbbc0cc82b51d0e 0x14744a48cb31676 0x7be11581ee83e7 0x80e5838d6512ed) (w 0x2212103cd711432 0x1f92104c87f1d22 0x87e20c841d19fe 0x221c0628a0d1e85))) (q (q (w 0xd940128a550016 0x121c30a8209043e 0x1f5c103829f0476 0x7cc379856303de) (w 0x256439d802d0fb6 0x1e6c35186d311fa 0x74403d875b07f2 0xa2c04580750136)) (q (w 0x212a0f9c6670342 0x1f82103c84d0efa 0x180c6b38b1108b2 0x3a1c3bc85630016) (w 0x5dc1ac8151045a 0xa7c0cc82b504e6 0x32cc59d87d705de 0x81c0f78949048e)))))) (q (q (q (q (q (w 0x22c33381f30b6a 0x684145809b00ea 0x1a8c369802d03a2 0x3e020a8c07b0f0a) (w 0x20642b781930c1e 0x1a8c36986c1005a 0x1bca0bbc039101a 0x15b406684690ac6)) (q (w 0x107447f8cb3112a 0x8ac1028ebb0332 0x203435f8769005a 0x15d40bb40cd8072) (w 0x2a0417782fd1756 0x37b406687d700f2 0x1dcc01c880d103e 0x1afc3b483f90f36))) (q (q (w 0x1e633381510fd2 0x264c42a863912d1 0x1c0c3eb40cd909a 0x3243e980cd03de) (w 0x1e4145809b00ea 0x5443f486a30d0a 0x80c40a40798cce 0x33647e873b102e)) (q (w 0x3143f08dd505d1 0x15041d8800b1512 0x15bc0be85bf07a6 0x2a040d186f30ac6) (w 0x245c3ed81ef0fae 0x334145809b00ea 0x5443f4866700f2 0x23f44ac8039005a)))) (q (q (q (w 0x34ba03cc6bf0ed2 0x2092066c9170b36 0x73c29741519216 0x20b44538dff120e) (w 0xfe43b986a30d82 0x5de44688870fae 0x204265890b0fa1 0x36bc02080cc82fb)) (q (w 0x73e409800a8083 0x3145558dd508f5 0x288426041d1819a 0x2c44805848f192e) (w 0x149a0f9c4390702 0x5f647e895902fa 0x80e425890b0f7d 0x35c0058a35021d))) (q (q (w 0x2a043ed42058226 0x1bca104c7e9040f 0x15bc10488490a8e 0x81406687d7005a) (w 0x82601c87d50226 0x44c06682070fad 0x248c06b8c2e840f 0x35c20a421f8226)) (q (w 0x87c712878f083a 0x8143f48209040e 0x44c33380390faa 0x17bc6b285bc81af) (w 0x3343eb882d0346 0x213410283550fd2 0xe408980d7102e 0x1afc3b483f90ee6))))) (q (q (q (q (w 0x242c3dc40d780f2 0x245c4fc4207902a 0x87e04d810e8413 0xc4c0a8822d853e) (w 0xb458882090fae 0xfe43b986a30da6 0x23f44ac82070cce 0x5f43f042098072)) (q (w 0x91c28e820882fb 0x82647e89590406 0x82421c84c30101 0x245c4eb800a8413) (w 0x1a2446887d2847b 0x130c409800b018a 0x80c10487e30102 0x23f44ac82071622))) (q (q (w 0x151c43142098072 0x7cc2b780810986 0x1fa40e887d71502 0x80c103817d0412) (w 0x23f44ac8039005a 0x1f9406b866700f2 0x1acc3f340799b4a 0x1f7c71289708103)) (q (w 0x199c0beca2501af 0x7463f280790342 0x205c0f9ca2f0aa9 0x3752103c039005a) (w 0x5c65ae826902e2 0x29ac0ec81db14f9 0x199c59283d507e6 0x81c28e802d02e2)))) (q (q (q (w 0x147452d807903a2 0x26ec3d8870882e3 0x266c4ed8b450996 0x199c47e8959123e) (w 0x1e40e881710fc2 0xb44eb818082e3 0x60413e87d68303 0x1d1c3ff82a70186)) (q (w 0x1b0447e873b005a 0xfe43cd86a30d0a 0x2e8a0c0c86b10fa 0x21ac0c087e1043e) (w 0x5c4426887d110e 0x1e447e872f040e 0x2fe42ff417183a2 0x1a0c3c28a3d1dda))) (q (q (w 0x28bc123807b02f2 0x15d401c880d103e 0x5c433385b102fa 0x23e20bec7e500f2) (w 0x111c3414181945e 0x13fc50f41d1945e 0x23f44ac81d98fc6 0x276a0edc17d00f2)) (q (w 0x81e48f899b0526 0x159c3aa8f0f0419 0x17fc17e844b0fc2 0x185c4a48a450826) (w 0x1a8c36982470aea 0x2232104c07b0f0a 0x213443e82090cce 0x5f40b885b103b6))))))) (q (q (q (q (q (q (w 0x186c2ea867c82e3 0x17fc2428b1b0e0a 0x16540bc859d17fe 0x91c4f889711bfa) (w 0x20344088819103e 0xfe43b988fd12b2 0x1da403d87850eb6 0x185c6be417d8d7e)) (q (w 0x5f20edc86d10e6 0x83601c87e9144a 0x25c426580c91fc5 0x247c12381db048b) (w 0x256410687e10f9e 0x5f403d878511fa 0x25640ec80390fd2 0x199c0b8807911fa))) (q (q (w 0x2fb44c9417d8fca 0x12ec01c87d503b2 0x5c447e817d12b2 0x3247f2417180f2) (w 0x81c122891f02fb 0x5c43f08181123e 0x1e447e89590072 0x1f820b8c7e50cce)) (q (w 0x35a0c0c3df0d66 0x6844eb807911b2 0x202c37e41d9805a 0x15ac3a98c251dda) (w 0x7643eb81530af2 0x21b443981790b2a 0x1dcc2d8817100f2 0x5e603d875b07f2)))) (q (q (q (w 0x76647e895907bd 0x7646fe87871409 0x6840b882930fc2 0x7660bc88fd12b2) (w 0x16c4468818113dd 0x37f421388550e36 0x276a0c0c8fd12b2 0x37f40c088070192)) (q (w 0x5e40ec8b171126 0x25640d0817100f2 0x5e633387e511fa 0x2a0c0c661021d) (w 0x296c0c0c181129a 0x5c40bc81d9891a 0x175c09f41718342 0x168431a8eed127a))) (q (q (w 0x25c44708dfd0ba2 0x2034408881f18be 0x1e6c3b988fd12b2 0x33643fc417987f2) (w 0x211c7d880c91fca 0x91448f41db80f2 0x5e40ed8a250fc2 0x23f41fc89590f36)) (q (w 0x5c403c87e90072 0xa9c67641db8cce 0x211c43480d112ee 0xa9c4ae40d18d7e) (w 0x23f44ac8dfd140a 0x256410387e101a2 0x1fa401c88fd02f2 0x5c403c81db0cce))))) (q (q (q (q (w 0xe601687d90fca 0x1e62e8851119b1 0x2c02068c10d0015 0x4b409487d31b2e) (w 0x2c4a01cc0390342 0xe43f2410d99da 0x13e43af8a048073 0x23f44ac85290f1e)) (q (w 0x1f4c3a387e28253 0x1edc2ae87c682e3 0x21543a3888482f3 0x224c4f0808e83b7) (w 0x8ac3eb408f909e 0x8ae012810e841b 0x1f5a0d9c1b30fad 0x5ac3eb416782ce))) (q (q (w 0x6e60dc87d682d7 0x1f5a0b0c1610fad 0x17243eb41b18362 0x9363bd87d6848b) (w 0x182a129caad0fad 0x26f43eb425983d6 0x9b666987d684bb 0x2c92137cccb0fad)) (q (w 0x7ac309427183d6 0x9f60f58ab484ef 0x1f5a0b7c1eb02dd 0x36ac3eb42819b62) (w 0xa5e68287d68513 0x1f5a153cb5f0fad 0x2bfc3eb42c59cea 0xb866fc87d685a7)))) (q (q (q (w 0x1f5a172ce990fad 0x1c1c3eb42e79be6 0xbc627987d685d3 0x396217ece310fad) (w 0x7ac5d7431383d6 0x4ce0f58132863b 0x1f5a196c1eb1ad1 0x1d243eb413d827a)) (q (w 0x7e0f5801e8683 0x1f5a1a4ce0d0fad 0x37c43eb4359933e 0xda64a987d686b7) (w 0x1f5a1b7c6050fad 0x7ac46443738a42 0xdee0f587b286ef 0x1f5a1c5ccb90fad))) (q (q (w 0x349c3eb43979802 0xee653387d6873b 0x1f5a13fc27f0fad 0x7ac2c143bf9d1a) (w 0xf1669887d68783 0x222a1e9c7930fad 0x36bc3eb43dd83d6 0xf8e2f987d687bf)) (q (w 0x1f5a1f4c5ab0fad 0x1e243eb43f1937e 0xfee4d687d687e7 0x1f5a036c1eb00d9) (w 0x2edc3eb440396b2 0x10de78587d68847 0x1f5a21ec9510fad 0x280c3eb444994c6)))))) (q (q (q (q (q (w 0x116672587d688af 0x1f5a22ecb630fad 0x1c43eb445f93ae 0x11a669787d680e3) (w 0x1f5a237c1eb0c19 0x1b943eb40f981f2 0x120e24b87d688f7 0x1f5a1d3c3a70fad)) (q (w 0x7ac0c344979a16 0x126e24d87d6830f 0x5da250c1eb0c7d 0xc043eb417783d6) (w 0x7d60fa87d683d7 0x1f5a018c0310fad 0x5a43eb43018eae 0x33606687d682d3))) (q (q (w 0x1f5a11ec23d0fad 0x1043eb41bb8376 0x129e54787d68083 0x1f5a199c3330fad) (w 0x7bc3eb425184a2 0x2de05b87d683df 0x7e2256c02b0fc1 0x1bca034c06b00d2)) (q (w 0x1f6c0cc85c31966 0x8c012858d0836 0x245c2a3823d021e 0x68401c8111005a) (w 0x21340d3885480d7 0x7e4123822c83f3 0xe435186d30222 0x16544ed422d82a6)))) (q (q (q (w 0x1f9420e88f30a72 0x1bcc52185631c4a 0xa2c48b80750016 0x54c1fc8743005a) (w 0x2bac0888205045a 0x68403580390056 0x1a40d387d0896f 0x5dc7128d930a72)) (q (w 0x16c40a9822d096e 0x1b041fc87430056 0x4440d082050d46 0x1a601c84ad00d6) (w 0xa2c0128917017d 0x2cb420e88e30832 0x1a4443889310fe 0xac088802d040a))) (q (q (w 0x1a60d08039095a 0x43c04d8e1f13c5 0x1ae3ef84ad0222 0x2a4c28880c91001) (w 0x221c449886d0996 0x21b42138b2c817f 0x5de443889310fe 0x1a40d0806b0071)) (q (w 0xe425680bf00d7 0x5da05fc0690342 0x12b403480bf00d6 0x332034c6670072) (w 0x7ba020c0410226 0x1f6c13d810f0136 0xe408881a10fca 0x2cb40d3887e80d7))))) (q (q (q (q (w 0x2ec42cd40bf99da 0x2fc106826d164e 0x10403586670f2e 0x12b4088802d0fca) (w 0x10603481a10072 0x213a035cd170bd1 0xbbc0c940bf83f2 0x1b04087809b13d2)) (q (w 0x1bca0bbc6a30da6 0x1d448b80c9011e 0x23e333802d0516 0x174455780c910fd) (w 0x21b4047806a8327 0x221c03c87d30326 0x1e1405f81a302ee 0xfe403d87730f36))) (q (q (w 0x1fa42b780410cce 0x12b408881a100d2 0x9043ef40418072 0x1f4a035ce2500d3) (w 0x682047c5110192 0x1c0c3e940bf8192 0x3343518685017e 0x44410281130fd2)) (q (w 0x2fe3ed81a10072 0x23c0bbce251565 0xe43f286670056 0x1f4a047c0bf0342) (w 0x364c29c407980f2 0x389448b8415083a 0x199c0158111018a 0xfe43a181a10082)))) (q (q (q (w 0x260205fc039011e 0x2fc3e982ff1292 0x64e04787db0082 0x223443e820903b1) (w 0xe408887e90326 0x1f6c0d080410cce 0x2fc03c4041811e 0x1043ed83f90f36)) (q (w 0x23ec1ea40418fca 0x1aa03cc27102de 0x23c020802b0cce 0x1f8201cc7e50072) (w 0xe43ec40419736 0x36e201cc669005a 0x1f5202bc42b00ae 0x1f72047c0390002))) (q (q (w 0x5be11880bf8072 0x19aa0c9c03900b9 0x2a404c41a18072 0x1a8c3698153053a) (w 0x26615e890f041e 0xb0422983e707ad 0x1e3410e8ae91af2 0x133450089a90dda)) (q (w 0x31441fc890f098e 0x20642ca894f1062 0x1352054c80f05ee 0x1e6c42d8507131e) (w 0x1fdc47e873b07f2 0x24d4170897a8347 0x88434888050f7e 0xaf44178b1f0416))))))))) (q (q (q (q (q (q (q (q (w 0x1bb40d08039017e 0x5be0b7808f07f2 0xfe410586ed1271 0x8f408782e10fb6) (w 0x23c0b78111051e 0x2620ecc0bf057a 0xa643ed815505be 0x12b40a986a30da6)) (q (w 0x2fc15e81d902de 0x2a04cc7ed0fce 0x1f4449a808b05c2 0x13a20aac20b0442) (w 0x213c4768907006a 0x8544a181dd056e 0x1bb401c884515ae 0x5be35186c107f2))) (q (q (w 0x7663ed833b017d 0xe40eec8c30fb9 0x1fa0b7c16f03df 0x1bac3f041f98072) (w 0x82646a8816840b 0x1dba107c1d1102d 0x8b64aa820b131e 0xe43ed87dd05ee)) (q (w 0x216a0b7c5b102de 0x1f12120cd8712ee 0x64c0b7427b8072 0x205a04cc0990cca) (w 0x25bc442416f8e02 0x26409a87d485bf 0xa4c42b42e18072 0x87a149c86510ba)))) (q (q (q (w 0xe43ee807d0222 0x1f63ed82e103b2 0x1b0c30480ad07b9 0x212400541d9891a) (w 0x12341a0862305c3 0x2aec250829285ff 0x132c1188039139e 0xbfc4e781d90fc2)) (q (w 0x4d403e87d5051e 0x2192118c0390132 0xbfc11888551186 0x8c601c809900fa) (w 0x15c406d84f504e1 0x8c4149c1650402 0xe409a87d505fe 0x1f41478099091a))) (q (q (w 0x123417f82930326 0xe409a807d0faa 0x1d3a03ec099051e 0x8540da41358d2a) (w 0x8c6422884702ae 0x2172149c777053d 0xbdc41442418482 0xe43ed82470fba)) (q (w 0xe40ea880e848f 0x7743ed429f8132 0x173c51342ff8072 0xf5623586268677) (w 0xf543c5824506c5 0xe2c00582110c12 0x311c071822508ba 0x230c14f4211891a))))) (q (q (q (q (w 0x91c03e87db0422 0x21442642458132 0x21aa14fc039108a 0xe4042854b023a) (w 0x1f54122829f0922 0x21605f8099048e 0x1dcc2628bcd144d 0xc0c18382bb0862)) (q (w 0x2c8c4bb83f91496 0x211442582151286 0x1f431985750072 0x1f844e781dd0132) (w 0xe4071821103b2 0xa3c04c807d091a 0x2a08ec085048e 0xc3a0ecc6c3015a))) (q (q (w 0xb8c005823b08e6 0xbdc4aa820b06b6 0x1a8c342848d0682 0x173c0d982a883bb) (w 0x2b41ea847f0f16 0x82c15b835b0016 0x1bb40ee8955100a 0xd04112863307f2)) (q (w 0xe43ed87dd091a 0x214123809900fa 0x2b601c8230810b 0x47404289cf03de) (w 0x1f431985750072 0x21603e86650132 0x241ea806d06c5 0x4762f0831280db)))) (q (q (q (w 0x98c23a814506c2 0x84403685b50f06 0x1b624680e3188e 0x6020eec27b0109) (w 0x26424681dd0682 0x19940428111048e 0x50408e418180fa 0xf241b185a5030e)) (q (w 0x123410080db04e2 0xd840a28d40823b 0x16d43c1847504c6 0x2403c4187891a) (w 0x262468187000e 0x2408e866503b9 0x214015806d0302 0x91c147809900fa))) (q (q (w 0x1d426b84b88013 0x1b666e8383050a 0x313a03ccd650e69 0x451e407d8606) (w 0xbdc20540858072 0x216c18588608133 0x1ed208ec85f10ae 0x402c21c41819e66)) (q (w 0x10e41b0900a830f 0x107c40241dd8952 0x1f6c1fc86ed0fba 0x1740f7c0390012) (w 0x22bc3f442018072 0x2412382318c66 0x64c05f87db0402 0x4ac06280cc8403)))))) (q (q (q (q (q (w 0x2fc11881ee8257 0x7be00482470fb6 0x1d04382859f12c1 0x4fc2458f0117fe) (w 0x15d410c8af91906 0x306c17b82c114f2 0x203c40d80a907ee 0xa3c0008d6f103e)) (q (w 0x31444d487690fb6 0xfe43c686ed0072 0x199400481ef095a 0x13e457440a98402) (w 0x5246728938827f 0x2a4088821f053a 0x1bb405f87db083e 0x7bc35186d307f2))) (q (q (w 0x2610086650012 0x1a8c34e8051020d 0x2a6332808e80a3 0x20320f7c16b1949) (w 0x80601c880f0412 0x20f441d84ff0b6d 0x2401c88351066 0xa0432584828413)) (q (w 0x30c005816708ee 0x3140878039024e 0x86600487d8824f 0xc02118c1370fc9) (w 0x38c1044245878a 0x92442d42098a3a 0x3a1c3b742478072 0x2c0c881470366)))) (q (q (q (w 0x64609e851d0042 0x142413580f119fd 0x10bc4aa85b703d6 0x1f8448083b116ae) (w 0x1d0c12387db0322 0x31441fc820113aa 0x38c0fa80210072 0x64610481a10a3a)) (q (w 0x213442e82c3102d 0x64601c82090322 0x6ce16581eb0275 0x43c093813d05a6) (w 0xe40c88219078a 0x38140ff41918342 0x7ae2e889550b6e 0x7fe47e873b16ad))) (q (q (w 0x1dbc20b820b15a9 0x1e8c39a81990762 0x214442788a10ba2 0x1afc3b483f90ee6) (w 0x105c1c885c08413 0x130c26b83c3115a 0xe4089800b007a 0xf610c81a10042)) (q (w 0x2552124cfb70b6d 0x924131c7a3152e 0x2222135c1c7048e 0x9ac42e888704c6) (w 0x6441048039007a 0x218411b8734807b 0x1da401c82c3046f 0x8448083b10d7e))))) (q (q (q (q (w 0x6840c882190412 0x24144aa403d807a 0x27c40f5876484c7 0x206440788171036) (w 0x1dcc3ad8209007a 0x64401c83f900f6 0x49c348822c807b 0x7ae01c80b5017e)) (q (w 0x1143b7820b12a9 0x24041d882371c6e 0x1afc104876903d6 0xf44c981910072) (w 0xf610c81a10042 0x11601c824710b9 0xf3410087db029e 0x4f4005814d1202))) (q (q (w 0x8640d08021007a 0x53e089897c829b 0x25dc5258733044d 0x213442585d109fe) (w 0x1e6c3b98851109e 0x1b5c3e3419187f2 0x22bc12441eb9102 0x8040c8804505f6)) (q (w 0x18cc0a6856f029e 0x68401e82190042 0x245c09381b2808b 0x4f400583c505a6) (w 0x4ea09ec0210072 0x2c0878127073a 0x8401c8471016a 0x4ee4608e36824f)))) (q (q (q (w 0x844c9813d024e 0x68401e80450432 0x28b41658168807b 0x7d40f1892114c2) (w 0xcac23480458656 0x68401e82190042 0xcac1088468824f 0x68401e81270432)) (q (w 0x49e1e2810e807b 0x44401c813d8f8a 0x536004803d0fb2 0xac08888c10199) (w 0xe40a687c5019b 0x44409e414d807a 0x1f640a6832b08d2 0xf60048039007a))) (q (q (w 0x536047813d8cca 0x24041d88b570fc5 0x23f439d80ef0fc2 0x53401e849b1326) (w 0x614227414f8432 0xb4c4e080931546 0xb543328aeb0016 0x126c0a683c5029e)) (q (w 0x53e01e80390432 0x2c7c0ed801b1155 0x1a443e983a307fa 0x1cec3cd875b0ed2) (w 0xfe403d86bf0d0a 0x264c09e86a311fa 0x2401c814d0256 0x53c10c8305007a))))))) (q (q (q (q (q (q (w 0x2c29b8aaa8037 0x264c09d8471016a 0x864182801b029a 0x33ca00dc14f007a) (w 0x1582095c5951afe 0xe346bd838f027e 0x1dcc09584411266 0x207c407881907f2)) (q (w 0xc143ed86650002 0x44401587d9019a 0x2401c814f0036 0x115429e401b807a) (w 0x129c2b188150132 0x63c1998085101a 0x336c01c80010e62 0x86401e84110fc2))) (q (q (w 0x91401e86650036 0xcac23482190036 0xf1a042c01b0432 0x49c3328731094e) (w 0x1f6466d8111007a 0x11a400d8009010a 0x2400d87d90656 0x2034461880e8037)) (q (w 0x217201ec0390002 0x692042c039026e 0x86400d8085026e 0x9f40488276810b) (w 0x2c3c3e94099816a 0x2c05589a3019b 0x2bac00d83f90dda 0xf405f80850132)))) (q (q (q (w 0x39a04cc01b0432 0x1400380b11346 0xcb410c803d0132 0x216042801b0a3a) (w 0x2664d180ab12f1 0x264c42d83390fee 0x39e01c884510ba 0x9f2093c0b505a9)) (q (w 0x2bac00580ab04be 0x4dc07381a5024e 0x21410c801b007a 0x6844d18444810b) (w 0xf401c80850162 0x2dc201ec2190036 0x23c57582190222 0xc9a01ec03d0056))) (q (q (w 0x6a042cb230496 0x165467940e785fe 0x207c4078819042a 0xb3a093c3f90ee6) (w 0x43c3ed89e905ea 0x49c05f87e90222 0x39c01c801b0002 0x1f4a000c03d0432)) (q (w 0xf63ed87e30c8e 0x44443b8113063d 0x2407387d9011e 0x59401e84ac824f) (w 0x1740888233024e 0x2407387d9011e 0x2b32095c0390002 0x8cc09588851c52))))) (q (q (q (q (w 0x49c0b284ad0222 0x39c00487d900ba 0x60008039011e 0x85453a85d11e2d) (w 0x49e01c8851108a 0x1a4409389e90fd1 0xfe437687730f36 0x8cc000801b0072)) (q (w 0x39c08880090fb2 0x73a000c7ed011e 0x6e20e84c318fa 0x172093c34f1599) (w 0xe400080e70cca 0x403087d48003 0x18605f80390432 0x862073c0010fbd))) (q (q (w 0x264c364412b826e 0x2b443488221037e 0x130c14182b5163e 0xe41fc878f0e86) (w 0x7d405f8a9f016a 0x18405a82510256 0x94409580450432 0x74c3fc40458432)) (q (w 0x1142138ced037e 0x86405f80610002 0x1f7c4bb8080808b 0x1c6c1fc87430f1e) (w 0x5f44cd408191fa 0x421381570b6e 0x464040413b80c2 0x41fc86ed0276)))) (q (q (q (w 0x2fc2d880450fc2 0x24c35e40458432 0x9440008a7f1326 0x46610c8061016a) (w 0x2e4407f864f0979 0x2d408c832b05ca 0x12ec095821900c2 0x8745a140ff808a)) (q (w 0x13240408b391dee 0x39c21389711bfa 0x1f841f183f90e86 0x402284bb01fe) (w 0x11610c80bf00c2 0x18a419589930d79 0x3fe0008251016a 0x2c5a022c0450fc9))) (q (q (w 0x112c25f84c3148a 0x1ec3c2900306ee 0xac40808d9b0476 0x46605a8b23056a) (w 0x119c0b684271b85 0xa1c2c285cd1f8e 0x1fec4c98043018a 0x99c0a181190c0e)) (q (w 0x5241938c170332 0xad46cd86c10562 0xe459189430d46 0x86405a80010202) (w 0x40602280bf00c2 0x37f47c6839f1131 0x18405a88570796 0xe468489590432)))))) (q (q (q (q (q (w 0x1a4208cc001008a 0xe41bb82870192 0x370a095c143016a 0x1fec056815b018a) (w 0x99c0e6812b0aea 0xab40a48091064e 0x2c8c4a182b50562 0x1a8c3608119042a)) (q (w 0x4022803907f2 0x18cc0308219016a 0xbcc36a40918202 0x2cc40bf827310f6) (w 0x2c8c4a1897108ce 0x2b600480e7084e 0x11405f82150122 0x166436d82c68203))) (q (q (w 0x25c459881b51852 0x250c13983ed084e 0x46610a83f91646 0x2fc080863301ce) (w 0x11400480910fc2 0x71414440458fca 0x80a048caa305b6 0x37f40bd8a05037e)) (q (w 0x1840228471108e 0x40600083f90e86 0x4ae23180b714fd 0x4f605a899514fd) (w 0x37f43a1896d016e 0x4423884b09fe 0x4f46fe8868816f 0x2814371873b12b2)))) (q (q (q (w 0xe400580c508c2 0xd1209ec0b50002 0xbdc15a82e3128e 0x144c282c50476) (w 0x11c409580b7027a 0x86405a80bf0002 0x2d41808061008a 0x35c05bc0610432)) (q (w 0x6343ed40d78002 0x1bb43c780810986 0x1f8405f83f90276 0x20605b80d70002) (w 0x424682250181 0x1e6456784a28183 0x13ac26d8a2d08b2 0x6c45a883bf04aa))) (q (q (w 0x23a426c892103c6 0xcac06083010162 0x2dc10c80d70102 0x11602280610002) (w 0x2fc10c88c30201 0x2408c4061808a 0x85403080ac8103 0x202056c045017e)) (q (w 0x2fc05680e70c66 0x1f9402280610fc2 0x43c080fe808b 0x17c40f8857a80c3) (w 0x10ac58a877311ce 0x214c1f586630b2a 0x215c42f88650f82 0x1f840008039108a))))) (q (q (q (q (w 0x2b62ca81808103 0x5543e8811f100d 0x1f9c05687de816f 0x11406d80c9016e) (w 0x2043ed83eb0ee6 0x4047821900c2 0x137c7d886ba80c3 0x198c47385951b76)) (q (w 0x3062958934816f 0x23c10c804500c2 0x35e0fc804480c3 0x20442d86ad1269) (w 0x401c885710be 0x2063f088fd0e5e 0x211c4278a110f7d 0x20a073c00110aa))) (q (q (w 0x5c0a483b304a6 0xdac5d187b113da 0x255411087c30f8e 0x23f439d872f0936) (w 0x25a00bc66311ce 0x75c21983bb06e2 0x17c40ff8b53033e 0x15945118dff1156)) (q (w 0x21bc43482210436 0x1afc00080090f86 0x1a8c37b876b1402 0x20e33188e70b2a) (w 0x5c0418dbb0541 0x239c50080010b2a 0x268c40340178cc6 0x5c3e88221023e)))) (q (q (q (w 0x24d407387e7126a 0x1f7a00bc6631402 0x26c041ca1b13ce 0x1f840408017012f) (w 0x18447e872f01ae 0x23c10c8001008a 0x22aa00bc0450cca 0x2c62030c22113ca)) (q (w 0x401c87c31b86 0x2a605480448103 0x120406d85490121 0x1f6423180b52006) (w 0x24600080090072 0x2d4a05ac49b1325 0x239c2f584090b66 0x21843318a010e32))) (q (q (w 0x3043e0842b016a 0x217c43288530b2a 0x244000803910ae 0x24d405889908003) (w 0x1f4419288068123 0x198c0408a01015a 0x32404880010fb6 0x86405a856f0912)) (q (w 0x20602280a9002e 0x32404080610f95 0x15bc24480010122 0x2a40228219016a) (w 0x60228665002e 0x2112030c49b0131 0x20601c86910346 0xad42ec82fd0589)))))))) (q (q (q (q (q (q (w 0x2044558b1f0416 0x11401c80610d22 0x2c05889a280c3 0x5e2040c0c3018a) (w 0x1a4413189570442 0x1a8c34286f70072 0x23f439d83f90f36 0x24d437a866e8123)) (q (w 0x1f6c348809112ae 0x2fc35186f70072 0x5c040800100c2 0xf6402280a90432) (w 0xe41cd4001817e 0x864000808119b6 0x1143328045011e 0x5e39b88148003))) (q (q (w 0x1784503835d005d 0x10c530803b0b96 0x24d443b87950cde 0x26a40b887da805f) (w 0x23f435f873b0dbe 0x243ec80c10102 0x1e0a022c1a1011e 0x1a4417180618476)) (q (w 0x11435f87db0dbe 0xbc2b780810182 0xac01c89350156 0x1f64088808f0342) (w 0x1da017c0090002 0x8ec18e82ab003e 0x118453a8829056a 0xec3ed83f90dda)))) (q (q (q (w 0x21dc01c81330016 0x2400087d90222 0x7e047802f017e 0x1f640408681017d) (w 0x684000808f0012 0x35b200fc01f005f 0x64c000403b89c6 0x19bc1298468808b)) (q (w 0x76a03bc9350656 0x1b7c4d487d3007a 0x59447e86bf0e76 0x44443b897b095a) (w 0x23c00f80450182 0xf600480010fb2 0x1a8c48782b50075 0x2fc10a87db0d22))) (q (q (w 0x25ec0228077007a 0x23c088803910ee 0x2400087d9003e 0x19940c94009805e) (w 0x1f72000c0010012 0x25a43fc40098d02 0x132c2a8401f90d6 0xe616e8000805f)) (q (w 0xfca01dc1830001 0x1dba01ec0010a3a 0x88c4a081471782 0xf43ee80010c02) (w 0x11419b866a808b 0x18041e681ba808b 0x1a7c28e82130002 0x1de0008401079a))))) (q (q (q (q (w 0xba41a38ecd0fc1 0x34c644820b1eda 0x180441b88110ede 0x1dc02286670fba) (w 0x56203bc001007a 0xd1c70285ef03ae 0x1d6c3a1877301ee 0x274426284c90dee)) (q (w 0x226c496871d0e2e 0x206000836b084e 0x2c8462e82ef13f5 0x9740f285cf0bc2) (w 0x410583f30c02 0x206441f81aa811f 0x109c04783b10102 0x410583f30ac6))) (q (q (w 0x2c17487e10fca 0x1dbc06980df0fa6 0x1f74070860100ee 0x401e80450cce) (w 0x4022866706fe 0x78421a800a80ef 0x147437080df04fe 0x11403b80e107e6)) (q (w 0x288a03bc0010c02 0x34c00040818eee 0x2463d18892811f 0x225c4118a410521) (w 0x2661fc878d1082 0x2772054c1170fa9 0x116a055c88706aa 0x1fb42e8861714b2)))) (q (q (q (w 0x1f941fc879b0002 0x199c056c0770fd2 0x2d6655876e8163 0x1e8c4368b371001) (w 0x2fcc32b8a8c817f 0x1d0c48287cd1156 0x30643083f90ee6 0x10f2061c7a31031)) (q (w 0x316000806d01be 0x1f843d1883f0e79 0x1fa40618199018a 0x30e0cc80ad00ee) (w 0xb5a055c0ab1111 0x30c062c7e90f46 0x30e0cc80b100ee 0x2064c2570001))) (q (q (w 0xc5c00040d38622 0x36e300800081af 0x2073c4b50001 0x37c00040e181c2) (w 0x37606e800081bf 0x206cc0d90001 0x33c00040ff85d6 0x31e0638000819f)) (q (w 0x206ac0d50001 0x32c0004101862a 0x46617680008197 0x6a208fc039049d) (w 0x270c000412b8072 0x4ee0d780008267 0x209ec1b90001 0xc64000413f84b6)))))) (q (q (w 0x53e01c8974829b 0x20aac9b90001 0x26c400041578a5a 0x56e576800082b3) (w 0x20b4c2590001 0x9bc000416d84ba 0x5e6686800082e3 0x20bdccc90001)) (q (w 0xe435c417d8c5a 0x60601c8db282ff 0x20c1c2970001 0x2e4c00041858c6e) (w 0x63e1538000831b 0xc8cda90001 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(1,220453289410566),(4,105563586428961),(7,995415378846400626),(9,886435798775146764197513707584),(11,109416420733222023143743518),(12,8634085152673193787484),(13,581896805864601208052165320785),(14,963884132261617799),(15,8265069172312930631712),(16,136903090692231),(21,1761313),(22,1581239),(23,544988887400505376),(24,318540521099832580475467690464295337975814),(25,1121499123901980838),(28,59),(29,1058472368484171822),(30,129208052244526),(31,1585320400450592800),(32,1558363126532636763),(34,1117021915641020462),(35,842273747042017394),(36,1040455771018895529),(38,1585320401054195729),(39,1035913683047817277),(40,17594266558475),(41,927841584635306015),(43,12322906976431190171665),(46,15033958433),(48,8338910223693027098675),(50,264950301825801989006439890950),(52,119860592648280),(53,9150593986737599004769),(54,1121516718168596615),(55,1761376),(56,74961924054142259192291374),(58,14161666199),(59,8671005665717784920110),(60,1630416871743045713),(61,420),(62,19647295332748786695208970),(63,15101255872),(64,108205133293493156395671598),(65,103371644061222677013782550),(66,747771098652333521245802151968),(70,8265109721756839698528),(71,1794205),(72,9150620954452648878122),(74,116010826260627),(75,103371644061222679429931095),(76,74962034928266984528175210),(80,23576710133417695275835402),(84,86867928424477),(85,8634112177563385987114),(86,74961887327307638883901486),(87,8486470661088258187378),(88,69521499755580631295090734),(90,106114953068590),(91,5030616999908144163299599250546753),(93,3948040130968699535377),(94,12987516754068648362016),(95,569514683506887203641004212256),(96,8633940996796476825632),(97,4665508872173810443567636702715950),(98,579425459885191932849806458913),(99,1302685),(100,12148170866),(101,1286291),(102,1441237647027986464),(103,1286283),(104,7969961827572535935114),(105,12953559221),(106,1302675),(107,12685058205),(108,1302667),(109,15771983918),(110,1794207),(111,1794195),(112,1794187),(113,129207784661199),(115,98415552807026),(116,7342801794834034060705374474338346),(117,702628070041542716),(119,1843415),(120,3579046697202935562289),(121,70730204191755526925606976),(122,3948040130970779901969),(123,96722736381093845670412320),(124,779216205164716078),(125,74961444416241506202607663),(126,32342566140869712063578118),(127,1466539),(128,12953559197),(130,157232310509590),(131,157232310509582),(132,12987489725866499047456),(133,4427637461389677264968),(134,8265069172316688883744),(137,14698537099),(140,12617924778),(141,238046415151126),(142,896339319089546946721430265920),(143,1378164161628233746),(144,85771571437601),(145,355814610286403606),(146,1008911880117420065),(147,539799891323669420343353335872),(148,71032656976035377176051744),(149,1342097980676988938),(152,58829979639837),(153,12282388594),(154,1589806406616612896),(155,16644497505),(156,1711426688782966813),(157,11611234350),(158,11476754478),(159,12282388627),(165,101708516966422),(166,12684992669),(167,10537189466),(168,7139977687914897155813936638255136),(170,1302662),(171,124258908299378),(172,12617924747),(173,16443154602),(174,100616656707630),(175,765704855117422638),(176,127004935774254),(177,105563720646689),(178,1058472921126355058),(179,100616522227758),(180,8486331036854419079215),(181,127004801294382),(182,129758144315438),(183,614085966415816501887722848286),(184,1022413883913068590),(185,1117019715073531950),(187,9150593984538037985372),(188,12617859219),(189,12953559208),(190,136904365744242),(191,1697298636805591089158),(192,123155973718112),(193,8670987648019867975726),(194,16375767154),(195,127008023150799),(196,471007622769854957970962407552955151736838),(197,35737886253073),(198,15771942958),(199,98965845581870),(200,12416622762),(202,16644907145),(203,11408908334),(205,190229135499355),(206,8275507875632336085717309616029727),(211,544992186270670881),(214,747805852612901954708832616486),(219,71031291813405979613388946),(221,8486434630092149047342),(222,123708950847559),(224,1288072926284996619),(225,13356496605560697380906),(227,69521278376587316397604895),(228,113809588019281),(232,67707889606663762314788894),(233,53330676285469),(234,1040445317067309087),(236,8671010164365583270002),(238,136904701567183),(239,1035927981262946350),(243,129207784415402),(244,1860106500589715543),(245,111229809462636270257389633),(246,7600878292668978028559),(247,1044962121035604014),(249,554663031657897660813274251294),(251,1360113478899417102),(253,1360112928808026126),(254,1058448726903808046),(258,1288147144863383583),(259,871584749322847063534669062176),(262,106114751537198),(263,8265123243000947015710),(265,102816619053134),(267,353),(271,10738720791),(273,106115422855214),(276,97318121644078),(277,109412145684615),(280,16644833463),(282,113648177664750485791768606),(286,71032878224376474190790702),(288,8265123243003228979232),(289,914293953456300074),(294,12684992558),(304,1017931725836279922),(306,6936818044912748806259),(308,113256207974432),(310,106114013339694),(314,67707889543612267550670896),(316,940870701837821535947617566792),(323,8043748798918967836787),(325,106113543618705),(326,1843286),(329,11437746967876500570134),(330,4427732046876047278112),(332,1396146674501828646),(333,1396146674501828630),(334,1396146674501730326),(337,579425458704447166655320440862),(340,1062978720179241074),(343,13245307237657337069616),(348,4464580493531110891553),(351,5030609575595627290424260231094303),(356,118211393020039),(358,1008911880251736097),(361,828762947421552686),(364,1116998822071083153),(367,614084149521791335739221794848),(368,124254076059762),(371,96768365748270),(376,846779545893888046),(380,8338914727844826472562),(390,9150643533479386071154),(397,117659958247455),(401,13355924648408021327914),(403,1360122824748253222),(404,35736275640334),(405,127005875298350),(407,100066162565254),(408,69823362131476081516896302),(410,14508844018487257410486286),(413,911195502196530025296212394028),(414,123698749374495),(415,1017933926738837618),(417,1441187618913452080),(419,1441187618913386528),(420,1121523315976249390),(421,5030607102133806601611902011580447),(422,7261870192064704909931283600498710),(424,105562780344367),(425,8265069192108837552161),(428,1040455773166034990),(429,127005405274158),(435,16644759744),(436,8523368657782637125678),(438,123698749366295),(439,1044962121572474926),(441,7932924208294592069678),(442,299616249887921613549110288406),(445,8633923006042299793455),(446,123707272200223),(459,127005002620974),(464,517972787932479526),(465,9150639008433576607804),(467,101716906524718),(468,136352328237113),(469,579423646275164632418259566624),(470,130869429999517199419834399),(471,74960485185573316563566622),(476,963884131992821806),(478,47832447057951),(480,91282164170820652770910246),(487,60149737269758787654810196241998233606),(488,5030619468836640962804807104725023),(489,8670866033784344625198),(495,70730646931628243549503534),(496,12987052816778589233184),(498,69823509831548701609443443),(500,1035930730847363118),(503,43433863675935),(504,1040432129102463022),(505,129207784398894),(506,517972787999858726),(508,413),(509,1058472369222803502),(513,842273746303639598),(514,113252852039711),(515,856757880895007686586643243027),(518,846779546632380530),(519,12322888955435275247623),(521,522480784801194034),(528,117651435421727),(529,8523238035801391841326),(532,544998783407841367),(538,1121499123834781831),(539,1117019716348854318),(540,127008090284239),(541,7932514332894577295391),(542,842267148361449518),(543,968327252305772575),(545,83016886444082),(547,1008926173902381086),(548,109416937300590238454603822),(550,1058472918575366190),(555,571994192503022838055887429655),(556,128105185640494),(558,1040455772629164078),(559,1058472368484212782),(561,120410953375858),(562,118211795902578),(566,136905640812658),(567,71032915266509249379713071),(572,981901281160478835),(573,8523220008206661992494),(574,134155586650226),(579,134154512908402),(582,129208120270962),(585,7859263338288086687922),(586,65893947393870761792094364),(587,1040437628204556334),(589,129204898291758),(593,1121523314097201198),(594,475416731603473910587657150495),(597,36574249258400280969076767),(598,704545),(599,1540278906820018198),(600,481935193277063238),(601,47834259308566),(605,15705333875),(627,8338910223695779127410),(631,190221619183690),(632,120409073729670),(649,129757606928499),(650,15385638519639512858684),(651,1053963273782313099),(654,15436898419),(660,1585320401323098144),(664,1585320401323032608),(665,3579082725447983947798),(666,70730646931632084994351118),(668,1585320401323098192),(671,19647258394216945615552526),(673,117269752542751101043810383),(676,115461137539186),(677,17594266599438),(678,19647110820264355939139598),(679,35737349390365),(680,53332488683552),(682,67707889498577370117046302),(683,66528171720760),(684,66528171876412),(685,1040445326731919498),(694,8264852999530279600158),(697,1058473471284658290),(699,8634085152673193787434),(707,8265006138963664830525),(710,11409866798),(726,100615918420001),(750,6936868843000473018281953585455155),(753,124259646742642),(754,124259109585010),(755,11409039409),(758,517972787932028935),(765,1121520566459342962),(772,1058472920454709362),(780,981870487183949856),(785,1117019716348600366),(786,1017933926738862194),(797,614088989689704316686761353303),(800,68009751716821545016410145),(805,105565264421008),(806,9150602992287317287026),(810,614080526249628192074428178464),(817,424),(822,213856219643910),(823,100615985488010),(828,2332729671694044334416522490560518),(829,224851335921670),(832,85771571175457),(833,53332488618016),(835,3948017612972844769340),(839,986407080079450226),(841,3383583),(845,3514655),(846,3547423),(849,432),(850,213310893555784),(851,1099002568590942322),(858,3186987),(862,569518312461471699435135221875),(863,416),(864,3547439),(865,1058472920454586482),(869,846785747067592254316488155151),(870,3449143),(871,36573806387904480635379734),(872,35737349382173),(873,3547447),(875,1657383493254520849),(876,8043708210992822616093),(880,846779546565165170),(883,842274297670320242),(884,1121511768487010418),(885,1288077325875019807),(888,123155906691105),(891,3547457),(892,123624987840968476690931730),(893,34759827421229969580310534),(898,224306009833544),(901,752164366870962246),(902,32039633624114613744893962),(903,396364600662482975),(906,129208119550066),(908,3481935),(909,3514703),(911,1558304301117038671),(915,1017916332539568242),(916,977399330868158599),(917,3449175),(918,111829881547431942942285874),(919,3514711),(921,1657384043413250121),(922,199018786078794),(925,3514715),(926,2147737622),(927,1017933924859535474),(934,13356496664934795034666),(941,3449191),(944,355820107844550687),(949,3481963),(951,11812552750),(952,4243233072146943696927),(961,8338910223695174844530),(962,3449203),(974,856720401538786439463030382670),(976,8265123235304366096417),(977,63229100089386),(980,544998784078979163),(982,1116992767508471840),(994,123158188507169),(1013,57494912166266088324436146942078353439),(1016,8043748803866770071667),(1028,9150625516333104226419),(1040,6174761042),(1045,9150602976892342558834),(1047,544971292731113504),(1052,9150593984536427307062),(1055,8486322015906839584791),(1060,15167807602),(1065,8486466157489234174016),(1080,118210050646062),(1082,7261716727097430492021553269260367),(1083,100616052662407),(1089,8043645194137707954209),(1102,311),(1105,2941249),(1106,1032478264744939676290152759368),(1107,1117019166458323040),(1109,35738154827808),(1113,968372336846889098),(1114,4464575989931483521057),(1115,1873550777474736160),(1116,1121511768352768114),(1117,9187320821352739422322),(1118,886440030015578486134232768542),(1119,128106997817542),(1122,15385386260885708177437),(1126,1058472920119394418),(1127,43432857034769),(1135,104580717400720310513917982),(1138,711647912471961630),(1139,3481959),(1144,7181402172),(1150,428),(1153,74961001415156162498355282),(1157,1585320401255530513),(1158,856725237389638850566653927454),(1160,53332421484576),(1161,67707446668632111660138526),(1168,11812519982),(1170,106393515870362343802937424),(1171,896319142465953906),(1172,8523287577596651708530),(1173,1008911880251637793),(1177,123708951281809),(1178,123705729663121),(1184,869297544567799922),(1185,35738154819616),(1189,123708011438230),(1196,3514721),(1197,12987052816778588848157),(1205,12550643846),(1208,53332220174368),(1211,53332421509152),(1218,968374537145081902),(1220,3481903),(1228,123707272192023),(1229,981897974974750798),(1232,355810211233259542),(1236,3416445),(1237,9150593972441799458873),(1239,963870386418876447),(1242,105563720744993),(1245,981897974974726225),(1254,842273747645841542),(1257,10551893420373096783894),(1258,3416411),(1260,1116992767508480032),(1269,1053928081825734717),(1270,1612355193964904486),(1272,8633787858466026315806),(1273,97318390079534),(1274,8634112177563386011744),(1275,70730646877534465519370282),(1278,9150593986729276547159),(1279,10469744731),(1280,3481969),(1282,123159933321309),(1284,3383659),(1285,127007553347719),(1287,53332421525578),(1289,111229440257538819161980958),(1291,4280058992004488953888),(1292,8486484158686758821927),(1295,1585380325042389024),(1297,13208413755560050876454),(1299,911160140673584439623822999596),(1301,10551893412126692392977),(1304,581900130816564151433211117614),(1310,1116979576859156510),(1312,9150639008432972570679),(1313,114363102060679),(1314,1666398390298755122),(1316,1441187618644819997),(1317,53332421574688),(1319,164380478373928),(1325,15772434571),(1326,129207314800838),(1327,792356587177400500631468638240),(1332,7084369466306188484638),(1335,11409891374),(1338,1441187618913452079),(1339,7416487435123968778406),(1345,517963990832963606),(1348,127008023109834),(1356,14020966698481915174944),(1357,12986944727088460570656),(1358,6125438744705404038538038238920710),(1363,1008911880117026877),(1365,13960339595),(1367,486447589735653418),(1372,136355885252797),(1374,106113476558881),(1375,10604478497),(1376,123155772473377),(1378,8265123215508592926751),(1380,126447528566823),(1382,63228093358167),(1384,35737886392352),(1391,30238650318862),(1393,409868250168680467),(1394,8043492048657344897054),(1395,124807925784691),(1401,66528171884636),(1403,846816880043695580120248672326),(1408,53331682918429),(1411,190222021910602),(1412,1013413832088191132),(1413,3579082731499056414752),(1415,1441187618040840221),(1417,85768417181728),(1422,11437373169657520111647),(1425,35737886384160),(1428,103367622153040725921095702),(1429,1288055334098952209),(1435,53331615809565),(1436,58830382293040),(1438,118761685926023),(1439,118211393175687),(1440,1441187618644942880),(1447,100615783194655),(1451,1558308699096408138),(1474,1053962173465280683),(1476,224854490456104),(1479,1581152),(1485,1558308699163549783),(1489,103367400792108542871592982),(1496,11812298798),(1505,544971292730982417),(1506,129207784538314),(1520,208914994782300),(1523,1585320401255989280),(1538,1711434386572664924),(1543,1040450275608019079),(1545,9150625516330956423214),(1556,1837521980254511180),(1576,27918860446),(1578,842273747646120104),(1579,1053928081825964123),(1583,111229809408600771780157470),(1593,127005875372078),(1600,7261360160768925175141195976376392),(1604,14698373254),(1605,13960339531),(1607,129206509478033),(1613,13893156939),(1621,106114953125934),(1622,127008023109779),(1631,111230326025539916791283760),(1645,1499200),(1646,118211392749703),(1650,11140603953),(1652,123709890822301),(1654,123159127916625),(1664,123157852807261),(1679,123155906789409),(1685,1053962173465280650),(1695,118211392823431),(1697,118208238706823),(1702,102815948218414),(1719,9150449851754554531870),(1720,8486511180284925698087),(1721,7932928714643803816070),(1727,864777999537807390),(1730,13577857593819712462896),(1731,927847082864812096),(1734,12617969311018801094687),(1756,12322906976431257542670),(1758,1612398076126617698),(1768,8043645186436696907807),(1771,15637749806),(1772,129205167063086),(1774,8634112154473641828406),(1780,129205167005742),(1782,128653464543262),(1790,1585320401323024416),(1793,136355079987368),(1794,1612345298024603689),(1796,981871586695684126),(1810,136354475982937),(1819,70730646931632093517660294),(1820,927841585306673206),(1823,123157584527393),(1825,23575750664013640577925126),(1832,108202698242195238399959087),(1838,199018786078762),(1844,824256599485046922),(1877,8265123242997524987979),(1879,117659958239255),(1944,13208337187768711716937),(1974,927827290380312637),(1984,117659959279639),(1991,981863890114289680),(1995,8043744286519219970071),(2000,3579087224651779645480),(2008,128656685768782),(2011,1053962166686457949),(2017,108203104088588605979025455),(2028,86871888371745),(2035,113252852031503),(2045,7121285486749087408273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546947 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c9cc550001 0x1b84000419f892a 0x68e37380008343 0x20d2c0390359) (w 0xbc400041a98dd2 0x6b639380008357 0x20d7c73f0001 0x353400041b19912)) (q (w 0x6d64b580008367 0x20dccffb0001 0x99400041bf9056 0x73e5188000838b) (w 0x20ebc8bb0001 0x376400041db86f6 0x7966f4800083c7 0x207bc0f70001))) (q (q (w 0x84c00041f18446 0xce019800083eb 0x20fccd010001 0x24a400041ff924e) (w 0x80e13080008403 0x2104c3d30001 0xfa400042119282 0x86627880008427)) (q (w 0x210dc3f30001 0x100c000421d87f6 0x89627380008447 0x200ec01d0001) (w 0x108c00041fd83fa 0x8b621e8000844f 0x2119c8710001 0xcc4000407180e2)))) (q (q (q (w 0x9162268000846f 0x2123c9cd0001 0x11c0004249886a 0x6de0db8000808f) (w 0xf3a125c5870001 0x1034000424f8072 0x6046800084a3 0x200a01cc03900f9)) (q (w 0x21bc2138b01011e 0x1f606180771112 0x2ac046c08f017d 0x30c0cc807700fa) (w 0x2c403b8199018a 0x2fe537814680fb 0x7342f788ab1b0d 0xfe43b985d50396))) (q (q (w 0x2246ee86028187 0x5fa043c09d010e 0x2fa01ac0350186 0x1b40ef4089829a) (w 0x210409c87f28187 0x1f843758835107a 0xfe43cd808f0186 0x2c403e86a30d3a)) (q (w 0x6ea056c077015a 0x159439a80c38762 0x1dac05688191036 0x1f603b807d0cc6) (w 0x2b64018b3710dd 0x1f9405680350119 0x1a740838011011e 0x1e1439e80870d46))))) (q (q (q (q (w 0x244c40b403580f6 0x2c403e808f006a 0x23c166403580ee 0x1fca01ac0b1006a) (w 0x1fba03ec84312b6 0x1f4375881f12b6 0x23c07f833f0fc2 0x1a8c3a1869d0fca)) (q (w 0xd403b856f07f2 0x205c472856c810f 0xb9c114808f135e 0x51c0d7800b00da) (w 0x1dc2b7808702fa 0x23609e813b006a 0xb9a056c0ff067d 0x1bac40b40b18452))) (q (q (w 0x37f42cb8fa0818b 0x206c62f880f052a 0x1f641de88111032 0x4e61fc87730e86) (w 0x4e4062c0c51079 0x1f84351869d0cce 0x51c0ba8633015a 0x21c2b7813b02fa)) (q (w 0x21e01a8077011a 0x118c17c864d0015 0x1f6047807c811b 0x5bc056c2110169) (w 0x1fb4265807d0dd6 0x1a7404687e1018a 0x15bc1fc86a30e86 0x44c043803500ee)))) (q (q (q (w 0xcfc03680e680fb 0x6cc3de406d8226 0x210441a86d7017e 0x37b42f38a12816b) (w 0x20f2062c80f031e 0x1a7406286eb016a 0x1f841fc86a30ee6 0x5f433381af00da)) (q (w 0xd403b856f00fa 0x178c28b406d810e 0x1a9c231808d0c62 0x25c400f407d8c4a) (w 0x39c34784c30fca 0x15bc19f808f01c2 0x7e036803500ee 0x1f843ec83bd0fa9))) (q (q (w 0x1b67c08104806b 0x1de41a81d30fe5 0x3f6200fc01f0069 0x1f9400f8087811e) (w 0x23633387c4803f 0x7a05ac2c90039 0x59c2c640c58462 0xb440ae80328273)) (q (w 0x92406f822c82bb 0x5be00f80c50276 0x5d608980210431 0x9240b380f90219) (w 0x2614005410d8016 0x38406f810c82ff 0x3140b78175011e 0x59c07c410d803e)))))) (q (q (q (q (q (w 0x233c00587c90492 0x205c43580e101be 0x3140b78175021a 0x7c01687c5003e) (w 0x1f4c0e9880e803f 0x1bac40740c58dd6 0x1bdc34e8347106a 0x1a740628076821b)) (q (w 0x1a8c0868aa70d46 0x31605a800a80ef 0x2484086c0271a55 0x5d64ec87dc82df) (w 0x63e43f85d10f51 0x132c57b83651a55 0x206040818e835f 0x63e71c89771075))) (q (q (w 0x1f9c7c08b290fbd 0x15da0e9c4ad0056 0x34aa10cc19901b6 0x239c0e385651b7a) (w 0x28f457242538cc6 0x84c12987e084ab 0x1cbc1098255035e 0x6643f4809111fa)) (q (w 0x8b20d7c01f01b6 0x20fa129c20319ba 0x1f847cb83bb01fa 0x26c2e882530b7a) (w 0x664083873d0022 0x1dac351869d0ade 0x7c3ea80db0cc6 0x4606d87e9035e)))) (q (q (q (w 0x1c3c07ec3651709 0x69c40c41af81b6 0x1fb425684cb035e 0x4600f80110fb2) (w 0x1fa20d7ccdd0075 0x198c47387ed0102 0x20600f8011007a 0x464073810d0b19)) (q (w 0x204056866a821b 0x296c0c140118022 0x60e26184bc8103 0x1cf4051809d00c9) (w 0x81c3f081c70fd2 0xfe43a181d1031e 0x116008801f008a 0x204032c87510d1))) (q (q (w 0x1fb2051c51d08aa 0x11447e872f03a6 0x3e5a008c7e50022 0x23f439e873b16ae) (w 0x30a402640458fc2 0x294721867b1222 0x41c01b8f97013e 0x1a743f08045020a)) (q (w 0xde1fc87430d46 0x1e8c39a81990185 0x1dac43f88810aca 0x11628e821b0cc6) (w 0x27c420e8c8b0b71 0x20642aa881b1bda 0x147410d86630ed6 0x11421f8036809b))))) (q (q (q (q (w 0xde200801f009a 0x6bc0dd819b1f2d 0x314439e89d50136 0x7c3ea866701b6) (w 0x1ca459e40458022 0x80c129800b00ea 0x2c471b404d8bf6 0x1dcc109885b03d6)) (q (w 0x174413c409f87f2 0x13243758841085a 0x27c4bb8a4b09fe 0x314435189a90d3a) (w 0x4ec0a3804d0fc2 0x5f433382130c66 0x224072404d8ade 0x2260be810d1092))) (q (q (w 0x154421684311149 0x111c2aa8ded18a2 0x1142b78089009a 0x7c10980370cce) (w 0x4aa01bc0110c66 0x1ccc0e586a50d6a 0x1e8c2e88b390a12 0x220401f8dfd0382)) (q (w 0x1a8c34e886910fe 0x1161fc87730e86 0x3202026cfb113ed 0x1fac3f040898b32) (w 0x1a7439d8045087e 0x74410d86a311fa 0xe64798409f8a3a 0x21fc01f8dfd0216)))) (q (q (q (w 0x198c473874310d2 0x1d0c084843f07f2 0x127410d856307f2 0x4400f80370c66) (w 0xdc00f818f0842 0x1744399810a8187 0x22044b88dfd007e 0x1d0c319886910fe)) (q (w 0xfe1fc8773093a 0x109c2168fb104f1 0x2f9c4bb84ff072a 0x1e6c3a18633007e) (w 0x1a8c34e820507f2 0x27c0f980c3031e 0x234008801f006e 0x3da008c7e50022))) (q (q (w 0x216c35182bd0dee 0x8c40084037910a 0x2361b2870a807f 0x163204fc0cb0015) (w 0xec40cc841b011a 0x22042b287350f46 0x2e24455408d90fe 0x15ec38280f10b32)) (q (w 0xcc507814908a2 0x106416583b106ca 0x10b42188147082e 0x1a0c54c81b3083a) (w 0x223c4308fb70182 0x1e6c35186f702ba 0x198c3b5808d11ce 0xb428e821b07f2))))))) (q (q (q (q (q (q (w 0xd942f680308183 0x52404d83a10a96 0x64c1658033055a 0x57403381b3028e) (w 0xe430e80888063 0xeec1da84310f82 0x242c3d188f117c2 0x1d0c27f873512ee)) (q (w 0x1dac47383f90f36 0x127401885650cc6 0x38da033c401005a 0x19c044c0210772) (w 0x86c331876b011a 0x2b42033c0c10a3a 0xc1c30e80f1144e 0x17444788be11532))) (q (q (w 0x19c42f84ff12ee 0x1e6c3b5808d0182 0xfe433186f70ee6 0x86c319802d0d46) (w 0x1e429840678a3a 0x1dac40c89f11c12 0x198c06080670e86 0x19e28e821b07f2)) (q (w 0x19c03cc02b0111 0x4401f851d0436 0x381401c4067803e 0x239c110818b1156) (w 0x86c01840398cc6 0xe405540318a3a 0x27d4028802d10ba 0x222401887c9110e)))) (q (q (q (w 0x19c40b888710fa 0x147410d801f00f2 0x8b2018c011007e 0x1be201cc13b0492) (w 0xdac5d1819d080e 0x21bc43c84271536 0x1a8c34e888f1102 0x1cec397871b0e86)) (q (w 0x112028c3f911fa 0x2e6a033c1d1087e 0x19b203cc8671336 0x36e42a18ae3002a) (w 0xedc25881c11bfa 0x1cec03c842712e2 0x11434e87430e36 0xfe447e806700a2))) (q (q (w 0xc400f81d10d46 0x93a00ac51d0436 0x1161db8565081e 0x1e841a987710fa9) (w 0x112028c4ad0fd2 0x1a6c38d876b0382 0x21ac47e8ae30cc6 0x221c43e88891d56)) (q (w 0xc40288015102e 0xb400f851d0436 0x179c1a340158022 0x1bdc462885b0063) (w 0x28146fe874f0e8a 0x68402387d305de 0x4cc0fa802d01b6 0x281428a88b6808b))))) (q (q (q (q (w 0xe40d0804705de 0x8940ab80af0896 0x100400f80450ade 0x4401f801503ea) (w 0x23143778030807f 0x68402387d305de 0x1a1a018c13301b6 0x112c005824b03f2)) (q (w 0x8940ab80af130a 0x2174018856f1112 0xb400f803f10fa 0x540fa84010266) (w 0x4401687c50022 0x2b3200ac0dd0023 0x1f7416f801f8a02 0x43c1ab87d90fc2))) (q (q (w 0x9406387d302de 0xf41098e371a56 0xc60088233002a 0xc4446882f10b9) (w 0x82c08787d906ae 0x34ac71b816f004a 0x8cc00a803d0426 0x81c3f040258022)) (q (w 0xc611983f90e86 0xdac39684550bb9 0x21f4444803f90d6 0x1e14018883d110e) (w 0x1f84012807b0e56 0x441198015007a 0x34ac1158e36804b 0x1a4022c2330426)))) (q (q (q (w 0x240a028c03d0222 0x27f4265854508aa 0x1143f487e100a2 0x8cc01e80250222) (w 0x21f2028c011002a 0x1e140288887007e 0x1f64022807b0e56 0xf401287e90222)) (q (w 0x4411987e1002a 0x8cc10b8924804b 0x7f408787ed002a 0x106420e80db03be) (w 0x1f94008845f0412 0x239c2be8892807f 0x208433184cb093e 0x2b4201bc0371496))) (q (q (w 0x87401b885d1356 0x158c0c68149140a 0x1dbc105803f0102 0x1f843ec80db018e) (w 0xde00a80110466 0x1c2b780ff0f05 0x84c1ef82331c6e 0x440128015006e)) (q (w 0x1f9400880150062 0x1140fe823c804b 0xde0fe803a8063 0x31c502823302ed) (w 0x44400a810f0062 0x43a012c011004a 0x943f240318062 0x4dc1118180804b)))))) (q (q (q (q (q (w 0x552012c0250022 0x1a0a01dc11110ee 0x82420c841d140a 0x22041218416807f) (w 0x1a0c566841d10fe 0xf7c0cc82330fc2 0xf7c07f8a050f06 0x54119803f0ade)) (q (w 0x4406c80d5018e 0x545028268807f 0x1f9401f8011018e 0x1cbc04b810e807f) (w 0xc411987e111fa 0x3e40a340458222 0x3fc073815f0046 0xdc2b7817d0f06))) (q (q (w 0x4441198121021e 0x9401f8015008a 0x4406a80d9018e 0x7f409887e88047) (w 0x1ffc43e886b021e 0xc406380230302 0x4401f8111002a 0x8cc0108e36802b)) (q (w 0x3cc0cb8ad08043 0x8cc28e821b0042 0x8615a80d9005a 0x6840a381e10edd) (w 0xb4c01c82cb0042 0x3740ae80d901aa 0x1740088025002a 0x2182008c015005a)))) (q (q (q (w 0x1e8c40d401581d2 0x1e8c44040219032 0x19a4008402390fe 0xde55c847c804b) (w 0x204440a8ded155d 0xdf400840399036 0x844655403f8faa 0x203c2ca82ae808b)) (q (w 0x206440f88bd14d2 0x203c52487ee80a3 0x19e036881f14d2 0x26d201bc0370231) (w 0xf4047876f008a 0x58a022c0db007e 0x6d42c680271266 0xfc0088669136a))) (q (q (w 0xea458e402781b6 0x1a8c369818d0292 0x12b402887d9095a 0x1dbc10580810ac6) (w 0x36c02280270cd2 0x12ba013c03f0022 0x29c22a872f01fa 0x12b4010802311fa)) (q (w 0x26d2022c1990fb2 0x146008808f0cd2 0x9c028804507bd 0x3fc1ef4045807e) (w 0x26d404780cb0f06 0xfc0158045004a 0x21b2022c0270ade 0x2dc11a887f0ee2))))) (q (q (q (q (w 0x12b404c811d057a 0x1dac1fc878d0fb2 0x214c00940518cc6 0x1b604789b48027) (w 0x1b448680510695 0x4447e873b004a 0x9c022803f095a 0x8b40588146808b)) (q (w 0x3fc14940518276 0x1f5405387830476 0x23c06586a30da6 0x15bc0228025136a) (w 0xac25687d9004e 0x1dc44474025807e 0x9e011804d1746 0x9600886650049))) (q (q (w 0x82c0ba403f81ba 0x8cc01e8e3702de 0x31c4ff8acc808b 0x198c473804500ca) (w 0xfc01e866901b2 0x9411987e10022 0x1fb45e187b4808b 0xa6203cc7d90fba)) (q (w 0x93408c823b113a 0x5240f280db0472 0x24d44a583a9031a 0x354005876f03fa) (w 0x4406d845f0fb2 0x1842214089804a 0xea43ec810f00c3 0x19a403c812f0466)))) (q (q (q (w 0x15bc01f80450022 0xfe01280d50112 0x11600581fd021d 0x4433483a900c1) (w 0x43c04d80830ade 0x11447e872f0fb2 0x44401880d901aa 0x8cc3f080dd007e)) (q (w 0x960088665004a 0x315a018c6650021 0xfe5668b57076e 0x215c42d81310fed) (w 0xf40fa404590c2 0x6c201ec0250802 0x21fa030c0250936 0x239c46288bd07a2))) (q (q (w 0x4cc0fa86630d7e 0x3bc0d082ef0fc2 0x6d433289b50fa6 0x18404085630a3a) (w 0x94008849b005a 0x19e201ec03d01b6 0x13bc1a584250956 0x115408180a50a6a)) (q (w 0x1cec39784ad004e 0x101c011804d11fa 0x1a6c0268023095a 0x9e47e873b0e5e) (w 0x35ca026c1670015 0x4c4324061930a 0x1cf404d82b28027 0x37c116816700da)))))))) (q (q (q (q (q (q (q (w 0x66401080ff005a 0x225a03cc03d004a 0x60c2ab40898122 0x8b415a82a50126) (w 0x944c2837300c2 0x38da030c0ff027a 0x4f401e8025016a 0x1f4c18480ea811b)) (q (w 0x8b40b382b28123 0x1cf404d80910196 0x1840468015004e 0x1dac03c80230112) (w 0xb400880210cc6 0xf401280ff0332 0x540df82e0802b 0x4f401e856f004a))) (q (q (w 0x860cb88aa802b 0x464177817f0026 0x198c4738015005a 0x38406f803d004a) (w 0x37c07080c500da 0xe8a009c025005a 0x27b402740218042 0x106c20e8365197e)) (q (w 0x2c02180cf1556 0x2d4016876f0416 0x8e0a487ed004a 0xb401082ef0231) (w 0x9e00a8025007a 0x1f541dc809f169d 0x9405a80270056 0x2c0af8162809f)))) (q (q (q (w 0xb406b814d028e 0x46406780cb004a 0x9c3ea81150fa6 0xb4009804f023a) (w 0x94331876b002a 0xac0104013807a 0x163412380230772 0x1dcc00a802d016a)) (q (w 0xf433188e707f2 0x860128013027e 0x21e2011ca3d0545 0x1943ce803f0262) (w 0x38406787d30d7a 0x1cf404d8139048e 0x239c47e873b002a 0x8c010813f0cc6))) (q (q (w 0xb401e80130476 0x29141a54027804a 0xac256806d0146 0x8ec0108023004e) (w 0x1ec47387850026 0x9401680110cc6 0x179401b4011807a 0x15bc01280110266)) (q (w 0x460188015007a 0x35402680ff1cd1 0x1634012801101b2 0x9406c80d5009a) (w 0x21c3f240118022 0x115405384b28027 0x1f8457b89fd1072 0x16ba00ac8fd0e5e))))) (q (q (q (q (w 0x10642c583a51bae 0x297a010c16b070a 0x1dac490820b1cba 0x8e35186630dee) (w 0x66401185851709 0x188c11640238ac6 0x9e24b817a804b 0x20dc41d81310fe5)) (q (w 0x141c50b40319082 0x35bc40a8a3d0fde 0x3d442e4037901e 0x21843e0885b10ae) (w 0x207c1de8842807b 0x1362838acc807f 0x1f4c4d7804f902a 0x8411680cb01be))) (q (q (w 0x12ec00888090fc2 0x13441d406181b6 0x1963e9804f077a 0x12ec00880df0049) (w 0xcf410c402581b6 0x130c3ec86d90072 0x32c04987d3097a 0x441ac822d0116)) (q (w 0x36c03084bb0332 0x1fac4864079804a 0x1cec01280790fc2 0x36c03088fd0d36) (w 0x2e3c0268882804b 0x37c06587d30152 0x12ec0088021045a 0x4a010c4ad01b6)))) (q (q (q (w 0x4e04789b50cd2 0x13625686cb0fc5 0x13602686690431 0xaf458e8149086d) (w 0x29c56f804d01e6 0x1b4c009890d0c76 0x23f4351872f0e76 0xac25687d90042)) (q (w 0x36c25d8011004a 0x1fcc00f883c8043 0x1f8439e80a708ae 0x1f94502802e803f) (w 0x36c01140258cd2 0x21243f0803f004a 0x8b40da80df195a 0x8e008802102e6))) (q (q (w 0x1a3c1b78dd71c05 0x1cf404d8028804b 0x37c012822c805f 0xbc01c40258022) (w 0x5ac1b78387032a 0x1f92017c0db0332 0x130c1b386690db2 0x22c04987d3097a)) (q (w 0x94017822d036a 0x9601080230022 0x1d341f08b8f00cd 0x37c11686230ac6) (w 0xfc0088199011e 0x23f44ac869b0fc2 0x198c3b586a30dee 0xbe06d8023004a)))))) (q (q (q (q (q (w 0x9401789af0071 0x8e01180db0332 0x440b981b5157d 0x9b419187c6804b) (w 0x1122017c66b0fd2 0x47a01fc8810ba2 0x1b1414d83430606 0xc8c00188611482)) (q (w 0xbc334803f080e 0x82c3a6805b00aa 0x340b581710ac6 0x66406581b50f06) (w 0x1cbc34d802b0022 0x1b4c37b88fd0e76 0x2b7c331876b0d46 0x36c07f84ad014e))) (q (q (w 0x1f640cc80250072 0x840118abf0026 0x2b9c20d400381b6 0x360e7819f0b1a) (w 0x19aa010c0d3028d 0x24cc11c4023804e 0x58457381e3049a 0x79c01180270b1a)) (q (w 0xe5c0d881b5001a 0x6c2006c0030022 0x8e0018011072e 0x1302010c1f10041) (w 0x1302012c08b0126 0x17841b08479065e 0x1dbc07281e10a26 0x2042c68ae7004a)))) (q (q (q (w 0x8c00181b5001a 0xbbc01080370636 0x860f281b50046 0x1cf404d84c11f01) (w 0x17841b084790faa 0x5140c6816d15ce 0x840e28179033e 0x8c0408003036a)) (q (w 0xc0088397001a 0x861cb800a801b 0x37c07086230015 0x8e00684bb0022) (w 0x9e06580cf0041 0x20ec2e8850715e5 0x1f4c02783bd1082 0x1fb440487e1004e))) (q (q (w 0x3425d80030022 0xdb405e402f8046 0x23f44ac820d03da 0x1f4c3688044806f) (w 0x1dbc1058037036a 0x1fac08387e106b2 0x12ec00180110e7a 0x23f439d869b0046)) (q (w 0x1fba01bc00d005e 0x1f840988359036a 0x206c40a8811121a 0xbc47e873b006e) (w 0x4400684bb0046 0xe5c0da8abc801b 0x8e00680030022 0xe5c01181b51369))))) (q (q (q (q (w 0x3600680030022 0x11f42c289330cd5 0x163405f80c902b6 0xc3b740238366) (w 0x10c544831a805f 0x7845844037875e 0xbc3258037021a 0x6d401181b10cd6)) (q (w 0x91400180ad072e 0x112011c011001a 0x1f4c017820b0a9e 0xc05681b50362) (w 0x340118011048a 0x360088003072e 0x440068027157d 0x12463940038006))) (q (q (w 0x63425d400d9826 0x44001800d0656 0x11d40098ad0801b 0x163c2a485af06be) (w 0x7fc1d38ce50402 0x4f41b983f10016 0x4cc0d18227056a 0xc1958cdb001a)) (q (w 0x10ec4dd40038022 0xe410c86830db2 0x3612006c0db0332 0x82c1fc82190ee6) (w 0x82c03b401381b6 0xd64011c35b0fc2 0x12ec04780df045a 0x44332866701b6)))) (q (q (q (w 0x164c00940278006 0x5ac22e835b0b12 0x13a009c0db0976 0x3200fc7e1003e) (w 0x1f4c502801f195a 0x9c009822d036a 0xc008866501fe 0xc33386650f8a)) (q (w 0x4e05c83e4801b 0x206c40a80bb0f71 0x4a00fcd7f102e 0x1943f04013995a) (w 0x440d881b50026 0x1fbc28388de8027 0x941434027902a 0x1cf404d818d15ce))) (q (q (w 0x27540208f96804b 0x83c628873d004a 0x199c3328a050436 0x1a0c21f89ba804b) (w 0x1f840778a050032 0x1a6c39d80270dd6 0x6d4012803111fa 0x4e00180130362)) (q (w 0xb3200cc1b3017d 0x4c33381b50cca 0x44001800d072e 0x4e1148920801b) (w 0x29c4cd8a2b1f1d 0x23f40c786830d36 0x96676801f0aee 0x8b406f89af003d))))))) (q (q (q (q (q (q (w 0x19940f783810026 0x9142d381610cce 0x4400184a3001a 0x941148a768027) (w 0x190c25e87e10712 0x24c0c280df1172 0x199c332822d0116 0x128c07f8199048a)) (q (w 0x4c00881610006 0x23c03b4027801a 0x5c43f0820b004a 0x4c01380b1070e) (w 0x4ec0a383490946 0xc33386650332 0x4e008800d048a 0x10747c085330fc9))) (q (q (w 0x38455581f9003e 0x77412681ab0016 0x19941cb8019017e 0x3412280030cce) (w 0x4d200cc0130022 0xeac01e85310612 0x2c07081f9003e 0x27cc0f08ced0356)) (q (w 0x1f4c05f876f0416 0xc3338665036a 0x640098011048a 0x440098397001a) (w 0x5ac028858c8027 0x24ac0da8011000e 0x199c3328013157e 0x1cc32540078006)))) (q (q (q (w 0x248450580750052 0x2172009c16b070a 0x1bbc13a8b0b068e 0x160432885150986) (w 0x6442c6820b05de 0x6c45d8815903f2 0x19940eb81b5045a 0x3240be80110cce)) (q (w 0x6a4049844b08da 0x41400b874c8033 0x1dfc3b9869d1412 0xffc04d841d0be2) (w 0x19241b18c0f0096 0x119400785930b4a 0x141ed800306de 0x3e008835b0416))) (q (q (w 0x1a8c0c782b50759 0x15dc24982410072 0xda200bc7e108ea 0xdbc00786490c96) (w 0x23c08c8199002e 0x177c064866501ae 0x24c0be8563028a 0x6a412280190026)) (q (w 0x440018667000e 0x118c011400f801a 0x64002800f01ca 0x6a433386650126) (w 0x341228003000e 0x199433387c50022 0xb2c1d340058006 0x1419580030066))))) (q (q (q (q (w 0x4ec01040038022 0xc06a80d90022 0x1d340e1803e800b 0x6642b186630ed6) (w 0x2c1cb81730c46 0x36406a8071048a 0x1e001801101ba 0xc1198005046d)) (q (w 0x33b4341400d8022 0x116409281ef0432 0x2814002866700a2 0x1c063866501ba) (w 0xc06a822d0022 0x20844dd8b12800b 0x112c009821900ba 0x199c11680050352))) (q (q (w 0x199406e8a0501aa 0x1c00180c7001a 0x36406a80210022 0x2a002c0030022) (w 0x3423d822301b2 0xe0088003000a 0x1650c81511ae1 0xc003c7ad0fb9)) (q (w 0x73452781a4801b 0x8fc15b8298801f 0xaec00783268023 0x3e10a89431682) (w 0x4e331898903ed 0x12f4261812900dd 0x337400580cb0126 0x1f7c28e8a5b01de)))) (q (q (q (w 0x26c1f786eb0fc2 0xc47e869b0e7a 0x2c1c334883c802f 0x323c41d8bc50762) (w 0x5c41b87bd01c6 0xfbc34d873b1656 0x1f54001851d11fa 0x7e1a684ae8033)) (q (w 0x203c0a98011001d 0x642d880171032 0x198c4c483f90dda 0x1f64001807b0d9a) (w 0xe842cb80a0801f 0x239c0a987e91f86 0x16439e83ef0cc6 0x1f9c47e869b020e))) (q (q (w 0x1f643ea8003001e 0x1f542028002801f 0x297406f855a8023 0x660ea8010802f) (w 0x44c00b400f801e 0x1f6400787d4802f 0x1f7a010ccdb001f 0xc0078cdb0ec2)) (q (w 0x22c04240238faa 0xbbc08c81990016 0x33c12380031286 0x1b0437b8b0f0fa6) (w 0x3c01080030d46 0x3e0078023016a 0xc00780530959 0x21a41ba88728043)))))) (q (q (q (q (q (w 0x23c2d6800e8047 0x336c01040258042 0x843328e3e804f 0x26d40074029801e) (w 0x1f8c3b887e8805f 0x79c08c4031895a 0x4c2b1823b0332 0x85421480310826)) (q (w 0x12b43f687e30c2e 0xc01280270052 0x8a013c7df001e 0xa401380630206) (w 0x3c2568003004a 0x6243f140238aea 0x1fb404180a50fce 0x12b447e873b0e5e))) (q (q (w 0x8c0128e3f0cca 0x863ef800f0042 0xba011c7c5001d 0x3b46024025811e) (w 0x1e6c00b87e90ab2 0x1f4c08b83f9111a 0x940108667001e 0x5e0128669011e)) (q (w 0x35c44468a23110d 0x1fa433387d3022e 0x19a403d875b005a 0x5c28e80e3011e) (w 0x840078003004a 0x1cec64d84ee802f 0x2814566402591fa 0x1bea013c4ad158a)))) (q (q (q (w 0x363429c859f0a1a 0x21f44fe88850572 0x106c20e83b116ae 0x2c02c805f1416) (w 0xc06780cb15be 0x23f439789590e76 0x12b401687d9014e 0xb4010801506ca)) (q (w 0x5c0158667004e 0x53a013c023001e 0xa66e884411416 0x115425983650049) (w 0x12b43ec80a70052 0xbc0078021002e 0x6d40174025804e 0xac0108025003a))) (q (q (w 0x19a4013401d801e 0x6f4320401d803a 0x1f8c0b184ad0882 0x5c00780210046) (w 0x21f40d388848047 0x35c41fa402590fe 0x14143868887114e 0x2d5c3658393090a)) (q (w 0x540128a831736 0x23f439d872f0cce 0x29c56f80590056 0x19a4256802d0fb2) (w 0xc00b801d0046 0x1f540108401001e 0x561c38286801f 0x2a9a00bc2b51681))))) (q (q (q (q (w 0x25644a18f6d1bfa 0x31c502824111fa 0x3c00180dd003b 0x8e05987f08043) (w 0x9642e812710b5 0x2b344a183090ff9 0x8c3f08a05004a 0x55406e80c70042)) (q (w 0x8602e8003001e 0x8e3f08e2501f5 0x5200fc36b003d 0x5605980d501ba) (w 0x21aa012c155001d 0x281434180050782 0x1a8c36088fd12b2 0x4b46a1400599da))) (q (q (w 0xc0638004804f 0x9c016801501ba 0x560078021004a 0x54011c6670045) (w 0xb4007800301ba 0x34fc01240158042 0x1d0a00ac00f002a 0x1f84712852903d2)) (q (w 0x31c50287e50cce 0x84007801501ba 0x3740168022802b 0x3c01080150056) (w 0x8633280158006 0x1a009c2150025 0x4bc001802510ee 0x1e010800f002a)))) (q (q (q (w 0x85437b80ed0685 0x12b43e986a3159a 0x21dc1d487dd0fc6 0x4bc010800702aa) (w 0x37406380150006 0x153c3ee4007801e 0x31c00483510fa6 0x19a40078003000e)) (q (w 0x290c49a4007802a 0x80c05c40098882 0x3e361848d0c12 0x5610a8fe70a99) (w 0x7d40018063020d 0x3e0400a4021800e 0x280419d82a8802b 0x1a640cc81cd04e6))) (q (q (w 0x18c4e983350a7e 0xc10a8575000e 0xc3ee80150fbe 0x1c0078f810faa) (w 0x1f72011c6330f8a 0x8c1d487c5002a 0x1c00787d50006 0x8e4d08002802b)) (q (w 0x1f5400187dd0caa 0x1c0368164804b 0x3e0400a8665004a 0xa007c007001e) (w 0x1f14008401587de 0xc00f87e6804b 0xa343ad872b0d9a 0xc4e986970fb2))))))))) (q (q (q (q (q (q (w 0x9400787df1332 0xdac367401f8faa 0x19941d487ed0fce 0x12b43ec87df1f02) (w 0x3c012801f0056 0x6dc0f3400f8006 0x6b404a81a304a2 0x1c099848d119a)) (q (w 0x7ec0cc8046803f 0x50c0a081490642 0x1c0b481a304a2 0x262437680170006) (w 0x18c01086990d26 0x1f5400381f50006 0x5e007801f0fba 0xc0fa80630025))) (q (q (w 0x1f5400380470332 0x3c00b89b50fba 0x3e0401187de801f 0x4c03f80248027) (w 0x1f7c7c081228027 0xc009802b0fb2 0x540fa40138faa 0x12943f14015800e)) (q (w 0x54256806d0fd2 0x4c00381f50006 0x374007c7d5001e 0x4c02e801c8027) (w 0x1fc00ac003001e 0x763328014802f 0x16545a088a31ca1 0xc3ef87ed0fce)))) (q (q (q (w 0x4c0b280170fc2 0xea400a87dd000e 0x87c14e4017803a 0x1f9c35181530da6) (w 0x5c08880dd02ca 0x5400780070006 0x563ec801d0752 0x5e7b6871f13d5)) (q (w 0x5a006c01d0019 0x31c3f187d301da 0x23f4376873b14ea 0x1f74007800d07f2) (w 0xea40098003002a 0xad4591400d803a 0x4cc06c866f055a 0x1f7400780070006))) (q (q (w 0x3c006803b001a 0x38a007c1dd001b 0x3c01a4013891a 0x1c006840103ea) (w 0x5621f806e801f 0x2b2404e82bb1539 0x1b0402f87d904e6 0x1a8c59189430652)) (q (w 0x3420081f50e7a 0x1f540018215000e 0x1f8a007c00f0fba 0x2c8c0014015802a) (w 0x10040fa800f0752 0x3e3ee8007001a 0xf3406f8b3f0015 0xde467440178226))))) (q (q (q (q (w 0x44415f85610832 0x11043ec89b5095a 0x1f1433283a902c6 0x1c006840103ea) (w 0x227458e401d801e 0xc00e87e702a6 0x19941d487d9095a 0x10040fa800f0f8a)) (q (w 0x3e3ea8007001a 0xfe437680c70199 0x763ee800f0006 0x31c00580090d01) (w 0x1743ee80d901aa 0x26006800f003a 0x22fc186400b8cce 0x1e0c07383850ae6))) (q (q (w 0x123400987151092 0x199c016800308de 0x643ea400d800e 0x3e004802d0fb2) (w 0x4600880170029 0x44004802d135d 0x1c03e89ae8023 0x3c00580110ade)) (q (w 0x1f92007c009005a 0x46c75787e3087e 0x2401686a3001e 0x1f54004802d06fa) (w 0x1c38a81d8801f 0x609680008023 0x28140168a1f000a 0x1862002c3f90e86)))) (q (q (q (w 0x37406385510036 0x1f94003800f1a7e 0x3745028011000a 0x3c00480c70006) (w 0x4606e800e800b 0x1f940088a050aa1 0x31c00580051c4a 0x130c0684005801e)) (q (w 0x36400382030aa2 0x1f940638a050ade 0x402b87c88023 0x28143f18a1f10d6) (w 0x1d0c00780c701ba 0x1fa4331871907f2 0x22ca000c0030012 0x130424c848701b2))) (q (q (w 0x10e41c08187091e 0x4e003800f0002 0x42000c0050001 0x4c2b7800100fa) (w 0x3c005802d000e 0x2812000c009000a 0x38943f2855101ba 0x3c063800b0002)) (q (w 0x1633480088003 0x600486690001 0x38943f2808f00d1 0x468f86670056) (w 0x52c0dc400b8012 0x8ec0648147045e 0x22d43f2400f83b6 0x1f64256800d0fce)))))) (q (q (w 0x2433387ed005a 0xb64007800b0002 0x1bc468f81010cce 0x3e043ec80070006) (w 0x2401680010056 0x1aa001c0090cd2 0x37400140078056 0xa2c0e481548017)) (q (w 0x38943f280070a72 0xfe43a18ac10cce 0x31c000802b140a 0x14004800b0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h12 h55 h56 h59 h61 h71 h76 h77 h95 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2546947 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1177 u95 95) u119 119),Z1958,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,(R u82 Z1322 82),(R u34 Z2122 34),Z3335⟩,⟨Z724,Z1512,Z2333,Z3637⟩,⟨Z995,Z1789,Z2624,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1202 56),(R u56 Z2014 56),(R u62 Z2978 62)⟩,⟨Z528,Z1369,Z2174,Z3489⟩,⟨Z792,(R Z1552 u126 126),Z2370,Z3697⟩,⟨Z1037,(R u98 Z1829 98),(R u56 Z2665 56),Z3876⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4045,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1241,Z2046,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z563 u76 76),Z1407,(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨(R u82 Z906 82),Z1623,Z2435,Z3756⟩,⟨(R Z1070 u81 81),(R Z1877 u33 33),Z2736,Z3903⟩⟩,⟨⟨⟨Z318,Z4074,Z318,Z318⟩,Z1280,(R Z2089 u33 33),(R u63 Z3246 63)⟩,⟨(R u77 Z664 77),(R Z1469 u61 61),Z2276,Z3594⟩,⟨Z950,(R u98 Z1739 98),(R Z2483 u111 111),Z3792⟩,⟨(R u82 Z1113 82),(R u34 Z1910 34),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z3929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3963,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z1979 u55 55),Z2958⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),(R u34 Z2132 34),Z3352⟩,⟨Z749,(R u62 Z1516 62),(R u62 Z2341 62),Z3644⟩,⟨(R u82 Z1000 82),(R Z1794 u97 97),(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4023,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1214,Z2020,Z2995⟩,⟨Z532,(R Z1388 u95 95),Z2192,Z3496⟩,⟨Z806,(R u63 Z1563 63),(R Z2380 u126 126),Z3718⟩,⟨(R Z1044 u17 17),(R u98 Z1839 98),(R (R Z2694 u114 114) u120 120),Z3881⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,Z1251,(R Z2063 u120 120),(R u128 Z3114 128)⟩,⟨(R u77 Z648 77),Z1421,Z2228,Z3572⟩,⟨Z917,(R Z1631 u64 64),Z2453,Z3761⟩,⟨Z1076,Z1886,(R Z2749 u119 119),Z3909⟩⟩,⟨⟨⟨Z362,Z4104,Z362,Z362⟩,(R Z1287 u81 81),Z2096,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R u77 Z670 77),(R u77 Z1481 77),(R Z2298 u13 13),Z3602⟩,⟨Z961,Z1754,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3803⟩,⟨(R u82 Z1121 82),(R u34 Z1917 34),(R u56 Z2878 56),(R (R Z3935 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3969,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u56 Z1189 56),Z1985,(R Z2962 u123 123)⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4155,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,Z1342,(R u98 Z2148 98),Z3456⟩,⟨Z777,Z1527,(R u62 Z2345 62),Z3665⟩,⟨(R u82 Z1010 82),(R u34 Z1800 34),(R (R Z2646 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨Z194,Z4032,Z194,Z194⟩,(R Z1230 u120 120),(R u56 Z2028 56),(R (R Z3017 u114 114) u126 126)⟩,⟨Z555,(R (R Z1392 u95 95) u123 123),Z2198,Z3506⟩,⟨Z813,(R u63 Z1571 63),(R u63 Z2390 63),Z3724⟩,⟨Z1052,Z1852,Z2700,Z3885⟩⟩,⟨⟨⟨Z302,Z4060,Z302,Z302⟩,Z1262,Z2070,(R Z3121 u123 123)⟩,⟨(R u77 Z653 77),Z1429,Z2240,Z3578⟩,⟨Z934,Z1649,(R Z2460 u64 64),Z3765⟩,⟨(R u18 Z1087 18),Z1894,(R u62 (R u56 Z2755 56) 62),Z3916⟩⟩,⟨⟨⟨Z396,Z4111,Z396,Z396⟩,(R u18 Z1297 18),Z2106,Z3319⟩,⟨(R Z695 u13 13),Z1501,(R u77 Z2309 77),Z3616⟩,⟨(R Z966 u81 81),Z1766,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3823⟩,⟨Z1135,(R u98 Z1936 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1197 56),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2968⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,(R Z1363 u59 59),(R u98 Z2157 98),Z3464⟩,⟨Z785,Z1534,Z2359,Z3684⟩,⟨Z1023,(R u34 Z1813 34),(R u56 Z2654 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1234 u120 120),Z2039,Z3091⟩,⟨(R Z559 u76 76),Z1398,(R (R Z2217 u111 111) u123 123),Z3524⟩,⟨(R Z826 u76 76),Z1608,(R u63 Z2398 63),Z3738⟩,⟨Z1063,Z1867,(R (R Z2721 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨Z314,Z4068,Z314,Z314⟩,Z1271,Z2080,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u77 Z658 77),(R Z1445 u76 76),Z2254,Z3586⟩,⟨(R Z940 u17 17),(R Z1653 u95 95),(R u128 Z2478 128),Z3786⟩,⟨(R u82 Z1103 82),(R Z1903 u97 97),(R u62 (R u56 Z2767 56) 62),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4119,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1306 18),(R Z2115 u97 97),Z3325⟩,⟨(R u77 Z705 77),Z1506,Z2329,Z3620⟩,⟨(R u18 Z974 18),Z1778,(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨(R Z1154 u55 55),(R u98 Z1948 98),Z2922,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3956,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1178 u71 71) u119 119),Z1962,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,(R u82 Z1323 82),(R u34 Z2125 34),Z3337⟩,⟨Z729,(R u62 Z1513 62),(R u62 Z2335 62),Z3639⟩,⟨(R u82 Z997 82),Z1790,Z2630,Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1210,Z2016,Z2981⟩,⟨Z529,Z1370,Z2179,Z3491⟩,⟨Z793,(R u63 Z1557 63),(R Z2376 u126 126),Z3703⟩,⟨Z1038,(R u98 Z1836 98),(R Z2671 u50 50),Z3877⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4048,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1242,Z2052,(R u128 Z3109 128)⟩,⟨(R u77 Z645 77),Z1412,Z2223,Z3553⟩,⟨(R u82 Z907 82),(R Z1628 u64 64),Z2446,Z3758⟩,⟨(R Z1072 u81 81),Z1880,Z2745,Z3906⟩⟩,⟨⟨⟨Z320,Z4076,Z320,Z320⟩,(R Z1282 u81 81),Z2091,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u77 Z665 77),(R (R Z1470 u13 13) u61 61),Z2277,Z3595⟩,⟨Z951,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3794⟩,⟨(R u82 Z1114 82),(R u34 Z1911 34),(R u56 Z2871 56),(R (R Z3930 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3964,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1182,(R Z1982 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4138,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,(R u82 Z1334 82),(R u34 Z2134 34),Z3385⟩,⟨(R Z750 u13 13),(R u62 Z1519 62),Z2342,Z3651⟩,⟨(R u82 Z1007 82),(R Z1795 u97 97),(R Z2643 u119 119),Z3854⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4024,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1216,(R u56 Z2021 56),(R (R Z3012 u114 114) u126 126)⟩,⟨Z550,(R (R Z1389 u95 95) u123 123),(R Z2193 u59 59),Z3498⟩,⟨Z807,(R u63 Z1566 63),(R Z2381 u126 126),Z3719⟩,⟨(R Z1046 u17 17),(R u98 Z1840 98),(R (R Z2695 u114 114) u120 120),Z3882⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,(R Z1256 u17 17),Z2064,(R u128 Z3115 128)⟩,⟨(R u77 Z650 77),Z1424,Z2229,Z3574⟩,⟨Z922,(R Z1632 u64 64),(R Z2456 u64 64),Z3762⟩,⟨(R u18 Z1077 18),Z1887,(R (R Z2750 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨Z373,Z4105,Z373,Z373⟩,Z1288,Z2100,(R u128 (R (R Z3316 u120 120) u126 126) 128)⟩,⟨Z671,(R u77 Z1490 77),(R (R Z2299 u13 13) u61 61),Z3613⟩,⟨Z962,Z1763,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3806⟩,⟨Z1129,(R u34 Z1918 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z3937 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3970,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1190,(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4156,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,Z1343,(R u98 Z2151 98),Z3460⟩,⟨Z779,Z1528,Z2351,Z3670⟩,⟨(R u82 Z1011 82),(R u34 Z1801 34),Z2647,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4034,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1231 u120 120),(R u56 Z2030 56),Z3071⟩,⟨Z556,(R (R Z1393 u95 95) u123 123),Z2200,Z3510⟩,⟨Z817,(R u63 Z1572 63),(R u63 Z2392 63),Z3726⟩,⟨Z1053,Z1854,Z2706,Z3886⟩⟩,⟨⟨⟨Z308,Z4062,Z308,Z308⟩,Z1264,Z2074,(R u62 Z3194 62)⟩,⟨(R u77 Z654 77),(R Z1441 u76 76),(R Z2247 u12 12),Z3579⟩,⟨Z935,(R u128 Z1650 128),(R u128 Z2473 128),Z3773⟩,⟨(R u18 Z1088 18),Z1898,(R u56 Z2756 56),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z398,Z4112,Z398,Z398⟩,(R u18 Z1299 18),Z2109,Z3321⟩,⟨(R u77 Z700 77),Z1502,(R u77 Z2311 77),Z3617⟩,⟨(R Z967 u81 81),(R Z1768 u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨Z1141,(R u98 Z1937 98),Z2912,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2969⟩,⟨Z512,(R Z1364 u59 59),(R u98 Z2160 98),Z3465⟩,⟨Z786,Z1538,Z2362,Z3686⟩,⟨Z1025,(R u98 Z1826 98),Z2655,Z3873⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4040,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1235,Z2041,(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z560 u76 76),Z1399,(R Z2218 u111 111),Z3525⟩,⟨(R Z829 u76 76),Z1617,(R u63 Z2399 63),Z3739⟩,⟨Z1064,Z1872,(R (R Z2722 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z315,Z4069,Z315,Z315⟩,Z1273,Z2083,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u77 Z659 77),(R Z1446 u76 76),Z2255,Z3587⟩,⟨(R Z941 u17 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2479,Z3787⟩,⟨(R u82 Z1107 82),(R Z1904 u97 97),(R u62 (R u56 Z2768 56) 62),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4122,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1311,(R Z2116 u97 97),Z3327⟩,⟨(R u77 Z706 77),(R u62 Z1507 62),Z2330,Z3632⟩,⟨(R u18 Z981 18),Z1779,(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨(R Z1155 u55 55),(R u98 Z1949 98),Z2932,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z1965,Z2946⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1325 82),(R u34 Z2128 34),Z3339⟩,⟨(R Z747 u13 13),Z1514,(R u62 Z2337 62),Z3641⟩,⟨(R u82 Z998 82),Z1791,Z2636,Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1211,(R u56 Z2017 56),(R Z2989 u50 50)⟩,⟨Z530,Z1375,Z2185,Z3493⟩,⟨Z797,(R u63 Z1560 63),(R Z2378 u126 126),Z3706⟩,⟨Z1039,(R u98 Z1837 98),Z2681,Z3879⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4050,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1247,Z2055,(R u128 Z3110 128)⟩,⟨(R u77 Z646 77),(R Z1415 u12 12),Z2224,Z3559⟩,⟨(R u82 Z910 82),(R Z1629 u64 64),Z2448,Z3759⟩,⟨(R Z1074 u81 81),Z1881,(R (R Z2747 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨Z323,Z4077,Z323,Z323⟩,(R Z1285 u81 81),Z2093,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u77 Z666 77),(R (R Z1471 u13 13) u61 61),Z2281,Z3596⟩,⟨Z952,Z1746,Z2499,Z3800⟩,⟨(R u82 Z1115 82),(R u34 Z1912 34),(R u56 Z2872 56),(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u56 Z1186 56),(R Z1983 u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,(R u34 Z2137 34),Z3397⟩,⟨(R u77 Z751 77),(R u62 Z1520 62),(R u62 Z2343 62),Z3661⟩,⟨(R u82 Z1008 82),(R Z1796 u97 97),(R Z2644 u123 123),Z3858⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4025,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1222,(R u56 Z2025 56),(R (R Z3013 u114 114) u126 126)⟩,⟨Z551,(R (R Z1390 u95 95) u123 123),(R Z2195 u59 59),Z3500⟩,⟨Z811,(R u63 Z1568 63),(R u63 Z2385 63),Z3721⟩,⟨(R Z1048 u17 17),(R u98 Z1841 98),(R (R Z2696 u114 114) u120 120),Z3883⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4056,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1259 u17 17),Z2065,(R u128 Z3116 128)⟩,⟨(R u77 Z651 77),Z1425,Z2231,Z3575⟩,⟨Z924,(R u128 Z1647 128),(R Z2458 u64 64),Z3763⟩,⟨(R u18 Z1081 18),Z1892,(R (R Z2752 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨Z379,Z4108,Z379,Z379⟩,(R u18 Z1290 18),Z2102,Z3317⟩,⟨Z687,(R (R Z1495 u95 95) u125 125),(R (R Z2300 u13 13) u61 61),Z3614⟩,⟨Z963,Z1764,Z2525,Z3808⟩,⟨Z1130,(R u34 Z1922 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3971,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u56 Z1191 56),(R (R Z2006 u71 71) u111 111),Z2965⟩,⟨⟨(R u65 Z452 65),Z4159,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,(R u98 Z2152 98),Z3462⟩,⟨Z780,Z1529,Z2356,Z3680⟩,⟨(R u82 Z1012 82),(R u34 Z1810 34),(R u56 Z2652 56),Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4035,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1232 u120 120),(R u56 Z2031 56),Z3085⟩,⟨Z557,Z1394,Z2205,Z3517⟩,⟨Z818,(R u63 Z1573 63),(R u63 Z2394 63),Z3733⟩,⟨Z1057,Z1860,Z2710,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z309,Z4063,Z309,Z309⟩,Z1265,Z2076,(R u62 Z3195 62)⟩,⟨(R u77 Z656 77),(R Z1443 u76 76),Z2250,Z3582⟩,⟨Z936,(R u128 Z1651 128),(R u128 Z2475 128),Z3774⟩,⟨(R u18 Z1089 18),(R Z1900 u97 97),(R u56 Z2757 56),(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨⟨Z399,Z4114,Z399,Z399⟩,(R u18 Z1302 18),(R Z2112 u97 97),Z3323⟩,⟨(R u77 Z701 77),Z1503,(R u77 Z2320 77),Z3618⟩,⟨Z970,(R Z1769 u33 33),Z2594,Z3827⟩,⟨(R Z1151 u55 55),(R u98 Z1942 98),Z2920,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1200 56),Z2011,(R u62 Z2971 62)⟩,⟨Z524,(R Z1366 u59 59),Z2170,Z3467⟩,⟨Z787,Z1540,Z2364,Z3688⟩,⟨Z1027,(R u98 Z1827 98),Z2656,Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4041,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1236,Z2042,(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z561 u76 76),Z1401,(R (R Z2219 u111 111) u123 123),Z3536⟩,⟨(R u18 Z894 18),Z1618,(R u63 Z2401 63),Z3741⟩,⟨Z1065,(R Z1874 u33 33),(R (R Z2724 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨Z316,Z4070,Z316,Z316⟩,Z1274,(R Z2086 u33 33),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u77 Z660 77),Z1447,Z2257,Z3589⟩,⟨Z948,(R u98 Z1735 98),(R u128 Z2480 128),Z3789⟩,⟨(R u82 Z1108 82),Z1905,Z2789,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4124,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1316 82),Z2117,Z3328⟩,⟨(R u77 Z707 77),(R u62 Z1509 62),Z2331,Z3633⟩,⟨(R u18 Z984 18),Z1780,(R (R Z2620 u55 55) u59 59),Z3831⟩,⟨Z1156,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z1971,Z2947⟩,⟨⟨(R u1 Z420 1),Z4135,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R u34 Z2131 34),Z3341⟩,⟨(R Z748 u13 13),(R u62 Z1515 62),(R u62 Z2339 62),Z3642⟩,⟨(R u82 Z999 82),Z1792,(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R u56 Z2019 56),Z2994⟩,⟨Z531,Z1381,(R Z2191 u59 59),Z3495⟩,⟨Z805,(R u63 Z1562 63),(R Z2379 u126 126),Z3716⟩,⟨Z1043,(R u98 Z1838 98),Z2682,Z3880⟩⟩,⟨⟨⟨Z275,Z4053,Z275,Z275⟩,Z1248,(R Z2058 u120 120),Z3113⟩,⟨(R u77 Z647 77),(R Z1418 u12 12),Z2226,Z3564⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1630 u64 64),Z2450,Z3760⟩,⟨(R Z1075 u81 81),Z1882,(R (R Z2748 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z353,Z4103,Z353,Z353⟩,(R Z1286 u81 81),Z2094,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u77 Z669 77),(R (R Z1473 u13 13) u61 61),(R Z2297 u61 61),Z3601⟩,⟨Z960,Z1751,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3801⟩,⟨(R u82 Z1120 82),(R u34 Z1916 34),(R u56 Z2875 56),(R (R Z3934 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3966,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1187,(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,(R u98 Z2145 98),Z3451⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1521,Z2344,Z3663⟩,⟨(R u82 Z1009 82),Z1799,(R (R Z2645 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4031,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1225,(R u56 Z2027 56),(R (R Z3016 u114 114) u126 126)⟩,⟨Z554,(R Z1391 u123 123),(R Z2196 u59 59),Z3505⟩,⟨Z812,(R u63 Z1569 63),(R u63 Z2388 63),Z3722⟩,⟨Z1051,Z1850,(R (R Z2699 u114 114) u120 120),Z3884⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4059,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1260 u17 17),Z2067,Z3117⟩,⟨(R u77 Z652 77),Z1427,Z2235,Z3577⟩,⟨Z926,(R u128 Z1648 128),(R Z2459 u64 64),Z3764⟩,⟨(R u18 Z1083 18),Z1893,Z2753,Z3915⟩⟩,⟨⟨⟨Z395,Z4109,Z395,Z395⟩,(R u18 Z1293 18),Z2103,Z3318⟩,⟨(R Z694 u13 13),Z1500,(R (R Z2302 u13 13) u61 61),Z3615⟩,⟨(R Z964 u81 81),Z1765,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3809⟩,⟨Z1132,(R u98 Z1932 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1192 56),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u62 Z2966 62)⟩,⟨⟨Z469,Z4160,Z469,Z469⟩,Z1355,(R u98 Z2154 98),Z3463⟩,⟨Z781,Z1532,Z2357,Z3683⟩,⟨Z1021,(R u34 Z1811 34),(R u56 Z2653 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4038,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1233 u120 120),Z2033,Z3086⟩,⟨Z558,Z1395,Z2211,Z3521⟩,⟨(R Z825 u76 76),Z1606,(R u63 Z2396 63),Z3735⟩,⟨Z1058,Z1866,Z2719,Z3896⟩⟩,⟨⟨⟨Z310,Z4067,Z310,Z310⟩,Z1268,Z2077,(R u62 Z3197 62)⟩,⟨(R u77 Z657 77),(R Z1444 u76 76),Z2252,Z3585⟩,⟨(R Z938 u17 17),(R u128 Z1652 128),(R u128 Z2477 128),Z3784⟩,⟨(R u18 Z1094 18),(R Z1901 u97 97),(R u62 Z2762 62),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4115,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1303 18),(R Z2114 u97 97),Z3324⟩,⟨(R u77 Z704 77),(R u62 Z1504 62),(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨(R u18 Z972 18),Z1777,(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨(R Z1153 u55 55),(R u98 Z1943 98),Z2921,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1201 56),Z2013,(R u62 Z2977 62)⟩,⟨Z525,(R Z1367 u59 59),Z2172,Z3488⟩,⟨Z791,(R Z1551 u126 126),Z2368,Z3691⟩,⟨Z1032,(R u98 Z1828 98),(R u56 Z2664 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4044,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1239,Z2044,(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z562 u76 76),Z1403,(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1620,(R u63 Z2402 63),Z3745⟩,⟨Z1069,(R Z1875 u33 33),(R (R Z2726 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨Z317,Z4073,Z317,Z317⟩,Z1277,(R Z2088 u33 33),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u77 Z663 77),Z1452,(R Z2275 u76 76),Z3591⟩,⟨Z949,(R u98 Z1736 98),(R u128 Z2481 128),Z3791⟩,⟨(R u82 Z1109 82),(R u34 Z1906 34),(R (R (R Z2801 u114 114) u120 120) u126 126),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4127,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1319 82),(R u34 Z2119 34),Z3333⟩,⟨Z723,(R u62 Z1510 62),(R u62 Z2332 62),Z3635⟩,⟨(R u18 Z985 18),Z1781,Z2623,Z3832⟩,⟨(R (R Z1176 u71 71) u95 95),Z1955,(R (R Z2934 u59 59) u61 61),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
