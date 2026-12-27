import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2575442 : Store4 := (node (node (node (node (node (lf 155659) (lf 100617059360903) (lf 123709085573265) (lf 3309861)) (node (lf 43433863553039) (lf 62125695688721) (lf 6107521051) (lf 3219847)) (node (lf 10671546515) (lf 35737953542169) (lf 1908841) (lf 131951999451166)) (node (lf 35736342749201) (lf 1630279) (lf 133605831098546) (lf 16107724912))) (node (node (lf 2617434119) (lf 11879653513) (lf 1089987672217763986) (lf 3522871)) (node (lf 7600842271574581174410) (lf 132503030800529) (lf 121510263619740) (lf 126453501706256)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 1071986469458690250) (lf 16241680498)) (node (lf 88521357598865) (lf 14564335817) (lf 136904835801273) (lf 15435874394))) (node (node (lf 110510650499207) (lf 129205167022219) (lf 14967005383) (lf 3490127)) (node (lf 3422740499) (lf 8929061900174174208146) (lf 1013431976714764496) (lf 131951596797976)) (node (lf 102815008776339) (lf 12550774941) (lf 16175194343) (lf 128655075131446)) (node (lf 8265006124671624773784) (lf 13758980237) (lf 1711436585663037532) (lf 1876092))) (node (node (lf 13624254603) (lf 1360113478899417102) (lf 14564368537) (lf 3424615)) (node (lf 1237015) (lf 1396146674501730326) (lf 1908965) (lf 15369207836)) (node (lf 1288047087694594070) (lf 811075) (lf 132507057660081) (lf 123158187999296)) (node (lf 1417385) (lf 8781650092566125265038) (lf 3457297) (lf 1417385)))) (node (node (node (lf 1138823) (lf 6715398561535624495238) (lf 132505178579089) (lf 3309867)) (node (lf 87420906365067) (lf 97318524526737) (lf 53332555816989) (lf 83572547584016)) (node (lf 12282224791) (lf 101717107974297) (lf 132506789404841) (lf 12215148598)) (node (lf 35736342732825) (lf 13490512007) (lf 136905641320661) (lf 13825163342))) (node (node (lf 11208302727) (lf 15637749897) (lf 14295916693) (lf 3473729)) (node (lf 88520417992841) (lf 8855234388183685070992) (lf 1827023) (lf 85772107743256)) (node (lf 17044376608779) (lf 9150449853405433594024) (lf 1071985919098699946) (lf 13087653934)) (node (lf 123705863954577) (lf 14564270217) (lf 136904768684216) (lf 16643981402))) (node (node (lf 92919001391241) (lf 3288703019) (lf 122060287918278) (lf 3375457)) (node (lf 10403111059) (lf 12148170901) (lf 1013430876934635680) (lf 86871887822876)) (node (lf 837756402579759242) (lf 102266662387868) (lf 16040943823) (lf 105565599039546)) (node (lf 319523) (lf 14832738445) (lf 3187075) (lf 131957099724906))) (node (node (lf 11476885643) (lf 131403519221927) (lf 16711885001) (lf 3375473)) (node (lf 30238650327059) (lf 100617327796375) (lf 1612345848116297798) (lf 10469998620)) (node (lf 999887088878043286) (lf 1859779) (lf 1085498367919390896) (lf 128655746220096)) (node (lf 1876141) (lf 53331750412361) (lf 3244315) (lf 1876141)))) (node (node (node (lf 1204363) (lf 8486322024707295297670) (lf 132506252353681) (lf 3457327)) (node (lf 96217938927759) (lf 132503030849705) (lf 68725987057741) (lf 95667175669776)) (node (lf 88520954929289) (lf 136902151184567) (lf 136905372803241) (lf 1597603)) (node (lf 53330676293661) (lf 5973286983) (lf 2039929) (lf 126457662455886))) (node (node (lf 13355835527) (lf 102816082665643) (lf 14832803989) (lf 3178821)) (node (lf 97317584773257) (lf 133602945179827) (lf 1585320401323098192) (lf 102264782405656)) (node (lf 50029859659787) (lf 1531963) (lf 110016382146554406048989228) (lf 131953073193006)) (node (lf 123705863938201) (lf 58829979639883) (lf 1024059) (lf 128657893703776))) (node (node (lf 900812294115631238) (lf 15906218155) (lf 122060287819926) (lf 3490145)) (node (lf 14161240211) (lf 16443187381) (lf 8634112179769926238370) (lf 102265050841116)) (node (lf 10805813403) (lf 175926222979104) (lf 16040714415) (lf 123157785346106)) (node (lf 1368227) (lf 1504246261309063182) (lf 3293443) (lf 16107143280))) (node (node (lf 15944059559947) (lf 1071953480082866318) (lf 123709622493337) (lf 3506545)) (node (lf 100615582834835) (lf 100617260679318) (lf 131407277777063) (lf 105563719991326)) (node (lf 1318945) (lf 1745091) (lf 7852679219) (lf 12885917760)) (node (lf 56628540203047) (lf 53331750395921) (lf 3408159) (lf 56628540203047)))) (node (node (node (lf 1597587) (lf 12416524455) (lf 1728595) (lf 3277107)) (node (lf 96217938911367) (lf 132504104607917) (lf 123709890863261) (lf 13087408144)) (node (lf 119309428072601) (lf 106115288703129) (lf 1925227) (lf 1335386)) (node (lf 53330676293649) (lf 14027399367) (lf 1693419987324829752) (lf 13825441870))) (node (node (lf 7305658333200028598407) (lf 129205167038635) (lf 14564352151) (lf 3211591)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 123710025179297) (lf 10201284632)) (node (lf 87421711769739) (lf 12953542837) (lf 132507057627309) (lf 113261912113206)) (node (lf 106113677861009) (lf 927853687049044106) (lf 876603) (lf 15033401440))) (node (node (lf 2885902347) (lf 1941677) (lf 66526963769417) (lf 3260771)) (node (lf 99516339658901) (lf 31339772698647) (lf 860261) (lf 113260167282716)) (node (lf 10805813397) (lf 12953460897) (lf 1657386792527921200) (lf 12483264570)) (node (lf 10773348927599370633250) (lf 131405666967751) (lf 3514795) (lf 10773348927599370633250))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 9150593986187708924056) (lf 3424633)) (node (lf 10671562903) (lf 35737953558553) (lf 1071984270166999206) (lf 123155906297886)) (node (lf 53328528793629) (lf 1745101) (lf 133605898215603) (lf 1597530)) (node (lf 127005338443943) (lf 114912858316945) (lf 3522847) (lf 127005338443943))))) (node (node (node (node (lf 286731) (lf 127005875364007) (lf 132505178595473) (lf 3309863)) (node (lf 43433863536651) (lf 62126769446929) (lf 12765561280206010400794) (lf 3391869)) (node (lf 12282159251) (lf 35737953443865) (lf 66528037642343) (lf 136350046027806)) (node (lf 53328528793617) (lf 56630151028807) (lf 2007157) (lf 16241942642))) (node (node (lf 4764917767) (lf 15637815465) (lf 14564368595) (lf 3350935)) (node (lf 7600842271574581174406) (lf 132504104607889) (lf 1843423) (lf 131951059927056)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 1071986469458690218) (lf 1015843)) (node (lf 106113677910169) (lf 15638077641) (lf 136905574121688) (lf 15704342618))) (node (node (lf 92919001325703) (lf 6862972516324592599178) (lf 14967005335) (lf 3539279)) (node (lf 3422773267) (lf 7852171315) (lf 1013431976714764448) (lf 133051108442136)) (node (lf 102815008776331) (lf 12953493661) (lf 16175194319) (lf 131953610063926)) (node (lf 8265006124671624773776) (lf 14832771277) (lf 1958111) (lf 131956831289446))) (node (node (lf 10403045515) (lf 1360113478899384334) (lf 15101272265) (lf 3309929)) (node (lf 30238247673875) (lf 1396146124410372118) (lf 1941733) (lf 126454307012636)) (node (lf 1288047087694594062) (lf 1630403) (lf 132506789224625) (lf 12885729344)) (node (lf 1482921) (lf 8781650092016033906830) (lf 3522833) (lf 1482921)))) (node (node (node (lf 1204359) (lf 8486322024707362447522) (lf 132506252353737) (lf 3359023)) (node (lf 96216999387275) (lf 132503030849709) (lf 68725718605853) (lf 85771570872336)) (node (lf 12282159239) (lf 136901614297269) (lf 136904835915977) (lf 12483584058)) (node (lf 53328528777241) (lf 13893165191) (lf 136905641320629) (lf 123159127523406))) (node (node (lf 13355786375) (lf 8560118009301034123400) (lf 14832836821) (lf 3506497)) (node (lf 97316511015049) (lf 1466419) (lf 1826975) (lf 86871619387416)) (node (lf 32437673631771) (lf 9150449853405433594008) (lf 1941613) (lf 11677679662)) (node (lf 123708011454623) (lf 15638012041) (lf 1024115) (lf 1015898))) (node (node (lf 110511187435657) (lf 7315234859) (lf 999917878626533526) (lf 3408225)) (node (lf 12013723795) (lf 16443154611) (lf 1859683) (lf 10469269532)) (node (lf 837755303000948874) (lf 105565197271196) (lf 16040943791) (lf 13087752250)) (node (lf 352291) (lf 15906480269) (lf 3195139) (lf 133056611369066))) (node (node (lf 13624369291) (lf 131403384971431) (lf 14564270233) (lf 3441009)) (node (lf 30238650327047) (lf 101167352135846) (lf 1612345848116297766) (lf 10940039198)) (node (lf 999887088878043278) (lf 11953940565911115726914) (lf 1085498367650955440) (lf 131954281152576)) (node (lf 1876149) (lf 62128917192783) (lf 3326235) (lf 1876149)))) (node (node (node (lf 1335435) (lf 1384489) (lf 8855446076609906966728) (lf 3506479)) (node (lf 113810124972175) (lf 106114751783057) (lf 53332555702301) (lf 100065222246416)) (node (lf 101715631349911) (lf 101717107875993) (lf 132506789159081) (lf 13825064995)) (node (lf 35736342700049) (lf 7047028807) (lf 66527500640313) (lf 128656685744206))) (node (node (lf 11208417415) (lf 96218878664843) (lf 16443416725) (lf 3195205)) (node (lf 114909770817673) (lf 133603213615283) (lf 1585320401323098144) (lf 105563317338136)) (node (lf 50031738740763) (lf 12550824107) (lf 132507057873101) (lf 11677958190)) (node (lf 106113677893777) (lf 129206509478091) (lf 942187) (lf 131956428636256))) (node (node (lf 900812294652502150) (lf 1450157) (lf 122059885166742) (lf 3514795)) (node (lf 14161436819) (lf 1482901) (lf 8929260084949279064226) (lf 105563585773596)) (node (lf 10537361557) (lf 175926222913568) (lf 8855513644349823500462) (lf 15369453626)) (node (lf 1400995) (lf 1504246261309030414) (lf 3326211) (lf 136355683172466))) (node (node (lf 24740957921293) (lf 1071953480082833550) (lf 136903762026649) (lf 3539313)) (node (lf 10268893331) (lf 1515577) (lf 128108608413863) (lf 13087522846)) (node (lf 18144022470681) (lf 1679561) (lf 134706483716307) (lf 13825065027)) (node (lf 88859811120682653817520134) (lf 62128917192721) (lf 3440927) (lf 88859811120682653817520134)))) (node (node (node (lf 873787397950750854) (lf 11342766217) (lf 16309199059) (lf 3359031)) (node (lf 113810124955783) (lf 132503030833297) (lf 123160135106764) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 59930564976683) (lf 15033720928)) (node (lf 88521357631641) (lf 14564270279) (lf 136905641238745) (lf 15033172058))) (node (node (lf 1122313) (lf 102816082649227) (lf 14967054535) (lf 3342663)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 123710025113761) (lf 123155503644696)) (node (lf 102815008792731) (lf 12953542829) (lf 1067481769849749676) (lf 12214550582)) (node (lf 123705863905425) (lf 14027432139) (lf 745531) (lf 16242221170))) (node (node (lf 5033385995) (lf 15906218125) (lf 66526963769369) (lf 3309923)) (node (lf 117108525703317) (lf 11437233557518980268054) (lf 893029) (lf 10469720092)) (node (lf 121506572181645) (lf 106115221553312) (lf 1657386792527724592) (lf 13087801408)) (node (lf 1384611) (lf 8191291231262545068174) (lf 3547567) (lf 1384611))) (node (node (lf 1171471) (lf 35737416622121) (lf 6241869899) (lf 3449251)) (node (lf 10268893319) (lf 66524816023607) (lf 1044962122311188646) (lf 15369224222)) (node (lf 18144022437905) (lf 1876173) (lf 134156727894226) (lf 15033983072)) (node (lf 100616656707719) (lf 123709085573321) (lf 3178789) (lf 100616656707719))))) (node (node (node (node (lf 286739) (lf 127005338427527) (lf 132506252353741) (lf 3162411)) (node (lf 25840603750407) (lf 91882494649641645356941328) (lf 1810525) (lf 3416479)) (node (lf 100615985488007) (lf 66524816023577) (lf 108807751488355205353373736) (lf 10604216350)) (node (lf 53330676293663) (lf 12027736542807803314182) (lf 68727597867093) (lf 1015875))) (node (node (lf 9597689991) (lf 12416524425) (lf 14832804051) (lf 3375425)) (node (lf 1187857) (lf 7084346957107568115856) (lf 15101321423) (lf 136349106503696)) (node (lf 1269787) (lf 136901614182553) (lf 1071986469458493610) (lf 1335420)) (node (lf 123705863954585) (lf 14027399305) (lf 136905574121656) (lf 16107044954))) (node (node (lf 110511187370119) (lf 8633859947400709554314) (lf 14161600663) (lf 3391835)) (node (lf 10403094675) (lf 12416622771) (lf 1013431976714698912) (lf 136349643374616)) (node (lf 711654513434574986) (lf 12953428125) (lf 16175194287) (lf 136351656640566)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 1949918) (lf 136354877866086))) (node (node (lf 11476787339) (lf 1360112928808026126) (lf 16711950553) (lf 3244397)) (node (lf 30238650343447) (lf 101717107957927) (lf 2007269) (lf 131951865233436)) (node (lf 1288047087694561294) (lf 1663171) (lf 1085498367919587536) (lf 15369502784)) (node (lf 1876137) (lf 1712209) (lf 3178773) (lf 1876137)))) (node (node (node (lf 1335431) (lf 8486285992611741450374) (lf 123709085524113) (lf 3408175)) (node (lf 87420906365063) (lf 106114751783081) (lf 68725987057749) (lf 86871082516496)) (node (lf 6715326495144419672198) (lf 106115288719529) (lf 136904835915945) (lf 12885426211)) (node (lf 35736342732817) (lf 15503777927) (lf 1103514964915290292) (lf 13825253454))) (node (node (lf 10134610055) (lf 1400875) (lf 16443449557) (lf 3522881)) (node (lf 114909770817679) (lf 92487031319405306755432466) (lf 14966972575) (lf 10939990040)) (node (lf 50029859676187) (lf 9150449853405433495704) (lf 68727060930667) (lf 123156980039726)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 1024107) (lf 15369764960))) (node (node (lf 110512261177481) (lf 11879686315) (lf 122060287918230) (lf 3440993)) (node (lf 14161207443) (lf 1515701) (lf 106994141370980030466244642) (lf 10940022812)) (node (lf 1286173) (lf 1581121) (lf 16040911055) (lf 113262180548666)) (node (lf 417827) (lf 1695823) (lf 3227907) (lf 15704490090))) (node (node (lf 13624500363) (lf 792729753094504590) (lf 16711884953) (lf 3457393)) (node (lf 10256632912558071889926) (lf 101167352135830) (lf 1612345298024710182) (lf 100066161770526)) (node (lf 999887088878010510) (lf 1646787) (lf 1085497268139327664) (lf 133053792796736)) (node (lf 1026919682631073954) (lf 53331750412305) (lf 3522845) (lf 1026919682631073954)))) (node (node (node (lf 1597579) (lf 2751782921) (lf 8265082710607389065360) (lf 3522863)) (node (lf 96217938911371) (lf 132504104607919) (lf 68725987057693) (lf 102264245534736)) (node (lf 119307817394327) (lf 136901614297257) (lf 8855486620552901755048) (lf 13825761358)) (node (lf 53328528744465) (lf 4899528713) (lf 1693419988130267224) (lf 131955220676686))) (node (node (lf 13355901063) (lf 129204361732267) (lf 14967054547) (lf 3293509)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 1585320401323032608) (lf 13087473688)) (node (lf 85232590957988797898440714) (lf 12550824091) (lf 132507057873069) (lf 105565330604086)) (node (lf 123705863938193) (lf 129206375243915) (lf 942171) (lf 133055940280416))) (node (node (lf 1138699) (lf 15906250925) (lf 1777753) (lf 3539297)) (node (lf 10182981059645284720658) (lf 2007221) (lf 8929278099347788546210) (lf 10469531676)) (node (lf 121506572230805) (lf 1441187618644951072) (lf 1974385) (lf 128655343566906)) (node (lf 1466531) (lf 1504245711217672206) (lf 3449251) (lf 16241361010))) (node (node (lf 95117487743115) (lf 1071952929991475342) (lf 136904298930377) (lf 3252619)) (node (lf 87421443301511) (lf 35737953558581) (lf 131407143526567) (lf 113260301500446)) (node (lf 18144022470673) (lf 1745097) (lf 134706483716275) (lf 13826023502)) (node (lf 100617059377319) (lf 123709085573325) (lf 3473695) (lf 100617059377319)))) (node (node (node (lf 2617319431) (lf 15637749927) (lf 14295916691) (lf 3424567)) (node (lf 7600770206283894702214) (lf 106114751733905) (lf 123160135106716) (lf 9664413712)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 130307900334251) (lf 15436374118)) (node (lf 88521357631633) (lf 15638012103) (lf 136905641238713) (lf 827482))) (node (node (lf 9740205152083657170950) (lf 129205167055019) (lf 14967054487) (lf 3359055)) (node (lf 7674638256168252833928) (lf 6863008549520194945170) (lf 123709890961569) (lf 15369175064)) (node (lf 102814874558611) (lf 12953542813) (lf 1080994217999302828) (lf 123157516910646)) (node (lf 123708011454617) (lf 14832738507) (lf 8389566573) (lf 16644874360))) (node (node (lf 5033517067) (lf 1433647) (lf 15101272277) (lf 3342691)) (node (lf 954862087250813074) (lf 1396146674501828646) (lf 958565) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 581699) (lf 1657386792259289136) (lf 113262583201856)) (node (lf 1417379) (lf 8781587041621250719886) (lf 3383707) (lf 1417379))) (node (node (lf 25840603766799) (lf 35737416622097) (lf 51133398212635) (lf 3539321)) (node (lf 12282175639) (lf 31339772715033) (lf 1071984270166769830) (lf 126454441230366)) (node (lf 35736342749209) (lf 1876181) (lf 134156727894194) (lf 1876163)) (node (lf 127005875314855) (lf 114912858284177) (lf 3227941) (lf 127005875314855))))) (node (node (node (node (lf 9518817198302440800262) (lf 127005875298439) (lf 123709085556881) (lf 3244331)) (node (lf 43433863667727) (lf 106114751783085) (lf 68725987057755) (lf 3383707)) (node (lf 10671546503) (lf 106115288719541) (lf 136905372803303) (lf 11678277678)) (node (lf 18143888220177) (lf 15503794375) (lf 68727597867061) (lf 1597564))) (node (node (lf 10134560903) (lf 15637881001) (lf 16443416787) (lf 3440961)) (node (lf 82209907429036952849072136) (lf 8855301943827497320616) (lf 15101321375) (lf 9664692240)) (node (lf 17044376608787) (lf 7084382990303170461848) (lf 1062978719843958954) (lf 105564793733166)) (node (lf 106113677910161) (lf 15638143177) (lf 136905573990584) (lf 16241279066))) (node (node (lf 110512261111943) (lf 8633913990596238000266) (lf 14966907031) (lf 3318163)) (node (lf 12013707411) (lf 1482931) (lf 1013431976446263456) (lf 10201563160)) (node (lf 837756402579759250) (lf 105565599989932) (lf 16040943847) (lf 12214829110)) (node (lf 8265006124671490523280) (lf 15906611405) (lf 3162371) (lf 15436054630))) (node (node (lf 13624270987) (lf 97318524477583) (lf 15101272217) (lf 3285391)) (node (lf 30238247673863) (lf 101717107859607) (lf 1892455) (lf 136349911810076)) (node (lf 122606352326811) (lf 1728707) (lf 1085498367919587504) (lf 126456722931776)) (node (lf 1482925) (lf 53331750412365) (lf 3211543) (lf 1482925)))) (node (node (node (lf 1597575) (lf 8486322021408760414342) (lf 132505178546321) (lf 3440943)) (node (lf 96216999387271) (lf 97318524493969) (lf 53332555767837) (lf 10939924496)) (node (lf 1253401) (lf 106115288719513) (lf 136905372803273) (lf 12886237248)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 1117027413064843444) (lf 15369617486))) (node (node (lf 11208351879) (lf 90068884532266470469812234) (lf 16443482325) (lf 3547567)) (node (lf 114909770817677) (lf 102816619602099) (lf 1843297) (lf 100065759117336)) (node (lf 50029859659795) (lf 9150449853405299277976) (lf 68727060930605) (lf 15369355310)) (node (lf 106113677893785) (lf 1663051) (lf 1024091) (lf 126458870415456))) (node (node (lf 756688309946753158) (lf 1417387) (lf 118761350283414) (lf 3473761)) (node (lf 12013756563) (lf 12416622741) (lf 133606435250403) (lf 100066027552796)) (node (lf 10478164982626875768844) (lf 175926222979120) (lf 16040911023) (lf 12482986042)) (node (lf 811043) (lf 44535523139655) (lf 3285391) (lf 136355548954736))) (node (node (lf 7453250302387237781643) (lf 1071953480082866342) (lf 136904298930389) (lf 3482023)) (node (lf 87421443301523) (lf 101167352037526) (lf 128108608643271) (lf 102265185058846)) (node (lf 999886538786652302) (lf 1679555) (lf 1990771) (lf 136352327729216)) (node (lf 1368103) (lf 62127843434513) (lf 3359007) (lf 1368103)))) (node (node (node (lf 1335443) (lf 11879653543) (lf 8855378520966094717072) (lf 3178801)) (node (lf 113810124955787) (lf 106114751766673) (lf 123709890928797) (lf 105562780467216)) (node (lf 101715631349897) (lf 136901614297241) (lf 9150634525732254580904) (lf 737315)) (node (lf 53330676293657) (lf 5973286921) (lf 1693419988130267192) (lf 136353267253326))) (node (node (lf 13356032135) (lf 102815948431499) (lf 14564352199) (lf 3342661)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 1585320401054597152) (lf 113259898847256)) (node (lf 87421711769747) (lf 102816283967642) (lf 130307900154029) (lf 13087719478)) (node (lf 123708011454621) (lf 129206509461643) (lf 876635) (lf 136354475212896))) (node (node (lf 2885804043) (lf 1417357) (lf 66526963769429) (lf 3162467)) (node (lf 86321931657363) (lf 1499191) (lf 827491) (lf 13087506460)) (node (lf 14832345243) (lf 12953526449) (lf 1657386792527921232) (lf 131953878499386)) (node (lf 1859747) (lf 114912858300559) (lf 3482023) (lf 16644014200))) (node (node (lf 95118293082253) (lf 1450033) (lf 123709622395033) (lf 3375481)) (node (lf 100615985504407) (lf 31339772813337) (lf 1071984270166999238) (lf 10603937822)) (node (lf 35736342749213) (lf 1876169) (lf 134706483585203) (lf 737347)) (node (lf 96218610196615) (lf 132505178595533) (lf 3490079) (lf 96218610196615)))) (node (node (node (lf 2617368583) (lf 12416589993) (lf 16309182611) (lf 3506487)) (node (lf 7600842263877932630150) (lf 132504104607913) (lf 123160135041180) (lf 123154966773776)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 131407411962027) (lf 16107462768)) (node (lf 123705863954589) (lf 13490512009) (lf 136905641107641) (lf 1876058))) (node (node (lf 84122371432583) (lf 129204361715851) (lf 14564253847) (lf 3457359)) (node (lf 1812127763) (lf 8929043885775664726162) (lf 123709622460577) (lf 128653061865496)) (node (lf 102814874558603) (lf 12550840477) (lf 16175194347) (lf 126456051843126)) (node (lf 123708011454609) (lf 15906480331) (lf 8389501021) (lf 1015909))) (node (node (lf 10403029131) (lf 1360113478899417126) (lf 16711885013) (lf 3359079)) (node (lf 954862087519248530) (lf 1396146674501828630) (lf 1876195) (lf 10469810204)) (node (lf 1302559) (lf 614467) (lf 132507192074449) (lf 12885639232)) (node (lf 1482915) (lf 8781650092566125297806) (lf 3326217) (lf 1482915))) (node (node (lf 43432789811215) (lf 62126769446959) (lf 6241869851) (lf 3187075)) (node (lf 100615985488019) (lf 66524279136281) (lf 1071983720075411622) (lf 128653464518686)) (node (lf 53328528793625) (lf 1026937276964864194) (lf 134156727763122) (lf 15436636262)) (node (lf 127004935774343) (lf 132506252353743) (lf 3260709) (lf 127004935774343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cb634f82810e59 0x1c9e14082830e4d 0x1c9c348827f0d2d 0x1c9e1d0837e8d23) (w 0x17ba32fc6870cbd 0x1f6e31287d98d0e 0x19ec30747dd82c2 0x1eda3f0c6610fbf)) (q (w 0x18923f1c7af0a06 0x116c36047e58d0e 0x18b23f3c7cf0f66 0x1764315462d8bb6) (w 0x19e23f4c5f706aa 0x1fb631387eb8cf6 0xdfa3f7c4cf09ed 0x1a1c30547f188d6))) (q (q (w 0x1fd63ec86768fe7 0x19ec32647f782ca 0x1fe625b86798cf2 0x5943fdc7d90c91) (w 0x1ffe10c82ec8ffb 0x1f94305480185e2 0x1f961dd87268c17 0xff41bf43e187c2)) (q (w 0x33c2c043f987f2 0x200e2ed85f887fb 0xd52402c1f104bd 0x19bc2fa480784fe) (w 0x65425b48098c22 0x3ec228480b87e6 0x16dc2dc874e901b 0xf861f083e28b73)))) (q (q (q (w 0xf8e0c281810d3d 0xd5425b85930ab9 0x164e31286490cd2 0x203e0ea82bb0035) (w 0xb72408c10902dd 0xb442c7481385f6 0xe641d0845085a3 0xe3c1fb837e902b)) (q (w 0x19c29243f78732 0x20240b1481784e2 0x206e31283509033 0x3940b245dd8bba) (w 0xb1415e481d82fe 0x129c0d5816c903f 0x208e23685a89043 0x20961a987db02c9))) (q (q (w 0x209e3b8833d0eb1 0x5b2414c0f902d1 0x12ac414482b81f2 0x20be3298650905b) (w 0x19bc31f48318c56 0x20ce20584c68c7f 0x184c320c6530c81 0x17562ea861c906b)) (q (w 0x1d6241bc7fb0969 0x6a41cc74f0b5e 0x4fc38cc7790e32 0x6a41dc74f027a) (w 0x6a41ec7250f0e 0x6a387c75b0e1e 0x6a38dc71b0ef6 0x1fc2385c74b0e16))))) (q (q (q (q (w 0x175c308474b88c2 0x1dee31482630c23 0x51a3f8c1a31051 0xdfa0a3c1490022) (w 0x1a1c30d414987ea 0x187a30dc2e10c4a 0x17dc17088298bb2 0x21062ea85f2907f)) (q (w 0x210e2ae85db0ce5 0x20a62fb882905c5 0x1c2639b87090035 0x9c22edc5db0c29) (w 0x153c2e247378466 0x1a0e3428682908b 0x7b22ecc5d90bed 0xbec3db45f7843a))) (q (q (w 0x5aa423c73d0ec2 0x1862424c143012e 0x173e2ff82ad0b9e 0x7b22ffc63106d5) (w 0x5a2392c7c10e4a 0x1712077c14101de 0x162c2fb484b8946 0x7442d385a909ca)) (q (w 0x2136272857c8bef 0x5ac427c065066d 0x1fcc32448518286 0x20c41a9485384c6) (w 0x7440ea82f090ab 0x50c0a0871890af 0x216e11e826e90b3 0x21761b1836708a5)))) (q (q (q (w 0x148a42fc23d0a49 0x1dec1a94861899e 0x18f6343863c90c7 0x1a1432246878c92) (w 0x1a1631f85f48c8b 0x1e8a30ec7df0c39 0x16e62dc87550b76 0x37a0a3c14700dd)) (q (w 0xda427f415382a6 0x1fa40b2475586c6 0x1c1c394801a8fbf 0x217442b801a8e0f) (w 0x10c40aa80de8e53 0x1c5400d4155818a 0xb2406f44318eea 0x1b74096879a8e2b))) (q (q (w 0x137c272857a8eeb 0x98c40481648fd3 0xfde1fb856a90af 0x2196230841d0899) (w 0x145a106c1d10419 0x219e2b485670746 0x21a627084e50b49 0x21ae07882b505d9)) (q (w 0x21b61d083a70ad5 0x1e6a437c5d70cd9 0x122e36e87b90916 0x21c612782590a49) (w 0x21ce27183c50a79 0xcae19681e30655 0x5a2196c27d06a9 0xa9243ac0f90336)))))) (q (q (q (q (q (w 0x8641054877843e 0xd8c1b3844a90f3 0x1cec0f887a08897 0x21f611383ac90f7) (w 0x171a29dc4e30a75 0x1c2fd887f8cfe 0x23434e488183b2 0x182c1a9485990b2)) (q (w 0x171c003488384c2 0xbec36245c78b92 0x74410545c985f2 0x7840f183488417) (w 0x221e0f88264910b 0x134e0eb84df09a5 0x14a2444c09b02d9 0x14a2034c06900d6))) (q (q (w 0xd52445c06500ce 0x175c314488d85f6 0x1f434f45d78cda 0x9c2447c6f90cdb) (w 0x9c2448c24f04a6 0x7c416e4893842e 0x225e1ff84c0912b 0x22661cf839d0455)) (q (w 0x1cc6398827d0d45 0x1cc244dc25d04fe 0xbfc3b747318d22 0x198633d8660913b) (w 0xdfa33dc7ff0419 0xdc22847ff8856 0x228622e8450913f 0x15942b482230a2d)))) (q (q (q (w 0x1174231837e8a2f 0x228e1c5845288c7 0xcba23ac47506fd 0x10941bf48a583c2) (w 0x22a6280822a914f 0x168c2d382270a29 0x22b611185a89157 0x18520a4c3fb0291)) (q (w 0x19ec17843fb9086 0x1ad4356801a8c2b 0x131c1ec84488d5b 0x210e166835a87b3) (w 0x2ec14e8053016d 0x21fc31848af8112 0x1342318c36b000e 0x130a43fc54f0a96))) (q (q (w 0x6a458c44d084a 0x102c1bf41db83b6 0x22d6044816a9167 0xbc245bc4cb0af9) (w 0xf0c26148b9856e 0xbcc17548bb898e 0x22fe15b8336917b 0x130a460c25306b5)) (q (w 0x5aa461c4c50742 0x1342462c0890352 0x1341bf44d189be 0x2154259404d83ca) (w 0x12741bc849e90ab 0x127e3298670893b 0x15ea329c74b1019 0x6940774671885e))))) (q (q (q (q (w 0x89c2d3480d894e 0x173c0ec48c78b46 0xb0e16185710b9f 0x12ca2b8c54710c1) (w 0x1602430c1610ff6 0x101c26248c9856e 0x133c2bd48cb837e 0x21064208164919b)) (q (w 0x6d420b42df85be 0xde41ba84c10986 0x11dc238837e882f 0x11d6237847488ef) (w 0x12da459c4051165 0x233e0b187fb8ff6 0x140c22d87f90b31 0x2ec01280528ff3))) (q (q (w 0x224c13a40bb817a 0x23460d0816c9127 0x15f224fc49f0ca1 0xb2c2c74651856e) (w 0x1cca469c57b0b02 0x17ba399c72b0b5e 0x17be0b085dd8bba 0x155a46ac7fb02c1)) (q (w 0x90445f48d787d6 0x7f428484f891b3 0xfa61f484b691b7 0x83246ec29d06b5) (w 0xc4c17748df842e 0x18de31b836a91c3 0x1712471c03f0235 0x90440748e58a92)))) (q (q (q (w 0x1954316835091cf 0x1886317862091d3 0x23ae22480350899 0x23b62ab849f0961) (w 0x23be475838f0891 0x156a478c3150b51 0x119445548f387d6 0x23de23284c091eb)) (q (w 0xbb447cc0330419 0x78c47c48fb85d6 0x13a247cc2eb05da 0x87c17744e98a06) (w 0x23fe18682ea91fb 0x16a2480c0cd05d9 0x240e28684f90432 0xbb2482c5470b89))) (q (q (w 0xc5c17749078b3e 0x242e21e85f69213 0x1452486c03f016d 0x3f423c490f843a) (w 0xdaa488c44908a6 0x6ac45d46358c6a 0x3f418782ec9227 0x14fc2e24915856e)) (q (w 0x246623288ee922f 0x18bc07085f902c9 0xf4434384b48bf3 0x246e1f6818300fe) (w 0x169a48ec47b07a1 0x14fc28b447388e6 0x117622e88ee8a2f 0xee248fc8e90965))))))) (q (q (q (q (q (q (w 0x2486291852100da 0x248e199824f0485 0x23da44bc4a5112d 0x18c0b648f78946) (w 0x58a492c5c302d2 0xbe41aa492780fe 0x24ae18885a69253 0x1c52269c36909a5)) (q (w 0x75c2684715818e 0xb060ea82c089a3 0x842104c1d10411 0x13942c6421183a2) (w 0x13560eb84d48b1b 0x108215fc1d5057d 0x74c121442186ce 0x91e0e982468487))) (q (q (w 0xee2122c1d30489 0x74410743b986ca 0xe3e1b1838e841f 0xb4215ec1d50579) (w 0x13942c742d189ca 0x1f961b287e48b1f 0x14f228ac4e10a29 0x75440f453d89c6)) (q (w 0x1cc61a68730903f 0x21fa43cc1d110f1 0x129c489487f83ae 0x248e0ea89229227) (w 0x8ba1c2c35d0709 0x1364282422f8396 0xab60e682ac8a0b 0x7ca298c4db0a61)))) (q (q (q (w 0x73c26641f38392 0x21960798864899b 0x2312451c4a91145 0x12ac0b748c5894e) (w 0x105e24b8416925b 0xfda161c4dd0585 0x174400343f786c6 0x174e2e980068ba3)) (q (w 0x1a2e5c5cb000d 0x17ec0ec40078b9a 0x17ee2fe81d88b9b 0xdaa0ecc60103b1) (w 0x19bc2f0436b8c66 0x178e31785e28bc3 0x195a2f6c62f0bd9 0x19fc30245fd8cfe))) (q (q (w 0x172e34085ca8c03 0x1a1b5c68106d5 0x19d42fd40078cea 0x181633386588bf7) (w 0x18d22e8c6470ba1 0x188c2ef462f8c8e 0x17ae31185ea8bbf 0x6a2e9c6230ba5)) (q (w 0x77c00d41d183a2 0x75e0eb801a83bf 0x6a0e9c1d30035 0x77400d41d583aa) (w 0x188e375801a83bb 0x6a319c71d0035 0x1c7c00d46358e42 0x195e366801a8c8f))))) (q (q (q (q (w 0x7b200dc68f0035 0x4c0f6400d801a 0x5e00b81ec8027 0x13320f6c71103d9) (w 0x13421b0c4d706c2 0x137c26a44cd86d2 0x135626f887e89a3 0x7b20ebc36903ad)) (q (w 0x1bcc31141ed8efa 0x188e3bf863289af 0x191a319c7830c69 0x1b5c32b46358f02) (w 0x6e34c801a8c8f 0x1132161c1cd0585 0xa410646578196 0x4c00681d48cb3))) (q (q (w 0x19be1e385688ccf 0x19d600580cd0c29 0x19fe19b824f0489 0x156a340c62d06a5) (w 0x1094338468f8bae 0x15f421385808ce3 0x1b5e34281628d9b 0x15042e246eb87aa)) (q (w 0x41407f81d68e23 0x1c7e2c7857e8e3b 0x126420381b50989 0x1a3e34783528e43) (w 0x16623bec54d0b89 0x1c1a3bfc3550fda 0x1c1e0098017001a 0x22da36bc6d707a1)))) (q (q (q (w 0x3fc17647838556 0x85c17547ed8572 0x22de29a856890ff 0x14f2497c52b0a41) (w 0x24ce294893184a2 0x74249ac4a30985 0x2340b64937805e 0x24ee0d2882a9273)) (q (w 0xaa61ad82530551 0x58249ec4a511c9 0x175c2ae493f824a 0xc442d445d786aa) (w 0x19d606986749283 0x13124a1c4a30981 0x1cbc38349458946 0x1cbe25585c48e0f))) (q (q (w 0x251e25580f90899 0x1082470c1fd11c1 0x25262288449019a 0x13da298c6650a61) (w 0xe8c2b34665870e 0x151c3f7494b8ad2 0x253626785208fdf 0x253e216841b0af5)) (q (w 0x11224a8c0fd08a1 0x1c540904953870e 0x13fc1ce84f892ab 0x163c16888f892af) (w 0x25341de892091f3 0xb1c15f4921899e 0xe242284959866e 0x257641b816092b7)))))) (q (q (q (q (q (w 0x14f24afc8b30989 0x258629485210472 0x24c24b1c2b705d5 0x24c62908529078e) (w 0x13e427b80370411 0xbbc16282c092cb 0x143c1bf496785e2 0x11a422f837e92d3)) (q (w 0x1996285866492d7 0x1c9a4b6c32306b5 0x23ba393c42b0786 0x14cc2b2496f914e) (w 0x25ce2c685a692e3 0xcc10c82e70411 0x24ba173c45109f6 0xad417844fb875e))) (q (q (w 0x10ec27b492f8206 0x25c6459897092eb 0x2592483c9070af9 0x3940b049779206) (w 0x25ee21a891692f3 0x25f62c582b30afd 0x5aa4bfc2b711f5 0xdfa4c0c093033a)) (q (w 0x109c1bf49838a66 0x16a418b8976884f 0x26161d185a292ef 0x1ffa33cc6790965) (w 0xedc1ef47ff877a 0x107c081844c87bf 0x106c2c4857a930f 0xadc33d88b89313)))) (q (q (q (w 0x262e20f844c8cf7 0x229a4c6c2bb066d 0x141c4bb48a7877a 0x12da4bbc5c3099e) (w 0x1422abc557093e 0x12a42e2498f8156 0x264e24f855c9323 0x5a24cac0f30239)) (q (w 0x118c263499781fe 0x266e07282de9333 0x26762d2842d0b19 0x26424cfc0f702d9) (w 0x3340e849a18a92 0x41c0b749a38066 0x1d062db8740934b 0x247a4d3c5af0e75))) (q (q (w 0xc143a2491f892a 0x26ae11e83369353 0xf824d6c4cf0a51 0x228c1c584510846) (w 0x228e120833687c3 0x17324d7c60b04c1 0x17424d8c27904f6 0xdfa2e8c12f0262)) (q (w 0x9ca4d9c499092e 0xa2c13849b5811e 0x11bc4b88474936f 0x25c60fc84f888df) (w 0x129c09d819f02d5 0x148c1df83b89373 0x1a1c1e849bb8a52 0x26f620084c48d0f))))) (q (q (q (q (w 0xa744dfc31f06b5 0x9fc281877e9383 0x270e10e820e8eff 0x24ce4a684cf1265) (w 0x9ba4a6c1a706b5 0x4b40b149c583f2 0x1d4415b87b4938f 0x1b223dac5b10b56)) (q (w 0x198427549c9831e 0x11244d184509397 0x7841458866939b 0xfee1fd82628517) (w 0xd2a4e7c3bb0829 0xd524e8c253058e 0x32c0ea43558c36 0x15ec16582bc8c37))) (q (q (w 0xc5c17649d38b02 0xff620f83fc93ab 0x11344ebc39b071d 0x1fac2cb49d988a6) (w 0x27762a2827093b7 0x9d24efc20305dd 0xd524f0c1d303a2 0x40438c435585f2)) (q (w 0x87410449e3820e 0x1ae24f2c4f709fe 0x140c3d449e7832e 0x27ae0f8826293d3) (w 0x1ab24f6c10102d1 0xb0417649ef8202 0x259c10681e30432 0x1ef643487bc92cf)))) (q (q (q (w 0x24a22e6c6010b99 0x182c12f492984fe 0xe9c1ce84508c17 0x113401889d693e3) (w 0x96429e49d788a6 0x27d60f887ae93e7 0x27de26384970291 0x260a4fcc5250f45)) (q (w 0x1cc440486d90da 0x143c2b2407180e2 0x220619982bc80e7 0xefe29183bf0a51) (w 0x260e04080870d19 0x260c37a807d0d35 0x27ee2d787709307 0x16bc3cd49fd8ebe))) (q (q (w 0x1e22500c7b913ff 0x1a6a501c7990b5e 0x28162ae83f307d6 0x1e92503c3ef0ab9) (w 0x282e3e88a098b5e 0xe9c28a81e31101 0x22062be857b01a6 0x282c50083eb0aad)) (q (w 0xd6c1a545579406 0x5c42ab4a0d82ba 0x14ac1e383cb141a 0x283e2d7875e8aaf) (w 0x12da4fac9f50e79 0x282c50083eb0d0e 0xe403d84551406 0xed450681d502e2)))))))) (q (q (q (q (q (q (q (w 0x149c1d783bd0782 0x10e421b80dd0aae 0x140422a846508da 0x8a40f0890f0b42) (w 0x34c28a81e30446 0xdfc1df85490afa 0x15ec1b3894f074e 0x16bc3e343b589c2)) (q (w 0x269c3a344378f42 0x1bc40c186968aaf 0xcd41da45a18ec2 0x15f406981e3057a) (w 0x15ec1d388810a2a 0xed644a8732866b 0x1bdc0b4885902d9 0x5c435c880b02fe))) (q (q (w 0x202e09d81688d0f 0x1b1c374817f0e0a 0x5c434384870912 0x282c1f584b1096e) (w 0x1a1e2d787988963 0x20bc50084b11405 0x12c622a83b50c3e 0x10da440c5af0e8d)) (q (w 0x23942a585570962 0x11b421c84350b8a 0x1694179881f08ca 0x15ec06982ab066a) (w 0x4ac37243358afa 0x2412258c7570e02 0x1f7a3abc57b086a 0x1d5c19a489581ca)))) (q (q (q (w 0x148a19ac57b12f6 0x16823abc53f0a6a 0x25ee0b880bd07c6 0x1dac3b086911409) (w 0x281439887de940b 0x25ec0b285f510de 0x1c142d786f68e63 0x1cc64c1873112f7)) (q (w 0x8e4502c2590a45 0x169c1628667103e 0xcd42d184e1118e 0x15f42bd836701a6) (w 0x3e43988732941b 0x128419380b911ee 0xee41a0833b00ce 0x140417982590a4e))) (q (q (w 0xdd41b985490a96 0x27c407083a30756 0x8e43ab85471156 0x169c1628667103e) (w 0x15ec1b380d3118e 0xcd42d184e10afa 0xee2398ca0d0b86 0x1cc412d852700c2)) (q (w 0x22ac1b9854904a6 0x8e43ab8a0d0a8e 0x169c1628667103e 0x15ec1b380d3118e) (w 0xcd42d184e10afa 0x1cc61f583d0866b 0x207e03d80b91305 0x27c61df89f30a45))))) (q (q (q (q (w 0x27ce3ae80870de1 0x1eec009800d0c65 0xa34143800c8c67 0x91e1278246941b) (w 0x1d4c009800d0e15 0x9b42a7820e9423 0x7441374a1384e2 0x7b4009800d03a6)) (q (w 0x285e25580ee942b 0x9c41378063126d 0x284600b8a10926f 0x2852444c4ad1111) (w 0x4c26b4a15802e 0x1bec00b86fb001a 0xa2e2a2828a9433 0xb462be86cd05a1))) (q (q (w 0x9ba50dc0990e1d 0xf1429d4a1d8a8a 0x286a1e2c5670ad6 0x50c387453b812a) (w 0x93c19b4a1b8282 0xb141728328943f 0x12ac4cb42c58432 0x2886255845085cb)) (q (w 0x9ba27cc4cf09f1 0x24e2511c21f0432 0x11408e4a258342 0x289e2a585c4808b) (w 0x28a61f683f30f29 0x28ae24384890dd1 0x1d440a181410e35 0x129c0d2816c945b)))) (q (q (q (w 0x28c626a857c945f 0x28ce3d4845b0d71 0x27b251ac8b30ad5 0x107c4ec4a37826e) (w 0x12ac0a089ec9473 0x24404a801a93db 0x80417840918132 0xc6c190800c812b)) (q (w 0x28ee2a589ba8133 0x12ac044808d0e51 0x12543d54a3d8212 0x133224aca2b0db6) (w 0x128251fc53f0a82 0x46a520c4c31176 0x8f451d4a438442 0xdcc1ba84a09477))) (q (q (w 0x122e24a848a948b 0xd6a461ca451185 0x23ac0864a478642 0x7dc4da48eb889a) (w 0x101c206837e936b 0xb401982729493 0xbac30d85c31497 0x8d43ab4a4d85de)) (q (w 0x169c1d3890e949f 0x243c2d44a518b4a 0x29442c6842d06ea 0x5c41f284c68b1b) (w 0x7401e4a538aba 0xde420a401d872e 0xe5e1f584b4807b 0x134a52ac5030ab1)))))) (q (q (q (q (q (w 0x15042b34a578aea 0x16ec37b4a598a0e 0x22cc2604a5b8dde 0x10f621e82ee94bb) (w 0x246252fc40f06fd 0x2c1c749198946 0x1bda4a4c4211292 0x107c2c04a61890e)) (q (w 0x2996285837e94c7 0xf6e1ed85c307b9 0xbaa1eec5430ad5 0xc341ad4a678622) (w 0x15dc06982c094d3 0x158c4ee4a6b8596 0x11322b1c3a30a2a 0xc4449582ed14d6))) (q (q (w 0x277616582ea9257 0x9ba536c3ab0171 0x32c1604a6f80ca 0x142538c2ef05d6) (w 0x3f41774051874a 0x205a53ac21714e7 0x29bc1394817847e 0x1694216886c94df)) (q (w 0x1ca2436c5a9078a 0x42440881430282 0x25e60b9897894ef 0x137c26681f91429) (w 0x1a340cc86f894f3 0xcf415e43e387c6 0x1342063c0c70e2a 0xda426a44d186d2)))) (q (q (q (w 0x268e1b389a289ab 0x217a487c4e1121d 0x12ac408485f8a96 0xf8e1f185a09023) (w 0x722d0c3650ffd 0xd9c453401d842a 0x1ffe255893a842b 0x199a453c4ad1301)) (q (w 0x153c4e24667802e 0x260607a8a249277 0x31a04ac10b0129 0x12a41ec40c78592) (w 0xf662a588168593 0x234a329c00f0ca5 0x14fc23748178fd2 0x234e4bb890488df))) (q (q (w 0x22ba4bbc86914a1 0x3c1f048af8012 0x28400480a287c3 0x148c03683b88143) (w 0x7b433340a38a42 0x24ce2a389328ccf 0x29da145c1e90515 0x69c45749c58956)) (q (w 0x24862a38920915f 0x163a1f0c4a907c1 0x5e43744a258672 0x1d4c5084a518f72) (w 0x1b342c7857c8ea7 0x91e123826c9423 0x29de3cc83ed0d4d 0x28a53dc3bb0771))))) (q (q (q (q (w 0x29fe1bd8a7d89c6 0xc1c3834a8189be 0x2c1064707861a 0x138c2b342c18582) (w 0xb417744e389c2 0x2a160c586d29507 0x1312543c10303a5 0x140c3eb4a898b42)) (q (w 0x134427b4a8b8f8e 0x2a3e27a857c951b 0x53a548c5070b49 0xfbc3c5407180e2) (w 0xb2c176414f8d3e 0x11944a04a938b4a 0x148c1df853c952b 0x4c00b89e0952f))) (q (q (w 0xa1c14681ed141a 0x19e633c8598850f 0x17124f0c0c90289 0xeac0294a998a8a) (w 0xcec19c8a149537 0x2a7621c88c8942b 0x3f41764a9f947e 0x2a8e15b82d09543)) (q (w 0x2a9650881fd0999 0x118a553c2b712c6 0x85c4b14aa98932 0x5c0eb4aab92fe) (w 0x2ab626f800d0026 0x742557c2af0ccd 0x7b40098ab1802e 0xd941b789609567)))) (q (q (q (w 0x152c425496186d2 0x4a409385d2956b 0x2ae608182ec956f 0xadc4b1803305d9) (w 0x7ec55782ec9577 0x3442274abd8066 0x5426b4abf871e 0xbc5414ac1801e)) (q (w 0xe8c1d085a89507 0x2b0e1298a6e8747 0x148a562c2b51571 0x1a32563ca9704aa) (w 0x80c1754ac98502 0xbbc0fe8aae9597 0x140c2754acd85da 0x26764ce8940959f))) (q (q (w 0x152437f4ad18a22 0xb345118aac8dff 0xc2c18a8aac9447 0x2b5616a865095a7) (w 0x27ba56bc3270b4d 0x4143564ad9820e 0x1dec1a74adb81fe 0x4c00b86ac95bb)) (q (w 0x1af635e800d0d7a 0x2b7e00b800d03a5 0xbb4166821903da 0x2ab45084ae185e2) (w 0x1e22571c311061a 0x342184ae58952 0x1e3e3c780170026 0xa7c2a281f704dd))))))) (q (q (q (q (q (q (w 0x1e440f8873895cf 0x4cc09586da95d3 0xd9c1b184488267 0x5c006871a95d7) (w 0x5fc34f4aed8026 0x4240b64aef82f6 0x1eb63d68aec95e3 0x215a319c0170c65)) (q (w 0x20d41e84aed83e2 0x7c43e2483584c2 0x100c1ee47458e8a 0xe5c04387fc87bb) (w 0x9d610b82748807 0x204c27585830f05 0x1fac2ea86610b2e 0x1f16116825e8f07))) (q (q (w 0xd42579c27f06a5 0x14f257ac2f902fa 0x3ec0e94af78796 0x21c42b4af981e6) (w 0x2bf62d887b895f7 0x2bfe13e807d0fbd 0x2c0627284e10b45 0x1a4644d86910ed5)) (q (w 0x205a44dc0110579 0x2c0e1b4836706e2 0x912582c2b70afd 0x2292122c4d50a3e) (w 0x123431748a583ce 0x98c02b822e8c5f 0x11641f44b0784be 0x18be248862e87d3)))) (q (q (q (w 0x97c130801f03e5 0x7ce09d88a6803f 0x1602453c23f04e1 0x1cc2584c2b91202) (w 0x22d227dc8d709f6 0x17ec29841398272 0x14cc1d985248a63 0x129420084c68767)) (q (w 0x130c24b8a489617 0x1c8423b8b0d898e 0x2c461418a06961f 0x2c4e3ec8649072d) (w 0x169a58ac1ef04dd 0x171a58bc58b0636 0xfd423b45c781d6 0x11de22b863687eb))) (q (q (w 0x58a58cc02f1385 0x143c51a4b1b8fb2 0x13142388a48946b 0x68c4df44718986) (w 0x1fe61f587f8937f 0x13ac27683930a09 0xb6616c81648727 0x13aa276c0e90b8d)) (q (w 0x126423a450586c2 0xaf22e3c4c5098e 0x14fc2b44b1d81a6 0x6a420884c4963f) (w 0x26f60df89bc9643 0x1492591c80904c1 0x25a2592c24d04aa 0x14e62b4856b0a72))))) (q (q (q (q (w 0x14e44b4c40914bd 0x297e15888fa8a73 0xbac5378a4b0c35 0x163230dc20313be) (w 0x29324efc9770596 0x3840904a4b94de 0xb1c16682ea949b 0x2ca61138566964f)) (q (w 0x130a595c1f514e1 0x6ec238447588ea 0x21b6436856688e3 0xc44283829511f5) (w 0x1d1c17d8350965b 0x16bc3d14b2f8ee2 0x16ac3d34b318b5a 0x1f5c24387a89667))) (q (q (w 0x223613e888c966b 0xbc23fec7fd096d 0x5c006801303a2 0xd2a59bcaaf03da) (w 0x4d259cc337049e 0x992003c0070bd2 0x8b42f4c1651012 0xbb419b81ef01c2)) (q (w 0x1f6c0b1480985d6 0xc00281349677 0x18bc31b81d90bd6 0xe243848d0922) (w 0x1492002c07d1049 0x16bc59941358a6e 0x1236288886c83b3 0x12462bb85790669)))) (q (q (q (w 0x14de12c825314b1 0x4d229cc29b0a71 0x9f400241358472 0x123614f848c800b) (w 0x28a434d83eb0d45 0x18be16a80128bd7 0x7643d585b50fa9 0x218609688609453)) (q (w 0x18c2599c50d09f9 0xfb43c443f187e2 0x2cf625984b7090e 0x8c6118828904e1) (w 0x1aba144c3a314d9 0x1aca357c5c91352 0x1a2e4c5c9113a 0x21c0b2489d8e2e))) (q (q (w 0x7b40098ade9353 0x5c009814494db 0x16d42db87ca95bf 0x2cfe06f81208f97) (w 0x2cda5a0c4ed0bfd 0x2cde17683130612 0x1ec2430c48910c1 0x11641f847b18b6e)) (q (w 0x12cc25a813108ae 0x3a43ec882f02c6 0x2bfc312862b01d6 0x159a1f8c07d111a) (w 0x2d0e2e185110542 0x1e4a319c7bb0c65 0x220a3c9c7890b6e 0x23ca5a2c27d0102)))))) (q (q (q (q (q (w 0x74417548f384fe 0x2d260068013168f 0x2b92404c0871011 0xd040e146878d0e) (w 0x127c1cb4b4b82ce 0xec4375449f91e6 0x1e9438087c9010e 0x157413f89f28763)) (q (w 0x193c31e886f07a6 0xec41f583970c92 0x48406280de8763 0x37a025c3750096) (w 0x1342375c0c50866 0xe0422784ff0ae6 0x15a428a87930762 0x48401f80b30412))) (q (q (w 0x170c12982590096 0x4940f0873302e2 0x1bac411850102ce 0x79c0d6846d0b4e) (w 0xfac4c983968413 0x21c412876a8763 0xa2413b83b10e02 0x14e428085150f26)) (q (w 0xafc2ba858913ca 0x7840f387330b86 0x25ea144c5a703d2 0x94c05c83e512ba) (w 0x4440a2807500c6 0x5c410480e101e6 0x4460d68167024a 0x15a428a84ef089d)))) (q (q (q (w 0x12c09080b30162 0x6b40f081e70b86 0x148c0a280d101e6 0x8e4438825900d6) (w 0x6b437581670b86 0x1ec43cd404b83ce 0x208c2d3804b0222 0x2d2c0d6848b08da)) (q (w 0x121c3d2404b8952 0x19a425a855d0fa2 0x98430987f3105e 0x34639985eb0d22) (w 0x44635384870d39 0xd040b3c4ab0385 0xafe13f83b08413 0x10cc38a44d19416))) (q (q (w 0x4842fc865489df 0x5c41f280b3096a 0x1dac58989c68a73 0x1bc43af89f30da6) (w 0x21c29c44d189a2 0x3cc22382891582 0x48405180e101f6 0x2cc05780ad0812)) (q (w 0xa6c283856914ae 0x5c42e1868709a2 0x208c28081a10e66 0x6b423685a709de) (w 0x9640d6848b1402 0x12c10481ad1672 0x1c12025c1e70952 0x21c4bd40b394c2))))) (q (q (q (q (w 0x1f640b1897a8513 0x27f4092881b0813 0x4b43d244478512 0x20c440344ef8dca) (w 0x8dc0374539872e 0xe41b380d303aa 0xf4c1d78381089e 0xf9405780ad07a2)) (q (w 0xa6c52c85690416 0x1be12c81e10b86 0x1bc38084ef02c5 0x206c3ec863d0a72) (w 0x1a1c2238b390512 0x2b60f381710e66 0x192403783970ed5 0x271c2fa87d90c7e))) (q (q (w 0x1bc43af89f30da6 0x1a1c2238b39015a 0x79c39981710916 0x21c59d835080df) (w 0x1be43b0878b0eea 0x8240d681a100de 0xbcc08c8113022e 0x1ccc25481710096)) (q (w 0x1be2d7869c8097 0x2be53b80ad87da 0x44e3ec8649096a 0x45e32480ad0969) (w 0x16c01185af1139 0x2b41e883d306be 0x1c9405f81170c7a 0x140415f8a0b0a22)))) (q (q (q (w 0x1ccc089816502c6 0x25ec0a68331067e 0x44e39986871306 0x5641148a4d0009) (w 0xb540a883370cce 0xcfc536411782e2 0x45c11680d10a22 0x260c08981110166)) (q (w 0x140423685a71602 0x1ccc0b8819b1046 0x54419b40d193fa 0xc74192866714da) (w 0x12a42368b0101a2 0xb6413140d18096 0x18b42ed8803065a 0x344500411384fa))) (q (q (w 0xe3c22740d182ce 0x2c0798abe822f 0x199c59c4151828a 0x18bc0a882d502b3) (w 0x1344288850f0a0e 0x2c0441185a70a02 0x2b7c0ac415188da 0x1a1c0a8831d064a)) (q (w 0x546245846d1602 0x3440d681a11402 0x1ccc25481710096 0x34617d83f08097) (w 0x1c4c3c6869b090e 0x1ce43ae87970ee6 0x12ac57287990dea 0x1954089806e82b3))))))))) (q (q (q (q (q (q (q (q (w 0x1be4d380ad096a 0x1eac3a380d10d4d 0x1e143df87230fae 0x1be4c1897b00de) (w 0x2d140b1805d1139 0x3a407587d907a2 0x44c57f86250c86 0x1cec3bb82fb111a)) (q (w 0x1761f684870f52 0x44c056c6431239 0xfb402e87ab0e8e 0x27f403781110166) (w 0x2804255898302b2 0x5c425581c3029a 0x3ac1f3863080bb 0x59425a81270252))) (q (q (w 0x11643ec882f02c6 0xd44312862b08ae 0x1ddc36d82fb123e 0x16bc3d4879d0e2e) (w 0x2cba037c9a7010e 0x1ba44e387d90c4a 0x21c03787d70f56 0x122c34389fd12f6)) (q (w 0x1740d681a11402 0x12a419881710096 0x2b7c19b404b8e66 0xf9c23b405d94da) (w 0xfa425a84b3156e 0x18ac3ec882f02c6 0x123c31b406f8c4a 0x1fd44e340d18926)))) (q (q (q (w 0x137426c879d0b2e 0x99430e88128227 0x27e2093c1cb0392 0xebc23e852b0a36) (w 0x58c39888f3072e 0x1f6431e886f105e 0x1894314862b045a 0x170c13f83531106)) (q (w 0x115c2ff4159810e 0x13b425a84b307ce 0x1b2c36d813108fe 0x59e1f486d50dbe) (w 0x1ddc2e980d100dd 0x44c4e381290e2e 0xfa405f80eb02ce 0x1f64417816302ca))) (q (q (w 0xbec1a886250c56 0x13cc210844e80df 0x4a615b8a288227 0x28a20b3c2f31542) (w 0x2b740f7819b9172 0x12ac4c180fd02ce 0x7260f7826482cf 0x82634e85af0d4d)) (q (w 0x59e399816704fa 0x2b632a80ad0969 0x59e25481670095 0x70c0b38a0f104d) (w 0x1ea20b3c4ab0662 0x2c6a105c7d70b5e 0xd4459c8625024a 0xadc55082f30612))))) (q (q (q (q (w 0x1a1c4bd80871452 0x12a40b882378956 0x59c0d6804b0e66 0x1dac13b88b68513) (w 0xe5c131876907ca 0x2cdc0f785b7096a 0xadc45c86110c92 0x12243b685f50fb2)) (q (w 0x27cc3af85b5138e 0x1d843ae86d30de2 0x59c0d682890eca 0x12c39984ab01fa) (w 0x12e0b885c30952 0x1eaa0b3c2230549 0x1a72144c5bb0b62 0x3f448442a58b76))) (q (q (w 0xb6657e8750857f 0x12c1f8c2891071 0x1d242dd875e8097 0xda41b184f68843) (w 0x1e8c2d987a6888f 0x2abc47d44598f96 0x24005814488ef 0x176333805c891f)) (q (w 0x8ac28685110f85 0x15a2249c1ef03e2 0x1592268c94b139e 0x59e2e1856902ce) (w 0x2d2226ec0d90235 0x7545a3451b8cce 0x17e625486868b67 0x234c3f989eb0f41)))) (q (q (q (w 0x5641a987a50c4a 0x16b40ec873b0f46 0x1ccc04381850b5e 0xc94288882282b3) (w 0xe140f880ec864b 0x174c2e5863b0bce 0x21541ea839106ba 0x4bc23f84810042)) (q (w 0x18f40b182630262 0x18940e587d90fe6 0x1eac1a98883104a 0x11b40c2810f02b2) (w 0x1412010c733010e 0x208c4d885010bfa 0x18941a882f305ea 0x7c42f987d90cc2))) (q (q (w 0x113c004838e81db 0x2ce41dd85790772 0x21c43ab894b0ad2 0x170c12c8341049e) (w 0x160c2e041598952 0xbd429885a70006 0xd441c183e705e6 0x190431283d507a2)) (q (w 0x183430987f30d06 0x1c02c805b04ca 0x7c413d827904fe 0x5440f381588007) (w 0x3ac0928003029a 0x5940b180e101d2 0x1e8c46987a101da 0x57c2d585ad03b2)))))) (q (q (q (q (q (w 0x11b419884a9030a 0x1c5c3ce8277010e 0x9fc3d2873b0eee 0x1eac39985f90042) (w 0xe4c3f082648007 0x18243318361045e 0x3ac09885d10cb6 0x7c4076816502c6)) (q (w 0x28a43e688d30f8e 0x1d1c39187bf0f0a 0x9ec13c827f08da 0x16d42db85af0e66) (w 0x9fc00185af0fa2 0x21c19881850042 0x832001c7330bf2 0xa415b84330226))) (q (q (w 0x169c091811f043a 0xbbc176886b1046 0x11b400180fd062e 0x1662001c20b0096) (w 0x18e4280836b08ae 0xe141f387a109fa 0xf440f781f10702 0x16402d826507aa)) (q (w 0xfa405f80eb000e 0x1fac417816302ca 0x18ac3ec87f30c7a 0xd440a686250c4e) (w 0x1ddc39d82fb00de 0x6142e1879d0e2e 0xc2fc80870662 0x73409340078e66)))) (q (q (q (w 0x72c3df8b408043 0x18943ec81651106 0xe12014c18506a2 0x182431d822f110e) (w 0x4bc09885d10ba6 0xa413c802106ba 0x12cc1ea845706ba 0x4c423f848101d6)) (q (w 0x58c0b283e907ce 0x1fcc31e882f015a 0x1894315862d0fb2 0xbec1a885af0b6e) (w 0x22040438331030a 0x1ccc00185f9000e 0xd0415b8b368007 0x12a411b8a29000f))) (q (q (w 0x1ccc001879f01fa 0x1c3ea4021830a 0x3f425482370f82 0xc01085af0b6a) (w 0x2a82001c1850e66 0xfc2003c3090562 0x26ea001ca010006 0x66434540218b86)) (q (w 0x81c0eb40298322 0x12ac4bd404b899a 0xc742c585a680b3 0x1eac2db87cc80df) (w 0x2ab401040e99662 0x2b631680ac81d7 0x12b4536801301d5 0x3400b864681d7))))) (q (q (q (q (w 0xc02c40ed8026 0x44e10d86588007 0x49e1a3825702b9 0x4be2bd8b1d0af9) (w 0x27f2098c58b1521 0xaac17140038006 0x5462c585a4829b 0x1b4a0acc8e7077d)) (q (w 0x1224369415d82f2 0x76609f870e8397 0x88c11bc24d14d9 0x9ee2808822849b) (w 0xbd62448837138d 0xc760bc81830d15 0x58c1aecac90e01 0xdae2ed880304c6))) (q (q (w 0x47a1c1c2d50af9 0x1c921c2c443086a 0x1c121c8c7530b62 0x5c28d439394a2) (w 0x255455043d583da 0x272434643e781fa 0x21c377431d863a 0x29d415443e98e9a)) (q (w 0xa0434d443386b6 0x16c43cc44578f2a 0xbd2282c74d09fb 0x134443842f587d6) (w 0x138c07585c30a6a 0x3ac02e44d18b86 0xce419d84e3067a 0x170c0dc82a31382)))) (q (q (q (w 0x26fc19c84d08547 0x107c59f44d18546 0x289457c857f086a 0x14941bc83330482) (w 0x252c11489cf082a 0xa8c2e185690ace 0x146e5818339067a 0x16142c380d500e1)) (q (w 0x1ea427685c10bca 0x1e7438b873b0d3a 0x16c01186db0f56 0xf441e9835f0902) (w 0x1a0c0b18165017e 0x192c40185ed0c7a 0x2bc25a86550c92 0x28a428d852b0d0e))) (q (q (w 0x5c4151810f0916 0x174192821312f6 0xd6c268833d0672 0x260c2e184e30676) (w 0x8e50084d10546 0x170c271833b00b9 0xcf4011831f0632 0x2ab453f402389a2)) (q (w 0x16e2e1833901d6 0x2ab42e18a7f00b9 0x16c19e833900e3 0xfc4011829f0532) (w 0x8e001873301d2 0x170c0108a7f14d9 0xcec02d40af955a 0xce419d807080b7))))))) (q (q (q (q (q (q (w 0xc074833d00b6 0x6e44e0405b87e2 0x1184063833680e3 0x98408d8123045a) (w 0xc7c1ad82770442 0xec0f788a8817f 0xa0405382630aba 0x38405f83590412)) (q (w 0x58c0b2812509de 0x176c40185e310de 0xc7425a86550c9e 0x260c18f833d0bd6) (w 0x8c2458a0100e2 0x25ec399805b067a 0x8e1f880030956 0x1a2a01dc1750db9))) (q (q (w 0x12c414086950256 0xd6c0d78348817f 0xc3c07e82ef042e 0x8c02d81e103c6) (w 0xdd41f340c78006 0x15ac1b2874b139e 0xccc54b8529077e 0x85c10e821b09a6)) (q (w 0x2a8417788e1056e 0x7940f085c301fa 0x31c187833d00e2 0xc074802300b6) (w 0x5fc35940038952 0x65c3554023830a 0x16ec358405b830a 0x25d448140c78d72)))) (q (q (q (w 0x3438c40d58b86 0x1aa2075c0170026 0x1b22095c17f02f2 0xa8e09586ab0316) (w 0xd7e35b845b0f2d 0x3aa17ac08705e9 0x116c34440eb8f3e 0x12d41af83ed0d4a)) (q (w 0x116c3eb43658966 0x121c53b44b18d8e 0x12c2268c4b70966 0x13462688365090e) (w 0x134e0b1808715c9 0x139432885ab0f75 0xcec1ea8725155a 0x18ca276c3f10672))) (q (q (w 0x2ab455184ef8b56 0xc441f8833b0e4a 0x291a276c4ed060e 0xfc228dc29d0366) (w 0x6cc1ad4531867a 0x258c4ce4583853a 0xc340f182170446 0x2b3415b89de8b0b)) (q (w 0x100c07082ef05da 0x122c3bc848d0f4a 0xc340f285c30f12 0x78c298834912f6) (w 0x16d625784ed03c2 0x8742e0c9631451 0xc3425984551282 0x28ac0f081e30692))))) (q (q (q (q (w 0x172e27685b50a62 0x1ba43cc8087138d 0x200c2f2c5af0bc7 0x25ec2da85cb0caa) (w 0x12c22dac4a90a62 0x179e51985cb8b5e 0x17b63ec86490966 0x4943d382b71011)) (q (w 0x1e243d584d30b56 0xd244bd830d0bca 0x13b42f681e103c6 0xc2da85310916) (w 0x1f9a269c4af04ba 0x12cc25a835f07d6 0x12a426945b5895e 0x60c0ca86aa89a7))) (q (q (w 0x1a340bf86888bcb 0xa8c2c185e58bca 0xc276830d09a6 0x1a72269c4af04ba) (w 0x98a276c7890102 0x1e9434e84ed0502 0x134e25584d28b07 0x27f22f6cb2714e1)) (q (w 0x1ef433344d389a6 0x260c2f587fc8bfb 0x182601688b88bff 0x299c306c4f50b01) (w 0x183630682ea8c3b 0x18be2d284690a29 0x299c21c84f11281 0x2cf2278c31105da)))) (q (q (q (w 0x134408887ab1466 0xf0c24d436586ca 0x78c55288fe8c63 0x18de1838ae28c67) (w 0x147c401893f117d 0x10e425988c90caa 0x18e62e280e108aa 0x195446c8803127d)) (q (w 0x250458185b503a2 0x40c19e848b0c72 0x2394482897f043a 0x2aec4b18917095e) (w 0xcec31b82ed01c2 0x13c430e4639856e 0x171415b831111f6 0x187608581d689e3))) (q (q (w 0x18ee508833b1559 0x13c615b833909e2 0x250230ec1030c39 0x2a9c17684cd153a) (w 0xc3447f81fd043a 0xadc31c833909e2 0xd34269825d07e2 0x20f2278c17f021e)) (q (w 0x1c922d8c70b0b62 0x2a4c4ce463f89de 0x134c48b464b8622 0x13f41f44659869a) (w 0x11da1f4c263010e 0x11de18888690676 0x13f63eb85ab0fa5 0x25ca32dc91708b1)))))) (q (q (q (q (q (w 0x267428a8375074e 0xabe18888fb055e 0x198e18681e315a1 0x28a2341c90508b1) (w 0x3455844f189e2 0x1b9a343c01303da 0x1e5c3e787a905ea 0x114c1cd847885eb)) (q (w 0x239422c439b889a 0xf1628483c48d37 0x11da278c4f112f5 0x13c406344778cc6) (w 0x5c0e88a668d63 0x134c48285b88d97 0x141c4a046d5869a 0x47c21487148dbf))) (q (q (w 0x1bae07e8aa1089a 0x58c0f780bf07d1 0x3842ed880305de 0x2fe25b85ff0caa) (w 0xfa6434858d14e1 0xbbc01b80d312cd 0x3f45508451089a 0x97421945ff88aa)) (q (w 0x1ac40d786590d62 0x260c2f580be8867 0xd3426988e5063a 0x83205fc4330cb2) (w 0x11441778659806e 0xf9a377c45501fa 0x1134177841b0436 0x2fc22a86ef01fa)))) (q (q (q (w 0xd34269825d0866 0x2fa1f3c6d50d62 0x134c12e83e70bfe 0x2fe36a86b1069a) (w 0xe421f3c6690ab9 0xd141a1835b053a 0x297c1a443918372 0xe441ad88c1053a)) (q (w 0x1ac40dc86d504ba 0xb045384391817e 0xd0c46e82c191f6 0xb1c16044338372) (w 0xe44219888511f6 0x2fc36a825d0d62 0x31a05fca5b0b72 0x2fe27880bf061e))) (q (q (w 0x134c48285ad0d7d 0x31e27886c7069a 0xbb42668a9d0bed 0xadc4b186390676) (w 0x16ac36142c18622 0x1b1406382c10723 0xd34269825d0d8e 0x268a063c0bf09e2)) (q (w 0xcec19c860d0026 0xadc17687bd0b8a 0xc3c341896303fa 0xd3426980bf018e) (w 0x239429f82f48583 0xd6c08a89410c66 0x2aac2e282ed043a 0x97415b896312fe))))) (q (q (q (q (w 0xcf4160834d09a6 0x45605f80c7061e 0xabc0f1858d14e5 0xc3c12e886908ee) (w 0x31c08a84fd017e 0xcf409540c78582 0xcec2c280ec822b 0xcf4434896d0672)) (q (w 0xcf437342af861e 0x5c40bc8115055e 0x1af2063c0bf018e 0xadc19c833b0c66) (w 0x134c12e83910c72 0x1b1c2c880bf069a 0x2fa063c0c709e2 0x31e063812b067a))) (q (q (w 0x171419c84f51421 0x18ea08ac2b712c6 0xadc48286330672 0x2fc48a80c68257) (w 0x206413040bf9452 0x3b637080ec818f 0x31a157c2410b65 0x2fc4bd42c18502)) (q (w 0xbd6004814a817f 0x2bc2187c1051271 0x16ec36d4391947a 0x11de1148a9a8867) (w 0x1a42278c25b15ed 0x3e456c44fd84ba 0x16b607b8ada8b57 0x26b22ffc54111b5)))) (q (q (q (w 0x129c590460d8a8e 0x18ee25289bc8c73 0x3521d9c5490765 0x67409c40d58a1a) (w 0x19a626a8a228273 0x2cb230dc54f0c35 0x170c52546918a22 0xe4625583908d63)) (q (w 0x29e2361c4e310cd 0x93c57046c589aa 0x1bbe1ba8a348dab 0x120d6c1ad161d) (w 0x60457f40058302 0xfde27183f68e17 0x2a9a2c6c8690b19 0x21a44ef472383c6))) (q (q (w 0x138e271886c8e93 0x68c3a6c4ab1055 0x1bbe1b686ee8ea7 0x12323abc17910c1) (w 0xdd401e448d83ca 0xabe4b082ae807b 0x1da608280ff03a5 0x25fc0a188d90c65)) (q (w 0xadc581812b0b66 0x18da3b6c7ed1576 0x28a415b82ed0676 0x1e3605f83f10212) (w 0x1a523d1c29d14d1 0x14b437f42a5854a 0xd7450385590dea 0x1b7a1aec7050d1a)))))))) (q (q (q (q (q (q (q (w 0xd9c2bd446f88de 0x156609c871a8a5b 0x1bdc34e817b0d71 0x1c140b986e88af7) (w 0x3400986ca8d2b 0xce42c281ed0bfa 0x94c18888690b22 0xb5434885a483db)) (q (w 0x2aaa2c2c311058e 0x1d5430d4115822a 0x1be230dc2030a9e 0xee18e869f0076) (w 0x23ea18ec54b0a45 0xadc55185450c66 0x148e48b84cd0b8a 0xd72319c1730db9))) (q (q (w 0x1c0438186fd0a06 0x1b2e19c8a1086bb 0x82237fc2b7099a 0x1a823d3ca0b0502) (w 0x215a3d8c7c30502 0xdac339835d0f4e 0x1e3450081bf1306 0x2364092873302e2)) (q (w 0x7440f7835b01c2 0x4543b68ab905da 0xcec31b8abb12c6 0xadc58186ff11ca) (w 0x244208aca290b8a 0x1b2a1aec36306e2 0x289c2668459056e 0x2caa08ac3f1022a)))) (q (q (q (w 0x1a0c08a445983c6 0x241409585b88c6f 0x22c208ac1150c6e 0x101c42e8a4908c6) (w 0x101e4a9837e8257 0x16e231bc65b0229 0x45431b89170a46 0x116208ac1150e22)) (q (w 0x21fc47d4459861a 0x18de146835a8a47 0xd761b6836706b9 0x2a5a1b6c08b114d) (w 0x10b41cd465b83a6 0x261c15c81030afe 0xc143bf439b883e 0x1c3c31a86ad0d07))) (q (q (w 0x16c37846cb8c46 0x65434b46ff8046 0x1c460a08996832b 0x24629d81990121) (w 0x50c50d81970d59 0x1bfc0b8809102d6 0x2460b886ff0e22 0x135451882d51421)) (q (w 0x284229dcb03056e 0xadc46c84cd15aa 0x265a3b6c1430e23 0x65c387477f833a) (w 0x19ec07f876d0b5a 0x1852048c6ff0122 0x25ea2d6c2b50206 0x12cc32a880302c2))))) (q (q (q (q (w 0x1c44092813f092a 0x42439985e70d96 0x14ec1cd861501c2 0x28a42e282b70122) (w 0x2461f88115095e 0x1ca2077c1a101dd 0x2a8c2d9439b81fa 0x19ea24acb0303ae)) (q (w 0x28a42e2853b01fa 0x762048c3f10122 0x1bc40bc86d3027a 0x16dc35f41d99436) (w 0x16de11688828a77 0x4fc3644615866e 0x4ec32346bf8286 0x182c1a946cb8282))) (q (q (w 0x6560ca86b28c17 0xd420aec15d0de1 0xe6c356476d85e6 0x77c087832e8737) (w 0xd741cd85b303b6 0x72e0e5875e86bb 0x5740c881850d91 0x1d9c0c286fc82bb)) (q (w 0x4f40c284d68737 0xe3a3ddc15d03b2 0x152c1b647c38732 0x246048820a86db) (w 0x20f21aec5ad06b9 0x7d413745ad8b5e 0xa2a3e4c5450522 0x245c074428b8a6a)))) (q (q (q (w 0xe7e1cf838e8f97 0x12523e6c0d31201 0x1341d647118e22 0xf5c1dc404d8a26) (w 0x6640cb868887af 0x50c0c886ca8f9f 0x4fc3dd41d983b2 0x19c424d46cb82ba)) (q (w 0x1b4c0c786968f77 0x2a8c55d40298052 0x299c522890e8fa7 0x4a3eac1b71282) (w 0x23d2143c2870e6e 0xae453147378b12 0x1f9e214811c8fc3 0x16cc17880f7065d))) (q (q (w 0x77c0ed81d103aa 0x201c13f877a8b67 0x25e04b83de8feb 0x271415b8143109d) (w 0x1ff614185d687bf 0x24c2404c46515d5 0x204e3388817042a 0x24e240cc18d0d11)) (q (w 0x64c345481b820e 0x4044c5482b8312 0x206640c86a89063 0x222232dc1dd0cb5) (w 0x75c32d484f81ea 0xeb4110804e8cb7 0x64c00d404f8ad6 0xeb60d584c28443)))))) (q (q (q (q (q (w 0x231242ac3990891 0x9040e948618286 0x48c16780de90cf 0x20ac40c486d823a) (w 0x17262e487349033 0x1cd243fc0870f31 0x1bc44f9876715da 0xc40168450910f)) (q (w 0x6040bb868a8063 0x1144018838e9113 0x18c2408c1091022 0x2bbc37c4631807a) (w 0x1d7a2f2c5e50d76 0x1bc2446c6f7030a 0x227636986b302e6 0x1d7a453c17d0d51))) (q (q (w 0x5f43ad48a993ce 0x26cc0cf88329163 0xf1c33884a0916f 0x1f72460c921099e) (w 0x29f23eecaf501ca 0xdd424d48d389be 0x64c34f48db86e6 0x1c6a3e7c7cf0d76)) (q (w 0xa7c52348e1832e 0x23fe446879a91e7 0x248426783c70f75 0xfb441b89268f77) (w 0x19be1e1866e906f 0x145e1e183c70a2d 0x24061de8b250cdd 0x45e00580cb022d)))) (q (q (q (w 0xe3a203c7e9080d 0x1144522881105ea 0x132c27442f58212 0x204620684c689d3) (w 0x2842481c19f0946 0x1cca484c1eb09be 0x29942d14911944e 0x168e24b84991602)) (q (w 0x23d40cf89850b8d 0xc5c55048f58956 0x22ae58088aa922b 0x24760bf80e50805) (w 0x22b619088ad148d 0x1992486c0311219 0xb9e2d482e70a9e 0x229a408c1b51021))) (q (q (w 0xfac3d248a782ee 0x2fc488491f8f12 0x2ab418f8636817f 0x6be0d78343068a) (w 0x259231bc3890ca5 0x244626f81e509c2 0x1d8436e81770df1 0x20fc0b0415d82ba)) (q (w 0x1fa422084f69243 0x13862e184df09c2 0x256a3f4c0d71329 0xf3c27449318216) (w 0x1f3c0ca8760879f 0x13a64748396832b 0x279249cc0e50bd1 0xe1c4ab84510066))))) (q (q (q (q (w 0x2482019c547099e 0xa74523492181ca 0x126c2518808927f 0xdc61b783711606) (w 0x202632882b711f1 0x63435688610d11 0x231441548618312 0x218435486470d7e)) (q (w 0x62436446bf82be 0x23440c482b8d56 0x128c35f810702da 0x229c41546bf93da) (w 0x118c4b7482b913a 0x14fc54084a30a2e 0x128c212845c90c3 0x22e444f867a88bb))) (q (q (w 0xd4244fc109113b 0xfbc2eb48a78d5e 0x6a43638209060a 0x15724a5c171034a) (w 0x21bc2938483079e 0x17d411686450cc2 0x178c06385f10be6 0x252c4bd812d010e)) (q (w 0x1dc43e38a8b04fe 0x282c3cc86e90fae 0x12f447784190b5e 0x2184251848502e2) (w 0xef41f8885f0e66 0x230422e84a1078e 0xf3e522849d01d2 0xf3c20cc4a31481)))) (q (q (q (w 0x291424e88c108ba 0x1a0c363448381d2 0x1f1c520845508ce 0x16bc50587d70ee2) (w 0x217c39988610946 0x12841e383bd07e2 0x127407488c108ba 0x27ea25ec3cf148a)) (q (w 0x178e20c84670d7e 0x178c41584670905 0x11741f883cf097a 0x127452280e91182) (w 0x3e442c8168879f 0x63437b86b90ffe 0x120e25181770312 0x165c0dd83050d71))) (q (q (w 0x295458885bd0d3a 0x189c31487eb10de 0x9fc281817115e6 0x1cec37586b88377) (w 0x115417982fb060a 0x29542de85950b2e 0x189c31487eb10de 0x9fc0dd848315e6)) (q (w 0xf1c1de885f0e66 0x1e843d284a10a06 0x3a4460886108ba 0x1d3c3d486db0ebe) (w 0xa241e787890f56 0x6ee24e84a3148a 0xaac2658a250af9 0x188432f83b509d6))))))) (q (q (q (q (q (q (w 0xbfc2cc867d0cee 0x2a2c363874703e2 0x16bc50587d70f8e 0x6ac20c845508ce) (w 0x217c39984a3022a 0xf1c0dd886107e2 0x230422e84a1077a 0xc16522849d01d2)) (q (w 0x281a1dac12d12f1 0x8243d3836b0ce6 0xdae5058171037e 0x1b1c0b982ff1241) (w 0x7c41b58a4108ce 0x2a2c3a38087025a 0x1e6437487d70f8e 0xc142d78a0b12f6))) (q (q (w 0xf1c1f8885f0e66 0x45422e84a1077a 0x12742518a4510c2 0xc1607488c10376) (w 0x38438c808d1041 0x18842c182e1115e 0xbfc2cc867d0bb6 0x106422a84670d72)) (q (w 0x1e9428181ab13da 0xf9a1b5c7a103e2 0x1a743f983ef0502 0xf3e3d287890b06) (w 0xbfc07287f70b31 0x115423386b902e6 0x21c1e781bf1482 0x1ccc0f8836b0dee)))) (q (q (q (w 0x1e9439d885f0a06 0x1d3c3d486db0f42 0xf241de83050f12 0x128408a83c3078e) (w 0x3a4460886108ba 0x128c52282890376 0xf7c39441bb893a 0x128c3e543058212)) (q (w 0x1a4a1e4c49d06d7 0x182c1f3c6a103e2 0x227c17a4419968a 0x1d7a17ac49d0946) (w 0x13f42d787890832 0x24a4040877a8833 0x1d1c36386a703e2 0x1e643b887c70fa2))) (q (q (w 0x6a427e82f50832 0x12743998171034a 0x9040a28b3885eb 0x8b414482f51072) (w 0x1d0c249893885eb 0xf3a20cc6c10e02 0x16bc3d0873b03e2 0x1a9c09682c08907)) (q (w 0x120c3d586e90e0a 0x16a428082290832 0x74c536809906b2 0x260c41c82410472) (w 0x244c0df81bd0faa 0x152c116873305ea 0x15dc2b985210a4e 0x5c41e488ab0b16))))) (q (q (q (q (w 0x8542508a41078e 0x230448c845d083e 0x6ec2328b0101d2 0xa24522849d0946) (w 0x6ee32b88ea8133 0x8562a081e10789 0x81c160c10b1171 0xd66255887485eb)) (q (w 0xf1617980e10e15 0xd621e4c439120d 0x4f40eb43598276 0x142c1c382e68873) (w 0x101c58085731366 0x125c24c84650b46 0x7e459942e78946 0x81427f43878a9e))) (q (q (w 0x10e2102c54f071a 0xd040094407827e 0x117607289a88873 0xf2615b83c91191) (w 0x3a2241c13b1349 0xef442f4493956a 0x18c42b54499878e 0x7dc0e889c30116)) (q (w 0x199c1488a1d04e2 0xe5a145c54b0516 0x61427444bd830a 0x1d1c3eb870505f6) (w 0x16bc50587710f72 0xa2c19e84ab0bf2 0x15fc47782b30576 0x1094217842b160a)))) (q (q (q (w 0x1eec24c849b11a6 0x8f42a5849311b6 0xfc40748099090a 0x204c554803289d3) (w 0x128c2a384cf1222 0x165617d87828a17 0x189c3358a53100d 0x9fc0f882fb0b2a)) (q (w 0x1f1c3a387d71516 0x1ccc2d78a0b0ee2 0x13a41b5850b0946 0xcf404c8aa901d2) (w 0x1f021b5c09907e2 0xdae1b5850b8b5e 0x261c49884070e21 0x24244048aa91366))) (q (q (w 0x125c1b582b7120a 0xfc407480990946 0x10ac477436b89d2 0x145c24d442b884a) (w 0xdac3dd88db0856 0x21c4cd459981d2 0x1c1436386af00b6 0x16bc3b887b90e8e)) (q (w 0x10bc2bf82ab0bf2 0xc28b849b084a 0x13a439985990956 0x3a41b587bb11b6) (w 0x16661f88099067a 0xcdc19f851f1421 0x239c01884828b47 0x23bc2d185790a4e)))))) (q (q (q (q (q (w 0x4ec1ac85c508f2 0x1cf425e86ec8b7b 0xec225ec7390e86 0x1c1413f8a8b030a) (w 0x282c3cc87710f72 0xf1c1de85bd0b5e 0x264242842b0936 0x3a43dd88db07e2)) (q (w 0x13a4399836b0b32 0x1c1448e86c68bc7 0x16bc50587b90e8e 0x12ac00185f18bf2) (w 0x13a424287330bc6 0xfc419e859906d6 0xdf424d45998132 0x1c55645e386f6))) (q (q (w 0x227445c847903f6 0x1494120835d0c3a 0x55c2d14007826a 0x20241e383bd000e) (w 0x236c04c842b0936 0x1e15b80e90f76 0xd76212842f1609 0x149422182410da9)) (q (w 0xf1c2f180070b86 0x23e4582849b077a 0xadc07487bb06ba 0x178c2cc833d000f) (w 0x2641f884e906d6 0x6d429a887686d7 0x20cc03986ef0b52 0x2c0429f88b30a1e)))) (q (q (q (w 0x9042bb833680e7 0xb41cc809f0892 0x23d42e3890302d2 0x128c0cf813b1372) (w 0x119458089b305ce 0x12040c08926805b 0xf9452483d10412 0x6c449486c688f3)) (q (w 0x189423c85c702e2 0x184c3f985d90c82 0x9fc0f8808704c6 0x1dc43e387470e0a) (w 0xb42d78a0b0f32 0x128c074873300e6 0x2c044d982e7092e 0xfc4249809908ca))) (q (q (w 0x2641f8833d06d6 0x22fc46c81d288f3 0x261c49883f102ae 0x119458089b308f2) (w 0xdac07480990946 0x149413b87c488f3 0xef41e3853f0cde 0x23bc2b988aa89d3)) (q (w 0xe5c0c287048b33 0x184c018882f0906 0x8b4120825f107a 0x23bc2cc841f0a4e) (w 0x14e2241c27f0f32 0x120a2d1c19705f2 0x7c42d186c708da 0x1dc43e387b90e8e))))) (q (q (q (q (w 0x245c2d78a0b0f32 0xf1c1b58099090a 0xfc424c8733077a 0x236c3dd842b0936) (w 0x26429880e908f2 0x231c1a08aac8907 0x1094217867112fa 0x178c24c849b12d6)) (q (w 0x25f44638ad68c27 0x29b2318c425085e 0x25f40b385251686 0x1c9c21a8135078e) (w 0x59e2e185a112d6 0x16c0f880e506a9 0x1d1c38286c704ee 0x19bc3b887c70f72))) (q (q (w 0x59c318849b0b5e 0x26430980030e66 0x12ac1f885e311b6 0x11e43dd84830b86) (w 0x22aa0b3c0e906d6 0x236c24d896b085e 0x12ac2f845a18bc6 0x168424c80030e66)) (q (w 0xdac24283f102ce 0x120c23c80e90f76 0x24020b3c0990a62 0x2b4c55544838a7e) (w 0x14fc33784830a42 0x120e24c83bd078e 0x261c08588670a4d 0x22fa2ccc89d0b32)))) (q (q (q (w 0x16641e4851f02ae 0xf1c46d80990b8a 0x126c2418499077a 0x11e43dd816706ba) (w 0xaba0abc0e906d6 0x4d45698abb158a 0x55c2e185210a4a 0x126c1e383bd0906)) (q (w 0x1eec1b583f106ba 0x4d60b380e908f2 0x1ae434e80e50e15 0x22dc0d881b50dee) (w 0x55e3cf89b31066 0x1e942818811079d 0x1cac3d081f102ae 0x2aa44d984930066))) (q (q (w 0x1e7c07480990946 0x4d439d875f05f6 0x1e9444685388067 0x126428b85bd0e56) (w 0x10ac24d83c7077a 0x1e243cf8099090a 0x236c3af82890e9e 0x4d43cd80e90f76)) (q (w 0x59e11e828a82af 0xc043899b0d71 0xacc15d81670e56 0x1094217857f0556) (w 0x1e243cf85170936 0x59e3dd88db0e76 0x9dc2ca823d1629 0x14e42eb864d0e56)))))))))) (q (q (q (w 0x1e941f58503072e 0x12ac37b888d02ce 0x1e6c3d081570b86 0x1d7c17d80330f76) (w 0x1d3c3c480e9090a 0x4d43d4873b0512 0xa243a78099067a 0xf1434e4033826a)) (q (w 0x1e7c52483a3102a 0x24a435c41578946 0x55c2e381710362 0x21c13187f30c4a) (w 0xb43d286f704fe 0x1e84395807303e2 0x119417389b30926 0x3a404c84a3092e))) (w 0xa243a787890f3e 0x4d43af80330e76 0x5b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123160269013145),(2,292759816382890001),(3,41210997049530017768247471729175617710),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,1188999232510689289),(15,747804643539490373091471999016),(16,8670987650768647307402),(17,864774697848676383),(20,864776900026572833),(22,73450545571830672028860598),(24,122060287369351),(25,9150679556779249516726),(29,1008893188419747873),(30,1008923428546789520),(34,65289410570967669760229511),(37,8634098644228005576842),(38,40047374898444427758836872034806734993),(39,40047821160975727666214591715507044486),(40,941344690761965702),(44,1826846),(45,711652310518341665),(46,68915671611059932532818076),(52,1071985919098314891),(55,1121529912375025817),(56,106114214731921),(72,74962256289212361784475745),(74,100617260753031),(75,71939757236698559762653323),(76,1094496219311915164),(80,927837191354318991),(81,8781713157805590560972),(86,97019876102295842780872718),(87,71032620078056829302931594),(89,86867928915998),(93,515043509127709532471063355532),(95,8670969619875919806561),(99,14508844018487257410519054),(104,123314123386407213708361757),(106,1121523315976691881),(116,234),(117,98967590600794),(118,810742502202245148),(119,8191196629278802469009),(136,79171347521552),(137,126455515504777),(138,136354341593271),(139,69521204567150204940607635),(147,544751652587908354480348020884),(148,12550856883),(149,68917073752781059236479121),(151,9003105606937009897652),(152,9187573055923462537397),(153,85765866643483),(154,1094496219311915099),(156,999886538987937931),(163,500183997194510350889679683723),(164,8412728724089973891266),(166,1396214294466838550),(167,8265069165717538734161),(168,1121529913448792245),(169,954862087452139666),(170,121508115734677),(172,4929214864178786508055403566620806),(174,1008911880251736097),(202,1008911879848984609),(205,102816619479190),(214,68917073752772812697968785),(215,1022423230030520473),(221,67103352927907751042203800),(228,1360178899841269774),(229,864776896872423488),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(236,58035339139943329654644769),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(246,1121502422638190769),(249,932347937874485393),(258,127008761045127),(260,1179664),(261,2031736),(262,1035923583082487942),(263,1035927981128999046),(264,1035927981531652230),(266,1085496168560328873),(272,44131105699797613446176793),(279,10994736881380184383498),(280,8781492448434943303822),(283,1026919682966642856),(289,837765199746654346),(290,1076485117055426698),(291,70729023428980979499384970),(294,1049464069583937707),(314,8781447412438468468878),(317,136901546942569),(323,589328374592813001318297878667),(324,59),(337,711654513232846881),(338,12483428368),(340,72542670448848202592682128),(342,11289920815357093109778),(350,837769598330101906),(351,136901479940249),(352,1094477526070509703),(353,4316799350066922192914),(354,1116998273120755879),(356,8818557095910674391200),(360,1117026313418776754),(364,15033909344),(367,16926990841650492131688462),(370,824246703410593939),(378,1094501715594895495),(386,73450434738231195708047494),(391,8191178615430451437703),(398,1062978719843737770),(402,136905372278937),(405,1116998273120780440),(406,11806208971939372072977),(410,9187577560622870315190),(426,19647073926779507122053142),(428,102815008792729),(430,1094496219781619895),(431,9150512885652569923662),(432,194621209395299),(434,106394622638973023098249248),(438,1058442681200550027),(440,16309264579),(449,133605830860978),(450,8228198217561643622548),(451,1121523314097250473),(455,1035941177416278150),(456,824246703410528401),(457,1008893188419584033),(459,12987016787981905813536),(461,8486367051903113371681),(463,1035941177348661382),(470,8302034753247350628511),(472,34155991763780352463994912),(473,1085496716705767594),(474,10551947467966604615705),(476,113263389532298),(479,1071985919098724522),(490,8412544060560386654376),(491,941364485930737802),(492,1062978716488294539),(493,936862535504150670),(494,1085495067438088337),(495,8965959893569145757830),(496,8781677113610308010119),(497,1008911880251637793),(499,8486322008206566809616),(500,616567288431679147526644490420),(504,186),(506,68917073730263064254103705),(507,596759038582145557614388707462),(508,8412670175645416308881),(509,34155991687194967395319822),(510,133605830647955),(513,279803768724178316658479456278),(515,1022419930287661190),(516,1860073509670305806),(523,72543851211628798608523421),(524,186345845316518427854104225174674601182792189837836302),(528,12886425664),(531,9039931532844889342146),(533,69521425977622534049824962),(536,927821796849270862),(537,10469466140),(539,1884262),(540,8412557569709195894923),(542,1004422026264764582),(547,130857454854339),(549,122060287795350),(555,8855364976073895190575),(556,8929093428670369226921),(558,86441110935733452277014553),(561,1026944424662892738),(567,41377110011421931281792250210439143607),(568,68917073752787108832157841),(569,1121530461929537689),(570,616563056637872164009267445920),(571,128103306305670),(577,5050921703014810267821941898830007),(581,15033663581),(582,616566986126275141836217876649),(583,86871888846983),(584,9187573052623585460403),(586,74962366776000577105117318),(588,1058467422225785007),(590,15034196124),(591,279807093454708262015361998880),(600,1116976278793887833),(606,7140002459411691748480985925689398),(614,15705358563),(616,871584748658467005220858322976),(617,1004403328727646255),(618,16040878255),(619,711649014735487006),(622,55617266144289887205113992),(624,133606166798559),(625,616566986126446279171813802156),(628,91282791770015452918833190),(630,927820694115704847),(631,1089970077414260861),(632,16108069005),(636,8966189605742343676070),(637,61151262720244241241677378726547546126),(638,1080969473349263407),(642,13825949774),(645,1876059),(650,1080992019110232232),(653,1121502421430018193),(657,8486331036855090684078),(662,134156727894211),(664,1581213),(667,136905372786861),(668,279803768724178326555694850080),(669,128653061742616),(670,131957301805228),(683,1490998),(684,554664238849610735929219137632),(689,70428415436174596618125454),(696,1094504467595583658),(701,711652313672663073),(705,91282754745880577390796838),(706,9187564022332707479729),(710,75264561576132708304060583),(711,136355885252788),(713,1020099166546597742856454406176),(714,1042418959786412277015595376678),(721,279803768724178326555627741209),(725,87421308977176),(726,80273610948699),(728,102264380407942),(729,614076899472173896322188918918),(730,871584749913088801011032358944),(731,6309079233575879180302),(732,1917114),(736,102816686727334),(739,616563056637872157411526312093),(740,9150449851754151936057),(741,1116976276981899353),(742,11031603344631304355874),(743,2312442300355490579888528234397714),(744,122407096840658888262115334),(745,15089733908562725388294),(746,3449143),(747,34155991687204313848217632),(748,3514655),(749,3547439),(750,157784281120800),(751,3350793),(752,3481873),(754,1008893188151312417),(755,136349643186265),(756,14206428078128464511811598),(757,1080977169931051089),(758,1089973376754573478),(759,2398328948755641090070),(763,9187573042176412975271),(764,1826894),(765,14647165183078376472610),(766,6789212565475876470904),(767,1085494518957400233),(768,3186987),(770,3285347),(772,8965959893569615552647),(773,2398292928205697630240),(774,1094503917571096746),(776,3481903),(777,5050921701201015669483135265267869),(778,463043377573595008880301309966),(781,1040432681274704047),(782,124806851911818),(784,3547447),(785,1035908187906162790),(790,3547457),(791,75264635363109005356892328),(792,5050921696969480116896857270435992),(793,8264843959342521901081),(794,1080944184179867760),(795,8412715208892507955335),(796,1085491220019667089),(797,1013430876330533009),(798,3383631),(799,133052987965608),(803,702641815480746012),(805,9187568547373482696854),(808,1099011914909311159),(809,8412715208892306628743),(812,1035937327380496551),(813,72544330885509411087925382),(815,3383655),(816,3449191),(817,9187568552321285021865),(818,1121527164602958025),(819,1026919683100868776),(820,1022418831984132266),(822,8264789916147932979215),(826,1035943925054292115),(828,36573843403009611417452576),(829,73450729886136376067539078),(831,8633918497494601515146),(832,238048629882912),(833,299615645461891771488432029721),(834,2744607),(835,1026919682631073959),(839,4169450593402942259232),(840,75264524651099022461124785),(842,711654511353274393),(845,16242163919),(854,684627416971264024),(855,1116992773347090489),(856,67404772608979124358602918),(862,810742502202212376),(863,557129540864162369318439886881),(865,74962293218737005958398120),(866,70730536080009972552138919),(869,58035339135439730027274273),(870,133605831123122),(875,24181431311140196295327758),(879,9187564043225643098295),(887,75264524673636264870224048),(895,864778000075071521),(899,7121276478999942758446),(900,819735405792378934),(901,2398328957001978265617),(903,864771402066083904),(906,116560246309013),(908,80273610948698),(909,1008886590141939808),(910,1022417731398590602),(911,9150679551831715512498),(912,1013431975707648145),(913,74962366987671961165291689),(914,98967590600828),(916,8191178609932020826246),(918,8264925050529462878257),(919,1949855),(920,12322934001327489499150),(921,1425454),(923,616567590663134074276434059464),(928,128655075008566),(930,9150620988537844391975),(932,75264561576132708304052391),(933,1026940025743884441),(934,87971601784974),(937,106113543643278),(938,130857387450534),(939,3579078226246335963158),(948,7158160953350030549130),(950,175934276116512),(954,1008892084880662555),(958,15503966415),(959,67102135213101559642742929),(966,106115153797167),(967,927840490828922958),(969,15705161806),(977,869295344739156113),(982,1008905284121591904),(984,8855473062466562695215),(986,1008906933858443360),(989,73450914551758039910301890),(990,15369437304),(993,1035942827086372998),(996,1085468127255675049),(998,116010826260627),(999,1008889889078911009),(1001,9150679559526753427591),(1004,3383583),(1005,2629919),(1006,2398324445156013719577),(1007,19647110820264355939139598),(1008,133605830877331),(1009,9150621011627119288416),(1010,1026940026280878283),(1011,65289853522512868277403784),(1012,7969714102104837218440),(1013,3449209),(1014,1094475876803010707),(1015,1094503917638443206),(1016,999905230819901593),(1017,3383599),(1018,34154552733070276633559054),(1020,299615645461932311582263738393),(1021,1292586425275514912),(1022,34155991687204313848086545),(1023,123705729687694),(1024,100617260703894),(1025,3547423),(1026,11142297321521979711530),(1027,11806425149669892284448),(1029,8191196629828961018006),(1030,1013412731167121555),(1031,8965991420966902775942),(1035,1117026313418997970),(1036,702645114417717281),(1037,999887088877969543),(1038,10551974489564368805902),(1039,515045322516393907422360887311),(1041,136904768422041),(1042,2398292919958622093326),(1043,86319984803898),(1044,1292563332980850710),(1045,864778000343957537),(1046,87971601793177),(1047,3514721),(1048,1094496769738530963),(1050,24181431311148993462222862),(1051,29319845682366284873023505),(1052,1523770),(1053,707150362641645626),(1054,80273610948732),(1055,1292563883072208918),(1056,1400637078378823694),(1057,106115020226720),(1058,15503966383),(1059,9150593972441799458873),(1060,8191286716664982528139),(1061,1949921),(1062,133606032556210),(1063,932333094467477639),(1064,8191196639724632793227),(1065,1589797059895279630),(1066,999917878626623689),(1067,14508844000472858901004302),(1069,8781708627814328426662),(1070,14899765398),(1071,1062978718233223343),(1073,2398292928205429145614),(1074,122060086124691),(1076,16711983288),(1077,842274297670213779),(1078,534854175943384603354314457224),(1079,3481969),(1080,130857655943341),(1081,131957301846188),(1084,1035929631336022183),(1085,1035927975893524519),(1086,65289669010057027776749704),(1087,927809696113614863),(1088,12214558774),(1089,2398292928205697581070),(1090,12483633308),(1091,38219483530618670629929661365341126678),(1092,702640711069343775),(1093,1071985919098216587),(1094,864777996384026657),(1095,8264852992934283698191),(1096,130853629173902),(1097,1071952929991499918),(1098,160949132097932079029763121166),(1099,1085491220020134095),(1100,7416487435123968778406),(1101,837769598330101899),(1104,1013431976244854934),(1105,1058448728715903115),(1106,1116998273120706712),(1107,11807033199947460124704),(1108,864774697849143329),(1109,9187577558973267247304),(1110,1121515067424448672),(1112,878307482668359705),(1113,8892357587952331268290),(1114,8191075032088930558091),(1116,1094477526070509718),(1117,1013431976446238880),(1118,100617260679225),(1119,1094477526070542490),(1121,1013431975439237276),(1122,1013397337668722827),(1123,136905573990569),(1124,1094498968359362743),(1125,8302034753246612430993),(1126,1099011915513651410),(1127,29319698112917294823981070),(1128,8191070525190499868814),(1130,29319698112917294823981078),(1131,13577312604388730871887),(1132,8966176068551893532811),(1133,15034196169),(1134,869295894494970001),(1135,1035925232752582790),(1136,67705232969259177191153689),(1137,55616491349509745386070151),(1138,15772401871),(1140,194068164837408),(1142,34156139369260889183813712),(1143,69521425955102886645530818),(1144,1121523865061089449),(1145,1121528811319795872),(1147,136904298954960),(1148,74962440756647601322213550),(1149,8486331036855090659496),(1150,824256049930616982),(1151,1008911880251195425),(1154,15772475614),(1157,75264598393034372485013655),(1158,549710667111534226756569497735),(1159,1080992019110232231),(1162,136901480038553),(1163,16175161566),(1164,75264118786709951224545474),(1165,3579082724901046706193),(1166,279803768724178321057532600345),(1167,1080977166776877137),(1169,98417969029258),(1170,1076448282543308939),(1172,96718234826095207838384153),(1173,75263823598263028034232470),(1174,87421510402190),(1175,102816619479187),(1176,999917878022430855),(1177,8966198612941531087050),(1178,123709823844512),(1179,71938244396500788295458962),(1180,136187610749469958703415500814),(1181,1040428282691272873),(1182,15772426447),(1183,1121502421430042769),(1184,1121523865061171383),(1185,123709823844560),(1186,123709823778976),(1187,118761349963929),(1188,599232500440079157037668876488),(1190,869295894964723857),(1191,133605831155925),(1192,999917877821104281),(1196,8929066404872709161106),(1198,29319845686869884500394006),(1199,596756016009306079611418329248),(1200,1080994768224805051),(1201,1094477526137757862),(1204,8892357580805304238225),(1205,1121521666105114818),(1206,1121502421899804825),(1208,8781695141208057569449),(1211,9187577558973266985127),(1213,1294366),(1214,1121529911972421813),(1215,73450729886136926427529384),(1216,999886538719502471),(1217,927828394320977935),(1218,1121530462131069129),(1219,1094496769738727571),(1220,136905506963669),(1222,1094477525197996179),(1223,7379494858986439647366),(1224,1949903),(1225,1589832797848731696),(1228,68917073752780512433815712),(1231,8191178615430451503246),(1232,1925327),(1233,116009685147786),(1236,10551893420373096783894),(1237,1058448728716075162),(1239,1445681871819456526),(1241,8412728729037172129949),(1242,8781442908838773792903),(1243,8892402596458196713614),(1244,1013412731167154318),(1247,869291496448450713),(1248,869287647553724561),(1251,10551947455322220896270),(1253,1896072624640639014),(1254,8191327255111224582282),(1256,105565130203292),(1257,8966135548799832473746),(1258,1121496924475826326),(1259,8486502188486216564879),(1260,8486502188486216564870),(1261,1896081971361939512),(1262,1103483076057931942),(1264,711654513434615946),(1265,87421308977242),(1266,71939609680754869359984774),(1268,1116954837042126938),(1269,11142297321521979711502),(1270,102815075917971),(1271,5866749245605387747352),(1272,1080994768225058986),(1273,7600923336362504347663),(1274,8486511180284925698087),(1275,4624946529753796700167508703051933),(1278,1572928),(1279,15033409632),(1280,1835104),(1281,1687630),(1282,1071985919098462378),(1284,16107151472),(1285,1966192),(1286,8412584591307564245127),(1287,12885925952),(1288,1117026313418735794),(1289,55012618834602977764950150),(1290,71939498851665591682850984),(1291,842261101920067731),(1292,810742502202261534),(1294,1085464278964977830),(1295,102816283992218),(1296,118760544657558),(1299,15772401839),(1300,242),(1302,8264857502583775559738),(1303,1013397337601654926),(1304,9003105614084372316335),(1305,1116976276981891161),(1307,999887088878067859),(1308,73450730043775005798588550),(1309,8670987641421523443850),(1311,16175194339),(1313,55617118610871343442477204),(1315,1121502421899878560),(1316,8412728724089973784721),(1319,1085496717980590253),(1325,12483543070),(1326,596756016009306079611686912194),(1331,1121502422369714342),(1333,134704335896755),(1334,1026919682631098536),(1335,1071953480082833547),(1341,114912791191690),(1344,130857656164558),(1345,101167351849095),(1346,7084252339176946802713),(1347,7158160953349493571718),(1348,564568668182818492454092210336),(1349,1117019159747502185),(1350,8929296117045168758982),(1351,9003105614086855344295),(1354,1121523865665151159),(1355,8855509141299683229866),(1356,16175055023),(1358,8966135552648190288023),(1359,73451135948711870871298199),(1361,9150679559526753444023),(1364,8412728729038312980637),(1365,73450729886136926427553966),(1366,124806650757288),(1369,8412526040113757872262),(1372,101167352135827),(1373,1094477526137757831),(1374,68915671629080378624761991),(1377,1071952930192801931),(1379,8855509141299683270826),(1381,1040432681274720431),(1383,13208413754460270772262),(1385,1121521114201645228),(1391,68915413320611903885770907),(1395,8892199934474763706503),(1396,8486430115490425069607),(1397,14899937475),(1401,1441214007527989280),(1404,873792346222944394),(1405,23878056036510077672480790),(1408,16711983320),(1409,16644989123),(1411,747805852612901954708832616486),(1412,1094498966614499475),(1413,1013428677307007121),(1414,564568668182813981154997411985),(1419,1121529912375124149),(1420,1049465169229701263),(1423,1085497268340654256),(1425,1292559484488859662),(1427,12282405030),(1428,8892402629994106716329),(1434,136347495702621),(1436,7084391996402779259034),(1442,2914878323463230324753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575442,get4 s2575442 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575442 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c26585011395 0x14fc27485210aca 0x1ce1de83c70786 0x1bdc446808710c5) (w 0x9fc2d186b906b2 0x1cc3d241578ebe 0x126439581f102ae 0xa039c74f090a)) (q (w 0x25ac21586310c26 0x1e6c3d080730936 0x26401688db0f76 0x1d3c3c4879f01d2) (w 0xcc09a873b0512 0x264144874f067a 0x236438c402d826a 0x26cc4c389311076))) (q (q (w 0x1d3c3cf84a31552 0x7bc3038b068067 0x14bc4b185fb0bb6 0xbcc18183010caa) (w 0x9fc29c8397093e 0x1cc24187a480e7 0x1c48a86b91152 0x1e7428c84850ebe)) (q (w 0x1e6c15b87ab0e2e 0x126439587890f76 0xd7404c80330936 0x3a4144874f005a) (w 0x1264395878d026a 0xd74019879b0936 0x3a409a874f005a 0x245a003c2890132)))) (q (q (q (w 0x20fc4d4402d8946 0x1ce537880e8067 0xfbc04cc08107f5 0x4d63b5869709fa) (w 0x1a320abc0e50065 0x23420b3c6c9031a 0x140c1d8428b81f2 0x1edc0c28702855f)) (q (w 0xc060f8815685cf 0x2bca019c2ff0065 0x1a181c1610fb6 0x22240b3400786e2) (w 0x23bc215894882cf 0x254543435d800e 0xb34176409585e2 0xdc62e18ac286d7))) (q (q (w 0x17f21d1c3690a59 0x20435343b18562 0xf0e2c488c6877b 0x83a1e2c4650b4d) (w 0x12e42d3420f805e 0x287458c8270878f 0xaa4055896c8793 0x3e40d187530246)) (q (w 0x169a055c32308da 0x109a154c30b13ba 0xf3e2d485a70a1e 0x45e08b84a90899) (w 0x26da1f7c6850e61 0x2c8c0b244278a8a 0x1fea03ec07d0857 0x16a2217c9a907d6))))) (q (q (q (q (w 0x19d44ec447992d6 0x250408a44838016 0x130c0aa811c890b 0x50c451415588ce) (w 0x152c11e88928927 0x126603d8733092f 0xf5a029c3a900a5 0x67c40543a98776)) (q (w 0xf5e0458230833f 0x32615a80c9066d 0xbb215ac54f09fd 0x134c3b0449b862a) (w 0x132e16685a6893f 0x134e2838541088d 0x1d42274c6af0b91 0x1dd43ee45178b76))) (q (q (w 0x147e3b0873d0d76 0xeee29083bb0145 0x14b616a82c70afd 0x14be28485410ad5) (w 0x166631287d91351 0xa9e0f181e7054d 0x26ba0a8c31b02a1 0xc6e13f8807010e)) (q (w 0x83e138820f04dd 0xe5a2d0c4a70005 0xfcc25a45bd890e 0x3462ef80d087e7) (w 0x18622e4c9690ad5 0x30415683610c0a 0x7c416e82e109d6 0x175433085970b0e)))) (q (q (q (w 0x28fc1c140c18fd6 0x87c11b42ad8566 0xace2678020846f 0x128c47b846506b9) (w 0x268c26688c885bb 0x8ec11e89630406 0x8e01187608707 0xd6a2c3c27f04bd)) (q (w 0x28520f6c31103da 0x24c14545978b86 0x105c20945df8952 0x105e1b986368827) (w 0x175a2f1c2f91129 0x2a408f45f18a06 0x8b406340a98242 0x58c09286148c0b))) (q (q (w 0x184e57986250fb2 0x184a1d4c0670751 0x34400e461384fe 0x29c25a84b7072a) (w 0x1784417826307a6 0x18a431587f30c7a 0xd4a00ec3ed0c4a 0x158c05c40a78506)) (q (w 0x21cc1dd40d188ee 0x5f401143958b86 0x11de35d86f90047 0x6d423a45638dfe) (w 0x1dc223ac9b30e42 0x1be22f0c7d104fe 0x53c3d940b38166 0x4fc245414f8bd6)))))) (q (q (q (q (q (w 0x170c12089f08c33 0xc7611e831c8c63 0xf5619c81f507a9 0x1ccc31bc78d1401) (w 0xbac19d83d50c83 0x194427743d58252 0x79419d81eb09be 0x7961ea84e50f82)) (q (w 0x13940f486510c7d 0x794186830709be 0xc341ab859683d7 0x1eb43c6870686af) (w 0xd5c19d830d060e 0x1a0f2c1e503d6 0xfc20f5c5c31322 0xa5c1ad430783ca))) (q (q (w 0xd5e4c18856861b 0x8c21eac1a90721 0x1fc39986930a9e 0x29b2118c07b010e) (w 0x4c2277c219059a 0xa4c1ad41318616 0x128c0f24597837e 0x1cb442b86f88c7f)) (q (w 0x94c1d846458f66 0x16443d1835b0bda 0x16e22f6ca670622 0x1194495464d91ca) (w 0x19342824657822a 0x6ac1ab86f48a0b 0xd5e0b8878b08ae 0x54453383a7121d)))) (q (q (q (w 0xaa20a8c2b1162e 0x128c18343a788ca 0x2a7424244578a0a 0x126c175821d0b1a) (w 0x133419d87ad0252 0x454188877d0672 0x1ccc3c681e511ca 0x115c399878d0f16)) (q (w 0x141619c8ab2890b 0x4a417581f50402 0x21a4242864d8676 0x115c0f281150622) (w 0xc44434864c890b 0x128c22b81150c9b 0x128c08a4661890a 0x13cc487466b890a))) (q (q (w 0x19be425848489e7 0x115a338c12914cd 0xce42c646758252 0xbb407083570a9a) (w 0x1ccc257866f0cea 0x7b40df83110cc2 0x19ac33881ef090a 0x11942fb41bf88ae)) (q (w 0xc4433881bf0676 0x6fe22b84850cd6 0x17dc0948a9f05d9 0x115c0df833b0ce2) (w 0x12e40f243578622 0xc442fb83570b8a 0x115c19d867103da 0xd5c331850486af))))) (q (q (q (q (w 0x21a4338833b157a 0x4540df84570622 0x1e4a0dfc4570c7e 0xd5e2e28543122e) (w 0x22e2160c1fb0581 0x182201ac037006a 0x93c064402f805e 0x5842e88788806f)) (q (w 0x38438987730dea 0x13bc556884c88af 0x86415b88bf049e 0x10243124485859a) (w 0x12e61a889fc8813 0xd9c46444098812 0x2322277c1d303ae 0x3240668037048a))) (q (q (w 0x121417840378022 0x19ea066c2b705da 0x3341fe84d509ea 0xadc005803705e2) (w 0x13344728a02806f 0xadc17885c509ea 0xbc62cf8450848b 0xbb42be80350fa6)) (q (w 0x153450143fd856e 0x9142e283fd0cf6 0x9142a88a02848b 0x257433642458b8a) (w 0xfe40a4861912f6 0x111420483db07ca 0x42c0ee806b00c6 0xbcc1b383171056)))) (q (q (q (w 0x23ec46486cd1546 0x15242a68733099a 0x38401b8a030aa2 0x2ce409281e903c2) (w 0x6fc0f382b70682 0x2a3c10641e98212 0xb5459383a31462 0x42412243fd83c6)) (q (w 0x6fc09f834a890b 0xadc2e283fd03d2 0xc0c39944d5848a 0x10c4356855102fa) (w 0x1354387863509ae 0xd5c0df812501fa 0x91407085c5006e 0x2444474303890a))) (q (q (w 0x182c0f78963062a 0x1f434b40919106 0x13f42f280910de2 0x11141ed83f90292) (w 0x139453680fd01c2 0x154c464857d0d9a 0x236411d84cd0e66 0x13bc032806d002a)) (q (w 0x6fc18188bf045a 0xd5c12281e9006e 0xadc2e283fd090a 0x115c301801e80db) (w 0x21409288bf045a 0x1f643f9882502c2 0xd3c35b862502fa 0x7f44b182f30626))))))) (q (q (q (q (q (q (w 0x1e3c37a827f0426 0x153439987950eba 0xff403684e70a9e 0x38415b81bf05ae) (w 0xd5c2e2824503d2 0x7e122810b090a 0x17c2036c0870c25 0xc542e0408585f6)) (q (w 0x16641a8409183f6 0x1bc40ba86968217 0x20c20b3c1670da6 0x151c27c41758956) (w 0x8e087802283d3 0x25a122c3770ddd 0x4dc3bf40978a92 0xa2e255828a826f))) (q (q (w 0x273216bc54f12e1 0x241ef430395d6 0xd5e0be85e2869f 0x17b218ec2590639) (w 0x2bac47743df83da 0xff6190848c87f3 0x20da222c3750e6d 0x5c435f44578306)) (q (w 0xf262a283c8890b 0xf3a069c0d3022d 0x128c4cc411786ce 0x4ae251812a879f) (w 0x104a026c3750099 0x2bac1ae441386ea 0x76040801c86bb 0x6a40b6843f1615)))) (q (q (q (w 0x100404983db095a 0x8f42a582708127 0x25e256809687b7 0xff21bbc377082d) (w 0xdf422243fd83c2 0xc162558304882f 0x132069c0cb01a5 0x40c241404d881e)) (q (w 0x103e1bc84128207 0x721aec4a306b9 0xc64006401d831e 0x141c271418f863e) (w 0xfbe1f781648827 0x452222c1b70985 0x45608a84a3060e 0x170c0578a810025))) (q (q (w 0x17f434382ea8027 0x45418885910f7a 0xe761ce84f2815f 0x120e10e846511e1) (w 0x123619d8339015d 0x123201bc0370b89 0xc441f885c10906 0xba42294483822a)) (q (w 0xc1c47d86590aee 0x120c0f381e10b1a 0x135608a831112ee 0x164447d83b10e91) (w 0x145a1d8c1150622 0x1634183871b006e 0x13541d881e303f6 0x1ccc3c681150622))))) (q (q (q (q (w 0x1ccc3c6879b0906 0x1ed453340378906 0x1ee408a80370763 0xde24187330f1a) (w 0x1e343dc83b10229 0x114a1d8c4830e66 0xae43258307073a 0xc443e6848305d2)) (q (w 0x81c38d8ab9022a 0x1ccc3c680370762 0xde24181150622 0xdc2418307144d) (w 0xb2c31782a8840f 0x211418883e908b2 0x299c01b8483060e 0x91a154c1150ce2))) (q (q (w 0x1ef45418207141a 0x54433883110b22 0x120c18388450552 0x32c2d88115006e) (w 0xc44533867105de 0xc4458440cb822a 0x2bc19d85b1022a 0x8040fa811502a2)) (q (w 0xc1c42284cd0196 0x16320a8c0370906 0xc444bb815105aa 0x4542418307108a) (w 0xc1c51380370196 0x25da01bc0370906 0xbb417789d914d6 0xc440df83cd0212)))) (q (q (q (w 0x32e01b8009022a 0xb620a8c483060e 0x120c2dc8307017e 0x38433d40bf82a2) (w 0x1e344c1858d0c8a 0x6fc1e6873305aa 0x7bc01b80090906 0xc4405f85c112ee)) (q (w 0x289c0744151822a 0x2fc24181e502a2 0x81e0fa848c82a3 0x154a123c64d0229) (w 0xb542c685c511b2 0x25dc0a88143048e 0xf3405f85c103ca 0x120c08a8311037e))) (q (q (w 0x120c32040bf806e 0x45418885c1040e 0x2e43f2814682a3 0x1d4068894100a6) (w 0xa1c057858904d6 0x25dc0fa82d507d2 0x54400485910f7a 0x6cc4a680370116)) (q (w 0xc44149835b0372 0xd22029c0bf022a 0x14c593826d0466 0xa4c045835b0366) (w 0x2fc01b81150622 0x1e3416c405382a2 0x120c0a880530e66 0x85c16a828680a7)))))) (q (q (q (q (q (w 0x25dc46f826904ce 0x1d600485910f7a 0x22b4065846d0bc9 0xf7c5938307015e) (w 0x7b41ad825300ea 0x454188805302e2 0x211201bc0370906 0xdc24183b1060e)) (q (w 0x14c101864080a7 0x104a01bc483006e 0x10fc54640538a6e 0x1a442a086df0262) (w 0x45418882ed0a46 0xdc14c829f015e 0x18dc54c873280eb 0x45a045c037060e))) (q (q (w 0x119416e8919080a 0x186c0d5809d002a 0xa542cb824506b6 0x1ef40df83cd0a8a) (w 0x2a0c04580370b22 0x2ba05fc1150622 0x23cc1ad82530b0a 0x32e01b81150622)) (q (w 0x1a4403a84d308dd 0xc442c887bd0a46 0xdc14a808b022a 0x45417483a680eb) (w 0x22c14f8299015e 0x195a068c075006e 0xb2c1e380d10252 0xa6414f80af00ea)))) (q (q (q (w 0x22c06581150622 0x2fc2134075806e 0x15a205fc24f006e 0x23da068c5c30976) (w 0x15b4287846506ba 0xd2412c81bf079a 0x1d416381b70252 0x45401b808b0196)) (q (w 0x16a42af85c4822f 0x3441888117097e 0x6dc094834904b2 0x32c03a8115058e) (w 0xd2429b80370116 0x6dc01b82c70252 0x32e08a808b0196 0x14e269854100a5))) (q (q (w 0x34608a8a950115 0x144405782d50789 0xc44045803701a2 0x2fc47d408b822a) (w 0x32c029808b03c2 0x454188803700ea 0xa8c31986ba806f 0x1d6445849680a7)) (q (w 0x284c12a82c70ccd 0x7e411f888b0ae2 0x81415a81d50406 0x133c20f84410afa) (w 0x12a42e18a81119a 0x1d451d408b8746 0x4c28482d680eb 0x18c451d40af949e))))) (q (q (q (q (w 0x32e29e80a2817f 0xeec2b4824d0ac9 0xa12068c3bf0a66 0x8bc3008617114e) (w 0x2d44e981710662 0xea4030801100aa 0x8b4124860d0566 0x18b42ed826504c6)) (q (w 0x17e404383d30c86 0x14bc1f28415014a 0x7bc10d82170702 0x14242ff81e90fde) (w 0xc39980130426 0xdd42aa80af0a6a 0x146420d84a31312 0x170c1bc84a90146))) (q (q (w 0xfc202ac4ab12f6 0x24cc1dc80618c62 0x1561bc84a900aa 0x14f412880610041) (w 0x170c1bc84a90146 0x29615b83f080c3 0xb7c2ab40af8d9a 0x39439d4115810e)) (q (w 0x3943a341178d72 0x4c608b85af0d8e 0x241c7810d089d 0x1d400183330042) (w 0x14d400980af13a6 0x28c02a80d300c2 0x128c25584a90b86 0x1b344a7837906ea)))) (q (q (q (w 0xcf415140558836 0x15407440618dfe 0x279404580e880ab 0x170c40b858f0882) (w 0x1ca045c2b700aa 0x7e416b82230eaa 0x2be2e1815880e7 0x111c1d1859b089d)) (q (w 0x34e2e1836706c6 0x34c1bf80af01d1 0x170c086808b0cca 0xadc27080550956) (w 0xc74074408b8576 0xc27080d50cce 0x205a057c4a30116 0x1c540e182c5070a))) (q (q (w 0x10e41b883d70676 0xc02a84ab0b86 0x203a069c6670946 0x22c27080d31606) (w 0x22c0018073015e 0x8a039c4a30b86 0xed44d486dd068a 0x8e37c86bb01ca)) (q (w 0xb6c17c833b0ec1 0x39401185f30baa 0x1e6c3c5873d0d76 0x20a44d440238df2) (w 0x22e072817f0556 0x17641da83410db1 0x22c3c4814d0c3e 0x13fc0f784a901ca)))))))) (q (q (q (q (q (q (q (w 0xacc3a0408b8b86 0x17d43088265045a 0xd0436740af8e76 0x1cec11880af138e) (w 0x12a40bf808b0e72 0x170c27f81ef056e 0xa8c4e386a88117 0xacc29d40af8682)) (q (w 0x17d43088265045a 0x1ae435b8087015e 0x199c01180090116 0x13fc0f784e103fe) (w 0xc39985c3071a 0xaac15b8073040a 0x25ec25484ab0946 0x8e415940238956))) (q (q (w 0x287c07485c300d2 0x13dc27f821d0d0e 0x170c01185810882 0x8e1f884e10952) (w 0x14541b982590145 0x1ba2039c5c303c2 0x100a045c6db0b5e 0x1dd40968789022e)) (q (w 0x16bc1cb87b8815f 0x1924132887b15d2 0x58c2fa87d90c22 0x1ec20c808b015e) (w 0x107c220865b0072 0x258419985810886 0x16402983490c62 0x17dc39980030916)))) (q (q (q (w 0x170c54b822d0b36 0x1cc00982230452 0x128c01183350b3a 0x1bfa045c4a90956) (w 0x11da057c171148e 0x2be0b880af148e 0x193c31e886f09f5 0x17e42e183970c92)) (q (w 0x128c50080af0832 0x13c405140d38956 0x1ec4c180b900f2 0x31c23f811681ab) (w 0x1f6088828100fa 0x20d408b84870bc1 0xfac03e851b07de 0x58c23e887a80fb))) (q (q (w 0x19cc2ed880304ca 0xebc290852b11ae 0x34c05985f900fa 0x2bc50080d50832) (w 0x8b411482230116 0x1cc54b83950026 0x12a42e180030e66 0x140425584a30046)) (q (w 0x83a039c3350b3a 0x22e2e18013046a 0x31e25480bf07e1 0xf04290407380e6) (w 0x2b1a069c5c30796 0x1d7a06ac5c3046e 0x122c18d807d08f6 0x1f65058a010166))))) (q (q (q (q (w 0x282c03e853913f9 0x12ac2518a010bf2 0x35419080af103e 0x128c25582f3044a) (w 0x2a5c11683951502 0x12a40f080cb01a6 0x226c121407d8b86 0x16a421a85810666)) (q (w 0x170c0f08a9700fa 0x31c39984a30006 0x2be11c83f080fb 0x4c50284a90026) (w 0x12a42e1807300fa 0x2fc491802080e7 0x28442c7812f0c62 0x1ce02a84a900e6))) (q (q (w 0x23e411c809114d9 0xadc328802103a6 0x170c540863112c2 0x8c02a84a907e2) (w 0x1ce06380730fc2 0x194427780910b1d 0x248c2c0407d8fc2 0x21e405080390886)) (q (w 0x11c1c485a9009a 0x8c007837f12d6 0x84121807d0956 0x14d4009851100aa) (w 0x170c54080d10146 0x24e205fc4a900e6 0x1ab40f8808702fe 0x1c6c311843109ae)))) (q (q (q (w 0xaec2c040c78e12 0x176c0e440cb883e 0x2844c186550072 0x2804026806106ca) (w 0x11c1c484350886 0x3c05f837f102e 0x8b403e80cb018e 0x8c02a80210486)) (q (w 0x34405185350026 0xc25485c31502 0x12ac03987330946 0x8412083f08043) (w 0x1a446c83f08073 0x1342023c0210b86 0x45c31e87750c92 0x45419e83d10dae))) (q (q (w 0x25ec15582bd0bf2 0x12a44c18a110656 0xbcc25184ab0bca 0x16409986d680c3) (w 0xcdc2fc81271072 0x1841fe8491038a 0xf942b083a50456 0x1344c185e5009e)) (q (w 0x1ccc0f584350882 0x4406e80690956 0xdfc28984a30006 0x14d40098055002a) (w 0x12a454080d10146 0xe429483af00e6 0x8c02382110b86 0xfda01cc0210012)))))) (q (q (q (q (q (w 0x25ac2d4844f043e 0x11c0868039102e 0x54008837f0a26 0x12ac00180210012) (w 0x4c01180550946 0x2a0406880a30a6a 0x8625480730b86 0x4c010807507e1)) (q (w 0x2a0406880a30a6a 0x4e2e180730952 0x272010c21711f9 0x3a2008c00b0022) (w 0x172400840138026 0x8e14882710792 0x235201cc2e70edd 0x24da023c1171466))) (q (q (w 0xcdc0a2806304ea 0x1acc3fc876a809b 0x1d843ae87670ede 0x14941e083b8809f) (w 0x13a02ac25b00be 0x1b0c27485b511d2 0x1f942b48514809f 0x169c2d2845f08d2)) (q (w 0xc9c02c851f009e 0x133c438808b0006 0x964245815d01d2 0xadc19d834113a2) (w 0x12ac25485c30aea 0x4c55684df0946 0x17ac36b8a02809f 0x22c05d87331306)))) (q (q (q (w 0xbb40e080590a3e 0x163c227859f08da 0xdcc1bc857f071e 0xee44f0841f0ad2) (w 0xebc03581d714f6 0x964438815d091e 0x15419d834104a6 0x12a42e18239099e)) (q (w 0x287c09284a30956 0x13e0098aad009e 0x3a202ac42d0b1d 0x118438f404f809e) (w 0x13c1f8405f886a 0x12ac0298058809f 0xd5c35d40538946 0xa3c2e189b480c3))) (q (q (w 0x1ce44c838e80d3 0xfc411e84071319 0x1a40ed81e10696 0xa3c1b6801306d2) (w 0x14741e44069809e 0x1d62e18b1f0ad6 0xfc203ec45f0785 0x2b4053408b9356)) (q (w 0x1e643e886a700fe 0x1a41f18a010b5e 0x1fe25484a30956 0x18ac2df882f07e5) (w 0x1a7414183530d1e 0x280403f87ab0f4a 0x128c25583e313fa 0x12a40a7806900b2))))) (q (q (q (q (w 0x2ca203fc4a300d2 0x7d43e486b10a3a 0x28614883690b86 0x28e50e823d07e1) (w 0x113c070884105c5 0x22c053c2ab0af2 0x24dc03d83a10aae 0x14cc0118271082a)) (q (w 0x159c1fb897b0a3a 0x28c0f7821d03ee 0xf8c26f83690b86 0x28403a803d0956) (w 0x133c027807f0522 0x128c03484a90026 0x1a647483648047 0x11e02385cb119d))) (q (q (w 0x11fc41784b10965 0xd4408b862b0b5e 0x49419b82ab022a 0x1ccc2fc8087008e) (w 0xc27484ab0ac6 0x25ec4fe83f10946 0x27d40ab407f8956 0x22e3c5873d0d76)) (q (w 0x159c4bd851d00fe 0x158c39984a90b86 0xc27484cf0956 0x276c3a240a18946) (w 0x9e42f980c30586 0x10ac4d481150bd2 0x4c40438047010e 0x1fc198822d1406)))) (q (q (q (w 0x25ec4fe808b07e2 0x12ac2b187330952 0x1404251800309d2 0x133c02782130142) (w 0xd1a023c0230026 0x78410e822712c6 0x22fc160840680ff 0x159c1a583470a3a)) (q (w 0x78400985c300fe 0x11e023807f809e 0x87c2678aab07e1 0x27f409887de8143) (w 0x284274856312f6 0x11c13b82a11306 0xc009804f0952 0x12ac01187330946))) (q (q (w 0x4943028524808f 0xfc42b286150fca 0x260c2ba896b0a66 0x87c15085a50b52) (w 0x12ac25485c304ee 0x144400984df06d2 0x822050c04f00fa 0x15cc22780e10e16)) (q (w 0x25ac1bf88c70732 0x159c17989690a66 0x27f405084e30ad6 0x137c1b485c312f6) (w 0x158c399801303c2 0x12ac25180230006 0x11c027807d0a22 0x3844128a5a808f))))))) (q (q (q (q (q (q (w 0xa840108aab1306 0x12a403f8277043e 0x127c0018563099e 0x12ac01187330946) (w 0x1592010c013009e 0x1f62e185690446 0x128c2b185dd02c9 0x3043b8407f8956)) (q (w 0x10dc2f987350ede 0x21c19889a900fe 0x25ec25484e91406 0x4c425584a30ac6) (w 0x1404288897b07e2 0x1ccc26785190ade 0x12ac25180230006 0x1fe02780210026))) (q (q (w 0x22c1f680690d2d 0x11e42b184e912f6 0x15ac10f82a10bf2 0x1f4299802100fe) (w 0x12a42e1804707ca 0x133c02784df06d2 0x8c00187330026 0x2822010c4ab0946)) (q (w 0x11e4fe85e104fe 0x1a63a383570d8d 0x1ae2030c0610e79 0x12f203ec3570b5e) (w 0x1cec24386810caa 0x11c034806100fa 0x12a42b1897b13fa 0x17e2023c4ab0946)))) (q (q (q (w 0x12ac023897b010e 0x1e5c1af8682808f 0x1863c887950d6e 0x8c00180470e65) (w 0x10f2011c0210946 0xbaa023c8c712ee 0x11c2ba849b1216 0x13c0f0801315a6)) (q (w 0x9040358524808f 0xde429e83f111b2 0x110c30e857f0b1e 0x11c02781e10b86) (w 0x4c26780210046 0x294011804f1002 0x10ec2d440218046 0x3a2011c50d070e))) (q (q (w 0x85426640218042 0x84009804f053e 0x1a62988020808f 0x4c44d4849902c9) (w 0x179c25986551006 0x17e40f083490916 0x11c02c806900a6 0x170c009836907fa)) (q (w 0x128c0278021006e 0x155a029c4a31402 0xfdc299874b014e 0x2b9c42f804d03de) (w 0xea400883c9143a 0x25ec24b823d00f6 0x1d401d803d110a 0x14c0018071035e))))) (q (q (q (q (w 0x170c14f8047099e 0xda425184ab0952 0xdc027801309be 0x27a4476403d8042) (w 0x115c48d84550902 0x17e45058209014e 0x53c01d8557086e 0x7bc03d897b0916)) (q (w 0x14ac01b821d1046 0xf6429e8373071e 0x125c008804d101e 0xf4255836900e2) (w 0xd2411e826f03ee 0x170c18f81af03c2 0xc0278021051a 0x12a400984cf0946))) (q (q (w 0x37a023c4a31402 0x10c090844f0836 0x274008805f071a 0x29bc1398af90666) (w 0x1334362893b0046 0x12a42e18349008e 0x1c40f083690956 0xa3418f8013035e)) (q (w 0x13c01084a30006 0x247442d87328023 0x16a4111833d0916 0x8e19081e10bee) (w 0xa341ed807b1039 0x10bc32a87331006 0xfc40118455096e 0x5fc01b81170e76)))) (q (q (q (w 0xbfc3fc40478d72 0x5fc02387a9009b 0x1e843d2891f0d72 0x11e01b87890e76) (w 0x11543ab88270dd1 0x1d6402687d70046 0x1f1c072817f0b76 0x1d1c3e886c70f32)) (q (w 0x12a42e180470b5e 0xdc008803d069a 0x133c251804f0042 0x280402c801301d2) (w 0x128c50040118946 0x8619c83f08027 0xb4c1c240238022 0x44163857f059a))) (q (q (w 0x11e00882d5007b 0x13e21a84430241 0x13a029c52d0021 0xb34008805305a6) (w 0x14e02380b10022 0x128c02981c30079 0x4416a80230956 0x128c0e18046807b)) (q (w 0x3a2023c0230956 0xfc13881df047e 0x110c20f804f0152 0x15fc16682d3086a) (w 0xc00885c3058e 0xe8c023803d0946 0x27f201ec01105aa 0x4c2f384b311d2)))))) (q (q (q (q (q (w 0x8c27484ab02ba 0x4e251848b007a 0xfc44be84350995 0x4e00880130b16) (w 0x10dc0f8888110f5 0x4419f83f08047 0x110c1b540138026 0x14b400980110562)) (q (w 0x67418740118022 0x24c5448b0a8027 0xf625688c30802 0x1b743b0818d0d3d) (w 0x1c51440298052 0x3d4012816c808f 0x10cc368404f82e2 0x171c206847480a7))) (q (q (w 0x2924208840e80b3 0x1c841e784630802 0x48c167811c80bf 0x1c040bb86e480d3) (w 0x2c0088a3880d7 0x106c230844c80eb 0x644359407d8022 0x1b7203fc6a90d76)) (q (w 0x4448b408b8312 0x2760088a288127 0x1dac35181810e01 0x28e211811c8143) (w 0x12a41f8801f0d35 0xc2426e40a5879a 0x28e21480a2814f 0x3a4049c0931451)))) (q (q (q (w 0x2b64d080e88153 0x2c635c85af0d8d 0x128c580812b098d 0x1bec0bb86e08177) (w 0x5dc32340bf8eca 0xfd426140c18e1e 0x23dc0a740c3898a 0x106c1fc40c787ca)) (q (w 0x1194459840b0197 0x117c06540d18022 0xfe2008c01106ea 0xd1400b40cb90aa) (w 0x12ac51b40d38686 0x3764c984b481ab 0xfca02fc1b500bd 0x241207ac28110a6))) (q (q (w 0x6f40614111813a 0x2742e240c3894a 0x19a208bc54b022b 0x80c1378acb04a6) (w 0x106c06541278a9e 0x128c44b84c114ba 0x4b62a580e88257 0x532097c1751451)) (q (w 0x98c30783370baa 0x256430680e88267 0x1aec255805a828b 0x206c06a86ac828f) (w 0xd3403f81470272 0x5c43e786bb00b6 0x12ac4eb816e80b7 0x51e07280b080ff))))) (q (q (q (q (w 0x28a20a6c5811451 0xdf425041519422 0xf601e863b06f6 0x11c203ac0751451) (w 0x119c58584a3000e 0x5c423384a315d6 0x5744158167017e 0x16e02d86b2800f)) (q (w 0x2fe346817d0d11 0x2fc0c981810d55 0xf9c0408ae8817f 0x5be2b88a2882b3) (w 0x28a20bac57f1451 0x15cc5144177901e 0x6be20f8a28833b 0x28a20d9c5891451))) (q (q (w 0x1fb451441b78bee 0x6fe3668a288373 0x28a20e0c97f1451 0x2a8c51441c385a2) (w 0x72655d8a28838b 0x28a20f2c6511451 0x2a3c51441e98e46 0x7b620b8a2883d7)) (q (w 0x28a20fac4951451 0xbd451441f7869e 0x7fe1828a2883f3 0x28a2102c5951451) (w 0x22fc51442078922 0x84658b8a28841f 0x28a2109c3831451 0x7c5144215855a)))) (q (q (q (w 0x85e2b78a28803f 0x28a2066c0cd1451 0xd4514402f805e 0x3460688a28806b) (w 0x28a203ec07d1451 0x4ac51440118022 0x1e0038a288257 0x1cba037c06f1451)) (q (w 0x11c261412d825a 0x12ac0d584650437 0x25610180948447 0x1562101c1bd028d) (w 0xb3419442279036 0x6d60da8b0c8457 0x24d2118c9f71269 0x6641524233808e))) (q (q (w 0x6a0ccc42105b2 0x1dc05e418d831a 0x206c38742358536 0x8de25580d50272) (w 0x1d82045c1970115 0x22e02d808b150a 0x1ae211fc4651155 0x90e34e86db030e)) (q (w 0x206a122c467128d 0x10c08d42478956 0x67e253819e8087 0x1e7a126c24b045d) (w 0x119c0a342518a16 0x96e263856284ab 0x522133c50307f5 0x6f406184c7084a))))))))) (q (q (q (q (q (q (q (q (w 0x2122061c25106ce 0x94402f4269895a 0x9ae128837e80bf 0x522136c2510e95) (w 0x944329414984a2 0x9c6128846284df 0x5a139c2511165 0x944006401784a2)) (q (w 0x9d6128895e801b 0x292213cc25107c1 0x94455e428384a2 0x6b612881ac850b) (w 0x26ca143c25115bd 0x94402e428d84a2 0x63e128818e80bb 0x34a02cc25100b1))) (q (q (w 0x94406840d384a2 0x4ae128812a81a3 0x8c20dac2510369 0xa3413a423184a2) (w 0x9461b7837906e6 0x9d63c285af0eed 0x452147c6690389 0x23da148c19b09ea)) (q (w 0xa0c47b4293808e 0xa66251805e852b 0x66a048c0910019 0x340e281fb0c3a) (w 0x17ba048c1c90122 0x1ca40be88bd01c2 0xd9c04e86ad03a2 0x1c3c0fa814d122a)))) (q (q (q (w 0x4f4092840709ae 0x4a401b813b027e 0x4fc19f83410122 0x8e414281d28123) (w 0x43c00e413d8482 0x1a9c0e3827d065a 0x1e6401b87710f7e 0x1ee43748171015a)) (q (w 0x40441e401d84ea 0x5ec3784101820e 0x2fe05f86b30d2e 0x4fe37988b10d69) (w 0xeb40a6c8cb04e1 0x61c3dc87710412 0x1ba434a818b0312 0x22410441c78f0e))) (q (q (w 0x5a40b581930202 0x5c419e813b0ee2 0x17c104408987e2 0x17e0bf817b0f72) (w 0x11c0e380890e0a 0x17c34a417b8f0e 0x82202fc7870e0a 0x61c24e8771007a)) (q (w 0x22437481c70312 0xf60b8817b00be 0x4dc00981391079 0x22608880e88027) (w 0x11b404e81af0899 0x89408f413781e6 0x35c23381b10fd2 0x5ee13a85d281af))))) (q (q (q (q (w 0x42a048c091041d 0x764365417f81c2 0x71e01b85b28363 0x1372068c3ff01a1) (w 0xa7414b8725031e 0x1dc401f8079016a 0xe4c0c181850d4e 0x76638281710f72)) (q (w 0x9ac0ec84671175 0x5c43c3883d06ee 0x27402f86c700fa 0x1dc44e080d283b3) (w 0xe4c0c181850d4e 0x6bc22684670f72 0x1c140b881d901a7 0x60e04e805f0d8e))) (q (q (w 0x1b1c382817101a5 0x209a069c09d00be 0x1ee41c981850b76 0x34c41e803108ce) (w 0x17c36387ab0306 0x1c92069c705013a 0x27402c4183862a 0xd0419f872503d2)) (q (w 0x1e1c2e0886b027a 0x93c39240598122 0x1a9c02c83090626 0x60436387b90122) (w 0x5c40be8185000e 0x16601b877102be 0x7a0ecc2910eb1 0xf6c3998003010e)))) (q (q (q (w 0x18943ec816300f6 0xcbc392825306a2 0xbcc01b8771059a 0x334092819b0432) (w 0x5b2001c4af0eb2 0x22942d08981003a 0xbc09d82f3006e 0x50441e82010e66)) (q (w 0x66c0948493019a 0x741668724803b 0x66c10c80030e0a 0x7fa001c4af0eb2) (w 0x1c9410c892f03f2 0x760e284cd059a 0x3340a181410095 0x7445280f70336))) (q (q (w 0x76200ec1c5006e 0x133401b88a501fa 0x25207ec759038a 0x4a43c381270476) (w 0x5fc00f4095899a 0x1c9410c809d0336 0x3f404a8733059a 0xdc3b8801d0e0a)) (q (w 0x763ac81c505e6 0x1e6403680930fa1 0xdc3b88129015a 0x1022036c759003a) (w 0xa3c092889100f6 0x1ccc2a5823d1356 0x4a401b815f00da 0x1b600e82f30eb2)))))) (q (q (q (q (q (w 0x1f440d483bd0fe9 0x7c48b873302da 0x20f42538201005e 0xc0f781410f72) (w 0x124c38e819b019a 0x71400e806d0e0a 0xdc3b887590252 0x122c25a400385e6)) (q (w 0x2d41f281a90f72 0x204431401d8172 0x7bc00e86a704fa 0xf6c0cd87330226) (w 0x29401781050f32 0x4a42498141107a 0x24410780370ee2 0x7c0438732803b))) (q (q (w 0x58c03d809d07b6 0x1f64417801d0e0a 0xd440b786250c56 0x83c12c8253024a) (w 0x95c01b87710472 0x58c052887e803b 0xbcc1a886250fb2 0x1ccc01b87710382)) (q (w 0x1b40b780e880db 0x93c12c8b39024a 0x4a40f381e10682 0x7ac08a406d806e) (w 0x17040fe872505aa 0xb340c140958252 0xf743cc40a58006 0x182c2f485e1010e)))) (q (q (q (w 0xd2c3538091045a 0x3840f1821d000a 0x2540f7820d11be 0x2942e081c905da) (w 0xdc3b8812900da 0x7a002c3310e66 0xf6c074406d813a 0x1f64312835304ee)) (q (w 0x49441e816100c6 0x384109820f0192 0x1dc409481c905da 0x3a2002c005006e) (w 0xc2c18a8725003a 0xcc400282f30006 0x1e64256801e800b 0xd417881e4803f))) (q (q (w 0x50c0a0883d0096 0x14382819b019a 0xc2c392801d013a 0xbcc1988003062a) (w 0xd040a18b38803b 0xdc07f8105107a 0xc54392801d0252 0x1c1419880030616)) (q (w 0x8542e24003800a 0x178435380131672 0x8ec399860b168a 0x20f40a18337045a) (w 0x6e42e081c903de 0x1c1400f809d0006 0xdc3b88129000a 0x274428883c8007))))) (q (q (q (q (w 0x5c409481b90392 0x1600180590e0a 0x1b1c4dc81970f71 0x1da403280f71672) (w 0x1e1c19b80cd059a 0x1c1401b87710252 0x16002800300b2 0x4143638a2f0f71)) (q (w 0x20f40c48191005e 0x4ec0a181410dd2 0xc02c8705000a 0x1cca001c0370ee2) (w 0x6b43604005822e 0x2840c2817d0f66 0x1dac380878100d6 0x1c140c287708027))) (q (q (w 0x7e2d78718803b 0x217457584670219 0xfc0344059813a 0x28fc0a8406b81f6) (w 0x16bc19e86da812b 0x62c04e803d07e2 0x274113403d8162 0xf416c40a181aa)) (q (w 0x22d438d40a5867a 0x27419889ed145a 0x1a7c16c80b5848e 0x5c405286dd030e) (w 0x1c6201ec03d0162 0xfc412389ed0b5a 0x50c1f840b982e2 0xf405c88c50193)))) (q (q (q (w 0x2e60f887b0807b 0x35635381870dd1 0xcf406a85af0485 0xf6058803d07e2) (w 0xa64007801900b1 0x6601e8037014a 0x16604e814d0985 0x5cc02f85af0db5)) (q (w 0x2c404e801912f6 0x16bc2bd4019807a 0x2c401e801900be 0xb244c84019813a) (w 0x119c26180470186 0x5c400c803d813a 0x29607d88e280bf 0x3b450c81790f59))) (q (q (w 0x21b43f3844c8187 0xcec52d40d5813a 0x17c00c831f0186 0x5c418640ed8a62) (w 0x237450c40fd81da 0x3b607680fd02e2 0x30a07ec05f05b1 0x5e402940c380e2)) (q (w 0x3b6076853101fa 0x64076833b0185 0x296a061c05f0a62 0x14c402982d902f2) (w 0x14e061833900be 0x3ec0c780430019 0x14c298803a8087 0x3ec022403b80be))))))) (q (q (q (q (q (q (w 0xc7c521404588d6 0x5e0628017137e 0x20f40ed85af01d5 0x54200bc063002e) (w 0x160a029c1d703aa 0xcec0a5405f90f6 0x1fc4031800b068a 0x10a061c09d0e9a)) (q (w 0x1fc400580c302a6 0x10e07c807d013a 0x21743f880170e99 0xec021809d01f2) (w 0x5d200bc1710032 0x33c097846d00aa 0x10c00b81dd035e 0x1fc40b8874d00c6))) (q (q (w 0x6401d80f910ba 0x13c4c74017813a 0xb4c08f811b08d6 0x5c43a6809d1086) (w 0xc640f1803b01f2 0x55200bc0170032 0xd640cc4019813a 0x10e00b808d0052)) (q (w 0x41c0b480250032 0x10a00cc171013a 0x5c400c806908ce 0x2740b68025020e) (w 0x27f200cc10702e2 0x5a40ca813b090a 0x5c0b8809d048e 0x1b4a012c019020e)))) (q (q (q (w 0x10e40c8697030e 0x1082027c171048d 0x2c401282a50326 0x6602780170032) (w 0x2f410f82530019 0x341c4887c804b 0x3c03c807704d6 0xc601880b6809f)) (q (w 0x1560b8809d1219 0xf8c26483770519 0x5c0b8809d00aa 0xc202ac019001e) (w 0x2fc264828d0082 0x5c404e80550ac6 0xc600c800f002e 0x5c0b8809d04b5))) (q (q (w 0x56c02240418032 0x11600784c9051a 0x48c08e80db009d 0x1141f1803f00d6) (w 0x5c4018804101f6 0x352018c019002e 0x20ac0b380fb007e 0x2c00b81710062)) (q (w 0xe6c3d740318032 0x29c11580a48083 0x8d4150800d01b2 0xfc05e846d01f6) (w 0x3c136807902e2 0xc423383e302ba 0x2a0a006c0170032 0x23c05e82a7004a))))) (q (q (q (q (w 0x57403c8171016e 0x814307402587c6 0x140c0f889fd04c6 0x224020404580f6) (w 0x4c0128557008a 0x11b401c809d001a 0x23c39980bd04ee 0x1e40b8803f016e)) (q (w 0xf8c0ae800f04da 0x640188467002e 0x20ac14c80be801b 0x5c00685630027) (w 0x130a006c019001e 0xf8c0b38467051a 0x5c0b8809d017e 0x341d28019001e))) (q (q (w 0x158c4508282804b 0xac0138025007e 0x640078017013a 0x5c0094025801a) (w 0x86a013c019001e 0x3c04e80db0292 0x119c07d811d001a 0x3540128171004e)) (q (w 0x5c401380fb08ce 0x23fa005c0250016 0x3ec00480d30b5e 0x5c00c800b0ac6) (w 0x2e00e87b88013 0x9c4006c2310435 0x64c4f7400f813a 0x1d6c34c885d048a)))) (q (q (q (w 0x5c04e8367002a 0x10c05840198012 0x77c194401d802e 0x107408f80490722) (w 0xa0c4a384290146 0x5c405d8009002e 0x3e404e84670896 0x5c404e8467098e)) (q (w 0x9e00a8298804b 0x3cc3f480d700a1 0xae233800902e2 0x135c00d81810e1d) (w 0xe604e89508063 0x1d201fc13f0025 0x16bc005404181e6 0x131a005c01711fe))) (q (q (w 0x2bac0b888650506 0x302021c467013a 0x2bac02184d7036a 0x119c0048017013a) (w 0xac26340438016 0x119c02181670062 0x2400b8171013a 0x2c00b803f0016)) (q (w 0x2c08780128057 0x4e00b802b002a 0x1c00580270055 0x119c0064007802e) (w 0x2c40038167013a 0xac00a800b0026 0xf9a003c01702e2 0x1ccc4f68133028a)))))) (q (q (q (q (q (w 0x3840b5807b025a 0xfc40b481090aae 0x64c0038171013a 0x19407c80b113fa) (w 0x5ac0b484fd00ce 0x5c04e8143118a 0x1c096873302e2 0x1ffc35e400b87e2)) (q (w 0x77c0ed81dd0326 0x4b400c801b013e 0xfc400389ed0e1e 0x36004801702e2) (w 0x278a009c025000d 0x12140cf81010b5e 0x2c387800d0026 0x5c44f68009002e))) (q (q (w 0x18e2005c3f1000e 0x2c003800d008e 0x74128800e801b 0x50c462816901f2) (w 0x274005800d002a 0x2e0b883f1000e 0x67c0f982210b55 0x27b400582690e1e)) (q (w 0x5c0b883f1000e 0x4c0c6400d8012 0x1c3c00684850c8e 0x2400b800b04d2) (w 0x5c41f8800713da 0x2d40d881688017 0x274045802901f2 0x1c004801702e2)))) (q (q (q (w 0x8da004c00b07e2 0x16c0ca80a1032e 0x1c005800906b2 0x1e0b8801707e2) (w 0x1972004c1df00a5 0x235a005c36102f6 0x1282006c4d909b6 0x130c45d800f084a)) (q (w 0x2bac0708203089a 0x6bc086400f813a 0x4e04e84510892 0x3a00ac1b308e5) (w 0x73c005400f84aa 0x5e06882928017 0x1e843d48acf0f49 0x20414089ea8033))) (q (q (w 0x1b64372868b0dc6 0x7604e826e8037 0x2602012c09d0605 0x27409c4027813a) (w 0xae04e830e8053 0x6ea018c09d01dd 0x274081403f813a 0x11604e84448087)) (q (w 0x267a024c09d0195 0x2743f8404f813a 0x14e140809880a3 0x1cb202ac25d0aa5) (w 0x9740e0406584ba 0x1a612e88fa80cf 0x10a035c25d0cfd 0x974055404384ba))))) (q (q (q (q (w 0x53c3fe869e80ef 0x761c5801c80f3 0x1f604d810704f1 0x2360f680470529) (w 0x16c015802911c1 0xfc2014c171032a 0x4ec1f8402b82ee 0x23e0a083f080b7)) (q (w 0x8ba04cc33707e1 0x4a41f8409b8512 0x27e19d83f0813b 0xfc2050c34107e1) (w 0x20341f840a3942e 0x29e0cd83f0814b 0xfc2033c06707e1 0x7941f840ab838a))) (q (q (w 0x2de2e083f0816b 0xfc2018c03107e1 0x1ac1f840bb86b2 0x17602e83f080d7) (w 0xfc205ec49307e1 0x1b41f840bf842a 0x30606683f080db 0xfc2061c2890b9d)) (q (w 0xd41f8402f805e 0x3160fb83f0806b 0xfc2065c2890499 0x2441f840cd84d2) (w 0x33e09e83f08123 0x3a2001c00307e1 0xa40454005800a 0x34611485148053)))) (q (q (q (w 0x32a069c985047d 0xe5a065c24b0b9a 0x1dac3ae87610396 0x15602a811481ab) (w 0xb94416802913f9 0x69c123402982e2 0x1d74180876681af 0x4a06cc6f10e6a)) (q (w 0x1aca06dc9430f86 0x49406040d981b2 0x144d4816301c2 0x1b4002808700da) (w 0x140118afa81db 0x30c000809a81df 0x17542fd82e30c0e 0x221c2f985e90492))) (q (q (w 0x51c17b845d03e2 0x27cc3b380d905fa 0x1d8c39a875d0d66 0x1410b86f10e1a) (w 0x14098810a8003 0x146408880011406 0xbe4058409b92f6 0x444000809b0aae)) (q (w 0x1d7a000c0070a32 0x19240498a0b0b7a 0x1bc43b080ed0fb2 0x158c000800300da) (w 0x99411680908137 0x78c0f081ef0696 0x30e0028067016e 0x1f6430886250eda)))))))) (q (q (q (q (q (q (w 0x1b404380ed0bea 0x14e206cc111000a 0x140498a0b0166 0x182a059c6f900da) (w 0xd2c13f8091045a 0x78c0f081ef0e02 0xbcc03380b70126 0x158c04d80d90166)) (q (w 0x19e0008111000a 0x26e0008a0f0005 0x30c17988071415 0x17d43ec86110c4a) (w 0x1b4002808701da 0xb4088809b12f6 0x3a4003800100ce 0x9cc47b80948003))) (q (q (w 0x28fc05f81bf008e 0x155a016c09d022a 0x38401180b106aa 0x16da033c27f000e) (w 0x14496809900f6 0x28042d18556812b 0x26e02d848b0162 0x1c03f82070129)) (q (w 0x144fe8a0b04fe 0x19c04d80010222 0x44450589fd000a 0x812033ca030002) (w 0x27d43d787b70fc6 0x2cd203fc0050e7a 0x2c42da80610ff2 0x20bc088807f086e)))) (q (q (q (w 0x282c40386270c56 0x13a400289fd000e 0x22402a406180ce 0x1560548061000a) (w 0x8b42c3815904c1 0x2f42958a7b0a4e 0x21bc103819d0ab6 0x18a406980490fe6)) (q (w 0x9fc47b80c70c4a 0x282c04680471252 0x4444fe80b108ca 0x400280550126) (w 0x2a2a024c557000e 0x2c00c84eb0b5e 0x1fd407180e700ae 0x8c21b835504be))) (q (q (w 0x201c31287f30cbe 0x44428c8a0b04fe 0x2c40498217000a 0x1c02484e913fa) (w 0x27fa005c0e90aae 0x16c179848b0a72 0x42450580c105da 0xc036809d000a)) (q (w 0x6600589fd0002 0x64045805b0051 0x9200cc00b0002 0xd405a81c30b3e) (w 0xbb404781d10096 0x314084806b014e 0x24c012c09d000a 0x6600580190002))))) (q (q (q (q (w 0xbcc3fa85af09d9 0x29c17683d503de 0x140848a0b0086 0x940018111013a) (w 0x6400589fd0002 0x64016800a8003 0xc00380008007 0x4a000c0e91342)) (q (w 0x264143848f00e6 0x8b4298809f036e 0x55c2f4827705e6 0x8c501808701de) (w 0x8440028111006e 0xfa001c0e50002 0xdc001800b840e 0x10bc50040038002))) (q (q (w 0x39400184551406 0x24c4bd8a0b000a 0x401b85570162 0x280c019820a8007) (w 0x4e00280e50046 0xdc08880030162 0x13437c40198002 0x1aac37a86fd0e06)) (q (w 0x24c50581110032 0x401b85570006 0x10ac05c85e88007 0x8b44bd8557001e) (w 0x36c4c1848f0132 0x2c023808d008a 0x14088803708ca 0xe00080930006)))) (q (q (q (w 0x155c01b801312f5 0x401b80b10006 0xe05680e90222 0x9dc140894d0411) (w 0x201404180ca8017 0xbdc005855b04c6 0x340e682f305fa 0x188443782e305c2)) (q (w 0xe5c32a864f0bb6 0x20407a400b87d6 0x8400f8724801b 0x27c06b893f124a) (w 0x1d40068209034e 0x122c500800b01c2 0x10dc50180b10046 0x14c401b80051416))) (q (q (w 0x152428c80890006 0x3a40008093022a 0xbfc22d86788017 0x2c42458a010a06) (w 0x24c50584370416 0x2c08880010a62 0x2684111400b81d2 0xf94029400f8002)) (q (w 0x1644a285030412 0x11c5018a0b0416 0x24f404984370046 0x4440d58037000a) (w 0x2c074800f0002 0x25c32d40038006 0x155a005c3e5025e 0x1c00080370006)))))) (q (q (q (q (q (w 0xe1d580d08003 0x9fc043802310c5 0x282c4fe80051406 0x3e056811112f6) (w 0x78c0f080910695 0xafc0788069019e 0x400289d5062e 0x352009c111013a)) (q (w 0x2ac55680a106a2 0x30c17983130612 0x1f6430886250c92 0x1407680870bea) (w 0x44403683cd0002 0x3e007897b0026 0x149400e83b70e31 0x3ac05785350766))) (q (q (w 0x20f2009c53f0002 0xecc292801d076e 0x16bc39280af0a6a 0xc9429f81370026) (w 0x4e000846d00de 0x9ea007c093001d 0x31c3fa83fb05e6 0x280c0468047010e)) (q (w 0x14505827f0002 0x140118111015a 0x4c00b40198222 0x3c4fe80190222) (w 0x1dac28181348027 0xbec04387f4802f 0x282c011820b1406 0x1423380470256)))) (q (q (q (w 0x4c00781110002 0x25ec4d0855713fa 0x30c17984b8801f 0x17d43ec86110c4a) (w 0x1403680ed010e 0x1c007897b0222 0x7c400b400f81d2 0x1cd43b3876f0eba)) (q (w 0x211c3f180788027 0x1a94244800c802f 0x1d143cb86e70f52 0x20bc1cb8790801b) (w 0x6c31585030912 0x1fcc17d88070bae 0x122415740198b26 0x6439c86cf0e7e))) (q (q (w 0x342c987f300be 0x405d8a0b002e 0x4c0a784fd001e 0x2006c0050112) (w 0x21b2009c00f0bbe 0x11b40088a21073e 0x9c0d080f90176 0x196a008c0010062)) (q (w 0xc40088549019a 0x3c00081a1004e 0xd4417988228023 0x37432a85010c5a) (w 0x122c5008001096a 0x13f400780010176 0x27f400280890022 0x224008814f002f))))) (w 0x119416 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1589400),(1,131957033582729),(2,46),(3,33),(4,1116999370014802054),(5,4868367635367462570909284997054545),(6,5030631860631918078452365058506784),(7,13020692638),(8,616566683784274888872984838176),(9,113812474167441),(10,136903493353625),(11,5050914273560779835603191453057056),(16,1581237),(17,126456051392551),(19,87421443252359),(21,106664641511558),(23,12282093703),(26,13356163207),(27,1581239),(28,118760544854169),(29,12953305121),(30,123708011446425),(32,126457662873747),(39,824246703410585742),(40,106113543651481),(45,10671595675),(46,810742502202261660),(50,8264789925497070297135),(56,106114214731921),(59,75264487577453144441036847),(62,130855776542855),(66,299615645461855742691950067744),(68,231),(71,10671579283),(73,1974507),(76,11946770586),(78,1499315),(79,1581229),(81,87971601784979),(82,123705729687699),(84,241),(86,207),(96,12282183830),(100,10671579275),(102,113810192195723),(116,234),(122,279803768724034196522601160718),(136,1925351),(167,1080987069696835665),(227,74960558977053760920043654),(233,873792345753075846),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(260,1179664),(261,2031736),(264,136903694753973),(281,123709555327136),(307,299615645461855733345564278798),(325,87421443252366),(539,1884262),(581,15033663581),(664,1581213),(683,1490998),(937,106113543643278),(1004,3383583),(1041,136904768422041),(1063,932333094467477639),(1079,3481969),(1213,1294366),(1217,927828394320977935),(1232,1925327),(1258,1121496924475826326),(1278,1572928),(1280,1835104),(1281,1687630),(1285,1966192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575442 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x11b400b807d0015 0x442a4800f0002 0xfac042400b9416 0x280c21b820b0aae) (w 0x282c4fe827f1402 0x3404480050026 0x1c07489a10016 0x8ca005c0e90126)) (q (w 0x2c0d2800108ce 0xd2a006c001001e 0x7740ef809900b6 0x213c066802b03a6) (w 0x2c0d280a5001a 0xe2005c001001e 0xbc01a804f0232 0x2754064808f038e))) (q (q (w 0x27407b80c105da 0x2e000800f0016 0x1c404f802100b9 0x2c29880010016) (w 0x157425a8064801b 0x17d43ec886f0c92 0xc09080e102ca 0x208c10880df0a02)) (q (w 0x1423680411416 0xc8c00a8531029e 0x122c4bd800b0002 0x260c00585310076) (w 0x3d45054003800a 0x122c50082090046 0x3e002800b006e 0x10dc011828104cd)))) (q (q (w 0x2c01b80050412 0x53c4c18a0b0416 0x14088800d0006 0x22001c0e90126) (w 0x14403181db00ee 0x68c05180050516 0xc0058001004e 0x1ec044800e800b)) (q (w 0xc29880010ea6 0x2a400380050016 0x6f401e4003815a 0x600580010006) (w 0x43bc85af0f0d 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h61 h94 h95 h107 h109 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575442 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z960,Z2046,Z3495⟩,⟨Z310,Z1192,(R u61 Z2296 61),Z3868⟩,⟨(R u107 Z551 107),Z1406,Z2647,Z3977⟩,⟨Z785,Z1746,(R (R Z2964 u123 123) u125 125),Z4096⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1008 82),(R Z2115 u109 109),Z3579⟩,⟨Z350,Z1227,(R (R Z2380 u109 109) u126 126),Z3912⟩,⟨Z615,Z1438,(R Z2747 u125 125),Z4012⟩,⟨Z808,(R u98 Z1836 98),Z3117,(R Z4127 u109 109)⟩⟩,⟨⟨Z174,Z1069,(R u107 Z2207 107),Z3686⟩,⟨(R u1 Z420 1),Z1286,(R Z2482 u128 128),Z3936⟩,⟨Z656,(R u94 Z1534 94),(R u127 Z2837 127),Z4045⟩,⟨Z826,(R u98 Z1938 98),(R (R Z3203 u30 30) u64 64),(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1153 u31 31) u55 55),(R u107 Z2253 107),Z3787⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2901,Z4070⟩,⟨(R u82 Z906 82),Z2009,Z3395,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z964,Z2053,Z3524⟩,⟨Z328,Z1211,Z2333,Z3895⟩,⟨(R u107 Z557 107),Z1423,Z2680,Z3984⟩,⟨Z789,(R u107 Z1781 107),Z2994,(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1012 82),(R u98 Z2152 98),Z3617⟩,⟨Z384,Z1231,(R u127 (R u107 Z2425 107) 127),Z3918⟩,⟨Z620,Z1442,(R Z2752 u125 125),Z4021⟩,⟨Z812,(R u98 Z1840 98),(R (R Z3122 u123 123) u128 128),(R Z4131 u109 109)⟩⟩,⟨⟨Z184,(R u18 Z1077 18),(R (R u107 Z2217 107) u123 123),Z3758⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R Z2487 u128 128),Z3940⟩,⟨(R Z668 u109 109),(R (R u94 Z1551 94) u126 126),(R u127 Z2846 127),Z4050⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),Z3318,Z4158⟩⟩,⟨⟨(R u65 Z237 65),Z1162,(R u107 Z2257 107),Z3826⟩,⟨Z524,Z1381,(R (R Z2615 u55 55) u59 59),(R Z3960 u126 126)⟩,⟨(R Z773 u95 95),(R u98 (R u65 Z1695 65) 98),(R Z2909 u128 128),Z4074⟩,⟨(R u82 Z912 82),Z2016,Z3445,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z969,Z2057,Z3540⟩,⟨Z334,Z1215,Z2343,Z3900⟩,⟨Z596,Z1427,Z2691,Z3992⟩,⟨Z793,(R u34 Z1801 34),Z3071,Z4108⟩⟩,⟨⟨(R u65 Z127 65),Z1051,(R u98 Z2161 98),Z3632⟩,⟨Z396,Z1265,(R (R Z2456 u47 47) u64 64),Z3924⟩,⟨Z633,Z1447,Z2776,Z4030⟩,⟨Z816,Z1866,(R u63 (R u61 Z3128 61) 63),Z4136⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1109 82),(R (R u107 Z2221 107) u123 123),Z3762⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),Z2537,Z3945⟩,⟨(R u94 Z700 94),(R (R (R Z1629 u30 30) u31 31) u64 64),(R u127 Z2852 127),Z4056⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1982 u47 47) u55 55),Z3325,(R Z4164 u126 126)⟩⟩,⟨⟨Z249,(R Z1179 u95 95),Z2262,Z3831⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),Z2627,Z3966⟩,⟨Z777,(R u98 Z1732 98),(R u61 Z2919 61),(R Z4078 u126 126)⟩,⟨Z935,Z2026,Z3462,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z998 82),Z2064,Z3559⟩,⟨Z343,Z1223,Z2370,Z3905⟩,⟨Z610,Z1432,Z2700,(R Z3998 u109 109)⟩,⟨Z797,(R u98 Z1826 98),(R (R Z3096 u59 59) u64 64),(R Z4113 u126 126)⟩⟩,⟨⟨Z139,Z1058,(R u107 Z2200 107),Z3644⟩,⟨Z402,Z1277,Z2468,(R Z3930 u109 109)⟩,⟨Z646,(R u94 Z1527 94),Z2795,Z4038⟩,⟨Z820,(R Z1900 u109 109),(R u63 (R u61 Z3139 61) 63),(R Z4140 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),(R u94 (R u82 Z1120 82) 94),Z2240,Z3771⟩,⟨Z497,Z1349,(R u34 (R u18 Z2557 18) 34),Z3949⟩,⟨(R u94 Z709 94),(R u94 Z1646 94),(R (R Z2881 u55 55) u64 64),(R Z4064 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1990,Z3337,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z288,Z1184,Z2275,Z3860⟩,⟨(R u107 Z545 107),Z1400,(R Z2642 u123 123),Z3972⟩,⟨Z781,(R u98 Z1739 98),Z2958,(R Z4084 u109 109)⟩,⟨Z950,Z2041,Z3467,Z950⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z961,Z2047,Z3505⟩,⟨Z316,Z1202,(R Z2298 u47 47),Z3874⟩,⟨(R u107 Z554 107),Z1411,Z2652,Z3979⟩,⟨Z786,Z1752,Z2965,Z4098⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1009 82),(R u98 Z2145 98),Z3613⟩,⟨Z351,Z1228,(R u127 (R u107 Z2414 107) 127),Z3914⟩,⟨Z616,Z1439,(R Z2748 u125 125),(R Z4015 u126 126)⟩,⟨Z809,(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),(R Z4128 u109 109)⟩⟩,⟨⟨Z175,Z1070,(R u107 Z2209 107),Z3688⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),(R Z2484 u128 128),Z3937⟩,⟨Z658,(R u94 Z1538 94),(R u127 Z2840 127),Z4046⟩,⟨Z827,(R u98 Z1942 98),(R u127 Z3260 127),Z4154⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1154 u31 31) u55 55),(R u107 Z2254 107),Z3799⟩,⟨Z515,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2904,Z4071⟩,⟨(R u82 Z907 82),Z2010,Z3399,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z965,Z2054,Z3536⟩,⟨Z329,Z1212,Z2339,Z3896⟩,⟨(R u107 Z558 107),Z1424,Z2681,Z3986⟩,⟨Z790,(R u107 Z1790 107),Z2995,Z4105⟩⟩,⟨⟨(R u65 Z118 65),Z1021,(R u98 Z2154 98),Z3618⟩,⟨Z385,Z1235,(R u127 (R u107 Z2427 107) 127),Z3919⟩,⟨Z621,Z1443,Z2753,(R Z4024 u109 109)⟩,⟨Z813,(R u98 Z1841 98),(R u63 (R u61 Z3125 61) 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨Z185,(R u18 Z1083 18),(R u107 Z2218 107),Z3759⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),Z2488,Z3941⟩,⟨(R Z669 u109 109),(R (R u94 Z1552 94) u126 126),(R u127 Z2847 127),Z4052⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),Z3319,Z4159⟩⟩,⟨⟨(R u65 Z238 65),Z1168,(R u107 Z2258 107),Z3828⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3962⟩,⟨(R Z774 u95 95),(R u34 (R Z1729 u2 2) 34),(R Z2910 u128 128),Z4075⟩,⟨(R u82 Z914 82),Z2019,Z3449,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z970,Z2058,Z3542⟩,⟨Z335,Z1216,Z2344,Z3901⟩,⟨Z597,Z1428,Z2692,Z3993⟩,⟨Z794,(R u34 Z1802 34),Z3091,Z4109⟩⟩,⟨⟨(R u65 Z128 65),Z1052,(R u98 Z2163 98),Z3633⟩,⟨Z397,Z1268,(R (R Z2458 u47 47) u64 64),Z3925⟩,⟨Z634,(R u94 Z1478 94),Z2782,(R Z4033 u126 126)⟩,⟨Z817,Z1881,(R u63 (R u61 Z3135 61) 63),Z4137⟩⟩,⟨⟨(R Z191 u66 66),(R u94 (R u82 Z1113 82) 94),(R (R u107 Z2222 107) u123 123),Z3763⟩,⟨(R u65 Z452 65),(R u94 (R u82 Z1331 82) 94),Z2538,Z3946⟩,⟨(R u94 Z703 94),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2855,Z4058⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1983 u47 47) u55 55),Z3327,Z4165⟩⟩,⟨⟨Z261,(R Z1180 u95 95),Z2265,Z3832⟩,⟨(R u107 Z542 107),Z1394,Z2630,Z3968⟩,⟨Z778,(R u98 Z1735 98),Z2946,Z4079⟩,⟨Z941,Z2031,Z3463,Z941⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z999 82),(R u107 Z2093 107),Z3572⟩,⟨Z344,Z1224,(R (R Z2376 u109 109) u126 126),Z3906⟩,⟨Z612,Z1433,Z2710,Z4000⟩,⟨Z804,(R u98 Z1827 98),Z3111,(R Z4124 u109 109)⟩⟩,⟨⟨Z141,Z1063,(R u107 Z2201 107),Z3651⟩,⟨Z403,Z1280,Z2470,Z3931⟩,⟨Z647,(R u94 Z1528 94),(R Z2804 u126 126),(R Z4040 u109 109)⟩,⟨Z821,(R u98 Z1932 98),(R u63 (R u61 Z3140 61) 63),Z4148⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1121 82),Z2242,Z3773⟩,⟨Z498,(R Z1362 u31 31),(R u34 (R u18 Z2560 18) 34),(R Z3951 u109 109)⟩,⟨Z715,(R (R Z1657 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z4066⟩,⟨(R u82 Z901 82),Z2006,Z3339,(R u82 Z901 82)⟩⟩,⟨⟨Z300,Z1187,(R u61 Z2284 61),Z3861⟩,⟨(R u107 Z547 107),Z1401,(R Z2644 u123 123),Z3974⟩,⟨Z782,(R u98 Z1740 98),(R (R Z2959 u123 123) u125 125),Z4086⟩,⟨Z951,Z2042,Z3488,Z951⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z962,Z2051,Z3517⟩,⟨Z317,Z1208,Z2329,Z3875⟩,⟨Z555,Z1413,Z2673,(R Z3980 u126 126)⟩,⟨Z787,(R Z1770 u43 43),Z2977,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1010 82),(R u98 Z2148 98),Z3614⟩,⟨Z353,Z1229,(R u127 Z2416 127),Z3916⟩,⟨Z618,Z1440,(R Z2750 u125 125),(R Z4016 u126 126)⟩,⟨Z810,(R u98 Z1838 98),(R (R Z3119 u123 123) u128 128),(R Z4129 u109 109)⟩⟩,⟨⟨Z176,Z1072,(R u107 Z2211 107),Z3735⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R Z2485 u128 128),Z3938⟩,⟨(R Z666 u109 109),(R u94 Z1540 94),(R u127 Z2841 127),Z4048⟩,⟨Z828,(R u98 Z1943 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4156⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1155 u31 31) u55 55),(R u107 Z2255 107),Z3813⟩,⟨Z518,Z1369,(R u98 (R u82 Z2587 82) 98),Z3957⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),(R Z2906 u128 128),Z4072⟩,⟨(R u82 Z909 82),Z2011,Z3412,(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z966,Z2055,Z3538⟩,⟨Z331,Z1213,Z2341,Z3897⟩,⟨Z559,Z1425,Z2682,Z3987⟩,⟨Z791,(R u107 Z1792 107),(R Z3016 u126 126),Z4106⟩⟩,⟨⟨(R u65 Z125 65),Z1023,(R u98 Z2157 98),Z3619⟩,⟨Z388,Z1260,(R u127 Z2428 127),Z3921⟩,⟨Z622,Z1445,Z2755,Z4025⟩,⟨Z814,Z1850,(R u63 (R u61 Z3126 61) 63),Z4134⟩⟩,⟨⟨Z186,(R u82 Z1103 82),(R (R u107 Z2219 107) u123 123),Z3760⟩,⟨(R u65 Z447 65),(R u94 (R u82 Z1325 82) 94),Z2513,Z3942⟩,⟨Z671,Z1606,(R u127 Z2849 127),Z4053⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z3321,(R Z4161 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1176 u95 95),(R u107 Z2259 107),Z3829⟩,⟨(R Z536 u43 43),(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3964⟩,⟨(R Z775 u95 95),(R u98 Z1730 98),(R Z2911 u128 128),Z4076⟩,⟨(R u82 (R Z916 u66 66) 82),Z2020,Z3458,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z973 18),Z2059,Z3543⟩,⟨Z340,Z1217,Z2345,Z3902⟩,⟨Z598,Z1429,Z2696,Z3994⟩,⟨Z795,(R u34 Z1803 34),(R (R Z3092 u59 59) u64 64),Z4110⟩⟩,⟨⟨(R u65 Z129 65),Z1053,(R u107 Z2197 107),Z3639⟩,⟨Z400,Z1273,(R (R Z2459 u47 47) u64 64),Z3927⟩,⟨Z643,(R u94 Z1479 94),Z2783,Z4035⟩,⟨Z818,Z1888,(R u63 (R u61 Z3136 61) 63),Z4138⟩⟩,⟨⟨Z194,(R u82 Z1115 82),Z2223,Z3764⟩,⟨(R Z483 u2 2),(R u94 (R u82 Z1332 82) 94),Z2539,Z3947⟩,⟨Z704,(R (R Z1631 u31 31) u64 64),Z2859,Z4060⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1984 u47 47) u55 55),Z3333,(R Z4166 u126 126)⟩⟩,⟨⟨Z276,(R Z1181 u95 95),Z2266,Z3854⟩,⟨Z543,Z1395,Z2633,Z3969⟩,⟨Z779,(R u98 Z1736 98),Z2947,Z4080⟩,⟨Z948,Z2039,Z3464,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1000 82),(R u107 Z2094 107),Z3575⟩,⟨Z348,Z1225,(R (R Z2378 u109 109) u126 126),(R Z3908 u109 109)⟩,⟨Z613,Z1436,Z2733,Z4006⟩,⟨Z805,(R u98 Z1828 98),Z3112,(R Z4125 u109 109)⟩⟩,⟨⟨(R Z165 u2 2),Z1064,(R u107 Z2203 107),Z3680⟩,⟨Z405,Z1282,Z2474,Z3933⟩,⟨Z650,(R u94 Z1529 94),(R Z2805 u126 126),Z4041⟩,⟨Z822,(R u98 Z1936 98),(R u61 Z3182 61),Z4150⟩⟩,⟨⟨(R u1 Z213 1),Z1129,(R u107 Z2250 107),Z3774⟩,⟨(R Z509 u66 66),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3952⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2884 u55 55) u64 64),Z4067⟩,⟨(R u82 Z902 82),Z2007,Z3341,(R u82 Z902 82)⟩⟩,⟨⟨Z308,Z1190,Z2285,Z3864⟩,⟨(R u107 Z548 107),Z1402,(R Z2645 u123 123),Z3975⟩,⟨Z783,(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),Z4090⟩,⟨Z952,Z2044,Z3491,Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z963,Z2052,Z3521⟩,⟨Z320,Z1210,Z2332,Z3881⟩,⟨(R u107 Z556 107),Z1421,Z2678,Z3982⟩,⟨Z788,(R u107 Z1780 107),Z2978,(R Z4102 u126 126)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1011 82),(R u98 Z2151 98),Z3616⟩,⟨Z378,Z1230,(R u127 Z2418 127),(R Z3917 u126 126)⟩,⟨Z619,Z1441,(R Z2751 u125 125),Z4019⟩,⟨Z811,(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),(R Z4130 u109 109)⟩⟩,⟨⟨Z177,Z1074,(R u107 Z2214 107),Z3756⟩,⟨(R u65 Z440 65),(R u94 (R u82 Z1319 82) 94),(R Z2486 u128 128),(R Z3939 u126 126)⟩,⟨(R Z667 u109 109),(R (R u94 Z1548 94) u126 126),(R u127 Z2843 127),(R Z4049 u126 126)⟩,⟨Z829,(R u98 Z1948 98),Z3317,(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z1161,(R u107 Z2256 107),Z3823⟩,⟨Z520,Z1375,Z2594,Z3959⟩,⟨Z754,(R u98 (R u65 Z1694 65) 98),(R Z2907 u128 128),Z4073⟩,⟨(R u82 Z910 82),Z2013,Z3424,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z967,Z2056,Z3539⟩,⟨Z332,Z1214,Z2342,Z3899⟩,⟨Z565,Z1426,Z2690,Z3988⟩,⟨Z792,Z1795,(R Z3017 u126 126),Z4107⟩⟩,⟨⟨(R u65 Z126 65),Z1048,(R u98 Z2160 98),Z3620⟩,⟨Z394,Z1262,Z2435,Z3923⟩,⟨Z631,Z1446,Z2768,Z4027⟩,⟨Z815,Z1852,(R u63 (R u61 Z3127 61) 63),Z4135⟩⟩,⟨⟨(R Z188 u66 66),(R u94 (R u82 Z1107 82) 94),(R (R u107 Z2220 107) u123 123),Z3761⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),Z2525,Z3944⟩,⟨(R Z697 u30 30),(R (R (R Z1628 u30 30) u31 31) u64 64),(R u127 Z2850 127),(R Z4055 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1959,Z3324,Z4163⟩⟩,⟨⟨Z244,(R Z1177 u95 95),Z2261,Z3830⟩,⟨Z539,(R (R Z1392 u95 95) u123 123),Z2623,Z3965⟩,⟨(R Z776 u95 95),(R u98 Z1731 98),Z2912,Z4077⟩,⟨Z917,Z2021,Z3460,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z997 82),Z2060,Z3545⟩,⟨Z341,Z1222,Z2368,Z3903⟩,⟨Z608,Z1430,Z2697,(R Z3997 u109 109)⟩,⟨Z796,(R u34 Z1814 34),(R (R Z3093 u59 59) u64 64),Z4112⟩⟩,⟨⟨(R u65 Z130 65),Z1057,(R u107 Z2198 107),Z3641⟩,⟨Z401,Z1274,(R (R Z2460 u47 47) u64 64),Z3928⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),Z2789,Z4037⟩,⟨Z819,Z1894,(R u63 (R u61 Z3138 61) 63),Z4139⟩⟩,⟨⟨(R u1 Z206 1),(R u94 (R u82 Z1119 82) 94),Z2235,Z3765⟩,⟨Z486,Z1341,(R u34 (R u18 Z2551 18) 34),Z3948⟩,⟨(R u94 Z707 94),(R u94 Z1643 94),(R (R Z2880 u55 55) u64 64),Z4061⟩,⟨(R u82 (R u65 Z866 65) 82),Z1988,Z3335,(R Z4167 u126 126)⟩⟩,⟨⟨Z287,Z1182,Z2267,Z3858⟩,⟨Z544,Z1397,(R Z2641 u123 123),(R Z3971 u109 109)⟩,⟨Z780,(R u98 Z1737 98),Z2948,(R Z4083 u109 109)⟩,⟨Z949,Z2040,Z3465,Z949⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1007 82),(R u107 Z2106 107),Z3578⟩,⟨Z349,Z1226,(R (R Z2379 u109 109) u126 126),Z3909⟩,⟨Z614,Z1437,Z2739,Z4010⟩,⟨Z807,(R u98 Z1829 98),Z3113,(R Z4126 u109 109)⟩⟩,⟨⟨Z172,Z1065,(R u107 Z2205 107),Z3684⟩,⟨(R u1 Z417 1),Z1285,Z2479,Z3935⟩,⟨Z652,(R u94 Z1532 94),(R u127 Z2834 127),Z4044⟩,⟨Z823,(R u98 Z1937 98),(R u61 Z3185 61),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1151 u31 31) u55 55),(R u107 Z2252 107),Z3784⟩,⟨(R Z510 u66 66),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3953⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),Z2891,(R Z4069 u109 109)⟩,⟨(R u82 Z903 82),Z2008,Z3359,(R u82 Z903 82)⟩⟩,⟨⟨Z309,Z1191,(R u61 Z2286 61),Z3866⟩,⟨Z550,Z1404,(R Z2646 u123 123),Z3976⟩,⟨Z784,(R u98 (R Z1745 u66 66) 98),(R (R Z2961 u123 123) u125 125),Z4092⟩,⟨Z953,Z2045,Z3493,Z953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
