import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342563) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 5436448781) (lf 991287)) (node (node (lf 927837190414786694) (lf 138551351017536) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849705) (lf 16443416787) (lf 3309861)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 94300641405253634983526424) (lf 123709890928797) (lf 3309923)) (node (lf 123708011454623) (lf 869298094524989600) (lf 1630362445917470762) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 11677769774) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 1504245711217672206) (lf 1711436585663037500)) (node (node (lf 1812127763) (lf 16241942642) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 66526963769429) (lf 3473717)) (node (lf 103914386137229) (lf 103916399648939) (lf 1585320401323032608) (lf 3539313)) (node (lf 1859747) (lf 1876169) (lf 110016824881924623227781164) (lf 13087506460))) (node (node (node (lf 1812045835) (lf 15369420854) (lf 1812045835) (lf 1812045835)) (lf 15906349229) (lf 123709085573325) (lf 3162371)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 12765561280206010400794) (lf 3178821)) (node (lf 10738720910) (lf 68723839311917) (lf 893029) (lf 3383707)) (node (lf 88859811120682653817520134) (lf 8486430125394151096454) (lf 1657386792259289136) (lf 105563719991326))) (node (node (node (lf 43432789794827) (lf 128655343566906) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 1728595) (lf 3277079)) (node (node (lf 1269787) (lf 15436914790) (lf 1269787) (lf 1269787)) (lf 101167352135846) (lf 68725718605853) (lf 3293529)) (node (lf 35736342732817) (lf 9298023808194401697964) (lf 127008761233574) (lf 131951059927056)) (node (lf 3825606697) (lf 14564270217) (lf 134156727763122) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 15906480331) (lf 1684412238985478198)) (node (node (lf 82209907429036952849072136) (lf 14631329882) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030833297) (lf 14564368533) (lf 3309863)) (node (node (lf 119859250954395) (lf 16241328242) (lf 119859250954395) (lf 119859250954395)) (lf 106115288719513) (lf 139103053717661) (lf 3359083)) (node (lf 106113677893777) (lf 680003) (lf 129207851638955) (lf 128653061865496))) (node (node (node (lf 891803995215036551) (lf 131953073193006) (lf 891803995215036551) (lf 891803995215036551)) (lf 3288702989) (lf 114363102445710) (lf 16980549853)) (node (node (lf 5570256915) (lf 16913031292) (lf 5570256915) (lf 5570256915)) (lf 1089973376486105250) (lf 66526963769369) (lf 3473723)) (node (lf 8117288054694580748428) (lf 103366643826842) (lf 15101304993) (lf 3342711)) (node (lf 10773348927599370633250) (lf 1026937276964864194) (lf 139104127639757) (lf 15369207836))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349391) (lf 132505178595529) (lf 3260675)) (node (node (lf 101715094446217) (lf 131956025983066) (lf 101715094446217) (lf 101715094446217)) (lf 12416622741) (lf 121510733439179) (lf 3342661)) (node (lf 18144022470673) (lf 106115557187757) (lf 1941733) (lf 10939924496)) (node (lf 100616656707719) (lf 4899528713) (lf 16175145137) (lf 119857371365406))) (node (node (node (lf 87420906365063) (lf 138550948364346) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688745) (lf 133605361361107) (lf 3490077)) (node (node (lf 50029859676187) (lf 16241279077) (lf 50029859676187) (lf 50029859676187)) (lf 12349530278) (lf 53332555702301) (lf 3490139)) (node (lf 53328528744465) (lf 35738222010417) (lf 66528037642281) (lf 85772107743256)) (node (lf 11879653543) (lf 58829979639883) (lf 68727329415253) (lf 12886237248)))) (node (node (node (node (lf 1543577607) (lf 100067235512366) (lf 1543577607) (lf 1543577607)) (lf 129204361732267) (lf 14027432077) (lf 8121032793)) (node (node (lf 6493974569610265067656) (lf 1876163) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 14564352199) (lf 3309867)) (node (lf 85837127663781805736280076) (lf 864792845495992488) (lf 9298167940976811344028) (lf 3539307)) (node (lf 8265006124671490523280) (lf 1728707) (lf 1062978719843958954) (lf 138548666662936))) (node (node (node (lf 110510650499207) (lf 102266795671606) (lf 110510650499207) (lf 110510650499207)) (lf 11879686315) (lf 53331750412361) (lf 1139544861982818492)) (node (node (lf 116560313385109) (lf 15369617486) (lf 116560313385109) (lf 116560313385109)) (lf 7852171315) (lf 15101272265) (lf 3350935)) (node (lf 1302559) (lf 35738222026805) (lf 1859683) (lf 3187075)) (node (lf 1417385) (lf 127007486189767) (lf 9298240007368016167116) (lf 133051376877596))) (node (node (node (lf 112161729937549) (lf 12482797626) (lf 112161729937549) (lf 112161729937549)) (lf 1360112928808026126) (lf 123709085556881) (lf 3449251)) (node (node (lf 119309428072601) (lf 15369764960) (lf 119309428072601) (lf 119309428072601)) (lf 9002857885867424759956) (lf 120960977551514) (lf 3359055)) (node (lf 35736342749209) (lf 103916399599773) (lf 7047274535) (lf 105562780467216)) (node (lf 127005338427527) (lf 14027399367) (lf 64329148424243) (lf 126454441230366))) (node (node (node (lf 113810124972175) (lf 119859653066816) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446957) (lf 5973385299) (lf 3440927)) (node (node (lf 32437673615371) (lf 16913309820) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558553) (lf 123709890977997) (lf 3375457)) (node (lf 88521357631633) (lf 1441187618913386528) (lf 132506789404841) (lf 95667712540696)) (node (lf 12416589993) (lf 129207314784459) (lf 112434528969722038816768052) (lf 13825761358)))) (node (node (node (node (lf 2617434119) (lf 13087653934) (lf 2617434119) (lf 2617434119)) (lf 1053937981860438178) (lf 1695823) (lf 66527500640313)) (node (node (lf 7674638256168252850312) (lf 15705071722) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878470707) (lf 14497235142) (lf 3506479)) (node (lf 121506572230805) (lf 1414163272303001642) (lf 53332555800657) (lf 3375473)) (node (lf 811043) (lf 1679555) (lf 68727060930637) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 113261912113206) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685025453) (lf 62127843434513) (lf 1974497)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 4094074901) (lf 123709622395033) (lf 3473729)) (node (lf 1288047087694561294) (lf 68723570860085) (lf 8929260084949279064226) (lf 3416479)) (node (lf 1876141) (lf 15503843527) (lf 62129454063665) (lf 10940039198))) (node (node (node (lf 25840603766799) (lf 123157785346106) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 132506252353681) (lf 3383707)) (node (node (lf 972878685320454292) (lf 133055940280416) (lf 972878685320454292) (lf 972878685320454292)) (lf 3825655831) (lf 53332555817037) (lf 3539279)) (node (lf 53330676293663) (lf 106115557073053) (lf 127558852821190) (lf 119856431841296)) (node (lf 1384489) (lf 14564335817) (lf 134706483585203) (lf 10604183582))) (node (node (node (lf 113811198697607) (lf 128655746220096) (lf 113811198697607) (lf 113811198697607)) (lf 97318524526737) (lf 5973385237) (lf 3178789)) (node (node (lf 50031738707979) (lf 15436021862) (lf 50031738707979) (lf 50031738707979)) (lf 66524816023605) (lf 139103053766861) (lf 3514795)) (node (lf 106113677910169) (lf 12953559217) (lf 1080992018976014504) (lf 10201096216)) (node (lf 15637881001) (lf 1053962173263995074) (lf 1103514964915290292) (lf 1876003))))) (node (node (node (node (node (lf 155655) (lf 15704809578) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 7315628109) (lf 942183)) (node (node (lf 927837191354310790) (lf 13825065027) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783057) (lf 14295916693) (lf 3326245)) (node (node (lf 120409073901723) (lf 133057014022256) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719541) (lf 139103322218701) (lf 3342691)) (node (lf 88521223381137) (lf 1597507) (lf 1630362445917274154) (lf 10201374744))) (node (node (node (lf 11208351879) (lf 15369355310) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 113813078204559) (lf 1711436585662906428)) (node (node (lf 3422740499) (lf 983107) (lf 3422740499) (lf 3422740499)) (lf 133603213631667) (lf 53332287332377) (lf 3211577)) (node (lf 121506572181645) (lf 103916399583387) (lf 1585320401054597152) (lf 3309941)) (node (lf 434211) (lf 1745101) (lf 139104396091627) (lf 113260167282716))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 132505178595533) (lf 3187075)) (node (node (lf 31337759301653) (lf 15369715802) (lf 31337759301653) (lf 31337759301653)) (lf 12148170901) (lf 1558296054712647706) (lf 3195205)) (node (lf 10671571086) (lf 68723839311901) (lf 958565) (lf 83572547584016)) (node (lf 100617059377319) (lf 1646665) (lf 16175177961) (lf 10603749406))) (node (node (node (lf 25840603750407) (lf 131953878499386) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622125) (lf 12470512450370236071954) (lf 3522841)) (node (node (lf 17044376608787) (lf 15704342629) (lf 17044376608787) (lf 17044376608787)) (lf 101167352135846) (lf 68725987057749) (lf 3359067)) (node (lf 53328528777233) (lf 9298010295745849426076) (lf 1908841) (lf 133050571571216)) (node (lf 7046832169) (lf 15638012041) (lf 133605831098546) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 983075) (lf 1597575) (lf 1597575)) (lf 90068884478223274941366282) (lf 13758980237) (lf 8121131113)) (node (node (lf 114908697059465) (lf 15033172035) (lf 114908697059465) (lf 114908697059465)) (lf 106114751733905) (lf 16443482325) (lf 3326247)) (node (node (lf 119859250970779) (lf 138554706460786) (lf 119859250970779) (lf 119859250970779)) (lf 101717107875993) (lf 139103053652125) (lf 3391851)) (node (lf 123705863938193) (lf 811075) (lf 129758144512202) (lf 131951596797976))) (node (node (node (lf 9740205152083120300038) (lf 133052584837166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315267629) (lf 113813011087502) (lf 16980549821)) (node (node (lf 5570453523) (lf 119860592590926) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 12691900403601361141784) (lf 3506491)) (node (lf 8117414157133615939732) (lf 103366643761306) (lf 15101272273) (lf 3375481)) (node (lf 1384611) (lf 1630279) (lf 139104127639725) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 12214796342) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 114912858284177) (lf 3293443)) (node (node (lf 119307280490633) (lf 133055537627226) (lf 119307280490633) (lf 119307280490633)) (lf 16443187381) (lf 120410684874907) (lf 3162439)) (node (lf 35736342749213) (lf 106115557187741) (lf 2007269) (lf 95667175669776)) (node (lf 127005875314855) (lf 5973352521) (lf 16174948529) (lf 123155906297886))) (node (node (node (lf 96216999387271) (lf 12885450816) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 16309248211) (lf 3522845)) (node (node (lf 50031738724379) (lf 16242221170) (lf 50031738724379) (lf 50031738724379)) (lf 12282380454) (lf 68725987057693) (lf 3539291)) (node (lf 53330676293657) (lf 35737953509409) (lf 108807456308923179341512744) (lf 86871619387416)) (node (lf 12416524455) (lf 58829174300683) (lf 68727329415221) (lf 1335363)))) (node (node (node (node (lf 1543626759) (lf 102266258800686) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 15906611405) (lf 8121032761)) (node (node (lf 7674566190327676371080) (lf 15435874371) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827363070096) (lf 14497235142) (lf 3359023)) (node (lf 121506840682651) (lf 864792845361676440) (lf 9298167940976811278492) (lf 3244397)) (node (lf 319523) (lf 1859779) (lf 129207784521898) (lf 86871887822876))) (node (node (node (lf 110511187370119) (lf 105565330604086) (lf 110511187370119) (lf 110511187370119)) (lf 12684992683) (lf 62127843434569) (lf 2072817)) (node (node (lf 116560313417877) (lf 126457662455886) (lf 116560313417877) (lf 116560313417877)) (lf 4094107701) (lf 15101272217) (lf 3375425)) (node (lf 17044242358287) (lf 35738222026797) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 1482921) (lf 113812943986823) (lf 9298240007368016167084) (lf 10469965852))) (node (node (node (lf 112161730035853) (lf 13087752250) (lf 112161730035853) (lf 112161730035853)) (lf 97318524510375) (lf 132505178579089) (lf 3482023)) (node (node (lf 119309428007049) (lf 126458870415456) (lf 119309428007049) (lf 119309428007049)) (lf 1499191) (lf 120410617757850) (lf 3408207)) (node (lf 53328528793625) (lf 139100906021037) (lf 6912794663) (lf 9664225296)) (node (lf 127005875298439) (lf 14564270279) (lf 7718330451) (lf 128653464518686))) (node (node (node (lf 113811198713999) (lf 123158187999296) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 7852433491) (lf 3473695)) (node (node (lf 50029859659787) (lf 128658296356966) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023607) (lf 123709890977949) (lf 3408225)) (node (lf 106113677910173) (lf 1441187618644951072) (lf 128108608430249) (lf 100065759117336)) (node (lf 11879653513) (lf 129207314800843) (lf 139104664576213) (lf 14630469667)))) (node (node (node (node (lf 4764917767) (lf 113261375242286) (lf 4764917767) (lf 4764917767)) (lf 1053944578930204834) (lf 1504246261309063238) (lf 13872496542763149099064)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031301390908245950482) (lf 1769670) (lf 3522863)) (node (lf 121506572230797) (lf 1414163272303001626) (lf 53332555800609) (lf 3457393)) (node (lf 1368227) (lf 1745091) (lf 68727060930605) (lf 102265050841116))) (node (node (node (lf 900812294652502150) (lf 119858981978166) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 62128917192781) (lf 1974465)) (node (node (lf 30238650327059) (lf 13825409102) (lf 30238650327059) (lf 30238650327059)) (lf 7852236853) (lf 1008925627771322520) (lf 3506497)) (node (lf 88521357615247) (lf 68723570860077) (lf 8929278099347788546210) (lf 3473789)) (node (lf 1876149) (lf 13893165191) (lf 1657386792527921232) (lf 95668115193886))) (node (node (node (lf 43432789811215) (lf 12483076154) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 8855446076609906966728) (lf 3178761)) (node (node (lf 972878684850651272) (lf 15033368672) (lf 972878684850651272) (lf 972878684850651272)) (lf 3691405335) (lf 68725987057755) (lf 3162451)) (node (lf 18143888220177) (lf 139101174472861) (lf 127558852821158) (lf 123154966773776)) (node (lf 3288670247) (lf 15638077641) (lf 133605898215603) (lf 138549069316126))) (node (node (node (lf 113811198828687) (lf 131954281152576) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849709) (lf 7852433429) (lf 3195173)) (node (node (lf 85231410240267290920763402) (lf 138553901154406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35737953443865) (lf 121510733389981) (lf 3539297)) (node (lf 123705863954585) (lf 12953526449) (lf 1925227) (lf 13087473688)) (node (lf 8560118009301034123400) (lf 1053962173398212802) (lf 1135041811574325428) (lf 1876131))))) (node (node (node (node (node (lf 155659) (lf 16107462768) (lf 155659) (lf 155659)) (lf 58827831894059) (lf 14027432139) (lf 942135)) (node (node (lf 1187857) (lf 13826023502) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 14832836821) (lf 3162407)) (node (node (lf 102265185861787) (lf 16107110512) (lf 102265185861787) (lf 102265185861787)) (lf 101717107974297) (lf 123709890863261) (lf 3309929)) (node (lf 106113677893785) (lf 581699) (lf 1630361895557480490) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 126455514972206) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 114363102478534) (lf 1711436585126035516)) (node (node (lf 5570224147) (lf 1597560) (lf 5570224147) (lf 5570224147)) (lf 837769598330101922) (lf 66526963769417) (lf 3359035)) (node (lf 121508719730837) (lf 102816351084699) (lf 12986944727638820388896) (lf 3342709)) (node (lf 434217) (lf 1876173) (lf 132507057873101) (lf 119857237147676))) (node (node (node (lf 2885902347) (lf 128655075131446) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 114912858316945) (lf 3195139)) (node (node (lf 84628054252200188107194376) (lf 126458467762266) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16443154611) (lf 1558296054712582170) (lf 3227973)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 1876195) (lf 85771570872336)) (node (lf 96218610196615) (lf 5973286983) (lf 16175177905) (lf 13087522846))) (node (node (node (lf 43432789794823) (lf 133053390143546) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688749) (lf 14698586323) (lf 3244315)) (node (node (lf 17044376608779) (lf 15705350250) (lf 17044376608779) (lf 17044376608779)) (lf 12349530290) (lf 53332555767837) (lf 3391835)) (node (lf 53330676293661) (lf 9298023808193998979228) (lf 66528037642343) (lf 9664659472)) (node (lf 3825541129) (lf 8560262142083443769480) (lf 2007157) (lf 12482723875)))) (node (node (node (node (lf 13020446854) (lf 1335416) (lf 13020446854) (lf 13020446854)) (lf 90068884532266470469812234) (lf 14832771277) (lf 8121131097)) (node (node (lf 114910844559503) (lf 15033983072) (lf 114910844559503) (lf 114910844559503)) (lf 132503030800529) (lf 14832803989) (lf 3162411)) (node (node (lf 1286173) (lf 16912449656) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 9298167940976811344076) (lf 3457387)) (node (lf 106113677861009) (lf 1630403) (lf 129758144512170) (lf 133051108442136))) (node (node (node (lf 84122371432583) (lf 11677925422) (lf 84122371432583) (lf 84122371432583)) (lf 4094009357) (lf 1712209) (lf 16980484317)) (node (node (lf 99516339658901) (lf 123159127523406) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 15101272277) (lf 3522875)) (node (lf 8117414157133615939724) (lf 102816283967642) (lf 15101272225) (lf 3424633)) (node (lf 1417379) (lf 12027736542807803314182) (lf 130307900154029) (lf 128653330300956))) (node (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899417102) (lf 123709085573265) (lf 3326211)) (node (node (lf 119309428007061) (lf 14630715482) (lf 119309428007061) (lf 119309428007061)) (lf 12685058197) (lf 120960977617098) (lf 3211591)) (node (lf 53328528793629) (lf 103916399665309) (lf 1892455) (lf 100065222246416)) (node (lf 100617059360903) (lf 7047094345) (lf 1085497268139327664) (lf 10604027934))) (node (node (node (lf 113809185431687) (lf 13087801408) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446959) (lf 1089990970819895490) (lf 3359007)) (node (node (lf 32437673615379) (lf 983141) (lf 32437673615379) (lf 32437673615379)) (lf 1515577) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 53330676293649) (lf 1441187618913452080) (lf 108807751456828358694338600) (lf 10200834072)) (node (lf 11342766217) (lf 120410416455883) (lf 68727597867093) (lf 1597603)))) (node (node (node (node (lf 2617368583) (lf 105564793733166) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 14832738445) (lf 8120901689)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 14497235142) (lf 3408175)) (node (lf 86322065875085) (lf 1531963) (lf 9298154428528259072156) (lf 3309933)) (node (lf 352291) (lf 696393) (lf 1941613) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 11611234445) (lf 62128917192783) (lf 2072801)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 3825639445) (lf 14564270233) (lf 3408193)) (node (lf 1288047087694594070) (lf 35738222026781) (lf 133606435250403) (lf 3375485)) (node (lf 1876137) (lf 15503794375) (lf 9298240007367613317292) (lf 138548935098396))) (node (node (node (lf 1171471) (lf 113262180548666) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 123709085524113) (lf 3514795)) (node (node (lf 828750302635262088) (lf 128657893703776) (lf 828750302635262088) (lf 828750302635262088)) (lf 3825655859) (lf 1810525) (lf 3457359)) (node (lf 35736342749201) (lf 139100906021021) (lf 128108608643271) (lf 13087408144)) (node (lf 6715398561535624495238) (lf 15638012103) (lf 134706483716307) (lf 131951999451166))) (node (node (node (lf 96217938911367) (lf 15369502784) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446929) (lf 6241853525) (lf 3490079)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 139103053766869) (lf 3473761)) (node (lf 123705863954589) (lf 11806208974138999439392) (lf 1080992019110461640) (lf 102264782405656)) (node (lf 15637815465) (lf 981897982156300482) (lf 139104664576181) (lf 14631067738)))) (node (node (node (node (lf 9597689991) (lf 119858445107246) (lf 9597689991) (lf 9597689991)) (lf 1053944579064422562) (lf 1504246261309063182) (lf 2072701)) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 1720518) (lf 3162419)) (node (lf 121508719730843) (lf 1414163272302936090) (lf 1585320401323098192) (lf 3482023)) (node (lf 1400995) (lf 1679561) (lf 110016382146554406048989228) (lf 105563585773596))) (node (node (node (lf 900812294652559497) (lf 123157516910646) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906250925) (lf 62128917192777) (lf 1843393)) (node (node (lf 30238650327047) (lf 138552290541646) (lf 30238650327047) (lf 30238650327047)) (lf 93091568025198314593337364) (lf 1794139) (lf 3522881)) (node (lf 87971601793166) (lf 68723570860061) (lf 827491) (lf 3506557)) (node (lf 1026919682631073954) (lf 127007486173319) (lf 1657386792527921200) (lf 100066161770526))) (node (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 8855378520966094717072) (lf 3522833)) (node (node (lf 972878685320454280) (lf 138553498501216) (lf 972878685320454280) (lf 972878685320454280)) (lf 3691307031) (lf 53332555816989) (lf 3277139)) (node (lf 35736342732825) (lf 139100905971869) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 3825541159) (lf 14027399305) (lf 134156727894226) (lf 11677319203))) (node (node (node (lf 783713206245908614) (lf 133053792796736) (lf 783713206245908614) (lf 783713206245908614)) (lf 106114751783081) (lf 14564368595) (lf 3227941)) (node (node (lf 102815008792731) (lf 131957099724906) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023593) (lf 139103053766813) (lf 3162467)) (node (lf 106113677910161) (lf 12953526433) (lf 59930565173291) (lf 113259898847256)) (node (lf 1400875) (lf 1679437) (lf 991347) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 14832738507) (lf 843831)) (node (node (lf 82209907429036952849072140) (lf 14630469699) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751766673) (lf 16443449557) (lf 3211559)) (node (node (lf 119857371906203) (lf 138554572243056) (lf 119857371906203) (lf 119857371906203)) (lf 106115288719529) (lf 139103322218653) (lf 3342697)) (node (lf 123705863938201) (lf 614467) (lf 130307900137643) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 128654538260526) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 114363102478478) (lf 16980549869)) (node (node (lf 3422773267) (lf 16912449603) (lf 3422773267) (lf 3422773267)) (lf 1089971177462849698) (lf 53332287234073) (lf 3391803)) (node (lf 6936696433977169445004) (lf 103366643826858) (lf 15101305049) (lf 3252619)) (node (lf 434221) (lf 1876181) (lf 132507057873069) (lf 123155772080156))) (node (node (node (lf 5033385995) (lf 131953610063926) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 123709085573321) (lf 3227907)) (node (node (lf 119307817394325) (lf 128657491050586) (lf 119307817394325) (lf 119307817394325)) (lf 12685090997) (lf 1558295504352788506) (lf 3293509)) (node (lf 18144022470681) (lf 106115557187765) (lf 1908965) (lf 86871082516496)) (node (lf 127005338443943) (lf 7047028807) (lf 16175145169) (lf 113260301500446))) (node (node (node (lf 43433863667727) (lf 12483231802) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622121) (lf 16309199059) (lf 3391773)) (node (node (lf 32437673631771) (lf 16108003440) (lf 32437673631771) (lf 32437673631771)) (lf 101167352135846) (lf 68725987057741) (lf 3473755)) (node (lf 35736342700049) (lf 1581121) (lf 66528037642313) (lf 138548129792016)) (node (lf 7046897705) (lf 1663051) (lf 68727597867123) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 15906513101) (lf 8121131065)) (node (node (lf 114910844559501) (lf 1876035) (lf 114910844559501) (lf 114910844559501)) (lf 8855301943827497320616) (lf 9003002018649834406036) (lf 3244331)) (node (lf 85837127663781805736280084) (lf 106115288604825) (lf 8265136760400524181660) (lf 3506539)) (node (lf 123705863905425) (lf 1663171) (lf 129758144315562) (lf 10201530392))) (node (node (node (lf 92918464454791) (lf 138550143057966) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 53331750412365) (lf 139104664395965)) (node (node (lf 117108525703317) (lf 13825253454) (lf 117108525703317) (lf 117108525703317)) (lf 4094074931) (lf 14564368537) (lf 3277117)) (node (lf 8117414157133615890572) (lf 1548349) (lf 1013430876934635680) (lf 3449251)) (node (lf 1482915) (lf 13893181639) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 94568470151309) (lf 105565599039546) (lf 94568470151309) (lf 94568470151309)) (lf 1360113478899384334) (lf 132505178595473) (lf 3350935)) (node (node (lf 119307817394313) (lf 138553095848026) (lf 119307817394313) (lf 119307817394313)) (lf 16443220149) (lf 120960977617050) (lf 3342663)) (node (lf 18144022437905) (lf 139100906021045) (lf 7047274567) (lf 102264245534736)) (node (lf 127005875364007) (lf 7047159881) (lf 1990771) (lf 15369224222))) (node (node (node (lf 96217938927759) (lf 113262583201856) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688721) (lf 1744981) (lf 3408159)) (node (node (lf 50029859659795) (lf 1876088) (lf 50029859659795) (lf 50029859659795)) (lf 35737953558581) (lf 123709890978005) (lf 3318163)) (node (lf 88521357631641) (lf 1441187618913452064) (lf 132506789404873) (lf 10939990040)) (node (lf 15637749927) (lf 129206509478091) (lf 68727597867061) (lf 13825064995)))) (node (node (node (node (lf 4764852231) (lf 11677491246) (lf 4764852231) (lf 4764852231)) (lf 837765199746654370) (lf 8707854109071898132620) (lf 66528306077785)) (node (node (lf 7674638256168252850316) (lf 15704342595) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 1769682) (lf 3457327)) (node (lf 103914386186389) (lf 33539064422427) (lf 1843297) (lf 3285391)) (node (lf 417827) (lf 11953940565911115726914) (lf 68727060930667) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 15906218155) (lf 53331750412305) (lf 2072769)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 7852204085) (lf 123709622493337) (lf 3440961)) (node (lf 1288047087694594062) (lf 68723839311931) (lf 8634112179769926238370) (lf 3391869)) (node (lf 1482925) (lf 13490512007) (lf 1974385) (lf 10603487262))) (node (node (node (lf 43431850270727) (lf 119859250413626) (lf 43431850270727) (lf 43431850270727)) (lf 792729753094504590) (lf 132505178546321) (lf 3547567)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 3825655847) (lf 53332555817045) (lf 3490127)) (node (lf 53328528793617) (lf 106115557138589) (lf 127008828350631) (lf 113259361976336)) (node (lf 8486285992611741450374) (lf 13490512009) (lf 134706483716275) (lf 133051511095326))) (node (node (node (lf 113810124955783) (lf 126456722931776) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783085) (lf 7852466261) (lf 3522847)) (node (node (lf 50031738707987) (lf 133056342933606) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 121510733455517) (lf 3490145)) (node (lf 88521357598865) (lf 12953559225) (lf 1049465172316979368) (lf 105563317338136)) (node (lf 12416524425) (lf 1053955576194228418) (lf 134706483601589) (lf 15033720928)))) (node (node (node (node (lf 11208302727) (lf 123156980039726) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 1504246261309030414) (lf 1711436585663037532)) (node (node (lf 5570207763) (lf 16241279043) (lf 5570207763) (lf 5570207763)) (lf 133602945179827) (lf 1777753) (lf 3309875)) (node (lf 121508719763613) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3506545)) (node (lf 1466531) (lf 1745097) (lf 110016824868412175078228012) (lf 10469531676))) (node (node (node (lf 1006739467) (lf 12214640694) (lf 1006739467) (lf 1006739467)) (lf 12684992653) (lf 62128917192721) (lf 138554573062336)) (node (node (lf 10256632912558071889926) (lf 123159932829786) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12416622771) (lf 1558296054712647754) (lf 3547567)) (node (lf 10738720922) (lf 68723839311925) (lf 860261) (lf 3539325)) (node (lf 1368103) (lf 15503777927) (lf 1657386792527724592) (lf 102265185058846))) (node (node (node (lf 25840603750411) (lf 126456320278586) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 8855446076609772716176) (lf 3211543)) (node (node (lf 7969822190145161560200) (lf 15435874405) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957927) (lf 68725718605909) (lf 3342675)) (node (lf 53328528777241) (lf 139100905906333) (lf 127558852591782) (lf 128652524994576)) (node (lf 7046766631) (lf 15638143177) (lf 134156727894194) (lf 11678277678))) (node (node (node (lf 927828394321764486) (lf 12885884992) (lf 927828394321764486) (lf 927828394321764486)) (lf 97318524493969) (lf 14832804051) (lf 3260709)) (node (node (lf 120407194837147) (lf 15704457322) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023577) (lf 139103322218709) (lf 3195235)) (node (lf 123705863954577) (lf 12953460897) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 32438747504683) (lf 7315529805) (lf 991335) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207a487c46b0925 0x167a488c75b04de 0x9d440a49138a82 0x9b43a8491584de) (w 0x106a48ac9150e96 0x236c45d8917886a 0x17fc47a4919920a 0xf641d4491b920a)) (q (w 0x10ac21483ef123b 0x24861d7849a923f 0x1702491c3ef0752 0x181c4254925922a) (w 0x24a63a0866c924f 0x24b609a892b8d66 0x24be469856511b5 0x1aca498c4a90f0d))) (q (q (w 0x24ac1b849338e82 0x235c254878a926b 0x3d409a4937920a 0x1f6443381591273) (w 0x17fc3c3493b919a 0x234c2ff88da927b 0x1af632b86bc927f 0x24c4469494186e6)) (q (w 0x195435d493191f2 0x125a4a1c67506e6 0xea41f7858b0baa 0x17cc313854b075e) (w 0x3841944945893e 0x196433681351276 0xbc413a83730d66 0x1f643c7876502b2)))) (q (q (q (w 0x1cbc396493b9096 0x127c4a2849a8e5f 0x251e07a8858928b 0x124c4a4c3d90975) (w 0x18d42c584250baa 0x15624a5c5f30c4e 0x158c497894d8a6a 0x24be319863511ae)) (q (w 0x9324a7c3df0935 0x1e4036881f122a 0x126c48f8055001a 0x189c31b858d03fa) (w 0x1964349863311ae 0x1794497861b0e56 0x236c4a2878105fe 0x1cae2a585f30c6a))) (q (q (w 0x1cac497c5d50939 0x254625a83a88e57 0x17542c583ef1246 0x17cc313854b093a) (w 0x254e3a086929247 0x93430d85651049 0x196432886930e5a 0xbfc1b986b30d6e)) (q (w 0x24ea328c93d02d6 0x212c3ec878f0172 0xbac48d89150ca2 0x1e403680770046) (w 0x17942a5891f00aa 0x18cc2ec800d0936 0x1cac4a2862b0c6e 0xea44a7855907e6))))) (q (q (q (q (w 0x252c2a585f307de 0x189c2c681fd1246 0x24a43784651893a 0x249a396c1390e57) (w 0x17fc482491f8bfe 0x249e2ff87d89247 0x247c47c86011085 0x19464978650923f)) (q (w 0x1bc4352c7410d49 0x23d421f875c9277 0x1f5421f8746928b 0x1b1c37786809297) (w 0x255e1cb89558352 0xb924acc3b9123d 0x8440eb495b83d6 0xbac17281eb037a))) (q (q (w 0x163c1dd83b912b2 0xebc1d483ef0c4e 0x17fc469495d8a96 0x162c2eb895c92bf) (w 0x19441d783a907de 0x17d42f986270a96 0x6740d0858c8ca3 0x2586499869292bb)) (q (w 0x19424b1c3f30999 0x162a328c62712ba 0x189c328838f0726 0x257617682e48ca3) (w 0x10940e583db0af1 0x23cc1dc85610ab2 0x23fc319854b0bfe 0x259e0f7857892cb)))) (q (q (q (w 0x23fc4b286011089 0x11ac26649658ca2 0x25ae202891c92d3 0x17fc479496d8852) (w 0x23fc24e83b912df 0xeec00649718ca2 0x8c2b0896e92e7 0x200c202800d0852)) (q (w 0x1d0438c49759132 0x25cc4ba83f892ef 0x200c4b2897108d6 0x259632888ff1132) (w 0x17544b8c3b90939 0x200c44c89650a6e 0xea2328c54b0ca2 0x19da4b2c4450896))) (q (q (w 0x1c9c38946778cae 0x167e1cb859f0d8a 0xcaa4b9c21504bd 0xa8c172497583fa) (w 0x25ee4a9871892f3 0xdca4bec2a3064d 0x1c74339497f84da 0xcd43d749818d2e)) (q (w 0xdbc19a87a49307 0x1eec10a87be930b 0x26262ff8876930f 0xea41d7894f0ab2) (w 0x189c2a5858b07de 0x21e443f886d0be6 0x2622313c6370ca2 0x21e443f86270a6a)))))) (q (q (q (q (q (w 0x4da313c6370ca2 0x253e0ac865181ea 0xb8a4b6c96d0855 0x262e0e5855f03f2) (w 0x932492c5651249 0x5543ad498d840a 0x18642e0498f82b2 0x1bc438c83730a46)) (q (w 0x7442af46198d66 0x264e0cf800c9323 0x5024cac44d0851 0x14d4462499782fe) (w 0x26662fe85ff1196 0xa6c33c87310d39 0x121c2ee469d8352 0x2676233899b892e))) (q (q (w 0x17ea4cfc33706d9 0xce431049a18596 0x15a42de49a38bde 0x7c01d49a584d2) (w 0xf441ec849a934f 0x26ae22183a89353 0x4e24d6c981026d 0xa924d7c1530172)) (q (w 0x1a9435949b1857e 0xcdc1b783191367 0x1a5c12749b582b2 0x4e433989b78ca6) (w 0x26ee0e7855a9373 0x21ea4dec6350f21 0x1ce437949bf8c72 0xd5419449c18e6e)))) (q (q (q (w 0x27160bd813e9387 0x1f8e41b87e30019 0x271e40788a90019 0x1bda4e4c0e1027d) (w 0x273635d89cb8df2 0x27461b889cf8a42 0x1b5a36ac71d0da9 0x274e34c86d78df2)) (q (w 0x1ef24eac24f083e 0x14824ebc7d90c02 0x1ce435a49d98e56 0x27761b889db8e6e) (w 0x1bdc32a86bb06e1 0x27863a086e293bf 0x195435549e38de2 0x279e39c86a693cb))) (q (q (w 0x279437449e98cde 0x214c3f3800c93cb 0x22243fa800c8fcf 0x27ae3f381010feb) (w 0x1cd24f6c16f027d 0x1fa400649ef93c2 0x223400647e990da 0xee421247f78fee)) (q (w 0x27ce31a87da93e3 0x13fe28184ff0751 0x2542281c3ed09a1 0x18f44404951895e) (w 0x1a5e329869693eb 0x93a4dbc9b70d71 0xea2349c6590d26 0x1fec00649f78882))))) (q (q (q (q (w 0xe3c1c884cc8ff7 0x27ee14a831a93f3 0x20e2336c9770cd9 0x1a6a4fec8bb0c02) (w 0x73c175469b8cae 0x280627c83a893ff 0x19d239bc7390e6d 0x1ccc33d46558caa)) (q (w 0xe5a33ac1a90d46 0x203c0de4a038d82 0x193c341480f91e2 0xad44aa464f8352) (w 0x152c2ef42b5872e 0x1bc24aac5450d07 0x281e1278a0592a6 0x28260cd819f05d5))) (q (q (w 0x962505c1030fe9 0xe4424e4a0d842a 0x1b4420f4a0f871a 0x284e3598a118cb2) (w 0x1bc250ac2150b1d 0x17f443e4a119422 0x28240064a1790fe 0x20cc300887e9413)) (q (w 0x286e30088da9433 0x27042924a1d907a 0x288629a858c943f 0xdc2511c6010f1d) (w 0x73c12e4a25936e 0x28a63a086d0944f 0x1ce43724a2b8de2 0x28be1dc8428945b)))) (q (q (q (w 0x107c518c6d50ce5 0x71c2b8855e9467 0x123409280b2946b 0x1f42144a37859a) (w 0x28ee08b80b29473 0x97a51ec1cf0abd 0xcd43da4a3f839e 0xcd43d54a41866e)) (q (w 0xcd44324a4390be 0xd0c4174a458f62 0xe4c2b04a478f2e 0x250c09c4a49871a) (w 0x23b433a83009497 0x1f7c40c800c8ceb 0x293e5078a08949b 0x1fc644287f10019))) (q (q (w 0x4a2161c2c30165 0x152c2ee4a5189f6 0x66c0eb4a538a8a 0x1f4407387aa83af) (w 0xa741934a5590be 0x101422f4a57868e 0x117e214842b07b2 0x170452cc6530e35)) (q (w 0x237427088be94b7 0x1d043844a5d8f4e 0x297e1de84288e83 0x298619e82050639) (w 0xdca531c26b06e5 0x25dc3844a65936e 0x10a2533c5810b7a 0x24cc3844a698776))))))) (q (q (q (q (q (q (w 0x6c40db83108e13 0xe341c884949267 0x29ae4ed836e892b 0xca2536c1f907c9) (w 0xc6a537c2bf058e 0x29ce1b78a719366 0x19e453ac7310c81 0x81c53bc1a9000e)) (q (w 0x1a43ac42018402 0x1f62505c1031416 0x8141284a798bce 0x29e653c87da94f7) (w 0x29f6126896106e1 0x1a53fc29505c1 0x86a320c6430c82 0x1ce434a46438462))) (q (q (w 0xbcc3c746a78d4e 0x26cc18e4a8185e2 0x219c102882c9367 0x2a1622483a89507) (w 0x14e232bc6570d59 0x1cd229cc1a10a8a 0x1dc0a046ad8d4a 0x7f42ca858c950f)) (q (w 0x168e2d1858c9513 0x1ae2368c9770da1 0xdcc329c71b0ca6 0x9bc125471b8b7e) (w 0x2a2e17987c092ef 0x2a3643682f31149 0x13d626684f51401 0x1aa4500c71d0e19)))) (q (q (q (w 0x2a461028582951f 0x2a3e2c18a8f0639 0x932385c7390e15 0xe44269497b92f6) (w 0x1cc436d4a93871e 0x1ec52646db8d82 0x9ac3b04a9580ee 0x2a5e123826d1052)) (q (w 0xb9254cc5970c49 0xbd443f4a9b852a 0xebc25683a885eb 0x248254ec49d092e) (w 0x165c2df49218962 0x2a86296813e953f 0x10aa4adc95b03ad 0x13c42684aa38772))) (q (q (w 0x2a9e27883a8954b 0x1e72554c4f10999 0x9c24e4aab867a 0x2abe24283a8955b) (w 0x1fa2558c3af0849 0x126a559c86f00ee 0xf4c24b4ab5804e 0x2ae620384ce956f)) (q (w 0xea255dc4ad0935 0x127255ec4ad0962 0xa541754abf8776 0x2b0e0d883129583) (w 0x2a9a562c47f0751 0x111c4fb4aa789de 0x2b1e03d842a93ef 0x32564c95b05d5))))) (q (q (q (q (w 0x18923b7c77b0ede 0x1b0232cc6590e6a 0x1b061cb800714ea 0x18be31782cf0bf5) (w 0xbaa0d5c1ab0019 0xa8c1964a758546 0x14de2a285369597 0x144a4efc9df0a3d)) (q (w 0x148a288c5110746 0x1be438f4513887e 0x2b3e2358496959b 0x1772568c9510935) (w 0xfcc2124ad38916 0x2ade55b849c95ab 0x178a55ccab909a5 0x1ce43374ad78546))) (q (q (w 0x2b6e1fb84cc95b3 0x1b8a56ec34306dd 0x1b8e25f86598cb2 0x10d420e8a2b0a39) (w 0x2b862cb857e95bf 0x2b8e01083d70075 0x2b643724ae583ee 0x3d426289390dcb)) (q (w 0x12e425b83a895b3 0xfa407484c4896f 0x1c3438e86e68973 0x1c762c284bf0e1b) (w 0x1cac2914ae787d2 0x10dc574c1370e57 0x39c09a4aeb80b6 0x25c00e803a95db)))) (q (q (q (w 0x136c2624aef8136 0x18f431a836495e3 0x10a40118a3895e7 0x2bd64f1851e9473) (w 0x7dc01c4af78986 0x2bee2d4858a95f3 0x1c457ec1770281 0x1bde56686f695ff)) (q (w 0x177a566c2730b79 0x15a45664b018546 0x148c515841a959b 0x2c1639581349607) (w 0x156a583c4350b75 0x148a584c1cb0ae2 0x1bcc28f4b0b8862 0x72418582e8961b))) (q (q (w 0x1b263648396961f 0x2092588c02d01a9 0x2c564168b138bfe 0x20ba4edc9db0c49) (w 0x51409f4b178c6a 0x1bec35e8adc9633 0x109c01284249637 0x2c7e19e831a963b)) (q (w 0x2c862dd86f70a39 0x2042591c6d10b75 0x121c24b4b258c02 0x2c5429a899a964f) (w 0x2ca621a85be9337 0x17ea595c49f092d 0x2cb62ee85e3058a 0x16a458a8b2f8a6a)))))) (q (q (q (q (q (w 0x2064411899b0752 0x2cc64f185208b53 0x1694599c4670751 0x2cde0f882e8966b) (w 0x3259cc30705c5 0x72c2ad4b3b877e 0x1b163628396967b 0x158259fc6f10a39)) (q (w 0x259c2b04b41877a 0x158c2dd49678ab2 0x2d1630786209687 0x2d1e40c87df1675) (w 0x208c58a853512ce 0x16a440c8823166a 0x7f41f3858e8b53 0x2d2607a831e966b))) (q (q (w 0x2aa25a5c02d0125 0x3d42624aa987e2 0x1b1e3638396969b 0x17725a7c3f10999) (w 0x18dc40a4b518a62 0x2d5618482e496a7 0x1a40064b578546 0x5b43dd874b0282)) (q (w 0x20643ef814502b2 0x2d6e319882e96b3 0x2d7620e8a2b0a41 0x1b6c1cb4b5f80b6) (w 0x284650885228db7 0x123a374c6f90dd1 0x12b424b448f815e 0x2c6e58d851e96c3)))) (q (q (q (w 0x17025b1c3f50b15 0xd2c1944b65885a 0x2da61dc849296cf 0x208c3ef8b3b12cd) (w 0x18cc59647df9032 0x14d4411899b0fbe 0x16c09b47df962a 0x2cee01382ea9337)) (q (w 0xdca5b5c3ab083d 0x28cc09b4b6d85e2 0xe4c29c4a3380b6 0x269e0f689a68a73) (w 0xaa229bc1a10a6d 0x66c0ea42a9833e 0x17e62a585f883ab 0xa9a29dc1a10a75))) (q (q (w 0xe4423642a7833e 0x85e0ce821688db 0x86210dc19d0435 0xe3c1fa4219833a) (w 0xf061c683c087eb 0x2682152c19f0549 0x152c2fd49a18a96 0x8760ce821c8bf7)) (q (w 0xfda1fcc38f07f1 0xe3c1fd43f7871e 0x25ae1c7896a87f7 0x15e22bac5470ae9) (w 0x15242da45798a8e 0x16c62a485b08b6b 0x15da2d9c5490b65 0x67c4d845778a8e))))) (q (q (q (q (w 0x190e0ce8642833f 0x82a317c48b0c5d 0x14fc2b5420b832a 0xeb61c283ac8ad7) (w 0x15b2106c1950419 0x150c2f8456d8a7e 0xa6e0cb829a8be3 0x16722d0c5410b41)) (q (w 0xe24231459d8a82 0x7060c981c088c7 0x1a72299c1990a65 0x202c33a469d832e) (w 0x26c65078a9c8ceb 0x32100c1950401 0x192c00341ad835a 0x193632680068c97))) (q (q (w 0x1a322c645000d 0x192400346478c8e 0x192633c81a8800f 0x6a233cc67b0351) (w 0x19fc0d4467b8cfa 0x6a634081a88cfb 0xe5a15ec6a10579 0x1ca430443978d86)) (q (w 0x199e39c86668c13 0x1972334c6f90cd1 0x1afc331465d8d7e 0x19ae35f866a8cc7) (w 0x1b2a33fc7310df9 0x1cc434246818e62 0x1a36398868c8d0b 0x1912350c7330dfd)))) (q (q (q (w 0x1ccc33c46458e66 0xe5e39983968cf3 0x19ea323c7270c8d 0x1c9c362467b8e4e) (w 0x1e38b80068d7f 0x1b8233ec7170cf9 0x1bbc32546c38dde 0x1b1637786c68c97)) (q (w 0x1932345c6b10d15 0x66c006464d8d62 0x6be0d7800c8337 0x320d0c1a10019) (w 0x1fac006419d833a 0x1b1e3dc800c8d63 0x32365c7ff0019 0x201400646e19012))) (q (q (w 0x1be63ca800c8ddf 0x3237ec80d0019 0x1d2400646ff9006 0x2600481bc801b) (w 0x14ca0dec7ed0379 0x1fea299c53d0716 0xe4c29b47179122 0x14ee2a2853a8e4f)) (q (w 0x682317c54b0c5d 0xe0c35841a18726 0x6f644881bc8707 0x1b2a358c7c50d8d) (w 0x228437046c7912a 0x1b8644e86ee8d97 0x1bf2377c7a10df1 0x226437f46f9914a)))))))) (q (q (q (q (q (q (q (w 0x363aa800c8dfb 0x2cca37fc15715d5 0x1ca63ef88231032 0x67431c83bd12cd) (w 0x1cc61d4846907ea 0x264a399c1d30549 0x9c0cd4739877e 0x17ec0d985790ab6)) (q (w 0x18e44b387390bbe 0x206439883a30c6a 0x162c51087df1046 0x1cc658a85a90a6a) (w 0x2c7a3a4ca2d0da5 0x8c175475581d6 0x1ee600489928f2b 0xdca3f5c33506dd))) (q (q (w 0x8cc10c47ed85fe 0x160a3fdc32d0652 0x194c2df47ff862e 0xa6c325869e9007) (w 0x20260df82e8900b 0x178a406c47f15a5 0x4da240c5df0902 0x226621088919462)) (q (w 0x2d82518c3f90849 0x206441183a908ce 0x2b4e1a0864e953b 0x3ac31289ef0989) (w 0x259a575c33d09c2 0x138425c4b1f8756 0x2d462308b509667 0x15fc1d5853112cd)))) (q (q (q (w 0x1c6451487410836 0x10b422889150b7e 0x1d04298857e96df 0x18942308735165a) (w 0x13542828a470dc6 0x2dc630e83a31046 0x291c27086590971 0x1c6a32cc61d0f2e)) (q (w 0x1d2c48a82ff0872 0x20540c3818b0ee2 0x24541b8471b828a 0x1eec39f817f0d7a) (w 0x291c32c84e10c4a 0x14bc0a2871b0f2e 0x20b42cb8b6f16e2 0x18f431c88151052))) (q (q (w 0x2a7458a882307d2 0x196630e8731104e 0x1c6e220840713e1 0x130c5b7c46112e1) (w 0x3a4312873513c2 0x18743cb8a4709c2 0x28e42af4b71902a 0x29642de83b90ac6)) (q (w 0x245417f83730d72 0x2dc40c3818b0ee2 0x51441688150f76 0x13844ed837096e3) (w 0x5d448a8797148e 0x14bc0a28b7102fe 0x205441485970e36 0x206c220863d0c72))))) (q (q (q (q (w 0x209c54e8b150cb2 0x2b8232cc61d0e62 0x14c42f1471b8a62 0x1c6e500871a948f) (w 0x2b72401c80306e1 0x12cc3b882ff02ba 0xd0c312873f0d7a 0x20b431e881509c2)) (q (w 0xfa44f8881a96e3 0x17945804b7387ce 0x180431085311022 0x1ad43a0873715c2) (w 0x2dd62cb836f0d66 0xfec11b8235082d 0xcbc15183270432 0x2dd641384bd16ea))) (q (q (w 0x4c05a80611009 0x4d409b831b1346 0x1ad449486a50e6e 0x3d419b836f0d66) (w 0x18044088b751026 0x173c3ee881702a2 0x20b417f88290b2e 0x201620c882716e6)) (q (w 0x1184570870d098d 0xefc4b3849d0a62 0x208c55080e1149a 0x2c542958b731052) (w 0x4b25bac731104e 0x4dc5bbc32f01c2 0x1c4435e867706de 0x259c02a853115c2)))) (q (q (q (w 0x27c41dc840b0852 0x1eec0a888051036 0x1dc417f8b7316ea 0x20b45b887970966) (w 0x14ac2968527102a 0x2a7458a88230c7a 0x209c41485970cb2 0x293232cc6390e62)) (q (w 0x11842f048058012 0x2246448841c96e3 0x291a5bac05b0872 0x2c5a523c29508c2) (w 0xa544ae46598cb2 0x2de6385857e962f 0x1e5c19b81011025 0x1eea5bdcadd06de))) (q (q (w 0x5740a8879701fe 0x125a5bdc2ff16f6 0x2dec3b88b7d8966 0x14c42bf87110d7a) (w 0x2ae42668b2d07ce 0x20bc414859708d6 0x18f431a8639102a 0x1cc44138823105a)) (q (w 0x196440e84f10746 0xefc24e4659953a 0x2a7635e836e8e63 0x20ac5bdc5fd1059) (w 0x2de65bc86d296ff 0x2e062cb83e90dc5 0xdd25c1c6d50841 0x188a5c2c73f0d7a)))))) (q (q (q (q (q (w 0x179c270834313ba 0x8dc2da49dd82c2 0x66a5c4c593170f 0x1b1438a4b8b8046) (w 0x1a40a047158b3a 0x2e3e0bd8140971b 0x2e462cd859912ad 0x125a5c9c5970b75)) (q (w 0x194c2e04b9588c2 0x13842614b9786e6 0x2c40974b9981d2 0x2e761d5849c9737) (w 0x118a5cfc0250939 0x1b3c36f83ad072a 0x5c02180a90c9a 0x2e8648b84bf098a))) (q (q (w 0x16142bf82250b41 0x201641188049747 0x118a5d2c16513bd 0xfa425f46db8db6) (w 0xeb25d4c461174f 0x107448b8bab802e 0x19343674bad886a 0x142c1d44baf802e)) (q (w 0x118425f4bb18a12 0x162c1f384be9767 0x1f7e3ef853508c2 0x17fc3088b231759) (w 0x16542d4882707d2 0x1af436c4b23894a 0x17cc233848e976b 0x1b3c054864c891f)))) (q (q (q (w 0x13145dbc045002e 0x2b7c5d68917097e 0x209c2b383e90b06 0x205c2ca85a91642) (w 0x2de25dcc4350fba 0x1b343808bad0a66 0x2c0a5bcc3970d8a 0x2eaa5d6c3ab07d2)) (q (w 0xe5c20e841b0d9a 0xdba5ddc4a50a32 0x2d642914bbd82d6 0x205448a8618977f) (w 0x1e5c3b881850306 0x148429184dd0952 0x11842494bc1828a 0x245c25f8bc38756))) (q (q (w 0x18dc5df8814978b 0x1676389859c977f 0x2f1e1da856f0ab1 0x15625adc4db16b5) (w 0x2d8a5e4c535076a 0xfa44134bcb873a 0x2f3e29a8bc6979b 0x74c2b04bd18b52)) (q (w 0x14d45268bd3877e 0x10745d5841a97ab 0x2f5e1df849a9757 0x17fc4128b470935) (w 0x2f66416849f168f 0x131448b8bb71755 0xfa42c18adf097e 0xed42b1894d104e))))) (q (q (q (q (w 0x16545dc8b210786 0x209421a87dd102e 0x14d45e587de976f 0x2b7a5dcc4bd1032) (w 0x2ee441383e91742 0x28a44f08741176e 0x14742ff86f1104a 0x10643ee8817086a)) (q (w 0x2f645bd882b105a 0x2d665ac88149743 0x17b430f4bb78c76 0x2f2e5db851e9773) (w 0x1b3423183951755 0x2a400386450dba 0x131425f8043002e 0x28a44f0841b083a))) (q (q (w 0x204a1cac51d0de2 0xcdc2c2832f12ea 0x205441785310c46 0x1cdc31d8633165a) (w 0x2f2c37886f30e82 0x118436d846f08e6 0x131425f80e10152 0xfa440b88211046)) (q (w 0x20ac4088bd5104e 0x2edc28f86f113c2 0xfa41ca8431085e 0x20944088bd5104e) (w 0x2e8441485ff0c02 0x20b43ee881717b2 0x162a1cacb7b1056 0xfa441384738a6a)))) (q (q (q (w 0x20844128bbb07ce 0x1b7626b84d9102e 0x2c8c3eec3b50935 0xe5c3668519093e) (w 0x136440b8821094a 0x131a4bac82509ae 0x11841b7804b16ee 0x18dc24b8815122a)) (q (w 0x146c41188190752 0x20bc2548771091e 0x1e5c41584d509b6 0x1f74414849f09ba) (w 0x1704115891307d2 0x1bd438c8bc10b76 0x1b5451486bd145a 0x25d436e86d90da6))) (q (q (w 0x146424f84db1052 0x129435f87131056 0x135c26c88171042 0x1c2c5d1422b904a) (w 0x209c1f48bbb0da6 0x204411585b717aa 0x185430888250a66 0x1c4c38085ff0c02)) (q (w 0x208425286bf0d8a 0x2dec415882d102e 0xe5426b84db09b2 0x209c5e485a88457) (w 0xe5c3668bab07d2 0x16542dd85630ace 0x123e41288171042 0xf9c1ce8b1f122d))))))) (q (q (q (q (q (q (w 0x106429a858b16c6 0x146e31b8b588a33 0x123c5d585191799 0x20b44118819104a) (w 0x1b344148435097a 0x123e40b8821072e 0x177236ec9cb177d 0x25d6243891388ce)) (q (w 0x157a2f9c5f31225 0x2d6c1ca4b1f876a 0x253438c8b429647 0x2de45d588271452) (w 0x1b3421a88251056 0xe5e40b8821072e 0xa7c5a1c5f50bbd 0x25342d58573100a))) (q (q (w 0xe5c1f488270a6a 0x209441583c3076a 0x1b7438f43978b2a 0xfa45bc85670b76) (w 0x16541cb85a9104e 0x2dec41588171042 0x136c41784d709b2 0x20442ff822b072a)) (q (w 0x20a421a882d0c02 0x296424743979646 0x148c37886f51452 0x20a421a83c30a36) (w 0x15ce0e582e8891f 0xd741b7880505da 0x16a640a832f06be 0x259c2d4892f0c61)))) (q (q (q (w 0x209c1f48b030756 0x1bc435e8a290a32 0x18dc28d85230df6 0x20a421a8397091e) (w 0x180441288111646 0x20bc3cb822b0bfe 0x136426d84d709ba 0x2dec415839509aa)) (q (w 0x20b44118819097a 0x1afc37684ec8457 0x16941f8858a872b 0x123e2058092872f) (w 0x20ac23587311499 0x20b42ff85fd104a 0x8ae11584ed903a 0x1c1a28cc3ab0935))) (q (q (w 0xed424946bf8c9e 0x188c4e0851e8dbb 0xdbc4e6851e8ddb 0xcdc54e86fa8e0f) (w 0x208601a81fa8e3f 0x156a54ec2c301b5 0xb92591c56107aa 0xcd45d24b599342)) (q (w 0x2dde16785fa96b7 0x14d4239840716c5 0xcac16082a696c7 0xedc24d4b79865a) (w 0x2e864ec813496f7 0x2e8e13982fd133d 0xdb25d2c7ff0989 0x17b45c882fd04e6))))) (q (q (q (q (w 0x2e4631286230bde 0x164c2c582130b69 0xd24109832a976f 0x16662cc85ba9777) (w 0x20b42ff87dd1049 0x2efe5bf86590962 0xb8a115c22b103e 0x2e542614bc18546)) (q (w 0x13ec27b83a89793 0x164c2098b869797 0x1a3c1054b878b16 0x1b442df468f8cf6) (w 0x5c409f4bcd883a 0x156401381d497ab 0xafc1544bdb8ab6 0x74c5eec2eb05d2))) (q (q (w 0x25ae23e896a97bf 0x24725f0c5a50b15 0xdba48ec485081a 0xcdc1b84be3866e) (w 0x2bee1f88afa97cb 0x3725f3c2a7064d 0xd7c4024be9806a 0x118424e435d86ba)) (q (w 0x12fc5f5c3ab100b 0x2fbe14e82e497db 0x188a5f8c33713bd 0x84c1934a6b94d6) (w 0x27845e24bf38546 0x2fd63788bc59452 0x2fde20984090999 0xca25fcc40d0751)))) (q (q (q (w 0x10d45c94bfb8546 0x2ff602480909727 0x19225ffc1330985 0xee42ac4c018cfe) (w 0x1d2c03881409807 0x5140a981690f76 0x301e23e8962980b 0x126a11bc237042d)) (q (w 0xee424d4c098776 0x30360368a4c9817 0x16fa607cc091499 0x2f2c2684c118dee) (w 0x201640284be9827 0x305628f86f113c2 0xfbc4a88771180a 0x20641dc89f107ce))) (q (q (w 0x127c115881b1046 0x301e2428c06982f 0x8ac40d8c171815 0x2f861f78be0982f) (w 0x259a60cc5e70c45 0xf9c4024c1b87b6 0xe7c2874805884a 0x9c4139864e983b)) (q (w 0x3086156869c983f 0x2d465708b51097d 0x1c8e36287230be1 0x5ac3dd8aff0ee1) (w 0x2aba57fc81502b2 0x10b45b94c23880e 0x182c5d28c259642 0x1d0439b861f0c4a)))))) (q (q (q (q (q (w 0x165c37886f313c2 0x1b9c38d8966974b 0x302c5b98805096a 0x1474602842d0ee2) (w 0x208c1dc8ba50a3e 0x1c6e414822b1036 0x14d44a68c1b182d 0x8ac40d83b91046)) (q (w 0x182c6128b50900b 0x1d0439b861f0bca 0x165c37886f313c2 0x30145aa877096a3) (w 0x20441518b510a3e 0x1c6c409863f0c02 0x20bc4148805104e 0x206c40f8b7f105a))) (q (q (w 0x11ac4b8471b8456 0x1c6c409c81d100b 0x1c6e115881b16fe 0x29362358abf1499) (w 0x303a38dc71b1629 0x14d44a6896707be 0x12fa58ac3b91046 0x2d925a8cb7316de)) (q (w 0x303448a83730c26 0x146c1f388150856 0x25c423084bf0c6e 0x1af44f08a5916a2) (w 0x207c37d86f10dea 0x2d46115881b0772 0x207c5a8851b0a3d 0x20a458a88271026)))) (q (q (q (w 0x206c5bf871b105a 0x146e4168b130456 0x187c15d84770e45 0x256c53a42bb8c4a) (w 0x2f6428d471b8546 0x17fc60588248a37 0xfbc2124813893e 0x209e2218a84904b)) (q (w 0x256e5b485d51805 0x1bea542c4491561 0xfe44f849419282 0x1bcc0ab851e9563) (w 0x303451687bb0e96 0x25c423084bf152a 0x25b41f383ed103a 0x208c40c83b913e2))) (q (q (w 0x207c58983a3093e 0x2d46416822b1036 0x2f445e787df1039 0x201455847df949a) (w 0x1bc44f08b130fbe 0x25443b88c050a3e 0x207c411881916a2 0x8ac40d851b16fe)) (q (w 0x14da3b8c49f105a 0x119c24385dd12e2 0x110c22483a90e52 0x2dfc41188190ee2) (w 0x110e115881b0a36 0x28c2224c3af1461 0xa92243c3af121e 0x110c5a3451b8582))))) (q (q (q (q (w 0x101c5624443905a 0x1dc614a85de8e53 0x16ec3efc6f70a45 0x2b161de842a949b) (w 0x13b2104c2090b09 0x207c221882f09b6 0x2d1e0e98b4089db 0x2d460e983bd0abd)) (q (w 0x11b2225c44b1229 0xf7c4b34b5588fa 0x10244f84b658ab2 0x262c1ae8631081e) (w 0xe744b3849d0bb6 0xd761dc86331046 0x16541d4844b0b7d 0x16a44b8863108ce))) (q (q (w 0x1bec37a86bd14b2 0xd74558842d0a46 0x1e5c26a88231032 0x207c221881d09ba) (w 0x2dfc58a88290c6e 0x13b4319822b1036 0x112e497896686bb 0x2ac41ec83db12b5)) (q (w 0x208c1ae844b073a 0x2dfc3198b150772 0x2c94115881b09da 0x8ac40d8813105a) (w 0xd764168b13105a 0x17cc25d83af0939 0xfb44a889710a6e 0x2b3c23584cd12c6)))) (q (q (q (w 0x110c26a88231032 0x206c1ae84ed16fe 0x1bdc2e0435d8456 0x2d4a221c43f0a26) (w 0x1702225c74b02da 0x18dc57f45a98aca 0x206c40f835d09da 0x13b41ae844b0456)) (q (w 0x264c194422b903e 0x112e4f2831c86bb 0x8aa276c3af121d 0x3044289422b977e) (w 0x58c376474b887e 0x7d42bc479789d6 0x3ac261481387be 0x206e24180b29033))) (q (q (w 0x14da40fc53512cd 0x14de10a825d03a2 0x20422d4c5a91085 0x208e130826d04ba) (w 0x1594414c55f1085 0x1e64275884c905b 0x1d3442381710c66 0x20c2497c437086a)) (q (w 0x1e624adc32f0656 0x136c26e884d06aa 0x2bfe26d8bf09317 0x250617f89410a45) (w 0xad2589c9e11791 0x784114840108f2 0x1f8a114c111021e 0x1ef40a082b580d2))))))))) (q (q (q (q (q (q (q (q (w 0x5140b681590e9a 0x165c2c7884488f3 0x2f944ad4b158b2a 0x7f4126495b86e2) (w 0x2d4e259849a964b 0x256a5b7c141004a 0x256e35e869b164a 0x9ac423863b1065)) (q (w 0x134441d4b2584de 0x2c6a5b9c4d509b6 0x13ac4ef4b1b89d6 0xbfc4254b7f8686) (w 0x1bec35e8add174b 0x1e6441984eb0a3e 0x5dc0b8817d0ee6 0x212c2548772977f))) (q (q (w 0x2f3e30188429793 0x2f225e8c4a91095 0x158c4144bc982ee 0x1ae452c85c1124a) (w 0xbfc21c816706e6 0x943b988390e9a 0x2dbc03b80690046 0x212c123813b0fc6)) (q (w 0x20cc31c884704da 0x2a8424d48298c7a 0x20a641487e3004a 0x256c37d8b730a41) (w 0xf7c416495b88f2 0x212c42384bb0b82 0xeb2416c63b02f2 0x212c4238681124a)))) (q (q (q (w 0xacc0ee86330c92 0x934127884d0446 0x20cc4ad837106e6 0x10741e483e7105a) (w 0x28a452c8089083e 0x1bd435e869b0cba 0x51429186fb0de2 0x15441f87e1027e)) (q (w 0x127c011800f048e 0x9424e849b08fa 0x20f403b8839086e 0x1a43a68b251052) (w 0x154c1d6482d8fc6 0x7741e486490d02 0x22420f82230566 0xdc41b9824d049e))) (q (q (w 0x1af434d865d1452 0x11e429186fb0de2 0x2c9421b883f0fc2 0x24962ff884a8d03) (w 0xc3c1c08a3b01a9 0xf7c25d85790366 0x2494421855f1026 0x4ec34088330c76)) (q (w 0x1d3424f847d105a 0x9424e849b1072 0x1dc0348023003a 0x20a441e87e3001e) (w 0xeac508413b80aa 0x20a624b849d093e 0x212a416c2150659 0x148a492c8490bfa))))) (q (q (q (q (w 0x1d43f1495b97a2 0x296a09dc13b1022 0x148c42186f50aca 0x125c24e849f077e) (w 0x74452c85a89477 0x33c29180290dea 0x33e0a2849f0922 0x6cc0f8881b01b5)) (q (w 0x97c12e82310526 0x33c24d80270042 0x5040a288471476 0x2dac24d40cf8276) (w 0x127c2d4ca2901b7 0x204402e86810c32 0x9d43f1800f019e 0x211c41e88330322))) (q (q (w 0x18cc31a86371096 0x21409d8141028a 0x188c2f3884a819f 0x11ac4188849067a) (w 0x1184261883b0206 0x28ec0ce468181c2 0xdfc425884704b6 0xdfe0a288370c76)) (q (w 0x179414082d10011 0x974192820f0646 0x20c43cb863f04be 0xd0c06880c7155a) (w 0x20cc0c887e317ca 0x127c02e881106fe 0x1cdc34084971052 0x1bc437986bd13c2)))) (q (q (q (w 0x20f427585210df6 0x4ec0a081451082 0x33c4268799010a 0x210c1df87e2818f) (w 0x1ae452c85c10aca 0x126c1a182ff06ea 0x20cc42588470ee6 0x18f431c817b0a5a)) (q (w 0x4ec0a08145018e 0x31e067884d0f32 0x20ec23586031091 0x14b441e84eb15ee) (w 0x118424d8843093e 0x1f8c556802703a2 0x984592881104ba 0x1e64067884d018e))) (q (q (w 0x4ec0a0814501c2 0x9740e8891e818f 0x33e1308b251022 0x64626d89cf17c9) (w 0x33c42584a91281 0x20f441987e30ee6 0x31c0ba817302de 0x31e09d8141028a)) (q (w 0x20e2067c5350b25 0xdd61f383e90856 0xdfe215844507f1 0x20f4340c6351099) (w 0x18923cbc4dd09c2 0x2e941b7481b867a 0x5dc3b981450d7a 0x5c43cc8831066a)))))) (q (q (q (q (q (w 0x4ec0a0817d1066 0x29a441c49418e9a 0x212c254851f125e 0x5dc3b9895b085a) (w 0x5144cb883d0fc6 0x1bec3a6813b0282 0x25b24a0c1031282 0x2afc1dd849b08fa)) (q (w 0x4ec42088371477 0x212c2548bbe94b7 0x211c550c633109a 0x20cc0a2813b1046) (w 0x208e0bb877302fa 0x5dc3b981451541 0x4ec0a08997107a 0xdd42624aa18e9a))) (q (q (w 0x1bc410a89e1108a 0x10d4408895b04b6 0x9c550884704da 0x3840848a5b1072) (w 0x1dcc0be8833028a 0x1e643cb826102ee 0x250441d882302e2 0x4ec0a08997107a)) (q (w 0x20f21bac7e30e9a 0x4ec0a089971792 0x1fb442548238e9a 0x208c28f86fb0d7a) (w 0x1e640bb87730f2e 0x5f4419837502e2 0x5143a68997107a 0x2d6a3f6c13b0282)))) (q (q (q (w 0x29a441c892f17a2 0x1aec4e5895b085a 0x40c418833506e2 0x5dc3b987ed1076) (w 0x1f8c1ba81710f32 0x265c41e817d1066 0x4ec0a081450e9a 0x10dc51d883886eb)) (q (w 0x20e23f6c841106e 0x210441b8a3b018e 0x4ec3f683750276 0x16fa063c7e306ea) (w 0x125c21c84cb162a 0x50451d852d1072 0x213409d8841106e 0x18e442382750c6a))) (q (q (w 0x1f8c31e883306ea 0x1a9452c831d03fa 0xcd45f286b30d72 0x40c07f88310f32) (w 0x9d431a884d01c2 0x20cc1ba8639108e 0x1fb6063883d0c7a 0x179458a83250bc1)) (q (w 0x188c31283e708c2 0x278439b84c50986 0x277435986b51092 0x1e5c13a80e106e2) (w 0x212c08681090686 0x18e44238635109a 0x20f431e883306ea 0xdd63f6883b018e))))) (q (q (q (q (w 0x1e643cbc1750281 0x31c41e813b06ea 0x31c0a28140818f 0x31e09d81430276) (w 0x186a09dc653153d 0xbfc38343758ad6 0x2584126456b8952 0x3b4078864c8c37)) (q (w 0x208e19f836e8fdb 0xadc311492f85f2 0x192215bc33f06de 0x2f924a0c26304ce) (w 0x192a4adc3371366 0x13024eec0ef01e6 0xea2260c52113c6 0x2d6a52dc5050a02))) (q (q (w 0x99c0d44a6989ba 0xb041964aa184c6 0x243f14b158656 0x2dae035825c964b) (w 0x6425b7c28504b5 0x25d25b9c16d04d6 0x190c12f4bbf8a6a 0x31c3de464384ba)) (q (w 0x2f4620283f89793 0x2f6628f89e3097d 0x164c2c6840907e9 0x3016515841c97e3) (w 0x20f2592c8411649 0x2b8a607c7bd02a6 0x3046049809703e6 0x305e1ac83571649)))) (q (q (q (w 0x2e2260dc06d0fc5 0x187a5c4c4730a6a 0x9424d46178c2e 0x142613c141184b) (w 0x146094812b047e 0x30a6186830f1649 0x1f52615c0e9026d 0x7dc01e4c2d8c66)) (q (w 0x58c3c9403d81a6 0x29843568a9883ef 0x1b42144c2f867a 0x12142674c318776) (w 0x287c54c4c338752 0x2a144d54a1f887e 0x8144bd49ab884a 0x2ae4619497b953e))) (q (q (w 0x30ce4d98370950b 0xb041b24c35866a 0x30de5aa849a86cb 0x134c268847f17f1) (w 0x177416282a497f3 0x2f442144c398bc6 0x10a44b5849a97a3 0x30ee1e983c092d7)) (q (w 0x178a61ec49d092e 0xb142f14c3f88d6 0x29da620c46b0bba 0xa942f14a778446) (w 0x2f922f1c46b1882 0xba209dc2750276 0x66c12f4c41839e 0xe3c5634c43833a))))))) (q (q (q (q (q (q (w 0x7bc0ea4ac7871a 0x1dfa0eac5590ac2 0x5841b84c4582d6 0x11f424d4c47866a) (w 0x297a624c3bb157e 0xefc2b04c4b80ee 0x313e3538318989b 0x8de2c982370b15)) (q (w 0x1582628c3df0abd 0xe3c2154c538772 0xed41d44c55871a 0x31661dc81d498af) (w 0x6cc0f582a905c9 0x149262dcbdd03ae 0x2382292ca9f0dee 0x31762a285471806))) (q (q (w 0x25c25b6c26d16d9 0x25ae1dc8aa312d6 0x317e23e849112d9 0x16124b0c9610495) (w 0xf5424d4c6187ce 0xcf43d74c6387be 0x125c0128c3a98cb 0x9042da4c3b893a)) (q (w 0x316c0118bdc98cf 0x313e627825098b7 0x31a601180250ac1 0x1122635c49f0935) (w 0x29fa224c39d1352 0x195c1258319037e 0xec46284a7f8d36 0x31b60df8ac08763)))) (q (q (q (w 0x31be32286870381 0x10262c684090b25 0x164e02e80670e8d 0x164c3e380590ead) (w 0x31c621c85c08b27 0x148a526c4351499 0x1e9a602c435180a 0x12c04d4c738686)) (q (w 0x1f040ab875098eb 0xfc45524c7790e6 0x31e623585dc954b 0x147a63dc0fd027d) (w 0x169c2c64c7d89d6 0x26c4c78c7698ff 0x10d420e4c81828a 0x1634633832a9907))) (q (q (w 0x19c3e04c678812 0x243654c8590de 0x9dc0044c8791d6 0x243f34c8984fa) (w 0x1d40a04c8b90ba 0x323e3a4841c991b 0x32460ce819b04b1 0x962649c1bd0012)) (q (w 0x83c5c5c25b1716 0x1f143e78c93192b 0x1f3c00486b0992f 0x13845c28a989933) (w 0x1fa25c2c34302c2 0xbaa64dc8750012 0x12044d04c9d839a 0x1d43f44c9f8bbe))))) (q (q (q (q (w 0x328e03a81ae9943 0x329624b80d10281 0x156a653c5350ac1 0xb1c1934ca98a6a) (w 0x32b6319887a9957 0x32be0f881eb04b1 0x35a658c1771719 0x84432140338066)) (q (w 0xafc6554cb384be 0x7c40f582569957 0x10dc21f88b684af 0x136c26e87b4996b) (w 0x32e63988c3a996f 0x1da265dc47d0975 0x1dfa65ec7b30952 0x15da65fc8cd0952))) (q (q (w 0x13743cd4cc198c6 0x28a420e4cc390b2 0x193c3818532998b 0x106e1f4841a8e07) (w 0x30da663c3e90839 0x97a664caad004e 0xfda665c2eb064a 0x50a1fbc4d31572)) (q (w 0x2e0c3734ccd80ea 0xf25c1c4bf0756 0x1a4527403d87c2 0x9461b8cb8999f) (w 0x33460818a4f00ee 0x233a669c0250285 0x32de65b87a509d6 0x2fc266ac34f064d)))) (q (q (q (w 0x17945b84bf1842a 0xe741cf851496e3 0x297665b8a5c99af 0x1d2a65bc5970fa5) (w 0x97266cc4a902d2 0x33766348cdb83a2 0x67464c81c516d5 0x66a0e2c7c5041e)) (q (w 0x71412d825900d6 0x11541d441c58f8a 0x1b43584cdf88a2 0x338e21a852099c3) (w 0x33960d8821b195d 0x339e144828d1931 0x1f22674c03701ad 0xfa42624ceb87d2))) (q (q (w 0x115e22b83a899db 0x15e2677c101099d 0x33ce0fc8cf187be 0x1a7c0e081a50535) (w 0x54053864b0d12 0x92c1268319063a 0xdb435989530d4a 0x10c18e41a5840a)) (q (w 0x1acc4a986a5049a 0x696102836d034a 0x1f2267ac2050b01 0xf4c4a64cf789b6) (w 0xefc3584cf987be 0x33f664f82e499f7 0xea267fc6390f95 0x85a680c5a50ade)))))) (q (q (q (q (q (w 0x177c15086b103a2 0xb2c17289d69a07 0x15840db8d03058a 0x1ac2162c53519f6) (w 0x12042fd47338e66 0x84c3998d038bbe 0x7bc1628c990c3a 0x33ec4a685350ac2)) (q (w 0x1cce39985609a0b 0x170421f86350f95 0x9bc12589530e32 0x1ac463480950e8e) (w 0x1f542bc83db07c6 0x1eec68287db0c66 0x326411882350422 0x6fc2b181fd058a))) (q (q (w 0x253429a856103de 0xa7c4eb409599f6 0x16ac64c85f50bbe 0x33ec4a6856103de) (w 0xb1629a80950b1a 0xf8e29a8cfb0e65 0x177c1f182a313ad 0x7bc2bc839f0bf6)) (q (w 0x6dc67d894d0ac2 0x163416284090b6a 0x244a162c535012a 0x31fc6808c990bee) (w 0x7bc3e787c5058a 0x163467d894d0ac2 0x109a04ac535012a 0x15e2162c44d00e6)))) (q (q (q (w 0x73401443e387b6 0x12a43b5442780ea 0xe7c1d1845c8b57 0x1cce1f489008bef) (w 0x32623ddcccd149d 0x1f5a489c35906ae 0x17f43e8894d812a 0x7bc12e4cfb8bfe)) (q (w 0x71c64941ef83ea 0x1f2a680c5450e4e 0x263e4c7874702da 0x20e2682c95101bd) (w 0x163a683c847086a 0xa2c5924d0983fa 0x13c455e4d0b850e 0x343e05680de9a1b))) (q (q (w 0x2742688c0671071 0x14ea4e8c33502ca 0x1cc606453b8726 0x30a61848c28981b) (w 0x308a4c7c98f18ed 0xe443944c23871e 0x1c60388ce08e53 0x28ea39cc3910e71)) (q (w 0x2c5684a3b8016 0x33864fc8ada98ef 0x1b6a596ca531659 0x150c39146db8712) (w 0x32060988c808e47 0x317a5fcca9317f1 0x5945bf4c5f8722 0x2a165498a8496ff))))) (q (q (q (q (w 0x1ee2689c3f50b15 0x5ac2b547b9837a 0x14de00585368ad7 0x1ed25c2c2751709) (w 0x2f7268ac8dd029a 0x337c2974d17839a 0x346e11789569a33 0x147a68ec1090285)) (q (w 0x10dc3b34d1f9396 0xc0c6494d21917a 0xfa45754c93860e 0x349620283f49a47) (w 0x2a62693c5491a25 0x1602694c6f30e6e 0x57c3ce4d2b8b2e 0x156c59185789a5b))) (q (q (w 0x23ec2b2890c9647 0x34c610b858c9a5f 0x66a35fc6bf0ad9 0x22b2699c2e9039a) (w 0x265a69ac75b0872 0x1e4358499780de 0x163420485b49a6f 0x322664486c68b6b)) (q (w 0x34e647780090df1 0x131a69dc5970e95 0xfa42c24d3d87d2 0x2e644f786229a7f) (w 0x6dc10c8a569a83 0x350e1518c9e94af 0x1c9a386c70d0b09 0x2b6a6a2cd030396)))) (q (q (q (w 0x141455e4adb88ca 0x324e2a28c929a8f 0x35262a280090341 0x22e26a5c29d0f71) (w 0x1aba6a6c7630872 0x11ac3eb467d8cfa 0x2b1603c8ac48d5f 0x14e26a7c2151715)) (q (w 0xe645db4d5183a2 0x338a5dbc393071e 0x2dc3264d299a52 0x3556035825e9aa7) (w 0x2aba6abc06b0d61 0x125c24e8a0f07a6 0x35661df855e955f 0x8c1744d5b8e4e))) (q (q (w 0x16d411e858c9abb 0x358613787469abf 0x352a6b1c1cf05c5 0x359617282e90396) (w 0x72c493c9270fa1 0x359e1a483471932 0x2dc62618b710c45 0xb8a6b4c5ff0fa1)) (q (w 0xd1c64c83071ace 0x17f43ec4d678692 0xa8c6b6c7d71ad7 0x181c3e84d679ace) (w 0x2543e94d6f8f7a 0x359c4eb4d718fae 0x32ac6578d489acf 0x1e14004876e995f)))))))) (q (q (q (q (q (q (q (w 0x35d6004819c9ae7 0x35de1838d491a05 0x19446bcc0e70f49 0x39c3d64d7b826e) (w 0x279c18c831b040a 0x2a3a6becd7b0cde 0xfa445f4a8f840a 0x3d46bc4d7f915a)) (q (w 0x2b661f48ad89af3 0x22e26c0c1fd04b1 0x8144224d8380ba 0x243fb4d859062) (w 0x58c0af87429b0f 0x3ac07a87929b13 0x211466388389b17 0x53c0a9875a9b1b))) (q (q (w 0x9344c086509b1f 0x364602a81409303 0x9326c3c8d11b0d 0x243634a05940a) (w 0x274c20e4d9391c2 0x1644c049d3849a 0x2ae455784ce9b2b 0xf7c4874ab988d6)) (q (w 0xf6448743d587aa 0x19c39643d187a2 0x9b41b84d9799c6 0x366e1f8858e9b33) (w 0x17162c685c51abd 0x26e26cec0671159 0x12c2864d9f80ce 0x292a6d0c12b024e)))) (q (q (q (w 0xe26d1c26b00b2 0x21ea1eec3dd0116 0x267a54bca97122a 0x7c414749db93b6) (w 0x369e2cb8cf49b4b 0x25c04981f3051d 0xc9c16f825883e7 0xe441cd8b2c9b53)) (q (w 0x13846a0439b8726 0xa8c2f04d418686 0x2b0e0db8ac29b57 0x6926d6c44b0989) (w 0x18042ff833105f2 0x8f404b4daf8bfa 0x16409b4db18486 0x8146ca4db381ea))) (q (q (w 0x36d627186c49b2b 0x346a569c33f15a5 0x346e2e085bd0876 0x1c922ccc43b0b31) (w 0x138c3644725983e 0x17943b84db789ce 0x36e66a189788ee3 0x36d2585c4a51615)) (q (w 0x74c1744db589ce 0x179c2f787029b77 0x1c0e0e88b408bcf 0x92c12680150381) (w 0x16ec1e78522802b 0x7bc5914b41887a 0x185c28e4dbd8ab6 0x31026dfcdb50c2f))))) (q (q (q (q (w 0x26ec0e78b2303f2 0x192434280149b83 0x37160368a5e9b87 0x14822cfc4030b3d) (w 0x1b3c1d64dc789b6 0x36d45dc4dc98c9a 0x16ec2cc843d0d8a 0x36fa2ccc7350e32)) (q (w 0x1cd42cc85b90ace 0x159c4d181a88acf 0x1c3c3a089cb0e6a 0x159e13285971b4e) (w 0x9722ccc0790c85 0x2ee603c85b9839a 0x347a2dccd5d0b71 0x188c535873d0c2a))) (q (q (w 0x183c30687068e7b 0xa544da47078e7a 0x26d60118a748e7b 0x167268fc0f10c81) (w 0xfbc2c7459d8cf6 0x16946cd4dbf8b4a 0x372e13a8c709b37 0x2dc639b8a2d16e1)) (q (w 0x19026e3c43f1b8d 0xf2c3604dcd817a 0xfc23d809d0026 0x147c29086230802) (w 0x4440878137026a 0x19a432a89cb0e6a 0x13ac18d86ab0d4a 0x2e8201fc33d01ce)))) (q (q (q (w 0x12e2088c0f509b6 0x137440c44018dca 0xdbc16a831a88f7 0x1b060768d1e85ab) (w 0x2dc268fc0bb1b99 0x2a826e6c4db01ea 0x27ec6e64dcf9b6a 0xfa45a64dcd81ea)) (q (w 0x8c411e858e9ba3 0x115e22984569ba7 0x1c546eac2050631 0x11dc39181a70562) (w 0x1cdc312862307fe 0x1acc35a83cb0d4a 0xcdc1b8819115fe 0x29c610419189b6))) (q (q (w 0x25a053c31d0632 0x7e459e43ff8092 0x1c5630985bc88ef 0x1c8e16082c705c5) (w 0x2a4257fc0670ca1 0x15441274a9187d2 0x2634353831c967b 0xc1468746a7840a)) (q (w 0x243426d88cc9a1f 0xd341a88b249baf 0x157a6ecc1c7164b 0x2dc43374ddb8756) (w 0x377e12e822a9bbb 0x336a6f0c26b14f9 0x19f41a24cdb80f2 0x19f621f8906868b)))))) (q (q (q (q (q (w 0x163a6f1c4db0c45 0x8546aa45ad8b5a 0x16b610985ac9aab 0x1d826f2c07904bd) (w 0x32d665a8757086a 0x148c26d84371155 0x9e412d4de78a3e 0x34443de4de9841e)) (q (w 0x2a045d287729a23 0x2a0417a8776974b 0x2a06033813885eb 0x37ae13f81c304b9) (w 0x1ee26bac1bd1ae9 0x2a826f6c289051a 0x294c4754def93ba 0x9ac02e8a7c9be3))) (q (q (w 0x2ca61368b289be7 0x1d426fac19b05c5 0x13026fbc86f00ba 0x231447984db07d2) (w 0xfa457844c191f6 0x1d9c26d87589bf3 0x33de67b87da9bf7 0x338c6fec9cd12fd)) (q (w 0x10062008c2a9bff 0x380627484e50d91 0x2dca701c6771855 0x3ac3d14b73886e) (w 0x81443c4e059156 0x6fc17682e89c0f 0xc72704c24f06e6 0x1aec35583710492)))) (q (q (q (w 0x1e6430087b28493 0x19040f286489c17 0x383652c85bc83cb 0x4b21ffc28907fd) (w 0xcbc1224e0f8092 0x384e07a88309c23 0x4a270ac04b0251 0x35227bc4f7015e)) (q (w 0x9ac6ca4e17815a 0x37d64c98df49c33 0x23fa70dc1ed05d1 0xb646cf4e1d9506) (w 0xb743494d9f85ae 0x17f445c46938d66 0xd4e1a98bf29c3f 0x7525f4c30b17d1))) (q (q (w 0x197c05f4e21871a 0x279c35982d48cbf 0xb9216ac66f1252 0x38961828e23853e) (w 0x12410985a70489 0x191c33280fa8b4f 0x5b43a240a98152 0x74c0d040fb82ca)) (q (w 0x136c47d46478e4e 0x389e15083288ccb 0x38a61a8834d1931 0x38ae45a8597116d) (w 0x1b82716c0af01bd 0x5943d14e2f8012 0x1fcc44389569c63 0x136c46349579182))))) (q (q (q (q (w 0x8fc0944e339202 0x386c06e4e3586c2 0x38de0a6879c9c37 0x1e725a4c2051691) (w 0x137425c4e3989ba 0x8143868b4c8973 0x38ee1188d748e1b 0x38f63eb86050f79)) (q (w 0x4da5e7c605179d 0x380c3754e3f81ce 0x12e625c814d1c07 0x21843e98db30ebd) (w 0x19c0a68d7a9b67 0x215c45587c90f4a 0x219c10288fe9c83 0x30a43008d389c87))) (q (q (w 0x20ea722c30d061e 0x1d12723c8cd0c02 0x1f52724c14d02ae 0x30ac7204d619ac2) (w 0x345668a87da9c97 0x3936431820511f9 0x393e43486510fb5 0x394642686011219)) (q (w 0x1d6c69a805d12f5 0x380c5994e53915a 0x2a7654e82e49c07 0x7de72481f70e8d) (w 0x392642a80670f7d 0x1efc3ed897b0fa9 0x313e1028c4e9cab 0x395e2da85491ae9)))) (q (q (q (w 0x1d3472cc6010ec9 0x392e725879a9cb7 0x15246984e5d9af6 0x20c430088669cbf) (w 0x36ce6d988c69cc3 0x398e0ac81530eed 0x39960ac816b0ed5 0x1dfc3ba8aff0ed5)) (q (w 0x18044824e678efa 0x181c3c34e69908e 0x243fa4e6b8ee6 0x54c0a687689cdb) (w 0x1dac0af87929cdf 0x239c717415f9cde 0x1df425488ba9c5f 0x1d3c57f87589cdf))) (q (q (w 0x15a40c98c6e9ce3 0x15a613785c1049e 0x31be4318aff1191 0x219a2b4c5ff0ad1) (w 0x39b2739c8cd01ea 0x12a44334e6d9186 0x39bc7338aff1ceb 0x12a43a14e67997e)) (q (w 0x148473784370eca 0x5a43a24e778a3e 0x24326c4cd890ed2 0x392a73cc7910952) (w 0x1dd2725c7bf1c92 0x13ac3d94e759cea 0x147c26d8d209cf7 0x136c73c4e7d8a46))))))) (q (q (q (q (q (q (w 0x39ec4864e7f9cee 0x39f673f8e7c9cf7 0x14847378435126d 0x1daa737c5170a3e) (w 0x1d0a73fc15702d2 0x3a0673f874702a6 0x1d944828a1f11fd 0x241429288fe943f)) (q (w 0x3a0e16f8b228a4b 0x5a43bf84db0f21 0x17f46434e859bf6 0x22ec2ff88b29d0f) (w 0x22f471586249d13 0x4b424680b09d17 0xa1c1c04e8d824e 0xd5c73641898312))) (q (q (w 0x9bc69d4e8f86b2 0x136c6fd8e331192 0xd245f94d3b8c3a 0x14d44ce8b2e9d23) (w 0x30f2749c46b14a6 0x3a56174849d004e 0x264a74bc46b1d26 0xe6c172846b0e62)) (q (w 0x31e45938b2c9d33 0x3a5c2358e990e4e 0x3a664ba84ba9d2f 0x3a22593cb271341) (w 0x1242c98cb51052 0x12ec5e58489025e 0x127461e8105076e 0x17746a48acf1572)))) (q (q (q (w 0x294c1cd8517164e 0x122c670448988d6 0x1222414c9a10746 0xc0c1be83771d26) (w 0x26863988a4e8913 0x122441485dd0e4e 0x30474b863b08d6 0xc1c2b9448982a6)) (q (w 0x122423583071d2a 0x10fc137897a8913 0x2674596497b80b2 0x2e1a749c727164f) (w 0xfcc4b18abf0342 0x11ac4b88e9308d6 0x3902244c4890c76 0x1bec33b8e4b1272))) (q (q (w 0x258e28b8a5d1cde 0x93c738826f18dd 0x148c37d869b0cee 0x392e2c98cb51d12) (w 0x278472e8bff1c81 0x39bc37d86f10cee 0x258e28b8a5d12c6 0x13412183f50b21)) (q (w 0x28447444591846a 0x379a5ffc593196a 0x39f46fd88cf197e 0x12a457b4de79cee) (w 0x322c69c84db01ea 0x39060a98e6d101e 0x35da727ce4f119d 0x66a72ec3030f72))))) (q (q (q (q (w 0x3a5e5918e9383a6 0x1cb62c9872d1bcd 0xe6c17285db1d2d 0x3a4c1754e978c76) (w 0x176c7414e938736 0x3a4e31d8e971d26 0x12720c4c3590311 0x3a6e1748e978aae)) (q (w 0x125c74d83b51d31 0x6b274cc517093a 0x3a6472e87310736 0x3a4e0608e9314a6) (w 0x3a6642f85ff10cd 0x19dc0df8e671c95 0x6246f386fb05d2 0x54c06089631c82))) (q (q (w 0x118474a4e9b8c76 0x1224172829f1d36 0x127c7254e9b9d26 0x42c013849b1b42) (w 0x91c1758ac9037e 0x392e18180b10a2e 0x16460858591024d 0xe1402385690a49)) (q (w 0x107c20e8d3b04de 0x4dc7278c6f1ce2 0x19dc5148a591cce 0x1bd405a80b70d36) (w 0x1cb474486fb0de2 0x3042c98cb51bce 0x42c6d0452582a6 0x176c2c885250ad3)))) (q (q (q (w 0x258c72080b11c96 0x145c169846108ce 0x18ec0a984890182 0xddc1be83031d26) (w 0x116c04c45259d36 0x127c25d8bff0746 0x125c1d58ae3076e 0x149461e8c3b093a)) (q (w 0x3a4c74d837d06f6 0x54c06085170c76 0xba40e48a4e8a4b 0x19f2292c525060e) (w 0x148c28f8dfb1a76 0x1d3c5a4875e8b23 0x195c09c80590eb2 0x19f62c886fb0cee))) (q (q (w 0x1cb643480f5119d 0x24dc47f897b0ec9 0x19f473a8e790952 0x19f60a980c10a2e) (w 0x148c28989231289 0x24dc6e387649247 0x145c73c84a9197e 0x2d9424d49378182)) (q (w 0xee462e85db12c7 0x10a2571c54d12e2 0x3574624849b1292 0x18ec57181d70776) (w 0x145c12382e505d2 0x1d625ffc5250182 0x3d412688c904de 0x1a6c32b831f0266)))))) (q (q (q (q (q (w 0x164649b85908267 0x36cc74c82050265 0x19f42c886fb0cee 0x12240a98cfd052a) (w 0x118452941338e4e 0x126a2c8c7b91c82 0xee01d8ae507c2 0x2b2433ec0231475)) (q (w 0xbac67e85450a6a 0x35ec25f8856926f 0x1bec378867713c2 0x14340288a5d0a3e) (w 0x8dc24f83e707de 0x176c24d80b100aa 0x42c6248a3b08c2 0x6e45278abf0776))) (q (q (w 0x30428b89370b22 0x12ec24d405182a6 0x4cc4b883b908ce 0x30428b80510892) (w 0x2ffc1be863b0606 0x14612384890a4a 0x293c099c06d1475 0x293a2c8c5910372)) (q (w 0x24dc3234ae583a6 0x1442c882eb19fa 0x12241238bff0606 0xe8c25d40518a4a) (w 0xba40e4819a8913 0x1461cd8051060e 0x14960d98d451671 0xb942c8c3031aed)))) (q (q (q (w 0x29d249bc2a31d22 0x340c59cc72715ca 0x24de151893714ae 0x30ba028c24700a2) (w 0x34e252bc4eb01ce 0x17fc47b4bff9d0e 0x17fc3b248f78bfa 0x148c491894518df)) (q (w 0x1d92491c9290de2 0x35de3b18d458bfa 0x368645c84370ec5 0x23b4486803f0f65) (w 0xfe43388a31016 0x30126d9c5fd1205 0x31744b14e4180ce 0x25ec48249638772))) (q (q (w 0x219c486876511fe 0x21a410289009c97 0xf8e1f184289ccf 0x23dc484860311f1) (w 0x3a1e5728bdc9ce3 0x2b542364e9180a2 0x258a4a4c47d1292 0x14473849638a9a)) (q (w 0x1572748ce911d27 0x293c1df8bd719e6 0xb7e19482df1d37 0x2c8a70fce1f1175) (w 0x2b941744e9d8336 0x3a7e2a3855895cb 0xb7a6d9cdb31209 0x4dc0708bbb0a76))))) (q (q (q (q (w 0x10d429186fb0cee 0x2ffc70f80671b66 0x18ec572830306ee 0xb7e0a980511d22) (w 0x25c424d89490a75 0x145c16f83b912c6 0x3a4c31d80510182 0x25262fe890485bf)) (q (w 0xc1c0da81b11ac9 0x14474882df1ce2 0x1bc421b8cc485bf 0x2ffe5eb8a4e9777) (w 0x39c416f8cc5893e 0xfa4720405180a2 0x392407a88aa85bf 0x36ce09c813500ce))) (q (q (w 0x125c24e83d30975 0x2a8c1c7896c9d23 0x330c42b496d8772 0x3a4e5eb86f89987) (w 0x3002028c63700a1 0x268c4d2853304ca 0x1f4c2cb8da7153e 0x1f642ff85fd19f6)) (q (w 0x1bcc3a08a590e6e 0x10d429186f10dea 0x1f343db863b0faa 0x1443e387bf0fb6) (w 0x30067118c9884cb 0x1cd45c9860b0c41 0x375435486a514b2 0x14941c08295065e)))) (q (q (q (w 0x1f4c2cb8c010516 0x18ec3ea87db012a 0x17fc3e881890fb2 0x149602887bf0fb2) (w 0x159a600ce83193d 0x1d0438c8a9f134a 0xc1c600853119ea 0x2543e985970a4a)) (q (w 0x10d43e687b70f86 0x1f543ec85ff0fa2 0x1443ed87bf0c76 0x388e2fe87d68a4b) (w 0x39fc3a387d90a4a 0x304132814502be 0x1f62132c0510f8e 0x99602882650952))) (q (q (w 0x159c2f6860b1a35 0x2a6430f89a3087a 0x1c6439a851d134a 0x33d438787411396) (w 0x14c44b145258b2e 0x1f0c4028cf70a4a 0x1f643ed87cd0f6e 0x388c04a87d30faa)) (q (w 0x99431d87d90952 0x1f646b480510f7e 0x35b2132c63700a2 0x1496028826512f2) (w 0x1ac42f6c1d314e9 0x1f6413285fd0fae 0x1c9c6a14d1b80a2 0x17f43eb8d6997e6)))))))))) (q (q (q (q (q (w 0x32643ec83491a36 0x1442928303060e 0x281a028c63704ca 0x99602c851304de) (w 0xe6c31d85351d39 0x295c3d945259b76 0x37d2503c90511fe 0xe0268dc39b1b76)) (q (w 0x3a442b436386c6 0x17f43c74e238f36 0x9943b24e7f8f1a 0x17f43654e83920a) (w 0x352472b8d309d3b 0x3a1a72bc35706b2 0x17f469c4ea19a36 0x3a962fe87b09d47))) (q (q (w 0xb0a292c5730a49 0xb9424b80d90906 0x243450388668587 0x281e2fe878c8ae7) (w 0x28a41278553083d 0x3a9e39087190d36 0x1e3a754c26f18e2 0x3ab60288eab927a)) (q (w 0x127417483bb03ad 0x1714757c5db1d2a 0x395c1c082910462 0x3ac60c2824705ca) (w 0x17fc47a82650eb9 0x99617481bf1d06 0x55c637cc6f0eb9 0x3a0e750863b04ca)))) (q (q (q (w 0x3a0c24f8e1b1d61 0x3a8431d8ead030a 0x3a8431d82649d07 0x75a132ce8303ee) (w 0x127c24d82e9004e 0x119c0f68a9c83af 0x127c0eb849705d2 0x3ab41238e8304ca)) (q (w 0x8c42e241d79d42 0x7b672b83810522 0x75e75081d71ce1 0x3ab2132c3f3046d) (w 0x397c3dc42919d42 0x1716172829f1a92 0x6242e28b0f1be9 0xfa54ec39b048e))) (q (q (w 0xd8a01fc7b3029a 0xd8e0d981b10516 0x8cc1208eaf0b19 0xb942e282870702) (w 0x3a841238a9d06c6 0x39c40eb8291031a 0x25ec3ae41d79d42 0x23d442f88fb11e6)) (q (w 0xd8e31d8e4b0bfe 0x1ee42c6c5ff11c1 0x1716172829f1a72 0xe6c2e28b0f0355) (w 0x75c75083630312 0x295c3d542918522 0x23d442f88fb11e6 0xa4431d85730bfe))))) (q (w 0x39c20ebc1d71d42 0x164a0ebc1d71d42 0x10fc72a805512d6 0x1f543e78d610e8e) (w 0x523 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(4,1026919682631073927),(6,9664774160),(10,747804643539490373091471999016),(25,7969898751338826858631),(29,833258300241944710),(30,119309427933321),(31,76169189527144577037123615),(40,7121267458051624263705),(56,113809185431582),(74,1094503917570736158),(83,52174511276858908223245567086349860904),(84,1683603422718953213516427619811334),(99,12215115830),(103,1094503917571096746),(109,1504321028166901774),(125,702640713217089569),(136,309514329630138465305336471574),(153,125358218289287),(157,309519165923712737481087778833),(175,711654513232846881),(196,869295894763380881),(200,11419319741546961422224856298497859665496098856992),(205,13020487814),(206,13020520582),(207,102266998014131),(208,1859718),(210,1271288134118283426971757827006145081196797986),(212,14905419600110310195234),(213,13020504198),(214,13020536966),(215,13020602502),(222,107214464712872),(224,10847144912192706764806),(226,56523923687580201645121566),(234,8523413684433464967302),(235,5111645121197224941765799862198303),(242,16616688727486171559200521059907477510),(246,2810220605137759295411831389996376719440978064),(247,128104850071694),(249,4868293345967603203088656224075916),(251,711654512695975969),(256,2170465435547780508135207559380998),(260,13355924648406880313355),(261,10994736874783114616842),(262,10994736881380184383498),(267,102266259734699),(268,128654538801323),(269,128655344107691),(270,128655344124075),(276,212523165492200682788326650029407069528578917757329434),(277,1425454),(283,1058470170803519662),(292,1059696320886729280101571313679),(299,833262149740863630),(306,8670987648569691291822),(328,41875550217514245427649141468100419614),(333,11289920813158069854226),(338,102266796671155),(339,133053122248883),(340,133053390684339),(346,819742553087795254),(347,114859759342597481028821024),(349,517249969341432039186687935647780430217282),(350,128150416794022560659816468),(353,7969822202790015107225),(354,1013423729169260689),(362,86742825904327642453377050),(367,2292177233700854658721241505202207),(378,105563317280823),(418,2515266397298923014271456770277404),(425,9335147005211651268781),(430,873801694353506438),(434,9298023808193931870364),(442,62481017768964913116192491671568973864),(447,70730204169238078947467406),(449,1097795),(458,2515266406971510306941989988876316),(459,1085496717980950733),(461,16913424579),(470,1468229558448218118),(472,1040450824827379878),(480,1035941177416278150),(488,133605361328329),(490,133606300934345),(494,941344690694856838),(497,8855486607906504507534),(506,119860593524939),(507,1053962723422486682),(508,128657491853515),(509,128657491869899),(511,72845455256526777952116878),(512,264946977058585738679398146062),(516,129207784546474),(525,12322906976431257542726),(531,7305734908138730094727),(545,34155991763778151360233489),(548,128657491878089),(549,1562782060006162458),(555,8892357580805304238225),(559,72543814295617704243101838),(561,1522279351851835410),(566,133055538430163),(569,1094504467595583690),(571,1040455771153162409),(572,819708462857895969),(573,12765583798204147130397),(576,133605831123122),(579,73450877590707101048078537),(580,1008925627301560472),(583,62871706699349633019265160),(586,1769667),(603,8412728726838417309849),(604,32342344752912628957028366),(608,343043510440676661488564101817958190546970),(630,1094495120471482569),(634,76472970792326687528386754),(635,66196547657538609962229900),(639,9335079445721964413122),(641,990912328437964954),(648,1135030266232520860),(649,12987016787981636993041),(652,1769543),(653,103916332564659),(658,76171292811814379827167415),(665,194621209362531),(667,68613440138143526198296711),(668,16242229475),(669,16242262243),(691,11419330890557600452357785333550205835935274565666),(692,343041848662278185814620495891771715387537),(693,4464548965583463874585),(694,13282196222757367775272),(698,131957033582792),(699,128108541313192),(700,131957033337000),(710,15436914809),(712,76171292622637906039029932),(713,927828394320977935),(716,8634008573885262643335),(718,2271899778577775211286597128749090),(719,2515288693821595332952751874785324),(720,13429788193594314162220),(721,1139543212648317098),(723,596758130264273693579135918225),(724,1860105398729170958),(725,5829855740962542395422),(726,1058458625931436205),(728,1135039063399416012),(729,1135039063399415980),(730,9298240006267967209642),(732,828762948562706567),(753,1094498968963334326),(755,2535600817310809674953263623241762),(758,1094501715594895495),(760,13724918087124272185396),(761,139104530219221),(763,1080981022584717456),(764,134706416484532),(765,138554908508340),(772,1837534626316075062),(779,7708187196958688130282974519984208),(780,1020099166546597742856454406176),(781,1445681871819456526),(787,1139545412208287850),(791,16443482301),(800,14351864145614343323654),(801,1053944579131490446),(802,14499438098204019736582),(803,128658095661223),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,10551947470165694996494),(809,3023169),(810,3514655),(811,3547451),(812,1094498417932353582),(814,3547409),(815,14462490561363849658374),(817,3547417),(818,9298194897145512566875),(819,3416349),(820,3514653),(821,3547421),(822,3023135),(826,36269877760486248263516184),(827,3547423),(828,14499591230488700059682),(829,14647165183078376472610),(830,125358218469511),(831,3187043),(832,123707272953910),(833,133606032556210),(834,3186983),(837,3350823),(838,3186987),(839,2150183021712667094620374800023562),(841,11843057419692470886414),(843,3481903),(845,3547439),(846,282280554095039643588122443794),(848,3219811),(850,3383611),(851,32340979549718945017839630),(854,3121467),(855,986404327475003422),(856,10604298270),(862,3547457),(863,2434149150677748454006948261855266),(864,117570471193471488694116358),(865,3318105),(866,14942313105852063088706),(867,15436136550),(868,15052993570294320398402),(869,16241442930),(872,3023183),(874,3481935),(875,3514703),(877,34458075586179676921987090),(878,127008090243273),(880,16107225200),(881,37782916774058281973399612),(882,2842911),(884,3514715),(886,37783211944482009621430304),(887,10470080540),(891,3023201),(892,1097848),(894,15704572010),(895,3579064710499651502097),(897,1040455772629491847),(899,37783396411922745173442592),(900,2974017),(901,3416427),(902,264948790484262715057731133471),(906,13577348635934797013040),(907,1876102),(909,8966153550553756844166),(910,32342381650910976496189482),(911,13023964301730452537376),(913,103916131229862),(914,112736502093620529255030818),(915,15705358563),(916,1026942225236975816),(917,1292586425275514912),(918,9298140900131283918875),(919,3449209),(920,15503868039),(921,9298212923638247186507),(923,3416445),(924,127007754608819),(926,443220316574990212290379595807),(928,3383659),(932,2842959),(933,34156139337730741036646417),(938,11585118278274758623261),(951,10201645080),(952,133605830336563),(970,100617260490887),(971,123705729720462),(988,1026919683100868776),(989,100617059295386),(1006,15503917257),(1007,1661881594719895584),(1009,12214911030),(1011,12483346490),(1012,12885999680),(1013,11806208973589243494429),(1014,123615100291544634567647238),(1016,13825523790),(1018,14630830170),(1019,15033483360),(1021,1053945129088696474),(1023,109411771653769707727052827),(1025,34156139261156903793066016),(1026,133606166716623),(1028,12349530151),(1030,133605831188693),(1031,1135006073687965820),(1033,131957033476273),(1036,12765561280206010277917),(1037,14020088505352482938909),(1039,73451099037217024275710150),(1040,70124486732194071539032209),(1041,11806479192865420779552),(1042,1058460275534569670),(1043,8892357580805304344770),(1044,76171366594280479109267641),(1046,1058448728716075162),(1096,24181431311140196295327758),(1100,23879015370781403396653070),(1147,16242229369),(1159,133605361385670),(1160,8264925050529462878257),(1161,7121294485151041167390),(1162,864786795631353905),(1163,12322934001327489499206),(1164,100954161383896490955063366),(1165,16108011632),(1166,1026942225639678146),(1167,1884342),(1168,15101190345),(1169,86749283030412109512638496),(1170,16241836086),(1171,15436333086),(1172,3383583),(1173,2629919),(1174,1445673074652561430),(1175,11806479223652350337056),(1176,1035951069798907993),(1177,105565532897453),(1178,1292568831210160160),(1179,9298253493974487982254),(1180,10551947470165694996502),(1181,2892091),(1182,126454038732824),(1183,15436873824),(1184,117269494144196338226946082),(1185,1292568830941724704),(1186,8855473062466563088465),(1187,8264979067335235330075),(1188,16107069552),(1189,8855148803293056737310),(1190,1058472916629209118),(1191,86441775180659589822799886),(1192,1026940025743884441),(1193,3383599),(1194,16309330098),(1195,539769061058762446553242501160),(1196,13893165238),(1197,37781330205425513064038426),(1198,12282380345),(1199,126458870571104),(1200,1445681871819456550),(1201,131956899332303),(1202,8412670175645416308881),(1203,8855477612254001168582),(1204,133605428519114),(1205,127008895525006),(1206,8523422702080093708430),(1207,128658296479850),(1208,15503868111),(1209,1058448728514674830),(1210,133605831155925),(1211,11142342353119804178449),(1212,133603213639863),(1214,1094478076094898346),(1215,11806425149669892284448),(1216,225322920576877649162462814222),(1217,8855139778499468304443),(1218,792347517355601883927392223264),(1219,8670739917045080899614),(1220,126456723087424),(1221,57128644878783260614418486),(1222,11142315338119512449038),(1223,1008911880251637793),(1224,1044962120431952007),(1225,13020586118),(1226,1013423728900579470),(1227,123706803478673),(1228,1058470721632542810),(1229,10551893412126692425745),(1230,16309305557),(1231,11806479192865622130736),(1232,15503868087),(1233,14020088512500382261301),(1234,13577348635934796931113),(1235,109962371203209),(1236,1712329),(1237,72846193301955953345216706),(1238,1364608281359892494),(1239,10551974489564368805902),(1240,1026944424193155276),(1241,1445688469694529562),(1242,1094477526070321287),(1243,1445681871819423758),(1244,14508844000472858901004302),(1245,1044962122311065775),(1246,123705259687960),(1247,123707943944256),(1248,3121505),(1249,1139513522008596634),(1250,123705729695897),(1251,16912531580),(1252,10738720795),(1253,3514721),(1254,2892097),(1255,1445708812874547232),(1256,29319845686888028321480733),(1257,24181431311148993462222862),(1258,24181431293134594952708110),(1259,12215107614),(1260,1292586425543950368),(1261,309517654212968340240143417392),(1262,122407096840658888262115334),(1263,29319845722916825407553568),(1264,3383643),(1265,2892123),(1266,2842939),(1267,3416379),(1268,2580767),(1269,707150362641645626),(1270,87421711761561),(1271,3121499),(1272,127007553347786),(1273,123705662341150),(1274,138553565610048),(1275,8412728724089973891266),(1276,14765744323),(1277,1414228693312036890),(1278,13825917006),(1279,127005875388591),(1280,3481963),(1281,14315123807345938333762),(1282,1589797059895312398),(1283,133051108499480),(1284,13020618886),(1285,6899798441129872670736),(1286,1058448728581857446),(1287,195),(1288,29319698112943135964528654),(1289,1445699466153213966),(1290,1062978718233223343),(1291,16241918016),(1292,12886392896),(1293,15033172023),(1294,15033876576),(1295,39881586313959245351701369235456884768),(1296,1094504467595583658),(1297,10200997912),(1298,19647258394225192422604814),(1299,1040432131049119886),(1300,3383631),(1301,2892111),(1302,3416411),(1303,127007553347726),(1304,8634058125577939419334),(1305,24181431293125797785845777),(1306,1085494517078286505),(1307,14832607381),(1308,62871780463815627778539664),(1309,125358218264711),(1310,1044962120432017583),(1311,1040432130981970062),(1312,1134992872366907451),(1313,8486340029205837258813),(1314,8929061886975671803965),(1315,133597307232307),(1316,15503745190),(1317,19647110820264355939139598),(1318,34156139369260888915304480),(1319,1499270),(1320,66196252509633430609363084),(1321,16309330130),(1322,8486340030308973068315),(1324,3481969),(1325,8412728729037172129949),(1326,1135030266030686301),(1327,1040445877024571527),(1328,94905289007684416478355482),(1329,11806208971939372072977),(1330,19647110820272602746191886),(1331,34156139382775536758947882),(1332,29319808829428677921341469),(1333,37783211921949166198521888),(1334,65289669010057027776749704),(1335,102816753819802),(1336,1445688469694595098),(1337,19647258443769736931311642),(1338,133603213631654),(1339,16616688737389691836617105506075492358),(1340,1134993975368638494),(1341,11142315338119445266446),(1342,19647258394225192691040270),(1343,1072111691360620170398830813226),(1344,10551893420373096783894),(1345,837765196256469035),(1346,8412701705241055789210),(1347,113810192195719),(1348,129207783759915),(1349,7084261359569871495198),(1350,107215269077047),(1351,32644945066126123295170586),(1352,109411771653779054783848495),(1353,14698438810),(1354,113810124955694),(1355,8855301942176215605295),(1356,14020088508102268911676),(1357,12349530163),(1359,13577366650333239574576),(1360,122105197422654854925770786),(1361,127007486197902),(1362,1058469622188712090),(1363,8412728729038447247554),(1364,1058469622188753101),(1365,7084252354570109820987),(1366,14094229639),(1367,125359158345932),(1368,8634116677870720508108),(1369,864778549226750016),(1370,14496882823),(1371,1720521),(1372,133605965389978),(1373,15101239494),(1374,1026944424662892738),(1375,14094557319),(1376,12282282035),(1377,105565532823704),(1378,1040445326933483655),(1379,113812541137055),(1380,1035928531555958918),(1381,1094477526070542490),(1382,13577348635934797078569),(1383,16309248216),(1384,1026932878515650713),(1385,123617277192009961460531234),(1386,1058466322915647686),(1387,1094498968359362743),(1388,264946977058585753522872246294),(1389,70730278001253669131616450),(1390,11806479192865420607517),(1391,34155733486843123370377230),(1392,13356005721448725102666),(1393,1094506666350207155),(1394,15503655095),(1395,32342381650910976496230442),(1396,29319698112917294823981070),(1397,4612172457219889520669),(1398,10551803340134145040406),(1399,515043509127709532471063355532),(1400,12765709902292852490266),(1401,1013413832088191132),(1402,1562802403186245664),(1403,29319845736440270149648410),(1404,900821639964467334),(1405,1139539913509396685),(1406,87421443252366),(1407,86441553765684210439553055),(1408,1099011914909311159),(1409,29319698112943136233275424),(1410,29319698112917294823981078),(1411,13577312604388730871887),(1412,1085494518957400233),(1413,12987052816778052313120),(1414,1873550777474809888),(1415,100616656593031),(1416,6789122479188067098759),(1417,1860105399534575642),(1418,102816485294234),(1419,12281389107),(1420,10671570977),(1421,37782510927659966457446429),(1422,114363102478471),(1423,127558852616358),(1424,34156139369260889183813712),(1425,1080990919329906854),(1426,6973711533059362496566),(1427,138554774405330),(1428,111225344855148633803726895),(1429,1720409),(1430,1135040711928479954),(1431,76171292811814382176207058),(1432,1562802403186180128),(1433,104576695564619044209549341),(1434,129758143275051),(1435,100617193595046),(1436,1094503367546724535),(1437,109413689344135),(1438,11142306355109513519118),(1439,1855536378965327952),(1440,111234162421339913628229664),(1441,1139544311555596466),(1442,14020088512500382269497),(1443,1040455772629557383),(1444,94904624852840169098043423),(1445,62870046267194771252543623),(1446,12765561280205473407007),(1447,1058466873409683661),(1448,1044962121035997319),(1449,15101116569),(1450,133055538471123),(1451,1094480824873967769),(1452,1135041810500346034),(1453,29319845722916825340444701),(1454,29319845686895725909377038),(1455,240188175867049786649616834577),(1456,15101239506),(1457,601710194387062244390360170690),(1458,8855477612254001307846),(1459,869297544366366874),(1460,127008090243279),(1461,792729752825897095),(1462,96718234826095207838384153),(1463,1085463728873414798),(1464,1032515441575152628765896966170),(1465,309514329630133965006056054801),(1466,34155069322960886986653713),(1467,138554908508349),(1468,1089973926376063130),(1469,14497161351),(1470,15101214873),(1471,4612122915974116933661),(1472,309519165923766794971811274812),(1473,60147454136610015368790030),(1474,309519165923762277076787503121),(1475,9298240006267967611082),(1476,76171292834334579537576138),(1477,106664440488106),(1478,87971601719431),(1479,123705729687694),(1480,4237577169922119083631047376055497164277121058),(1481,111225787599529900205940815),(1482,1769555),(1483,34155991687204313848217632),(1484,12765709898993713274909),(1485,544757697290793403921059741836),(1486,1720391),(1487,14094033031),(1488,29319845686869884500394006),(1489,96718677800186443045756969),(1490,100065759207481),(1491,12765628834750780817487),(1492,12766097217358431739983),(1493,100957333674368742474727496),(1494,492732477980334266989899538464),(1495,98832305488410670100766730),(1496,9335079443521531822237),(1497,1558361475721683018),(1498,2744641),(1499,1135039063264878779),(1500,932345739992227975),(1501,13023838208638473871374),(1502,11806353092076122865689),(1503,1094503917571219669),(1504,1094477526137757862),(1505,14496194631),(1506,1022603758613384357447966777418),(1507,132506655146185),(1508,12214255646),(1509,8412710713539151020189),(1510,34156139261164601313984526),(1511,15436529779),(1512,8634058125027915120782),(1513,127008761110663),(1514,87421711761553),(1515,15503917191),(1516,29319845736440270149992480),(1517,8560329705972183711912),(1518,133053390708902),(1519,1089998115900416135),(1520,1085496717980852429),(1521,11806479192865622130720),(1522,11806479192865622065184),(1523,8929070911221921120426),(1524,7969817691493806317713),(1525,680007),(1526,1558296054712582215),(1527,102816686727349),(1528,8670987648019868377263),(1529,8966176069101918019757),(1530,874050953899138724460071870538),(1531,130306826453197),(1532,8412701700842472407194),(1533,1094478076094898330),(1534,53199119357155448965939336),(1535,15503917239),(1536,623995230898850858423259947176),(1537,127558852821199),(1538,34155733468823776722681870),(1539,1058466323519676623),(1540,14497210503),(1541,15503917263),(1542,113809185431598),(1543,8264961087019103297561),(1544,62871485144761566481203340),(1545,68916852301775236653883546),(1546,59845407153655643204304928),(1547,7121294492848293650486),(1548,14020088512500852293692),(1549,932345188155777078),(1550,8265136760399987286172),(1551,123616834470152191827386402),(1552,282280554205729115229634494482),(1553,1026942225639629000),(1554,14496686215),(1555,118757994520711),(1556,869296444452053046),(1557,10551947455322220896270),(1558,139098825031710),(1559,309519165923766777377276010522),(1560,114363102011527),(1561,19647258443765338347929626),(1562,19647221500734295821754394),(1563,133055538421958),(1564,1094498968359354550),(1565,126457931743375),(1566,126457931743366),(1567,133605831172274),(1568,127005942538415),(1569,106664373108870),(1570,8043465016613079097377),(1571,11806208973588706598929),(1572,14295883911),(1573,1040445877024710791),(1574,127008760971399),(1575,32340979549720044529565710),(1576,1040450824424702118),(1577,127008761307302),(1578,13893132430),(1579,8523422699330777702594),(1580,8523413689381267292294),(1581,8929260061856581927055),(1582,15369625702),(1583,1026940026213752974),(1584,1630414672719790122),(1585,1908937),(1586,8855139785649448001595),(1587,76171182131347188388020378),(1588,127008760782983),(1589,1622105),(1590,12281339943),(1591,15436218384),(1592,13577312602188029493265),(1593,8264843975289668640829),(1594,62871706577752443885592712),(1595,1026932878515314823),(1596,134156727894235),(1597,102815075917981),(1598,12987070831177165439005),(1599,1085496717980573866),(1600,554660008826812758685718421535),(1601,12322934001327489499150),(1602,7600923336362504347663),(1603,1089970077414260850),(1604,69521647212432485109850214),(1605,837768498281513018),(1606,96218006151303),(1607,1562793056464879630),(1608,106664440488070),(1609,68613661539609205741576364),(1610,873801143859667117),(1611,56523923687580202316316702),(1612,810742502202261534),(1613,864790096045736000),(1614,100617260753031),(1615,1135040711928258738),(1616,864787346394046528),(1617,873797845257543823),(1618,945857637244936334),(1619,1094503917571063974),(1620,1094503917638443174),(1621,102816753819818),(1622,139101106733120),(1623,8375664084311025746090),(1624,87421443252359),(1625,837765749569536142),(1626,1080977169931051089),(1627,8633787863964255625246),(1628,115462546514055),(1629,1008925627704213656),(1630,702645111263797276),(1631,981868288160776281),(1632,15638249640),(1633,8265123232005697019962),(1634,15503646809),(1635,12322906976431257542670),(1636,133055538061447),(1637,6899906538517589876878),(1638,96217939001479),(1639,100615985438863),(1640,8929066405421726785679),(1641,109412078534791),(1642,1139513522210095274),(1643,1135028616763613340),(1644,36574175493945280184918033),(1645,1040445325188653191),(1646,1040455770549117063),(1647,8412728724089973784721),(1648,8634067138824709456076),(1649,12987016787981905813536),(1650,1053944579802652841),(1651,8892141388778314014750),(1652,7969898751338826858641),(1653,8043492043707663343646),(1654,12765628834750780792858),(1655,990912328639144093),(1656,131957033476264),(1657,131957033476281),(1658,13355929156955920621615),(1659,9298140884736309698590),(1660,1094503917571219657),(1661,129203220455454),(1662,1135040711928242354),(1663,132501755133982),(1664,70730536080009972552138919),(1665,1135040711928217778),(1666,564562320289099202343851950216),(1667,8855364996965891448886),(1668,129758144315435),(1669,7121262966551994310710),(1670,8412728729038447386818),(1671,65288746582760457151651976),(1672,7600878300365559554063),(1673,8707921672962785788108),(1674,9298167906338033598497),(1675,1089973376687399047),(1676,564568668109027014758045581457),(1677,1135040712263794871),(1678,981886984019738766),(1679,117570471175457090184601610),(1680,9298086833846011830353),(1681,37782916841612276182507549),(1682,119860794867915),(1683,8671001163217602461900),(1684,309519165923789313519502458912),(1685,13356005721448725102634),(1686,7084252339176946802713),(1687,1135033558256984169),(1688,8707921672960638042284),(1689,106664977424559),(1690,8265069165717538734161),(1691,932341340737495070),(1692,98967590600824),(1693,39881586497180113748048260695958347808),(1694,12765628834200420999194),(1695,13355924648408021327914),(1696,37783211917454912755327005),(1697,9298253512116429856951),(1698,9664618512),(1699,8412728729038312980637),(1700,124806650757288),(1701,8412557571359201657000),(1702,8929151952371149840465),(1703,1058452577610760367),(1704,1089995916138832007),(1705,1012654900665982928595003260938),(1706,8670811983992216232071),(1707,788216805940387870),(1708,127558852329607),(1709,1053969871388590215),(1710,101167351849095),(1711,9298240006267967250602),(1713,1040432681274720431),(1714,8523422685585540047020),(1715,869298644481982494),(1716,623995230529722300724615241901),(1717,10604142622),(1718,16241639454),(1719,126456052301854),(1720,1040418382992457758),(1721,810742502202212376),(1722,1026919682631098536),(1723,16241524752),(1724,981870484633411611),(1725,86446239585456102966550542),(1726,38884340828257813667862648739894386702),(1727,8265123242997524987979),(1728,96768768655403),(1729,8929151935873978343439),(1730,8633913996085943459883),(1731,1008905284121591904),(1732,702645114417979425),(1733,711654509138894875),(1734,827014676003959742973000204302),(1735,1008885483583037465),(1736,10738720783),(1737,1035926881885814886),(1738,264946673646399610962649014289),(1739,279803768724178316658479456278),(1740,11806425149670160719904),(1741,1085496717511073962),(1742,8265069139324829949967),(1743,23878388113937700028153887),(1744,8929151952371149709393),(1745,19647110815760756311769105),(1746,8855301948225745174700),(1747,109412398870107956040917039),(1748,56826413437437686773571754),(1749,1099011913835569335),(1750,27808651491857247890653210),(1751,2454436501159933558788927737159714),(1752,8744693534779314937998),(1753,5801308950768048777592174132060182),(1754,122408351372412926619615298),(1755,123315045737123898500644930),(1756,1135040711928275127),(1757,127005942538375),(1758,8855477611151066710158),(1759,1085496716705767594),(1760,1080990919330029743),(1761,411078048925814595148352666896638757109794),(1762,1040445877024596103),(1763,106390084321065885076029457),(1764,252561531298705554139634548742),(1765,13577312602188029632529),(1766,8458542304514273450104985848602655),(1767,170157800778040553344717729201773397532706),(1768,104576031414278396255363103),(1769,129206173704365),(1770,11585037196439035723823),(1771,1135026960918650973),(1772,571985426794724513149929889846),(1773,127558852329543),(1774,710651031360953757292124667930),(1775,96768164479022),(1776,19647258389718843613388814),(1777,14020088509750865256508),(1778,932341341542989959),(1779,871585958027251676400140951584),(1780,842269349196734606),(1781,824254950418817166),(1782,8892357563211104788625),(1783,136128068075627420567365118791552516448262),(1784,15369650290),(1785,23878683284360327426474001),(1786,106664977424518),(1787,7600923328665922953231),(1788,104576695564622343550132250),(1789,9298140877039728304144),(1790,13023910258534722691104),(1791,279803768724178326555694850080),(1792,123314123386407213708361757),(1793,309517351944682983435171766286),(1794,8043708243427744768027),(1795,8633940952812857188395),(1796,792372905793825371783038238734),(1797,12215091228),(1798,1914091971288039472),(1799,66497856833787026402918545),(1800,8707655931444491026493),(1801,6863008500583537827867),(1802,66498483964537087903039633),(1803,6789217058629136621704),(1804,264946673867810079443064709137),(1805,7969822202790619119769),(1806,1053944579064004651),(1807,16242032718),(1808,8523413682784197525638),(1809,8043618171433854951451),(1810,133602945179801),(1811,1094478076094881946),(1812,6973711525362110013470),(1813,8855491110951476633678),(1814,65289853400915678606860424),(1815,1080962878159519856),(1816,7600761173241754034209),(1817,9298212975316300472413),(1818,41875144472763757057525538908229812372),(1819,7084252339176946802719),(1820,7084252339178893434944),(1821,1026919682966642856),(1822,133053122068510),(1823,10551803340134145040398),(1824,279803768576604378913216659487),(1825,1053944575439527979),(1826,106115288629401),(1827,14631223386),(1828,7600896314764337471503),(1830,8855491099955487432747),(1831,708177872841491411418101317646),(1832,16912924796),(1833,37222562414920511100912505753277169711),(1836,9664126992),(1837,12214992912),(1838,623995230455957841328267952296),(1840,12483739706),(1841,864774697848676383),(1842,711652310518341665),(1843,9298212957725321977899),(1844,16107618416),(1845,126456052252696),(1846,981883686357368922),(1847,106394327491067840591265824),(1848,1982694),(1849,981886981401468955),(1850,837753100084912186),(1851,106393072869272050417238048),(1852,1134990677303369817),(1853,1134992876058189917),(1854,871585957584286619850033029152),(1855,16241590296),(1856,711652313672720417),(1858,76170370100764090078830625),(1859,133056410632375),(1860,15436726350),(1861,940910601039015841510602686524),(1862,56826155070416369027842188),(1863,8043649714780571410522),(1864,123159531110552),(1865,15503917176),(1866,1035943376842064055),(1867,127008828440743),(1868,15436562490),(1869,8855477611151737938086),(1870,16241442937),(1871,127008962789574),(1873,98967590600819),(1874,133051376934940),(1875,111527207249060129654824974),(1876,279805884750195533073965260814),(1877,15436283928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x389417481cb0f71 0xa440c4836385ca 0x1443b587cf0c76 0xa460eb80950fa6) (w 0x1cfc32b8a9b1ba9 0xcf431d87d51532 0x1f4c148879309d6 0x75c3df87db012a)) (q (w 0xa440eb8d6c8523 0x370a0ebc1d7124e 0x1cd44d289a30ace 0x1c443a0869b0e32) (w 0x1e2410285971b4e 0x153460085310a6a 0x1de43b6878305a6 0xc0c6b9821f0f1e))) (q (q (w 0x1e2c3ba8791060e 0x1440eb83090c76 0x75c184878f127a 0xc243c78a0700a2) (w 0x75e31b805103ae 0x1e9210fc26f0885 0x1e3a148caed1272 0x36ec37c456780a2)) (q (w 0x39c22b9c5670612 0x159c2b985c596ae 0x24dc3c6456783ae 0x159c0eb82470bfa) (w 0xe6c0cd405180a2 0xc246dd8e9d1782 0x159e0eb856700a2 0xe022b9c9ad0499)))) (q (q (q (w 0x1423c1c34b030a 0x18dc2b381d70b8a 0x75e1c78df480a3 0x31922b3c59719b1) (w 0x17161028a7f153e 0x25ee3a2843f0f5d 0x287a4d1ca991191 0x25ec275833d0bfe)) (q (w 0x9bc2e249ad928a 0x17163a287ad0f5e 0xcf450f8dd512dd 0x195c52c85c509d6) (w 0x26b429186fb0dea 0x26b62ff88fa92df 0x9bc2b34a07921a 0x1d3c430886310ce))) (q (q (w 0x27943aa45678eea 0x241a50fccbf08f6 0x171210fc767043e 0x35746fa45c592f6) (w 0x5cc52bc14112f7 0x87a53fc39b00a2 0x37d210fc9071a5e 0x92a54dce95157e)) (q (w 0x1d2e137874b1512 0x1d3c3a288190eb1 0x1bc434d89e10e96 0x176c52e851f0df6) (w 0x6fc54d846108d6 0x145c48d82e505d2 0x346c53f8d890736 0xa5450f474b8c76))))) (q (q (q (q (w 0x2a6c1728acf08c2 0x127c73c8cbd1cea 0x29fc1cd8d1b0e96 0x3844728ab88e97) (w 0x1d5418d8dd5118e 0xa542b385c5067a 0x241a2e2c65705ca 0x17143b38e6712ee)) (q (w 0x1bec37a869b14b2 0x2b8c0df8cb50a46 0x29fc6c482e505d2 0x1d522e2c63b0e96) (w 0x2b8c65f8de71276 0x39d41728acf052a 0x171424f8e79197a 0x171653f8d890c76))) (q (q (w 0x32fc3aa89e51031 0x29742b3896f197a 0xa54230846b140e 0x1c9c4ce82e5165a) (w 0x29fc6c4874b0b8a 0x295a2b3c63b0a2e 0x159c74345c5941e 0x36c22b3c5671ce2)) (q (w 0x1d2e2d985b1081e 0x5f43aacccf0281 0x159e2b380511277 0xe606e8e1b0071) (w 0x17124b7cd5d149d 0x159e028856702f2 0x23324bbc5351801 0x130457b89e58bfe)))) (q (q (q (w 0x231210fc21f1a76 0x278426184c193ca 0x87c742851d0de2 0x3a241ce83f5046e) (w 0x119c2ed85590976 0x2e7c24f8cf308c2 0xbac31d8cb50936 0x38407f8023004a)) (q (w 0x293c543813f0282 0x14428b824702e6 0x23fa10fc5670612 0x176c2ae42378bfe) (w 0x287e2ff87aa93cb 0x11ac63c8abf1051 0x159e1be85669053 0x293c52bc46b173d))) (q (q (w 0x159c09f81410212 0x397210fc051043e 0x1c5c183839b035a 0x14449d821e8e2f) (w 0x50249dce87043f 0x91c2b3893b18b6 0x22ea10fc21f00a2 0x1d8a2b3c76500ba)) (q (w 0x741ee493b9b06 0x1ee03d8d3687bb 0x2ae253fc247152d 0x23846444a878a8e) (w 0x169e14485a69513 0x179a35fc53f0d7d 0x15042ce41998332 0x167e2a0859e8b3b)))))) (q (q (q (q (q (w 0x304a2f3c1551b45 0x68c6d74a979526 0x5e60bc81408347 0x6622d3c3510b4d) (w 0xcdc4ed41998a86 0x2a6e0b28b1a93b7 0x50254ec4370839 0x50a576c13f19a2)) (q (w 0x3324527496f92de 0xdf4174896f0206 0x30da4b7c21f00a2 0x2bb258dcb9f004a) (w 0x146028821f12de 0xd246b481d30e2d 0xa8c53a82e50b22 0x110a028c21f00a2))) (q (q (w 0x30ec68e421f8aca 0x25be31b80508887 0x2bb646d85fd11b1 0x23125abc3571b0d) (w 0x2832600c7ab01d6 0x73c5914a0d8386 0x8545db8b8a9827 0x2e664f08b98976f)) (q (w 0x11ac5548abd092d 0x29741f389689553 0x165c6178a8f09aa 0x1f2c46a833d01ce) (w 0xc6a61bc7a710b2 0x322619e8c6581ce 0x30de46e8c3711ad 0x20166ca8805117d)))) (q (q (q (w 0xefc67989e505d5 0x293c5cf8bd703a6 0x23524f2c5c50282 0xea265ec8591ca6) (w 0x127c5ca46dd8dba 0x20bc4b788dc997f 0x33264068b2c905f 0x1a7434380030381)) (q (w 0x33d2001c1970cf2 0x76c001853d0a82 0xc741288227055e 0xe102898d1692) (w 0x19cc4f3870b0d2e 0x10aa0cbc0f50cde 0x2c1c6838f00fa 0x76e14a8b4880fb))) (q (q (w 0x1f643e5821f0e8d 0x89e4f18cec843f 0x3ac157c4dd19c6 0x362c6bc87c88a7b) (w 0x33460758cec93c7 0x2bfa66cc05d1319 0x236a68dc067032e 0x25bc5764d1d8bfa)) (q (w 0x144a576c22b0c7a 0x25bc49f451382ae 0x18dc49b8aec9a5f 0x18f4697822a926f) (w 0x34bc1be8ae49a5f 0x23544028cbc95cb 0x20163ad885911ae 0x2b944f28525186d))))) (q (q (q (q (w 0x18dc31d8d2f15da 0x24dc115896f0c7a 0x24446c788048a4b 0x2444729480591ae) (w 0x2b8c14f87b90312 0x235417482e50396 0x216446888d70456 0x1ee40c481ec95c7)) (q (w 0xba417281cb053e 0x20bc2928ae30a6a 0x34bc5768ae511a2 0x25bc31e86370c76) (w 0x16c20f6c9370456 0x26c10e8245081e 0x33cc2af403b8076 0xec5eb81d3077e))) (q (q (w 0x1e0461b88050092 0xc1c72e897706ee 0x1f2c0f6837b0612 0x2bb46978ae513ca) (w 0x24dc115896f11a2 0x18f431d8637105e 0xddc6b485908077 0x39c431b82a312f2)) (q (w 0x324c1078da883db 0x3704620837b06ee 0x7b601d863b03da 0xa7c54485ff1a71) (w 0x39c4172827d04ee 0x16e44c9421d8076 0x39c41cd821d0076 0x364a10ec2e50c6e)))) (q (q (q (w 0x310401d42778bfe 0x6742da421d843a 0x87431b87168a4b 0x194446245919ce2) (w 0x127c49185ff124e 0x2f7465c849b08d6 0x1d4740802500aa 0x9740358e9900f2)) (q (w 0x164401d837b039a 0x874184863b03da 0x3a34414810a8b63 0x84411a803f0e4e) (w 0xa542d88d390fb2 0x9645ee82eb00ea 0x18dc2c881cd04ba 0xdec18181ed0076))) (q (q (w 0xddc183830906fa 0x176c398403f843a 0x18dc0f6c71705d6 0x96464982110a76) (w 0xfc609837b039e 0x18ec10e83070076 0xc2631e893f007f 0x96410881ed0a75)) (q (w 0x361c18481cf1826 0xc0c1bd8307007e 0x18ec31e803b043a 0x17fc363403b8c6e) (w 0x398c73287c0807f 0x8760b4875083db 0xc0e427816b0ee9 0xe6c0d08d431be9))))))) (q (q (q (q (q (q (w 0xc260378afc860f 0x29f21bbc4350835 0xcb419481fd065e 0xdf607e86ee86f7) (w 0x25fa2c8c96106e1 0x1f7c2e045b18d7a 0x1bec30985b08b6b 0x16c613685230b6a)) (q (w 0x18542e0865312fd 0x1dda2dac26d0c22 0x38dc3e0421d843a 0x1c5e26e8ce28b73) (w 0x2fc23780c11d21 0x1c36f866108c6 0x194400980a50c9a 0x1bec23086771272))) (q (q (w 0x3d428b851f15ee 0xdcc30985c088df 0x201671c88708fbf 0x16e40b281590f25) (w 0x21bc0ac87c68b73 0x20be27e84ce9053 0x248e43b81590fa1 0x34f443749378bfe)) (q (w 0x1ac24b0c87910e2 0x27524bbc7e902b2 0x1be22a7c54f0aa2 0x29436d4551807e) (w 0x18cc48540a588e2 0x2a262ff88c493ab 0x136c571c3370e0d 0x264c2d18d0295cb)))) (q (q (q (w 0x168e0d0819d035e 0x2bb614081c304b1 0x23ea57ec92f1b9d 0x30de2ff887715c6) (w 0x19944624c939d32 0x1d0a332c5ff1926 0x1f1a649c16d02d6 0xdf265ec7d319da)) (q (w 0x1bba697c7e902ca 0x20342864d3782ca 0x1e740b187509a77 0x56443a40fb81f6) (w 0xcdc6e641638f9e 0x2c5c18d4d6193ce 0x2c5e35d86ab06de 0x2b526b4c2951ba9))) (q (q (w 0x16626b9c3f317f2 0x14ac2144599839a 0xb9c6b282a89b07 0x15e467981b30362) (w 0x11b455f4d898a8e 0x33cc1734c499892 0xb9e62985db0abe 0x11044fb84671361)) (q (w 0x363e24180d69363 0xe3e1c6838f0849 0x26de4bf826d136d 0x259a5b2ce9f16c9) (w 0x2da26cac4910a76 0x22941d44da388ce 0x14ea6d3c4b111de 0x36a64b189f107e6))))) (q (q (q (q (w 0x36be4f884071561 0x20345968729170d 0x4ee21c813a9b63 0x20e4422874d1062) (w 0x4fa6ddc847109a 0x5843a14dcf8206 0x231c61788569bcf 0xe8c2348ce0985f)) (q (w 0x5740b3874488d3 0x379e6f3876899c3 0x2c8a292c1ad0a49 0x14926fac19b0356) (w 0x8ec02945258342 0x38de1a18a989c37 0x315a71cc1670019 0x211a725c90f092a))) (q (q (w 0x394e41c874d1b96 0x21844318e3710d1 0x22741d44e558f36 0x194c1b6489d91ce) (w 0x37416480b28ca7 0x33846f340b381ae 0x379e17a883299c3 0x240445e8ced119d)) (q (w 0x268e4d188c69caf 0x2204691c5971a45 0x1e74438887910de 0x348c3ea4e5d90f6) (w 0x1f243e387d30f26 0x5540a587449a47 0x39e607a84c29cbf 0x1df413a82ff13b5)))) (q (q (q (w 0x22dc3ab88bb10de 0xcdc2b549db9c56 0x21e447f87891c57 0x30941e04e8191aa) (w 0x23fa741c1430936 0x1482742c8450c02 0x3a3646e888102da 0x1f043ec8e2b0ed5)) (q (w 0x181c4794e918f96 0x20a44564e9d908a 0x3a7e0ac88709053 0x23344388e2b0efd) (w 0x5b43ab4e2b917e 0x1d7a750c8ad10de 0x28c34e4ead82da 0x3ac63748b169d5f))) (q (q (w 0x39a274fce9f0f91 0x3ace4f087351532 0x3ad61f48d8b1b59 0x3ade3e4814b0f49) (w 0x1e743bb81470f81 0x3ae60a88768828f 0xfa4075833d1b59 0x31166228870867b)) (q (w 0x3aee43883371345 0x1f5275ec05d13a5 0x33b275fc8c91ba2 0x1d044f083e90ffe) (w 0x1d3c65887e68fff 0x3b06427830302da 0x1452761c15110d9 0x2d8c29a8413101a)))))) (q (q (q (q (q (w 0x3ad61028eb49d8b 0x35f457f82951bb9 0x1f4c3d680670296 0x35f619b8d8b1d6a) (w 0x377610283371be5 0x2dc2693c5451a4d 0x2b940c849fb93f6 0x3ad661287f08323)) (q (w 0xe7e1ce839f0a19 0x1df40b78eb50281 0x21bc19b88bb0ad6 0x18e428884d5115a) (w 0x161452384be9d6b 0x1a941f482051baa 0x642523c74113c2 0x150c52388d5112e))) (q (q (w 0x1acc35a87370c46 0x64619b85cf17ca 0x2352040cc250101 0x32c437e4a479d5a) (w 0x2eee5dd85209bab 0x2eca756c43700ba 0x2a743698497145a 0x39f446d4bb380ba)) (q (w 0x2f8c35d89cb0c02 0x1eec73ec0c7174a 0x340a3ddc11302de 0xf0465187390342) (w 0x125c646849b0282 0x14443dd8ca3873e 0x14440b78ca28f77 0x1be03781409947)))) (q (q (q (w 0x18e428887bb02e2 0x1d6c57287648f77 0x8144e48dac9d8f 0x3a024e4c33707d2) (w 0x3b1c0b889c91baa 0x1eec115819104d6 0x18e428885b709aa 0x1c1c46641919d6a)) (q (w 0x18e426a8191117e 0x59c3ad4191866e 0x1bc3ddcc930f02 0x5024e4c1451946) (w 0x324e0a280818102 0x36b26eac16b0fed 0x180447f8e1d07d2 0x32c43fa4e81862a))) (q (q (w 0x2c640708e811c56 0x27246498755018e 0x135419b8191028a 0x19920c8ceb50c72) (w 0x21cc18a8a1917fe 0x328c11549c990fe 0x13540b48bb30eee 0x28620b4c87310e2)) (q (w 0x5a43a88bb38eaa 0x21e41f489c9028a 0x18e475a819110e2 0xf042ed8c9c82d3) (w 0x104c2038b630b16 0x125c24d847f0a1a 0x328c7158e7d073e 0x5bc040419189aa))))) (q (q (q (q (w 0xf042ed8b3a8103 0x104c2038b630b16 0x125c24d847f0a1a 0x39f471549c9873e) (w 0x144426a81910102 0x309c2d140819392 0x144404081710323 0x642040c1690c72)) (q (w 0x2060b48081028a 0x5a404089c91431 0x23ea040c63b0c72 0x2e5425f41698c0e) (w 0x1d9c74686f113c2 0x22f41f488dd1a42 0x271c5eb81688323 0x6440b88755109a))) (q (q (w 0x24044e48e508323 0x18e428884d50322 0x20631d8081119e 0x64645687071175) (w 0x266c4e4c6e519d9 0x2e56035819c9677 0x34ea649ce9f117d 0x328e5b185350826)) (q (w 0x1acc35a86a513f5 0x10dc4ec899a93f7 0x1f2c57287d893b3 0x38ae7588cec9a77) (w 0x39f607a88d5143a 0xb643748b171095 0x1ad456c8ced17c6 0x39f43838d6111fe)))) (q (q (q (w 0xcdc69d80f50322 0x1541ff8c9895b3 0x1b9c20686d50842 0x11fc1d584bf0a1a) (w 0x125c24d8be908c2 0x3a441f489d71c4a 0x263c0a285110fa6 0x34ee26a8ad91052)) (q (w 0x28742ff8bff11a5 0x2b6469d815911b6 0x19c1154ad989aa 0x17fc5ff88769a77) (w 0x2b6656c887f1432 0x112e07a844b1cf1 0x21fa746c337124e 0x7f474689899312))) (q (q (w 0x143420984070b1e 0x328c24b846108fe 0x18e404084d515b2 0x3a7c57188cc95b3) (w 0x135456c88bf10e2 0x332256cc0810c72 0x181c41d4cc98a62 0x2b6631d8ad89d1b)) (q (w 0x24347288a270cc9 0x2bfc02a822b050a 0x395c37586771c9e 0x5644ec8767062a) (w 0x1f6c46780f51102 0x289e26a88dd117a 0x18e45138ca3140d 0x20631d8ad90102)))))))) (q (q (q (q (q (q (q (w 0x289e43783371d15 0x27940bd817f13b5 0x1f1c45d86011072 0x23fc09d876493b7) (w 0x28647348dbb0c02 0x14a44f2413b862a 0x33b209dc13b15b3 0x5843af8dbb9d66)) (q (w 0x1b72727c33701d6 0x2e0474246dd94a6 0x140428286dd08c2 0x39a419b8e4f1c16) (w 0x4ec0a289e51432 0x4ee26a808113b6 0x124c280850518ad 0x2bac2308e0b14a6))) (q (q (w 0x3a141f485971702 0x135450c8e69066e 0x4ec0bf89e498af 0x20426a89db18ae) (w 0x2e0423086dc8277 0x1f4c2808505066e 0x4ec69187d50f82 0x4ee04084d513b6)) (q (w 0x1a7424582ab0bf5 0xa5405584610bc2 0xc7418d8e790406 0x1af432b89e11746) (w 0xcdc300873f0e6a 0x22d443788bb144e 0x173c26a88af116e 0x6846e040ab81ea)))) (q (q (q (w 0x80e26a8d7d0456 0x15144edc7dd14b5 0x188c14a85e50bbe 0x278432b87350636) (w 0x1b742308e790dd6 0xcdc10185010a0a 0x3d4098808109aa 0x764609420397ae)) (q (w 0xcec29881990456 0x2e042bf8a910c3e 0x27842308a010e6a 0x165c67686dd0dce) (w 0x21e4280850507d2 0x80c72e887b10fe 0x4ec07a80ab18ae 0x2ae04084d50a9a))) (q (q (w 0x335c09dc1091d05 0x5046128a088407 0x188a101c20302ea 0x26223b8c31b0ee2) (w 0x195c39a8771066e 0x3d473c86eb13c2 0x247c10189e5924e 0x1c9c4068b2d08c2)) (q (w 0x2ae18a84d50156 0xa5411582ed1ac5 0xc6c617814b15ba 0xcdc18a8d790f4a) (w 0x231456c87c913b6 0x1af432b8e470bfe 0x21c475d88cd0e7e 0x135405588c31192))))) (q (q (q (q (w 0xeac20d40ab8102 0x118439a84931452 0x3a1421a8b811532 0x309a406ca1d1cd2) (w 0x3acc6e84a278226 0x18fa56cc9d71d0a 0x18f4055c0810156 0x309e01d89fc9747)) (q (w 0x78c30b880b0d7d 0x14742dd8a9f079e 0x1ffc37887190e6a 0xcec21a854d0b2e) (w 0x247c7348e850672 0x309c01d880d143a 0x2ac04084d51746 0x78c01d8e4683c7))) (q (q (w 0xf9c37140ab8156 0x183c5f141e388c2 0x33ec35e814b1a82 0x118440c82030dd6) (w 0x125c48f87ab10ee 0x17fc18a84d51d8a 0x16540f143398156 0x2d8c59781e39712)) (q (w 0x239c43d88f5066e 0x78c36e433b89aa 0x1cd20f1c4d516c6 0x237c5c885bb9626) (w 0x21dc07a87fd1126 0xf0c67d80f513f6 0x247c4708a5b0406 0xcec18a84d503c6)))) (q (q (q (w 0x17fc19c85010a0a 0x21da19dc0810156 0xcec19b887513b6 0x19d219cc5ff0672) (w 0xadc2cd81e10186 0xa445f1810f17ca 0x19ac39a814b1036 0x1bac4f087d90cee)) (q (w 0xb4c4fd88190406 0x125c48f80eb08c2 0xc5426a8ec50f66 0xcdc04089050156) (w 0x3aba061c33910fe 0x2f8c5f2893903c2 0x48c13c82448523 0xedc69c8ac9146e))) (q (q (w 0x2d4c5f480d71a1e 0x5443b2878f006e 0xac4148814502aa 0x19dc32b831b052a) (w 0x39e422586eb03fa 0x23b42e7849708c2 0x27ec16988ef14b6 0xa4626a833701ea)) (q (w 0x278418e8b350989 0x188c39f87350cae 0x13542ca859b0522 0x1892148c0f5066e) (w 0x1f6407a82910b76 0x14140f1891f0406 0x21fc19b80c30a02 0xc5426a8339120a)))))) (q (q (q (q (q (w 0x1d72061c0ab0102 0x5b40a289230eaa 0x17fc46988770cca 0x15420f1c315123e) (w 0x338a101ce83144e 0x1f646b081590de6 0x22ec482887f0406 0xe7c65181e311b6)) (q (w 0x20426a80c30a22 0x151468140c38156 0x18f406141e38376 0xa4601d891e8407) (w 0x30c10182b19946 0x104c1fa40c38156 0x17fc4628b63170e 0x2ac06188cd1332))) (q (q (w 0x10c436d40818102 0x20e2055c471085e 0x33b2061c8b30c0e 0x3732101ca9913de) (w 0xcee337833993ce 0x14c432b81db0bbd 0xfa4676870d0dd6 0xb6c5a441db81ea)) (q (w 0x54c05c8d968897 0x16ee65b87d48b37 0x271a311cc251695 0x2d32332c08117ae) (w 0x281a335c1591662 0x3ae2040c0810cca 0x149c04046658296 0x1c1c0348ea08e1b)))) (q (q (q (w 0x22b40b781410fe2 0x1c1a3fec86f066e 0xcdc45687fd1052 0xbaa3fec8bb10de) (w 0x31a4011880d8bb6 0x3a0240cca4f173e 0x1be46468a19066e 0x38440c80c70c02)) (q (w 0x206e0b7813f0282 0xcdc3838e7d0f95 0x11e623c8a1c9053 0x36b40e782851b01) (w 0x3d40ed83e90456 0x8aa43bc7cb11aa 0x310414a81bf189e 0x15406982e505d2))) (q (q (w 0x1f4c67380970136 0x38942fd887702b2 0x20a40a2898f08f2 0x11e6300863f066e) (w 0x310414280d31901 0x76c378822b0a3e 0x1bfc2fd89e10ea2 0xfa407a8e25169a)) (q (w 0x21cc43c87c11066 0x18fc24f860108f2 0x35840ac8b0c83b7 0x11e643f88db0fb2) (w 0x1ff424f881b03b6 0x1054206851109aa 0x121425d8ca30a1a 0x76e040870d073e))))) (q (q (q (q (w 0x5bc0a088191c8d 0x105474f8706882b 0x233443888bf066e 0x144426a84bb03b6) (w 0x1c340408485073e 0xc7c19b8e0683b7 0x1d414a87710456 0x282467e86570e6a)) (q (w 0x130c48f86eb13c2 0x5bc09f814101c2 0x1c9c4f244158e4e 0x2cb423084c1082a) (w 0x24ca20ac4bb0e4e 0x8c10b80d505d6 0x168c2ed8075003a 0x4fc0a081191876))) (q (q (w 0x18fc0b7858b0b1e 0x46624284bb062a 0x11e44af8937186d 0x104c24f84d50232) (w 0x135420a84c1080e 0x1214286839f0a22 0x4660ed870d0102 0x1f4a0edc1451b21)) (q (w 0x44c0a04217974e 0xec50e44158286 0x1bf42308b9e88f3 0x39a22c5cced0986) (w 0x1bc428e84350c76 0xec4fe858b13c2 0x5e409f80e11c8e 0x4620bcc1850076)))) (q (q (q (w 0x18ec08c458b984e 0x10d43ff8b3e8ee3 0x39a47428ad90b2e 0x5e401d858b0ee2) (w 0x11e41cf84850976 0x127c38685110232 0xec72384d50102 0x165c54841798232)) (q (w 0x22ac21a88c88b17 0x46415881788ee3 0x3afc47e41198e1a 0xac61f48ae082f3) (w 0x39423fece8d1189 0x1ffe0b781411032 0x206e0ac8af51699 0xfa440d87ff0fb5))) (q (q (w 0x237444088bd1202 0x26b23ffca07119e 0x12ec48687ff1946 0xe7c288849f09aa) (w 0x1c3408c8081090a 0x1c3601d8e508103 0x1eca040c0810232 0x290c19a81198bfe)) (q (w 0x247c18a8b170fff 0x23ca414c4c30dd2 0x5543ab4237846e 0x31da43bc86f0f8e) (w 0x18d404048b3876e 0x382c6688e8491e7 0x382a49bc9e11c8e 0x266650e8a1902ca))))))) (q (q (q (q (q (q (w 0x15140da854717b5 0x126c02a8b8293cb 0x135411b841507d2 0x18cc04049ef8982) (w 0x289e5eb87f093f7 0x382c742853d1439 0x20346e04a439cd2 0x293c5214a91839e)) (q (w 0xcd46d64a4397ae 0x35fc1028ad981d6 0x16c257ac8d50f4e 0x14f443d4b0d8b6a) (w 0x289a589c8790f3a 0x2a441154a439486 0x27441368e47092e 0x1e9445f88c9086a))) (q (q (w 0x290e5138a4310e2 0x290e5218bff1331 0x17cc287839d0275 0x20426a8a430e4e) (w 0x290e4fd88f3062a 0x22c4598c7dd1761 0xfa45fa8ce2966b 0x2cfe7348e85143a)) (q (w 0x1b9c36a8519122d 0x3a1450e83e9097e 0x118426a8bff1cd2 0x2cd428585090dba) (w 0x14644618b308a33 0x20452189fb11e6 0x290c4f78e888a33 0x146628c849708c2)))) (q (q (q (w 0x39f24f7ca271d11 0x21cc3d387cb066a 0xcd430a836e944f 0x1bc467187af120a) (w 0x2bdc37589e10d7a 0x2c4c24b84610986 0x1f2a513cd8b144e 0x16e443987a70296)) (q (w 0x290c51389ee9487 0x272c58b8e4693df 0x232419a8d7919c6 0x21c43d288bf0f92) (w 0x27ec52189ef1156 0x27be28c88f309aa 0x85a513c8d11661 0x1f7444e42179cf2))) (q (q (w 0x85c4f086f119c6 0x1b742308a27166a 0x1354040850b0a12 0x234c48b88f48a13) (w 0x1b541d589190bfe 0xfa467686e70936 0x3a24493823701ea 0x2862284c4d50a12)) (q (w 0x2cc244ec9d702b2 0x24fa0b1ca2702c6 0x23d6493898902b2 0x23cc040850902c6) (w 0x58e4fd89ef0a32 0x391c2ff8bff1189 0x38aa0b1c163119a 0x1f043e989d7066a))))) (q (q (q (q (w 0x972284cd8b0f26 0x18b45b14519850a 0x3ac08c8c0091e7 0x262424b84611052) (w 0x58c04084d511e6 0x1ffe18a87fe8233 0x236c0b188f312bd 0x46608c80810a0e)) (q (w 0x14d420985f30a1d 0x18d445f45f396c6 0x307208cc0810232 0xc5409d4919873a) (w 0x2040b185f31232 0x26224f7c1190a2e 0x27bc2608d8b1052 0x13542f9849708c2))) (q (q (w 0x46428b81630102 0x21bc21a8cac8233 0x105461285509053 0x289e479808093df) (w 0x2c4e3e384350fa9 0x15422c6c58d11dd 0x289c2c68bb116f6 0x4660b180810232)) (q (w 0x2044798635127d 0x246409d4a2782c6 0x58c08c85b911e6 0x289c28b83150102) (w 0x4ec47989ee8277 0x249a09dc08102c6 0x23cc09d898902b2 0x2040b18119144e)))) (q (q (q (w 0x1eec10e88728233 0x58e303883c8277 0x3dc6418baf1755 0x17fc1f4841b01f2) (w 0x1f643db87d3197a 0x85e21a82170712 0x46604086370231 0x21ba10ecaf510e5)) (q (w 0x24dc37845b99c62 0x24de4cc89fd0a3e 0x96435e826106d9 0x73c37581fd05da) (w 0x234c6768dad1882 0x35fc07583350456 0x1e9c10e8a1d0bfe 0x236c46a88ad10e6))) (q (q (w 0x87608c852709aa 0xcd428f89cb162d 0x21bc70287a30b72 0x8dc5d484428b73) (w 0x2a4440c8ca48887 0x1bc44f084431882 0x127c1848cb50a3a 0x184400846e8887)) (q (w 0x19dc4f08d7b19da 0x142437d86f10712 0x290c6c5851f15ee 0xb4c18a85cf0886) (w 0x110e24f89370b72 0x3ac0a18ccf0e89 0xfa46768ead01c2 0x23f41368a6888df)))))) (q (q (q (q (q (w 0x11ba284c8790f5a 0x11be28f86f113c2 0x2b7c6d6898310f5 0x50409f805501c2) (w 0x8141f4846f028a 0x362c113851e88df 0x8ac284846f1486 0x87449b85b90886)) (q (w 0x12ec4fd849f09aa 0x46429384851232 0x163c10887b8843b 0x84664e8e25161e) (w 0xdb42e086130f65 0x844115826d13a2 0x1bec37a86bd14b2 0x1ffc2a884350a3a))) (q (q (w 0x247c4c4891b1d12 0x135410e85f3127e 0x246425d89fb093e 0x143c2038413074a) (w 0x46424280810a4e 0xba40e6803e8423 0xbb4179883b1882 0x1bec11586bd06de)) (q (w 0xcd45ad851f04da 0x22fc3d288c902ca 0x149c10888cd10e2 0x27ec08c849f09aa) (w 0x333c69a89d28423 0x876456841500aa 0x8743e581511a35 0x28f4115826d040a)))) (q (q (q (w 0x287430085ff11a6 0x22b42e788d51afe 0x257a10ec8db0f02 0xf7c1e9821d19f2) (w 0x21cc46b8bb112a2 0x27ec08c88d111b6 0x204108850b0a0e 0x14cc0ca8584843b)) (q (w 0x3e407b86a10c8a 0x33b41c280170d9a 0x27843a089171756 0x2b7c28e86f11452) (w 0x39a42a683e9086a 0x5e48f8e8513fa 0x28f428f8dfd0455 0x1df4744816b05fe))) (q (q (w 0x3de43788bb116e 0xfa4213881b124d 0x28f411b89890aa2 0x277c18b8a0481f3) (w 0x32d43dd8af70a3a 0x154667846114fe 0x89e26a8415155e 0x278457f821702f1)) (q (w 0x1bec37886771452 0x13541138e650a3e 0x15420a8c8482f3 0x21e443d83e915be) (w 0x3dc07c822b02f2 0xf7c1f083d3002e 0x135425d83a10786 0x5e242849f0b9e))))) (q (q (q (q (w 0x294c2c6849116c9 0x46400b89510a8a 0x844285850713f6 0x8aa00bc21d0102) (w 0x39e44938227084e 0x2abc378846113c2 0x3a242a884350a3a 0x33e448f89891236)) (q (w 0x12ec1d083e107a6 0x3de242849f09aa 0x25442a48b630b19 0x46410e801701ee) (w 0x844285850713f6 0x28f472340178102 0x17fc6ff88c50456 0xf4c622877f05fe))) (q (q (w 0x23245d8895107be 0x22ac4668871117e 0x141c28580171186 0x20426a89fb0422) (w 0x28f411540178232 0x3e65d2837281ef 0x5e0408637002d 0xe442ee86290735)) (q (w 0x5e00b80818726 0x46658082a316b1 0xac20bcc6390a21 0x8463a08b2d0a62) (w 0x39545c0873508c2 0x1e6c42788630686 0x85e42a886110d2 0x3a147348e371c15)))) (q (q (q (w 0xdbc35a87371ca2 0x1dba10eca19174a 0x1e4a113c6ef02ba 0x33821e1c76b02ba) (w 0x89e113814100d2 0x19941e143e19432 0xd0c7284147828e 0x286410e83c39c16)) (q (w 0x2f5c183421d89aa 0x5e410b821d082b 0x144429384d5002e 0x1c9c6dc821c884f) (w 0x5c0bc8217084e 0x1d541f0421d89aa 0x1ddc3ce815b0ea2 0x14a410e8147044e))) (q (q (w 0xd0c101421d8a22 0x271c37e87f10fd2 0x309407086e106fa 0x12cc0bd8b8f027e) (w 0xdf6294851082f7 0x27f47288dbb1d09 0xf840748e0a87c3 0x135450c83c313ae)) (q (w 0x14440bd84b3082a 0x350c161417b89aa 0xdf40bd8727123e 0x5c10b821d0966) (w 0x5ee26a851102f2 0xe9c1d1847f155d 0x2d820bdc17b042f 0x5c74c421d88fe))))))))) (q (q (q (q (q (q (q (q (w 0x1c6a161c17b1d8a 0x28221d3ca75156a 0xf0e48f8141136a 0x2bcc53782e5123d) (w 0x16b42ed81070652 0xb0c31c8497170e 0x3b1410e8515080e 0xf0c293817b0a22)) (q (w 0x14440bd8ec50586 0x7f42b9417b86fa 0x1ed40a58880843b 0x391c1768c408587) (w 0x335c6cc865906de 0x268c39f86bd0a22 0x21c446787a50686 0x4fa1e1c8c909aa))) (q (q (w 0x1f243bf8b8f1416 0xf860a5815d02c2 0xdf41f083c31511 0x5c42b851102f2) (w 0x5ec43887a5119a 0x5e47628a8882f3 0x144431e817b119a 0x5a60b4884c82f3)) (q (w 0x5ee0ce832b0fcd 0x21641bec3e91d59 0x2154430822b0e9e 0x5ee5eb817a8787) (w 0xf861cf84850975 0x47c00b816f02f6 0x10560bc86390226 0x109e150820f0f71)))) (q (q (q (w 0x5ea221c43716bd 0x5e4089811f002e 0xefc51a800882f7 0xca41ae820f0542) (w 0x2dc4ee435d8656 0xdcc6d981371542 0x147c37d86bd0cee 0x1c1c73a82ff067e)) (q (w 0x392442c877510ce 0x216c428884f0f7e 0xadc4a0446f8fca 0x215c5fd8e468a13) (w 0x5c1ae8e608a23 0x31041d28113023e 0x121428683e101a2 0xd760bd81790c72))) (q (q (w 0x1a644e5851f1439 0x9341358e5a890b 0x2864242832b03fa 0x127c26a83c317f6) (w 0x8ac2c985110456 0x5ec1f0818306ba 0x44c08f8145002e 0x47e20a81790c72)) (q (w 0x33b402180570151 0x28a44f0841d097e 0xfa421b85210de2 0x10c037874e8087) (w 0x21443f2810d0262 0x9645ca825c80af 0x1d3c7308285039e 0x135402b87bf0886))))) (q (q (q (q (w 0x21841f4863910b2 0x1efc184874e80af 0x15c181815902da 0x47c42a884f10b2) (w 0x15e00b81790c72 0x1f0c3db80430e8d 0xfa474240438fa6 0x27f40218e5b0886)) (q (w 0x109c194406f943a 0x135403740a98656 0x47c02b8c7b021a 0x5ee00b81790c72) (w 0x5ec181c2a313fd 0x7445b5417b80ae 0xa141f0cc9106bb 0x263a0bdc17b082b))) (q (q (w 0x15c63d817b082a 0x15e0bc8639023e 0x5c42b83031c8d 0x18e41e1405780ae) (w 0x38459d417b89aa 0x1bc13582a306f6 0x2354439875b0f96 0x8721e1c593115a)) (q (w 0xcbc1bd897d01c2 0x1f1c3ab819104d6 0x1d7a0c8c2a30b26 0x8764ec81371392) (w 0xcbc13587070ec9 0x8740708bfb06f6 0xa8c2c981910086 0x21e41be87508087)))) (q (q (q (w 0xdf43b3419190de 0x64402188bd1202 0x31ec11583c300de 0x13540bd8639021a) (w 0x15c08f8179002e 0x1be3aa8e608087 0xd8a0bdc9c9026d 0x389442e8c8b0616)) (q (w 0x103440c83fe8323 0x124093848d0a1a 0x20c40bd80e10322 0x11bc3838601065e) (w 0x219c03787bf1c92 0x8ac021811f09aa 0x21a442a886100ae 0x5e431c8859109e))) (q (q (w 0x264c3fd406f802e 0x87602482188323 0x25c04d801d1325 0x49c246850d081a) (w 0xcac1508ded043a 0x384383832f0652 0x8ac0338e8502f6 0x2ac28f412789aa)) (q (w 0x1b5437884bf083a 0x19bc3398929145a 0x126c2308b828157 0x1cdc284421d892e) (w 0x1bec379824f0d7a 0x87424f851f090a 0x2ac54082dd1a3e 0x202c45188ed1096)))))) (q (q (q (q (q (w 0x5ec07980ef024e 0x275c0338e8507d2 0x28744f285cf13fa 0x47c0218c7b0456) (w 0x5e402b806f0c72 0x10e7288a1909aa 0xcb2055c19d12f9 0x2ac08e83510432)) (q (w 0x10c077c2a30bda 0x10e037805702f2 0x17b4055832f0e0d 0x22fc42b88cd1c8e) (w 0x10c46788710c72 0x1efa021c01709aa 0x213c42c81591d82 0x49e31c8a1c80df))) (q (q (w 0x22740bc811f18f5 0x5c31c806f024e 0x10c03780ef0086 0x5c0bc80570c72) (w 0x3a646dc891f0087 0x10e0218727002e 0x27b202bc16311a5 0x18ec02140ef81fa)) (q (w 0x187c56681988087 0x296450087350562 0x12fc1a086e713c2 0x47e2cb83e91702) (w 0x14042828d470db9 0x1cd430b8b9282c7 0x1c3c3a089cb0e32 0xac20ccc4350b2e)))) (q (q (q (w 0x58c42c81991992 0x218c433811f08c2 0x21544308869109e 0xd8e2a684d510ba) (w 0x39a43738a010561 0x394474283e9097e 0x118426a853113fa 0xdf629389da86f7)) (q (w 0x21d4473811f11dd 0x27f4728837d11ca 0xdec2f681a0823f 0x47a0b1c54502c6) (w 0x2cb4230854d09aa 0x2aa08fc50102c6 0x47c2f68b010c5e 0x10c1b1863f02c6))) (q (q (w 0x264208fc01702f2 0x7442b04163877e 0x6741934363877e 0x273c5b6437b9326) (w 0x5c43be8145196a 0x22dc07e80ef027e 0x10562f680aa8787 0xc0c2f689eb0321)) (q (w 0x5c08f88571c8e 0x1804477411f82f2 0x14c41b187e68323 0x21641f4819915c2) (w 0x2184434886310ce 0x2e7a181c4d510aa 0xe0408983290bb6 0x15e413e81ef03f2))))) (q (q (q (q (w 0xefc0e883630abe 0x18f4181834b06f6 0x8ac0288e608607 0xd2c1bd442790b2) (w 0x18f41cf8303084e 0x5e408f80170086 0x7f45738e8488df 0x127423085db064e)) (q (w 0x13542f689fd077e 0xefc1a589670a62 0xe9400b8427073e 0xc0c24e847f0a1a) (w 0x47c0bc863d073e 0x11bc1df80170086 0x9f40fe8b8a8607 0x356c29885790b02))) (q (q (w 0xd2c1bd81d106c6 0x20740288e4684fb 0xe7c45f819904fa 0x232446685970c7a) (w 0x22ac4678857118e 0x5e400b84d50606 0x110a021c11f0086 0x36e448f405182ae)) (q (w 0x5c02187271d32 0x47e18787828087 0x3a620cccca31d31 0x5e46a38a5b0fba) (w 0x10c0cc801710ba 0x176c5f84199802e 0x9f610a8327092e 0x319c19685db092d)))) (q (q (q (w 0x349c55e827d023a 0x8540bc85050c72 0x101c50a411d8086 0x564671427d8826) (w 0x9f410b850c8607 0x4760cc8043023a 0x27946d88d470fb9 0x47431c891f0a6a)) (q (w 0xc1a209c1790086 0x78c6a38a5b16f6 0x6640bc84130546 0x5e4651891e82f3) (w 0xc0c3de44138086 0xc0e41c8847107a 0x3522213c5930499 0x29d425d81c91c4a))) (q (q (w 0x101c2d68a4f074e 0xe7c10b850d0232 0x36aa021c0431946 0x104a08cc47f0916) (w 0x66408e81790086 0x398208ec6350087 0x23cc0214179802e 0x1e7420088788333)) (q (w 0xe7e3198042842f 0x127c5818beb17b1 0x266459f83e9086a 0x391c50e8e851cd2) (w 0xe7c08e84d513fa 0x27845f6841a873f 0x10d467186f11452 0x18d42f9441387d2))))))) (q (q (q (q (q (q (w 0x5843a344438086 0x110c48f446f8f26 0x367c6ff439f873e 0x110e48287d904da) (w 0x121646d81590fb1 0x122e41e81590f79 0xdec0b183df17ad 0x18046ff8904891b)) (q (w 0xf0e07783c305ea 0xf0c30084431175 0x2ec4246822b1436 0x141c1aa84d50322) (w 0x16c21e1c0430c66 0x12345e2822b093e 0xfa45d884350de2 0x211406388470606))) (q (q (w 0x20e44258841107a 0x13545b183c31076 0xe7c283817906aa 0x247c021862d0c66) (w 0x122c30084848607 0xc0c0bc814518f6 0x5e6021839f0a0e 0x142c31683f51429)) (q (w 0x18dc0bc8a188607 0x33ac3e941798086 0x18cc2098862873f 0x1e6c31a885902ca) (w 0x2154427804309aa 0xf0e00b886110ae 0x104e5bd87dd0aa1 0x17fc6ff80f710bd)))) (q (q (q (w 0xf7c1e9877505fe 0x1bc4318413096a 0x141c5d888590c66 0x2154433884f0786) (w 0x10c00b84d510ba 0x323c25f406f82f2 0x2ce458040f787d2 0x5e4021806f0c52)) (q (w 0x1bc0cc8e9880df 0x24ac6cc4017802e 0xf0e25d83a68333 0xb9418580090e35) (w 0xe9413e83c31c4a 0x47448c85f30a1e 0x10c1a981190546 0x4660bc801700de))) (q (q (w 0x15cc3e8821f0fa9 0x2444c7859314fe 0x369400f8023093e 0x7f41158a75074e) (w 0x3f4089811b12f2 0x2fec055897d01c2 0x141c1aa8303082a 0x5c1a986330232)) (q (w 0x5e021817900de 0x20400b86370085 0x10e72f846e802f 0x1be30086051211) (w 0x1ab460c4081924a 0xa5453941138636 0x310408cc2eb05da 0x96c115411b839e))))) (q (q (q (q (w 0x5e60ba879c823b 0x215443084010f35 0x414549421f90ae 0xc0e1f689f084fb) (w 0x9b44bf86931495 0xe96033826d1b3e 0xdf206dc05b01b5 0x1b221d3c8a111d6)) (q (w 0x274a1e1c4a3094e 0x148a200c3e9040a 0x24ac5f14413939a 0x310411544158ca2) (w 0xdbc237c2ed0887 0x24ec127448d9b32 0x21240df81cf1056 0x376c20f44a380de))) (q (q (w 0x158c25188b91276 0x254c5148a591b96 0x353445c86b30d72 0x1b2a251c76304ea) (w 0x39c4475896b00ee 0x14260bf8754894f 0x682285c06f1092 0x128c1158dc100ea)) (q (w 0x17140a082ed06da 0x212401d887d1ce2 0x18e448184a700de 0x2f5c36544a38a16) (w 0x39c4251852d094f 0x142e31c89028947 0x212401d887d04ea 0x9b4285450d80de)))) (q (q (q (w 0x1d8c4cb882b0a17 0x212401d887d0a1a 0x40c58d450d80de 0x50409f86cb1d0e) (w 0x143e03788491ce2 0xd0c288c6351215 0x128c28781750f62 0x212401d887d0a1a)) (q (w 0x7640e044a380de 0xbac3448ac31a96 0x1140df864b05d2 0x254c09b824f049a) (w 0x1acc05a80b71252 0x16413583730bce 0x283429d41d982aa 0x2b0c6a581f108ee))) (q (q (w 0x11de0e78c4105d6 0x8aa286c0551495 0x1e3417f81d908ee 0x2424403889f11d6) (w 0xec43e8e710a9a 0x128c3eb806f1092 0x39c425984a683b3 0x14a66bb81d90a1f)) (q (w 0x266c2c0c655162d 0x29141dc80e71172 0x39c40c38b530f62 0x212401d887d02aa) (w 0x219425187d700de 0x163e0e78bdc8b0b 0x254c12781bf17b9 0x1641358a630d66)))))) (q (q (q (q (q (w 0x554738858f1056 0x1e3417f84a30fae 0x1bc424803b10fa 0x16142c7cd771212) (w 0x163a294cd770a52 0xdca0eccd7703b2 0x16c13a8d4d1426 0xe445c890305da)) (q (w 0xeac1da83b90c72 0x7642598b5317ae 0x39c46bb81550a52 0x1bc424803b10fa) (w 0x29920ecc4a30fae 0x22e4033850b8a16 0x128c3eb81510772 0x242401d887d05fe))) (q (q (w 0x39c40e7882b037e 0x22e2294c06f1092 0x161602a8067132a 0x73c41585290a16) (w 0x5440ec8e71037e 0x1e3417f84a30fae 0x212401d887d0a1e 0x2c2285c90900de)) (q (w 0x384094812d0e46 0xf841154529826e 0x1acc1b9897f04c2 0x2af402585291252) (w 0x62c1d3852f095a 0x76473888a111d6 0xbfc25187d702a2 0xec43e850f0f1a)))) (q (q (q (w 0x142c484806f1092 0x1f721d3c6391206 0x30ac4658aa70962 0x1f5c73888a111d6) (w 0x2b7428843e18946 0xbfc25187d702a2 0x1bc424803b10fa 0x10cc1d645119212)) (q (w 0x22e41f3841d0842 0x19346d484d10d9e 0x28407280b71196 0x4e461583e101c2) (w 0x1acc4948a29026e 0x227c1d387b10a22 0x544738854d100e 0x128c3eb850f0f1a))) (q (q (w 0x1bc424803b10fa 0x1b2a1d3c6391206 0xe9c66f84ad184a 0x76445088eb00aa) (w 0x25fc1308dde875b 0x22e42d486b306e6 0x10b466f844d095a 0x23ac31c83a71206)) (q (w 0x1f5c0a881d91142 0x143c3c682ff0946 0x1bc424803b10fa 0xe9e1d6850b1212) (w 0x19c2c283b91171 0x14ec4b98e8687c3 0x37ac12e82851646 0xeb41d383e10456))))) (q (q (q (q (w 0x39c403788490a16 0x7660ec84a30fae 0x1540338a2f1171 0x25bc136887c874f) (w 0x76446c806f1092 0xf8623886da875b 0x2a5a219ca5f0d95 0x75e1dd83af03ae)) (q (w 0x16d421a8c0b1171 0x128e033841e88e3 0x142e21784d90a41 0x1bc424803b10f9) (w 0x1446202845a8a1f 0x39c2294c0b50c99 0x161603788491882 0x1aec30889cb0a45))) (q (q (w 0x5b421f8373172e 0x9ec13c89030ec6 0xbac0f882bf190e 0x964130858505da) (w 0x242428781d911b2 0x1bc4248e71039e 0x163e1078bdc8b0b 0x23ac185847717b9)) (q (w 0x39c40e782e906ce 0x11de287806f1092 0x161423b858f190d 0x73c17482eb057e) (w 0x11de03788491ce2 0x161654084350e55 0x21922c7c1dd0495 0x440f245ad8656)))) (q (q (q (w 0x4dc0508041045a 0x16409c80870112 0x77453b40118566 0x93405080450032) (w 0x1a6c09c8137049e 0x23da020c2b30cee 0x1a8c05a830112d6 0x23ac32486790c82)) (q (w 0x1bc403889f11d2 0x88c404824a810f 0x11dc415806f1092 0x79617e89088113) (w 0x88e28786bd06e6 0x232c3d881d70851 0x19044ee80e101c6 0x21c32481a9160a))) (q (q (w 0x22e422780890446 0x154031806700be 0xacc00887630082 0x23ac1b9837105da) (w 0x2124403889f11d2 0x11dc415850f00de 0x197433b869b0d7a 0x76446c85230df6)) (q (w 0x25ac03686ca8023 0x9ac3b188eb1ce2 0x143c23b882b00c7 0x3141e4802a810f) (w 0x2fc17b836f0572 0x1c32d89410cc2 0x28400d80470c82 0x2a04251841d026e)))))))) (q (q (q (q (q (q (w 0x99c04388b900ce 0x198c514801104d6 0x1bec37886bd0cee 0x201c44f88e90a46) (w 0x143c0ec88d900de 0x2752008c4771056 0x1082015c50f067e 0x36dc2a9851f1456)) (q (w 0x11c12883450382 0x1b04325804501ca 0x2a04050869b00ce 0x226342864f0cee) (w 0x9440fe83170b59 0x2a844a080890032 0x23a41b7832f0056 0x19c0378807113e))) (q (q (w 0x76446c80110862 0x384287826304ce 0x20ac33b8a810d36 0x1c1a015c8b908ee) (w 0x227c47489d51b6e 0x22628781d911b2 0x192c022880904a1 0x1a8c0448301016e)) (q (w 0x23a4550864f0cf2 0x1bc4248807113e 0x11dc415826304ce 0x143c1b482ed0142) (w 0x22417c89088113 0x1a6c33b8a810056 0x11dc41580670a1e 0x236400888b90862)))) (q (q (q (w 0x2bf44ea402b83b2 0xac37d851f1212 0x143c403889f11d2 0x22e421884771056) (w 0xae0ec88d90022 0x1c1417c85ef06e9 0x242c6db8db50c9e 0x39c4484854d0c66)) (q (w 0x2364403889f11d2 0x98c13385b703b2 0x147c28784771056 0x1aec39789cb0113) (w 0x22e4218802b0d6e 0xae0ec88d90022 0x24a439786f10111 0x19c01581370ce2))) (q (q (w 0x22e421884771056 0xae0ec88d90022 0x28400c80450c99 0x2a0409b824f049a) (w 0x226033892912a6 0x201c47481e515a5 0x36dc287837306e2 0x227c47486331216)) (q (w 0x2752062c1d911b2 0x31435980891b6e 0x20ac403889f11d2 0x4445c843108ee) (w 0x22601581d911b2 0x1bec35e804106e5 0xac044851f13be 0x227c47488b900ce))))) (q (q (q (q (w 0x143c0ec88d9100e 0x39c2015c4771056 0xdcc02080550866 0x1bec35e808713be) (w 0x201c44f88e90a3e 0x20ac28781d911b2 0xac008842d08ee 0x232c26d89d4810f)) (q (w 0x126c3c6895107da 0x24244f883b905fe 0x76446c88a111d6 0x21c0158011085a) (w 0x39c428783730fae 0x14ec6df83a8810f 0x7f423e8c530762 0x93c126849b037e))) (q (q (w 0x23ac1d389710772 0x39c423b882b1142 0x10b404386b312a6 0x18c3eb802b0022) (w 0x11dc415850f0056 0x127c25340118fae 0x46008802b9ce2 0x72c2b8830b1041)) (q (w 0x1bc743884880c7 0x3f45ea40879ce2 0x13ac38389088113 0x143c0ec88d90686) (w 0x36846258a08818b 0x1aec4e58523085a 0x228448482ff06e6 0x1e3401581d911b2)))) (q (q (q (w 0x2243b1826b01de 0x18cc48580c50f62 0x1bc42480871ce2 0x143c23b882b0022) (w 0xae0f386be8023 0x2992037c58f1b85 0x1e341d882ff037e 0x20944a8847d0752)) (q (w 0xee4605853b00aa 0x22e44b1896b12e2 0x24242d8842d086a 0x76446c88a111d6) (w 0x4448183ad0a1e 0x2362043c4771056 0x20ac28781d908e2 0x127c008890308ee))) (q (q (w 0xdc2008c909010e 0x10635e83730082 0x21e35e869b1c11 0x1b2a008c0111ce1) (w 0x1f5c3c687631962 0x440ac816b02da 0x460ec88d90a1e 0x22606b891d0135)) (q (w 0x26a062c4b30a5d 0x12c065c1290196 0x39621a841281c7 0x2b520ebc4351421) (w 0x31ea0ecc3d907a6 0x136c25f41e582ea 0x88e3ca8ac883cf 0x136c43984e102f1)))))) (q (q (q (q (w 0x8b621b8bba82f3 0x131a15cc1cf0ac1 0x2462143018dca 0xdd66558be6868b) (w 0x8be11782250639 0x19421d3cba51bcd 0xc72180c0f50602 0x9ec64a43ad93d2)) (q (w 0xf2626a85208763 0x16fa1ecc26d172d 0x13845b8441384ea 0x35541508d508867) (w 0x1ac016809888e3 0x129e2828e1488ef 0x142287c4db0a3d 0x250c09b405187d2))) (q (q (w 0x12c229809a8aa7 0x87e661821e88a7 0xb6416ec2dd14c9 0x367c16e8a4a8ac3) (w 0x6dc14742dd80ce 0x19c30d45718366 0x4da2d6c26d12fe 0x136c67145b19252)) (q (w 0x16e621a85228b6b 0x37922eec4dd0989 0x394c41945ef83a2 0x185e02a81368be7) (w 0x29d230dc98510e1 0x3ac2ee4629804e 0x18b60a587ea8bbb 0x18be0e781cd0aa1)))) (q (q (q (w 0x1956182830b1c5d 0x296a32cc92d06dd 0x840d7465b875e 0x21c232ec0730852) (w 0x197404946639d6e 0x196c203807300a6 0xb14259852f068a 0x9e422680730852)) (q (w 0x6ac147465b84fe 0x296c029465d835a 0x10a404983b30476 0xece226806d005a) (w 0x186e42b86630c35 0x101c1fc83b30a49 0x113425986390a5e 0x108c24943b38c6a))) (q (w 0x2a9c70d80370126 0x12dc29784f30992 0xece22683b307da 0x113431c8b1d0cb9) (w 0x1d9c3b30cb6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(3,14794586003383372562438),(4,1026919682631073927),(6,9664774160),(8,1982578),(10,747804643539490373091471999016),(11,133605495619790),(21,297137347494716231541116469282),(25,7969898751338826858631),(28,534850550051491076043279827078),(29,1581239),(30,119309427933321),(31,15436136569),(32,71946493676246668789299004826024402958),(33,711654512695713825),(40,32342344757422828875407377),(43,126458871070816),(49,72846303851798961763590289),(55,411078048925822023393198867443441444667426),(56,113809185431582),(61,113811198697502),(62,932352336927637648),(64,1982646),(67,130872971774374953070362638),(68,37887480772766443279360019608707891336),(74,1094503917570736158),(82,34458075608697675058839575),(83,52174511276858908223245567086349860904),(84,73450656103665879947215002),(85,8965991421517195829382),(89,7969948290934929301640),(97,126457663111246),(98,1013430876397371545),(99,12215115830),(101,36558171682005433899783182154179158156),(103,1094503917571096746),(109,12323397862743259471889),(113,36558171682014199202284711022618157201),(114,11843318655411645177888),(119,102815008792729),(123,32342160285473544417697806),(124,11806735945873540644896),(125,864776900026572833),(136,309514329630138465305336471574),(137,309521584070553912365539541018),(140,458093129016449870434077507610),(141,571983612962746249051568865306),(142,96768432914478),(143,7121285482350571135129),(147,16174727264),(153,125358218289287),(157,1008911879848984609),(163,864778000343957537),(175,711654513232846881),(177,127558852403335),(180,138553901629564),(188,58034379909235001332031552),(189,264946977058585738679398121486),(196,869295894763380881),(200,1876023),(203,47688366808428672603897123629693132814),(204,10588940040805330313248),(205,13020487814),(206,13020520582),(207,102266998014131),(208,1859718),(209,299613830707999702000601530415),(210,1271288134118283426971757827006145081196797986),(212,14905419600110310195234),(213,13020504198),(214,13020536966),(215,13020602502),(222,107214464712872),(224,10847144912192706764806),(226,56523923687580201645121566),(234,8523413684433464967302),(235,34155733468823776454246414),(236,1058466323519627465),(237,10670579727),(241,138554774429874),(242,123707608785053),(243,12765709902292852555850),(246,864778000075071521),(247,128104850071694),(249,4868293345967603203088656224075916),(251,711654512695975969),(256,2170465435547780508135207559380998),(257,309519165923766794971609792538),(260,13355924648406880313355),(261,10994736874783114616842),(262,10994736881380184383498),(264,68626507051319342068935786182552019023),(267,38883813485617791311710777597212483598),(268,128654538801323),(269,128655344107691),(270,7969407821041325654030),(271,38884462676264130927638662805811617806),(273,1035928531555958927),(275,5903674261699916472353),(276,212523165492200682788326650029407069528578917757329434),(277,1425454),(278,29319845682389374684241934),(279,1414190210337841178),(283,15705358442),(292,1059696320886729280101571313679),(299,833262149740863630),(306,8670987648569691291822),(315,1035926881885814905),(318,986395533261389980),(328,1884353),(333,11289920813158069854226),(338,102266796671155),(339,133053122248883),(340,133053390684339),(343,279806791223248854756226211866),(344,109412398870107956041179215),(346,819742553087795254),(347,114859759342597481028821024),(348,1040455772025577647),(349,517249969341432039186687935647780430217282),(350,128150416794022560659816468),(353,9298023790048297885727),(354,1013423729169260689),(362,86742825904327642453377050),(366,23878683261842879380979743),(367,2292177233700854658721241505202207),(371,4929219814729685815597292544516262),(378,105563317280823),(384,27506087995559712257204238),(385,1040451924406165709),(387,1135040709310996614),(388,96217938993297),(412,1032515439619671655611281924127),(413,710651029405472784137509625887),(414,309517351981630540618521722909),(418,68915929865478614002499726),(425,9335147005211651268781),(430,1040428282691068039),(433,127008761045127),(434,9298023808193931870364),(442,8929070911222122463402),(443,100949475383920686996774982),(445,106665245892742),(446,8523422706478744092829),(447,70730204169238078947467406),(449,1097795),(455,13960339651),(458,2515266406971510306941989988876316),(459,1085496717980950733),(461,16913424579),(463,8634058098081557733406),(466,34155069282441135797829663),(467,105565331324985),(470,1292566082363932698),(472,1085474175374975149),(473,4624946525219328644329782969049233),(480,1035941177416278150),(481,123314123386405014953541657),(484,1585388571379499040),(488,133605361328329),(490,133606300934345),(492,34155991687204313848209440),(494,114910240563337),(496,34458075608697675058839570),(497,8855486607906504507534),(506,119860593524939),(507,1053962723422486682),(508,128657491853515),(509,128657491869899),(511,72845455256526777952116878),(512,264946674421302480245042307086),(516,129207784546474),(521,13577312604387119996945),(522,309512515282083774287235506190),(525,12322906976431257542726),(531,91281500151110780208930858),(537,1032515441575152628214060523546),(545,127005942538286),(548,128657491878089),(549,777458686794466667999950790679),(553,72845344589573134576918664),(555,8892357580805304238225),(559,72543814295617704243101838),(561,1522279351851835410),(564,8966171583096624423118),(566,133055538430163),(567,127005874397230),(568,581900431904289392926215250055),(569,1094504467595583690),(571,62870636662092568835793031),(572,15033966688),(573,12765583798204147130397),(576,133605831123122),(578,1008893186003181601),(579,73450877590707101048078537),(580,1008925627301560472),(581,8264961087019841667105),(582,96722588789153246367678496),(583,62871706699349633019265160),(586,1769667),(593,12322785372643577421855),(595,68009641239055374371422353),(603,8412728726838417309849),(604,32342344752912628957028366),(608,15436824666),(630,1094495120471482569),(634,76472970792326687528386754),(635,66196547657538609962229900),(639,9335079445721964413122),(641,990912328437964954),(644,123707340349585),(645,12986944727088460570656),(646,43221496380180544797007894),(647,12987070831177367224352),(648,8855446076609906958536),(649,12987016787981636984849),(652,1085463728604979342),(653,103916332564659),(658,1135039063264870534),(660,1012654900665982928595003195398),(665,194621209362531),(667,68613440138143526198296711),(668,16242229475),(669,16242262243),(670,279806791223248854758038175773),(679,31738103154494604124217358),(680,1884294),(681,19647110820264355939172366),(688,19647073926784454924361742),(691,927820696128970767),(692,343041848662278185814620495891771715387537),(693,4464548965583463874585),(694,13282196222757367775272),(696,1080969475833340078),(697,14508844018487257410519054),(698,131957033582792),(699,128108541313192),(700,131957033337000),(704,86747179358447586068660250),(706,279803768576604364068803043350),(709,896306371543924372040243961903),(710,1884389),(711,11142090152090762821673),(712,19647258394225192691089440),(713,927828394320977935),(716,8634008573885799587975),(717,279803768724178321057532600345),(718,277331515939561726010775109666),(719,307042076882487431396084695084),(720,13429788193594314162220),(721,1094507216374349958),(723,8892389092256384262289),(724,1860105398729170958),(725,5829855740962542395422),(726,279798327561762288056119066655),(728,1860004240370647054),(729,1135039063399415980),(730,106390084321065885076414496),(732,12987016787981637378080),(733,8855491084563197567006),(738,101167351988383),(750,12765583798203610259485),(753,1094498968963334326),(755,2398328957001978265617),(758,1094501715594895495),(759,1040445325121503367),(760,13724918087124272185396),(761,911196412064140109638250856502),(763,1080981022584717456),(764,134706416484532),(765,138554908508340),(772,1837534626316075062),(779,1288108110657085466),(780,1020099166546597742856454406176),(781,792347518684199853932508037176),(785,65289668825384701358342279),(787,1139545412208287850),(788,1094484123408851079),(790,11806208973589243486237),(791,12282355879),(800,14351864145614343323654),(801,1053944579131490446),(802,14499438098204019736582),(803,128658095661223),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,10551947470165694996494),(809,1661864000654606384),(810,8855270421928506237040),(811,3547451),(812,19647258430245742634549270),(815,14462490561363849658374),(819,3416349),(820,3514653),(821,240188176272882659873069162527),(822,3023135),(826,36269877760486248263516184),(827,3547423),(829,14647165183078376472610),(830,125358218469511),(831,3187043),(832,123707272953910),(833,133606032556210),(834,3186983),(837,3350823),(838,3186987),(839,2150183021712667094620374800023562),(843,3481903),(845,3547439),(846,282280554095039643588122443794),(850,3383611),(851,32340979549718945017839630),(855,986404327475003422),(856,10604298270),(862,3547457),(864,117570471193471488694116358),(865,3318105),(866,14942313105852063088706),(867,15436136550),(868,15052993570294320398402),(872,3023183),(874,3481935),(875,3514703),(880,16107225200),(881,37782916774058281973399612),(884,3514715),(886,37783211944482009621430304),(887,10470080540),(891,3023201),(892,1097848),(895,3579064710499651502097),(897,1040455772629491847),(899,37783396411922745173442592),(900,2974017),(901,3416427),(902,16913014908),(906,13577348635934797013040),(907,106389641527147222668673053),(909,8966153550553756844166),(910,32342381650910976496189482),(911,13023964301730452537376),(913,103916131229862),(914,112736502093620529255030818),(915,15705358563),(916,1026942225236975816),(918,9298140900131283918875),(920,15503868039),(921,9298212923638247186507),(923,3416445),(924,127007754608819),(926,443220316574990212290379595807),(928,3383659),(932,2842959),(933,76171182140358783877128334),(938,100616052662417),(951,10201645080),(952,8855419053355559501905),(961,7121285486749087408281),(971,123705729720462),(988,1026919683100868776),(989,1008889889078911009),(1006,15503917257),(1007,911220587444230069240163860512),(1009,12214911030),(1011,12483346490),(1012,12885999680),(1014,123615100291544634567647238),(1016,13825523790),(1018,14630830170),(1019,15033483360),(1021,1053945129088696474),(1022,126458468417626),(1023,1035913680564756539),(1025,34156139261156903793066016),(1026,8043645193034236928064),(1030,1094499518182252710),(1031,1135006073687965820),(1033,131957033476273),(1039,73451099037217024275710150),(1041,11806479192865420779552),(1042,1058460275534569670),(1043,8892357580805304344770),(1044,9334980348379897929792),(1046,1058448728716075162),(1047,1139531116342124698),(1083,7600923336367873310753),(1096,24181431311140196295327758),(1100,23879015370781403396653070),(1113,1026932878716641415),(1146,1035951072483721249),(1159,133605361385670),(1160,8264925050529462878257),(1161,7121294485151041167390),(1162,864786795631353905),(1163,12322934001327489499206),(1165,16108011632),(1166,1026942225639678146),(1167,1884342),(1168,15101190345),(1169,8486367051903113371681),(1171,15436333086),(1172,3383583),(1173,2629919),(1175,11806479223652350337056),(1176,1035951069798907993),(1177,105565532897453),(1178,1292568831210160160),(1180,10551947470165694996502),(1182,126454038732824),(1183,15436873824),(1184,117269494144196338226946082),(1186,8855473062466563088465),(1187,8264979067335235330075),(1188,16107069552),(1189,8855148803293056737310),(1190,1058472916629209118),(1191,86441775180659589822799886),(1192,1026940025743884441),(1193,3383599),(1194,16309330098),(1195,539769061058762446553242501160),(1196,13893165238),(1197,37781330205425513064038426),(1198,12282380345),(1199,126458870571104),(1200,856725237389638869256136818714),(1201,131956899332303),(1202,8412670175645416308881),(1204,133605428519114),(1205,127008895525006),(1206,8523422702080093708430),(1208,15503868111),(1209,1058448728514674830),(1210,133605831155925),(1211,864777998867111969),(1212,133603213639863),(1213,106664977424527),(1214,1094478076094898346),(1215,11806425149669892284448),(1216,225322920576877649162462814222),(1219,8670739917045080899614),(1220,15436611648),(1221,57128644878783260614418486),(1222,11142315338119512449038),(1223,1008911880251637793),(1224,1044962120431952007),(1225,13020586118),(1229,10551893412126692425745),(1230,16309305557),(1231,11806479192865622130736),(1232,15503868087),(1234,13577348635934796931113),(1235,109962371203209),(1236,1712329),(1237,72846193301955953345216706),(1238,138553901154425),(1239,10551974489564368805902),(1240,8966144564246968131778),(1241,1445688469694529562),(1242,1094477526070321287),(1243,34154552733070276633559054),(1244,14508844000472858901004302),(1245,1044962122311065775),(1246,123705259687960),(1247,123707943944256),(1248,3121505),(1249,1139513522008596634),(1250,123705729695897),(1251,16912531580),(1253,3514721),(1257,24181431311148993462222862),(1259,12215107614),(1260,29319845682366284873023505),(1264,3383643),(1265,981871590654828571),(1266,127008962429102),(1267,3416379),(1268,2580767),(1269,707150362641645626),(1270,87421711761561),(1272,127007553347786),(1273,123705662341150),(1274,138553565610048),(1275,8412728724089973891266),(1276,14765744323),(1278,13825917006),(1279,127005875388591),(1280,3481963),(1281,14315123807345938333762),(1283,16913318012),(1284,13020618886),(1287,195),(1291,16241918016),(1292,12886392896),(1294,15033876576),(1295,126454307168284),(1296,1094504467595583658),(1297,10200997912),(1298,19647258394225192422604814),(1300,3383631),(1302,3416411),(1304,8634058125577939419334),(1305,24181431293125797785845777),(1306,1085494517078286505),(1307,14832607381),(1308,62871780463815627778539664),(1309,125358218264711),(1310,1044962120432017583),(1311,1040432130981970062),(1312,1134992872366907451),(1313,1008911880251736097),(1315,8634085111984552419361),(1316,15503745190),(1317,19647110820264355939139598),(1318,34156139369260888915304480),(1319,1499270),(1320,66196252509633430609363084),(1321,16309330130),(1322,8486340030308973068315),(1323,133605360787591),(1324,3481969),(1325,8412728729037172129949),(1326,1135030266030686301),(1327,1040445877024571527),(1328,94905289007684416478355482),(1330,19647110820272602746191886),(1331,34156139382775536758947882),(1333,37783211921949166198521888),(1334,65289669010057027776749704),(1335,102816753819802),(1336,1445688469694595098),(1338,133603213631654),(1340,1134993975368638494),(1341,11142315338119445266446),(1342,19647258394225192691040270),(1343,1080969473349263407),(1344,10551893420373096783894),(1345,837765196256469035),(1346,8412701705241055789210),(1347,133606300934298),(1348,126458467917914),(1349,7084261359569871495198),(1350,107215269077047),(1351,32644945066126123295170586),(1353,14698438810),(1354,113810124955694),(1355,8412701696994047139994),(1356,14020088508102268911676),(1357,4612122915974116999197),(1358,12322861933837510909966),(1359,13577366650333239574576),(1360,122105197422654854925770786),(1361,127007486197902),(1362,1058469622188712090),(1363,8412728729038447247554),(1364,8966176091094701007042),(1365,7084252354570109820987),(1366,14094229639),(1368,8634116677870720508108),(1369,864778549226750016),(1371,1720521),(1372,133605965389978),(1373,15101239494),(1374,1026944424662892738),(1375,14094557319),(1376,12282282035),(1377,105565532823704),(1378,1040445326933483655),(1379,113812541137055),(1381,1094477526070542490),(1383,16309248216),(1384,1026932878515650713),(1385,123617277192009961460531234),(1386,1058466322915647686),(1387,1094498968359362743),(1388,27808651491859996669722653),(1389,70730278001253669131616450),(1390,11806479192865420607517),(1392,13356005721448725102666),(1393,37783396411922745173434400),(1394,37783396411922195417620512),(1395,32342381650910976496230442),(1396,29319698112917294823981070),(1397,4612172457219889520669),(1398,1085468127255675049),(1399,515043509127709532471063355532),(1400,12765709902292852490266),(1403,29319845736440270149648410),(1404,900821639964467334),(1405,1139539913509396685),(1407,86441553765684210439553055),(1408,1099011914909311159),(1409,29319698112943136233275424),(1410,29319698112917294823981078),(1411,13577312604388730871887),(1412,1085494518957400233),(1413,12987052816778052313120),(1414,36574175444396339576037408),(1415,100616656593031),(1416,6789122479188067098759),(1417,8855364983771751915550),(1418,102816485294234),(1419,129361814499863264477052954),(1420,10671570977),(1421,133055537864839),(1423,127558852616358),(1424,34156139369260889183813712),(1425,1080990919329906854),(1426,6973711533059362496566),(1427,138554774405330),(1428,111225344855148633803726895),(1429,1720409),(1430,1135040711928479954),(1431,76171292811814382176207058),(1433,104576695564619044209549341),(1435,100617193595046),(1438,11142306355109513519118),(1440,111234162421339913628229664),(1441,1139544311555596466),(1442,14020088512500382269497),(1443,1040455772629557383),(1444,94904624852840169098043423),(1447,1058466873409683661),(1448,1044962121035997319),(1449,15101116569),(1450,133055538471123),(1451,67706967192906584519057504),(1454,29319845686895725909377038),(1458,1080990919330308294),(1459,869297544366366874),(1460,127008090243279),(1463,1085463728873414798),(1464,1032515441575152628765896966170),(1465,309514329630133965006056054801),(1466,34155069322960886986653713),(1467,138554908508349),(1468,1089973926376063130),(1470,15101214873),(1471,4612122915974116933661),(1472,309519165923766794971811274812),(1474,309519165923762277076787503121),(1476,76171292834334579537576138),(1477,106664440488106),(1478,87971601719431),(1479,123705729687694),(1481,111225787599529900205940815),(1483,34155991687204313848217632),(1484,15237573604870793191453),(1485,544757697290793403921059741836),(1486,1720391),(1487,14094033031),(1488,29319845686869884500394006),(1494,492732477980334266989899538464),(1496,9335079443521531822237),(1497,864779100056854592),(1498,2744641),(1499,9298240006265349996719),(1500,932345739992227975),(1502,11806353092076122865689),(1503,1094503917571219669),(1504,1094477526137757862),(1505,14496194631),(1507,132506655146185),(1508,12214255646),(1509,8412710713539151020189),(1510,34156139261164601313984526),(1511,15436529779),(1512,8634058125027915120782),(1513,127008761110663),(1515,15503917191),(1516,29319845736440270149992480),(1518,133053390708902),(1519,1089998115900416135),(1520,1085496717980852429),(1521,11806479192865622130720),(1522,11806479192865622065184),(1527,102816686727349),(1528,8670987648019868377263),(1529,8966176069101918019757),(1531,130306826453197),(1532,8412701700842472407194),(1533,1094478076094898330),(1534,53199119357155448965939336),(1536,8486484144393913065499),(1537,127558852821199),(1538,34155733468823776722681870),(1539,1058466323519676623),(1540,14497210503),(1541,15503917263),(1542,113809185431598),(1543,8264961087019103297561),(1544,62871485144761566481203340),(1545,8855477611151603654824),(1546,59845407153655643204304928),(1547,7121294492848293650486),(1549,932345188155777078),(1551,123616834470152191827386402),(1552,282280554205729115229634494482),(1553,1026942225639629000),(1554,14496686215),(1556,869296444452053046),(1558,139098825031710),(1560,114363102011527),(1561,19647258443765338347929626),(1562,19647221500734295821754394),(1564,1094498968359354550),(1565,126457931743375),(1566,126457931743366),(1567,133605831172274),(1568,127005942538415),(1569,106664373108870),(1571,11806208973588706598929),(1572,133055538389127),(1573,1040445877024710791),(1574,127008760971399),(1576,1040450824424702118),(1577,127008761307302),(1578,13893132430),(1580,8523413689381267292294),(1581,8929260061856581927055),(1582,15369625702),(1583,1026940026213752974),(1584,1630414672719790122),(1585,1908937),(1586,11584825526706189361181),(1588,127008760782983),(1589,1622105),(1590,12281339943),(1591,15436218384),(1592,13577312602188029493265),(1593,8264843975289668640829),(1594,62871706577752443885592712),(1595,1026932878515314823),(1596,134156727894235),(1598,12987070831177165439005),(1599,1085496717980573866),(1601,12322934001327489499150),(1602,7600923336362504347663),(1604,11585118260681968443421),(1605,837768498281513018),(1606,96218006151303),(1607,1562793056464879630),(1609,8265123235304366096417),(1611,56523923687580202316316702),(1612,810742502202261534),(1613,864790096045736000),(1614,100617260753031),(1615,1135040711928258738),(1616,864787346394046528),(1619,1094503917571063974),(1620,1094503917638443174),(1621,102816753819818),(1623,8375664084311025746090),(1624,87421443252359),(1625,837765749569536142),(1626,1080977169931051089),(1628,115462546514055),(1629,1008925627704213656),(1631,729171),(1632,15638249640),(1634,15503646809),(1635,12322906976431257542670),(1637,6899906538517589876878),(1638,96217939001479),(1641,109412078534791),(1642,1139513522210095274),(1644,91277847339953085911261201),(1645,1040445325188653191),(1646,1040455770549117063),(1647,8412728724089973784721),(1648,702645114417717281),(1649,12987016787981905813536),(1650,1053944579802652841),(1651,8892141388778314014750),(1652,7969898751338826858641),(1654,12765628834750780792858),(1655,990912328639144093),(1656,131957033476264),(1657,131957033476281),(1658,13355929156955920621615),(1659,9298140884736309698590),(1660,1094503917571219657),(1661,129203220455454),(1662,1135040711928242354),(1663,132501755133982),(1664,70730536080009972552138919),(1665,1135040711928217778),(1666,564562320289099202343851950216),(1667,8855364996965891448886),(1668,129758144315435),(1669,7121262966551994310710),(1670,8412728729038447386818),(1672,7600878300365559554063),(1673,8707921672962785788108),(1674,9298167906338033598497),(1675,1089973376687399047),(1676,564568668109027014758045581457),(1677,18943669410329915909079727572120764447),(1678,15033327712),(1679,117570471175457090184601610),(1680,9298086833846011830353),(1682,119860794867915),(1684,309519165923789313519502458912),(1685,13356005721448725102634),(1686,7084252339176946802713),(1687,58035339139943329654644769),(1688,8707921672960638042284),(1689,106664977424559),(1690,8265069165717538734161),(1691,702635215658950689),(1692,98967590600824),(1693,95662813470735),(1694,12765628834200420999194),(1695,13355924648408021327914),(1697,9298253512116429856951),(1698,9664618512),(1699,8412728729038312980637),(1700,124806650757288),(1701,8412557571359201657000),(1703,1058452577610760367),(1705,1012654900665982928595003260938),(1707,788216805940387870),(1708,127558852329607),(1710,101167351849095),(1711,9298240006267967250602),(1713,1040432681274720431),(1714,8523422685585540047020),(1715,869298644481982494),(1716,11585361481450796834863),(1717,10604142622),(1718,16241639454),(1719,126456052301854),(1720,1040418382992457758),(1721,71032804604059206840533146),(1722,1026919682631098536),(1724,981870484633411611),(1725,86446239585456102966550542),(1727,8265123242997524987979),(1729,1013429227063132302),(1730,8633913996085943459883),(1731,1008905284121591904),(1732,599235523160524119974667018406),(1733,711654509138894875),(1734,827014676003959742973000204302),(1735,7969952822572371615880),(1737,1035926881885814886),(1738,599235523197417614170541154504),(1740,11806425149670160719904),(1741,1085496717511073962),(1742,8265069139324829949967),(1745,1094501717541298383),(1746,8855301948225745174700),(1747,1013429227398725752),(1749,1099011913835569335),(1751,8634116679520659046607),(1753,5801308950768048777592174132060182),(1754,122408351372412926619615298),(1755,123315045737123898500644930),(1756,1135040711928275127),(1758,8855477611151066710158),(1760,1080990919330029743),(1762,1040445877024596103),(1763,106390084321065885076029457),(1764,252561531298705554139634548742),(1765,13577312602188029632529),(1767,120409073909919),(1769,129206173704365),(1770,1008879988172398617),(1771,1135026960918650973),(1772,571985426794724513149929889846),(1773,127558852329543),(1774,309517351501898090115840081937),(1775,96768164479022),(1776,19647258389718843613388814),(1777,14020088509750865256508),(1778,932341341542989959),(1780,842269349196734606),(1783,136128068075627420567365118791552516448262),(1784,15369650290),(1785,23878683284360327426474001),(1786,1080990919330119814),(1787,7600923328665922953231),(1788,104576695564622343550132250),(1789,9298140877039728304144),(1791,279803768724178326555694850080),(1792,123314123386407213708361757),(1793,309517351944682983435171766286),(1794,8043708243427744768027),(1797,12215091228),(1798,1914091971288039472),(1799,66497856833787026402918545),(1800,8707655931444491026493),(1801,6863008500583537827867),(1803,6789217058629136621704),(1804,264946673867810079443064709137),(1806,1053944579064004651),(1807,16242032718),(1808,8523413682784197525638),(1809,8043618171433854951451),(1810,133602945179801),(1811,1094478076094881946),(1812,6973711525362110013470),(1814,65289853400915678606860424),(1817,9298212975316300472413),(1818,41875144472763757057525538908229812372),(1819,114852565058373786924490781),(1820,648592017982758937),(1821,1026919682966642856),(1822,133053122068510),(1823,10551803340134145040398),(1824,279803768576604378913216659487),(1825,1053944575439527979),(1826,106115288629401),(1827,14631223386),(1828,7600896314764337471503),(1829,73450766964291902237212876),(1830,8855491099955487432747),(1832,16912924796),(1836,9664126992),(1837,12214992912),(1840,12483739706),(1841,864774697848676383),(1842,711652310518341665),(1843,9298212957725321977899),(1844,16107618416),(1845,126456052252696),(1846,981883686357368922),(1847,106394327491067840591265824),(1848,1982694),(1849,981886981401468955),(1850,837753100084912186),(1851,106393072869272050417238048),(1852,12765561280206010277919),(1853,1134992876058189917),(1855,16241590296),(1858,15704965226),(1860,15436726350),(1863,8043649714780571410522),(1865,15503917176),(1866,1035943376842064055),(1867,127008828440743),(1868,15436562490),(1869,8855477611151737938086),(1870,128658296979562),(1872,8265069192107898028065),(1873,98967590600819),(1874,133051376934940),(1875,111527207249060129654824974),(1876,279805884750195533073965260814),(1877,15436283928),(1878,29319845682389375690997777),(1886,24181431311148993462222865),(1889,878307482668359705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101e43f814b0f65 0x21ca1d9c63d0765 0x9b412544239cc6 0x124e1988c1e8497) (w 0x123a264c461098d 0x60c674448f880a 0x197601680d68cb7 0xcaa331c39d1165)) (q (w 0x1082332c35501fa 0xc145f7467180ce 0x9841368dde8cf3 0x9d449a899a8d13) (w 0x1a8613d87b88d27 0x1a8e14e8aed04b2 0x108a213ca7f084d 0x7b43c087cb02a2))) (q (q (w 0x14e205805283db 0x21ca211ccf70f95 0x34d446b46ad98e6 0xf6c28846b7996a) (w 0x14626d80508a23 0x21bc3e08c85042d 0x3d40cb81368d7f 0x1b2e21c841e832f)) (q (w 0x35d21e6c3cd0055 0x2b82366c1eb14de 0x10a2367c74107ce 0x378a36dc42b080a) (w 0x1cdc18d8e790ba2 0x3d433789e7145a 0x2aa2e8c4db0ca2 0x2a6c6a487a306a2)))) (q (q (q (w 0xec43782ed0616 0x1b962f68e888dbb 0x136c455846b19dd 0x2ac197856b09aa) (w 0x12a417f8a9b0f46 0x31aa2b5c03b10de 0x340c17586dd0aae 0x15ac3be8e2505ca)) (q (w 0x22f445d86e50aa2 0xe6c31c82a3115a 0x18cc183456b8c66 0x78c33e82ea8dbb) (w 0x15ac36e86330546 0x132c3158bfa83c7 0x1c9c56b85df1a86 0xfe64bc82a307f2))) (q (q (w 0x32ac6a483530c7d 0xbac0e489790b12 0x189c6a144cb8546 0xfe42bd84cb0bbe) (w 0x8c0e986db0856 0x18a44bc82a305d6 0x10a42958c0887f3 0x26d437283f90c52)) (q (w 0x1a0a0f1c1e30076 0x2b2c11986cd1a92 0xfe616381eb0546 0x68456b83910335) (w 0x78e0f182a305d6 0xb9417583f917f5 0xc8c5c543918546 0x72418582e087f3))))) (q (q (q (q (w 0x337c2268ada85c3 0x11ac74b87268857 0xc3c1c044cb987e 0x5243a8456b8516) (w 0x526021879d0f82 0x31fa2c4c4ad1b4d 0x6342b546278426 0x18e1468062831b)) (q (w 0xcf2253c18b094d 0x63c1d9433d89c2 0x15ae0988db28767 0x89a33ec15713b1) (w 0x6f41a24227828a 0xd160ca868e837b 0x3aa2071c18301c5 0xb9c4b846838872))) (q (q (w 0x198e1d0866285cf 0xb9a341c05d0d05 0xf7c6c442e78772 0xe07a800287bf) (w 0x4da347c4b3159d 0x1b3602c826b126a 0x1b76187830d0011 0xf8a372c0ff13d9)) (q (w 0x264466d81f500f2 0x2a2c3de43e3877a 0x12741df81a08dfb 0x2d92397c46b0e57) (w 0x30c23abcbd7077e 0x25b424d476392ca 0x1e3662c8c690772 0xeb23cac0eb0f4d)))) (q (q (q (w 0x13123d8ce3f01ce 0x1743b044c5991e 0x1fae23384968f6b 0x21cc4378805042d) (w 0xcec4a7421790e2 0x38d4095433b866e 0x233c68d88689003 0x201645e87db1202)) (q (w 0x201e3ba82ff10cd 0x1f1c45580f510a9 0x206607a8d3c9013 0x206e6bd8e23026d) (w 0xc020f4c1e9166d 0x21a4480881d87d2 0x208645e87db119e 0x2062399c733119d))) (q (q (w 0x121443f482b945a 0x1bf637e87d8890b 0x19b657f866d1651 0x27f474283e90afd) (w 0x37bc02048499c8e 0x15ac03380b7026e 0x1c1c37d833f0cee 0x1dd473a84db0a1e)) (q (w 0x21543f2885110b6 0x9d43a3485f90ae 0x1f52432c7c10faa 0x21f63e387cb180a) (w 0x22f244ecd9d0f95 0xdcc50c489f89b6 0x2122450c6fb0d7a 0x212629086f10e82)))))) (q (q (q (q (q (w 0x29043cd834310d1 0x4ae085812a9167 0x1a8244fc89f1155 0x2e7c12e46a18502) (w 0x18fc3508993039a 0x294c1cd85e1053e 0x18cc01d85d70c72 0x22e613587588baf)) (q (w 0x232e0c1804b0259 0x8aa46cc1711719 0x5843ad48e984da 0x3ee07d87a710e6) (w 0x58643d843510dd 0x147c29184311b6d 0x1a74002834491d7 0x8a61e58228800b))) (q (q (w 0xd1613c827f1931 0x7121e5c63503d9 0x359c0c6469d868a 0x7b41a5815e91e7) (w 0x71c6b7415f8f96 0x275a0e1ce290386 0x96419088f785d6 0x51c1a683450386)) (q (w 0x34fa0afc15f0c7a 0xd7435841c383fa 0xa8471e4903924e 0x240c1a2829d853a) (w 0x242e64e8e3c8543 0xa84193825311ed 0xc9a0afc15f1206 0xc3464b42a1853a)))) (q (q (q (w 0xd2464c48f78702 0xa0c47988f7068e 0x11842f087d68693 0x23ce2708b810bfa) (w 0xfe41fb85fd0d5d 0x1f143e988f30f92 0x1f643ea87db065e 0x2e2a1fcc6390f8e)) (q (w 0x1f1412383f9130e 0x14c04b43f9862a 0x1134162807300a7 0xb04167834f07f2) (w 0x290c3c981c5036e 0x25e0a2815f0692 0xb140398de900a5 0x11dc3584053889a))) (q (q (w 0x1154553842a838b 0xb1622887c50f9e 0x2a415885d30fad 0xfe639a80e10e82) (w 0x138454c82030dc6 0x16ec16287c907d2 0x1f5431a87db0686 0xd243e087cf08b2)) (q (w 0x1f146a787d30f8e 0x80c1fc8b8088ef 0x712101c7cf1532 0x14c3c9809708ee) (w 0x5140af83491486 0x25e0d9869c80a7 0xdb20e2c4e10405 0x1cec35e8a590e2a))))) (q (q (q (q (w 0x135406242038e7e 0x1f043ec82030c4a 0x1f2416287db0692 0x1f543e985bb038a) (w 0x1f043ed83430f8e 0x261c15041c58692 0x18d418a8247038a 0xecc1a2828504c2)) (q (w 0x275a0e2c7cf0f8a 0x97a150c2530e46 0x177c035872703a2 0x188453c87d70d62) (w 0xa843ed87d90406 0x1f5413083490f82 0x16ec16782c1065e 0xa141a2834f0fb6))) (q (q (w 0xb0667d87d88543 0x290c02981c50542 0x5140af83490f26 0x11c46af4053812e) (w 0xa141a283270d62 0x1f1412389871a9e 0x32744eb41c5862a 0x1d2a150c29d0d62)) (q (w 0x12412283b11aae 0xa841a28c99041e 0x38a40e287c5028a 0x242a0e2c053012e) (w 0x275a122c2d10bea 0x1ac414e8245060a 0x2ff2122ce29015a 0x1ac4035829d805a)))) (q (q (q (w 0x71412283451932 0x5140af809700a6 0x263c1028de080a7 0x1ec038822b0e8e) (w 0x14ba04bc7c100aa 0x12cc4d8892114b6 0x51402181670ed6 0x814135809714fa)) (q (w 0x1ec038822b0e8e 0xd9c3e287cf00aa 0x1ee04a89268087 0x1f043df88b30085) (w 0x1f4c20c803b03c6 0x296c27f807b13ae 0x1f3c3e28aa7002e 0x24743948b688087))) (q (q (w 0xee45518429088e 0x2563e287cf124e 0xe7422384b1090d 0x10e04a807b0086) (w 0x13bc2588e4b124d 0x10c00b8aa709e2 0x35b4021c7c50f9e 0x37416480d680f7)) (q (w 0x3a46c5879a812b 0x1ea43d084fe812f 0x25c42b40e98a0e 0xcd443740979af2) (w 0x81445a415f8f46 0x9160aa8692838b 0xa8641981550e99 0xb1643881550eb1))))))) (q (q (q (q (q (q (w 0x157a164ce131075 0x72e0e58bc103f2 0x104a168c6530b7d 0x8d44be43458872) (w 0x8a428f4235847e 0x1bc41b8836f0a42 0x19bc49486670d66 0x18d446d423f866a)) (q (w 0x1ecc0b887648693 0xa42ed8c68869f 0x1cc4174803d05d6 0xa65eb81d3077e) (w 0x18b201ec639131d 0x125a1b6c3351366 0x126a1d8c467095e 0x2ef21d9c3b519f2))) (q (q (w 0xbd63c7887f05ea 0xea21fcc15d0f4d 0x21fa209cc0703b2 0xe4450b44478bfa) (w 0x94653898888e3 0xd1c71344778046 0x1d840aa87d4868f 0xa843de448790f6)) (q (w 0x2efc67c83a88543 0x12bc32e87e889ff 0x51452181ed015e 0x21b443a84571766) (w 0x2622283c1450c72 0x50401180250abe 0x514283898f0fd2 0x285a283c6390b8e)))) (q (q (q (w 0xa64c48a190052 0x1fa22d4c5a90de1 0x136c07b40298052 0x21c45d688788b77) (w 0x1cbc24f8bbf093a 0x285c3f58467133a 0x113c22b886f1312 0x18e443985070052)) (q (w 0xa6216886d10ea 0x4b2283c0690279 0x3d426342cd859a 0x9ac02c80408ba7) (w 0x17d623e80d680b3 0x352a162c2c50f91 0x151c17482eb03f2 0x1e3c0a887d88c4b))) (q (q (w 0x2f5c1738c488c5b 0x24ac49c465383a6 0x984708465d97c6 0x385a349c37306de) (w 0x120c2fa469d860a 0x4bc12186308beb 0x52c3d4424386be 0x101a357c8750f9e)) (q (w 0xec40088d6b0bfa 0x283c22a84510752 0x1abc0a38a430292 0x17f400844558076) (w 0x101e01d84070dc7 0x101c00b8c09149d 0x283c29786af154e 0x5140a384b308aa))))) (q (q (q (q (w 0x2ca203c03b1486 0x125c23f840707ae 0x11545a984b30a5e 0xec0a38a43028a) (w 0x101e070814287af 0x476130826d0239 0x974357c5c90ab5 0x382a38ac1d118d2)) (q (w 0x287c3778c4d03a6 0x7446de47238f66 0x3a6c174472998d2 0x7e4591473b83a6) (w 0x74c40641f98ab6 0x1ecc2ff87ab0e62 0x1c8e70586ef0e46 0x2f8a3b0ca5d15ed))) (q (q (w 0x332c0a147a194e2 0x25fa3d4c075039a 0x1c8c75240e581ca 0x173c04047238f66) (w 0x1cbc08185e28103 0x4448f88ef1572 0x1cbe30082d30c0a 0x1be23d5c4bb17ad)) (q (w 0x4429a860118d2 0x1f3e169891f0c0a 0x1be40ba816f0f55 0x5040a181090766) (w 0x1cbc3008c3908ce 0x4448f85350f9e 0x1d823d5c2d30c0a 0x12743198a1d08c2)))) (q (q (q (w 0xefc3ab849f0a5a 0x38437c80fd17ae 0x1eac0a08143028a 0x4430085350f9e) (w 0x1cbc723891f0c0a 0x31f450e476185a6 0x18cc705852d1ca2 0x127c0a282d301fa)) (q (w 0x5d40b784ba8f57 0x278437887ab0212 0x2f1c2308467098e 0x2f5c1df8757093a) (w 0x391c48f86050022 0x1d5e07082d30e5e 0x5dc43f833505e9 0x148421b876502fa))) (q (q (w 0x1bac4f086bd0de2 0xfa40a284dd0bba 0x391c300876111fe 0x1be20bbc2d30e5e) (w 0xfa40a181410eae 0x23bc48f896b1176 0x391c300876111fe 0x2baa17ac2d30e5e)) (q (w 0x1c7c73b45dd8b2e 0x5bc0b8887f074e 0x22ec0bb87b302e6 0x25ac0a2860105a6) (w 0x375c0a08e5111de 0x1cbc169891f0c66 0x23bc4b541738c02 0x5de30082d3123e)))))) (q (q (q (q (q (w 0x2f5c4f086f10f55 0x50c07086f919da 0x5cc43381771176 0x23fc3978e471bae) (w 0x247c31986010ec2 0xb4c093814105a6 0x5ce31a8e50824f 0xe9c7058765170a)) (q (w 0x2e3c0ba817f10fe 0xb4c3978e470302 0x49c482876111fe 0x70c08e41778c02) (w 0x39bc37888a10e82 0x180443f89051176 0x13744b582d3074e 0x1cbc72388ef123e))) (q (q (w 0xbd4298876111fe 0x5dc50e8145024e 0x3a4a0c0c2d30c02 0x9d44508523093e) (w 0xe9c0c0834f087e 0x5140938905123e 0x21fc1698177143a 0x38415741818c02)) (q (w 0x25ac0a18e0b1176 0x391c477891f02de 0x24143b088ff0e5e 0x28740a28601024e) (w 0x6020b7c2d302ee 0x2a8a0e1c16f0c6e 0x371c42486f10d9e 0xb4c723891f087e)))) (q (q (q (w 0xabe30088ff0b2e 0xabc3b2817d0301 0x5bc0e18e511bae 0xb4c0a28177143a) (w 0xbd429887610e5e 0x5043008127120a 0x382c0b28716824f 0x34fc43f81fd0cca)) (q (w 0x28a438586f10c6e 0x22ec1f48c830da6 0x1d8447f872f1c8e 0x287409380550c02) (w 0x1be20b2c2d30c6a 0x18040b2816f80ee 0x1d437c4165824e 0x1c2c69f8a8302ef))) (q (q (w 0x28740b28c830da6 0x22ec1f480550c6a 0x1d8447f812702de 0xb4c3978e470c02) (w 0x5f630086f882cb 0x9bc5e6857d13a5 0x1a43b2822b0872 0x594298817d06c6)) (q (w 0x5bc45d83e900aa 0x1d8447f891f024e 0xb4c3978e470c02 0x5943198e6882cb) (w 0x375c5ec416585a6 0x18e443f8a1d02da 0x118424f87650c76 0xfa45cf8bd700d2))))) (q (q (q (q (w 0x23fc093816f1176 0x1cbc72386010ec2 0x1be4169891f02ca 0x1a437c417d8c02) (w 0x8aa0c0c601024e 0x10e45e6826f02ee 0x24142cb81810eca 0xfa40b28e5102fa)) (q (w 0x49c02a816f1176 0x1cbc723876111fe 0x49e16986010fb2 0x1e820b2c33705a9) (w 0x59449c82db05b2 0x3d431d887f066e 0x5f430087d91c8e 0x1be20b7c2d31ca2))) (q (q (w 0x180423581c38e62 0x5ba157c6050022 0x18ec31c8633090a 0x5be0be8601055e) (w 0x302c6d78cf91845 0x5f600b83b9084a 0x5f4413891d1b45 0x5bc48f417d802e)) (q (w 0x2e449c416f85a6 0xb560988126855f 0x38ea16cc1710281 0x34cc17581e9057e) (w 0xbd637484be85b7 0x2162129c25305b5 0x1b4463842db8c72 0x23340aa881c869f)))) (q (q (q (w 0x1d9443388bb08c2 0x1e465c8a570fb2 0x1be403a806b136a 0x242401d887f00aa) (w 0x29d4321442591fe 0x173c2a88425039a 0x8546af8bb6884b 0xf8621883e08afb)) (q (w 0x37a1b4c369014d 0x60c06540df8246 0xf9c26a8b5c8197 0x1332269c4d3099e) (w 0x24a41f386f10792 0x134c07081371122 0x13364f48e3e8793 0xbcc1b444d39912))) (q (q (w 0xda615f89fe85e7 0x2092294c5290785 0x2a946ca46658882 0x1b3e258810119de) (w 0xec3e083d70d7d 0x1b4601d87e88d7f 0x1c5e01d8cdd0fd1 0x38ec64d823d1441)) (q (w 0x14d414f871703ea 0x73c01d88751952 0x33cc24c423d93fe 0xec50b44998aaa) (w 0x205411e8a168aab 0xd3c365423d8076 0x205403c87e8869f 0xec650471f8076)))))))) (q (q (q (q (q (q (q (w 0x1c5c2ed85d68e5f 0x21d44ff82bf0d42 0x310401d88150aaa 0x12622ebc03b102a) (w 0x944ff8a3d0bb6 0x155440a87e919ba 0x243c43844998076 0x1c641d58a29198e)) (q (w 0x158c6798c71069e 0x1c5e3a8887b0872 0x1844289863510e5 0x1c6454f888110fe) (w 0xd3c3658a290de2 0x98438b8a3d0756 0x1cbc3e0823d10f2 0x21ec21c88150aaa))) (q (q (w 0x1d4438f886f0bae 0x25ec2eb84990076 0xa4a11ec03b10da 0x97451f823103d2) (w 0xec40a81cf047a 0x326c14f82ea8527 0x8c41498281069f 0x73c11e8a3f04ba)) (q (w 0x8f601d8555102a 0x73c02a81e904b9 0x28fc12e8231069e 0x20540e7823d00aa) (w 0x27fa118c5550076 0x9fc64d8555053e 0x8c401d881504f2 0x8f41ae87e8847b)))) (q (q (q (w 0x8c601d88150462 0x1e720bcc179027d 0x27c449e423d81d6 0x1e143bd8abd07de) (w 0x258a13cc77d0f1e 0x3aac2e7853b0c72 0xf470c427f8efa 0x194c115876b0e86)) (q (w 0x1dbc2cc8c4b0ec6 0xec0f187770eea 0x1df43c4877b0f0a 0x18043b9403d8efe) (w 0xfb413f8011007a 0x1e3c55e8eab13e2 0x1e143bd877d13ee 0x1df44fb8279095a))) (q (q (w 0xf625687850ef6 0x39fc40f8491165d 0x12b425887850c3a 0x9e64de86391d56) (w 0x9d41018b4505a1 0x123213fc5970872 0x1cfc10186bd06d6 0x3102149c60f0c42)) (q (w 0x9b4577822b19ca 0x182c706434f84c2 0x267c1b5c6210d72 0x1dcc149834f0406) (w 0xcdc3c485970c02 0x1d0c025834f8eea 0xcdc575876904fe 0xfa42cb878f0eea))))) (q (q (q (q (w 0x12440e5427f8f12 0xd3458085e11a92 0xa8c0558b7706a2 0x180400887730bda) (w 0x72e3c7877b0bfa 0x1cd423082110021 0xd0c71b8b810bfa 0x72c3b4421189c2)) (q (w 0x2af4258827f0422 0x1e3c25687850ef6 0x1ddc296852b007a 0x1e4431c878b0c7a) (w 0x72e13c87890c6a 0x846677846b0d9d 0x2a3c13fc6430455 0x1dbc0708aad14ae))) (q (q (w 0x25a423583e7150a 0x1b8c3ba87890f0a 0x12c41088775066e 0x1e3c3c2877b157a) (w 0x165c31e87770a4e 0x18d43c886390f16 0x72c3bf82790f12 0x1dcc6d5834e8423)) (q (w 0x188430085e50e86 0x1d0438c8735068a 0x102c59685310afe 0x444b4846b07ce) (w 0x84439183430bfa 0x1e2c2cb81cb0efe 0x149c29687770f22 0x18f431a852b0c72)))) (q (q (q (w 0x1e143bd8abd0962 0x9e43c4878f095a 0x1dba01eceab007a 0x1e3c2ff878717ae) (w 0x11b424b41cb807a 0xdc4101836a8423 0x9e665380108407 0xd3e26b84d91405)) (q (w 0x30421b5cb8d0edd 0x111436d83ef8096 0x1e041b58e648817 0x421b5c1450f76) (w 0x13fc5674499987e 0xce619c801089c3 0x144e3a6805b1071 0x15563b2805b1175))) (q (q (w 0x22b44888d7f1d79 0x1adc46a875b11ae 0x55c46d457f8456 0x72a2ebc7d90eca) (w 0xf4400845e58172 0x5c1ea8aa687a3 0x183e681801087ab 0x1be22efc5df0021)) (q (w 0x327437c465380f2 0x1b3e48f8e710546 0x7d60fa8cf11849 0x7440b1825f0b92) (w 0x1b3c45286f91716 0x236a371c2150db7 0x1ac37c47178c72 0x1cbe52b807e8e3f)))))) (q (q (q (q (q (w 0x39c40ce825519b9 0x1b8c29d88a50db6 0x5dc38f872f04ab 0x287431c8e6882ef) (w 0x1b5c6638a9d0872 0xd8c2988d3f0e1e 0x7f40ce86cf136a 0x229402a86db04aa)) (q (w 0x23fc0bb88cd07d2 0x24320bbc8bb0dc6 0x1c7c3b242558c6a 0x1f020bbc65302ee) (w 0x14ba329ca1907ae 0x275c02184b308aa 0x52c3914043828a 0x290c0a3804308ab))) (q (q (w 0x1b3c1eb8a188d9f 0x10e52181470086 0x2e6a1ebc36b0eed 0x1d0a11dc23b0472) (w 0x1daa367c74702a2 0x1b3e367816702aa 0xc6a36dc0550829 0xc7238fc0f5066e)) (q (w 0xcdc2e8472f866e 0x1d0e3da88b68e7f 0x1d5e01d863d1439 0x422d5c5ab0fb1) (w 0x173c154446b88d6 0xa7e14f80108553 0x422f0c5e10021 0x173c2fc45358a6a)))) (q (q (q (w 0x14ee2e7853a8bf3 0x422edc5db0021 0x173c15345d58baa 0x11b62e7846c854f) (w 0x42233c4670021 0xa8c00845d98bb2 0x1d864ce80108547 0x4229cc5cf0a71)) (q (w 0x29d40084769965a 0x1dbe59780108ed7 0x42240c4810021 0x243c008447388e6) (w 0x1e162e78bde8eeb 0x423c3c9790021 0x25d40084789903e 0x13b627680108f17))) (q (q (w 0x423d0cbbf0021 0x173c5ee45e38bc6 0x1ed65c480108f57 0x423ddc5cf18b5) (w 0x350c00847cf993e 0x1fae56780108faf 0x42406cc790021 0x25f400848159602)) (q (w 0x207e5e08010903b 0x42424cb430021 0x2fcc008439b8736 0x23ce543801090eb) (w 0x4247bcab90021 0x33c008490396e2 0x242667e8010819f 0x387a485c5cf1ce1))))) (q (q (q (q (w 0x2aa4008490f8b9e 0x1c6e38d80109223 0x4248cc5cf1635 0x173c62445a38b46) (w 0xb9e1738010924b 0x421efc5cf07bd 0xc1c008492d9b72 0x5e00b8010860f)) (q (w 0x422f6c5ed0021 0x25a4008446988d2 0x2ae0558010926b 0x42054c0a90021) (w 0x392c008435386a6 0x24ee5658010926f 0x421bac5cf06e9 0x10cc00841e383c6))) (q (q (w 0xe461c880108867 0x2d5249ec5cf16f1 0x132c00849438b9e 0x259e4da80108997) (w 0x424aac9550021 0x8d400846298c52 0xcee19d8010846b 0x420bec17d0021)) (q (w 0xd1c00843b38766 0x13fe27f8010868f 0x4223bc4770021 0x173c68b4425884a) (w 0x1a3e347801092d3 0x421d8c3b10021 0x295c008496f964e 0x8462e7821092eb)))) (q (q (q (w 0x42270c4e10021 0x10c00843d587aa 0x10e2e488128023 0x173e0988127018d) (w 0x49c3f147a98f52 0x1ea63d48131149e 0x1f8a1fbc46b07ed 0xcf43ce4979949e)) (q (w 0x206219ec87910de 0x42c096497b88c2 0x16fc1e685bc92fb 0xdae0b5836a879b) (w 0x2c0a4c1cb8d0fed 0xe742444985886a 0x12b4319845a8913 0xf4420283a90fd6))) (q (q (w 0x18dc41943d1926a 0x20f40ab8bc888b7 0x18d4245845a930f 0x265665887e288b7) (w 0x1ef222dc0c708b5 0x18f4063883d029a 0x52c5e449978f32 0x265e3cc89971066)) (q (w 0x37e25b80df0a5d 0x51441b88411a09 0x4f424588329333 0x266405681151a16) (w 0x24c04c804b01be 0x265c0a288371082 0x20cc283848a827b 0x48408a83810fc6))))))) (q (q (q (q (q (q (w 0x34144ccc997028a 0x10440a288371082 0x38b466f408f811e 0x2104208808f096e) (w 0x23e4cb8145106e 0x12de66f852b1c59 0x122a4cec14501a9 0x2b46858833132a)) (q (w 0x23c04884b7133a 0x51441b8841027a 0x16ec422408f932e 0x12743c4883b08c2) (w 0x14440408575126a 0x8c01281fb07b6 0x15422d884d1082 0x305c41c883d085a))) (q (q (w 0x122c4198381132e 0xe0409287e3028a 0x115c15a848b1066 0x23c04680af12ca) (w 0x20dc0a28997096e 0x2360a280d51082 0x342c41984b30915 0x12c06f8998824b)) (q (w 0x51441b88410136 0x4944ce808d132e 0x267405682b501ba 0x2364cb8145011e) (w 0x342c60b8089025d 0x20dc420830d061e 0x2260668997028a 0x24404984571b49)))) (q (q (q (w 0x24cc2458309056a 0x254402580891066 0x20dc42084b3095e 0x2260468997028a) (w 0x35c08a85070fc5 0x23e4cb8089028a 0x35c05781231a31 0x5144208837132e)) (q (w 0x30a4419808f0916 0x22404689970092 0x337c0a0848a811f 0x23c41b88410126) (w 0x2240a280d7015e 0x7c404d40df932e 0xad42458cdf0622 0x20dc420836701be))) (q (q (w 0x2bc04a808f011a 0x265c044814501ae 0x342c6128090811b 0x23c04a808d1066) (w 0x2263f18089028a 0x226044802d0fc5 0x261a046c2c70621 0x23e044874d0c7a)) (q (w 0x22404780c70541 0x165c1f48bcc8113 0x20cc0a887bc811f 0x2243b9863d018e) (w 0x2243b980c7181e 0x20cc1d38be28113 0x17420040df8112 0x36345da80f8822b))))) (q (q (q (q (w 0x211c3c4843904ea 0x49641c80891082 0x36a09ec081002d 0x140c41d40db9452) (w 0x5a0fdc0e101ea 0x302c48f42a189e6 0x7ec30b42b58966 0x149c55e84ad12da)) (q (w 0x1acc48f89291816 0x20dc42082b501be 0x18f406387bd0112 0x7ee31a884d1062) (w 0xac414d81a70415 0x1a943a0871f063a 0x2fc06080df0d66 0x1a4434f86610a66))) (q (q (w 0x1f8432580070e02 0x3d44198337106a 0x12cc1d88d18800f 0x4f400380b50ee6) (w 0x62c31c88470bfe 0x24e4289806100ca 0x210425e8aff0ca2 0x31c3de8089106e)) (q (w 0x20e442588310102 0xfbc55e400783f6 0x1a3c0c5849d0a56 0x4dc3a680550fd6) (w 0x11ac26780e11336 0x1ef404488371082 0x20ec04084f3018e 0x1e0fd8839000e)))) (q (q (q (w 0x12dc0fe808b0239 0x9d4138874d05e6 0x12cc31c852f108e 0xbb417e81870542) (w 0x1acc5f18be501be 0x1c337892913ce 0x20dc420883f1066 0x7ec42580810112)) (q (w 0x1e340863d1062 0x492045c46b19dd 0x1b2c258883b0756 0x28a406d808b1086) (w 0x2e5c35982a10aca 0x20404483a701f2 0x20cc13a884b000e 0x1ef402d84190c7a))) (q (q (w 0x18e44238439018e 0x11cc3f58d2480b7 0x15942ca88451086 0x1c642f98345153e) (w 0x1ef425980db0a5e 0x18d44268081018e 0x20cc13a80851096 0x211c21c84190c7a)) (q (w 0x16e02d81870c72 0x106402d84f30279 0x21629a857c80b7 0x21442285970405) (w 0x20dc1f1837b065e 0x18d4425884d0112 0x20cc13a8081000e 0x20e431c88470c7a)))))) (q (q (q (q (q (w 0x2b84422408b80b6 0x27c4412853107ce 0x302c2958abd16ca 0x204402c871112b2) (w 0x20e42ff88430116 0x20d43f0883f00b6 0x1ef404488371082 0x18f4419884d018e)) (q (w 0x18d431c884b108e 0x30c40d081d480b7 0x702045c44d12b2 0x292c53286850032) (w 0xcfc1a086130c92 0x1c8410185bd134a 0x9b441f88350082 0x1e2205fc7e10112))) (q (q (w 0x21141d987e3077e 0x30642388410b2e 0x91c05f808b1a21 0x18f441980c70f7a) (w 0x16c3a6884b108e 0x18d442688430182 0xdea045c0810c72 0x20dc1b18dbd1bb2)) (q (w 0x1a2205fc639000e 0xcbc5928203038e 0x18f4419884d0112 0x18d431c884b108e) (w 0x7f453340db800e 0x2644130825f0ac6 0xdec1ae81d1077e 0x20dc05f853101b6)))) (q (q (q (w 0x30402d874d108e 0x18e40428845109a 0x1e04080070c6a 0x2044003806b0fc5) (w 0x210c02d874d0116 0x3982003c84b0bfe 0x3a4318405b82de 0x22e11e8870810b)) (q (w 0x233205fc795117d 0x2232060c7b301d6 0x26a06dc00b12ee 0x7b206fc2890092) (w 0xf4c62840e9896a 0x4760b583f881f3 0xf5c08e8d2d10e5 0x11c40818918823b))) (q (q (w 0x20ca092c0230ed6 0x4963f4812505aa 0x247a0c3c6350ed1 0x1f8c235849d077e) (w 0x75669b87e8834f 0x343fb816d0fd1 0x7ee6eb88da82db 0x82e01d83750701)) (q (w 0x8f64598aab1101 0x2054144c5fd11dd 0x23c2150c5450a96 0xcbc19b8335010a) (w 0x2162a4854b0742 0x17f42cb82930349 0x34c440788ef11ca 0x15344dd822b0c6a))))) (q (q (q (q (w 0x1fe42a485470a8a 0x217404282d3111e 0x6e40dd81b51936 0x23a431c88e70542) (w 0x18e4473858d1826 0x6ec0da8c9b0a8a 0x64442040858372 0x364a042c0850323)) (q (w 0x6ec0da81b90c06 0x151430288411376 0x20540c842938a8e 0x152c2a28289056b) (w 0xc262ff88ee85e7 0x136c1f482f50d55 0x118446188b10632 0x37c44068c5d052a))) (q (q (w 0x239410285fd12aa 0x15242a5822b1a62 0x217419b808511a2 0x6d44078c9b05e6) (w 0xc2447781bb0372 0xa944aa42f58a8a 0x5bc42042a58376 0xc2447082f51376)) (q (w 0xbcc42e85470a8a 0xddc46142f38c66 0x1b5c601880d1162 0x6fc1d5824b0d32) (w 0x152c2a2855b0ab2 0x326c04288d10a8e 0x239c0dc81bb036a 0x2394102858d05e6)))) (q (q (q (w 0x21742a485451a62 0x9da042c1b90456 0xa942a285471376 0x23bc0dd81b50372) (w 0x25a42a84085810a 0x2161448084836b 0x279447041b98542 0x6e60dc88410c0e)) (q (w 0x15140dc82930569 0x642042c0850a96 0x27e2042c0850076 0x1fda0c8c10509e6) (w 0x2c343ec41b992ee 0x8f4459884e8377 0x9de3028088847b 0x175a144c6330fb5))) (q (q (w 0x18e429242938c02 0x2c3442542a18c6a 0x2a7c37b8dc6854b 0x44442642b5887e) (w 0x22441e883b1062 0x11b400b41118f7a 0xbd601d808085e7 0xc261d184fb05e5)) (q (w 0x254218cc0850751 0x2144fb4345810a 0xdd60428c7686cf 0x1dba1bbc0851579) (w 0x21400443a1810a 0xea6042891c8013 0x1e221e9c0851795 0x21451d43db810a))))))))) (q (q (q (q (q (q (q (q (w 0xfe60428ad087df 0x25aa22dc0851761 0x2145fc4471810a 0x12de04287b88917) (w 0x317a27ac08509e9 0x21466f44fb810a 0x141e04288268a07 0x3592288c0851a95)) (q (w 0x21447b4513810a 0x14ae0428d748a4f 0x2a5a2a2c0851221 0x2144d54547810a) (w 0x152e0428d728a93 0x24da054c0850151 0x2145534559810a 0x15d60428d468ab7))) (q (q (w 0x115a2bec08514b5 0x2140de4457810a 0x16360428e3a837b 0x1d8a2ddc08512c9) (w 0x21421545bd810a 0x4ce04281328857 0x1e322ebc0850d45 0x21436e45f3810a)) (q (w 0x185e04286a08c27 0x13fa0bec08502f9 0x21412944ff810a 0x104e042841284a7) (w 0x13821eac08507a9 0x2141be44e1810a 0xf4604283d086fb 0x314a042c0851a19)))) (q (q (q (w 0x2b4c1b746498a76 0x1a062fe88a28cc3 0x297a348c6011145 0x172e03c8cdb0b96) (w 0x174a350cc070a91 0x13822e9c389070e 0x1a821cbc535072e 0x13861f98c0b0772)) (q (w 0x79e1c4838703cd 0x17ca350c1fd0811 0x17ce29a8c0b0f16 0xfcc27a81d909d9) (w 0x1e41f741d988d6 0x13d6332837689db 0x1a8e23587310705 0x1b5e44985ff1145))) (q (q (w 0x17fc44946a38d46 0x1bde378851e8dbb 0x972380c6391115 0x136c38342818502) (w 0x1dbe5eb83828ec7 0x24223c4c4db0e01 0x74c13c478b853e 0x1e2c30787390706)) (q (w 0x20d429a87a10742 0x1c723b7c76f0d22 0xe241c583870f12 0x225c3518887114e) (w 0x1c760fe838b8ede 0x1c023c4ccaf0fad 0x267c35989e103ce 0x98413d878910a2))))) (q (q (q (q (w 0x73c620825905da 0x1a4441a803b10d6 0x79e45386a3110e 0x81442885ed149d) (w 0x1c740f388170716 0x1dbc44b8691106a 0x191a0f3c6d70c66 0xe0a1c5c76b0a6a)) (q (w 0x1a4441a876b03a6 0x224a36ec8a30dba 0x1de42ff84b31816 0xc040ac81511116) (w 0xec4358389070e 0x1a8c4438691106a 0x228c44186dd10a2 0x1f0c03b83828e03))) (q (q (w 0xe0e44180550e02 0xe0c2ff84711125 0x1cba1c1c8831146 0x18d451f88a703fa) (w 0x195c07a803b10d6 0x226c48b888b0dd6 0x1b54338881703ce 0x1a8c44385d30dce)) (q (w 0xe141c186dd10a2 0x1b5c3488835070e 0x9d435e8c468daf 0x131c3cf87530dd6) (w 0x504070817502fe 0x21ac1c483870286 0x21440f3889b0076 0x20d435188870dba)))) (q (q (q (w 0x1c0636b87c30d22 0x1b4c5168407098d 0xe14380888b122e 0x1a8c4438389070e) (w 0x1f0c0f3889b0706 0x5d409f44078dae 0x131c075879f01c2 0x28b42e987c30712)) (q (w 0x101c02a84210da6 0x221c1c383850706 0x1b5e36e88510d46 0xdac4c284a91145) (w 0x1b5c44589ed0ef2 0x38407587c30f3e 0x1b4c51684c70ba6 0xe0c20380550842))) (q (q (w 0x79c44d86dd10a2 0xe1c1c286a3110e 0x20d401d886b0712 0x31920f3c6810d22) (w 0x154238436b866a 0xee46c18c0a8707 0x14d45b2849a870b 0xed418c43878c72)) (q (w 0xe1c1c685350812 0x13fc24b438988ce 0x14d41c3838d0812 0xefc0d743898712) (w 0x14d41d087390c1e 0xe8631a8387071a 0xe8c68983bd0541 0xe1c1c685350742)))))) (q (q (q (q (q (w 0xe8c31c87b4870f 0xe241c385870c6a 0x3cc09b43878742 0x2d46a940f380c2) (w 0x71c14040b583ce 0x15416c8df68503 0x20643a4867085b3 0x3840bc438987d2)) (q (w 0x1b4c5168961097e 0xe243e082d90842 0x81419e83e9097a 0x1fa20bcc4190af6) (w 0x76c35f42d991b2 0x13740b0853d098a 0x18cc31a887b10e6 0x12f4045879d07d2))) (q (q (w 0x15ec102833d1102 0x3722045ca190832 0x28400d83c7008e 0x39042c281d715d2) (w 0x6e0f3843500ce 0x11e5778239051d 0x26c409855f123d 0x8c00e802512ce)) (q (w 0x7cc08081ab1232 0x11c0d981b106c2 0x62c025839d048e 0x75e1cc86390c6a) (w 0x2e6c0d9857115dd 0x91c0c5863903ae 0x75e02583a3073a 0x293c00481c90ed5)))) (q (q (q (w 0x76e40e834d06a2 0x11942a383f10631 0x2f5c39881d301f2 0xcf6281852e83e7) (w 0x27d21a8c0690285 0xe260a988dd02a2 0x127459583ab1309 0x1ac46218d3a8733)) (q (w 0xfba1d0c0550fe2 0x113c61843b580ee 0x10860b88754880f 0x1f021d6c3ad0269) (w 0x1b3c3bb8751029e 0x1f14761877a829f 0x143c4e0861e897f 0xe243ed44c589b6))) (q (q (w 0x1fac57d84fe8713 0xc6427f87dc898f 0x136c7284585941e 0x161e50e8e4717b2) (w 0x5142478141131d 0x11cc1f3863b0b0e 0x18cc1c383db0b4a 0x7c230846b07b6)) (q (w 0x13fc13c849d03a6 0xefc63483b3093e 0x7e29a8a0f17ae 0x161413cc467092d) (w 0x6721d9ca0f09fe 0x102400f83db941e 0x12721d9c5350766 0x2f5c1df8b650bb6))))) (q (q (q (q (w 0x242888cd48813 0x16166318b1e88e7 0x39a22c3cbd11545 0x27fc11545a58bda) (w 0xdbc0f080a68ba7 0x29e35e865706e2 0x241a340c8490625 0x79c10046918c6a)) (q (w 0x192e0f3864a8403 0xe52326c1e70c99 0x79c362439583ce 0x1afe0f38a028d47) (w 0x1902362c1e70d91 0x79c322464183ce 0xaee0f382ba8c8b 0x692364c1e70fd9))) (q (q (w 0x79c6da41a583ce 0x68e0f381a28d9f 0x347a36bc1e71b6d 0x79c36046dd83ce) (w 0x167e0f3859e8d83 0x102380c1e71c01 0x79c1e1404183ce 0x8a60f382288787)) (q (w 0x8fa38ec1e711d5 0x79c02c423f83ce 0xd3e0f3834e80b3 0x1b820f3c1e70a51) (w 0xa2294c91b0b4a 0x4c404b40298c76 0x16e169805a812f 0xb622d2cd2f12ed)))) (q (q (q (w 0x6dc11d42d98076 0xdc418b824c8477 0x17d457c80d8862f 0x133a241c47d0906) (w 0x2e7c4e344cf88d6 0xb424745f588d6 0x1d9c49a89c7091f 0x237468a815707a6)) (q (w 0x1fac55b83450966 0x514454846b0bea 0x17d61c487910fb6 0xa1c40786131c2d) (w 0xb402580910516 0x55c0ac87671102 0x1f6c0a288dd1a2a 0x55428187668123))) (q (q (w 0x18f417988810a5e 0x12cc5a984970776 0x271c33183190122 0xec43ed81451152) (w 0x2462fa83890f22 0x23740ac870d1101 0x2444e38c250966 0x2463ed83890f22)) (q (w 0x5542be833d0ecd 0x12cc31e88810586 0x51445483890f22 0x55e1d1839d0fb6) (w 0x2440acc5fd1219 0x1c9c2ed87308123 0xb0c1b18a068587 0x281a1c4ce51193a))))))) (q (q (q (q (q (q (w 0xc021c4c389003e 0x11ac41043a388c2 0x1cb444c45f588c2 0x153c2e046138e66) (w 0xe2c47d454f9d4e 0x21a43eb890d0bfe 0xe2e18a88690f0e 0x8860f082211841)) (q (w 0xfd2386c06b0a31 0x18946e98579073a 0x14e42af863903d2 0x2fc410a896704b2) (w 0x7a603c8025039a 0x25a21fac785070d 0x2d4c0a7453983d2 0x14b440087228af3))) (q (q (w 0x5c26984670162 0xe2424e8b530936 0xa7c2bc8e99124e 0x14e41758635052a) (w 0xec0f4810b07ea 0x1ac0128055039a 0x1eac4ba807900ea 0x17f437141e9839a)) (q (w 0x6f20f4c1e912ce 0x6f612e82e903e2 0x32cc0de82bf1939 0x7a44b982e9039a) (w 0xfac10441bd839a 0x1241af812e83d3 0xa5621a83c88413 0x9f20c8c1911525)))) (q (q (q (w 0x4da1c4c9f909fa 0x122420943eb81c2 0xfd64b18c0b0726 0x16e415983cf0055) (w 0x1acc378837106e6 0xda61b48c408827 0x1bea221caa10885 0x3d442744d380b2)) (q (w 0x191432f452d90e2 0x3cc328893900ca 0x14e6016809480cb 0x54c2bcc1270111) (w 0xec13b41538076 0xec51180888c4b 0xafc2f0415382a6 0x180404442bf8596))) (q (q (w 0xf8e1f1822a8597 0x219a0a9c15308f1 0x18f40a9465f8bfa 0xe040c48b5682a7) (w 0x147419c86f28313 0x375c48688cd10ce 0x181430088db0fb2 0xd1421684050916)) (q (w 0x484065849f096a 0x35408b80dd146e 0xc3c08f832f06b6 0x283c145818d006a) (w 0xec04481530c7a 0xd644074035828a 0x18dc04840cb86ae 0x47e024897c822f))))) (q (q (q (q (w 0x3a3c1c0830d1cda 0x361c1ac811e8243 0x48426d8189061a 0x5140a9863d022e) (w 0x309208bc4d5006a 0x1240d6812f019a 0x4861c08e45023f 0xec6a486250bc5)) (q (w 0x6b20c4c153061a 0x283c0908189053a 0xe0408b84d5006a 0x178a090c153028a) (w 0xd5c1ac8d490c0a 0xec04481170242 0x3a8c2f14117806a 0xec1ab83591a92))) (q (q (w 0x39141c04121806a 0x6260a981450242 0x198c5fe83d3023d 0x6240c6c1ad005a) (w 0x4841c08153141e 0x116c2b44121828a 0x4ac24b865b08fe 0x34c1d48c748313)) (q (w 0x34e0958189068a 0x48c17985bb0135 0x42c7078d488257 0x11b409586370c1e) (w 0x2bc06680c9092e 0xe04186819f01a6 0x18f450780c98076 0x48401a814502a6)))) (q (q (q (w 0xa640898d3881a7 0x322c6a4860f01ea 0x244c747851b0196 0xcbc1ad835706b2) (w 0x22408b812101a6 0x1f3a065c0350076 0x352429584b70416 0xb448c8bfc81a7)) (q (w 0x44e1a5820b07b6 0x4cc5fe8017023d 0x1e0c08981ad005a 0xc34069818d0696) (w 0x32c3c186370696 0xd40a28153141e 0x2b458881ae8197 0x352430740d3861a))) (q (q (w 0x34c3128637096e 0xd40a28153141e 0x125a01ac0cb050e 0x15e2059c0b31b1e) (w 0x53439140cb8076 0xd606580350eae 0xd401d82930111 0x12d401940358c7a)) (q (w 0x32e1a287ea8067 0x1fac2358bf70689 0x6844c9860e81a7 0xec16a80888227) (w 0x17641214035806a 0xbac17480cd0012 0x49c0448b0f0d3a 0x3ec011801d028a)))))) (q (q (q (q (q (w 0x47e3538e98822f 0x1d6c6fd80f70eb1 0xa4523811f04d6 0x8cc2e68c7f085a) (w 0x4bc660832f0472 0x33402685af18d2 0xbac17480090bb6 0x1540a28b0f0d3a)) (q (w 0x3ec1ba8023003a 0x18fc48c8b9f08c2 0x15e401a802516a6 0x1b940778919022e) (w 0x2e7c75080fb0612 0x3845a9849b06ea 0x8ac0988035027e 0x940348145191a))) (q (q (w 0x250c24e402980ee 0xa40a0404d8936 0x373c3c24029828a 0xefc0a2804d04ee) (w 0x3f4113812480d3 0xd40a28141027e 0x10e420040778052 0x1d4443d887110f2)) (q (w 0x29fc02a8ab3109e 0x18d419b876681ef 0x59c3a7875f0d4e 0x18e41158a7f01ee) (w 0x4ec02a80750396 0xd40a28b8d0282 0x38403bc0770052 0xefc24e846b0766)))) (q (q (q (w 0x1a60a2813f00d2 0x56c3ce40f79216 0x2e3208bcce10ea2 0x59c637411f828a) (w 0x4fc070807708ee 0x3dc0e580690282 0xd4014811f0276 0x1c9c3b44077828a)) (q (w 0x1fac2358545095a 0x47c09d863500ee 0xd4014806901ee 0x75c13f40298016) (w 0x12cc1bb8545029e 0x2ab44ba87eb0016 0xd40088cef099e 0xd12034c46b0052))) (q (q (w 0x1a40f6898f091e 0x2c01a8145126a 0x1a64ba87eb0052 0x1a42ba80e907a5) (w 0x2c01a80110fd6 0x198c1e940698052 0x2c01a81ed1486 0xedc5a940778052)) (q (w 0x1dc279855b028e 0x1de014800b006a 0x8ac05881d714a1 0x24c04d806b0ae2) (w 0xddc02584ad0c72 0x12cc0a3814f0016 0xd40a280770a5e 0xb3425340e98052))))) (q (q (q (q (w 0x1eac13b40f78096 0x8ec00480f70202 0x3a401789a715de 0xddc0a3814f0096) (w 0x14bc25984ad0962 0xa40058035028a 0x121203bc07700d2 0xa403b80690bfa)) (q (w 0x8e40044069806a 0x1de04d812d03e2 0xc6400483b714d9 0x3a6005804b0092) (w 0x188a08fcc250125 0x198c2be4121828a 0x514090898f0a5e 0x486014800b006a))) (q (q (w 0x14bc2be8031023d 0x51409081ed029e 0x47e014800b006a 0xf94604821107a9) (w 0x14042be83b70062 0x5140f6814f0a5e 0x1a4014800b006a 0x15f409180328063)) (q (w 0x3a2019c00b0a5e 0x14e406e80d7015e 0xc4019898f005a 0xa401a8145023e) (w 0x52401680b28063 0xd40a28031028e 0x248c46940318052 0xa401a86070067)))) (q (q (q (w 0x2c44046812e81d3 0xa3400480ad0d3a 0x514016809b01be 0x290c00583450096) (w 0xa401884b3131e 0x42c03b408d806a 0x3a4044896705d2 0x9401180430abe)) (q (w 0x2342b880691232 0x26c0368b9f0612 0x514016809300d6 0x290c00583450096) (w 0xa401884b3131e 0x2c42534043806a 0x8ac2b881d700ef 0x12b4049809b00d6))) (q (q (w 0x18e40a7804b0aea 0x7b4018800b06ee 0xd40218147028a 0x1d2c20b406b8052) (w 0x3dc085897307f6 0x2bbc11d828f0012 0x1ac01789a7003a 0x15d402586391862)) (q (w 0x18d425684b106ee 0x10c0f68147029e 0xd40a280690062 0x263a00ec0290016) (w 0xa401a814f16a6 0x2aec281402f8042 0x84017802d03da 0x74014800b006a)))))))) (q (q (q (q (q (q (q (w 0x119c5eb890a8043 0x53c28184ad092e 0x74014800b006a 0x97c0f8858c805f) (w 0x342411b403184ba 0x23c36c869b084e 0x8ac48a8593083e 0x242c3f582c50062)) (q (w 0x9c18c8405081e 0x198c61280910756 0x374216863516a6 0x2f5c1b38877012a) (w 0x35c0578503090e 0x7401081450966 0xa4017800b0c72 0xbc25980b3006a))) (q (q (w 0x23d2013c021028a 0xd4014802717ae 0xc2c04083d0805f 0xb1c1aa80090216) (w 0x3341048129025e 0x16ec1d48a43028a 0x115c31f83450822 0x74005898f095e)) (q (w 0x9c01481ed005e 0x2c3c1654043806a 0xd7c004848503da 0x2c4c784570c7e) (w 0x290c0a280d5015a 0x17fc019406983da 0x18c42fc85d516ca 0x10c06a80ad00d2)))) (q (q (q (w 0x290c01081450922 0xd1420784850752 0x263c25784570c7e 0x7b4017801d0016) (w 0x2e01a80270052 0x2c24e83bf11e9 0x2e01a8029004e 0x10aa00ec0350372)) (q (w 0x114422c81910a4a 0x72c25986350a5e 0x1ac40aa8151001a 0x2c01a81450fd2) (w 0x35aa010c01d09e6 0xd400887230296 0x4601a80210ca6 0x1bbc0ae8b7d0395))) (q (q (w 0xd458c80ff0fd2 0x293c13b40218016 0x8423580278016 0x5ac37283d68043) (w 0x2c01a87f70fd2 0x1fda014c0110042 0x2c01a802903aa 0x424008c0110042)) (q (w 0x222010c145027e 0x8601084210302 0x5b2014c00b149d 0xbe01080350016) (w 0x125c1d784830631 0xd14005814507f2 0x2df408b81ca8087 0x1a601a851508fe))))) (q (q (q (q (w 0x1fa2035c00b1c71 0xbca046c00b006a 0x1ac0e58b7d0086 0x14bc0348501011a) (w 0x10e0a2863506ee 0x12cc01e8e390fd1 0xd40a285050a5e 0x42409f403d8016)) (q (w 0xf40214069828a 0x37201eca0f00d2 0x12cc5c783dd0622 0x6bc0d581670396) (w 0xd401487e9001a 0xf40a28a0f0016 0x86010802f0022 0x283c281837704f1))) (q (q (w 0x1fa2013c02708a2 0x36358800d02aa 0x275c01381551cb1 0xb4c50c82d30042) (w 0x5e443c4029806a 0x2192017c84f0462 0x106c16886d31056 0x1d7a01ec3370b2e)) (q (w 0x1efa021cd7102aa 0x10c01e874f02aa 0xe40ab82ed005e 0x118423683870c6a) (w 0x125c22e83ab0782 0xa404489a90936 0x12cc31c85f7090e 0x9c0a782c510ee)))) (q (q (q (w 0x440058035028a 0x6e2013c42d0042 0x9c01a800b0042 0x7b41d885ba804f) (w 0x9c010898f01b6 0x302c0198603006a 0x7b44c78445068a 0xd4010802701b6)) (q (w 0xd4005800c8053 0xa4013844d0042 0x9e490857c801b 0x524259852f092a) (w 0xd40a2814f131e 0xbe22a86528053 0x14bc490807b0afa 0x840068035028a))) (q (q (w 0xe3c01a802111ea 0x12cc47a4033801a 0xce01080350066 0x11c0d981b106c1) (w 0x12c205897d00e6 0x14ba01cc39d0a0a 0x18e401c8377004e 0x7b425f81470c6a)) (q (w 0xd40a280290066 0x9e00680210022 0x2c2014c62d10fd 0x12c085812901ee) (w 0x5c29784ad06ee 0x51400680111216 0x7b425f814f028e 0xce01a8021004e)))))) (q (q (q (q (q (w 0x314010803511e9 0x9c019890b002e 0x9e0068011028a 0x14bc1be802f00f5) (w 0x340108035028a 0x8aa017c027092a 0xbc0dc4033850a 0xf6010800b006a)) (q (w 0xd401e84b30371 0x16ca01ec0210016 0xe1c1fd84170482 0x18e401c897d0bfa) (w 0xddc01485750096 0x51c0a78635005e 0x9c01e81ed097e 0x5140088021001a))) (q (q (w 0x12540d7400d806a 0x4600e84b30016 0x264c69c85fd0c1d 0x125431a81ad0342) (w 0x4400e84b30016 0x4424a81aa8023 0x4600e84b30016 0x2c35881510fd1)) (q (w 0xd4008801d0396 0x760d08df48023 0x181c3638e210016 0x25e43d48a4f0342) (w 0x18e4008800d0016 0x260c2d2813e8043 0x2c01a814501f6 0x2e010800d0022)))) (q (q (q (w 0x4ec4c1816b1765 0x8400580ef07ae 0x51401a800d0022 0x360d781128017) (w 0x2e3421081810fc5 0x13ec24e401182e2 0xef41bf40218936 0x11ac1e440279b8a)) (q (w 0xbe01d8e848053 0x8aa01ac1e10b1d 0x83c115403984f6 0x10e1998370807b) (w 0x147a023c7290455 0x11f418c406989aa 0x1ee4a388be80d7 0x942044c0e115d1))) (q (q (w 0x3102046c1950326 0x46c11540918062 0xcd426e823f15fe 0x233446d88670f66) (w 0x111c04088ed1016 0x25c0988a430bfa 0x73c1b480908127 0x46c02a821e8123)) (q (w 0x25c11883b30122 0x1c1c4254095848e 0x25450e8a19109a 0x4c45218a5d047a) (w 0x24c20c863300b6 0x235426e823e812b 0x85c00188e30f5a 0x1c2c4f38097043e))))) (q (q (q (q (w 0x19cc34b808d0cde 0xecc0988a431036 0xdc2001c22b0a9a 0xab427486a30886) (w 0x139419a836b05da 0x1e9430d823f1616 0x215c43888cd1076 0x23400188c1117e)) (q (w 0x279c34b86b30de2 0x206c33786731252 0x16c04a822b00ce 0x25c0988a430832) (w 0x14642aa40038126 0x1cfc486409380aa 0x73c04980958c66 0x19c04a40938832))) (q (q (w 0x121443380930456 0x111c04088cd11b6 0x242049c1310bfa 0xd74527409580aa) (w 0x2184028874f050a 0x3d4164872d0766 0x146204dc05b00f6 0x21843a7817b00aa)) (q (w 0x73c26d83b30cfa 0x2be42c8e6110d2 0x394419b87631439 0x184a058ca191096) (w 0x4c420a85f5173a 0xecc04a82ed0832 0x2bc05882311882 0x24c12386330136)))) (q (q (q (w 0x232c1a2409b80b6 0xfa4028821d0e9e 0x5c19783b310c2 0x219c26d870710be) (w 0x14b407a872d10a6 0x19c20c80e100f6 0x21fc19d890c80f7 0x21646fc8860815f)) (q (w 0x23fc7198ae28163 0x2c468d88d510f2 0x19bc51683b3100a 0x19c319807b026e) (w 0x4c402d809b0456 0x24c00184190a9a 0x264c4ff40038016 0x28c32c400f801e))) (q (q (w 0x3c36486410636 0x1b5c33f853303d2 0x1d044e58b0b0d7e 0xdbc35986bb0d4a) (w 0x31041d982ed118e 0x222446087f30a9a 0x138c42b8337119a 0xc72007c8cf09ce)) (q (w 0x15ac53d80190d82 0x1acc49489530d4a 0x2c2c35f8957125e 0x99c13180a70df6) (w 0xecc463820514fa 0x139c007822b00ce 0x233c19b870709c6 0x106402d8e470c66))))))) (w 0x233442b88c10fe6 0xc45f8c9310e2 0xe31c81310126 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,72846304009433745954824223),(2,18943649122957368540276134029824450600),(3,123707273224246),(4,98967590600839),(5,33),(6,138551485317234),(8,10671595665),(10,747804643539490373091471999016),(11,121510666289266),(13,18777475346039407842486787209001435167),(14,131956899070086),(15,129208119517298),(16,13893157006),(19,70730683825116388485349511),(20,542252195171884259039995224078),(21,297137347494716231541116469282),(23,15705055338),(24,833264898855452814),(25,132503030603822),(26,1360118426701742121),(28,132503030833198),(29,1581239),(30,102815948431406),(31,15436136569),(32,8782530966035846037480816169443342),(33,11806208973588706730016),(35,1080990919329636398),(38,14631354483),(40,37782879903088132489469969),(41,6899870500373311791134),(43,126458871070816),(44,1072086299564918101250582765585),(45,16174759991),(49,8892371075658583056529),(50,47521746744197034613650580761506676754),(52,1585388571379564576),(53,977397131307974850),(55,411078048925822023393198867443441444667426),(56,113809185431582),(59,557137098310836503526706970769),(62,932352336927637648),(64,1491059),(66,1013431426891849922),(67,130872971774374953070362638),(68,46849454574777929994330126),(69,475416127140564098874016751663),(70,166029410197518),(71,309519165923762285324668370958),(72,127005875363982),(74,127005875363855),(75,981886983817388059),(82,34458075608697675058839575),(84,6936818041063652671602),(85,7158183480145870897266),(87,5111642625367287415847145200410638),(90,15089589791725851959306),(95,8265123215508995792923),(96,981870488727281691),(97,126457663111246),(99,12215115830),(100,20463453967950468862374146174395271538576750485649),(101,986400481600544882),(103,1058472919582457970),(105,1067473521230422130),(113,4462667441652123926058495919726737),(114,279803768576604373966018437152),(121,10551947481160811274251),(123,557139516162480238034152538257),(124,127008157278374),(136,5111721883151140974732571075592214),(138,264946674421302480245042307089),(140,458093129016449870434077507610),(141,571983612962746249051568865306),(142,1008911880117485601),(147,450590),(157,1008911879848984609),(158,121510666289334),(172,16912449651),(175,7600923335263932358715),(176,8855365002463449587776),(177,127558852403335),(178,86745039536134485736423450),(180,138553901629564),(183,16173719607),(185,15100985468),(187,102816082419832),(189,264946977058585738679398121486),(190,8892371096552592654450),(195,1017937225072656498),(200,1013430325769355422),(203,18943669410329915171187442776304508942),(204,10588940040805330313248),(205,13020487814),(206,13020520582),(208,1859718),(209,36573953939340721308172335),(210,155186539809358292502740654338078587346978),(211,120408737988662),(212,14905419600110310195234),(218,1035930181158953075),(221,391223208147612954149433638942),(222,1058469619772547207),(224,10847144912192706764806),(225,15503868024),(226,8634004010904221769771),(229,15100739608),(236,9335110967619881549938),(237,842273747042017394),(241,102816619053134),(242,123707608785053),(243,16617317561419300461217300369379508230),(246,1008911880251703329),(247,128104850071694),(249,581901642010759177265772445831),(250,1080992015552995463),(251,711654512695975969),(252,1080990919330046118),(253,1135030266030391389),(256,264949393471234821048244518918),(257,309521583996838996413585424416),(262,10994736881380184383498),(268,128654538801323),(269,128655344107691),(270,7969407821041325654030),(272,282280554205729115229970063378),(273,1035928531555958927),(276,3166841946426044148029137236295895989476368410),(277,1425454),(278,29319845682389374684241934),(279,1414190210337841178),(280,127005874454574),(282,842273747243212914),(283,15705358442),(286,1135012671697158205),(290,34155069282443883503108113),(292,1059696320886729280101571313679),(293,11142342363015744405542),(297,873798944903520427),(298,15100510328),(299,833262149740863630),(306,8670987648569691291822),(318,986395533261389980),(320,1085494515534733454),(324,132501755363358),(328,1884353),(330,542281209981927381692559122446),(333,11289920813158069854226),(335,100617462112370),(336,129207717347462),(337,102816619585650),(338,450644330033311207345061486624),(339,100067639189619),(340,102266662445171),(343,86441553675610017862246425),(344,109412398870107956041179215),(346,309519165923789312967666040849),(347,114859759342597481028821024),(348,1040455772025577647),(349,63140865398124028221031242144504447048),(350,128150416794022560659816468),(351,115461137539186),(352,15771877406),(353,1053967119388041330),(356,8043618185727237677083),(362,1302583),(364,824246153520488512),(365,132503634182202),(366,23878683261842879380979743),(367,2292177233700854658721241505202207),(368,824256599686324359),(371,72544072550034735170371698),(378,1581171),(384,27506087995559712257204238),(385,1040451924406165709),(387,1135009922716582002),(395,6491118808599484406086204083363854),(396,116561924391106),(412,1032479775902164654429017956383),(414,68010194893609404044935313),(418,119310703411353),(419,869297544567668850),(420,16979525728),(423,14315123814493904920648),(424,87421510361223),(425,9335110950026084720754),(430,1040428282691068039),(433,127008761045127),(434,9298023808193931870364),(435,1013426478418354370),(436,127005875413167),(438,19647221536763092773609498),(442,112163474841735),(443,123709622419650),(445,106665245892742),(449,15503843343),(450,127008694198414),(451,1058472921126355058),(452,1139531115335729310),(453,1135009922716500082),(455,13960339651),(456,102816619380850),(458,307039356319764441765379637276),(459,8892389116448727384178),(460,7748141471047520698400),(461,16913031282),(463,8634058098081557733406),(464,927848186470514703),(465,63774194625391914270318606),(466,34155069282441135797829663),(467,105565331324985),(468,121510599205058),(470,18136064199188913963876374),(472,14295441522),(473,15772475506),(474,13892837511),(481,15052993577442018426905),(484,542281209391555010140188172302),(485,1139516269445447713),(486,61146921975065661993044060364001869858),(489,995415927595483293),(491,1008911879848075288),(492,34155991687204313848209440),(493,1400966),(495,72544146400066922349903987),(496,2312442312143882524328148853162002),(497,1080990918054567982),(501,1288114707726852110),(503,13892698247),(506,72544220187047067895062680),(507,1053962723153625202),(509,128657491869899),(511,72845455256526777952116878),(512,264946674421302480245042307086),(515,132505043869831),(516,1080990916175519858),(521,4594116865210905763658227894359473756846702624),(522,309512515282083774287235506190),(525,12322906976431257542726),(528,100615985537169),(529,9298167939323516395550),(530,8634112155027424346226),(537,1032495794575179479080858001434),(547,12885844032),(548,128657491878089),(549,777458686794466667999950790679),(553,72845344589573134576918664),(555,1085484072456175761),(559,72543814295617704243101838),(561,1522279351851835410),(563,14295916658),(564,8634067138824910782578),(565,14698569842),(567,127005874397230),(568,15503843470),(569,76471457997162163891142791),(572,15033966688),(573,12765583798204147130397),(576,124259109585010),(580,123159866613912),(582,96722588789153246367678496),(585,1012669107979486760398422941730),(588,124259512238194),(593,12322785372643577421855),(604,32342344752912628957028366),(608,15436824666),(610,37783211994024354503131168),(611,76473229100795712224378994),(612,1558361475654434842),(613,1053962721274683506),(614,11621714496409299034126),(615,120960977158258),(617,874015893279257257266722889745),(624,8892389116448727490754),(630,13892968583),(634,8670983143870552391874),(635,66196547657538609962229900),(639,8671010165468115255410),(643,1085484072456282306),(644,123707340349585),(645,12986944727088460570656),(646,43221496380180544797007894),(647,12987070831177367224352),(648,842273747646120104),(649,1040434330609311916),(658,1135039063264870534),(659,14698102898),(660,131953945624688),(661,98967590625448),(665,194621209362531),(666,129208120270962),(667,68613440138143526198296711),(669,15705333875),(670,279806791223248854758038175773),(674,1058469622188621938),(675,986399382491603098),(676,8892285520462017511618),(677,8670956116774760267930),(679,34155954793723862473629710),(680,1884294),(681,19647110820264355939172366),(682,927820696128839695),(684,8523382169133691535474),(688,19647073926784454924361742),(691,927820696128970767),(694,13282196222757367775272),(697,14508844018487257410519054),(699,128108541313192),(703,4868357728522676066388554661232682),(704,86747179358447586068660250),(706,15503794342),(707,8634116677870653325454),(708,123709622419576),(709,896306371543924372040243961903),(712,19647258394225192691089440),(713,927828394320977935),(716,8634008573885799587975),(717,279803768724178321057532600345),(718,277331515939561726010775109666),(719,37480722275694266527842348),(720,13429788193594314162220),(721,1085496715832770674),(723,8892389092256384262289),(724,1589889421086941198),(725,711652310518538270),(726,279798327561762288056119066655),(728,1860004240370647054),(730,106390084321065885076414496),(732,12987016787981637378080),(734,954876933476327559),(738,101167351988383),(741,1085494517682266247),(743,1491103),(744,2535585955985303143781221217329166),(745,127005875388462),(747,72844680538322124993282214),(749,124808731189362),(750,37783101309053012942479389),(751,134155586650226),(752,134154512908402),(754,1013393482733314071),(755,2398328957001978265617),(758,1040434330541809778),(759,1040445325121503367),(760,13724918087124272185396),(761,8671010159969080557682),(765,138554908508340),(772,1837534626316075062),(775,1135031362992357490),(779,1085466478256726191),(780,1020099166546597742856454406176),(787,1085496717980688557),(788,896319142465953906),(791,12282355879),(801,1053944579131490446),(802,1769933346462318598),(803,128658095661223),(804,1053969320290599027),(805,1823976541990764550),(806,1841990940500246534),(807,15089887040847405711394),(808,10551947470165694996494),(810,8855270421928506237040),(811,3547451),(812,19647258430245742634549270),(814,309512515282083774287235506198),(815,12483190842),(816,8296297847301297351307029624668192),(817,13490135175),(818,1058469621383405766),(819,3416349),(820,3514653),(821,240188176272882659873069162527),(822,18777536180887004683810397234389057567),(824,12322780866295170981919),(826,36269877760486248263516184),(827,3547423),(828,102816619602073),(829,14647165183078376472610),(831,3187043),(832,626465971271593633750669525106),(833,4169432591649756012561),(834,3186983),(836,747675611052908593),(837,3350823),(838,3186987),(839,123709756219506),(840,131956495843440),(841,792352958149339777467081490464),(843,3481903),(845,3547439),(846,6752323570481717518472),(848,129207784546347),(849,1824012830304206920),(850,3383611),(854,8265006121920630620221),(855,1085494518957351078),(859,1080987069696835665),(862,3547457),(865,3318105),(866,1837523629186318408),(869,12322933991431280402446),(870,19647258389713345988214801),(871,14942425704640249831496),(872,12282019904),(874,3481935),(877,354088633525081903613127950367),(878,14351814606019314769930),(880,16107225200),(884,3514715),(886,37783211944482009621430304),(891,1855536378965327904),(892,1097848),(894,864791194616930334),(895,3579064710499651502097),(896,15052993577442286829597),(897,1040455772629491847),(899,37783396411922745173442592),(900,2974017),(901,3416427),(902,1085463728604979335),(906,1085494518957334663),(907,16174219360),(909,8486344547653704007794),(910,1010265462141132823407404638240),(911,94905288935630121780789279),(913,1277980),(914,112736502093620529255030818),(915,15705358563),(917,15504007378),(920,15503868039),(923,3416445),(925,1080990919330029703),(926,443220316574990212290379595807),(928,3383659),(929,8855364976076176875535),(939,1581152),(944,15168348274),(945,37783396411922195417628704),(948,1135031365140103282),(949,102816619479154),(952,8855419053355559501905),(954,120411020378226),(962,1040433780785995891),(963,102816686727282),(971,123705729720462),(980,12550791327),(981,102266863665267),(984,18136064199188913963900942),(989,8486340044054076711027),(999,1135031363327901810),(1003,9298176929482153582706),(1007,911220587444230069240163860512),(1009,12214911030),(1011,12483346490),(1013,14698610802),(1018,14630830170),(1021,1053945129088696474),(1022,126458468417626),(1023,1035913680564756539),(1025,34156139261156903793066016),(1027,837753097937174585),(1028,8043708259925788049435),(1033,131957033476273),(1036,104576031409769848825667615),(1038,846779546565165170),(1039,842274297670320242),(1041,11806479192865420779552),(1044,9334980348379897929792),(1046,1058448728716075162),(1047,1139531116342124698),(1082,8670816494190054449266),(1086,4868332964279510029748641118535694),(1096,24181431311140196295327758),(1100,23879015370781403396653070),(1102,8265069173412978876431),(1103,9298140911124588765262),(1104,13024266107226715193376),(1116,8043428983966091583535),(1132,87421711687815),(1145,128107802738802),(1153,1032495794575179479632694444058),(1156,1135031363193684082),(1157,1884275),(1159,13825368142),(1163,12322934001327489499206),(1165,16108011632),(1167,1884342),(1170,119860660068467),(1171,15436333086),(1172,3383583),(1173,2629919),(1174,1135031363462160498),(1176,1035951069798907993),(1178,120960977551474),(1180,10551947470165694996502),(1181,842273747041992818),(1182,842273197286178931),(1183,15436873824),(1184,117269494144196338226946082),(1186,8855473062466563088465),(1188,16107069552),(1189,8855148803293056737310),(1190,1058472916629209118),(1191,86441775180659589822799886),(1193,3383599),(1196,13893165238),(1197,37781330205425513064038426),(1198,12282380345),(1199,126458870571104),(1201,131956899332303),(1203,842273745229897842),(1207,138553633423474),(1208,15503868111),(1209,1058448728514674830),(1210,120406120915058),(1212,1097782),(1213,104579868404599722252656671),(1215,11806425149669892284448),(1216,225322920576877649162462814222),(1218,34155733468823776722993184),(1220,15436611648),(1221,57128644878783260614418486),(1222,11142315338119512449038),(1224,1044962120431952007),(1225,13020586118),(1232,15503868087),(1238,138553901154425),(1239,10551974489564368805902),(1243,34154552733070276633559054),(1244,14508844000472858901004302),(1247,123707943944256),(1249,1139513522008596634),(1250,123705729695897),(1253,3514721),(1259,12215107614),(1264,3383643),(1265,981871590654828571),(1267,3416379),(1269,707150362641645626),(1272,127007553347786),(1273,123705662341150),(1278,13825917006),(1279,127005875388591),(1280,3481963),(1284,13020618886),(1287,195),(1292,12886392896),(1294,15033876576),(1298,19647258394225192422604814),(1300,3383631),(1302,3416411),(1304,8634058125577939419334),(1305,24181431293125797785845777),(1306,1085494517078286505),(1308,62871780463815627778539664),(1316,15503745190),(1317,19647110820264355939139598),(1318,34156139369260888915304480),(1319,1499270),(1322,8486340030308973068315),(1324,3481969),(1326,1135030266030686301),(1328,94905289007684416478355482),(1331,34156139382775536758947882),(1333,37783211921949166198521888),(1340,1134993975368638494),(1342,19647258394225192691040270),(1343,1080969473349263407),(1344,10551893420373096783894),(1345,837765196256469035),(1348,126458467917914),(1350,107215269077047),(1354,113810124955694),(1356,14020088508102268911676),(1357,4612122915974116999197),(1360,122105197422654854925770786),(1362,1058469622188712090),(1366,14094229639),(1368,8634116677870720508108),(1371,1720521),(1375,14094557319),(1376,12282282035),(1377,105565532823704),(1378,1040445326933483655),(1379,113812541137055),(1386,1058466322915647686),(1388,27808651491859996669722653),(1390,11806479192865420607517),(1393,37783396411922745173434400),(1394,37783396411922195417620512),(1395,32342381650910976496230442),(1396,29319698112917294823981070),(1400,12765709902292852490266),(1407,86441553765684210439553055),(1410,29319698112917294823981078),(1411,13577312604388730871887),(1412,1085494518957400233),(1413,12987052816778052313120),(1414,36574175444396339576037408),(1415,100616656593031),(1417,8855364983771751915550),(1418,102816485294234),(1419,129361814499863264477052954),(1420,10671570977),(1424,34156139369260889183813712),(1429,1720409),(1433,104576695564619044209549341),(1438,11142306355109513519118),(1440,111234162421339913628229664),(1443,1040455772629557383),(1444,94904624852840169098043423),(1447,1058466873409683661),(1448,1044962121035997319),(1458,1080990919330308294),(1459,869297544366366874),(1463,1085463728873414798),(1465,309514329630133965006056054801),(1466,34155069322960886986653713),(1467,138554908508349),(1470,15101214873),(1471,4612122915974116933661),(1477,106664440488106),(1478,87971601719431),(1481,111225787599529900205940815),(1483,34155991687204313848217632),(1484,15237573604870793191453),(1487,14094033031),(1488,29319845686869884500394006),(1500,932345739992227975),(1505,14496194631),(1508,12214255646),(1511,15436529779),(1513,127008761110663),(1515,15503917191),(1516,29319845736440270149992480),(1520,1085496717980852429),(1521,11806479192865622130720),(1522,11806479192865622065184),(1534,53199119357155448965939336),(1536,8486484144393913065499),(1540,14497210503),(1541,15503917263),(1542,113809185431598),(1546,59845407153655643204304928),(1549,932345188155777078),(1551,123616834470152191827386402),(1554,14496686215),(1558,139098825031710),(1561,19647258443765338347929626),(1562,19647221500734295821754394),(1565,126457931743375),(1566,126457931743366),(1568,127005942538415),(1569,106664373108870),(1571,11806208973588706598929),(1577,127008761307302),(1578,13893132430),(1584,1630414672719790122),(1590,12281339943),(1591,15436218384),(1592,13577312602188029493265),(1598,12987070831177165439005),(1602,7600923336362504347663),(1606,96218006151303),(1612,810742502202261534),(1614,100617260753031),(1623,8375664084311025746090),(1629,1008925627704213656),(1631,729171),(1634,15503646809),(1635,12322906976431257542670),(1638,96217939001479),(1641,109412078534791),(1644,91277847339953085911261201),(1649,12987016787981905813536),(1650,1053944579802652841),(1651,8892141388778314014750),(1656,131957033476264),(1657,131957033476281),(1658,13355929156955920621615),(1659,9298140884736309698590),(1661,129203220455454),(1663,132501755133982),(1664,70730536080009972552138919),(1667,8855364996965891448886),(1672,7600878300365559554063),(1677,18943669410329915909079727572120764447),(1678,15033327712),(1680,9298086833846011830353),(1684,309519165923789313519502458912),(1685,13356005721448725102634),(1692,98967590600824),(1693,95662813470735),(1695,13355924648408021327914),(1698,9664618512),(1700,124806650757288),(1708,127558852329607),(1710,101167351849095),(1713,1040432681274720431),(1716,11585361481450796834863),(1717,10604142622),(1720,1040418382992457758),(1730,8633913996085943459883),(1740,11806425149670160719904),(1741,1085496717511073962),(1760,1080990919330029743),(1762,1040445877024596103),(1765,13577312602188029632529),(1770,1008879988172398617),(1773,127558852329543),(1774,309517351501898090115840081937),(1775,96768164479022),(1778,932341341542989959),(1785,23878683284360327426474001),(1787,7600923328665922953231),(1789,9298140877039728304144),(1791,279803768724178326555694850080),(1793,309517351944682983435171766286),(1794,8043708243427744768027),(1797,12215091228),(1806,1053944579064004651),(1817,9298212975316300472413),(1825,1053944575439527979),(1827,14631223386),(1828,7600896314764337471503),(1830,8855491099955487432747),(1832,16912924796),(1837,12214992912),(1840,12483739706),(1843,9298212957725321977899),(1844,16107618416),(1845,126456052252696),(1849,981886981401468955),(1853,1134992876058189917),(1858,15704965226),(1860,15436726350),(1865,15503917176),(1866,1035943376842064055),(1868,15436562490),(1870,128658296979562),(1878,29319845682389375690997777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e07a83370235 0x92203dc003121d 0x8ac2e8850f1396 0x3d40078337093e) (w 0x236c433890d1816 0x1ec049c5fd088e 0x1ee04086390c66 0x2c141a280b90f1d)) (q (w 0x26e24f88db114a 0x1f2053c19b18a5 0x1c1a03ec38f089e 0x22b2058c8bd113e) (w 0xcdc45d80b10c72 0xc42a886f117a 0x13fc60540b38c66 0x31629a8be10736))) (q (q (w 0x1f9a066c5990fcd 0x143c16d40d5880e 0x3543a780590df6 0x302c24f80cd0456) (w 0x21a442787e510b6 0x1ec31980b3018a 0x16640d082b8819b 0x1541d1849c81ab)) (q (w 0xee44f8842907ce 0x141c233897081af 0x1ec05980db81ae 0xae403e40cd819a) (w 0x33403ec393071a 0x3982066c0b30262 0x334059807b01b6 0x22a454686da80f7)))) (q (q (q (w 0x21b44298c55106e 0x18cc05980cd00f6 0x2ce2fe88cc80f7 0x314066c3b901a9) (w 0x22e206ac8ab0166 0x1543fa8a7d080e 0x1d6206dc22b0852 0x10b4227852309a6)) (q (w 0x18e424f88bf01b6 0x23043f98c0b0772 0x8ac102822b10e2 0x2cc06288c701aa) (w 0x22ac31988cf066e 0x1ec43888570006 0xe005807b1c8e 0x104a03dc1cf0f55))) (q (q (w 0x1a5c2e0824d044a 0x10d4136866d14b2 0x252433989291016 0x8ac0338aff0bfa) (w 0x3474487854d00f6 0x3e0078158818b 0xc32f80c50165 0xf1c01540c58102)) (q (w 0xccc1988a591b96 0x28cc12286730aa6 0x1d9432882750872 0xae40580f50aaa) (w 0xcdc57f892b0919 0x18d4007890d0456 0x22f2007c5fd120a 0x3c48740d58c6a))))) (q (q (q (q (w 0x20406280030cbe 0xcdc31a88ce801f 0x3e00780b2818b 0x117c21f805515d1) (w 0x2ce24f88db0eca 0x167a06dc0730121 0x1c8428f83cd09ae 0x2ba4020843d0df6)) (q (w 0xcc424640dd84da 0x24a40ff86b301ba 0x15432889810aa6 0x36c115826d08e2) (w 0x14ec30e857b0166 0x258c07a8093093e 0x233446d8c0b0772 0x17f44a488ed1016))) (q (q (w 0x197c00780030a9a 0x1624332853a8127 0x17f460583b912c6 0x3c001809301b7) (w 0x302c1dc84f4801f 0x2c00780808127 0xb0c0d0400f888e 0x73c62089ff03f2)) (q (w 0xecc47e8d1b0456 0x22dc2a68e690c02 0xc48288c910c6 0xfa41cc40dd801e) (w 0x27fc43081f90bb6 0x8ac0e783b31882 0x219c42c8435161a 0x104c2e040df90aa)))) (q (q (q (w 0x25411540e9886a 0xfa468d8891012b 0x3be07a82d30a9a 0x23fa07dc0910455) (w 0x236c21a80ef0766 0xb0c4c940ef9176 0x31044ff81f90217 0x2c34089c22b039e)) (q (w 0x45e1d98a0f086a 0x45c46a8d1b0225 0xb4c2a68a0f0766 0x27fa089c0df01de) (w 0x42e6e085350216 0x135c3514117910a 0x185417e851f0352 0x2c344bf843b087a))) (q (q (w 0xccc19881170456 0x22bc35986f1091a 0x192c34f41178fde 0x2d240d180a30536) (w 0x244115826d00be 0x15400983b3116a 0x24a435286511272 0x44c3f788ad022e)) (q (w 0x17e16980df01de 0x106a06fc01f0df1 0x37c47f88191786 0x19cc24f8a2d0daa) (w 0x287449c8b050cde 0x16e206fce6101ea 0x1b54378841b078a 0x118c40c86e713c2)))))) (q (q (q (q (q (w 0x1b74326834f0dbe 0x19ac44884d700c2 0x2f405d88ff07d2 0x202c42580df0766) (w 0x27f450e843511da 0x1b12030ce6101ea 0x129430c86590926 0x24a426b84d90c2a)) (q (w 0x3d449c8ba1160a 0x16e458580a48177 0x24a451686f11032 0x1b5415e40a58cde) (w 0x27460f89170662 0x19436283ab0146 0x12a4252849b172e 0x127c308860d0c2a))) (q (q (w 0x136426b80bb0c02 0x1272032c4350cd6 0x1bc41d589e112f6 0x29403285b9130a) (w 0x21141f4866b09b2 0x20fc3f080bb0766 0x398421a80610c02 0x17e02f8a1d13fa)) (q (w 0x42a030c5351b81 0x1dc4586822b1112 0x17c46688bf1c8e 0x17e06e800f0006) (w 0x12b41bb80f700ed 0x25c0c5852f0966 0x2df4189406581c2 0x27fc0fc8ce50bb6)))) (q (q (q (w 0x1de0e78c4106d2 0x1d3c24e80650991 0x19c421684390756 0x10436c86eb083a) (w 0x1dc1158e4904da 0x1f94430801707d2 0x374098885310b6 0x3c02f83870006)) (q (w 0xe1c001807680cb 0x399a04bc00f00be 0x19c5f289810c6a 0x1acc04b822b04da) (w 0x17c1c380dd1252 0x194204bc065001e 0x19404b8aff012a 0x25619b80d480cb))) (q (q (w 0x81404bc0770455 0x123435986a5063a 0x215440488b5012a 0x374001813100ca) (w 0x196007805f070e 0x29f203bc38700ed 0x9b40338205018a 0x215c46380770456)) (q (w 0xc06e80651156 0x196007805f070e 0x1de425816502e5 0x12cc0c783b10679) (w 0xac03b82af0f1e 0x3d44fe88a51096 0x18d42ee884c8057 0xac30080070f32))))) (q (q (q (q (w 0x27f409e8e6107d2 0xe1c0328e851c8e 0x3c2a680dd00be 0x65c02a80208057) (w 0x14d447e80cd0456 0x218c60583b916ca 0x1f9a010c2d30a9a 0x10fc214874f00da)) (q (w 0x3341158b0d085a 0x302c1dc8b650a6a 0x258a02fc86710b2 0xac00780030a6a) (w 0x9b4037897e80cb 0xcc4066822b1c3a 0x1a5c359848d0666 0xb4c2a686731252))) (q (q (w 0x253a037c80b11da 0x17c46d806f0706 0xc007802b0042 0x1542c3406f80ca) (w 0x10b458688d5032e 0xee406680d70456 0x8402f806500de 0xb4c00780030a9a)) (q (w 0x65c11540218056 0x23f41c280cd00aa 0xe1c169854d10c6 0x26dc0df82e680bf) (w 0x12cc02a822b100e 0xe1c6058385019a 0x1be19b825480cb 0xc7402a80911c39)))) (q (q (q (w 0x1acc49486a50ca2 0x24607a806f091a 0x72c13682ff0aa5 0x33425980550456) (w 0x3d40488c0b070a 0x841c3805f00ca 0x86015800f0006 0x10a43ac806d0fe9)) (q (w 0x8ac586842d087e 0x27c43888c6080bf 0x12b402a83670082 0x81402f88bf070a) (w 0x231c066822b04da 0xee45b285310a6a 0x215c46688c91816 0x843f988c11112))) (q (q (w 0x86015800f0006 0x2ba2020c0730b0d 0x180402a874d087e 0x256473480b308be) (w 0x212a02fca1d093e 0x10b42228b0d0136 0x17c020822b01ae 0x302c4ac8e69143a)) (q (w 0x5ca02fce4701ea 0x12cc02a83a7082a 0x2d9429a805f070a 0x391c73089591816) (w 0x84015800f0006 0xae1d988788043 0x153416982311a36 0x21bc50c884f10e2))))))) (q (q (q (q (q (q (w 0x65a02fc021001e 0x258c29a88790706 0x3c11882d30a9a 0xc010884f10e2) (w 0x2c0108a1900be 0x46c366822a8007 0x1bfa007c0e7066a 0x2f5c0f9849f01c2)) (q (w 0x236c00787b30df2 0x243c6a288a510ce 0xbaa007c0030bfa 0x243417681fd0e7a) (w 0x73c3198c4104b2 0x139c2904021850a 0xf0c38e405f885e 0x17c17b864f00cb))) (q (q (w 0xffc27b845680e7 0x34e4024c1830092 0x1e3c33a80630556 0x24345f1808300e6) (w 0xc5c319826704c6 0x24a434b86b30de2 0x202c47682d30ce6 0x246070822b114a)) (q (w 0xbdc0e08aa11449 0x79c38e409585f6 0x2f8c35d89cb00be 0x19143258687012a) (w 0x25619b80b7016a 0x3642a383f10689 0x1a7418280ad006e 0x60c04180491a72)))) (q (q (q (w 0x243404a878f00c6 0x7cc04881390c66 0x39c07880ed0f66 0xb4c2a6813101c2) (w 0x229440588ed121e 0xde2fe80210456 0xa5c024c0730ce9 0x2f8c18d826704c6)) (q (w 0x18cc486833717ca 0x24a44f386b30de2 0xb4c01b81370cde 0x8ac40588ed121e) (w 0x8ac03385fd0042 0x243c43388db0042 0x20400780030bfa 0x8638c80e8801f))) (q (q (w 0x8aa01bc1f30df1 0x4dc033807b80f6 0x84494803701c2 0x153419983350f66) (w 0x241440581310712 0xe54073822e8107 0xf3c23a84030b3e 0x272c2e08ce30b72)) (q (w 0x1ae435d86a514b2 0x20c24688030d66 0x23b430e857b097a 0x1ea041c905086a) (w 0x17f4482808304da 0x20432f800f0006 0x3c31f4083921e 0x3704115400f8106))))) (q (q (q (q (w 0x3e0078d1c8107 0x1160e0804504a1 0xc319839b072d 0xe242634091801e) (w 0x18fc00185350262 0x82007c091001e 0x30ca010c6b30086 0x1f4270404381c2)) (q (w 0x1f600780030262 0x152c02a842d0111 0x11c44f8849f096a 0xfcc1fa8c0b0772) (w 0x3c00188db0113 0x1f604085fd00fa 0x33c132870307b5 0x3c1f9807d0a6a))) (q (q (w 0x3e1d984470006 0x1f61f885891d25 0x8ac35980670b61 0x38419b811b091a) (w 0x21431a84d1121a 0x1f431c89051d26 0x3c0c888bb10ce 0x2042fe81310006)) (q (w 0x3c0c880930766 0xecc22381310006 0x2f4c37c400f8016 0x3c03ec53b0bfa) (w 0x2c1a049c0810123 0x1c7204ac53f0a82 0x17c58586c50942 0x2765a380a68137)))) (q (q (q (w 0x1d942aa84370791 0x11ac0e140a59176 0x25c2056c0930006 0x13ac38340bb88d6) (w 0x18cc3cd8869047a 0xfda05ec859015a 0x12f4235873113d6 0x3c0018093017a)) (q (w 0x8ac0e78642817b 0x11ac1e480551c92 0x218c21a88550262 0x3c42a8859017a) (w 0x24d205ec0030126 0x24a41f386f100d2 0x8ac03381371132 0x2f4319823d0236))) (q (q (w 0xeac29380e11656 0x24c001846b093a 0xff42d08cf480d3 0xd143898c7d0a66) (w 0x19ec50089cb0cfe 0x1aac13189410efa 0xbf417f82f90d52 0x8141b6831d1866)) (q (w 0x1e8c0af811b0456 0x1a445787ef116a 0x1fac2938b2b01c2 0x3c2a6813104fa) (w 0x11ac2db80bd015a 0x1da2034c0930006 0xf4a062c4690342 0xe6c067c0c5156e)))))) (q (q (q (q (q (w 0x35623587310c66 0x24c001800f00d2 0x22742668a6080d3 0x1e9c073811b0456) (w 0x237406783370262 0x1a446a888d0c66 0xc007846b0e62 0x1caa034c0bd0126)) (q (w 0x68424c40bd88d6 0x11ac3988993019f 0xc098838901af 0x1a603480930c7e) (w 0x1a206cc0e10a4d 0x18040d340698016 0x2b4049800301bb 0xe241cd406980d2))) (q (q (w 0x24c05d8068815b 0x1ec43ce40698006 0x24c31980d5047a 0x21e442782050006) (w 0x8c40988c85001e 0x58401440d580d2 0x21cc001809301aa 0x8c40988c8510de)) (q (w 0x24c05d800b00d2 0xa60348a190006 0x19c136806f14f9 0x24146e0822b1c3a) (w 0x17f448788670c72 0x18d401440698a76 0x3c034802880df 0x2142ac4069888e)))) (q (q (q (w 0x314042c4ef09e2 0x356056846b0e62 0x1a4014800f00de 0x352007c1310006) (w 0x2c00740698c6a 0x3c04880ba801f 0x1a3c2f2400f8006 0x133c0708077026a)) (q (w 0x398406e81a7010a 0x24c056800f0052 0x3c50c81310006 0x137456c40038016) (w 0xa61f78550801f 0x8aa01fc03f00da 0xc485406f836a 0x2160018e9880ef))) (q (q (w 0x214048c0f50981 0x13f426740938006 0x39c070890d0f66 0x23ec4178a5481ab) (w 0x35407085ff08d6 0xc0988093010a 0x127c574409380ee 0xc206ac055184a)) (q (w 0x73464e82e9053e 0x9b4033854e8063 0x8aa06fc8bb120a 0x35406f80e78062) (w 0x241447c8551086a 0x3a61a480df9176 0x241445285bd0165 0x2afc60484670776))))) (q (q (q (q (w 0x3a41a485170aa2 0xc486891f0c66 0x234a074c09300ee 0x35401840ed8c6a) (w 0x18d44698551086a 0x1f7c21a80ec81ab 0x3be48d85ff04da 0x3bc06ac0d50455)) (q (w 0x1acc2ff891b1d12 0x3be339892914b2 0x246c744806701a9 0xc07781370bfe) (w 0x1dc04980e90c66 0x2512049c003123e 0x13b41158b0d007e 0x3b42ff891b0aa2))) (q (q (w 0x3a431980030bfe 0xc07489ad0126 0x24e06f88da807f 0xeac49a83e71131) (w 0x41455b849d07a6 0x35623581310a4e 0x37e482829511b5 0x8ac01883db16dd)) (q (w 0x2bc02a80670aaa 0x233430e863911b6 0x9cc00240af8832 0x2f946cc82ad04e2) (w 0x24a44f386b30e3e 0x197449c83ad0cde 0xe82002c0f5066e 0x4dc57f822b037a)))) (q (q (q (w 0x4c405780930b02 0xfc19b88a50006 0x106443388cd01ea 0xce438b409380ee) (w 0x2be19b89390cde 0x2f8c5f280a30441 0x279c359871f063a 0x3d419b866f1252)) (q (w 0x1541f786f881d3 0x2bc076c0e9026e 0x219c46680f511da 0x3b400240af85a6) (w 0x24c45d80af120a 0xb4c47680770af6 0x219c46680f5123e 0x2a22049c003007e))) (q (q (w 0x257a057ce9901ea 0x2a24076c3370ec6 0x4da077ce990c72 0x3c6033891b0332) (w 0x6f430e839b0541 0x3bc078822b0c7e 0x2bc30e8e99066e 0xc03b803f0126)) (q (w 0x1541f7852481e3 0x237c00280e9026e 0x15ec48d85ff1d12 0x2a24169861d0736) (w 0x2bc0788e9901de 0x1dc049803f0006 0x8aa002c003123e 0x101c37c40939772)))))))) (q (q (q (q (q (q (q (w 0x1d9448d8aff1176 0xeb4366826d01d2 0x1094541822b12b6 0xcdc16988ed119a) (w 0x25ec3b440af846e 0x187458b87610dd2 0x3a62ff88c5066e 0x8ac60685991885)) (q (w 0x80c13a826d0eba 0x3a2431c891b0b2e 0x225446280ed01d2 0x1c9c11b80af0bfe) (w 0xc0428091066e 0x1603b8005007e 0x1401fc003123d 0x150c2a08620800b))) (q (q (w 0x1403b80d8810b 0x3540188d3a8123 0x15444ba8abf1d12 0x2442358131015a) (w 0xfc00280770006 0x130c65f850e800b 0x19bc4948a2d0de2 0x1e4014403189b6)) (q (w 0x144c440298aa2 0x3562001c00b0006 0x18dc0fd400583a6 0xfe23c84351742) (w 0x71c10d82330191 0x8ac141825d04b6 0x1d9402a8067030a 0x14f45ba88911c16)))) (q (q (q (w 0x2e447f878f07d2 0x39cc21a803f0766 0x39847238e69114a 0x11e402d860113fa) (w 0xfe31e81310076 0x1de26d86371ca1 0x20f4088863b1a0d 0x1e609886370076)) (q (w 0x7f432680a3063d 0x195c378825b0136 0x278402a80130506 0x5ec079874d0dd6) (w 0x136c018805115e2 0xfa41158637109a 0x212c1d988451a36 0x18f441e854d00f2))) (q (q (w 0x20fc16488391076 0xec01f87e11062 0xd7437c401385ea 0x37423580a50506) (w 0x18f400984790076 0x5bc23580de807f 0x8ac03380dd1cc2 0x181431e803b007e)) (q (w 0xfe01d89fd0026 0x4c01f82f5034d 0x68405340138076 0xf9c1158ac5007f) (w 0x1542308301032e 0x11c44b8883b108a 0x4c2a681a70766 0xec418883705ea))))) (q (q (q (q (w 0xec03b851e80f3 0x4a03bcc0b093e 0x24e2048c2f50176 0x19dc32b822b0896) (w 0x1dc05986fb0082 0x391c1dc8c0b0a2e 0x14d47428601120a 0x39cc3ab803b12c6)) (q (w 0x24403c860100b6 0xec730801305ea 0x10629d89628027 0x1b2c0df85631bb5) (w 0x4a02dc24f18e2 0x4e01d891f0016 0x24d203bcd9b0195 0x1e618183ed081a))) (q (q (w 0xad2048c013024d 0x2445e4409b84de 0x2cf2009c0130076 0x246341826f00ba) (w 0x28e24f8c0b1261 0x8aa052c2150455 0x74411540a7839a 0x2be4c8822a815b)) (q (w 0x8aa03ac0750455 0x91c10c40b384b2 0x32e12f822a8193 0x28e206ac1cf0455) (w 0x28d411540d9848e 0x3a629b822a81bf 0x1eea076cc430455 0x2b1c11540ef848e)))) (q (q (q (w 0x3ce646822a81e3 0x8aa07acb8b0455 0x95c11540f792e6 0x42e64e822a820b) (w 0x8aa088c1ef0455 0x32bc11541139a02 0x46e6f2822a822f 0x8aa08fc2470e35)) (q (w 0x91c3fd40a98152 0x48e1b1822a8243 0x88a092c1630455 0x20b41154129848e) (w 0x4be2f7822a8257 0x8aa099cd630455 0x14c11541358bae 0x4e630b822a80a7))) (q (q (w 0x8aa09ec2530455 0x333411541478e2a 0x52e123857e8293 0x8aa0a7c1770455) (w 0x1ea411541518c5e 0x5562e5822a82a7 0x8aa0abc2470be5 0x1c3411541598502)) (q (w 0x336066822a82b7 0x8aa014c0290455 0xec063406180c2 0x4944098dde82bb) (w 0x745eb80ad00ea 0x4c0018a7882c3 0x596009800282c7 0x59e0098003024d)))))) (q (q (q (q (q (w 0x46a0b5c26f19b1 0x24e0538093027a 0xb02053c167018d 0x20208dc0130006) (w 0xa408d8a9501f6 0x253209ec0290082 0x1ef2030c061018e 0xa409e8061019a)) (q (w 0x1860b380130006 0x18454a80fb014e 0x5945e440618052 0xc493413d82ce) (w 0x2a5407d416d8026 0x4c00187bc81f7 0x24c2d1416f82ce 0x1384030409381e2))) (q (q (w 0x4f401480d51492 0x29ac31c842281e3 0x3c423787db066e 0xc11887bf02c6) (w 0xa403086330026 0xa409e80fb027a 0x4f401480d50c92 0x334049894c81e3)) (q (w 0xa407880130006 0xa6005813d00c2 0xd44030c8d90211 0x33600989888127) (w 0x3c61da816712f1 0x371401f40fb82da 0x1f14586842d1296 0x364173413d8faa)))) (q (q (q (w 0xe141bb80710882 0xee4605813d0f96 0x1ef43e287d90bfa 0x1f6c67b8ae280e3) (w 0x1f642fe80bb0c66 0x3ec3df87c100e2 0x59c01480130006 0x3ec014807119fe)) (q (w 0x4c00187c102ce 0x147a014c0f10016 0x5943e040718576 0x10d40dd40d98026) (w 0x3c63e387d50f96 0x293207dc46b0529 0x20c037401b8036 0x6ec0b7811b0a76))) (q (q (w 0x1f1c3ea87cb086a 0xa400980d90006 0x127c5eb801c80df 0x1f7a06cc9270f8a) (w 0x15435e8a590d12 0x16e443e86fb0dea 0x20c05e839f01b2 0x249c0a880130f82)) (q (w 0x1f543e584350fb2 0x46c037816f0f8e 0x1f02037c1650052 0x4c037816501e2) (w 0x59c063806f8052 0x2f43c286f8817b 0x215206cc5fd1216 0x30ca078c029038a))))) (q (q (q (q (w 0x215470280f102be 0x41208dc0290026 0x41656183130436 0x293c03ac07501cd) (w 0x2f603780d9017a 0x127c17680e51d11 0x39e23587eb1d2a 0x1542b380610285)) (q (w 0x10d458688f90a9e 0x33413680e71d12 0x1bc06c891f0aa2 0x2682030c029017a) (w 0x22c43880cd88d6 0x1a6c0b5875105b2 0x21e466285b90df6 0x213c43788330766))) (q (q (w 0x39e01481670026 0x59c09ecd070549 0x10c29341638052 0x1adc210811b02be) (w 0x215445d80f1161a 0xecc13680290026 0x1bc05e80e702c6 0xf62021c06101b2)) (q (w 0x54125803503be 0x390c010868b12a6 0x2c34433880b0c12 0x9b41d98043086a) (w 0x364037816701ce 0x56030854d017a 0xb6453f8df70801 0xa4437884f0116)))) (q (q (q (w 0x860b380131066 0x211c06c80750dc1 0xd60378167002a 0x1002021c0151235) (w 0x108435b8a7f0e86 0x39341f4800f0f5e 0x3341d988c911fa 0x4c43d8167108e)) (q (w 0x10c01488b710c6 0xd4037801501b2 0x30d200ac93f001f 0x52c21087a7017e) (w 0x3341d988d5040a 0x162a01ac8d704da 0x10e1368be50e12 0x6fc3528d6905c5))) (q (q (w 0x6942c886b305da 0x186102826d1b32 0x21cc00a80350179 0x364007883d10b2) (w 0xa40b3801300de 0x151415f8104801f 0x283c5be8e951876 0x59c00981a708d6)) (q (w 0x56485800f0052 0x282201ac0a702d9 0x522037c17501e6 0x1bc5078a090212) (w 0x5b40078035141e 0x2e345044015802a 0x1c9c0c3406f82fe 0x11ac3f58545095a))))))) (q (q (q (q (q (q (w 0x93435082368117 0x30944a98377131a 0x176c1b98a090d66 0x1540948c3b05da) (w 0x3c0ba87970b8a 0xd44858e990052 0x5448d826d02da 0x1d9205ec0131312)) (q (w 0x2892048c5ff0122 0x300402e831b18da 0x254c35280910eba 0x2f43ff8d990d66) (w 0x3a64045826d0a12 0x242c74489891236 0x54014800f0026 0x56507803502da))) (q (q (w 0x1b6420e40358766 0x1d3c21c805d010e 0x22e136802910aa 0x1ef42fe8cfb012d) (w 0xc00781670fb2 0x52048c0150026 0x27ca048c09102c2 0x1a46b887c90086)) (q (w 0x1f043e385fd19f6 0xa43ec87d50f7e 0x4c0018015001e 0x3ac61940438122) (w 0xecc19a883b1b0a 0x2041368799034e 0x4c4198831000e 0x8443c406982ce)))) (q (q (q (w 0x10e40668871070e 0x21bc223806f0ea2 0x10c03480290026 0x8600780150122) (w 0x1bc6a2856700b5 0x1ae44a98a2914b2 0x1a44868be50d66 0x219c014890f04da)) (q (w 0x22a02dc6350bfa 0xe1c43083e90a12 0xa442a80cd10ae 0x16c01a406f80d2) (w 0x5404880430042 0x14240344035801e 0x3c00a80910086 0x6fc560831a8117))) (q (q (w 0x1743598a250d4a 0x231c19a8c4701d6 0x164204bc7ad0ebe 0x81413680610326) (w 0x1e9421c811480c3 0x25c03083350e8a 0x18613681670236 0x33cc17585db0ab9)) (q (w 0x309401280230e62 0x5d43cb8a4f0b8a 0x153400780cd00c2 0x1bc01a808b002a) (w 0x3c034802100b6 0x860218091002a 0x393453e83370d21 0x14241c38a7f0e86))))) (q (q (q (q (w 0x21ec4318949019a 0x2440218021108e 0x3c01481670026 0x3e0058a0f002a) (w 0x2ff200ac15102b5 0x339c170800901de 0xb434e82a9001e 0x154400a81670f7a)) (q (w 0xc00781670f7a 0xec422b40158026 0x941ba4021801e 0x540108099006b) (w 0xb434e8ce708a6 0xc3de800f0aa2 0x3a00ac1670026 0xc6b540218c66))) (q (q (w 0x11ac06240438026 0xcdc38384d50846 0x1f043df87d90fb6 0xa400980030f96) (w 0x10c4a6805b8c66 0x4c00180150c72 0xd45fe4043801e 0x1a746738c9908a6)) (q (w 0x540318043005a 0xc0b387bd001e 0x18e400740158026 0xd619b8288805b) (w 0x10e2fe8cfb00b5 0xc00786390fb2 0x3e4035405b8026 0x2f5c39881d30912)))) (q (q (q (w 0x540b6863900b6 0xc0b387bd001e 0x10c00740158026 0xc00a818b0fb2) (w 0x161465d40438026 0x10c0e98bd70e62 0x540c1818b02da 0x4c00181670f7a)) (q (w 0x264c1618122802b 0x1ef42e9807b129a 0x5b4009800302ce 0x81401a8df28087) (w 0x1f6400785fd1ae2 0xa43e3816d0f7e 0x543a387c10086 0x278a00ac0130006))) (q (q (w 0x1c0201ac0e10a4e 0x185417c851f0c9e 0x272c3598b0b06de 0x1aac352826304ce) (w 0x1f2c01a831d1866 0x17f46b882050c72 0x1f343db87d9001e 0x1e4c19a80290f8e)) (q (w 0x4c00187bf0f82 0x2c00a804302da 0x5602f80648007 0xc05387851411) (w 0x8146f940359216 0xf5c5c68dd48087 0xa02dc1450276 0xd42934061814e)))))) (q (q (q (q (q (w 0x462032c00301fe 0x3a5461e8aad01c2 0x3a643ff846b0a4e 0xa400980651312) (w 0x2822032c061006a 0x2822034c0030126 0x1ae001803500ea 0x17fc47d8ae51189)) (q (w 0x24345b988cc80df 0x3a24010806f0eca 0x3a6400989890052 0xc032806b0022) (w 0x27c1f0400380c2 0x11ec28585210a1e 0x19a437489cb021e 0x1ecc46680c1162e))) (q (q (w 0x297403788ed121a 0x24fc00187ff0042 0x19474489891d32 0x18401a80290026) (w 0x452001c00f0c72 0xd4066401184d6 0x182010c0610006 0xfa4015406580d6)) (q (w 0x1d446fb84db045a 0x21bc43988711102 0xd431980290026 0x84034800f0006) (w 0x2c2009c06500c2 0x215445d88bd066e 0x136c756402b8052 0x2184434874f07d2)))) (q (q (q (w 0x3484008406b90ae 0x4646789010ece 0x10e71980431bf5 0x1c1c4668b730ec9) (w 0x1ac00883370086 0x2352008c0290056 0x22b446e875b1bba 0x4c1d9801110b2)) (q (w 0x18cc014806900ca 0x1840078003006a 0x283c005802d0042 0xa007c3150007) (w 0x53402940118a52 0xa009c00303ee 0x84c0014021869a 0xae05280028053))) (q (q (w 0xa016c1010005 0xc9400140358206 0x14e07e80028087 0xa030c3270005) (w 0xca400140658656 0x1ae196800280d3 0xa007c00f0419 0xf4001406f8546)) (q (w 0x1d61908002807b 0xa03dc3230005 0x1e1c001408b8ed6 0x24e07480028123) (w 0xa04bc98b0005 0x1f5c001409981ee 0x2962888002813f 0xa053c81d0005))))) (q (q (q (q (w 0x144c00140b1903e 0x2fe43a8002817b 0xa060c1170005 0x47c00140c58b4e) (w 0x3664968002819b 0xa073c3070005 0xdec00140e98bda 0x2ae055800281d7)) (q (w 0xa054c0a90005 0x24ec00140ef8242 0x3ce095800281e3 0xa07bcb670005) (w 0x4d400140f983c6 0x3fe1c8800281fb 0xa080c93d0005 0x19e400141038c4e))) (q (q (w 0x4264b38002820b 0xa087c6290005 0xd1c0014115846a 0x46658a8002822f) (w 0xa08dc14f0005 0x54c001411f86a6 0x48e0f280028243 0xa094c1db0005)) (q (w 0xe2c001412b88e6 0xe4e18002826b 0x4a09dc46b12dd 0x2544574013821a) (w 0x1bc0858550812b 0x177a085c91f1216 0x2ccc41c410d96ee 0x1c4228799109a)))) (q (q (q (w 0x43403041459076 0xf8c0ce40618902 0x25c694410d8216 0x39a47288e4713fa) (w 0x377c08d860101ba 0x11e401781130026 0x18f41bc860f0e46 0x3cc31b811701ee)) (q (w 0x2b9a009c069065e 0x27f41fb8e4709ba 0x11842988a1d1d0a 0x18ac39185e10bbe) (w 0x1a4079863f0006 0xf408680810026 0x202c392400383fa 0x180417784df0be2))) (q (q (w 0x5140428a990c42 0x1ba439a836f06e2 0x1c4438787410d7a 0x165c72383e90b06) (w 0x394474289fd07ee 0xc31a8a191cd2 0x1a419780f313ae 0xf408680810026)) (q (w 0xe035800b03fa 0x42c04084091325 0x5540ce40038006 0x216001810b0027) (w 0x25e0ac802501bd 0x204015808507ed 0x13c20b831881bf 0x56c2b785c30b8e))))))))) (q (q (q (q (q (q (q (q (w 0x119c0ce80ad024a 0x42c01082cf0bc2 0x25c0ce4021807a 0x42c00b80210a56) (w 0x204034803d0006 0x21406f802b07f6 0x264c04b80a88043 0x204010810b00ea)) (q (w 0x2b44c940218006 0x46403581390166 0xe08580030042 0x4e08580130219) (w 0x25d4092811119e1 0x204085819d0fd6 0x15434485c08043 0xfa43a088910e32))) (q (q (w 0x27f472384351a7e 0x275c50c8a1d1d0a 0x11c09285310ac6 0x384008819d015a) (w 0x4c015800303fa 0x20408586350c6e 0x15404940138042 0x299c33b8261026e)) (q (w 0x3a1469585970e22 0x14c42b189d71ca2 0xac0fe8047024a 0xc0708011033a) (w 0x4e00980810216 0x25d409285c90125 0x204009819d028e 0xc409b40218216)))) (q (q (q (w 0x275c7288e47143a 0x4942e4809300aa 0x1ec07080eb028e 0x4c31986390006) (w 0x1bda001c0210216 0x2c001401389b6 0x8600e810a8007 0x2ba018c07f01d9)) (q (w 0x11e06580250b92 0x157a027c00301e9 0x3d4065802503ea 0x42c0018021015a) (w 0x18cc097800c8043 0xc040810b0042 0x13c0198030804b 0x3d2012c0250042))) (q (q (w 0x9408580ad008e 0x46a001c0030042 0x20c29d80990bfa 0x86085800301aa) (w 0x22a012c0d50115 0x42c00180d50042 0x2c2405282ea8043 0x354015803d0a76)) (q (w 0xae08580030042 0xe409980c10d5d 0x35401580b301fa 0x9408580030042) (w 0xe090810b0006 0x16d2010c20104a1 0xf7c00240258b52 0x20450481d317ae))))) (q (q (q (q (w 0x1cc33040059216 0xae00a826304ce 0x942018c6b30de2 0x1a2c05a81c1040e) (w 0x7040104033816e 0x8613389410d0a 0x1af401082f71045 0x99c01980150df6)) (q (w 0x4dc54080a1016e 0x254c03380311252 0x1a1402240158062 0x99c55089410c96) (w 0x19d456e4021811a 0x31473d87b3056e 0x1e3c03181051a72 0x9ac13380311a8a))) (q (q (w 0xec22382d304c6 0x17f448688ed1016 0x1acc33787370c66 0x77402440339252) (w 0xdc412782b30682 0x1acc378803306e6 0xb4c33989290d2e 0x23b4405803b088e)) (q (w 0xce31985fd121a 0x400c800f04a1 0x2844a080210d1a 0xdc0fd400184c6) (w 0x40a007c8db1cf6 0x126c05e82e90aae 0x1bb4535849f05da 0x12aa00cc5eb067e)))) (q (q (q (w 0x1674218861f0bd2 0xc402f85210a3e 0x1a644a987371396 0x2a8400086c30d2a) (w 0x147a000c26304ce 0x404386fb198a 0x4dc070800f0032 0xb4c2bd80331502)) (q (w 0xc033854d0b6e 0x23b4405803b088e 0x18cc2fe890d11b6 0x6040800500fa) (w 0x874514849f0025 0x3e03383e90ce2 0x243c00286390001 0x1be2000cd6b1216))) (q (q (w 0x36c46d8089124a 0x402080010bfa 0x171c56a40059216 0xfc1de8b51124a) (w 0x4c29d809c8027 0x242c00080050102 0x1b401340019ad6 0x60058000800b)) (q (w 0x1f8a009c3bf0099 0x6601a80130c0a 0x40415381b70191 0x2824040402181de) (w 0xd4009890a804f 0xce04080139412 0x242a01bccd30099 0x34424483190b0a)))))) (q (q (q (q (q (w 0x8c5cf8c2508ca 0x50c09f8a091aba 0x9a01cc0810002 0xe60008039006e) (w 0xe201ec0c900c9 0x665e780010032 0x6400080130071 0x2a941bb849a8027)) (q (w 0x8400cccd3006e 0x9c00980010006 0x4c00c80268043 0xd9401e40198002) (w 0xba417586351586 0x640a180230246 0x400180270042 0x4c00089c50026))) (q (q (w 0x6431e80128033 0x247a000c0010066 0x42009c0010766 0x1cec00e40198c66) (w 0x8600086330a6a 0x8e3e585ab01c9 0x154c0fe80e101e1 0x3e401180670b5a)) (q (w 0x9e001826d0002 0x401382ed0121 0x40f689890022 0x4dc07080fe804f) (w 0x3e400180670002 0x18d401340338002 0x9e00986330042 0x213201bc0010765)))) (q (q (q (w 0x20fc41e87730056 0x39ac46f80308057 0xac303816900ae 0x1a5c35986f1011a) (w 0x292c54086731252 0x2b743cc402b80ce 0x1aca01cc84d000e 0x36201ec7991732)) (q (w 0x2624020c0010a6a 0x242022c0270026 0x6fc04540478002 0xcbc05381fd04a2) (w 0x1acc02382ed06de 0xcc33989290d2e 0xc00080f900ce 0x13602089268093))) (q (q (w 0x4c0f680450092 0x25fc0084049804e 0x24a4359804705da 0x13400080030066) (w 0x12431c8027008a 0x21c2013c00b0026 0x331c1d5849f0eea 0x400184a30a46)) (q (w 0xe9409e8a1c808b 0x27f400080110006 0x12650c81ed0c66 0x202c0188929135d) (w 0x180416e88ed0f1e 0x2284287403180ce 0x212c00a883b0952 0x1f8441f8773034e))))) (q (q (q (q (w 0x28747428e510062 0x15340018001074e 0x28640f6802713fa 0x2e401540158092) (w 0x11845ec402b85e2 0xeac24f8c148063 0x136c1f4800f043a 0x39ac01581a70ffa)) (q (w 0x19c74e816900ae 0x12406180010006 0x5450c81ed004e 0x18e4008400f93ae) (w 0xae31a800e802b 0x400183a50029 0x20ec7018798802b 0x2134024c1a7000e))) (q (q (w 0xc0338015108a 0xac50c89fd0002 0x275c005800f004e 0x25740118c2c801f) (w 0x19c4148044802b 0x1b5400080f90006 0xcc49486f10ce6 0x9c011c87310f2)) (q (w 0x2c2015c1ed001e 0x25fc12782ed037e 0x116000800304da 0x11400cc0010031) (w 0x24a434b86b30056 0xc01980670ce6 0x7b4000800f01f2 0x1bc00a80028057)))) (q (q (q (w 0x7b4000800f01f2 0x39a00ac02b0f82 0x11a015c00101d2 0x9c01587270f9e) (w 0x3c000801500de 0xae00080ce802b 0x160c29881fd00c1 0x26fc1f485970562)) (q (w 0x2624074802b10e2 0x1bc43c8635026a 0x1c2c00a800101f2 0x3c00580330cde) (w 0x112015c7c1004e 0x19cc49486970d66 0x3e4001803300ce 0x3a405540458002))) (q (q (w 0x80c493804d865e 0x18d409a85970fb2 0xac13680450fa6 0xc00586390022) (w 0x54013800f0002 0x401a80fe801f 0x41d98988802b 0x191c34087ce804f)) (q (w 0x1b4404582e50392 0x450c802700de 0xae01a8526804f 0x3c06382d5001d) (w 0x4015800e806b 0x254c0fe824a8057 0x6fc0e486b30256 0x44527808b12fe))))))) (q (q (q (q (q (q (w 0x47c037800312ba 0x13e01a80270002 0xb9432381eb0d01 0x401a806f0116) (w 0x1ab4219404f809e 0x1ad46ff87a7117e 0x14c176837314ba 0x3fc172826d01c2)) (q (w 0x3e403780030022 0x3c0278001026a 0xae0158035004e 0xac08e80531631) (w 0x240c45f402b801e 0xd0c24f86b51536 0x2974391849b15ba 0x3340708053021e))) (q (q (w 0x1bc001895d01fe 0x10400a8001026a 0xb9432387ce802b 0x14e000806f0116) (w 0x18cc013800f002a 0x3c02d80350056 0x1746374015804e 0x14240df82ed136e)) (q (w 0xc008808b05ca 0x10400080f900de 0x9c007804f00a6 0x52007c015006a) (w 0x2c00740158c72 0x55c48f400f802a 0x420c80f90006 0x3e450c4015801e)))) (q (q (q (w 0x25d401f402b8832 0x148c2168a310852 0x25fc50e86bb1396 0xc00884890056) (w 0xe9c605849f0772 0x4007841901f2 0x5600a86350057 0x3c20c80f9123d)) (q (w 0xf2c31980150002 0xd62358abe802b 0x405d403f8a4a 0x9b42868384809f) (w 0x9c1d380110056 0x420c80f902ae 0x1222015c00f0006 0x1562278ab10c72))) (q (q (w 0x15e60586010eca 0xac02b80550e99 0x55c01383a70bce 0x106407c8c0b0006) (w 0xae007804f0002 0x179401c80070079 0x112423084670976 0x13c723802b12e2)) (q (w 0xc72881571816 0x106407c83a7002a 0x275c0078001004e 0x4007841901f2) (w 0x9e01a85a2802b 0x106407c8015123d 0x560058001001e 0x420c80f90b9d))))) (q (q (q (q (w 0x18dc007c00f002a 0xdc148800e802b 0xd631e800e8057 0x16fc38282690ad9) (w 0x10d45c98b410d9e 0x19cc52c859b012a 0x2e454089290de2 0x3ec3bf40398b2e)) (q (w 0x6c24f85a90b6a 0xc033876d0002 0x9441d403d886a 0x10d400d81a7093e) (w 0x6e3f080010006 0x11e472886010071 0x165c01e40258076 0x4401287910f02))) (q (q (w 0xbc000863b0a9a 0xac00a8003001e 0xd4007803b13fa 0x6c024883c804b) (w 0x213442288470b2e 0xec0128d111072 0x1534001802b002a 0x275c000800f0c76)) (q (w 0xec48f800f0076 0x140064015801e 0x39a4723809b0eca 0x11e4728804f0c02) (w 0x18ec31b803b0006 0x5431e8037005e 0x2c8200dc00f0002 0x1314558860b085a)))) (q (q (q (w 0x302c723848909b6 0x211c41e8597009e 0xbc00d884b109a 0x18ec31e80a3006e) (w 0x3c01d854d0c6e 0x401f4015802a 0xec00a891e8037 0x9616a8015801e)) (q (w 0x3c01d80c70029 0x22f2007c00b004a 0x43f5401596fe 0x40ec801a804b) (w 0xae02c874c8037 0x941a284f9169d 0x18fc007800108d6 0x22740338014804b))) (q (q (w 0x17341308573190a 0xea42fd81b30aee 0x10c5a787230bc2 0xd14070802d03fa) (w 0xec40698077093e 0x168c24b86630a4e 0x18cc007800108d6 0x5601280370006)) (q (w 0x149c54d802d0f25 0x1f2c3ed846b1656 0x400a87c10dfa 0x9401380250c66) (w 0xc1400440158002 0x842a88091161e 0x3c000863f023e 0x352401480768013)))))) (q (q (q (q (q (w 0x24458780d9060a 0x5400486330b46 0x292a004c00f0002 0x7200ac9b905ae) (w 0x9648f8001003e 0x242013c0451311 0xd600780010caa 0x159404882ed172d)) (q (w 0x1f443ec8b1304da 0xd401387c10f96 0x3e420c811f0042 0x18fc0018001004a) (w 0x8400f85a28043 0x41a00fc91f0002 0x352401480f10252 0x11c1858305013e))) (q (q (w 0x43198009001e 0x1512004c01f0042 0x2200fc0090002 0xe1c48f40218c6a) (w 0x260048001003e 0x2fc12086931311 0x27c6a481150052 0x11c176830b060a)) (q (w 0x3c01989290d66 0x10449380410002 0x2600580090042 0xe0c00ac5610029) (w 0x39a41d2826d13fa 0x11c200fc0031432 0x10fc3a680219836 0x212c4238b0d1a0e)))) (q (q (q (w 0xc00f8833107a 0x149a012c633003f 0x1654038402787d6 0x23cc26785cd09aa) (w 0x24a4378866f0e6e 0x31f41148adc8053 0xb47058e7b0686 0x1acc378802901c2)) (q (w 0x394433789290cce 0x98406e880b11da 0x10bc2188027085a 0x27f416e80670792) (w 0x940018a19143a 0x9e000846b003e 0x9c60580790689 0x40d3800f0002))) (q (q (w 0x115c0718344804f 0x1d9407083b1043a 0x1440bd82610f66 0x19c16e83e90972) (w 0x180400780010006 0xc44b8402989b6 0x127c257854907ce 0xa44fe8c0b0772)) (q (w 0x3a147238e5109b6 0x3c0be8a19143a 0x94013801f0002 0xd145eb40298012) (w 0x60c096804b0fc6 0x1440bd874d01c2 0x3c0018d111072 0xac37d402d89b6))))) (q (q (q (q (w 0x302c24f850f0042 0x1f84000817d005a 0x1e64001883b107e 0x136c383832f0686) (w 0x2114425884d1076 0x9c0148833107a 0x247c004801f004a 0x1064011401f93ae)) (q (w 0x62010c00101f2 0x2400f8021008a 0x1bc265808a8033 0x6402940218002) (w 0x2c3200cc01f0012 0x1f6431987d51626 0xc00080f90832 0x249c02687068047))) (q (q (w 0x84011813519ee 0x643e087cb0fb2 0x2c0048001003e 0x5200fc6350033) (w 0x2f5c0d0401594fe 0x3c00084b30276 0x23a010c01f0032 0x391c72889fd00ce)) (q (w 0x44216826d1d0a 0xc0c786390a5e 0x5c50c801f0012 0x6400784b31816) (w 0x5200bc0010042 0x380c70580070c72 0x3a147238e5113fa 0x12cc60580170b26)))) (q (q (q (w 0x64004800f0006 0x247c50c8021003e 0x27a003c00b13ae 0x18d424d808b0aae) (w 0x1bc00784b305ca 0x5600c80070002 0x5439386351211 0x2400c800700de)) (q (w 0x262e780078002 0x43c0a080d10935 0x1bc1728a090212 0x3c00080070012) (w 0x35a004c637000f 0x1c01d891f0002 0x1c01d8012801f 0x5631d80068027))) (q (q (w 0x127c4fe82df1c8d 0xec008800d17ae 0xbc0008003000e 0x24007801313ae) (w 0x1c23c80070076 0x2c003803b123e 0x49c0ae400d802a 0x3600680070262)) (q (w 0x6c09d89710e4d 0x34004800108d6 0xdc002801c801f 0xec48f800f001a) (w 0x26c72d4005800e 0x40088e511c8e 0xdc01780030076 0x1423c8009000e)))))))) (w 0x1a000c00f000e 0x18ec00580010522 0x283c003863d000e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h69 h73 h75 h95 h107 h123 h124 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4007,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,(R u34 Z1918 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z349 u69 69),Z4078,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1215,(R u98 Z2151 98),Z3495⟩,⟨⟨Z654,Z4161,Z654,Z654⟩,Z1418,Z2368,Z3773⟩,⟨Z813,(R Z1653 u95 95),(R (R Z2722 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),(R (R Z1984 u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4098,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,Z2235,Z3568⟩,⟨Z714,Z1478,(R (R Z2459 u47 47) u64 64),Z3832⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2779,Z3948⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4043,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1120 82),Z2039,Z3317⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,(R u82 Z1319 82),(R Z2298 u47 47),Z3632⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1515,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z941,Z1795,(R (R Z2884 u55 55) u64 64),Z3966⟩⟩,⟨⟨⟨Z315,Z4060,Z315,Z315⟩,Z1182,Z2064,Z3427⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,(R (R Z1388 u75 75) u95 95),Z2339,Z3730⟩,⟨Z791,Z1548,(R (R Z2646 u119 119) u123 123),Z3914⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R u98 Z1937 98),(R u59 (R Z3042 u43 43) 59)⟩,⟨⟨Z378,Z4084,Z378,Z378⟩,Z1224,(R u98 Z2158 98),Z3505⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z4165 u124 124),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1426,Z2374,Z3801⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),Z2745,Z3935⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4030,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),(R u128 Z3215 128)⟩,⟨⟨(R u1 Z424 1),Z4102,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1286 u73 73),Z2242,Z3594⟩,⟨Z719,(R (R Z1496 u95 95) u125 125),(R u128 Z2477 128),Z3857⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),Z2787,Z3954⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,Z1132,Z2043,Z3323⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,(R u82 Z1328 82),Z2307,Z3641⟩,⟨Z779,Z1528,(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z951,(R u34 Z1803 34),(R u128 Z2903 128),Z3971⟩⟩,⟨⟨⟨Z331,Z4064,Z331,Z331⟩,Z1189,Z2096,Z3456⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2344,Z3739⟩,⟨Z795,Z1617,Z2665,Z3918⟩,⟨(R u82 Z997 82),Z1866,Z2971,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4017,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1053,(R u98 Z1944 98),(R u59 Z3079 59)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,Z1231,(R u107 Z2198 107),Z3524⟩,⟨Z695,(R Z1442 u124 124),Z2378,Z3809⟩,⟨Z829,(R u98 (R u65 Z1694 65) 98),(R Z2751 u125 125),Z3939⟩⟩,⟨⟨⟨Z174,Z4034,Z174,Z174⟩,(R u82 Z1103 82),Z2016,(R Z3228 u125 125)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4107,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u18 Z1297 18),(R u107 Z2254 107),Z3613⟩,⟨Z724,Z1501,Z2488,Z3866⟩,⟨(R u82 Z906 82),Z1778,Z2800,Z3958⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4051,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1155 u31 31) u55 55),Z2052,Z3333⟩,⟨⟨Z610,Z4134,Z610,Z610⟩,Z1337,(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨Z783,Z1534,(R u59 Z2603 59),Z3903⟩,⟨Z962,(R u98 Z1826 98),Z2922,Z3975⟩⟩,⟨⟨⟨Z335,Z4069,Z335,Z335⟩,Z1197,(R u34 Z2119 34),Z3463⟩,⟨⟨Z632,Z4152,Z632,Z632⟩,Z1400,Z2357,Z3758⟩,⟨Z805,(R (R Z1630 u31 31) u64 64),Z2680,Z3922⟩,⟨(R u82 Z1007 82),Z1886,Z2989,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4021,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1072 u69 69),Z1958,Z3091⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,Z1248,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3542⟩,⟨Z704,(R (R Z1469 u31 31) u61 61),Z2446,Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),Z2767,Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4038,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1113 82),Z2021,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,(R u18 Z1305 18),Z2267,Z3617⟩,⟨(R (R Z749 u31 31) u47 47),Z1507,Z2538,Z3875⟩,⟨(R u82 Z912 82),(R u107 Z1789 107),Z2878,Z3962⟩⟩,⟨⟨⟨Z308,Z4056,Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),Z2057,Z3341⟩,⟨⟨(R Z614 u75 75),Z4138,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u59 Z1351 59),Z2331,Z3688⟩,⟨Z787,Z1540,(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨Z970,(R u98 Z1836 98),Z2948,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z345,Z4074,Z345,Z345⟩,Z1211,(R u34 Z2132 34),Z3488⟩,⟨⟨Z638,(R Z4156 u124 124),Z638,Z638⟩,Z1407,Z2363,Z3763⟩,⟨Z809,(R u128 Z1647 128),(R Z2699 u124 124),Z3926⟩,⟨(R u82 Z1011 82),(R Z1903 u69 69),(R Z3015 u124 124),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,(R u34 Z1922 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z352 u69 69),Z4079,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1216,(R u98 Z2152 98),Z3496⟩,⟨⟨Z660,Z4162,Z660,Z660⟩,Z1421,Z2369,Z3774⟩,⟨Z814,Z1659,(R (R Z2724 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z1997,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4099 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1274,Z2236,Z3582⟩,⟨Z715,Z1481,(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨(R u18 Z887 18),(R u98 Z1739 98),Z2781,Z3949⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),Z2040,Z3318⟩,⟨⟨Z568,Z4126,Z568,Z568⟩,(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1516,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z948,Z1799,(R u128 Z2896 128),Z3967⟩⟩,⟨⟨⟨Z317,Z4061,Z317,Z317⟩,Z1184,(R Z2088 u43 43),Z3439⟩,⟨⟨Z619,Z4143,Z619,Z619⟩,(R (R Z1389 u95 95) u123 123),Z2341,Z3733⟩,⟨Z792,Z1551,Z2647,Z3915⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4013 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1046,(R u98 Z1938 98),(R u59 Z3073 59)⟩,⟨⟨Z386,Z4085,Z386,Z386⟩,Z1225,(R u98 Z2160 98),Z3506⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4166,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1428,Z2375,Z3803⟩,⟨Z818,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4031,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R u128 Z3216 128)⟩,⟨⟨(R u1 Z426 1),Z4104,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R Z2247 u43 43),Z3595⟩,⟨Z720,(R (R Z1497 u95 95) u125 125),(R u128 Z2478 128),Z3858⟩,⟨(R u82 Z901 82),Z1746,Z2788,Z3955⟩⟩,⟨⟨⟨Z288,(R Z4048 u124 124),Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),Z2044,Z3325⟩,⟨⟨Z606,Z4130,Z606,Z606⟩,(R u82 Z1329 82),Z2320,Z3642⟩,⟨Z780,Z1529,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z952,(R u34 Z1810 34),(R u128 Z2905 128),Z3972⟩⟩,⟨⟨⟨Z332,Z4065,Z332,Z332⟩,Z1190,(R u107 Z2102 107),Z3458⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2345,Z3741⟩,⟨Z796,Z1623,Z2670,Z3919⟩,⟨(R u82 Z998 82),Z1868,Z2972,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4018,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,(R u98 Z1948 98),(R u59 Z3080 59)⟩,⟨⟨Z401,Z4091,Z401,Z401⟩,Z1234,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3536⟩,⟨Z701,(R Z1446 u124 124),Z2379,Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1695 65) 98),(R (R Z2752 u119 119) u125 125),Z3940⟩⟩,⟨⟨⟨Z176,Z4035,Z176,Z176⟩,(R u82 Z1107 82),Z2017,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4108,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u18 Z1299 18),(R u107 Z2256 107),Z3614⟩,⟨Z735,Z1502,Z2512,Z3868⟩,⟨(R u82 Z907 82),Z1779,Z2801,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4052,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1156,Z2053,Z3335⟩,⟨⟨Z611,Z4135,Z611,Z611⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨Z784,Z1535,(R u59 Z2614 59),Z3904⟩,⟨Z963,(R u98 Z1827 98),(R u59 Z2926 59),Z3976⟩⟩,⟨⟨⟨Z336,Z4070,Z336,Z336⟩,Z1200,(R u34 Z2125 34),Z3464⟩,⟨⟨Z633,Z4153,Z633,Z633⟩,Z1401,Z2359,Z3759⟩,⟨Z806,(R (R Z1631 u31 31) u64 64),Z2683,Z3923⟩,⟨(R u82 Z1008 82),Z1892,Z2997,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1074 u69 69),(R (R Z1979 u47 47) u55 55),(R Z3097 u64 64)⟩,⟨⟨Z405,Z4095,Z405,Z405⟩,Z1259,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3543⟩,⟨Z706,(R (R Z1470 u31 31) u61 61),Z2448,Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),Z2768,Z3945⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4040,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),Z2025,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z524,(R Z4112 u124 124),Z524,Z524⟩,(R u18 Z1306 18),(R Z2275 u124 124),Z3618⟩,⟨Z752,Z1509,Z2539,Z3877⟩,⟨(R u82 Z914 82),(R u107 Z1790 107),(R (R Z2880 u55 55) u64 64),Z3963⟩⟩,⟨⟨⟨Z309,Z4057,Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),Z2058,Z3351⟩,⟨⟨(R Z615 u75 75),(R Z4139 u124 124),(R Z615 u75 75),(R Z615 u75 75)⟩,(R u59 Z1357 59),Z2332,Z3697⟩,⟨Z788,Z1542,(R (R Z2642 u119 119) u123 123),Z3909⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),Z2958,Z3980⟩⟩,⟨⟨⟨Z346,Z4075,Z346,Z346⟩,Z1212,(R u34 Z2137 34),Z3489⟩,⟨⟨Z639,Z4157,Z639,Z639⟩,Z1411,Z2364,Z3764⟩,⟨Z810,(R u128 Z1650 128),Z2700,Z3927⟩,⟨Z1021,(R Z1904 u69 69),(R Z3017 u124 124),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4010,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1038,(R u98 Z1932 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z353,Z4080,Z353,Z353⟩,Z1218,(R u98 Z2154 98),Z3498⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z4163 u124 124),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1423,Z2370,Z3799⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z4100 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1282 u73 73),Z2240,Z3589⟩,⟨Z716,Z1490,(R Z2461 u64 64),Z3849⟩,⟨(R u18 Z891 18),(R u98 Z1740 98),Z2782,Z3951⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,Z2041,Z3319⟩,⟨⟨Z591,Z4127,Z591,Z591⟩,(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z777,Z1525,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨Z949,(R u34 Z1801 34),(R u128 Z2900 128),Z3968⟩⟩,⟨⟨⟨Z318,Z4062,Z318,Z318⟩,Z1186,(R u107 Z2091 107),Z3445⟩,⟨⟨Z620,Z4144,Z620,Z620⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2342,Z3735⟩,⟨Z793,Z1552,Z2652,(R Z3916 u124 124)⟩,⟨(R u18 Z984 18),Z1850,Z2965,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z4014 u124 124),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1048,(R u98 Z1942 98),(R u59 Z3074 59)⟩,⟨⟨Z389,Z4086,Z389,Z389⟩,Z1227,(R u98 Z2161 98),Z3517⟩,⟨⟨Z671,(R Z4167 u124 124),Z671,Z671⟩,Z1432,Z2376,Z3806⟩,⟨Z820,(R u98 (R u65 Z1689 65) 98),(R (R Z2748 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨Z172,(R Z4032 u124 124),Z172,Z172⟩,(R u18 Z1093 18),Z2011,(R u128 Z3217 128)⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,(R u18 Z1290 18),(R u107 Z2250 107),Z3596⟩,⟨Z721,(R (R Z1499 u95 95) u125 125),(R u128 Z2480 128),Z3860⟩,⟨(R u82 Z902 82),(R Z1770 u43 43),Z2789,Z3956⟩⟩,⟨⟨⟨Z293,Z4049,Z293,Z293⟩,(R (R Z1153 u31 31) u55 55),Z2046,Z3327⟩,⟨⟨Z607,(R Z4131 u124 124),Z607,Z607⟩,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z781,Z1532,Z2594,Z3901⟩,⟨Z960,(R u34 Z1811 34),(R Z2908 u119 119),Z3973⟩⟩,⟨⟨⟨Z333,Z4066,Z333,Z333⟩,Z1191,(R Z2115 u73 73),Z3460⟩,⟨⟨Z630,(R Z4149 u124 124),Z630,Z630⟩,Z1394,Z2354,Z3745⟩,⟨Z797,(R (R Z1628 u31 31) u64 64),Z2671,Z3920⟩,⟨(R u82 Z999 82),Z1880,Z2977,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4019,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R u98 Z1949 98),(R u59 Z3081 59)⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,Z1235,(R (R u107 (R Z2218 u75 75) 107) u111 111),Z3538⟩,⟨Z702,Z1447,Z2380,Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1720 34),Z2753,Z3942⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R u82 Z1108 82),Z2019,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,(R u18 Z1302 18),(R u107 Z2258 107),Z3615⟩,⟨(R (R Z747 u31 31) u47 47),Z1503,Z2525,Z3873⟩,⟨(R u82 Z909 82),(R u107 Z1780 107),Z2805,Z3960⟩⟩,⟨⟨⟨Z300,Z4053,Z300,Z300⟩,Z1158,Z2055,Z3337⟩,⟨⟨(R Z612 u75 75),Z4136,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u59 Z1345 59),Z2329,Z3684⟩,⟨Z785,Z1536,Z2623,Z3905⟩,⟨Z964,(R u98 Z1828 98),Z2946,Z3977⟩⟩,⟨⟨⟨Z343,Z4072,Z343,Z343⟩,Z1202,(R u34 Z2128 34),Z3465⟩,⟨⟨Z634,Z4154,Z634,Z634⟩,Z1404,Z2361,Z3761⟩,⟨Z807,(R Z1632 u64 64),(R Z2694 u124 124),Z3924⟩,⟨(R u82 Z1009 82),(R Z1900 u69 69),Z2998,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1075 u69 69),(R (R Z1982 u47 47) u55 55),Z3177⟩,⟨⟨(R u1 Z408 1),Z4096,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3553⟩,⟨Z707,(R (R Z1471 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2776,Z3946⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4041,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1115 82),Z2028,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,Z1311,Z2276,Z3619⟩,⟨(R (R Z772 u75 75) u111 111),Z1510,(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨(R u82 (R Z916 u66 66) 82),Z1791,(R (R Z2881 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨Z310,Z4058,Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),Z2060,Z3399⟩,⟨⟨(R Z616 u75 75),Z4140,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u59 Z1361 59),Z2333,Z3703⟩,⟨Z789,Z1545,(R Z2644 u123 123),Z3912⟩,⟨(R u18 Z972 18),(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4076,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1213,(R u98 Z2145 98),Z3491⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,Z1412,Z2365,Z3765⟩,⟨Z811,(R u128 Z1651 128),Z2707,Z3928⟩,⟨Z1023,Z1905,(R u63 (R u59 Z3019 59) 63),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,(R u98 Z1936 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z377,Z4083,Z377,Z377⟩,Z1222,(R u98 Z2157 98),Z3500⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4164,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1425,Z2371,Z3800⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),Z2736,Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),(R u128 Z3214 128)⟩,⟨⟨(R u1 Z423 1),Z4101,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1285 u73 73),Z2241,Z3591⟩,⟨Z718,(R (R Z1495 u95 95) u125 125),(R u128 Z2473 128),Z3854⟩,⟨(R u18 Z894 18),(R u98 Z1742 98),Z2783,Z3952⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4046,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2042,Z3321⟩,⟨⟨Z604,Z4128,Z604,Z604⟩,(R u82 Z1325 82),(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z778,Z1527,(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨Z950,(R u34 Z1802 34),(R u128 Z2902 128),Z3969⟩⟩,⟨⟨⟨Z320,(R Z4063 u124 124),Z320,Z320⟩,Z1187,(R u107 Z2093 107),Z3452⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,(R (R Z1391 u75 75) u123 123),Z2343,Z3738⟩,⟨Z794,Z1606,Z2664,Z3917⟩,⟨(R u18 Z985 18),Z1852,Z2966,Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,Z4016,Z88,Z88⟩,Z1051,(R u98 Z1943 98),(R u59 Z3075 59)⟩,⟨⟨Z395,Z4088,Z395,Z395⟩,Z1230,Z2166,Z3521⟩,⟨Z694,Z1437,Z2377,Z3808⟩,⟨Z821,(R u98 (R u65 Z1692 65) 98),(R (R Z2750 u119 119) u125 125),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,(R u18 Z1094 18),Z2013,Z3222⟩,⟨⟨Z498,Z4106,Z498,Z498⟩,(R u18 Z1293 18),(R u107 Z2253 107),Z3602⟩,⟨Z723,Z1500,(R Z2483 u111 111),Z3861⟩,⟨(R u82 Z903 82),(R u107 Z1777 107),Z2795,Z3957⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4050,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1154 u31 31) u55 55),Z2047,Z3328⟩,⟨⟨Z609,Z4132,Z609,Z609⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨Z782,Z1533,(R u59 Z2602 59),Z3902⟩,⟨Z961,(R u34 Z1813 34),Z2912,Z3974⟩⟩,⟨⟨⟨Z334,Z4067,Z334,Z334⟩,Z1192,Z2117,Z3462⟩,⟨⟨Z631,(R Z4150 u124 124),Z631,Z631⟩,Z1395,Z2356,Z3756⟩,⟨Z804,(R (R Z1629 u31 31) u64 64),Z2679,Z3921⟩,⟨(R u82 Z1000 82),Z1881,Z2978,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4020,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1070 u69 69),Z1955,Z3085⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,Z1242,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3540⟩,⟨Z703,Z1455,Z2435,Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2755,Z3943⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,(R u82 Z1109 82),Z2020,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,(R u18 Z1303 18),Z2262,Z3616⟩,⟨(R (R Z748 u31 31) u47 47),Z1504,Z2537,Z3874⟩,⟨(R u82 Z910 82),(R u107 Z1781 107),Z2859,Z3961⟩⟩,⟨⟨⟨Z307,Z4055,Z307,Z307⟩,(R Z1176 u95 95),Z2056,Z3339⟩,⟨⟨(R Z613 u75 75),Z4137,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u59 Z1350 59),Z2330,Z3686⟩,⟨Z786,Z1538,Z2636,Z3906⟩,⟨Z966,(R u98 Z1829 98),Z2947,Z3978⟩⟩,⟨⟨⟨Z344,Z4073,Z344,Z344⟩,Z1210,(R u34 Z2131 34),Z3467⟩,⟨⟨Z637,Z4155,Z637,Z637⟩,Z1406,Z2362,Z3762⟩,⟨Z808,(R u128 Z1645 128),(R Z2697 u124 124),Z3925⟩,⟨(R u82 Z1010 82),(R Z1901 u69 69),Z3001,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R (R Z1983 u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4097,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1265,Z2223,Z3560⟩,⟨Z713,(R (R Z1473 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3831⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2778,Z3947⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4042,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1119 82),Z2031,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R Z536 u43 43),Z4124,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1513,(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨Z917,(R u107 Z1792 107),(R (R Z2883 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨Z314,Z4059,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),Z2063,Z3424⟩,⟨⟨Z617,Z4141,Z617,Z617⟩,Z1369,Z2335,Z3706⟩,⟨Z790,Z1546,(R (R Z2645 u119 119) u123 123),Z3913⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4077 u124 124),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1214,(R u98 Z2148 98),Z3493⟩,⟨⟨Z648,(R Z4160 u124 124),Z648,Z648⟩,Z1413,Z2367,Z3767⟩,⟨Z812,(R u128 Z1652 128),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨Z1025,(R u34 Z1917 34),(R u63 (R u59 Z3023 59) 63),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
