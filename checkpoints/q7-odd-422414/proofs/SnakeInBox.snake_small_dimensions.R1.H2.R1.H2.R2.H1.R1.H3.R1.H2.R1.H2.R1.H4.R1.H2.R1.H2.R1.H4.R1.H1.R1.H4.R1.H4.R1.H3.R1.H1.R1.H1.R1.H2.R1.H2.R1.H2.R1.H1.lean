import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12282388627) (lf 1859683) (lf 100066027552796)) (node (lf 114909770817673) (lf 102816351084699) (lf 7449960495) (lf 126456051843126)) (node (lf 12550627475) (lf 7047028807) (lf 4722911483302723125304) (lf 16912449622)) (node (lf 126456052375686) (lf 14832804051) (lf 3277117) (lf 126456052375686))) (node (node (lf 13355786375) (lf 1548437) (lf 4353927053985891008550) (lf 12214255646)) (node (lf 12013756563) (lf 106115557187741) (lf 132506789224625) (lf 133053390143546)) (node (lf 17594266599438) (lf 1679437) (lf 2072701) (lf 136354877866086)) (node (lf 128654538793098) (lf 1777753) (lf 3342701) (lf 128654538793098))) (node (node (lf 10403029131) (lf 1515577) (lf 131957033582792) (lf 12885426211)) (node (lf 47830836371475) (lf 106115557105825) (lf 134156727894226) (lf 704579)) (node (lf 53328528777233) (lf 61028331806735) (lf 1007735) (lf 53328528777233)) (node (lf 97318524477583) (lf 1810587) (lf 9664225296) (lf 97318524477583))) (node (node (lf 25840603750411) (lf 16711688377) (lf 68727060930637) (lf 11677728814)) (node (lf 7969822186296669536392) (lf 1679555) (lf 16980549845) (lf 704590)) (node (lf 368681) (lf 62128917192721) (lf 3227907) (lf 368681)) (node (lf 62126769446929) (lf 16980353237) (lf 102264782405656) (lf 62126769446929)))) (node (node (node (lf 1204363) (lf 16308920467) (lf 133606435250403) (lf 13087506460)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 1974385) (lf 136351656640566)) (node (lf 51131384569883) (lf 13490512009) (lf 136905574121688) (lf 16107044960)) (node (lf 32438747504683) (lf 14564368533) (lf 3293509) (lf 32438747504683))) (node (node (lf 11208417415) (lf 1499191) (lf 127558852821190) (lf 1597470)) (node (lf 86321931657363) (lf 139100906021021) (lf 132506722107568) (lf 13087801408)) (node (lf 18144022470673) (lf 14027432139) (lf 68727329366109) (lf 136355146301546)) (node (lf 4094042157) (lf 53332287348761) (lf 3187075) (lf 4094042157))) (node (node (lf 11476787339) (lf 66524279136281) (lf 4501501009324950700074) (lf 15704342563)) (node (lf 100615582834835) (lf 106115489988768) (lf 2007157) (lf 15435874371)) (node (lf 53330676293649) (lf 495439944778039310) (lf 8658067577) (lf 53330676293649)) (node (lf 96218677297294) (lf 1728715) (lf 9664462864) (lf 96218677297294))) (node (node (lf 43433863667727) (lf 67624059232307) (lf 139104127639757) (lf 131953073193006)) (node (lf 17044376608787) (lf 1745101) (lf 8121147447) (lf 15704342606)) (node (lf 30239724199943) (lf 1728595) (lf 3244303) (lf 30239724199943)) (node (lf 132504104607889) (lf 16980353181) (lf 10201186328) (lf 132504104607889)))) (node (node (node (lf 1105927) (lf 133603213598867) (lf 827491) (lf 126454307012636)) (node (lf 3422773267) (lf 68723839311931) (lf 70926084186161) (lf 13087752250)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 1121530463204868280) (lf 15704342629)) (node (lf 90068884478223274941366282) (lf 65426915254343) (lf 3162451) (lf 90068884478223274941366282))) (node (node (lf 84122371432583) (lf 531455546046693398) (lf 1908841) (lf 15435874334)) (node (lf 954848893111279762) (lf 16980091037) (lf 67627817787443) (lf 126456722931776)) (node (lf 35736342749209) (lf 15906513101) (lf 139104664527069) (lf 138554572243056)) (node (lf 61026049777679) (lf 66526963769369) (lf 83572547584016) (lf 61026049777679))) (node (node (lf 7453250302387237781643) (lf 11511308765289750265880) (lf 130307900137643) (lf 16912449571)) (node (lf 1253401) (lf 680003) (lf 136905641320661) (lf 16107044931)) (node (lf 106113677861009) (lf 62127843434573) (lf 8658034801) (lf 106113677861009)) (node (lf 62125695688749) (lf 120960373571738) (lf 131951059927056) (lf 62125695688749))) (node (node (lf 79174434898054) (lf 67623924949019) (lf 138554371817676) (lf 102266795671606)) (node (lf 32437673615379) (lf 56630687948871) (lf 7986798679) (lf 16912449614)) (node (lf 88859811120682653817520134) (lf 14295916691) (lf 3260709) (lf 88859811120682653817520134)) (node (lf 131954281685136) (lf 53332555800657) (lf 128653061865496) (lf 131954281685136)))) (node (node (node (lf 2617434119) (lf 2007219) (lf 1892455) (lf 136349911810076)) (node (lf 12013707411) (lf 68723839311917) (lf 4722875450107657584688) (lf 12483076154)) (node (lf 8117414155484147122316) (lf 15772262603) (lf 8255332459) (lf 16912449637)) (node (lf 129204361715851) (lf 531473140380483654) (lf 3318163) (lf 129204361715851))) (node (node (lf 1138699) (lf 101167352135846) (lf 136905372803303) (lf 16643981342)) (node (lf 30238650343447) (lf 576496490458251296) (lf 134706483716307) (lf 136352327729216)) (node (lf 53330676293663) (lf 15906480269) (lf 139104060407996) (lf 53330676293663)) (node (lf 495422350444249102) (lf 136354006204616) (lf 95667175669776) (lf 495422350444249102))) (node (node (lf 1171471) (lf 106115288719513) (lf 129758144315562) (lf 11677491246)) (node (lf 119307817394325) (lf 1728707) (lf 16443662549) (lf 16643981379)) (node (lf 319523) (lf 62127843434513) (lf 8657969217) (lf 319523)) (node (lf 62126769446959) (lf 68725987057741) (lf 85772107743256) (lf 62126769446959))) (node (node (lf 97317584773263) (lf 549472143847800858) (lf 7584211023) (lf 12214452278)) (node (lf 10537361555) (lf 109964519030918) (lf 66528440393785) (lf 15704342614)) (node (lf 127005875298439) (lf 6241820755) (lf 3309863) (lf 127005875298439)) (node (lf 63225610002451) (lf 436899747296051232) (lf 138548666662936) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 16308953267) (lf 63229100089443) (lf 102265050841116)) (node (lf 114910844559497) (lf 103366643826858) (lf 7449927759) (lf 128655075131446)) (node (lf 12550627467) (lf 14027399367) (lf 136905641238745) (lf 827488)) (node (lf 3825541159) (lf 16443416787) (lf 3350935) (lf 3825541159))) (node (node (lf 10134610055) (lf 2007229) (lf 128108608643239) (lf 12482723870)) (node (lf 14161240211) (lf 139101174472891) (lf 132506990739664) (lf 136351925076026)) (node (lf 17044175241230) (lf 6241755211) (lf 68727732084797) (lf 138553901154406)) (node (lf 128655344099466) (lf 53332287348821) (lf 3285391) (lf 128655344099466))) (node (node (lf 11476770955) (lf 35737953558553) (lf 136355080093896) (lf 1597475)) (node (lf 30238650327047) (lf 106115288670369) (lf 134156727894194) (lf 1597526)) (node (lf 53330676293661) (lf 61028197523471) (lf 1007727) (lf 53330676293661)) (node (lf 96768768688294) (lf 14832787659) (lf 13087408144) (lf 96768768688294))) (node (node (lf 43432789794827) (lf 16711622809) (lf 110016824881924623227781164) (lf 11677769774)) (node (lf 7969822190145161576584) (lf 1745091) (lf 8121147507) (lf 786510)) (node (lf 1315106069726691362) (lf 132505178579089) (lf 3293443) (lf 1315106069726691362)) (node (lf 106114751783057) (lf 14832803997) (lf 105563317338136) (lf 106114751783057)))) (node (node (node (lf 1597579) (lf 102816619585683) (lf 128658297348290) (lf 10469621788)) (node (lf 7674638256168252850316) (lf 1548349) (lf 62129856913489) (lf 138550679928886)) (node (lf 121506840682651) (lf 14564335817) (lf 136905574121656) (lf 16241279072)) (node (lf 58827026571307) (lf 16443482325) (lf 3342661) (lf 58827026571307))) (node (node (lf 13355901063) (lf 65424767508503) (lf 127558852821158) (lf 639006)) (node (lf 10537345173) (lf 12953559197) (lf 1990771) (lf 12885540928)) (node (lf 35736342749213) (lf 15906480331) (lf 4722929499901061333052) (lf 138554169589866)) (node (lf 1433647) (lf 66526426882073) (lf 3219847) (lf 1433647))) (node (node (lf 13624270987) (lf 35737953443865) (lf 4501501008774590709802) (lf 16107044899)) (node (lf 100615582834823) (lf 106115221553312) (lf 68727597867123) (lf 15436636262)) (node (lf 88521223381137) (lf 495439394686681102) (lf 8658067569) (lf 88521223381137)) (node (lf 1450033) (lf 1728667) (lf 9664503824) (lf 1450033))) (node (node (lf 81605370723237347941498886) (lf 67624059232299) (lf 139104396091597) (lf 133052584837166)) (node (lf 17044376608779) (lf 116561924391106) (lf 7986896999) (lf 16107044942)) (node (lf 56628540203047) (lf 63227757764691) (lf 3244315) (lf 56628540203047)) (node (lf 105564995960976) (lf 139103053717661) (lf 10201251864) (lf 105564995960976)))) (node (node (node (lf 1543626759) (lf 1515699) (lf 860261) (lf 128653330300956)) (node (lf 5570256915) (lf 68723570860077) (lf 4722875450107926216784) (lf 12482887738)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 8389615731) (lf 16107044965)) (node (lf 90068884532266470469812234) (lf 48934106488855) (lf 3342675) (lf 90068884532266470469812234))) (node (node (lf 110511187370119) (lf 531455546046595094) (lf 66528037642343) (lf 15704342558)) (node (lf 1237015) (lf 1581121) (lf 64329148555315) (lf 128655746220096)) (node (lf 53328528793625) (lf 14027432077) (lf 139104597410012) (lf 136355683172466)) (node (lf 216198623455920142) (lf 103972048106303450790821912) (lf 85771570872336) (lf 216198623455920142))) (node (node (lf 86321394720907) (lf 12953526455) (lf 129207851638955) (lf 100067235512366)) (node (lf 88520954929301) (lf 811075) (lf 16712114419) (lf 16107724912)) (node (lf 88521156264080) (lf 53331750412361) (lf 8658034785) (lf 88521156264080)) (node (lf 35737416622121) (lf 1810525) (lf 133050571571216) (lf 35737416622121))) (node (node (lf 1187857) (lf 67623924883483) (lf 138554573168844) (lf 105565330604086)) (node (lf 32437673615371) (lf 56630687883271) (lf 7986798647) (lf 786518)) (node (lf 100617059360903) (lf 16309182611) (lf 3309861) (lf 100617059360903)) (node (lf 1466419) (lf 53332555735073) (lf 131951596797976) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 1548473) (lf 4353927054535982596166) (lf 138548935098396)) (node (lf 10403111059) (lf 68723839311901) (lf 132507057856721) (lf 126456320278586)) (node (lf 8117414157133615890572) (lf 13758980235) (lf 8255332411) (lf 128658296356966)) (node (lf 129205167022219) (lf 531473140380483606) (lf 3162467) (lf 129205167022219))) (node (node (lf 5033287691) (lf 101167352135830) (lf 132506789404873) (lf 16912449566)) (node (lf 47830836387863) (lf 576496490189815840) (lf 134706483716275) (lf 138551351017536)) (node (lf 18143888220177) (lf 8707854109071898132620) (lf 1056891) (lf 18143888220177)) (node (lf 495421800352890894) (lf 119311240331416) (lf 100065222246416) (lf 495421800352890894))) (node (node (lf 25840603766799) (lf 136902151184567) (lf 129207784521898) (lf 13087653934)) (node (lf 119307817394313) (lf 1859779) (lf 139104933028053) (lf 16644595832)) (node (lf 352291) (lf 62128917192781) (lf 8657838145) (lf 352291)) (node (lf 62125695688721) (lf 53332555702301) (lf 10200793112) (lf 62125695688721))) (node (node (lf 114909770817679) (lf 549471593488007194) (lf 7584210991) (lf 12214517814)) (node (lf 102814874558603) (lf 1646665) (lf 4722911483303528562776) (lf 16107044950)) (node (lf 100067236438150) (lf 7852433491) (lf 3309867) (lf 100067236438150)) (node (lf 11289920813158002606098) (lf 576514084792107040) (lf 10469228572) (lf 11289920813158002606098))))) (node (node (node (node (lf 1204359) (lf 12550824083) (lf 106993846205060452603936802) (lf 105563585773596)) (node (lf 114910844690577) (lf 103366643826842) (lf 7449927727) (lf 131953610063926)) (node (lf 837755303000948874) (lf 14564270279) (lf 136905641107641) (lf 15435874400)) (node (lf 7046897705) (lf 14832836821) (lf 3178821) (lf 7046897705))) (node (node (lf 11208351879) (lf 2007189) (lf 128108608413863) (lf 12885426206)) (node (lf 14161436819) (lf 12685107357) (lf 132506990739632) (lf 138550948364346)) (node (lf 1318945) (lf 7315497035) (lf 68727732019293) (lf 131957099724906)) (node (lf 1053944579064422538) (lf 53332287348809) (lf 3309941) (lf 1053944579064422538))) (node (node (lf 13624254603) (lf 66524816023607) (lf 136355549880520) (lf 639011)) (node (lf 47830836371463) (lf 106115490054320) (lf 134156727763122) (lf 786499)) (node (lf 53328528744465) (lf 495439944778072134) (lf 974959) (lf 53328528744465)) (node (lf 96768768688270) (lf 14832787611) (lf 9664315408) (lf 96768768688270))) (node (node (lf 25840603750407) (lf 136902151184537) (lf 139104396091627) (lf 126455514972206)) (node (lf 7969822190145161560200) (lf 1679561) (lf 8121147495) (lf 827470)) (node (lf 1368103) (lf 132505178546321) (lf 3326211) (lf 1368103)) (node (lf 132504104607919) (lf 16980353229) (lf 10201096216) (lf 132504104607919)))) (node (node (node (lf 1597587) (lf 133603213631667) (lf 133056343859394) (lf 10469687324)) (node (lf 1812127763) (lf 35738222026797) (lf 62129856913457) (lf 105565599039546)) (node (lf 121506840682645) (lf 15638077641) (lf 136905573990584) (lf 16643981408)) (node (lf 58827831894059) (lf 14832803989) (lf 3162443) (lf 58827831894059))) (node (node (lf 13356032135) (lf 65424633258023) (lf 127558852591782) (lf 704542)) (node (lf 117108525703317) (lf 16980123837) (lf 65428794531939) (lf 12885606464)) (node (lf 53328528793629) (lf 13758980237) (lf 4722929499901061201980) (lf 133057014022256)) (node (lf 26941189316623) (lf 66526963769429) (lf 3309947) (lf 26941189316623))) (node (node (lf 11476885643) (lf 66524816023593) (lf 130307900334283) (lf 16241279011)) (node (lf 83573018345606) (lf 581699) (lf 13724918087124272316500) (lf 15704342595)) (node (lf 106113677893785) (lf 1712209) (lf 8658067553) (lf 106113677893785)) (node (lf 35737416622125) (lf 1663131) (lf 126453501706256) (lf 35737416622125))) (node (node (lf 96216999387275) (lf 67624059232283) (lf 138554573168874) (lf 136351119769646)) (node (lf 32437673631771) (lf 1630279) (lf 7986896983) (lf 16241279054)) (node (lf 88858040197222780681601030) (lf 12470512450370236071954) (lf 3178789) (lf 88858040197222780681601030)) (node (lf 131954281685166) (lf 139103053652125) (lf 10201333784) (lf 131954281685166)))) (node (node (node (lf 2617368583) (lf 1548467) (lf 893029) (lf 131951865233436)) (node (lf 10134659219) (lf 68723570860061) (lf 4722875450107926216752) (lf 12482953274)) (node (lf 8117414157133615939732) (lf 1663051) (lf 8389615723) (lf 16241279077)) (node (lf 102816082649227) (lf 65426915254295) (lf 3211609) (lf 102816082649227))) (node (node (lf 110511187435657) (lf 531454995955236886) (lf 108807456308923179341512744) (lf 16107044894)) (node (lf 17044108140563) (lf 576496490458316848) (lf 64329148424243) (lf 131954281152576)) (node (lf 35736342749201) (lf 15906611405) (lf 139104597409980) (lf 138554706460786)) (node (lf 495422350444281894) (lf 136903762026649) (lf 9663922192) (lf 495422350444281894))) (node (node (lf 112710479126669) (lf 12416639129) (lf 129758144512202) (lf 102266258800686)) (node (lf 119307817394327) (lf 1630403) (lf 139104664576213) (lf 16241279043)) (node (lf 105563922071696) (lf 62128917192783) (lf 8658034753) (lf 105563922071696)) (node (lf 62125695688745) (lf 68725987057749) (lf 136349106503696) (lf 62125695688745))) (node (node (lf 88520417992845) (lf 549472143847866410) (lf 7584211051) (lf 12214362166)) (node (lf 10404224881745549475850) (lf 127007083520135) (lf 7986667575) (lf 827478)) (node (lf 127005875364007) (lf 1089987672217763986) (lf 3326245) (lf 127005875364007)) (node (lf 32439284424723) (lf 70925010280529) (lf 133051108442136) (lf 32439284424723)))) (node (node (node (lf 9597689991) (lf 1515669) (lf 4353927054535982596134) (lf 286750)) (node (lf 12013723795) (lf 11658900734477227884572) (lf 132507057856689) (lf 128655343566906)) (node (lf 17594266632214) (lf 15772246155) (lf 8255266875) (lf 131956831289446)) (node (lf 102266259726474) (lf 531473140380385302) (lf 3342691) (lf 102266259726474))) (node (node (lf 2885902347) (lf 101167352037526) (lf 136904835915977) (lf 12214255651)) (node (lf 47832447000599) (lf 106115557171377) (lf 134706483585203) (lf 639043)) (node (lf 35736342732825) (lf 61028331806791) (lf 1056887) (lf 35736342732825)) (node (lf 97318524510375) (lf 1810643) (lf 102264245534736) (lf 97318524510375))) (node (node (lf 43432789811215) (lf 136901614297241) (lf 1941613) (lf 11677581358)) (node (lf 6789122479188201341064) (lf 11953940565911115726914) (lf 16980582645) (lf 16912449603)) (node (lf 417827) (lf 53331750395921) (lf 3162371) (lf 417827)) (node (lf 62126769446957) (lf 68725987057693) (lf 95667712540696) (lf 62126769446957))) (node (node (lf 97316510998665) (lf 103916399648939) (lf 7449960551) (lf 12214599734)) (node (lf 10537361547) (lf 5436416071) (lf 4722911483303528562744) (lf 16241279062)) (node (lf 126456052433063) (lf 7852499029) (lf 3162419) (lf 126456052433063)) (node (lf 11289920815357025861650) (lf 576514084792041504) (lf 10469269532) (lf 11289920815357025861650))))) (node (node (node (node (lf 1597575) (lf 16308986035) (lf 106994141370980030466244642) (lf 10469531676)) (node (lf 6493974569610265067656) (lf 103366643761306) (lf 7449731119) (lf 133053121708086)) (node (lf 1286173) (lf 15638012103) (lf 136904835801273) (lf 15704342624)) (node (lf 1400875) (lf 16443449557) (lf 3195205) (lf 1400875))) (node (node (lf 13355835527) (lf 1098981675520901268) (lf 127008828350631) (lf 548894)) (node (lf 7748434236364146507923) (lf 16980091067) (lf 132506990543024) (lf 12885450816)) (node (lf 18144022470681) (lf 6241787981) (lf 68727731888189) (lf 133056611369066)) (node (lf 4094009387) (lf 66526963769431) (lf 3252619) (lf 4094009387))) (node (node (lf 10403045515) (lf 66524279136297) (lf 1925227) (lf 704547)) (node (lf 47832447049751) (lf 106115490054304) (lf 133605831098546) (lf 1597536)) (node (lf 53330676293657) (lf 495439944778072078) (lf 70376932425838) (lf 53330676293657)) (node (lf 96768768655502) (lf 14832722075) (lf 9664380944) (lf 96768768655502))) (node (node (lf 43432789794823) (lf 1531963) (lf 132507057873101) (lf 128654538260526)) (node (lf 1269787) (lf 1745097) (lf 8121147479) (lf 15435874382)) (node (lf 30239724216359) (lf 114912656949392) (lf 3350935) (lf 30239724216359)) (node (lf 132503030849681) (lf 14832738461) (lf 13087473688) (lf 132503030849681)))) (node (node (node (lf 106662426919046) (lf 133602945163411) (lf 133056612294850) (lf 10469769244)) (node (lf 5570224147) (lf 35738222026781) (lf 62129856716849) (lf 12482797626)) (node (lf 121508719763613) (lf 14027399305) (lf 136904768684216) (lf 16912449632)) (node (lf 58827026554891) (lf 9003002018649834406036) (lf 3342667) (lf 58827026554891))) (node (node (lf 7305658333200028598407) (lf 531455546046693414) (lf 127008761233574) (lf 786462)) (node (lf 14295441557) (lf 139101174472861) (lf 67627817787475) (lf 12885688384)) (node (lf 18144022437905) (lf 14832771277) (lf 4722929499900524331068) (lf 136355548954736)) (node (lf 61026184060943) (lf 66526963769417) (lf 3342715) (lf 61026184060943))) (node (node (lf 13624500363) (lf 66524816023577) (lf 130307900334251) (lf 16643981347)) (node (lf 100065692762246) (lf 614467) (lf 139104933028083) (lf 15705071722)) (node (lf 106113677893777) (lf 53331750412365) (lf 8658067521) (lf 106113677893777)) (node (lf 26941189365777) (lf 14161633435) (lf 128652524994576) (lf 26941189365777))) (node (node (lf 96216999387271) (lf 67623924949035) (lf 131957302051020) (lf 138550143057966)) (node (lf 32437539397651) (lf 47834058006599) (lf 7986896951) (lf 16643981390)) (node (lf 88859811084653856798556166) (lf 16309199059) (lf 3195173) (lf 88859811084653856798556166)) (node (lf 131953275027600) (lf 1135028616360984732) (lf 126454038577176) (lf 131953275027600)))) (node (node (node (lf 4764852231) (lf 1466517) (lf 958565) (lf 133051376877596)) (node (lf 10403094675) (lf 35738221912093) (lf 4722875450107926020144) (lf 12483035194)) (node (lf 8117414157133615939724) (lf 12175328511995280900106) (lf 8389615675) (lf 16643981413)) (node (lf 129205167055019) (lf 65426780905495) (lf 3293533) (lf 129205167055019))) (node (node (lf 109960827576454) (lf 100617327796375) (lf 108807751488355205353373736) (lf 16241279006)) (node (lf 17044108140551) (lf 576496490458316832) (lf 4501537042520553046066) (lf 133053792796736)) (node (lf 53328528793617) (lf 14832738445) (lf 139104597278908) (lf 138555109113976)) (node (lf 495422350444281870) (lf 136903761928345) (lf 9663963152) (lf 495422350444281870))) (node (node (lf 112159850864778) (lf 16711622839) (lf 129758144512170) (lf 105564793733166)) (node (lf 119307280507017) (lf 1663171) (lf 16980549875) (lf 16241942642)) (node (lf 105563922038928) (lf 53331750412305) (lf 8657969249) (lf 105563922038928)) (node (lf 35737416622097) (lf 53332555767837) (lf 138548129792016) (lf 35737416622097))) (node (node (lf 97316511015053) (lf 549472143847866394) (lf 7584211047) (lf 13087719478)) (node (lf 102814874558611) (lf 126457260597442) (lf 2039929) (lf 15435874390)) (node (lf 127005338427527) (lf 1744981) (lf 3162407) (lf 127005338427527)) (node (lf 63225878470707) (lf 576514084792107088) (lf 136349643374616) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 2007225) (lf 4353927054535982366758) (lf 11677319198)) (node (lf 14161207443) (lf 12953559227) (lf 132507057660081) (lf 131953878499386)) (node (lf 17594266632206) (lf 1053954476615417994) (lf 13946297033705831350330) (lf 133056342933606)) (node (lf 128655344124075) (lf 531472590289027094) (lf 3211625) (lf 128655344124075))) (node (node (lf 5033517067) (lf 100617260679318) (lf 136905372803273) (lf 12482723875)) (node (lf 30238650327059) (lf 106115557171361) (lf 133605898215603) (lf 1597518)) (node (lf 53328528777241) (lf 44535523106831) (lf 1056879) (lf 53328528777241)) (node (lf 97318524510351) (lf 1810635) (lf 105562780467216) (lf 97318524510351))) (node (node (lf 43433863553039) (lf 12953526425) (lf 68727060930667) (lf 11677646894)) (node (lf 7969822190145161576596) (lf 1646787) (lf 16712114389) (lf 16913031292)) (node (lf 811043) (lf 53331750363153) (lf 3187075) (lf 811043)) (node (lf 62126769446953) (lf 12839492372788570325020) (lf 100065759117336) (lf 62126769446953))) (node (node (lf 97317584773261) (lf 103916399648923) (lf 7449960527) (lf 12214640694)) (node (lf 12550643867) (lf 5973286983) (lf 4722911483303528431672) (lf 16643981398)) (node (lf 126455515504774) (lf 14564368595) (lf 3211577) (lf 126455515504774)) (node (lf 12550856883) (lf 576514084523606048) (lf 95667980976156) (lf 12550856883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce62e481db0cc1 0x1cee0ed81e10cad 0x1cec2dc81d90b7d 0xd5423c83448e77) (w 0x11dc23c86e68e7b 0x1d0618582ea8e7f 0x19923a1c4e50835 0x19a23a2c71d08f6)) (q (w 0x1d163a28477090a 0x10a23a3c16b0841 0x139427d47498812 0x4e41ff474b8866) (w 0x18d41b085b48e9b 0x1d46122822e8e9f 0x1d4e16b82db08a9 0xffa3aac2410475))) (q (q (w 0x65c0e447578292 0x1d6e0b581b48eb3 0x8f23aec187050d 0xffa3afc0cb02e6) (w 0x76415d4761869a 0x187c0cb86228ec7 0x1d9e12084fe8ecb 0x1bda3b4c43109f5)) (q (w 0x1c723b5c4e509ce 0x1bfa3b6c47508fa 0x1dbe3b5872109e2 0x1dc633684e70cbd) (w 0x1dce27384f50d11 0x1dcc37f84e90cf5 0x1dde0c681b68eeb 0x1de609c81350b91)))) (q (q (q (w 0x3a3bdc3a707fd 0x16a42be477d8422 0x58c0fd856d0afb 0x714025845883f7) (w 0x1e0605c81208eff 0x119425147838266 0x45e15781168f0b 0x13123c3c1750855)) (q (w 0x119422a4789899e 0x1aec15086a48f17 0xabc154868c8f1b 0x10fc284478d8f1a) (w 0x1e46361800e8f1f 0x1e4e07c80fd001d 0x1e5634b82a90e1d 0x1e5e346855b0d2d))) (q (q (w 0x3a3ccc54f0e1d 0x1aa4007479b8dbe 0x1e7e363800e8f3b 0x1cda3d0c691001d) (w 0x19ca3d1c70109ce 0x18b23d2c6ad09ea 0x3a3d3c62109ea 0x91437f47a98cee)) (q (w 0x1a2a3d5c6ad0cf6 0x5d411f47ad89ea 0x1ec61f282ea8f5f 0x19f433d83a70d11) (w 0x1abc122870c8f67 0x16ac2b747b58cfa 0x1c322bfc1630afe 0x14b23dbc6f309ce))))) (q (q (q (q (w 0x161416e47b98a26 0x1a5427386a28f77 0x18b427386388f7b 0x188427486388f7f) (w 0x18d423c862a8f83 0x58c2b385748f87 0x15d6267850c8acf 0xa0a3e2c4d30a19)) (q (w 0x11623e3c285009a 0x138c35b47c9832e 0x13a435c47cb8d72 0x13a438647cd8ce6) (w 0x13b435b47cf8cfa 0x79416247d18d5a 0x1f5626784c28fa7 0x115a3ebc4990be5))) (q (q (w 0x10e439847d98812 0x133c28447db8e46 0x1bec21c86f68fbb 0x15342a4870c8fbf) (w 0x18bc2a986388fc3 0x15442ab870c8fc7 0x1abc2a986b88fcb 0x156c2aa870c8fcf)) (q (w 0x154c34447e78fce 0x10e433447e98cfa 0x48431a47eb8cca 0x1fbe10a82388fdb) (w 0x1fba3f8c3490c55 0x11d431947ef82ea 0x5d421647f38c6a 0x1fde0ba81c88feb)))) (q (q (q (w 0x1fe631884830c55 0x1fee315847f0c65 0x145c31b820d0c45 0x186a3fec63b0a26) (w 0x151a3ffc291051e 0xa3c35048018a26 0xa6c33748038c2e 0x121c35548058bfe)) (q (w 0xb6c21748078cae 0x4843f8480985aa 0x1fe421c87c28fe3 0x9462bf82509017) (w 0x1ab22bfc65b001d 0x120c37b480d873a 0x1afc007480f8dc2 0x204e20187069023))) (q (q (w 0x1c8240ac3e70225 0x71240bc7050aa6 0xc342214819832a 0x1c9240dc4a7094a) (w 0x1bf240ec47d08ee 0x184240fc4f109d6 0x208634d863101da 0x1f9438485530e5d)) (q (w 0xa7c0ff82829047 0x324105823a904b 0xc2c18884a8904f 0x197c1d3866c9053) (w 0x198424087069057 0x20be26584fe905b 0x13fa418c29b056d 0x7dc13b48338756)))))) (q (q (q (q (q (w 0x10c0248086906b 0x20e622f8448906f 0x12da41dc3b109fd 0x72c0db483d83ee) (w 0x84c10d8284907f 0x210e14a852e9083 0x6ea422c2850d29 0x6841444847831a)) (q (w 0x212e2d4855c9093 0x21360b180010ada 0x13f20c7c18b031e 0x132c31c484f8862) (w 0x214e0b2842090a3 0x2428c8510c75 0x8d22aec55f0aba 0x92441d455f83e6))) (q (q (w 0x14be22f852e9077 0x9d242ac4c90a55 0x924119485783ee 0x216e3d582b690b3) (w 0x8c242ec1cb0571 0xa2c15b485f83e6 0x218e0b2823290c3 0x17da432c1cb0575)) (q (w 0x19b2433c243048a 0x195a434c6a3031a 0x1d72435c653048a 0x92427f475d8516) (w 0x21be0b581ba90db 0x1294253830d06cd 0x124025845a90e3 0x21d612282ba90e7)))) (q (q (q (w 0xada43bc46508ad 0x7dc1174879851e 0x21f6145853690f7 0x189243fc4650a65) (w 0x91436d4881848a 0xf843d848838d52 0x22160b581b88f63 0x8c2443c0b90461)) (q (w 0x132429b488983ee 0x14e411185329117 0x223e1c18374911b 0x128a24fc49f08dd) (w 0xa2c15c48918876 0x16142d485909127 0x16362d4858c8b23 0xa1244ac4cb0de1))) (q (q (w 0xa8c29b489790c2 0x226e26d85369133 0x227633481d70ba1 0x227244fc3ab0a01) (w 0x2272450c1ab03b2 0x6340da489d8e76 0x229612486b89147 0xbaa453c45f092d)) (q (w 0x110c25148a9870a 0x22b618282ea9157 0x143a457c38105d5 0x1072458c509043e) (w 0x22d621888b382d6 0x142245bc4330929 0x6640e448b98882 0x22f62f3800e9177))))) (q (q (q (q (w 0x22fe165821b0591 0xb74000884b0b09 0x7d60fa884c8b0b 0x6e2425c20d047d) (w 0xa22426c5c703b6 0x132429648c1841a 0x231614585389187 0x14ca463c3870a65)) (q (w 0x156c35d48c9899e 0xc1417c48cb8a9a 0x233e1b083fe919b 0xada468c28f0571) (w 0xea41fd48d38a76 0x21ac11848d58a76 0x11ba46bc6530cda 0x14cc260832b089a))) (q (q (w 0x236e073811c91b3 0x47241dc4e91075 0x83426348dd8176 0x2386100823a91bf) (w 0x151a471c4e30a8d 0xc0c21648e58a9a 0x3b446e48e7861a 0x23ae10d850c91d3)) (q (w 0xada418c54f1061 0xd541a348ed8aaa 0x10e425448ef88f2 0x23ce0a682c691e3) (w 0x23d610c82230505 0x47247bc05d023d 0xec428048f981da 0x4a42ec48fb8866)))) (q (q (q (w 0x121c2a348fd8b62 0x2406272854691ff 0x130a481c46908a9 0xd542494905841a) (w 0x242618e845a920f 0x1024485c4d90981 0x7a41568472921b 0xe72487c2c70596)) (q (w 0x1740904911817a 0x2456232866e9227 0xe7248bc2130a19 0x177248cc65309e6) (w 0xbc448c83b5017a 0x131448b83a10cbe 0x2466332865309a2 0x152448ac9150cd1))) (q (q (w 0x31c1ce491b8aa2 0x155c2a68914923b 0x247e09988dc922b 0x142490c0c70239) (w 0x66c460492380a6 0x249e1a983fe924b 0xffa494c4310835 0xf4c1fd492b86ae)) (q (w 0x24be09685fe925b 0x177248ac9150cc1 0xbc41ce49318266 0x24d61ee83fa9267) (w 0x199449bc4830a8d 0x195c12d890e9273 0x4940a281470b72 0x24ee07388dc921f))))))) (q (q (q (q (q (q (w 0x198448783d10c3e 0x177432e89190cbe 0x131448b83b5070a 0x23ca487c2e909a2) (w 0x136426249198542 0x162c16e493d841a 0x24fe28b85468b17 0x250627284d50cde)) (q (w 0x25044a1c2030989 0x120c329893d0caa 0x24bc08e493d8cba 0xfea4a2c0e701fe) (w 0xabc479492f925e 0x24f448e861e928f 0xbc433684e51056 0x243c330865d0cbe))) (q (q (w 0x250432a490f8cca 0x1304268866d11be 0x250648e8652927b 0xbc44158483127a) (w 0x197c330865d0c3e 0x1304268866d09ca 0x243e332890f089a 0x243a49ec02d0855)) (q (w 0x482486c90d122a 0xd341fe490f80b2 0x120c2198906922b 0x252e219841a9293) (w 0xfea4a6c25f0595 0x51c1fd494f824a 0x254e1a683f692a3 0x21b24aac93f0ca9)))) (q (q (q (w 0xa040ce49578756 0x256e2ab866092b3 0x19bc4aec54d0cc1 0xb4015823c92bf) (w 0x258e1aa849692c3 0x124a4b2c3a107ed 0xa40bf49678862 0xe724b4c2390476)) (q (w 0x25b62ee896b8176 0x131c22d804d12b1 0x194c106895492b3 0x12ec45c83a1123a) (w 0x187c3a286690a96 0x25be332865f09e2 0x25bc4b8c4d30989 0xbc44ac89490cda))) (q (q (w 0xf4432f86610cba 0x152c19a832b08ba 0x1994234866f0cd2 0x196c48682eb08ce) (w 0x130410c84c6921b 0x24344b7c40912b3 0x241e2ab8906921b 0x22e24b9c2f10731)) (q (w 0x4b41fe497589a6 0x25e61d0839892ef 0x25ee33284f10cbd 0xe641d089751055) (w 0x24341b4865d05e2 0x25f632f897b0cca 0x19824bfc36f05d5 0x7a44a6497d92fa))))) (q (q (q (q (w 0x4cc32b85b90bba 0x26060928139026e 0x25f44c1c46712fd 0xfda4bec90d0cb6) (w 0xac11f498586aa 0x80c2614987885e 0x194c4c5c4d31313 0x25f4204865f09ea)) (q (w 0x263e4758536931b 0x133c175837f0702 0x259c214438188d2 0xda422e839905da) (w 0x11e4486897d0812 0x98c2ee499186aa 0xe841d487c51327 0x197c330865d1322))) (q (q (w 0xbe24c6c669131a 0x2646214842b005a 0xe624cac4450851 0xda432f87711056) (w 0x26344ca82ed121a 0x25f6330897d0812 0x25f24c6c4390a11 0x25f6486865b1306)) (q (w 0x246c336838112bd 0xe06486865b12fa 0xffa486c35512c9 0x47248dc657028e) (w 0x4b41fd495f8172 0x260e3d888c892fb 0x250a4b8c20d12e1 0x9741dd494389a6)))) (q (q (q (w 0xe844ba49978a16 0x31c33284f1073a 0x25524bac66505e2 0x187c4ba865312e2) (w 0x197c27887450cba 0x2556332866912b6 0xe8433089850cb9 0x133c46488b907a6)) (q (w 0xe044ad89550cde 0x162416e48b98cd2 0xd542a883f68b13 0x1d0e178874292ab) (w 0x10cc272855109f5 0x1974200874292e3 0x10cc32f831908aa 0x19a43a288b90cda))) (q (q (w 0x196c17586650702 0x1d161b184a68e87 0xd2245cc9290945 0xd341b185b900ba) (w 0x13c417884831172 0x100432f865d0c3e 0xfea45cc31908aa 0x164416e49758742)) (q (w 0xbac45c87428b23 0x1d0e33283810cb6 0x4dc32b81e90b71 0x24a428448b98272) (w 0x120c178841a9253 0xe841da896c9333 0x120c178892909e2 0x197c32e861f09e2)))))) (q (q (q (q (q (w 0x199426884c10802 0x118424949298e86 0xf861f0853288c3 0x1d2a4b6c18704e9) (w 0x14a64aa89490a52 0x194a3a5c5530cc1 0x187c1ce8203018e 0x197417886611056)) (q (w 0x197c336866509ca 0xffa4aac929098a 0x267630f899b9302 0x14a433488ab069a) (w 0x198441586650cba 0x1d2c4aa84d50cde 0x24a41c087430cda 0x1d0e4bb85fe8a53))) (q (q (w 0xa12455c3d307f9 0xc6417549298542 0x2644415876892ab 0x1344336865b0ee2) (w 0x102426084c90cc2 0x115432d89550a52 0x25de29483810812 0x19ba4cfc4390945)) (q (w 0x154c2a6866d099e 0x102426089770cc2 0x152c2a345298a52 0x2686073828892ef) (w 0xaea4d1c24f11d9 0xa411c49a58486 0x96c28649a78476 0x103616d840c9353)))) (q (q (q (w 0xbe217bc2d505ed 0xb641ba42f985aa 0xc7e16b831e86eb 0x223a44ec2b31139) (w 0xb54466488f85b2 0x6460ad8190919b 0x1d3221ac4130869 0xb3c18b474d8ab6)) (q (w 0x64e0ad8192862f 0x1332209c413086d 0x5740fe4417882e 0x5b60ac816c83fb) (w 0xdb220ac41508c5 0x5640b8436d85a2 0x5660ac816e82e3 0x101a0b7c15f0809))) (q (q (w 0x154c41d415f82be 0x101e2ab88ce880b 0x1fba0aec15d03f5 0x56c0c741fb857a) (w 0xaf62ad83fa831f 0x124a21bc5571291 0x13d448e44638aae 0x1fbe2a78800899b)) (q (w 0x244241dc55311f5 0x13d42a348cf8752 0x158e2b1800091f7 0x22b2c5650001) (w 0x15b40b140018ac2 0x15b62b781628ac3 0x58a2b7c57102c5 0x161c16e41638ae6))))) (q (q (q (q (w 0x15c62d6851e85bb 0x166a28fc5af0a3d 0x16a42bb45738b52 0x15b62d5856c8aef) (w 0x216ec5ab05b9 0x168c2b740018b4e 0x161e2cc85968adf 0x16222b1c5990ac5)) (q (w 0x160c2b245898b32 0x5be169816e8acb 0x5ba0afc2d302bd 0x10440af416f8822) (w 0xb4e16d840a82bf 0x127a208c2db001d 0x18a4007449f8662 0x165e365800e8b07))) (q (q (w 0x3a2ccc6d7001d 0x1824007459b8da6 0x169e36d800e8b47 0x1d422d4c6cf001d) (w 0x49c47445ab89d2 0x16be09b88f68b5b 0x233a304c4e51075 0x196c4bf475189ea)) (q (w 0xc6422a483b8a52 0x244623e8546919f 0xae24a4c04d0341 0x31c1cd497f8522) (w 0x26b605e839a9357 0xe0e2618383098d 0x151a4d7c0c70461 0x1dc42a349b188fe)))) (q (q (q (w 0x26d627385469367 0xada4dbc4710945 0x3042b249b9849e 0x159a4ddc121018a) (w 0x13444c642998532 0x26fe0bc823c937b 0x129a4e0c29b0571 0x13a42a349c390ca)) (q (w 0x271e09888dc938b 0x142c4e4c4230471 0x1d560f987549397 0x273621c885d0951) (w 0x40c11c81790afd 0xa8c29c49cf841a 0x274e063812093a3 0x151a4eac51d0a8d))) (q (q (w 0xa2c47649d78a2a 0x276e277854693b3 0xe6a4eec45d0925 0x151a4efc3ab0176) (w 0x277429949e188f2 0x2796012800e93c7 0x1992417c4e3105d 0xda41cc49e792e6)) (q (w 0x27ae28c854693d3 0x151a4f6c3690735 0x7bc16549ef8a36 0x27ce4f0866893e3) (w 0x151a4fac0bb0241 0x27e632f89f789da 0x24824fdc4db0a65 0x10e44c849fd81ce)))))))) (q (q (q (q (q (q (q (w 0x2806059811c93ff 0xb1a501c1f30509 0x195c2ee82af04b2 0xaf2502c1390266) (w 0xd5c1fc4a078286 0x10d60c2843487f3 0xfae1f583ed05d5 0xe144634a098a72)) (q (w 0x282e21d8428918f 0x187a506c2190509 0x7a41644a0f9302 0x16e42ff82af1423) (w 0x51c0a2813f0cae 0x28142ff4a13824a 0x128a502c125025a 0x129250ac3070606))) (q (q (w 0x12a250bc4a7061a 0x102422a4a1983d2 0x287626b84c29437 0x159250fc12507fd) (w 0xd241a2803b0026 0x288e3b889369443 0xe641ce808f06d9 0xdb45108592944b)) (q (w 0x23e1cc839d011e 0x289e1c0843b0e91 0x2232514c32b063d 0x27a44ac4a2b88ca) (w 0x1dc432f8a2705da 0x11fc33384091056 0x16462c88a24945b 0xdcc512c2f50afd)))) (q (q (q (w 0x20ec21d89590e92 0x1f6450d804f0632 0x11fc3338409145a 0x28be515866e945b) (w 0x10d427f4a3187a6 0xb742cf843589f6 0x122432c86631467 0xf4251ac4cb07b2)) (q (w 0x20ac4ce4a37889a 0x20ac3b88a3506a6 0x28b4518866d0cd6 0x19944d9847f0cce) (w 0xf54517499d9446 0x26cc23f8667133a 0x26763b889f307a6 0x233a4d9c4cb1465))) (q (q (w 0xec18b48cf88ce 0xe62511c349068a 0xd4c1a789b306d6 0xdae1fb8483067a) (w 0x198c23f8667145e 0x151c334866d0cb2 0x26743b889e10cbe 0x10ec4a987849367)) (q (w 0x1994333866f0f62 0x196c241847f06d6 0x197c33686590cc6 0x26743b889e10cd2) (w 0xdae3b885471366 0x197c19e89e912dd 0x19ac3b8847f0cce 0xdae241866506d6))))) (q (q (q (q (w 0x286c4a9c3191075 0x26ce3a48a270876 0xdae4ce836b07ed 0x151a4cec2ed13d1) (w 0xada1b5c77106d6 0x20ac1b547718272 0x28b63d8888c86d7 0x196c1a687850876)) (q (w 0x144c5184a2f88ca 0xdac33585190cce 0x19bc4158a2f07ee 0x19ac28c86670a26) (w 0x97c4794a2f86d6 0x195c2ff82a31463 0x28d61ff874d025a 0x146c32a85130cde))) (q (q (w 0x113c2144a3986aa 0x19ac4158a389477 0x28bc334861f06d6 0xd5409983fe9473) (w 0x28f451c85dc947b 0x187c4158a2f0cd2 0x11541df888c945f 0x10341aa866908ca)) (q (w 0x28f451a85dc9473 0x28bc51c899b0cd2 0x144c337882b0c3e 0x1464333851b0caa) (w 0xa124cdc36b0cd6 0x66c5124a2f878e 0x102450d845b0702 0xc74512883a9473)))) (q (q (q (w 0xdcc32a8a390632 0x28ac337896f0a2e 0xb942394a259366 0xf2451cca1b0702) (w 0xdac4cd8a2512de 0x28fe26484c2947b 0x4b432b81170bfd 0x10c1ff874d024a)) (q (w 0xf241e5845b033a 0xd54204861f12de 0xffc51a8930822f 0x28f41aa81170c3e) (w 0x20ac1b58a250cd2 0x289c51c41179336 0x25bc1e1899d1436 0x10aa498c82b0cbe))) (q (q (w 0x286a183c42f060e 0x10242608531077e 0x10c44838668944b 0x286c3a489b308ba) (w 0x24c451283c3133a 0xdac2a08543022e 0x45e4cd882b0cbe 0x21221e1c35507fd)) (q (w 0x1d9c4e74931879a 0x132449883d10202 0x235a3b3c20d098a 0x24c429c81f30546) (w 0xf4246bc31f0656 0x194c06388d7128a 0x145433785410ece 0x187c333851d0caa)))))) (q (q (q (q (q (w 0x197c415899b022e 0x234a3b3c66d06d6 0xa8c507865710d6 0xa24143820d0516) (w 0x1d9c08183d1009e 0x147432a85150cde 0xdac4cd81170cce 0x135c46c486b8cda)) (q (w 0x21ac3b3810307a2 0x195428a866f1336 0xdac08b86670a3a 0x21ae15182868ecf) (w 0x83446bc2a70509 0x14dc25e828491b3 0x23644d58652897b 0x1d9c1b483cb0c3e))) (q (q (w 0x266c415865f0a82 0x147432a85150cde 0x1d9e1b581170cce 0xf4c415897d0c3d) (w 0x19bc3b383e90bfe 0xdac08b86670a2a 0x1d9e12082b6822f 0xd5433484d710fd)) (q (w 0xffc502894091b3 0x19bc333861f11b2 0x150432a85170a3a 0x25a246cc66505e2) (w 0x236410684c5043e 0x197c415899b022e 0x150430f894106d6 0x1994178882b06d6)))) (q (q (q (w 0xa1246cc65f022e 0xfbc111893181fe 0x83417282e7098a 0x145c33386550a52) (w 0x15044a0866f0a2a 0x24ba1f7c82b0cbe 0xf4c30f83ef07d2 0x266c415836b11b2)) (q (w 0x197c08b866505e2 0x45c33282f113d2 0x20ac32f836b0a82 0xdae10a8286822f) (w 0xc443c243ef8512 0x3ec14348d98616 0x25064a48284925f 0x11824a2c47308a9))) (q (q (w 0x10ec4db435186a2 0x2cc090446185ca 0x267610682389337 0x28fa4d9c43b0f09) (w 0x45c33049b78802 0x273e1ee83fc822f 0x28161f383e305d5 0x2732507c1e90595)) (q (w 0xd541fe4915922a 0x199427589e0939b 0x288c2c687ba944b 0x199427589368b1b) (w 0x19a421f87849447 0x5ea513c34d06aa 0x11ac2994a35805a 0x10ac51a8428947b))))) (q (q (q (q (w 0x8fc109823c946b 0x29061d0850c947f 0x1d32521c0e7023d 0x10e44584a458742) (w 0x13b408b89f3148f 0x2642524c66b0cbe 0x1d82525c429060a 0x113425284a31172)) (q (w 0xbaa3b0c3a10cc2 0x8ea526c3b7076a 0x974527c50b0432 0x2ec06385dd0ca6) (w 0x260408e4a518166 0x29444f683d101ce 0xe84335865f09da 0x10e452587610872))) (q (q (w 0x27cc08b86610cb6 0x19ac32f84ed1492 0x99416547618c3e 0x19ac3b08a229303) (w 0x22e44ba88b08ec3 0x10e41e9834d0952 0xcbc3a048b9822e 0x25945234741870a)) (q (w 0x22e608b83d31172 0x24e24f6c43f1161 0x13b432f48b99172 0x22c245cc66b1172) (w 0x17fc5028939887a 0xf4c1fe865b025a 0x45c45c866906aa 0x19a41aa83d312ca)))) (q (q (q (w 0x19a451286611172 0x1d84330866b1172 0x99428747618c3e 0xfa451387429173) (w 0x19aa3a1c3d30f62 0x292a4b2c47f13f2 0x259433349f38872 0x140c4f147618ec2)) (q (w 0x95c28549658862 0xc6448149e389ba 0x27e615385369207 0x195408b8a2389ba) (w 0x19ac289851b0cde 0x187c330865b0e86 0x144c33785190cce 0x1d0e08b866b0ec2))) (q (q (w 0x1432186c30d1161 0x289626f876184ae 0xa94524c1ff0509 0x120c23c87ea94a3) (w 0x294e1d082bc8fd7 0x199252ac02b1199 0xc6432f84f11436 0x14a41c0837f05d6)) (q (w 0x292a52bc65b0622 0x25ec52cc65b0812 0x1d824bdc74314ae 0x254c51c476189a6) (w 0xdcc2634953887a 0x13d43b086529473 0x45c4bd8a578cbe 0xe044c1497b8e86))))))) (q (q (q (q (q (q (w 0x117c2314a5b8cb6 0x51c15e4a5d86aa 0x2986148891494bf 0x97432b89510bb9) (w 0x11824a8c50b04b6 0x277429a44618616 0x10e452e866893bb 0x8344984a638862)) (q (w 0xa2c14888050caa 0x177432b8147122a 0x1d0c08b825d04b6 0x134c28548058cde) (w 0x2434334880514cb 0x298c27a86530e86 0x197c27886650cde 0x19842a2897b0cce))) (q (q (w 0x11742314805822e 0x1ec433488c906aa 0x196c21883110872 0x2014267895108c7) (w 0x13d427886530cca 0x151433081170cbe 0x259a402c3a10e86 0x117c33083550a8a)) (q (w 0x26fa486c97b0cce 0x250c32949518196 0x45c3a1865f09ea 0x96c48d85dc92cf) (w 0x13d432983a104ba 0x19841aa81170cbe 0x142c25c8a4a9237 0x199432d89671236)))) (q (q (q (w 0x45c3a1865f09e2 0x12e44cb490d921a 0x292c230896706fe 0x199448686690872) (w 0x197c27a84f10ca6 0x45c3a1865b0cde 0xd544b2490d92f6 0x278c48dc4390cd2)) (q (w 0x13d427886530cca 0x20141e9890d0cbe 0x20162a28661022e 0x1d0a486c20d0509) (w 0x2016402811714ae 0x199c4b2c5151361 0xc6450d89e692cf 0x14a41c0883b06d2))) (q (q (w 0xe044eb86668703 0x201408b83110fd6 0x25ee32f87430742 0xedc2ee896b0c3d) (w 0x20144f483a10a52 0x296433282f10742 0x197c3a1811712f6 0x134c10384c492f7)) (q (w 0x19bc4bd8966932f 0x20142a34967900a 0x26fe10d853692f7 0x289c28583f707a6) (w 0xe843308a5b0622 0x1d0c4b38117099e 0x19a4509899293cf 0x142c1fb83fb06aa))))) (q (q (q (q (w 0x133c1d0866108c6 0x11fc08b874312ce 0x142a231c9e70cce 0x14dc48d89938436) (w 0x133c330846307a6 0x259c4f3866708fe 0x1302231c1170e86 0x199420582f113d2)) (q (w 0x133c4f3865f08c6 0x1d0c32d83a112ce 0x28d2231c805022e 0x199433384090ec2) (w 0x246e241847f0fd6 0x45c3a1846312f6 0xe8c1a8858c92cf 0x19941788985074a))) (q (q (w 0x198c244835512a6 0x10c448d866f0cb2 0x14321a8c6670cbe 0x12e42ee858d84c6) (w 0xe0429488cf0752 0xe0632f843f1076 0xd541a885250925 0x246c21883810cd2)) (q (w 0xd4633785150cce 0x259c1a884d30a11 0x1d0c330880508c6 0x86c4ee4351822e) (w 0x10c4286866106aa 0x118c26785090fd6 0xe0608b83510e86 0x1194249c21b0a69)))) (q (q (q (w 0xbac23588c88a4b 0x1304294c36f0f62 0x10e421f85250816 0x142432d83810cd2) (w 0x118c1a884cf0a1a 0x151a08bc1170e86 0x119c175435189e6 0x102e26f850c8703)) (q (w 0x26b20bfc43902fd 0x97451a44638752 0x27ec17545258a1e 0x146448846638f62) (w 0x47c07589ba8ccb 0x236446383b88ccf 0x132c3b4474388ca 0x1ee626587b88fd7))) (q (q (w 0x20160ee81df0acd 0x8c241dc2a30505 0x96c16344b5896a 0x246e08189249223) (w 0xbaa4a9c36f0981 0x231e23288d9118e 0x259e17282e90771 0x14924bdc2ed0739)) (q (w 0xc444ca49858872 0x11ac44649ad8852 0x279e3b7854693bb 0x143208bc1170cb9) (w 0x137429b49e989ba 0x14d2513c2ad13f7 0x140c17582ad066a 0x295e1c2865b0622)))))) (q (q (q (q (q (w 0x296613084dd0a21 0xab452dc4dd0a69 0x299e13082c494c7 0x29641568a63093a) (w 0x298e15682c494b3 0x142a534c4a10a0e 0x1422535c26109ba 0x29be2998a6d8e82)) (q (w 0x14d2538c4d70a6d 0xfe42dc4a7389ae 0x156c32b83a11432 0x19b41db85dd1426) (w 0x19a42a6866f0aa6 0xf4c3d88a570aae 0x156c32b865b144e 0x153433785530cda))) (q (q (w 0x14cc28184a287f3 0x29a453545b988d6 0x195c33686690cde 0x154c2ab854d07f2) (w 0x45c32e86610ab6 0x17764ad811687f3 0x196e337895d022d 0x296432b855b0cc1)) (q (w 0xfe42ee86690cb6 0x1d2c33643f9822e 0xb2a08bc11707f2 0x88c28543f9943e) (w 0x196e200841c8bbb 0xff2196c32d00ad 0x7bc162466986c2 0x1d2e20489948cdb)))) (q (q (q (w 0x256e014809f001d 0x2576341847f0cf1 0xa1a509c19908b1 0x1dcc2a34a19832a) (w 0xaf61ee82bc943f 0xffa52bc24f0d11 0x65c1444a598742 0x29ae026800e94d3)) (q (w 0x116a53ac3b107fd 0x61c0e24a778812 0x229e23a88a694f3 0xae253dc3a907fd) (w 0x145c3384a7d83c2 0x14be28a852e94ff 0x16ea540c5150d05 0x21740e24a8383ce))) (q (q (w 0x2a1e034811e950b 0x1592544c1d90571 0x1582545c0f101e6 0x58a546c1cd03a6) (w 0x27ba547c1cd03a6 0x24ac33c4a9189d6 0xfdc1ab85ba9527 0x14fc1d0882903ce)) (q (w 0x1a1433e84870ca6 0x3fc1434a9588f2 0x16ec0a3892a952f 0x20a40f281e70ce6) (w 0x19dc52685df0cfa 0x1a14172853f0742 0x2a66243865308f2 0x14fc1ec83d51465))))) (q (q (q (q (w 0x19f423c84830a8a 0xbec1d0867f0cea 0x2a6434484cb152a 0x11e434287850d16) (w 0x1a0c3a486870616 0xc14241868108fe 0xf4217dc6790622 0xbac073838506fe)) (q (w 0x16ec233844d0b5e 0x10e40f384a30852 0x257417d867711e2 0x120c34086210cfa) (w 0x28ce33c84870ca6 0x16ec1e880e70b5d 0x128c21481e7089a 0x1a04310867d0952))) (q (q (w 0x19e424386530906 0x132c1c2837f0ed2 0xe8451986890772 0x257417d85450a7e) (w 0x28cc3a147698d0e 0x1da63b4868b12ba 0x1302519c4830cf1 0xbac54ac38706fe)) (q (w 0x1a0254cc409119e 0x19dc54c8a339466 0x1da63b4895d05f6 0x1da434284790cf1) (w 0x2a6602c811e8ed3 0x14254dc06f038d 0x6f42524a9d8332 0x10e41dc4a9f885a)))) (q (q (q (w 0xcc41948459153e 0x1a043b482fb05d2 0x194c23c86850906 0x1fac3434a9f890e) (w 0x151429f8a1b094a 0x194c0f384830d02 0x1fae23c8685090e 0x1a043f5849b1475)) (q (w 0x1fae23c86850906 0xf7430080f907a1 0x1bc3d483f71477 0x14fc3f581c500da) (w 0x121c32981e7069a 0x29821fbc4790d0a 0x188409c86711476 0x1b433982830f52))) (q (q (w 0x714130821b0426 0x10b42528177089e 0x1a2421c850b0852 0xd9c34581e707ee) (w 0x14fc1d0887f0cfa 0x120c34087690e82 0x121c32984790d0a 0x2a7c175837f070e)) (q (w 0xffa1fbc67705f6 0x1da41a6867d0a7e 0xaac08a47eb8742 0x4b409c86010ce6) (w 0xf3431087eb024a 0xbac1fb83890cfa 0x1da43a082fb153e 0x79c0e243f78cee))))))))) (q (q (q (q (q (q (q (q (w 0x1fae0cb82868ed3 0x25fa51dc7570ce5 0x102454a4a9f83ae 0x25741fb86789543) (w 0x2a8e10a853687ef 0x16ea552c1a30391 0xd341b181e51476 0xe84233899f094a)) (q (w 0x19f424386530a7e 0x1a1424186810872 0x19e423f868308f2 0x2a9e0f381c69477) (w 0x113c0e44aa986ce 0x9c0168aa9133e 0x10e451d82f91322 0x1a0c1fb82fb0cee))) (q (q (w 0x1a14241868108fe 0x19e4243865308f2 0x16ec1ab8756805b 0x1d5e0f281e70ce6) (w 0x1a1429f83a10952 0x19e4243865308f2 0x2aa61a68a449477 0x14fc27f824107f1)) (q (w 0x132c55486730a8a 0x1a041d08aa10d0e 0x1a2c01686890906 0xbac1c2838710fe) (w 0xd3423f86830cee 0xbec51d836703ce 0x11e434284870ca6 0x233217dc6210cf2)))) (q (q (q (w 0x1d5c21281c7004e 0xfdc29f83a105f6 0x11e434284830d02 0x259c33c84870ca6) (w 0xa0a016c67d005a 0x97c16342fb840e 0xa121fcc2ab07ef 0xaac16344258422)) (q (w 0x259e2ad85468eaf 0x286a51dc3dd0c01 0xc441754aa988e6 0x10245508a4b1557) (w 0x1ea43be8a38955b 0x134c2614aaf8cee 0xa0a559c2071563 0x1c2a55ac2870142))) (q (q (w 0x145c2898697041a 0x2ae60a085fa956f 0x6e255dc18d0891 0x218c2174abd82ca) (w 0x2afe218849890c7 0x8f2560c09d001d 0xa444224ac382ea 0x59411a48458516)) (q (w 0x2b1e0bd842e958b 0x2b2634b818d0e0d 0x182a565c19d08b5 0xd842e34acd87d2) (w 0x2b463d582ba959f 0x16f2569c3e90c19 0x10c424a4ad583b6 0x2b6602f81b895af))))) (q (q (q (q (w 0x10ba56dc18d04e9 0x6da56ec025004e 0x140c2994adf83b2 0x2b8e41482ea95c3) (w 0x9d2572c29b11d9 0x2f442c4ae783e6 0xe06414838090b3 0x128a574c4cf1209)) (q (w 0x2aac2854aeb887e 0x85429a4aed8426 0xef429b4aef88d2 0x2bce109850a95e3) (w 0x130457782d915d9 0x245c54a84cf0986 0x116a577c4cf0986 0x24fa195c4570656))) (q (q (w 0x1a42da4af58a96 0x16c2e24af780be 0x126257bcaf70c56 0xc442204af986b2) (w 0x2bf6034812095f7 0xe6a57fc5570785 0x16fa580c0c709ea 0x2c0e3578625026e)) (q (w 0x2bca231c4f508c5 0x2b1a582c4c315f6 0x23360ce8003119a 0x1a4c31580ed0c15) (w 0x241e23c8906960f 0x1a7c31a80ed0c29 0x2c2e076860e9613 0x2c2448386970c5e)))) (q (q (q (w 0x13343174b0d960e 0x24d43054b0f8de6 0x2c4648385570de2 0x2c443ef8b010c69) (w 0x19f2587c431161e 0x19e43428b11920e 0x8406e8125161e 0x5dc21782ed0056)) (q (w 0x4644668199001e 0xeec10a8207042e 0xce417284310a0e 0x2aa422d8a4b08ba) (w 0xf241e583bd1436 0xda416c8aef0832 0xe8426184c1014a 0x2bb2010cb05152a))) (q (q (w 0xb6454a8021119e 0x130c48b84c30982 0x141e0a185fa8043 0x2336195847308ad) (w 0x245e35580690c49 0x1ada54ac5630af5 0x2792576c5d303c6 0x27960e281c3008e)) (q (w 0x8fa582c287156a 0x130a587c1730196 0x4044f24b13843e 0x2c5e1988470962b) (w 0xff258cc4a50952 0xc1c17c4b1b86ae 0x2c7e204842e963b 0x2c8635882f10d59)))))) (q (q (q (q (q (w 0xa0a591c4090855 0xd5c3bd4b258436 0x2c961098b24964f 0x2ca61ab83610dd5) (w 0x273a595c3590691 0x11942524b2d86ae 0x225644a86ec965f 0x1a02598c4cf0a69)) (q (w 0xa7c1634b3385e2 0x2cde19a846e966b 0x2ce629b8535032e 0xa0a59dc21f164a) (w 0x65c22d4b3d854e 0x2d061b984c4967f 0x28e21280a30989 0x2d0e29a8b370a6d))) (q (q (w 0x2cee14f8b3b058d 0x2b7656e8177038d 0x2d160118029038d 0x2d1e11e82391582) (w 0x14325a4c7b10a71 0x2d2e2858afb95f6 0xd9a5a6c47b0931 0x1341424b4f85d2)) (q (w 0x2d4610c822311ea 0x1efc27a825d0c41 0x1240d14b538c5a 0x76445b4b55838e) (w 0xaa454b4b57890a 0x2d6615182c4952f 0x1dea5adc53b07fd 0x156c15d4b5d8aa6)))) (q (q (q (w 0x2d8621c84a496bf 0x54a5b1c7b10a65 0xa9c29a4b6587d2 0x10fc3d84b6789ba) (w 0x288c31484a916d3 0x18a424d8a6c96d7 0x176c52f86248937 0x142c1d08a4d04c2)) (q (w 0xf4c26e86290a12 0x126c5b5849d0c5e 0x13745118b67066a 0x29b626e85088937) (w 0x14dc1f588790bf5 0x176c317855b028e 0x86c13082630c4a 0x10fc26e86290482))) (q (q (w 0x2db6232853496d7 0x13745368b6b0a19 0x18925b5c49b0c46 0x13c429b82ad12ce) (w 0x11f428e862f0c5a 0x18c4281887f0c66 0x18a421f87b10872 0x126e5b5849b0c46)) (q (w 0xf4c1d08a5f0c5d 0x98c2ed82610c4a 0x126c5b584dd0a16 0x26962ad89a494bf) (w 0x297c26e89930a6d 0xd94175449b8936 0x13c421c86309327 0x14da52fc62d0f7e))))) (q (q (q (q (w 0xc143a44b6b8562 0xdbc4854b6f8622 0xc645b8c2eb1217 0x18a4104858305ea) (w 0x160a5b9c04f0812 0xe0c4aa82f506e6 0x18a40278b73098e 0xc742c149558812)) (q (w 0xbd44ac8b7386e6 0x25541958b710812 0x11124aac4090c52 0x264448582eb119e) (w 0x2225b8c4090c52 0x6ec0da8af70396 0x664021861f090e 0x116c0c3862b10e6))) (q (q (w 0x594184830312aa 0x2262048b71060e 0x2242c1837312b1 0x2262048b7105ea) (w 0x145c47d42f589a6 0x25562048aee8613 0x102410182f50041 0x10240448ab10112)) (q (w 0x119c21d82ea8113 0x11141728aa885eb 0x134c554c4d705ea 0x2b1c10184c30706) (w 0xc02781991436 0x2243a484090c52 0x2940bb85829563 0x2acc26084c3033a)))) (q (q (q (w 0x5dc0ce4b7189a6 0x130c05282070b06 0x136455440a58982 0x18a42288b71014a) (w 0x2243a48409085e 0xf3c14244d99562 0x88c26c8a1b033a 0x2ac4052821912b2)) (q (w 0x2962048089085e 0x2941e7c17716e5 0x224204842f12b2 0x8ba052c4d91436) (w 0xa407085db0492 0x10bc0b281ab158e 0xf3c30f44d98c42 0x84c10b87c109b2))) (q (q (w 0x130426181f30406 0x11144d6831309ae 0x10bc4aa84650c72 0x115c22d80890e92) (w 0x11ca1e7c409014a 0x29422b83cf0656 0x242c17a43cf8812 0x2243a48629079e)) (q (w 0x22620480a508ae 0x188c052c5170c75 0x136614f82ad079f 0xe841d3850f0c71) (w 0x1c3c2a987369217 0x1e6435747e18fc2 0x96c11c47999196 0x26960a389a49197))))))) (q (q (q (q (q (q (w 0x1782415c82b0cc1 0x177a4d6c6a30756 0x143a554c6890756 0xeac2f64ab184b6) (w 0xea43864b71874e 0x17aa5b8cb710bee 0x107a5b9c6f30762 0x1174295441f85e2)) (q (w 0x2dc45b986fe96eb 0x17a41d486e096e3 0x2dde10c823896e7 0x2de638383a90be1) (w 0x2dee2fa83a90e15 0x1dfa5bec0490385 0x2df40e3477f8332 0x2dfe19c805696fb))) (q (q (w 0x45408d85390082 0x2e0e04486369703 0xe1c1c04b858c62 0xe062878b190a16) (w 0xb124afc12712bd 0x143c5b84b8784a6 0x6545604b898742 0xb1a5c5c285050e)) (q (w 0x18ba5c6c2650542 0x5263bc85b50292 0x18023bcc19711e9 0x137c1754b8f81da) (w 0x2e4e27189ee9723 0x145c5cac7750a8d 0x2e660768276972f 0x2ac0724b9b852a)))) (q (q (q (w 0x2e7e2408546973b 0xae23bbc4810eed 0x2e8e1478ba18286 0x2e9652682631739) (w 0x2e9e17282e90775 0x256a207c2db081d 0x114196495b85b2 0xcb60a48b02808b)) (q (w 0x2e321fcc14d07f1 0x13541f04b03829a 0x25fe2a7897e87c3 0x1ee25c6c54b114d) (w 0x152c29747b98a92 0x2ea62ab89cc8a5f 0x2aea57cc47915f1 0x15445ab4abb8a3a))) (q (q (w 0x20be2a4882e96af 0x14a24b5c3a912d5 0x50c15e452985b2 0x255e27a8956857b) (w 0x14b25d5c54911c5 0x154c4dc4bad8a9e 0x2ebe2a983fe9373 0x218a5d8c5551385)) (q (w 0x844051486389d2 0x8462408aba8147 0x2a7a52ec47f14b9 0x144c5d54abb8a9e) (w 0x277e27389de9757 0x24fa4dcc1471371 0x13ac3324bb38a9e 0x2ed62ac87628ccb))))) (q (q (q (q (w 0x2452530c55b14c1 0x155c2a349158ab6 0x2ee627689ea976f 0x1ae000856900d5) (w 0x15a6387812d0c35 0x4125ddc173147d 0x20c2082c003000a 0x24f417c4bbd8482)) (q (w 0xd9a49ec7490812 0x6c0b64bbf8662 0x5b61298a628037 0x2f0637883570bad) (w 0x2f0e2d983570c15 0x18aa5aacb550385 0x11c25e2c5b506ae 0xa543dc447185ca))) (q (q (w 0x1640b281c6978f 0x2f2e218841c9793 0x1c8a5e6c2150475 0x206a5e7c6f105e2) (w 0x8c11e4bd182ea 0x110e238844297a7 0x8f4238c1751695 0x2f5e02689e497ab)) (q (w 0x111220fc433083d 0x18ba5ecc42b060e 0x13c0ce4bdb86aa 0x115c5efc45517bb) (w 0x1f645ee8a1a97c3 0x2f7612982c69437 0xd662e483590dc5 0x2f8e38f84330e65)))) (q (q (q (w 0x1c0258ecb1d085d 0x14da5f2c6fd0996 0xa7c3e94be787d2 0x2fae14f8b8697d3) (w 0xf425f6c7b10a6d 0x343d04bef86e2 0x2fce41483ba97e3 0x20925fac09b0509)) (q (w 0x3325fbc29f1282 0x2c4a5fcc2390052 0xf743174bfb841a 0x2b5e56b850a97fb) (w 0x20945ffc1bd0589 0x15bc2c04825853e 0x16060cb8b048adf 0x3a607580e90ac9))) (q (q (w 0x1592600c3dd1751 0x7fc5fb40b7816e 0x300e081828897ef 0x3016413875f0b05) (w 0x3ec603c1ff0511 0x1bc0e44c09832a 0x303610682829817 0x8344ce80290475)) (q (w 0x30460ff823a981f 0x2dc41fd4c138052 0x7fc12b8238982b 0x3066203862e982f) (w 0x18b260dc49d0a69 0x116c2374b5d96ba 0x2f4e0128bd2983b 0x142a60fc1ff0471)))))) (q (q (q (q (q (w 0x5cc0e44c2191ea 0x7fc60982389847 0x309e49a85fa984b 0x8ec614c09b0511) (w 0x82c1414c2b8416 0x76e0ed85b4985b 0x20ba221c4431631 0x5d411c482f8756)) (q (w 0x30c6243862a985f 0x11dc3184c338c3e 0x30de178862a986b 0xfea047c2f1011d) (w 0x2243194c39874e 0x30ee28985150c6e 0x142a61ec513096d 0x86c11d4c3f84c2))) (q (q (w 0x12a423583669883 0x5ac33c4c43894a 0x13cc4594c458dce 0x142a459c4810806) (w 0x8e2623c535093a 0xfec3854c498402 0xb12625c53b0a32 0x100c1084c47988e)) (q (w 0x313e21c8a34989b 0x311e15684dd188d 0x9e2628c4cf0a15 0x146c41a4c538a3a) (w 0x31561b182ea906b 0x311a62bc2a30a69 0x146434e4c4784c2 0x13cc38f4c598a36)))) (q (q (q (w 0x31c05c85ea98b7 0x7dc277823098bb 0x31862a9854698bf 0x46c08a804100ad) (w 0x940d181c48083 0x2ec34a4c638006 0x19ea632c5e10c46 0x317662e85df0176)) (q (w 0x319e09781330b91 0x1c82634c2ad058d 0x1952635c68902d6 0x1a41a5465591fe) (w 0x31be063823298db 0x28724afc0ed12bd 0x61c0da4c71840e 0x31d60af841c98e7))) (q (q (w 0x4c415b4c778b3a 0x304c11e4c798486 0x9dc01e81909827 0xce4239419184ea) (w 0x1e6426e87e698f7 0x31fe24386e298fb 0x135c3854c818cc2 0x151c28b851b0e1e)) (q (w 0x31f434b8c811907 0x2d445fa800e990b 0x8e411d80290446 0x1c2a643c219043e) (w 0x1bcc3db84ed09a6 0x32163638c87190a 0x121c644c0690371 0x18bc646c6e31917))))) (q (q (q (q (w 0x321416281cb191f 0x8e40b286610446 0x1c32642c21f0432 0x13bc274870b09a6) (w 0x324e24285469923 0x2bf264ac8ff0dc5 0x32663718c97818e 0x19f4330862f0de6)) (q (w 0x87c1638125190a 0x32446414c9b8446 0x326c63e8c850cfa 0x1a409581209907) (w 0x3fc31786e30c1e 0xa1464d86af0cc2 0x320c34b82190446 0x324602d81209907))) (q (q (w 0x1bca640cc811905 0x3204641c62f018e 0x1832640cc850cfa 0x1bf2642c70117ce) (w 0x1ad264dc4ef09ea 0x1ba239dc8a10e76 0x842450c4870902 0x78c1644c9d88be)) (q (w 0xb6c16c8958993f 0x328e10684c49943 0x329617884830691 0x18b2653cc5d0239) (w 0x20c43064ca980b6 0x32b61ea85889957 0x2a5a657c80f0a8d 0xf542c54cb1832e)))) (q (q (q (w 0xebc4934cb387b2 0xf661ec8cac875f 0x151a493c1890369 0x5d45ec4cad88ea) (w 0x6dc00a8170996b 0x8141424171836a 0x6440b08158996f 0x22240fb887b0032)) (q (w 0x586123856682b3 0x1e420c8c5151959 0x15dc0b84cb981ee 0x2f9441e41718ac2) (w 0x32ee38085170dfa 0x1bda65ec3550dc1 0x13cc64d8cbf8812 0x138c20486fc9983))) (q (q (w 0x37a661c6ff0ede 0x6c20e4cc58196 0x15842bb84331296 0x15de0cc81c48037) (w 0x77c0ec81dd0035 0x1b40298a9c8037 0x2bd24a5c0fd063a 0x1b440c4a9d88ea)) (q (w 0x126665e84989033 0x183265ec4311699 0x13e415b4cc787ba 0x13e42a0852c89f3) (w 0x33265f284b689f3 0x130c6608409195d 0x1be433d854f0a2e 0x3cc2ae4caf8d5a)))))))) (q (q (q (q (q (q (q (w 0x33360e5897e9997 0x1bf2667c4390a15 0x1eac4764cd190ae 0x1ab409c82910dfe) (w 0xa442a782b699a7 0x335e2698cd299ab 0x145c33d8cd1195e 0x32be0c386ad0522)) (q (w 0x336633d8c790bd5 0x32be3168caf0de5 0xeea66dc0ed0c19 0x2634230837f04c6) (w 0x2a74230c6fb199e 0x1bcc223852119a6 0x334e22382d30c5a 0x148423085451071))) (q (q (w 0x334c3ba8447030e 0x130c262840105a6 0x1a5465784470a2e 0x18b466b86f288c3) (w 0x61c66884610d2a 0x1ab414885170cf6 0x1dc437944618d2a 0xa442a787ab1073)) (q (w 0x20e2657c62d0d5a 0x18b441cc2910a9e 0x119c18c845899a3 0x2eca66bca4d19a7) (w 0x21540104cdd901e 0x33743ec840908ba 0xa442a78517195e 0x2dd2657c6f90d5a)))) (q (q (q (w 0x330401084570992 0x145c33d8caf0eea 0x1be435682910a9e 0x5bc545859c96eb) (w 0x222413b8cbb0032 0x148432386c10b56 0x7dc64d82910a2e 0x1ab437f87ab0dfa)) (q (w 0x15ec0ac4a8b8cf6 0x2fc01e85630af2 0x222413a82770032 0x191c36081f7045e) (w 0x326c37e82910a2e 0x143a0acc80f0832 0x15e6361843919ae 0x1bec2bdc4790dc1))) (q (q (w 0x90412185eb0af2 0x203c20c8a8b02b2 0x56633d86f90d5a 0x326c31686ad1766) (w 0x15e60d58b750cf6 0x2eca545c47f0dc1 0x1ab433d86f709e6 0x145c4b34b759516)) (q (w 0x32ee07383d0995f 0x1b8266bc4d3199d 0x21542858431120e 0x1bcc66b86fb08be) (w 0x904148854f0a2e 0x1ab45ba8cd10f56 0x2ecc35648558af2 0x2a2c5bac67b1936))))) (q (q (q (q (w 0x1a54230857910aa 0x15e61228cd488c3 0xf243c8819908b5 0x9e402c8a7890ab) (w 0x1e0c2f54a79823e 0x171c02e83f919a3 0x22fa66ec67b03c6 0x1742e38cdf829e)) (q (w 0xfe42f5878319c3 0x19ec076860d19ba 0x171a671c4610d2a 0x338c53c81e311ee) (w 0x18b428b86f30dc2 0x47a53cc69508c2 0x1b846718cdd19c2 0xa5430684610de6))) (q (q (w 0x29e63168a790d2a 0x21b266ecb990c19 0xfe42f54ce196e2 0x4b40998ce38c1a) (w 0x4bc0948ce299cb 0x1bca671c1e30b8e 0x29e4230862d19ca 0x134c130850c88c3)) (q (w 0x339e5b884fe94f3 0xae4674c1390de5 0x1ab4148854f0396 0x2562675c62d0d2a) (w 0x102456e820910aa 0x1b84407847f0df2 0x5942d5485588c2 0x2156675885499db)))) (q (q (q (w 0x2154545896d02b1 0x11840f985170356 0x18b434a86ad0522 0x2156061855c82b3) (w 0xc0c28484bb0851 0x10e41988367149a 0x1bea25dc8f116c2 0x13cc37b84bb14fa)) (q (w 0x153c3618bb30eea 0x12ee33d85c70522 0x25b6148854f19b1 0xbaa53ecccd0d29) (w 0xd8c1b28a4d137a 0x19c2ae49bd91e2 0x47409080f101e6 0x77c15b822b0ac2))) (q (q (w 0x26f437d897f03ba 0x1dd427986f70dc2 0x1bd436084bb195e 0x153c33d86c30c8e) (w 0x29f4230862d0522 0x1bcc35681590d2a 0x25b431686ad19d2 0x2dd431686ad0d2a)) (q (w 0x2e6a033c69502b2 0x1743c141598a2e 0x78c66f41dd8dc2 0x77c0ee85c683bf) (w 0x18341fc85eb0cf6 0x1a5423081f302b2 0x19e379862d00ce 0x77610a82130fa5)))))) (q (q (q (q (q (w 0x11940efca8b0df1 0x118650b83ea8457 0x1c0225dc55b1125 0x216a2aec0670562) (w 0x1c024b6c6ad0ab2 0x29f61f4806714e2 0x29f21d6c3ad0b15 0x157603387010aba)) (q (w 0x1bcc53ec55b0571 0x72c34a828f16eb 0x2e6e356855d0c1a 0x1104204842316a9) (w 0x98c628850d0622 0x19c380896d0faa 0x1ab434a860d051e 0x1eac3b8496d8df6))) (q (q (w 0xa3c0338701099e 0x1ab42ac86950c1a 0x29041fd4cd98de6 0x25b666c896c99bf) (w 0x60266cc3bd0989 0xcbc2534ceb804a 0xb4c526846510fe 0x133c3ea84390a1a)) (q (w 0x1b0c12087ab18a2 0xa3c0338701056e 0x1bcc2ad86950c1a 0x25b437d432f8d5a) (w 0x2e6c316855d065e 0x1bcc2ad8860865f 0x101437f455d8d5a 0x17ac33d84c9099e)))) (q (q (q (w 0x1c042ae8be70de6 0x1ab42f5824300ce 0x9b42a3455d8cf6 0x15725cdc11d12db) (w 0x257c306455d865e 0x1a5419785eb0aba 0x1be2197c62d0cf6 0x157623a8477197e)) (q (w 0x2f9e0e58b750d59 0x1c0415d89fb0f55 0x1bcc2ad828b0396 0x326c2a349fb8d5a) (w 0x33be37e851b197f 0x32124fdc9fb17cd 0x21ec15887ab09ba 0x9d40c381c302ca))) (q (q (w 0x7dc28d8c9b0e02 0x41e083867b0dfa 0x1a5243dc47d0ded 0x89a083c067020e) (w 0x123427e4be78156 0x1ab437f87ab0576 0x8ac37d84dd0a7e 0x19ec64d80670e02)) (q (w 0x1c0429b85390992 0x8ae083828b00ce 0x33bc246c55b0de5 0x33be34a867b0d5a) (w 0x33ba678ca4d0a1d 0xcbc03389fb0456 0x27ee28d82768457 0x7dc28d8b990c59))))) (q (q (q (q (w 0x1ab4147867b0dfa 0x2e661478b9899e7 0x18b4356822b0c1a 0xcbc37e81f70a36) (w 0x1ab2115c6950cf6 0x1ab267ac53f10ba 0x33de29f885b90b6 0x33dc67cc4cf16d5)) (q (w 0x33740338701020e 0x18b434a854319ea 0x216a083c22b03e6 0x41c3808cef19f2) (w 0x133c551410780ce 0x41c3068cf310b6 0x1a54033822b0e02 0x14da083c6ad091a))) (q (q (w 0x41c145885b8432 0x41e03387010456 0x7cc0fb832f0df9 0x1bca115c67b0d2a) (w 0x133c28683a107f6 0x27ec37e432f87a6 0xadc12087ab065e 0x183424680ed0d5a)) (q (w 0xcbe31686ad07d2 0x1ab4197828f15a5 0x1c0434a822b020e 0x1ab43168ce900ce) (w 0x8ae0548114820f 0x14da197c51d0df1 0x2dc4203448d899e 0x79437d89fb87f2)))) (q (q (q (w 0x1bcc67181e30b8e 0x33a623c849699bb 0x339a677c21f0a6d 0xfe416282411116) (w 0x1dd40338701055e 0x41c37986ff0aa6 0xb1412f8ca69117 0x2b3c1fe4ca7855a)) (q (w 0x18340768ca6959f 0x1c043798ce51116 0x222e083869500ce 0x3052653ccef0589) (w 0x1bcc2a98c1587a6 0x146c37e4ce78dfe 0x33d647b86e099e7 0x18b466e860d01da))) (q (q (w 0xb1c09281e30b8e 0x33761568537043e 0x222a67bc2ad0e01 0x19c380810719ba) (w 0xff2445c62d0d2a 0x1bfc2a883d319c6 0x79437d86f306c2 0x337631681e30b8e)) (q (w 0x339c156825f0589 0x41c4458cdd19ca 0x18b437980670e02 0x41c0338cf69117) (w 0x1c04513888a99bb 0x2b3a513c10700ce 0x1bec2ab83d303c6 0x18b43798ce5188e))))))) (q (q (q (q (q (q (w 0x314418887b0959f 0x23e43064ce38aea 0xb141328c5d07d2 0x1bcc6728acf19ba) (w 0x18b4083888b0d2a 0x19e0338701144e 0x1b82083c4f31925 0x8b413a488b890e)) (q (w 0x1c02567c1b5144f 0x153c3b34cdd999a 0xe045b0454f8522 0x1bdc36186fb0fbe) (w 0x339e445865e99cb 0x107421083010825 0x104e24e8a348603 0x339a20ec4091436))) (q (q (w 0x15345cb4cf780ce 0x33dc34a87010de6 0x153449f8694972f 0x26dc2954cf98e02) (w 0x6ea4dbc5170422 0x289e3808517144e 0x289c67dc0690dc1 0x33e434a80670cbe)) (q (w 0x3c46654a278cf6 0x8b40b3856104f6 0x1bd436081bb02d2 0x19ec28b865f0c8e) (w 0x33e45138cfb0526 0x1a5438080670cbe 0x1c042a6893e845b 0x28d2149c6950de6)))) (q (q (q (w 0x134419582eb087a 0x13cc66086f70042 0x61c0c686f90526 0x19ec34a86c3045a) (w 0x32fc37980670cbe 0x1bcc2a68cf7172e 0x1a5438085170cf6 0x3b441a422d8c5a)) (q (w 0x134605f88548527 0xb1a41ac4011879 0x156c3b8485584c2 0x1ab437987ab0c5a) (w 0x289e4b386f28ee3 0x2e5e33d848509e6 0x1194597843f1305 0x1b0c0e581d90df6))) (q (q (w 0x293423489829997 0x15d42f58cf9876e 0x332c15a82410486 0x147428d86f90dfa) (w 0x1a543618771172e 0x8b4033865f0cf6 0xad637986ad0ab6 0x18b25cbccf70a8d)) (q (w 0x13544a94ccb8272 0x254e0b2830705d6 0x20a41bf846b05d5 0x76437d898d16c2) (w 0x1be40c68acf0396 0x7cc3ea84c51982 0x2bba567c4cf0d86 0x1be267ec67b1982))))) (q (q (q (q (w 0x151c5678cfd15b6 0x156c67b86f70cf6 0x19c32f822d0de6 0x222c2a34acf8d2a) (w 0x2b3c56dcc9b1117 0x156c033865f0cf6 0x255437e4acf8de6 0x2b3c28e851b0df2)) (q (w 0x1a5415a86f70ee2 0x2e5a15ac6ad045a 0x1bcc35687750ab6 0x102467683068ee3) (w 0x1bec1758b570dee 0x135422e846508d2 0x1bf41f485370a72 0x147428d82690df2))) (q (q (w 0x19ec36186ff0ee2 0xa2c11680670cbe 0x1a5415a828f0c1a 0xfa424647718d5a) (w 0xa2c379855b15b6 0x1bf2567c28f0c1a 0x2b3c28d8c85099e 0xad4145828f0ee2)) (q (w 0x197c33d86950d5a 0xad6116852100ce 0x2e5a3b8c8e71121 0x1bcc37f85530eea) (w 0x2b6e1f08c54959f 0x11942538c85942e 0x73c37d85c719db 0x73e0e586c303a2)))) (q (q (q (w 0x206a0e8c0610c59 0x7d40ea86fb08ca 0x4c0e581cf03a2 0x1bd436081bb036a) (w 0x4e0b584190c8e 0x1bec156846514e5 0x4c11941d58866 0x4e37e86f902d6)) (q (w 0x73c0fa80650c59 0x1b040dd81b503a2 0x1bfc12386470dea 0x1bf4137801302d6) (w 0x150c28e851b0df2 0x19c32f822d0eea 0x8ba009c67b0d2a 0x197c33d816b0eea))) (q (q (w 0x4e567801300ce 0x73c0e8c16118ed 0x1be432386f5036a 0x7420e7c16b0dfa) (w 0x75400981cf0312 0x19ec32386f502d6 0xad411680670cbe 0x1be42a187750dfe)) (q (w 0x2b3c28d86fd0a3a 0x33ec32f40138d2a 0x1bec47786e08313 0x61c53b8877062a) (w 0x10242a186f30376 0x146c37e851d0df2 0x624116865f039f 0x1a5400986f70c5a)))))) (q (q (q (q (q (w 0x240c4a98067159e 0x1bf400986f70812 0x2b3c28e851b0df2 0x4e11686950d86) (w 0x155c23d83510cf5 0x8420e8cc470df6 0xab459881f588ba 0x91e37c87d50802)) (q (w 0x1be4137c18d15cd 0x197c34a822d12aa 0x1bdc4aa824700ce 0x8b437982b503a2) (w 0x4c34a80670cbe 0x197c23d867b197e 0x311c37d855700ce 0x1bcc15a822d0026))) (q (q (w 0x194030856283a3 0x9845e58c5080cb 0x255420086f702d6 0x146c37c86fd15de) (w 0x11ec0e885410a3a 0x1a540098c470df6 0x8b4033865f0cf6 0x6a44934013856a)) (q (w 0x111c0ea8c748353 0x318437f41d18956 0x75624284f30de6 0x7546238bb70df5) (w 0x13cc15a86f3045a 0x19c32f867b090a 0xbac26a853683ab 0x2cdc24642478f62)))) (q (q (q (w 0x4c14589551662 0x2b3c15a822d188e 0x2e5a0eac1d50dee 0x2b3c62386fb0aae) (w 0xd4637982b5045a 0x19ec1a881d51935 0x5842ce81d083ab 0x1bd40b581a9045e)) (q (w 0x1bf437c867b0c8e 0x594183824682c3 0x240c3168189039e 0x1b0c0b086f70812) (w 0xad411680670cbe 0x9a42a085430516 0x1bf428e86f90026 0x19e34a81d50a36))) (q (q (w 0x1bfc1308ce30919 0x75428d86fd00ce 0x1b0c15a80130516 0x129a009c22d0d2a) (w 0x3174316406788ca 0x1c0441c869482c3 0x2c720e7c62d0353 0x2b0c37c80cb0812)) (q (w 0x1b84407847f02ea 0x13e42a341d18026 0x13c02587f683ab 0x2c7407e84bf07a2) (w 0x2b0c61780cb1582 0x1834657876f02ea 0x7440ea83d307ba 0xa4428b855b0d86))))) (q (q (q (q (w 0x93c2f582410d2a 0x18b409c80130dfe 0xf6454741d18de6 0x8be101823a83ab) (w 0x1b8403481210166 0x18b409c81d10cbe 0x73c12087010de6 0x138c65741d18026)) (q (w 0x7cc41a8b1c848f 0x5d45618c2f0196 0x1bf42718013101e 0x1bcc1238ce70dfe) (w 0x2f9437e86ff0d2a 0x90412785eb03a2 0x73e38086ff039e 0x10fc175836f1285))) (q (q (w 0x1b0c25384a908ce 0x91e52c876083a3 0x4c0e88269869a 0x1c042ad897f0396) (w 0x73c34a86f30272 0x1f14281898883a3 0xb4c13480130952 0x7442448ce50832)) (q (w 0x1c042ad897f0396 0x4c34a86f30272 0x6a60e781a90482 0x74616e85950765) (w 0x156c0e782470025 0x6a437d83550272 0x6a631686e10de6 0x91e2ad82911511)))) (q (q (q (w 0x264a134c13912fd 0x156c3b342b586c6 0x1a5438082910de6 0xd46101896885bb) (w 0x2a421d9ccdd0d29 0x9046728419101e 0x1bcc2ad83b3056e 0x73c34a87010522)) (q (w 0x13e624481a90dfa 0x1a54380829116e9 0x20d65be8b468b2b 0x2a4437b883982ea) (w 0x4c34a86c30af6 0x156c16e85950396 0x197c0d486fd0de6 0x1ab227cc4f90df6))) (q (q (w 0x121454843b38766 0x156c1d982dd19ca 0x1bf40e786950de6 0x2a2435684f90352) (w 0x1c0414886f30ab6 0x6a635684f90d2a 0x2d2a0e7c81f173d 0x332c0d442dd8432)) (q (w 0x18320d4c6f30d5a 0xa3c0e5853908c2 0x119415b82bb0516 0x1bcc2ad86950d86) (w 0x29ca1d9c1df0482 0x2d1a230c4650516 0xae227ccbd10efe 0x6f443b446188c2)))))))))) (q (q (w 0x8646178239081a 0x11845ba828b0a6a 0x1b0c23284f90396 0x118600986f30ab6) (w 0x8542078c1b0f0d 0x20e411c82030432 0x1be423e86f702ea 0x4c36183b308c2)) (w 0x767 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(9,12483739734),(13,164716273994856706980209827997576545574946),(16,9187577560622870315190),(22,119309226336310),(32,66498447197151379519078544),(34,13624279181),(50,122406174417886809864421391),(51,1139543212648169648),(53,1582191371073917348503010435743750),(68,133606435250206),(71,160632220916942988455256372266252223660066),(81,1099011912359174291),(82,138546719973406),(91,1012654900665982928595003260938),(116,123615100178952994481725446),(130,102265051635847),(131,576527829425381423),(139,1425454),(164,9664208929),(172,562982392370028573),(174,34458075451054093767082002),(175,194621209395299),(176,100065759379479),(177,1819509227992186914),(182,139101174423728),(183,194620672491619),(184,18278953995426495849550566622847369250),(191,9187564044322335940742),(196,95663283232783),(199,264949393987743655112111964166),(200,576529479699931243),(201,10994736881380184383498),(212,138551351525462),(231,8928800659505117192239),(232,2434136767347830231678982132613144),(234,20771215915288153484462613427749511202),(237,648580472037040158),(238,132504104624303),(239,15704383574),(250,1067411942136045615),(253,8523265060698026549423),(254,1378164162030886930),(264,486447590205251631),(277,66497856775238581778325651),(278,138550948839510),(279,133603012305046),(291,37783101264002722010882080),(296,297135834677153674679864803352),(308,4612122903329330561055),(311,6604483876370457780271),(329,4243021385370123362333),(332,123617277192009961460531234),(346,1085484072456175761),(350,563003285641371677),(361,15705358563),(366,1121528264047132851),(378,72846525446946367144100034),(379,15436677319),(380,13423403142),(381,133603280773290),(384,7301964598591474088643648282755110),(387,127008761258150),(388,4722929493302045007927),(390,136903694885065),(395,1486246156249423882),(399,128656552321162),(405,129207784546474),(406,12886081569),(407,128651115544635),(424,1094501165637755054),(428,79172421288017),(437,102816351076506),(438,1522279351851835410),(442,133055135768722),(448,623997044324500793411344203952),(449,133605831123122),(470,1010195645752699359689353789506),(471,4722911471756173189152),(473,5132063720828001774642795727298592),(481,4722875442959758254112),(487,138550948356126),(492,122408351372412926619615298),(496,139104530301141),(501,1139532215182966941),(503,12550750362),(507,106115489857689),(508,12953297049),(514,544999333096251417),(515,508960090112655377),(517,136903694917816),(518,16242229475),(519,16242262243),(520,124804368777350),(521,72846525428928117055299758),(522,13429788193594314162220),(523,1675405039932162132),(526,601711705544336743432958910638),(527,299617156988200271334299263014),(530,1094478076094660755),(538,7301984406539018407394448899768392),(539,4464621031976145264719),(545,76171477306280015973630128),(561,436896998114123801),(568,75264635363083714307678375),(582,1139547611231649980),(585,139104597409977),(588,38689795687281932074926128),(589,139104932995102),(591,130307833077937),(602,35667628734704399327617046),(605,851233660249440288),(606,76473524199153047258488986),(614,396364600662482975),(616,117570471175457090184601610),(620,106115556663326),(643,702614872546091038),(655,15053101678128404447290),(658,75264192600716640590872729),(660,9335174031211086110920),(663,563012083009683516),(679,833234654902837280),(686,1094499511604994134),(687,806209208176656406),(688,1747451633954258978),(689,14942159955973048975366),(690,15089733908562725388294),(691,1842027226129039394),(692,1134992876326101023),(694,1769969632091111458),(695,1427696060410953762),(696,14905527725538728034362),(697,3187043),(698,1139547611231617208),(699,1058442681200525451),(700,4612230989720387510304),(701,7584211030),(702,3186995),(703,783706608773414958),(704,8670843516337842946223),(705,80273610948638),(706,2028448957264014187361744988487686),(707,3318109),(708,14942313105852063088706),(709,15052993570294320398402),(710,136905573990553),(712,19608425380136932850978873927885439042),(715,1035908187906162790),(716,1089951383434608754),(717,1080944184179867760),(721,702641815480746012),(723,1116972981198831736),(724,1053922586415644778),(725,544971292731129894),(726,391845605254864921),(727,436892596644823057),(732,76473745654662473696542925),(750,136904768463032),(772,4464621029226963206169),(810,56221470655545737980010554),(813,8375353294700285845542),(817,9335174027360312295618),(818,70376462573671),(819,1012661248707141040763291541518),(820,4722875442960026304529),(822,8855306453475109748880),(924,783705507583754289),(925,8855301942176215605295),(926,508960089509019718),(927,15435964527),(928,121510599205058),(929,1139547061341741273),(930,1085497266327126161),(931,35667370426252419142180911),(932,1094503917638443206),(933,74962367014719950362837190),(934,436897547735801887),(935,1080943081916342302),(936,436896997308817433),(937,15839617219),(938,100615380738099),(939,106115221422237),(940,1058448728514674830),(941,4058747597217511890986),(942,102814672461867),(943,828762948495417479),(944,136905506881719),(945,4722875425365424463904),(946,1058439924568932382),(947,833236304170287136),(948,1085463728873414798),(949,15436030071),(950,131956831281259),(951,16644882551),(952,1085497268072161446),(953,136351656632407),(954,16644489335),(955,481917598943272974),(956,134705946517679),(957,4722911471756710117408),(958,8965991420966902775942),(960,247715573772001294),(961,436879402505281550),(962,1139543212648366288),(964,1139547611231568050),(965,1139543212648317130),(966,851266649557827642),(967,1121530463808848073),(968,80273610948694),(969,106663165255814),(970,851266649558089786),(971,105565599572026),(972,16913006721),(973,1134987379708313724),(974,864771402066083904),(975,80273610948704),(976,837749804301860922),(977,138555109113975),(978,105565331054656),(979,12214788126),(980,819735405792378934),(981,1116998272918667321),(982,1135007169977966679),(983,1040432131183337622),(984,139103053611202),(985,136351656386614),(986,1116998272918749241),(987,16643973216),(988,563016481593065532),(989,14315123807345938333762),(990,136351925067834),(991,16643973150),(992,136351656632350),(993,16107036702),(994,136905506881720),(995,103366643826827),(996,1062978718233223343),(997,1117025761380720704),(998,1116998272918937664),(999,136351656632416),(1000,133053792837696),(1001,1085473625686343855),(1002,1139547611231699122),(1003,594257162760989823868848177176),(1004,1094504467595583658),(1005,9298280537558256320614),(1006,1139547611231748312),(1007,1121524407836917846),(1008,16913465473),(1009,16644055070),(1010,16644055153),(1011,16644571265),(1012,136351656714294),(1013,1058449279075868826),(1014,1080925485367738382),(1015,563014832325771329),(1016,4058644022671345631246),(1017,131957099716638),(1018,1044962120432017583),(1019,1040432130981970062),(1020,15435948062),(1021,15704383518),(1022,1135007723424800798),(1023,1134992872366907451),(1024,576529479699947630),(1025,8929061886975671803965),(1026,15089945614032249954338),(1027,105564794118208),(1028,15503745190),(1029,136904834932766),(1030,7084081197443707306006),(1031,15435948118),(1032,80273610948686),(1033,1053905541636317280),(1034,7563885732483294199948),(1035,136354877939814),(1036,842269899086766219),(1037,1117025214578606256),(1038,131957099716711),(1039,16241320039),(1040,1035930179346415643),(1041,16644964481),(1042,7121285486749557317799),(1043,842274297670213779),(1044,132505715417264),(1045,136351119515694),(1046,128654538301536),(1047,4612231017210057261081),(1048,562985691307573277),(1049,38690090871222504845148185),(1050,7158165463547868733606),(1051,6494024117452704669832),(1052,8523269561548874842287),(1053,1139516821147631786),(1054,36876591452328370553446455),(1055,797197610338566158),(1056,12550873242),(1057,38690238463185095320100893),(1058,6567734513308464062525),(1059,4058765613814977445902),(1060,8633918497494601515146),(1061,1094477526070509718),(1062,43525498965730549813264398),(1063,8596759265629327753272),(1064,1135043453391888414),(1065,6161744005855072501830),(1066,136902151209120),(1067,4501523500931586908202),(1068,4464643538426188316697),(1069,139102986404019),(1070,797207507151323168),(1071,806209208243904534),(1072,851250702679736352),(1073,69823804902845401987997718),(1074,797207507151290400),(1075,1116976274834137143),(1076,9150422825756194070571),(1077,1139516821147566234),(1078,38690090871222504912248857),(1079,4058747597217444741134),(1080,1085497266260017296),(1081,129207784038539),(1082,4722911454162376327200),(1083,1139543212648317098),(1084,4722659249284775673885),(1085,126451287154774),(1086,139104597278781),(1087,1139544862318485724),(1088,864757652734271518),(1089,1116999922856960055),(1090,4058747597217511890958),(1091,4353683833214512390169),(1092,4353949547791953354774),(1093,576527830432268335),(1094,16980476124),(1095,134706416476306),(1096,1085497268072218825),(1097,851250702679670816),(1098,1135040155125456974),(1099,56523849801498870239658016),(1100,1139544860908855483),(1101,1139547609688088764),(1102,1080959577744744497),(1103,38690090871215907775381529),(1104,15704383535),(1105,4058765613815044628518),(1106,9150449786876590481433),(1107,4722929494952654798896),(1108,995414828352340162),(1109,995365892903272480),(1110,977397681063780546),(1111,995411529817456834),(1112,16712007896),(1113,4243233079294842822703),(1114,70424282919606135317520431),(1115,38690090848701209583083568),(1116,1121523865061171353),(1117,1058442130840731787),(1118,684627416971264024),(1119,12953452704),(1120,1094477526070542490),(1121,9039481125597648486460),(1122,139104060407869),(1123,9335137998014409965762),(1124,1139547611231781084),(1125,1121502422369714342),(1126,1135039063265132714),(1127,132506923581645),(1128,4722659249284238802973),(1129,553978492321464352),(1130,4538335941879778246681),(1131,139100771729562),(1132,1139543212648243401),(1133,85214298890262),(1134,391830761847865369),(1135,1094498968359362743),(1136,101167351906451),(1137,576527830633832558),(1138,563017031550353505),(1139,127007620407462),(1140,3209999198797743497241),(1141,136905573990589),(1142,544971293066723360),(1143,508960089509019662),(1144,1121528813870252208),(1145,869298094524833945),(1146,16443203754),(1147,355801964828901393),(1148,265729972281516054),(1149,576527829895405623),(1150,5756068777307792465944),(1151,576527830432210991),(1152,576527830633791591),(1153,139103993348301),(1154,1099011914909311159),(1155,508966138500882511),(1156,129207784259723),(1157,8560117965864955469854),(1158,1094478076094898330),(1159,78617229123606),(1160,1121502422705299616),(1161,355801964828868625),(1162,616566985867583820107105140768),(1163,105557411618831),(1164,869297544769020057),(1165,1094503914618151051),(1166,4353827965996116664351),(1167,436896994691334169),(1168,391843406298734618),(1169,61057026490673648194666635),(1170,8966176068551893532811),(1172,869297544366366874),(1173,4722803380417313636369),(1174,995365892903338016),(1175,846779545692643467),(1176,103366643826845),(1177,4353895520541424082966),(1178,4722929486155286315037),(1179,576527830432407631),(1180,136904701575369),(1181,698105773145972761),(1182,1094503917638443208),(1183,576529479699906619),(1184,8633923006042299809963),(1185,136905506832567),(1186,9298240006267967471818),(1187,1139516820946133145),(1188,128654538793115),(1189,1058442130236776587),(1190,106114684551321),(1191,725149915261141080),(1192,1040432681274515591),(1194,1139547611231772903),(1195,4722911482202070376473),(1196,16309305554),(1197,116009685147786),(1198,128655075172406),(1199,265742616665235481),(1200,109413756493959),(1201,38689795687284131098124336),(1202,576529479699882063),(1203,549504033108009025),(1204,1035929081647349934),(1205,4353868498392762802201),(1206,4722897968102908583963),(1207,133606435250386),(1208,544999334170386520),(1209,4353895520541424107599),(1210,977351494393888800),(1211,563017031550378094),(1212,977345996164579398),(1213,896281202939060246),(1214,4722803382616940863517),(1215,562985691509030944),(1216,1121502421899804825),(1217,9335174031210750476482),(1218,75264524642109967362801817),(1219,8523413676186859257991),(1221,136905506963639),(1222,1121530463808970968),(1223,1139547611298758872),(1224,1044962122311205058),(1226,9150666051479267770566),(1227,136905506832571),(1228,4353900032388126924879),(1229,83015275634702),(1230,1094477526137757862),(1231,1121528814205984976),(1232,102816283967515),(1233,544971293066526745),(1234,436884901674221593),(1235,101167352135815),(1236,1121530462130938039),(1237,4353827965996921970719),(1238,9150422813659485626426),(1239,4353823445353052389407),(1240,576527830432440399),(1241,9335137998015349522633),(1242,576527830633791575),(1243,4929066279031579908531194784342063),(1244,544988885588344857),(1245,1012661248707141040763291418634),(1246,616567590700032047328494035089),(1247,139104597278905),(1248,4722929468560415916061),(1249,72846488431803294284185632),(1250,576527830633791543),(1251,391848903789723673),(1252,8597223194669492920498),(1253,75264635322574957228515506),(1254,4722875442960026689568),(1255,4722929486154749444125),(1256,1139540462862344379),(1257,391843406298734606),(1258,576525630872313915),(1259,576529479699906667),(1260,851246854389039136),(1261,576527830231138359),(1262,139104395952333),(1263,544983389170819097),(1264,576527830432489551),(1265,139104932921527),(1266,7158129430352400441490),(1267,1117019160016011374),(1268,139104932790456),(1269,576525631207882859),(1270,136905372664009),(1271,576525631207882811),(1272,8855306451275415290000),(1273,9187564043226314383554),(1274,391830761847857166),(1275,576527830231138391),(1276,139104597278907),(1277,74960521966446731132665873),(1278,698105774689484831),(1279,9187564043226314244290),(1280,83015275634714),(1281,103366643630131),(1282,121509458231453),(1283,436899747295928349),(1284,9335115460773275992221),(1285,1085494518957547718),(1286,134702792401050),(1287,1085473625417711761),(1288,1085473625686147217),(1289,1062978718233125003),(1290,132506990485703),(1291,132506990485680),(1292,846779546028163211),(1293,8966180598543021457582),(1294,139104530219186),(1295,9150404786069051392087),(1296,8295777898883607280199393268129810),(1297,139104932823227),(1298,136903694917815),(1299,549504033107918913),(1300,130307833028746),(1301,139104396075228),(1302,139104060244162),(1303,995407130697097394),(1304,106115489833113),(1305,126456051916854),(1306,1044962122311057582),(1307,8744815161660094955674),(1308,133605830836371),(1309,6715317473098133643318),(1310,1139544862318362829),(1311,12282282134),(1312,136905573728345),(1313,85214298890254),(1314,977334450822586399),(1315,136905372786904),(1316,103366643867802),(1317,1044962122311344322),(1318,1121515617918664857),(1319,1121523862913605782),(1320,102816619405466),(1321,977334451627892768),(1322,14564253847),(1323,9150404751430072582169),(1324,977351494393790496),(1325,139104932954300),(1326,4612194984016132972623),(1327,132506788487198),(1328,5050916748228279694518374927654944),(1329,139101174431920),(1330,136905507012792),(1331,136902151209136),(1332,1058448728716075162),(1333,873792346357121158),(1334,139104932921560),(1335,76473745668182069678317762),(1336,139104530170044),(1337,139104530301116),(1338,4722911471756239962137),(1339,1094503917571096746),(1340,136905506881729),(1341,4722803379867624931353),(1342,436884902009765920),(1343,837769594638655542),(1344,1053942376752439350),(1345,8892150395978708860944),(1346,52896777140706607834300448),(1347,355810211233259546),(1348,4722875425365692899360),(1349,7449960534),(1350,14315123796898765725730),(1351,14905419607257471377442),(1352,576523981604839483),(1353,55010847595846043085045777),(1354,11031450212346624032774),(1355,139100771664029),(1356,78617229123610),(1357,792729752825897095),(1358,563014832191529019),(1359,38690238206452975504982033),(1360,1094503917571219669),(1361,139104597278899),(1362,8633913992245169733770),(1363,1085463728604979342),(1364,9150404799260976144438),(1365,1049458024417689794),(1366,8966176092743431454914),(1367,73450582312183234219262006),(1368,1121523865061171383),(1369,136905506963643),(1370,103366643761299),(1371,824257146489102432),(1372,702614870398582801),(1373,4611978784841914384401),(1374,752161614132011022),(1375,8596759261230744076336),(1376,873796744135131270),(1377,1040432681274695830),(1378,752166012648308758),(1379,8523413684433464967302),(1380,1053944573828915243),(1381,8670987639222433071242),(1382,139103052611612),(1384,614076294640081469416294187040),(1385,139103052677148),(1386,6862837375892594237487),(1387,616567890828094211286629187632),(1388,4058639506978097119249),(1389,626471111014337615773772038289),(1390,1040455770549117063),(1391,4169459592354651783182),(1392,9335174027362258616537),(1393,8892308041209067618480),(1394,4612230989720185995293),(1396,9335174031210079281335),(1397,1121528814205796553),(1398,8929021365024385925136),(1399,1139547611231772898),(1400,139104597205180),(1401,136905574121651),(1402,563014832191553595),(1403,9664061455),(1404,4722875446807444717585),(1405,9187577558973468688568),(1406,355810211233259542),(1407,508960090113040416),(1408,396364601467789343),(1409,1121502422637977753),(1410,7158183480145401471146),(1411,102265051004955),(1412,1080966175620202523),(1413,702614322387607579),(1414,8855274910680431263771),(1415,824256600088977543),(1416,6715123808968777523254),(1417,133605830893746),(1418,7158178970498392998043),(1419,138554371817681),(1420,1135039612953886896),(1421,4722803382616336891921),(1422,127008760971398),(1423,1094503917571063974),(1424,1035933472713662528),(1425,1094503917638443174),(1426,12550873258),(1427,38690090776630969214697489),(1428,131947905556497),(1429,4169459600052776476686),(1430,38690238350579157690458129),(1431,1139543212648366256),(1432,1139547611231781052),(1433,8486321976872633163830),(1434,106115422945440),(1436,76473561182700542774075563),(1437,9335133471323024908448),(1438,139100771729578),(1439,1058470170803527855),(1440,134156727500947),(1441,1139544862251368636),(1442,96768768532615),(1444,1139540461520175292),(1445,1121530463741853880),(1446,4722875446807511826479),(1447,117112015749264),(1448,16443203723),(1449,101715094200350),(1450,1053944579198673062),(1451,4464621031976145002543),(1452,1139516821147680944),(1453,553996086386753568),(1454,544988886594748446),(1455,436884901741330464),(1456,1121528814205984944),(1457,1139544861982654658),(1458,1139532212565377168),(1459,139104932954299),(1460,9335174030111037694146),(1461,139104597278877),(1462,1139544862318485692),(1463,1094503917571219657),(1464,16644243545),(1465,83569393999950),(1467,134702523932838),(1468,1053925882802675799),(1469,1089954680358510679),(1470,96768768655499),(1471,130301792723082),(1472,76472675504782428916056208),(1473,129208119345182),(1474,129200267509790),(1475,106115490046128),(1476,127555698098265),(1477,58639839069350577686372486),(1478,563012083009585200),(1479,6715317436811363737627),(1480,1121531011081502914),(1481,576527280475324475),(1482,1116992771736944750),(1484,4501298320399858393117),(1485,316948317427294430165941346326),(1486,7969822190145430036616),(1487,576527830432440367),(1488,4722803367771654979613),(1489,4722803367771587870749),(1490,75263159416379038799962248),(1491,14564303000),(1492,508960090381475872),(1493,68727597850734),(1494,4612235521359776063548),(1495,544988887132012576),(1496,72846488431799445993488416),(1497,563014831989858363),(1498,508942495779250208),(1499,549504033309442145),(1500,576523981604872279),(1501,100617059221639),(1502,833234654902616093),(1503,130306155282576),(1504,1134986279256858705),(1505,702640713217220636),(1506,79171347423262),(1507,4612231017210392829981),(1508,96768767614991),(1509,8596714223584733315110),(1510,103916198355094),(1511,1135033558256771143),(1513,101167351849095),(1514,75264635363083714307678358),(1515,7158129430351393734795),(1516,1117024664487215270),(1517,62127843434526),(1518,106115490046112),(1519,8707921672960638042283),(1520,1062978719843827886),(1521,9150675058121249792105),(1522,1135040155125456982),(1523,9002857885867223261337),(1524,1085473625619234991),(1525,106115422937264),(1526,1139544859566686396),(1527,990909029567119507),(1528,878304191180750906),(1529,1085486821436424344),(1530,846779546229465235),(1531,1053948428227633326),(1532,6789226075723660451986),(1533,1094498966815842487),(1534,68725718106141),(1535,7121289990348647784615),(1536,4612194978516896579613),(1537,102816283967627),(1538,56524071293057988377526302),(1539,102816619511962),(1540,842273747377561739),(1541,788223404419457159),(1542,1094478076094898346),(1543,1094477526137757831),(1544,102816686727318),(1545,842274297670189191),(1546,9150580439649060921376),(1547,136901748514982),(1548,508955138552217617),(1550,8855504632750777385130),(1551,102816686727334),(1552,1121523863114940586),(1553,824254950485901447),(1554,102816686727303),(1555,47152829894456693099855902),(1556,842270998262898835),(1557,842274297670353043),(1558,846779546565165203),(1559,1040432681274720431),(1560,7449468958),(1561,11677851678),(1562,126451421405214),(1563,56630687883294),(1564,4722911471757045719072),(1565,127001982623774),(1566,4612217506962810355762),(1567,136905574121665),(1568,103916131205270),(1569,9335137996364001443984),(1570,1035927975088218151),(1571,139104932995265),(1572,101167352037523),(1573,8928778133259636375584),(1574,4243237584543737667631),(1575,9187564043226314096814),(1576,1139547611231748280),(1577,481918149437243418),(1578,8892285521561394888849),(1579,1139544861982597307),(1580,128655343706227),(1581,1089997561647743031),(1582,100065758928919),(1583,517946396499173398),(1584,549505682912428129),(1585,8633913992795529732231),(1586,102264782405655),(1587,79167052046361),(1588,139101174431904),(1589,9150620988537844391975),(1590,4058639521273291857951),(1591,4353823445353052291103),(1592,139104530219195),(1593,770176012641493030),(1596,4722659249834464370713),(1597,138554573168781),(1598,16443244673),(1599,7449870383),(1600,16443097184),(1601,6442901527),(1602,626471111014337615773369237649),(1603,134703195054263),(1604,4058639506978097119263),(1605,355810761995763743),(1606,432371955661062175),(1607,52779779743782),(1608,211686776753012753),(1609,576527830432407599),(1610,576527830432350255),(1611,3210089283435748392991),(1612,3542166705559539286047),(1613,16241319991),(1614,4612194984015730008111),(1615,869298093920878737),(1616,1990851),(1617,1099011913835569335),(1618,463918595744325646),(1619,1139531664957341872),(1620,47282154250255),(1621,5755947148234163945504),(1622,576527830432489579),(1623,4612217503663067242555),(1624,1139539910891790493),(1625,123315045737123898500644930),(1626,9150666051479267631279),(1627,103366643630227),(1628,6899789433930282745942),(1629,120960373571611),(1630,8596759261228730548271),(1632,1058470714988478519),(1633,1117021915438833750),(1634,65288783485255803557019783),(1635,702630267856855126),(1636,5111766419975937212687770565918770),(1637,53332085841953),(1638,797205857883873312),(1639,1121530463808970936),(1640,5608247094854249865230),(1641,132506923409578),(1642,562985691509096480),(1643,1121529914053157048),(1644,134156727853234),(1645,702608824829468699),(1647,75264635110851343077310496),(1648,614064203389605455562132611097),(1652,4722875449006535335984),(1653,126456052375695),(1654,76473524293741833975365777),(1655,139102986404025),(1656,9187523495984113320089),(1657,133049162055739),(1658,387327162220494865),(1660,76473745663677919288377497),(1661,47282154364943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1194230c21f0925 0x86c57884c48927 0x1bf227cc21f0426 0x147427c859591c6) (w 0x156c34a84930df2 0x124e1d986ff0de6 0x13e610184d719b1 0x1bf4271851b18c1)) (q (w 0x1bcc34a8a2b09f2 0xb4a3bfc6ff0026 0x1e1e1018a1d185e 0x1e1c37e84e3144d) (w 0x124c3bf86f90a3a 0xecc37f80130d2a 0x285c5a443b38df6 0x6a41d986ac8927))) (q (q (w 0x1dfe12b80128767 0xfac1d08a070c19 0x28ac21f850d07a6 0x4c36189e309ba) (w 0x254e4678662924f 0x249a4c4ca010475 0x207c2a349278efe 0x11f4169898b1327)) (q (w 0x156c4f187df0872 0x1be428e80130df6 0x20a42944acf8d2a 0x2b9e26785750982) (w 0xecc37d8927159d 0xece0d486ad0de6 0x86c12a8c150a6d 0x1bcc2ad8013043e)))) (q (q (q (w 0x2b3e27186fc924f 0x2bc637f876f18c1 0x279a59bc0c90f21 0x1a5428e8b478ab6) (w 0x249c3564b7588ea 0x156c24c49278352 0x20142ce44998866 0x2bc428d801b02be)) (q (w 0x1bd437b876f0932 0x4c11486950c8e 0x289a00dc4470dfe 0x102466186fd0a36) (w 0x1a542bd801b196a 0x1224009865f0de6 0x57e5ba86f28037 0x122465a8787081d))) (q (q (w 0x6c37c815f0026 0xecc0d486ad124e 0xc441f5401b8cbe 0x57e2ba8c51091a) (w 0x1dfc24484dd1695 0x15ee21e8bec8933 0x30bc4f184dd042a 0x4c361877f0932)) (q (w 0x167654886fc8933 0x1dfe4f184dd15f5 0x197c1d984990035 0x224c29a401b8352) (w 0x21da1d9c55b09ae 0x72c1d9840d17be 0x1ab40d586f31036 0xece00d81a908ca))))) (q (q (q (q (w 0x2b4a24cc4bb0de5 0x28723c3c5391746 0x249e20488058406 0x286a50ec3651121) (w 0x2cc0704a1b88ca 0x1bcc2ad888a944f 0x286c37e84e30a36 0x1bfc0d586950766)) (q (w 0xece35681a90036 0x1ab424cc1d90931 0x156c3c34a918036 0x11745ab47878de6) (w 0x1a540ec8a910f0e 0x6a437d86ff0dee 0x1e1e1d9801b0d5a 0x1bf2548c9270025))) (q (q (w 0x11ec3c38a911726 0x156c34a83b30df6 0x6c0d486ad0de6 0x2d1c37943b38dfe) (w 0x1be424086950a3a 0x12ec0fa85348f0f 0x1a5426b88050802 0xc9420a41f58026)) (q (w 0x1bca192c2110896 0x1bcc2ad859503ea 0x1a54240851d0dfe 0x9e4077815c83eb) (w 0x1bd4158860d04ea 0x63428e80130452 0x12a2077c4ab0d2a 0x22ba0aec43b06ca)))) (q (q (q (w 0x131429a853708d6 0x1b0c10184d701de 0xbaa077c15d0026 0x14e429b846b09aa) (w 0xa2c147860d07d6 0x57434a80ef0d86 0x74c0e685c70b2a 0x156c0fa81cb03ae)) (q (w 0x120428e86ff0de6 0x3be3c386950df2 0x5c20fac92d0a71 0xaea0b8c18d0902) (w 0xa340ec8171049a 0x1bec2ad84191512 0x1a5400982290dfe 0x1e1c07786f50c8e))) (q (q (w 0x1bcc35683b30df2 0x2cc2077c01b0352 0x1674232855b1126 0x5c637b855b0d2a) (w 0x285c2e383630cc5 0x5c40e581d700ce 0x1bdc24286c308ca 0x1b0c12b815e82e3)) (q (w 0xa3c306899304eb 0x121400982b90516 0x2b9a1d9c6950a3a 0x1a5428e81cf0ece) (w 0xc920e7c3b30396 0x9d42d086fd0806 0xa2c147860d0ace 0xecc0e981cd039e)))))) (q (q (q (q (q (w 0x1be4169851d031a 0x1bd437b848502e2 0x156c00986950c8e 0x278a0b8c4890a42) (w 0x4c37981710872 0x5c424c86fa82e3 0x6a400d86ad01de 0x18340af859c839f)) (q (w 0x1b0c12b8a7d051e 0x4c379855b0d2a 0x1bec0ec847b0dee 0xc14216427582e2) (w 0xbac1f5889a864b 0x296c23489e3087a 0x1b0c15c828f0c1a 0x1bcc2ad80130d2a))) (q (q (w 0x1bec0ec81cf04ea 0x1ab40d480ef02e2 0x76425d41cf8036 0xece26e8b4284eb) (w 0x1bcc0b886fb04ea 0x1ab400d80ef039e 0x10cc5a6401b8352 0x5c650e8a0881df)) (q (w 0x97421e83b70a1d 0x1bcc665801a8353 0x86c11c401b8d5a 0x83c51c41cf842a) (w 0xfae02f81b684eb 0x6a1c0c3810949 0x6c3ab801304a6 0x10e40f28968882b)))) (q (q (q (w 0x2594377444b84b6 0x1c6a24cc7290e6e 0xada25dc76d103a 0x1aec3458595848a) (w 0x1c9c23f86ec8b3b 0xe9c58d86ee8b43 0x13b4399466387f6 0x1744e9476d89ce)) (q (w 0x225c0f985aa8f0f 0x16ae0e38165048a 0x16ac40ec92b0d55 0x65c3b984991526) (w 0x5dc3904499838a 0x3fc24c45ab88fa 0x157a44dc1250933 0x16ac2d348af82ca))) (q (q (w 0x22bc14280f70a8e 0x1ca40638515054a 0xe9c3d987370c72 0x7140cb81951136) (w 0x5543b98799038e 0x19e44e9862a81ef 0x1643cc83ff06ae 0x226e4e986388b57)) (q (w 0x2dfc08c48af8d12 0xe9c44d87b29327 0x49407b80590b56 0x28260eb88749137) (w 0x287650489d30c49 0x1d7615c875d036d 0x189251cc7991525 0x287650e805b1412))))) (q (q (q (q (w 0x22ba51cc7991472 0x28e651c863900b6 0x18e4548c05b13a5 0x45c51c83a70f66) (w 0x207244dc1251136 0x20760e58a9310ea 0x22bc549c05d0ddd 0x274a40ec81d0c72)) (q (w 0xe9c3d986391526 0x1e64092889b103a 0x2b4e0598c109137 0x24ac3154ae78242) (w 0x1746024ae795ce 0x7140b981951022 0x16457b8117038e 0x20d2573c82715ce))) (q (q (w 0x2b9a41ac00702e6 0x6544974ae78f32 0xd5c6048810925f 0x2bc63af882707fe) (w 0x2eba57dc893125d 0x2bc40f54b4786ae 0x169a573c79915ce 0xae2578c8351812)) (q (w 0xd241c885470a4e 0x1bbc1ab848707fa 0x2bc408b81d700b6 0x169a578c3a70c72) (w 0x72c413875f15f6 0x1ae439b8af103d6 0x226c4138ae7074e 0x226e3cc812502aa)))) (q (q (q (w 0x2b9e4e98bc918dd 0x39c0f989d90509 0x16d406389210462 0x16fc09285bb048a) (w 0xa941424af189ce 0x2d3607f8a5095f7 0x226c2ea8af102aa 0x2d5e49086869137)) (q (w 0x45c24cc5ab0931 0x16ae3cc881d1472 0x9040e3816518dd 0x2196120886496eb) (w 0x219402d8b751055 0x1ecc31c89d300b2 0x1dcc3cc85ab074e 0x207424c865680b7))) (q (q (w 0x1ae433983a7143a 0x1e64092815500b6 0x2bc42ea405b9136 0x301a02dc05b0933) (w 0x95402d45ab81fe 0xaf4300405b9136 0x226e1d382451057 0x185250ecae50c01)) (q (w 0xaf43ac86130322 0x31bc02c81e702ca 0xe9c50e89d315ce 0x1e6444d89350bf6) (w 0x167244dc3a70ee6 0x47407382850516 0x914063823103e6 0x1e6444d868b0c76))))))) (q (q (q (q (q (q (w 0x2594394459d8ee6 0x1640e281970dde 0x1a243b9885d13a6 0x186431c87370536) (w 0x1e6402d814b0b3a 0xe9c49a489b824a 0x259635d86b90c0a 0x3d2415c3a71055)) (q (w 0x18404880010ad6 0x47430385fd02d2 0x24d463782310242 0xe9c4158245018e) (w 0x1861d38c270003 0x18ec0638afd0de1 0x3d613380610d16 0x274c2b5c0690ddd))) (q (q (w 0x3d42fec6890c72 0x1dcc4b2889b022e 0x16c0a58799024a 0x6540ff8c028c0f) (w 0x209c15e85a31057 0x20ac3cd489b8ebe 0x1d7c41383a71136 0x6540368a849137)) (q (w 0x1cdc30c85a70536 0x209c3cc875f1136 0x28764cd823a9137 0x287410688010c2d) (w 0x1e643058069090e 0x139c44d85fb022e 0x2ee2542c3a7057a 0x1e641fd4ae58902)))) (q (q (q (w 0xebc333858a95e3 0xf5c1ed86f100d2 0x226c08b879915e2 0x194438c86dd074e) (w 0x2a16542863b0c36 0x1ca4578c48113ad 0x45c607800f124a 0x1fba5bac7370db6)) (q (w 0x3c0cd87290902 0x209c11d82890196 0x2dd439981ff0db6 0x226c08b88270f32) (w 0x4940a58a850e6e 0x8342b58a1c8fdf 0x226c08b87ef0eda 0x4940a58a850c72))) (q (q (w 0x39c10689888fdf 0x18e40928a009137 0x1ca25bac0e71403 0x103422d8b7f8cca) (w 0x169c0bc83cd0e42 0x8f414081030e66 0x1fbc44d8b750476 0x1e640928a850c72)) (q (w 0x1fbe4b288270296 0x52c3cc81250c0e 0x2194573460780b6 0x99c03086010bfe) (w 0xe9c49a85fb09ce 0x25943cc82550482 0x39c42045ff8f32 0x226e0638865823a))))) (q (q (q (q (w 0x18ec44d82550d15 0x20c430c45ff8bfe 0x9042ff86b90e6e 0x49402d814b0c0e) (w 0x31c42f889680b7 0x1ed44fe87b70c5e 0x1abc31787990cfa 0x1d7c0ba8b1c8bff)) (q (w 0x121c24181170e0a 0x181e25b84010dc6 0x16c0928b4d0bfd 0x226e3da8830912f) (w 0x183a44bc89702a9 0x226e38786af1136 0x66c41689d70e0d 0x8ec065800f032a))) (q (q (w 0x1c3c36387990512 0x181c2a3482d904e 0x83455b870b0996 0x1e64416860783e6) (w 0x1abc3078bbd0e1e 0x39c4c44ae78e1e 0x2ef4303c70f0c0e 0x183c317889b15ce)) (q (w 0x1c3438788970296 0x49402d87b70d5e 0x294c286405b8f32 0xd5c33c48979186) (w 0xb441cf49898b76 0x71c08b4a53859a 0x72c02c8165035a 0x2dd60eb82b8835b)))) (q (q (q (w 0xed45c9c37507a1 0x81408c850d008a 0xa9405582070432 0x2e5e02e86e8808b) (w 0x2bdc08b81970b9e 0x274c4c483fc9747 0x52c0228afa9793 0x26241ff404580b6)) (q (w 0x8642864afb8742 0x3fc0224bd195f6 0x18d40448c34808b 0x98c0224bdf8fe6) (w 0xe54090404580b6 0x174603c3ff180b 0x13d42dd89890cf2 0x305627a86211813))) (q (q (w 0x45a14ec56f0539 0x1e1c378456f9522 0x24545d486849837 0x151c490802c984f) (w 0x13d42768686986b 0x1454289872698eb 0x225e14d889698ef 0x289a3a3c2f10e8d)) (q (w 0x30d4286811d044a 0x89649087a90062 0x31d4112851316ad 0x40c1e58101132e) (w 0x39c02d8799024a 0x19ba112c04502aa 0x11fc243872b032e 0x30d6490868a944f)))))) (q (q (q (q (q (w 0x8960738125044a 0x39c49088310c01 0x4941128241186a 0x1fe2112c04501ce) (w 0x151a61ac7fb0112 0x144c461850b1016 0x1e641e589970c6e 0x18ec2fd829b17fa)) (q (w 0x17ec3108bbd09ea 0x16c09282250c76 0x134c66f4225808a 0x2ff610c8cde9017) (w 0x45a65fc22319bd 0xe841ce4cc395fa 0x151c28689d30686 0x182c5fe82850446))) (q (q (w 0x225e44b84f5018e 0x45c66ec19707dd 0x1bb439389d300d2 0x202c44b85150a26) (w 0x45c3bc8cce99bf 0x121c30886150c26 0x151c241847908fe 0x302a671c60b09ea)) (q (w 0x1d419d4c0b832e 0x11042d18363005e 0x36c526817d05ee 0x113c0cd80d5076e) (w 0xb641e48409032e 0xa245a0850d0a16 0x81c26989971566 0x145428986130c2e)))) (q (q (q (w 0x49466f83dd19c6 0x1140aa82250f32 0xb42a3402f80b6 0x1a0203ac8c30a1a) (w 0x19e403a84f1184e 0x1d6300829b07ba 0x1d4289880b0d0d 0x494017860107ba)) (q (w 0xbe022805b0f32 0x7cc06dc4f5135d 0x16c131802e82fb 0x1b9c48a86ea805f) (w 0x1fe217bc48508f6 0xa6c2a387c3122a 0x4943cc84f50bf6 0xbde24382f68b47))) (q (q (w 0x65c39284390e35 0x85410c82870a16 0x14341b489789187 0x18ac17884d3132e) (w 0x144c61d86370c62 0xbc022805b0b46 0x20c42fd497989ea 0x11409289790482)) (q (w 0xf742fd4979805e 0x309c4bc8620984f 0x19ba017c045005e 0x11fc24382891186) (w 0x151c513848308f2 0x98c27a87990de2 0x65c64b81168cdf 0x14643958bfd0512))))) (q (q (q (q (w 0x1e64378880b0e6a 0xbbc1d2839c9187 0x45c54782b885df 0x289e084892092f3) (w 0xf4416b83191499 0x14641da872b06ea 0x86410287350a1a 0x440744375840e)) (q (w 0x2acc1b98411023a 0x1cac28c8735132e 0x194436e8197032a 0x289c1ba828912f2) (w 0x1bc417785890b16 0x1e6446183d707b6 0x186c32887190dba 0x49413180c709ea))) (q (q (w 0x894017868b0cde 0xbc31d805b008a 0x5d43b482dc8023 0x88c06a850c805f) (w 0x89612e82850476 0x1b40ca802f0391 0xb760ff8224805f 0x2cc065811d0b05)) (q (w 0x39c08181ff0476 0xb7412e8827024a 0x1aaa008c05b0022 0x16fc33980c71226) (w 0xb76092814b0c4a 0x1acc1b5c19706d5 0xdd6355847f100e 0x1ad21dac2dd02a9)))) (q (q (q (w 0x11e4403806f0ed2 0x28408185470f3a 0x4824bcc6ab0502 0x289e3128117122e) (w 0xdd64bc83750a8d 0x39c1428263197d 0xf740928375023a 0x189406386bb0c0a)) (q (w 0x1adc131880a86eb 0xf741da83750a26 0x19cc3d282dd0c0a 0x1aec02d8799024a) (w 0x2d443ce42dd8022 0x354065850d076b 0x7fc12e88270476 0x4600882dd00b6))) (q (q (w 0x8ec11280b311b5 0x1986548866085bb 0x4944bcc7870dc5 0x4433e862f0b92) (w 0x12a403d8768997f 0x1c1c21c81e7032e 0x11e423f87050e12 0x13d437185470906)) (q (w 0x1ee0928c99022e 0x1c3c28982070e15 0x337e1e589969933 0x45c0cb8c990512) (w 0x1c1c38586e3192e 0x18bc03d85150a26 0x1e64092867d197e 0x32fe008870f00b6)))))))) (q (q (q (q (q (q (q (w 0x83438584ed1929 0x116022815499c7 0x45c3af802f0f3d 0xb7412e882719c6) (w 0x18bc12e8799024a 0x40c607879e805f 0x144c55b882d0e16 0x1c3c022802f0a82)) (q (w 0x16c12e88270022 0x274c33c4011997e 0x2bdc2a38487005f 0x274a022c1171812) (w 0xe844bd405b80b2 0x864207850d085e 0x6f40cb84bb040e 0xb7616282870fa6))) (q (q (w 0xb0413e805b0389 0x31c09289fd05ba 0x9940a8812517a2 0x4940228c090a8e) (w 0x306c2eb404582a2 0x1142a6805b8d16 0x45a022c151024a 0x151c3e184870fa6)) (q (w 0x18842a684f50c56 0x994022863b053e 0xb763d983fa808b 0x198c1fd83a70ba9) (w 0x11fc23a86ea92f7 0x18645e1877a97a3 0x1cdc5e0877a9837 0x25ee4bd8c1b07ba)))) (q (q (q (w 0x5440a68c1b824a 0x229a022c0450fc2 0xa7c142436186c2 0x49449080e7114f) (w 0x1a0421c8684997f 0x151c241847919c7 0x32fc57d86791172 0x4946048151024a)) (q (w 0x175a57dc04502a2 0x2fa408b4a919522 0x155c34587311522 0x5440928afb0a9a) (w 0xc4c01b4a9184ca 0x153447f862a95f7 0x18cc1b08634997f 0x32fc08b87650fa6))) (q (q (w 0xa0c16284f50396 0xa7c31085b50a9a 0x99c1328a910c76 0x306a022c04502a2) (w 0x5440a680450fc2 0x17141aa85d0808b 0x26244e743619652 0x262657b89d30c02)) (q (w 0x273e1fe81dd06c1 0x273c1ee82070c2d 0x14ec2898989022e 0x2bdc5e4498980b6) (w 0xff45f48360939f 0x2e8c4d04a9184ca 0x45a4d0c9d31242 0x273e29d89cf1522))))) (q (q (q (q (w 0x14541ee89a10c01 0x4944c489cf00b6 0x16e0228151029a 0x309c2da8b1b0c55) (w 0x534092805b0c76 0x16e022853b02a2 0x11402d853b1835 0x45a022c151029a)) (q (w 0x2d444088afd104a 0x2cc06a80cb1352 0x4940ff823b0472 0x16e0228259104e) (w 0x424c4c1ff0089 0x1214373405b80b6 0x1f844bd49a1890e 0x534092805b139f))) (q (q (w 0x29aa02dc01102a2 0x8ec14282830196 0x16c14f862903fe 0x440228259104e) (w 0x7fc412823880b7 0x19f44bc85c8904b 0x145438349798c5e 0x2a462048ab294d7)) (q (w 0x36628680d9044d 0x440a8805b12f1 0xa7c3e34b29824a 0x7fc11d80cb0f3e) (w 0x16c5948259104e 0xf4c5fe40118022 0x443cc812500b7 0x20741d386ee9653)))) (q (q (q (w 0xf4c58d805901ee 0x3de09287990022 0x3dc4d78245115d 0x1aac2b78773024a) (w 0x441e981251636 0xf4c09282dd0f32 0x2ca400881f30f32 0x31c122823081ef)) (q (w 0x1dcc35d868b0e6e 0x2ca407b849885bb 0x13d444b837481ef 0x19ca1bac14b024a) (w 0x52c092837500ea 0x81c1b5872686eb 0x1bb21b5c5130a2a 0xdac08b820715fa))) (q (q (w 0xdae06385130782 0x144c1b582070d0d 0x1e641e9812506ea 0xdae00880f70782) (w 0xdac34588c30cdd 0x441e083d3024a 0x65c4d8872886d7 0x16743778215050e)) (q (w 0x3dc0a589650782 0x443cc836b0ee6 0x2bf43774375824a 0x31c1ba811700c2) (w 0x3dc0a5896504ce 0x7cc1b582dd0ee6 0x45a030c1250f32 0x259413380010b3a)))))) (q (q (q (q (q (w 0x1cca000c7730f32 0x1a240308513040e 0x52c1b582dd0002 0x1860f9812501ee) (w 0x18c407bc219199d 0x1d9431987f308fa 0x18da16ec2671862 0x151c1b5c513040e)) (q (w 0x43c085828705ba 0x13d431d879902aa 0xdd61d082bc85bb 0xb740a5836b0b45) (w 0x189431d801107a6 0x18e216ec0610c42 0x49403082dd1872 0x1863cc801107a6))) (q (q (w 0xb76087810b0509 0x1a1a1b5c3d3129d 0xdaa24cc0750a26 0x88c3cc850d0742) (w 0x4403083c1050a 0x1ca423f896686d7 0x144c57e8117032e 0x1a243778733018e)) (q (w 0x1dcc3cc89650002 0x167407a81168003 0x25943b980010e6e 0x5543cc812506d6) (w 0xa1411184c50512 0x18416e83bd0782 0x21445d640018022 0x189431085130b46)))) (q (q (q (w 0x131400086370c76 0xf04142828b0446 0xf4c03082dd077a 0x145434540018022) (w 0xdae1e0884080c3 0x7fc000c0110002 0xf0411287ee8adf 0x15bc16e836b02aa)) (q (w 0x43cc8011024a 0x1432112c9890003 0xa1406a89cf0446 0x9641e082250476) (w 0x40a68151008a 0x1c12000c011024a 0x11d423e870901ee 0x65c383851511f6))) (q (q (w 0x42c14385c90cc2 0x1c3c092810f0296 0x44000862f0f32 0x55464c807a808b) (w 0x3de000862f0f32 0x3dc08588410089 0x7fc33e40458022 0x17fa022c001008a)) (q (w 0x1140ff8001024a 0x19f403d889a808b 0x1c2c2768513105a 0xf041428223098a) (w 0xb741b58155077a 0x1c3c0928799008a 0x11600880010c5e 0x1c2203dc1ff12f1))))) (q (q (q (q (w 0x274c33e40f78a96 0x229a112c05d021f 0x1140a883c100f6 0x609280110002) (w 0x4627a84f10d01 0x234a022c48712cd 0xc441dd407b8486 0x1434285838505bb)) (q (w 0x167657f86848adf 0x168e243847b0dd5 0x17fe4338a570bbd 0x198643388a50bc5) (w 0x19be62e80bd0bb5 0x45c3f7c8a10a8d 0x207605d8afc8fe7 0x13742c6482d8c76))) (q (q (w 0x219e24288848b1b 0x221631c8a090b69 0x225e39784650e51 0x120431a84650c65) (w 0x6b4090489b88f6 0x321c29a41ad90ea 0x95411d48a5854e 0x5541f48a22915f)) (q (w 0x128c0428b2e9187 0x168c373843908ca 0x21624388a1090a 0x764267845d15ad) (w 0x253e15383b291a7 0x2b1c2cc86650b2d 0xb54005800d0d9e 0x11ac2c68a4d000e)))) (q (q (q (w 0x4103840f129e 0x31c17887f092cb 0x166c03483550b2e 0x3435f8ac70f52) (w 0xb6c00382d50016 0x1194234858d149a 0x45c042812512ca 0xb6c52640858002)) (q (w 0x146437647f18982 0x2145b349658dd2 0xa0a042c0011186 0x250615388c39282) (w 0xa144bcc3c11445 0x1bac64b86849313 0x11944c4828b1512 0x408b81251282))) (q (q (w 0xf041424085810a 0x2145b349418a72 0x274c33940858002 0x21452bc9171313) (w 0x19f2042c117024a 0x2ca63718ad7992e 0x21608b8125010a 0xe841e1c3c30c69)) (q (w 0x18ac092858d0936 0x2eb60ec89629747 0x2f2624d8a890c69 0x2e8c3174be98516) (w 0x1baa042c001010a 0x121c450847b08ca 0x2ff61b083fe9747 0x25d260dc36107f9))))))) (q (q (q (q (q (q (w 0x75c1f54c9987a6 0x32fe1a6806687d7 0x1ec2672c18707d5 0x339e511858d076e) (w 0x33f62ad8cf78d52 0x33f467fc6c719cd 0x14da042c001010a 0xfa415480ff141a)) (q (w 0x9140d6823299fb 0x18ac33c86ef018e 0xd5434241ad8ee6 0x340e1aa8b5a9a03) (w 0x340c31a89210d09 0x151a50fc3a7143e 0xa2c2ca86851a06 0x287e0738a1e9a0b))) (q (q (w 0x9143b189af0c69 0x1a140348ade8ec7 0x61c0f987630c42 0x287c6828287050a) (w 0x1dcc2fe8763874e 0x287e2fe8116935f 0x230c1d3892d10b5 0x24b61a6874c90b7)) (q (w 0x119450f82a710b5 0x45c5d181ad135e 0xae41e988c4935f 0x1d8c39781d91752) (w 0x1d8e3b985a3035a 0x7d2462c92d094d 0x26bc2fe83a7054e 0x18920fac117024a)))) (q (q (q (w 0x45c09281f514ae 0x287e594862e83eb 0x49404287e703ea 0x28a2042c1170002) (w 0xf44027c04f08a2 0x14dc2468539111e 0x2a5c1f482a901fe 0x28a60ff88c283eb)) (q (w 0x163252bc9eb0c6d 0x34162348adf949a 0x1adc0cd85190d65 0x1f1c081820d050e) (w 0x304e0658c129a0f 0x362684c9070d69 0x415381ff09ba 0x16a206cc08504ba))) (q (q (w 0x16642a384650a32 0x2eb446f84e70b36 0x32c40884110b4e 0x14e422e8ba31822) (w 0x209c1e083cb0206 0x2872685c1171492 0x19942d44d0d80d2 0x1c82687c5990b2e)) (q (w 0x24ca5bfc73316fe 0xa9c6854d11874e 0x1e72689c0011a17 0xa9c4138d071826) (w 0x201c35c84e70a8e 0x406c87e71a26 0x34c11340d9810a 0x304e0ff8c810476))))) (q (q (q (q (w 0x344e60880b315f9 0x21406c82a71825 0x21604282550002 0x283206cc4390e11) (w 0xa2c5ba4a0d854a 0x74617f81d096eb 0xff41ff832307aa 0x121c1ab83470692)) (q (w 0x1bd437087010b8e 0x21409280d10d82 0x45c57b84f70f32 0x1bf217fc0850de6) (w 0x151c2698c138a26 0x14345d487df09e6 0x34561ee84870a1e 0x1c0468a83a11269))) (q (q (w 0x1b8433d860d04c6 0x52c3798d158f32 0x45c042812505fe 0xfac01f856485ff) (w 0xd1c1d783fd1966 0xd5c64880bf0186 0x171c37f8af7090e 0x1b8433d87010c5a)) (q (w 0x1bd432386f30d5a 0x2fe3cc81250d82 0x1ab438087ab1955 0x345e12288309957) (w 0xbfc05f814b1955 0x2fe08b8085024a 0x1bfa17fccfd02a9 0x346633d85c71412)))) (q (q (q (w 0x339a17fc2ff017d 0x42408f4d1b8d86 0x76403482b9139a 0xeb61a783ac939b) (w 0xf0401c81a1050d 0x864118853709a2 0x158423288c303e6 0x7340e581d30926)) (q (w 0x1b044e686fb0576 0x19ec36186470dea 0xf5c2c54039822e 0xeb41fd44d187b6) (w 0x218401c43ad87fa 0x1dd43d5862d0c1a 0x1f9c37986ad0dc2 0xbfc0a58d1b0073))) (q (q (w 0x2fe0428125017e 0x18b217fc0850dc1 0x21412e81251a26 0xbfe17f8117017e) (w 0x224c2438ce5050d 0x75c370812501fe 0x1f9c2e386ad02aa 0x1586042811705fe)) (q (w 0x83441882411a19 0xa6c1ee87b90dfa 0x273608b86ff0e02 0x9342b383af0759) (w 0xeb615c82970576 0x1bf4271851918c1 0x119437c88c3041a 0x72c24386c30926)))))) (q (q (q (q (q (w 0xa9c08b81d90df6 0x1bd43608125075a 0xeb60a5860d0c8e 0xa9c3618c870a6d) (w 0x18b44e683ad07a6 0x1bfc2b0814b0c1a 0x49437986ad0dc2 0xbfc3f38085017e)) (q (w 0x2fe0ff88ae810b 0x18d217fc9d30ce1 0x158623d83ad8936 0x1a7c34d829b1229) (w 0x1bc248ac6a50c06 0x273634985c5153e 0x1a2a54fcaf713a5 0xbfc54f85bb1576))) (q (q (w 0x18ea672c01b15ee 0x347661886210612 0x188a68fc48711f5 0x4943cc8ce51a3a) (w 0x2bdc17f4d1d8036 0x17145ba853885ff 0x1a125bac4871746 0x123443f828b1512)) (q (w 0x146c3418687099e 0x302454f85470a3a 0x19f2604c3e916ea 0x43a604cc09153e) (w 0x2bdc17f8c090ab6 0x347400d812502aa 0x18dc5f4848c821f 0xfa427a85470a36)))) (q (q (q (w 0x4942b081550c42 0x6c68e810f0c46 0x18ba2b0c085022e 0x45c08785610ab6) (w 0x325c311410f810a 0xbda2b0c6710d26 0x121c378860b07ba 0x347649f86f097d3)) (q (w 0x347464b893f0c75 0x34863ff8be909ea 0x180428b8bbd00e9 0x2ef62b08d210d16) (w 0x2bf4690c8f90c15 0x7641d64d23818e 0x17ec1478bc89a4b 0x47a691cd231793))) (q (q (w 0x34a60348d2781da 0x19e43108d2b8c02 0x4945de85611a46 0x49450f814b022e) (w 0x320c47c4a1f822e 0x156c33e862f0c1e 0x43c0a58a1f0f2e 0x43e042801b024a)) (q (w 0x151c2d7827307d5 0x2a7c33e86790b76 0xbfc0aa83e916ea 0x1dcc3f3812519ca) (w 0x49444243eb8036 0x21408b83eb0c42 0x47a1f5c10f0fce 0xa3c2ca4885835e))))) (q (q (q (q (w 0x17ec31c86210c46 0x31c57e8692943f 0x31c57e81ac96eb 0x1ccc64280669a5b) (w 0x225e3978729112e 0x19c2642c7e71a59 0x6c64286791a56 0xfac0a58a1f190b)) (q (w 0x45c092810f0fce 0x2624312410f810a 0x45c09286ab00be 0x214087801b0b7e) (w 0x2626076892087d7 0xfac0a586050c4a 0x49408786730d1a 0x1a82087c0850036))) (q (q (w 0x1a921f5c5130ec2 0x151c52283eb0b1a 0x43c3498357090e 0x287e04281170b7a) (w 0x188c50f8c050e99 0x16f4349835700be 0x21400d8117024a 0x64e54a8192943f)) (q (w 0x121c2a3837507d5 0x60c1284375822e 0xae415d81b9052e 0x130432d869a8307) (w 0x31442948ccf0862 0x10e42064251899e 0x146434e8b2f10ee 0x6ec0c382510d42)))) (q (q (q (w 0x3541db823d02ca 0x72c0ec869f0b1a 0xdd435286550306 0x13dc114812501a2) (w 0x180c34c863f04ba 0x188c03484870296 0x2a2448a4251822e 0x180c35283dd0536)) (q (w 0x60c0ec869e86eb 0x1a841ba84cf199e 0x94427884ed0d36 0x188c349848700d2) (w 0x1a6450f814b0c06 0x45c09280d10c7e 0x13dc11480850036 0x333a128c10f04ba))) (q (q (w 0x13b44f74375899e 0x195644282b887d7 0x10e428780d5149d 0x121c24285a30dce) (w 0x101c3ed488584ba 0x4842a384f1072a 0x23dc522826d0a1e 0xa4437885d71782)) (q (w 0x2bdc12e81250572 0x23c45df8b60922b 0x24fc27885cd0352 0x72c44e81d70bae) (w 0x1ffc15c4915922a 0x13c453086e6943f 0x347430586eb07ba 0x2c2408f4a458de2))))))))) (q (q (q (q (q (q (q (q (w 0xe5449688f0952b 0x2a5408f81211042 0x1a40e5854709e2 0x2cbe50f81d9148a) (w 0x145c5dfcd270c35 0x7645228069165e 0x49448a814b143e 0x1d3248ac117110a)) (q (w 0x9b40908547072a 0x174c522c35711ee 0xfac145848d0dda 0x2daa68ecaf70572) (w 0x16341db8c430a06 0xfa468e81cb113a 0x45c442812502aa 0x6c0878251122a))) (q (q (w 0xf943f84d2b810a 0x1fc62ba84cf077a 0xfac1458803091a 0x1bb2696c25d0572) (w 0x13c427686e7137a 0xedc4c14d2f8d7e 0x1bb4374857508ca 0x34bc2a3851b0a3a)) (q (w 0x72c03486bf0dd6 0x2c1c08f4d2f83b2 0x20841ba86169a63 0x13c4276811f01da) (w 0xdd612e8a950a8e 0x260a699c1251529 0x11940bf83b7000e 0x184c11e857518a2)))) (q (q (q (w 0x48407680b30c2e 0x146c28e8d33023e 0x34b40ec8d2f06ea 0x221448a8d2b0296) (w 0x21400d8117024a 0x2216128810f04ba 0x24562ba83a1080d 0x24544fbc9f70c6d)) (q (w 0x4944bf863a9a57 0x34cc0eb85b49a67 0x13c453086309a67 0x2a2428b85470c6a) (w 0x1ffc2fd863b07ba 0x30c40928d330296 0x16d469583ac9a67 0x9746998c31024a))) (q (q (w 0x6c0878251110a 0x18d21d6c085022e 0xfa4267891510fe 0x5542da86370c66) (w 0xeb428d851d024a 0x944442825d1a66 0x21408b801b021e 0xeb40a58bc8875b)) (q (w 0x49412888851a66 0x946042801b022e 0x52c1d6cd270c1d 0x2f260eb85c9110b) (w 0x34ae09282910572 0xfac145815f0e15 0x17240aa81d70572 0x1c3c44286c7024a))))) (q (q (q (q (w 0x1b8c24380691a56 0x97400d8117024a 0x2141288697021e 0x1d320afc2510c5e) (w 0xfea128c5bd06ae 0x934442c56709a2 0xa5e15c82bb052e 0xa5c0e681d31109)) (q (w 0xebc128814b0c06 0x1a3c34c8693074e 0x6c09286a30c7e 0x1bc41f48a2a84a3) (w 0x4940aa85c51576 0x121c2d188a104a2 0xa5e042815f022e 0x182c583828f0ca9))) (q (q (w 0x49424382970296 0x21408b815f04a2 0x175452286ee852f 0x22164b6811e8cab) (w 0xae457b865509ce 0xd345d74655824a 0x14742e7896d80ce 0xe9c65785d7136a)) (q (w 0x75c44e85d509ce 0x6c09286550396 0x21408b815f04a2 0x1a44424655852e) (w 0xa3c30c860b09ce 0x9b408f489d8572 0x1bb467686e8948b 0x145c28d851d0de2)))) (q (q (q (w 0x1afc37584e70a8e 0x2aee0e580690dde 0x1ba2695cd270c31 0x184a699c6eb00ce) (w 0x3b4496861500ce 0x145c28e8bbf023e 0x2aec69583a7136a 0x52c44e81cb03b2)) (q (w 0x49412882970caa 0x57c042801b022e 0x151c13581b684a3 0x49415c8069090e) (w 0x1a5c37180691792 0x45c09282510f6e 0x16d2128c15f010a 0x18ac0928639164e))) (q (q (w 0x21400d815f04a2 0x52c46885fa84d7 0x944311812504d6 0xd9456d426b810a) (w 0x33b4319429788ca 0x151c28d851d0c6e 0x1efc31a8caf0c76 0x7640eb85b50c52)) (q (w 0x121c311826b0396 0x57c04281170c56 0x57e128862f04a2 0xac43cc8c7d0a6d) (w 0x143a128c79907d2 0x8e44d380d502fe 0x183a0bfc25d0476 0x1e5c29d82511732)))))) (q (q (q (q (q (w 0x1c240bf81f3010a 0x57c3f3855b0ab2 0x57c2ad862f021e 0xfa443f86b482bf) (w 0x1aec3598915099e 0x1adc2a385170a3a 0x5541ab8c0707d6 0x94635781250b7e)) (q (w 0x1812135ccf90ae9 0x94432ac14b1a4e 0x9743558807122e 0x43c00d8117024a) (w 0x43e042815f0d1a 0x16fa128c3a7168d 0x1aac48b82510caa 0x45c092810f0d72))) (q (q (w 0x57c34686af0036 0x43e0af8625010a 0x2934621846b15c1 0x1ddc0e5858d076e) (w 0x5541f48a2b0d66 0x1ad43cc868d0d52 0x43c3f386af0aae 0x21408b815f122e)) (q (w 0x45c09289170caa 0x18940af80850d1a 0x2af411e408582be 0x55609c811e821f) (w 0x274a0afc4390a1d 0x13d44b342518272 0x234609c8a7c8cab 0x4e4017491583ae)))) (q (q (q (w 0x45c3708b4d15ee 0x1b8457b802e925b 0x1342017c1170272 0xe9c3a6835f0cce) (w 0x321c667435f8cc6 0x1afc24285a30dce 0x34427b818304ba 0x75c37286450452)) (q (w 0x198e09c81170ab6 0x182c331835f0ddd 0x19143728af70b8a 0x24b401786e10d7a) (w 0xbe09c855b022e 0xd7e16d82d50851 0xe841f88cbd0a1d 0x198e10388c287e3))) (q (q (w 0x44428683371499 0x98c1528a0d022a 0x149c47643378156 0x156c0d782ba925b) (w 0x3fc19b4a0d8272 0x1bc255dc6bf14fb 0x2af63058be90536 0x2b6e35f8abb19ce)) (q (w 0x1bbc1228a0d04a1 0x2836370813915b6 0x7d61f4822b03e9 0x4e42ad82411015) (w 0x144c37682b707ba 0x156c378829b0a8e 0x182c33c84f50272 0x8ac35f8ce68457))))) (q (q (q (q (w 0x19e40428a0d1576 0x1b840d681170dc2 0x32e20d6c1390ab6 0x85c06e40fb81f6) (w 0x202e06580be8457 0x283608181011021 0x333c06b81ed010d 0x12428680bf12d2)) (q (w 0x7fc64382890086 0x209c4088a0d0d7e 0x21401781ad1016 0x1bbc6858a848093) (w 0x1b845a6855b0092 0x95409c802f035a 0x1c19b402f835a 0x274c3c8404981fe))) (q (q (w 0x122043c1390f52 0x7443a64049810a 0x3419b40d78692 0x45c07f8069010e) (w 0x21c0058336810f 0xbc07f80850092 0x21e4e985ba8093 0x6b609c83a71472)) (q (w 0x4e40d68c970d11 0x156c0248d1900d2 0x12601781170272 0x1220d6c0ff1081) (w 0x16c08a404999fa 0x156c15280ab050a 0x6da02dc0ff0272 0x61c03481d1890e)))) (q (q (q (w 0x210402d41ed850e 0x25d45ce405b81fe 0xee406780de866f 0xf8c19b80350062) (w 0xa1408a820507a6 0x33e07f82a50156 0xfea19bc06904a1 0x4e42ad8a8f07b2)) (q (w 0x4e42ad80ce87b3 0x2104042804900b6 0x12607f8a5101fe 0x16e03481391485) (w 0x9442dd40cf822e 0x224c0f6480b83ae 0x45c03480cf1016 0x35a0f6c1390ab6))) (q (q (w 0xd5c58d83db07ae 0x1b0437a85c70c1a 0x4e42ad80d103da 0xbc08b8069090e) (w 0xba06bc4f70092 0x2a0403a40cf819e 0x12620f6c1390ab6 0x4e42ad8207066e)) (q (w 0xc40074499850a 0x2d0416d80dd0336 0x2acc11182210512 0x1a1c09080b3042a) (w 0xcdc03a81ed0a26 0x1a409c855b0932 0x1c00587a880eb 0xcdc3458ce7040a))))))) (q (q (q (q (q (q (w 0x274c34541ed850a 0x1d40f682a70272 0x45c0348085019e 0x98c06b8049005e) (w 0x1d468d8d1480eb 0x1d602481170272 0x231206bc337022d 0x26bc3ae87630396)) (q (w 0x35c3d9868901ea 0x121c09c855b019e 0x124017811700d2 0x32aa067c0750eea) (w 0x4e403a80cf0072 0x7c11540398092 0x12606589a7047a 0x45a03ac29b1229))) (q (q (w 0xbc01c81391a26 0x60a017c03904aa 0x974689403983ae 0x156c4e68116819f) (w 0x248433c40d78272 0xbc00d813901eb 0x145c34f41ed81ce 0x2e44286422b8e62)) (q (w 0xcde5d28a4d006a 0x333c05582230229 0xa4417b83d304c6 0x168c34986f10dce) (w 0x4e408b8085090a 0x1bc20f6c1ed005e 0x7b434986790612 0x7b6017801b0ab6)))) (q (q (q (w 0xac419b83ed0a6d 0x1bb217bc26309ba 0xbdc60443098a36 0x2140f686930d7e) (w 0x6c09c855b022e 0x340460341ed805e 0x10fc28743ed89ea 0x7b224cca4d05d6)) (q (w 0x1a7a02dc11700b6 0x156c1f68731127e 0x2b1c68743ed8272 0x3416b8acb12b2) (w 0x1c16c82d50016 0x2ac089475d85b6 0x1d8c02a83368ec7 0x12645d483ec9017))) (q (q (w 0x202c1e983e707c6 0x98c03484870272 0x4e40428ce500b6 0x6c0f6875d022e) (w 0xbfa02dc55b005e 0xbdc09c855b1812 0x45c042875d00b6 0x16e017801b0ab6)) (q (w 0xb9c056803701c9 0x331201bca4d0932 0x293424c8037015a 0x7ac253403784ba) (w 0x7b612e833681cb 0x2b61f180ad0225 0x372089c6bf03d9 0x32c01882ff8156))))) (q (q (q (q (w 0x1d8c07e80f91022 0x35c08983e700aa 0x16c12e802f010a 0x25a411b80e281af) (w 0x136c17581a90626 0x974526850f0a1a 0x2ac1588b808227 0x2ac1588114846f)) (q (w 0x168c51588a08627 0x17140eb8d1c866f 0xcdc17b81390ab6 0x35c34986bf07d2) (w 0xbc00d8117010a 0xf8e2ad8c1a81af 0xd342cd81cb11e1 0x301c12388d10b2e))) (q (q (w 0x1e6c49f829109e2 0x1c005800d0f42 0x1a424381390ab6 0x7c17f43ed822e) (w 0x1a9200fc0cb047a 0x151c1f18527148a 0xd8439d8c0711a2 0x121c09c855b006e)) (q (w 0xde1f6811700d2 0xa2c17fc0ab0229 0xccc072873b11a2 0xdc1f387630672) (w 0xfb400f8793022e 0xf9c3b1403784ba 0x1e4c01b81ed00aa 0x7e12e83ed003e)))) (q (q (q (w 0xde1f482f7046d 0xb6416b8a4307a1 0x1a400f83e9006e 0x45c042805b01ae) (w 0x7e017801b0272 0x4e42ad8bbd022d 0x2c1c07a405b8036 0x349c30040d78272)) (q (w 0x35c03485611a46 0x4e42ad811700b6 0x16e00f802f0036 0x1a942de80750c05) (w 0x35e69385b280eb 0x2bdc03a87ff122a 0x2cba03ac139022e 0x1a4c55e86f10a2e))) (q (q (w 0x1a82072c1390ab6 0x1a6c10184f11002 0x72c1c0843912d2 0xa6c54488d10d3e) (w 0x4e42ad86a50c06 0x9741f68117090e 0x1cd44de835081eb 0x72c28d85170e62)) (q (w 0x1ffc50f8b2f1512 0x39424383ed01ea 0x4e42ad811700ea 0x121c698407584ba) (w 0xe430140e58272 0x156c31f86990b7a 0x2bdc07282290272 0x3d61f289dc8073)))))) (q (q (q (q (q (w 0x75c06b423795be 0x2bdc07280391a5a 0x4e42ad811701a2 0x1374667403989ee) (w 0x121c24285a30dce 0x8dc0058bf081af 0x1a40c181d90d3e 0x18fc34c86930c06)) (q (w 0x13dc09c855b01a2 0x45c12e80d70452 0x76409c8a948307 0xb5c56586ce8667) (w 0xccc11b82db0016 0x76469783750a3a 0xe406b81831a5a 0x16c12e804900ea))) (q (q (w 0x156c08b8085003e 0x7e017801b0272 0xe609c8b750ce1 0x91412881b118dd) (w 0x16e24386790dde 0x274c0348bb30de1 0x1a2a03ac05b0272 0xe402d8075195e)) (q (w 0x16e3ba801b022e 0x156c57e88750ddd 0x225a03ac0c70272 0x2e6c15b40d78db6) (w 0x146c28e80d7048a 0x1d40e581d912ce 0x4e42ad8a9f018e 0x60e3ba896680eb)))) (q (q (q (w 0x1a1423288930a71 0x60c28e8d030d06 0x60e3d981390ab6 0x1a0a0d8c55b1369) (w 0x146c28e868719da 0x75c34285bb0362 0x1d740c181cb03b2 0xcdc03a86890cf2)) (q (w 0x156c08b803907d2 0x321402d87750036 0x1ca201cc139022e 0x80c113405b90d2) (w 0x9b409c811c80eb 0x158c06281208307 0x3c40d78139151e 0x9a40d7815501e6))) (q (q (w 0xa3c5668538818b 0xac407241558516 0x23440e581af0926 0x3143788ba302aa) (w 0x1af432286e50d7e 0x45c24385a30d26 0x149c1fd40c58036 0x4e42ad88d111fe)) (q (w 0x156c1d783a707b2 0x135c35040e58272 0x1a7c232869d0a32 0xf4c1aa85390a6e) (w 0xa2c2a383fb0e9a 0x234435281390ab6 0x1a3c34c80e5074e 0xdf427d40e58c7e))))) (q (q (q (q (w 0xd3c25485890862 0x2a3c1fd874d069a 0x4e42ad83af074e 0x76434f81558396) (w 0x1a4c3de86a301ca 0x39631f868f0d32 0x23440d7c1391489 0x45c034855b0a8e)) (q (w 0x1cdc1f48a70846f 0x1db4468828b0522 0x4e42ad889d046e 0x35a11bc1170dde) (w 0x1cdc2a3851b0a3a 0x7640e5855b195e 0x35e08b81d70baa 0x3cc4dd8cb307f5))) (q (q (w 0x4e42ad8c05023e 0xac426b807484a3 0x94439b82550156 0x1db460383531a56) (w 0x1bbc034823701ae 0x156c36c87170c9e 0x1d608b80e50272 0x19406081830a8d)) (q (w 0x19632286bd0ab6 0x58c03281af0a8d 0x156c1468b5f049a 0x1b9432284e70272) (w 0x4e408b855b0572 0x4e42ad888480cb 0x45c03280690572 0x19627381390ab6)))) (q (q (q (w 0x34ca06bc4e7195d 0x147437686e9052e 0x35c37881b10a36 0x72c35f86eb0b8a) (w 0x1cc206bc1d703b2 0x194438c86dd02aa 0x10d20aac1d909ce 0xde41be839905e2)) (q (w 0xfec1a784d107be 0x159c2c3859f0e9a 0xe9c2738a8f0ada 0xebc0e981cd03b2) (w 0x19320b1c1390ab6 0x16dc324864b19da 0x32fc1ff41838c86 0x1c420d7c6d10d9a))) (q (q (w 0x6bc0b1871312da 0x147428b81550306 0x75c06b81b10a36 0xe9c03281cb03b2) (w 0xe406280e500ea 0x45c017801b003e 0x47a00fc1390ab6 0xbe2a181b704e6)) (q (w 0x7c3798b29022d 0x45c06786e28073 0xe600f870d0072 0x183a032cc95022d) (w 0x1c3401c812b14fa 0xe600f86c7010a 0x3a03ac9fd0509 0x192062c7c7134e)))))))) (q (q (q (q (q (q (w 0x1bcc01c84e70aaa 0x9544b44039803e 0x33f4387406583fe 0x325c33e80cf956e) (w 0x1b8c3798117050a 0x7c01c82a501fe 0x7c56b811681af 0x1e7c06588ae81cb)) (q (w 0x7fc14287c70202 0x1162072c01f01ca 0x2b7c383831b08d2 0x834387870b0a32) (w 0x1e7c686827d156e 0x45c12e88270092 0x95430341558d8e 0xa9c2a0853b15ce))) (q (q (w 0x39456b81550e1a 0x45c04286e301ae 0x35e01c801f0de6 0x14543858a910e0d) (w 0x7d438740e58a26 0x8c2072c0ff01ca 0x5ac38280e50f6a 0x21414281f3046a)) (q (w 0x19f407f8541022e 0x1bcc33e80c7054a 0xe406b812b0c1e 0x24943cf40e5803e) (w 0x1c2c38380cb0192 0x1e542898515115e 0x3fc07280cf050a 0xe406b812b0c1e)))) (q (q (q (w 0x151a01cc01f04ce 0x1f9c2a340cf8f32 0x33e27a80ce81af 0xbdc33e84f501ad) (w 0x4ac0a4860f019e 0x121c363867d192e 0x3963cc88fe819f 0xeb20aac7e711fd)) (q (w 0x1b1c0728155006e 0xe434b86e300d2 0x5560428117003e 0x75c38489bd0b91) (w 0x58e36381cb03b2 0xa4430780370e1d 0x1c2c0b182b9051e 0x1edc27884ed0e0a))) (q (q (w 0x1a5c36381550a7a 0x45c00f86f30072 0x10e41c04155810a 0x1b8a0c1c25d02c7) (w 0x39600f811701ca 0x1b1c072803701ad 0x21408b86e3090e 0x7c0aa812b0c1e)) (q (w 0x1d8c02a81ec81cb 0x6a44a88a050f26 0x1edc278825d0e0a 0x4ac0a4860f01ca) (w 0x21437180cf02aa 0x7c37986c7022e 0x1c2467685c8819f 0x1b1c0e581d903ae))))) (q (q (q (q (w 0xbe034802e81cb 0x145c38780e50dc6 0x1474383851b0e16 0xfa4640853681cb) (w 0x394095860f0562 0x1a5c06785170e1e 0x7e00f81170072 0x270201cc9c50e19)) (q (w 0x2612067c55b0286 0x156c68f40e59496 0x52631686210c56 0x17ec07f8c73050d) (w 0x18ec3158487019e 0x52461d863102d6 0x187c31186210c76 0x32943914149803e))) (q (q (w 0x17ec0a18b5e82ab 0x6be31c8cfd048a 0x6ba0d8c5190c6d 0x6be00f862919ce) (w 0x18820e9cd0516cd 0x524311801f035e 0x2bc43194149803e 0x3141068636835f)) (q (w 0x209c316862909da 0x11431541ed84ba 0x18a406287fd008b 0x7b60f6825d104e) (w 0x7b43df855b035d 0x3fc52441af8c76 0x18e41d382bd0bf6 0x7b60f6862d0c76)))) (q (q (q (w 0x7d63b68acf0dfd 0x230a11bc20d14ad 0x2b9431b4251841a 0x18b42ad863304a2) (w 0x32c064858284a3 0x3034106819b115e 0x18d45d6862a8337 0x229422e889b08ca)) (q (w 0x7b42ad862904a2 0x524311801f0c3e 0x275c31d4149803e 0x188431684f50ab6) (w 0x141a0f6c6330902 0x349431c885b19fa 0x946316855b03da 0x2aca134c01f1865))) (q (q (w 0x5ac17884210802 0x18ac27a80890c62 0xa3632a862084e7 0x1d1214bc2630f89) (w 0xa5c31b42f788ce 0x9a4526828d0a26 0x18ec17b86290c5a 0xddc047428d803e)) (q (w 0x12a41a6836505d6 0x18ac31885010862 0x1142a185131876 0x23e31c8245074e) (w 0x18a42ad863b051a 0x18b427a86270c3a 0x16d412882f70c42 0x187c0ec863503ae)))))) (q (q (q (q (w 0x2d22146c1cb003e 0xa34033846506ca 0x18a431a85b504a2 0x75c0ec81cb0c46) (w 0x94600f861f0292 0x156c12283a70a01 0xcce27a8746851b 0x18dc27685130089)) (q (w 0x188c31d81af0336 0x94400f861f0c5a 0x230c2408236808b 0x1194452419b8c66) (w 0x34943df819b035f 0x76431186290c6a 0x187c2ad8251008a 0x17ea022c149003e))) (q (q (w 0x18ec0678149854a 0x2bdc1ab8ca4819f 0x9cc31b419b8b6a 0x52211bc9670a26) (w 0x7c0674149857a 0x18ec1348236819f 0x7b4316862109ea 0xbdc047801f0c3e)) (q (w 0x75c0f686350b6a 0x13d406781cb03b2 0x187431386210c76 0x156c31686230c52) (w 0x23e022801f0c3e 0x33e33c82450ddd 0x1a143ec852f0d05 0x7b663a84f50022)))) (q (q (w 0x19ea11bc7ad0e01 0x4600886f709e6 0xa2c2ad8ba10bf5 0x50c2ca42518552) (w 0x156c31085fb0c72 0x94600f825084d3 0x349414582a904d1 0x188c00f861f04a2)) (w 0x23e0478045003e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(8,15436529783),(9,12483739734),(13,12886425686),(15,864786796234940447),(16,9187577560622870315190),(22,119309226336310),(23,37177383804452262679674911),(27,9335174004267614970009),(28,9150161588389833080887),(32,66498447197151379519078544),(34,58035376100984369489387578),(36,828762947488784519),(39,15906463915),(45,9150639005139001606187),(48,1135007169910759478),(50,1035930730914758809),(51,1139543212648169648),(53,1582191371073917348503010435743750),(58,56826413405859704702500895),(61,4538191809097368862745),(66,105564794527897),(67,55011437846589617647779854),(68,133606435250206),(71,58035154740055484974768186),(81,1099011912359174291),(82,138546719973406),(86,7859033637662647066764),(91,1012654900665982928595003260938),(95,102816619372694),(98,58639839069355527435075730),(103,1116992768381034553),(107,1116998268892397678),(108,1121524415822954592),(109,391843957598208031),(114,616566985905080864280528928921),(116,123615100178952994481725446),(119,38690090848697359412887599),(122,16980517069),(123,131950053400672),(125,842259452384034902),(130,102265051635847),(131,576527829425381423),(135,55617339886204340199088142),(137,5132066185525811697936642084176025),(139,1425454),(164,57128644622078081518542878),(170,76170812696489732319338510),(172,562982392370028573),(174,1085494517279621265),(175,1121528813870317752),(176,100065759379479),(177,76171514199764862173118640),(182,139101174423728),(183,194620672491619),(184,626470506366937841476809498769),(190,806192165813674015),(191,75264524425910794151272601),(193,623997044324473750922120790169),(196,95663283232783),(199,264949393987743655112111964166),(200,576529479699931243),(201,2150098843603310626698781677142022),(205,43525129972302832369786910),(212,1121523314298642585),(214,12550873245),(215,9335137998012866322615),(216,133049162227742),(231,12685074598),(232,355810761995796494),(233,9335174026809885286553),(234,20771215915288153484462613427749511202),(237,648580472037040158),(238,132504104624303),(239,15704383574),(246,4868362667587340849703161929850940),(250,16644980855),(253,8523265060698026549423),(254,1378164162030886930),(264,486447590205251631),(274,55009666959184380121309201),(277,1135039059975954544),(278,138550948839510),(279,133603012305046),(283,138550679928951),(291,37783101264002722010882080),(309,76473745663677917744791705),(311,6604483876370457780271),(314,133605830877331),(326,36574359943371621388525623),(329,4243021385370123362333),(331,136905506881689),(332,123617277192009961460531234),(334,307039355139028683867243692060),(346,1085484072456175761),(350,563003285641371677),(361,15705358563),(366,128107668996248),(375,4353868498393367126038),(378,72846525446946367144100034),(379,1085496716571312273),(380,13423403142),(381,133603280773290),(383,8117414157133615939737),(384,7301964598591474088643648282755110),(387,127008761258150),(388,133049161990203),(390,136903694885065),(393,9335043381186522202265),(395,1486246156249423882),(399,128656552321162),(402,1044962121707233446),(405,129207784546474),(406,12886081569),(407,128651115544635),(409,33249260510082084012220463),(428,79172421288017),(431,15571148995),(432,131951059804241),(437,14832591033),(438,1522279351851835410),(448,76171514199765411928932528),(449,133605831123122),(471,4722911471756173189152),(473,1139547611030438076),(474,9039769390060271616064),(481,72540271980258167796006942),(487,138550948356126),(496,139104530301141),(501,576523981604708411),(503,12550750362),(504,5050775591933518584233117515907119),(507,106115489857689),(508,12953297049),(514,544999333096251417),(515,508960090112655377),(517,136903694917816),(518,16242229475),(519,16242262243),(520,124804368777350),(521,72846525428928117055299758),(522,102265320087638),(523,1675405039932162132),(526,601711705544336743432958910638),(527,299617156988200271334299263014),(530,1094478076094660755),(539,4464621031976145264719),(545,76171477306280015973630128),(549,75264524651099022461124785),(560,16980476089),(561,436896998114123801),(568,75264635363083714307678375),(582,1139547611231649980),(585,9335137998562622144688),(589,139104932995102),(591,130307833077937),(602,35667628734704399327617046),(605,131957100691567),(606,76473524199153047258488986),(614,396364600662482975),(616,123314123386407213708361757),(620,106115556663326),(636,139104530178231),(655,15053101678128404447290),(658,75264192600716640590872729),(660,9335174031211086110920),(663,563012083009683516),(679,833234654902837280),(686,1094499511604994134),(687,806209208176656406),(690,15089733908562725388294),(691,1842027226129039394),(692,1134992876326101023),(693,1116958681439920143),(694,1769969632091111458),(695,1121530462466408600),(696,14905527725538728034362),(697,3187043),(698,1139547611231617208),(699,1058442681200525451),(700,4612230989720387510304),(701,76473745668180420343644348),(702,3186995),(703,783706608773414958),(704,8670843516337842946223),(705,80273610948638),(706,2028448957264014187361744988487686),(708,14942313105852063088706),(709,15052993570294320398402),(710,139104932790425),(712,19608425380136932850978873927885439042),(714,4722911454162711928864),(715,1035908187906162790),(716,1089951383434608754),(717,1080944184179867760),(718,72542264228618128427761696),(720,133056611369071),(721,16107036719),(723,1116972981198831736),(724,1053922586415644778),(725,102816619511965),(726,391845605254864921),(727,436892596644823057),(732,76473745654662473696542925),(750,136904768463032),(766,9150404781668655554592),(767,1116992773347090489),(772,4464621029226963206169),(813,8375353294700285845542),(816,1116998270905163831),(817,1094503364929478830),(818,70376462573671),(819,1012661248707141040763291541518),(820,4722875442960026304529),(822,8855306453475109748880),(823,819738700904062999),(924,783705507583754289),(926,508960089509019718),(927,15435964527),(928,121510599205058),(929,1139547061341741273),(932,1094503917638443206),(933,74962367014719950362837190),(934,436897547735801887),(935,1080943081916342302),(936,436896997308817433),(937,15839617219),(938,100615380738099),(939,106115221422237),(940,1058448728514674830),(941,4058747597217511890986),(943,828762948495417479),(944,136905506881719),(946,1058439924568932382),(947,833236304170287136),(948,1085463728873414798),(949,15436030071),(950,136355683164247),(951,16644882551),(952,1085497268072161446),(953,136351656632407),(954,16644489335),(955,481917598943272974),(956,134705946517679),(957,4722911471756710117408),(958,8965991420966902775942),(959,9335174029561080250551),(960,247715573772001294),(961,436879402505281550),(962,1139543212648366288),(963,3210089283434741751825),(964,1139547611231568050),(965,1139543212648317130),(966,851266649557827642),(967,1121530463808848073),(968,80273610948694),(969,106663165255814),(971,105565599572026),(972,16913006721),(973,1134987379708313724),(974,864771402066083904),(975,80273610948704),(976,837749804301860922),(977,138555109113975),(978,105565331054656),(979,12214788126),(980,819735405792378934),(981,1116998272918667321),(983,1040432131183337622),(984,139103053611202),(985,136351656386614),(986,1116998272918749241),(987,16643973216),(988,563016481593065532),(989,14315123807345938333762),(990,136351925067834),(991,16643973150),(992,136351656632350),(993,16107036702),(995,103366643826827),(996,1062978718233223343),(997,1117025761380720704),(998,1116998272918937664),(999,136351656632416),(1000,133053792837696),(1001,1085473625686343855),(1002,1139547611231699122),(1003,594257162760989823868848177176),(1005,9298280537558256320614),(1006,1139547611231748312),(1007,1121524407836917846),(1008,16913465473),(1009,16644055070),(1010,16644055153),(1011,16644571265),(1012,136351656714294),(1013,1058449279075868826),(1014,1080925485367738382),(1015,1053912689737121839),(1016,9335174031209743712409),(1017,1053937978907246710),(1018,1044962120432017583),(1019,1040432130981970062),(1020,15435948062),(1021,15704383518),(1022,1135007723424800798),(1024,576529479699947630),(1025,8929061886975671803965),(1026,139104530219191),(1027,105564794118208),(1028,15503745190),(1030,7084081197443707306006),(1031,15435948118),(1032,80273610948686),(1033,1053905541636317280),(1034,7563885732483294199948),(1035,136354877939814),(1036,842269899086766219),(1037,1117025214578606256),(1038,3210089279036695240729),(1039,16241320039),(1040,1035930179346415643),(1041,16644964481),(1042,869297544769233071),(1043,842274297670213779),(1044,132505715417264),(1045,102816619552907),(1046,76166901820108519420198937),(1047,4612231017210057261081),(1048,562985691307573277),(1049,38690090871222504845148185),(1050,828762948562706567),(1051,6494024117452704669832),(1052,8523269561548874842287),(1053,1139516821147631786),(1054,36876591452328370553446455),(1055,797197610338566158),(1056,12550873242),(1057,38690238463185095320100893),(1058,6567734513308464062525),(1059,4058765613814977445902),(1060,8633918497494601515146),(1061,1094477526070509718),(1062,43525498965730549813264398),(1063,8596759265629327753272),(1064,1135043453391888414),(1065,6161744005855072501830),(1066,136902151209120),(1067,4501523500931586908202),(1068,4464643538426188316697),(1069,42041581916067197444875534144346185760),(1070,797207507151323168),(1071,806209208243904534),(1072,851250702679736352),(1073,69823804902845401987997718),(1074,842274837291589654),(1075,463901001410535438),(1076,9150422825756194070571),(1077,1139516821147566234),(1078,38690090871222504912248857),(1079,4058747597217444741134),(1080,1085497266260017296),(1081,129207784038539),(1082,4722911454162376327200),(1083,1139543212648317098),(1084,4722659249284775673885),(1085,126451287154774),(1086,139104597278781),(1087,1139544862318485724),(1088,864757652734271518),(1089,1116999922856960055),(1091,4353683833214512390169),(1092,4353949547791953354774),(1093,576527830432268335),(1094,16980476124),(1095,134706416476306),(1096,1085497268072218825),(1097,851250702679670816),(1098,1135040155125456974),(1100,1139544860908855483),(1103,38690090871215907775381529),(1104,15704383535),(1105,4058765613815044628518),(1107,106115422896282),(1108,995414828352340162),(1109,995365892903272480),(1110,977397681063780546),(1111,100617260572822),(1112,16712007896),(1113,4243233079294842822703),(1114,70424282919606135317520431),(1115,38690090848701209583083568),(1116,1121523865061171353),(1117,1058442130840731787),(1118,684627416971264024),(1119,12953452704),(1120,1094477526070542490),(1121,1053945679448522926),(1123,9335137998014409965762),(1124,1139547611231781084),(1125,1121502422369714342),(1126,1135039063265132714),(1127,132506923581645),(1129,42041886288399768483003783533719724079),(1130,4538335941879778246681),(1131,139100771729562),(1132,1139543212648243401),(1133,85214298890262),(1134,391830761847865369),(1135,1094498968359362743),(1136,101167351906451),(1137,576527830633832558),(1138,563017031550353505),(1139,127007620407462),(1140,3209999198797743497241),(1141,136905573990589),(1142,544971293066723360),(1143,508960089509019662),(1144,1121528813870252208),(1145,869298094524833945),(1146,16443203754),(1147,355801964828901393),(1148,265729972281516054),(1149,576527829895405623),(1150,5756068777307792465944),(1151,576527830432210991),(1152,576527830633791591),(1153,139103993348301),(1154,1099011914909311159),(1155,508966138500882511),(1156,129207784259723),(1157,8560117965864955469854),(1158,1094478076094898330),(1159,78617229123606),(1160,1121502422705299616),(1161,355801964828868625),(1163,105557411618831),(1164,869297544769020057),(1165,1094503914618151051),(1166,4353827965996116664351),(1167,436896994691334169),(1168,391843406298734618),(1169,61057026490673648194666635),(1171,1139544312159985847),(1172,869297544366366874),(1173,4722803380417313636369),(1174,37783470306985980824322080),(1175,846779546028187787),(1176,103366643826845),(1177,4353895520541424082966),(1178,4722929486155286315037),(1179,576527830432407631),(1180,136904701575369),(1181,698105773145972761),(1182,1094503917638443208),(1183,576529479699906619),(1184,1139540460714811570),(1185,136905506832567),(1186,9298240006267967471818),(1187,1139516820946133145),(1188,128654538793115),(1189,1058442130236776587),(1190,106114684551321),(1191,1139547611030438075),(1192,1040432681274515591),(1193,626472924403067052012930138306),(1194,1139547611231772903),(1195,4722911482202070376473),(1197,116009685147786),(1198,128655075172406),(1199,265742616665235481),(1200,109413756493959),(1201,38689795687284131098124336),(1202,133056611442766),(1203,549504033108009025),(1204,1035929081647349934),(1205,4353868498392762802201),(1207,133606435250386),(1208,544999334170386520),(1209,4353895520541424107599),(1211,563017031550378094),(1212,139104932552859),(1213,623996738956680505276966297632),(1214,4722803382616940863517),(1215,562985691509030944),(1216,1121502421899804825),(1217,9335174031210750476482),(1219,8523413676186859257991),(1220,3209999211442194341917),(1221,136905506963639),(1222,1121530463808970968),(1223,1139547611298758872),(1224,1044962122311205058),(1225,586850076478031976435410927754),(1226,9150666051479267770566),(1227,136905506832571),(1228,4353900032388126924879),(1229,83015275634702),(1230,1094477526137757862),(1231,1121528814205984976),(1232,15435948079),(1233,544971293066526745),(1234,436884901674221593),(1235,101167352135815),(1236,1121530462130938039),(1237,4353827965996921970719),(1238,9150422813659485626426),(1240,576527830432440399),(1241,9335137998015349522633),(1242,576527830633791575),(1243,4929066279031579908531194784342063),(1244,544988885588344857),(1247,139104597278905),(1249,72846488431803294284185632),(1250,576527830633791543),(1251,391848903789723673),(1252,8597223194669492920498),(1253,75264635322574957228515506),(1255,76171476923422911161360416),(1256,1139540462862344379),(1257,391843406298734606),(1258,576525630872313915),(1259,576529479699906667),(1260,851246854389039136),(1261,576527830231138359),(1262,139104395952333),(1263,544983389170819097),(1264,576527830432489551),(1265,139104932921527),(1266,7158129430352400441490),(1267,1117019160016011374),(1268,139104932790456),(1269,576525631207882859),(1270,136905372664009),(1271,576525631207882811),(1272,8855306451275415290000),(1273,9187564043226314383554),(1274,391830761847857166),(1275,8928800659505318387742),(1276,139104597278907),(1277,74960521966446731132665873),(1279,9187564043226314244290),(1280,1116981228408340506),(1281,103366643630131),(1282,121509458231453),(1283,436899747295928349),(1284,38690090632498186805313553),(1285,1085494518957547718),(1286,102814740168782),(1287,1085473625417711761),(1288,1085473625686147217),(1289,1062978718233125003),(1290,132506990485703),(1291,132506990485680),(1292,846779546028163211),(1293,76473524293741836458475694),(1294,6789226075715606405134),(1296,8295777898883607280199393268129810),(1297,139104932823227),(1298,136903694917815),(1299,864786790261981206),(1300,1053945679448563886),(1301,139104396075228),(1302,139104060244162),(1303,995407130697097394),(1304,106115489833113),(1305,126456051916854),(1306,1044962122311057582),(1307,8744815161660094955674),(1309,6715317473098133643318),(1310,1139544862318362829),(1311,12282282134),(1312,136905573728345),(1313,85214298890254),(1315,136905372786904),(1317,1044962122311344322),(1318,1121515617918664857),(1319,1121523862913605782),(1321,64877025058838),(1322,14564253847),(1324,977351494393790496),(1325,139104932954300),(1326,4612194984016132972623),(1327,132506788487198),(1328,5050916748228279694518374927654944),(1329,139101174431920),(1330,136905507012792),(1331,136902151209136),(1332,1058448728716075162),(1333,128651250065504),(1334,139104932921560),(1335,76473745668182069678317762),(1336,139104530170044),(1337,139104530301116),(1338,4722911471756239962137),(1339,1094503917571096746),(1340,136905506881729),(1341,4722803379867624931353),(1343,837769594638655542),(1345,8892150395978708860944),(1347,355810211233259546),(1348,4722875425365692899360),(1349,7449960534),(1350,14315123796898765725730),(1351,14905419607257471377442),(1352,1121529913650503867),(1353,1116958680366063631),(1355,139100771664029),(1356,78617229123610),(1357,792729752825897095),(1358,563014832191529019),(1360,1094503917571219669),(1361,139104597278899),(1362,8633913992245169733770),(1363,1085463728604979342),(1364,9150404799260976144438),(1365,1049458024417689794),(1366,8966176092743431454914),(1367,73450582312183234219262006),(1368,1121523865061171383),(1369,136905506963643),(1370,103366643761299),(1372,702614870398582801),(1375,8596759261230744076336),(1376,873796744135131270),(1377,1040432681274695830),(1378,752166012648308758),(1379,8523413684433464967302),(1380,1053944573828915243),(1381,8670987639222433071242),(1384,614076294640081469416294187040),(1385,102816686727191),(1386,6862837375892594237487),(1388,4058639506978097119249),(1390,1040455770549117063),(1391,1139547608614191257),(1393,8892308041209067618480),(1396,9335174031210079281335),(1397,1121528814205796553),(1398,8929021365024385925136),(1399,1139547611231772898),(1400,576529479699882031),(1401,136905574121651),(1402,563014832191553595),(1403,9664061455),(1404,4722875446807444717585),(1405,128102769434758),(1406,355810211233259542),(1407,508960090113040416),(1408,396364601467789343),(1409,1121502422637977753),(1410,7158183480145401471146),(1411,102265051004955),(1412,1080966175620202523),(1413,702614322387607579),(1414,8855274910680431263771),(1415,824256600088977543),(1416,6715123808968777523254),(1417,133605830893746),(1418,7158178970498392998043),(1419,138554371817681),(1420,1135039612953886896),(1421,4722803382616336891921),(1422,127008760971398),(1423,1094503917571063974),(1424,1035933472713662528),(1425,1094503917638443174),(1426,12550873258),(1429,4169459600052776476686),(1430,38690238350579157690458129),(1432,1139547611231781052),(1433,8486321976872633163830),(1434,106115422945440),(1435,6752197464743073595478),(1436,76473561182700542774075563),(1437,9335133471323024908448),(1438,139100771729578),(1439,1058470170803527855),(1441,1139544862251368636),(1442,96768768532615),(1443,4464548963385379913745),(1444,1139540461520175292),(1445,1121530463741853880),(1447,117112015749264),(1448,16443203723),(1449,101715094200350),(1450,1053944579198673062),(1451,73146727214986083770294298),(1452,1139516821147680944),(1453,553996086386753568),(1454,544988886594748446),(1456,1121528814205984944),(1457,1139544861982654658),(1458,1139532212565377168),(1459,139104932954299),(1460,9335174030111037694146),(1461,139104597278877),(1462,1139544862318485692),(1463,1094503917571219657),(1464,16644243545),(1465,83569393999950),(1467,134702523932838),(1468,1053925882802675799),(1469,1089954680358510679),(1470,96768768655499),(1471,9150675060328057798776),(1473,129208119345182),(1474,129200267509790),(1475,106115490046128),(1476,127555698098265),(1477,58639839069350577686372486),(1478,563012083009585200),(1479,6715317436811363737627),(1480,1121531011081502914),(1481,8929215040155234287762),(1482,1116992771736944750),(1483,1053900589001482255),(1486,7969822190145430036616),(1487,576527830432440367),(1489,139104126623791),(1491,14564303000),(1492,508960090381475872),(1493,68727597850734),(1495,544988887132012576),(1496,72846488431799445993488416),(1497,563014831989858363),(1498,508942495779250208),(1499,549504033309442145),(1500,576523981604872279),(1501,100617059221639),(1504,1134986279256858705),(1505,702640713217220636),(1506,79171347423262),(1507,4612231017210392829981),(1509,8596714223584733315110),(1510,103916198355094),(1511,1135033558256771143),(1512,16107036779),(1513,101167351849095),(1514,75264635363083714307678358),(1515,7158129430351393734795),(1516,1117024664487215270),(1517,62127843434526),(1518,106115490046112),(1519,133606769811486),(1520,1062978719843827886),(1521,9150675058121249792105),(1522,1135040155125456982),(1523,9002857885867223261337),(1525,106115422937264),(1526,1139544859566686396),(1527,990909029567119507),(1529,1085486821436424344),(1530,846779546229465235),(1531,1053948428227633326),(1532,6789226075723660451986),(1533,1094498966815842487),(1534,8855085744102180585504),(1535,7121289990348647784615),(1536,4612194978516896579613),(1537,102816283967627),(1541,8670811983992216232071),(1542,1094478076094898346),(1543,1094477526137757831),(1544,102816686727318),(1545,133049296576598),(1546,55011438031285035555545120),(1547,136901748514982),(1548,508955138552217617),(1549,8855085744102180618272),(1550,8855504632750777385130),(1551,102816686727334),(1552,1121523863114940586),(1553,824254950485901447),(1554,102816686727303),(1555,702630267856855070),(1556,842270998262898835),(1557,842274297670353043),(1558,846779546565165203),(1559,1040432681274720431),(1560,7449468958),(1562,16308363294),(1563,56630687883294),(1564,4722911471757045719072),(1565,127001982623774),(1566,4612217506962810355762),(1567,136905574121665),(1568,103916131205270),(1570,1035927975088218151),(1571,139104932995265),(1572,101167352037523),(1573,8928778133259636375584),(1574,4243237584543737667631),(1575,9187564043226314096814),(1576,1139547611231748280),(1577,481918149437243418),(1578,8892285521561394888849),(1579,1139544861982597307),(1580,128655343706227),(1581,1089997561647743031),(1582,100065758928919),(1583,517946396499173398),(1584,549505682912428129),(1585,8633913992795529732231),(1586,102264782405655),(1587,79167052046361),(1588,139101174431904),(1589,9150620988537844391975),(1590,4058639521273291857951),(1592,139104530219195),(1594,133053121749079),(1595,133056611459195),(1596,4722659249834464370713),(1597,138554573168781),(1598,16443244673),(1599,7449870383),(1600,16443097184),(1601,6442901527),(1603,134703195054263),(1604,4058639506978097119263),(1605,355810761995763743),(1606,432371955661062175),(1607,52779779743782),(1608,211686776753012753),(1609,576527830432407599),(1612,995414823251222560),(1613,16241319991),(1614,4612194984015730008111),(1615,869298093920878737),(1616,1990851),(1617,1099011913835569335),(1618,463918595744325646),(1619,1139531664957341872),(1620,47282154250255),(1622,576527830432489579),(1623,4612217503663067242555),(1624,1139539910891790493),(1625,123315045737123898500644930),(1626,9150666051479267631279),(1627,103366643630227),(1629,120960373571611),(1632,1058470714988478519),(1633,783669768019501078),(1635,702630267856855126),(1636,5111766419975937212687770565918770),(1637,53332085841953),(1638,797205857883873312),(1639,1121530463808970936),(1640,5608247094854249865230),(1641,132506923409578),(1642,562985691509096480),(1643,1121529914053157048),(1644,134156727853234),(1645,702608824829468699),(1646,129205167055002),(1647,136905506644123),(1648,614064203389605455562132611097),(1649,9187527987483609186358),(1652,4722875449006535335984),(1653,126456052375695),(1654,76473524293741833975365777),(1655,139102986404025),(1656,9187523495984113320089),(1657,133049162055739),(1658,387327162220494865),(1659,9335174003169915248704),(1661,47282154364943),(1662,16980074653),(1663,1139547607473004640),(1667,58035376159547660138668096),(1668,72542633213047995821056064),(1672,36574359938868021761269782),(1675,4612230989720118886429),(1680,5755735464206055759894),(1682,9335173933341664993310),(1683,265729972281516046),(1684,2914851301864795004957),(1688,6862891399844924219406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2902128c2a50089 0x9442fd82bd190e 0x23c12e863b0c52 0x7cc61e408f803e) (w 0x18ea128c40110a2 0x18b431c83a70292 0xa9c022801f011e 0x11600f8623008a)) (q (w 0x207c37b84ed0e3d 0x30c4657863a811f 0x9a623284928293 0x11400f81490c3d) (w 0x9ce31480368293 0x2a2459884650c69 0x275428d86330c6e 0x17ec0a1828f12ce))) (q (q (w 0x3ba139c55b04e6 0x281c2fd40ef86aa 0x119429c83d307d2 0xe9c2ad80ef0c6a) (w 0x18dc04486310c56 0x9a431a43378c66 0x18cc19b81cb03b2 0x18e44b3851d0a36)) (q (w 0x187c3148c3104e6 0x99c00d8085003e 0xcca134c149008a 0x2bbc31882738802) (w 0x18cc31586370112 0x18844b3851d0a36 0x114133801b1862 0xcce00f861f0292)))) (q (q (q (w 0x146c319826b0c6d 0xccc12e89670a3a 0x1140a48c310c52 0x28aa199c01f0c3e) (w 0xac42fd8a0707a6 0xe9c2ad80ef0c6a 0x18dc04486310c56 0x33b42da40ef8c66)) (q (w 0x72c0ec81d70c6a 0x146c319863701de 0xccc31c89670a3a 0x7c30f86291862) (w 0x9a402282670036 0x34943df40ef8292 0x2c16b8aca8293 0x60c31a41d785b6))) (q (q (w 0x18a43d387bf0c62 0x187c0e581d90292 0x99c00d84f1003e 0x260a0a4c0ef008a) (w 0x133c667863511a6 0x2d4c31485450ab6 0x60e3d387bf0352 0xd341b1832d07fd)) (q (w 0x2934295845d133e 0x333c485850f0992 0x1efc314854114be 0x9a6278863116a6) (w 0x14bc12383f31719 0x18ec14882690c6a 0x18dc04486330306 0x13c427681490c62))))) (q (q (q (q (w 0x7c30f855b0036 0x116077804504ce 0x3be37184871145 0x14d2072c43901c9) (w 0x11431741499902 0x98c628401f803e 0x11945378784808b 0x1e942a341838872)) (q (w 0x9a60838656848f 0xe72199c55f0fa9 0x2c8419986b9074e 0x1adc35686ab018e) (w 0x9a428a85190d76 0x13cc31286b305a6 0x9a632b86b102d6 0x41e33981070d61))) (q (q (w 0x9cc48186a915bd 0x2c841ce83a70d72 0x13cc24286af0d56 0x19cc31280c70d62) (w 0x13cc11a43338d5a 0x131a19bc0c702d6 0xda419b81f304e6 0x1aac0638b21073e)) (q (w 0x1aec28986b70d5a 0x1abc13481070666 0x13cc32b84850c4a 0x41e00f86730d62) (w 0x31c1ce83f51949 0x1aac48b86ad1642 0x19cc35884f30c4a 0x7c32b81070d5e)))) (q (q (q (w 0xef415384bc820f 0x2e7c32b42698796 0x147467b868c84e7 0x7c35987a504e6) (w 0xcde09689d28667 0x1a3467e83398c0a 0x245c24085470a3a 0x19cc31287cd0cae)) (q (w 0x1acc19986af0d5a 0x12041234333803e 0x1aec28a801f0cae 0x91e00f86b30666) (w 0x1492199c8070a8d 0x74c35d43519496 0xd8e28d85130d1a 0x134c01043758d52))) (q (q (w 0x1e9419983750d6e 0xf421bac01f048e 0x13bc199437d86d2 0x41c1ba84090d6e) (w 0xd8c00f8673048e 0x1aa41ba84090d6e 0xd8e00f8247020e 0x1ab2199c7cd0665)) (q (w 0x146c3468cfd0672 0x8d40b28bd88673 0x195c48b812304e2 0x286c31286ad018e) (w 0xce435b840904ce 0x189432b89170f9a 0x9c635783330ce6 0x33f4302812d0ccd)))))) (q (q (q (q (q (w 0x1ab4138868d0a3e 0x1a9c32085210672 0x111c31286730d5e 0x9c61998657122e) (w 0xe0a19cc43b1469 0x1aa419c82eb040e 0xce620488cf0812 0xbb44a282e50e95)) (q (w 0x10244778349062a 0x1a3419c86b506aa 0x1aec28985170d6e 0x245c1b1833304e2) (w 0x195c35786ab100e 0x91e1238107003e 0x20f2022c4390089 0x60c2648c4f0802))) (q (q (w 0x60c0e9868c8307 0x11435b8c4f081e 0x1e643f385570d6a 0x41c123853b0a7a) (w 0x7c35486af0ce6 0x121427589ea820f 0x1ac20c1c01f0cae 0x1aea0e9c6571926)) (q (w 0x147428a868d15d2 0x1adc35684f103a6 0x1acc35881070306 0x24020c1c01f05a6) (w 0x1943464247890a 0x41c123851d00cb 0x195c35981830d72 0x195a0c1c01f0d62)))) (q (q (q (w 0x192123c4eb1926 0x1adc35882470a36 0x1e72032c01f020e 0x1a3460788271236) (w 0x9ac123c6bb0a2e 0x121435484f10a8e 0x7c32b86ad04ba 0x2cc4064271820e)) (q (w 0x1e1418780e28667 0xbac35a843111b2 0x132426a897109f6 0xccc1cc83690982) (w 0xbc427286a91206 0x38e1d386ab0d62 0xc3e35589330d61 0xc3c05988530479))) (q (q (w 0x139424280e30802 0xe9c35586b105e2 0x2140e98255048e 0x9c435c84e50d5e) (w 0x41c358818300ca 0x7c356801f0cae 0x38e096860480cb 0x18140c1c12d1a4d)) (q (w 0x2e4a01bc6a9006e 0xba41f2831b0206 0x209c0248adf0f3a 0x189448b80370d1a) (w 0x1e6432b86a9010a 0x19408387e704ba 0x130201bc01f0d5e 0x15d426783b70a52))))) (q (q (q (q (w 0x1f9c12e8799006e 0x1942ab86b5020e 0xde169801f0d5e 0x9ac206890315bd) (w 0x1e64354803704ba 0x41c03287e7003e 0x201c5dc86b6806f 0x3422024c6ad0d66)) (q (w 0x260c022843108ba 0x19635486af18a2 0x41c12e8cd7006d 0xd442188a5c83a7) (w 0x142a123c6ab0d52 0x26743ce842316a2 0x100464e868d104e 0x1aec0e986b5048e))) (q (q (w 0x195c357804900ca 0xdc12e89510352 0x7c35986ab020e 0x11420780e48093) (w 0x1243cc85570d6a 0xdc00f86a90d5e 0x240c0898b1c808b 0x14e2024c25d12a2)) (q (w 0x8e456f8469042a 0x1aa40d487b104ba 0x19421189e280cb 0x2002024c6a90092) (w 0x1aec40386b70fa2 0x194204898a80cb 0x21400f80450092 0x1e62032c107006e)))) (q (q (q (w 0xdc02280650092 0x116042801f020e 0x12043f389eb0d6d 0x1ab427386570d66) (w 0x12600f80450d72 0x147434682a71a0d 0x254406482730f3a 0xdc0838049045e)) (q (w 0x1ab427386b30fce 0x95400f80450d72 0x26d43564049820e 0x11435c87e700cb) (w 0x1aec28a86570902 0x12600f86b30092 0x1f2c042c80701ad 0x48206bc01f008a))) (q (q (w 0x304430280b3025a 0x144c34686bb19fa 0x1adc08380d70a36 0x195c48b86250d5e) (w 0x146c34640d7803e 0x41c12a80d68227 0x1ab4273808481af 0x21600f80450d72)) (q (w 0x1a3441383b51209 0x21449386bb0a2e 0x1024083801f12a2 0x216024803701ae) (w 0x1aec5fd85170d19 0x139c0428547124e 0x1ae43f381070d5a 0x102400f8807008a))))))) (q (q (q (q (q (q (w 0x7e024803701ae 0xde27784eb0d01 0xde01b8c5b0d0d 0x1c1c38586650e09) (w 0x12601b87f2808b 0x3164350851d0e4d 0x311c024894f010b 0xdc3f740d7803e)) (q (w 0x1bf428c86f8820f 0x74e10c88c28353 0x4940d4885b16fd 0x41c04282a3058e) (w 0x11408b801f01ae 0x35e0638234808b 0x1a7c0fb80130c6a 0x41e2ab868502d6))) (q (q (w 0x2bdc1b08ca50df5 0x41c15182c702a2 0x311c375872d0e3a 0x18e2083c557006e) (w 0x1a8c0fb801301ae 0x6e2117c5530fd2 0x72c0f4824795ee 0x1ccc117826b96b2)) (q (w 0x154c083882318d6 0xdc08b88a1003e 0x12446264107808a 0x1c2433e816b01de) (w 0x320c11a40ef988e 0x72c0a88246845f 0x1a5c1518b59058e 0x3be33e816b01de)))) (q (q (q (w 0x8be0b581f7045d 0x9ac34b42718cfa 0x5ac077882304e2 0x1c1c33e870b0e0a) (w 0x228400f8045020e 0x151a022c037022e 0x97c02240ef810a 0x88c0e94045803e)) (q (w 0x146439541078a16 0x1cd2135c51303a7 0x122138c72713ae 0x1332024c04504d6) (w 0x9c2135c3a705e2 0xdc08b88a10092 0x35c31d4049808a 0x5ac35281f7045a))) (q (q (w 0x2f2c08342718d16 0x5ac2018271020f 0x1a2c39187350e56 0x99401b88a10a9a) (w 0x41c34b42718fc2 0x1c140b58403045e 0x9c4383867d0e16 0x11402487e104ca)) (q (w 0x45c450801f006e 0x11604287f2806f 0x1260228c750025 0x1be2083c2a307ed) (w 0x8be341863313a6 0x16d431c835716b9 0x31d4277867a84e3 0x8bc28c854704e7))))) (q (q (q (q (w 0x41c092815115ee 0x12408b88a1003e 0x1cac27788008093 0x1244f588a10d06) (w 0x28c2024c1171142 0x9cc024422f8542 0x1a1c64d80448093 0x1a419b40458092)) (q (w 0x1a1c08b86fd0c6e 0x1bb4022822f0c2e 0x276a022c01f0092 0x1c1c33e870b0a32) (w 0x11608b88a1008a 0x1cac3928c470e51 0x251c584827a8093 0x1a1434f818d03ee))) (q (q (w 0x9e2117c265188e 0xf44076888f10fa 0xc7c1fc81050c32 0x1ec4001800513ba) (w 0x8d40b28307163a 0x21a40fb8013018e 0x1a2435186db1046 0x14ec08b822f0fc6)) (q (w 0x154c2a680490a7a 0x103c01b80450aae 0x3943984105803e 0x15342ab86df0fc2) (w 0x1cb46238732845f 0x155c2a9822f020a 0x11401b840f003e 0x183c076827a820b)))) (q (q (q (w 0x63429d862f07f2 0x1c22139c70b03ee 0x1c3c3f0854b01ca 0x19f4139869681cb) (w 0x45c00f81050e0e 0x31c3f64105808a 0x311c34286350df6 0x17f437f427395ee)) (q (w 0x41c092815104e6 0x45c2ab8553045e 0x103c01b8105008a 0x104c5ac4107803e) (w 0x33fc411814904be 0x1b1c072840f0546 0xdc0228105020e 0x60a01bc01f081e))) (q (q (w 0x1ba4319861300d2 0x97c63440458d3a 0x19c44e9862281cb 0x1ba2082c0450a3a) (w 0x3442083c6930a3a 0x1dd43f74149818e 0x7c62381170307 0x9ce156801e845f)) (q (w 0x15d213cc01f07ee 0xd840c1826514b2 0x8bc13c812502a2 0x60e01b8117003e) (w 0x8be351851d0e51 0x9e6319851d0c45 0x9ee09681370b65 0x54413c8af7020a)))))) (q (q (q (q (q (w 0x60c1fc801301ca 0x1f8a0c1c117003e 0x154c35186191a4e 0x2d0a18dc11715ee) (w 0x311c2678333855a 0x5340a8831b066f 0x7c0c180e5024a 0xa8c3314183806e)) (q (w 0x60e00f80370306 0x130a0edc1db0c69 0xb4a18dc4d3042a 0x994163831b19ae) (w 0x85411184c28637 0x9e413d897a8673 0xfe400987750fe6 0xc6c0c182cb03d2))) (q (q (w 0x7c12f801f006e 0xd8e21c82d286a3 0x2f0a1bac5170d39 0xe7e1ff8bc1126a) (w 0x494269850d0742 0xdc1328151029a 0xeb600f83510306 0x5441d6897b0025)) (q (w 0x7c1a88125029a 0x3b447b43518306 0x186c2eb863b075b 0xc6c092814d02a2) (w 0x15343f086a50de2 0x60c01b801f06a2 0xd461fc801e8637 0x1f6041807d0675)))) (q (q (q (w 0x20e28e85150d49 0x8dc27a8a3b03d9 0x1f406e80b30736 0xda452683c9077a) (w 0x131416d80130742 0x88419c89f10a1a 0xdc1a884d3042a 0x2604236819f0516)) (q (w 0xc6c00f8265058e 0x1534398407d8306 0x15a431d419f8aae 0xcee0cf87f283db) (w 0xd46338851d0d05 0x9e41a883a71355 0x13141b4833b045e 0x1dd41fb82150446))) (q (q (w 0x1f401b801f0026 0x1c9203ec1830636 0x41219dc69f031a 0x67c450854715ee) (w 0x5440cf8013182a 0xc6c03e8125029a 0x1f60c18117003e 0xdc00f829f0cc5)) (q (w 0xa7c1fb403780fa 0x4160cf854680fb 0x60e31985150c75 0x19f44c087e10071) (w 0x172402f87768073 0xe40e581e90637 0xe634b851d01ca 0x183c3178af71a4d))))) (q (q (q (q (w 0xed6092814d02a2 0x1bca1ecc69701ca 0xf643878a9d09ea 0x1a5c1da80390e12) (w 0x1b8c08b88a1003e 0xe601b867d0e0e 0xe601c807d003d 0x49433e8c830241)) (q (w 0x54457b80370c5e 0xde08b801f0072 0x16ba01cc0010de5 0x18cc2e7861301da) (w 0x1ef21dac69d0dd2 0x7d42a343d98eee 0xdc12c8a6287bf 0x13e429b43e3803e))) (q (q (w 0xfce0fa83ed89ae 0xfd62a987770d45 0xfcc2a383ed0109 0xf8c0e582c107ea) (w 0x251c4508c47076a 0x3940a88af704b2 0xed600f8117006e 0x5441da82730cd9)) (q (w 0xdc00f825901ca 0xed60a88a0e84e7 0xb2c162821502fd 0xf8e00f803704b2) (w 0x2c640e784230671 0x45c45089e707be 0x9cc02283e30106 0x96416582c5029a)))) (q (q (q (w 0xf8e08b801f006e 0x124352826f02fd 0x14ec2a9854d0fc2 0xb2c162828b07c6) (w 0x9642448273022e 0x16d2137c01f006e 0x18aa1f1c27b1572 0x594123427184e2)) (q (w 0x72c08b88a1039e 0xdc12c826f076a 0x333c0474247803e 0xf640bf82190406) (w 0x228402280830a8e 0x1a921ecc11715ee 0x154c2a680490eee 0x91c1638af707b2))) (q (q (w 0xed413781cb07f2 0xdc12c81170912 0x18ca123c273003e 0x188a137c6e91916) (w 0x228c1ecc69300d2 0x73c0b2826f0372 0x54416382cb0396 0xdc12c81171142)) (q (w 0x2e3431a426f803e 0x5344f843f58c76 0x2b5434f43f784b2 0x266c11e8165108e) (w 0x43a209caf703b6 0xd8420983f51336 0xf8c02288a115ee 0x7c01b825907ee)))))))) (q (q (q (q (q (q (q (w 0x45c139824704de 0x43e1518a28808b 0x11400f8bf7006d 0x91e0a881ee808b) (w 0x7bc03ec15100f9 0x183c1d6862e84df 0x1dda139c125029a 0x17c13982cb0396)) (q (w 0xfd612c83b50b92 0x1a5a01cc0390595 0x7c08b83f517ee 0x9cc2e443f58e0e) (w 0x964165815104e7 0x12b438543f78dc6 0x8444db852b0a8e 0x854387845f0a96))) (q (q (w 0x54416380e50516 0x1c1c34b851d04b2 0xfdc0e5831b1142 0x1c24383801f0d2e) (w 0x45c01b86e307ea 0x2d6401c4211808a 0xfd4108826f003e 0xdc12c80450dc6)) (q (w 0x333c0084037803e 0x333c0aa40398ee6 0x151a022c54d0fc2 0x1074391415589b2) (w 0x145c28d8735194a 0x21e04383570a8e 0x16f43018b2d0d49 0xe40aa80870423)))) (q (q (q (w 0xb1c165822307c6 0xed457b83f9045a 0x7c01b80e5022e 0x2f0402280128073) (w 0x2bdc11180390a9a 0xb1c0728117076a 0x10743734039803e 0x5640fb88670dda)) (q (w 0x19e4378862b0c16 0x1160e581170d26 0xfe402284870071 0x45c1da8af70596) (w 0xe600f803701ca 0x183c072c1290759 0x1a5c2e4862f07f2 0x7c1da80390dc6))) (q (q (w 0x55628d86368073 0x7a137cd310c55 0x102419c431b98d2 0x1c8a1facc750022) (w 0x1cd465283390812 0x136428b851b00d2 0x24fc39843f7820a 0xfde0cf83f706aa)) (q (w 0x1a7c1ee812d1751 0xfdc30186a50c46 0xdc00983f907ea 0x7c08b85a3058e) (w 0x23e21fbc31b0072 0x23ec1164413825a 0x1a4c33c86f10a2e 0xe42d1819f07ee))))) (q (q (q (q (w 0x4a116c31b022e 0x1c242a585a311f6 0x1c3c34b85170cfa 0x45c01c831b045a) (w 0x1ec44ee83668073 0x11940eb8067142e 0xc0bd88e6845b 0x1164206819d1122)) (q (w 0x14d41df87b109ae 0x75c11682c10a72 0x186a0bdc46517c2 0x145c37885d7075a) (w 0x6741088692833b 0x4c1fa854709b2 0x6760a8814d024a 0x8442a380870149))) (q (q (w 0x45c57b80450026 0x7c0a68151006e 0x4940098c15024a 0x674162801f02a2) (w 0xdc01c815102f6 0x349c31d4045803e 0x1142a686a50c36 0x534092803702f6)) (q (w 0x45c01c815115ee 0x146c5c24045803e 0x21e31586230336 0x4940098c150a8d) (w 0x19c2052c01f02a2 0x21c4e9811f171e 0x54457b814d024a 0xdc0528013022e)))) (q (q (q (w 0x2c2447b4087803e 0x155c37585d10c6a 0x1140a68125010e 0x11600f803902a2) (w 0x494022848704dd 0xe40a88af7029a 0x1a5a022c01f022e 0x54402286e304e6)) (q (w 0x1cd201cc01f0072 0x1a82022c51b0a2e 0x11602286a50a26 0x18bc30780e50b91) (w 0xe2043c6e30d2e 0xb2201cc01f04be 0x64a052c2a1029a 0xfe01f808d0186))) (q (q (w 0x1bcc1ee854d1635 0x183438086e10b8e 0xa7c16381250002 0x30e48c807d188e) (w 0x39629a82191281 0xdc01c82a308ca 0x2cb4379417b803e 0x1c0430686e10b8e)) (q (w 0xb1c09280010fc2 0x2464061817b053e 0x97c00f803900fa 0x91c1624001803e) (w 0xe400f829f058e 0x600f825f0002 0xe657b812104e1 0x30e24381210c55)))))) (q (q (q (q (q (w 0xe40bdc1210c5d 0x2bdc165812502fe 0x85411d80b3022e 0x7c0008259076a) (w 0x64e1fc83e282ff 0x64c1118ccf0071 0x183a01cc259076a 0xe464741298252)) (q (w 0x2cc0b2817f0396 0x85411d823912d2 0x7c000811704b2 0x18dc27681048073) (w 0x22631680891876 0x2240968c890c15 0x72c08b85a303da 0x226044863a820b))) (q (q (w 0xf640448c8b1a41 0x168c01b81050372 0x22605981cb022e 0x1b8c082cc890c5d) (w 0x59411d89690112 0xab41fc81cf042a 0x168c00f800104b2 0x2260e581170072)) (q (w 0x2cc0dc812103b5 0x73c10a81650476 0x2bdc09285a304b2 0x3a0bfc11702a2) (w 0x64e11d89a70192 0x224165803902fd 0xe600f800104b2 0x22637881590c15)))) (q (q (q (w 0x8e40c381650365 0x14d41df821908b2 0x72c08b84650a72 0x30c0dc417f858a) (w 0x8ec11c80b302ca 0x2bdc16281cb024a 0xe408b82c702a2 0x30e00f800104b2)) (q (w 0x86410189a907bd 0x18ec3fe84870a9a 0x2bdc09281210c56 0x2cc06a817b02a2) (w 0x2bdc0928259047a 0x80c4fb417b82a2 0x18b43fe84870a9a 0x233a0cdc62b0c76))) (q (q (w 0x336c34a419d881a 0x121c04486928367 0x7cc57b819b0372 0x1c3c0ac860e8113) (w 0x59404486970c5e 0x5fc06181f302f6 0x2bdc16281cb11e6 0x96401c82c702a2)) (q (w 0x45c00f80370002 0xb1c162815103de 0x7c00082590072 0x15fc6458582806f) (w 0xa143e38165141a 0x7fc01cc239134e 0x209c14f82c50396 0x7c0008259006e))))) (q (q (q (q (w 0x7e26b8b428003 0x137401bc56f0a6d 0x4e409985e28113 0x4e40a385da8187) (w 0x4cc09685d882f7 0x176c09f85fa82ff 0x7a40a9417f82fe 0x182a0cdc2c7058a)) (q (w 0x2ec40e86930826 0x17a469485e083af 0x75e0eb81db8bb2 0x2a1a108c1ab0002) (w 0x844370822d8366 0x2fd401c42118546 0xb140e581ff0476 0x1bf428d8bb68073))) (q (q (w 0xe40eb86fb0d2a 0x8440cd83f307da 0x1c720ebc1ab0002 0xab4044421185e2) (w 0x6ac00081d7048f 0xec437741d784a6 0xab40cd426f8bd2 0x18ca138c5a304a6)) (q (w 0x29d42ed41b18362 0x22431c42738002 0x66c31a8bdb04e6 0xf0c31540898002) (w 0x94c156808884e7 0x413881d70c56 0x6ac000817f0356 0x17541d885b08113)))) (q (q (q (w 0xfec1fe826f06ae 0x151c087808483af 0x14dc51584d707e6 0x7bc62381d707a6) (w 0xb1c0a781ab0002 0x22412982af058a 0x5c41e981d6821f 0x1b9c35f8a2b188e)) (q (w 0x121c45085a31746 0x6ac000810f090a 0x2f72087c089055e 0x224157810f024a) (w 0x1aac40e86ac8113 0x43e31280c30bc6 0x2260d580010112 0x17e20b8c25713d1))) (q (q (w 0x8b431641d7905a 0x331c380422d8dc2 0x2372138c3fb04df 0x176218dc5e9160e) (w 0x75c1ee8c27103a 0x1bc20ebc1ab0002 0x75c1b3c60b07ba 0x112a0ebc27107f6)) (q (w 0x9c64d48ab10432 0xeb637083570b8d 0x41ab881d0b61 0x27d42f443c38356) (w 0x409283c307b3 0xb1c0a783ad0356 0x45b883ff178a 0x53c57b81250356))))))) (q (q (q (q (q (q (w 0x9c437d43c3858e 0xffc1fe83f10742 0x17321d6c1cb075a 0x174c27884d3199e) (w 0x16f428b83eb0a8e 0x2f041ec848706ae 0x6ac00083ff06c2 0x10c41b087d687b3)) (q (w 0x2dcc5c48271090e 0x41ec83a10752 0x24aa138c1cb0356 0x176c2da862b0752) (w 0x2bdc1e183ad04e2 0x4940a781ab0002 0x9c612982c5058e 0xeb639883dd0c29))) (q (q (w 0xfec0ed881d06cd 0x17841f585f483b7 0x76c1d083a90ec2 0x2ea21e1c1ab0002) (w 0x18ec3158635184e 0x76c1e18b7087b3 0xf6411681ab0002 0x494138819b0b46)) (q (w 0x6ac0008253058e 0x66c0d580388337 0x17e41d487008337 0x66e129819a83b7) (w 0xc7a116cbf90475 0x26c23983d117c2 0x15bc174837f0012 0x333c21e83bb019a)))) (q (q (q (w 0x269c4d4850b0846 0x88c0e7823b12d2 0x66c0d58001042a 0x45b881d684e3) (w 0x9c40cd82ab0356 0x75e129819b053e 0x40eb82ab02fd 0x176a0cdc19b0356)) (q (w 0x16c20a2c137028a 0x5160a285b50266 0x1cba0ebc3a90bdd 0x1b9a138c6fb09ce) (w 0x17a437786eb0c12 0x6ac000810e863f 0xdd2044c0890336 0x53c508410f8106))) (q (q (w 0xdd6156848c8337 0xf0e392851d0d3d 0x2f821ecc1331039 0x8c42543df88ca) (w 0x31dc0e9873487d7 0x20c087872a83a7 0x1a6c28e871a8107 0xfb60a78414821f)) (q (w 0x1c7a1f8c14f0ead 0x1cca1f9c4e309ca 0xd5c2e943f589d6 0x63439543f78dda) (w 0x4cc57f44158d4a 0xfcc1fa8720883b 0x1cb4271872e87eb 0xcbe1978694886b))))) (q (q (q (q (w 0x173a13dc3f904f5 0x324470446d876a 0x124667986948903 0x2f0a24cc2b30111) (w 0x1bea256cbc107ba 0x1be225ec5f30752 0xea434a44d596f2 0xf743dc44f98bc2)) (q (w 0x149627a8cc08a0f 0x6a293c2290cdd 0x95c52743ed87da 0x14ae04e8bf48a53) (w 0x22da297c4e71065 0x13a4146454b8aa2 0x157e28b8842851b 0x21622b0c21b1799))) (q (q (w 0x154c27f456389d2 0x13f62a484fc8aff 0xa1a2c3c4e50a01 0x144c4bb45b7878e) (w 0x17f620484c08b8b 0x152a1d7c553075d 0xc2c186454b88ee 0xc362aa8a088617)) (q (w 0x2d3a303c55510e9 0x94c634461d85ce 0x18fe22f87068c3f 0x18c2320c0ff1251) (w 0xbc43494643986e 0x146c2de464b8d36 0x194628d85e08c9f 0x27d42f646558bea)))) (q (q (q (w 0x14742f046638de6 0xb6426046658be2 0x19be4d686948ccf 0x176a34cc12f0b65) (w 0x49c30a471391fa 0x49c34c47178c6a 0x112c28546998e26 0x112e12d82150446)) (q (w 0x17c239dca530d81 0x3a3a2c6f90756 0xe9c34b47478416 0x120c37546958d2a) (w 0x33239fc73f0e3a 0x23a430a409d813a 0x20e23a5c5f30c6a 0x1be23aec1751012))) (q (q (w 0x110c40d476390f6 0x1c1424186e28887 0x1e9e24186f08f2b 0x1eb602e84830b99) (w 0x18ba3dcc05d13e9 0x4a61f185c90252 0x45c3dec1e5117d 0x1bec3a5869e8f7f)) (q (w 0x1c3c1d387008e97 0x1c5e38b85f28f8b 0x1f2e39985130e6d 0x12da3e6c1270c1d) (w 0x94c3ab47d78996 0x1fb612c82ca8fb3 0x1c8a3f7c47f0dcd 0x4ec2da47a78f4e)))))) (q (q (q (q (q (w 0x4ee34c87130bf6 0x18aa34cc1e30589 0x554311431b8636 0x1c4e28d869a82ab) (w 0x1fce34b851b0e15 0x1c223fec51b0d3d 0x1ffe39786fb074e 0x1ccc403c51b0d45)) (q (w 0xe9c67986949017 0x1a8a406c7f31016 0xda44ef481b8d2a 0x8bc28e8744905b) (w 0x1474383466f8cde 0x1842419c6970e8b 0xa0a41ec63111f2 0x1b42bb4843837a))) (q (q (w 0x30c0bd86248aef 0x1a340a385e0908f 0x214e1278608828f 0xa1242cc1951805) (w 0x4042cd47478e8e 0xc26184869290b7 0x1892434caff0dcd 0x66448440e381c6)) (q (w 0x21ee0a5811090eb 0x21f60cb820b0511 0x123e1ff848f0575 0x221635985190d6d) (w 0x151a44bc51b0d25 0x4e42fd448f891e 0x18aa071c0e30286 0x18c244dc6ab0272)))) (q (q (q (w 0x1d1a44ec6b10272 0x4e42c148a38552 0x11f435948a58f3a 0x1b43b448b78d62) (w 0x116c16b800e8ed3 0x1d1a43ec87d032e 0x120c34947479432 0x86455148c58d36)) (q (w 0x234e59086aa91a3 0x1c023f7c7ef0e35 0x14642fa48e19826 0x145c32548e78be2) (w 0x120c374464b979e 0x18ca3f7c7ef08fa 0x102477c63108fa 0x14743d0404182ae))) (q (q (w 0x145c37848fd8b52 0x22c01a8c549203 0x14c0368837015a 0xd60f3800b0ed2) (w 0x14e15b875504ed 0x317a045c97f0d25 0x149c0b040ad8172 0x58646b83de8173)) (q (w 0x158a13bc5ff0575 0x31ec22c43df988a 0x1d5662f86928a4f 0x1c92330c6610ce5) (w 0x16ca41bcbd108f2 0x1742eb490380ba 0x17b4633862e9213 0x226c3714145828a))))) (q (q (q (q (w 0x1c1c09c86b29137 0x215248ac6331217 0x49c31249178556 0x1762492c6050bc6) (w 0x92443149298262 0x251e269898c9283 0x253e355847f0d65 0x256635584830d61)) (q (w 0x221a4b4c1e9117d 0x20dc374496d83e6 0x13cc33c497197a2 0x4ac49449758dce) (w 0x18fe31f87089253 0x18ba4bdc4e50e39 0x38c357860f0256 0x1b8c23f870692ff))) (q (q (w 0x1d9e3b38ac2930b 0x1cba4d3c1e702b9 0x119450b497b92f6 0x18ac1aa86349357) (w 0x155c2ad86b4935b 0x1b8c2a986ee935f 0x16c2a98706936b 0x26de1338117031a)) (q (w 0x26ee0928c9f0289 0x17ea4dec14f193d 0x249449485db027a 0x24961038284827b) (w 0x1bc2494c1771535 0x7424e0c6e30a9a 0x18fc38741d1830e 0x27360ca800e8c7f)))) (q (q (q (w 0xadc0e5828b1609 0x67c07b870e93ab 0x67e4ea82ba81ef 0x275638681390c71) (w 0x276e33e81390c41 0x1f4a18fc31f0dc5 0x279e15189dd84be 0x136486804d1819)) (q (w 0x1cca44ac8950ddd 0x1a22274c4e909de 0x13a6274868709c6 0x27c6377847f0e51) (w 0x27de0ff8b250475 0x1cd24fec0231845 0x155c2a6872d188e 0x283e0e281169413))) (q (q (w 0x199a205c2610815 0x2e4310466785b6 0x36c31540b998ba 0x1a0250bc6e10cf2) (w 0x286637b863101b6 0x286250dc53d1265 0x2866340869b03ee 0x287e0e18ceb0389)) (q (w 0xffa514cca90b8d 0x20e408b4a318a7a 0x2a2415b82410396 0x2ddc2864a398572) (w 0x6642074a3b84ae 0x8e40658ac1163a 0x45c0ba87f71586 0x1a1c36b86ed00d2))))))))) (q (q (q (q (q (q (q (q (w 0x185a520c08f1936 0x4e409686b707f2 0x2902522c1210e16 0xe5431b8a4500b2) (w 0x326c3438b7b04ba 0x5d451d476d8eda 0x4942034a41811e 0x20e457681fb1222)) (q (w 0x14f424c81170dae 0x1a1c35b825b0e16 0x29161d0808f1936 0x14f424c8a41022d) (w 0x326c34386b70e16 0x23a520c1f5148a 0x7d412d8a459072 0x45c520872d03ca))) (q (q (w 0x14f436b86b70932 0x29063858c9b0d0e 0x1d32524c99b0c6d 0x29143434a4f86aa) (w 0x143a522c6d71936 0xd5452783a1157e 0x29140e585450a7a 0x1bb43858a410c6e)) (q (w 0x174c02e8a4894a3 0x1bb4528872d03ce 0x290431b8139148a 0x2b0c0474a458e16) (w 0x95c64d8687148a 0x29160fa8c9b0d0e 0x292612b8b77199d 0x294600180090199)))) (q (q (q (w 0x1612529c1390c6d 0x1c2a049c3790126 0x23c404743799462 0x162454745858396) (w 0x57423582eb06ee 0xfd40ea8735094e 0x1c5436b83fb0b0a 0x290429e864d0daa)) (q (w 0xfdc1a68a450cd6 0xde4376834f06a6 0xa720aec1cb0e16 0x1c2c2b384d10eee) (w 0x290429e82b90a42 0x1b543268a450cd6 0x2b7c39941d58e2a 0x1b5c125824d0bea))) (q (q (w 0x69c0db424d9482 0xaec15c824d03aa 0x1a452085450a7a 0x11ac3938a450cd6) (w 0xf42b241a788ca 0x6e40db808d0032 0x32cc0348afd023e 0x1b5438a81a70e6a)) (q (w 0x291433585450c9a 0x1c2c1bc86ed06a6 0x42fa401982ba 0x1c5414c824b007b) (w 0xaec15c8a450c9a 0x1cd46598a410a7a 0x1c5415c828b0a72 0x2904385853d0daa))))) (q (q (q (q (w 0x1bb41a9801907a6 0xfec0ae870b06f2 0x6631b870b0a7a 0x64046c76d0df9) (w 0xde41aa86ec8033 0x23400c872d0e16 0x663858a4114a6 0x2f5a046c33108b1)) (q (w 0x26e4399415d8012 0x6de48986ec834f 0x1cca0eac4e10a65 0xe845bd83a70b1a) (w 0x2824399424b8e16 0x16ac30b424d8aa6 0x1c2c5bd8299926a 0x14ec14c429d832e))) (q (q (w 0x31dc2908045032e 0x97447a850c8533 0x65c1d083a70e66 0x1bf414e82990dfa) (w 0x14ec2908c77008a 0xa760cb8b248533 0x20e4145885d0d6d 0x40c206828710d6)) (q (w 0x1d7c413859910ea 0x65c29d86d7053a 0xf6c1eb858886a7 0x17d405d82ef11aa) (w 0x1bf431b861706a6 0x1b5438a8a970ae2 0x99c14c87350032 0x2cf214cc197088e)))) (q (q (q (w 0xf0467742ef83fe 0x7fc0e78239050a 0x27d21a9c2ef037a 0x32445185f502fe) (w 0x16401185990202 0x1bf436b81c7047e 0x235a1bcc70b0c6e 0xde40b985990202)) (q (w 0xbbc0ca835303fe 0x1adc57680a485df 0x4e409b85f50c2e 0x1c2c14c8133025a) (w 0xbbc0e986ed0c6e 0x241c41c8be2814b 0x1cb422e821f09ba 0xac451585390a6e))) (q (q (w 0x2141f4870b0dae 0xa6605280450dda 0x95412b81a70be9 0x120448f85f4834f) (w 0x15dc0d388350b32 0x1adc40185af0ba6 0x1bf4376808502da 0x185c07680450e16)) (q (w 0x29431b86a10532 0x281c2d78aec834f 0xf4c1f4861701da 0x1cb422e89628533) (w 0x92c14c8a2b111a 0x18dc38581a70396 0x21402286ed0dfa 0x150c29d80a50d42)))))) (q (q (q (q (q (w 0x69e0ff823e814b 0x178a11fc20b1851 0x27f4066412f825e 0xbbe080800e8533) (w 0x10ba1a9c3a915fd 0x224357437982ea 0xf6e0bc898687af 0x13463f38a5b0f31)) (q (w 0x86c44687410a19 0x41dd45678446 0x1e642b387e68ae3 0x28b2268c4d10d52) (w 0x1abc4d784d115d6 0x13463cc87e70d52 0x2bac3cc86c716c5 0x13442ad85590e12))) (q (q (w 0x1e643f384dd0fce 0x31f42b385348b0b 0x156c36387990fce 0x1c12268c58509a2) (w 0x159e17682f1085a 0x1e5a2c2c6c715bd 0xf0430782851312 0x95c29b867d07d2)) (q (w 0x17b4098821b0426 0x1564384846b0b0a 0x1abc3f3879909a2 0x2c2c46e45ab98fa) (w 0x14dc51182b10f2e 0x31f437985ab0ade 0x16142f6862f0262 0x13442ac870908d6)))) (q (q (q (w 0x161635787e70f32 0x181414289890d19 0x16142ad83e90782 0x30c35687990a6e) (w 0x95c33982630426 0x86c2c2855b0fce 0x16142ad862518fa 0x1936076891e8b57)) (q (w 0xac434686050c4a 0x178c2b785371446 0x16ac2868a4d0d5a 0x1aa423587e718fa) (w 0x156c3cc84d1135e 0x13744c744d18b0a 0x1374230850c8b0b 0x1b56511801a8b57))) (q (q (w 0x142a38ac1f701b5 0x10e41af47358622 0x19862ff86608e83 0x1e723b6c1311039) (w 0x90c62f47778136 0x1e663a986ce8f2f 0x1f9e21c835f1321 0x2632401c46512a5)) (q (w 0x13442a348a389ba 0x3c1b8838e920f 0x1d4c5a442218442 0x2da4299495388ca) (w 0x200c4b245338a12 0x25d42a349638d7e 0x25d626888a302e2 0x14ce20684cf0a65))))) (q (q (q (q (w 0x25d43f784650d7e 0x10fc28849879146 0x119435f880308c2 0x25d43f7898709ba) (w 0x31140da48039146 0x72c34981970cba 0x1bb40c389ab0a36 0x150c577887712c6)) (q (w 0x5c435f84650a66 0x14320dac8031146 0x197626e8533964a 0x10a20cfc197033d) (w 0x1aaa181c9910606 0x102439f40cf819e 0x854262480392e2 0x1ee42ec48a38446))) (q (q (w 0x258e15089bc8f73 0x25d611e8a550a1d 0x70a4c3c9e10dc1 0x32da250c4a10846) (w 0x1bca4c7c79101f6 0x1bca4c8c6ad1996 0xfb4316860d025a 0x1bcc099862c87db)) (q (w 0xa7c163825f0bd6 0xfb64c883ed024a 0x171c37981370c59 0x32645ce43ed87da) (w 0xa941f68841022a 0xc446d80ab0026 0x134431686f307da 0x4c152814b193e)))) (q (q (q (w 0x3ec5c549918166 0x4c15286c31322 0xc40d680dc81f7 0x24bc05580fb131e) (w 0xc600982a50296 0x206ecba90dc1 0x13d434140318062 0x86c2ee40fb8df2)) (q (w 0x177601885ea835b 0x372497ca910df1 0x249206ec6f307da 0x251a4c7c2b90516) (w 0x1bec1f683fb0742 0x1dd4008853d01ba 0x376379867b1936 0x90407f8c5104dd))) (q (q (w 0xfb421c82bb131e 0x1dd437980dd0a7a 0x19ec64d80110026 0x8dc5c6892e84df) (w 0x14f424b845d1192 0x1b841aa83d30a8a 0x326c00880130eea 0x37413786fb0cf6)) (q (w 0x2d9c38040dd8de6 0x1254137c45d08be 0x2992497c4310fbe 0x374356898f84c2) (w 0x3763ba867b1936 0x264614f8cdf1249 0x151429e892f01b9 0x4c33d84f30eea))))))) (q (q (q (q (q (q (w 0x1024559801281bb 0x326c06e86f90022 0x3a06ec7750cf6 0x81c0d680a30f8e) (w 0x7842e3892909a6 0x1ab406e81cb0d86 0x1dd433d8c9b1322 0x2b8a051c0130022)) (q (w 0xcc44cb894706fe 0x1f1e3618b6111e2 0x108c5be8373001d 0x28c36189971566) (w 0x1bec0f085c71252 0x326c4c886ad0f8e 0x72c00987750cf6 0x1b82051c01101ba))) (q (q (w 0x78605c83ed15fa 0x81c3ef81ad1185 0x24be14f8a668f8f 0x14943e381d90d5a) (w 0x72c05181171566 0x1dd464d84f301ba 0x1122051c67b0026 0x2d0c0c387010a2a)) (q (w 0x81c26984890506 0x1be4137855d0802 0x3760098ab30812 0xa9c26889d70e01) (w 0x102437c80dd053e 0x28c0098ab30aba 0x9be0cb88cc81bb 0x151a224c51512ed)))) (q (q (q (w 0x1bfc2a884f38146 0x1be428a847501ba 0xa8c00f45258e02 0x13242bf455d8026) (w 0x12242ae85248f8f 0x2184244801e8abb 0x149437f855107da 0x3742ae87ab0d5a)) (q (w 0xa141e584c681bb 0x1024292c2070672 0x37600980dd0abb 0x1ab426883ed15a1) (w 0x25de292801290c3 0x23d453483cb0989 0xb4c0098197040e 0x29a24bbc0dd12ee))) (q (q (w 0x236c1424991962a 0x275e67d862c935f 0xfb45da49e18cbe 0x28260d48546940f) (w 0x19ec35681d910cd 0x33443164a2b8cbe 0x28ac59a86f302a2 0x21344f0867b0026)) (q (w 0x11ec33d816b13c2 0x28c2e2484d8cbe 0x1bdc06e86fd08f6 0x2d6206ec65f109a) (w 0x122406e870103de 0x5440f040dd8026 0x197c00980dd166a 0x90c2ee40dd8c5a))))) (q (q (q (q (w 0x26942f541e18c1a 0x19ec37980010b8b 0x197c06e86ad03b2 0x904503865e81bb) (w 0x62409041d981ba 0x37412f80b907da 0x37631681d90d5a 0x3740c4c9770df9)) (q (w 0x11a418c87c883b3 0x1774526865c8bbb 0x151c0d485dd832e 0x37405186c308f2) (w 0x17ac3d584ab09a2 0x4c356867b0486 0x1be40d48cac8cbb 0x197632e86e0909b))) (q (q (w 0x28c32e88e1130d 0x19760ec84ab09a2 0x25de08f80590eb1 0x21341f686c3033d) (w 0x1ab40ec84ab0cba 0x4c06e80a309a2 0x146423a84f283b3 0x155c379465d8df2)) (q (w 0x11d4224465d8cba 0x37432e81888893 0x197608f862c8313 0x39c1f68cf50c59) (w 0x2c140f185c70fd6 0x62414f86c3032e 0x3760ec801301ba 0x181a0c4c2191685)))) (q (q (q (w 0x65c43b41d987da 0x21de5458a09109b 0x21da4c3c5530de5 0x1bec42686f90146) (w 0x21de4c3801301ba 0x1be405189b10dc1 0x1d8e3b185469363 0x311c26889e18146)) (q (w 0xeea503c0dd0df6 0x26341318305070a 0x10a436a84dd0a16 0x1bfc6238a070872) (w 0x4c42681a910ee 0x2632182c0dd0df6 0x1bfc21c86c31496 0x14144f689fe8853))) (q (q (w 0xe0236ac6ff0d86 0x1b5411182191086 0xc1436180130852 0x1bec37f84390856) (w 0x2b44356442981ba 0x12a40e5842b83ca 0x1b5606e86fb07da 0x2c1414f87ab09f9)) (q (w 0x1b0c0098431093a 0x13dc06e86fb0146 0x1b0c18186d489fb 0x4c0cb845709fa) (w 0x1ab227ec54909ee 0xfb40e581e50c0e 0x181e06e86fb0cf6 0xfb435687ab1061)))))) (q (q (q (q (q (w 0x13f44d846d589ee 0x1c04214854917ca 0x2c62214c30511c2 0x1c042a48197109e) (w 0x79450f44fd83ca 0x183428386f29087 0x904162828b0542 0x28c0f2884309fa)) (q (w 0x1c0406e86fb0026 0x4c0cb89e089fb 0x141e50f87010a92 0x1ab428381cb03b1) (w 0x238437e867b09fa 0x17120ecc429060a 0x127428886f3149a 0xcac22b8b2511ea))) (q (q (w 0x1d8c0cb81cb0d86 0x13f637f86fb0657 0x141e50f81970ec5 0x19ec26886ad09fa) (w 0x238406e80130146 0x13f60ec8429060a 0x13f4288c1e5125d 0x1bec00981d90dfe)) (q (w 0x144400941d981ba 0x4a27ec0dd0df6 0x13f426880a30a0e 0xcac38084cb0dfe) (w 0x1bfc27e84d10d5a 0x238421481d90996 0x4c33d83050e02 0x1bf406e86fb0146)))) (q (q (q (w 0xc1630386fe83b3 0xcae58282151321 0x23d466786c3060a 0x37437d840d164a) (w 0x4c0ec840f032e 0xad40f589aa83b3 0x13743d589c31692 0x1ab426883ed0d86)) (q (w 0x119429a85390716 0x4c15380dd0df6 0xe2e20781d9060b 0x235c085800102a5) (w 0xb1c5ac821903d2 0xa8c4e88c5708c2 0x76400984650716 0xe2e06e86fb081e))) (q (q (w 0x1bfc0008ce10bd5 0x267c37f8be50a92 0x1bec0ec80a30cf6 0xe2c380840d01ba) (w 0x7cc66486fe8853 0x2c9414188f5199e 0x37437d80a3089e 0x103c20684010dfa)) (q (w 0x13f6009838b11c2 0x17ac5b882490afd 0x1bcc1ee860d07f2 0x152437983fd09ee) (w 0xd3438083ed17ca 0x57c26f85708a0f 0x10e41858261187e 0x13f421485070dfe))))) (q (q (q (q (w 0x1bec0ec80a30cf6 0xa7c1c5840d01ba 0x914476430b8026 0xc418685c68853) (w 0x2384445865e8063 0x7641c5830b09a2 0xa6c0f0430b8146 0x19ec1f682b90576)) (q (w 0xf1c10c816083c3 0x1154182888d18ae 0x37437d88e108ca 0x151c009830b03b2) (w 0x197c37084870146 0x1b842438a0903b2 0x5860ec865f0146 0x25220ecc54d0de5))) (q (q (w 0x1184592884108ca 0x311c4c386fe8537 0x37437d81d90e02 0x13120b0c16109a2) (w 0x235c44c8305878a 0xc36103830b89ae 0xc1610383051249 0x4c0b084d70a6e)) (q (w 0x20c21c5c013054e 0x1834356870107da 0x24d437943c5854a 0x9043d5850d0742) (w 0xfb4152860d078a 0x4c1c5870103b2 0x197a1e2c013053e 0x2bc437c43c795e2)))) (q (q (q (w 0xf1611183c488ab 0x18b412f80b910c9 0xf1400983ed058a 0xe2c36a870089fb) (w 0x141c018860c8a0f 0xc6356867b07da 0x474443809103f9 0x317413b8a8d0afa)) (q (w 0x19ec1f686470dea 0x58425580a304ce 0x4c1c5870103b2 0x18b42f587ab0d5a) (w 0x1c040ec84f28123 0xc404841fd8716 0x16432e40318dfe 0x110c2928423038e))) (q (q (w 0x2c14492819701ce 0x1b0c27e8031022e 0x1bec1c5816107da 0xc61e2801301ba) (w 0x28c269865b0041 0x5ac242843102c2 0x37401887df0cf6 0x1c040ec80a308aa)) (q (w 0xb4c55940918716 0x10e404881170b02 0x37437d86c30062 0xc61e2801302c2) (w 0x2acc141819705a5 0x196c5594091840e 0x24432f816b090a 0x28c33d84390fbe)))))))) (q (q (q (q (q (q (w 0xf14218801302c2 0x1d6a048c0dd0df6 0x157437b4277890a 0xa0c461818704ee) (w 0x58433d81ab040e 0xc40e583c50026 0xf142158116878b 0xfb401881cb0122)) (q (w 0x1bec1c5870103b2 0x337c430403181ba 0x1bec0f281cb124a 0x224c009816101ba) (w 0xe2c38081d907da 0x1bec0f286ad0396 0x7641e3809181ba 0x1be4051838b0e02))) (q (q (w 0x1bdc2048a348147 0xa0c0c38277078b 0x58433d829f040e 0x197c0e580310026) (w 0x5821e3c0a30122 0x28c0488031078a 0xa0c0c382768147 0x7641f688930396)) (q (w 0xe2c35681cb0e02 0x19ec05183c70026 0x58410380910cbe 0x78451440918026) (w 0xe2c38081d910ce 0xfc1a340a38cf6 0x145408f81210376 0x12a41a6862d03fa)))) (q (q (q (w 0x28c0e686e113ae 0x99c1f686c10c8e 0x1c0406e86fb0026 0x121404880310716) (w 0x2dc201fc67b02d6 0xa841fc82c504c2 0xff41ff83dd0c1a 0x1ab437984a9069a)) (q (w 0x1c040ec83ed007e 0x4c06e86fb0716 0xc0a01fc0910062 0x12a43618b190812) (w 0xc4048803f0dee 0x37437d81610716 0xd9449e8a1e807f 0xc458c81970952))) (q (q (w 0x1bec04881610716 0x4c01f865f01ba 0x7140ae80708147 0x1bcc45583d082bb) (w 0x1df4439804b097e 0x7641f6815d14d2 0x28c254834d0e02 0x65c0e181c5004a)) (q (w 0x5841c580311632 0x24406e86fb0d86 0x4e009803f0cbe 0xc61d183a50b15) (w 0x1a2a01fc54d1269 0xacc4834091988e 0x1ad44b180008147 0x4e42e886150be6))))) (q (q (q (q (w 0x1c2409b812d0266 0x4ae095887881bb 0x2ad40aec1030b35 0x5860b986d30e8e) (w 0x5860b0819510b5 0x31020e6c4bb0a8d 0x1b4c3a341d983fe 0x5820f0c1d902e6)) (q (w 0x5860b981e103b2 0x69a0eccbff1859 0x1b40f8416182c2 0x21020d3cb7d0392) (w 0x1bec31a81311276 0x9542f982530d6a 0x5720fec23903c3 0x8fc14481fd02e6))) (q (q (w 0x7320aec1ff02c2 0x9f40cb81e1185e 0x237a0e6c15d09a2 0x26740ba895b05a6) (w 0x7320fec195032e 0x1cb428c8435053e 0x1c940b081e103fa 0x307a0e6c15d032e)) (q (w 0x764483427783c2 0x5d40b984bb0b36 0x10d40ca81cd04ee 0x7840fe872d0a32) (w 0x5740cb872502c2 0x7f411f859a82bb 0x7360f08161181e 0x1c940e689eb0e59)))) (q (q (q (w 0x27f42cd434792e2 0x8fe0b08197047e 0x13b411f84d1068d 0x7360e6872d0df6) (w 0x8e4238822303b1 0x5843698ac10b36 0x307a0ecc1e102ba 0x7840b081d90052)) (q (w 0x23d42384161839a 0x5740b0819504ee 0x30c357415d83c2 0x58612988248187) (w 0x73645f8b3b03dd 0x1cca0dac8c70369 0x3b430b41d98b2a 0x7be10f82c683c3))) (q (q (w 0x1a7a019c03301c1 0x10c4146423f95fe 0xa3647a853684ef 0x221a1a3c0cb166d) (w 0x12c44ab438b8486 0x406643c58a76 0x10ae331862e878f 0x10d631a85570c5d)) (q (w 0x18bc061c1310185 0x17e2098c8470bda 0x115631d8701103a 0x18b2238c8130e09) (w 0x2bf437144bf823a 0x144c2fa44f38c5e 0x13b400c44fd8bf2 0x232288c5470a0f)))))) (q (q (q (q (q (w 0xba42b8408d8652 0x12f625e87088653 0xd661b083590e11 0x1bca29cccfd02a5) (w 0x13ce31784f30176 0xe22a4c19708ad 0xe61298161053e 0x115c04284bb18c1)) (q (w 0x1f4c0de83f3081a 0x5b410c8239185e 0xe429a84d708c2 0xfce1de84c082c3) (w 0x306a0b0c2ad02c1 0x5b40f181250aa6 0xf4c15687d30c3e 0x1576129823911a2))) (q (q (w 0xb6c16b82e11839 0x89c29889928afb 0x8ec0a9809b012a 0x162e00782010902) (w 0x11a425d8361092d 0x5d40f181cb0aa6 0x94c3e9816d0aba 0x125e0b082ad08ba)) (q (w 0x14dc26b840d10e9 0x43406981528b8b 0x8ec2e28531044e 0x23441e98c1a81a7) (w 0x154c24b846f01a6 0x15f42c58175024a 0x15740b987d3037a 0x187c129816d03c6)))) (q (q (q (w 0x27ba086c161055a 0x34c101872d0e7e 0x12ec00f80ee81a7 0x43434f897b01a6) (w 0x5d40de857d0b16 0x1f4c0f1855d02e6 0x154c30f825302da 0x34e01c8161055a)) (q (w 0x208c39786690ba9 0x5b409287d303c6 0x3be069861f04a6 0xf4c4688a010475) (w 0xab4129861f01de 0x27ec30c80ed01a6 0x78c39785d50c72 0x94c0b681250fa6))) (q (q (w 0x34c35182ad0c3e 0x23a42fb40d38072 0x3be31c812d0dfe 0x78c07781510fd9) (w 0x3b409688f70baa 0x24aa077c6ef0c72 0x53c0a685d516e2 0x3bc30c87d9024a)) (q (w 0x1f8401c86a30dde 0x78c1f140ef81a6 0x5fc09282590596 0x58610188ae821b) (w 0x256a12cc3910691 0x228c16983c91426 0x11c421043e38672 0x16b42f644218e0a))))) (q (q (q (q (w 0x103421088750326 0x13c417883e30e16 0x18bc37187950de6 0xaac30786970d8e) (w 0x30bc38281cf02ca 0xe412982150476 0x108648986e28327 0x8ec238c0b30c5e)) (q (w 0x15760928203092f 0x49429a8219092d 0x125c57a870e892f 0x1c243828477103e) (w 0x11c456144978aba 0x78c09285c9092e 0x64c3e98b87058e 0x64e01c869704a6))) (q (q (w 0x22ec101840f1969 0x94c0ba8c2f1476 0x2cc21085c888e3 0x183a210c62f024a) (w 0x18bc210814f11f2 0x2cc01c8697024a 0x1c142a5870c8843 0x72c11181fb1696)) (q (w 0x1efc16582c70e12 0x94c0c9845d0356 0x11dc3f289ee8327 0x1c245ea870b103e) (w 0x77410c82030e0a 0x64c210823b1586 0x64e01c869704a6 0x233425d83f50a8d)))) (q (w 0x34c41181bd008a 0x80c5ea8b87081a 0x2b0c0ee8219042a 0x64c01c823d0476) (w 0x23d84a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(8,15436529783),(9,1491030),(12,16241320050),(13,12886425686),(15,1139544312495554748),(16,9187577560622870315190),(22,119309226336310),(23,37177383804452262679674911),(24,123314123386405015691821122),(25,65289410679054060817121415),(26,596739995343826685928989139083),(27,9335174031757284933784),(28,12953542839),(30,133052584837144),(31,563003285641101341),(32,544755279586764154399802687632),(34,138554706968699),(36,8633945489401927565418),(38,1094478076094898315),(39,15906463915),(41,3712052378170168827653900531400730),(45,9150639005139001606187),(48,1135007169910759478),(50,7084126252135101612096),(51,1139543212648169648),(53,1582191371073917348503010435743750),(58,56826413405859704702500895),(61,4538191809097368862745),(62,106115422691473),(65,138554170097787),(66,133056611958907),(67,102265051545696),(68,824229107063062575),(69,6862751788258690465824),(70,129206643695786),(71,16242229367),(72,9187564022332639903798),(73,16617236416925606785221221818539524102),(78,98416492470406),(81,67078129041473),(82,1089971726882660466),(86,4243016880121228550169),(91,1012654900665982928595003260938),(92,12215058455),(95,102816619372694),(97,864774693553692697),(98,58639839069355527435075730),(103,1116998272918601785),(105,9335169500119775436897),(107,4353823444802960932895),(108,1121524415822954592),(109,391843957598208031),(110,1080966722422579231),(113,105563586043937),(114,139104060145851),(116,123615100178952994481725446),(119,9150454355905079083105),(122,16980517069),(123,16913399937),(125,128655075237994),(130,4058716085214259830822),(131,128655343706190),(134,7121267467401432932385),(135,1053968769125146726),(137,864793391291850816),(139,1425454),(148,10470162465),(149,4722659249284775665693),(151,7084234306634415071249),(152,12886147105),(157,85772108693537),(158,105563586494497),(162,10201727009),(163,7084387477404552478753),(164,299617156619206834268322324511),(170,133053390217246),(172,562982392370028573),(174,1080966727188471920),(175,1121528813870317752),(176,133602944950422),(177,76171514199764862173118640),(182,139101174423728),(183,194620672491619),(184,139104932790455),(189,83569393803297),(190,806192165813674015),(191,85772108308513),(193,138554169581598),(196,1139542662825083059),(199,264949393987743655112111964166),(200,576529479699931243),(201,106115154436192),(205,1085473625686122641),(206,1090003616747274445),(207,581890458266250522592830488608),(211,8855301942727717208203),(212,133056611442774),(214,16712007869),(215,9335137998012866322615),(216,133056611442718),(217,837755298369495067),(218,626472924403062531368724987982),(219,8928737559627209818129),(230,9335133471323024785552),(231,12685074598),(232,770158970211262478),(233,138554707361915),(234,139104060408021),(235,8486186877131357364311),(236,614091404220515230380355674144),(237,1134990677303369817),(238,132504104624303),(239,15704383574),(240,8928926755893415239707),(246,138548935098401),(247,134703127953568),(250,16644980855),(253,8523265060698026549423),(254,73449143452635238231269527),(264,8855473044873370263623),(272,604181238061297191983850274950),(274,55009666959184380121309201),(277,1135039059975954544),(278,828762948696735890),(279,1117021362931589240),(283,138550679928951),(286,106115154436246),(287,72542411802570718104207392),(291,1139547607875911832),(293,1139543754282836055),(294,1089977221353717857),(296,623996741576275788082822668318),(300,35969601818099635010002958),(308,139104530096315),(309,36573806509518714615291935),(311,9298240006267967332527),(312,136355548946544),(313,8855013669465107988510),(314,133605830877331),(315,8596727727235715833911),(316,128655343706142),(317,7121132342366221639711),(326,1139531664621789354),(329,4243021385370123362333),(331,136905506881689),(332,6752296554381175873682),(333,1139543209426755758),(334,129205167136943),(346,1085484072456175761),(350,563003285641371677),(361,15705358563),(366,128107668996248),(375,873801142450077830),(378,72846525446946367144100034),(379,1085496716571312273),(380,13423403142),(381,133603280773290),(383,8117414157133615939737),(384,7301964598591474088643648282755110),(385,1044962122311278786),(386,1099011914573775035),(387,127008761258150),(388,133053390217294),(389,1139544309341053106),(390,139104529948859),(391,69520318709038622393761814),(393,9335043381186522202265),(395,1486246156249423882),(397,6862891440530545819680),(399,9150666050924544901176),(402,1044962121707233446),(404,119310770569390),(405,8670843515787348926634),(406,12886081569),(407,128655343706198),(409,1139544862251368641),(411,1139547611231764673),(412,16309305533),(413,8855491099955487432747),(419,824242854582894678),(424,1053944579600900150),(425,4169401057656271274009),(428,16107307089),(431,15571148995),(432,131951059804241),(433,1121528814071783651),(435,1134992874514653262),(437,14832591033),(438,1522279351851835410),(442,1139547611231649985),(444,1040455772025577647),(446,120959836307539),(448,76171514199765411928932528),(449,133605831123122),(453,4353724365611158724633),(463,76168082668461356982403104),(470,9298239962829606887517),(471,544988886527975456),(473,1139547611030438076),(474,1085473625417654417),(481,1080992565912625264),(482,37178933583177474428526617),(483,95667646251142),(487,138550948356126),(491,864791742359535663),(492,3579060206901097914393),(493,1040455771018903687),(495,569507428660571313970983854105),(496,139104530301141),(497,73450951440723343161221271),(501,8965959893569615552647),(502,704545),(503,12550750362),(504,106115221397649),(505,134156727894237),(507,1089950282312065105),(508,12953297049),(514,544999333096251417),(515,508960090112655377),(517,136903694917825),(518,16242229475),(519,16242262243),(520,124804368777350),(521,436881601528569878),(522,9298212957725321977899),(523,1675405039932162132),(526,4169401058206027079705),(527,299617156988200271334299263014),(530,1094478076094660755),(532,544971293066715168),(533,83569326424078),(538,16107184158),(539,4464621031976145264719),(545,9298276038364058402992),(548,68727396507755),(549,9187564022333110149297),(554,9297843628467997237280),(560,16980476089),(561,436896998114123801),(566,72846414577303797266989072),(568,594281042292928011974086869131),(576,101167351931027),(582,1139547611231649980),(583,2596450522304480526742089292513312),(584,133053390217302),(585,9335137998562622144688),(588,869295341987176495),(589,139104932995102),(591,130307833077937),(592,72846377854976078946623658),(598,9297861653862831333457),(602,35667628734704399327617046),(606,131951596798041),(607,47281147691030),(614,396364600662482975),(616,1572993),(618,128653061865561),(620,106115556663326),(628,136355683680375),(633,52779712512025),(636,837753100084912186),(638,1135040157205880856),(643,16241320023),(648,1089941486756020311),(655,15053101678128404447290),(658,16309305531),(659,9298240006266356580493),(660,136904768413846),(661,103366643605651),(663,4722911482202070384665),(665,1121530462130888874),(668,1139513520867704976),(676,1062978719843836079),(679,833234654902837280),(687,4722929492202868924445),(688,12685074582),(689,544983387358937113),(690,15089733908562725388294),(691,8560036900521772703815),(692,1134992876326101023),(693,1116958681439920143),(694,1769969632091111458),(695,1121530462466408600),(696,119311240331438),(697,3187043),(698,1139547611231617208),(699,1058442681200550027),(700,4612230989720387510304),(701,76473745668180420343644348),(703,4464643554371925901368),(704,8670843516337842946223),(705,80273610948638),(706,139104932823256),(707,4722911475606074622008),(708,14942313105852063088706),(710,139104932790425),(712,19608425380136932850978873927885439042),(714,4722911454162711928864),(715,1035908187906162790),(716,1089951383434608754),(717,1080944184179867760),(718,72542264228618128427761696),(720,133056611369071),(721,16107036719),(723,1116972981198831736),(724,1053922586415644778),(725,139104932954328),(726,391845605254864921),(727,436892596644823057),(731,995407130697097386),(732,76473745654662473696542925),(750,76473745627626580267622553),(766,1099011915513651410),(767,1116992773347090489),(772,4464621029226963206169),(782,14295900304),(783,139101174423712),(799,1135039063197065312),(800,106115422896285),(801,126449676247070),(805,9298194943326745714759),(806,3579060195904907878425),(807,837748703783444496),(808,837753101829955608),(810,1089973374606598168),(816,1116998272919207993),(818,1053944577587634200),(819,16376553667),(822,8855306453475109748880),(823,9150639005137525235801),(842,102262702284858),(844,869298094524981393),(905,1035930177131929702),(906,4243142982560129671199),(907,1080949682677350433),(922,1121530462198112440),(924,783705507583754289),(925,7919394838),(926,508960089509019718),(927,16108011631),(928,136905372786883),(929,1139547061341741273),(930,128651115626555),(932,1094503917638443206),(933,8855274910683384119328),(934,436897547735801887),(935,1080943081916342302),(936,436896997308817433),(937,15839617219),(938,6862706752261812838422),(939,106115221422237),(940,1058448728514674830),(942,1040432681274704047),(943,828762948495417479),(944,136905506881719),(946,1058439924568932382),(947,571983612963129092403693584416),(948,1085463728873414795),(949,15436030071),(950,3210089288933306523673),(951,16644882551),(952,1085497268072161446),(953,136351656632407),(954,16644489335),(955,7084247865269100265536),(956,134705946517679),(957,4722911471756710117408),(958,8965991420966902775942),(959,9335174029561080250551),(960,247715573772001294),(961,436879402505281550),(962,1139543212648366288),(963,3210089283434741751825),(964,1139547611231568050),(965,1139543212648317130),(966,851266649557827642),(967,1121530463808848073),(968,80273610948694),(969,106663165255814),(970,15435948128),(971,4243043903368260165654),(972,15839289450),(973,1134987379708313724),(974,864771402066083904),(975,80273610948704),(976,837749804301860922),(977,138555109113975),(978,105565331054656),(979,138553901154415),(980,819735405792378934),(982,8486150853280932290575),(983,1040432131183337622),(984,139103053611202),(985,136351656386614),(986,1116998272918749241),(987,16643973216),(988,386283234648273272467456491537),(989,14315123807345938333762),(990,132504104591520),(991,132504104468526),(992,136351656632350),(993,16107036702),(994,138546787590233),(995,9039449596550288441400),(996,1062978718233223343),(997,1135043461780562040),(998,702614320642777113),(999,136351656632416),(1000,133053792837696),(1001,1085473625686343855),(1002,1139547611231699122),(1003,37783433413511580656353330),(1004,106115154313373),(1005,9298280537558256320614),(1006,1139547611231748312),(1008,16913465473),(1009,16644055070),(1011,1121528813870399688),(1012,136351656714294),(1013,1058449279075868826),(1015,15705358447),(1016,9335174031209743712409),(1017,133053390217312),(1018,1044962120432017583),(1019,1040432130981970062),(1020,15435948062),(1021,15704383518),(1022,1080966173405634672),(1023,136355548889177),(1024,576529479699947630),(1025,133606770761839),(1026,139104530219191),(1027,1116994970424639603),(1028,15503745190),(1029,1117025760978100344),(1030,1117025760978100313),(1031,15435948118),(1032,80273610948686),(1034,7563885732483294199948),(1035,136354877939814),(1036,842269899086766219),(1037,136351924822074),(1038,3210089279036695240729),(1039,16241320039),(1040,1035930179346415643),(1041,16644964481),(1043,842274297670213779),(1044,132505715417264),(1045,102816619552907),(1046,950326047667380249),(1047,4612231017210057261081),(1049,128655343706208),(1050,828762948562706567),(1051,131957099716687),(1052,8523269561548874842287),(1053,1139516821147631786),(1054,8486204891527316242454),(1055,797197610338566158),(1056,12550873242),(1058,6567734513308464062525),(1060,8633918497494601515146),(1061,1094477526070509718),(1064,1135043453391888414),(1065,4464621029226963279897),(1066,136902151209120),(1067,4501523500931586908202),(1068,102816284008587),(1070,797207507151323168),(1071,806209208243904534),(1073,69823804902845401987997718),(1076,8486011236745889906720),(1077,1139516821147566234),(1078,38690090871222504912248857),(1079,4058747597217444741134),(1080,1085497266260017296),(1082,129207784300683),(1085,56825306493165181198278796),(1086,581900129672843494267743715462),(1087,1139544862318485724),(1088,864757652734271518),(1089,1116999922856960055),(1090,1089999765570019392),(1091,4353683833214512390169),(1092,4353949547791953354774),(1094,16980476124),(1095,134706416476306),(1096,1085497268072218825),(1098,1135043461780512846),(1099,102262836715598),(1100,1139544860908855483),(1101,12885540897),(1102,1035933474257379361),(1103,38690090871215907775381529),(1104,15704383535),(1105,16309174461),(1106,7084207325725359611937),(1107,106115422896282),(1108,995414828352340162),(1110,977397681063780546),(1111,100617260572822),(1112,16712007896),(1113,4243233079294842822703),(1114,70424282919606135317520431),(1115,1053968769527701568),(1116,1121523865061171353),(1118,684627416971264024),(1119,12953452704),(1120,1094477526070542490),(1121,1053945679448522926),(1122,126456320352314),(1123,9335137998014409965762),(1124,1139547611231781084),(1125,1121502422369714342),(1127,132506923581645),(1128,16980345011),(1129,126456722677824),(1130,4538335941879778246681),(1131,139100771729562),(1132,1139543212648243401),(1133,85214298890262),(1134,391830761847865369),(1135,1094498968359362743),(1137,576527830633832558),(1138,563017031550353505),(1139,1089999762885664792),(1141,136905573990589),(1142,544971293066723360),(1143,128658296397854),(1144,1121528813870252208),(1145,869298094524833945),(1146,16443203754),(1148,265729972281516054),(1149,576527829895405623),(1150,8633913976300372017275),(1151,576527830432210991),(1152,138546720129083),(1153,5756032712776511356943),(1154,1099011914909311159),(1156,9297807599670978142223),(1157,1053947873034772511),(1158,1094478076094898330),(1159,78617229123606),(1160,1121502422705299616),(1161,355801964828868625),(1162,128655746220065),(1163,136902150979741),(1164,869297544769020057),(1165,1094503914618151051),(1166,4353827965996116664351),(1167,436896994691334169),(1168,391843406298734618),(1169,61057026490673648194666635),(1170,133603280773274),(1171,1139544312159985847),(1172,1040428282691068039),(1174,37783470306985980824322080),(1176,103366643826845),(1177,4353895520541424082966),(1179,576527830432407631),(1180,136904701575369),(1183,576529479699906619),(1184,69823804902845401920643094),(1185,136905506832567),(1186,9298240006267967471818),(1187,1121529914053157080),(1189,1058442130236776587),(1190,106114684551321),(1191,128655746261056),(1192,1040432681274515591),(1193,1139543212648104124),(1194,1139547611231772903),(1196,126456723005504),(1197,116009685147786),(1198,128655075172406),(1199,265742616665235481),(1200,109413756493959),(1201,869297544165040273),(1202,133056611442766),(1203,549504033108009025),(1204,132504104468625),(1205,4353868498392762802201),(1206,6604465833934066016281),(1207,133606435250386),(1208,16108044399),(1209,4353895520541424107599),(1210,9187523493234663153830),(1211,71031291772864227788972058),(1212,139104932552859),(1214,4722803382616940863517),(1215,12886179873),(1216,1121502421899804825),(1217,9335174031210750476482),(1218,15704383584),(1220,3209999211442194341917),(1221,136905506963639),(1222,1121530463808970968),(1223,136905507012801),(1226,9150666051479267770566),(1227,136905506832571),(1228,4353900032388126924879),(1229,83015275634702),(1231,1121528814205984976),(1232,15435948079),(1233,544971293066526745),(1234,436884901674221593),(1235,1085494517279613073),(1236,1121530462130938039),(1237,1139543212648112304),(1238,131947905556510),(1239,6936818042703792300054),(1241,9335137998015349522633),(1242,16644055118),(1243,9150638998538911440939),(1244,544988885588344857),(1245,869298093920813089),(1246,869298093920854161),(1247,139104597278905),(1248,16912490574),(1250,576527830633791543),(1251,391848903789723673),(1252,8597223194669492920498),(1253,75264635322574957228515506),(1254,7158178969948368552070),(1255,76171476923422911161360416),(1256,1139540462862344379),(1257,391843406298734606),(1258,136347495440417),(1260,851246854389039136),(1261,100059920646177),(1262,1085473625686270105),(1263,544983389170819097),(1265,139104932921527),(1266,7158129430352400441490),(1267,9335137974922652278937),(1268,139104932790456),(1270,136905372664009),(1271,576525631207882811),(1272,136355146301551),(1273,9187564043226314383554),(1274,391830761847857166),(1275,102816619511958),(1276,139104597278907),(1278,824254950485975175),(1281,103366643630131),(1282,121509458231453),(1285,1085494518957547718),(1286,102814740168782),(1287,96768432914478),(1288,1085473625686147217),(1290,132506990485703),(1291,100060793077810),(1292,8486340043500361138232),(1293,4759723890163034218518),(1294,6789226075715606405134),(1295,1035927981665935530),(1296,8295777898883607280199393268129810),(1297,139104932823227),(1298,136903694917815),(1299,864786790261981206),(1303,995407130697097394),(1305,126456051916854),(1306,1044962122311057582),(1307,8744815161660094955674),(1308,571986937804181850375137493024),(1309,136903694672038),(1310,1139544862318362829),(1311,12282282134),(1313,85214298890254),(1315,136905372786904),(1316,1121528813870047398),(1318,1121515617918664857),(1319,4169401058206027358239),(1320,10201784459),(1322,14564253847),(1328,5050916748228279694518374927654944),(1331,136902151209136),(1332,1058448728716075162),(1333,128651250065504),(1334,139104932921560),(1336,139104530170044),(1337,139104530301116),(1339,1094503917571096746),(1340,136905506881729),(1341,4722803379867624931353),(1343,837769594638655542),(1345,8892150395978708860944),(1353,1116958680366063631),(1356,78617229123610),(1358,563014832191529019),(1360,1094503917571219669),(1362,8633913992245169733770),(1363,1085463728604979342),(1364,9150404799260976144438),(1365,1049458024417689794),(1366,8966176092743431454914),(1367,73450582312183234219262006),(1369,136905506963643),(1370,103366643761299),(1376,873796744135131270),(1377,1040432681274695830),(1378,752166012648308758),(1379,8523413684433464967302),(1380,1053944573828915243),(1381,8670987639222433071242),(1385,102816686727191),(1388,4058639506978097119249),(1390,1040455770549117063),(1398,8929021365024385925136),(1399,1139547611231772898),(1401,136905574121651),(1402,563014832191553595),(1403,9664061455),(1404,4722875446807444717585),(1405,128102769434758),(1406,355810211233259542),(1407,508960090113040416),(1408,396364601467789343),(1409,1121502422637977753),(1410,7158183480145401471146),(1411,102265051004955),(1414,8855274910680431263771),(1415,824256600088977543),(1416,6715123808968777523254),(1417,133605830893746),(1418,7158178970498392998043),(1419,138554371817681),(1420,1135039612953886896),(1422,127008760971398),(1423,1094503917571063974),(1425,1094503917638443174),(1426,12550873258),(1429,4169459600052776476686),(1433,8486321976872633163830),(1434,106115422945440),(1436,76473561182700542774075563),(1437,9335133471323024908448),(1439,1058470170803527855),(1441,1139544862251368636),(1442,96768768532615),(1443,4464548963385379913745),(1444,1139540461520175292),(1445,1121530463741853880),(1450,1053944579198673062),(1451,73146727214986083770294298),(1453,553996086386753568),(1456,1121528814205984944),(1458,1139532212565377168),(1459,139104932954299),(1461,139104597278877),(1462,1139544862318485692),(1463,1094503917571219657),(1464,16644243545),(1465,83569393999950),(1467,134702523932838),(1469,1089954680358510679),(1470,96768768655499),(1473,129208119345182),(1475,106115490046128),(1477,58639839069350577686372486),(1478,563012083009585200),(1480,1121531011081502914),(1481,8929215040155234287762),(1482,1116992771736944750),(1483,1053900589001482255),(1489,139104126623791),(1491,14564303000),(1492,508960090381475872),(1493,68727597850734),(1495,544988887132012576),(1496,72846488431799445993488416),(1497,563014831989858363),(1498,508942495779250208),(1500,576523981604872279),(1501,100617059221639),(1504,1134986279256858705),(1505,702640713217220636),(1507,4612231017210392829981),(1511,1135033558256771143),(1513,101167351849095),(1516,1117024664487215270),(1519,133606769811486),(1523,9002857885867223261337),(1525,106115422937264),(1526,1139544859566686396),(1527,990909029567119507),(1529,1085486821436424344),(1534,8855085744102180585504),(1536,4612194978516896579613),(1541,8670811983992216232071),(1542,1094478076094898346),(1543,1094477526137757831),(1544,102816686727318),(1547,136901748514982),(1548,508955138552217617),(1551,102816686727334),(1552,1121523863114940586),(1554,102816686727303),(1555,702630267856855070),(1557,842274297670353043),(1559,1040432681274720431),(1562,16308363294),(1564,4722911471757045719072),(1566,4612217506962810355762),(1571,139104932995265),(1572,101167352037523),(1573,8928778133259636375584),(1575,9187564043226314096814),(1576,1139547611231748280),(1577,481918149437243418),(1583,517946396499173398),(1584,549505682912428129),(1585,8633913992795529732231),(1586,102264782405655),(1588,139101174431904),(1590,4058639521273291857951),(1592,139104530219195),(1595,133056611459195),(1596,4722659249834464370713),(1599,7449870383),(1600,16443097184),(1603,134703195054263),(1605,355810761995763743),(1606,432371955661062175),(1608,211686776753012753),(1615,869298093920878737),(1616,1990851),(1617,1099011913835569335),(1618,463918595744325646),(1619,1139531664957341872),(1622,576527830432489579),(1624,1139539910891790493),(1626,9150666051479267631279),(1627,103366643630227),(1629,120960373571611),(1633,783669768019501078),(1638,797205857883873312),(1639,1121530463808970936),(1641,132506923409578),(1642,562985691509096480),(1643,1121529914053157048),(1644,134156727853234),(1646,129205167055002),(1649,9187527987483609186358),(1652,4722875449006535335984),(1655,139102986404025),(1656,9187523495984113320089),(1662,16980074653),(1672,36574359938868021761269782),(1675,4612230989720118886429),(1683,265729972281516046),(1684,2914851301864795004957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dac1fac73f0a8d 0x11de48986e68843 0x125e34d85170e45 0x1f1439884070bad) (w 0x16f440d84068977 0x108425d85170d3e 0xe406980ef1046 0x101e0f181e50326)) (q (w 0x263c1b780d505b9 0x11416ec9430ec2 0x207c1fa44218072 0x10840f280f705ba) (w 0xb76092823d080e 0x5c426e80d5006d 0x173423b8630806f 0x78c203803705ba))) (q (q (w 0x8f405982530582 0x20f434d4037824a 0x2c1c08e41718072 0x1f8409289370c56) (w 0x243c0e242c18ede 0x20c19c83e3089e 0xe416084d9008a 0xb141558171039e)) (q (w 0x8f4059803702da 0x12fa160c253024a 0xc6a0d9c62d0366 0x1a920d9c1b3126e) (w 0x1c042fc891f01da 0x6cc2a6863b0c36 0xeec1bf88a3103e 0x2d2c4d4843f01aa)))) (q (q (q (w 0x5c416081ad0842 0x8f405981930072 0x88c155816d024a 0xde1298037058a) (w 0x11cc17483351725 0x6fc025840f08b2 0x11c402380d3196a 0x1d7c06a800f1476)) (q (w 0x794624823d0326 0x80c0ba88091072 0x12e1298037185e 0x3bc5b88361175d) (w 0xe845fe40d38326 0x14d407b80d31352 0xac552842f089e 0x334528829917a6))) (q (q (w 0x31240fd81930072 0x12c617821903ca 0x20e40f18125047a 0x94c01b81751012) (w 0x7ec5a58406806f 0xb2c163810d0446 0x94c01b87d90f7e 0x126201bc1930356)) (q (w 0x18ea025c62f0fc6 0x27040b281cb1916 0x126411c8b870a9a 0x45c64082190446) (w 0x512069c253006e 0x323206ac12512d2 0x5943f0804b0932 0xb1c0e581cf0896))))) (q (q (q (q (w 0x94c08b861f117e 0x13cc2f640ef806e 0x406a81170932 0x1534215410d806e) (w 0x406a811708aa 0x1a5a0b8c10d006e 0x16e02d89b70aa6 0x54c1f488d11439)) (q (w 0x1a40b8816d03d2 0x406a8253022e 0x2702077c0ef006e 0x18ea0b6c9b5188e) (w 0x18bc62381718a9a 0x5b4077804b0327 0x3be01b8117021a 0x4411824701ed))) (q (q (w 0x4360778253006e 0x1b4a0d9c25719ad 0xe1c5f941bf8e82 0x23420fdcccf02be) (w 0x8f6151883b0b6e 0xcca14cc5ad0b65 0x53c33642c189ba 0xb7612982ab0fb2)) (q (w 0x43408b84990dc5 0x7fc4654335806e 0x9601283ea87c7 0x3c20882d911bd) (w 0x24321fac52b07d7 0x101e106823b0436 0x40d883d911cd 0x108608b870b12ca)))) (q (q (q (w 0x7a45a181a111e9 0x10fc536442b8546 0x112e36b81d30f62 0x1c9c22583a11895) (w 0xfa430b814307a6 0x74c62388850e16 0x50e0e980851446 0x1f4c0d4897f16ad)) (q (w 0x3fc10f81b1014a 0xa9c46b853701ce 0x112e04281d311a2 0x6a40d883a712f9) (w 0xf4c0a187330a76 0x112c1f486170e16 0x10840d4414383a6 0x62414241438286))) (q (q (w 0x7bc09288db0546 0x74c15181431686 0x21401c8687018e 0x2d6a01cc1a90362) (w 0x92c0e944218272 0xd5401c88850842 0x25940d881430e5a 0x2fb201cc70b0352)) (q (w 0x30e20a1c2e709b6 0x14ec29b870707a6 0xb9e01c851903a6 0x4210c1e70951) (w 0x10c439285cf0be2 0xd341aa8357049e 0xe9c1ff84ff09f6 0x146439485410a76)))))) (q (q (q (q (q (w 0xb9c38384c90072 0x112e01c85190e52 0x115604282a703a5 0x47222cc53b0b29) (w 0x3940e94471825a 0x184a23bc455010a 0xa1407380ff08e2 0x74c23783e511a2)) (q (w 0x31c3838455010a 0x6c401c85190d06 0x26ec490446f8352 0x230c14289e701ce) (w 0x6c40d48455010a 0x4b4173447183a6 0x23441f485310c26 0x11bc244804908e2))) (q (q (w 0x115463b81d308ee 0xe428c86830e0e 0x112a173c1a90362 0x6a44b2845509ee) (w 0x1464173890b110a 0x2bca225c1b10072 0x14c42258729087e 0x146436788d10f62)) (q (w 0x1d40e9846f0072 0x1a0c0d48455010a 0xe428c82e71216 0x2140e980e50362) (w 0x33bc062407588aa 0x7fc14281010782 0x1464367845500ea 0xe60e980850072)))) (q (q (q (w 0x243410f83cb1945 0x7f411d40758072 0xe460688c300ea 0xdcc0ba83c680eb) (w 0x328c607823b05a6 0x88c10d81cf120a 0xfd203ac03900ea 0xdcc066404d809a)) (q (w 0x3161d3857e810b 0x6a6346851d0d65 0x6c1d387451035 0x15041cd41b189ee) (w 0x8ba173c0bb03a7 0x131426484cf09fe 0x150429d82e706d2 0x1d413c80830072))) (q (q (w 0x1d4332801b07eb 0x95c337444b8482 0x94e03a82530896 0x31443ea89c905a5) (w 0x94c03a80830072 0xfd612783f48897 0x115601c82ad003d 0x1994197866f07e9)) (q (w 0x112c22a81a9045e 0x6a197c0750106 0x1d433282b307ea 0x112e03a866e87eb) (w 0x112c1fa80ef0351 0xfd61978075045e 0xfd462883630fa9 0x20c01c8253065e))))) (q (q (q (q (w 0x30bc000425380ea 0xd8e1698253065f 0x242c09c851d0d2d 0x14742e743f58352) (w 0x243c0e4444b8b7a 0x94c12a836288ab 0x94c402808284a7 0x184a03ac0750072)) (q (w 0x327a129c6030a3a 0x94c2258001055e 0x4cc09681370cca 0x494419827907ea) (w 0xaa449842538106 0x327c21582c88553 0xa14081812912fe 0xaa44bf82a3024a))) (q (q (w 0x327c09d436384a6 0xa1407f825f1186 0x94a09dc125058e 0x4ee129813b053e) (w 0x1aec0c181390e1d 0x60a129c13b06c6 0x94c28a83631216 0x14543cd413b8276)) (q (w 0x93426842538b52 0x43608684d0849b 0x30a1b1c4cf0981 0x5b426840c381a2) (w 0xfd612a848082db 0xf5a215c48718d9 0x11e459543d7821a 0x11c638b874a88df)))) (q (q (q (w 0xc0a23bc48510dd 0x13c449b430386be 0x6d662381b48903 0x28e2242c5510a01) (w 0x88c11044bb8ab2 0x24e16880928443 0xd2247c55b091d 0x15542a340358296)) (q (w 0xacc26882b8897f 0x13660cb81c48573 0x1dfa0a1c2e30285 0x1d044f944db84ae) (w 0x886171822089e7 0x4a01ac0fd0069 0x3f609d80751242 0x13ee07380750d06))) (q (q (w 0x13ec28a80fd0d15 0x1a0a07ec0e700ea 0x276439b406180c2 0x229c35d8245050a) (w 0x1d403080830276 0x94a27dc0fd0e6e 0x14ae04188491252 0x2c041d084d311d5)) (q (w 0x20c4cb80388a63 0x152c1b485308a97 0x3f414284fb0072 0x13ee041807500c2) (w 0x31c09d8afd0dd1 0x13ec28a807500c2 0x2d8458b88f08a63 0x1ca468b86128a97))))))) (q (q (q (q (q (q (w 0x145401c8ab3054a 0x4ec5cb81208aab 0x145403a8061018e 0x2174295455989f6) (w 0x14ec11184c506e6 0x654142828b0276 0x45c04180fd0512 0x15642e786b30a62)) (q (w 0x65601c84fb0a2a 0x1acc0ca82d30aa9 0xa1427d85150276 0x20c03a806101fa) (w 0x20c07e8285053e 0x21b2030c0750026 0x1c3a07ec5410a76 0x145439b419594d6))) (q (q (w 0x1840c142898e52 0x60e1d381d280c3 0xdd603083750071 0x8bc26282490f8d) (w 0x1d41a880390a82 0xdd227dc3690752 0x18401c82650fe2 0x14c60b585628a57)) (q (w 0x1d41a884fb1601 0x199227dc4f704f2 0x97e41984fb04be 0x97a19bc3370071) (w 0x18419b822f074e 0x14ac2b7425f9066 0x18401c84cf06ea 0x18412f8c68866f)))) (q (q (q (w 0x135c0f2833284bf 0x97c15182c91186 0xe212fc0610072 0x3362295c0610616) (w 0x150411780c50992 0x90429588330072 0x15542678cd88aab 0x8ba2aac0610072)) (q (w 0x20cc2aa83371872 0x14ac09d853b07a6 0x31c4898106866f 0x13ea225c1510896) (w 0xcdc1ba822f074e 0x31c0e943378a56 0xcdc225866483a7 0x1d41a8825f0276))) (q (q (w 0x14ac419852b04f2 0x97e1d582e68277 0x31c1b481831065 0x60e03a835104f2) (w 0x132427f813b0361 0x14ec1228183098a 0x4ec0d480390a82 0x2fb209dc07506a2)) (q (w 0x15d43ee843d0436 0xb4c1b481d30742 0x1f542678ca1098a 0xd4413c813b045e) (w 0x4ee03080750072 0x4ec03082690071 0x18426b84c48277 0x2eba030c0390276))))) (q (q (q (q (w 0x2204310413b86aa 0x1a1457f867c8307 0x74e03487828363 0x18603a80610025) (w 0x12c05d812715f9 0x126430785ed0de6 0xdc08b82dd0002 0x12e07783351046)) (q (w 0x18ea03ac2ad14e1 0x10c457c41279212 0xb9e26d804a84d3 0xcde2e4873915b1) (w 0x13744f182ad0af5 0x126436382e70096 0xb9e0868037022e 0x12c12d80d31695))) (q (q (w 0xb7430740d385ce 0x7cc34b862f02b2 0x1c3c02588cb07c6 0xb9c08681170932) (w 0x1c3c28b869685bb 0xde01b82dc85cf 0xcd42438165066d 0x5d408b84990e12)) (q (w 0xb7608680d3006e 0xcde0928d290c5d 0x18bc03480ed0245 0xcdc48885610166) (w 0xb7412d83f10c1e 0x45c08684990d2e 0xcd401b80d302ea 0x72c082404b8096)))) (q (q (q (w 0x1264243804b17d6 0xdc0b28175022e 0x3bc19a810d01a6 0x18c4278862c806f) (w 0x34e3a081628097 0x13c420d864b0a8d 0x4160a3869681df 0x4360bf87cd0bd9)) (q (w 0x48e002800900e1 0x17e20a3c1710c5d 0x37431a416383a6 0x5c64ea86b881bb) (w 0x1cba0c1c1830c71 0x74e34286b5048a 0x1c3412dcaff0e5d 0x22c35542dd8dde))) (q (q (w 0xcd626b8b6a8117 0xcde37784830e41 0xdd60a283f90251 0x3a1d5c8b70a8d) (w 0xf8e12a83f50ebe 0x18c2108c2110dd5 0x1a1a1f8c681018e 0x2232225c6710a36)) (q (w 0x136e234849987ca 0x195227dc039008a 0x13ec526841d883a 0x1b5c1d081550fe6) (w 0x231c232849889f7 0x126601c80450dae 0x126624c84fb0e59 0x231c526841d0d3d)))))) (q (q (q (q (q (w 0x1a441d080450072 0x1fcc24c851b0c46 0xc24022803909b6 0xc242c280448613) (w 0x10c4586891e883b 0x117423286550a12 0xfa42d5858d09ba 0x55424887f3083a)) (q (w 0xc2618480450072 0x1076346851b0d6d 0x22e2248ca7f0d15 0x134c1844499949a) (w 0x1504325839889b7 0x6c01b801289f7 0x6b44aa84408037 0x155620088b48a57))) (q (q (w 0x17822acc2130f11 0x125a2adc5f90a2e 0x150c20084090836 0x1a4a20dc0830a82) (w 0x145c348455d9202 0x15642ba45618dbe 0x29342ac856e8af7 0xf9426786670af6)) (q (w 0x156a1f2c309077a 0xf3c2acc54112d6 0x17f42bdc64b05ce 0xc2400d83bd0106) (w 0x10c4077457d87ca 0x14ec2be82630a16 0xfcc200801b0a86 0x20c18485fd092e)))) (q (q (q (w 0xc2426983e5077a 0x136c131850a81df 0xf3c173896b0ab6 0xf962a0801b0c96) (w 0x84204864b0835 0x13ea20dc0830612 0x250c4c583690812 0x20c28584310836)) (q (w 0x6c131830909a6 0x262c010441b8742 0x2a842bd402189a6 0xc24041841b0776) (w 0x16f428b85d68837 0xc445b783e489b7 0x6c20d83090106 0xf3c2ac801a87cb))) (q (q (w 0x1024010441b85ce 0x6c20d864b0043 0xf9414b83090106 0x119429543e58612) (w 0x23440d680610622 0xf9424688c90b0a 0x69a077c0ef0612 0xe447141a78332)) (q (w 0x16f43c386708613 0xa3c35543e58d26 0x1a4507441b8c16 0x33c50b44fb80b2) (w 0x141c60f801a8a57 0x15ee12e89508ab3 0x115a2bec21f137d 0x128625284a70942))))) (q (q (q (q (w 0x1d9c3b783370a8d 0x129601b86b909a2 0x17dc25281611015 0x1ae414786ff0b5a) (w 0x3b408e80b3006e 0x6a252c6190d46 0x3b425286891242 0x45a252c6190d46)) (q (w 0x1a8c69384a50ad6 0xb5c22d44a58c32 0x67c2b5c19705b6 0x16561308b348b17) (w 0x18225ac4b50735 0x23c22d5c039040e 0x15d2198cb610662 0x1eba246c48d0436))) (q (q (w 0x221a2bac20f0136 0x1ad424585470962 0x132c21886bb0f0a 0xec426884050a02) (w 0xec426883ff069a 0x19cc35c85e30186 0x253c2a340c38cc2 0x101627889728763)) (q (w 0x16aa17dc29f05f5 0x4bc090448b89b2 0x4be01b80b30196 0x122258c3a70731) (w 0x12626885530a9a 0x68c001818116f9 0x13660f28003943e 0x2f622d9c2ed0ea1)))) (q (q (q (w 0x32c5dd45b782ee 0x171e2a6860e8b8b 0x1c12301c4f50025 0xa7c4ee41d783ae) (w 0x17b42b1870c8c0f 0x9244b6461f8cfa 0x1c2c12685468cab 0x197606386fc8cb7)) (q (w 0x1a1a0f7c1ef0a6d 0xf403480370f06 0xf6385866b0c6e 0x7ba32dc0190cb5) (w 0x53e1f482af029e 0x18da01ec03d0dd9 0x19ac37686fd0eda 0x42fa803d0d6e))) (q (q (w 0x7be3f586a0807b 0xabe0cb823d167d 0x1d6232fcac114d1 0x232331c0290046) (w 0x119c198899f037a 0x119e1318cf0811b 0x19a60cb8b251841 0x254a335c0591a4d)) (q (w 0x1974343466d9356 0xe3a32ec03d014a 0x197408e466f89be 0x2bb44a6467b8cb6) (w 0x4e409b85f50d6e 0x1b3e01e81250266 0x1cca36ac70b121e 0x1a84077826d08b2)))))))) (q (q (q (q (q (q (q (w 0xf4052848b0d0e 0x253435b86d50a8e 0x934367867b0296 0x151a22cc0190e16) (w 0x93400c84590cba 0x122a22cc5d30e16 0x1a1c0638547121e 0x1a8440c86fd07c6)) (q (w 0x174c22c861701da 0x93401e80190dae 0x116638586cf0cf6 0x116432d865d036d) (w 0x10320dbc70b0d9e 0x9bc33487590846 0xe9c1258733008a 0x1bf401c870b007a))) (q (q (w 0xd54090805916b6 0x244c2e981e70e5a 0x1b3c01e865d0dda 0x6dc125c5470e16) (w 0x6de00c870b049a 0x1c2c12680190495 0xe413681ee8497 0x151c14580e7007a)) (q (w 0x1b3c33d824d0032 0x8542c041ef8e16 0x196c01c804514d2 0x19ec073803d0dae) (w 0x92e125870b0d9e 0xa9c15881e10d41 0xfdc0a786b683c3 0x3b45ad861700f6)))) (q (q (q (w 0x1bf45bd87eb0d42 0xf401c80a50d0e 0x1c2c367867b01ce 0x92c0f085470bea) (w 0x19ec126801903de 0x660db870b0d9e 0x1ee39684790dd9 0x29601e821514d1)) (q (w 0x13ec0ba89d30d0d 0x76434341b78386 0xaac3ae80d30d6e 0x14fc01e821b0562) (w 0x120c38f84790e5a 0x1a8407686170516 0x1b3c2d080e7014a 0x29600c86ed0e16))) (q (q (w 0x2d841a6877b0e65 0x28145f741d9894e 0x12a20f0c43b05ea 0x2b742cc81e10606) (w 0x1b5c0cc804f089e 0x185c0ec81b7007a 0x2942c086a101da 0x120c367872d0e3e)) (q (w 0x168438586fd08f2 0x14fc01e86d70dda 0x2b0a027c0e70032 0x31c2fa868704aa) (w 0x29601e80b30176 0x4d437686fd1226 0x79c0f285d30d6e 0x6403d804f007a))))) (q (q (q (q (w 0x1c7c24186ec807b 0xf600c803d009f 0x47200cc04f0031 0x1b3c00c803d014a) (w 0x6631b870b0dfa 0x1faa01ec29f03e1 0x134463c404f81fe 0x2c94617407b8566)) (q (w 0x1dda052c19703fe 0x95452841b7808e 0x1e7461787af03b3 0x4f409041e1806e) (w 0x1c403b80790222 0x32404a8625039e 0x1640db81e10012 0xdc0ba87f70386))) (q (q (w 0x30e203bc7af0166 0xf441e986af0262 0x2c7412b84530d72 0x5d43568c2f09a2) (w 0x1e74064809b013e 0xdc3d780770332 0x95c44f86b880ef 0x178c35687d10862)) (q (w 0xac0658b1f085a 0x1ebc617824100ee 0xae0ba803709a2 0x79c2df805d025d) (w 0x11e44f74077806e 0x2d1435580770d6a 0x5d42688a3f0f3a 0x1f4405280190d1a)))) (q (q (q (w 0x8040154077806e 0x28fc528807680f3 0x1894068817500f2 0x1e432b4077806e) (w 0x10043eb4079806e 0x2db458e86b90d76 0x3c10a81a71492 0x5d435480790432)) (q (w 0x107400c802b03e6 0x1dc2f185c50fa2 0x1de01b8657014a 0x195c03b82030055) (w 0x13441d8402b806e 0x1f4401b802b0072 0x7640384077806e 0x6a403240238046))) (q (q (w 0x253c26880231096 0x195c0ba80770056 0x30ba011c0370d72 0x6cc01140718406) (w 0xdc03b865700e2 0x1ad426882688047 0xbb423740798b7e 0x195c0e580790fea)) (q (w 0x16fc35580230d6a 0x940d14023806e 0x8c0e18b7d0f3a 0x5d403b81230056) (w 0x71a011c0370cae 0x195c0ba802303e2 0x7640384079806e 0x195c03b82030f5e)))))) (q (q (q (q (q (w 0x20b43564095806e 0x2545528ca30c4a 0x87c12a86b90bc6 0x8c03c80710366) (w 0x1dc015865702ea 0x1743554023806e 0x8c2df80370c4a 0x32b435a4023806e)) (q (w 0x95c03286b880f3 0x11d41018c2f00c2 0x195c26881e70d6a 0x1dc01b802b0d66) (w 0x21040d140658046 0x1e7401585750eba 0x5d40e18b7d00ee 0x195c01180651252))) (q (q (w 0x15442c34023806e 0xc2400c40658866 0x10244678aac80ef 0x4460bd85ec812b) (w 0x155c2fb8c470be5 0x4be2a685f90aa6 0x4f642082810615 0x5ee15182c5160a)) (q (w 0xb120d9ca930ba9 0x4f617d82a3027a 0x79417d84d71671 0x1faa09ec2a3027a) (w 0x18d20dbc2a30206 0xe8408f85b51832 0x16400e815301c2 0x3c33181770eb2)))) (q (q (q (w 0x15ac157840d036e 0x42c1418ab5042e 0x2d0c3f5819701ce 0x78c09e82a31132) (w 0x79459d82c3024a 0x141c4118546803b 0x137401b8013027a 0x7944b8821900c2)) (q (w 0x15f200ec01d0ef2 0xb1409ec8410782 0x19f200ec2a3003a 0x17b20dbc6850aae) (w 0x4dc386412f825e 0x15ba0ecc6390baa 0x2c20f0c4dd0426 0x89a04bc38d012e))) (q (q (w 0x2154085809704c2 0xa8c26e81e1050a 0x14c431840979446 0x2c62ed86210c72) (w 0x87c42083c11131 0x17a2085c2a3058e 0x2bf433c86ef07be 0x2c405c810b024a)) (q (w 0x4c04b801d022e 0x158c37740b1806e 0x6260c488c28217 0x736163829b0399) (w 0x18820f0c0370cf1 0xdc09280b91226 0xdc2dd81cd03c2 0x28d20e6c01d0546))))) (q (q (q (q (w 0x62422784850862 0x90459284610d0a 0x1dd415182c71422 0x1a240098aa90162) (w 0x73400e8037012e 0x2e457e8620839b 0x194c0f081cd024a 0x8f20e6c01d006e)) (q (w 0x42c2f441e188a2 0x484183806902ca 0xf04146410b889e 0xa8c0c4810b050e) (w 0x49405c8445022e 0x7404b80b1039a 0xa8c07280370026 0x14d410c89ae81cb))) (q (q (w 0x113c51a410b8546 0x236c00e803710d6 0xa8c00e81890216 0x86451740b18162) (w 0xa8c0f089d10a6a 0x2e407280b08217 0x18ba058c037024a 0x2dc441180b104e6)) (q (w 0xb12058c097024a 0xa8c05881e90536 0x15fa058c539003a 0x43449040e5896a) (w 0x18e4072862e8313 0x4c67e80b90312 0x6412081cd0eea 0x2dc442080e7061a)))) (q (q (q (w 0x2c41638097006e 0x25e00e80010546 0x311c19d85571591 0x12202dc11700b6) (w 0x1052024c7070aae 0x134402d86970a9a 0x16e024818d0356 0x63a058c85f0505)) (q (w 0x8c40b3816903f2 0x1342072c53d0466 0x2c9416341678b2a 0x13440b387e10546) (w 0x3da0b3c18700b6 0x5a602d84d1012e 0x626382854d0e45 0x311c36e854d0d89))) (q (q (w 0x1534381418d89a2 0x15b42cf418f8e32 0x22cc20181850602 0x394627872302d6) (w 0x14fc29e8019081e 0x62c0ad81ab006e 0x63c27b84890092 0x1262688169188e)) (q (w 0x3960b381251921 0x49426888db10d5 0x103c25c899682b7 0x1f8401b8ccf189e) (w 0x15342e4418589a2 0xb1402481e90317 0x634268829f1566 0x6ac0c282d302d2))))))) (q (q (q (q (q (q (w 0x16c072815b0fc2 0x1260c3816702d2 0x12412082bf0161 0x61c02d84d10a7a) (w 0x62c2eb404982ce 0x1fa42a6809080b7 0x24626880370cfa 0x24402480c70025)) (q (w 0x126268803702d2 0xa7c26840918fc6 0x5a40c980908163 0x1342024c4d10092) (w 0x15343454091825e 0x39626880370cfa 0x4be0a380691381 0x56e34b85530d45))) (q (q (w 0x59e34b854d0d49 0x103a0b4c53b10ad 0xdc21c8c4f131e 0x62e2e3861a830b) (w 0x6ea0c6c18509a1 0x6340c4816b025e 0x6ac29f87e101ca 0x131c00c412f8092)) (q (w 0xab42708536831b 0x63e268846b05d6 0x12429f886f102d 0x1b6a0c9c0370fd2) (w 0x13420ddc6c70aa6 0x25c26841cd855a 0x7be03487e283c3 0x6ec5a487b1031d)))) (q (q (q (w 0x13440c7cc47039a 0x8ce65384d083f3 0x1fa43f1812913a5 0xfa426880370026) (w 0xd940e6849f0466 0x4bc2688c4703f2 0x7e441f849283f3 0x1240e681bb0a7e)) (q (w 0x7e609784d1188e 0x4bc2688c470325 0x10ec41f84a88327 0x64c0fc80490a7e) (w 0x13440c7812e8093 0x4bc62381ef0092 0x1a5a024c16d09a2 0x1c72097c69f0aae))) (q (q (w 0xeca0c7c7050aae 0xd7c36541938092 0x1b4c2ab86c683f3 0x134415681928467) (w 0x12407b80491046 0x64e0e884568093 0x74620589ed05d5 0x14dc18884691151)) (q (w 0xab426e850b0a6a 0x6211ec4d104c2 0x286c4e0424b8f12 0x57c456842c849b) (w 0x5940b581890e82 0x9a62688c4701ca 0x14fc0dc805f02d9 0x1b1c2a686de80bf))))) (q (q (q (q (w 0x134462381d10373 0x9b613084d083a3 0x7a402d826900bd 0xe1c28183810396) (w 0x311c0dc81d10a0a 0x6ac2b8405b89a2 0x17e02d82e905ca 0x16c02f815f0339)) (q (w 0x16e13684d30092 0x17e02d826d0a15 0x9b4667824d0311 0xe842688c4700b6) (w 0x62626880370026 0x17c21f81ab0651 0x4c05e809080bf 0xdc0c4805f149a))) (q (q (w 0x134462381b901ca 0x16e02d826d0a1a 0x17e13689e901ed 0x2bbc6288555031d) (w 0x12429f853d12aa 0x134407b8037036e 0x10d205ec05b04da 0x7dc009853d01ae)) (q (w 0x25c09780bd0032 0xdc02d81b701ee 0x63c0b580bd89a2 0x134401b805b036e) (w 0x4be21e832481af 0x6ac0a1805f0ae2 0x3dc06b80bd02ca 0x16c07b82ad00b6)))) (q (q (q (w 0x6ec3d8405b89a2 0x7dc04b815a80bf 0x1fa429e853b096e 0x645b684c9006e) (w 0x119426881cd14e6 0x16c41180490fc2 0x2f42008192817b 0x19b40e5816d03de)) (q (w 0x1243f08465039a 0x2d92024c05b1046 0x794164805f134e 0x12408b84d113ba) (w 0x1f4c10f85371046 0x208c024811709a2 0x45c01b800280b7 0x16c0f084d10092))) (q (q (w 0x45c26881e50cda 0x712001c8230092 0x311c160405b8cd6 0xa02fc4d10006) (w 0x8f44f440bd84da 0x2f4119805f0006 0xab42688003188e 0x17e3f0800389a2)) (q (w 0x3da05ec003028d 0x12408b80d783ca 0x3da0a1c00309a2 0xdc50f415b8006) (w 0x1344024811703ca 0x12643c0809082d7 0x4940b584390662 0x71402c80bd00be)))))) (q (q (q (q (q (w 0x1344024811703ca 0x24600181b901ca 0x17c048826d0595 0x12408b84d103ca) (w 0xb2a048c00301ee 0x13440f2805f04c2 0x134205ec049022e 0x5a207bc05f14f2)) (q (w 0xc0728091030e 0x5a4058816682d3 0xb1414580f70032 0x13440f2800304da) (w 0x17c0ad8049022e 0x9b445182c481ef 0x134441483bb06fe 0x59a07bc05f01ee))) (q (q (w 0xb140c580b111f2 0x51c136814d018e 0x2f407b812501ca 0x4c02f800302b6) (w 0x2f60a184d1006e 0xa2c058885702cd 0x14ec13680e5058a 0x61c02f800309a2)) (q (w 0x35c05e80190122 0x134402481170006 0x151a024cb950007 0x942d3405f8006) (w 0x1dbc3fb81f50aea 0x7d2012c7750206 0x9601287751182 0xc2188af90e5d)))) (q (q (q (w 0x2db43e585468123 0x24421640b18006 0x72c37780250162 0x2c7c2ea86db0b02) (w 0x4d408f4091832e 0x1cbc0ee80bd8d72 0x1bbc10c809108f2 0x2c2048c5d50c72)) (q (w 0x65c0128779040e 0x7c2012ccdd04fe 0x103459f826f0216 0x9fc2c08025040e) (w 0x24419b86db19ba 0x169c0e0806f004e 0x16413f80a10b02 0x337402380e70db6))) (q (q (w 0x48c01e89e4804b 0x941418cdd0db6 0x4042d34025832e 0x3374023802500de) (w 0x1b6c0f38b14804b 0x9e0128cdd032e 0x48c4f281e50179 0x16401280270baa)) (q (w 0x18e40cb80e70db6 0x4b4386402599ba 0x1bfc06386190242 0x9e01b868912c6) (w 0x14030877d0071 0x82c457403d8012 0x31c05d86890bee 0x1bfc0b881210166))))) (q (q (q (q (w 0x16431c8123004e 0x11e5dc8018804f 0x246037806d0b4d 0x944f880470e51) (w 0x1a22012c0030dfe 0x244c05980c7080e 0x76437f80251486 0x16401380910baa)) (q (w 0x19ca012c6ef0c72 0x6a4030820d1242 0x151a013c62500be 0x9c076868d0b56) (w 0x18144bf80030c4a 0x8c35840278d5a 0x1ab43d284f107ae 0x11c4a78026808f))) (q (q (w 0x2ec0b085e2804f 0x234c1ce86ad0166 0xac31280470d5a 0x1a32015c3d7004e) (w 0x47407380ed19ba 0xac33980c7144e 0x189401386ad0c0a 0xa5c2f1402792fe)) (q (w 0xe841d383a90d72 0x9e35686af004e 0x23fa015ca69022d 0x14542fc40918006) (w 0x16ac07740b18be2 0x35e08885e2817b 0x134c07182a517cd 0x4a2071c20704c6)))) (q (q (q (w 0x38c4c08b0303c6 0x258c0a240e3824a 0x38e071813102fe 0x230a072c0010261) (w 0x4072817f0542 0x5fa071c20701c6 0x4072c125122e 0x4c207bc0010262)) (q (w 0x9ec310410b81ca 0x49401b898103c6 0x1882091c3ed09ea 0x11c09c83ed09ea) (w 0x4d607b810b0246 0x4d412e80710095 0x3dc09180470272 0xdd419640478216))) (q (q (w 0x4d60f189808247 0xc09c80791215 0x188c54e863480f3 0x79c03c86330c76) (w 0x4d402380e3017a 0x49407b810b0246 0x2f45ef854680f3 0x2eca0a1c003008e)) (q (w 0x188c0a1854b11de 0x38c02386250c76 0x3dc0858123026a 0xeaa071c079024a) (w 0x50e00180bd0a96 0x1aec0a181910d69 0x1e407181391216 0x42c0918135008e))))))))) (q (q (q (q (q (q (q (q (w 0x11e001812501ee 0x182a03cc00311f5 0x17a433c869312be 0xd0c1ce40e38c56) (w 0x2ec1d480f78242 0x1b2c1f141438a8a 0x203c3ca81430bde 0x51e24381170906)) (q (w 0x21d4206899b02c1 0x203c0a185ef0f5a 0x11fc38d81990ed2 0x51c24381170e7e) (w 0x248a0a3c7950906 0xc4f7415b80da 0x18a403486be82cf 0x5ae001880082d3))) (q (q (w 0x27120b6c8950afd 0x80c00c41898006 0x63e10380188317 0x620c8c2090031) (w 0x135c00c419389a6 0x6de2618018833b 0x620dcc4c10031 0x102400c41bb898a)) (q (w 0x7363be80188383 0xaea0e8c4ab081d 0xc1ff41d98006 0x78600183fa83bb) (w 0x13fa0f7c4cf0031 0xc28042038006 0x8261b78018840f 0x1252105c3730031)))) (q (q (q (w 0xc1fe42338006 0x936001852c847b 0x62106c20d0031 0xc15b420f841e) (w 0x9b6255888e84d3 0x62139c4ab0819 0x1d2400c427b9286 0xa061c1801884ff)) (q (w 0x62146c3e10031 0x2abc00c42a38ec2 0xabe2128018854f 0x62159cb130031) (w 0x328400c42b7981e 0xb06001852e8577 0x62161cca30031 0x265c00c42c998a2))) (q (q (w 0xc064c1801885eb 0x62181cc710031 0x201400c4307924e 0xc2e4c580188613) (w 0x24fa186c9550031 0x29dc00c43258006 0xcee61a80188653 0x23a0fac4ab03e9)) (q (w 0xc044408f8956 0xce619c80188113 0x6200fc01f0031 0x12ac02243438bfa) (w 0xd7e001855e808b 0x621b2c4ab0fe5 0xc029427584ea 0x556255815480a7))))) (q (q (q (q (w 0x1d9a1b7c4ab1019 0x12ac27443738006 0xe0e492801886eb 0x621c3c9470031) (w 0x199c00c436386c6 0x4ae001812a871b 0x621d5c5250031 0x2c8c00c41fd83fa)) (q (w 0xece0018a7a8763 0x33a21efc0030901 0x263c00c43e18006 0xc16182801887ef) (w 0x67a1fdc8a30031 0xc61c419f8006 0x12ac001851087fb 0xfce1f9801887ff))) (q (q (w 0x621f5c3eb0031 0x13400c4403880e 0xe62558038809b 0xe7a203c4ab09f9) (w 0x21400c439f8006 0x10262558558810b 0x62205c0030b15 0xcd400c407580ea)) (q (w 0x1036255844a866b 0x6217dc2fb0031 0x246c00c440f891a 0x1c60388018882b) (w 0xe255800300ed 0x6203bc0950031 0x29cc00c409582f6 0xa5e14b801882f7)))) (q (q (q (w 0x620b0c1610031 0x11c00c4027804e 0x10764018018808f 0x62212c96f0031) (w 0x12ac0b640198042 0x5b610f8b768043 0x17a21ac14b1029 0x794069444b89d6)) (q (w 0x1cfc02f40d3988e 0x11a601c805e88b3 0x1fba235c47f00bd 0x1a72237c9710872) (w 0x338a240c69308fe 0x1a4a242c6791622 0x122634f869715fe 0x18ca245caff0cf1))) (q (q (w 0x782246c613025a 0x1a640a944938742 0x2f1a24ac59504c2 0x1d0c001449987ba) (w 0x11a2001c02d0d12 0x127e00984ed005a 0xc24f85b9118d 0xe840ee834d0d0a)) (q (w 0xe84245867707a6 0x122e09686208007 0x782001c6010006 0xc30083a10916) (w 0x5ac34540038cfa 0xb400984ed0006 0x4c01683fe8007 0x127e599896a8917)))))) (q (q (q (q (q (w 0x1804310812d0cf9 0x1884099867c8957 0x124402f44b58bbe 0x12ae1fc84aa896f) (w 0x12ae25589db0ce5 0x12d225cc1c107e5 0x2bd434544ab8956 0x1306241805e896b)) (q (w 0xe0a261c1c104dd 0x39c1be44c58542 0x131e50a8a0a86fb 0x81a267c3a103b9) (w 0x79433644d18862 0x135e1568b6c89a7 0x1b1a270c34d0765 0x13a6003800b114a))) (q (q (w 0x18ba27dc3e90219 0x13ec1f4817f82fe 0xc5c1918ba889f7 0xd24510803b0b1e) (w 0x12ac33a863d0e7a 0xee1aa8479088e 0xf5417589b30d15 0xc9c1a6859106ee)) (q (w 0x19fc1fe83af03ba 0x4c33b84ab0cea 0xbaa18bc1c1119e 0x233c232828d098e) (w 0x1ecc18b43238382 0x1dc1c386890eea 0x4425b43178cee 0x1a1418b86810906)))) (q (q (q (w 0xdde00980c10076 0xc040f788d90f1d 0xbc32943af88ca 0x19c2dd81cb03ce) (w 0x13040ee834d06ae 0x441bb83af0f66 0xec34283170d02 0x30433886770956)) (q (w 0x19c2017c67d0026 0x19f201dc479096a 0xec18686890276 0xe4c1cb84ab0d0a) (w 0xbc00982f10d02 0xa0410c83428077 0x233c21d82eb0412 0x1a040e0827f0076))) (q (q (w 0x19dc01782ed05e2 0xd340ee402f8026 0x19e4463859c8077 0x122c01c85130d16) (w 0x19f433b84ab0742 0x1a2c65885708183 0xc20680390a26 0x122c06082e905ca)) (q (w 0x3060f383308007 0x79c478413b8b3a 0xa1410b811484ff 0x8601086ee8503) (w 0x175c5e081410479 0x6c433c41418e1e 0x11140fc41b18956 0x2bfc2f941f985be))))) (q (q (q (q (w 0x1f6c210873085cb 0x74218bc34d1782 0x20240078b1d0332 0x26141d389f086ef) (w 0x1d0419882ea8727 0x13e424443318772 0x2dcc37143978d2e 0xf561eb80228773)) (q (w 0xcc2210c35903b9 0xcc641488f10c3a 0xe5a21dc3570765 0x15ac2c04105820a) (w 0x1f9c27989ec872f 0x12260f288f0888b 0x1ad2245c1e71985 0x1f1439b44b58272))) (q (q (w 0x13e6030805e898f 0x13f631181330bc1 0x109c11a81f3036d 0x1e400941b782ca) (w 0x10e0218526884f 0x17a27fc5ab0105 0xa4c34b45019066 0x8cc218829f07ee)) (q (w 0x1d5c0e5828b0c1e 0x18fc13082cb058e 0x11d431780370cfa 0x31a2119c7070e12) (w 0x13e2119c23304c2 0x1c1c38484750426 0xa4e11980370f9e 0xa4c634819500bd)))) (q (q (q (w 0x1c2423a82330f9e 0x6563de80370e0e 0x2c6414f843909b1 0xdc62382610fa6) (w 0x61c629423383ca 0xaac30780ed00b6 0x18bc383829f0d2e 0xa2c0f28195024a)) (q (w 0x24a44e6405b8fa6 0x2104320810102a6 0x1b1c58286070426 0x16c0f28195057e) (w 0x59430f80128527 0x8cc01b8b5513ba 0x16c0f28195057e 0x112a0cac29300b7))) (q (q (w 0x16c22180950072 0x8cc0ca870508fa 0x16e38386c703ca 0x1c3c38384490e11) (w 0xdc301409580b6 0x65400e8094832b 0x19f200ec0370cfa 0x1c2423a8037084e)) (q (w 0x16c00e88330e0e 0x11d406c87ee803b 0xb2400984f500be 0x19f438382410f6a) (w 0x82c1fd811480b7 0x54c2ca409581f2 0xa7c4de849481b3 0x2e34027863282a7))))))) (q (q (q (q (q (q (w 0x72c31a874f0c76 0x98416287d3012e 0x54c14f862f01b2 0x25c600863a809f) (w 0xb1c3e981250c6a 0xfe42fd862b053e 0x18bc311804f04ca 0xbec1288282809f)) (q (w 0x2e34319876504de 0xdc3e081ab0c76 0x25c311829f0c6a 0x72c0f281e30e9e) (w 0x366027862f0c46 0x1cea0a9c2571849 0x11ac35e4195818e 0x198405c82308467))) (q (q (w 0x281407c811484a3 0xa4e21586588507 0x19b20cac4f50329 0x76421481cb0516) (w 0x65436042bf848a 0xb3425841958c4e 0xc0c26142c785a2 0xa3c15c42c98382)) (q (w 0x440e85e48597 0x1b2217dc6bd0cb2 0xa8c00c83a1080a 0x1b040ca867505a2) (w 0x8cc36643038d7a 0x1c2119c303017a 0x8cc27886c904ae 0x189c09c86c105f6)))) (q (q (q (w 0x65433a80370d4e 0x139c16342338d8a 0x1b62181c6c50d82 0x1b42119c3030466) (w 0x2b0c0af865908f6 0xea436c85e504ba 0xe6416380b30742 0xb4416686c10e76)) (q (w 0xb1e2a281950cea 0xb4636484830d79 0x8cc36484eb0e75 0x1a3c0cb89f68607) (w 0x65433a851b0072 0xc0c059805f0466 0xb4411986c909d6 0x4e417d86c085a3))) (q (q (w 0x19d401b86a70c4e 0xb4616886c5032a 0x1b1217dc4ed0d81 0x1702163c2d1058e) (w 0xc0e02c86d1154e 0xb1c11982fb00bd 0x1cf41ab83028467 0xb3c16683450696)) (q (w 0x1af42a186c502ea 0x65433a823305a2 0xb3431386bd0526 0xbbc43e4195859e) (w 0x5ce0b988750ad6 0x225c403841f0035 0x150c0b2817301de 0x8ce20c82730a82))))) (q (q (q (q (w 0xd941b78a4f02a9 0x3bc28d80370d1a 0x283443e4293912e 0x198c4fb42c790ea) (w 0xd2a163c197058e 0xf841aa86f305e2 0xc5402c81cb058e 0x2cfc3ac81c308ba)) (q (w 0x8cc14981970a92 0x70e20c82730a86 0x2d60ca80b5016d 0xe0a05bc2a5196d) (w 0xad42534233854a 0x17a44e386e08527 0x5760ae869e854b 0x572163c17512ed))) (q (q (w 0x1c4c28d80390386 0xbac3d881d48387 0x202423280f50ee2 0x1c3a07ac03902ea) (w 0x5dc13941d58266 0x15ac3ac800f167e 0xb3e00684e8859b 0x27320eac1d50c75)) (q (w 0x17a05bc287016e 0x107402f42878fde 0xbbe1d0829685a3 0x1bda17dc2190319) (w 0xbec0dc41d783ae 0x7e443a800f0416 0x7e620c81c10b6e 0xbee09484a50c71)))) (q (q (q (w 0x8c059828f06e5 0xe9c09481dc8047 0xa3e00d82fb010e 0x248408e80230b75) (w 0x3b40d584830b9a 0x17c32781608047 0x248408e85bb0166 0x16f42da80ed0046)) (q (w 0x139c1478bc306ae 0x4094801b05f6 0x225c0b0428f810e 0xdc355841b00a6) (w 0x6c05980c70cf2 0x47458386930c56 0x14e583862b0252 0x240c613428f851e))) (q (q (w 0xd24093c12707ba 0xeb423c805f0722 0x77411e83a10b1a 0x77217dc12906b2) (w 0x57a12cc05f04b2 0xc563d3830384c6 0xc541ee83030c21 0x32940ee82590742)) (q (w 0x16d2093c127095a 0x2f0c1ab85bd0046 0x6c2c683a103ba 0xa3c04380010252) (w 0x28f4526402380a6 0x13b40f7840f071a 0xf4c093802300be 0x3bc02982fb0252)))))) (q (q (q (q (q (w 0x8e00d8087051e 0x10c427684b31331 0x267c25184170b9a 0xa540ac845d049a) (w 0x16942c6814106be 0x16f42da85cb0b12 0xd345e18357069e 0x8f41d083a50746)) (q (w 0x6c17d802303c2 0x3bc27b80870252 0x8e0ca8053051e 0x3192029c7b90bf5) (w 0x21e02e89131a4e 0x21c317843b0bb5 0x4a400d831b00a6 0xa642da40538046))) (q (q (w 0x8c02985b10b7a 0x126c31d40538036 0x9fc08b4087935a 0x237440e83df1042) (w 0x49e077801b0c46 0x49c2d6803f010d 0xd34029801b08e2 0x122c478412786aa)) (q (w 0x185405d83df0c22 0x14c00d81270bf6 0x49e1aa834d01de 0x72c0f482cb0bc5) (w 0x5061ef85ee8253 0x17642f9812911e2 0xd341aa81270bc2 0x77407780530036)))) (q (q (q (w 0x4a60a88134824f 0x1e4209ac14700bd 0x3372126c2a704ea 0x9d6490825981ce) (w 0x1c2213fc1e30d69 0x4b630a8635025a 0x1bea147c7af022d 0x13b437d42959242)) (q (w 0x8ec120812a8533 0x28404d80370d6a 0x1854080869f0c6a 0x39c14a40a181f2) (w 0x4b405086850c6a 0x13d437d40a181f2 0x6ec0c98270852b 0x1a12153c20b041e))) (q (q (w 0xa5614c82a7052a 0x88c0dd429980be 0x3400281cd055e 0x2610580a10012) (w 0x82c14a82d10319 0x7365628b1c831b 0x31c1ef871d05a2 0x6340f9820f0d0a)) (q (w 0x1bec3758295000a 0x674115418d8c6a 0x1cba115c009031a 0x83c38e86850292) (w 0xf0c11581bb0686 0x18d4004818d01de 0x82c37586fb0e12 0x1a640294009852a))))) (q (q (q (q (w 0xfc3984149842a 0x37448c80970c2a 0x23cc0a440dd8e12 0x17cc00080dd042a) (w 0x8a412081d30492 0x7cc06d87ff0e5e 0x18d206ec6fb0c6a 0xb120a4c6fb01b6)) (q (w 0x244c2e881e3042a 0xa0a0c6c241018e 0x34092812d042a 0x63466141d38132) (w 0x21ea0c6c6fb018e 0x1cc40ac861500aa 0x8540ee8bed06b2 0x17cc52682050d3e))) (q (q (w 0x74c0c686b50486 0x143428583a10622 0x3406e81490482 0x1bac04c81f30142) (w 0xffa04cc6350e12 0x4e437d85f30286 0x80434240dd8e12 0x121c01540998132)) (q (w 0x190435a402b906e 0x4b631a812d0272 0x2b204cc2190131 0x26414240ad8486) (w 0xac14c418d8142 0x17ca015c0a10dd6 0x437d8635103a 0x29a408b8709025a)))) (q (q (q (w 0x1bac006802b007a 0x9f41f7402b8142 0xae050818d0056 0xf639f85a3051d) (w 0x7743c1834107fd 0x4cc35a80370d0a 0x1bac2f980dd097a 0x37638486fb0c6a)) (q (w 0x4b6090834103b9 0xe720c6c0c70272 0x74e06381dd067a 0x1bac0c683f90d69) (w 0x37438486fb0c6a 0x636004802b0ffa 0xf4418c866f05d5 0x2bea102c939140a))) (q (q (w 0x27c07080df0296 0x524120850f040a 0x2a40c683a10ffe 0x374050800d000a) (w 0x7dc4b8873f0ffa 0x16004802b0d3e 0x31c00284130c29 0x1c2437d86350d3e)) (q (w 0x32401e40058056 0x37404c80050d0a 0x17c004802b0ffa 0x2401587fd052a) (w 0x260ca8564800b 0x3a2015c1950f75 0x654018403d832a 0x1ae0ca806a8063)))))))) (q (q (q (q (q (q (q (w 0x26639f82c912e1 0xf5a04fc2670035 0xdc1ea40a1806e 0x436086817e81d3) (w 0x3120a4c1371225 0x139468840c589ce 0x636099814282ff 0x17a0cacc6316a9)) (q (w 0xdd4061420f89ce 0x86623c805e8187 0x17a115c1cb0571 0xffc009427d811e) (w 0xa5628a805e851f 0x17a14cc77300bd 0x2cc0b042a782aa 0x13c41ce851b055f))) (q (q (w 0x17e402f82670036 0xdc35d824f0f8a 0xb16133801b09e2 0x13c4165c0ef00bd) (w 0xe72168c2670036 0x2ec3d18121067e 0xf7c18b8cc285f7 0x1bc41aa82fb01de)) (q (w 0x76c01b86bb0272 0x1d3400d85f90176 0xdc35d826703b6 0x3241bb818a8607) (w 0x5d42bd8ac3065e 0xc46000825d0fee 0x2b0c19ec0591335 0xc4612e80010622)))) (q (q (q (w 0xb4639187a705a1 0x3a19fc1dd0e1d 0x9743af88271056 0xc4416843418002) (w 0x1aec09c83410d4a 0x1c3c31d86df006e 0x3bc11b805e85a3 0xc541d0833e8623)) (q (w 0x1cc418b818d0bf2 0x18ec380831108f2 0xc4620c870f0de2 0x175c2fc81290d75) (w 0x4de09b81330272 0x4dc18883df0e45 0x1c0431d870f0de2 0x42c57e431181de))) (q (q (w 0x1bc418881170002 0x18ec34580c70e1e 0xf642fc410b8e02 0x1c3c188c1170002) (w 0xeca19fc7010c76 0x2bfc20c8137062e 0x13fa1a0c1370de2 0xf7c48f80e719ba)) (q (w 0x17e40ed83410e46 0xd0631d87010de2 0x9bc0cb81e7143d 0x2474177827308d2) (w 0x1e9c5e789130bae 0x1a2c06386f1026e 0x11e418a8730868b 0x4dc13a43158de2))))) (q (q (q (q (w 0x1c0431d868b067e 0x17c05e86f10e1e 0x1bc419f8341062a 0x1cc218ac70f046e) (w 0xc5c0ee434995fe 0x106418a83a115fe 0xcfc09b8341068a 0x18ec38082370216)) (q (w 0x305a085c70f0de2 0x96405e413782ea 0x4dc39183df123e 0x45a09bc7010de2) (w 0xc0c352813707b2 0x1c0408582d10bf2 0x42e38786f10c76 0x4de38783110e01))) (q (q (w 0xdc35d81390765 0x1bc438085f905f6 0x8de01b86bb0272 0x42c2638aff0de1) (w 0x18ec01b86bb0272 0x62c0dd42d18e1e 0xbee1b484c9095e 0xb1411d81ff0d49)) (q (w 0x1e9c39187370482 0x3140858701179e 0x5fc20280b305f6 0x42c26386f10e6e) (w 0x17c38087230e1e 0xb1608587a30f4e 0x1e6c2eb81e716f9 0x2cc06480cb1226)))) (q (q (q (w 0x1ebc1098ac28197 0x4e406586f085f7 0x5d417d80370d76 0x8dc1688731058a) (w 0x1c3c378863b026e 0x12a2065c10b098e 0xd345e081e704ee 0x32c345870f0e02)) (q (w 0x4e40ee810b0e6e 0x18ec08584c70e1e 0x54410d8a10826f 0x7745e08237876a) (w 0x9de38783f90ad2 0x7741a684d10951 0x9dc2fc81330492 0x18ec09b86bb03ca))) (q (q (w 0x131c3d187370e1e 0x4de065868b0216 0x1c3c08b800102c5 0x17e41fc86ba82c7) (w 0x18ec099813903da 0x4dc1a441ed8e1e 0x1c3c378863b02c6 0x32c345810b098e)) (q (w 0x5d452440cb83da 0xadc026823a8217 0x24e45c8404d841a 0x4de52682630a1a) (w 0x10ba0b1c76f00bd 0x2b0c4b0866303a2 0x56c0f841ed82f2 0x24408b415b8332)))))) (q (q (q (q (q (w 0x9de0e082b283e3 0x66a13fc1e704fd 0x51408687c30556 0x34609980d10262) (w 0x188a0cdc4b50c69 0x2632159c68d0272 0xba41718a4d09be 0xb460cb8ac6858b)) (q (w 0x18a2171c2bb001d 0x13bc0b28235018e 0x10ba0b2c00f03ee 0x3c208816505aa) (w 0x8a43d087a905c6 0x69656581a482cb 0x6920b2c1650035 0x10440b2867706f2))) (q (q (w 0x59600782d705aa 0x25144ca897911ad 0x144c0488810834b 0x13b40d2878b0f36) (w 0xfac17082df0f22 0x5940ff82d7022e 0x104416a83790342 0x13d42354091801e)) (q (w 0x20442d485ab0343 0xb5420882d10f22 0x2443d48165001e 0x11dc0b481168123) (w 0x165c0c387a9022e 0x1e420c3c00f0122 0x427488bd13ea 0x3c0c380370b06)))) (q (q (q (w 0x5a608b800f02d2 0x2442cb84c11021 0x696008805e830f 0x312168c4f10f21) (w 0x1ea416ac4c91106 0x2f41f581b90db6 0x1e7c3c884c10a32 0x16a440882d90822)) (q (w 0x165c0b482d10ad6 0x71a16fc00f0122 0xb7c01b81e30302 0x160c02e85c300b2) (w 0x3c04881691022 0x61c1688596838f 0x10dc2cd41878122 0x1e2c36d879f08ba))) (q (q (w 0x23f42b080ef0ea6 0xb5c20881c7030e 0x2442cb8811001e 0x1b4c3c581a2838f) (w 0x10443c88ca506aa 0x2044048859705ae 0x1584007879f038e 0xb52048c00f030e)) (q (w 0x1e7c0dc8791012e 0xfac1b187a90db6 0x16a40c3851904a6 0xb6420880910ad6) (w 0x1fea048c169001e 0x138c6304169857e 0xd3447889ac830f 0x6e614888ec8347))))) (q (q (q (q (w 0x17520e3c33d13ed 0x261402f425383ce 0x17dc099863885a3 0xb661f4833485ab) (w 0xf3c16fc0ff0989 0xb8e1e7805e85c3 0xba610f82130375 0x1c12181c48d0e0d)) (q (w 0xacc34b4311913a 0xc560688c7e8567 0xc0c09983f90be1 0x3ea181c9150c66) (w 0xc0c4904317806e 0xdc34186330df2 0x184c0a68312867b 0x18cc19e80e701da))) (q (q (w 0x104c30940ed8d3a 0x1be406380ed07d2 0xdc341869d0c66 0x5641fc861281db) (w 0x1a0c34e81f70c66 0x3b6076872b006e 0xd6c1ae846d0e49 0xc4e0f988a682b3)) (q (w 0x31c4e980150469 0x2c0c309803d0626 0xc0c32483a70e52 0xc5c31980370d06) (w 0xcf407380ed0df2 0x31200ac30303c2 0x90413287290996 0x3b404b872b0df2)))) (q (q (q (w 0x8d618181e0807b 0x8d401881590479 0xc0c3888015007a 0xa8414040158df2) (w 0xf4c1ee8613029a 0x1cac19e80e7002a 0xbfa00ac0ed012e 0xf4c1ee8613029a)) (q (w 0x236c1ee86130556 0x1a0c37c80c70606 0x1d2018c633006e 0xf4c018872b002a) (w 0x173c0a486e8802b 0xe9c39480010252 0xdc34186f9018e 0x5418181e10c66))) (q (q (w 0xc642f8060802b 0x1c6c39284e10911 0xc0c05e83df15fe 0x5426a86f90be2) (w 0x25b4030403d8dd2 0x1ca4124814300be 0x3ec31986e9007a 0xdc34183030df2)) (q (w 0x1c9201ec0150be2 0xf7c57f871b030a 0x5418186f909aa 0xf605e803d0dd2) (w 0x298444883d3146d 0x26c34982eb056a 0x256c5d38c8709be 0x142c0bc8a51078e))))))) (q (q (q (w 0x95c524852902be 0x168c4d086bf0112 0x1b8c0d580011142 0x36c07f8a0280eb) (w 0x317c15e86930c16 0x1b8405d86e30486 0x289c0f48a668113 0x111403a86790112)) (q (w 0x22844d08019035a 0x4cc1dc86f10b46 0x42f480bb0dc6 0x48203ac6e10356) (w 0x26e08b807515ee 0x26c0f286690115 0x17a4068862b0176 0x72c37086e30de2))) (w 0x95c643850c8117 0x3b6009801b0d86 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,119309226369078),(2,16107331696),(4,1841990940500246534),(8,15436529783),(9,1491030),(10,1053948425945301089),(12,136904970133618),(13,1523798),(14,128655813894240),(15,1139542662825082994),(16,623996737554597334242812346424),(17,102265051619472),(18,1116995523670302840),(19,105563586183232),(21,1747451636638908488),(22,119309226336310),(23,581888040229869106081342677015),(24,8633630234125181313046),(25,65289410679054060817121415),(26,8892118859784725340299),(27,1581239),(28,15704481907),(29,114905475383328),(30,1121524963028582497),(31,563003285641101341),(32,544755279586764154399802687632),(33,9298240006266356342923),(34,138550948356211),(35,9298280538107340922913),(36,136351656657006),(37,15436013598),(38,846779546632380530),(39,1121502421831860254),(41,12483526800),(45,626468389123219321420186910777),(47,8188248174),(48,15704932475),(50,544997684231733304),(51,1139543212648169648),(53,193132550029904561722414415878),(56,1040432681274695794),(58,623997043992045002390614958111),(59,8892389116448593166450),(60,67077591982135),(61,292766964819157017),(62,106115422691473),(65,138554170097787),(66,950343094393421938),(67,1121464483446399006),(68,3813402525256199676964878430756889),(69,5111783787106236712640088883716174),(70,75264524660127113913163943),(71,15436013683),(72,94018043199622),(73,2028471242300489109506482273075206),(74,8117288054694178087026),(75,16980123835),(76,1080966726651101295),(77,5111783784383902570740191884206102),(78,98416492470406),(79,704571),(80,12281446447),(81,67078129041473),(82,1058472918575931567),(86,4243043903368260214809),(88,1135035759159369752),(90,15089589791725851959306),(91,58639839069350577887723654),(92,12215058455),(94,16712024187),(95,102816619372694),(96,9187564043224904753297),(97,5030619471559233034823523358998559),(98,544999333096513592),(101,2064508),(103,1116998272918601785),(104,61029405171737),(105,9187564043224099520687),(106,132504104402977),(107,105563317084184),(108,869292046606090270),(109,391843957598208031),(110,1080947481640853616),(113,837769596719267918),(114,1121502420288675873),(116,15503646784),(118,16711876694),(119,16711630971),(122,76473450461700954285629555),(123,292187400209862864409110765590),(126,4538444041465041969177),(130,1080969476168679482),(131,128655343706190),(133,1121528813870047407),(134,10470228001),(135,1053968769125146726),(136,83567246057496),(137,864793391291850816),(139,1425454),(145,1179681),(147,616550360370800208629348294688),(148,1121502421832638609),(149,292766415130451997),(150,33551270559016459316748310),(151,1121523315372531878),(152,12886147105),(154,69519986685676186268598303),(155,1121523314500059289),(157,338959623069977630874098122579106360377376),(158,16980074681),(160,8486186888125802471448),(161,33551270554512859689377817),(162,10201727009),(163,8486326493666399748127),(167,139101174210705),(169,136901748514951),(170,102262836715550),(173,4868360197752703267972972536873099),(174,1080964527627829306),(175,1121528813870317752),(176,100615582826610),(177,136354877882478),(178,8523233525602546958470),(179,64878904459323),(180,626470502123646201640901672990),(181,68727396524142),(182,16443170982),(183,194620672491619),(184,136352327729185),(185,8670987630975894544551),(189,139104060145778),(190,806192165813674015),(191,4464575989931483717654),(193,1116998272918429726),(195,549505682711101537),(196,67078330368055),(197,12282388594),(198,4095614081361433059353),(199,12550824050),(200,12013690994),(201,16712114290),(202,1053944579198673031),(205,1080969471202172961),(206,16980549746),(207,71031550081329405268262944),(208,549497984250404919),(209,9187518976984812757022),(210,126456052007022),(211,8855495606857878519947),(212,1053947878404218944),(214,16712007869),(215,9335137998012866322615),(216,131953609867318),(217,1116971880478400527),(218,76473745654670719161221198),(219,604184561979904626338621218838),(220,4612230989720387518496),(221,134154512908402),(223,136904701403248),(224,129208120270962),(225,72544035516921804626026611),(227,6899906535767266295839),(230,69823804614613376501694486),(231,12685074598),(232,15705333875),(233,2393599185239316608915135606816799),(234,138546786869273),(235,126454038577241),(236,35737886392352),(237,1134990677303369817),(238,53332220182560),(239,15704383574),(240,53332488683552),(246,69822365993791350706856051),(247,139104933027954),(248,95665699864655),(250,16643973235),(252,9150666053678626365554),(253,9187564043223495475352),(254,56524071293057989585592434),(257,545000433883217976),(258,5050901892951166086339330437234836),(259,545000433077911608),(260,14295916658),(261,14161174642),(262,102816619585650),(263,67078330368087),(264,1080990361923018823),(268,67078129066063),(272,8117540287062387802246),(274,55009666959184380121309201),(277,97311141625888),(278,828762948696735890),(279,1117021362931589240),(281,102814874550386),(283,132504104411281),(287,72542411802570718104207392),(291,1139547607875911832),(293,1139547609016713330),(294,68311208512080539250507830),(296,74960485185570016284041266),(297,9150670525388657983504),(300,129205167054875),(301,74962255793747676921192480),(303,4538444025521720516633),(308,35738154893344),(309,36573806509518714615291935),(310,134704335569011),(311,9298240006267967332527),(312,136355548946544),(313,15436898419),(314,71031291772820798623186975),(315,1058472918441672818),(316,128655343706142),(317,136903292018802),(318,126452025417838),(319,797233351043711040),(321,60453449164196759454515347),(323,128658296488054),(324,1135043461243691128),(326,139104060350578),(327,100063746351214),(329,8892393609601316421777),(330,68727396483179),(331,136903694426226),(332,1116992771334193239),(333,1139543209426755758),(334,129205167136943),(337,136903694671986),(338,684590028676128794),(339,837734409595371550),(340,139100771729565),(343,100615582531607),(345,105565598990369),(346,1085484072456175761),(347,842274297670066290),(348,35738154827808),(349,1597554),(350,563003285641371677),(351,76473450479681260552118304),(352,544999332425170969),(353,1098993770350174322),(354,1121528813870293145),(355,581901640830118012546023940122),(356,8855495628299160641650),(357,136901680873582),(358,581892876117889761751952605299),(359,13087801377),(360,128651048697952),(361,15705358563),(362,1116976278525452321),(364,16979828850),(366,1117024657037000736),(367,106115422724210),(368,9298028294197614624798),(369,1135009368598495262),(370,72541157423973705854484504),(371,138550948356192),(372,14094377074),(375,136899466248281),(378,136903292051570),(379,1085496716571312273),(380,13423403142),(381,127005875363990),(384,9335174027360043810930),(386,1098999817731268722),(387,1139539913844646002),(388,139103389016178),(389,136904365760626),(390,1139547610694869106),(391,69520318709038622393761814),(392,126456722931745),(394,61026049728537),(397,6862891440530545819680),(399,9150666050924544901176),(401,9335137998015349407858),(402,68727396483131),(404,1058472919582457970),(405,8670843515787348926634),(406,12886081569),(407,1040432681274720409),(408,9187564043225710067856),(409,1139544862251368641),(410,139102986150002),(411,136354877866095),(412,15168151666),(413,7651319838),(417,1099007517198532722),(419,824242854582894678),(424,1053944579600900150),(425,4169401057656271274009),(432,131951059804241),(434,102262836715616),(435,1134992874514653262),(437,14832591033),(438,1522279351851835410),(439,1116994970424598617),(444,1040455772025577647),(446,120959835725851),(448,76171514199765411928932528),(449,103366643630194),(451,1121528813870317682),(453,4353724365611158724633),(457,1117021357898145879),(459,1058449279075877039),(463,9297861653862831292448),(469,15168135282),(471,9335174030111171690610),(472,1058473471284396146),(473,436896997979717657),(476,10201276494),(482,37178933583177474428526617),(487,138550948356126),(493,1040455771018903687),(495,67077122220111),(497,873798944769122442),(498,56221765875489265890361375),(501,6899906522572792053874),(502,704545),(503,12550750362),(504,1035927976699158551),(505,134155587002482),(506,12282175635),(507,136904768495730),(508,12953297049),(509,14094409842),(510,544988887400505376),(511,67077927714903),(513,842273745968218226),(515,1134990677236408344),(516,828762947891159155),(517,8670811983985437507616),(518,837769594504372278),(520,124804368777350),(521,436881601528569878),(522,1058448729051324530),(528,1080943081916399648),(530,129208120131698),(531,100063746310199),(538,61963241226527355190780044),(546,136905372786914),(548,68727396507755),(554,6457126128996608892950),(556,131956831371382),(560,16980476089),(561,436896998114123801),(563,1121523864255873177),(565,67078129016911),(567,136904903041135),(576,128655343607866),(578,75264229273463527566000182),(583,302093037066712476841127903264),(584,1135009372893569078),(585,119303521927200),(587,1135033562417815654),(588,4612231017210728374301),(591,4665404854681074814766393298509849),(592,72846488553457116522078378),(597,12214255649),(603,9297996782743782801462),(604,1099007517198622834),(605,69822624243666292723646496),(606,131951596798041),(607,549505682912428097),(608,67078128984143),(611,138555109113945),(614,396364600662482975),(615,119303521828896),(617,9335137998012799221935),(619,1139544862318485697),(621,1135009370343432208),(624,941305654273114137),(633,1121528813870399705),(637,139103053217825),(638,837753100084658209),(640,1053944575305826400),(655,15053101678128404447290),(660,136904768413846),(661,1116998272918601778),(664,4464575984431777832985),(665,1121530462130888874),(679,833234654902837280),(685,1135009370880303128),(686,138550948356174),(691,8560036900521772703815),(693,129205704024239),(695,1121530462466408600),(697,3187043),(699,1058442681200550027),(700,4612230989720387510304),(701,1121523313090437255),(702,16980345017),(703,4464643554371925901368),(704,8670843516337842946223),(705,80273610948638),(706,139104932823256),(710,139104932790425),(718,72542264228618128427761696),(721,16107036719),(725,15705006203),(726,391845605254864921),(727,436892596644823057),(729,896269657999597593),(731,9150666051479267565703),(738,100617059246215),(750,76473745627626580267622553),(767,1116992773347090489),(771,1085473625619161241),(772,4464621029226963206169),(801,126449676247070),(805,9298194943326745714759),(806,3579060195904907878425),(808,837753101829955608),(810,6604479378817808588825),(815,581890458266250536892253683846),(816,1116998272919207993),(818,1053944577587634200),(820,1121525515402305711),(842,102262702284858),(905,1035930177131929702),(906,4243142982560129671199),(922,1121530462198112440),(927,16108011631),(936,436896997308817433),(938,6862706752261812838422),(940,1058448728514674830),(943,828762948495417479),(951,16644882551),(953,136351656632407),(956,134705946517679),(965,1139543212648317130),(966,851266649557827642),(969,106663165255814),(970,15435948128),(971,4243043903368260165654),(972,15839289450),(974,864771402066083904),(975,80273610948704),(980,819735405792378934),(984,139103053611202),(985,136351656386614),(986,1116998272918749241),(987,16643973216),(993,16107036702),(996,1062978718233223343),(1001,1085473625686343855),(1011,1121528813870399688),(1015,15705358447),(1019,1040432130981970062),(1020,15435948062),(1021,15704383518),(1023,136355548889177),(1027,1116994970424639603),(1028,15503745190),(1031,15435948118),(1037,136351924822074),(1038,3210089279036695240729),(1047,4612231017210057261081),(1049,128655343706208),(1050,828762948562706567),(1051,131957099716687),(1056,12550873242),(1058,6567734513308464062525),(1064,1135043453391888414),(1065,4464621029226963279897),(1068,102816284008587),(1073,69823804902845401987997718),(1076,8486011236745889906720),(1080,1085497266260017296),(1082,129207784300683),(1087,1139544862318485724),(1092,4353949547791953354774),(1094,16980476124),(1099,102262836715598),(1101,12885540897),(1102,1035933474257379361),(1104,15704383535),(1112,16712007896),(1119,12953452704),(1122,126456320352314),(1127,132506923581645),(1128,16980345011),(1129,126456722677824),(1130,4538335941879778246681),(1132,1139543212648243401),(1133,85214298890262),(1134,391830761847865369),(1138,563017031550353505),(1142,544971293066723360),(1144,1121528813870252208),(1161,355801964828868625),(1162,128655746220065),(1163,136902150979741),(1167,436896994691334169),(1168,391843406298734618),(1172,1040428282691068039),(1174,37783470306985980824322080),(1177,4353895520541424082966),(1184,69823804902845401920643094),(1189,1058442130236776587),(1191,128655746261056),(1192,1040432681274515591),(1193,1139543212648104124),(1196,126456723005504),(1198,128655075172406),(1203,549504033108009025),(1205,4353868498392762802201),(1208,16108044399),(1210,9187523493234663153830),(1215,12886179873),(1218,15704383584),(1220,3209999211442194341917),(1231,1121528814205984976),(1232,15435948079),(1233,544971293066526745),(1234,436884901674221593),(1235,1085494517279613073),(1238,131947905556510),(1244,544988885588344857),(1246,869298093920854161),(1253,75264635322574957228515506),(1255,76171476923422911161360416),(1257,391843406298734606),(1263,544983389170819097),(1265,139104932921527),(1268,139104932790456),(1272,136355146301551),(1274,391830761847857166),(1275,102816619511958),(1276,139104597278907),(1278,824254950485975175),(1282,121509458231453),(1292,8486340043500361138232),(1295,1035927981665935530),(1297,139104932823227),(1298,136903694917815),(1305,126456051916854),(1309,136903694672038),(1315,136905372786904),(1318,1121515617918664857),(1320,10201784459),(1322,14564253847),(1345,8892150395978708860944),(1356,78617229123610),(1363,1085463728604979342),(1365,1049458024417689794),(1370,103366643761299),(1376,873796744135131270),(1377,1040432681274695830),(1385,102816686727191),(1390,1040455770549117063),(1406,355810211233259542),(1407,508960090113040416),(1415,824256600088977543),(1418,7158178970498392998043),(1420,1135039612953886896),(1422,127008760971398),(1439,1058470170803527855),(1443,4464548963385379913745),(1450,1053944579198673062),(1459,139104932954299),(1462,1139544862318485692),(1464,16644243545),(1473,129208119345182),(1477,58639839069350577686372486),(1480,1121531011081502914),(1489,139104126623791),(1491,14564303000),(1492,508960090381475872),(1493,68727597850734),(1496,72846488431799445993488416),(1498,508942495779250208),(1541,8670811983992216232071),(1544,102816686727318),(1551,102816686727334),(1557,842274297670353043),(1559,1040432681274720431),(1566,4612217506962810355762),(1571,139104932995265),(1583,517946396499173398),(1586,102264782405655),(1624,1139539910891790493),(1629,120960373571611),(1633,783669768019501078),(1638,797205857883873312),(1639,1121530463808970936),(1641,132506923409578),(1642,562985691509096480),(1646,129205167055002),(1649,9187527987483609186358),(1662,16980074653),(1672,36574359938868021761269782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f207dc0ef07fd 0x13745b841499752 0x5220a6c5ed03b6 0x13ec3d885e9087e) (w 0x16141e985090bce 0x2dc42f681db029a 0x39406b41498742 0x56603c85de829b)) (q (w 0x148420383ff0bd5 0x291c0eb41798292 0x61623c8483097a 0x6ae2f48b710742) (w 0x5e20a6c14d0bd9 0x153c0af41798356 0x12ec25e415f8742 0x179c27881d702be))) (q (q (w 0xa445b8814d0bd6 0x17c0a480370bc6 0x5642f08b7101de 0x5265b885eb01de) (w 0x5365b883a10545 0x64c1e588410a19 0xe840a4815985ea 0x75a0a4c17916e2)) (q (w 0x11e424184bd070e 0xe842f481790292 0xea4076414996e2 0x3b61d08b710292) (w 0x27a20afc0fb0de5 0xe84387858506d6 0x13b45b8815f02d6 0x4a076c0ed0de6)))) (q (q (q (w 0x2dc41d083a90546 0x1bca0a4c0ed0292 0x3b40a6415f80f2 0x57e077815e829b) (w 0x2dc40af814d0cf9 0x2dc407681590292 0x6141dc40ed8742 0x3b60768b710742)) (q (w 0x5260cb87790a65 0x45c2d184391341 0x536458846f0292 0x2bf40afc275022d) (w 0x17ac10785f682f3 0x6ae12c8116830b 0x1b8400d8afd023a 0x4f460841d78c5a))) (q (q (w 0x1c040eb80b30036 0x1ab45d584bf0072 0x4f601b81f50dfe 0x23720edc1f500bd) (w 0x1a8c0d5c81d0356 0xe40f4c6ef0c72 0x12bc2bf420f8a36 0xd940aa825f046b)) (q (w 0x8d41cd423d849e 0x45a11ac24f01da 0x18bc0cf8259903a 0x93c01c82350d8e) (w 0x2354084860a846b 0x1b8c31582a519fa 0x8f411ac269046a 0x3b4074820f049e))))) (q (q (q (q (w 0x83e28980cb03ea 0xd9444b817f0e25 0x7a41278234847b 0x144c06581f50a36) (w 0x234c4b542818072 0x8f414086af0c4a 0xdc0fa820f03d2 0x18d2107c51b0072)) (q (w 0x18bc3158aff035e 0x83c05d8c650c52 0xe4289851b0196 0x4f6076813d03b6) (w 0x146c01c81e90025 0xf1412480da835f 0x189206dc40d02aa 0x198411a86af0186))) (q (q (w 0x32c0d780db012e 0x2e41ff80390a26 0x30e0fa813d0026 0xd9206dc2d50e19) (w 0x146c0ea809709fa 0x12ac06d81890a26 0x30e0618131006e 0x203c24380a5022d)) (q (w 0x36e00d86e103be 0xecc232834d1761 0x1bbc0c68638827b 0x1fbc17683788313) (w 0x11941ce811703a2 0x13841278bb11746 0x32a0d7c1f50312 0x62412781af105e)))) (q (q (q (w 0x121c17d8116835f 0x2cc05d862b0ff2 0x93c24780dd035e 0x36c0c4854303ea) (w 0x25620d7c0c301da 0x159a0eac03701d2 0x5d41ce82070862 0x2ec1278487022e)) (q (w 0x18bc38686e30f2a 0x3b406d81d5035e 0x1bba06dc0c303ea 0x19c20d7c6390286) (w 0xaac14f86010c9a 0x6c424381170fa6 0x92433086790c42 0x36c00981af0482))) (q (q (w 0x19e2107c0ed0186 0x2e4009818d0eaa 0x8f60a18692846b 0x83c06180db0469) (w 0x16cc4a087ee846b 0x222140c2bf03a2 0xa0406588ed0516 0x123c0c680dd0cf2)) (q (w 0x4c0d780b90a86 0x3b40fa80c301b6 0x25c01041af841e 0x8d40d781430d56) (w 0x4c06181f501da 0x1602010c20f01b6 0x67c312829f03ca 0x121c08b8c5f0c46)))))) (q (q (q (q (q (w 0x18a431587c30ff6 0x30c10780210c42 0x1a5a010c0db0172 0x121c08b888904ea) (w 0x19f44c286e30492 0x2e4010862f0e1a 0x30c0fa80db0026 0x36e0f188be8043)) (q (w 0x4c40a28315022e 0x860618021024a 0xb0426483690585 0x25aa061c24f13be) (w 0x6be390819f85e2 0x18e437783070ede 0xd5c12941f58dfe 0x1c840ba83b316aa))) (q (q (w 0x83e37f822f07be 0x2ec37781f51986 0x3b416e86ff0c72 0x62c13b42358042) (w 0x83c12d407180e2 0x1c8440e811700e2 0x8d4065851707be 0x1bbc01080ed0d46)) (q (w 0xc12107c6ff0c72 0x30bc10d857d02da 0x1c8412c820d02ea 0x1bbc0fa806107be) (w 0x7d610686ff0c72 0x18e40d5c1ab0ddd 0xf2c17442358dfe 0x9641068c2f1082)))) (q (q (q (w 0x8d414483df0e42 0x1bbc31c820f03ea 0x9320fac0210dfe 0x83411481c107b6) (w 0x47a107c01b082a 0x75c05a806301d6 0xaa430684bf0a3e 0x191c04f801b0a42)) (q (w 0x18e22386e10c5a 0x183407f88451345 0x1dbc03180cb057a 0x6c10680ed041e) (w 0x7d401b86ad0042 0x7841e9857c80c7 0x8ea05ac0ed185e 0x9c409080b30536))) (q (q (w 0x2d408b8069176a 0x18b401b86ad097e 0x1a600d820d0dc2 0x183407f88451371) (w 0x3b403480cb057a 0x7d401b86ad049e 0x6c106806300c2 0x1dbc25f40698042)) (q (w 0x834031806100d2 0xdc010801b0d5a 0x1324101406383ea 0x139c12f83690686) (w 0x2e0c02f8069849e 0x2d627380ed01d2 0x14c26483e910fd 0xa345d882b50afe))))) (q (q (q (q (w 0x3ae22384650f32 0x2ec27382110739 0x47c1a9831e823f 0x139c12780eb016a) (w 0x3b401081f500c6 0x18d4429863083af 0x3b412780eb03ae 0x7d403180b509ce)) (q (w 0x2ec18741d78042 0xdc07681d70c4a 0x7d403180b509ce 0x148c06241d78042) (w 0x139c02f824f1372 0x1ac428b83de8453 0x32c114868d0d56 0xdc01080b503ae))) (q (q (w 0x18d205ac06303ea 0x2e0c3188609027a 0x93c11480c30196 0x45c07f8cdc827b) (w 0x2d409e80a1004e 0x18c0fa80370042 0x12fc0c580608143 0x1e341c140b589ce)) (q (w 0x147407385150352 0x1ac4359891f07be 0x9c07486250d56 0x7d403180a1016a) (w 0x1bfa031c0370042 0x83c40740a18312 0xdec06240b583be 0x5c004859306da)))) (q (q (q (w 0x3cc07889df073a 0x191434988dd0242 0x2d405d818d0186 0x75419d80a1049e) (w 0x8407680630a8a 0x18e1ce86f28013 0x20cc17883070e09 0x30c02f82e700c6)) (q (w 0x3b4371862f0176 0x1c343db86f30042 0x28601b80090d5e 0x1e542438071022d) (w 0x2405089850dc6 0x2601b81310042 0x2860e085b31281 0x167205ac1c110c5))) (q (q (w 0x1a0433c82bb0646 0x19e43108021033e 0x240098773096e 0xd4402f40c381da) (w 0x2400987730186 0x186416c80ca8187 0x18e4051812b0a2e 0x19437340a38d46)) (q (w 0x17c034811f06a6 0x3b411480cb057e 0x2e0c321839c80cb 0x3b42ff80a300ca) (w 0x2e400987730042 0x96a032c0c30012 0x145c06586ef0646 0x1bbc31c81af00be))))))) (q (q (q (q (q (q (w 0x234c3a840698d46 0x31610887508147 0x135c062843310d1 0x28c07e82070992) (w 0x28e124805f0142 0x28c050864b0ea1 0x3b4032806900be 0xaec05c80130ee6)) (q (w 0x19606180090042 0x17a034c22f00bd 0x5f403040318062 0x1a4124805f04f2) (w 0x4c3b980c300ca 0x7041d540658012 0x194010849f00d3 0x4c3b986210cf2))) (q (q (w 0x1dcc02f85ab0012 0x28e03280090026 0x4c01080a10355 0x28c03280090172) (w 0x57c40e80128143 0x14c437340c38026 0x2840f480c302be 0x19413380090026)) (q (w 0x190c3a840a18146 0x4c01080a11706 0x8c2050c0a30012 0x18404b81f30cc2) (w 0x4c3b9805f0512 0x17c32a80608187 0x2e400987730186 0x28405180650012)))) (q (q (q (w 0x18e4124803080cb 0x1dcc05180a100ca 0xc600480b90026 0xcec009818d0cf1) (w 0x5c049846280cb 0xc9c49089d301e6 0x78411e83b305fa 0x50c37286450ea2)) (q (w 0x4c01880650676 0x5e07680210012 0x8ca032c19d13f1 0x5c032836701fe) (w 0xcec0a181e107a6 0x4c01080ed0062 0x6dc1d840178012 0xbc40314031816a))) (q (q (w 0x132421880310e0a 0x17c37180fd040e 0x20ca018c70d0492 0xc602f80310b56) (w 0x172410489a705d5 0x233c4fa805d084a 0x121c0e08709022e 0xc44c2879508f2)) (q (w 0x1b1c33e86e30c5e 0x8407680b9002e 0x5e00480130ee6 0x51402f814f05c1) (w 0x1dcc01085fb0262 0x4cc06880090026 0x1c22018c017027e 0xb9c02f847901aa))))) (q (q (q (q (w 0x4c408682d905be 0x4c3b980210dc6 0x2600480170062 0x7c200bc33b00bd) (w 0x2a9c2d840219586 0x484489817500b2 0x2bf42f98147022e 0x139c0768aff00be)) (q (w 0x4442f685eb0bee 0x7b456040318012 0x30445288cc3185e 0x4442f485db0bce) (w 0x24cc2f7405d8ca2 0x17ac2fb84e701da 0xa7466140638012 0xc4328806300ba))) (q (q (w 0x2408885e90bb6 0x17c0bc865080bb 0x177a031c4e7025a 0x17ac076806300ba) (w 0x17b42f485db0bee 0x17ba02ec0090222 0x17dc2f5817f060e 0x18e00485ed0bd2)) (q (w 0x8ec04282230585 0x13610682b7009a 0x134120892d03c1 0xc403180cb0ab6) (w 0x17a42ed85f701da 0x17400481110bda 0x17bc19182e48063 0x156a031c5e702fe)))) (q (q (q (w 0x17c031806582f2 0x17401885df025a 0x17ac2fb84e701da 0x4442f685e90bb6) (w 0x82018c0090bc6 0x242f585f709ce 0x1e2c1df88d080bb 0x2cc11d805d04e6)) (q (w 0x3b457f85f30172 0x242f485ed0222 0x2bfc2f9846508c2 0x4442f685e901da) (w 0x17601880090bc6 0x17ca031cad30171 0xa7408b8bb50536 0x18c12085e30222))) (q (q (w 0x24018805d0ca2 0x9040c5823a80bb 0x17401880b90166 0x3ac230804c80c7) (w 0x17dc27380ed08ca 0x178c08885ed0bd6 0x17401880b90012 0x17a407682e500c6)) (q (w 0x242f181110bda 0x4d41208020809b 0x3b420384cb0406 0x4442f585f709ce) (w 0x1c40f840218012 0x176273813509ce 0x1742ad80ff0805 0x32c01082bd0bb2)))))) (q (q (q (q (q (w 0xc405980b9009a 0x176c2f485ed0222 0x178c2fb85eb01da 0xab426940218012) (w 0x2bfc57e85f3022e 0xdc07685db0172 0x17a400480210bda 0x53c0a240318012)) (q (w 0xc60108031021a 0x17dc27381d300bd 0x1362ed80370bbe 0xc42f6840701aa) (w 0x8407680090bd6 0x17cc23c8baa80bb 0xc42fc85f700ba 0x194026405d8012))) (q (q (w 0x1362ed80370bbe 0x156c06a82190be5 0x174026810d05be 0x139c07685ed0172) (w 0x8401b85eb0bee 0x242f480090062 0x17dc273846a8043 0xe4018c5f10bd6)) (q (w 0x242f480090042 0x240108030809b 0x83412885de8063 0xc4332806103e6) (w 0x842f585f709ce 0x242f48009009a 0x2c404b86648063 0x240108031030a)))) (q (q (q (w 0xc423f85e88063 0x2600480210be2 0x23c60f81751985 0x95c276801b0026) (w 0x13b400980090dc2 0x4c12b8c108043 0xaf430640318036 0x840598030809b)) (q (w 0x22010c00909da 0x32a018c0210596 0x21042b7405d82d6 0x2451184dd0782) (w 0x8402e803100c7 0x100c0a980cc8043 0x2412583cb0416 0xc6009801b041a))) (q (q (w 0x33461581fd1985 0x2412b81530476 0x1b84009801b041a 0x3fc02680ca80cb) (w 0x2cc20186f30062 0x4c00d86ad00ca 0x272a018c02101da 0x95c0c9830b0316)) (q (w 0x142c1048aaa809b 0x64c13d8257174e 0x2402686cb0546 0x8401884f100cb) (w 0x3b4667859c80e3 0x23c434240858012 0xd341aa815700fe 0xf2c1de8119022a))))) (q (q (q (q (w 0xba410d821d0766 0x19f40768127010a 0x64c01884f50cf2 0x1c400880090042) (w 0xa1421e81ac80ff 0x2e9c1e5820905d6 0x1fc0ac82f5031e 0x13d433b80110012)) (q (w 0xc6010803100e2 0xf2c1dd88410e69 0x64c0ac82f506fe 0xb2c01080718012) (w 0x30ba010c0090062 0x254a018c2fb013a 0x32ec08e407f91b2 0xde44fe837f08a6))) (q (q (w 0xc42b7812f0776 0x5b451d8a5512e2 0x5d417d810b04ae 0x22435540318012) (w 0x1abc3cb8696810b 0xc06580850286 0x10e40d688b100fe 0x2ec010800901da)) (q (w 0xe2c355407f8036 0x6c4082847903ee 0x2162a2854301ba 0x1fc45881d109e5) (w 0x3b401880850872 0x6c05d80210012 0x1fc4f1809a8063 0x121c450801b0176)))) (q (q (q (w 0xc408b85a30872 0x742018c0090042 0x1fe21c84450cd2 0x65c3e483cd07dd) (w 0x1fe03f897108e6 0x10e403a81eb0661 0x1fc08b84870b46 0x24031814d174e)) (q (w 0x20d2018c0210062 0x104100800f03ce 0xe1426f8257044e 0x1060048a250712) (w 0x1cc4b582f300d5 0x1040e781bd10e2 0x3c41e8812108a2 0x47430580e701e6))) (q (q (w 0x191405d85450b5a 0x268408b88750dce 0x1afc3f78273119e 0x1cfc4078795031a) (w 0xdfc1c280210062 0x27d2020c009144a 0x115c24e81c500b2 0x45c21f82eb0082)) (q (w 0x1fbc13988cf1342 0x203c3ca818d0d7e 0x2401080310e7e 0x10404583808083) (w 0x9cc46781b504ae 0x63435f87ef0012 0xc439f880f0f2a 0x231405686790042)))))))) (q (q (q (q (q (q (q (w 0x25644078795031a 0x2cfa020c0210062 0x10402cccdd079a 0x9cc3f789a1022e) (w 0x32a018c0210062 0xef466a831b066a 0x142c0c6824305d2 0x253c240898512ba)) (q (w 0x64c00c806508de 0x106401880210012 0x10601880710036 0x62c12b820b0459) (w 0x19e2035c00904f6 0x32c148806b00f6 0x1e540c686bf075e 0x1fbc39f8009101e))) (q (q (w 0x1ac038869280d7 0x203c3ca8959031a 0x8601080310082 0x26b44788ccd010d) (w 0x3b431181dd069a 0x742018c62f0012 0x11144cf83ef089e 0x17ec1a689ad01fe)) (q (w 0x18c31d803f03ba 0x24076862f0062 0x32a018c0210c4a 0x24077851300c6) (w 0x18b431883df007f 0xc601880210c56 0x192020c0790cf9 0x72c0d140638832)))) (q (q (q (w 0x18c31089a503ba 0x24076862f0c4a 0x3ba031c0310042 0x2402f806580e2) (w 0xc4010804b00d7 0x8403187f900c6 0x25c07d40218262 0xc601b80130012)) (q (w 0xdc00984ed00ba 0xcca02ec0210097 0x2462381ef061a 0x117c24240638042) (w 0x642188ce3007a 0x13d420c803707ee 0x8401b80130012 0x174031805f0196))) (q (q (w 0x45c00c801c807b 0xf431786e315fa 0x8401b80b90012 0x2402e806500ba) (w 0x44025806a807b 0xf6010803d006e 0x12e0048261048d 0x1761fb801908dd)) (q (w 0x74408b84870115 0x10e422280d303f6 0x18e025800904c2 0xaac4de83610765) (w 0x1b8c08b803701c6 0x1fc5d3814c80cb 0x37408b847900ca 0x2402580630b46))))) (q (q (q (q (w 0xdc01e85430026 0x84004805d0042 0x49c071404b807a 0x9840cb87d30556) (w 0x1e5408b81e5143e 0x3b43f7873f1342 0xf401080370012 0x8240dd403d8096)) (q (w 0x2448b810c8097 0x8601e81250042 0x2405985290171 0xf409683fe807b) (w 0xfc57f85f30872 0x176c2f5800901da 0x35c2f680210bd2 0x11945b3403d8042))) (q (q (w 0x101c00480ef017a 0x17a41ef82e50042 0x17ac076803d0bde 0xf601080d70bda) (w 0x1342f881a10bbd 0x17a42f580090032 0x1c407781410042 0x842f485eb0012)) (q (w 0xffa01ec03d007f 0xf42f58031080e 0x177c27a81d30042 0x39401b85e90bd6) (w 0x17b401e85db0012 0x2601f802101da 0x25445c5828b0975 0xa744fb87ff01ce)))) (q (q (q (w 0x18b435680f5058e 0x131c0cb856b0026 0x76c1b780390a26 0x1fda010c0090002) (w 0x240008197038e 0x5dc00740318072 0x33743ac81010206 0x1eca012c56b004a)) (q (w 0x24000803104ea 0xe9c317836f0072 0xe41b78021004a 0x86004800103b6) (w 0x4c00d80310c59 0xd9457f8896807b 0x407a803102ba 0x144c065851b0012))) (q (q (w 0x44c15f823e8063 0x146c01c840d100e 0x47407383ee807f 0xe401f804d832e) (w 0x225a01fc5130196 0xe401f867904ea 0xfbc1e089f8807f 0x31c20681970ef2)) (q (w 0x144c0658039007e 0x1ed42058696807f 0x4018803f0d5e 0x146c01c80210012) (w 0x552010c1db007a 0x102a018c039014a 0x554018803d8306 0x76c01c80210c4a)))))) (q (q (q (q (q (w 0x17a010c0090002 0x412e81750812 0xc614780210012 0xd5c47881e70b69) (w 0xfe315834d135a 0x144c2b585dd0195 0x8401880bd01de 0x742010c0090002)) (q (w 0x171458e83e31296 0x24000803182ea 0xc6018800880bb 0x18e01083ff07d9) (w 0x146c0658cb10565 0x25fc03180390a26 0x8600480010042 0x961c983a70049))) (q (q (w 0x240ff8255065d 0x2cc0cc845480c7 0x202400482fb07c6 0x171458e81d102ea) (w 0x2400081750012 0x2c542d78a8280cb 0x65c66e867701ce 0x2d1c2dd406b8cf2)) (q (w 0x151407b40718cf2 0xe3c1e080a680e7 0x24057821f0426 0x1264065407586e2) (w 0x52c040860100ce 0x2bc03a80df01c2 0x15dc17b82eb0f52 0x1c40f389a71252)))) (q (q (q (w 0x2cc33b80030012 0x6c4035867100e6 0x19f43d9895d0cf2 0x8400480010d12) (w 0x1a4a035c0650026 0x1c6063881b025a 0x42456e80b70c15 0x7440e5828b01ce)) (q (w 0x764134811d07fa 0x1afc37780cf0816 0x1d600980c7025a 0x9403a804d129d) (w 0x31c01080090002 0x1d6032801300d6 0x1ee1d381b313a5 0x2ac00782210505))) (q (q (w 0xd40a582eb140a 0x79c4d3892905ee 0x11e430c872f00f6 0xe9c36d86ef0826) (w 0x2400083a10726 0x4c03a8071018e 0x1ee035802100ca 0x4c063812d0a55)) (q (w 0x1c403d807f83ee 0x4c035802100ea 0x317c34b407180ca 0x1c43da8985009a) (w 0x194009806b018e 0x13601080090002 0x2b04240810b034d 0x2b0c6178c1f1012))))) (q (q (q (q (w 0x2412e81750af6 0x1a7c1d08a4680d7 0x1a4c063847900e6 0x1a12038c0130ce2) (w 0x291c41b4075948e 0x206523897080f7 0x1f9c4b840858292 0xb413a808783a2)) (q (w 0x4c0048085076e 0x812016c06b00e2 0x143413680ab11b6 0x240df8c5f0482) (w 0x1854002809f018e 0x31c23c8a470826 0x1d403d802d013e 0x1d2002c4790742))) (q (q (w 0x31c09640038006 0x27c23c80050006 0x5bc61e4003805a 0xc84264802b0ae6) (w 0x163409b850d0196 0x7dc20c800904c6 0x1afc3728545088e 0xe841d183a50102)) (q (w 0xdf41cd4005813e 0xc641f3802b823a 0x1afc2a28009026e 0x27c06384130c16) (w 0x1ae0408005800a 0x21a038c3190055 0x19e403583b7000a 0x401680650006)))) (q (q (q (w 0xe02680210012 0x172413189750449 0x293404680c1085a 0x11e43848439148e) (w 0x1bcc36386e3130a 0x24000804d0006 0x18c01e40038042 0x30f406540058c4a)) (q (w 0x30bc5b681f310a2 0x100412a816d039e 0x240ba85c5163a 0xf60b487c2805b) (w 0x188401e81b90195 0x14311802d0306 0x1fec31285450c72 0x133c52340058f86))) (q (q (w 0x1f0c3178005007e 0x8400480010006 0x6c1a380be8007 0x9d433e40058012) (w 0x3fc1f7402d8d2e 0x40cb800312fe 0x114c250403d8012 0xf440e6804d889a)) (q (w 0x1e7417580f906e2 0xd449482f7140a 0x4e40cd827f134e 0x11e42a280090002) (w 0xfb406380211136 0x25fc02e84ab03ee 0xf415982cf065a 0x134431403d8006))))))) (q (q (q (q (q (q (w 0xbac07c837107a2 0xbdc17c8a050f3e 0x79c4d380351252 0x31c01e87b50e12) (w 0x226c02e84790956 0xfb401080090002 0x5c4167832d12fe 0x11fc44d403d8006)) (q (w 0xc010803d122a 0x10e40608466807b 0x18e004819b00bb 0x11e4031805d0e11) (w 0xcb400480011136 0xf40018021059e 0x60c0598862807b 0x13416280a702e2))) (q (q (w 0xdc414183d1042a 0x160c17580a901f2 0x24a417b82f9140a 0x79c4d380350956) (w 0x49401087c30062 0xc167832d12fe 0x1fec0048001007a 0x4a001c021007a)) (q (w 0xf8c0044005800a 0xf92018c8750043 0x1a4201ec27300b2 0x1401e80310ad6) (w 0x116a018c27310ea 0x3600682d70122 0x21d400485c50042 0xe9c03f8a32807b)))) (q (q (q (w 0x146c01e827d066e 0x9cc43a80050062 0xc600480010006 0x2400080590d2d) (w 0x1e54047827302ce 0x19a018c0030062 0x1a541ef80450076 0x1434d86a30d26)) (q (w 0x24000827310ea 0x65c2b5832a8077 0xec34b404583ce 0x13628d827c8077) (w 0x120c1d383f100e5 0x136001804d066e 0x13433c80cf0e29 0xf401d8875000a))) (q (q (w 0x9cc01881e7008a 0x1600480010006 0x14026c79500bd 0x79c022803b0a36) (w 0x240008003011e 0x70c1ef40058062 0xee00d869b0d26 0x2fc1e68c0b0cbd)) (q (w 0x242b58b3f02e6 0x24000803b10ea 0x1a5411f403b84e6 0x402c86a30d26) (w 0xc00282730012 0x401d8013005a 0x1401880030012 0x23c002873f02ce))))) (q (q (q (q (w 0x10fc5c840058006 0x9cc02c402d8a1a 0x2934016850e8063 0x28643658241005b) (w 0x23c004805f0906 0x98c016403b81de 0x11600486bf005b 0x32016c02d0011)) (q (w 0xec0224007800e 0x144678031007a 0xc13980090002 0x1cfc04782ca801b) (w 0xc60018005001a 0x2cfc13783bf1445 0x4002800d0062 0x1600182730012))) (q (q (w 0xc04787f9054d 0x240008059000a 0xa1a002c00304e6 0x1401c8003011e) (w 0xacc658897e800b 0xe4289851b0196 0x9f400280090002 0x120c44d400d8006)) (q (w 0x14001800d113a 0x143ca800c800b 0x54445f40038006 0x24002c02303c6) (w 0xfe4004400d8006 0x40c54c82cc8063 0xfbc55a80e7079a 0xc40068197053e)))) (q (q (q (w 0x36c091403b8006 0xc01d803d824a 0x2411b80228077 0x2430380030062) (w 0x13b447240458006 0x32c00180370026 0x1144b8800d012e 0xc00e80390062)) (q (w 0xe600480010076 0x400183f90019 0xf4000400d8012 0x1fec0c3403b8012) (w 0x3642898639072e 0x32c317829f009e 0x40068267012e 0xe01c80030012))) (q (q (w 0x5d412a818b0471 0x333a006c0030012 0xc00482630326 0x67425c801e8073) (w 0xf600183350562 0x1c3c38384f50891 0x6a022c67d0e12 0xfcc29b404f8532)) (q (w 0x1660018339033a 0x8ca02ec1e70525 0x79c56e40638006 0x82c19481650b6e) (w 0x70421288750792 0x19600480010006 0x67415a88d10095 0xc58c84a90f62)))))) (q (q (q (q (q (w 0x31c12288628097 0x13c19d89f112ba 0x12c21180590106 0x79c5aa819505f2) (w 0xaec013801b134e 0x1940018001001a 0x13a025c0090046 0x13a030c21500c2)) (q (w 0x25c4030801f0106 0x8c00180650096 0x7e0048001001a 0x10c407780790909) (w 0x17c27a86008097 0x117418080cb057a 0xedc28589710096 0x64c01c82630742))) (q (q (w 0x7c0778019052e 0x6c000800d0576 0xc01380090832 0x176146805c8097) (w 0xe4095805b0089 0x3400f80ef0032 0xc013801b0002 0x12c307862f0d2e)) (q (w 0x233c02b401f8012 0xf2c1de81f90232 0x1094032833910ea 0x2ac00080030382) (w 0xc16c40458012 0x25742bc84808097 0x32c027894f13e2 0x4006832d0106)))) (q (q (q (w 0x12e00f804b0012 0x28140ca8095001d 0x52c01a89a703ce 0xaec00f80ab0096) (w 0x3e00180090002 0xf40418971009d 0x40068045001e 0xfea007c01f0012)) (q (w 0x15421a811b0796 0x281402384210296 0xe841db8a4d007a 0x3c00c82970072) (w 0x2415d801f0156 0x64168401f8006 0x19f427a800f01de 0x4001800d003e))) (q (q (w 0xae2006c01b0012 0xef40e585370516 0x1d7c20881bb0aee 0xfd40c58309033a) (w 0x24000800304aa 0xc011897f004e 0x3e00182d90012 0x660f385770041)) (q (w 0x17c073811d079d 0x1b4021819900a2 0x5841f180b3063a 0xaec00c873f0ede) (w 0x25fc00480010006 0x3c00680090046 0xff41e9802a803f 0x6c0b18337074e))))) (q (q (q (q (w 0xc00b40218ede 0xcb400680210ede 0x157448984da8043 0x861968021079e) (w 0x84015c2e70099 0x5841f180b3063a 0x343b780090002 0x3e001800f0576)) (q (w 0x1e4c18e815b0aed 0x412a83e30ebe 0x7c00780190012 0xc15d80090002) (w 0xc16c8052801f 0x31c01786788033 0xc232805c803f 0x6ea010c0090002))) (q (q (w 0x69c208820b0322 0x4001819d00b2 0xca017c1810012 0x113c0e480290926) (w 0xba40dd817b042e 0xf4c1de87b107f6 0xbc0378059033a 0x844bf80090002)) (q (w 0xc00782bb0032 0x8ac50f4019801a 0x223429b844f0516 0xc0ce80090002) (w 0x262433e402180b2 0x6434b862f0c1e 0x6c4bf80270042 0xb64006800f0006)))) (q (q (q (w 0x15e437740198006 0x12441ef40218d26 0xa600d86790d02 0xbe35183370649) (w 0x1cc02f817f092d 0x1dbc00d802f074e 0x8606580210196 0x234c35c83a70999)) (q (w 0xc00f80290042 0x64007800d0036 0x3c19d82e2801f 0x64006876f0006) (w 0xc4428b84c0801f 0x1dbc00782b31136 0xac00c80cb001a 0x3e006876f0032))) (q (q (w 0x6642858cd30881 0xf8c0c983b7149a 0x97400080030546 0x2c00340198012) (w 0x3400c400785b6 0x1c2005c007001e 0xe841db8a4d140a 0x3c00880070012)) (q (w 0x6c005801f001a 0xa5a00cc0530006 0x6400fc0090006 0xbdc0164019801e) (w 0x1c004800103ce 0x44077801908b2 0x1e005800d001e 0x1c44d83df0621))))))))) (q (q (q (q (q (w 0x3c077800d0036 0x440778003002e 0x1e006800f0016 0x2e006876f050e) (w 0x8bc0838d11021d 0x1dbc3f7801b00be 0x1c0048003055e 0x1dbc3f78501001a)) (q (w 0xd42007c00d000e 0x8bc083810f04d6 0x34003801b0016 0x9e425f400b801e) (w 0x1fbc00586250c72 0x1404006876f000e 0x343b780070fde 0x1c169830a8017))) (q (q (w 0x6940058003001a 0x3bc00680070fde 0xc1f540078016 0x32408084028017) (w 0x83442c8b0f0016 0x2e00480010006 0x18a006c0070092 0xc013800f81fe)) (q (w 0xc0344017800e 0x13240c781ba8033 0x9141cd820306d2 0x5c4ae89f1018e) (w 0x4001800d004a 0x2c00987730012 0x16ea006c0070032 0x16ac00640179226)))) (q (q (q (w 0xa62006c0070032 0x16ac00980030676 0x1c00c800b001a 0x26142d5805e801b) (w 0x4c3b98019001a 0x291a006c0070016 0xc2b582c900ee 0x5a00dc0090002)) (q (w 0x1cc02f401789ea 0x5c010c01f0742 0x6c05e800b0026 0x293200bc00d000e) (w 0x19dc00f83a10276 0x4c004800109ea 0x4c00b80210016 0x1c00d80bd0016))) (q (q (w 0xe540ee4017801a 0x31c2dd835712ce 0x293406081b08043 0x2574010801f0742) (w 0x5c06386730cee 0x2c00980090002 0x34003801b017a 0x860058426802f)) (q (w 0x400180390131 0x8433c40258012 0x6c05e800b002e 0x5e003800d004a) (w 0x5c01f82ef03b9 0x3400180090002 0x6c05e80250082 0x1c0058013001a))))) (q (q (q (w 0xfbc1e581ba8017 0x65c001818f0ef2 0xeaa006c0090002 0x1c001800d05a6) (w 0x3c4bf400b8016 0x2003c0070016 0x160038009000a 0x273c003807d0011)) (q (w 0x4c0188005012e 0x8a005c007006e 0x2c00e801900ca 0x1c00480010062) (w 0xe7c1d0801e8017 0x14c04b82c9003a 0x2c132812901a6 0x2400080030062))) (q (q (w 0xc40034003800e 0x2e0068005800a 0x7400a87ef0529 0xdc00180110016) (w 0x25c06580090002 0x1c01d8007000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h86 h90 h95 h109 h111 h125 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1264 90),Z2488,Z3944⟩,⟨Z397,Z1490,(R u63 Z2821 63),Z4044⟩,⟨(R u109 Z663 109),(R u34 Z1802 34),(R Z3096 u188 188),(R Z4123 u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z2148 98),Z3602,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z118 65),(R u90 (R u82 Z1331 82) 90),(R Z2620 u179 179),(R Z3964 u79 79)⟩,⟨(R u65 Z449 65),Z1529,Z2904,Z4062⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z1905,Z3177,Z4156⟩,⟨(R (R Z1072 u81 81) u86 86),Z2223,Z3817,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,(R (R Z2696 u84 84) u114 114),Z3987⟩,⟨Z525,Z1646,(R (R Z2959 u123 123) u125 125),(R Z4081 u107 107)⟩,⟨Z792,Z1968,(R u63 Z3237 63),Z792⟩,⟨Z1161,(R u111 (R u109 Z2306 109) 111),Z3904,Z1161⟩⟩,⟨⟨Z314,(R u90 Z1433 90),Z2767,(R Z4025 u112 112)⟩,⟨Z615,(R u98 Z1731 98),(R u90 Z3010 90),(R (R Z4103 u103 103) u107 107)⟩,⟨(R u18 Z890 18),Z2031,Z3321,(R u18 Z890 18)⟩,⟨Z1202,(R u109 Z2361 109),Z3924,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1271 90),Z2525,Z3948⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),Z2859,Z4048⟩,⟨Z681,(R u98 Z1829 98),(R (R Z3118 u123 123) u128 128),(R Z4137 u112 112)⟩,⟨Z1025,(R u98 Z2158 98),Z3639,Z1025⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R (R Z2641 u119 119) u123 123),(R Z3968 u79 79)⟩,⟨Z486,Z1536,(R (R Z2910 u119 119) u128 128),Z4066⟩,⟨Z779,(R u98 Z1932 98),Z3194,Z4160⟩,⟨(R u18 Z1087 18),Z2230,Z3866,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1404,(R Z2722 u181 181),Z4007⟩,⟨Z541,(R (R Z1656 u95 95) u128 128),Z2965,Z4091⟩,⟨Z797,(R (R Z1983 u47 47) u167 167),(R u63 Z3265 63),Z797⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 (R u109 Z2313 109) 111),(R Z3909 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z320,Z1454,Z2787,Z4030⟩,⟨Z619,(R u98 Z1739 98),(R u63 Z3025 63),(R Z4109 u103 103)⟩,⟨Z934,Z2064,Z3385,Z934⟩,⟨Z1228,(R u109 Z2365 109),(R Z3928 u103 103),Z1228⟩⟩⟩,⟨⟨⟨Z88,Z1280,(R u34 (R u18 Z2551 18) 34),Z3955⟩,⟨(R u1 Z423 1),Z1504,Z2874,Z4052⟩,⟨Z718,(R u98 Z1839 98),(R Z3123 u128 128),Z4143⟩,⟨Z1046,Z2178,Z3697,Z1046⟩⟩,⟨⟨Z172,(R (R Z1364 u31 31) u155 155),Z2647,(R Z3975 u79 79)⟩,⟨(R Z507 u66 66),(R u90 Z1545 90),Z2919,Z4073⟩,⟨Z783,(R u98 Z1943 98),Z3220,Z4164⟩,⟨Z1148,Z2242,Z3895,Z1148⟩⟩,⟨⟨Z244,(R Z1418 u26 26),Z2736,Z4015⟩,⟨Z565,(R u34 (R u1 Z1668 1) 34),Z2994,Z4095⟩,⟨Z820,Z2014,(R u63 Z3269 63),Z820⟩,⟨Z1186,(R (R u109 Z2327 109) u125 125),Z3914,Z1186⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1466,(R (R Z2804 u86 86) u114 114),Z4034⟩,⟨Z630,Z1763,(R u63 Z3035 63),(R Z4113 u103 103)⟩,⟨Z941,(R u109 Z2097 109),Z3493,Z941⟩,⟨(R (R Z1234 u84 84) u86 86),Z2446,Z3935,(R (R Z1234 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 (R u82 Z1323 82) 90),Z2594,Z3959⟩,⟨(R u65 Z440 65),Z1515,(R Z2884 u184 184),Z4057⟩,⟨Z722,(R u109 Z1886 109),(R u63 Z3135 63),Z4151⟩,⟨Z1065,(R (R Z2191 u47 47) u171 171),Z3756,Z1065⟩⟩,⟨⟨Z194,(R (R Z1389 u95 95) u123 123),Z2678,(R Z3979 u79 79)⟩,⟨Z518,(R (R Z1630 u31 31) u160 160),Z2946,Z4077⟩,⟨Z787,(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z787⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2270 u107 107) u112 112),Z3900,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z300,Z1426,(R (R Z2750 u119 119) u125 125),Z4020⟩,⟨Z604,(R u98 (R u65 Z1694 65) 98),(R u90 Z3001 90),Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,(R u63 Z3273 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1191,Z2343,Z3918,Z1191⟩⟩,⟨⟨Z387,(R (R Z1471 u31 31) u157 157),(R u63 Z2814 63),(R Z4038 u103 103)⟩,⟨(R u109 Z651 109),(R (R Z1794 u103 103) u107 107),Z3075,(R Z4119 u107 107)⟩,⟨Z963,(R u34 Z2122 34),Z3505,Z963⟩,⟨Z1251,(R (R Z2457 u47 47) u176 176),Z3939,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1265 90),Z2499,Z3945⟩,⟨Z398,(R (R Z1495 u95 95) u125 125),(R u63 Z2823 63),Z4045⟩,⟨(R u109 Z664 109),(R u98 Z1826 98),Z3111,(R Z4133 u112 112)⟩,⟨(R u18 Z972 18),(R u98 Z2151 98),Z3613,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u90 (R u82 Z1332 82) 90),Z2624,(R Z3965 u79 79)⟩,⟨(R u65 Z450 65),Z1530,(R (R Z2906 u119 119) u128 128),Z4063⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u34 Z1910 34),Z3184,Z4157⟩,⟨(R (R Z1074 u81 81) u86 86),Z2224,Z3823,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z1400,(R (R Z2697 u84 84) u114 114),Z3990⟩,⟨Z529,Z1649,(R (R Z2960 u123 123) u125 125),(R Z4082 u107 107)⟩,⟨Z793,Z1977,(R u63 Z3238 63),Z793⟩,⟨(R (R Z1177 u95 95) u119 119),(R u109 Z2307 109),Z3905,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z315,(R u90 Z1436 90),Z2779,Z4026⟩,⟨Z616,(R u98 Z1732 98),(R u63 Z3019 63),(R (R Z4105 u103 103) u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2053,Z3325,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1216,(R u109 Z2362 109),Z3925,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1273,(R (R Z2537 u81 81) u114 114),(R Z3949 u103 103)⟩,⟨Z403,Z1500,Z2865,Z4049⟩,⟨Z701,(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),(R Z4138 u112 112)⟩,⟨Z1027,(R u98 Z2160 98),Z3641,Z1027⟩⟩,⟨⟨(R u65 Z129 65),Z1351,(R (R Z2642 u119 119) u123 123),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u90 Z497 90),(R u90 Z1538 90),Z2912,(R Z4067 u103 103)⟩,⟨Z780,(R u98 Z1937 98),(R Z3199 u190 190),Z4161⟩,⟨Z1129,Z2233,Z3868,Z1129⟩⟩,⟨⟨(R u65 Z233 65),Z1411,(R Z2726 u181 181),Z4009⟩,⟨Z546,(R (R Z1657 u95 95) u128 128),Z2966,Z4092⟩,⟨Z814,(R (R Z1984 u47 47) u167 167),(R u63 Z3266 63),Z814⟩,⟨Z1182,(R u111 (R u109 Z2315 109) 111),Z3910,Z1182⟩⟩,⟨⟨Z323,Z1456,Z2793,Z4031⟩,⟨Z620,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3029 63),(R Z4110 u103 103)⟩,⟨Z935,Z2067,Z3445,Z935⟩,⟨(R (R Z1229 u84 84) u86 86),Z2374,(R Z3929 u107 107),(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u90 (R u82 Z1316 82) 90),(R u34 (R u18 Z2557 18) 34),Z3956⟩,⟨(R u1 Z424 1),Z1509,(R Z2880 u184 184),(R Z4053 u103 103)⟩,⟨Z719,(R u98 Z1841 98),(R u63 Z3125 63),Z4145⟩,⟨Z1048,Z2179,Z3706,Z1048⟩⟩,⟨⟨Z176,(R (R Z1366 u31 31) u155 155),Z2652,(R Z3976 u79 79)⟩,⟨Z512,Z1606,Z2921,Z4074⟩,⟨Z784,(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),Z4165⟩,⟨(R (R Z1150 u31 31) u151 151),Z2247,Z3896,(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z275,(R u90 Z1421 90),Z2745,Z4017⟩,⟨Z592,(R u34 (R u1 Z1669 1) 34),(R u90 Z2995 90),Z4096⟩,⟨(R (R Z825 u79 79) u112 112),Z2016,(R u63 Z3270 63),(R (R Z825 u79 79) u112 112)⟩,⟨Z1187,Z2329,Z3915,Z1187⟩⟩,⟨⟨Z353,Z1467,(R (R Z2805 u86 86) u114 114),Z4035⟩,⟨Z632,Z1766,(R u63 Z3036 63),(R (R Z4115 u107 107) u112 112)⟩,⟨Z960,(R u109 Z2109 109),Z3495,Z960⟩,⟨Z1235,Z2450,Z3936,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 (R u82 Z1325 82) 90),(R Z2615 u179 179),Z3960⟩,⟨(R u65 Z443 65),Z1516,Z2897,Z4059⟩,⟨Z723,(R u109 Z1887 109),(R u63 Z3137 63),Z4153⟩,⟨Z1069,(R (R Z2193 u47 47) u171 171),Z3765,Z1069⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),Z2679,(R Z3980 u79 79)⟩,⟨Z519,(R (R Z1631 u31 31) u160 160),Z2947,Z4078⟩,⟨Z788,Z1955,(R u63 Z3232 63),Z788⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2271 u107 107) u112 112),Z3901,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z308,Z1427,(R (R Z2752 u119 119) u125 125),Z4021⟩,⟨Z609,(R u98 (R u65 Z1695 65) 98),Z3003,Z4100⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,(R u63 Z3274 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1192,Z2344,(R Z3919 u79 79),Z1192⟩⟩,⟨⟨Z388,(R (R Z1473 u31 31) u157 157),(R u63 Z2815 63),(R Z4039 u107 107)⟩,⟨Z652,Z1799,(R Z3092 u188 188),(R Z4120 u107 107)⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2125 34),Z3524,(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1259 u26 26),(R (R Z2458 u47 47) u176 176),(R Z3940 u79 79),(R Z1259 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1267 90),Z2511,Z3946⟩,⟨Z399,(R (R Z1496 u95 95) u125 125),(R u63 Z2824 63),Z4046⟩,⟨(R Z665 u79 79),(R u98 Z1827 98),Z3113,(R Z4135 u112 112)⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3632,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u82 Z1334 82) 90),Z2630,(R Z3966 u79 79)⟩,⟨(R u65 Z452 65),(R u90 Z1532 90),(R (R Z2907 u119 119) u128 128),Z4064⟩,⟨Z777,(R u34 Z1911 34),Z3185,Z4158⟩,⟨(R Z1075 u81 81),Z2228,Z3848,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),Z1401,(R (R Z2699 u84 84) u114 114),(R Z3993 u103 103)⟩,⟨Z530,(R (R Z1654 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),(R Z4085 u112 112)⟩,⟨Z795,(R (R Z1979 u47 47) u167 167),(R u63 Z3241 63),Z795⟩,⟨(R (R Z1179 u95 95) u119 119),(R u109 Z2309 109),(R Z3906 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z317,Z1439,Z2781,Z4028⟩,⟨Z617,(R u98 Z1735 98),(R u63 Z3023 63),(R Z4106 u103 103)⟩,⟨Z917,Z2056,Z3327,Z917⟩,⟨Z1217,(R u109 Z2363 109),Z3926,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1274,(R (R Z2538 u81 81) u114 114),(R Z3950 u107 107)⟩,⟨(R u1 Z417 1),Z1502,Z2866,Z4050⟩,⟨Z710,(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),(R Z4139 u112 112)⟩,⟨Z1038,(R u98 Z2161 98),Z3661,Z1038⟩⟩,⟨⟨(R u65 Z130 65),Z1356,(R (R Z2645 u119 119) u123 123),(R (R Z3970 u79 79) u107 107)⟩,⟨Z498,(R u90 Z1539 90),Z2914,(R Z4068 u107 107)⟩,⟨Z781,(R u98 Z1938 98),(R Z3200 u190 190),Z4162⟩,⟨Z1135,Z2235,Z3871,Z1135⟩⟩,⟨⟨(R u65 Z237 65),Z1412,Z2732,Z4011⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1663 1) 34),(R Z2989 u26 26),Z4093⟩,⟨Z815,Z2011,(R u63 Z3267 63),Z815⟩,⟨Z1184,(R u111 (R u109 Z2317 109) 111),Z3912,Z1184⟩⟩,⟨⟨Z329,Z1457,(R (R Z2801 u86 86) u114 114),Z4032⟩,⟨Z621,Z1746,(R u63 Z3030 63),(R Z4111 u103 103)⟩,⟨Z938,(R Z2089 u45 45),Z3488,Z938⟩,⟨(R (R Z1230 u84 84) u86 86),Z2375,(R Z3931 u112 112),(R (R Z1230 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u90 (R u82 Z1319 82) 90),(R u34 (R u18 Z2560 18) 34),Z3957⟩,⟨(R u65 Z434 65),Z1510,(R Z2881 u184 184),(R Z4054 u107 107)⟩,⟨Z720,Z1852,(R u63 Z3126 63),Z4147⟩,⟨Z1063,Z2180,Z3726,Z1063⟩⟩,⟨⟨Z185,(R (R Z1367 u31 31) u155 155),Z2670,(R Z3977 u79 79)⟩,⟨Z513,(R (R Z1628 u31 31) u160 160),Z2922,Z4075⟩,⟨Z785,(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4166⟩,⟨(R (R Z1151 u31 31) u151 151),Z2265,(R Z3897 u79 79),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z288,(R u90 Z1423 90),(R (R Z2747 u119 119) u125 125),Z4018⟩,⟨Z598,(R u98 (R u65 Z1689 65) 98),Z2997,Z4097⟩,⟨(R (R Z827 u79 79) u112 112),Z2019,(R u63 Z3271 63),(R (R Z827 u79 79) u112 112)⟩,⟨Z1189,Z2341,Z3916,Z1189⟩⟩,⟨⟨Z381,(R (R Z1469 u31 31) u157 157),(R u63 Z2808 63),Z4036⟩,⟨(R Z643 u45 45),Z1782,(R u63 Z3037 63),(R Z4116 u107 107)⟩,⟨Z961,(R Z2114 u107 107),Z3496,Z961⟩,⟨Z1247,Z2452,Z3937,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 (R u82 Z1328 82) 90),(R Z2616 u179 179),(R Z3961 u79 79)⟩,⟨(R u65 Z446 65),(R Z1525 u26 26),Z2898,Z4060⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u109 Z1898 109),(R u63 Z3139 63),Z4154⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2195 u47 47) u171 171),Z3774,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1392 u95 95) u123 123),Z2681,Z3983⟩,⟨Z522,Z1643,Z2948,(R Z4079 u103 103)⟩,⟨Z789,Z1964,(R u63 Z3233 63),Z789⟩,⟨Z1156,(R u111 (R u109 Z2303 109) 111),Z3902,Z1156⟩⟩,⟨⟨Z309,Z1430,Z2753,(R Z4022 u103 103)⟩,⟨Z612,(R u34 (R Z1729 u2 2) 34),(R u90 Z3004 90),Z4101⟩,⟨(R u18 (R u1 Z838 1) 18),Z2026,Z3317,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1197,Z2345,Z3922,Z1197⟩⟩,⟨⟨Z391,Z1478,(R u63 Z2817 63),(R Z4041 u112 112)⟩,⟨(R u109 Z653 109),(R u34 Z1800 34),(R Z3093 u188 188),(R Z4121 u107 107)⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 Z2134 34),Z3553,(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1260 u26 26),(R (R Z2459 u47 47) u176 176),Z3941,(R Z1260 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u90 Z1268 90),Z2513,Z3947⟩,⟨Z400,(R (R Z1497 u95 95) u125 125),(R u63 Z2826 63),Z4047⟩,⟨Z671,(R u98 Z1828 98),Z3117,(R Z4136 u112 112)⟩,⟨Z1023,(R u98 Z2157 98),Z3633,Z1023⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1337 90),Z2636,(R Z3967 u79 79)⟩,⟨Z455,(R u90 Z1533 90),(R (R Z2909 u119 119) u128 128),Z4065⟩,⟨Z778,(R u34 Z1916 34),Z3187,Z4159⟩,⟨(R u18 Z1081 18),Z2229,Z3854,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1403,Z2700,(R Z3995 u107 107)⟩,⟨Z531,(R (R Z1655 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R Z4086 u112 112)⟩,⟨Z796,(R (R Z1982 u47 47) u167 167),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z796⟩,⟨(R (R Z1180 u95 95) u119 119),(R u109 Z2311 109),(R Z3907 u107 107),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z318,Z1447,Z2782,Z4029⟩,⟨Z618,(R u98 Z1736 98),(R u63 Z3024 63),(R Z4108 u103 103)⟩,⟨Z922,(R (R Z2059 u103 103) u112 112),Z3328,Z922⟩,⟨Z1218,(R u109 Z2364 109),Z3927,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1277,(R (R Z2539 u81 81) u114 114),(R Z3952 u112 112)⟩,⟨(R u1 Z421 1),Z1503,Z2869,Z4051⟩,⟨Z713,(R u98 Z1838 98),(R (R Z3122 u123 123) u128 128),(R Z4140 u112 112)⟩,⟨Z1039,Z2166,Z3670,Z1039⟩⟩,⟨⟨Z139,(R (R Z1363 u31 31) u155 155),(R (R Z2646 u119 119) u123 123),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u90 Z501 90),Z1542,Z2918,(R Z4070 u112 112)⟩,⟨Z782,(R u98 Z1942 98),(R Z3201 u190 190),Z4163⟩,⟨Z1139,Z2240,Z3872,Z1139⟩⟩,⟨⟨(R u65 Z239 65),Z1413,Z2733,Z4013⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R u1 Z1666 1) 34),Z2992,Z4094⟩,⟨Z817,Z2013,(R u63 Z3268 63),Z817⟩,⟨Z1185,(R u109 Z2320 109),Z3913,Z1185⟩⟩,⟨⟨Z332,Z1465,(R (R Z2802 u86 86) u114 114),Z4033⟩,⟨Z624,Z1751,(R u63 Z3031 63),(R Z4112 u103 103)⟩,⟨Z940,(R u109 Z2096 109),Z3489,Z940⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2381 u112 112),Z3934,(R (R Z1231 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u90 (R u82 Z1322 82) 90),(R u34 (R u18 Z2561 18) 34),Z3958⟩,⟨(R u65 Z437 65),Z1514,(R Z2883 u184 184),(R Z4056 u112 112)⟩,⟨Z721,(R Z1877 u45 45),(R u63 Z3128 63),Z4149⟩,⟨Z1064,Z2190,Z3747,Z1064⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1381,Z2673,(R Z3978 u79 79)⟩,⟨Z517,(R (R Z1629 u31 31) u160 160),(R Z2934 u185 185),Z4076⟩,⟨Z786,(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4167⟩,⟨(R (R Z1153 u31 31) u151 151),Z2269,Z3898,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1424 90),(R (R Z2748 u119 119) u125 125),Z4019⟩,⟨Z600,(R u98 (R u65 Z1692 65) 98),(R u90 Z2998 90),Z4098⟩,⟨(R (R Z828 u79 79) u112 112),Z2020,(R u63 Z3272 63),(R (R Z828 u79 79) u112 112)⟩,⟨Z1190,Z2342,Z3917,Z1190⟩⟩,⟨⟨Z382,(R (R Z1470 u31 31) u157 157),(R u63 Z2811 63),Z4037⟩,⟨Z650,(R (R Z1793 u103 103) u107 107),Z3071,(R Z4118 u107 107)⟩,⟨Z962,Z2117,Z3498,Z962⟩,⟨Z1248,(R (R Z2456 u47 47) u176 176),Z3938,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u90 (R u82 Z1329 82) 90),(R Z2619 u179 179),(R Z3963 u79 79)⟩,⟨(R u65 Z447 65),(R u90 Z1527 90),Z2901,Z4061⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R Z1901 u103 103),(R Z3149 u45 45),Z4155⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2196 u47 47) u171 171),Z3794,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1393 u95 95) u123 123),Z2690,Z3985⟩,⟨Z524,Z1644,Z2958,(R Z4080 u103 103)⟩,⟨Z790,Z1965,(R u63 Z3234 63),Z790⟩,⟨Z1158,(R u111 (R u109 Z2304 109) 111),Z3903,Z1158⟩⟩,⟨⟨Z310,(R u90 Z1432 90),Z2755,(R Z4023 u107 107)⟩,⟨Z614,(R u98 Z1730 98),(R u90 Z3007 90),Z4102⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,Z3318,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1200,(R Z2354 u45 45),Z3923,Z1200⟩⟩,⟨⟨Z393,Z1479,(R u63 Z2820 63),Z4042⟩,⟨(R u109 Z654 109),(R u34 Z1801 34),(R Z3094 u188 188),(R Z4122 u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z2145 98),Z3582,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1262 90),(R (R Z2460 u47 47) u176 176),Z3943,(R u90 Z1262 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
