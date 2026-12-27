import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044899) (lf 90119) (lf 90119)) (lf 1859747) (lf 8486430125394151096454) (lf 62129722712141)) (node (node (lf 25840603750407) (lf 13825253454) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 7583965263) (lf 16443662517)) (node (lf 10268893319) (lf 12416606359) (lf 119311441748167) (lf 3227941)) (node (lf 121506840682651) (lf 139101174472877) (lf 6376087639) (lf 105563317338136))) (node (node (node (lf 9597689991) (lf 868398) (lf 9597689991) (lf 9597689991)) (lf 10847144904496058220550) (lf 15638012041) (lf 7584211047)) (node (node (lf 88520417992845) (lf 15369715802) (lf 88520417992845) (lf 88520417992845)) (lf 62126769446959) (lf 941365585509941392) (lf 134155989614776)) (node (lf 84122774184073) (lf 12953526441) (lf 14564384981) (lf 3260741)) (node (lf 87421577519247) (lf 4722659250934311747632) (lf 1035953273856082082) (lf 105563585773596))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 6241787981) (lf 132507057856689)) (node (node (lf 10134659219) (lf 15435907174) (lf 10134659219) (lf 10134659219)) (lf 1080969475564830864) (lf 133605092909203) (lf 16980549869)) (node (lf 7969822190145161560200) (lf 279256166205571098) (lf 14832853147) (lf 3244397)) (node (lf 4362346527) (lf 680003) (lf 4353927054535982596166) (lf 102265185058846))) (node (node (node (lf 95117487743115) (lf 14362894422) (lf 95117487743115) (lf 95117487743115)) (lf 102266125508770) (lf 4058707078566841499718) (lf 16443662547)) (node (lf 99516339658901) (lf 3825639445) (lf 14295916693) (lf 778303)) (node (lf 120407060603019) (lf 68723570860077) (lf 8389369885) (lf 9664225296)) (node (lf 88521223381137) (lf 1876181) (lf 16175145191) (lf 12483584058)))) (node (node (node (node (lf 1138823) (lf 16912449571) (lf 1138823) (lf 1138823)) (lf 1417379) (lf 7047094345) (lf 110016382146554406048989228)) (node (node (lf 113809185431691) (lf 131955220676686) (lf 113809185431691) (lf 113809185431691)) (lf 8707709976289488486540) (lf 5436448785) (lf 9298262528114529304756)) (node (lf 118208171532435) (lf 12349489318) (lf 118761685926086) (lf 3162407)) (node (lf 121508719730837) (lf 9298023808194401697964) (lf 6376054815) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 105565599039546) (lf 11208351879) (lf 11208351879)) (lf 1035920284480454790) (lf 99739700883462732043010058) (lf 7449960527)) (node (node (lf 97316510998665) (lf 133055537627226) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446929) (lf 63228026200147) (lf 2072795)) (node (lf 101715094462601) (lf 1515689) (lf 14564384921) (lf 3293511)) (node (lf 87971601793166) (lf 106115557171377) (lf 893029) (lf 117658213859356))) (node (node (node (lf 5033287691) (lf 117660629778496) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 14832738507) (lf 132506990543024)) (node (node (lf 10403111059) (lf 16107044970) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 8929188018558074372242) (lf 16980484285)) (node (lf 50031738724379) (lf 12685107355) (lf 14698504347) (lf 3342709)) (node (lf 2214830097) (lf 1728707) (lf 128108608643239) (lf 113260301500446))) (node (node (node (lf 112711552835723) (lf 15435874371) (lf 112711552835723) (lf 112711552835723)) (lf 4094009387) (lf 114912858300615) (lf 134706483585203)) (node (lf 954862087250813074) (lf 12416622771) (lf 16443482325) (lf 8658067521)) (node (lf 120407194820747) (lf 68723839311901) (lf 139103053766861) (lf 119856431841296)) (node (lf 725166411895472272) (lf 56630151012359) (lf 15638257833) (lf 1597603)))) (node (node (node (node (lf 1204363) (lf 548910) (lf 1204363) (lf 1204363)) (lf 1876137) (lf 14027399367) (lf 139104396091565)) (node (node (lf 113810124955787) (lf 14362124374) (lf 113810124955787) (lf 113810124955787)) (lf 4058562945784431820814) (lf 132505178595533) (lf 1684411689229664342)) (node (lf 14429708439) (lf 11946737814) (lf 118211594469526) (lf 3162419)) (node (lf 8117414157133615939724) (lf 4362592303) (lf 576512435524665424) (lf 10201415704))) (node (node (node (lf 13356032135) (lf 117660227125306) (lf 13356032135) (lf 13356032135)) (lf 7046766631) (lf 120410282221707) (lf 7449731119)) (node (node (lf 7674566190327676371080) (lf 868453) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 102158438002440724053245970) (lf 1794235)) (node (lf 119309428007061) (lf 12416622745) (lf 1794139) (lf 3277145)) (node (lf 18144022470681) (lf 869298094524989600) (lf 1941733) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 126456722931776) (lf 13624254603) (lf 13624254603)) (lf 1400875) (lf 15906513101) (lf 64329148424243)) (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 5973385299) (lf 1056879)) (node (lf 50031738740763) (lf 12550758555) (lf 6241869901) (lf 3219847)) (node (lf 4362346521) (lf 11953940565911115726914) (lf 127558852821158) (lf 15369224222))) (node (node (node (lf 112711552966797) (lf 16107044931) (lf 112711552966797) (lf 112711552966797)) (lf 3288702989) (lf 114363102478534) (lf 133605898215603)) (node (lf 17044108140563) (lf 12685090997) (lf 1761367) (lf 3162371)) (node (lf 8043492070650799079562) (lf 106115557187741) (lf 139103053652125) (lf 131951059927056)) (node (lf 864779649611399312) (lf 127007486189767) (lf 8855486620552901755048) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 14630469678) (lf 1597587) (lf 1597587)) (lf 1026919682631073954) (lf 14564335817) (lf 1135039063399366828)) (node (node (lf 927828394254614662) (lf 131955757547606) (lf 927828394254614662) (lf 927828394254614662)) (lf 62125695688749) (lf 132505178595473) (lf 15638143161)) (node (lf 48932092846089) (lf 1405154423310975000) (lf 5973401625) (lf 3350935)) (node (lf 34636696870935) (lf 4228243487) (lf 576512435256164384) (lf 86871887822876))) (node (node (node (lf 84122371432583) (lf 126456320278586) (lf 84122371432583) (lf 84122371432583)) (lf 7046766601) (lf 981897982089117834) (lf 4722875450107926216752)) (node (node (lf 7674638256168252833928) (lf 16241279077) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 864788446778294416) (lf 133605361361107) (lf 576529479565672540)) (node (lf 7969714099905612644488) (lf 12416524441) (lf 423388948615217178) (lf 3211625)) (node (lf 35736342749209) (lf 106115221553312) (lf 65427989127207) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 138551351017536) (lf 13624369291) (lf 13624369291)) (lf 58827831894059) (lf 15906480269) (lf 531488535422451762)) (node (lf 46730922074131) (lf 1482805) (lf 5973385237) (lf 974943)) (node (lf 120407194837147) (lf 35738222026797) (lf 8389369941) (lf 10939924496)) (node (lf 106113677910173) (lf 1745097) (lf 1908841) (lf 133051511095326))) (node (node (node (lf 25840603766799) (lf 16912449603) (lf 25840603766799) (lf 25840603766799)) (lf 11611234445) (lf 113813011087502) (lf 13724904574675183108148)) (node (lf 118207768879251) (lf 16443220149) (lf 3468384250458863616022) (lf 3350935)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 778331) (lf 86871619387416)) (node (lf 811043) (lf 118211393151111) (lf 495455339819909162) (lf 15435874339))))) (node (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (lf 368681) (lf 8486466154191170060422) (lf 62129722712109)) (node (node (lf 43432789794823) (lf 15369617486) (lf 43432789794823) (lf 43432789794823)) (lf 12684992653) (lf 5436465169) (lf 16980549845)) (node (lf 118207768879239) (lf 12416508055) (lf 119311441748119) (lf 3260709)) (node (lf 103914386186389) (lf 139101174472861) (lf 6376087631) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 16107044910) (lf 11208302727) (lf 11208302727)) (lf 11342766215) (lf 8560262142083443769480) (lf 7584211023)) (node (node (lf 97316511015053) (lf 126458467762266) (lf 97316511015053) (lf 97316511015053)) (lf 62125695688721) (lf 1080978823225868432) (lf 15571026104)) (node (lf 101715094462613) (lf 12953526425) (lf 119311441764505) (lf 3293509)) (node (lf 720663361889681550) (lf 4722659250934311747616) (lf 1089996469384528034) (lf 10469531676))) (node (node (node (lf 900812294652559497) (lf 12885450816) (lf 900812294652559497) (lf 900812294652559497)) (lf 12416589993) (lf 5436448781) (lf 132506789224625)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 133605361344659) (lf 16980549853)) (node (lf 1269787) (lf 279255615845777434) (lf 14698569931) (lf 3309933)) (node (lf 35736342732825) (lf 811075) (lf 4353927054535982596134) (lf 105563719991326))) (node (node (node (lf 112709673787531) (lf 14630469699) (lf 112709673787531) (lf 112709673787531)) (lf 94569476931722) (lf 4058707078566841499662) (lf 16443662515)) (node (lf 117108525703317) (lf 7852204085) (lf 14832836821) (lf 576525630872207422)) (node (lf 102815008776339) (lf 68723570860061) (lf 105181121517887267174711324) (lf 13087408144)) (node (lf 106113677893785) (lf 1026937276964864194) (lf 132506789404873) (lf 12885426211)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 1482915) (lf 5436416009) (lf 110016824868412175078228012)) (node (node (lf 87420906365063) (lf 133054732320846) (lf 87420906365063) (lf 87420906365063)) (lf 61026184060971) (lf 7583965257) (lf 7986896999)) (node (lf 14429642899) (lf 12349489302) (lf 118761685926038) (lf 3211559)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 6375989279) (lf 119856968712216))) (node (node (node (lf 13355835527) (lf 12482797626) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 99740291179273090748661770) (lf 7449960495)) (node (node (lf 114910844559497) (lf 138553095848026) (lf 114910844559497) (lf 114910844559497)) (lf 106114751766673) (lf 50033483997203) (lf 2072763)) (node (lf 119309428007063) (lf 1515673) (lf 14564368537) (lf 3162443)) (node (lf 87971601760398) (lf 106115557171361) (lf 958565) (lf 119857237147676))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 15906480331) (lf 132506722107568)) (node (node (lf 12013723795) (lf 16241279082) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 8929206032956583854226) (lf 16980353213)) (node (lf 32437673615379) (lf 102816351084699) (lf 990912328639266970) (lf 3252619)) (node (lf 4362346525) (lf 1859779) (lf 128108608413863) (lf 117658348077086))) (node (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 114912858300559) (lf 16309313747)) (node (lf 954862087519248530) (lf 12685058227) (lf 14832803989) (lf 1056881)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 121510733389981) (lf 15369109520)) (node (lf 864779649745649816) (lf 98530627489893313900199942) (lf 16175145161) (lf 13825064995)))) (node (node (node (node (lf 1335435) (lf 1597486) (lf 1335435) (lf 1335435)) (lf 1482925) (lf 14564270279) (lf 132507057627309)) (node (node (lf 113810124955783) (lf 15369683030) (lf 113810124955783) (lf 113810124955783)) (lf 4058562945234340462606) (lf 114912858316945) (lf 16443580633)) (node (lf 14429642887) (lf 1515577) (lf 1777753) (lf 3211577)) (node (lf 8117414155484147122316) (lf 4362592287) (lf 423388948413939744) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 119859250413626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 120410416439435) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 1876074) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 120410953392339) (lf 138554707230906)) (node (lf 119309428072601) (lf 106115288604825) (lf 50033349713947) (lf 3244381)) (node (lf 18144022470673) (lf 106115490054320) (lf 2007269) (lf 10469851164))) (node (node (node (lf 10403045515) (lf 12885770304) (lf 10403045515) (lf 10403045515)) (lf 32438747504683) (lf 14027432077) (lf 65428660183123)) (node (node (lf 14161436819) (lf 138554706460786) (lf 14161436819) (lf 14161436819)) (lf 16308986035) (lf 7852433491) (lf 1056863)) (node (lf 87421711769747) (lf 846779546229620890) (lf 8389369947) (lf 83572547584016)) (node (lf 4362346513) (lf 1679555) (lf 1044962122311188646) (lf 126454441230366))) (node (node (node (lf 774704907479523466) (lf 16107724912) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094009357) (lf 936862535504150670) (lf 1099011914909499570)) (node (lf 47830836387863) (lf 12416622741) (lf 65426915254355) (lf 3187075)) (node (lf 8043618172539944263826) (lf 139101174472891) (lf 1135028616763703500) (lf 133050571571216)) (node (lf 319523) (lf 127008023060679) (lf 59930564976683) (lf 14630469667)))) (node (node (node (node (lf 873787397950750854) (lf 827438) (lf 873787397950750854) (lf 873787397950750854)) (lf 1368103) (lf 15638077641) (lf 1080994217999302828)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 132505178579089) (lf 16376463576)) (node (lf 3246771085906328846344) (lf 12953526453) (lf 5973385241) (lf 3178821)) (node (lf 88521357615255) (lf 1581121) (lf 576511335744536608) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 12483117114) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 1679437) (lf 4722875450107926020144)) (node (node (lf 1204243) (lf 16242221170) (lf 1204243) (lf 1204243)) (lf 1080969475564863656) (lf 120410819158163) (lf 576529479565672508)) (node (lf 7969822190145161576596) (lf 1531963) (lf 423388398255423514) (lf 3309929)) (node (lf 2214846489) (lf 1597507) (lf 65427854876743) (lf 10603487262))) (node (node (node (lf 13624500363) (lf 13825065027) (lf 13624500363) (lf 13624500363)) (lf 58827831861259) (lf 8707854109071898132620) (lf 531488535422320690)) (node (lf 86321931657363) (lf 4094074931) (lf 14564368595) (lf 974911)) (node (lf 102814874558611) (lf 35738222026781) (lf 6241820701) (lf 9664053264)) (node (lf 88521357598865) (lf 1876169) (lf 62129454243913) (lf 138549069316126))) (node (node (node (lf 43432789811215) (lf 16913031292) (lf 43432789811215) (lf 43432789811215)) (lf 15906218155) (lf 1712209) (lf 13724936101521842143284)) (node (lf 87421443301511) (lf 16443154581) (lf 4353854988144777773078) (lf 3293449)) (node (lf 1286173) (lf 106115557138589) (lf 778327) (lf 10939990040)) (node (lf 1368227) (lf 127007486173319) (lf 495454789460115498) (lf 15436374118))))) (node (node (node (node (node (lf 548871) (lf 16241279011) (lf 548871) (lf 548871)) (lf 10773348927599370633250) (lf 1646665) (lf 68726792478797)) (node (node (lf 43433863667727) (lf 126457662455886) (lf 43433863667727) (lf 43433863667727)) (lf 15906349229) (lf 62127843434513) (lf 16980549813)) (node (lf 14429659287) (lf 12013854871) (lf 119311441649815) (lf 3309861)) (node (lf 121506840682645) (lf 139100905971869) (lf 6376087583) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 16241279022) (lf 13355786375) (lf 13355786375)) (lf 15503532199) (lf 1663051) (lf 7584210991)) (node (node (lf 97317584773263) (lf 14630600794) (lf 97317584773263) (lf 97317584773263)) (lf 62126769446957) (lf 1728595) (lf 134155989614776)) (node (lf 119307280507029) (lf 1581241) (lf 14564384969) (lf 3342661)) (node (lf 720663361889681550) (lf 4722659250934311682080) (lf 827491) (lf 13087506460))) (node (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (lf 11879653513) (lf 7315628109) (lf 132506990739664)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 8929206034056162730178) (lf 16980549821)) (node (lf 32437673631771) (lf 12685107379) (lf 120410684874907) (lf 3285391)) (node (lf 2214830105) (lf 1630403) (lf 4353927053985891008550) (lf 10603749406))) (node (node (node (lf 95118293049483) (lf 14631329882) (lf 95118293049483) (lf 95118293049483)) (lf 102266058326154) (lf 4058707078566841466894) (lf 134706483716307)) (node (lf 810733705035423890) (lf 4094074901) (lf 16443449557) (lf 8658067569)) (node (lf 120407194820755) (lf 68723839311925) (lf 139103053766869) (lf 113259361976336)) (node (lf 106113677893777) (lf 1630279) (lf 132506789404841) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 12482723886) (lf 1335431) (lf 1335431)) (lf 1417385) (lf 7047159881) (lf 110016824881924623227781164)) (node (node (lf 113809185431687) (lf 138552290541646) (lf 113809185431687) (lf 113809185431687)) (lf 4058562945784431853606) (lf 5436416017) (lf 7986896983)) (node (lf 10671546503) (lf 101167016493206) (lf 972895731106496662) (lf 3162411)) (node (lf 8117288054694580748428) (lf 9298023808193998979228) (lf 6241853521) (lf 15369175064))) (node (node (node (lf 11208417415) (lf 13087752250) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 120410416455883) (lf 7449927759)) (node (node (lf 114910844690577) (lf 15435874405) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607917) (lf 63228026216531) (lf 1990875)) (node (lf 119307817394325) (lf 106115288703129) (lf 14564270233) (lf 3162451)) (node (lf 87421510402190) (lf 106115557105825) (lf 1876195) (lf 10469810204))) (node (node (node (lf 9597722763) (lf 12885729344) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 16912449642) (lf 14161207443) (lf 14161207443)) (lf 16308936883) (lf 8929206034056095482002) (lf 1139544861982818492)) (node (lf 50029859659795) (lf 12550824107) (lf 1810525) (lf 3342711)) (node (lf 35736342700049) (lf 630857) (lf 127008828350631) (lf 119857371365406))) (node (node (node (lf 112710479126669) (lf 868419) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 114912858267791) (lf 16309313715)) (node (lf 954862087519273109) (lf 12148170901) (lf 16443416725) (lf 8657969217)) (node (lf 120409073868947) (lf 106115557187765) (lf 139103053766813) (lf 126453501706256)) (node (lf 864779649745649808) (lf 98531217785703672605851654) (lf 16175145129) (lf 13825761358)))) (node (node (node (node (lf 1597579) (lf 13825065006) (lf 1597579) (lf 1597579)) (lf 1876141) (lf 15638012103) (lf 139104127393965)) (node (node (lf 711647915559436422) (lf 126458199326806) (lf 711647915559436422) (lf 711647915559436422)) (lf 1450033) (lf 132505178595529) (lf 16443580601)) (node (lf 7895918115861830975622) (lf 35737953542169) (lf 5973401685) (lf 3277117)) (node (lf 8117414157133615890572) (lf 4228341807) (lf 576512435524665376) (lf 133051108442136))) (node (node (node (lf 9740205152083120300038) (lf 12483076154) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046832169) (lf 981897982156300482) (lf 62129722695761)) (node (node (lf 7674638256168252850316) (lf 16107044965) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 133605092925651) (lf 2072701)) (node (lf 119309428007049) (lf 12953526441) (lf 423388948615282762) (lf 3318163)) (node (lf 35736342749213) (lf 106115490054304) (lf 1892455) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 131954281152576) (lf 11476787339) (lf 11476787339)) (lf 58827026571307) (lf 15906611405) (lf 65428660052019)) (node (lf 7748434236364146507923) (lf 16308920467) (lf 6241853525) (lf 1056831)) (node (lf 87421711769739) (lf 1548349) (lf 6241869853) (lf 85771570872336)) (node (lf 88521357631641) (lf 1745091) (lf 127558852591782) (lf 10604068894))) (node (node (node (lf 918828892453707914) (lf 16241279043) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 114363102478478) (lf 2007157)) (node (lf 87421443301523) (lf 16443187381) (lf 65426915254343) (lf 3293443)) (node (lf 8043618172539944263818) (lf 103916399665309) (lf 1135028616763703452) (lf 138548129792016)) (node (lf 352291) (lf 118210990497927) (lf 495455339820105802) (lf 14631067738)))) (node (node (node (node (lf 2617319431) (lf 1876014) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 15638143177) (lf 1135037413527748780)) (node (node (lf 2951695242168969052172) (lf 138552827412566) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 62125695688745) (lf 132505178546321) (lf 16376463544)) (node (lf 3246879176145877778452) (lf 12416622745) (lf 5973286937) (lf 3195205)) (node (lf 88521357615247) (lf 35738222010417) (lf 1859683) (lf 10469359644))) (node (node (node (lf 110511187435657) (lf 131953878499386) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 5436448843) (lf 4722875450107657584688)) (node (node (lf 5570256915) (lf 16912449637) (lf 5570256915) (lf 5570256915)) (lf 1080961228892078224) (lf 133605361377491) (lf 576529479565541436)) (node (lf 7969822186296669536392) (lf 279256166205636650) (lf 14832853203) (lf 3342697)) (node (lf 35736342749201) (lf 581699) (lf 65427854876711) (lf 10940039198))) (node (node (node (lf 7453250302387237781643) (lf 13826023502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 90068884532266470469812234) (lf 1695823) (lf 531487984525656114)) (node (lf 117108257235091) (lf 7852171315) (lf 14832804051) (lf 909407)) (node (lf 120407060603027) (lf 68723839311931) (lf 8389369933) (lf 102264245534736)) (node (lf 106113677910169) (lf 1745101) (lf 62129453998121) (lf 1335342))) (node (node (node (lf 43433863553039) (lf 117661569302606) (lf 43433863553039) (lf 43433863553039)) (lf 12685025453) (lf 5436465229) (lf 16980549875)) (node (lf 10671562903) (lf 9002857885867424759956) (lf 4353854988144777674774) (lf 3178789)) (node (lf 3394471143134332141588) (lf 139101174472885) (lf 778319) (lf 10200924184)) (node (lf 1400995) (lf 127008023044231) (lf 1941613) (lf 868387))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384611) (lf 5973352521) (lf 68727060930637)) (node (node (lf 87420906365067) (lf 13825294414) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 7583965261) (lf 16443416757)) (node (lf 10671546515) (lf 101167016493206) (lf 118211661586583) (lf 3326245)) (node (lf 103914386137229) (lf 139100905906333) (lf 6376054863) (lf 113259898847256))) (node (node (node (lf 10134610055) (lf 16912449582) (lf 10134610055) (lf 10134610055)) (lf 15503515783) (lf 58829979639883) (lf 7449960551)) (node (node (lf 114909770817679) (lf 131956025983066) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446953) (lf 47834460741651) (lf 2072819)) (node (lf 119307817394327) (lf 12416524441) (lf 119311441666201) (lf 3211591)) (node (lf 87971601793174) (lf 4722659250934043246624) (lf 860261) (lf 113260167282716))) (node (node (node (lf 2885804043) (lf 113262583201856) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 14027432139) (lf 132506990739632)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 11289920812058490978322) (lf 8043744303020015894674) (lf 16980484317)) (node (lf 50029859676187) (lf 12685107371) (lf 14698569883) (lf 3309941)) (node (lf 35736342732817) (lf 1663171) (lf 128108608643271) (lf 13087522846))) (node (node (node (lf 112710479093899) (lf 1876163) (lf 112710479093899) (lf 112710479093899)) (lf 1417261) (lf 4058707078016750108686) (lf 134706483716275)) (node (lf 954848893111279762) (lf 7852236853) (lf 14564368533) (lf 1056893)) (node (lf 102815008776331) (lf 68723839311917) (lf 121510733455517) (lf 117657408552976)) (node (lf 106113677861009) (lf 56630687948871) (lf 15638257865) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 12885426222) (lf 1597575) (lf 1597575)) (lf 1482921) (lf 5973286921) (lf 139104396091597)) (node (node (lf 113810124972175) (lf 119861129461846) (lf 113810124972175) (lf 113810124972175)) (lf 4058562945784431853582) (lf 7583965201) (lf 7986798679)) (node (lf 118208171532423) (lf 12349390998) (lf 118761685827734) (lf 3244331)) (node (lf 8117414157133615939732) (lf 4362592315) (lf 5973352481) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 113262180548666) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 113813212455051) (lf 7449927727)) (node (node (lf 6493974569610265067656) (lf 15436914790) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 63228026183699) (lf 1990843)) (node (lf 101715094446217) (lf 12953526453) (lf 977398781112287384) (lf 3277139)) (node (lf 1318945) (lf 106115288670369) (lf 1908965) (lf 15369207836))) (node (node (node (lf 10403029131) (lf 15369502784) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 14832771277) (lf 1990771)) (node (node (lf 12013756563) (lf 133057014022256) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 1744981) (lf 1056887)) (node (lf 32437673615371) (lf 12550824091) (lf 6241869909) (lf 3187075)) (node (lf 2214797329) (lf 696397) (lf 127558852821190) (lf 10604027934))) (node (node (node (lf 112711552868493) (lf 1597546) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 113813078204559) (lf 16309182643)) (node (lf 1237015) (lf 16443154611) (lf 9003002018649834406036) (lf 1056833)) (node (lf 120409073868939) (lf 106115557187757) (lf 139103053717661) (lf 9664544784)) (node (lf 864779649745617040) (lf 118211393167559) (lf 15638012073) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 14362001454) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 13490512009) (lf 1135039063399366860)) (node (node (lf 927820697673220230) (lf 14362165334) (lf 927820697673220230) (lf 927820697673220230)) (lf 35737416622125) (lf 114912858284177) (lf 16443449529)) (node (lf 1253401) (lf 35737953443865) (lf 5973401673) (lf 3309885)) (node (lf 1302559) (lf 4228341791) (lf 576512435524599840) (lf 138548666662936))) (node (node (node (lf 9740205152083657170950) (lf 15369453626) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046897705) (lf 981896882577490058) (lf 4722875450107926216784)) (node (node (lf 7674638256168252850312) (lf 16108003440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 118211795902611) (lf 68726792364093)) (node (lf 6789122479188201341064) (lf 12953526425) (lf 423388948615282714) (lf 3178857)) (node (lf 2214846493) (lf 106115489988768) (lf 65427989127267) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 133053792796736) (lf 13624270987) (lf 13624270987)) (lf 58827831877675) (lf 14832738445) (lf 531488535422451794)) (node (lf 1220629) (lf 8929061900174174208146) (lf 7852466261) (lf 974959)) (node (lf 102815008792731) (lf 35738222026805) (lf 68725718605853) (lf 86871082516496)) (node (lf 88521357631633) (lf 1679561) (lf 127008761233574) (lf 131951999451166))) (node (node (node (lf 1171471) (lf 16241942642) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 114363102445710) (lf 68727329415221)) (node (lf 10268893331) (lf 12685058197) (lf 4353854988144777773126) (lf 3326211)) (node (lf 8043618171440365453450) (lf 103916399599773) (lf 1135028616763637916) (lf 85772107743256)) (node (lf 417827) (lf 127008023109831) (lf 495455339820105770) (lf 1876131)))) (node (node (node (node (lf 2617368583) (lf 15435874350) (lf 2617368583) (lf 2617368583)) (lf 56628003266567) (lf 14564270217) (lf 7584211051)) (node (node (lf 2951695242168969052168) (lf 14630559834) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 35737416622097) (lf 1080978823360118984) (lf 16376332472)) (node (lf 3246879176145877778440) (lf 1515701) (lf 12691760790363645214744) (lf 3227973)) (node (lf 88521357582479) (lf 35738221944865) (lf 63229100089443) (lf 102265050841116))) (node (node (node (lf 900812294115631238) (lf 133053390143546) (lf 900812294115631238) (lf 900812294115631238)) (lf 11342766217) (lf 6241755211) (lf 132507057856721)) (node (node (lf 5570453523) (lf 16913309820) (lf 5570453523) (lf 5570453523)) (lf 1080969475564863632) (lf 120410953375891) (lf 576529479028670524)) (node (lf 7969822190145161576584) (lf 279256166205636634) (lf 121510733439131) (lf 3178861)) (node (lf 2214846481) (lf 614467) (lf 65427854647335) (lf 10603577374))) (node (node (node (lf 86321394720907) (lf 14362001475) (lf 86321394720907) (lf 86321394720907)) (lf 102815948431499) (lf 61028331806795) (lf 16443662563)) (node (lf 99516339626131) (lf 4094107701) (lf 16443416787) (lf 909375)) (node (lf 102814874558603) (lf 68723570860085) (lf 6241755165) (lf 105562780467216)) (node (lf 106113677910161) (lf 1876173) (lf 13282128667113555558440) (lf 12482723875))) (node (node (node (lf 25840603750411) (lf 119860592590926) (lf 25840603750411) (lf 25840603750411)) (lf 11879686285) (lf 5436465225) (lf 16443662549)) (node (lf 118208171548823) (lf 12416606375) (lf 4353854987594686316566) (lf 3195173)) (node (lf 3394471143134332141580) (lf 106115557073053) (lf 778271) (lf 102264782405656)) (node (lf 1466531) (lf 7896134315035445444742) (lf 68727060930667) (lf 1335402))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203a46ac5a90c15 0x1d7a46bc2a30552 0x235e46b875b0542 0x1204311857d08c1) (w 0x1884311888491b3 0x7cc0fc85c291b7 0x237620c83e283f3 0x237e23c841108e9)) (q (w 0x23864618625103d 0x2384310862f1045 0x238e03c828e91c3 0x11d2472c29f074d) (w 0x149c1f148e78926 0x23ae2bf859891d3 0x54441c48ed8382 0x123c3b648ef9146))) (q (q (w 0xc4c18548f19186 0x23d6013847691e7 0x11dc47bc44711b9 0xf8c217801a91f3) (w 0xf8a47dc3ef07f2 0xf8a47ec493092e 0xf9427b48ff885e 0x1c7c3a587409203)) (q (w 0xe9a305c3d10c16 0x15543da49038542 0xd6c3da4905914e 0x123c0e78598920f) (w 0x242e1ca880e9213 0x223a486c1030a1d 0xa22487c5790af6 0x154044804d0582)))) (q (q (q (w 0x23e647c84789223 0x244600989110431 0x244e2bc857f0f99 0x203248ac259051d) (w 0x1c4248bc391071e 0x81416386fd0e9e 0x1c4608881ac858f 0xe8248cc42f08e1)) (q (w 0xa84146491b86ba 0x192c2288646923b 0x24860118040923f 0x248e20884190a1d) (w 0x191a492c35d0745 0x14a435149278bc2 0x24ae1c983a49253 0x1efc40b80ff034d))) (q (q (w 0x24be07e81a6925b 0x24c643087f10035 0x1f0a499c38f0749 0x15fc2cb49358dde) (w 0x5740b0801a926f 0x24ee37788289273 0x6a49ec6ef1095 0x6a3fac8650fea)) (q (w 0x6a49fc80b10f6 0x6a4a0c8450fca 0xe2a3f0c82d0fc2 0xfdc238494384fa) (w 0x23a629188e8928b 0x251e3fa809110fd 0x1fc443e80910035 0x25262be857b10c2))))) (q (q (q (q (w 0x205a4a5c57b1091 0x440b9494d8af6 0x1624424417382ea 0x1fdc00d41758f86) (w 0x5a400d47f787c6 0x15e4450494f82ca 0x254e2bc88aa92a3 0x4da4aac2c3067d)) (q (w 0xf8a4abc32301fa 0x14a434f49598ad2 0x2576120821892b7 0x81438987510dfd) (w 0x258604881a892bf 0x1fc410c496382ce 0x1c6c1e847f19126 0x22fc405821892cb))) (q (q (w 0x81437c87069017 0xf4417087250df3 0x1c1e07a81a685c3 0x19f434f496782c6) (w 0x16cc340895c92d3 0x25760fd869f0d46 0x1fd24abc1dd12ad 0x15ec418496b8af2)) (q (w 0x25be25f850a92db 0xc424b8c0911281 0x19124b9c1fb03fe 0x25c442349758c1e) (w 0xf141e4851092e3 0x2124346885692ef 0x25ee0b281a692f3 0x11da4bec57b0b2d)))) (q (q (q (w 0x12b429b497f87ee 0x260e33e869a9303 0x261644c85e11129 0xeda4c3c0f90279) (w 0x6240754989855a 0x2520c4c2f709d6 0x11dc238898b80ae 0x263e1e28402931b)) (q (w 0x20320c4c0c10311 0x1f021cbc7bf072e 0xe5e1cb8399072a 0x264640a858b0f7d) (w 0x264e3e9862d0f91 0x265646284ad1145 0x265e1ae835b0f71 0x266641c835b0f61))) (q (q (w 0x266e3db835b107d 0x1efa4cec631108d 0x203a4cfc7c30722 0x267e4cf83930732) (w 0x26861e283cb0bad 0xc624d1c393074d 0x204c00d495f92be 0x25cc00d49a58fba)) (q (w 0x1fb400d497392ee 0x15fc3e547ed90ba 0x15fc3e949a78af6 0x1f642cf87d49353) (w 0x1f424d6c57f1357 0x15fc3de49af8afe 0x26ce1cc82909363 0x26d62b883870325)))))) (q (q (q (q (q (w 0x142a4dbc6130c89 0x26ee29189b9896e 0xb5a114c1fb0451 0x226a4dec2ef0cc6) (w 0x1ec24dfc68f0d16 0x270641c87d3028a 0x270e2d785b30d39 0x271607b82d10615)) (q (w 0x271e20c841d0c95 0x2726464862b1045 0x2724312861f1041 0xf641ee84a29393) (w 0x27361fd84769397 0x273e1b182590681 0x3fc4e8c1d5034d 0x275612182b893a7))) (q (q (w 0x1b4c2b083690d79 0x27662ff86b893af 0x108a4edc153034d 0xa8c31d44238496) (w 0x42400d49dd891e 0x16c430e49df821e 0x278e1b186be93c3 0x1bc24f2c2590525)) (q (w 0x81400386fd0e9e 0x27a614a829093cf 0xa3a4f5c41f007d 0x27b637086dd053e) (w 0x15844f7c3630d79 0x1bcc378800693e3 0x1bce208898e8de3 0x11da4f9c5ff0d7d)))) (q (q (q (w 0x1b841a049f5805e 0x11e4379847493ef 0x27e614a83a48de7 0x17ea4fdc295074d) (w 0xe2c1d949fd8b3e 0x83c500c2b313ff 0x15f44464a03841a 0x15e42be887e940b)) (q (w 0x282624a83e2940f 0x21f2505c0930355 0x15fc3e44a0d8af6 0xd6c1d14a0f8afa) (w 0x284e03b828e9423 0x28322b2c56512b1 0x15fc3e349598afa 0x1efa4d8c9b10036))) (q (q (w 0x15fc3ea4a0d8afe 0x285e2be87ec942b 0xd0250cc4df0991 0x178c3224a1b86aa) (w 0x1b8436e828e943b 0x28861aa83a4943f 0x251a511c57d105d 0x281c22e80930af2)) (q (w 0x28962bc8832928f 0x2292513c5791145 0x1d3c3964a298af2 0x1d3c395472d8e36) (w 0xf44214871b0e57 0x1c6e04989a48853 0x1dc2515c2950c75 0xa84516c823053e))))) (q (q (q (q (w 0x28b646b8a2c945f 0xa32518c36313e5 0x139c0764a3384b2 0x212a076c0d505e6) (w 0x1f0c4a085850866 0x144251ac1110216 0x6c0d684bf08de 0x1f0c2198a35129e)) (q (w 0x15f42bf884b108e 0x252c3f288450af2 0x28de0148476946b 0x143c28884db11ee) (w 0x28d4016894b0062 0x6b251cc84f108a 0x160c3e1884b0a8a 0x28e44234a3b8b16))) (q (q (w 0xb401885111476 0x11e44a58a350052 0x6b251ac0310052 0x160c3e1884b0a8e) (w 0x144451a88470b16 0x252c014802d0062 0x28e62ff863a946b 0x20a251dc6b11051)) (q (w 0x203c358885313ca 0x1b744a781ad00ee 0x86c3f288450dc2 0x28d64a58111146a) (w 0x28f6114823d0615 0x212a51fc3f708f1 0x28d651a8a418af2 0x28d651a857f0f85)))) (q (q (q (w 0x1442521c3630f41 0xf8a522c02d0062 0x248c2858a4789c6 0x15f44234923889e) (w 0x292e1f784709493 0x25c6423809312e1 0x6b2526c4130a15 0x152421b4a4f82ca)) (q (w 0xc42528c059108a 0x28d42168177019e 0x152421c4a5380b2 0x1644228a5114a6) (w 0x294e1fc851094a3 0x15140ac893902ea 0x211a49cc7e5108a 0x56449c87c30b16))) (q (q (w 0x5ac3e149399482 0x211442384390b16 0x294c4a04a5580b2 0x15140b5816d02ea) (w 0x23ec23b417580b2 0x111c42487c302c6 0x10dc2c0858507ba 0x294452a81751096)) (q (w 0x1f9442788451272 0x6b43e1417580b2 0xc420bac1750afe 0x27f442848fb8586) (w 0x1f0c25f89709273 0x29462bc857f1096 0x1174237894b0a22 0x1ae20baca4902ea))))))) (q (q (q (q (q (q (w 0x9644144a498bfa 0x1f0c4b8847894ab 0x15f42bf84bf108e 0x29040ba894b0a22) (w 0x295e26e83e29483 0x1a6c35182f50d11 0xb0410682be94b3 0x7c4099830e857f)) (q (w 0x28d427183e30ad6 0x69c285808f07de 0x253c42781ad14a2 0x1f942bf87c307f2) (w 0x211c2bc884b108a 0x152c4a58a410afa 0xfe44a781ad14a2 0x15fc42588470f86))) (q (q (w 0x29044a585790afa 0x5d63f2884502ea 0x5d42bf81110f85 0xb06216847282eb) (w 0x1a6c34f824b0be1 0x253e12386a28fcb 0x18da51ac6d30d7d 0x5d44a54a418bfe)) (q (w 0x252e11e822882eb 0x33c51eca3d0621 0x296e08381a714a3 0x1dee3c2877b0035) (w 0x29761dc82f1076d 0x2962103c2070035 0x6a252fc69b0b66 0xb4c1884a61810e)))) (q (q (q (w 0x2996151829094c7 0x299e1dc827d0769 0x221a2d0c5ad0b41 0x15f440a4a698afa) (w 0x1b9c377885894d7 0x29be20983fe94db 0x15d62ba83dd0aed 0x24322bbc48f0b31)) (q (w 0xd6c499490d91d2 0x1a6c125869e94e3 0x2936526851094e7 0xc2a53ac54d0b29) (w 0x1b9c3714a778596 0x106c20885d494f3 0x187622a861c94f7 0x13ba53ec6ed0dc5))) (q (q (w 0x191a53fc5070a0a 0x12042314a818566 0x17fc2fa4a838c46 0x105c0204a858c3e) (w 0x2a1e1248025804a 0xed2544c5e10c95 0x54429c4a8b83c6 0x1914140861c951b)) (q (w 0x109c2fd4a8f8c96 0x191c30983e29523 0x120c2cc4a93938e 0x2a5e1fb8510952b) (w 0x263254cc5530a71 0x11d254dc4770052 0x1b8a54ec05900a6 0x23c23b4a9f8c62))))) (q (q (q (q (w 0x23c0ed81aa9543 0x176c24586369547 0x2a9e2408636954b 0x2aa604381db0345) (w 0x2aae03d848308c5 0x1e74556c5550b29 0x5543ce4aaf9032 0x2ac60dd81c50f7e)) (q (w 0x2ace11285e50ba1 0x170255ac5530b29 0x8ec1144ab78bb2 0x2aee1c183b49573) (w 0x13f255ec1bb0ef9 0x15842ca4abf87ce 0x2b0e31686e29583 0x2b161118327061d))) (q (q (w 0xf42563c3711515 0x4a405747258e4a 0x2b2e04881ac9593 0x1a6a566c47b0b2d) (w 0xf9c2304acf8c7e 0x2b4e23d863695a3 0x2b56284802f0a15 0x11c256bc1d10b29)) (q (w 0x164256cc4750056 0xcac34f4adb88f6 0xfe4013847895bb 0xbc23c4adf94a6) (w 0x2b8e15983b295c3 0x2b9656a84010a11 0x2b9e3ad808f0f7d 0x100e2388ad90805)))) (q (q (q (w 0x2ba6018802f061d 0x1652575c68f0dc5 0xb41144aed8a26 0x13f2577c3090616) (w 0x1bac5534af181e6 0x2bce1f384f6954f 0xc3a57ac5790a69 0x146456b4af78486)) (q (w 0xc2257cc77d101e 0x12042c84afb8642 0x2bfe066830a95fb 0x17a42e8823d0d45) (w 0x2c0e11285d09603 0x1c7c1e84b058bd2 0x174401883fe8e3f 0xfec2eb4b078b9e))) (q (q (w 0x2c2e2f0869a9613 0x165a586c55315e9 0x2af43df4b0f8aa6 0x6c4ef80f9157b) (w 0xd0a588c8130fba 0xc944074b1382a2 0x2c5e47086e2962b 0x1a8c58cc2410be1)) (q (w 0x1c8e39183d09637 0x2b9e0e081d315cd 0x6ac0a9808b0035 0x1e743ad815513be) (w 0x72c0e9892d0f7e 0x204c3ee81af0382 0x1ba437147dd89e2 0x2c7655b864493bf)))))) (q (q (q (q (q (w 0x1d6a396c72d07a1 0x7040df880f056e 0x2c86295869e963f 0x1702591cab70d35) (w 0x52429c4b2587ce 0x2ca60e08594964f 0x2ad2595c111133d 0x15342cb4b2d8376)) (q (w 0x2cc61fb8508965f 0x1912599c3e511b1 0x14c0d54b358bc2 0x2ce61f28464966f) (w 0x248259dc3250d3d 0x8042d04921847e 0xb5e0ff82d68b43 0x1a22263c3c9098d))) (q (q (w 0x8042d146898b66 0xffe1e283fe8b47 0x982265c3c90995 0x7f4131426183fa) (w 0x13161e484c484c7 0x1332264c3c90991 0xf1420044cd8792 0x9960fe82648803)) (q (w 0x186a21bc3c7086d 0xf1c21a461b8b62 0x10e61e38438886b 0x17c247bc3c711ed) (w 0x16c430b45f18b5e 0x18662d886188c2f 0x28b24dec1ff1379 0x251c4894a2d8736)))) (q (q (q (w 0x1c6e048871a928f 0x29ba50cc3c91431 0xe6c5954a6f878a 0x23b637788ec9657) (w 0x972215c3bf0855 0x169c2ef425d83ea 0x19ee2d5867a8bbf 0x18322d5c5ab0cf1)) (q (w 0x16a4304460d8b52 0x12c61e084b08c13 0xfb2110c1f30441 0xef41f543ed877a) (w 0x19e64a489a687d7 0x26d24a4c0f91375 0x40456249b580e2 0x2a662bc8a989377))) (q (q (w 0x246a484c6eb1211 0x1bac2bb491b871e 0xb1e0fb82c6958b 0x13f2491c9771245) (w 0x1bbc2ca4b3d8af6 0x2d062be8598967f 0x2ad25a1c58b1529 0x1bac31b4b458af2)) (q (w 0x2d263108636968f 0x1a5a5c5790a6d 0x1bdc00346f58dea 0x1bde37e8204800f) (w 0x81237ec6ff0409 0x1c0c10246ff8e02 0x81638282048e03 0xf42381c71d07a1))))) (q (q (q (q (w 0x1d3434843d18e42 0x1c163a787088d23 0x1bf2384c74f0e19 0x1d4438146fd8ea2) (w 0x1bfe3a586fe8e07 0x1c02386c74b0e3d 0x1d141e847018e8a 0x1bee39a86fa87a3)) (q (w 0x1bd238ec7350e51 0x1cd439146f58e6a 0x1e38c80068e3f 0x6a0fdc1fb0035) (w 0x80400d420b8416 0x7f60fe801a8403 0x6a0ffc1ff0035 0x1f9c00d42098412))) (q (q (w 0x1c863de801a8e33 0x6a391c7fb0035 0x200c00d4729900e 0x1d163cd801a8e6b) (w 0x6a3a5c7ff0035 0x3410c401b8eb2 0x4e0098218801b 0x86200bc0170431)) (q (w 0xf2c2d042198fd2 0x168e2d685a28e9b 0x1c62100c3cb0401 0x219c10c47198776) (w 0x1c863e387208433 0x1ca2391c86b0e45 0x21cc39a472990ee 0x1d163d287448e6b)))) (q (q (q (w 0x6a3a5c86f0e95 0x1ba448d401b8ec6 0x1d461ca89ce8e9f 0x2a323acc57d1505) (w 0x6fc5a147638b0a 0x1e963738b448f37 0x11c23dec5811301 0x109c56847e787ca)) (q (w 0x8c11447e98c4e 0x1ffe01483108ff7 0x200e009800d03fd 0x2084403c6270dc5) (w 0x260621385349237 0xebe1d784550c91 0x273e00580cd1479 0x14ea541c35d1265))) (q (q (w 0x10b42014a8d884e 0x2d0e2138a8495a3 0x1b8a5a6c6290dc5 0x15c21b4b4f9392) (w 0x11825a8c47708e2 0xa044f04b5387ca 0x208a5aac6450c96 0x1be25abc821150a)) (q (w 0x2d344104b5986ce 0x2d7633f8b0a96b7 0x5540d4804d0319 0x2d861bf83b696bf) (w 0x3a25b1c0cd098d 0x6340c880c105ee 0x89c1874b65834e 0x28ae51583b896cf)))))))) (q (q (q (q (q (q (q (w 0x26925b4c35d0749 0x4c5b5c017001a 0xccc19682ad16db 0x2dbe40e83b5076e) (w 0xc2a5b8c00b02ed 0x2a3a5b9c2d5020e 0xb0c4794b758bc2 0x17844fc864a91e7)) (q (w 0x42c08989a493f3 0x2de611d830896ef 0x14425bdc6ad1031 0xd541db4b7d87fa) (w 0xcd45b64b7f852a 0x19225c0c81d065e 0x2c525c1c6bf0bfa 0x189c5924b85922e))) (q (q (w 0x244c78476964b 0x100c21b8b8780ae 0x2e2e31186369713 0x26925c6c5fd0c6d) (w 0x6a25c7c10d020e 0x188c3714b918e36 0x2e5638f873a9727 0x1826304871f0e85)) (q (w 0x2692579c4ad15e5 0x22c0d54b9780ae 0x2e6e2cf85f49733 0xc4c1d34b9d8bfa) (w 0x2e8608681aa973f 0x1186314842708c1 0x9f45b5c37b16d5 0x20741dc83b50562)))) (q (q (q (w 0xab41598b6a9747 0x2dae40e83b9076a 0x2e9603b80ef0355 0xee41da827d0579) (w 0x11945d284fc974f 0x5a40b289a4974b 0x2eae32183b89753 0x205c5d6c68d0dc5)) (q (w 0x2ec633a869e975f 0x2da25d9c3030a15 0x1a8a5b4c80f11ae 0x155c29b4bb5864a) (w 0x34c4e74bb7828e 0x2a2a5ddc4cb1773 0x2efe1b88bbd8646 0x6540c880c301d1))) (q (q (w 0x2f0e01585109783 0x2f162fa826d0c19 0x2cfa5b6c81d16d9 0x120c2c94bc78396) (w 0x1cb639684b09793 0x16425e5cafd1045 0x117e371853508be 0x2f362ec821b0ba1)) (q (w 0x117a5e7c4271735 0x3fc285445f895a 0x15bc2b883e297a3 0x2f4e25285348adf) (w 0x1df25eac2af16d9 0x3342654bd78fba 0x203a5ecc50f0a12 0x173a3eec7dd16de))))) (q (q (q (q (w 0xeda5b7c3f30bc6 0x1e741c18bdb856e 0x73c0e2880f0eb6 0x2f5a5eec1af03a2) (w 0xfcc2e74bd783a2 0x2f861968b6c97bf 0x191205ec0bd0961 0x191a258c4150822)) (q (w 0x14d25f1c6490836 0xf443978a99017a 0x204440d86b90c0a 0xadc32540bd884e) (w 0x1cbe082850e8c0b 0x209a5f2c1af0b31 0x1ccc2b14be78d52 0x5844d245638e1a))) (q (q (w 0x2fa61bd80128e67 0x2c4408781031579 0x2c460898b7c957b 0x2df6222843f0be9) (w 0x1f7239ec6f90e79 0xec12747dd835e 0x12040dd88ea849f 0x175c20a85d097d7)) (q (w 0x2fbe240859897db 0x143a5f8c3130745 0x36c06a4bf387fa 0x2fde067830a97eb) (w 0x5024aac14312a9 0x5061da813f0312 0x6261ec83f317b1 0x2fe61eb85e316a9)))) (q (q (q (w 0x2afe40f80ef157d 0x118a5fdc2d30611 0x15842cb4bfd884e 0x30060ac879c97ff) (w 0x300e2b5856707c5 0xcdc602c2b70771 0x714407875b0efa 0x301e0d781cb0392)) (q (w 0x2fca4fccacd13f1 0x1a2c3714c09821e 0x2ea2606c81f1817 0x165a29fc53f1622) (w 0x30464118c0f8902 0x1df404381cf0eb5 0x69c49681a9157a 0x304e0d788170f7e))) (q (q (w 0x2b0e40f868b1585 0xeca5cacb950bbd 0x14042a54c15864a 0xf742258c1794b2) (w 0x2fe43228b55160e 0x30662d185e10b9e 0x128402b83dd182d 0x69c0d680a7012e)) (q (w 0x30642088b070222 0x17442e780311752 0x168c22e881d0bc2 0x75c5b44c179026) (w 0x1e740ac81a703b2 0x1a3440b811117fe 0x305c41184810dc6 0x209c4108629104a)))))) (q (q (q (q (q (w 0x1df25b4c6b1101a 0x3d460bc8170a32 0x9c04389a50212 0x2d9260dc1a70352) (w 0x2d7c496854b09c2 0x25c1f38425009a 0x1dc013846508c6 0x11740d381a91836)) (q (w 0x3032496c7bf02b2 0x1efc40c882516d2 0x2afa5b2c8210c52 0x304c60c81a70d1a) (w 0x208c603879d02b2 0x207423d858f0902 0x204c0d787bf08ba 0x1dc232458f904a))) (q (q (w 0x173c0ac83e50352 0x6bc60385e10f3a 0x2ea403b81a8957f 0x173c1f2803108ca) (w 0x17fc31b85d90ba2 0x6bc3148abf1046 0xf9c5d24abf8f7e 0x1efc0ac892d1826)) (q (w 0x301c5a7492d835e 0x207c345892d0f3a 0x209c5b2858f157e 0x204c2d18819104a) (w 0xb5a2c7c8210c52 0x24b6188830f05d2 0x206255fc10d044e 0x163e2c78b658d52)))) (q (q (q (w 0x11ec2408b751045 0x14fc6094b69903a 0x2d6c3468817165e 0x18a460687bf16d2) (w 0x1494287453f9042 0x205c0888b2f87e6 0x1a7a5d2c6e30d1a 0x2e946064c1b8a26)) (q (w 0x18a42c7853f0aca 0x209440e88131042 0x2ce229fc8190f7e 0x163e0d6850f00ee) (w 0x128247bc4db11ed 0x191c322824317aa 0x2e962f583e29673 0x2f56292852107c5))) (q (q (w 0x173a60ec51311d9 0x179c5ef4c1f8bce 0x30860898bf297bf 0x308e2e78413160d) (w 0x3096296852b07c5 0x309e18582ef0d11 0x3cc3be832b0d3a 0xcdc1dc4c2981de)) (q (w 0x30b62748a589857 0x2372617c5e11616 0x296246ec4e3089e 0x2962618c3d90bd6) (w 0x1e742b38c030bce 0x165c40e8813036e 0x1a2434f4c338a9a 0x30de19b86a2986b))))) (q (q (q (q (w 0x1a8c2e884b31765 0x17846188a59160e 0x103411a8b949767 0x15642ae86370c76) (w 0x204440d85970b32 0x8d641384810b6a 0x1a8c28785cb061d 0x30ee1958c39820a)) (q (w 0x205c11a81bb0efa 0x2ecc41186e30d1a 0x2094409881d08ba 0x204c5d988230bfe) (w 0x209c314845d103a 0x30640ae8732846b 0x15842cc879d08f6 0x209c22e881d0b2a))) (q (q (w 0x168c2f085cf07fa 0x14a43be81bb1026 0x144c22e85e11846 0x208440985a3046a) (w 0x203c19b8a2a8e67 0x6bc0dd81c10efa 0x12042ff85990902 0x8d428987331046)) (q (w 0x208431488130b46 0x20644128c0d104e 0x8d641086290a7e 0x174e28783030ba5) (w 0x8d640c86a90469 0x1cce342831f0d39 0x20946068b691865 0x1642515c8210c52)))) (q (q (q (w 0x3034289854d16d2 0x208431488251456 0x174e2e986a29457 0x207c5ea85e707e6) (w 0x1b8c346868b102e 0x8d451585650ad2 0x204c41085a30c52 0x14fc40c8825103a)) (q (w 0x14fe03b80b2846b 0x14cc2b2cb330a11 0xb441884533894a 0x137c2e5850c8ad3) (w 0x414351869f061e 0xc7c34f450d8656 0x1a22599c6871457 0xca43514b6985f2))) (q (q (w 0x4fa60cc5e91767 0x9dc15c4c338076 0x17c41078688987b 0x29062408a40987f) (w 0x1a2c40f85e11046 0x18a441285d916b6 0x2ce46084c419042 0x1df440781d11492)) (q (w 0x19d4343832b064a 0x1a6c35183d907ba 0x154c22e881d14b2 0x29264138c41046a) (w 0x2ce61c2838716d9 0x120441086291719 0x42c4de4c419046 0x2f642e5830f0612))))))) (q (q (q (q (q (q (w 0x1aac36686830d2a 0x15543ce8b391882 0x205c2ec85310a9a 0x207c2f485e10d1a) (w 0x14d2620c8250d16 0x208c62085390a66 0x1a2c40b881f0bc2 0x109c4128b5b0d1a)) (q (w 0x14ce52482351042 0x19142e7847b16a5 0x34406389b496a7 0x1744181850b0996) (w 0x30645b6818907c6 0x205c40f86830d0a 0x1a34345869b0d46 0x20742aa879d16b6))) (q (q (w 0x168c11a8531104a 0x31062998a491026 0x30645b6861516a5 0x1a6c34183e30d0a) (w 0x7446088813103a 0xcac192877d101e 0x2d6c34688170312 0x168c41285310d46)) (q (w 0x208421386291026 0x31042998a49046a 0x20843148825181a 0x1d6c24d86048a67) (w 0x1e940e881cf101e 0x17845ea85290efa 0x2e4c22f8823102e 0x144c412881d1026)))) (q (q (q (w 0x117e11a85530a66 0x144c524c5e11795 0x2d4e29982350aa6 0x203c0e88513167d) (w 0x1d6c294877d0c0a 0x11ec24084831046 0x205c5a98bcb8b22 0x8d42a9845f0d1a)) (q (w 0x117e2998513104a 0x1e7459c8b8d0d99 0x120457e854d0aaa 0x1a4c2f085e91046) (w 0x209c28982350bb2 0x2d4e29986d708be 0x6543df815301d1 0x1c40d781bb0322))) (q (q (w 0x2c145b68b391682 0x15543ce87330efa 0x20745ea85130a9a 0x164429485211026) (w 0x2e3634688170a26 0x11ec24089751045 0x8d45a985a3171a 0x205c5ea845f104e)) (q (w 0x207429988250d1a 0x11ec32542359026 0x8d611a8b5a88bf 0x2b0a299c68b15e5) (w 0x28aa11ac825046a 0xabc3ad49758d02 0x2b0e23d84830c92 0x2bce40b868f103d))))) (q (q (q (q (w 0x2d1a524ca49103d 0x2d4e2408b478bfe 0x2db43098ac30b21 0xc2a561c673059a) (w 0x2b0c3378b8d8a06 0x29242da85a10a26 0x8d440e881317aa 0x208c2f686930d32)) (q (w 0x144c2a985d916a6 0x2bca524c6d71042 0x2d4c4118a490bc2 0x292641086d70bb2) (w 0x1d6c3028ad7101d 0x11ec24084831046 0x154c5e54ac38b22 0xabc3264ad78a26))) (q (q (w 0x292456b4af38c26 0x2f2e2a98afc95af 0x744606c35d13f1 0xc94195880f0efa) (w 0x1abc32f880d0d3a 0x10645fc4c11846a 0x308c2a98c109883 0x29242898bcb1046)) (q (w 0x2b5c40b868f103e 0x1a9c409845d104e 0x54454c4a49846a 0x11744098ae495af) (w 0x17842f5855317a6 0x109c36b8a411046 0x2762520c5d91042 0x184c5b64bcb8aa6)))) (q (q (q (w 0x2d5432283391823 0x1644561847b0efa 0x2f2561c8270aa6 0x8d4327851d0a36) (w 0xcac3be40bd8aa6 0x1a042788ac3017a 0x19d45e588230d46 0x20844138a410d36)) (q (w 0x17fc5c540bd846a 0x17642f088230902 0x2be2520c68f103e 0x154c351832b064a) (w 0x209c05e88171482 0x8d452486a71042 0x29060808b66817b 0x2d6c11a80bd16f5))) (q (q (w 0x8d61b783b2817b 0x6a23f3c4250fcd 0x2692524c08f03ae 0x89c54b830b01a6) (w 0xfdc48c85d716ee 0x1e7248cc68b103e 0x7143df8c1302ae 0x209c35987a50376)) (q (w 0x17c2561c4f11032 0x2b0c3be4af9848e 0x20945d785130a52 0x27242f0881e9587) (w 0x304a5adc8210c4e 0x6ec0e287bf1802 0x14a43be859516cf 0x2e8a5bbc51309e2)))))) (q (q (q (q (q (w 0x203c3ce875b16be 0x73c27184e70f7e 0x14bc0dd81d1038a 0x2d3a5afc1af0efa) (w 0xf8c5688b7b8bc2 0x20744098b5f0a56 0x107434c80bd102a 0x144c2c8847b0b2a)) (q (w 0x2b0c5bb88170d1a 0x173a561c82516b6 0x2af40d54ad187ee 0x304c3ad8ab1011e) (w 0x6bc0dd81cf0f7e 0x14a43be87a51563 0x20545d7851309e2 0x23c0d44abd817a))) (q (q (w 0x1efc3ce875b02b2 0x6bc0dd81c5039e 0x1a745b483b496ef 0x11d4573880f066e) (w 0x14b429583e3085a 0x20744098b770efa 0x2f440a8b8b835e 0x20642c8847b0b2a)) (q (w 0x144c4128827157a 0x12e0258428957b 0x1efa214c4ad09ed 0x152c1ee8ba91852) (w 0x19145478b550896 0x2e2c5764ba3903a 0x144c1f284291032 0x20545688817104a)))) (q (q (q (w 0x204c2d185cf017a 0x1b5c4108627103e 0x73c3be4b8b957a 0xf8c3ad852b1753) (w 0x2bb45c584910932 0x189c4e4881f1882 0x204c5618821157a 0x2af605e8815103a)) (q (w 0x2b0e23884130805 0x1a2c40f85a315a1 0x2ac25c5c813104a 0x1df42ca8ab189e2) (w 0x300605e88150a52 0x183c6124c138a26 0x27245ee86450efa 0x144c40e88130b2a))) (q (q (w 0x1a343718adb16b6 0x144c4128c13102e 0x168c2eb4abd957a 0x137c34f830317bb) (w 0x2cc41fb8bd90a1e 0x1a343458817103e 0x1702609c8251026 0xf9440f8c438b3e)) (q (w 0x143a622c471128a 0x1f9247ac3f911ea 0x207a623c3d90d06 0x168c5ad862715a2) (w 0x204c3718c499042 0x313605e88151897 0xf8a627c08908f1 0xfdc3974c5189be))))) (q (q (q (q (w 0x23404489a498a7 0x20546098c4c98ab 0x313655e8531017a 0x10aa624c8131891) (w 0x8a2215c9650e56 0x19ea395c5ed0bc2 0xb7632b865d05ba 0x203c61b83371755)) (q (w 0x6bc0e781d30efa 0x11ec24c875b0b2e 0x1df428c84f68caf 0x207c2e783e50656) (w 0x168c5ad86270d46 0x205c25686e31042 0x204c2988c13189a 0x2af441280bd102a))) (q (q (w 0x11c45b38acc9757 0x269408284330efa 0xfdc61084bf0a1e 0x1a2c40b881f1662) (w 0x30de05e88150d1a 0x2d9c2168acd1889 0x2b443be83e30bb2 0x168c6248c5317be)) (q (w 0x205c59884b31042 0x209461b881d1026 0x1a8a5b3c0bd102a 0x2dee5bd8c498656) (w 0x315e28c8c4d8efa 0x315c2ca8b771899 0x2d9c61b80bd102a 0x2eac40c8abd104a)))) (q (q (q (w 0x208461b880696cf 0x7242cb4b77904a 0x2ddc40f4c37891e 0x2af45d58b671032) (w 0x23d45cb8476957b 0xbf25b3c3f7128a 0x201c40f4b7781be 0x2d9c066850e900f)) (q (w 0x2f625b3cb3107ee 0x2a5a5cbc3d907de 0x26942598bab8216 0x10b4219802907c6) (w 0x2d9c4a28477083a 0x31361fb881d1026 0x1c9a06ec0dd01a9 0xdf45b647278e06))) (q (q (w 0xa9c37c4c578702 0x3d45c84c59854a 0x316e114830e9723 0xc9462ec1e50769) (w 0xd741b1880f0f3a 0x317e1aa86af101a 0x1afa630c3250769 0x1d1c2d54c5f98be)) (q (w 0x17fc62f45ab8e3e 0x123c3ad88231042 0x208c55e88270b22 0x291e2248a4698c7) (w 0x318e55e86a718c5 0x314c2cb8ab10ef9 0x1d6a632cb6708f6 0x18dc62fc48f18be))))))))) (q (q (q (q (q (q (q (q (w 0x17fc19586a30bb2 0x205c28c877d1042 0x144c41189c918ca 0x319641380bd102a) (w 0xed4187827d12b9 0x203c082832b1856 0x6bc5588bd70efa 0x319c62f859698cf)) (q (w 0x2f440a868f102e 0x208c5a788210bfe 0x319440f88270a26 0xb9c26b85aa98bf) (w 0x16ae085850a85cf 0xb9c35c4c658982 0x317c55e42e78d7e 0x317e55e86a718c6))) (q (q (w 0x2514631c44b0c89 0x2c52633c4910bc2 0x2c563be8b5f03a2 0x1914582828116d9) (w 0x124448f86810cbe 0x14ac19583e30d3a 0x204c6208595162a 0x1a3c40f85e1103a)) (q (w 0x2f440a8c01102e 0x2d5258acc5f157a 0x73c1ee875b0932 0x2daa5afc77d0a5e) (w 0x244573880f1702 0xa0422587bf08ea 0x124448f8645163e 0x1e745af852b07c6)))) (q (q (q (w 0x31042ca81af180e 0x2f440a881d1026 0x2b9e62f85e11802 0x282248dc91b103d) (w 0x2b9c48d4a098922 0x19945684ae7962a 0x2c562f08b0b1662 0x142c34f83010ce5)) (q (w 0x2d5258fc4b50cfe 0x2d7e1f184950bd6 0x2db25b5c4951495 0xdec1bf8c2b0566) (w 0x2f5c3ee879d101e 0x142a3eec1af180e 0x1f743be4bd78982 0x205462f85951562))) (q (q (w 0x12444db47dd817a 0x30644ba8b5f16da 0x1a3c40f85e116ba 0x30424dbc81d1026) (w 0x192c5aa86810486 0x178458586a30c8a 0x205c4db8821100e 0x2b6c05e8815136f)) (q (w 0x317c55e8ae70fba 0x2fc2f983428fbb 0x1344203872d05ce 0x54429b85390b2e) (w 0x2443ad87bf037e 0x1ab423a88190112 0x20345af842f0876 0x31943578b1f134a))))) (q (q (q (q (w 0x193c408881b103a 0x2c5440985a109e2 0x144c47a88271042 0x2d7a558c0bd102a) (w 0x16845588491163e 0x205440e8813162a 0x144c4db8513017a 0x144c32b80bd102a)) (q (w 0x2f440a8abd0fba 0x90c32545a198be 0x2af435385a08caf 0x11e402c81a88b43) (w 0x26de6318b548fbb 0x2d52558c0fd0615 0xf5c3568b51082a 0x112452b4abd892a))) (q (q (w 0x2b6e1558be094af 0x3132573c2c30cb9 0x2b442eb85d915a6 0x2a940254ad387ee) (w 0x206c2cf8b570bee 0x17fc4e480bd1022 0x2052025c8211046 0x207c5d780bd15a6)) (q (w 0x208c4e485ff0096 0x2064410855d0ab2 0x2b42025c5a10aa6 0x1a2c40f8ad38bc2) (w 0x17042ec8b54962b 0x11dc23a83e5085a 0x1444237854a963f 0x12c58a8c4a96af)))) (q (q (q (w 0x209440988270b46 0x12e40b80bd102a 0x312258acbad1049 0x3cc614877d0a56) (w 0x207c2e783e5167a 0x208458a862716b6 0x209434688130b46 0x2d6c6244b158096)) (q (w 0x144c28c877d175a 0x12e412804b162a 0x1c6c08484bf16ad 0x2d3a58ac1590e22) (w 0x11b45d14b3d8d1a 0x13dc07784a5035a 0x1784412868d09fa 0x17842e783fb07ca))) (q (q (w 0x56459e88130b46 0x12c3df8b15102e 0x20542a685610f3a 0x154c4128819017a) (w 0x208440388270b42 0x1efc58a88170d1a 0x15342b0879d0096 0x209440c80bd102a)) (q (w 0x13f641385a10aa6 0x1df40ea8b91034d 0x2c5440b84fd0a32 0x56405e88150a9a) (w 0x154c40c804b0f7e 0x168441385610f3a 0x13f61138b088097 0x2c2611383fb0ba9)))))) (q (q (q (q (q (w 0x154c40c86ad0095 0x2462025c5a1104e 0x2ce42d186cd08a2 0x2f5434c86930bd2) (w 0x1a2c40f8c131716 0x2466412881d1026 0x2cc258ac4db0995 0x2ce61fb850f019a)) (q (w 0x15543ce8919169d 0x205440b85a10a9a 0x2cf60258819017a 0x204c59e85a315a5) (w 0x2cf640b80bd102a 0x2d6e06880c9152d 0x205c48c8b3d1235 0x12c40c85550f3a))) (q (q (w 0x2f440a85a10a9a 0x2466181869e817b 0x2d3c2f089010b9d 0x206425688130b46) (w 0x201c05e88250d1a 0x209405e868d1042 0x17a419c86a2900f 0x20842cf82dc9203)) (q (w 0x1df43a38b7b103e 0x144c28b85190e3e 0x2f434684ad100e 0x206c40c85510a9e) (w 0x12c35a85a11022 0x2f602586a9104a 0x11c216ec3f1183d 0x11ec47545a18896)))) (q (q (q (w 0x201e562875a8e8f 0x12e02586a70179 0x13ea05ec52918a5 0x2b6c3be481b895a) (w 0x2b6e0a981a49237 0x2cf634680f31035 0x62a5bdc107034d 0x1a342144b8b86f6)) (q (w 0xf5c2098b508853 0x1a6462b83b49723 0x2e8e3248645048e 0x1b245d7cb810769) (w 0x1b325d1cba30c22 0x192432283ad0d26 0x1a7432083b297c3 0x1b0430886c91702))) (q (q (w 0x2f842a685929803 0x30042898ba3035e 0x1bbc40786e7104e 0x1a7a603c6eb1046) (w 0x301c5c08c118d0a 0xadc5b6875b0906 0x19243228247055a 0x208c377880f1802)) (q (w 0x301e37388270dd6 0x2e045b686850d49 0x191432586110566 0x17b462b83b28d4b) (w 0x1b32609c6430d32 0xab462b8b6d0d0a 0x237460986471502 0x2a06600881d1026))))) (q (q (q (q (w 0x12840ef87630f7d 0x1a54366854d089e 0x17b462b83b70766 0x2034600841b0c86) (w 0x205441084270d56 0x1a8c1568b808f7f 0x300454087bf0c8e 0x1bbc4078815180e)) (q (w 0x1b9c41386eb1046 0x301e2aa85388f7f 0x1ef23dfc7bf1031 0x12b429a4c138292) (w 0x1efe3df804a983f 0x2e8e6008be11745 0x2f861f184550c89 0xf8c2248c451585))) (q (q (w 0x19142ec85e10bd6 0x20843538c01104a 0x20744098ba309c6 0x1bbc40786d10d9e) (w 0x1bac41186e7104e 0x164e2aa85929747 0x1bbc4078a811745 0x1bac41186e7104e)) (q (w 0x2e046088b6c9503 0x30042f68649055a 0x1a0c59d46a58d4a 0x1a94248849507c6) (w 0x203c41188271502 0x204c37786eb0dce 0x1a963df804b103a 0x2f9a3dfca9b0bad)))) (q (q (q (w 0x12e352804b0dce 0x1a8a352c5e10b9d 0x123c5ff4a81866a 0x7643ad879d1747) (w 0x1b54358839703be 0xeca5f3c1af0096 0x2ad440c4c01852a 0x30a602586d517ce)) (q (w 0x31160ec8371072d 0x3114625cac10f39 0x13943444c45835e 0x1a72629c69d189b) (w 0x1b545f24c5f85f2 0x318e2b086bc97cb 0x30a2403c1e5100d 0x30a628983b5035e))) (q (q (w 0x2b12634c0fd0355 0x1d6c5d4c0fd1752 0x2db411d82b1061e 0x12c1b8837b072e) (w 0x158435f4c6b84fa 0x20842ff8c6b0f3a 0x144c02586d50772 0x1b546148c4506aa)) (q (w 0x2082614c5130096 0x30a44114c4593e6 0x153409881949853 0x123c48485910efa) (w 0x2db4155827f0eb6 0x90c28986d50636 0x1d6a635c04b076e 0x16540e481c51236))))))) (q (q (q (q (q (q (w 0x90c635879d0ac2 0x144c02586d5076e 0xdfc1908b6c9237 0x23c0d54c6b85e2) (w 0x1e742b08c4498db 0x1b5448d835518d6 0x144c403491b8096 0x6bc625891b035e)) (q (w 0x144c02586d51236 0x201e41388231852 0x246e3ad848f0b2d 0x1a7c17c894f16d9) (w 0x253e1da83b904fa 0x12c614c6d50b29 0x3116403894f035e 0x8a2625c519102d))) (q (q (w 0xc2c184811316ce 0x2db428c82c9102e 0x1d6c0f382ab0efa 0x11ec240848f102a) (w 0xe5c35182470b2e 0x2d9e0d7804b0daa 0x1b545b381df1235 0x246e1d981af0096)) (q (w 0x1b545b3cbb10d79 0x311448d83550096 0x209c403894f1046 0x154c5f388189237) (w 0x209c411894f1236 0x73c2cb4807900e 0xc94403491b891e 0xb406681fa900f)))) (q (q (q (w 0x2f9e08781ac929f 0x2cfa622c3f90a1d 0x13641704c6f8aa6 0x5f411982710886) (w 0x13d42cc417f82fe 0x158459f423388ca 0xb862aa859684e3 0x294c1fc854508f1)) (q (w 0x143c26d88f88887 0x28e226cca5307f2 0x15ec2cc45458c3e 0x2141474a398a32) (w 0x31ce15083a498e3 0x81263ac555178d 0x1a8a63bc2970536 0x31e60128a87049a))) (q (q (w 0x54463dc5551695 0x31fe14f8a8298fb 0x136c2634c8183a6 0x2d8e26d8b629907) (w 0xed2642c447086d 0x2d82643c37b065a 0xdec1da4b618556 0x64406181949913)) (q (w 0x6ac015850e8187 0x323613e86489917 0x1652647c6e71569 0x1a3440d4c918dce) (w 0x324e0a487509037 0x10a64ac4270a71 0x1e62021c1350492 0x2f5428441358392))))) (q (q (q (q (w 0x12cc5078469192f 0x244c4d389af07c6 0x26bc5ea4c998f8e 0x5d264dc7c7134e) (w 0x5843cc89d7064a 0x13a42a580c91362 0x17643f286a30cea 0x142c59889a91692)) (q (w 0x17fc64c8adf1936 0x12cc35487db142a 0x125c24c83e30fae 0x26bc369847b0926) (w 0x1f1c4898a0f134e 0x5741b1879893af 0x1f0412c89b113ee 0x28540a18ad9153a))) (q (q (w 0x283c489854b0d62 0x1f045188a1493ef 0x1e6448986d30d62 0x28344fb854d1806) (w 0x244c4d786a90fb6 0x292c4eb87d70f8e 0x27de4eb8a0f134e 0x17f4518c2590bed)) (q (w 0x283c04484749497 0x2342394adf93ae 0x26b455b4b4987f2 0x1b74356854b151e) (w 0xf944a289a90db2 0x269c50784710d52 0x285255bc9af1226 0x5743e087990ea2)))) (q (q (q (w 0x1f6c55b814302da 0x12fc4fb86a9141a 0x27de4d389d71226 0x2d244fb8adf1361) (w 0x27de4eb8a0f134e 0x2b7e1fc808d08ed 0x2c7e36c86dd163d 0xfdc4d486ad135a)) (q (w 0x283c4eb84770d52 0x325a64cc913134e 0x11bc4d7842d0f8e 0x2b7c4d884bf1932) (w 0x27dc21989a713ae 0x26c264cca0f1226 0x326e4d3810b0226 0x2a1264ec6a91225))) (q (q (w 0xfdc4d486ad135a 0x283c4898425134e 0x32643eb8c9d0fb6 0x325a4d4c9f7142a) (w 0x26c264bc7c7097e 0x269c4d78c9715be 0x244c219842d13ae 0x26a64d489f7141e)) (q (w 0x275e4d38c9b0a21 0x11e446e80530a95 0x275c4fbc43308e2 0x1f1c4898a0f135e) (w 0x166a4ebc9a70a12 0x9fc039459b88f6 0x28d2039c64908b6 0x1f5c2cd80730bfa)))))) (q (q (q (q (q (w 0xd8c0e4856113e6 0x2f5436987570f32 0x152c358815d0f82 0x26a43e38913135e) (w 0xfe44d88a150fb6 0x269c4eb8513141e 0x27cc58e87d680e7 0x26b435887c106c6)) (q (w 0xf8c3cc84550d5a 0x153449184e31806 0x1b74369850500e6 0x1f1c48989af0db2) (w 0xfbc1f28a150fb6 0x1ce50789a713ae 0x269c0398c9b0a15 0x1764616869a80e7))) (q (q (w 0x1b6436e85050b82 0x26b44d789a707ca 0x27cc55b87d68b37 0x1f041b1859b1246) (w 0x1f6c36986ad0d62 0x300c3cc854d142a 0x269c50789d707de 0x15043e389af1226)) (q (w 0x1d4450645419226 0x1f6c48986b10f82 0x152c0a181610f32 0x285448980730a82) (w 0x244c58f8a0e80e7 0x150454287d68a83 0x11a423786ad135a 0x283c4eb8073084a)))) (q (q (q (w 0x1ce50a87db1226 0x11be52c8c3f0fc9 0x1b4c2a282a31419 0x1d5c2478a150fb6) (w 0x116a2a0c7d71352 0x26c40268a0d1496 0xf8c248847515b2 0x150c3e0854116d6)) (q (w 0x26bc36e86b10a7a 0x12fc50a87c7141e 0x1cc25e89ad0966 0x244c35489a71226) (w 0x14244a7850e80e7 0x168c2eb8bd50a83 0x1f4c1fb87c7135e 0x10cc21689a700e6))) (q (q (w 0x244c3568a0f1226 0x1ab43e38bdc8b37 0x1f4c4d383f71226 0x2852491ca0f00e6) (w 0x1b8435887c113ca 0x283448980770dba 0x269c1fb859b08f2 0x86c50780730fa6)) (q (w 0x9642fd40739246 0x1ce2bf80728b37 0x293a489c25913d9 0x44403949238212) (w 0x26a658a850e934f 0x7fa4d6c3f914a6 0x321423b49af8196 0x11dc47b850e9363))))) (q (q (q (q (w 0x25ee084897a91ef 0x142c4ebc4130801 0x283625f89ed8a22 0x285a507c26913cd) (w 0x281c039816902ca 0x285e1548a82942b 0x1f7251ac6430d35 0x4243fa47dd8122)) (q (w 0x2d6c4a34a4b821e 0x1f7452581ab034e 0x243c50383f700e6 0x293e0e8878a9497) (w 0x69c4a3809314a1 0x281c03981110356 0x251e2bc8a4b121e 0x29c2525c1110355))) (q (q (w 0x136c2874a59838e 0x17ea538c3f914a6 0x24c5d04ab7884a 0x2c7e1fe85d6963b) (w 0x68401585470a21 0x4240d34ba1942a 0x4445bd867897bb 0x175a0d0c0730342)) (q (w 0x1b4c5414c2d87ee 0x5a40d44c3f853e 0x15245708930990b 0x6a40d5816902ca) (w 0x19e40b28b7a95c3 0x1cc4ac8ae10126 0x68233cc9470af6 0x5d2570c0730126)))) (q (q (q (w 0xe2c14a829f076e 0x564104820b143e 0x96457081a712ee 0x24c3f0874b0036) (w 0x1ac438d8091011e 0x251c33c897b0d52 0x1ca50fc07700e6 0x287c33c89471742)) (q (w 0x69c01381a0928f 0x19e45258073128e 0x5944b941a180e6 0xb5c185467982d2) (w 0x24b4114820f047a 0x16423c83f7128f 0x66c33c896b02ce 0x287e32780730342))) (q (q (w 0x254a570c1df02e9 0x50c45287510d4e 0x5543d585791032 0x66c33c81671066) (w 0x22a42bc80730342 0x19e44b58579143e 0x19e603981a10336 0x254e10f821d13cd)) (q (w 0x66c33c8b5b14a1 0x136233cc1a100e6 0x66c33c897712a2 0x24ca4b5c1a100e6) (w 0x110c4b549e78542 0x684039819b0cf2 0x1a8c2ec86388887 0xef439383ea8cf3)))))))) (q (q (q (q (q (q (q (w 0x1c9e2bc876887d7 0x22ba4b5c5791031 0x287e2d685af15a2 0xfdc51f88f7152d) (w 0x29462bc88a691ef 0x8d25d0c5791151 0xfdc2ea4c97855a 0x1cc22187109933)) (q (w 0x151c522892c8887 0x6b40b58a150d5a 0x248c0398443140e 0x110e2218a0700e6) (w 0x110a491c2590679 0x15f43d34443934e 0xd741b1817503b2 0x275a4d3c1a100e6))) (q (q (w 0x275e288850b0056 0x28564a380291259 0x326e014802b0bad 0x67c37088fb0679) (w 0x288c4d380730342 0x269c10d8292934f 0x1ac45118a6904b2 0x1b7437086a9140a)) (q (w 0x29ac503844300ee 0x2816150828e934f 0x2440d0819f12e5 0x1cc22189a70126) (w 0x22cc4898836940f 0x7c4601881d0ed6 0xc3c099832502ea 0x2d5c288850b07de)))) (q (q (q (w 0x67403b84bf0d62 0x23c0d0819f12ee 0x281c0398443134e 0x67c192830e9227) (w 0x288e0d080730886 0x29a625b84e30a15 0x6840cf82d51479 0x1cc22189a70126)) (q (w 0x25444bb8bd494d7 0x24c51e80d30a16 0x67c4898a07134e 0x32760d080730886) (w 0x7c419489b5002d 0x142c0998c9d1446 0xc3c16580c501a6 0x24c047819d147a))) (q (q (w 0x269c4898951140e 0x6840398443033e 0xcec5038a6b0d66 0x168432441339226) (w 0xa541518a510922 0xb4451e45a192d6 0x244c0998a251447 0x269c04981a1033e)) (q (w 0x4ce50380730886 0x168452889c707c5 0x25444bb82950546 0x269c047872712d6) (w 0x67c287851109b6 0x16860d080730886 0x2a5c2eb866b0b45 0x67c4bb813307ee))))) (q (q (q (q (w 0x1cc22189a70342 0x269c1fb85a08267 0x1dc36e86e10522 0x110c4b581330436) (w 0x17142cf8a288b43 0x289c10d86d90dba 0x14441f282d51742 0x7ec2d08a3d01a6)) (q (w 0x25dc04980910266 0x269c0d08073033e 0x1a2434e45a18886 0x28f4165823d0482) (w 0x2a5c5ab822914d2 0x168425f86ad0d52 0x244049813303f6 0x6740cf8977134e))) (q (q (w 0x4ce0d080730886 0x6bc61f4443929a 0x41c49845a18342 0x151444e466b821a) (w 0x4cc358890e8db3 0xa8457087668dbb 0x1b6444b47278546 0x77c3b3848f0d52)) (q (w 0x15ec393890f0da6 0x4cc03981a10886 0x244e33581ac8db3 0x6840d786d31265) (w 0x1aa444e494d82ea 0x1b640ba894d06ba 0x15ec39386dd12da 0x4cc48781a100e6)))) (q (q (q (w 0x86c14646d98886 0xc2408689ae8dbb 0x15ec44c4727861e 0x11da36cc6d90266) (w 0x253624a8b55082a 0x14ba4a8c5e10ba1 0xb7434e86a309ca 0x1b6409989590bc2)) (q (w 0x269e14a86dc92d7 0x281e106823b13fd 0xc240868229041e 0x14ac6134a258616) (w 0x25ac34e86a301fa 0x1ab436c80730bc2 0x25ae099890f0d52 0x244a19ec2c30679))) (q (q (w 0x126423a85490866 0x16843b34549811e 0x1cc4ac86d90a92 0x25b42bd86a9113a) (w 0x110c099890f0d62 0x25ac19e8a248a93 0x96443085a30dc2 0x25b41b18443112e)) (q (w 0x7643d483250d62 0x22742a4817500e6 0x15ec48786ad0d52 0xe92039c1a10266) (w 0x167c2fb4133853e 0x68610d88fa82eb 0x263a19ec449086d 0x104c4c74443882a)))))) (q (q (q (q (q (w 0x15ee0aa81a88a93 0x1d5a2d0c5eb0c89 0x1d9236cc07d010a 0x1b6636c87c900f2) (w 0x2fba47dc9910095 0x6fc3af490f8dd6 0x5143d349598f86 0x2a9a4b5c82f0f92)) (q (w 0x5143da496d8c46 0x18da4c8c83d0fae 0x2143e146378dca 0x1b846034a27908e) (w 0x4c00687289453 0x343f04a519176 0x165a534c8370026 0x29a2535c6e10daa))) (q (q (w 0x109c5144a69802e 0x3400987209453 0x2a9e3e880170fa2 0x3400980171281) (w 0x242c4144ae1909e 0x192c22889e09217 0x1abc48549e18c8e 0x301e24185969743)) (q (w 0x2502613c0290451 0x20a261fc16302ce 0x89c4078c3f072a 0x1b7c2418bfc993b) (w 0xfec0194c9f8dc2 0xffe5f683fe9943 0x2fb642883e71091 0x242a651c1db1731)))) (q (q (q (w 0x13742634ca58d56 0x120c2478888994f 0x154c2aa87b89953 0x32b658889d69957) (w 0x2db2657c5550f79 0x2a5c6134cb18722 0x1e740e2877c984f 0x242e48b890a9967)) (q (w 0x2a5637086d51529 0x10a63dc14918f5 0xce28780330a4a 0x14da021c3251215) (w 0x54c5ee4cb58aaa 0x32e626089ec996f 0x26a25eec16317b9 0x142a65dca450062))) (q (q (w 0x120c53540ed81da 0x32f6088897294d7 0x2b4265fcaad0f4d 0xf8a660cb390d32) (w 0xa1422d80ed096e 0x29c1c68575042a 0x25c21c81d70142 0x6b41a98bdf1982)) (q (w 0x440b18bdd0452 0x168c35886ab0016 0xe3611e89770d5e 0x7c2658ccb115c1) (w 0x6b401481fb010e 0x25dc1a48377034e 0x330e65d89728693 0x32c41a4835302ce))))) (q (q (q (q (w 0x8f4088832b071a 0x10c35786b105fe 0x59c0b18cc28693 0x1abc1a482f106a6) (w 0xbfc08880430d62 0x21c04589728693 0xd14021438d8222 0x32b2661c1110622)) (q (w 0x25cc049802b1352 0x1e82656c16702d6 0x2aba662c84b155a 0x3312557c6e10daa) (w 0x142c2898aaf0722 0x1e82557c6e10daa 0x3316370884b196a 0xe4440c8cb50f39))) (q (q (w 0x55c55784a5198a 0x1c440d7814302d6 0x44402186e10356 0x32d60c981f0955f) (w 0x25cc0b3804d034e 0x138426e850f0056 0x132c1c6811109b6 0x168c34c85d0998b)) (q (w 0xac4b9809113ae 0x1ac4662850b0a22 0x298c2b48cc3155e 0xcac4bb80430692) (w 0xac4b943498222 0x291418849d780aa 0x1c440b3834b12e6 0x275e088851113ae)))) (q (q (q (w 0x8f461381d7012d 0xb442b480ed035a 0x2c008816317ba 0x116a076c11113ae) (w 0x10e40eb80a70aea 0xf8c13c8cc1012e 0x98c10a827b17be 0x273c0d686ab0b46)) (q (w 0xb4425f84b70982 0x2c008816317ba 0xd24076811112ee 0xc42053c32b0086) (w 0x1544b98029069a 0x10c1a48111035a 0x10c1a48351014e 0x29e35784ca8087))) (q (q (w 0x26bc076c0970359 0x10e19280428693 0x144428784db014d 0x1eac2b088aa814f) (w 0x273e2ca83519956 0x30a24ebc26306a5 0xdb41da4a638dc2 0x123c5874aaf954e)) (q (w 0x298e28c8a62984f 0xee2614c9090ead 0x17fc3ea4cab866a 0x1abc2d185d09987) (w 0x1a7c20e8b18998b 0xf6458d4cc78d3a 0x2c6e663868909ca 0x18f2664c5530d79))))))) (q (q (q (q (q (q (w 0x7401b4ccb8c4a 0x1bec102401d881e 0x27404f826b003a 0xde1ee84a0803b) (w 0x9ae044808d0e41 0x103e15782b5154d 0xeca666c03d0271 0x333e19a837386e6)) (q (w 0x28aa5d9c5ed1765 0x12b432e4cd18d0a 0x1b34178869c99a7 0x12741f14cd58d0a) (w 0x2f64005840099af 0x1cc6374cd98996 0x336e2a987cc98df 0x332266ec05902f1))) (q (q (w 0xc9411a4cc98dce 0x263c2248b5099bf 0x1b4c2c94ce18806 0xe1c36645938a32) (w 0xc9418446d38ade 0x3396195813a99c7 0xb5a673c0310a81 0x33a6177866901a6)) (q (w 0x33ae0b2816903f5 0x21f2676c4271199 0xc22677c7870a32 0x33a41854cf185de) (w 0x25cc4984cf38a16 0x142420a8ae499eb 0x33e628c879099ef 0xb5a67dc5190f29)))) (q (q (q (w 0x33f618783090196 0x2e1459d811119e5 0xe5c3be8519102e 0xe5419d85131216) (w 0xbdc1228b6c970b 0x4fc1da83b904fa 0x242c0ee80fd19ca 0xe5419d832b0a26)) (q (w 0x91619d8397170a 0x78c3ab8ba30f31 0x2a9a5c2c1af03ce 0x2a9a672c37f06f6) (w 0x3202679c2b3055a 0xd141844c818dce 0x58c67a4cff99fa 0x3406088871102ce))) (q (q (w 0x27824a6c3d71299 0x10543514d038bda 0x144c3514d058a12 0x16bc297869a9a0f) (w 0x34261ed85b307c2 0x1c1438180050441 0x8c42ef87370e72 0xdc41da40058b4e)) (q (w 0x7040e987568e07 0x1ce60db8aac8e6f 0x332a03ac05100e9 0x123c6654d0b8dd6) (w 0x343e0a287509a1b 0x34461b18145067d 0xbf2689c62b0dc5 0x1af406b82c30cea))))) (q (q (q (q (w 0x15841b1817d067e 0x18ac48a40d7828a 0xd6c0e583a482fb 0xf5c1ee852e9a2b) (w 0x168e1e585a29a2f 0x2d8a4a7c3c9129d 0x16c430e4b638a06 0x2c662d78b188c3b)) (q (w 0x2562335c1110cd5 0x78c64347378e6e 0x291e1e38a4692b3 0x9aa52bc3c914ad) (w 0x1ba4541426b811e 0x2bce24d8af29507 0x200a643c6e50a89 0x12542d04803802e))) (q (q (w 0x27ce37289f28b43 0x328a68cc5811035 0x18845524ca381f6 0x1fa62c187e8954b) (w 0x14ca5dbc585176d 0xf6c61845338b06 0x2e4620c8b909863 0x244a403c073100d)) (q (w 0x1bac60749138e22 0x34162928d04981f 0x1cb2486c00f1219 0xf84623472d8782) (w 0x2afe0058abe988f 0x285a215c3bf0855 0xe445024a178dda 0x331e4e18cc6940b)))) (q (q (q (w 0x164a138c1cb04e1 0x85436941b18362 0x1b4e1068d028b27 0x2e4a549c2151525) (w 0x14842864b938dd6 0x340e2bc85968a1b 0x2cf2631c6e718c5 0xe4414745858b0a)) (q (w 0x27de00a89f6967b 0x254a26cc00f09b1 0x1624578495383e6 0x2bc630f8b468b13) (w 0x240a2c3c58709ed 0x1bac5c24b478722 0x346e3728678970b 0x1652606c38f1819))) (q (q (w 0x8644014d1d8af2 0x2a963758aa49007 0x2e5a214c5810851 0x1ac40534b978a4a) (w 0x303e2be8c0e814f 0x2d4a518c62b1461 0x15e463a4b538c52 0x243e2be890e98eb)) (q (w 0x281263fc6e918fd 0x18a45484a058c4a 0x15f62be8b929a3f 0x2ffa5a6c5831699) (w 0x160460f4b938dce 0x2d1e3768b468b03 0x30325c2c1dd1709 0x1bbc4fc4c0d8dde)))))) (q (q (q (q (q (w 0x307e0db87b893f3 0x2f0a534c83714d1 0x15546094bc3804e 0x2dc60048b709a43) (w 0xc84324828516d9 0xe541dc83b714ba 0x1b545604d2388f6 0x1b244134d258dc2)) (q (w 0x1e7419283b31a4a 0x19240ec81af048a 0x348e23d83951a46 0x349618d837d0765) (w 0x349e44684830ee9 0x34a63aa84830f4d 0xe5a695c31b0765 0x242a691c33b1a46))) (q (q (w 0x348e6918d2d8676 0x164253bc10714ed 0xc2a697c6e10daa 0x2e4c44e4d3185d6) (w 0x1b845f24d338f52 0x16625f2cd23048a 0x1b541dc832b1966 0x34b469182450dc2)) (q (w 0xeda5f2cbe5072a 0x2f940ec83b918d6 0xb5c005822897cb 0x32ce1758cff18d7) (w 0x348e2d785b10c8d 0x2f96696839517c9 0xe5a69ac4010a1d 0xc3a5f2cbe50676)))) (q (q (q (w 0x54c5bd4d37804e 0x41c16a83109a73 0x1b141128cc69a77 0x4c10c81fa9a7b) (w 0x1df4484875a9a7f 0x350e2408b409a83 0x5a6a2c1c50f41 0x2fdc5bd4d4794ee)) (q (w 0x201c6964d49820e 0x352e1ca86b517ca 0xee41db83811701 0x7740ef8d409a9b) (w 0x1b846a588271a9a 0xcec1cb8d2d048a 0x2f961ca8be51046 0x177a55dc1d91575))) (q (q (w 0x914697473d8e7a 0xaac62b8bae9a5b 0x2ebe40381df0562 0x315e319848f0eb6) (w 0xaf411d8ba9061d 0x18cc12286e11702 0xcec1cb838f101e 0x2ea61ca875b17ca)) (q (w 0x30c19584ed01d1 0x1e740ec8abb032a 0x1b3435488190aaa 0x9fc14088070a9a) (w 0x2ebc5d4821304fa 0xe5c5f28c571a5a 0xe541c7880f0676 0x1a9c67e4ba98c66))))) (q (q (q (q (w 0x315e11d8cfe975f 0x3222696c23b19f9 0x2d944134d2f83b2 0x7242ca85610aaa) (w 0x1d6c12286e10daa 0x2f941c7880f056e 0xe545d48823072a 0x208a122c3950f3a)) (q (w 0x2db25b2c3951752 0xab41598b811a5e 0xe5c5f2824516ca 0xe541c7880f0676) (w 0xe3e5298c5a848b 0xc2a1cac2cb0611 0xed25b2c69d05de 0xffc2eb4b8199ca))) (q (q (w 0x2ea60838bf687ff 0x25da5f2c1070359 0x3c5fbc9310cd6 0x191422c8b5498b7) (w 0x352e021830a9a83 0x1026a6c55310b1 0x148459d44218842 0x354624c81e89a9f)) (q (w 0x2da26a9c2ad19bd 0x30545da869d09ca 0x200c1598ccf0bda 0xc944e182c905a6) (w 0x1a22667c3971aa6 0x2ed434e84e50d5e 0x30541b6832506e6 0x33cc1cc8b6c9aab)))) (q (q (w 0x1cac6aa82b31aa6 0x333c1858309005a 0x275a5b6c397064a 0x173a4ebc0110192) (w 0x275c08a85050b46 0xdb434083b5024e 0x3554159822916da 0xb43958bb50d3a)) (w 0x354c667830b0612 0x5b6c397064a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3874275668825586860071),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,9135377725378476221837874714749569226125850320910),(18,109412682498185),(25,532374065546827429634485895303),(27,959381633421082768),(33,118209916428351),(37,6308741166),(57,95),(58,918845935957803149),(83,968382784086392978),(94,127008023109785),(97,8117414157133615882380),(107,31240590312485579380098073899923922973),(110,64383048328715367900954771),(118,62265546468405657786728582),(153,38688024583653881232490513),(154,711654505246343185),(160,66801121396443998319747208),(185,981886983952629915),(186,4243246592293017018410),(190,3947882487389555646478),(191,9135411188751258165245873797788206449078548275226),(196,8929264583050610270409),(208,10066747431),(216,38991215381850356149624857),(252,531485236149411875),(253,873790146729820294),(254,873792345753075846),(255,873796743799586950),(256,124804368777350),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(268,107214464712872),(272,1324114368224616454),(276,126455112851590),(281,2596443092245692153915987204505614),(282,869297544769175725),(290,516155),(295,70124486732194071539032209),(302,10994736881380184383498),(304,12483657899),(305,11544125578),(306,12483649674),(309,932325396946477086),(312,563001636373930013),(351,131954281685136),(352,8080610766820489085070),(355,34458075442046894512341010),(363,1089973376486105234),(366,127008761307337),(368,4722789871267766075421),(371,21270183516042084069223398876610363458),(414,121510666264714),(420,510089935692478518174243963014),(424,138553096110173),(441,1139516821147680944),(454,968361340858146959),(455,69521167673662606203486358),(458,101167217819795),(459,12483543103),(471,72845935029523422786298017),(488,14794739153262386675778),(501,247614002861602096447494873094),(502,12027736546106405347334),(511,8523413693231168536710),(512,1035941177416278150),(513,69521130771167260737863874),(519,8892141388778314014750),(528,1049431082355728518),(529,65289669010057027776749704),(532,517963990832963654),(533,262473514573395310948597170186),(538,119860593524939),(539,119860459298954),(540,119860593516682),(545,1049465171377447046),(559,132506721845329),(560,3948026620171965292614),(567,623994928667391452267931140296),(600,132506990485703),(610,1089990970954121427),(611,981902380739747986),(612,1089988771796639890),(613,1089990970819895442),(614,1089990970954113170),(620,8412683685340961161351),(638,127008761307271),(646,127008023158937),(665,4243215057748501389391),(671,7674638247921580048399),(672,7969961822627082592394),(674,4722929494952654798896),(676,1035947225669755014),(689,2515266406971510306941989988876316),(690,7969961829218715820106),(692,102815478497427),(695,9335079443521531822237),(698,138553297944732),(699,4722875441310490427409),(701,720663362090942603),(702,64878769987646),(704,517964540790104138),(706,4243161012903637934105),(707,4353827965996922167366),(708,4353827965996116467737),(711,4381532836666137127547448691654735),(713,76473561164692741804105885),(717,4058765635257266298927),(720,132506990534857),(721,1982691),(725,118761685926035),(745,8560329705974465749190),(751,1621353597059530792),(760,1080992019110232232),(770,1085495067505336465),(772,2271899778577775247328590166507564),(773,2515288693821595292415957181939756),(774,13429788193594314162220),(779,138554573168844),(780,138554573168812),(781,131957301805228),(782,138554371711148),(795,4612194985665668907088),(811,1085495067505270953),(821,87421308977238),(828,65288783237531982642380848),(829,1675407238955171892),(836,1135041812513849524),(840,1837534076560261206),(850,132506655146182),(873,138554639777961),(876,927828394320977935),(878,6161707950666083065898),(888,14351864145614343323654),(889,8486466158039661658246),(890,14942159955973048975366),(891,14315123789751604543522),(892,15089887040847405711394),(893,3318025),(894,14499591230488700059682),(895,14647165183078376472610),(896,14794739135668052885538),(897,869297544769044637),(898,3186983),(899,720663361889706131),(900,3186987),(902,14647165200672710262850),(904,118208171557006),(908,80273610948675),(909,932332543839166510),(910,3318087),(911,14942313105852063088706),(912,711649014735487006),(913,1035908187906162790),(914,15052993570294320398402),(915,873799493921005706),(916,1089951383434608754),(917,132506788880518),(918,282280555275775397087943393298),(919,118761685827737),(921,16980443317),(922,1080944184179867760),(923,105563720646689),(924,4722789871268302938141),(926,259998239548003133278107533346),(930,702641815480746012),(931,941322696770453535),(933,80273610948714),(934,1884387),(935,562985691509096496),(936,4612167936026263920666),(940,62127709175822),(945,414381198463688735),(957,684627416971264024),(973,576509136116899857),(978,68725584363552),(990,517964540790104090),(991,69823804947928686791999632),(1006,932353985255563403),(1008,837749804301860922),(1010,9003092098339969892552),(1011,114363101438023),(1012,3948067152569081397327),(1014,927821796849270862),(1016,963869287847886934),(1018,981864992377716826),(1019,64080595611984007657504902),(1021,126455112851593),(1023,97866602373255),(1025,1026919683100868776),(1027,138554572808238),(1029,1135006073687965820),(1037,4243174525351855054870),(1130,13429788191944845393964),(1131,105562780868657),(1132,62127709175878),(1133,126457662546031),(1134,1026942225639678146),(1135,113813011112078),(1136,16108011631),(1137,33247747651866065744683025),(1138,38688024583651682209234961),(1139,932357836364718222),(1140,8412692696941886718105),(1141,576509136184016927),(1142,48383880863775),(1143,8486484160886587252763),(1144,1080990364070625361),(1145,10066796595),(1146,972895730972352647),(1147,8523422700980246069390),(1148,68916778559838786648817806),(1149,113260301369390),(1150,8412670175645416308881),(1151,68916594069877852527411339),(1152,127008089907353),(1153,38689795484596856347287584),(1154,1080983767806247005),(1155,8855139778499468304443),(1156,508958440845156369),(1157,12886425663),(1158,8412683683694915035271),(1159,62128313196576),(1160,39881627086777164891029225775240962187),(1161,716157012677836886),(1162,33249407921889691860066318),(1163,12482781247),(1164,134154915471511),(1165,4722875441310758805521),(1166,34156212980577554080808998),(1167,132506722082992),(1168,109962371203209),(1169,3947882487940049682479),(1170,38690238206454625577926688),(1171,132506990731440),(1172,127557778735257),(1173,4722659249833994616863),(1174,1089973375546343570),(1175,87971601793177),(1176,963850593868234838),(1177,4722659249834732945440),(1178,105563720523806),(1179,576511335207272479),(1180,569510450753863020395029332010),(1181,105565599572026),(1182,119859653386330),(1183,1134987379708313724),(1184,864771402066083904),(1185,9298010295745849467036),(1186,1040449725382910154),(1187,8929260061854367105158),(1188,118211795427475),(1189,126456253702278),(1190,1135039611141693582),(1191,116009685147786),(1192,132506655146150),(1193,2089335797133173826439968242941962),(1194,806229549611712571),(1195,869282149525782664),(1196,106115020071065),(1197,134154848501913),(1198,1094493469056270503),(1199,30225248653401504820248600),(1200,932333094467485835),(1201,932347937941610635),(1202,14315123807345938333762),(1203,842261101920067731),(1204,139104530137272),(1205,7600896314770914394139),(1206,62129655578703),(1207,986407080079573139),(1208,7084265876919165763648),(1209,968356393055764614),(1210,16309223605),(1211,14430003350),(1212,1089988770453708864),(1213,986406526632845459),(1214,576511335677427744),(1215,1040449725382910094),(1216,3948026620722459328591),(1217,139104530268376),(1218,1049456368438526038),(1219,65289927187888124550340744),(1220,1085473625686253728),(1221,914317595439652998),(1222,7674777888648294695046),(1223,1035945575462789254),(1224,8855274911783164182555),(1225,1035941174596984862),(1226,8929260079443331440723),(1227,1134992872366907451),(1228,8486340029205837258813),(1229,8929061886975671803965),(1230,927847083804196911),(1231,12886196287),(1232,15503745190),(1233,4722659247634971361311),(1234,80273610948654),(1235,6530899563708252807210),(1236,73148055835491134084399250),(1237,1089957978155278366),(1238,73148055835488931839885447),(1239,873796744135131270),(1240,8043712772873949134986),(1241,4058499894839288782862),(1242,9334975834338937225364),(1243,1135039612819472587),(1244,972895731307430035),(1245,11342651527),(1246,134702658117778),(1247,133055269232743),(1248,8486340030308973068315),(1249,1876152),(1250,102816686481555),(1251,132505715417264),(1252,1966191),(1253,131955691233424),(1254,1040445877024571527),(1255,76170370118769692293922848),(1256,716158662750707862),(1257,968361341596418201),(1258,864792845160382608),(1259,6936818042713188524179),(1260,4722929496602325114972),(1261,720663362091008147),(1262,4722875450107925749777),(1263,4612217503662865915966),(1264,1135039612819210412),(1265,4722929492202868924445),(1266,33249407921889691792883726),(1267,38689795484595757036986400),(1268,6530642832140206915598),(1269,977373487780929670),(1270,8486470663288824971398),(1271,4722929496600915435549),(1272,576529479565271069),(1273,563012083009683516),(1274,936862532081139847),(1275,68916852369334729495330955),(1276,596756917870038290097620090912),(1277,6530723898583773806624),(1278,4243246591742992531498),(1279,623980117333645621126086623388),(1280,5111763965556690314089785361506460),(1281,76171218835662161023672476),(1282,508942495175229454),(1283,623980117333645621125616820380),(1284,8892357580805304344770),(1285,932333094467453063),(1286,69521315270132641979064454),(1287,16616688737389691836617105506075492358),(1288,38688024583653332080656413),(1289,5276264235128024588330),(1290,8929260061854367105167),(1291,4612194960923368357905),(1292,1103514963975757970),(1293,851214418393251866),(1294,1085497268072218825),(1295,125908511481958),(1296,6973445756352802979872),(1297,1035930728699945094),(1298,623991300155740482876298485916),(1299,7600923336362504347663),(1300,3948013102774872154138),(1301,16376332469),(1302,131951059542065),(1303,1080943079768596527),(1304,486447590205251631),(1305,33249407921889691860066342),(1306,1099010814726774961),(1307,936862535235461255),(1308,576508586428203033),(1309,120409408667706),(1310,126455783800966),(1311,1040449725315760270),(1312,127005942292615),(1313,7084252354570109820987),(1314,118211594215559),(1315,1026942225639629000),(1316,932332544577454225),(1317,118208238706830),(1318,118211594494102),(1319,981868287690809377),(1320,8929034874177625145458),(1321,968389382498336903),(1322,7084387452663326171179),(1323,1026942225236975816),(1324,4722659249284238778385),(1325,1035915885896949894),(1326,106115020226720),(1327,1135040162575352020),(1328,720663361889640587),(1329,414378998702014489),(1330,34156212967058508257304590),(1331,106115221528736),(1332,837768498281513018),(1333,414374600655503377),(1334,16913006721),(1335,977398780709625990),(1336,968391031765778567),(1337,16376332457),(1338,995365892702011424),(1339,101167217762451),(1340,563014831990095934),(1341,127007620407462),(1342,4353940568632795340862),(1343,73752592532275843088703636),(1344,127557845917865),(1345,562985691509030944),(1346,563012083009732682),(1347,109413823348873),(1348,132506654998704),(1349,869298094524833945),(1350,3948026620172099510298),(1351,9298244508218461757648),(1352,4058765635258407313450),(1353,72846340898429289400500397),(1354,396360202146021393),(1355,1040449725517127830),(1356,68725584248858),(1357,7674777888648898789520),(1358,114363102093451),(1359,4722897959308023545903),(1360,936862535235395729),(1361,932332544308986001),(1362,62129655570505),(1363,810742502202261534),(1364,5866758253904959512715),(1365,4058707078016749789201),(1366,4722789871268302946333),(1367,477901379235400300655717629982),(1368,101167016435865),(1369,132506655146153),(1370,4722929484506220658720),(1371,914291204677189674),(1372,126455716831366),(1373,1139516820946149533),(1374,1135040712935071945),(1375,1089998115900219527),(1376,4722929484506018873373),(1377,69521241478653850850771138),(1378,508958440845213713),(1379,869297544769020057),(1380,458091013175300982749267083404),(1381,932332544376094859),(1382,941322697173598240),(1383,1099010816136118481),(1384,1044962122311327951),(1385,1085494518957662415),(1386,118761685926023),(1387,562999986166915103),(1388,114363102478471),(1389,5903674262249538740366),(1390,16376332441),(1391,968388282986668167),(1392,864790096045736000),(1393,1085473625686343849),(1394,69521204589670402503540930),(1395,806209212203679826),(1396,13356171399),(1397,4722861935459813744702),(1398,977351494192562208),(1399,126456186683560),(1400,563012083009781840),(1401,1085495067303846033),(1402,50583642456138),(1403,97318121816214),(1404,1080992019110232241),(1405,106114818842790),(1406,4722875441310759321679),(1407,116010826219667),(1408,127008761381033),(1409,127558852821161),(1410,15503999145),(1411,70126220951341723301773506),(1412,127558852665479),(1413,134156593717464),(1414,68725584314442),(1415,4722929484506220593184),(1416,127008023134343),(1417,3357586677030984171551),(1418,1089990971155439762),(1419,8855473053671543783486),(1420,1080992019110232231),(1421,623994928667391452265783394471),(1422,113810192195719),(1423,1040455773166289031),(1424,134154714284185),(1425,73752444521417458265636934),(1426,35667259750294327170621519),(1427,3468402267055859392541),(1428,4722789871818059030559),(1429,118207633956927),(1430,38690238337074959636226073),(1431,127008023060630),(1432,1040450275608510671),(1433,14497259701),(1434,132506990731472),(1435,720663361956790411),(1436,1040450275608486035),(1437,16376332481),(1438,4058576456583313965070),(1439,423388948413816864),(1440,576509136184401952),(1441,4612194984015730270287),(1442,576529477887787040),(1443,508942495779250208),(1444,7933036814230610911367),(1445,50583642456090),(1446,4722897966455654572094),(1447,1080934287232712766),(1448,981899081869263046),(1449,563012083009781839),(1450,1135039612819472588),(1451,544759813907237043329574289551),(1452,1012672734756945604285477224482),(1453,1040449725315375251),(1454,1094507216106094805),(1455,76171218993302443176591554),(1456,869289846577012881),(1457,119861331779735),(1458,127555698335894),(1459,7969822172551096008764),(1460,1135041812513849533),(1461,1085485721589465289),(1462,132504104452159),(1463,1085494518957662409),(1464,981886983818403975),(1465,133603012108435),(1466,9298244507668705943760),(1467,73751411801025943633633427),(1468,101167016583337),(1469,87971601793171),(1470,495454789460271181),(1471,106113609998385),(1472,58337459954917691727519774),(1473,72845455270019982500266044),(1474,58336611337117062203686942),(1475,69521130771167260804972683),(1476,569518312424587249826945106114),(1477,58337349238422802915295372),(1478,977399330800861362),(1479,87421308977198),(1480,119861331747017),(1481,563001635836788765),(1482,259998239548057189669654773800),(1483,1089990971021189321),(1484,720663361621205127),(1485,4243246592293017018442),(1486,8744274665375796093002),(1487,6825871803763126566944),(1488,133603548201023),(1489,38690238422644998065594385),(1490,8892380107599735521474),(1491,8855306451275012636816),(1492,101165741334675),(1493,1040449725517127827),(1494,4722884457306241294398),(1495,1139512972655624358),(1496,14497022069),(1497,16175005865),(1498,15571026113),(1499,562999986703556637),(1500,15436767379),(1501,1089997568292323539),(1502,106115489833113),(1503,106115422724249),(1504,544757697290793403921059741836),(1505,118211594018951),(1506,7383104138712932523469848743329835),(1507,423388948413816861),(1508,3468402265406927274001),(1509,4722929496602325114971),(1510,127008760471591),(1511,34760676084064395415216207),(1512,972895731106177177),(1513,950311204596441162),(1514,1026940026482163906),(1515,1094493471136465043),(1516,8929206035155875692742),(1517,1085473625686147217),(1518,968376734960574611),(1519,127008761372873),(1520,596757225045801650684908077250),(1521,132506990485680),(1522,87421510377614),(1523,968361341394993287),(1524,68915893012521213693763723),(1525,4722875438011351556121),(1526,8486466149785069477952),(1527,4722875441310490812448),(1528,6825871803763126665248),(1529,1040450275608019079),(1530,63475173277808086433841299),(1531,7194946341361087987798),(1532,1135039612752363721),(1533,133603213639846),(1534,33249408066022474269712398),(1535,4722929484505482002461),(1536,106115490054193),(1537,8412710713539151020189),(1538,1085473625417711761),(1539,4722789871817454780433),(1540,1040450275608092807),(1541,4722884457306845331518),(1542,596756919013745444710475325472),(1543,62128581632032),(1544,139102717935797),(1545,4243165518152532975645),(1546,12953551024),(1547,117657945448494),(1548,15503917225),(1549,16376070233),(1550,119302380855327),(1551,1134992876326101023),(1552,127008090284167),(1553,70126220951343373106135234),(1554,1026940025743884441),(1555,38690238422645002025041937),(1556,47757883046029521596956697),(1557,106114684551321),(1558,1040455773166624934),(1559,76171255945347832521400536),(1560,1135040163179331785),(1561,65288783422205408773849233),(1562,9298249003020922060980),(1563,4722875441310758838289),(1564,1040450275608297625),(1565,127008090284185),(1566,864788446711185552),(1567,7084391984856363483200),(1568,1135039612752437449),(1569,35667554925223303713710150),(1570,972895730904776839),(1571,1139542662556877013),(1572,15571026073),(1573,117653717237785),(1574,1135041812513890484),(1575,932356186828841099),(1576,9039931532844889342146),(1577,9298249011817350627508),(1578,932325396946477102),(1579,8929075413172146806953),(1580,123616834470152191827386402),(1581,878289348310679638),(1582,869298094524833937),(1583,127556033904821),(1584,12953551008),(1585,68727261855773),(1586,133605160050835),(1587,1085494518219399373),(1588,87971601784974),(1589,73148498426727470214742183),(1590,932333094467453073),(1591,562999987106488352),(1592,33248374904215516744073247),(1593,38689795484596856615723040),(1594,50033685176349),(1595,122105197422654854925770786),(1596,118760611709065),(1597,50033282474013),(1598,409872650027130909),(1599,4611978784841914384401),(1600,562985691509022737),(1601,981904030141407378),(1602,986376289995833483),(1603,563012083009585200),(1604,869295895300276381),(1605,7969961801734012715143),(1606,1085497266528559277),(1607,563001636575445024),(1608,563001636642553888),(1609,4612167953619255418909),(1610,3948026620722459303962),(1611,1085473625619234989),(1612,1044962121573064870),(1613,127008760782983),(1614,69822550384657698654781503),(1615,3948013102774872055822),(1616,69823103782471361639809159),(1617,87421443252359),(1618,139101106339903),(1619,995415378779332754),(1620,131955220422673),(1621,106114684625056),(1622,599227965676726780499659473039),(1623,517963990765379610),(1624,864790096045735999),(1625,73148498440241567967371432),(1626,4462605538603907146411177665495180),(1627,968361891486474387),(1628,73450730012249808406995078),(1629,73148055835466941607329927),(1630,968361340858089606),(1631,510078449015331515064556044320),(1632,8523413693780991615123),(1633,711637468185468958),(1634,1044962120163614886),(1635,1099010265910280359),(1636,68727262109756),(1637,4722875446807511826479),(1638,65289410570967669760229521),(1640,16980312245),(1641,4353949569234779168818),(1642,1139540463667871925),(1643,72846193301957052991029393),(1644,4908912642396202648349303235002568),(1645,981871588574732318),(1646,8043694749126906568850),(1647,106115422879917),(1648,4665501444231601647912746288169094),(1649,12953469094),(1650,7121294485151041167390),(1651,7969961820426247159943),(1652,134704335896755),(1653,8080547694432385982598),(1654,1134975281925840971),(1655,963883580156223566),(1656,134702523916454),(1657,8892199937224012447774),(1658,675620217716523094),(1659,70428415467721786926940354),(1660,83569997979735),(1661,1089954680358510679),(1662,1089973376754548902),(1663,1089975026021990566),(1664,7932942212246130442326),(1665,576511335945863200),(1666,118211594494136),(1667,15570763865),(1668,15369683096),(1669,508963937866612783),(1670,4722875446805364334609),(1671,4612167936026263937053),(1672,4611965274043233591325),(1673,4722897966455855759407),(1674,4722659250934244573213),(1675,119311374590104),(1676,517963990832963606),(1677,65288783224021183760269360),(1678,576511335945928736),(1679,481939042305957930),(1680,517963990765625373),(1681,16175112368),(1682,139101174407344),(1683,1135020365459718225),(1684,927827294809628700),(1685,106115490029744),(1686,8929061902373264695465),(1687,869295895300268189),(1688,103916198338710),(1689,76170222544798410382901280),(1690,69521204589668203077222534),(1691,101166210998407),(1692,87971601817747),(1693,133601804148883),(1694,9335133469123800277159),(1695,68915413320611904489668742),(1696,1135039612819472525),(1697,576522880616620064),(1698,864776894657339417),(1699,8412544054512267288723),(1700,101165808476307),(1701,968371787091066943),(1702,1135012665455501376),(1703,134154848739521),(1704,72845492303137862524829848),(1705,132504104689837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333e4d283990e41 0x2d2a6aac1050615 0x35662528d578286 0x18e2242c485190d) (w 0x5c1004d5b8bfe 0x35762d6800d0026 0x7ea6afc2c91005 0x8640098d61802e)) (q (w 0x359626f86889ac7 0x1c526b3c59f0cb9 0x1ac43e64d698e02 0x1b6c27f4d6b8aa6) (w 0x13a42374d6d8dc2 0x2b0c1e2847088df 0x35be2a989f29587 0x303a6b8c03108ed))) (q (q (w 0x1b5461b4d738ac2 0xaac5574c378dc2 0x2a9a557cc2b0562 0xee41b7836d0562) (w 0x2e145574d75876a 0xcac12287c10dc2 0x2e161b489f2955f 0x30dc3ab8aaf0f86)) (q (w 0x267a557c7790faa 0x2abe55787d716da 0x1f226bbcc0f0fad 0xb241a94d79981e) (w 0x2b1c4cf4d7b86ea 0x1de41958aaf0f32 0x246a557c2450f82 0x2db43eb86e10daa)))) (q (q (q (w 0xac46af46e1933e 0x7941d8891b8556 0x1f441b886e10eae 0x2b1e12287c1133e) (w 0x44c531ca630f95 0xdbc6af8223061e 0x1f043e8891b0766 0x2abc3cc81c5048a)) (q (w 0x30de61b87569afb 0x2abc56387991afa 0xc944cf8b6d0fae 0x7943ab4ac7933e) (w 0x1f041b883b70dc2 0x5c26bec99f048a 0xc220b8c3530d62 0xdbc00683210446))) (q (q (w 0x9143e0817106da 0x2a9a0b8c7210fa2 0xaac1588d750636 0x35f4370875703ca) (w 0x1f043908ac702e2 0x5c64cf8aaf048a 0xd4c48d86e10ead 0x9143e0837102be)) (q (w 0x30da370c99f0fa2 0x1f4412287c11236 0x3182563cb6d0fae 0x1f226bec11703d2) (w 0x4541148a3f1452 0x2a9c18d830b0612 0x1f546be82ab0562 0x5bc02c80530f9a))))) (q (q (q (q (w 0x1f0456383530286 0x244cf8117048a 0x2abc0b886e10f32 0xeb46ba8c3682df) (w 0x1b843cc816f0752 0x1f5c55782450f82 0x5be0b8899f16da 0x2db40b8ccc30fad)) (q (w 0x1b541aa86bf133e 0x5be0b7899f182a 0xdc41d4c15b06a5 0x324192830a875b) (w 0x9143e082d106a6 0xc2c0858a628dc3 0xdb41b78aa70642 0xeb43cc81c50dc2))) (q (q (w 0x9143e0816f05a2 0x337a0b7c99f155e 0x1f04008826304ee 0xeb60b7899f048a) (w 0x16c02a8a3f1af1 0x8ec1148263022a 0xc2c1848277005a 0x2abc08b8325182a)) (q (w 0x5bc1a68347075a 0x2db43eb82450f82 0xc8455343ad933e 0xedc1da82770636) (w 0x1f041a383ad035e 0x5be0b7899f048a 0xb4c5fd802d0615 0x88c6af830a868f)))) (q (q (q (w 0x138c34f43ad805a 0xa469b46e18d06 0x106c20c86a29453 0x91435587c094c7) (w 0x1f046b5816e955f 0xb24344416f848a 0x33fc1d94ac785a6 0x2abc0b787da986f)) (q (w 0x2abe560879882df 0x1d5a661c1050ef1 0x42c1854d378546 0x35d613b82629ad7) (w 0x35e602a805b08e9 0xc2c18782251abd 0x314e6298bb49afb 0x44c1874d7f8bda))) (q (q (w 0x360e62686a29b03 0xcd42f48d858d3a 0xc7c1948d5c866b 0x41c086877a9b0f) (w 0x4c00b877a9b13 0x362e3c6800d0f1a 0x5c009800d0e95 0x340fe4d8d9166)) (q (w 0x343f64d8f802e 0x364644180170026 0x1a726c9c2450681 0x2f243f64d958c82) (w 0x190c289847100e6 0x1b342a6869d0d3e 0x641e3801b1b2a 0x6bc00783c5002a)))))) (q (q (q (q (q (w 0x365e1058cfc9793 0x3666317862b1181 0x366e02582451019 0x2c00b872b0729) (w 0xc3c08081e89b3b 0x5143d54d9f8e4e 0x5f431788c09b43 0x167c5924da38522)) (q (w 0x20e441788310d16 0x1b646d1883b107e 0xb452281ad16da 0x2b645148d9f0436) (w 0x365a6cfc2b7052a 0x132c0bb8d9f0e56 0x176435486a71b3a 0x15bc52385e10c86))) (q (q (w 0x1b844e1869d0bd6 0x2b8c15b82ad1792 0x1b3434f80731b36 0x365e35583b3076a) (w 0x49c297811103d1 0x365c0048011128e 0x1a7c2f585e10ade 0x1b3437089c30d3a)) (q (w 0xed45e486ab0d4e 0x5f2370c3b3056e 0x36543704bc9848a 0x7ec18446e18766) (w 0x3415682191b2b 0x1a1440180170026 0xab457186e10b66 0x91449146e18766)))) (q (q (q (w 0x5c0068d9495c7 0x8644e180131006 0x1b841be83811b2f 0x367e03c89b29b3b) (w 0x1b842f686c50d39 0x19f434e46e19b3a 0x368e36486469b3b 0x17e612c862b0bf1)) (q (w 0x1d8a6d0c1511b41 0xc943704da5884e 0x36a628c8d189b4f 0x1fd26d5c07d1115) (w 0x5c00687450aaa 0x7143a94dad8026 0x3c6734daf8392 0x5443cc4ce78012))) (q (q (w 0x51c3cf4db18292 0x36d6122828e9b67 0x1c8a6dbc0130035 0x22bc0098017001a) (w 0x36ee1be83b49b73 0x308a528c01714a1 0x32cc5774dbd8a0a 0x36fe03c817c9967)) (q (w 0x1b8a6e0c0791b69 0x9646e04dc380e6 0x12643254dc18c56 0x371e2c584669b8b) (w 0xa441468047141d 0xcfe122833e808f 0x283e2dc82310bbd 0x29b2540c5e91501))))) (q (q (q (q (w 0x2144d94dc98d0a 0x18bc3714dcb8c62 0x373e14f89a29b9b 0x5ba6e8c39302dd) (w 0xb741f14dd38732 0x306e33a8c1a9bab 0x375e2d985af0d35 0x376651788d710a9)) (q (w 0x376e318862b110d 0x6426eec2ab076d 0x1e43e54ddf8a9a 0x378e2ac871e9bc3) (w 0x24c25acc36516b1 0x379e0d48de582aa 0x1c922dbc5b70c71 0x378a6f4c55d0ab2))) (q (q (w 0x4041874de38aba 0x37b63278cfc9bd7 0xa34147801f0441 0x18e45e6828c803f) (w 0x37be0ab8a48979b 0x1c1a6f8c51b0b29 0x1c1400f470782a6 0x2344e6401f8dee)) (q (w 0x182e222860a8e0b 0x298264dcc9b07fd 0x10cc23a4df382aa 0x2ac26fbc0891beb) (w 0x53c3784ab18656 0x37e614a8a82829f 0xe8a6fdc5e10d39 0xd743748dfd848a)))) (q (q (q (w 0x38060a287a89bff 0x17d2701c2451b85 0x3d456d4e05884e 0x381e60d86bc95b7) (w 0x17ce35f85f30a71 0x134626884070e59 0xe2a704c37f0fe1 0xdec7044e0b85f2)) (q (w 0x309e3728c269c13 0x3442706c363067d 0x15fc5874d11848a 0x914510457f8dce) (w 0x8c4f54a218dde 0xbc417b813b026e 0x27ae37783a485ef 0xe9a587cc0f10f9))) (q (q (w 0x1bbc68a4e0f8dda 0x134e269867a9a2b 0x1fc233dc4e70329 0xa845414e118702) (w 0x38566fc889c9c27 0xd74374824517e1 0x1a8c2728a9297e3 0x22644c28dfb13c2)) (q (w 0x28c2549c89510c2 0x54c6f24e178b3a 0x1e243b38a491946 0x72c0e881d30f52) (w 0x271c22a83e29bcb 0x52c0a749c78c92 0x53e1228d128297 0xa4a689c47b190d))))))) (q (q (q (q (q (q (w 0x183c1f14e19810a 0x38763418a089c37 0x134e32c84d30cb9 0x1bd2708c37d1c21) (w 0x177a37ac08100fe 0x9d431d86390812 0x138c4e345df84de 0x2aa40458930938f)) (q (w 0x75449741a38346 0x223c3d481591c3f 0x364a710c5530ac2 0x223c2a981510be6) (w 0x1bbc03986ad112e 0x1f2c418889d06ba 0x192c3098ba48be7 0x126c66b4ba58c92))) (q (q (w 0x227266bcba50937 0x24ca5f8c83117e2 0x1bbc5664e238dde 0x154c54182951706) (w 0x1bbc03986ad111e 0x2e0e418889d06ba 0x68c0aa8ca31261 0x1d9c19580fd16e6)) (q (w 0x7440e987a90f12 0x17cc5c181af0396 0x20c470988169707 0x2e0e5c18899113a) (w 0x2dcc18589550345 0x1e243b3832b01fa 0x2e0c0d781d103a6 0x22741ae82450be6)))) (q (q (q (w 0x385441841a39062 0x25564df86e28be7 0x21225c1c06b0169 0x18bc4aa45f38be6) (w 0x9142f98bf11526 0x68c41886ef00e6 0x1bbc4f38849102e 0x205c418889d06ba)) (q (w 0x26fc0a745f39092 0x261461186a292ab 0x168c0a789bf112a 0x1bbc0398861112e) (w 0x2c6a4f3c32b1062 0x1642549ccc705de 0xd7437784811c0e 0x388443e881713ce))) (q (q (w 0x1f2c3c48de50656 0x68c2f981c103a2 0x1cc4248831113a 0x1bbc49988308347) (w 0x279e07b89308be7 0x2be25f8c6a70b45 0x2be64b48d9d083a 0x385a581c24b1605)) (q (w 0x89432385d10bfa 0x12743254de58bca 0x1a9c4aa45e38bc6 0x1bbc44a88971062) (w 0x18446f287f092ab 0x20c44998295124e 0x379644b85e10e66 0x12c45838e1d0b25))))) (q (q (q (q (w 0x173c3f88611166a 0x1ea435385a3160a 0x17843998de506b6 0x20c4430889312aa) (w 0x17ca258c6ef00e6 0xa8451045f38542 0x1d2426949559062 0x1244a986f9058a)) (q (w 0x17ec0be828d045e 0x226c4df859f074e 0x9143f7889110be 0xd641ab86a704b2) (w 0x189435a88951266 0x12644b88990542 0x21f2269c2a11c45 0x1144225807708ea))) (q (q (w 0x17f430d8a0512da 0x17642f3856f0d9a 0x2c143f887330d0a 0xd6c3d486a70b46) (w 0x96443088930be6 0x22644aa8049112e 0x17ce41886ef0962 0x20c412286dd0ba1)) (q (w 0x12c444c82a10c4a 0x1a5436e8cfc8c37 0x218430d85e70b26 0x22641508625048a) (w 0x20c435382130962 0x186c2fe8bcc8c37 0xd6c3d486a70b46 0x96402485f309a6)))) (q (q (q (w 0x226431282a1112e 0x20c412288170962 0x1260d188490dde 0x6ac65180531261) (w 0x68e07e8d39125e 0xcac2f3852d0d45 0x1e240d187668963 0x7440e987cb0f52)) (q (w 0x1240d781c10396 0xbc418440499092 0xd746c941a385d6 0x33f22f9c25909a7) (w 0x2cf230dc2910436 0xbdc183474980fa 0x1fc217bc2eb041e 0xc6c1908e091bba))) (q (q (w 0xac470443078092 0x12418383b50772 0xc942f08aee860f 0x1fc47088ddc92ab) (w 0x25b6024831b0642 0xed41dc82b11c21 0x1f324b6c04912da 0x17946e24a218f4a)) (q (w 0x379614f8b3c979b 0x1c92703c29f1255 0x13cc29b4e158912 0x35a41b54e218b2a) (w 0x389624788d09ad3 0xf8a713cc0f1191 0x19d46314e298876 0xa1413e892698c7)))))) (q (q (q (q (q (w 0x228c40d88c49c57 0x38be30f88a69c5b 0x38c6314861f1111 0x1dc22a2c48f0a89) (w 0x32a665487650902 0x38ce318862f1109 0x229a71ac4e9158d 0x10742974e37958a)) (q (w 0x38e634f869d09c6 0x38ee4538dfb1145 0x12642f682b50c95 0x1a8c2728ac69c7b) (w 0xc3a71fc5e11bf6 0xe443be4e41822a 0x2ad44544e438f02 0x8640098d8e9c8b))) (q (q (w 0x1a14198869e9b1f 0x392655687989c8f 0xa3a725cd990dc5 0xad44014e4d84d2) (w 0x38843714e4f855e 0x294645d8a509c43 0x1662728cbef0fad 0x32a42cb4e539952)) (q (w 0x395e2a68aec9cab 0x22223a4c29f0e91 0x1d7a72cc6310c4a 0x2b8272dc84700fa) (w 0x154c6814e5d8746 0x397e1508a269a07 0x39863ba85530ed1 0x1f6a731c44f0941)))) (q (q (q (w 0xda44684cdb99b6 0x51c4534e658f6a 0x1bc439f4e678f6a 0x157c2ad87248e7f) (w 0x39a637788488abf 0x24ca735c1511c41 0x544145c3410516 0x2eb65d687d89cdb)) (q (w 0x33f2737c68d0f6d 0xd747364e71844a 0x2a0c4464e6d8dc6 0x39d62f086a29ce7) (w 0x39de1e583c50b9d 0x2e0a73cc3131345 0x51c7104b83855e 0x1eda73dc8a90f6e))) (q (q (w 0x328273ec8a90aaa 0xe4080808d044e 0x39fe6af8aee9943 0x2ba740c06b0321) (w 0x11ec05c4e838076 0x3400b8db69d0b 0x3a1e2b087b69b6f 0x3a26004800b02f1)) (q (w 0xa225c1c4991705 0x1b40c64e8b86aa 0x3a3e341869e9d1b 0x3372740c3871d01) (w 0x632748c45b0186 0x4da2b3c56701c6 0xa7c6e04e9381c2 0x36560ff8d949d2b))))) (q (q (q (q (w 0x100274bc5531cd5 0xc9c6194e998012 0xc741668d549867 0xef41df8dc69d37) (w 0x3a7e2898d189d3b 0x39b25e6c2b51799 0x1aea736c3930dd2 0x17c05842e385c6)) (q (w 0xa2e368828a9d43 0x642751cac70d3d 0x74c3aa4e919d22 0x3dc3904ea58396) (w 0xcc4340869e9d4f 0x5400c87229d53 0x221c2ff88889d57 0x3abe1ba87f09d5b))) (q (q (w 0x1d12758c555181d 0x3ace009800d002e 0x26fc44a868d1189 0x39be73787a89d6b) (w 0x2aa275bc3910749 0x5c39a4aa982aa 0x1fea75cc013001a 0x154c452423f847e)) (q (w 0xa0c0c647fb919a 0x1a046fd42838712 0x3af636e830e9d77 0x1a726b3c68d1acd) (w 0x34644254ebf8d02 0x3b0e0db87a09d83 0x334a589c2591625 0x15543d04cd38b3e)))) (q (q (q (w 0x3b1e1618b129d8b 0x191a764c60f1669 0x57c4a04ecb850a 0x3b3e36c82909d9b) (w 0x3b464668da71191 0x3b4e3ae82590edd 0x3b560db81bf0ea9 0x34a269bcd370fad)) (q (w 0x349e2cc8d271582 0x2ae05580a908b5 0x34a637586e711a1 0x3b5e417817d110d) (w 0x232260fcc1f0fb5 0xaf276cc83d04b2 0x301276dc20f0426 0x4d43ab4edd83ce))) (q (q (w 0x120464341359daa 0x221c6e587d49dbf 0x20bc04287c09dc3 0x3b9634588c09dc7) (w 0x3b9e44482a30ec9 0x20c2774c0f703f5 0x12443244e019c02 0x37761b78ddc9dd7)) (q (w 0x36ce7358db31c41 0x323a710ce6f0dc5 0x74442a4c8f837e 0x6ec3c04eed8f26) (w 0x7443bc4eef8382 0x24243b94ef18382 0x3bce28c868d119e 0x5c009800d0fe9)))))))) (q (q (q (q (q (q (q (w 0x6ec0db87769deb 0x1de40e287989def 0xadc0f44ef99dee 0x3ae277dc3b50766) (w 0x2fbc3c34eb9916e 0x2fbc44c4efd8f26 0x228477a4eff90fa 0x1d5c56287d69deb)) (q (w 0x1e240e787669e03 0x1dae3b58db69e07 0x36bc3bb81cf0ea9 0x165431587fa9b5f) (w 0x1ed26dbc5310dc6 0x2272782c8d10ac2 0x2ca783c7970a32 0x35443244f09850e))) (q (q (w 0x3c2e1bf89ce9aa3 0x3c3615881e51955 0x314a787c1e50771 0x83c11d824717f6) (w 0x303c4534bfb8642 0x6fc0e787789e23 0x1d5c0dd87529e27 0x1a3c4514f159e26)) (q (w 0x1a3c4634f17911e 0x14643c74f19913a 0x3c76756888c9e37 0x1afa78fc1a319f9) (w 0x2872790c88d1d5a 0x1ae429785fd14c6 0x37ec351867509ca 0x13ac0744a1d8bc2)))) (q (q (q (w 0x222a275c18b0322 0x17843024f238d5a 0x1ab43b98eb5119e 0x1a3479184830902) (w 0x18162cc847b09e2 0xc2418582270229 0x376c3714f2395de 0x14ba302c6051ba6)) (q (w 0x314c5da8f258d0e 0x3ad45fc8dfb0bc2 0x270c4014f278d5a 0x3cae15583b09e53) (w 0xdec5284f2d83ca 0x7941da837f1e5f 0x3cc634686ad1de6 0x3c9c79886ad1cdd))) (q (q (w 0x3c9e23d811709e2 0x16262c483e50f7d 0x36623dfc1e51809 0x1efc37185a30b12) (w 0x18ac3d945899ba6 0x16266e985890dc6 0x1f52602cdd30dc5 0x11ec2c48c050c56)) (q (w 0x1ab42b086051e4e 0x15846e98f27169e 0x2e022c4c3250b32 0x6bc77c81bb064a) (w 0x165408b85890c0b 0x234a2c4c1170c0a 0x2232302c68d0d5a 0x18ac4664b81953e))))) (q (q (q (q (w 0x374c2c486050dc6 0x3c9e6118bb48b13 0x22a471d85e10cbe 0x18cc19288651e2e) (w 0x3cc45f788a69e63 0x6ec2788b2d10fe 0x2ed2596c68f0d1a 0x178455e867f0a5e)) (q (w 0xc9478b88a91c76 0x1a342788ab50c66 0xdec77a4bef8d1e 0x2b147304e3b86fe) (w 0x229c71d8c6103ca 0x20f271dc55306a2 0x1652798c8a71cd6 0x45c5968bef1c76))) (q (q (w 0x305271dc1bb0b12 0xb0c1aa8309134e 0x1fec12c8b130682 0x21044558e6b02a2) (w 0x374c36b83251c76 0x21fa1a0c1bb0b12 0xfc454d49a7956a 0x1a1c1848a090a5e)) (q (w 0x1efc6298bb505de 0x38ee1928dfb0bc2 0x374c371862b1149 0x3cce2c483410aa6) (w 0x27fe1588f0d13fd 0x3bca79ac2b30da5 0x83410789ff0d5a 0xd0435a8f350642)))) (q (q (q (w 0x398279bc5190d6a 0x38de35a85531c6e 0x27fc28c81bb0b2a 0xc8479b8b2d17de) (w 0x1ad41a0820f041a 0x27fe28c81bb022e 0x39bc596c38318b9 0x1a9c4548ef3155a)) (q (w 0x13c40dd83250dc2 0xd04354868d0a32 0x3b1c46643418a32 0x231c45582250612) (w 0xc8434788410c0a 0x83c7388eb48c0b 0xd0419086050d4e 0xd062788dd313fe))) (q (q (w 0x1abc46986b11c89 0xd0434685190376 0x269a1a0c3410d56 0x374c2c48b81153e) (w 0x18161a085190376 0x18143708e591809 0x2332302c3250682 0x18ac4e487fb143a)) (q (w 0x162472584f10dc6 0x146408b8dd30d4e 0x38ea4d3c3250682 0xbbc77d8f230032) (w 0x37ec2f08c5305f2 0x34724ffc3251386 0x27fc46888a71e66 0x45c6e986e30c4a)))))) (q (q (q (q (q (w 0x18141a084f10376 0x181628c8589134e 0x14642c480f31c59 0xd046e986051b9a) (w 0x1b845a74589934e 0xd046e983250b12 0x206c46545898d62 0x1624371862b114a)) (q (w 0x3cc28c8dd3134e 0xd045a745898682 0x369c2c48f351ba6 0xd061a08dd3169e) (w 0x34441d9837f0f51 0x1fc444e8831055a 0x144401889ec8b13 0x38241d94605861e))) (q (q (w 0x12046438d33052a 0x227443e88971132 0x28762478c86934f 0x2d3e24782a3190d) (w 0x7a2183c1e5060d 0xe2c1da83b30562 0x225a5c0c20d041e 0x21f40a88553192a)) (q (w 0x2fbe447889d1062 0x2cec34e85250be1 0x154c6074c5d864a 0xecc13f81929a67) (w 0x38260f48dcd86fe 0x3cb2716c1511695 0x2e3459d4e3b86fe 0x19ca5c6c6610cde)))) (q (q (q (w 0x3002722c69d0b92 0x1b640f489b306fe 0x1a4c2e74c01974e 0x172c5da4e4b8a12) (w 0x391432f8e4b0a0a 0x3b1e5c6830b19c6 0x3bce18285050bad 0x3bcc18785cb0a21)) (q (w 0x19b43318b3b0d3a 0xeca763cb8d1d8e 0x2fba765c2ad1d96 0xc941a086ad1d8e) (w 0x144c78583b29de7 0x3ca459d8c5d055a 0xc9457782cd0cc6 0x6ec1a086ad17de))) (q (q (w 0xc847634ef39de6 0x3c2e674869c9df7 0xc2c18786050482 0x144c79a8e529e47) (w 0x2e3468284010a12 0x2e047868f230226 0x2e025c6cefb0642 0x3bca5c0c2b11e1e)) (q (w 0x6ec08b8bef171a 0x1cb25c6c6ad0682 0x165405f851b0a3a 0x15fc21e8b130a6e) (w 0x5442a981bb0ec6 0x22744488831112e 0x389221ec64f111e 0x16642ca8e611c6e))))) (q (q (q (q (w 0x21040a888aa8a6f 0xdfc1428d5097df 0x31741568c150772 0x2bbc16688030cc6) (w 0x34fa712c9c31d8e 0x38ec0f283b506f6 0x10f408b8e249a7f 0x374c1a086ad171a)) (q (w 0x2e362278572887b 0x143a712c1e516c1 0x38de0208a87083e 0x10f2779c0610165) (w 0x1b4c29b443d864a 0x2bec11d895d0a26 0x2cea4aec321041a 0x3cd429b85130cc6))) (q (q (w 0x2e0435681bb12ba 0x10f608b843d0642 0x257608581130401 0x1cd221ec6af0879) (w 0x24fc3fa87ed1a66 0x7a41bd8d2a9df7 0x3c3e1098ba7057a 0x319c5da83cb17a9)) (q (w 0x3c9a1e5c5e115a6 0xc9443089a70bc2 0x1a942828bb4934f 0x96470c4f238bc2) (w 0x376c3f087ed0e96 0x3c3c60080129c33 0x25ac3a887a69803 0x372c4b5c82f111a)))) (q (q (q (w 0x35cc3d94ee19dc2 0x35ce46688871192 0x18c53a874708b5 0x2cec2898bd50862) (w 0x84c30c8d2b05f2 0x2d4c4204a75802a 0x2141498ed904b2 0x29d462985d912d6)) (q (w 0x34fc77082951ae6 0x35ac7918e191802 0x270c6e98ddb134e 0x168c10d832515de) (w 0x25ae671802d0d66 0xc1c3d48e010ea1 0x27fc44c8b4f0ece 0x29d644e8831112e))) (q (q (w 0x7ec59d850313ed 0x128c4e583d30d12 0xb4192898d1e1e 0x1d2c68787449803) (w 0x28fa6b9c7e1127e 0x34fc6b984330112 0x35ac79183f71802 0x1acc4b582dd14ea)) (q (w 0x338c577802d0b46 0x10f41a081bb022e 0x1b8a4b5c3251386 0x79478785e11d6a) (w 0x225c688862b0f52 0xc946e9889d1062 0x16642418ed29c03 0x263436c8ed7051e))))))) (q (q (q (q (q (q (w 0x366462e82b70c86 0x380408985050bae 0x1a7414a85130b46 0xbbc60a8c611676) (w 0x32c18282d705d6 0x374c192896b0586 0x10f41a081bb022e 0x2ad655a888e92d7)) (q (w 0x234a5f4c37f17d1 0x302a700c5951d0e 0x5842a54e198c5e 0x38e427486889d0f) (w 0x3140698dcd0a22 0x3ca416b85cb019e 0x2e9c78781e918a6 0xc3c18589c31526))) (q (q (w 0x2d946294dcd864a 0x120c3b94ed3864a 0x2a6c7674ed79116 0x305414a82b70c86) (w 0x2c01882d705d6 0x374c2f0872b1b32 0x2b422d4ecf8436 0xbac30c8c1518c2)) (q (w 0xb5c67a80630426 0x34c2a1853d17aa 0xc2c4bb85110a1e 0x269a29ec6b3064a) (w 0x89c2e5853d14ea 0x3b4c7678a931b9a 0x270c185830f0b46 0x11a42a5453d864a)))) (q (q (q (w 0x210412c88cc934f 0x45c4b5853c94eb 0x14f621e83410376 0x25ae496822719e9) (w 0x24b450a8d71128d 0x24b401889469ae3 0x83c7384dcd9772 0x6ec22f85989ce3)) (q (w 0xc8467e82410566 0x117e21e853d041e 0x39c422f82111635 0xc8421e820f19fa) (w 0x2ee4285445f8a7a 0x9045da4f27928e 0xc8422f851319fa 0x117e21e853d041e))) (q (q (w 0x13942098f230a5d 0x37ec352830b176a 0x168c1928e3f0bc2 0x104e22f843d022e) (w 0xc944e18d531cfd 0x104e22f84130a7b 0x38fe6af891b19bd 0x338c69f86b1139d)) (q (w 0x3bfc089810b1c7e 0x39fe19289c31ca6 0x29c3b38ac51131 0xc3c2e582d11c7e) (w 0xc944e18ed30616 0x2ad655a889c9dff 0x273a791c7471535 0x44c0858f231a7e))))) (q (q (q (q (w 0x1ac455a83f7185a 0x270c2d18eff1cfe 0x10f41a081bb064a 0x30d24e7c41308be) (w 0x314c2f883d9083a 0x2ad61928aef0592 0x117c21e8413139e 0xc841078d7e939f)) (q (w 0xcd61078334986b 0x233c69fc68b1185 0x2214345888a9aff 0x231c56087b09cff) (w 0xdc43718e010d16 0x23846e98bfb182a 0x117c4e78c35066a 0x226219ac1bb087a))) (q (q (w 0x2274677888f1a66 0x38062e58bd8939f 0x357c0098ce30d0e 0xc9434f8bb51386) (w 0x7a40af81929dff 0xaac13f84e909da 0xdbc66f868918c2 0x42c77d8eff0426)) (q (w 0x1a7c35889cf1842 0x38224e7c3250a26 0x38d45638ba709da 0xc2c6be8e3f069e) (w 0xc944e1869f139e 0x10f40dd81170a26 0x104c1a0833508be 0x223c5e58898939f)))) (q (q (q (w 0x2f625e5c89d112e 0x38261fb8b3109be 0x1a7c33a86b11796 0xfdc2874bcb864a) (w 0x10f45e589ce9c7f 0xd0419a851308be 0x10f42098ab50826 0x10f461a441388be)) (q (w 0x168c61649cf8826 0x3bee2898a809797 0x30da77fcee51195 0x3c8e1078bfb1636) (w 0x273c77d83210422 0x10f422f83350826 0x104e12c8d92866b 0x4c10c800d1ac1))) (q (q (w 0x117e6d38334887b 0x24142408cbf10fd 0xe0c1c08dac939f 0x35863538334997f) (w 0x16542cc86a9139d 0x273e1928e53165a 0x36b622f83350376 0x1ea46e08b2d0ecd)) (q (w 0x223c60a8aad052a 0x384641888971c22 0x3a3e2658b631d1d 0x3c3c17e8b2d01cd) (w 0xf1c47c4efb86fa 0x165247cc3f7147e 0x26cc14a8c15197e 0x148477d88f900ee)))))) (q (q (q (q (q (w 0xc147478b311c96 0xfdc0858c2d0436 0x272435489c31c22 0x36b41928e710b46) (w 0xcd41a081bb022e 0x132a65fcd6108be 0x353e0698ce91a9e 0x31844da82ab03d1)) (q (w 0x1b1406780c5182a 0x1ccc34e82d71006 0x142c2888bd50b96 0xc2c73886a91a9e) (w 0x353e4bb89c3061e 0x20c444b8b13111d 0xb0c3548dd31a9e 0x45c65f83250616))) (q (q (w 0x32fe19a8d610682 0x2f6414a8dcb19dd 0x1b1410d85cb182a 0x1a1434186a919fa) (w 0x45c2898bb50d3e 0x37043b34d4f864a 0x1fc460a82950556 0x38243628831112e)) (q (w 0x39c4354869f0d0a 0x32fc6a783250a26 0x32fe6b083350682 0x8a4577800b05ad) (w 0x1a7c3428cfd0482 0x144c1928d4f976a 0x117c19a81bb139e 0xfaa4e7ccbf1ac2)))) (q (q (q (w 0x17043d4821f0ab6 0x1d9c31a83070b86 0x122c24784871462 0x225c2cc85950b3e) (w 0x3ad444a88991062 0x87e47088911136 0x2bbc62e868505ad 0x8ec3628c14860f)) (q (w 0x18d667e8cc707d7 0xc1e0858307041e 0x20e2448c923107d 0x3bfc448868b1246) (w 0x8ec60a83550dc6 0x331c6748a530452 0xc1c185830f0586 0x117447081bb043e))) (q (q (w 0x87c2898d4e843f 0x358465f89cf064a 0x117c19a83411ba6 0x3b1a10fc3350d56) (w 0xd544914307864a 0xb0c1668cf3182a 0x1f541928dd315de 0x1d5c3df8798866b)) (q (w 0x16642ca84830ac2 0x87c3e487db064a 0xd0610f87c91ca2 0x117e6308f0d19c9) (w 0x45c1da8b8119c9 0x38945534891843e 0x87c448831b0642 0x6bc77c8f130eae))))) (q (q (q (q (w 0xd0610f81170682 0x17845778ce915c9 0x35dc448c5ed0bd6 0x1f2c1928bb50d3e) (w 0x1f1c1a085130a32 0x117a44ac21f0f92 0x34dc665445f83ca 0x22542b0879908be)) (q (w 0x1f5c24085d90fb6 0xc945da869f1122 0xd0428985190f96 0xd0610f87c90f8e) (w 0x3be4789845f0ead 0x87c08b83411123 0xacc55e89fe8683 0x3b2c4f084e50a5e))) (q (q (w 0x17846fd83cb176a 0x3cd419a43cb864a 0x225660587d8866b 0xf2c3e9862f066a) (w 0x1f043e881171ba6 0x3c0219ac341043e 0x117c5574923843e 0x87c19a87db1246)) (q (w 0x33a42d589bc866b 0x2ed41e585ed15de 0x300222fc3250d3e 0x338c1f189450926) (w 0x26f428784b30a86 0x3b1c1fb8e091662 0x2ed459c8a810bce 0x150e22f83250d3e)))) (q (q (q (w 0x176469b8d0d0ead 0x1f2c22f87d7176a 0x224419a85130a32 0x87c08b87d10682) (w 0x17c46748d049247 0x150c4918b8115de 0x2ed434f87cb08be 0x224419a85130a32)) (q (w 0x1f1c3e88117064a 0x278219ac341043e 0xd0610682b30bca 0x392222fcc290fad) (w 0x1aa43e6845f165a 0xcd410f86e11122 0x33f222fc325022e 0x1aa434286831c02))) (q (q (w 0x14645da869f0f96 0x87c353845f0a26 0x225222fc325066a 0x189422f87d30d4e) (w 0x374c19286e10fae 0x288219ac335043e 0x87c19a87db0d62 0x1ae43588cda88bf)) (q (w 0x1f5c2ff86750fb6 0x144c5da869f0bc2 0xcd43ed87d508be 0x1c0c77c445f843e) (w 0xcd408b845f035e 0x150e61a853c88bf 0x1f6422f8e190fa5 0x87c19a8dd30d5e))))))))) (q (q (q (q (q (q (q (q (w 0x87e19a86ab064a 0x202c5348e970fe1 0xd0476586811dea 0xc1c2f08dfb0d5a) (w 0x362c06b8776866b 0x305463082ab03ca 0x38ec1bd8d8a81af 0x1d4c06b8d0f0eee)) (q (w 0x1e5c3c88793169e 0x35e10f8dd30efe 0x20f44648dbf0ee1 0x2b143b743419ba6) (w 0x1d74687875488bf 0x2b143ba46e1958a 0x79c1a0845f0dc2 0x2a2c60a8c61052a))) (q (q (w 0x25641bf8eb88683 0x26443a887b488bf 0x234441e88c908be 0x25641bf8d8c88bf) (w 0x1c0c56087b28e07 0x7ec6714703919a 0x200c0068891802e 0x25641bf80130432)) (q (w 0x3dc3568c82912b 0x1a040d1830b1c8a 0x248e74d8975059a 0x1dd403c82a302f9) (w 0x79c0bec6e11082 0x248c1c5827d1856 0xd0422f8703112a 0x374c19a89c301ae)))) (q (q (q (w 0xbc2828a6e81af 0x1b86331869c866b 0x273e11285e919c6 0x6fc76a88950ea5) (w 0x3be24ffc1af18c2 0xe2a510cd8b06f6 0x9f451088951246 0x270c0d78c610772)) (q (w 0x36dc4524923939e 0x35c36b862b0d5a 0x87c6e989cf1246 0x2886356878a81af) (w 0x29be0f18be90761 0x39ea553c38b0761 0x36f47694aaf8d1a 0x1a942f083cb176a))) (q (q (w 0x168c3c2878d0797 0xbe40938c6097d3 0x37ec5da8c531da6 0x87c5f48c018bc2) (w 0x32246c54be981ae 0x30a63bb8e3b03ca 0x1e445a78d0f0ea6 0x31763bf87970f26)) (q (w 0x32264e188951515 0x1aca0becdd302f9 0x13247708d7313ee 0x355429585cb01ee) (w 0x89c59d869d0616 0x68c17c82eb0436 0xee414a82ab0716 0x1c0c22f817d03ce))))) (q (q (q (q (w 0x317464489c30682 0x35c738821f17d2 0x346c2948e2082fb 0x1ed43d985ff052a) (w 0x6bc0db8c1f0772 0x31744e48c8902fa 0x87c06b8e7117d2 0x17845da40d79ba6)) (q (w 0xa5450d83b282fb 0xd060a882591b82 0x4146aa866f0a15 0x223c1a0883088bf) (w 0x5f2381c8970ece 0x305250dc0d70a26 0x382a5f4cedb05f2 0x79c6158c6104fa))) (q (q (w 0x22945a78768983f 0xd446d98f311156 0x317464486ad1392 0x286c06b85131502) (w 0x248e10f89231ba6 0x1d9c65fcb4f1139 0x248c665c985112e 0x144c7638bb50b6a)) (q (w 0xaac1c5492381ae 0x248c0f38c2b18c2 0x2a0462e8c8912ea 0x87c50d80d70a26) (w 0x26cc1198ee69247 0x332c36c8ca90dc6 0x172c28689cb1536 0x2fa467e86890436)))) (q (q (q (w 0x270c4e485b513fe 0x2a0462e8bb50d3e 0x87c50d80d70a26 0x322460f89231ba6) (w 0x87c540869f18ba 0x35e50d80d70a26 0x225c3b38cbf1131 0x143660587948467)) (q (w 0x78c64482471855 0x33f2491c95918a6 0x31824ffc9c31636 0x34446144a1b86f6) (w 0x1e5c5c08aef0586 0xe3c3024a818efe 0xc4114438f820a 0x2e06287830f1537))) (q (q (w 0x83c10682b1154d 0x2bbc6358cfc954f 0x1d4c1a08a20983f 0x374c10f877f0f22) (w 0x143406b821f1502 0x366410f8dd30f1e 0x2d3c3b6434181ae 0x143646188c71182)) (q (w 0xc3c0828aeb0465 0x1436159823b0a1a 0x32240f18d990772 0xee41588c889443) (w 0xb347944a8183c6 0x288262ecaef1853 0xd0406b8dd31502 0x231c68887b09443)))))) (q (q (q (q (q (w 0x33a434f4a819072 0xe3e5778529071e 0xe3c57585890465 0xb341a08d991ba6) (w 0x288457782c31502 0x14341d9423381ae 0x83c106838b1b32 0x35c6e98233071f)) (q (w 0x3172119ca210682 0x79c1da83b904fa 0x288411981e7154e 0xc3a119c34101ae) (w 0xed409382bd1d9e 0xbac59d869d1a56 0x2bbc60f82ef0426 0xd0406b8dd3071e))) (q (q (w 0x318215eca210466 0x2a9c5778c1f05d6 0x8cc51082bd03ce 0x1d5a06bc0d70682) (w 0xac43eb8233943a 0xee4672829519e6 0x1de40f189591516 0x35c3ea87db043e)) (q (w 0xd066318dfa857b 0xd041c7c9f30fad 0x1e641b187d50ac2 0x35c15e87db0f82) (w 0x14362948c388683 0x4d476e8aa70be1 0x144c2968595035e 0x1af433a8b3b0d3a)))) (q (q (q (w 0xaf43cc856106c6 0x1de43e087db0682 0x35e192821f01ae 0x1a9c06b42bd9b4e) (w 0x1e4312861a8683 0xa543a98edb0682 0x1de46e983b3165a 0xe0c5de82bd0f26)) (q (w 0x1e42296c21f01ae 0x1d4c1518079122a 0xc6c1908d8b1c4a 0xaf43c986250a5a) (w 0xe0c5de87790efe 0x14b606b821f1ba6 0x144c29088f91df9 0xaac6c586851676))) (q (q (w 0xed41d981e9014a 0x1de477b878d01ae 0x1a343c482bd0a5a 0x1e54345878f1ce2) (w 0x362a0f4c341043e 0x39c40f4838106fa 0x1e5406b868b0f1e 0x374c371821f0682)) (q (w 0x87c15e87930c4a 0xac475941e9864a 0xee453387af06fa 0x6bc0db8ed5076a) (w 0x1a342aa88a8857b 0x79c4b64589955e 0x143473785890e06 0x369c4e483230d52))))) (q (q (q (q (w 0xd046d389c9180a 0x374c06b852d03d2 0x3ad42948d4e8c37 0x369c58b47038646) (w 0xd0430d87031ba6 0x1b8a30dc0d703d2 0xaf430d47038e06 0x7a4191852d01ae)) (q (w 0x1f2c3538bac857b 0x7a41918dd30a1a 0xaf406b87d50c56 0x18bc1a087028a5b) (w 0x35c0f4852d0fa6 0x1d4a06bc2bd1ba6 0xecc0f282950a8a 0x1e4c1928371076a))) (q (q (w 0x1e143c685a30796 0x1e5c06b87910d5e 0x306c35c41e9843e 0x1ddc2b08595057b) (w 0xf2c3c985ff03d2 0x35c3c886af0b46 0x87c3cb878d0f0a 0x27cc3c841e9864a)) (q (w 0xd541b887770ac2 0x2ad43c98bfb182a 0x1e5c0f486af0a86 0x30020f4c0d7043e) (w 0x2ab21a0c3230d5e 0x225c44785ff057a 0xd442c4889d1132 0x27246e98e6f0d62)))) (q (q (q (w 0xc8c28680d7177e 0x1abc1a089c9180a 0x35a15ec0d703d2 0x3c8c55a43cb8d5e) (w 0x35c19189c30a86 0x7a615e81e90796 0x6bc77b837118c1 0xdbc5fd8eb2857b)) (q (w 0x270c6308c2b06da 0x6dc15e8323177e 0x7a606b81e9035e 0xaf611282470ba1) (w 0x78e1b881e30761 0x35a1e5c36f1e55 0x1f4a0f4c1e90d56 0x1f5431583411816))) (q (q (w 0x1de435787d91ba6 0xd060f480d7043e 0x1f2c345850d0fa5 0x1f5c3128bad0dc6) (w 0x1abc3ec8dd30682 0x35c10f87790646 0x1a343e541e983d2 0x35c35581e8843f)) (q (w 0x310433f852e81af 0x7a60be8dfb060e 0xdfc1598f2915dd 0x76469783b50772) (w 0x23043478896860f 0x19241a88acc8647 0xab460a82850d5a 0x28941668daf1e52))))))) (q (q (q (q (q (q (w 0xd0606b81e9060e 0x2a52296c20d1401 0x14b41a045458a32 0x7a41838a25059a) (w 0x141429741e981ae 0x3104769830789ca 0x5f42f08dfb0d4a 0x10cc6ca43418b46)) (q (w 0xf146ca452d878e 0x14b423a84710122 0x16260f483408a5b 0x34bc1dc82b3183d) (w 0x434296461b83b2 0x190c3598d271ae2 0x29dc59d869d0a26 0x307c17583b305de))) (q (q (w 0x35c30d8a251406 0x7a406b861b1b5e 0x19b415e41e98b12 0x2e9c11283b915f6) (w 0x14b606b81d903d2 0x16263c985191131 0x186e3aa848f0f69 0x32a2381c9f3114d)) (q (w 0x225a3cbc47b08ee 0x1e5c2cb48f999f2 0xc2c184819f0b96 0x144c683869f0cc6) (w 0x2e9c35683510a6e 0x36bc0f480d7139e 0x2e8c41e452d8a5a 0x914420875d0f3e)))) (q (q (q (w 0x1e5e0aa89608a6f 0x91c11d86e115f5 0x35c0ec83b9174e 0x1a3c44c46e183d2) (w 0x1a3c3d449619186 0x28065ff89cf8f62 0x280e3bf85191061 0x1a7a371ca010dc5)) (q (w 0x289472985130cc6 0x2b0430d466381ae 0x15dc4684a018b32 0x186a2bbca010eea) (w 0x1ea24f7c58d13de 0x1b8a500c7770a32 0x280c34f867513de 0x23842bb85131e0e))) (q (q (w 0x281c11446e39b5e 0xc3c6638ce914a6 0x7a433186e30222 0x1b8451282cd1b5e) (w 0x36bc29b80d70a5a 0x2e9a296c1e90dc2 0x76469783b91a5a 0x14de29681e901ae)) (q (w 0x289476d82eb0765 0x2fa434e466393fe 0x27c450046e198a6 0x137c7258a031e0e) (w 0x2fa467e86890b96 0x15dc289869f0cea 0x14dc2d18daf0dc2 0x14dc331852d03d2))))) (q (q (q (q (w 0x7a606b81e90a5a 0x6ac0aa8a291b29 0x4346ca452d834e 0x862296cb730a5a) (w 0x14b41dc8d2f0562 0x14de0ef8e3b1be6 0x391426d85e70a5d 0x44416689750d3a)) (q (w 0x68c17c8a250616 0xee4155838b059a 0x7a429b81df076a 0x21c642457781ae) (w 0x365411387268cc7 0x27be0868b988dc7 0x38ec7868d2f0431 0x34e44f78df31b2a))) (q (q (w 0x27c606b81e903be 0xf546ca86630d65 0x1a7408885e70a5e 0xbe46988a250d3e) (w 0xee4155838b05d6 0x77c6a489ef18c2 0x35c0f4857713e2 0xe2e1c68a4a83d3)) (q (w 0x250c644823b1855 0xc3c1668c611856 0x15de0ee80fd0616 0xed41dc82f71285) (w 0x3f40ee85771246 0x14dc356817685ef 0xb0c706453796e6 0xc2c3f0893f0e8a)))) (q (q (q (w 0x6ac02981431a92 0x328c29b8923034e 0x69c0d5805305ee 0x35c0f481dd01fa) (w 0xbde04888f683d3 0x14c04b8b5b12e5 0x2ce406880ec8a6f 0x142c2788abf12d6)) (q (w 0xdfc4c445778222 0x248e0aa81a68cc7 0x4440d385370355 0x7a619281e88a6f) (w 0xd0619283410a85 0x1ca4335881b0fe9 0x1dca40dc10701de 0x59c56549439b56))) (q (q (w 0x936126842092d7 0x352a210c6a71579 0x3f46c449898222 0xd0e122834293e3) (w 0x34024ffc01518b5 0x160c2304a0189e2 0x281e0ea8ada88c3 0x2d92510c1d71be5)) (q (w 0x32c4eb4a25863e 0x240e376890293af 0x309a4aac5ed12a9 0xe444724a4b8af2) (w 0x29de6d38c3491cb 0x182239ec5a70e79 0x15e464746098b52 0x182e2d4860a9503)))))) (q (q (q (q (q (w 0x1d2239cc5790e71 0x6f470347498c62 0x2a9e0de8dce952b 0x2c92286c32b0a19) (w 0x18c41474aad8d1e 0x80e10185de955f 0x335a2efc2151749 0x162c54f4abd842a)) (q (w 0x2a7e31589e48b17 0xb82566c32518a5 0x270c58d42e18af2 0x2a4e4e18a928af3) (w 0x724fec62713f9 0x644ff401d83ea 0x160e2c18c9493ff 0x2c4a56dc0d315fd))) (q (q (w 0x91468a4aeb848a 0x271e69189c695f7 0x162a55ec2af1579 0x1b7c145458b8732) (w 0xb860db82e08517 0xc941a08c010a85 0xde1ec80368683 0x7a41a0c6af0681)) (q (w 0x69c65681aa8a87 0x146440d4aff97ba 0x206e08689f11226 0x2c4e086810703f9) (w 0x83c5fd8241186d 0x1abc0ef86e1156a 0x2c5e0f480d70a86 0x18e424785ff0edd)))) (q (q (q (w 0x165478385890c7a 0x27240ee81df035e 0x7a435883510a86 0x4a58dc0d703b2) (w 0xa5411a8c1506da 0x1ac40cf881b1636 0x168c58281dd1a12 0x1abc58b86e10bb2)) (q (w 0x35c0ef854303d2 0xf744e58b509037 0x2cec607868919de 0x172c2ca85130b12) (w 0x206c185830f0592 0x7740ef81af0dc2 0x1ac41a885430d5e 0x2c5c06b81d903d2))) (q (q (w 0x66c1a7830a8d13 0xc940f480d70d12 0x2e9c1b68c568d13 0x150c0f483b50772) (w 0x4c371481b8d12 0x2fec55a8219162f 0x31846a483b906da 0x35c40d83cb1386)) (q (w 0x1abc344854303d2 0x28021e5c32503d2 0x4440ce816b1976 0x15e42e580a68d13) (w 0xc3c16482d10dc2 0xc940ef81110616 0xf2c2a181e901ae 0x2f0c01589a88a87))))) (q (q (q (q (w 0x7a42a18afe8dc3 0x1abc06b83cb0222 0x15543aa41e983d2 0x241456283cb8ed2) (w 0x9ec6c745438b2a 0x206e35581e884f7 0x1dfa2a1c6a90a85 0x18d24d4c75d039e)) (q (w 0x369c192820f1ce2 0x8646a38b168c6b 0x77c55d854295ff 0x7a419280d71b4e) (w 0x91451988f88a87 0xecc14a85431406 0x307c10d8aff0702 0x77419289c319fa))) (q (q (w 0x206c31a8da71392 0x34aa2a1c0d703d2 0x150c31ac37d1db6 0x7a46d380d703be) (w 0x8ec57f8c1e8a87 0xee41be838119fa 0x28ce19289c318c2 0x206c51981af0a85)) (q (w 0x32aa2a1c1e901ae 0xc6c6dd481b8562 0x7a435385429467 0x34c54b83488a87) (w 0xd2616b8011019e 0xd2466383eb183d 0x27fc35582d70016 0xc94187830b09e2)))) (q (q (q (w 0x77c6d386350222 0x35c2a181e90d4e 0x352451489728693 0x4440d381ab00a6) (w 0x150c1a4832507d7 0xa8c242434981ae 0x150e6a486e2890b 0x1ee257fc6250521)) (q (w 0xdec1d84b178292 0x3400988909637 0xdb45fd82191e52 0x224613e83251386) (w 0x2b3610782471599 0xbac17c89550d39 0x27cc41d4b25864a 0x7ec1ff4b659082))) (q (q (w 0x8640068013002e 0x2e8e16881fe8433 0x236c461862d1111 0x2e96336830891b7) (w 0x1d725d6cd1308e9 0xc847384a4b9496 0x1c2c0018220977f 0xe0fb86fd058e)) (q (w 0xc2d285a91461 0xa4c13782db045a 0x9645e48aeb1b26 0x2212001c1510c56) (w 0x13045d541f78c52 0xf1c04a8478845b 0x9be00783c5002a 0x116a163cb7915dd)))))))) (q (q (q (q (q (q (q (w 0x5242c1406980d2 0x169603e8aae85b7 0x214001c2450005 0x2de61688d6a9463) (w 0xec25d5c04307d5 0xb546b543b18562 0x25be085896e97d3 0x2fee7778ef10f85)) (q (w 0x2dc059805f03d5 0x30060e7875e97ff 0x302e1468e5f0525 0x1dfa60dce130f01) (w 0x2dea613c82903a2 0x42c51e4c3583ae 0x76c4b34c3785a2 0xc44069892c92cf))) (q (q (w 0x314e70988c69873 0x1cd262bc08f18d1 0x32bc3d04c5b9442 0x1e840ad8ecc98bb) (w 0x318e61f87c3036e 0x3a9a4f3c10513cd 0x55c3a24c6b81fa 0x30043c04c8582c6)) (q (w 0x36c0f081369913 0x3f40e28780991f 0x6bc0aa81ab0f42 0x3b0c3e14c9580a6) (w 0x32b616183429957 0x32be0b2866b12e5 0x32ee0aa80fd0eed 0x212a65fc10b0ad1)))) (q (q (q (w 0x7043cc4ccb9d8a 0x1f22655ccab0396 0x1f4a66bc8470382 0x211a66dc8510382) (w 0x2a36429884b151a 0x56c672c1c10e41 0x2502677ccab18c6 0xb8c1d14ce599ca)) (q (w 0x33ce276819285c7 0x132c1ec84db1a69 0x214431388529a03 0x343635588589a0b) (w 0x343e39186270e95 0x1c42680cd0113d9 0x1c42688c7c312e2 0x1e9449f4d138122))) (q (q (w 0xbbc17586cc9a2b 0x2ee44a34d1b85ae 0x34b61ad8d929a4f 0x11c20fbc1f71181) (w 0x1d443d048c19412 0x189c31688869a63 0x14c37941f783ee 0x5a46574d3580b2)) (q (w 0x7443a94caf89e2 0x7045704d4783a6 0x3212207c737081e 0x318e63181670396) (w 0x6ac0e581d11975 0x32160d78053192a 0x3256655815f19dd 0x5643a2c1cb0e89))))) (q (q (q (q (w 0x1d7a642cc851282 0x33be75287a10392 0x1f463e881c1109d 0xcfa6a5c4991bed) (w 0x353e1d188f391e6 0x26b26b0c5a30bad 0x2c37049ad8016 0x175434c830c8dc3)) (q (w 0x11da338cc2d0ce2 0x3a40c94d7380ae 0xf141e384709aef 0xf241e285089b13) (w 0x363e12c8b3c9b17 0x3bca6d5c2951679 0x16c43224dad855e 0x18743244db38b5e))) (q (q (w 0x28360858a0c9b6f 0x2ce42a082011859 0xa8431c454187ee 0x2c0e5818e709673) (w 0x1f9229bc38b0a6d 0x43c5cc446f88de 0x36ee5a388b69733 0x1e4a5ebc10917ad)) (q (w 0x10da6dec771039a 0x17846114dbf8012 0x20f45c288409b97 0x1b326e7c79f1076) (w 0x13a43394df3959e 0x10dc23c4df789ba 0x322e0878c8a9c03 0x381e45b887307c5)))) (q (q (q (w 0x6b2704c35d13e5 0x29d42d24e0b8126 0x37da706c775111a 0x22aa708c9af0402) (w 0x188c4644b17962e 0x1c0c4524e199c62 0x388612c8aae8e07 0x391601580270a1d)) (q (w 0x1d2c3f68da50fe9 0xc42724c1130e42 0x142c67a866f19ce 0x392663284f11c92) (w 0x1d560de81b50ea9 0x192250bca170f85 0x1cc4c04e4b9bf2 0x143c72284009303))) (q (q (w 0x17ac728c1110e22 0x6046d98a8f16ea 0x2e320c0c6a70aea 0x75c0c08b8d806e) (w 0x7ea0c0c6a70aea 0x3944188815519ce 0x33dc260866f0222 0x2a3c2ba8b750bd6)) (q (w 0x36da337c6a71b66 0x3842673c663056e 0x1374510850b0212 0x19bc2278573006e) (w 0x1a9c2ba81811916 0x322c5eb893e8303 0xcac22f466f9442 0x36de0c081ef08bf)))))) (q (q (q (q (q (w 0x19842b983af0d3d 0x2a3c5ba8cf709ba 0x2e346db86a71b66 0x2a0c3e143af8d4e) (w 0x212a708ce2d1b6f 0xc4c70887cd1346 0x19842ef869f052a 0x33dc00984a509ba)) (q (w 0x39245ba85ed12ea 0x6042a68a6d0e6e 0x1a9c5c68db3151e 0x363412c8db48cc3) (w 0x286c6dac2b3052a 0x192447d8ddb0db2 0xebc33086630c3a 0x2e340c082450aea))) (q (q (w 0x109c55543af8d4e 0x223445587750c52 0x1a9c1d787db119a 0x214a1d7c0730302) (w 0x70442546618382 0x4c26e8abc9c23 0x2dd42f6897519ee 0x36cc547854d1c92)) (q (w 0x6060c083af0d4e 0x13742748b0b15c9 0x604227849d0ae6 0x1fda0c0c3af0d4e) (w 0x2f8c401844f1bee 0x5c0068d5d0026 0x18744f0824b19ce 0x1efc0f28d2314ba)))) (q (q (q (w 0x92e35382b71c4a 0xebe423835d1e41 0x1cc72a449d94da 0x322c60787348f7f) (w 0x12743df81d71442 0x74c3b247bf94da 0x27cc3b84be3908e 0x321a673c35d03a6)) (q (w 0x339e673885511ae 0x37de3b481d31095 0x214c724c1d30edd 0x1d2a673cca919ce) (w 0x288439a89411c12 0x1efc0d78c8b19ce 0x6042ba854d17ae 0x1cc2cb47bf8d4e))) (q (q (w 0x2496122892499cf 0x1204729cda50fad 0x389c7888e5599ce 0x12763538a6d093a) (w 0xe3e1ae81c1071d 0x109c1c787630f85 0x384670887cc871f 0xe3c330c6610fa9)) (q (w 0x127466b8e11071f 0x12760c0854d0f7e 0x7043ba866f0fb5 0x120467381af03a6) (w 0x127444688d110b2 0x1a9c2ba854d14da 0x3b9c643449d8302 0x1fb45108ca91b36))))) (q (q (q (q (w 0x19be03988871112 0x1efe2408c5b1951 0x389e03986e70b2d 0x19bc37387bf0b2d) (w 0x1abc5eb81d91916 0x206c6c8459780e6 0x32a471281e51436 0x397e3e4887f0afe)) (q (w 0x389a72ac54d1ca9 0x153472a88a70902 0x12042bf4e278dce 0x389c3ea88a51192) (w 0x15d42a685971cbe 0x322c33745978d4e 0x502337c6af17ae 0x36440a0c03b0666))) (q (q (w 0x1e1c3b289591c4a 0x19bc3e481bb037e 0x73c3c9466f835e 0x28840d3877101fe) (w 0x389e0d7873502aa 0x17fc31d8b7f13e5 0x3fc0e7879096ff 0x55451081a70ede)) (q (w 0x1efc7138b7f0e96 0x6bc5eb8c8b0dce 0x1d8c3eb47bf9c32 0x397e2408b7e9cab) (w 0x1b9c0d784271caa 0x395472f88a69cab 0x363272ac6e7035e 0x1dbc4ac8e250282)))) (q (q (q (w 0x1f540dd81bf0f22 0x19bc70c87bf1caa 0x15d42a68597035e 0xa8c70641418d4e) (w 0x24fc5108775104e 0x1abc3538bd71916 0x165c3b187da8b2f 0x109c2408ce7035e)) (q (w 0x223445588d11a52 0x60424e8141119a 0x1a9c2ba854d048a 0x288464587e08283) (w 0x74c673418183ae 0x2f5c0c0449d8906 0x37c439641818d5e 0x13c42c18535029a))) (q (q (w 0x11f421388350c9e 0x1f040e08ce708fe 0x15d424e875d0302 0x1b9c419882f1076) (w 0x1dfc353854d1082 0x20a403986af0282 0x53622f81410d5e 0x187453482b30c91)) (q (w 0x6bc4d4866312b2 0x1d745c6848319ce 0x15d42a6814d0496 0x50442086e7105e) (w 0x20a20a6c6af0d4e 0x2dfc64389f3073e 0x20f42408ce7035e 0x21043738629029a))))))) (q (q (q (q (q (w 0x15340a0882f1076 0xfaa0a0c6af0d4e 0x1cc593414d8d32 0xe7e34c8d2e8303) (w 0x117e4558da50fb5 0x12760398a6d1cad 0x1d2c0e98ca30edd 0x54c6cd8bc910a6)) (q (w 0x6ac0d3807702aa 0x14d603981af01fe 0x1e422cbca4f1095 0x53230ec85303a2) (w 0xf7c547849d035e 0x5362718573089e 0x50224ec07315d9 0x22320a6c6a7029a))) (q (q (w 0x16521d7ca6d075e 0xd74381466f80e6 0x328c51647039096 0x54c3ac8e2710aa) (w 0x14d40d581a700ee 0x3bb229ac1af01fe 0x1cc213853515fa 0x3fc4ed874a8a6b)) (q (w 0x1dbc3c88a211946 0x14d442981d303a2 0x144c24e81af0e06 0x14d457e88d08a6b) (w 0x1abc2a6814d075e 0x29b40a085750a26 0x103a0a6c0730d4e 0x1cdc5fd82af1d36)))) (q (q (q (w 0x144c1238a6d0cde 0x153454789c70d4e 0x138c2b9844f07be 0x103e0a686a70282) (w 0xe3e381838f0cdd 0xebc1c7845f1199 0x1534536814d081e 0x5360a085130d4e)) (q (w 0x4c12c85a50035 0x36446c6800d002e 0x91c14a8d9b073e 0x92c54789c70cc6) (w 0x113c1ef82450d5e 0x15d40ec84e30ae6 0x16521c7c0730d4e 0x34ba1d7c0731a52))) (q (q (w 0x3c346c8432f865e 0x73c3b28e25065e 0x15341d785290f0e 0x3c3475c440f8a26) (w 0x12046548e25065e 0xe3c694840f0b22 0x1a9c2ba85130a9a 0xcbe039814d0282)) (q (w 0xed40c282cd05f9 0x36d41bd86990d26 0xab447d8ddb0db2 0x9141258a8f138e) (w 0x15cc22783df0aea 0x5340a084e30d4e 0x15341d74185865e 0xac405c424b8a26))))) (q (w 0x38944ac8d910076 0x6fc0dd87650f0e 0x15d43e4824b035e 0x138c2b98457089e) (w 0x497 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282282671486287045049010348046),(2,3874275668825586860071),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,1115158413742489773173568690765327174625009678),(15,149741191130553662249109534473439156699170),(18,109412682498185),(25,532374065546827429634485895303),(27,117112015798416),(33,118209916428351),(35,10048938883754731715258243558865563937642545037318),(36,117660630597718),(37,6308741166),(52,71334740861516989502693515),(57,95),(58,918845935957803149),(83,968382784086392978),(85,71334740848004539675189385),(94,127008023109785),(97,8117414157133615882380),(107,869281598091804719),(110,64383048328715367900954771),(118,62265546468405657786728582),(153,38688024583653881232490513),(154,86871888756769),(160,73450397984372782437875906),(165,117570471193471488694116358),(166,601705660287977325182844403771),(167,4722897966455855734831),(183,10603716638),(184,1080950780377014302),(185,981886983952629915),(186,4243246592293017018410),(190,132506655064257),(191,9135411188751258165245873797788206449078548275226),(192,414381198463688733),(194,601711705027769378518465003579),(196,8929264583050610270409),(208,10066747431),(209,12685058214),(216,38991215381850356149624857),(241,7121285486749087408281),(244,1135013217560150063),(251,15436726383),(252,531485236149411875),(253,873790146729820294),(254,873792345753075846),(255,873796743799586950),(256,124804368777350),(257,108808046640766733246767149),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(268,571997215260455925765106925736),(271,963857189662777374),(272,1324114368224616454),(276,126455112851590),(278,1094501717474140307),(281,47757883100083163761082398),(282,869297544769175725),(287,15436406921),(290,516155),(293,5111761498140273220885439961088078),(294,128103306305670),(295,70124486732194071539032209),(302,10994736881380184383498),(304,12483657899),(305,11544125578),(306,12483649674),(309,932325396946477086),(311,113812540997776),(312,563001636373930013),(317,1067478468093370536),(321,41875144472763757057525538908229812372),(325,33550089841283958229434394),(350,127008761061545),(351,131954281685136),(352,8080610766820489085070),(355,126456186683569),(363,1089973376486105234),(365,3948017612972643278877),(366,127008761307337),(368,576510785451450397),(369,316950432973709795521815027744),(371,21270183516042084069223398876610363458),(379,69823878766430176404488331),(387,9039881987201338376343),(401,126458199466090),(407,601705660287977325182844133435),(410,119310837670039),(414,121510666264714),(415,32989308665882),(416,138554639917243),(417,32438948806682),(419,133603213639815),(420,106111462785071),(424,138553096110173),(441,1139516821147680944),(453,968361891486384273),(454,968361340858146959),(458,101167217819795),(459,12483543103),(463,8597160125582810538141),(468,6936818042713054355603),(470,8412557571908487667847),(472,7121289990348245041297),(485,981870490338172944),(488,14794739153262386675778),(501,118209849327775),(502,12027736546106405347334),(511,8523413693231168536710),(512,1035941177416278150),(513,69521130771167260737863874),(521,481918149437284378),(528,133606837706953),(529,65289669010057027776749704),(532,517963990832963654),(533,262473514573395310948597170186),(538,119860593524939),(539,119860459298954),(540,119860593516682),(542,1026919682631073959),(545,1049465171377447046),(560,481935193277063238),(567,623994928667391452268266717384),(578,4612194984014454841361),(589,8892357580805304238225),(590,119305602301984),(600,15503794329),(610,1089990970954121427),(611,981902380739747986),(612,1089988771796639890),(613,1089990970819895442),(614,1089990970954113170),(616,282280555386464868729791021074),(617,562985691508981786),(620,8412683685340961161351),(629,465519862336850895076083253388),(638,127008761307271),(646,15503909017),(662,73449401707039624707416202),(665,4243215057748501389391),(667,8523364123945299230854),(670,1085493966987026600),(671,7674638247921580048399),(672,69823436044572409723961478),(673,8523269561547331199114),(674,3210089287832788213777),(676,1035947225669755014),(687,15052993575241854238749),(689,2515266406971510306941989988876316),(690,7969961829218715820106),(691,66196547657538609962229900),(692,102815478497427),(695,9335079443521531822237),(698,138553297944732),(699,599232802450168613913679233162),(700,76171255940843680185090215),(701,720663362090942603),(702,64878769987646),(703,562999986569347103),(704,517964540790104138),(705,481935743771074586),(706,4243161012903637934105),(707,4353827965996922167366),(708,1080981568514555993),(709,576525628791447583),(711,4381532836666137127547448691654735),(713,76473561164692741804105885),(715,981890282084319265),(717,4058765635257266298927),(720,132506990534857),(721,1982691),(725,118761685926035),(731,316948619769650501590033653808),(745,8560329705974465749190),(751,8892285521011236274349),(753,1085494517279621265),(760,1080992019110232232),(761,4612167939325604257818),(764,486447588594638895),(770,8486470663288825249942),(772,277331515939597768003812868140),(773,307042076882487431396084695084),(774,13429788193594314162220),(779,138554573168844),(780,138554573168812),(781,1080949682140225564),(782,105563317682209),(794,1139542660073562256),(795,4612194985665668907088),(811,1085495067505270953),(816,105563720335393),(821,87421308977238),(823,70374918914080),(824,4929197527577664523124847410462870),(828,65288783237531982642380848),(829,66498926925102680015872140),(836,599227965676762812595817373842),(840,1837534076560261206),(850,132506655146182),(873,138554639777961),(876,927828394320977935),(878,6161707950666083065898),(880,8929206034601757237383),(881,8523269561547263983754),(888,14351864145614343323654),(889,8486466158039661658246),(890,122406174417886809864421391),(891,14315123789751604543522),(892,15089887040847405711394),(893,3318025),(894,14499591230488700059682),(895,14647165183078376472610),(896,14794739135668052885538),(898,1040445877024596103),(899,720663362091032723),(900,3186987),(902,14647165200672710262850),(904,118208171557006),(908,80273610948675),(909,932332543839166510),(910,3318087),(911,14942313105852063088706),(912,711649014735487006),(913,1035908187906162790),(914,15052993570294320398402),(915,873799493921005706),(916,1089951383434608754),(917,132506788880518),(919,118761685827737),(921,16980443317),(922,1080944184179867760),(923,105563720646689),(924,576510785988321309),(926,31738066224962816010682402),(927,13466420430076284846086),(930,5756041752418271633441),(931,941322696770453535),(932,355820107844632593),(933,80273610948714),(934,1884387),(935,562985691509096496),(936,4612167936026263920666),(938,702640711069343775),(940,62127709175822),(945,414381198463688735),(949,810742502202146832),(957,684627416971264024),(971,932333094467510411),(973,576509136116899857),(978,68725584363552),(990,517964540790104090),(1000,125906967576609),(1006,932353985255563403),(1008,837749804301860922),(1010,9003092098339969892552),(1011,114363101438023),(1012,3948067152569081397327),(1014,927821796849270862),(1016,963869287847886934),(1018,981864992377716826),(1019,64080595611984007657504902),(1021,138553095700573),(1023,97866602373255),(1025,1026919683100868776),(1027,138554572808238),(1029,1135006073687965820),(1037,106114214789265),(1096,1135013221654552753),(1098,8412584596254762442905),(1120,72846193301955953345216706),(1130,13429788191944845393964),(1131,105562780868657),(1132,62127709175878),(1133,131956832059503),(1134,1026942225639678146),(1135,113813011112078),(1136,16108011631),(1137,33247747651866065744683025),(1138,4722659247634904252433),(1139,932357836364718222),(1140,8412692696941886718105),(1141,576509136184016927),(1142,48383880863775),(1143,8486484160886587252763),(1144,1080990364070625361),(1145,675572933414297626),(1146,972895730972352647),(1147,8523422700980246069390),(1148,117657945587801),(1150,8412670175645416308881),(1151,68916594069877852527411339),(1152,127008089907353),(1153,4169256928722756689952),(1154,1080983767806247005),(1155,8855139778499468304443),(1156,508958440845156369),(1157,12886425663),(1158,8412683683694915035271),(1159,62128313196576),(1160,39881627086777164891029225775240962187),(1161,716157012677836886),(1162,33249407921889691860066318),(1163,12482781247),(1164,134154915471511),(1165,8412584595155989176465),(1166,34156212980577554080808998),(1167,132506722082992),(1168,109962371203209),(1169,720663362091008139),(1170,4722929468561154310176),(1171,132506990731440),(1172,127557778735257),(1173,4722659249833994616863),(1174,1089973375546343570),(1175,87971601793177),(1176,963850593868234838),(1177,4722659249834732945440),(1178,105563720523806),(1179,576511335207272479),(1180,569510450753863020395029332010),(1181,105565599572026),(1182,119859653386330),(1183,1134987379708313724),(1184,864771402066083904),(1185,8929151952371149299727),(1186,1040449725382910154),(1187,8929260061854367105158),(1188,118211795427475),(1189,126456253702278),(1190,1135039611141693582),(1191,116009685147786),(1192,132506655146150),(1193,2089335797133173826439968242941962),(1194,132506789093554),(1195,869282149525782664),(1196,106115020071065),(1197,134154848501913),(1198,124808999395466),(1199,30225248653401504820248600),(1200,1080990368768385136),(1201,932347937941610635),(1202,14315123807345938333762),(1203,842260551761551505),(1204,139104530137272),(1205,932347937874428043),(1206,9335016373882610393174),(1207,120411020517523),(1208,7084265876919165763648),(1209,968356393055764614),(1210,16309223605),(1211,14430003350),(1212,1089988770453708864),(1213,986406526632845459),(1214,576511335677427744),(1215,1040449725382910094),(1216,481935743771099215),(1217,139104530268376),(1218,1049456368438526038),(1219,65289927187888124550340744),(1220,118209446666303),(1221,914317595439652998),(1222,7674777888648294695046),(1223,1035945575462789254),(1224,8855274911783164182555),(1225,1035941174596984862),(1226,8929260079443331440723),(1227,1134992872366907451),(1228,8486340029205837258813),(1229,8929061886975671803965),(1230,927847083804196911),(1231,12886196287),(1232,15503745190),(1233,4722659247634971361311),(1234,80273610948654),(1235,66499000698579723998519450),(1237,1089957978155278366),(1238,8929206034605582499975),(1239,873796744135131270),(1240,8043712772873949134986),(1241,4058499894839288782862),(1242,9334975834338937225364),(1243,1135039612819472587),(1244,972895731307430035),(1245,11342651527),(1246,134702658117778),(1247,133055269232743),(1248,8486340030308973068315),(1249,1876152),(1250,102816686481555),(1251,8892326058356624605360),(1252,1966191),(1253,131955691233424),(1254,1040445877024571527),(1255,1035945572509343772),(1256,716158662750707862),(1257,968361341596418201),(1258,864792845160382608),(1259,846779545826812051),(1260,4722929496602325114972),(1262,4722875450107925749777),(1263,4612217503662865915966),(1264,1135039612819210412),(1265,4722929492202868924445),(1266,33249407921889691792883726),(1267,689133765377704022),(1268,6530642832140206915598),(1269,292768064666468384),(1270,8486470663288824971398),(1271,87971601719431),(1272,87421308977176),(1273,563012083009683516),(1274,936862532081139847),(1275,68916852369334729495330955),(1276,596756917870038290097620090912),(1277,6530723898583773806624),(1278,517972787932512298),(1279,13087531094),(1280,968376734893326470),(1281,963872585039945786),(1282,508942495175229454),(1283,716158662683549838),(1284,8892357580805304344770),(1285,932333094467453063),(1286,8486488680436113498246),(1287,1621361293842251815),(1288,38688024583653332080656413),(1289,5276264235128024588330),(1290,8929260061854367105167),(1291,475416732267655761036686114833),(1292,1103514963975757970),(1293,106115020095645),(1294,563012083009323025),(1295,125908511481958),(1296,87421711687819),(1297,1035930728699945094),(1298,15570739350),(1299,7600923336362504347663),(1300,12349202567),(1301,16376332469),(1302,131951059542065),(1303,1080943079768596527),(1304,282282671486287056044932063263),(1305,139101174407328),(1306,1099010814726774961),(1307,936862535235461255),(1308,576508586428203033),(1309,120409408667706),(1310,126455783800966),(1311,1040449725315760270),(1312,127005942292615),(1313,7084252354570109820987),(1314,118211594215559),(1315,1026942225639629000),(1316,932332544577454225),(1317,56220363837385566910365728),(1318,118211594494102),(1320,1089970077414260850),(1321,968389382498336903),(1322,7084387452663326171179),(1323,1026942225236975816),(1324,4722659249284238778385),(1325,1035915885896949894),(1326,106115020226720),(1327,1135040162575352020),(1328,720663361889640587),(1329,14027399352),(1330,34156212967058508257304590),(1331,106115221528736),(1332,837768498281513018),(1333,414374600655503377),(1334,16913006721),(1335,564558995374124356240726499467),(1336,968391031765778567),(1337,16376332457),(1338,1135009369000632363),(1339,133057081778345),(1340,563014831990095934),(1341,127007620407462),(1342,4353940568632795340862),(1343,73752592532275843088703636),(1344,562999987106209809),(1345,562985691509030944),(1346,563012083009732682),(1347,109413823348873),(1348,132506654998704),(1349,869298094524833945),(1350,65894058092298469361844250),(1351,9298244508218461757648),(1352,4058765635258407313450),(1353,76171255940843680185082023),(1354,4722659249833927499793),(1355,1040449725517127830),(1356,68725584248858),(1357,126457193234599),(1358,114363102093451),(1359,3947882487389488463886),(1360,936862535235395729),(1361,932332544308986001),(1362,62129655570505),(1363,4722659247634904244241),(1364,5866771764703841624203),(1365,4058707078016749789201),(1366,3948071662766516789327),(1367,2914864813214439653390),(1368,11946680473),(1369,132506655146153),(1370,76171255940843680789127336),(1371,914291204677189674),(1372,126455716831366),(1373,1139516820946149533),(1374,1085484071449370769),(1375,1089998115900219527),(1376,4722929484506018873373),(1377,8486479672687237652682),(1378,508958440845213713),(1379,1135041810500378803),(1380,458091013175300982749267083404),(1381,932332544376094859),(1382,1135040159957786793),(1383,1099010816136118481),(1384,1044962122311327951),(1385,1085494518957662415),(1386,118761685926023),(1387,562999986166915103),(1388,114363102478471),(1389,14161477779),(1390,16376332441),(1391,968388282986668167),(1392,864790096045736000),(1393,481918149437308975),(1394,69521204589670402503540930),(1395,806209212203679826),(1396,13356171399),(1397,3948013091778883608607),(1399,126456186683560),(1400,563012083009781840),(1401,1085495067303846033),(1402,50583642456138),(1403,97318121816214),(1404,9335147007963316027569),(1405,35738087718941),(1406,4722875441310759321679),(1407,4169243410226689130510),(1408,127008761381033),(1409,1089998118584795305),(1410,15503999145),(1411,70126220951341723301773506),(1412,127558852665479),(1413,134156593717464),(1414,68725584314442),(1415,7896134267199508103200),(1416,127008023134343),(1417,873792346625597578),(1418,1089990971155439762),(1419,9298140883638609731611),(1420,1080992019110232231),(1421,7121271974300937879709),(1422,113810192195719),(1423,1040455773166289031),(1424,134154714284185),(1425,73752444521417458265636934),(1426,132504104706229),(1428,4722789871818059030559),(1429,118207633956927),(1430,1139516820946133137),(1431,127008023060630),(1432,1040450275608510671),(1433,14497259701),(1434,132506990731472),(1435,720663361956790411),(1436,38689795687284131567771695),(1437,16376332481),(1438,4058576456583313965070),(1439,423388948413816864),(1440,576509136184401952),(1441,4612194984015730270287),(1442,576529477887787040),(1443,508942495779250208),(1444,7933036814230610911367),(1445,50583642456090),(1446,4722897966455654572094),(1447,563012083009314833),(1448,981899081869263046),(1449,563012083009781839),(1450,1135039612819472588),(1451,544759813907237043329574289551),(1452,123617277192009961460531234),(1453,1040449725315375251),(1454,1094507216106094805),(1455,76171218993302443176591554),(1456,869289846577012881),(1457,119861331779735),(1458,9297996744808886403130),(1459,7969822172551096008764),(1460,1135041812513849533),(1461,1085485721589465289),(1462,132504104452159),(1463,1085494518957662409),(1464,981886983818403975),(1465,133603012108435),(1466,9298244507668705943760),(1467,73751411801025943633633427),(1468,118210050850963),(1469,87971601793171),(1470,495454789460271181),(1471,3914901233007582136163586410250320),(1472,8486475169635755163798),(1473,72845418363038630533013646),(1474,4612194984015327404061),(1475,69521130771167260804972683),(1476,569518312424587249826945106114),(1477,58337349238422802915295372),(1479,87421308977198),(1480,119861331747017),(1481,563001635836788765),(1482,259998239548057189669654773800),(1483,1089990971021189321),(1484,968361891486376071),(1485,4243246592293017018442),(1486,8744274665375796093002),(1487,6825871803763126566944),(1488,133603548201023),(1489,873801144060690566),(1490,133605897994406),(1491,8855306451275012636816),(1492,101165741334675),(1493,118208238706751),(1494,62569364289242712597422128),(1495,1139512972655624358),(1496,14497022069),(1497,16175005865),(1498,15571026113),(1499,562999986703556637),(1500,15436767379),(1501,1089997568292323539),(1502,106115489833113),(1503,1089998116370202793),(1504,544757697290793403921059741836),(1505,118211594018951),(1506,7383104138712932523469848743329835),(1507,423388948413816861),(1508,481917598943272974),(1509,1089998117846769830),(1510,1085494517682217105),(1511,34760676084064395415216207),(1512,972895731106177177),(1513,950311204596441162),(1514,1026940026482163906),(1516,8929206035155875692742),(1517,1085473625686147217),(1518,968376734960574611),(1519,127008761372873),(1520,596757225045801650684908077250),(1521,927847086018904097),(1522,87421510377614),(1523,968361341394993287),(1524,133605092688019),(1525,4722875438011351556121),(1526,8486466149785069477952),(1527,9298140900131283918875),(1528,2072803),(1529,1040450275608019079),(1530,63475173277808086433841299),(1531,7194946341361087987798),(1532,1135039612752363721),(1533,105563720712225),(1534,33249408066022474269712398),(1535,4219216619733198953004432920502408),(1536,864770297587572761),(1537,8412710713539151020189),(1538,5829747652923090518063),(1539,4722789871817454780433),(1540,1040450275608092807),(1541,4178651795084069027727252813856806),(1542,596756919013745444710475325472),(1543,62128581632032),(1544,139102717935797),(1545,4243165518152532975645),(1546,12953551024),(1547,117657945448494),(1548,15503917225),(1549,475414918878926339093930704920),(1550,119302380855327),(1551,8929260061856649085096),(1552,127008090284167),(1553,70126220951343373106135234),(1554,1026940025743884441),(1555,864793393237540897),(1556,1094475876534681768),(1557,106114684551321),(1558,1040455773166624934),(1559,76171255945347832521400536),(1560,1135040163179331785),(1561,7969754636150751019153),(1562,716158662750658705),(1563,1035946124345761926),(1564,1089987120783999126),(1565,127008090284185),(1566,864788446711185552),(1567,7084391984856363483200),(1568,1135039612752437449),(1569,35667554925223303713710150),(1570,972895730904776839),(1571,1139542662556877013),(1572,15571026073),(1573,117653717237785),(1574,1135041812513890484),(1575,932356186828841099),(1576,9039931532844889342146),(1577,623991297203883063285142380576),(1578,932325396946477102),(1579,932333094467477649),(1580,123616834470152191827386402),(1581,72541415948638605697663088),(1582,58034195243617188531666970),(1583,127556033904821),(1584,12953551008),(1585,7084391984856363483169),(1586,133605160050835),(1587,1085494518219399373),(1588,87971601784974),(1589,689133765377703966),(1590,932333094467453073),(1591,562999987106488352),(1592,33248374904215516744073247),(1593,38689795484596856615723040),(1594,50033685176349),(1595,122105197422654854925770786),(1596,118760611709065),(1597,50033282474013),(1598,409872650027130909),(1599,4611978784841914384401),(1600,562985691509022737),(1601,981904030141407378),(1602,66195772889782814485037089),(1603,563012083009585200),(1604,864774701003046945),(1606,1085497266528559277),(1607,55616380669045303061651592),(1608,563001636642553888),(1609,4612167953619255418909),(1610,7084391984306607669281),(1611,1085473625619234989),(1612,1044962121573064870),(1613,8523413693231168536719),(1614,69822550384657698654781503),(1615,3948013102774872055822),(1616,1040445323644903559),(1617,87421443252359),(1618,139101106339903),(1619,995415378779332754),(1620,131955220938833),(1621,105563720744993),(1622,98410250453018),(1623,986406526565703814),(1624,864790096045735999),(1625,8929260063506050777256),(1626,4462605538603907146411177665495180),(1627,968361891486474387),(1628,73450730012249808406995078),(1629,5866762756404336099352),(1630,968361340858089606),(1631,118210050703507),(1632,8523413693780991615123),(1633,968360791436935192),(1634,1044962120163614886),(1635,1099010265910280359),(1636,68727262109756),(1637,981890282352779328),(1638,65289410570967669760229521),(1639,711649014735487039),(1640,16980312245),(1641,35667554911710304935796786),(1642,1139540463667871925),(1643,927847086958428193),(1644,4908912642396202648349303235002568),(1645,1035933478015516705),(1646,8043694749126906568850),(1647,106115422879917),(1648,4665501444231601647912746288169094),(1649,12953469094),(1650,7084261373319203307553),(1651,70374918848544),(1652,134704335896755),(1653,8080547694432385982598),(1654,1134975281925840971),(1655,105563586428961),(1656,134702523916454),(1657,74054823978158554413744268),(1658,675620217716523094),(1659,70428415467721786926940354),(1660,83569997979735),(1661,1089954680358510679),(1662,1089973376754548902),(1663,1089975026021990566),(1664,599232500292500697545736077446),(1665,576529477887721504),(1666,126456723005504),(1667,15570763865),(1668,15369683096),(1669,508963937866612783),(1670,105565666639936),(1671,1035908187906162799),(1672,64986847047645234807177246),(1673,968387730009702539),(1674,76167713706561583159377952),(1675,119311374590104),(1676,517963990832963606),(1677,76473487377727441545355410),(1678,576511335945928736),(1679,481939042305957930),(1680,517963990765625373),(1681,16175112368),(1682,139101174407344),(1683,8929260075600678404230),(1684,16913399937),(1685,106115490029744),(1686,292766414190911514),(1688,475416127804718934874925686810),(1689,563012081935835168),(1690,8486466158036507517062),(1691,8855148803289835233310),(1692,87971601817747),(1693,133601804148883),(1694,9335133469123800277159),(1695,1080990362393010288),(1696,1135039612819472525),(1697,576522880616620064),(1698,864776894657339417),(1699,83572547919905),(1700,101165808476307),(1701,1085487920612253835),(1702,1135012665455501376),(1703,371420699810197736351775064090),(1704,596758433196655324194147631256),(1705,132504104689837),(1706,118209849475225),(1707,85218325913682),(1708,116008879358043),(1709,38690238422653799192395824),(1710,124806650757288),(1711,1026923531391565992),(1712,133056410730662),(1713,8412526040113757872262),(1714,1135041812513841332),(1715,4243233078744013488178),(1716,2515266397298923014271456770277404),(1717,118209849475219),(1718,391858252256108566),(1719,563012083009675324),(1720,73148498525821505893482642),(1721,936862535571259531),(1722,11879669898),(1723,4462655056206179551408873255616652),(1724,114363102224523),(1725,842272647530389658),(1726,8523422685585539956886),(1727,1090003066655006832),(1728,118209849376903),(1729,9298262528114797510836),(1730,1135040162575089844),(1731,15235227820),(1732,13960339651),(1733,14497276099),(1734,98967590600810),(1735,33249407935400490742177806),(1736,927840490828922958),(1737,32989308600346),(1738,873799492578656390),(1739,101167150760104),(1740,15435948079),(1741,12483018798),(1742,139104530268344),(1743,4058499894839288782865),(1744,981870484633411611),(1745,1139543212446687408),(1747,16980517057),(1748,517963990765346838),(1749,6530642833789474390030),(1750,72845455256518530608226440),(1751,85772108693537),(1752,711654509138894875),(1753,16175112400),(1755,58034269075611884840026142),(1756,1035926881885814886),(1757,8855468515433139003424),(1758,8855121781696299016225),(1759,119860459298951),(1760,3947868970543292342289),(1761,70376663924798),(1762,1085495067438088337),(1763,4058639521273291726862),(1764,134703060787329),(1765,72846304045476288749224130),(1766,8929260075601551114390),(1767,76171181910632317363691578),(1768,10603733055),(1769,10603716655),(1770,69823878815972524306301122),(1771,1876184),(1772,1080969473349263407),(1773,13825335343),(1774,869297544030847121),(1775,6936696433977169379421),(1776,7895918079570966880271),(1777,14942425704639981224002),(1778,4058576456033222402062),(1779,529886699713699103678827380822),(1780,15053106169082238533698),(1781,101166211080327),(1782,837770697841623155),(1783,932347937874485393),(1785,76473561187221736533926076),(1786,986402681496125579),(1787,981890281547448353),(1788,797205857883873312),(1789,134156593717432),(1790,4722659249834733010976),(1791,562985691509096480),(1792,8043712773423704948874),(1793,70376663924795),(1794,4058770143806306869327),(1795,1080980472493310064),(1796,4612194984015327404091),(1797,932332544376094855),(1798,623984046342379193891832594479),(1799,4169256928722756698144),(1800,981890282486972449),(1801,4612194960923368480800),(1802,123314123327853821482778641),(1803,1022376496222134319),(1804,131955220668495),(1805,76473450488747293545136322),(1806,76473598080714281529761986),(1807,87421711761561),(1808,32341680539510592244146190),(1809,292766965087731744),(1810,106114483200145),(1812,1026937276696379469),(1813,132506654843053),(1814,414381199000559647),(1815,1080983764786307162),(1816,131955220668523),(1817,126457662529583),(1818,1135041811104358579),(1819,64986588856281901023961222),(1820,1098999819476074648),(1821,869295894763380881),(1822,132505044066449),(1823,1040450275608486038),(1824,64684320498886195725615238),(1825,105563317329944),(1826,118761685377159),(1827,139102717911193),(1828,79171951271969),(1829,72846488431801645016768544),(1830,33247747710413410991972366),(1831,8892357563211104788625),(1832,69521204589668203077296282),(1833,594258975559409918058691158075),(1835,995414823251197984),(1836,131955220668463),(1837,7600923328665922953231),(1838,3894668354305272384229498044219424),(1840,1135026962529230864),(1841,995410430440046736),(1842,9298239962829606625341),(1843,8855419025868774957083),(1844,117660630130774),(1845,21269879230375591687409443985720344607),(1846,2535593382718844513869897874538527),(1847,1089988768037789724),(1849,76169927045596515364372512),(1850,132506655064248),(1851,15571148995),(1852,6825871803762186911775),(1854,1089990967061004381),(1855,1089997567486255182),(1856,76472675437228434505547921),(1857,53198971783200660266270860),(1858,6493974569610130817105),(1859,8117553796212875042955),(1860,981886983952621703),(1861,8707655931444491026493),(1862,66498483964537087903039633),(1864,321263112565330333312722423503567937839244),(1865,55617266144289887205113992),(1866,3947895998188370518033),(1868,1035941177416278155),(1870,495439394216599566),(1871,977344347165614102),(1872,62870046285209169762017416),(1873,9298131907229909450931),(1876,133605159772313),(1877,126456924520550),(1878,1080977168656080974),(1879,64684505060910222651138134),(1880,508956790973792285),(1882,133056343752823),(1883,4722659249833994739744),(1884,1080962878159519856),(1885,1094507216105832629),(1886,55616122220925101994795050),(1887,133606233538741),(1888,65893541236683935987531798),(1892,1139543212379734221),(1893,1085495066498629805),(1896,106111194497130),(1899,1089984369185931345),(1900,1080966172666880043),(1901,131953543487632),(1902,1085473625417654417),(1903,563012083009577008),(1905,7600896314764337471503),(1906,126451824091242),(1908,7158088885859850993798),(1909,1085497266461581488),(1910,1080969473886650401),(1912,86871619674145),(1914,981883686357368922),(1919,133056342974570),(1921,963853892805378081),(1922,1135039057962598493),(1923,1135024764043100249),(1924,71636529450430093679771784),(1925,1044951124510441651),(1930,86871620321313),(1931,1035947775424913498),(1932,1135033564296872055),(1933,1035911484024758359),(1934,1135039061318017102),(1935,1089975026156241062),(1938,9039881994897987117208),(1939,73148498561854700958957702),(1940,828761299496566952),(1943,73147133381172415805235314),(1946,138554639917225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x395a1c7ce53114d 0x2bf41c743af80e6 0x14a43c8440f80e6 0xebc20787d50376) (w 0x34a412585130a9a 0x1a9c0a6832f030a 0x54c3f0414d8282 0x1d740d38aa91946)) (q (w 0x6bc61381d301fe 0x15342ba85951052 0x20a437481410a26 0x1abc353814d1082) (w 0x1534594418580e6 0x20a437481410a26 0x5343e086a71082 0x61603986af030a))) (q (q (w 0xab4534839f0ae9 0x1a9c54789c7048e 0x92e357883711ba 0x1204372862916fd) (w 0x92c41e857503b2 0x20ec35388410a9a 0x2aac3ae424b8d5e 0x20dc46e89c7056e)) (q (w 0x20ec3148833084e 0x20bc0c2824b0f82 0x1cc0a686af0282 0x1d647718d9a865f) (w 0x614125832f107a 0x20cc417883b084e 0x1cc3578141029a 0xf541e985728283)))) (q (q (q (w 0x301a0a0c6a70282 0x1a04585414d80e6 0x1dd414f8e0c830b 0x2d9a125c33b048a) (w 0x18b4428432f8626 0x2f4c285439f908e 0xf4e0398a78875f 0x103e7188e19110d)) (q (w 0x355222bca210e95 0x375c3f2445f8656 0x15ce69c838a8a6b 0x164643f8481114d) (w 0x24321c7c38f1191 0x3a64287459587ea 0x1696728811102ee 0x198e06d80f90271))) (q (q (w 0x1f5a374c35b1bf9 0x2152381c7c90902 0x3222396c6eb0dde 0x241c42a477f9a8e) (w 0x1f966e788288f7f 0x31ca47dcbb70f81 0x23ec3cf49078722 0x14f247dc8331082)) (q (w 0x1ae2486cbb50bda 0x3ab444486b98dca 0x1ae62ff86b89353 0x276e423814d0ebd) (w 0x98e02f806b04c5 0x13aa1d7c073075d 0x55c4e944eb83de 0x293e373888c93a7))))) (q (q (q (q (w 0x232253cca210ef5 0xc4c5a34aab8902 0x11942138aaa95db 0x3b7a555c07308ce) (w 0x55c5f34afd8542 0x78e19981e2964f 0x2ca626e84e315c9 0x62a274c4e90a69)) (q (w 0x71c3ab4b678246 0x2d1c44441c78f32 0x2be61218af896ff 0x71a5c6cb630615) (w 0x2ca466c41c78eaa 0x13da3aac14115ca 0x1cc2cc44f780e6 0x242603989088b33))) (q (q (w 0x13fa29cc0730a71 0x1cc27d44ff80e6 0x14ee039853a89f7 0x118a27cc07309f1) (w 0x1cc232446380e6 0x119e039846688cb 0x2cfa4efc07313bd 0x1cc5624b3f80e6)) (q (w 0x2ede0398c0c958b 0x2e4a2c7c0730b1d 0x1cc4fc4b9380e6 0x12e039804a93f3) (w 0x2f1a138c07304e1 0x1cc6cd4bc780e6 0x53e039814e97a7 0x39aa5ebc0731921)))) (q (q (q (w 0x1cc7364be780e6 0x29f60398a7c980f 0x7a21a4c0730691 0x1cc06b41e980e6) (w 0x2ff60398bfc81af 0x3012560c0731581 0x1cc5464c0580e6 0x17843088d8280e7)) (q (w 0x234a546c9271bf6 0x1bac37388cf1b4e 0x2e365c68672981b 0x31ce35283c51b95) (w 0x322621385570301 0x322e36883e708cd 0x338420180090679 0x324629e8cb2867b))) (q (q (w 0x2cec57782ef183d 0x13fa659c32502fa 0x2bd2670c3e7095a 0x155c4c04d2f884a) (w 0x5c1b689d69303 0xc2c67183ad022a 0x354c53b89c31abe 0x37843b349d7864a)) (q (w 0x357e35588d29aab 0x18f431d82750e79 0x366e5ea85409b07 0x26ca370c0270dc1) (w 0x1b3c31e4da58436 0x1aa44694db58dae 0xbd46b24dcf9152 0x6326f0cb0b1cea)))))) (q (q (q (q (q (w 0x14c3944df180be 0x37f60d581a701a2 0x383628d851d0e49 0x389e36d86cf074d) (w 0x36d2492c925107d 0x22a26dac6a30bb2 0x532718c5550d52 0x13745dd4e538aa6)) (q (w 0x32ca5ddc1110a16 0x12a486cbb3121a 0x241c0254cb38546 0x8bc16f895e9cab) (w 0xa441d283a704ea 0x1a7a4afc2a10c72 0xffa72bc31f19e2 0x2a0c4694e5f8b46))) (q (q (w 0x39b60e688e49cd7 0xcac1d381cd0f29 0xaa436d86cf0626 0x20944a182909ce3) (w 0xaa4738830f0436 0x39c63b986d70db6 0x89c73dc3fb1ac1 0x3a5e04484769d1f)) (q (w 0x1dc042897f1115 0x2a1c7848a5092ff 0x137c34f831f0656 0x2ffa74cc50b0a1e) (w 0x42c1268729121a 0x3a6408881050226 0x21dc45d8bd507c6 0x17b42f585e10c92)))) (q (q (q (w 0xbbc22f490d8c96 0xc7c72b869f1242 0x9344908d809d37 0x294418f8e9b0a52) (w 0x243422c86130166 0x192c2f685eb0c92 0x24860c981ea921b 0x82c60a82ed00a6)) (q (w 0xe540d183090222 0x35aa176ca29061e 0x1cac17643958596 0x1a6455e8a2914a2) (w 0x21dc2908529138e 0xbb6050864b0bda 0x2bba6c0c72b1cad 0x2b942858089135e))) (q (q (w 0x3a6e722869f1aca 0x24824dcc10b1371 0x2ca467b84e10656 0xe34394808900a6) (w 0xa1460a8e9b1372 0x360452885df0c22 0x243405082ed1c8a 0x192c2f085eb0bda)) (q (w 0x215a050c8770c92 0xbb636783490542 0x2a1c52882790165 0x233c176804a84f3) (w 0x7aa050c6db0142 0x142a0f5c0b300d6 0x13cc44d89218222 0x344a543c513094a))))) (q (q (q (q (w 0x2ca647a8729153a 0x33ec689c32b1ce9 0x3a6e5438b4a9b03 0x123c36d8cb31b69) (w 0x32ce1958e75119e 0x11d44e684330e51 0x111411c8b949d4b 0x18ec31e809f19ce)) (q (w 0x1dca11cc48f037e 0x12a5caceb51966 0x1b6c4458cb3810a 0x172c4de83089d4f) (w 0x11e435886a30d3e 0x239a756ceb50866 0x1a0c74083e300b2 0x1a7c60c84b114a2))) (q (q (w 0x1edc46981e11c8e 0x22ec2a685550aa6 0x2bd2473c32b10ee 0x18dc2ff86070856) (w 0x124c1f1868311a6 0x1764697847508f6 0x22ec351869f0962 0x233c36b88b910ee)) (q (w 0x11422e832b1cea 0x22a4650872911ce 0x13cc65087291d5a 0x14545ca8eb50656) (w 0x144c278851719f6 0x2a2c40d88948857 0x7040db88570f6e 0x181e19588bb035e)))) (q (q (q (w 0x360a44ac3490095 0x8c400282df090e 0xbb44d9895f168e 0x201445c8e55104a) (w 0xcac73a88cf0dae 0x1b6c44a88570c0e 0x10ac75342318d9e 0x144c5ca823100ee)) (q (w 0x146428b868f0fb2 0x33ec2788eb50a2a 0x339c222863a8857 0x1bc44b28607890e) (w 0x22e4118808100fe 0x2ec36b880510ea 0x70473a88cf05da 0xcac412834910ae))) (q (q (w 0x1e411c42318d9e 0x209417682310ee6 0xcac73a88cf0856 0x33ec28c85151d6a) (w 0x22e4278868f0a2e 0x144c36b86cf10ea 0x181c1e842318fb2 0x22e408b851f0e62)) (q (w 0x70411886d710ea 0x1f64367834910ae 0x10ae0898c448473 0x239e1878b190d45) (w 0xc5c10282750cf1 0x241c38f8313062a 0x21d445c8607168e 0xd2442b86d7100a))))))) (q (q (q (q (q (q (w 0x8e43ca86798d9e 0xd2442b81c10a26 0xf4211cc7d90d9e 0x17ac39884df1c52) (w 0x24a428f869f0a16 0x144c08b832b020a 0x1a7c2f58c5087a3 0x10ec5cf851f8d46)) (q (w 0x70436d88771176 0x142c367834910ae 0x257e04284648e63 0x2942034c61300d1) (w 0x1be4469868504ce 0xc5418b8b590d3e 0x22e41d383a50626 0x2a2e36d86cf100a))) (q (q (w 0x215c0e087310e4a 0x2ecc3ec86cf0692 0x233c1e887950a26 0x21d4118889b0472) (w 0x1cc645d88771172 0xd2442b81c11cf1 0x1a1c5284b958d9e 0x2ffc21782af07c6)) (q (w 0x214445849908ea 0x1f6443b88bb00ee 0x29441578bfe9833 0x33dc34384990112) (w 0x1c9421d851f07c6 0x22e443b88bb1516 0xd2442b81c110ea 0x1e545d987d90d9e)))) (q (q (q (w 0x1a8c2f5869f1cea 0x27c5458e14988b 0x1dcc03c8aa70232 0x2e54351824d188a) (w 0x1cc4089810b0e52 0x1b3c1a488570382 0x1e542898bb30fb2 0x226c11c88cf07a2)) (q (w 0x21dc45c88750462 0xc5c5ac409f9176 0x8e623d8ce68233 0x1b6c367889510ad) (w 0x1cc6085872887a3 0x1d1e36787471af1 0x1a8a24fc447093d 0x44c3984a8b8a0a))) (q (q (w 0xea616883a88e63 0x268a492c6cf1249 0x44408287d917f6 0x31161e8839b0d9e) (w 0x3ad4628c5a31565 0xd2c47187d90e22 0x30f4184820f19fa 0x1b6c3b982bf13aa)) (q (w 0x20941e8839b0dae 0xd2e13b829504a2 0x37ea15ec5a30579 0xaec650c31f19e2) (w 0x44475a82bd14a2 0x33c613b83d10736 0xc7c57782c904c1 0xe6c52882bb1942))))) (q (q (q (q (w 0x222a130c27707a2 0x209436b86db18e2 0x14146da4c718fb2 0x31c423a847908f6) (w 0x94475a873100b6 0xad446782bd052a 0x33c41a582610486 0x1b5c36d82951426)) (q (w 0x233a130c251104a 0xca45a3827b124e 0x3ad41848313063e 0x1540138731135e) (w 0x20941e888771176 0x22ec13d89268697 0x31c6232888a9427 0x9846508c511425))) (q (q (w 0x27843078bd49427 0x8342f68bb30c8e 0x17f42fb88ca98a3 0x31c2650c2510dae) (w 0x3284324847b0932 0x284c46285bf0b7a 0xa7c1768773119e 0x1b5c36d8293051e)) (q (w 0x984128882507a2 0x166428e809e8b7f 0x233c1f182ed099e 0x11ec24c84cf8926) (w 0x16c3ca8d7911be 0x22ec75a8731020a 0x1e43b986cf10ee 0x1f6441280851116)))) (q (q (q (w 0x1cc402d8a3e9427 0x8c43a387d898e3 0x9e23a3cc711136 0x3dc184831f0652) (w 0x358401781fd135e 0x11ec2cc427990ee 0x8c43a382791943 0x222c5098c711136)) (q (w 0x16fc03c80850ee6 0x209436787d90696 0x32846bc426184c2 0x2c4c0868e5f0d9e) (w 0x3f467d8eb510ee 0x98613081111136 0x39d42f18f2504f5 0x1dcc46789271bf6))) (q (q (w 0x22ec14a829f05da 0x9e675a882507a2 0x3f475a8225051a 0x209436b86db0222) (w 0x984181821b04a2 0x209436e82608697 0x16fe36b82510db6 0x16fc13c87471dd1)) (q (w 0x284c4458c71044a 0x1f641498077010a 0x86c181802d0696 0x1b5c36d887704c2) (w 0x452130c251104a 0x1e5213cc0090022 0x7443ec834b81fa 0x17da2dfc3d10382)))))) (q (q (q (q (q (w 0x16fc13045e38dae 0x3a945108e7c84c3 0x11ec24080871116 0x2b142cc866f0ee6) (w 0x1ca475a85bf0d9e 0x226c67d8107021a 0x1b763ec80fd0222 0x9c459f8e3111a5)) (q (w 0x33ec2df83d10f6e 0x1f6408880fd1136 0xa0415e82b88e8f 0xe6c23d864b166a) (w 0x28842cc85e107a2 0x1ca42df86cf0e8e 0x226c67d8107021a 0x3ad436e88cf01fa))) (q (q (w 0x192a15ec7d90222 0x1b762df86cf1942 0x49c22c84550329 0x2cd45fc852f07c6) (w 0xbec13887b70936 0x39d446982f90d0e 0x294418f87331bf6 0x178436e82af056a)) (q (w 0x3ad41e888771176 0xaf40cb889b0462 0xfb425384f888ab 0x20438e871f0dea) (w 0x1166117828c87db 0x964454873906d5 0x3dc35b88d51d4a 0x8bc3ca8639051a)))) (q (q (q (w 0x80c1028317046e 0xfb438b873b0e86 0x201443a88b900ee 0x3bc6a1888b0dae) (w 0x1664243848b0cde 0xb7c15e81970462 0x209417683a5074e 0x1b3c1e885bf0db6)) (q (w 0x235412c836a8407 0x1d0431c8de30abe 0x1cf410286f90e2a 0x8bc13487010dfe) (w 0xb7c10189b3051e 0x122c24383a7074a 0x21d445c85990cde 0x1b5c36d86cf100a))) (q (q (w 0x65c11885bf07a2 0x328441282ed057a 0x3ad41188455119e 0x16fc367889b137e) (w 0x133a101c2bd032e 0x22ec23d8499092e 0x65c2df86cf10ee 0x222c10181050f2a)) (q (w 0xdae15e8825010a 0x209428e851b013d 0x1156367859887db 0x95430185b70bed) (w 0x46a12ac6d70d9e 0x1c7c01ac03501b2 0xc5c10286fb0dea 0x121c12a83a7062a))))) (q (q (q (q (w 0xbb41f684550916 0x1b3c40288751172 0x16fc07783d10db6 0x4143ca809b032e) (w 0x209410188cb0102 0x2e5434f40d9857a 0x14145ff8c19052a 0x38f423b8b970082)) (q (w 0x231406c88cf1a96 0x1cc40cb83d10736 0x222c03b81050226 0x80c15e8825010a) (w 0x20941b5897f06d6 0x31da06cc203057a 0x373a08dc11d05ca 0x15646e7411d8a9e))) (q (q (w 0x16fc367866f0a9e 0x814726892a84ab 0xb9618a831718ee 0xb94622811b0745) (w 0x1b5c36788051172 0x4143ca882507a2 0x16fc07780d90406 0x234a08dc6db057a)) (q (w 0x154c1f1869f0d06 0x3a5c454842f0a0a 0x2241898d4b08ea 0x122c445811f119e) (w 0x1c7c202847f0816 0x11ec22082550236 0x21dc45d85990cde 0x1cc436788751172)))) (q (q (q (w 0x3bc10181050f2a 0x37a435e411b8b7e 0x10ec1f1868311a6 0x1be438f85eb0cea) (w 0xb941ce86a30d3e 0x21dc45d8313062a 0x1b3c40288751172 0x1b6c2df80d90dae)) (q (w 0xa6c28d851d0a26 0xbb446783d1052e 0x4143ca811b07da 0x209415e81970406) (w 0x192c1268bfe823f 0x11ec23e888b0112 0x222a12ac3d10736 0x10fc45484631a96))) (q (q (w 0x1b3c12a8ce70aa2 0x36408987310dae 0xbb446782950b7e 0x4143ca811b07da) (w 0x209415e81970406 0x1844030828881b3 0x2d6416c88d314a2 0xd5406c8e0d0df2)) (q (w 0x233c5d9811f0746 0xa54176829b052e 0x1e5408d851307da 0x22e41018731020a) (w 0x1b6c367880510ea 0x9842df882507a2 0x1c9206cc2bd032e 0x19bc2468de3023a)))))))) (q (q (q (q (q (q (q (w 0x4143ca83ed0b32 0x81437c819710ea 0x2a9c4d9822f05be 0xa7c4718269100a) (w 0x1b3c1e88a950dae 0x3643b980791172 0x1b6c15e85bf104a 0x3b5c1f8852e8237)) (q (w 0x16642ea84e5022e 0x178473a8dfb0632 0x46c44d8eb50462 0x1c4c10d8313032e) (w 0x26cc11782df0dfa 0x238c1348aa700f2 0x1b6c36b85bf053e 0xaf406c8773152a))) (q (q (w 0x2014367882507a2 0xfb400e41179172 0x65c45c8ac5091e 0x8bc54a82df11c6) (w 0x2a9c36b829f1366 0x1dcc03c86cf07a2 0xaf42df882501b2 0x27c2cc401d8db6)) (q (w 0x45c1e683cf0912 0x1dcc14f801d119e 0x16fc15e819701b2 0x7641283d10d9e) (w 0x1bc438980f10631 0x21d445c86f70dfa 0x9a475e409f900a 0x7441286d70db6)))) (q (q (q (w 0x1ca4044890c81b3 0xa5475a8adf186e 0x209414f87730932 0x17846e240f187a2) (w 0x9346128e98822f 0xfbc05b844b07c6 0x11dc0508dc50c92 0x3ad456f8e3d08ea)) (q (w 0x7443b88bb022e 0xa7c3b98499052a 0xc3a050c3d1104a 0x2f545d94117803a) (w 0x2f5459983e28237 0x22ec308860f14a2 0x4762f685eb10ee 0x37a437c8b5905c5))) (q (q (w 0x17f408e88d3023f 0x1b3c40288751172 0xa6c32483d10db6 0x19bc1e88825052e) (w 0xa545448eb50d9e 0x183c08d8a508407 0x289408f88d30c22 0x3ad4101864d0bfa)) (q (w 0xa6c14b866f1512 0x22e443b88bb052a 0x1b6c367880510ea 0x209423d801d07a2) (w 0x46e22a888b08fe 0x1be42af8bc91ad1 0xe9c1d282df0d6a 0x1b6c41283d10d9e))))) (q (q (q (q (w 0x47e45c8875100a 0x29443ca8c251c8d 0x21dc45d822b062e 0x393408f420387a2) (w 0x1b3c1d383a50406 0x2141e886d70db6 0x184430788cb104a 0x2a0c358883e823f)) (q (w 0x234c101c5531152 0x11fc1e8811f0457 0x47e08d84551116 0x26f2101c20307a1) (w 0x19241858e4f0596 0x234a12ac6cd0d56 0xc4c1aa82550406 0x1b3c45d83a7074a))) (q (q (w 0x153400e83d10db6 0x115476b847b023e 0x46e367866f0236 0x375208fc6cf0cdd) (w 0x2a0c469860f0b46 0x13941408d7d107e 0x2cd46fd8e751512 0xc4c00e88771176)) (q (w 0xf4436d86cf074e 0x1f6408d845508f6 0x1aac47a8f268407 0x95632286cd0d26) (w 0x4743078bd50d45 0x7443b88bb04aa 0xd54101822b1d6a 0x1b3c1d383a50626)))) (q (q (q (w 0x115423d83d10db6 0x1f6408f854d0236 0x47e3088c8c823b 0x1ccc2d18b0514a1) (w 0x80e59a85e10c22 0x8a408b86991e4d 0x3ad40788c510c96 0x2843b9808d1512)) (q (w 0x46c08e8295053e 0x21dc45d845508f6 0x1f6400e882507a2 0xfb40788dcc8143) (w 0x8a4187832b0f2a 0x143c28583f71766 0x226c289801d0856 0x2da078c0a10462))) (q (q (w 0x17ac325411783d6 0x45c72284010237 0xc7c1958a5118f2 0xe6c2878a9b061e) (w 0x1dcc14a8bb3003a 0x226c1e88825053e 0x28428980f10462 0x1e541958b80823b)) (q (w 0x745d9811d07da 0x284118889b0a26 0x142c1018de0823b 0x8c444d8513003a) (w 0x93a08ec0a1023a 0x7ae11285e5064e 0x1b5c28783e512bd 0x8c444d8513003a)))))) (q (q (q (q (q (w 0x11ec115c7d9104a 0x47405080f11116 0x3c63418b0a8143 0x741c68d570359) (w 0x11b4594411d8aa6 0x50c127c7111ca2 0x12cc45485531d36 0x3ad4287850b1372)) (q (w 0xf640508513003a 0x222c76b846484ab 0x28041f283f700ee 0x7436b8c090a1e) (w 0x144c6c0889a84c3 0x3204130883e857b 0x47441283d10ee6 0x142c4dc84b31152))) (q (q (w 0x144c00e8255057a 0x142a08ec0a1150e 0x144c00e82bd1bc2 0x1ac426542558d6a) (w 0x143c2858dcd1772 0x7408e82551d6a 0x1aac6e6411d8a26 0x7475a850f0a16)) (q (w 0x132c008857684ab 0x22ec10180f10936 0x1aa400e850b10ee 0x95415e82550d56) (w 0x284289811d11a6 0x9546508202823b 0x2a2212ac11d0d9e 0x3284130cb350502)))) (q (q (q (w 0x17845d98a2514a2 0xaf608e801d0d9e 0x93a16cc2710f6d 0x2ee413887b702ae) (w 0x30c4287850b1b9a 0x95446982bd1d6a 0x474050801d07a2 0x2ee40538d70849f)) (q (w 0x24941e842558a02 0x2804048872884e3 0xaf675a801d1446 0x3134393872b0d39) (w 0x9c400882cb0626 0x294c51e82bd1ae2 0x21dc45d8a0904aa 0x3ad429080a1003a))) (q (q (w 0x27b212ac6b5049e 0x353a138c00b1772 0xd7450a81ad0286 0xf4436d86cf107e) (w 0x28475a825504e2 0xc4c47242e3803a 0xe34514877305cb 0x28441283d10d9e)) (q (w 0xc6459382d88633 0xb66050811d07a2 0xb8c16c8401014d 0x149400e825504e2) (w 0x251a12aceb5049e 0x357a16cc01d0d56 0x1aa426542e384aa 0xb64171892d148a))))) (q (q (q (q (w 0x3ad41278521003a 0x307a16cc25511a6 0x19142f682e38d32 0x9c451e8a090596) (w 0x183c16c800b1446 0x14845ea825511a6 0x7443b88bb1d6a 0x250c7104255849e)) (q (w 0x22ec101849b1196 0x222c41286db10ee 0x247c63382951cd6 0x22ec2f08bd50a42) (w 0x95412783d110ee 0x75c0d342d9907e 0x15844fc431982ae 0xf4436d832786d2))) (q (q (w 0x394c445436b84aa 0x2f543588c671152 0xdac3db83190ee6 0x22ec16c86ab11a6) (w 0x28400e86cf10ee 0x372a050c255049e 0x294216cc8770b46 0xb645e68dc5055e)) (q (w 0x27546fd42d98bc2 0x80c1308c4d06d7 0x289416c8ca11512 0x93c12a80a10bc2) (w 0xf441cd86cf023a 0x2b1446740a1803a 0x3204469411d8142 0x89441f8a511c8e)))) (q (q (q (w 0x33ec195830f1afa 0x7441283d11176 0x38fc44d42038a26 0x4742898203049f) (w 0x266c75b411d803a 0x1b3c16b8d4903aa 0x28446782ed07a2 0x80e00e830b104a)) (q (w 0x80c4e2896b0e51 0x33ec195830f044e 0x144c127801d0462 0x7408e8213158a) (w 0x4760508773119e 0x233c08e801d1ce1 0x234a08ec3d10142 0x233c35588cb0bfe))) (q (q (w 0x8dc39e42038142 0x3641018639046f 0x1b3c402831305be 0x122c41282ed0dae) (w 0x28446785b508aa 0x93e35b8d5e8407 0x20941e88203168d 0x3af2101c0a1119e)) (q (w 0x1b5c36d88cb04b2 0x20fc41282ed003a 0x284467882515da 0x7a101c3d10406) (w 0x80c483401f88b2 0x28446783d10d9e 0x146c33c4203904a 0x37f40ed87950a3a))))))) (q (q (q (q (q (q (w 0x47400e8c090a16 0x2094176822b0a26 0x28446784810406 0x150c59b892e84ab) (w 0x226c67d832b03b6 0x21dc240822b04aa 0x47405088cf003a 0x2a8c67d422b8406)) (q (w 0x222c71f889b0462 0x47410185130456 0xaf46e6411d803a 0x239c195879507da) (w 0x10ac287850b07de 0x233c176801d0a26 0x47475a88250142 0xfbc57688e68407))) (q (q (w 0x7441283d10a1e 0x47475a80a1119e 0x122c01a87248457 0x81404f86fb08aa) (w 0x86c06c80470df2 0xc4c18a8317061e 0x21d445c83a7074a 0x1b5c36d86cf100a)) (q (w 0x20421d801d07a2 0x80c3ca890900fe 0x209405088cf05da 0x21dc45d822b17aa) (w 0x2d2201ac11d1d6a 0x15544548caf085a 0x11ec3b981d70f6e 0x1b3c2cc866f158a)))) (q (q (q (w 0x47475a80a1119e 0x1f6438881ab0406 0x2f5400e8077006a 0x21dc75a88bb0456) (w 0x16e431c4035823a 0x20fc14883a5049e 0x1b6c367828f04b2 0x233c17683d10dae)) (q (w 0x47446288250142 0x1b3c101866f1196 0xfbc4734035806a 0xd4294832b0a1e) (w 0x47475a80a1003a 0x105458c830e806b 0xcac023c50f0d46 0x2bb4023409f8a52))) (q (q (w 0x3ad4467882507a2 0x11e00e80a1023a 0x11c06cc5130b31 0x233c01a888b0902) (w 0x1ca201ac6cf0142 0x2aa470f81531946 0x1f643ca87b70ee6 0x7040e881cb03a6)) (q (w 0xf4400e8035008f 0x22c0438728803b 0x2863128dc2806b 0x3d407d8a210e51) (w 0x1e543db8773008e 0x7440e581d30fb2 0x73c1a540478382 0x1ca2101ca210ee6))))) (q (q (q (q (w 0x1ca2115c0fb01ea 0x80e0838203021a 0x8c615b8ac91db9 0x914050c6eb0141) (w 0x284412424f803a 0x20fc1228231119e 0x21c0d48167009e 0x7243ca87730456)) (q (w 0x7410187b7038a 0x80e0238857035e 0x2bc71d82b114a1 0x8ae090812301c2) (w 0x215c15b824f119d 0xec0948a6e8463 0x20fc4128231015e 0x22ec02f805302be))) (q (q (w 0x8c63b9879510ae 0x222a127c32d14a1 0xccc12742558afa 0x8c40808728849f) (w 0x8c63db87950192 0x1ac15ec24f0771 0x233c37580d685b3 0x1edc16c82b7104a)) (q (w 0x29441588e8285b3 0x8ac0c5837f06f6 0x2e2a115c7b705b2 0x28c1588a5101c2) (w 0x2d9c71d42bd857a 0x8ac15e806b06fe 0x1e543b987b70462 0x1f640dd81bf036e)))) (q (q (q (w 0x11c42b81af0406 0x233c24982548407 0x91420c849b07c6 0xec41f813f0172) (w 0x38452882b103c6 0x7443b88bb01c6 0x3cba0f1cb61049e 0x78c09b818b0076)) (q (w 0x29420f1cb61049e 0x3840c3822b8762 0x2c6c5284187849e 0x61c09b803b0152) (w 0x1edc5b0824f03c6 0x1f640df81b70ee6 0x11c42b81af034e 0x256452840a98406))) (q (q (w 0x4de12781370076 0x4dc0c180e10455 0x237405c4137849e 0x389409b41878272) (w 0x6fc0db87730f6e 0x80c0238857035e 0xf4c46941378152 0x18c419b801d1576)) (q (w 0x24c12288251116 0x54c0ab8729107e 0x30aa0dbc1ab00a6 0x15f446741e38556) (w 0x9140f1824f1dba 0xd44458163107e 0x1edc0e48773011e 0x4dc3ec81ab036e)))))) (q (q (q (q (q (w 0x215c0d7801d0152 0x6aa023c203008e 0x1edc0d38153006a 0x73c0e287d90ee6) (w 0x80c02387950376 0x18c46e14035835e 0x2a60448ea0808f 0x10209bc39114f9)) (q (w 0x2146e341b7883e 0x7760ee81a683c7 0x317209bc625026d 0x1ca101c14302ae) (w 0x1b6c27f845d0332 0x8ae1f38d6c8333 0x14c40d6814300e5 0x119a039c7c301de))) (q (q (w 0x1b7c039823180ee 0x109c298819908ba 0x28f2039c22b07ce 0x146433741998ffe) (w 0x212a127c7810457 0x26c423c42558d62 0xb6607784fe857b 0x212c176c2451475)) (q (w 0x214c2568072866f 0xd2e1bb83a880e7 0x1e02039c073108d 0xe764cf80fd0a32) (w 0x3bc1ce86b11d81 0x2e8442b82451052 0xec6194830a873b 0x14643558b4510b1)))) (q (q (q (w 0xb44185832b0f02 0x69c0d681af12e2 0xe744cf82451052 0xf3622e86d5066e) (w 0xf3461f8c9d1cf5 0x193c4cf82451052 0x9141018828879f 0x1e021e8c337133e)) (q (w 0xc6470f875f0a8a 0x6bc42382451052 0xc664cf839d034e 0xe740d381af049d) (w 0x1e842aa899f0daa 0x76c4ed424f866e 0xc643d08555049e 0xf3c1e881a7035e))) (q (q (w 0x1b5419b839d133e 0xcdc1e68072849f 0x20a4101824f10a2 0x1ce19b899f048a) (w 0x215a101c0310579 0x91441480730d5e 0xd1c344830e80e7 0x2122127c10f02c6)) (q (w 0xc664cf80730222 0x276a19bc49d0d3d 0x1174176884b0aa6 0x1a240d68d11071a) (w 0x21645bc82d3061e 0x6bc02181970daa 0x267c03988491756 0x329418c82451052))))) (q (q (q (q (w 0x267c03988491312 0xbb62a68af480e7 0x183218ccc4310ad 0x1b0c53643478e7e) (w 0x4f406380ea873b 0x3ae0f88bd101fe 0x4244da80c70a15 0xae2063c153002e)) (q (w 0x132c285819b136a 0x75406380e90d52 0x2b82063ca6d01d6 0x36c4c340eb8dde) (w 0x1c422d842f0412 0xe7406381ed03de 0x372407588f51b16 0x10bc361845a80e3))) (q (q (w 0x1d7c6e087c2818f 0x24ec084c6ef10a6 0x1b5402582950d56 0x10bc02e419b94da) (w 0x11741048971153a 0x9fc0cd86ef1a92 0xfc075827700e2 0x19046e488f507c6)) (q (w 0x1a7c50485eb0bda 0x29b46eb89690d46 0x3724075403f9b16 0x17ac038c6110d36) (w 0x214a0cdca6d0b42 0x3aa0f6c8510632 0xfc1218277863e 0x24ec5dd81088633)))) (q (q (q (w 0x1b34355804b0d52 0xa5436a8319023e 0x183c322869518ce 0x29b4121819b07c6) (w 0xfc6c58dd71412 0x386a01fca6d0d4e 0xfc32586490bd6 0x362c5368dd71412)) (q (w 0x1b2c536403f8e5a 0x48c06080e48633 0x3732072c50b09de 0x31f43e141238a0e) (w 0x143c08886ef0f42 0xc6407284a50246 0xde4354893b127a 0xbc407586110b26))) (q (q (w 0x1a7c5398d8b07b2 0x1cb407886a70d06 0x9da072ca6d007e 0x29cc26e86cd0c22) (w 0x29b439686830d3e 0x1b4436781ec8247 0x48c28483e50dde 0x1a6c2ec86a701ca)) (q (w 0xfc396868301e2 0xe54075403f94da 0x1cb453686cd023e 0x426084804a81cb) (w 0x282432482950daa 0x1bbc427872d0a42 0x47c15c41ed807e 0x15c40728d1a8633))))))))) (q (q (q (q (q (q (q (q (w 0x17b41f5830b03e2 0x282432286930d32 0x444294852117aa 0x3963968a6d0d4e) (w 0x85c108821501d5 0x183c07281ec86f3 0xde43968a6d17aa 0x211201fc33b007e)) (q (w 0x1aac53640e58dde 0x7b401f893a83db 0x304c42b403f81ca 0x1bbc428439d8f42) (w 0x233c3768856879b 0xf463778852879f 0x1bbc42b8d210f41 0x1a7c17880eb0b26))) (q (q (w 0x7b42f6893b0d4e 0x24f401f8e690c8e 0x12441f18683146a 0xde424a8a6d01ca) (w 0x12441f18683159e 0x29b40728379092a 0x15bc377839c87db 0x1a9c366893b0a9a)) (q (w 0x39a41f68acf03da 0xf8c341893d007e 0x3941bc84950922 0x17b432b439d94da) (w 0x183c2f58b8887db 0x36243248a890c96 0x47c17880ea8817 0xcf4366441f94da)))) (q (q (q (w 0x17ac2f086410d2a 0x1a6a19ec40b1b12 0x1c4322443f9b92 0x29b401f841f067a) (w 0x1a8a038c39d07da 0x1a1460f44418c82 0x19142f686ab0d3e 0x1c44b48441166a)) (q (w 0xfc536839d0816 0xfb435140718e5a 0x11063778856873b 0x1c653686a900e1) (w 0x107a22ac6a914d9 0x11545c843ed87da 0x13941b5445980e2 0x2cd4130860f07c6))) (q (q (w 0x39422a84030816 0xfc038845906f2 0x2fc42e7436b94da 0x1a9c536448d8bc2) (w 0x12742148440893b 0x39a4289848d07ca 0x29b422a893d007e 0xb8c323448d80e2)) (q (w 0x184436681ed04fa 0x13945368213041a 0xbac57741ed80e2 0x17b431f80eb0d9a) (w 0x9da171ca6d0d3a 0x23740f682e30652 0x12340728a0909ca 0x1a9c038837906d6))))) (q (q (q (q (w 0x20a20f6c72d14da 0xf3c2cf86ab0b36 0x109453686d10d4e 0xc64366427783da) (w 0x102c32286930bda 0xfc53684910c1e 0xb8a18cc45500e2 0x115421b8b8713aa)) (q (w 0xc641f184e5007e 0xf1c22c884f148e 0x17b46d1807103da 0x64c1c283870026) (w 0xfc69a805114da 0x139c22a84370012 0x213c523831907c6 0x1c40f683c708b2))) (q (q (w 0x6c40d487c285c7 0x11ec17181f10f42 0x2402b8d35170e 0xc6461284370f02) (w 0xfc42483c704ee 0x291c42884551096 0x116403881ed109e 0x1bbc36a88530096)) (q (w 0xfc246872c807f 0xfc24c872c807f 0xabc51580ea80e3 0x1b0c3248645048e) (w 0x1c4536803f0d8e 0xfb436641b18e5a 0xabc0758dc90d3e 0x6c471e8a6d0c92)))) (q (q (q (w 0x7b6396803f00e2 0x1a7c179812309dd 0x1b2436080eb07c6 0x66c0f686110c1e) (w 0x29b401f81b11c7a 0x1cb41bc80711b12 0xf942148e688247 0x36243078b5117aa)) (q (w 0x48c289837900e2 0x1a9c22086a9127a 0x2b0a0cdc72d14da 0x2d445ea85491b7e) (w 0x28c23a41b19b12 0x6c42fd842508b6 0xf34025859f04b2 0x11040cd8649166a))) (q (q (w 0x1b54368893b07a2 0x1a9c35486ab007e 0x1cb41bc807114da 0x1dc48a403f8246) (w 0x11d449d83d10096 0xfc4e38a47052a 0x1cb41bc81231722 0x1c435586a91b12)) (q (w 0xfe53686d50da2 0x1c601f86ef108d 0x167c36886cf0b81 0x12bc162865c8147) (w 0x95c1a341238d9e 0x48c548819b84b6 0xfa40fc86b50da2 0x1b4436780a3077a)))))) (q (q (q (q (q (w 0x1c4396863314da 0x19142ec85f50b3e 0x39a45ea843b0c1e 0x29b4368859f0a66) (w 0x3941bc872d0a26 0x1102051c071084e 0x24f405181ed8d4e 0x1bbc3d040a394da)) (q (w 0xf4435480a284af 0x24ea051c3cd14da 0x29b4051825b8d56 0x2f545f88c228147) (w 0x28c2f08b350c1e 0xde4396803f14da 0x1b4470240a381ca 0x1bbc72d42778b3e))) (q (q (w 0x38841e842c5807e 0xf32171c0710daa 0x2ff449e43199b96 0xf4423d80710da2) (w 0xd1e53686a90146 0x1c428985330631 0x1aa449e85211cd2 0x126c3538441007e)) (q (w 0xde439680a301ca 0x12742d140a394da 0x12c1a382c50146 0x178473b40a38daa) (w 0x9d41368d928633 0x3ce07984fa84db 0x1a6a13ac07b08c5 0x362c43043478d82)))) (q (q (q (w 0x1aac490804886d7 0x12b425280a314da 0x96e12d8a6c879f 0xf3c0f6c1ed14d9) (w 0xf3c354893c879f 0x126c16243cf94da 0x24ec1e886831c42 0xa5402586ab0d36)) (q (w 0x29b436a86450c8e 0x3941bc872d0146 0x116666c84c487db 0xe1c73484b70b49) (w 0xbc423d80eb0fd2 0x1a0c28f86cd083e 0x1aac1e8845907ba 0x3941bc80a3007e))) (q (q (w 0x17b42f58455127a 0x1cb41f685e1079a 0x116220fca6d0d4e 0x1a9c22c448d8d06) (w 0x17ac2f0841f09ba 0x28c01f8a6d07da 0x11021f6c4550e5a 0x17841e6849d1736)) (q (w 0xf44213872d0da2 0x260c13b8440883f 0x131213bca6d0146 0x3c42e783e307e6) (w 0x260c2d18277079a 0x17f430783d1083e 0x1cb40518a6d07da 0x115449e80e506f2))))) (q (q (q (q (w 0xfb63608b0a84ef 0xa541e88e2104b5 0x1b54493804b058a 0x3941f68b350936) (w 0x1cb40518a6d01e2 0x2ab4734425b86f2 0xfc32285d919ee 0xf442cf80e50146)) (q (w 0x9dc0f6825b079a 0x1fa473443ed8e5a 0x394051803f19ee 0xb14171441f879a) (w 0x3ac341804b157a 0x191c66a869b052a 0x1b54355893b083e 0x39439680a314da))) (q (q (w 0xf4449e83ed08f6 0x2ecc22a827704b6 0x109c176872d0146 0x115449e83cf07a2) (w 0x17f45e783d084ef 0x7b412d83cd04ee 0x7b63688455127a 0x178412dce77160d)) (q (w 0x1b54659893484ef 0x109c1e842c583da 0xbb6233893d05c7 0x115416286d107ce) (w 0x260c2d18b00879f 0xf3c1e643ed8bda 0x28c39683ed1cd2 0xf9417643cf94da)))) (q (q (q (w 0xf3c539868317b2 0x260c22a82c50da2 0x29b4051872d0bda 0x1844157864685db) (w 0x1a0c55e43cf81d6 0x110220fc6110b26 0x1a9c3668427173a 0x3ac6e4838507a2)) (q (w 0x178420f83cd094f 0x1cb453686d10bd6 0x115449e80e505da 0x10fe051843e883f) (w 0x1cb4536841f079e 0xa5408443cf85da 0x184435586471276 0x29b436a843f01d6))) (q (q (w 0xf3c17681ed0e5a 0x33dc6458e6881d7 0x1a9c1e8848d084e 0xfc53686110b26) (w 0x24f407282c50146 0x17841e685eb08aa 0xf34253872d01d6 0x29b436880eb0bc2)) (q (w 0x115449e82ed0e5a 0x2df40fc819a807f 0xfa409185f50bf6 0x3a742c18dc70b3e) (w 0x109c24e81510882 0x1b3c35583d11276 0x18cc53686b50da2 0x24f40f68935058a))))))) (q (q (q (q (q (q (w 0x17841e685d908aa 0x51c12b40eb8e5a 0x2f647344109927a 0x371c1f2853b095a) (w 0x260c220893d0da2 0x42453680a301d6 0x24d41628455007e 0x1a6c34182e303da)) (q (w 0x115449e80a314da 0x28c34d403f81d6 0x4242c183d08147 0x29b405185eb0ade) (w 0x24d407283790e5a 0x153422a893d03da 0x29b401f86c3007e 0x28e0a8853a807f))) (q (q (w 0x205201fc03f00e1 0x2af43b28be311ca 0x3c401f88471b22 0x1a141f685e11cee) (w 0x1c673a83131616 0x3430782dd0fed 0x2cd46ae80170026 0x1a140388a0904c2)) (q (w 0x178473b83ed0b66 0x1912038cb0b01e2 0x1f9c2fa40e5868e 0x2944345859f0b82) (w 0x36346dc8d0f0d4e 0x184400b8013001a 0x17b42ec8db30bfa 0x32c46e140eb81ca)))) (q (q (q (w 0x1a9c528868b007e 0x4c0068db91a1e 0x3942f68db3002e 0x1cc35589168213) (w 0x11d43888b868247 0xe9a0cdc091153a 0x7b601f83130e6e 0x31e34180c707c5)) (q (w 0xa5406381ed0d3d 0x1924091827f055e 0x3ac08482090336 0x31e6d980e50bd6) (w 0x1a2c2e083e51319 0x214c42888570b3e 0x12c6cc819b018e 0x17ac2ec82090246))) (q (q (w 0x42435382af01ca 0xcf2063c0eb0c92 0x1aa467e8bb90b56 0x192455c86a70d56) (w 0x42408f80e5018e 0xcf416340c781d6 0x192447a811f0d52 0x47c35582d6823f)) (q (w 0x42435380c70016 0x31e66880e501d6 0x31a072c0911be9 0x370a063cd8900e2) (w 0x189c1b580eb8d1e 0x21144358dd110de 0x1cdc11c4109807e 0x47e063803f0932))))) (q (q (q (q (w 0x3972091c5b31c39 0xe8c665419b807e 0x1aa40cd8387007e 0x267c24c87371766) (w 0x1a7c178831306aa 0x153408481231be6 0x4260638071023e 0x2b8400d81d311c9)) (q (w 0x82401f8017001a 0xc40048e00823f 0x434496419b8e56 0x26e465e41ed8016) (w 0x6a20fcc4370de6 0x164c08881f11a6a 0x7e40088013128e 0x1a6c5d9819b03da))) (q (q (w 0x7e634f832b063e 0x7c208fc107023d 0x28544018a5b0b26 0x244049811f0332) (w 0x12645048bd303f2 0x1aa43558491092a 0x2b3c5d98dd70d4e 0x1a7c195831f0626)) (q (w 0x1e146a38a38823f 0xcac08f884506d6 0x126423d803f0d3e 0x307c0e982e4823f) (w 0x6442288130036 0x1a14091800f002a 0x1aac3538bb3023e 0xfc06384990212)))) (q (q (q (w 0x1ba441740c780e2 0x1e1c3d381c30d56 0x17ac189832b0b26 0x184442e869b0d3e) (w 0x47e5d98cd11b22 0x1aac41781f71c05 0xfc08f867d1cfe 0x1c603880c7108e)) (q (w 0x47e58384110b9d 0x370a0fcce9f0d3d 0x370a11cc03f133e 0x3ad44ef42579d6a) (w 0x225c44e83ff0c52 0x212402486ab0b46 0xc941dc42c590fa 0xb8e0d78049056e))) (q (q (w 0x1ea419981c50f11 0xee41b887f105cb 0xadc6ee8bdb14ba 0x24c2176c2e3035e) (w 0xcce6518a2112ce 0xbb419ec1cb1091 0x1e2419987ca868f 0xb8c199c1d10382)) (q (w 0x1ea2171c2ed1092 0x2252171c2e3068e 0x22743728831048a 0xb8c44c81af12da) (w 0x62c131835285c7 0x1f2c0ab82f305d2 0x1e240e281bb0f52 0x6bc1b683b5065a)))))) (q (q (q (q (q (w 0xdc417241bb85c6 0x1fc415883b70772 0x6bc1718ddd0376 0x1ea20e2c33d0377) (w 0x12442481c50666 0x281c6f341bb8376 0x1ea40df87cb035e 0x6ec78187670392)) (q (w 0x24c40298e1e838b 0x6fc3e58707038a 0x3c0c3b381c90f52 0x2ef20e2c1af0376) (w 0x6ac01089570306 0x1f2c0e280fb03ba 0x3c0c0df88490f52 0x1d9c0d781d30392))) (q (q (w 0xddc75740fb8376 0x6fe2f2864a8307 0x22620e2c0db0319 0xbc462f4263961e) (w 0xb962478ce685c7 0x39d2174c62514c9 0x370a176cdfb189a 0x18bc6e1432d8c56)) (q (w 0x145428b87248667 0xd1e3738ac0867b 0x6021b8c03f0b31 0x18b46e141818aaa) (w 0xede533803e86f3 0x9d21e6cedb0765 0x2224654840f084e 0x284213ac7711192)))) (q (q (q (w 0x6d60cb8dd1036a 0xf3e08581130e69 0xf4610482070575 0x1e643d587630f3d) (w 0x229c0a8883c87db 0x318444883b8883f 0x1064251443f864a 0x1106345801c8833)) (q (w 0x18ea22ac1e11999 0x4044f3448d8542 0x12760ad818a892b 0x2232253c513121d) (w 0xd141d944c58eb2 0x2ed41808247099f 0x34a40f4880689cb 0x200c64b86ab03d3))) (q (q (w 0xc044e182c909ca 0x14146b08ab489cb 0x2e9c09381150d56 0x200c11a8c971236) (w 0xc1416482d105a6 0x139418089c3004e 0x139656684ce846b 0xb4c11a83010d56)) (q (w 0x13be2208dc2846b 0x107475145018e46 0xb4c6c285f107b2 0x343c28045158592) (w 0x268475545018b6a 0x8d44cf803f0a02 0xb440ff830505a6 0x2b1c0fc87f4846b))))) (q (q (q (q (w 0xc0407786ab0d62 0xb4439481ff07aa 0x343a0fcc66b05a6 0x7e411a43d59342) (w 0x21ec6d38872846b 0x14061a486e70dd6 0x333c18283d51b85 0x7fc4d28501007e)) (q (w 0x2fac3f643d585a2 0x28fc3bd85130e6a 0x24c44f3836b0632 0x1b3c220868d1d56) (w 0xb4c394872107aa 0x8d416881ff078e 0x29dc29e41f983f2 0x3ad41bc87d2846b))) (q (q (w 0x22621eac99f007e 0x370c31c811d0d1a 0x3ad42c583d4823b 0x334c43e43d5807e) (w 0x21fc4458887110a 0x246c1dc45019d6a 0x145e0d78f1517f6 0x1d4a28ece351c71)) (q (w 0xa84643453d8a32 0x1526346801c8a8b 0x175c1ea82bd0a01 0x5c431b455f8b46) (w 0x133a0b8c7d70fb6 0x358428a44cf8602 0x275c26786ab159a 0x404086830505a6)))) (q (q (q (w 0xc040fc802f0226 0x1d62268074899f 0xb0c358855f0095 0xbc0898a29060a) (w 0x434267899f0602 0x21220fcc2d303f2 0x12bc4a944cf9d82 0x196432e85c30cee)) (q (w 0x1f1435889ab0f9a 0x18bc22087d90f9e 0x1f4c40182670096 0xbb43ed85d90bda) (w 0x11416482c31b0a 0x5bc18089c303f2 0x452257c6ab05a6 0x2a522afcbd5184a))) (q (q (w 0x231c3d8876d06d2 0x13bc2b8c03f10a2 0x267c01f82af09df 0x22424c80b28aef) (w 0x41467b80610082 0x8e42208eb50ae2 0x2434f8d650aee 0x36642f584af002a)) (q (w 0x12c6c285ed1006 0x1aac1768235133e 0xc044e182d30592 0x2af4277457183f2) (w 0xb442b8855f07ba 0xfc25780150012 0x36142f688031b32 0xbb411a899f0096)))))))) (q (q (q (q (q (w 0xb4c0fc89c30d56 0x2b1a257c2c90602 0x13aa277ce3519e6 0x3ad41ee8105157a) (w 0x13bc34f82390abe 0xd3c67f84af00ca 0x200c4cf804b1b32 0x361417685ed046a)) (q (w 0xb2416882d30d56 0xc044e180150012 0x64a257c30503f2 0x194297851d09ce) (w 0x59c07e811106ee 0x200c2f581f9095e 0x270c1698d850bda 0x10d228ec2c90602))) (q (q (w 0x17472780b30932 0x19ba2b8c19f03e2 0xd442b88a611b5e 0x59c07e82c90d62) (w 0x9341ee8571807e 0x12bc004823501fa 0x17b440181f904be 0xb2417689c31b0a)) (q (w 0x147428982d30602 0x205c68c88188aef 0xe44039457d904a 0x1840f881a88b37) (w 0x14742978577009a 0x8d42f5816701fa 0x200c0fc84af0222 0xbb44e18d850bda)))) (q (q (q (w 0x147616983010592 0x196a2bbc04d0351 0xb1467d8379132a 0xb1601f8eb50a02) (w 0x1696721859b1895 0x9341618571058a 0x19d4182823501fa 0x1a7c56383dd0d62)) (q (w 0x200c2bb825f0a3a 0x1f740b389c30bda 0x361400482ed0886 0x444164830105a6) (w 0x3f40f881f9095e 0xb241768235095e 0x13ba11ac30105a6 0x10d2162c37700ca))) (q (q (w 0x2cc02e84990d62 0x59c727808700c2 0x97c00480fd049a 0x370a176c2c91006) (w 0xbb411a44358b36 0x1a7c56383dd058a 0x36142f688030a3a 0xc044e182c905a6)) (q (w 0x1aac0fc84af02ce 0xbb601f8434846b 0x1bac44c8d19114d 0xd2221ac349181a) (w 0xb4c21a44439a52 0x3ad411a88e105da 0xb4c07781110afa 0x110e3558442886b))))) (q (q (q (q (w 0x16344ec44af846a 0x3c1a28ec03f15e2 0x176447c851d0d56 0x2ec428986a30b12) (w 0x3f418084af0a26 0x305c21a8111046a 0x10d607e8111086a 0x1ea2257c54905d9)) (q (w 0x225c424889d170a 0x2062257c4af130a 0x12bc41288170852 0x19d428e8f068853) (w 0x144c47c85890d3e 0xafc51083510852 0x201a214c5d91392 0x185c14484290886))) (q (q (w 0x110e12f8051085e 0x1940308cdf03e1 0x10a4059451d84fe 0x2412681a903e2) (w 0xddc221442982ce 0x6a428e805d0d56 0x15c612f809102ce 0x15c4214836f0885)) (q (w 0x97c28e805d08d2 0xf942d786ab1006 0x16d42eb85d1160a 0xb2404881a9086a) (w 0x44411a83050602 0x168c0fc816701fa 0xffc28a436f85a6 0x2418283010d56)))) (q (q (w 0x10a60fc8111046a 0x168c214830109c9 0x15f2214c6ab05a6 0x10d675a840f05da) (w 0x162447c8b531e0d 0x140468386ab0bb2 0x3bc2d183ff086a 0x10a407e81110012)) (w 0xc140fc823506de 0xdbe16182d30602 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282282671486287045049010348046),(2,3874275668825586860071),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,16241320050),(15,149741191130553663760414387449564330541090),(18,109412682498185),(25,532374065546827429634485895303),(26,16241279009),(27,117112015798416),(31,1572993),(33,118209916428351),(35,576525628791570479),(36,117660630597718),(37,507950),(52,72845898136035275971076235),(56,1139543211372970062),(57,12885426239),(58,111611974221965),(79,1080990368835772566),(80,64878769848367),(81,409872651033993247),(83,968382784086392978),(84,62871780292669494613074056),(85,71334740848004539675189385),(94,127008023109785),(97,8117414157133615882380),(99,9335137987568378314830),(107,106113476329519),(108,119305602203680),(110,64383048328715367900954771),(114,986402681496264843),(117,576521232355876926),(118,62265546468405657786728582),(120,1139543212379799765),(121,4353827965996921774105),(125,14362001441),(132,76473450394160155155742798),(139,4219216619733752382352090463322248),(140,1012672734756945604285812719641),(141,132505111437488),(142,329433212705108475578768742705520125018144),(143,70126220951341723503149250),(145,9335156015710917484738),(153,38688024583653881232490513),(154,86871888756769),(155,64878769872943),(160,1094496220117393614),(165,117570471193471488694116358),(166,576511335140163601),(167,576525630670594095),(183,10603716638),(184,76171181784506239835308062),(185,981886983952629915),(186,4243246592293017018410),(190,132506655064257),(191,9135411188751258165245873797788206449078548275226),(192,50032745603101),(193,7896057746692873887830),(194,1094507216106094773),(195,310374242490502703344517289643383903584392),(196,8929264583050610270409),(204,126455783800975),(205,72846377796418288338919566),(208,10066747431),(209,12685058214),(216,69521647325042818839863500),(218,4722659249284775665693),(219,977373488317800582),(221,117657475661857),(223,1085494517749383337),(226,66496823744058005826723980),(227,711654512695713825),(238,869282149592932502),(241,4058639521273291857951),(244,16913400001),(245,8892371071810292359313),(246,1089973375546417287),(251,15436726383),(252,102816350920842),(253,873790146729820294),(254,873792345753075846),(255,873796743799586950),(256,124804368777350),(257,8043712753078981705863),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(268,571997215260455925765106925736),(271,963857189662777374),(272,1324114368224616454),(276,126455112851590),(277,576511335677034521),(278,1094501717474140307),(280,644075225155715142),(281,47757883100083163761082398),(282,132503701971095),(283,31738066224965565326655522),(284,105563720433774),(287,15436406921),(290,516155),(293,76169927342866526766587951),(294,128103306305670),(295,64986662715320738306547847),(298,105565666361408),(299,8929260077246053204030),(301,8560329705974331457736),(302,10994736881380184383498),(304,132506654998701),(305,8855401038956714442784),(306,12483649674),(309,932325396946477086),(310,59927343505434),(311,113812540997776),(312,1035946125620854931),(314,8855364976076177235999),(315,8892371099301103386824),(316,963857191877664907),(317,1067478468093370536),(321,41875144472763757057525538908229812372),(325,33550089841283958229434394),(350,981898531508961418),(351,131954281685136),(352,8080610766820489085070),(354,623995833406171577605074141323),(355,126456186683569),(363,1089973376486105234),(364,680108420758126662),(365,3948017612972643278877),(366,127008761307337),(368,576510785451450397),(369,15570804917),(370,576522880884670481),(371,21270183516042084069223398876610363458),(372,4169243409676329164814),(374,105561036013615),(379,69823878766430176404488331),(387,9039881987201338376343),(396,16175128771),(401,126458199466090),(403,72846303590529153299120157),(406,576525630670618671),(407,7969569969320480964665),(409,576525630402183215),(410,119310837670039),(411,1098979472738844704),(414,15052993573043837698114),(415,32989308665882),(416,138554639917243),(417,32438948806682),(419,68725382578205),(420,12953059375),(421,842268249483878547),(424,138553096110173),(437,14497112150),(439,981887535117754519),(440,105559022501920),(441,1139516821147680944),(444,576525630402322494),(453,968361891486384273),(454,968361340858146959),(455,72543592668924207797231675),(458,118209849499795),(459,12483543103),(462,1085495068042330281),(463,1035941176878686272),(468,846779545692643475),(470,8412557571908487667847),(471,7969961796231957798986),(472,11946762390),(475,101166680899713),(485,981870490338172944),(486,8855306453475109806224),(487,1080982118203474032),(488,72542707378366794821615750),(489,68727396483134),(490,73148498552834855440867375),(501,118209849327775),(502,65893320069447219180814364),(511,8523413693231168536710),(512,1035941177416278150),(513,69521130771167260737863874),(517,76473450403171203775324336),(519,16107815023),(521,481918149437284378),(524,1080983221607956624),(527,8855419042361449373723),(528,133606837706953),(529,65289669010057027776749704),(533,118761685901447),(539,119860459298954),(540,119860593516682),(542,1026919682631073959),(543,138551418642592),(544,16241320039),(554,65289410557456870878118033),(555,5866771760855215292522),(556,599232500292505204447992463560),(559,14429864089),(560,481935193277063238),(561,495439944778072078),(562,495439944778039310),(563,495439394686681102),(567,623994928667391452268266717384),(578,4612194984014454841361),(582,38689795687284129957158959),(586,84122774093910),(589,8892357580805304238225),(590,56826413324833400558870668),(591,1080978823360110792),(595,119304595562528),(599,41875590787293676623301454723803742255),(600,15503794329),(610,9298086822850157166606),(611,981902380739747986),(612,1089988771796639890),(613,1089990970819895442),(614,1089990970954113170),(615,65894353240215193989414934),(616,282280555386464868729791021074),(617,562985691508981786),(620,8412683685340961161351),(628,8855473104805412118728),(629,31905285437549639969314025406152704140),(631,623995833443101097848047091852),(635,531473140380483654),(636,396364601467912214),(637,531473140380483606),(638,127008761307271),(639,531472590289027094),(646,15503909017),(650,76171182108807749573173416),(651,68915671629078178661859361),(655,72846193319972551012139192),(662,73449401707039624707416202),(665,4243215057748501389391),(666,1099010265910542536),(667,8523364123945299230854),(668,50583642390554),(669,50033282596890),(670,684626314170916880),(671,7674638247921580048399),(672,69823436044572409723961478),(673,8523269561547331199114),(674,4612194984014522097711),(676,16241320023),(687,564566249666992866259488620678),(689,2515266406971510306941989988876316),(690,7969961829218715820106),(691,66196547657538609962229900),(692,102815478497427),(695,9335079443521531822237),(697,968361891486474385),(698,138553297944732),(700,76171255940843680185090215),(701,720663362090942603),(703,562999986569347103),(704,517964540790104138),(705,481935743771074586),(706,4243161012903637934105),(707,4353827965996922167366),(708,1080981568514555993),(709,576525628791447583),(711,534855082600846817327569305679),(712,1080983771161509969),(713,76473561164692741804105885),(714,8412683683695116361863),(715,981890282084319265),(716,70374650413088),(717,12885418031),(720,132506990534857),(721,1982691),(722,963875883574829119),(745,8560329705974465749190),(751,8892285521011236274349),(753,535987736466440234),(760,1080992019110232232),(761,4612167939325604257818),(764,486447588594638895),(770,8486470663288825249942),(771,4722875450105845383200),(772,277331515939597768003812868140),(773,307042076882487431396084695084),(780,138554573168812),(781,1080949682140225564),(782,105563317682209),(794,1139542660073562256),(816,105563720335393),(817,65289927079803932852248712),(821,87421308977238),(823,70374918914080),(824,4929197527577664523124847410462870),(829,66498926925102680015872140),(840,1837534076560261206),(850,132506655146182),(860,563013732679901276),(873,138554639777961),(876,927828394320977935),(880,1089990971020664967),(881,8523269561547263983754),(884,4722659249284775673885),(889,8486466158039661658246),(890,122406174417886809864421391),(891,14315123789751604543522),(892,15089887040847405711394),(894,14499591230488700059682),(895,14647165183078376472610),(897,1080977170870444062),(898,1040445877024596103),(900,3186987),(902,14647165200672710262850),(904,118208171557006),(908,80273610948675),(909,932332543839166510),(912,711649014735487006),(913,1035908187906162790),(914,15052993570294320398402),(915,873799493921005706),(917,132506788880518),(919,118761685827737),(921,16980443317),(922,1080944184179867760),(923,105563720646689),(930,5756041752418271633441),(932,355820107844632593),(933,80273610948714),(934,1884387),(935,562985691509096496),(936,4612167936026263920666),(938,569519219266561946583702241474),(945,414381198463688735),(949,810742502202146832),(957,684627416971264024),(959,105563317993505),(971,932333094467510411),(973,576509136116899857),(978,68725584363552),(990,517964540790104090),(991,8855301932278463569979),(1000,125906967576609),(1008,837749804301860922),(1010,76171181937670412097519674),(1014,927821796849270862),(1018,981864992377716826),(1019,64080595611984007657504902),(1021,138553095700573),(1025,1026919683100868776),(1027,138554572808238),(1029,1135006073687965820),(1037,106114214789265),(1098,12953059390),(1120,72846193301955953345216706),(1131,105562780868657),(1132,62127709175878),(1133,131956832059503),(1134,1026942225639678146),(1135,113813011112078),(1136,16108011631),(1137,33247747651866065744683025),(1138,4722659247634904252433),(1140,8412692696941886718105),(1141,576509136184016927),(1142,48383880863775),(1143,8486484160886587252763),(1144,1080990364070625361),(1145,675572933414297626),(1146,972895730972352647),(1147,8523422700980246069390),(1148,117657945587801),(1149,76170370253894177950154810),(1150,8412670175645416308881),(1151,68916594069877852527411339),(1152,127008089907353),(1153,4169256928722756689952),(1154,1080983767806247005),(1155,4722875425365692899360),(1157,12886425663),(1159,62128313196576),(1160,39881627086777164891029225775240962187),(1161,716157012677836886),(1164,134154915471511),(1166,34156212980577554080808998),(1169,720663362091008139),(1171,132506990731440),(1172,127557778735257),(1174,1089973375546343570),(1175,87971601793177),(1176,963850593868234838),(1177,4722659249834732945440),(1179,576511335207272479),(1180,569510450753863020395029332010),(1183,1134987379708313724),(1184,864771402066083904),(1186,1040449725382910154),(1187,8929260061854367105158),(1188,118211795427475),(1189,126456253702278),(1190,1135039611141693582),(1191,116009685147786),(1192,132506655146150),(1193,2089335797133173826439968242941962),(1194,132506789093554),(1197,134154848501913),(1198,124808999395466),(1199,4058644027621698297887),(1200,1080990368768385136),(1201,932347937941610635),(1202,14315123807345938333762),(1204,139104530137272),(1207,120411020517523),(1208,7084265876919165763648),(1209,968356393055764614),(1210,16309223605),(1211,14430003350),(1212,1089988770453708864),(1213,986406526632845459),(1214,576511335677427744),(1216,4612167953620799184925),(1217,139104530268376),(1220,118209446666303),(1221,914317595439652998),(1222,7674777888648294695046),(1223,1035945575462789254),(1224,8855274911783164182555),(1225,1035941174596984862),(1227,1134992872366907451),(1228,8486340029205837258813),(1230,927847083804196911),(1231,12886196287),(1233,4722659247634971361311),(1234,80273610948654),(1235,66499000698579723998519450),(1236,8855364965631085215822),(1238,8929206034605582499975),(1239,873796744135131270),(1241,4058499894839288782862),(1242,9334975834338937225364),(1243,1135039612819472587),(1244,118761685950611),(1245,11342651527),(1246,134702658117778),(1248,8486340030308973068315),(1249,1876152),(1252,1966191),(1253,131955691233424),(1254,1040445877024571527),(1255,1035945572509343772),(1256,716158662750707862),(1257,968376734893449369),(1258,864792845160382608),(1262,4722875450107925749777),(1264,1135039612819210412),(1265,4722929492202868924445),(1266,33249407921889691792883726),(1268,6530642832140206915598),(1269,292768064666468384),(1270,8486470663288824971398),(1271,87971601719431),(1272,87421308977176),(1273,563012083009683516),(1274,936862532081139847),(1275,68916852369334729495330955),(1276,72846303441910365596123168),(1277,6530723898583773806624),(1278,517972787932512298),(1279,13087531094),(1280,968376734893326470),(1281,963872585039945786),(1282,508942495175229454),(1284,8892357580805304344770),(1285,932333094467453063),(1286,8486488680436113498246),(1287,1621361293842251815),(1290,8929260061854367105167),(1291,475416732267655761036686114833),(1292,1103514963975757970),(1293,106115020095645),(1294,563012083009323025),(1295,125908511481958),(1296,87421711687819),(1297,1035930728699945094),(1298,15570739350),(1299,7600923336362504347663),(1300,12349202567),(1302,131951059542065),(1303,1080943079768596527),(1304,282282671486287056044932063263),(1305,139101174407328),(1307,936862535235461255),(1310,126455783800966),(1311,1040449725315760270),(1312,127005942292615),(1313,7084252354570109820987),(1314,118211594215559),(1316,932332544577454225),(1317,56220363837385566910365728),(1318,118211594494102),(1319,138552290582606),(1321,968389382498336903),(1322,7084387452663326171179),(1323,1026942225236975816),(1324,4722659249284238778385),(1325,1035915885896949894),(1327,1135040162575352020),(1329,14027399352),(1332,837768498281513018),(1333,414374600655503377),(1336,968391031765778567),(1338,1135009369000632363),(1339,133057081778345),(1340,48060594291948071934803992),(1341,127007620407462),(1343,73752592532275843088703636),(1344,562999987106209809),(1345,562985691509030944),(1346,563012083009732682),(1348,132506654998704),(1349,1044953324406112407),(1350,73148904457761274146980013),(1351,9298244508218461757648),(1353,76171255940843680185082023),(1354,4722659249833927499793),(1355,1040449725517127830),(1356,68725584248858),(1357,126457193234599),(1358,114363102093451),(1359,3947882487389488463886),(1360,936862535235395729),(1362,62129655570505),(1363,4722659247634904244241),(1365,8854932601372676767758),(1367,2914864813214439653390),(1368,11946680473),(1369,132506655146153),(1371,914291204677189674),(1372,126455716831366),(1374,1085484071449370769),(1375,1089998115900219527),(1378,62128312811537),(1381,932332544376094859),(1384,1044962122311327951),(1385,1085494518957662415),(1386,118761685926023),(1387,562999986166915103),(1388,114363102478471),(1389,14161477779),(1390,16376332441),(1391,968388282986668167),(1392,864790096045736000),(1393,481918149437308975),(1394,69521204589670402503540930),(1395,806209212203679826),(1396,13356171399),(1397,3948013091778883608607),(1398,833228057832972320),(1399,126456186683560),(1400,563012083009781840),(1401,1085495067303846033),(1402,50583642456138),(1403,97318121816214),(1404,9335147007963315970217),(1405,35738087718941),(1406,4612194984014454988847),(1407,4169243410226689130510),(1409,1089998118584795305),(1410,15503999145),(1412,127558852665479),(1413,134156593717464),(1414,68725584314442),(1416,127008023134343),(1418,1089990971155439762),(1419,9298140883638609731611),(1420,1080992019110232231),(1422,113810192195719),(1423,1040455773166289031),(1424,134154714284185),(1425,73752444521417458265636934),(1426,132504104706229),(1429,118207633956927),(1430,1139516820946133137),(1431,127008023060630),(1432,1040450275608510671),(1436,38689795687284131567771695),(1437,16376332481),(1438,4058576456583313965070),(1439,50583440990240),(1440,576509136184401952),(1441,4612194984015730270287),(1442,576529477887787040),(1443,508942495779250208),(1444,7933036814230610911367),(1445,50583642456090),(1446,4722897966455654572094),(1447,563012083009314833),(1448,981899081869263046),(1450,1135039612819472588),(1451,544759813907237043329574289551),(1452,123617277192009961460531234),(1453,1040449725315375251),(1454,1094507216106094805),(1455,76171218993302443176591554),(1457,119861331779735),(1458,9297996744808886403130),(1460,1135041812513849533),(1461,1085485721589465289),(1462,132504104452159),(1463,1085494518957662409),(1464,981886983818403975),(1465,133603012108435),(1466,9298244507668705943760),(1467,73751411801025943633633427),(1468,118210050850963),(1469,87971601793171),(1471,72543149586752627638919200),(1472,8486475169635755163798),(1473,72845418363038630533013646),(1475,69521130771167260804972683),(1478,73753441132045579616452786),(1479,87421308977198),(1480,119861331747017),(1481,68724845707293),(1483,1089990971021189321),(1484,968361891486376071),(1487,6825871803763126566944),(1489,873801144060690566),(1490,133605897994406),(1492,101165741334675),(1493,118208238706751),(1494,62569364289242712597422128),(1495,1139512972655624358),(1497,16175005865),(1499,72846303590543996907642912),(1503,1089998116370202793),(1504,544757697290793403921059741836),(1505,118211594018951),(1506,7383104138712932523469848743329835),(1507,50583440990237),(1508,481917598943272974),(1509,1089998117846769830),(1512,972895731106177177),(1513,1523758),(1514,1026940026482163906),(1515,68725651472416),(1516,8929206035155875692742),(1518,968376734960574611),(1519,127008761372873),(1520,596757225045801650684908077250),(1522,87421510377614),(1523,2596420803884708148330868529954847),(1524,133605092688019),(1526,8486466149785069477952),(1527,9298140900131283918875),(1529,1040450275608019079),(1530,63475173277808086433841299),(1531,7194946341361087987798),(1532,1135039612752363721),(1533,105563720712225),(1534,4058765631409378418702),(1536,864770297587572761),(1537,8412710713539151020189),(1538,711639117788463151),(1539,309520676490623888115099762719),(1540,1040450275608092807),(1541,4178651795084069027727252813856806),(1542,133053860028530),(1543,62128581632032),(1544,139102717935797),(1546,12953551024),(1549,475414918878926339093930704920),(1550,119302380855327),(1552,127008090284167),(1554,1026940025743884441),(1555,864793393237540897),(1556,1094475876534681768),(1558,1040455773166624934),(1559,76171255945347832521400536),(1560,1135040163179331785),(1561,7969754636150751019153),(1562,716158662750658705),(1563,1035946124345761926),(1564,1089987120783999126),(1565,127008090284185),(1566,864788446711185552),(1567,7084391984856363483200),(1568,1135039612752437449),(1571,1139542662556877013),(1572,15571026073),(1574,1135041812513890484),(1575,932356186828841099),(1577,623991297203883063285142380576),(1578,932325396946477102),(1579,932333094467477649),(1580,123616834470152191827386402),(1581,72541415948638605697663088),(1584,12953551008),(1585,7084391984856363483169),(1586,133605160050835),(1587,1085494518219399373),(1588,87971601784974),(1589,689133765377703966),(1590,932333094467453073),(1591,562999987106488352),(1593,8892371099301304778958),(1594,50033685176349),(1597,50033282474013),(1599,4611978784841914384401),(1600,562985691509022737),(1601,981904030141407378),(1602,66195772889782814485037089),(1603,563012083009585200),(1604,4612167953620597694493),(1607,55616380669045303061651592),(1608,73148904453262622925979816),(1609,4612167953619255418909),(1610,7084391984306607669281),(1612,1044962121573064870),(1613,8523413693231168536719),(1615,3948013102774872055822),(1616,114907555758112),(1617,87421443252359),(1619,995415378779332754),(1620,131955220938833),(1621,105563720744993),(1622,98410250453018),(1623,986406526565703814),(1625,43434870300687),(1626,4462605538603907146411177665495180),(1627,968361891486474387),(1628,73450730012249808406995078),(1629,5866762756404336099352),(1630,968361340858089606),(1631,118210050703507),(1632,8523413693780991615123),(1633,968360791436935192),(1634,1044962120163614886),(1635,1099010265910280359),(1636,68727262109756),(1640,16980312245),(1643,927847086958428193),(1645,1035933478015516705),(1646,8043694749126906568850),(1648,35667554893689309088047126),(1649,12953469094),(1650,7084261373319203307553),(1651,70374918848544),(1652,134704335896755),(1653,8080547694432385982598),(1654,1134975281925840971),(1655,105563586428961),(1658,675620217716523094),(1659,70428415467721786926940354),(1660,83569997979735),(1662,1089973376754548902),(1664,599232500292500697545736077446),(1665,576529477887721504),(1666,126456723005504),(1668,15369683096),(1669,508963937866612783),(1670,105565666639936),(1671,1035908187906162799),(1673,132506655064217),(1674,76167713706561583159377952),(1675,119311374590104),(1676,517963990832963606),(1678,576511335945928736),(1679,481939042305957930),(1681,16175112368),(1682,139101174407344),(1683,8929260075600678404230),(1684,16913399937),(1685,106115490029744),(1686,292766414190911514),(1688,475416127804718934874925686810),(1689,563012081935835168),(1691,8855148803289835233310),(1692,87971601817747),(1693,133601804148883),(1694,9335133469123800277159),(1695,1080990362393010288),(1696,1135039612819472525),(1698,864776894657339417),(1699,83572547919905),(1700,101165808476307),(1701,1085487920612253835),(1702,1135012665455501376),(1703,371420699810197736351775064090),(1704,596758433196655324194147631256),(1705,132504104689837),(1706,7895918111459421577231),(1708,116008879358043),(1709,38690238422653799192395824),(1710,124806650757288),(1712,133056410730662),(1713,8412526040113757872262),(1714,1135041812513841332),(1715,4243233078744013488178),(1717,118209849475219),(1719,563012083009675324),(1720,73148498525821505893482642),(1721,936862535571259531),(1722,11879669898),(1723,4462655056206179551408873255616652),(1724,114363102224523),(1725,842272647530389658),(1726,8523422685585539956886),(1727,1090003066655006832),(1730,1135040162575089844),(1731,15235227820),(1732,13960339651),(1733,14497276099),(1735,33249407935400490742177806),(1736,927840490828922958),(1737,32989308600346),(1738,873799492578656390),(1739,101167150760104),(1740,15435948079),(1741,571997214854596029847532814470),(1742,139104530268344),(1743,4058499894839288782865),(1744,981870484633411611),(1746,6161707942969434431502),(1747,16980517057),(1748,517963990765346838),(1749,6530642833789474390030),(1750,72845455256518530608226440),(1752,711654509138894875),(1753,16175112400),(1755,58034269075611884840026142),(1756,1035926881885814886),(1757,8855468515433139003424),(1758,8855121781696299016225),(1761,70376663924798),(1762,1085495067438088337),(1763,4058639521273291726862),(1765,72846304045476288749224130),(1769,10603716655),(1771,1876184),(1772,1080969473349263407),(1773,13825335343),(1775,6936696433977169379421),(1777,14942425704639981224002),(1778,4058576456033222402062),(1780,15053106169082238533698),(1781,101166211080327),(1782,837770697841623155),(1783,932347937874485393),(1784,66496823744058005491163275),(1787,981890281547448353),(1788,797205857883873312),(1789,134156593717432),(1791,562985691509096480),(1792,8043712773423704948874),(1793,70376663924795),(1795,1080980472493310064),(1796,4612194984015327404091),(1797,932332544376094855),(1798,15052993573043099418649),(1799,4169256928722756698144),(1800,981890282486972449),(1801,4612194960923368480800),(1803,1022376496222134319),(1804,131955220668495),(1807,87421711761561),(1808,32341680539510592244146190),(1809,292766965087731744),(1811,535964093543481376),(1813,132506654843053),(1814,414381199000559647),(1815,1080983764786307162),(1817,126457662529583),(1818,1135041811104358579),(1819,64986588856281901023961222),(1822,132505044066449),(1823,1040450275608486038),(1824,64684320498886195725615238),(1826,118761685377159),(1828,79171951271969),(1829,72846488431801645016768544),(1831,8892357563211104788625),(1833,4722929482856147451921),(1834,4722875425365827223584),(1835,14496997542),(1836,131955220668463),(1837,7600923328665922953231),(1840,1135026962529230864),(1841,995410430440046736),(1842,9298239962829606625341),(1843,8855419025868774957083),(1846,4722659247634904195089),(1847,1089988768037789724),(1849,76169927045596515364372512),(1850,132506655064248),(1851,15571148995),(1855,1089997567486255182),(1858,6493974569610130817105),(1859,8117553796212875042955),(1860,981886983952621703),(1861,8707655931444491026493),(1862,66498483964537087903039633),(1863,133056410804359),(1864,321263112565330333312722423503567937839244),(1865,55617266144289887205113992),(1866,3947895998188370518033),(1867,936862535235281035),(1876,133605159772313),(1880,508956790973792285),(1882,133056343752823),(1883,4722659249833994739744),(1884,1080962878159519856),(1885,1094507216105832629),(1887,133606233538741),(1892,1139543212379734221),(1893,1085495066498629805),(1896,106111194497130),(1900,1080966172666880043),(1906,126451824091242),(1909,1085497266461581488),(1910,1080969473886650401),(1912,86871619674145),(1914,981883686357368922),(1919,133056342974570),(1922,1135039057962598493),(1923,1135024764043100249),(1925,1044951124510441651),(1931,1035947775424913498),(1932,1135033564296872055),(1933,1035911484024758359),(1934,1135039061318017102),(1935,1089975026156241062),(1938,9039881994897987117208),(1940,828761299496566952),(1946,138554639917225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c02585a51a31 0xdbe358836e8853 0x132a11cce7f0471 0x8d4403443589be) (w 0x1aac1b7804b133e 0x196c2568e108887 0x62c092869f0cea 0x17c01a86b10a92)) (q (w 0x1cdc082815f0376 0x6bc1da85171956 0xdbc0fc82d30586 0x229a01ac3011386) (w 0x49660788c90b06 0xcda0ddc25f0511 0xc0401a854d1c6a 0x97e35582351a52))) (q (q (w 0x1a7c09684e701d1 0xb4427781930322 0x142412b412d8592 0x157c1f1869f09be) (w 0xb440af812d00ce 0xdbc6e989c3002a 0x8d469484431cb2 0x17bc2f4840104be)) (q (w 0x1aac6c281f90012 0x95e18082c905a6 0x313411c850907a9 0x1ac41a883371aca) (w 0xecc12b8d291cb2 0x17a412385ef0802 0x110c1b781f90012 0xc046c28235006a)))) (q (q (q (w 0x8e616986ab0592 0x5c2123cc0f1ccd 0x91c09241718e06 0x4944d4888c824b) (w 0x1ac433a835102e2 0x176472c83350d3e 0x4962d18d850bae 0x4940af80650259)) (q (w 0x97c11c88030a2a 0x7e418282c905a6 0xc044e1836f046a 0x19635580350886) (w 0x49642a8e650749 0x4b658a84350d3d 0x127a032c34500c9 0xd1401a41718836))) (q (q (w 0x8e6355843e806b 0x8d469480d7100d 0x263a06bc6ab06de 0x23c468142478a0a) (w 0xfc22088c71146 0x24442fe811c84af 0x267c01f85e9185a 0x95c0448dd90bb2)) (q (w 0x2241a286b11b86 0xd44e181f9060a 0xb241808d85007e 0xdbc06b899f0096) (w 0x1944e482d30b46 0x356a12bc2350d56 0x3bfc42888c70542 0x370c01f84411afe))))) (q (q (q (q (w 0xc046c285d9007e 0x35c4cf804b0592 0x1aac4e482d306de 0x17fc08e425f846a) (w 0x152444e8899112e 0x267c01f8dd905da 0xb141a884ae823b 0x174217855f0d3e)) (q (w 0xd341a7811d00c2 0x17a45e586b11006 0x272412b825f0b6a 0x54004830505a2) (w 0x270c032823503f2 0xb4c6c285d9006a 0x1aac02582c90602 0xd61b780d7133e))) (q (q (w 0x18619485ed1b09 0x1841878d7d1525 0xb2416988030652 0xcac6844061806a) (w 0x169433740659386 0x4760fb8dc281af 0x1dd20fcc4f508c9 0x292c4194235958a)) (q (w 0x33f212bc83d1082 0x293a12fc23b15f2 0x2f9c41442899b4e 0x267c01f85530d5e) (w 0xb163e185490dae 0x8da169c55317cd 0x151431c83358812 0x884000825d0bfe)))) (q (q (q (w 0x1bf437f870b0e1e 0xa3c4d98365045e 0x61508b47120e 0x3572110c6af0a91) (w 0x361c11285c91d7e 0x12a19bcd87174a 0x1a7436b85d91672 0x1a3c41c8dfb107a)) (q (w 0x199c6fd883d0bfe 0x20e42a4883b0612 0x280c33743458d1e 0x154c4be434d8aa6) (w 0xd321b2c26108f6 0x267c01f83450656 0xd162788221058a 0xc4c1b28b471079))) (q (q (w 0x152419b82c5007e 0x1a3c11088390096 0x11ec2a2434d933e 0x1b5c000807708ee) (w 0x12c41a87df0d1e 0x45a1882e8003 0x641d859d0f82 0x98473a847b1839)) (q (w 0x17341a68001107a 0xfc19b8267068a 0x20e41628549133e 0x611087c10d1e) (w 0x47c4ba826114d1 0x2acc2f0882d1b96 0xcde18f8eba84cf 0x2d746128a031941)))))) (q (q (q (q (q (w 0x29a41308a090922 0x20b45598267066e 0x144c5a24267906e 0x2d146248a02868b) (w 0x25d21a2c4f1068a 0xc7c1668681171a 0xa8436b8638869b 0x17fc41d4365907a)) (q (w 0xe941b2804a874b 0x17642788267107a 0x15243478839068a 0x267c01f82210002) (w 0x1b5c1694001858a 0x1a3c3e986cf0db6 0x99e18c88728443 0xb1612286ab1019))) (q (q (w 0x1c6c1a782030621 0x59c0b18b8f134a 0x5bc122880d02d6 0x24c511871a8407) (w 0x9046c24345835a 0x1abc114894b041e 0x10a2120c245101a 0x20941a983090756)) (q (w 0x3bc35888190d5e 0x16c12081a901fa 0x41c38d81110de6 0x20341a2810d171e) (w 0x20341a2836f048a 0xdbc5654241848a 0x91440682d103fe 0x28b450e43459026)))) (q (q (q (w 0x30f413d89271046 0xc7c00b81f10696 0x2074122880d00e6 0xc943ad81a7104e) (w 0xc444d2808f047a 0x208456581ad0616 0x90474783451562 0x9ee122880d0d5e)) (q (w 0x1df413d80ef1b51 0xd144c488171562 0x209440c82411d1e 0x91440686af0d62) (w 0x5bc40a82c50406 0x166c36a83488407 0x1aac40342038406 0x65c4cf8b6d0732))) (q (q (w 0x80c0cb83970406 0x231a120cdc30407 0x8863478f170442 0x9ee1e283c708f1) (w 0xb1623c844708ed 0xd1660a80a518c1 0x206c1dc827d1ac5 0x1dd447187da8697)) (q (w 0x9f4794436594ea 0x31841dc881b05d6 0x80c44a436f864a 0x28cc1a58c60872f) (w 0x39a1a5c3251386 0x304417e84e70182 0x358a060c68506fa 0x331a073c2b10556))))) (q (q (q (q (w 0x34f46b142fd8d8a 0x30407383b30702 0x34a4596834b03ce 0x270c671830b005a) (w 0x3902060c397064a 0x1c1423b85cb07ee 0x2b42f886eb1112 0x34946088345083a)) (q (w 0xc9417582cb0e66 0xdbc69481df03ce 0x3052056c3970182 0x200a073c3810556) (w 0x39c19289c3015a 0x2b61cb80c11a52 0xb0c41e8991067d 0x3041b781df03ca))) (q (q (w 0x2b415883b306aa 0x2b61cb86eb064a 0x8ec11282fd0765 0xc841078baf0642) (w 0xa32060c3971a52 0x305402582951db2 0x3ae467e83810436 0xc9436886a70c6a)) (q (w 0x2b41cb82031a52 0x2b61cb86eb0182 0x7b40cf824708ed 0x30437383648183) (w 0x318414a82b70c86 0x80c0d182cd182a 0x17ac59d8dfb0da2 0xc3c06589bd0d3a)))) (q (q (q (w 0x306056832519c6 0x21044558b170a71 0x44437984250dce 0xd446a8819f021a) (w 0xecc093837f050a 0x33f415683b70d5a 0x37ec59d80c11e52 0x338c18780cb137a)) (q (w 0xed2060c0ad064a 0x3ca2065c31b0346 0x32e06583b9055a 0x35c2060c0c10691) (w 0xbbc5128dfb0c86 0xc9418282cb059a 0x454282898c81cf 0x4444a6852e8347))) (q (q (w 0x282409381a3033e 0x11d20cfc3251386 0x41c04a81a3936e 0x1a1c504819f0022) (w 0xb4133817d1bf6 0x39c18582c712aa 0xc944e18633056e 0xbe46fd8aee81cf)) (q (w 0xc940738c1505d6 0xb47158d6281cf 0x66a016c30b15de 0x192451486ad0922) (w 0x38ac142872b1922 0x30540168f291d96 0x10f2016c3251386 0xc944e1802d055a))))))) (q (q (q (q (q (q (w 0x39c5928c60805b 0x80c02580c1005a 0x2a6c51b402d815a 0xd8c45540c18452) (w 0x368419f853907da 0x2b479a802c81cf 0xd22016c0ad1b4e 0x80c025802d0512)) (q (w 0x1944664402d815a 0x154c0a8833f1c5a 0x286c0f283cc815b 0xb20cdc31b06f6) (w 0x34a41cb419f8d56 0x172c58c419f833e 0x91e01a830e83cf 0xb2144c32519c6))) (q (q (w 0x49c18342ab8d5e 0x5f46fd86a51882 0xdb469582c70b46 0xc2c1558a771ac6) (w 0xa246a98061075a 0xc944e182391b4e 0x2302016c19f005a 0x2cc425a8a091ae6)) (q (w 0x27c4505406187ee 0x243af8737039e 0x91c1844127835e 0x11745ea80c682fb) (w 0x130c25e8114818f 0x73e74b898c833f 0x13ea123c2a11db1 0x88c06042ab81de)))) (q (q (q (w 0x1f0c0d9875e8563 0x38620d9c1c70f42 0x303401f41c788ba 0xb1e0808c6a856f) (w 0x30da038cda700e1 0x54c61a42cd8016 0xbf665d89f085df 0x241a182c00b1419)) (q (w 0x18c44af43078dda 0x7ae15a81ea8637 0x78a172c6eb05c9 0x327c10141e38c62) (w 0xcfe1228a9e8643 0x16521a2c00b1445 0x1bac303434b87ae 0xdbe535820286db))) (q (q (w 0x2a3a1bdc3911239 0x362c572437d9b66 0xe066c4840286ff 0x362c67b4397970e) (w 0xa3e1cc828e874b 0x38da1d5c3990525 0x2c52d42498492 0x71e0e38aaa875b)) (q (w 0x370a1dac2451c41 0xe6447143c58d1a 0x47e73b811e8733 0xde21e6c3c90a3d) (w 0x240e743798d1e 0xf561228be6839f 0x1d521f6c59b1815 0x1bb472a44039b16))))) (q (q (q (q (w 0x49601f81248813 0x11ba20dc671152d 0x9146a7441d9bae 0xe4e1c989ea8853) (w 0xdea1a5c3db0695 0x84c546437b8c4a 0x93e12783ea887f 0x9c21f6c62507d9)) (q (w 0xfdc20d42718216 0x27e082809e8837 0x2772030c01500c1 0xa7c1cc44438dd6) (w 0x11a622584368733 0x2b7a237c15913a1 0x1994284449f91fa 0xa545e48826895f))) (q (q (w 0x2bd40a18dde897b 0xc9412f44e58a76 0xc945d7425f841e 0x17a46ce8bbe89cf) (w 0xc946cb44ef864a 0x1404277825e8a03 0x79a12fc3b91466 0xc9412f41e7882a)) (q (w 0x105603e877084bf 0x13be016807d0095 0x1dc40ef8cb30fad 0x13be36a802d09de) (w 0x3b44453890505b5 0x1ad40bd802d0d52 0x12a16dc6eb107a 0xdcc10d851593d2)))) (q (q (q (w 0xc9427782db02fa 0xb6e37586d50da2 0xdce36a86d10a29 0x34a216dc2db1a51) (w 0x8e611c83b704be 0x8e216dc32505b6 0xdcc1d94239864a 0x1dc4694807b0706)) (q (w 0x1ed40ec81e50fae 0xb410d82390dd6 0x2eba03dc2db064a 0x76614483250426) (w 0x1ed20f2c28909cd 0x30440cd8513121e 0xb6c192802d03ca 0x34a40ec825f035e))) (q (q (w 0x2f4a03dc07b0512 0x7a4355807b0692 0x16641e98f0680f7 0x76613a88a68337) (w 0xd020f2c6ad0881 0x1dd20f4c07b1b4e 0x21403e87db03be 0x77c19f88cc83bf)) (q (w 0x7a403d8da71082 0x8e619283b9005a 0x8e412fc6e70691 0x77c14842398436) (w 0x31841a4825f0daa 0xab41598501164a 0x369c10d8239052a 0x8e6016863100f6)))))) (q (q (q (q (q (w 0x32c1d981df0979 0x338c0168a771e3e 0x97c4668841064a 0x30a2016c07b1b4e) (w 0x1ec19282ad0566 0x30541aa8ae28197 0x2104466802d0196 0x7a403d8da704be)) (q (w 0x2f4c11c8ce30586 0x1a3c3e5402d83d2 0x88441c407b8fa6 0xb41b840cb8d1e) (w 0x542af83cc83bf 0x154c3c541e98022 0x166467385191e0e 0x13c0ca423989e2))) (q (q (w 0x63a0b9c17902e6 0x2a0c3ba425f8506 0x1f6a13ac75d0ebe 0x20ba141c7c11b6e) (w 0xa263e4887f02a2 0x5e211dc23b15ed 0x33b445542ad80a6 0x223446884c50567)) (q (w 0x6bc0c88caa85b7 0xcfe016899e864b 0x1d5a1a0cd331065 0xd263e187d70552) (w 0x3e464742838506 0xdce474866286e3 0x1e921c1c5531119 0x3e406a43b38a26)))) (q (q (q (w 0x1e7c1b4884081ab 0x5cc0c743b7932e 0xe0e1c1887e82e7 0x27ba1dccd4d1095) (w 0x120478e43d383ae 0x250225ec63d0c72 0x117469c89710af6 0x1e8439b81af024e)) (q (w 0x2f82093c75f0392 0x1220e4c4e311ba 0x144c5e34049805a 0x21542408846898b) (w 0x13a627184e889cf 0x37a2277c4811079 0x1406337859908fe 0x5fa28ac1111985))) (q (q (w 0x35cc5b5417f880e 0x127228bc3ef1412 0x19d435c449d81b6 0x1914363837c8a3b) (w 0x2fa434b867286fb 0x379228fcc6505aa 0x9ac025875704b2 0x14e63e1807702de)) (q (w 0x1304116874d0a3d 0x12c31585388a3f 0x1f0c3e0839b02de 0x1f5401686af0a3e) (w 0x17840e48c2e82df 0x157e09b804a8a73 0x20ea2b8c3b50fa9 0x267a2bbc83d0c3e))))) (q (q (q (q (w 0xbcc09c40438086 0x36c43cf42f3827e 0x51e6d08833028e 0x15ee3d3835b108d) (w 0x15022bec05708b5 0x23d44a2847700ae 0x16561958a408b1b 0xe8c673817f0cdd)) (q (w 0x5fe1ad82451266 0x32e21adc6ad0281 0x193c61845a58016 0x249c2288a888b57) (w 0xf8c504811a88a3 0x123c1a388d08237 0x2b143da45b78b32 0x34a404d81350b6e))) (q (q (w 0x16fe6948c048b6f 0x135c24484070c11 0x1af4673825310e2 0x1d446c982e513c6) (w 0x94e0a283630ac2 0x9b42ad840d0c15 0x110c172863d1792 0x21e4468848f0546)) (q (w 0x51603c814504a6 0x34dc57d802d0f85 0xba20a2c09b028a 0x10346f1873b141e) (w 0xa8c03c82e50c7a 0x1e643dc87a30f5a 0x16dc0a287b50c36 0x26c09a8dd30b7e)))) (q (q (q (w 0x103431e41359a52 0x94e2dc8236828b 0x1b6c36781bd0265 0x12d4291850a837b) (w 0xe9c3a78c268547 0x72c3c042e5807e 0x2a7456542e98eee 0x214c315829286c7)) (q (w 0x7f465f821b0096 0x2114039825100aa 0x14c432786e100ee 0x35bc42a41fd835a) (w 0xd540888a3d1c56 0x1ac457088591096 0x8f41a982f10d56 0xa44298b7905a2))) (q (q (w 0x394c425423d8e22 0x1ac4203c1af007e 0x4440d386ab10b2 0x8f41c6875f12e2) (w 0x101c686423d8e22 0x1ac41c6875f12e2 0x69c388823d0ad2 0x7f412a423d8222)) (q (w 0x4443578857047a 0x109c5f6846683fb 0x11741cf884b10a6 0x9561958dea847b) (w 0x370a1cfccef1725 0x1a9c1dc44079a0a 0x19b418843b98d5a 0x110e1fd82270bae)))))))) (q (q (q (q (q (q (q (w 0x11e416286ad086d 0x21441fd8443004e 0x21244bc802d0d1e 0x902221c02d1282) (w 0x906016803f08ba 0x2fea233c61f10a5 0x122601681af163a 0x20a401f814f10a5)) (q (w 0x21546ec8c8689af 0x135e01684d68ab7 0x15a622e82030096 0x101a2dbc10d1c15) (w 0x117410185a309fa 0x15a4357802d007e 0x101e01689410886 0x110e3578e8f1d69))) (q (q (w 0x10da2b4c6af1d1d 0x2456c86490c26 0x80c6cc8dc28b7f 0x80c025802d007e) (w 0x15a422185c188ba 0x15a6189817c8887 0x168a2e1ceb50481 0x88470145c98d5e)) (q (w 0x20e22e8cd990092 0x393c39b85d101d6 0x3664024803f0c92 0x1a7c27683e281d7) (w 0x194612813d14c6 0x40400780c1058a 0x88c11380290656 0x8e12a80230062)))) (q (q (q (w 0x1a3c032cc531071 0x2c2209ec04912c2 0x1a9c2a442238bc2 0xb4a12ac4430092) (w 0x954468802317f6 0xfc22e8203032e 0x20f402486d7005a 0x95611188a70886)) (q (w 0x9543eb80930579 0x9561fd82230012 0xaf627e86ad0b45 0x25745f9841b1359) (w 0x106e27e82270012 0x2d44251808d08f1 0x8c29783dd086e 0x2c242f383fb0012))) (q (q (w 0x10de11182bd0836 0x89c18486670d3d 0x101c576843709fa 0x80c02580090016) (w 0x106c011848908ba 0x9546e14437857a 0x117410189c9086e 0xaf420d802d007e)) (q (w 0x15242af42558446 0x2c20382550092 0xaf420d84430012 0x3ca21bc45d0406) (w 0x229c3eb8793095a 0x8c21b8589119e 0x9542a4822703da 0xaf420d84430092))))) (q (q (q (q (w 0x1ab42a440f38446 0x95601389f48447 0x110c02482230481 0x80c02580f31b32) (w 0x27ec2df422388ba 0xc4c18f8329001a 0xfc049847715d2 0x2c2038db3005a)) (q (w 0x122422e82030012 0x3aa15ec2230046 0x24b418886a708d2 0xb418f83290182) (w 0x240058db301e6 0x1174101804b0886 0x95456c82bd0446 0x304158830e8183))) (q (q (w 0x122060c0f304aa 0x39c0b740cb8196 0x634161835111f6 0x1a6474480e9061a) (w 0x191435386af069a 0x112c2268b150e9a 0xa40f78425085a 0x14942528a570126)) (q (w 0x2b7c56c8bd50a52 0x44c5298a7109b2 0x2c6d980c10856 0x306079802d001e) (w 0x144c29484890b31 0x11ec016803f0856 0x23943a940e78182 0xb401f85990a32)))) (q (q (q (w 0x101c060849908f6 0x110c02480090016 0x122422e82030096 0x1e3a075c0e70046) (w 0x5be02485190666 0x144c34f867f1d6a 0xb401f845d0406 0x282407583130b32)) (q (w 0x8c684804b0912 0x30423d80e70886 0xfc007845d0406 0x3c6a060c0f3005a) (w 0x144c21580490046 0xb401f859901e6 0x39e07980c111e2 0x39c22180d90855))) (q (q (w 0x304016803f11e2 0x2c6478540d981e6 0x80c5cf40e78616 0x304516803f08ba) (w 0x39c18740eb805a 0x44c529852501d6 0x110435780490856 0x36406080f30d1e)) (q (w 0x3cc06088e10482 0x11ec1608e0681b3 0x80c1d385990542 0x26b4289852508ba) (w 0x10ac08983f914e2 0x234060802d007e 0x30447085c301b2 0x2d1c4b040e781e6)))))) (q (q (q (q (q (w 0x3cc06088e10482 0xa5474540eb8626 0x2d2422583a70746 0x345ea88fd00de) (w 0x29c435782651b76 0x39c075842b0226 0x80c189831f0652 0xfc007800908ba)) (q (w 0x1be06c80c1005a 0x236046811309b1 0x29a073c06f1385 0x2c2218ae90226) (w 0x3ad4353813c81d7 0x39c075808d0482 0x3cc47080d900de 0x1174101804b0182))) (q (q (w 0x1d7c247859880df 0x44c5388513093e 0x213c20388550856 0x3c005800900de) (w 0x1be060802d007e 0x122401185290855 0xc74749402380de 0x65414386cc80df)) (q (w 0xa84685408d870e 0x18c6bc805c8183 0x1760448a9d085e 0x1f5a031c1d105f9) (w 0x1f5a06cc7db15e2 0x21c0d240e7942e 0x23c47b40eb82aa 0x1dbc154885281e7)))) (q (q (q (w 0x10442578b6e827b 0x2c2c4c18b5507c6 0x348c2288bd516ba 0x2542111c5e10632) (w 0xf8a132c43d1aba 0x17b41ce4287858a 0x148425a837e8563 0x384c4a042bd87b2)) (q (w 0xa1a160c93f0e6a 0x212a143c3f7143e 0x12d414342fd9a66 0x26043ce430d9662) (w 0x1abc485431d9042 0xe762cd88250667 0x205c256831d0405 0x208218ec39d0b36))) (q (q (w 0x1dc1c6875b0642 0x2de418782271402 0x242c18e80430222 0x205a18ec59b067e) (w 0x80c213859b0b02 0x75c1b7875a8643 0x20941908bab035e 0xc862cd88210666)) (q (w 0x1b540d381af01ad 0x35e48581571c3e 0x154c18e8321067d 0x1b7c11881ac863b) (w 0xf9c36d82d88463 0x109c1f3823085b3 0x205a118c33f0406 0x117425284ad0c0a))))) (q (q (q (q (w 0x359c41043218406 0x28a41618d01102e 0x6b4190830b068a 0x80c22e833f0a62) (w 0x193c485859b103e 0x2cac67088168643 0x207c10186db01de 0x1ce18e859b00e6)) (q (w 0x10c40b82311041 0xc7440f80730642 0x93a039c39d0b36 0xe743de88170086) (w 0x50c0b18167134a 0xcfc3ce855700e6 0x1c42021c90b0b36 0x4441668d010dc2))) (q (q (w 0x166c101845d102e 0x1ce1ce864f1216 0x80c2cd82d9103d 0x55c1ce8073095a) (w 0xcfc18e890b0086 0x13c42a980d70a62 0x242c021815700e6 0xb419f8531063a)) (q (w 0xd0c0d082928087 0x22a402188d280e7 0x91441f86b10d56 0x209431588ca81af) (w 0xadc06b801d1b86 0x35e195830a803b 0x68613085e1023d 0x2a242f0846d0b9d)))) (q (q (q (w 0xb461f81fc8463 0x93e016880e83fb 0x250215bcbfd1095 0xb6601681130216) (w 0x1e8218ece2b0711 0x1ab400e43218292 0xcfe1ec85168667 0x163a1a1c3f70b19)) (q (w 0xcbc6ff43458222 0x34e453c432f86ba 0xba477881af13de 0x72174cd470736) (w 0xb43c0436f8d4e 0x189c0ba439b85d2 0xe7632786b282eb 0xfa1f3c6af0039))) (q (q (w 0x33a4285403f805a 0xeae10d83aa87f3 0x72208c03f1b85 0xfc701441b8b4a) (w 0x9840c28264886f 0x11e01f8046830b 0x39a220c2e90f01 0x1f6c3ab87c1039a)) (q (w 0x18f20e6c7790f86 0x2f02234c03f0c46 0x162a236c27f04fa 0xd740564489807e) (w 0x53601f814c815b 0x127e2198c031d0d 0xb5a20ac4151111 0x1a0400e42d78c9e))))))) (q (q (q (q (q (q (w 0x1366339801c895f 0x72276c64f0b45 0xfc1d345178cbe 0xe8601f83a0874f) (w 0x19ba265c64f0995 0x12d400e452f807e 0x12e625c801c896b 0x1332264c64f0991)) (q (w 0x130c00e44cd8c9e 0x1306260801c8987 0x18ea2a4c6690039 0xfc35f455f807e) (w 0x162e01f86388b03 0x339a2c6c03f0d75 0x19fc00e4599807e 0xb5616a801c8b47))) (q (q (w 0x18f21d1c03f0745 0xfc49b45a5807e 0x170e32789788b7f 0x28622e8c03f1345) (w 0x193c52f45e58c9e 0x17c601f8b408bdf 0x23aa2fac03f0f35 0x193c5ec45f7807e)) (q (w 0x180e5ae801c8bf7 0x72302c03f1699 0x193c0c4460796e6 0xb9e01f82e68313) (w 0x72305c64f157d 0x25d400e460d98ca 0x185e3278b968c27 0x3472210c4210039)))) (q (q (q (w 0x193c4a3461b807e 0x18de327892c8c6b 0x296231cc64f16d1 0x193c50a463b807e) (w 0x15e632785788c7b 0x720a7c03f029d 0xfc1ea463f92d2 0x190601f88e487ab)) (q (w 0x2a9a321c03f1529 0xfc75b4647807e 0x19463278eb48c9b 0xb8232bc64f1cdd) (w 0x193c73f42e1807e 0x14b6296801c8cb3 0x278a32dc64f1e3d 0xfc214465f807e))) (q (q (w 0x198e3278d268853 0x3402332c64f1871 0x193c58146678c9e 0x5060a0801c8cd3) (w 0x7b220ec64f0839 0x193c21f41ed8c9e 0xf1601f83c4887f 0x39b222cc64f08b1)) (q (w 0x193c6b2466d807e 0x6d601f81b48cdf 0xde2338c03f0dd1 0xfc1694379807e) (w 0x8e601f823885a7 0x361219bc3370039 0x193c09646738c9e 0x186030801c825b))))) (q (q (q (q (w 0x2c520cdc03f0335 0xfc08e46758c9e 0x67e0cf801c823b 0x4ca33cc64f1795) (w 0x193c21a4133807e 0xd361a6801c886b 0x72116c22d0039 0xfc280435b86b6)) (q (w 0x147e28f801c8a03 0x51225ec03f0979 0xfc0bf4145807e 0x19f601f8d0282ff) (w 0x14e20b7c03f02dd 0xee400e45398c9e 0x8ae01f822a8773 0x72186c30d0039))) (q (q (w 0xfc24642a38546 0x88e111801c891b 0x7215ec2bd0039 0xfc196467f9a76) (w 0xfe01f832e865b 0x72197c64f1ac1 0x3aa400e4185830a 0x193e3df883c803b)) (q (w 0x229c452825906f5 0x2bac42946819066 0x1a1642587c31052 0x117c082852907f1) (w 0x30021fcc32b12b6 0x2c6cd445f83a2 0x33ba344c0110032 0x6ac0d3808f02a6)))) (q (q (q (w 0x37c0c94697835e 0x1b7c315804a81bf 0x12c02188188d4f 0x32243d046ad904e) (w 0xd32357c853108e 0x22921a6c3370e9a 0x5e40c846b39c5e 0x1a045e940c38186)) (q (w 0x5e610d802d1096 0xcd62af83350b15 0xdbc340c68b0821 0x1aac41982450d66) (w 0x2d1c5e946b98d52 0x1aac189884b114e 0x1aa4016832b0b2e 0x1aa435581788d77))) (q (q (w 0x14141e2804882f3 0x175c1878ded1cae 0x1ae445186bb02f2 0x1aac41986b3048a) (w 0x5e61b784ed0d52 0xba2282c6150b25 0x1a2c21b42e983a2 0x1ace4e484108c2b)) (q (w 0x104235cc27d0711 0xc8442546bb8406 0x1af63078eea8643 0x1afe007801519c9) (w 0x12a1b9c01906e5 0x74426746c1829e 0x3ec28c839a899f 0xb42b6839b099e)))))) (q (q (q (q (q (w 0x211c3028852899f 0x3ac4a045978b2e 0x117c2cb80230d2e 0x2fec34681af03a2) (w 0x309c12284cf01de 0xb42b680fb0736 0x2e644a040eb8d56 0x117c1cdccb71442)) (q (w 0x3ac0d78bfb0882 0x117c2b98d4688bf 0x6bc075802d17f6 0x11040e88d4481d7) (w 0x133e2cd83c488bf 0x3ae01680eb08bd 0x25022b6ce590821 0x165e15088d71946))) (q (q (w 0x2162302c47b03bd 0x37dc730855303a6 0xf6c2d7825a8d2f 0x1b0e3d288d084b7) (w 0x2502362c7451281 0x1ed2363c01b03a6 0x96a364c83d18f6 0x361c10c425b8b5a)) (q (w 0x86612d8329063e 0x96e13b8c730b55 0x1ab635586b10d59 0x1b2e1db8a4310b1) (w 0x22fa367ca210fed 0x20dc45080430d56 0x91441b86b1048a 0x22ca122c4110087)))) (q (q (q (w 0xba43d246d18d4e 0x270c2f7832b0a26 0x202c57085af07c2 0x228410b82150422) (w 0xe8236ac3e70d62 0xd7402189c30626 0x854108880b15c2 0x20dc6918295042e)) (q (w 0x10c36043a18daa 0x1e340e8864c8d83 0x348c14a89c30656 0x85c1088ae10096) (w 0x220a36ac043042a 0x287c28980eb0be2 0x224c4578b0b0656 0x16cc346868b1386))) (q (q (w 0x1b341be847b0822 0x16bc2d986d506aa 0xdbc1d080430b62 0x1b02075c6d10742) (w 0x187c122437d8d1a 0x91607588b3116e 0x220c28982e9121d 0x270c50f8dd70656)) (q (w 0x85c1088ae10d16 0x1b0407588b7042a 0xdbc459837d1126 0x27bc36742e9906e) (w 0x1f443d7876b1a72 0x384c0d781cb03a6 0x20dc174880b0096 0x219c1f083df07b6))))) (q (q (q (q (w 0x85410b821115c2 0xba607588b70086 0x1f443c689d30f5d 0x84457081d10396) (w 0xdf61748215042e 0x1a821d0c32b1251 0x2b842d785b315da 0x22dc10a82170422)) (q (w 0x220c1be84a701d6 0x1a2c44988af15a2 0x16bc2d683e70d1a 0x12c07588b705d2) (w 0x10e01682450086 0x3ae39b808919c9 0xa0a108c62f0d01 0x12d4460821586de))) (q (q (w 0xf24283821107ce 0x80c025872100ae 0x1f0c3ab81d308ba 0x9c06687d3005a) (w 0x1ec20842118086 0x12c3e9862f0422 0x1f02108c45d0406 0x87c1f387d51b1e)) (q (w 0x1f0c3ab829f0d76 0x1a9c3ea4217805a 0x80c0258077042e 0x86c57f87d6842f) (w 0x11741018c2d15a6 0xa7c108821709da 0x12c3ab802d0f86 0x91603b845d0406)))) (q (q (q (w 0x9141f380610429 0x74c10882170a06 0x1c843ab802d0f86 0x10c066802708ba) (w 0x846011872080c3 0x8561f386b10999 0x1a7c09685a3098d 0x85e04484730866)) (q (w 0x311c35085d901b1 0x11ec24c88fd09be 0x13fc28983e5042e 0x12941e487d509f6) (w 0x366021807b0f96 0x10c1ee81e91395 0x18fc07387da83d3 0xf240f484c91412))) (q (q (w 0x10c39b8757019a 0x13fc28983e508ee 0xcac06c806109f6 0x1f2c01684a501de) (w 0x8543e0810100f6 0x84206cc0cd058e 0x36606680d904f2 0x39e06680230229)) (q (w 0x17fc108c2a10b15 0x1a843ed87d70bb2 0x1a9c195836f0c06 0x1f5401687c30096) (w 0x320c26384cd09be 0x33406c845d0406 0x11e4135806081b3 0x36421984ff07ca))))))))) (q (q (q (q (q (q (q (q (w 0x1f2c06684a501de 0xcca10bc0e7058e 0x39c06c8217043e 0x14d448c867881b3) (w 0xf6425a84df042f 0x1662122c0d90a06 0x11ec0c687990aaa 0x11e423b805100b2)) (q (w 0x1c84283806103de 0x2fec06685030856 0x13742708105005a 0xa0e06c84b30f9a) (w 0x141c14184991d2d 0x364281842b0e42 0x3a5a122c245019a 0x23fc460428391fa))) (q (q (w 0xa0a163c043067e 0xdbc0e642838086 0x10cc26583e70506 0x9141638105005a) (w 0x334281842b0e42 0x7361e480d90a0e 0x141c0e6806108f1 0x23f4239406181b2)) (q (w 0x9140e680610112 0x140c21585070e42 0x10c06683c901b2 0xf3c709893e80c3) (w 0x12d43f088c106de 0x18bc208868b07ce 0x15043bd87230372 0x11e40448c551282)))) (q (q (q (w 0x3341e4845d0406 0x414281842b005a 0x17fc12e40d98086 0x1bdc2dc87090b16) (w 0x7cc54188351072 0x11741018364839b 0x9a40e6863f0c4a 0xc4c16f8045045e)) (q (w 0x2544d9828f0822 0x28bc3128b47060e 0x73622e820300ee 0x212c2bf836f14e9) (w 0x11ec5fd81cd051e 0x1dc082842b005a 0x11c402183e71182 0x80c025802d11ae))) (q (q (w 0x10c46088e108ba 0xc4c31f88d0839b 0x20f41c985d106ba 0x4140e688551b7a) (w 0xb4101804b1bb2 0x10c22e83e71182 0x32642ec85a4839b 0x26cc147821b1db2)) (q (w 0x7341a1847b1392 0x1dc08283e7033e 0x12c6ec85030856 0x364016845d0406) (w 0x10c1e488c100c2 0x20e412c8ee4833f 0x21442e885690d16 0x104410d868b065e))))) (q (q (q (q (w 0x117410189b3051e 0x67c39b89c9005a 0x80c460804b1bb2 0x36401683c908ba) (w 0x67e021807700c2 0x1a9c45282e10f65 0x212c17087a0839b 0x174418983cc83e7)) (q (w 0x7bc251818d03e6 0x134082802d08f6 0x12cc27084dd00a6 0x3640cf83d907ba) (w 0x11c402180610a06 0x6bc0c681b2845f 0xa7c1e58598848b 0x7bc23d818d03e6))) (q (q (w 0x12c122822f08e2 0x11741018053009a 0x18406c8105005a 0x67c26e84e10966) (w 0x364281842b012a 0x1a2c1f340d980c2 0x36423c419f9052 0x7ce34083e681b3)) (q (w 0x8be3b480a30eb9 0x1db4219862f03e6 0x109422e82030036 0x1a2c5e4883883e7) (w 0x94c2d242459dca 0xf8c50484051db2 0x11ec1e48245096a 0x86c0be804303ea)))) (q (q (q (w 0x80c1cc8d9f0822 0x191c16f831308ba 0x11ec03c809d04e6 0x12940f98643053e) (w 0x28c0cf409d9b32 0x2144219884b0822 0x1174101809d1282 0x3664212802d094a)) (q (w 0x19e418181e8813b 0x28c41483e70bf6 0x10cc21284a51096 0xb439b809d0a82) (w 0x3340308477058a 0x364281842b0792 0x19e453d830c833f 0x13940e641f38b6a))) (q (q (w 0x26cc35388a503de 0xa7c03c864306aa 0x4b41f341cd88f6 0x86c0e68303045e) (w 0x10cc028819f03e6 0x12941e4809d0a82 0x11dc0168737084a 0x10ac08280d9058a)) (q (w 0x12c06680610a06 0x10ac4c5845d0406 0x46a04ec0d90a06 0x1a2c32484b50896) (w 0xa5415084110e6a 0x11ac62a85d11b32 0x1c8c1e4845d0406 0x240c1e7411b8086)))))) (q (q (q (q (q (w 0x80c23b84990096 0xb44a0831308ba 0x46c06685030856 0x25042a0877b0372) (w 0x18401680cd0792 0x36408285030856 0x20a206cc313013a 0x14d208dc84b0146)) (q (w 0x126424b81f309be 0x140c1e4847711fa 0x36404e80890606 0x140c10b40d98086) (w 0x126424b84b509be 0x2241e4847711fa 0x3646ca8043013a 0x3341e485030856))) (q (q (w 0x104206cc0e7013b 0x1a3c22e82031a1e 0x36408084950e46 0xf7470040d9819a) (w 0x12e41f140e7898e 0x95416284ed14f6 0x10c01385d70792 0x175c100802701ce)) (q (w 0x253c04e80cd01b2 0x14402c818c804f 0x1eac12c8d2c81b3 0x14ec42588a51066) (w 0x190c08d40e7828e 0x64c0f08355045e 0x16402580e701b2 0x1174101842500a2)))) (q (q (q (w 0x18413c802d094a 0x85426384e1194e 0x166066809d004e 0x240e7832b03d1) (w 0x33404e8279098e 0x9c02c8c4f004e 0x136c56e40598666 0x9e402c84c90bca)) (q (w 0x9e04e80cd004e 0x1663af81351051 0x124199868d09fd 0xf9425280ef042a) (w 0x1860138507019a 0x2b7204ec1e11be1 0x1842638c8309be 0x141c066802f022a))) (q (q (w 0xedc4144027804e 0x17f42af402f8d96 0x39e1b787da80c3 0x40645580a31081) (w 0x3660d780d91955 0x12208ac4c90665 0x9c08880cd042a 0x45608a84c68237)) (q (w 0x4b618386c9114d 0x4d63d08b9310b1 0x12e41b7802f025a 0x1174101804b094a) (w 0x334088821508f6 0x288422f83c911fa 0x10c01380fd005a 0x14c40bc819a825b))))) (q (q (q (q (w 0x272409684cd0d1a 0x11ec22e82030236 0x288422f80cd0222 0x4b601380fd005a) (w 0x33409689cb0229 0x77a08ac0270222 0x27c4203851903a2 0x46c0138111019a)) (q (w 0x45623d8115025b 0x14645018c1b1e0d 0x6bc1b784f90b12 0x2a741f284cd0352) (w 0x1294077847701ca 0x12c08d80fd005a 0x854048845d0406 0x9c08a80cd0222))) (q (q (w 0x2dc0eb80748337 0x11dc23a80250166 0x4b4247801b011e 0x824103873507a2) (w 0x3341e481150336 0x9c08680fd005a 0x1d61898308804b 0x129407783e509f1)) (q (w 0x9c4f8811b0a32 0x2a84336801a81df 0x1174101804b01de 0x101c1e489af00ea) (w 0x4344a789f10222 0x74430280cd004e 0x3344f884070a32 0x1d608d80270222)))) (q (q (q (w 0x2c2c3c7868f02dd 0x77c26d84df0a32 0x1174101847b1412 0x3be02181d30792) (w 0x6a402884e11969 0x2a7423a84c7194e 0xd54077809101ca 0x26c0e9829f13d6)) (q (w 0x854016845d0406 0x1dfc29e81de80a3 0xe5a077c47b0932 0x131c1ec84df1616) (w 0x33407780e516c6 0x46c08880fd005a 0x3be0138075004a 0x117410180510095))) (q (q (w 0x1d4012811b01fa 0x3bc06680270222 0xdbc6a6822a804b 0xb421984cd1096) (w 0x144302847480a3 0x943bf87810a32 0x1d404880ef0136 0x44407e802d019a)) (q (w 0x1362012c11b004e 0x132c0a040278e9a 0x1d62f6892880a3 0x26e1ee856b00a1) (w 0x23a2066c04307c5 0x10c5ba40ef8086 0x5e0218016822b 0x32009c0430025))))))) (q (q (q (q (q (q (w 0x10c5af400d8086 0x4b60218bd48237 0x300a0b7c04311b9 0x10c612419b8086) (w 0x6e6021856e833f 0x23da0e6c04313ed 0x10c40141d38086 0x7ce0218a0883d3)) (q (w 0x393a0fac04305ed 0x10c24d42078086 0x61e02181868413 0x23f20d8c0430361) (w 0x10c21e42158086 0x31e02180c6842f 0x14e20e4c0430391 0x10c132422b8086))) (q (q (w 0x3ce02180f2845f 0x127a0c2c0430309 0x10c34442458086 0x10e021837284a7) (w 0x2f2412ac6ab1055 0x974542887884bb 0x38fa12ec3c3077e 0x4b4132cb31004a)) (q (w 0x78a139cc6704d3 0x78e42d83bf077a 0xa0e1e083bf1619 0xb161df83bd11b1) (w 0xb861e083bd09ed 0x21e4199828310c5 0x144c01f42e986de 0x17c42898344807f)))) (q (q (q (w 0x75c3b0848305ef 0xc3608881a7035e 0x291401886750a1d 0x5540a986370e32) (w 0x444174815902ae 0x21c2186c30d065f 0x94c2898c67158a 0x1044345886904ca)) (q (w 0x216c04880930e32 0x1c44174830d0406 0x69c0eb8761035e 0x21b2101c111065e) (w 0x80e101830d8d4e 0x1c62197c62910d9 0xcfe69c8797163a 0x7543c1851909ed))) (q (q (w 0xef4197885b067e 0x80c42f868d0782 0x1a34120432f85d2 0xcfe174820310be) (w 0x1a341e083bd0b0d 0x216c174820310be 0x2b9c06b433f867e 0xcfc28c878301fa)) (q (w 0x217c34683c10786 0x80e19782e90406 0xb442183911021 0xba434682e0865f) (w 0xcfe46c887085c3 0xba41e083c30cb9 0x3f406b82c30687 0x1a3417085190f06))))) (q (q (q (q (w 0xbfc33942e185d2 0x21c42f086ab198a 0xba41dd82c9058a 0x25c0528450868b) (w 0x142c38881a7025a 0xb5c00880d3019e 0x4441dd85e1144a 0xd1419f82e90c16)) (q (w 0x217c1df83bd10b6 0xd0c345886905c2 0x1c62052c2e90586 0x8c54b81f501a6) (w 0xd0c3458869014a 0x217c08882e90586 0x19043b040a585c2 0xb442180f31022))) (q (q (w 0x34e088830b0626 0x21a419fc68b0b89 0xba41e183bd01a6 0x34e08883110436) (w 0xba41e183bd067d 0x95612a8878867f 0x21c4355832710f1 0x210c0e5832f058a)) (q (w 0x19c441542c5805a 0x216c19f8869058a 0xc44189821b01a6 0x217c08880a50616) (w 0x80c3d181cb05c2 0x296186802d1086 0x1044434862710d9 0x267c17488690d16)))) (q (q (q (w 0x2512069c02d014a 0xba20b7c26502de 0x28c12a4203878a 0x1c640e688630506) (w 0x217c085826507ee 0xf041df80250406 0xb405287c5133e 0x34c27e886d0d4e)) (q (w 0x972085c2e909da 0x95601688430542 0x1dc12a8ad310e1 0x13b4069886d03a6) (w 0x80c42f40d385d2 0x2944cf810b01a6 0x78c43686a7005a 0x29640880a50f8a))) (q (q (w 0x2162069cad70f85 0x24e4069810b86de 0x34e318842704b2 0x78e1e98a211281) (w 0x109c12c893906dd 0x14a43bf42038c62 0x1d7c2a9814d075e 0x124088827103c6)) (q (w 0x956428845d0d1e 0xbb20f1c2ef03c5 0x80c42c86af04aa 0x18c4213845d0676) (w 0x82432440d381a6 0x1174357810a8407 0x17a4194867284ab 0xa0e04581ac84bb)))))) (q (q (q (q (q (w 0x130428883ef0835 0x37625b80dc858b 0x1afa0ebc1d70ae5 0xbbc07642e18032) (w 0x41c0a980110016 0x70e0e1867081db 0x16d41328521050d 0x1ab4016890a850f)) (q (w 0xde4174c02d0b36 0xc9e1748410861b 0xba420881f903bd 0xcbe18983a283f3) (w 0x11c428480890831 0xdbc361433f88f2 0x21540e087d68687 0xd960f288c2868b))) (q (q (w 0x6d2145c28b064d 0xb442a830b0626 0x20f43eb80cf0192 0x5740b287b502da) (w 0x3b64042807282cb 0xf3c54b88890096 0xccc3468899097e 0xba441e86d70022)) (q (w 0x3b640428daa80e7 0x12c04c8ca90166 0x111c33485f1036e 0x22242a584ed089a) (w 0x14a40968a970336 0xf3c42a85130a4a 0x226401684bf12de 0x1cc4c883330d1a)))) (q (q (q (w 0x59400880190016 0xba40cb83650dae 0x3b41a387b480e7 0x25bc4688a970a26) (w 0x22640bc8111097e 0x1cc3eb83330d1a 0x1ce35883650a62 0xb45bd850d17f5)) (q (w 0xd940b2868d1132 0x1ce1998073035e 0x15b20b2c2e90789 0x1cc359416d85d2) (w 0x2384193407385d2 0x23242078bfc82f3 0x131442a41b59112 0x6de03989050f6a))) (q (q (w 0x27e0db8e3f013d 0xb545d184ad0d91 0x2c04f889901ae 0x77445380110032) (w 0x27e0398e1f01ea 0x241404f8ca90b31 0x2dec70f81af03b6 0x33c06b409f80e6)) (q (w 0xc9a04fc0f5013e 0xc4c33641b7881e 0xd9669f832683bb 0xba44e48d3f0821) (w 0x2b6c0ee877086e7 0x12c1b98a9701e6 0x27c3c9802d10aa 0x32da0eec51f05d2))))) (q (q (q (q (w 0x23cc0e14373835e 0xcec3da864f0292 0x1aca0a4c02d10aa 0x1624637437985d2) (w 0x1cc4538d39035e 0xdf60168855013e 0xc4c1be81c30f69 0x1a341b7860711a2)) (q (w 0x1e4c016885506f2 0x41c0ee8899013e 0x41c0a441c381da 0x229c0e1809f0f26) (w 0x1aac732414980e6 0xbbc1d18149107a 0xc4c1938e271bb2 0x6bc0168b7903fa))) (q (q (w 0x27240058bdd0096 0x70e1748149107a 0x3bb43d286ab11a1 0x20f403988a7005a) (w 0x27c0e185890292 0xd741f3883c813f 0x347a0a4c02d10aa 0xc2a0e1c427178a)) (q (w 0x21540e082d5065e 0x3dc04f87d7005a 0x1b5c60341dd85d2 0xbbe17481c105a6) (w 0xcbe07b82d501ad 0x7741b7814911a1 0x1cc1a188a68293 0x1f5c01688550382)))) (q (q (q (w 0x7763068513013e 0x5240ee85890685 0x229c01688550382 0x52604f87d700e6) (w 0xa320eec2e90521 0xba4149428d85d2 0xa4e17483a68523 0xe8a1a1c2e913d5)) (q (w 0x294003437d85d2 0xe460528562800f 0x25921c9c0a50e19 0x2943924399814a) (w 0xb9e05282e68747 0x12a1d3c2e913f1 0x2944a9404b85d2 0xede0528608875f))) (q (q (w 0x1bd21ddc2e9155d 0x2940a543bd814a 0xefe1748e0e8297 0x102200fc2e9003d) (w 0x29470643c185d2 0xcf6052833c8787 0x472169c2e905a5 0xba4099411d85d2)) (q (w 0x49617481248267 0x5fa1e2c0a50a01 0xba417240a5814a 0xb96174832c82ff) (w 0x282023c2e9008d 0xba44f240a185d2 0xcb633e88d085d3 0x119a19dc33b0091)))))))) (q (q (q (q (q (q (q (w 0x60c02443c9805a 0x51e0cb81468307 0x329a1e5cc631929 0xb40f1405180a2) (w 0x31e6d380c683c7 0xcea1e6c21308d9 0x19d454b42218442 0x59444c433b84ca)) (q (w 0xf463478326879f 0x20f203dc07b064d 0x4cc42943d996ca 0x2b4c02443db8ede) (w 0x1a9c19343df8d1a 0x13b441d83df07c3 0x392463f43df8666 0xf84466802d10a6))) (q (q (w 0xf861ef804b1a96 0x352c1f0814f0edd 0x7320a7c3df0096 0xfdc13282c709b6) (w 0x1a3402441cd802a 0xccc0e686b1029e 0xccc34685c0829f 0xc9c6cc804a839b)) (q (w 0x9433142c7829e 0x54004824507bf 0xf862198b6b0666 0x3943e981bd0095) (w 0x39423d839e81cb 0x231c1ae83e10f62 0x1a2c41c88510eda 0xb40e68049058e)))) (q (q (q (w 0x1ac40a78d4b0666 0x28fc0328d3e81cb 0x10cc346868b0092 0xa2c41e406580a6) (w 0x3941998065026e 0xb4017804b0286 0x53e1e4843680cb 0x1a2c2e18a3f10a1)) (q (w 0x19442a8829029e 0xb407283330866 0xb40b48cab00a6 0xb40d48caa80cb) (w 0x2440d9414f835e 0x53e016814f0112 0x20f43da863b0ee1 0x193402c416990aa))) (q (q (w 0x12c6ec81690c4a 0x53c07280890122 0x166016802f00ca 0x5a642c8bad10a5) (w 0x12451f81330ed9 0x5a409b868d0d16 0x5a6016802f1bb2 0x6a6512831f1515)) (q (w 0x12c6ec81690249 0x53c07283330866 0x4960328059005a 0x28fc0a7c1650091) (w 0x3944e483330866 0x24379416980b2 0x13a42a541b38866 0x237c23a82150966))))) (q (q (q (q (w 0x39421981690366 0x49400a806500b2 0xf5c1f7833e80b3 0x1962198015048a) (w 0x496199800907be 0x4940b4c651064d 0xde2092c33311c2 0x39419980490d1a)) (q (w 0x64417582d68367 0x2f434c81ef0616 0x24401284ed15a2 0x5bc0328089009a) (w 0x4940d98a3f04ca 0x4400a805902c2 0x394199802d0866 0xc9a012c6a90d62))) (q (q (w 0xacc6e340598d16 0xe946748aee80cb 0x3965d986a30d3e 0xba092c1af0355) (w 0x106a0d9c16702aa 0xa4a0dec1070a3e 0x18b419341cd852a 0xa2e71982ec848b)) (q (w 0xa4a163cddb064d 0x9b42c0433f8626 0x2954429426d86c2 0x1fb43118734873f) (w 0x20a40e087c0874b 0x1f6c0e088588793 0xf7e10d82908383 0x24c21f0c0a10e69)))) (q (q (q (w 0x176435143e382ca 0x243c23483130a26 0x103411b43ef8526 0xd0c149890f05be) (w 0x11440968b0a846f 0x178421f89e0880b 0x11440968e74880f 0xbd420244098632)) (q (w 0x222217ac4090632 0x102614a82a11512 0x6fa208c659064d 0xa842d241bf856a) (w 0x71c2c88464856b 0x212c0a88828838f 0x106e1138b1e8833 0xbca215c21b03b9))) (q (q (w 0x2d2a179c1030072 0x2f0c2528df70d2e 0x11bc0d781a70286 0xb40458cef021e) (w 0x12d4028808c8867 0x3914098800d0a92 0x26ec1888bc303da 0x11bc4e98433061e)) (q (w 0x22c005802d19de 0x6bc08780930052 0x1440378cee80a3 0x22c087802d035e) (w 0x19d428840218042 0x114c05740518a1e 0x840d5406f816e 0x1dfa010c10f035e)))))) (q (q (q (q (q (w 0x8401681250116 0x14a45fd4021821e 0x236010808b805a 0x33400683f50845) (w 0x2de007806d00d6 0x38c05b8e450161 0x2341798139027e 0x32ac39b81030072)) (q (w 0x8401681af17f6 0x2de0168736811b 0xe45fd410f8042 0xe6010802d021e) (w 0x151c26583e70185 0x2b540058009064a 0x90c006827d08a6 0x33403782f3027e))) (q (q (w 0x4e40718e450696 0x32ac5fd80390206 0xb439b808d001e 0x33404d8021035e) (w 0x854005834b15aa 0x6bc081813901c6 0x1cdc6558bfb0072 0x234007802d0042)) (q (w 0xb40108bfb0a52 0x12fc0ae854a801b 0x4bc7428af08043 0x14a42f7895b0bb2) (w 0xe241428203068a 0x64407086390d72 0x584330809d0ace 0x8435f8ce500be)))) (q (q (q (w 0x2fec00681af0666 0x1ad401687371956 0xc9c318804a8073 0x3394012802d19ae) (w 0x2cba037c02d001a 0x1bc3458cdb020a 0x33940cd802506b6 0x32ac5fd800d0d7e)) (q (w 0x1152037c039005a 0x3e406d819b01de 0xe42b5806f0032 0xb439b8cab17f6) (w 0x1be35481c08073 0x1ba01cc02d0072 0x38435c406f805a 0x23602f809d0322))) (q (q (w 0x82414a8c870689 0xf405880af08f6 0x10c42b38661019a 0x2fec0d7805f00ae) (w 0xf1c01687371956 0x66c01e80428137 0xbac12f40af8ad6 0x12fc06a80af031e)) (q (w 0x6bc04d8ce501b6 0x1cdc6558bfb001a 0x26e35a83c7005a 0x26c0b0815d19c9) (w 0xb4655803900de 0xe2c3bf4039801a 0x6bc4bd802d1c3e 0x21c362406f8072))))) (q (q (q (q (w 0x117c67780ff034a 0x25ec006802d00de 0x25ec6428039035e 0x3401681af0072) (w 0x117c2948bd08073 0xe4016817701a2 0xb422f81af125e 0x1bc04381aa80df)) (q (w 0xb422f80ff19de 0x26e0eb806f835e 0x2be4bb8a4d0199 0xb400683730d8d) (w 0x1dfc07f81af1246 0x1be037809b005a 0x132a04dc00310a5 0xf742278453038a))) (q (q (w 0x11ec23086608187 0xf9466b80391c22 0x4a06ac02d00de 0x132a081c387070a) (w 0x12a061c0c301a2 0x109c2ff810f8bf2 0xb40e08e110cc2 0x30c1b7802d068a)) (q (w 0x82465581af0a22 0x2fec07785230e6e 0xf2401c8105005a 0x1bc5fd80d519ae) (w 0x12d428440c3805a 0xb84061872e824b 0xb40378bfb01aa 0x35631083268187)))) (q (q (q (w 0x4be34581050545 0x336c09780d50689 0x3560168bfb04ca 0x9e25a85a3004d) (w 0x126410a80ef01a9 0x2fec39b82e10926 0x30e061806f005a 0x336a06ac4c10a15)) (q (w 0x14741a2412f848a 0x6e45c181c10a6a 0x198401d803d0026 0x2fec0d780890152) (w 0x153417087371956 0x339407c80d48263 0x340a0801d0262 0x3560168bfb0a52))) (q (q (w 0x4ec55e8331002d 0x14a407c80db1292 0x1a1c198895a8273 0x3394098805d0236) (w 0x6e420e8e3d0272 0x1cdc655800d0c2e 0x6bc5fd852905c2 0x199a098c0d5005a)) (q (w 0xf40218139820a 0x354098840307ae 0x14a439b8cab001a 0x35601681af17f6) (w 0x1162098c00d0271 0x36c4a489ed08aa 0x32ac006813101f2 0xb45fd85290e6e))))))) (q (q (w 0x3340688e8c8263 0x3e406d89490a16 0x10d41f28b228273 0x5de345850b0a1e) (w 0x5cc17c81030d71 0x5dc094812112b6 0x198401d86270b3e 0x3ac02f80a9016a)) (q (w 0x4c430b813919ca 0xb8439b8cab001a 0x3545fd852919b6 0x1bc061802d035e) (w 0x1298072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,475416732267682800230327599136),(1,282282671486287045049010348046),(2,3874275668825586860071),(3,1841990940500246534),(6,14429511713),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,118759403757682),(15,18278953995427402691493735433433858082),(16,8117553798961654112403),(17,1695879),(18,14698537099),(19,1035946126090846322),(22,193),(23,1135012671697158205),(25,532374065546827429634485895303),(26,12550824087),(27,117112015798416),(28,120410953170977),(31,4612100398525735985184),(33,64987289796530653948436616),(35,7919493167),(36,14362820694),(37,46),(40,8043748798918967836787),(44,7718420583),(46,936862535705043083),(48,1067415241476407344),(49,5866762756399370084380),(50,623987670832288625513566822414),(52,72845898136035275971076235),(55,118209983537185),(56,139104395919438),(57,131956093378672),(58,1085485720045691033),(61,1035945572643487774),(69,119311441313825),(70,343041183520873267454192525046256986366091),(77,3894504925061043783957823239741454),(78,66496713050082214595928203),(79,131952066846832),(80,7919771695),(81,409872651033993247),(82,247615815549269652104945049626),(83,968382784086392978),(84,62871780292669494613074056),(85,71334740848004539675189385),(86,4612203982416677134367),(87,968390482211733654),(91,10604380193),(94,127008023109785),(96,508963937866752047),(97,118211527262241),(99,9335137987018622599362),(101,623991301078203788449511563296),(102,116561924391106),(105,569510450458629531428922548271),(106,69521389070624687394111521),(107,11946631318),(108,66498410321676530493775905),(110,64987621918987124745617555),(111,66497856869814173953056908),(114,72846267106951045007753400),(115,86869741027358),(117,62568995426430379329896481),(118,113260369256595),(119,977399330331181209),(120,1139543212379799765),(121,8523364149783822516369),(125,14362001441),(128,76170370253875481286361119),(129,1139514620849135755),(132,76473450394160155155742798),(133,105561438699584),(135,59380809154619),(138,1135039612752470224),(139,4219216619733752382352090463322248),(140,1012672734756945604285812719641),(141,9298244497221936054466),(142,15436726390),(143,8560329705974331482318),(145,9335156015710917484738),(146,972895731307823218),(147,932350685646159905),(148,1035946124278390817),(150,119311441690818),(151,8486367051904186966049),(153,292766964282294289),(154,9298023790045345349664),(155,64878769872943),(156,36558151416934245607417879290962927761),(158,864770300876505137),(160,995415378846400626),(162,4169459605551006162992),(163,981886983817388059),(164,131951261270128),(165,14351832620417824284678),(166,50582836740113),(167,117660227362926),(178,7718420567),(180,126458199433326),(182,131955220725807),(183,8523391175782854901954),(184,1080992017700995275),(185,4462669911486872350414054800654482),(186,517973337956999210),(188,16108011638),(190,12550865062),(191,58035302214913487538683952),(192,50032745603101),(193,963874235381686358),(194,8892371093803142283378),(195,36723858606824665919647665611294736520),(196,8523377665534265466995),(204,126455783800975),(205,995415927595483293),(207,119310703411353),(208,8892371099301103386797),(209,9298244508217119465614),(212,127557778858165),(216,8486484177936132464844),(217,9298023791699646570557),(218,8855364958482581815310),(219,16107815030),(220,1139532215182966941),(221,71333560175304735051579531),(222,1035946122466713714),(223,1085494517749325969),(224,1135012669817847841),(225,7383104138712932523469849750003788),(227,72543592885095889526898702),(228,8892375600152152965314),(230,97311141593120),(231,936862535235387531),(233,1040449725315334286),(235,118208171581585),(236,8855419053358713798687),(238,495422350444249102),(239,5906235424),(241,87421711687744),(242,14697816167),(243,131957033328807),(244,98968060395688),(245,1085494515131949201),(249,1085484072456282306),(250,8523364149783822516363),(251,15436726383),(252,4058675553369449562126),(253,873790146729820294),(254,968376734893260864),(255,873796743799586950),(256,124804368777350),(257,8892393609601316421777),(258,14905419600110310195234),(259,1085466478256726161),(260,1085484072456175761),(261,873797843311214726),(264,4169459615997977174063),(266,954878033860771985),(267,98967590600871),(268,1040449175492698284),(271,963857189662777374),(272,623991301078203773053731037216),(273,1085494518219145330),(276,126455112851590),(277,76171219006818189391183987),(278,1040449725315309682),(279,1085494515870302376),(280,8892371099300633378959),(281,47757883100083163761082398),(282,9297807599673260310560),(283,2292172283451411966260825286787104),(284,9298140881437103620128),(285,11879653526),(286,69521278372133193585786894),(287,15436406921),(288,13892501614),(291,8855274860648692310059),(292,7932933201199121899654),(293,76169927342866526766587951),(294,128103306305670),(295,524334),(297,1040449725315776659),(298,58034195239113588367425595),(299,76171182054764001603567648),(301,76171219006820939109875827),(302,1135034111771353203),(304,132506654998701),(305,8855401038956714442784),(306,127008090284239),(307,15503745136),(308,1040449725315776706),(309,932325396946477086),(310,563000534915981338),(311,113812540997776),(312,126458267287699),(313,1085494518219399362),(314,76169411023194641223909392),(315,8892371099301103386824),(316,963857191877664907),(317,13893132430),(321,716157013214765191),(323,8523364149786574340238),(324,8043708259925788049435),(325,1035941176878743599),(326,495422350444281894),(327,4058499894839557218318),(328,495421800352890894),(329,35737886392352),(341,680108420825276498),(342,8043618172539877081231),(344,132505648365737),(345,1135026961186938955),(346,4169459613797343305775),(347,539799889626532927418401292302),(350,1035946126091075698),(351,131954281685136),(352,5111761489372904341708802294669344),(354,8486470658337264525426),(355,13825392687),(358,126458267132051),(361,37782990556528776617132063),(362,12013690994),(363,837768498751094899),(364,118207634554944),(365,9298239996920775802894),(366,127008761307337),(368,107215269904417),(369,15570804917),(370,7919722543),(371,309519468192151216123768569928),(372,4058765613814977445902),(374,105561036013615),(375,37782289562227482516906015),(378,1085494518219186352),(379,64985629562516578901811232),(382,65893541281733675619713056),(386,1035948325248549011),(387,508942496047685664),(390,6912925775),(396,16175128771),(397,360331405596942367),(398,76171219006802245734318260),(400,8043645193032022056987),(401,126458199466090),(402,66498004475292510776819745),(403,966766),(406,9298239938638941650976),(407,10268860530),(409,1794162),(410,2292184664666042063686310952271906),(411,132506654777458),(413,69823509831548701609443443),(414,1837523629521952844),(415,101709188038688),(416,65893319920804791105044512),(417,35738154827808),(418,1080969474289303585),(419,68725382578205),(420,8855301933380122583070),(422,132505782362226),(424,138553096110173),(433,936862532618076299),(434,1080990362124550254),(437,14497112150),(438,508967236200169504),(439,2072690),(440,64986551913254707258335368),(444,1966198),(445,508942495175229478),(446,35738154893344),(447,8486475169637500305608),(448,8486466158589753508040),(449,1135026966689980494),(454,968361340858146959),(455,72543592668924207797231675),(456,307039356319764441765379637276),(457,1787984033285242952),(458,118209849499795),(459,8486466158589753491595),(460,1747451636638908488),(461,64986847074673984699244608),(462,138553096355955),(463,864793387331870763),(464,15571017881),(465,1837523629186318408),(466,8855364977177434046575),(467,8892371025623823908896),(468,846779545692643475),(469,6161707942419343073294),(470,126454575915155),(471,255045873156951779398740230154),(472,11946762390),(473,119305400967200),(474,3947959048583220944910),(475,33853944816845430664527916),(476,105560767438912),(477,355810761995796494),(478,14942074387581001416719),(479,508942495779258400),(480,62126769537056),(481,1837523629521862681),(482,15053106169081903046688),(484,864793393640194081),(485,864793943195303969),(486,66498742295524109997809816),(487,1080981566031528046),(488,7382818903),(489,87421711687815),(490,33248854650187263668125727),(492,9298239979320938823738),(493,7084198300928952360992),(495,752161614064861198),(496,8855094756801476739119),(497,7895864064968580030574),(499,1532018),(501,118209849327775),(502,62266763971508573651157030),(503,4169324492063620071456),(508,14429929625),(511,8523413693231168536710),(512,1035941177416278150),(514,9003096602488480481456),(515,9298244507665752785011),(516,69823140856063906567036975),(517,76473450403171203775324336),(519,16107815023),(520,1035941171711295566),(521,481918149437284378),(522,8855364976076176875535),(524,8043645209524696244251),(525,127008761372807),(527,8855419042361449373723),(528,132505044328562),(532,5534315989077953085466),(533,752161614132011022),(539,7919747131),(540,119860593516682),(544,105563317084184),(545,117661637238919),(552,132506654974128),(554,65289410557456870878118033),(555,5866771760855215292522),(559,105563586494497),(560,481935193277063238),(561,495439944778072078),(562,495439944778039310),(578,4612194984014454841361),(580,64876488024095),(582,4169459615996366561327),(590,56826413324833400894414988),(595,119304595562528),(599,16443154546),(600,15503794329),(602,118211795902578),(606,76171182000680671619383344),(609,120410684416114),(611,981902380739747986),(613,981901281160478835),(615,864754357756420143),(616,282280555386464868729791021074),(617,562985691508981786),(619,102262500753455),(620,1099002567986659442),(627,1080977173152145472),(629,31905285437549639969314025406152704140),(630,1859699),(631,1080966170586767418),(642,76473561025081153355620509),(646,15503909017),(650,118207633670168),(651,16443531378),(655,118211392725106),(662,58639691373792002179154034),(663,6174736416),(665,4243215057748501389391),(667,8523364123945299230854),(670,684626314170916880),(671,7674638247921580048399),(673,8523269561547331199114),(674,4612194984014522097711),(685,594269252609549336162979020847),(687,508967238280806448),(690,7969961829218715820106),(696,47755484726080267958337550),(698,138553297944732),(699,131953878491194),(700,76171182108806100037197939),(701,7600923335263932358715),(702,71334740861516985543000203),(704,68726725247036),(705,481935743771074586),(706,4243161012903637934105),(709,508967238281003056),(710,68727262249020),(711,534855082600846817327569305679),(712,1080983771161509969),(713,76473561164692741804105885),(714,15503401095),(715,475417035532276995045563179055),(716,6174670880),(720,132506990534857),(721,16443416690),(722,508967238012370992),(725,1135039611745673331),(731,113810125045895),(735,50582903848991),(736,15436734582),(737,963875881360449600),(740,1859771),(745,8560329705974465749190),(751,8892285521011236274349),(753,535987736466440234),(761,4612167939325604257818),(762,48383813476369),(763,48383880593439),(765,8043753311868605218931),(769,1085494518286557298),(770,14026473504),(771,101165741269106),(773,1040433779175383155),(777,14496997490),(778,63229301415995),(779,981902930159935603),(780,138554573168812),(781,50583642505248),(782,105563317682209),(794,8486340025910255730803),(795,837760800223543411),(798,8486340025910255804531),(803,292764765259030545),(806,292766964349526048),(808,126458199466099),(811,963856090151149596),(812,1035941171979771982),(813,851282596503797875),(815,563009333223710749),(816,105563720335393),(817,8486452635692417728627),(818,950361787097858163),(819,569518312461471699435135221875),(821,87421308977238),(823,1135041810433212531),(825,1135034661795692659),(826,981904029939548275),(829,66498926925102680015872140),(830,68725584298016),(831,91270136619122),(834,65893541556477990894190639),(840,1837534076560261206),(850,132506655146182),(851,909419),(860,9298023808194401697969),(862,1139543210769096880),(867,7084207329024163233825),(873,138554639777961),(876,927828394320977935),(881,8523269561547263983754),(889,8486466158039661658246),(892,15089887040847405711394),(897,1080977170870444062),(904,118208171557006),(913,1035908187906162790),(915,873799493921005706),(917,132506788880518),(919,118761685827737),(921,16980443317),(922,1080944184179867760),(923,105563720646689),(932,355820107844632593),(933,80273610948714),(945,414381198463688735),(959,105563317993505),(971,932333094467510411),(978,68725584363552),(991,8855301932278463569979),(1008,837749804301860922),(1010,76171181937670412097519674),(1014,927821796849270862),(1018,981864992377716826),(1021,138553095700573),(1133,131956832059503),(1136,16108011631),(1142,48383880863775),(1143,8486484160886587252763),(1148,117657945587801),(1152,127008089907353),(1159,62128313196576),(1161,716157012677836886),(1175,87971601793177),(1176,963850593868234838),(1183,1134987379708313724),(1184,864771402066083904),(1186,1040449725382910154),(1188,118211795427475),(1190,1135039611141693582),(1192,132506655146150),(1200,1080990368768385136),(1201,932347937941610635),(1209,968356393055764614),(1211,14430003350),(1224,8855274911783164182555),(1225,1035941174596984862),(1228,8486340029205837258813),(1230,927847083804196911),(1235,66499000698579723998519450),(1241,4058499894839288782862),(1242,9334975834338937225364),(1243,1135039612819472587),(1244,118761685950611),(1248,8486340030308973068315),(1252,1966191),(1254,1040445877024571527),(1255,1035945572509343772),(1257,968376734893449369),(1258,864792845160382608),(1270,8486470663288824971398),(1271,87971601719431),(1272,87421308977176),(1273,563012083009683516),(1278,517972787932512298),(1279,13087531094),(1282,508942495175229454),(1296,87421711687819),(1298,15570739350),(1299,7600923336362504347663),(1302,131951059542065),(1303,1080943079768596527),(1304,282282671486287056044932063263),(1310,126455783800966),(1316,932332544577454225),(1332,837768498281513018),(1338,1135009369000632363),(1343,73752592532275843088703636),(1344,562999987106209809),(1345,562985691509030944),(1348,132506654998704),(1355,1040449725517127830),(1356,68725584248858),(1358,114363102093451),(1362,62129655570505),(1369,132506655146153),(1371,914291204677189674),(1372,126455716831366),(1374,1085484071449370769),(1378,62128312811537),(1381,932332544376094859),(1384,1044962122311327951),(1389,14161477779),(1393,481918149437308975),(1397,3948013091778883608607),(1398,833228057832972320),(1401,1085495067303846033),(1406,4612194984014454988847),(1410,15503999145),(1413,134156593717464),(1416,127008023134343),(1422,113810192195719),(1424,134154714284185),(1431,127008023060630),(1438,4058576456583313965070),(1439,50583440990240),(1443,508942495779250208),(1445,50583642456090),(1447,563012083009314833),(1450,1135039612819472588),(1451,544759813907237043329574289551),(1452,123617277192009961460531234),(1453,1040449725315375251),(1464,981886983818403975),(1467,73751411801025943633633427),(1468,118210050850963),(1469,87971601793171),(1471,72543149586752627638919200),(1472,8486475169635755163798),(1480,119861331747017),(1489,873801144060690566),(1492,101165741334675),(1497,16175005865),(1499,72846303590543996907642912),(1504,544757697290793403921059741836),(1515,68725651472416),(1519,127008761372873),(1522,87421510377614),(1527,9298140900131283918875),(1530,63475173277808086433841299),(1531,7194946341361087987798),(1532,1135039612752363721),(1533,105563720712225),(1539,309520676490623888115099762719),(1540,1040450275608092807),(1543,62128581632032),(1550,119302380855327),(1552,127008090284167),(1558,1040455773166624934),(1561,7969754636150751019153),(1565,127008090284185),(1568,1135039612752437449),(1577,623991297203883063285142380576),(1579,932333094467477649),(1580,123616834470152191827386402),(1581,72541415948638605697663088),(1588,87971601784974),(1590,932333094467453073),(1593,8892371099301304778958),(1594,50033685176349),(1597,50033282474013),(1599,4611978784841914384401),(1600,562985691509022737),(1603,563012083009585200),(1604,4612167953620597694493),(1609,4612167953619255418909),(1613,8523413693231168536719),(1617,87421443252359),(1620,131955220938833),(1621,105563720744993),(1622,98410250453018),(1623,986406526565703814),(1630,968361340858089606),(1632,8523413693780991615123),(1640,16980312245),(1643,927847086958428193),(1645,1035933478015516705),(1646,8043694749126906568850),(1650,7084261373319203307553),(1653,8080547694432385982598),(1655,105563586428961),(1658,675620217716523094),(1660,83569997979735),(1669,508963937866612783),(1673,132506655064217),(1674,76167713706561583159377952),(1675,119311374590104),(1679,481939042305957930),(1688,475416127804718934874925686810),(1689,563012081935835168),(1692,87971601817747),(1695,1080990362393010288),(1696,1135039612819472525),(1700,101165808476307),(1706,7895918111459421577231),(1708,116008879358043),(1717,118209849475219),(1719,563012083009675324),(1722,11879669898),(1723,4462655056206179551408873255616652),(1725,842272647530389658),(1732,13960339651),(1733,14497276099),(1736,927840490828922958),(1738,873799492578656390),(1740,15435948079),(1746,6161707942969434431502),(1750,72845455256518530608226440),(1756,1035926881885814886),(1762,1085495067438088337),(1772,1080969473349263407),(1773,13825335343),(1782,837770697841623155),(1783,932347937874485393),(1788,797205857883873312),(1789,134156593717432),(1791,562985691509096480),(1792,8043712773423704948874),(1795,1080980472493310064),(1796,4612194984015327404091),(1800,981890282486972449),(1801,4612194960923368480800),(1803,1022376496222134319),(1807,87421711761561),(1809,292766965087731744),(1813,132506654843053),(1814,414381199000559647),(1817,126457662529583),(1822,132505044066449),(1828,79171951271969),(1829,72846488431801645016768544),(1836,131955220668463),(1837,7600923328665922953231),(1840,1135026962529230864),(1841,995410430440046736),(1849,76169927045596515364372512),(1850,132506655064248),(1859,8117553796212875042955),(1864,321263112565330333312722423503567937839244),(1866,3947895998188370518033),(1880,508956790973792285),(1892,1139543212379734221),(1900,1080966172666880043),(1906,126451824091242),(1914,981883686357368922),(1922,1135039057962598493),(1923,1135024764043100249),(1931,1035947775424913498),(1932,1135033564296872055),(1938,9039881994897987117208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0407180ab0199 0x234009819519ba 0x2d401d803d0d72 0x3394075805f0152) (w 0x1cdc6558bfb035e 0xb1409c40a985c2 0xab405a40ab81f2 0x17c0b9809d0d72)) (q (w 0x2c4156808c813b 0x143c20084170172 0x3394054805f020a 0x4a41b7801d0156) (w 0x32ac01c800d01aa 0x2fec29482e10e6e 0xb403781af0186 0x1ae404c80b4803b))) (q (q (w 0x4ec068818b05e2 0x30c00681af0a16 0xb406d80f90022 0x11240b7852900de) (w 0x640dc80cd00da 0x1152046c01d1292 0x17f408740998a4e 0x10e421380a988b6)) (q (w 0x335c70880110cc2 0x1b40c68b5b0792 0x6bc04c80cd011a 0x30c0378039005a) (w 0x744a480f90032 0x1bc016873701b6 0x236037802d1956 0xcac35181e70c6d)))) (q (q (q (w 0x23411581050e5e 0x9940a081890372 0x74278836b0072 0x266037802d1956) (w 0x5cc17881030139 0x142c26580e30276 0xe40d781051866 0x339439b8cab0186)) (q (w 0xb4006806f011a 0x29fc092409d8132 0x2ac05480cc8157 0x109c17c82f10276) (w 0xf413e86610026 0xab405880b50076 0x6bc0c680d902e6 0xf24278836b0186))) (q (q (w 0x99466b80391c22 0x234672805f003a 0x1bc39b8cab001a 0x27604e8099005a) (w 0x1dc02583b50cc1 0x48405c80b1052a 0x335c1e480c3035e 0x339402f801d04ca)) (q (w 0x27439b800d011a 0x2a6037802d1956 0xec05c8243027d 0xa142be80b48157) (w 0x2ac08180130d72 0x2a428783f3019a 0x13c41b580c3035e 0x234672805f003a))))) (q (q (q (q (w 0x38404c8737001a 0xb4655809d01c6 0xa04748401d80de 0xec01e8013019a) (w 0xc9415680b1016a 0x27407080e3003a 0x1cdc672805f0132 0x6bc278836b1956)) (q (w 0x1bc01c800d005a 0x2fec294808d0186 0xf9c00ec02d00de 0x3841ba818a8073) (w 0x132c294850a807b 0x62c07186b1020a 0xddc24e8ce502be 0x7400681af00d6))) (q (q (w 0xb439b8cab17f6 0x41461940398072 0xf400987370116 0xb45fd8cab02be) (w 0x1be01c81af003a 0xec1b88243030d 0x36c01e818d002e 0x1bc672815b01f2)) (q (w 0x2fec00e800d035e 0xb417087371956 0xb3c06e403d8072 0x115401d80cd002e) (w 0x10c0ad80f901b6 0x17c0368ce501de 0x1cdc1708039007a 0xb40d78bfb1956)))) (q (q (q (w 0x69a01cc01d001a 0x6bc22f80ff0796 0x7401c800d005a 0x1dfc0e8839a801b) (w 0xe400689d30882 0x360d7802d003a 0x3a405980530325 0x7600480110082)) (q (w 0xb2c0f480cf1369 0x115a01cc1ff018a 0x1d2a01dc1a701ea 0x328c01d815502a6) (w 0x187472481cb0f66 0xb40d788530cc2 0xf65a3804a8077 0xc9a021c001064d))) (q (q (w 0xd64711406f9e2e 0x2361ae83c08117 0xb040254099914e 0x65c1698000813b) (w 0x37ec7928e748003 0x2ae2ec80c08153 0x38ac30184e30cf5 0xc9a035c06b157a)) (q (w 0x1cc39a40b1843e 0x2d6186882e80e7 0x2e645287fb07a9 0xb5407b815d17e9) (w 0xf4466d40c38986 0x3566fc864a81a3 0x366148824703b9 0x214c4668c070095)))))) (q (q (q (q (q (w 0x362424c826e81b7 0x38e0cb8cd681bb 0x1cd2075c9c9086d 0x8dc2d240ef8112) (w 0xcf434840f58902 0xd641ab80f518b2 0x16fc2fb85510782 0x3de24086d70b6a)) (q (w 0x30200fc01f168d 0x162a07cc48b0bba 0x166207fc5a70b52 0xf12081c47d0aba) (w 0xc5437c810f8786 0x188c07a41218206 0x4961ae864c81eb 0x1812045c08b01e9))) (q (q (w 0x86c1f640f58a26 0x4c628386648253 0x22a09cc1211bfd 0x1dc502413b8542) (w 0x30e0618ce4827f 0x1dd20a9c30d0091 0x3320adc88d0bea 0x57e18c812d01e2)) (q (w 0x12c0b7c6d903b9 0x2f7c0af8451052a 0x57e4a8821b032e 0x31cc54489d51ce9) (w 0x5de2f0811f0342 0x13b40bb815f0739 0x6fc399822e82bf 0x3c20c3c5e104c2)))) (q (q (q (w 0x61c104811f0a42 0x2cfa078c3190bc2 0x214032418786a2 0x3c41ce4065911a) (w 0x6120afc4ed02be 0xc4c0bf41858562 0x61a0bfc4af0d3a 0x7bc0bf831d1782)) (q (w 0x2a2414a8d41022a 0x17841b78b5507ba 0x1a7208ac1850a26 0x9da0bfc4af0662) (w 0x8bc19c8dfb0a2e 0x56c08a852902fe 0x9845fc81850a26 0x4561b785e1032e))) (q (q (w 0x39d418981cd0445 0x56c28b811e82b7 0x57c08a85e11616 0x57c08a847b183a) (w 0x12bc19f869c822b 0x2a240df8295045e 0x4540af85e104c2 0xd4401783a6823f)) (q (w 0x5fe28985f682b7 0x47c23d82090c06 0x45618c815f022a 0x4f43b484610ec9) (w 0x17ec1f285a50552 0x47e34f86830bb2 0x47c1898a2d077d 0x47e0ec81650092))))) (q (q (q (q (w 0x47c35183130079 0x307408a8ca903b2 0x229a01ec1151952 0x28b42d2811f865a) (w 0x26ca09ec1151952 0x111420684d5000a 0x47c24688ed0b32 0x12c516813d0db2)) (q (w 0x45465485b5032e 0x153c5a54005807a 0x28c32a8aea807b 0x222441e88c9084e) (w 0x17ec2e58dec827b 0xa042c986830d2a 0x388c03b857b022e 0x36444438259051e))) (q (q (w 0x65c24082a1105e 0x93402585e708f6 0x334461d85e91842 0xc9a08bcd8b000a) (w 0x12c08b815f827a 0x45e0a781150b22 0x57e2c8848102bd 0x964126853f051d)) (q (w 0xe5433a88871622 0x141403682bb1b22 0x10240968c750f4e 0x16440af885d105e) (w 0x144c2f485e708f6 0x12c29486990d26 0x53c08b8005022a 0xc9c09e8590800b)))) (q (q (q (w 0x4540258b47022f 0x1600286a30626 0x1be41d184a90079 0xc5c18a8e2306b2) (w 0x1fac1448787168e 0x122c1508881105e 0x45c0cb8481090e 0x14a408a804b0b22)) (q (w 0x6d2002c14f000a 0x1a0c34f8313168e 0x21423283e50bf6 0xf406088a6807b) (w 0xf40608888807b 0xf9418d8b7e807b 0x1a6c18986830bf6 0x12c01e85d90d46))) (q (q (w 0x454002814f183a 0x2344056883c800b 0x234446403d8902 0x45e444882f0183) (w 0x210201ec591007a 0x57e419813d8cfa 0xa8454188090115 0x57c08f85b50096)) (q (w 0x454002803d022e 0xf6277882e800b 0x22240258a311191 0x120406041178b6a) (w 0x47e2c8803d022e 0x22f440480f7064d 0x4f408b808d111a 0x20cc04c88aa811b))))))) (q (q (q (q (q (q (w 0x141b7811f011a 0x16441c4005822a 0xe4c3a081c2811b 0x1d8c051854f0ca6) (w 0x1a2c77288ad084e 0x11f423f83270c66 0x118c042804a8133 0x26421b8ee5084e)) (q (w 0x26635a808d0822 0x231a051c31f0729 0x234056808d0c2a 0x184c53440998132) (w 0x2af41d980ad9766 0x20bc241875d105a 0xdbc06582bd1082 0x21042a98599032e))) (q (q (w 0x347a07bc32706de 0x12c53a80650b76 0xdbc463888d119a 0x9b40904065886e) (w 0x1ff44588791062e 0x5446ff858307f2 0x12a08ac0490aa6 0x54408a88870826)) (q (w 0x3dc03282d306ba 0x228a032c0050132 0x266032800500b2 0x3de03a85291701) (w 0xc4c090878b020a 0xa5c6ff889f0fe6 0x21412c8b3d0536 0xdbc455887f0096)))) (q (q (q (w 0x1404c88a51066 0x14032806f00ca 0x34fc3fc813a80cb 0x4da023c0470d16) (w 0x12c02388890cb2 0x11e0328005011a 0x39ca04ccd331081 0xc9a08ac2a106de)) (q (w 0x1241b782d31e32 0x20f41b78098822f 0x12942b24099905e 0x234448785130202) (w 0x65c1c741018566 0xdbc0808553181e 0xe0c70441018132 0xdbc4438889111a))) (q (q (w 0x26408b80990202 0x2660238065000a 0x4060a58aa50731 0x20e04183e9038d) (w 0x10a408281210f15 0xd7444f87f306fa 0xa9c15280830202 0x17fc2ae85590686)) (q (w 0xdbc455835d0b32 0x164443f88a71066 0x229445187f3113e 0x194023809900de) (w 0x19bc2854005800a 0x11e2288405025a 0x85c130847b0635 0x12c58289510352))))) (q (q (q (q (w 0x178427685cf07ca 0x96c078817680cb 0xccc41784ed00ca 0x21042a2804a80df) (w 0xf441e883b0d52 0x53a01ec00500de 0x1814764406580ca 0xc640388513025a)) (q (w 0xbd4181804680df 0x12c3268295080e 0x22341ae84ed12a2 0x101a037c31900de) (w 0x2a0c6ff82950626 0x194037814e8107 0x2943da4065807a 0x1204cc99100df))) (q (q (w 0x66c04c41018d52 0x22d440081970a9a 0x2644782806e8133 0x1be45a8801032e) (w 0x72039c41b00e5 0x116c30c82850426 0x15c2a584b31c0e 0x10402f81610166)) (q (w 0x4c42eb401d8012 0x740b8854b0756 0x1bc039816107f2 0x2cf414a8dd90132) (w 0x179c2768b051db2 0x194080804b010a 0xad200ec005007a 0x1764025801d0902)))) (q (q (q (w 0xa6c14b8138803b 0x3b644688793167a 0x15e0428801116a 0x243c1f285130ba5) (w 0xe8402b84810636 0x27202bc4ed0096 0x7400780150032 0x19401e810100ae)) (q (w 0x1aa4060401d829e 0x14032801d1112 0x760028333007a 0x1fe43d889c10149) (w 0x1db201ec197115a 0x14841bf40578e92 0x15843d840658966 0x14942d5403d807a))) (q (q (w 0x18dc11f80b280df 0x140c07240738c7a 0x44c18f820b1d0e 0x1b4c0398db90896) (w 0x8240368abd0406 0x2cf40cd876d052a 0x231c12c803d0e92 0x334182868b1dca)) (q (w 0x12c042806f00ca 0x74354808d064e 0x19600e8169000a 0x34fc3fc813b0095) (w 0x74032808d0d16 0x19600e8411064e 0x74032805910d5 0x66c2f580d4803b)))))) (q (q (q (q (q (w 0x1400e833280cb 0x7627680f0800b 0x2c82039c27b050d 0xc6413940998b46) (w 0xee353803a813b 0xc9a052c2e51075 0x2d3c3ae40c19326 0x3962a9814c81ab)) (q (w 0x3c62ff85610cbd 0x33207dc00d01f5 0x2d441c41018bd6 0x44e01682ec816b) (w 0x1e9208bc16501f5 0x1a8a01fc553007e 0x4060cf80990202 0x1f3208fc3b705cd))) (q (q (w 0x143e04131807e 0x2eda09cc02d1052 0xcc4117413b8aa6 0xc640cf8e751202) (w 0x17fc1b38334827b 0x1d7c247855a8297 0xb9c5eb415f90aa 0x5c61f880cc82c3)) (q (w 0x6160f984bb134d 0x7cc11c852b0c05 0x61e319826708f6 0x62610081fb12a1) (w 0x62e13483d700e5 0x15dc42080431065 0x26e40664043805a 0x2dc2037c06f025a)))) (q (q (q (w 0x336086828307a6 0x1c4451e80cf0c69 0xb5451e418d8222 0xb41cf418f820e) (w 0x74c04989728323 0x65e088851f03ea 0x23c0f18c6908bd 0x117a093c1af024e)) (q (w 0x66e0d78cef18ae 0x686016805910a1 0x1a2c09b41a591c2 0x4de025883d1072) (w 0x388c1ab8359003d 0xa8412c87f9115a 0xde469f8ee50d16 0x69409b804b1392))) (q (q (w 0x16602c87d2803f 0xdba09bc01f0665 0xa7410241a5803e 0xebc174828d077a) (w 0x38b405f8684836b 0x2fe016884b1052 0x16041b0835f036a 0x69442c85ff0aa6)) (q (w 0x12428f8941008a 0x214c0c8884b0d1e 0x1f8c426885510a2 0x2724011802d1052) (w 0x7c1bc81370096 0xdec2de85e28373 0x176c1b68160837f 0x21042ff85530b16))))) (q (q (q (q (w 0x20e441982a106de 0x272441a883b107a 0x2a0c46641618096 0x153c2558e2c8387) (w 0x1be4685848b0746 0x6d430085b9043a 0x202402281bf06f6 0xd641508259117a)) (q (w 0xa844558e2306ae 0xb41608e130096 0x147c02589c90046 0x69406581c318a6) (w 0x6e40b0804b0542 0x11600f8379026e 0x107c1b784d311a1 0x6e40b080451db2))) (q (q (w 0x11600f804b026e 0x1f0c3eb8e1301cd 0xb400f80450f82 0x86c17440458096) (w 0x170c0c58c2d00ee 0x2114414804b09da 0x42a073c02d10a6 0x1dc0c580490002)) (q (w 0x39c199884b0006 0x20a4422885306f2 0x16d402589c9005a 0xb7c0a540e7808a) (w 0x86c03b80d88217 0xb740248c2d00e6 0x12c4e484ed0d1a 0x1ce02280e706f2)))) (q (q (q (w 0x2243f040d986de 0x12406a822d0316 0xccc06c80431082 0x114011882d1076) (w 0x73a021c04b00e6 0x3d61fb826501ea 0x181209bce1317dd 0x64c0f08a9d1e0e)) (q (w 0x17c26384e102e6 0x11dc02e817080bf 0x11e20a5c015042a 0x4ac13c4161956e) (w 0x171c18883090d36 0x13642ce81610b9a 0x17c656814b0b46 0xbc1ea87750a9a))) (q (q (w 0x12403b807906aa 0x3d41478e231156 0xb0412c81371506 0x2724011802d0386) (w 0x364199804b0542 0x11407380730086 0x153c07c83a280bf 0xf5400382050aa2)) (q (w 0x1fc1de835706b2 0x202445e88ab0102 0x964541828f1c46 0x2ec11680490172) (w 0x10c06c833300be 0x11402589c90542 0x122003c07301ce 0x9445380f505de)))))))) (q (q (q (q (q (q (q (w 0x1cd2021c83d0096 0xdbc46880430292 0x8c0738073000e 0x4fc0c54007808a) (w 0xc9c1b787c7043e 0x1f5470982590fb6 0x1c3e087c30fae 0x12c4e4802d008a)) (q (w 0x10e0178306800f 0x3ec34680eb0791 0x17e003802d008b 0x1ce07d89c901a1) (w 0x1fe5fd80250185 0x1c5fd832f19c9 0x52a040c02d0046 0x1cdc04080890132))) (q (q (w 0xb40038bfb0656 0x1c016805f00e6 0x12c6cc808c800f 0x1ce03b847480bf) (w 0x1a64349865b0d99 0x1af43078ab90c8a 0x77c2a6847b0362 0x42428980230a5e)) (q (w 0x20622e8007005a 0xd544cc82cb16ed 0x1a6434987231b72 0x38f402e8abd1c46) (w 0x183c3b682950c8a 0x148474a86bd0922 0x3b943288851018e 0x42402f85c10d16)))) (q (q (q (w 0x374011845d005a 0x1bca02fc0070096 0x1264248809500de 0x6a046c0dd0046) (w 0x1db200dc93f18fe 0x10944fe88c718fe 0x8c24c801b011a 0x194010401b84b2)) (q (w 0x1bc248842d007a 0x20e446388510e46 0x942e0868b0ca2 0x1c06e8023005a) (w 0x23bc2f9402180be 0x1a2c7728839118e 0x17c01081a10b82 0x1b32010c04b1b32))) (q (q (w 0x18441308e2b0246 0x2544582803d842e 0x1aa45c881c909da 0x178422e81090e66) (w 0x196052804a80bf 0x37a046c09d029d 0x9846a0822f05c6 0x15843d9815d030a)) (q (w 0x18ac42988cd176e 0x7ec1158065011a 0x254458282dd0b9e 0x1784011802509da) (w 0x17c04e80490d1a 0x1c02580dd0042 0x36c4524095805a 0x19404680a58c56))))) (q (q (q (q (w 0x124346805f012a 0x3740168021013a 0x142a010c0070096 0x1a7c01384b50602) (w 0x9e08d812d0b46 0x1ae42ba83f909d5 0x144c05685df00d2 0x2a7423a804d0f4a)) (q (w 0xf74248805d085e 0x32c28f87e1004e 0xb4420883300ca 0xdbc199834d0046) (w 0x1a6003802101ba 0x233474a805d0ee9 0x2d2a046c859127e 0x1d7c540867d09a2))) (q (q (w 0x25042a9805d017e 0x13c442684191096 0x9c248808d0876 0x1a42e082210a3e) (w 0x841b780dd0666 0xb40258023000e 0xa5403c8b3c812b 0x96402e85df0ed2)) (q (w 0xf7445287f51dea 0x1741ed40798922 0xd7424884130e96 0x1d41c484ea815b) (w 0x19c02e820d0652 0x5440a387f500f2 0x23404a80ad0286 0x88428f80270922)))) (q (q (q (w 0xccc1a680690b82 0x8c016836f1b32 0x84003804b01ba 0x194315800080cf) (w 0xb441d88411066 0x29419340018096 0xccc016836f0002 0x274024804b0042)) (q (w 0x68a032c00700ce 0x1dc73080698932 0x22ac00183d51d2a 0x2e4025802d10b2) (w 0xb4c42540038002 0x180c23d817e80eb 0x841b7811b16aa 0x19c00385e101ba))) (q (q (w 0x26dc0398b3c80f3 0x17842288491052a 0x964001807500f2 0x403286d70172) (w 0x274024833306de 0x8403385b50bc2 0x6003804b005a 0x1aa43ed801b1c95)) (q (w 0xfc3ed4003804a 0x17f400187cd0102 0xb43e1800702ea 0x12c3ea82590fa6) (w 0x4c2001c0010f82 0xc1b787db0666 0x401687c30f82 0x6e04187da8007)))))) (q (q (q (q (q (w 0x863e180dd00be 0xdbc3e6813b0fb5 0xc010803f8666 0xb400087c10f86) (w 0x16841c04001800e 0x5d44fe85fd084a 0x2af400b8ce48007 0x40404c834d00ba)) (q (w 0x198412c800300fe 0x3406e802319b6 0x12645fd832b1956 0x652001c7371c7a) (w 0x8bc17d806d05c6 0x39d46fd81c9027a 0xc2f082610962 0xf2419584991c7a))) (q (q (w 0xb45fd8cab0e6e 0x6bc003804b01ba 0x78c3d040018002 0x214c42c80f102be) (w 0x12c016882910aa 0x50c69840038002 0x32f43af8acb03c6 0x1245a7851f0222)) (q (w 0x214c42888590d1e 0x12c016882910aa 0x7c1b780230002 0x154c1ec400782f2) (w 0x12438888330366 0x1f843478091004a 0x401688391082 0x5e400f836f0046)))) (q (q (q (w 0x50c0d98428802f 0x24400381110e22 0xdbc00b82c10002 0xb40258023003e) (w 0x3c5c1ae8d6e8043 0x844b083231e32 0xb400b82c1004a 0x7c1b780230096)) (q (w 0x8c0c7800702f2 0x2a5a003c001003e 0x44419d40178222 0x1aa41bc868d0092) (w 0x86000800706de 0x17601682c10fc1 0x78c01783210825 0x214c42c8b4f0ebe))) (q (q (w 0x94016882910aa 0x8c010805d0002 0x28843f2405f8096 0x20ec41980d50aa6) (w 0x4025802d1082 0x6cc7114065804a 0x1ee4510823480cf 0x2b2c07e8f0718ea)) (q (w 0x9401688ab00ce 0x4032804b0542 0x12c15080651506 0x31ec279834680cb) (w 0x2a0c5178a210f6a 0x19441e88a711a2 0x12401280010096 0x2440c5837900be))))) (q (q (q (q (w 0x4010805d002a 0x86011804b000e 0x35ac1f5803903e1 0x2f412980f31982) (w 0x41c00880190046 0xdbc276814f160a 0x844e48007005a 0x330456d40398002)) (q (w 0x5e0cb801709da 0xc9c3468aed0c0d 0x27c02589c90006 0x8400b80490072) (w 0xae2001c001000e 0x1af40f889b50476 0x23c1d680c5019e 0x18d451e8663015e))) (q (q (w 0x4441fc8521031a 0x11740388023005a 0x1c9a003c00106de 0xe5c55c8d170656) (w 0x11ec6c4840b0362 0x144c011800703be 0x1aa422e80711722 0xf2003c0030002)) (q (w 0x254458287330392 0x13b400385e10632 0x1c41b786a91722 0x7c2003c00308ba) (w 0x2dec0378b570ad6 0x32f44ff8663011e 0x4441fc818d195e 0x4011802d09e2)))) (q (q (q (w 0x12c6cc8169004a 0x860038003073a 0x23c11882610571 0x7ec1158be5030a) (w 0x2c1435282dd19d6 0x94010831912a2 0x8c01684ed073a 0x8600380010006)) (q (w 0x32f4013849106c5 0x13c4088851f13fe 0xf4442840278046 0x1264640876c8073) (w 0x3c6441c8723072e 0xb401c85c10d1e 0x12c6cc84210046 0x1c01080270092))) (q (q (w 0x40c780010006 0x622013c0210046 0x61c0d140398632 0x1c01180390122) (w 0x178400080210666 0xc013809d0092 0x85c0c38260807b 0xf4303867f0652)) (q (w 0xd34013809d0092 0xc00380210666 0x18c52440038002 0x34e43cb86c718da) (w 0x2c740cd812702f6 0xb40008003035e 0xe15083ee8003 0xb400082b7108d))))))) (q (q (q (q (q (q (w 0x19dc1af858c800f 0x40c1e140218df2 0x144c61d87810042 0x321c14e8299121e) (w 0x1c35488590bfe 0x135c34585c310a2 0x214c273824f144e 0x1f8c4268855108e)) (q (w 0x42078139005a 0x8600081b6800f 0x1f5c24080030095 0xb400380050f92) (w 0xbf2001c001081e 0x211c1b788590666 0x103c016800510aa 0xdba003c0030002))) (q (q (w 0xccc3e640278006 0x9c3ed835d1ade 0xb43e187c10006 0xe00387d70faa) (w 0x78c6ec8e5b0775 0x1aa44258eb10f42 0xb400088470322 0x12140f1875e800f)) (q (w 0x1c42c8853026a 0x12c016884709ce 0x22a003c0030002 0x432c88390ff2) (w 0xe42013c2a10d16 0x5ec26a84450d6e 0x77c2cc855f028a 0xe3465481f10c9a)))) (q (q (q (w 0x3fc0d38531005a 0x1aa425e85d90742 0x182c0888caf0e22 0xc72c8021004e) (w 0x12c00080070542 0x3b4017864c8043 0xa8401686a90042 0xc0258001000e)) (q (w 0xb5c576830a8043 0x18dc02881e70352 0x15ec71140278222 0xbe000802d105e) (w 0x163a01ecaed1751 0xbc240803d094e 0x472c802701da 0x10a013c2a10222))) (q (q (w 0x84013402f805a 0x1e001804b000e 0xb400384cf0091 0x1e000804b1cb2) (w 0x1aa46ec812511a1 0x21546578711071a 0x8604f883d005a 0x1efc013c1430851)) (q (w 0x28bc1c681d70e22 0xf6088809f10aa 0x3964654841508c9 0x1efc32640439112) (w 0xf9401e804303ae 0x7c305802100a2 0xb442a804b0222 0x4001809f107a))))) (q (q (q (q (w 0x1a340894007800e 0x1c0008e590092 0x40b640078096 0x376472d83b4803f) (w 0x212c010c25503c6 0x20a442388530666 0x20ba01ec001005a 0x95a02ec001022a)) (q (w 0x9d403e82db1506 0x1741b7802f03ae 0xb401e82a10666 0x1c000804b0006) (w 0xf60038332805f 0x442380211051 0x12c0038853005a 0x212a010c003005a))) (q (q (w 0x860168021007a 0x12c010800700b9 0x2104199834080bb 0x384c783405f86de) (w 0xdbc07e890f00c7 0x8402e800300be 0x196003804b005e 0x1f40d581db04e9)) (q (w 0x13d4031846500ee 0xdbc24082a1005a 0x17400f800300be 0x396401780490042) (w 0x194003804b0002 0xed200fc05d121e 0x1ed40eb8dd9082a 0x229c46484270302)))) (q (q (q (w 0x222441e802d0666 0x10540fc40218002 0x472c88891952 0x7c02580210092) (w 0x316a003c003000e 0x109c0c087b507a6 0x1c01e88a71192 0x4444809f107a)) (q (w 0x18da001c003003e 0x9c402886670062 0x1e32880010222 0x212a00fc2551095) (w 0x20a43e18a270136 0x3ea010c001005a 0xb400088db01a2 0x114001402f8006))) (q (q (w 0x385c330403d805a 0x341ff802d0792 0x17fc2ca804b0002 0xf41b781c10cc2) (w 0xb45fd8345005e 0x198412c81290006 0xd1402580010792 0x3652017c003005a)) (q (w 0x24bc6348d4900a6 0x7440f1403d8656 0x27bc01e844108be 0x150c31e4045835e) (w 0xcac07e8c690a5a 0x1dfc69c8e1f02aa 0x6bc016804519de 0x14e001802f008b)))))) (q (q (q (q (q (w 0x165c18780770855 0xcac07e804b18d2 0x1e1202ec019002a 0xe94017805d03a2) (w 0x3c00c8001002a 0xb442281af10e6 0x302001c0530006 0xfe40a9402f8002)) (q (w 0x4016884710a2 0x4016800480a7 0x402981f700bb 0x17e19580f680a7) (w 0x18e01680010515 0x174016885103ca 0x196000804b1c66 0x11f423f851b023d))) (q (q (w 0x154c33e852f04da 0x19420c884b01a6 0x18c345836f10b2 0x213441480030c66) (w 0x21440298781108e 0x40258e3300ba 0xbe0178053805a 0x1963bc851500bd)) (q (w 0xc5c09082971505 0x1f6c3e787bb1bfe 0x1f04017868b06de 0x43e4802d0f86) (w 0x14c02580650fa6 0x264c03d402f8006 0xbe029802f0002 0x2542029c103021d)))) (q (q (q (w 0x2674276819107be 0x12c001802d144e 0x172032c001005e 0x402580651bb6) (w 0xccc2da802080cb 0x1940258ddb00ba 0x15c2010c02f0002 0x743ab86d9053e)) (q (w 0xb43e187c10006 0x12c00d80010f92 0x1f0c3e0802f0006 0x1f0c01f8021005a) (w 0xb401780210f82 0x1a34097401b8006 0x6c00080e301f6 0x264c0b24021805a))) (q (q (w 0x400d80fb0042 0x38403681948043 0x19cc115819f05c6 0x32ac19584b11cea) (w 0x6c0d7802d17f6 0x84000801d0bc2 0x7ac11740218006 0x10da017c33700d6)) (q (w 0xbc66d862d0d1e 0x32ac66b8bfb0792 0x6bc07d80b70042 0xc000802d0036) (w 0x86000811c8037 0xf2017c0010169 0x398c6bb403d83aa 0x8bc1308e2b006e))))) (q (q (q (q (w 0x8940d68a25009a 0x18dc0aa85e1165e 0x75c0888cbd0c6a 0xfe00080ed0006) (w 0x1763f6830d0e45 0xfc024868d00c5 0x2884276817680c7 0xf401f80630072)) (q (w 0x40768003005a 0x1da201ec04b0036 0xfe3b6853d0a66 0x6b40ac8007064d) (w 0x182c0868e330c7a 0x402580ed007a 0x9c38840078036 0x214441c89990c7a))) (q (q (w 0x1944345811104e2 0x1c000802d0042 0x340b440218036 0x12c0008e330042) (w 0x12c00082c6801b 0x6ac00880968043 0x401681f10a6e 0xabc11740278222)) (q (w 0x400e804704ba 0x1a340248111144a 0x3400185e10042 0x1241fc80270036) (w 0x6c30580210d1a 0xdbc003c00d000e 0x760038332801b 0x20cc42080e50eb9)))) (q (q (q (w 0x20a400f8846804f 0x60200fc001005a 0xf63dc88ab0566 0x78c3af83b90299) (w 0xb4423801d003e 0x6c02280070002 0xf4c510805c803f 0x75c013405780ae)) (q (w 0x6c00e804506de 0x18e000882f000e 0xbe031802f0091 0xc0668a210071) (w 0xdbc01380398036 0x114003882f005e 0x6c00080ed003a 0x1140998764805f))) (q (q (w 0x12c006824b06ba 0x7c01780010036 0xb0c0cc871080c7 0x109c54c8ae30286) (w 0x4443a4876f0ed2 0x32043b7406586ba 0x18c032c06504b2 0x34017801f0496)) (q (w 0x6c0eb801d0002 0x15c44240638096 0x124191868f04b2 0xbc010801f00c6) (w 0x6c000804b01da 0xff41138032805f 0x6740aa89730dc6 0xdc07483cd0326))))))))) (q (q (q (q (q (q (q (w 0x8ec15c827f04c2 0x4440a0822307f2 0xd34006802d063a 0xbc01c8003000e) (w 0x7400d800101da 0x345c25082608067 0x37ec620832b0432 0xcc0bb85171616)) (q (w 0x3b4006802f0072 0x1c00d8001005a 0x1c42017c01d0006 0x3341c689ed1ab2) (w 0x1144178833004e 0xbc00e800d06a2 0x44400381bd0002 0x324c44340278036))) (q (q (w 0xce3d3888d10fe 0x2cc124823f061d 0x28f4388804f040e 0x3341c6820919ea) (w 0x9c019803d00ca 0x44415e81bd00be 0x12c1a6801f09e2 0xbc00e800d0002)) (q (w 0x1e00180070036 0x1a3c4428c891071 0x3c5c1918f19139e 0x8400080070092) (w 0x56c00e802f001a 0x7c00e802f001a 0xc00d802d008a 0xb8400287c6800f)))) (q (q (q (w 0x1c01688450002 0x124000805c800b 0x3c00a8019197a 0xc64435400d800e) (w 0x217400180050c5a 0xc640068001000e 0x1aac000c0070006 0x1635880008007)) (q (w 0x2003c2c90001 0xd3c000400d86ea 0x760b580008037 0x200fc1670001) (w 0x58c000402182ae 0xbe1a98000804f 0x2019c3e70001 0xddc000403785a2))) (q (q (w 0xf605380008073 0x2022cd7b0001 0xb3400040498b92 0x15e5bc8000809f) (w 0x202ec3a90001 0xd4000406382fa 0x1960dd8000806b 0x2033c4430001)) (q (w 0x37bc000406b83fa 0x1c64b1800080db 0x211a000cba30001 0x3410b4073847a) (w 0x8cc3ea400d8072 0x1d63eb87db0692 0x18a03cc4ed1935 0x1ee5a383130856))))) (q (q (q (q (w 0x1f6194822500c5 0x2144423868b0911 0x34cc002884a80ff 0x1ea040c02d10b2) (w 0x2d1a03dc2a1010a 0x20e150864d0216 0x202042cb5906f9 0x20a03dce5900f6)) (q (w 0x211c44380819cb2 0x16d43f5888d005a 0xc025807b0096 0x1fe404088c680f7) (w 0x39641938ee50d16 0x12c016807b00fe 0x172c031407b8006 0x1e4c287832b0742))) (q (q (w 0x22d41e283c30a26 0xb41be885480ff 0x1fc08287928103 0x40c45a83c50786) (w 0x1fc5ac808080ff 0xa6c4688801116a 0x2224025802d10aa 0x4142e5850e8103)) (q (w 0x1e4a045c5290742 0xc4c031808b0242 0x12c14b829b0102 0x23444448801116a) (w 0x1e4a040c02d10aa 0xc4c18b80630116 0x1fc1a1829316b2 0x222440088b50102)))) (q (q (q (w 0x1fe016885511a2 0xd92040ce59079d 0x2040258e5900fe 0x1ee025800300f6) (w 0x225c44e87ef0105 0xc2a287da80ff 0xb43e187d50e06 0x1ee025807b0fae)) (q (w 0x11c14a82af02dd 0x6a411786730606 0x1f4352825b0436 0x13b400185e112a2) (w 0x11e025807b1bb6 0x212040cddb0341 0x14c14b829b0242 0xa4c08c83428107))) (q (q (w 0x14e3c780530106 0x20e45687f9020a 0x231c041805f00a5 0x194434587f9115a) (w 0x376c0408411064e 0x1ec02580470006 0x1d7a029c241008f 0x15c56289410112)) (q (w 0x2b4442a85130d32 0x214404e82650316 0x1a2c011802d0b86 0x12c6d28c2c80bf) (w 0x12c150807f00f7 0x13b402f868b0d1a 0x15c077407f8006 0x2b4403d86991bb2)))))) (q (q (q (q (q (w 0x1fc44c82650316 0x1a34011802d0096 0x155c32b407b89da 0x1a341aa818313e6) (w 0x206128837a80ff 0xc2c10d80c9005e 0x44988aed00c6 0x14447807f0046)) (q (w 0x2264001889d112e 0x1ec03b818b0d1a 0x12c276805f00fa 0x21617f802e8107) (w 0x2a743398007005d 0x1514108847b0bb2 0x227402585ff0006 0x86c040868d0006))) (q (q (w 0x1fc0418aed00c6 0x227444b8005111e 0x1ec03b818b1132 0x14c02f868d0096) (w 0x11c001807d09da 0xa7c6e28766800f 0x1a46aa407b852a 0x86c03d89b300ee)) (q (w 0x1c2f08951013a 0x17c346804b0006 0x1e02384ed00a6 0x18c2bc820f0451) (w 0xc4618b470626 0x1a2c02584ed00be 0x14c00380470046 0x1ee24c8dac80d3)))) (q (q (q (w 0x1ec03fc6470ed9 0x1ee011804f0e46 0x10403d808900fd 0xca418f832b1b72) (w 0x12c02787230626 0x83c33940418046 0x1ee031872b0452 0x185c03480030082)) (q (w 0x19440278723004a 0x14c345805f000e 0x1e023802309da 0x23e42c240259392) (w 0x27444b832b0f22 0x144c1558a248083 0x17840208e750ce6 0x229404e8897095a))) (q (q (w 0x1b5c0238025000a 0x1c001804b0c56 0x1e02580071b32 0x1d434c805704d5) (w 0x994568818b0006 0x11c2768007005a 0x1c3ea862b0162 0x27402340258096)) (q (w 0x1f5431580b1004a 0x18ac02c804b000e 0x1e02580070faa 0x45a012c32b00c5) (w 0x1e00380418076 0x10a023c3fd00a1 0xe41f2806500c2 0x7c40228013007a))))) (q (q (q (q (w 0xafc6ec8ca90a1a 0x32f40438055009a 0x1f408887110a6e 0x226457e8896807b) (w 0xf42e1889d10fa 0x1ac2e1403d8d1a 0x41c1858313168e 0xf601e8037013e)) (q (w 0x175434c8c0900f1 0x89c37189130056 0x12c01e80090016 0xc9c3468003000e) (w 0x34fc24082f68013 0xc9c00486590ca2 0x11c1314009800e 0x1a34003866b19ea))) (q (q (w 0x19646078d3e807b 0x9c1938351007a 0x2400f801d0042 0x13a004c0070006) (w 0x4445658cbd002e 0x1b432b40178046 0x2d3c4f9876706d2 0x223c44c8553112e)) (q (w 0x90434685c3113a 0x12c00b8003000a 0xf8a010c009000e 0x8400f8027197a) (w 0x272400380090046 0x2401d81170013 0x3404286728013 0x178402a81f1144a)))) (q (q (q (w 0xe3403e850d12a2 0x69c3888667197a 0x2bcc11740218222 0x1bc04b83b10bc2) (w 0x4401b804f0146 0x1c4408880090042 0x1400184ed000e 0x13b412d81688023)) (q (w 0x4600880090006 0xa7c3b2803f0ecd 0x9403983130526 0x144276825b00c6) (w 0x6b403b802b0052 0x44005810d0506 0x1c02580050006 0x146468a400b8012))) (q (q (w 0x19ac4f880030fea 0x19ca008c007020e 0xb742f083030152 0xe40f8402192a2) (w 0xca424c802f0026 0x1ec1cb805b063e 0xd4010894d0de6 0x4403880910006)) (q (w 0x24003811101fa 0x46005800509da 0x7c46ba800d00b9 0x7ec55980d70462) (w 0x40478a3d0622 0x4456581ad034e 0x2c004800709da 0x6003800b0b6e))))))) (q (q (q (q (w 0x7c08880471979 0xc12d8027003a 0x13b400380010012 0xc400d83108017) (w 0x7c65e801d00a2 0x40038111004e 0x2e0058169001b 0x27341fd84911c01)) (q (w 0x3403383e28023 0x400f80270016 0x12c6ed8001800e 0x144c6898cf88017) (w 0x229400187fb0c36 0x5c6cc8005112e 0x43158009000e 0x1d2a006c00b0096))) (q (q (w 0x4e0038027003e 0x4c04980111b31 0x2c006801f003a 0x1c02580010c56) (w 0xcc01680410012 0x2003c00f0003 0x640004009802a 0x361e380008017)) (q (w 0xca007c1650065 0x1a3401940118d16 0xdac1d9887a8027 0x1443280fb0006) (w 0x21bc314800f0002 0x2001c00110ba 0xb62002c00301ba 0x2514568847b0156)))) (q (q (w 0x284008897710d6 0x2443080050e6a 0x400680490006 0xf82001c0070016) (w 0x1c0018013000a 0x45fb80090016 0xe004800b000e 0xc9c000862b10dd)) (w 0x2580030026 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h87 h91 h95 h112 h117 h124 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4009,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z866 65) 82),Z1795,Z2756⟩,⟨⟨Z317,Z4106,Z317,Z317⟩,(R u82 Z1115 82),(R u48 Z2019 48),(R u124 Z2995 124)⟩,⟨(R u91 Z546 91),(R u91 Z1370 91),Z2198,Z3491⟩,⟨Z701,Z1541,(R u63 Z2394 63),Z3925⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4029 u87 87) u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z941 u27 27),(R u98 Z1841 98),(R u63 Z2811 63)⟩,⟨⟨Z381,Z4126,Z381,Z381⟩,Z1191,(R Z2059 u112 112),(R u124 (R Z3121 u123 123) 124)⟩,⟨Z593,(R u91 Z1425 91),(R u124 Z2252 124),Z3637⟩,⟨Z761,(R Z1628 u160 160),(R Z2537 u117 117),Z3946⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4064,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),(R u34 Z1916 34),Z2898⟩,⟨⟨(R u65 Z434 65),(R Z4153 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1233 u87 87),Z2106,(R u125 Z3208 125)⟩,⟨Z617,(R (R Z1471 u61 61) u157 157),(R u125 Z2312 125),Z3813⟩,⟨(R u48 Z787 48),(R u34 (R u1 Z1668 1) 34),(R Z2615 u179 179),Z3965⟩⟩,⟨⟨⟨Z276,Z4082,Z276,Z276⟩,(R (R Z1071 u87 87) u117 117),(R Z1979 u167 167),(R u125 Z2944 125)⟩,⟨Z497,(R u18 Z1302 18),(R u98 Z2152 98),(R u63 Z3246 63)⟩,⟨Z653,Z1509,(R u48 Z2345 48),Z3904⟩,⟨Z814,(R u98 Z1742 98),(R u124 Z2678 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4015,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z902 82),(R u34 Z1811 34),Z2776⟩,⟨⟨Z330,Z4110,Z330,Z330⟩,Z1126,(R u48 Z2026 48),Z3016⟩,⟨Z551,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨Z716,Z1548,(R u63 Z2401 63),Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z966 u87 87),Z1874,(R u63 Z2820 63)⟩,⟨⟨Z391,Z4130,Z391,Z391⟩,Z1202,Z2070,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z599,(R u124 (R u91 Z1429 91) 124),(R u124 Z2259 124),Z3649⟩,⟨(R (R Z774 u95 95) u111 111),Z1643,(R u34 (R u18 Z2560 18) 34),Z3950⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4068,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4158 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1262 91),Z2114,(R u125 Z3212 125)⟩,⟨Z628,(R u125 Z1483 125),(R u125 Z2322 125),Z3849⟩,⟨(R u48 Z792 48),(R u98 (R u65 Z1694 65) 98),Z2624,Z3969⟩⟩,⟨⟨⟨Z283,Z4091,Z283,Z283⟩,(R u18 Z1081 18),Z1985,Z2948⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),(R u98 Z2160 98),(R u63 Z3268 63)⟩,⟨Z659,Z1516,Z2363,Z3908⟩,⟨(R Z825 u112 112),Z1765,(R u124 Z2682 124),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4020 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z909 82),(R u98 Z1826 98),Z2794⟩,⟨⟨Z341,Z4116,Z341,Z341⟩,(R Z1154 u151 151),Z2040,(R (R Z3042 u27 27) u60 60)⟩,⟨(R u91 Z557 91),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z721,(R u63 Z1562 63),(R (R u48 Z2456 48) u176 176),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z974 18),Z1887,(R u63 Z2826 63)⟩,⟨⟨Z401,(R Z4143 u117 117),Z401,Z401⟩,Z1225,Z2088,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z607,(R u124 Z1436 124),Z2276,Z3729⟩,⟨Z778,(R Z1653 u95 95),(R u98 (R u82 Z2586 82) 98),Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4073,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1023,(R u98 Z1943 98),Z2922⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1273 91),(R u34 Z2119 34),(R u63 Z3234 63)⟩,⟨Z634,(R u125 Z1493 125),(R u48 Z2331 48),Z3868⟩,⟨(R u48 Z796 48),(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3974⟩⟩,⟨⟨⟨Z293,Z4095,Z293,Z293⟩,(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),Z2958⟩,⟨Z513,(R u82 Z1325 82),Z2170,Z3317⟩,⟨Z666,Z1529,Z2375,Z3914⟩,⟨(R Z829 u112 112),Z1778,Z2696,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4024 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),(R Z2801 u117 117)⟩,⟨⟨(R Z352 u87 87),Z4120,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1186,Z2047,(R u124 Z3117 124)⟩,⟨Z585,(R (R Z1418 u27 27) u60 60),(R u48 Z2230 48),Z3613⟩,⟨Z736,(R u63 Z1573 63),(R (R u48 Z2460 48) u176 176),Z3940⟩⟩,⟨⟨⟨Z172,Z4059,Z172,Z172⟩,(R u18 Z986 18),(R Z1904 u117 117),(R Z2881 u184 184)⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R Z1229 u87 87),Z2096,(R (R Z3198 u61 61) u190 190)⟩,⟨Z613,(R u124 Z1440 124),(R (R Z2300 u61 61) u173 173),Z3794⟩,⟨Z783,(R (R Z1657 u95 95) u128 128),Z2603,Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4078,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1038,(R u98 Z1950 98),(R (R Z2934 u61 61) u185 185)⟩,⟨Z463,Z1288,(R u34 Z2132 34),(R u63 Z3242 63)⟩,⟨Z648,Z1502,(R u48 Z2341 48),Z3899⟩,⟨Z806,(R u98 Z1736 98),Z2647,Z3978⟩⟩,⟨⟨⟨Z308,Z4101,Z308,Z308⟩,(R u82 Z1108 82),(R (R Z2010 u111 111) u119 119),(R Z2989 u60 60)⟩,⟨Z542,(R u82 Z1332 82),(R Z2192 u171 171),Z3328⟩,⟨Z670,Z1535,(R u63 (R u48 Z2385 48) 63),Z3919⟩,⟨(R u18 (R u1 Z840 1) 18),Z1790,(R (R Z2724 u61 61) u181 181),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4010,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z890 18),Z1796,Z2757⟩,⟨⟨Z318,Z4107,Z318,Z318⟩,(R u82 Z1119 82),(R u48 Z2020 48),(R u124 Z3003 124)⟩,⟨Z547,(R u91 Z1375 91),Z2200,Z3493⟩,⟨Z703,Z1542,(R u63 Z2396 63),Z3926⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4030 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z951 91),Z1850,(R u63 Z2814 63)⟩,⟨⟨Z382,Z4127,Z382,Z382⟩,Z1192,(R Z2063 u112 112),(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z594,(R u91 Z1426 91),Z2253,Z3639⟩,⟨(R Z771 u95 95),(R Z1629 u160 160),(R Z2539 u117 117),Z3947⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4065,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1007 82),(R u34 Z1918 34),Z2904⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2109,(R u125 Z3209 125)⟩,⟨Z618,(R (R Z1473 u61 61) u157 157),(R u125 Z2319 125),Z3816⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),(R Z2616 u179 179),Z3966⟩⟩,⟨⟨⟨Z277,Z4083,Z277,Z277⟩,(R (R Z1072 u87 87) u117 117),(R Z1982 u167 167),(R u125 Z2945 125)⟩,⟨Z498,(R u18 Z1303 18),(R u98 Z2154 98),(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z656,Z1510,Z2354,Z3905⟩,⟨Z815,(R u98 (R Z1745 u66 66) 98),Z2679,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z903 82),(R u34 Z1812 34),Z2778⟩,⟨⟨Z331,Z4111,Z331,Z331⟩,Z1133,(R u48 Z2028 48),(R u63 Z3029 63)⟩,⟨(R u91 Z554 91),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3500⟩,⟨Z718,Z1551,(R u63 Z2402 63),Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4051,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,Z1875,(R u63 Z2821 63)⟩,⟨⟨Z398,Z4132,Z398,Z398⟩,Z1222,Z2071,(R u127 (R u125 Z3154 125) 127)⟩,⟨Z601,(R u124 (R u91 Z1430 91) 124),(R u124 Z2265 124),Z3661⟩,⟨(R (R Z775 u95 95) u111 111),Z1644,(R u34 (R u18 Z2561 18) 34),Z3951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4159 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1264 91),Z2115,(R u125 Z3213 125)⟩,⟨Z630,Z1490,(R Z2324 u111 111),Z3854⟩,⟨(R u48 Z793 48),(R u98 (R u65 Z1695 65) 98),Z2630,Z3970⟩⟩,⟨⟨⟨Z287,Z4092,Z287,Z287⟩,(R u18 Z1082 18),Z1988,(R u125 Z2955 125)⟩,⟨(R Z510 u66 66),(R u82 Z1319 82),(R u98 Z2161 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z660,Z1525,Z2364,Z3911⟩,⟨(R Z826 u112 112),Z1768,(R u124 Z2690 124),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4021 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z910 82),(R u98 Z1827 98),Z2795⟩,⟨⟨Z344,Z4117,Z344,Z344⟩,(R Z1155 u151 151),Z2041,(R u124 Z3111 124)⟩,⟨(R u91 Z558 91),Z1394,Z2223,Z3582⟩,⟨Z722,(R u63 Z1563 63),(R (R u48 Z2457 48) u176 176),Z3936⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R u18 Z981 18),Z1893,Z2859⟩,⟨⟨Z402,(R Z4144 u117 117),Z402,Z402⟩,Z1226,Z2091,(R u125 (R Z3175 u117 117) 125)⟩,⟨Z610,Z1437,Z2294,Z3745⟩,⟨Z779,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4074 u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1025,(R u98 Z1944 98),Z2926⟩,⟨⟨(R u65 Z452 65),Z4166,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u91 Z1274 91),(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨Z645,(R Z1494 u95 95),(R u48 Z2332 48),Z3895⟩,⟨(R u48 Z797 48),(R u98 Z1731 98),(R Z2644 u123 123),Z3975⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4096,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1093 18),(R Z2006 u111 111),(R Z2962 u123 123)⟩,⟨Z519,(R u82 Z1328 82),Z2173,Z3318⟩,⟨Z667,Z1530,(R Z2376 u112 112),Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,Z2710,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4026 u87 87),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z917,(R u98 Z1837 98),(R Z2802 u117 117)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,Z1187,Z2053,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨(R Z587 u140 140),(R u91 Z1421 91),(R u48 Z2236 48),Z3632⟩,⟨Z751,Z1606,(R (R u48 Z2461 48) u176 176),Z3942⟩⟩,⟨⟨⟨Z184,(R Z4060 u117 117),Z184,Z184⟩,(R u82 Z997 82),Z1905,(R Z2883 u184 184)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,(R Z1230 u87 87),Z2097,(R (R Z3199 u61 61) u190 190)⟩,⟨Z614,Z1447,(R (R Z2302 u61 61) u173 173),Z3799⟩,⟨(R u48 Z784 48),Z1659,Z2608,Z3961⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4079,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1043,Z1955,(R (R Z2935 u61 61) u185 185)⟩,⟨Z486,(R u18 Z1293 18),(R u98 Z2145 98),(R u63 Z3243 63)⟩,⟨Z650,Z1503,(R u48 Z2342 48),(R Z3900 u87 87)⟩,⟨Z808,(R u98 Z1737 98),Z2653,Z3980⟩⟩,⟨⟨⟨Z309,Z4102,Z309,Z309⟩,(R u82 Z1109 82),Z2011,(R Z2991 u60 60)⟩,⟨Z543,(R u82 Z1334 82),(R Z2193 u171 171),Z3357⟩,⟨Z671,Z1538,(R u63 (R u48 Z2388 48) 63),Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,(R (R Z2726 u61 61) u181 181),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4011,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R Z900 u2 2) 18),Z1799,Z2761⟩,⟨⟨Z320,Z4108,Z320,Z320⟩,(R u82 Z1120 82),Z2021,(R u124 Z3004 124)⟩,⟨(R u91 Z548 91),(R u91 Z1381 91),Z2205,Z3495⟩,⟨Z710,Z1545,(R u63 Z2398 63),Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z952 91),Z1852,(R u63 Z2815 63)⟩,⟨⟨Z387,(R Z4128 u117 117),Z387,Z387⟩,Z1197,Z2064,(R (R u124 Z3123 124) u128 128)⟩,⟨Z595,(R u124 (R u91 Z1427 91) 124),(R u124 Z2257 124),Z3641⟩,⟨(R Z772 u111 111),(R Z1630 u160 160),(R u34 (R u18 Z2551 18) 34),Z3948⟩⟩,⟨⟨⟨Z194,Z4066,Z194,Z194⟩,(R u82 Z1008 82),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,Z2111,(R u125 Z3210 125)⟩,⟨Z621,(R u125 Z1480 125),Z2320,Z3823⟩,⟨(R u48 Z790 48),(R u98 (R u65 Z1689 65) 98),(R Z2620 u179 179),Z3967⟩⟩,⟨⟨⟨Z281,Z4084,Z281,Z281⟩,(R (R Z1075 u87 87) u117 117),(R Z1983 u167 167),Z2946⟩,⟨(R Z506 u66 66),(R u18 Z1305 18),(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨Z657,Z1513,Z2361,Z3906⟩,⟨Z817,Z1746,Z2680,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z906 82),(R u34 Z1813 34),Z2779⟩,⟨⟨Z333,Z4113,Z333,Z333⟩,(R Z1151 u151 151),(R u48 Z2029 48),(R u63 Z3030 63)⟩,⟨(R u91 Z555 91),(R (R u91 Z1391 91) u123 123),(R Z2220 u123 123),Z3517⟩,⟨Z719,Z1552,(R u48 Z2446 48),Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),Z1880,(R u63 Z2823 63)⟩,⟨⟨Z399,Z4141,Z399,Z399⟩,Z1223,Z2076,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z604,Z1432,(R u124 Z2269 124),Z3697⟩,⟨(R (R Z776 u95 95) u111 111),Z1646,(R u98 (R u82 Z2577 82) 98),Z3953⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4071,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4161 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1265 91),Z2116,(R Z3229 u128 128)⟩,⟨Z631,(R u125 Z1491 125),Z2329,Z3857⟩,⟨Z794,(R u34 Z1719 34),Z2636,Z3971⟩⟩,⟨⟨⟨Z288,(R Z4093 u117 117),Z288,Z288⟩,(R u18 Z1083 18),Z1991,(R u125 Z2956 125)⟩,⟨(R Z511 u66 66),(R u82 Z1322 82),(R u98 Z2163 98),(R u63 Z3273 63)⟩,⟨Z663,Z1527,Z2365,Z3912⟩,⟨(R Z827 u112 112),Z1769,(R u124 Z2691 124),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4022 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z912 82),(R u98 Z1828 98),Z2799⟩,⟨⟨(R Z347 u87 87),Z4118,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1182,Z2043,(R u124 Z3112 124)⟩,⟨Z560,Z1406,(R u48 Z2224 48),Z3602⟩,⟨Z723,(R u63 Z1568 63),(R (R u48 Z2458 48) u176 176),Z3937⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4057,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z983 18),(R Z1899 u117 117),Z2871⟩,⟨⟨Z403,Z4145,Z403,Z403⟩,Z1227,Z2093,Z3177⟩,⟨Z611,(R u124 Z1438 124),(R (R Z2297 u61 61) u173 173),Z3756⟩,⟨Z780,(R (R Z1655 u95 95) u128 128),Z2594,Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4075,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1027,(R u98 Z1948 98),Z2928⟩,⟨Z455,(R u91 Z1277 91),(R u34 Z2128 34),(R u63 Z3236 63)⟩,⟨Z646,Z1500,(R u48 Z2333 48),Z3896⟩,⟨Z804,(R u98 Z1732 98),(R (R Z2645 u119 119) u123 123),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4097,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨Z539,(R u82 Z1329 82),Z2178,Z3325⟩,⟨Z668,Z1532,(R Z2378 u112 112),Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,(R (R Z2721 u61 61) u181 181),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4027 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,Z924,(R u98 Z1839 98),(R Z2804 u117 117)⟩,⟨⟨(R Z377 u136 136),Z4123,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1189,Z2056,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨(R Z588 u140 140),(R u91 Z1423 91),(R u48 Z2241 48),Z3633⟩,⟨Z752,Z1617,Z2488,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z185,Z4061,Z185,Z185⟩,(R u82 Z998 82),(R u34 Z1906 34),(R Z2884 u184 184)⟩,⟨⟨(R u1 Z424 1),Z4151,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1231 u87 87),Z2102,(R (R Z3200 u61 61) u190 190)⟩,⟨Z615,(R (R Z1469 u61 61) u157 157),(R u125 Z2308 125),Z3800⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),Z2609,Z3962⟩⟩,⟨⟨⟨Z244,Z4080,Z244,Z244⟩,Z1048,Z1958,(R (R Z2938 u61 61) u185 185)⟩,⟨Z489,(R u18 Z1297 18),(R u98 Z2148 98),(R u63 Z3244 63)⟩,⟨Z651,Z1504,(R u48 Z2343 48),Z3902⟩,⟨Z809,(R u98 Z1739 98),Z2666,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z310,Z4103,Z310,Z310⟩,(R u82 Z1113 82),(R u48 Z2013 48),(R u124 Z2992 124)⟩,⟨(R u91 Z544 91),Z1337,(R Z2195 u171 171),Z3488⟩,⟨(R Z694 u142 142),Z1539,(R u63 (R u48 Z2390 48) 63),(R Z3922 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,Z2753,(R Z4007 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z901 82),(R u34 Z1810 34),Z2767⟩,⟨⟨Z328,(R Z4109 u117 117),Z328,Z328⟩,(R u82 Z1121 82),(R u48 Z2025 48),(R u124 Z3007 124)⟩,⟨(R u91 Z550 91),(R (R u91 Z1388 91) u95 95),Z2211,Z3496⟩,⟨Z714,Z1546,(R u63 Z2399 63),Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4033 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z963 91),Z1866,(R u63 Z2817 63)⟩,⟨⟨Z388,Z4129,Z388,Z388⟩,Z1200,Z2068,(R u127 (R u125 Z3151 125) 127)⟩,⟨Z598,(R u91 Z1428 91),Z2258,Z3644⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1631 u160 160),(R u34 (R u18 Z2557 18) 34),Z3949⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4067,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1259 u27 27),Z2112,(R u125 Z3211 125)⟩,⟨Z622,(R u125 Z1482 125),(R u125 Z2321 125),Z3848⟩,⟨Z791,(R u98 (R u65 Z1692 65) 98),Z2623,Z3968⟩⟩,⟨⟨⟨Z282,Z4090,Z282,Z282⟩,Z1076,(R Z1984 u167 167),Z2947⟩,⟨(R Z507 u66 66),(R u18 Z1306 18),(R u98 Z2158 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z658,Z1515,Z2362,Z3907⟩,⟨Z820,Z1763,(R u124 Z2681 124),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4019 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z907 82),(R u34 Z1814 34),Z2793⟩,⟨⟨Z335,Z4114,Z335,Z335⟩,(R Z1153 u151 151),(R u48 Z2031 48),(R u63 Z3035 63)⟩,⟨Z556,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z720,(R u63 Z1557 63),(R u48 Z2453 48),Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),Z1882,(R u63 Z2824 63)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,Z1224,Z2083,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z605,(R u124 Z1433 124),(R Z2271 u112 112),Z3703⟩,⟨Z777,Z1649,(R u98 (R u82 Z2583 82) 98),Z3954⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4072,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,(R u98 Z1942 98),Z2912⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2117,(R u63 Z3233 63)⟩,⟨Z632,(R u125 Z1492 125),(R u48 Z2330 48),Z3866⟩,⟨(R u48 Z795 48),(R u34 Z1723 34),(R (R Z2641 u119 119) u123 123),Z3973⟩⟩,⟨⟨⟨Z289,(R Z4094 u117 117),Z289,Z289⟩,(R u18 Z1087 18),Z1997,(R u125 Z2957 125)⟩,⟨Z512,(R u82 Z1323 82),Z2166,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z664,Z1528,Z2374,(R Z3913 u117 117)⟩,⟨(R Z828 u112 112),Z1777,(R u124 Z2693 124),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4023 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),(R u98 Z1829 98),(R Z2800 u117 117)⟩,⟨⟨(R Z349 u87 87),(R Z4119 u117 117),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1184,Z2044,(R u124 Z3113 124)⟩,⟨Z565,Z1411,(R u48 Z2228 48),Z3603⟩,⟨Z724,(R u63 Z1569 63),(R (R u48 Z2459 48) u176 176),Z3939⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4058,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z985 18),(R Z1903 u117 117),(R Z2880 u184 184)⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,Z1228,Z2094,Z3197⟩,⟨Z612,(R u124 Z1439 124),(R (R Z2299 u61 61) u173 173),Z3793⟩,⟨(R u48 Z781 48),(R (R Z1656 u95 95) u128 128),Z2596,Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1032,(R u98 Z1949 98),(R (R Z2933 u61 61) u185 185)⟩,⟨Z459,Z1286,(R u34 Z2131 34),(R u63 Z3241 63)⟩,⟨Z647,Z1501,Z2339,Z3897⟩,⟨Z805,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3977⟩⟩,⟨⟨⟨Z300,Z4098,Z300,Z300⟩,(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),Z2972⟩,⟨(R u91 Z541 91),(R u82 Z1331 82),(R Z2191 u171 171),Z3327⟩,⟨Z669,Z1534,(R Z2379 u112 112),Z3918⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,(R (R Z2722 u61 61) u181 181),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4028 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,Z936,(R u98 Z1840 98),(R u63 Z2808 63)⟩,⟨⟨(R Z378 u136 136),Z4125,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1190,(R Z2058 u112 112),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨(R Z590 u140 140),(R u124 (R u91 Z1424 91) 124),(R Z2247 u60 60),Z3635⟩,⟨Z755,Z1620,Z2499,Z3945⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z999 82),(R u34 Z1910 34),Z2897⟩,⟨⟨(R u1 Z426 1),Z4152,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1232 u87 87),Z2103,(R (R Z3201 u61 61) u190 190)⟩,⟨Z616,(R (R Z1470 u61 61) u157 157),Z2309,Z3810⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1666 1) 34),Z2614,(R Z3963 u87 87)⟩⟩,⟨⟨⟨Z275,Z4081,Z275,Z275⟩,Z1057,Z1961,(R u125 Z2943 125)⟩,⟨Z491,(R u18 Z1299 18),(R u98 Z2151 98),(R u63 Z3245 63)⟩,⟨Z652,Z1507,(R u48 Z2344 48),Z3903⟩,⟨Z811,(R u98 Z1740 98),(R Z2671 u60 60),Z3985⟩⟩,⟨⟨⟨Z314,Z4104,Z314,Z314⟩,(R u82 Z1114 82),(R u48 Z2016 48),(R u124 Z2994 124)⟩,⟨Z545,(R u91 Z1369 91),(R Z2196 u171 171),Z3489⟩,⟨(R Z695 u142 142),Z1540,(R u63 (R u48 Z2392 48) 63),Z3924⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,Z2755,(R Z4008 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
