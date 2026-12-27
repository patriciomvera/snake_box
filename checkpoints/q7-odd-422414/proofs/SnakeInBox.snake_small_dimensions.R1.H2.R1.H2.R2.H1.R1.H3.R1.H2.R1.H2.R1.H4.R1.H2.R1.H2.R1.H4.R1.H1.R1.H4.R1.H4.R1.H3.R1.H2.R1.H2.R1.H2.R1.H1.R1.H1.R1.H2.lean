import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155655) (lf 132504104607917) (lf 16711885001) (lf 102265185058846)) (node (lf 12013707411) (lf 136901614297257) (lf 1117024664621465800) (lf 131953878499386)) (node (lf 846764701413228692) (lf 12953559201) (lf 136905641320629) (lf 846764701413228692)) (node (lf 6715398561535624495238) (lf 114912858300559) (lf 3293509) (lf 6715398561535624495238))) (node (node (lf 13356032135) (lf 92487031301390908245950482) (lf 6376087631) (lf 13825064995)) (node (lf 47830836371475) (lf 549471593488007194) (lf 16175177933) (lf 13825130574)) (node (lf 35736342749209) (lf 47834058006599) (lf 136905641238713) (lf 35736342749209)) (node (lf 32438747504683) (lf 132505178595529) (lf 3277179) (lf 32438747504683))) (node (node (lf 13624369291) (lf 12416622771) (lf 15436898466) (lf 102266258800686)) (node (lf 7969822186296669536392) (lf 11658630518499183001628) (lf 4722875450107926020144) (lf 126458467762266)) (node (lf 12953329817) (lf 15638077641) (lf 16376496316) (lf 12953329817)) (node (lf 15906349229) (lf 50033618214931) (lf 136349106503696) (lf 15906349229))) (node (node (lf 113810124972175) (lf 1515577) (lf 1044962122311188646) (lf 12214517814)) (node (lf 120407194820747) (lf 1581215) (lf 549502933931802674) (lf 133057014022256)) (node (lf 1482921) (lf 1679437) (lf 3195139) (lf 1482921)) (node (lf 26941189365777) (lf 1098997070630109332) (lf 10940022812) (lf 26941189365777)))) (node (node (node (lf 1335431) (lf 132503030800529) (lf 1117012018828214424) (lf 119857371365406)) (node (lf 14161240211) (lf 136902151184553) (lf 1117024664621220008) (lf 12885606464)) (node (lf 1302559) (lf 106115557105825) (lf 16712114357) (lf 1302559)) (node (lf 3288670247) (lf 936862535504150670) (lf 3318163) (lf 3288670247))) (node (node (lf 40133852274697) (lf 133603213631667) (lf 6375989279) (lf 14630469667)) (node (lf 100615582834835) (lf 12550824091) (lf 7584211051) (lf 13825294414)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 136905573990584) (lf 35736342732817)) (node (lf 58827026554891) (lf 132505178595473) (lf 10939924496) (lf 58827026554891))) (node (node (lf 774704907479523466) (lf 16443187381) (lf 893029) (lf 11677646894)) (node (lf 32437673631771) (lf 12685107357) (lf 132507057660081) (lf 136354072559706)) (node (lf 352291) (lf 1663051) (lf 1056891) (lf 352291)) (node (lf 61026184060967) (lf 119860996235410) (lf 100065759117336) (lf 61026184060967))) (node (node (lf 113810124955783) (lf 35737953558553) (lf 1908841) (lf 12214681654)) (node (lf 6862900449933387776138) (lf 1499311) (lf 134706483585203) (lf 6862900449933387776138)) (node (lf 30239724216359) (lf 13758980237) (lf 3178789) (lf 30239724216359)) (node (lf 62125695688745) (lf 423386749323591702) (lf 105563585773596) (lf 62125695688745)))) (node (node (node (lf 89070240874630) (lf 8855301943827497320592) (lf 4501428942383386017818) (lf 133051511095326)) (node (lf 46731190542357) (lf 9150449853405433594024) (lf 67627146567755) (lf 131954281152576)) (node (lf 10805829775) (lf 680003) (lf 66528305946681) (lf 10805829775)) (node (lf 12416524455) (lf 1712209) (lf 3211625) (lf 12416524455))) (node (node (lf 110512261243017) (lf 8929061901273753084066) (lf 1704096) (lf 1335402)) (node (lf 100615985488007) (lf 35738222026797) (lf 7449960551) (lf 14630469718)) (node (lf 10805829785) (lf 127007486173319) (lf 8255332443) (lf 10805829785)) (node (lf 1417261) (lf 16174948553) (lf 105562780467216) (lf 1417261))) (node (node (lf 25840603766799) (lf 30790016974886) (lf 495453140528414790) (lf 11677810734)) (node (lf 50029859659795) (lf 12953559213) (lf 132506722107568) (lf 16643981413)) (node (lf 1400995) (lf 50033081278475) (lf 1007711) (lf 1400995)) (node (lf 495422350444249102) (lf 7852433491) (lf 10201251864) (lf 495422350444249102))) (node (node (lf 26939175837705) (lf 35737953542169) (lf 132506789404873) (lf 105565599039546)) (node (lf 1286173) (lf 1581121) (lf 134156727763122) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 1062963875027697804) (lf 3326245) (lf 88859811084653856798556166)) (node (lf 35737416605713) (lf 66526426882133) (lf 126454307012636) (lf 35737416605713)))) (node (node (node (lf 11208351879) (lf 63225610018867) (lf 14698496154) (lf 12214255651)) (node (lf 1237015) (lf 67624059232299) (lf 4501501009324950503466) (lf 704579)) (node (lf 18144022470681) (lf 1745097) (lf 576527280542384184) (lf 18144022470681)) (node (lf 15637881001) (lf 14027448525) (lf 3342709) (lf 15637881001))) (node (node (lf 13624254603) (lf 4094074931) (lf 63229100089443) (lf 16241680498)) (node (lf 119307817394327) (lf 35738221977629) (lf 7449927727) (lf 16107044950)) (node (lf 10805813401) (lf 14027399367) (lf 8255135803) (lf 10805813401)) (node (lf 12685025453) (lf 8855378520966094717072) (lf 126453501706256) (lf 12685025453))) (node (node (lf 25840603750407) (lf 12416639155) (lf 128108608413863) (lf 102266795671606)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 67627817787443) (lf 136354877866086)) (node (lf 1384611) (lf 120410282221707) (lf 8658034753) (lf 1384611)) (node (lf 11745419407) (lf 16443416787) (lf 131951596797976) (lf 11745419407))) (node (node (lf 1204243) (lf 136901614297269) (lf 136905372803273) (lf 119859250413626)) (node (lf 103914654638235) (lf 576496490458251296) (lf 13724904574675183108148) (lf 103914654638235)) (node (lf 127005875314855) (lf 4058707078566841499662) (lf 3277117) (lf 127005875314855)) (node (lf 97318524493969) (lf 66526426882073) (lf 136349911810076) (lf 97318524493969))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030833297) (lf 14564270233) (lf 105563719991326)) (node (lf 14161191059) (lf 136901614297241) (lf 1117024664621465768) (lf 133053390143546)) (node (lf 846764701413228684) (lf 12953526433) (lf 16443662549) (lf 846764701413228684)) (node (lf 8486322021408760414342) (lf 114912858267791) (lf 3342661) (lf 8486322021408760414342))) (node (node (lf 7305658333200028598407) (lf 92487031319405306755432466) (lf 6376087583) (lf 13825761358)) (node (lf 47830836371463) (lf 12685107379) (lf 16175177901) (lf 119860592590926)) (node (lf 35736342749201) (lf 56630687948871) (lf 136904835801273) (lf 35736342749201)) (node (lf 58827026571307) (lf 114912858284177) (lf 83572547584016) (lf 58827026571307))) (node (node (lf 13624500363) (lf 12685058227) (lf 16242204834) (lf 105564793733166)) (node (lf 7969822190145161576584) (lf 12953559227) (lf 4722875450107657584688) (lf 14630600794)) (node (lf 12953329809) (lf 15638143177) (lf 1999036) (lf 12953329809)) (node (lf 15906218125) (lf 133605361361107) (lf 85772107743256) (lf 15906218125))) (node (node (lf 113811198713999) (lf 35737953558581) (lf 1044962122311188646) (lf 119858981978166)) (node (lf 120409073901723) (lf 1532087) (lf 549502383035138098) (lf 136355548954736)) (node (lf 1482925) (lf 7315497035) (lf 3285391) (lf 1482925)) (node (lf 62125695688749) (lf 48934106587207) (lf 95667980976156) (lf 62125695688749)))) (node (node (node (lf 1204363) (lf 132504104607889) (lf 1794139) (lf 126454441230366)) (node (lf 14161436819) (lf 136902151184537) (lf 67627280851019) (lf 119859653066816)) (node (lf 88521357615247) (lf 869298094524989600) (lf 16443416757) (lf 88521357615247)) (node (lf 3825606697) (lf 114363102478478) (lf 3162467) (lf 3825606697))) (node (node (lf 92918464454791) (lf 133602945163411) (lf 14564335777) (lf 14631067738)) (node (lf 87421443301511) (lf 846779546229620890) (lf 7584211047) (lf 131955220676686)) (node (lf 35736342700049) (lf 127007486189767) (lf 136904768684216) (lf 35736342700049)) (node (lf 102815948431499) (lf 16174948557) (lf 95667175669776) (lf 102815948431499))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 958565) (lf 119858445107246)) (node (lf 50029859676187) (lf 106115557138589) (lf 132506990739664) (lf 868453)) (node (lf 417827) (lf 50033081294923) (lf 1056879) (lf 417827)) (node (lf 25841409253391) (lf 133055135768722) (lf 102264782405656) (lf 25841409253391))) (node (node (lf 113811198697607) (lf 66524816023607) (lf 66528037642343) (lf 131953610063926)) (node (lf 8043618172539944263826) (lf 1499295) (lf 133605898215603) (lf 8043618172539944263826)) (node (lf 30239724199943) (lf 15906513101) (lf 3195173) (lf 30239724199943)) (node (lf 35737416622097) (lf 423386749323493398) (lf 113260167282716) (lf 35737416622097)))) (node (node (node (lf 9597689991) (lf 8855301943827497287824) (lf 120410684874907) (lf 136350046027806)) (node (lf 810733705035423890) (lf 1531963) (lf 67627146371115) (lf 133053792796736)) (node (lf 10671579287) (lf 811075) (lf 70926620893241) (lf 10671579287)) (node (lf 15637749927) (lf 62127843434513) (lf 3342701) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 8929043885775664726162) (lf 14497218720) (lf 16107044899)) (node (lf 819738705199775878) (lf 35738222026781) (lf 7449960527) (lf 827478)) (node (lf 10805829777) (lf 113263121064070) (lf 8255332411) (lf 10805829777)) (node (lf 4094009387) (lf 14027399313) (lf 113259361976336) (lf 4094009387))) (node (node (lf 43432789811215) (lf 30790016974870) (lf 495453140528185382) (lf 131953073193006)) (node (lf 32437673615371) (lf 12953559197) (lf 1085497268139327664) (lf 15435907174)) (node (lf 1466531) (lf 58829174300683) (lf 909407) (lf 1466531)) (node (lf 495421800352890894) (lf 5704933397) (lf 119856968712216) (lf 495421800352890894))) (node (node (lf 2951695242168969052168) (lf 35737953443865) (lf 132506789404841) (lf 12482797626)) (node (lf 2213753419977885646860) (lf 292766964886405152) (lf 1099011914909499570) (lf 2213753419977885646860)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 3211559) (lf 88859811120682653817520134)) (node (lf 35737416572945) (lf 48934106603545) (lf 10469851164) (lf 35737416572945)))) (node (node (node (lf 13355835527) (lf 32439284424723) (lf 51133398229021) (lf 12215148598)) (node (lf 30238650343447) (lf 549472143847866410) (lf 4501501008774590709802) (lf 868419)) (node (lf 18144022470673) (lf 1745101) (lf 576527280542253112) (lf 18144022470673)) (node (lf 15637749897) (lf 132505178595533) (lf 3252619) (lf 15637749897))) (node (node (lf 10403045515) (lf 7852171315) (lf 106993846205060452603936802) (lf 16643981347)) (node (lf 101715631349909) (lf 35738221912093) (lf 7449731119) (lf 16241279062)) (node (lf 10805813393) (lf 14564270279) (lf 13946292525157864652858) (lf 10805813393)) (node (lf 11879686285) (lf 1728595) (lf 9664544784) (lf 11879686285))) (node (node (lf 43433863667727) (lf 12416639143) (lf 127008828350631) (lf 105565330604086)) (node (lf 120407060603019) (lf 1581243) (lf 64329148424243) (lf 16107044970)) (node (lf 1417379) (lf 120410416439435) (lf 8657969217) (lf 1417379)) (node (lf 792729753094504590) (lf 16443449557) (lf 133051108442136) (lf 792729753094504590))) (node (node (lf 5570453523) (lf 106115288719513) (lf 136905372803241) (lf 12483076154)) (node (lf 103914386186389) (lf 576496490189815840) (lf 13724918087123332661300) (lf 103914386186389)) (node (lf 127004935774343) (lf 4058707078566841466894) (lf 3178821) (lf 127004935774343)) (node (lf 132503030849705) (lf 16711885013) (lf 10940039198) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 106114751733905) (lf 16711884953) (lf 113260301500446)) (node (lf 14161207443) (lf 136902151184565) (lf 1080992019110232232) (lf 136351925076026)) (node (lf 846763051944411276) (lf 12953460897) (lf 16443662517) (lf 846763051944411276)) (node (lf 8486322024707295297670) (lf 113813078204559) (lf 3293511) (lf 8486322024707295297670))) (node (node (lf 13745036271623) (lf 133602945179827) (lf 6376054863) (lf 704547)) (node (lf 47832447049751) (lf 12685107355) (lf 15906480301) (lf 13825253454)) (node (lf 18143888220177) (lf 47834057990151) (lf 136905574121688) (lf 18143888220177)) (node (lf 32438747488267) (lf 16174948559) (lf 85771570872336) (lf 32438747488267))) (node (node (lf 42333143965709) (lf 16443154611) (lf 827491) (lf 11677491246)) (node (lf 1269787) (lf 12685107381) (lf 132507057856721) (lf 131956025983066)) (node (lf 7084274890716363292816) (lf 14564270217) (lf 1933500) (lf 7084274890716363292816)) (node (lf 1433647) (lf 120410819158163) (lf 86871619387416) (lf 1433647))) (node (node (lf 113810124955787) (lf 31339772813337) (lf 127558852591782) (lf 12214640694)) (node (lf 120409073868947) (lf 1532079) (lf 134706483716307) (lf 136355683172466)) (node (lf 98967590600866) (lf 14027432139) (lf 3293443) (lf 98967590600866)) (node (lf 35737416622121) (lf 52232641470487) (lf 100066027552796) (lf 35737416622121)))) (node (node (node (lf 1335435) (lf 7084346957107568115856) (lf 3468402267056396386330) (lf 10604068894)) (node (lf 15944596496403) (lf 136901614182553) (lf 67627280850987) (lf 126456722931776)) (node (lf 10805829787) (lf 581699) (lf 1117027414004367540) (lf 10805829787)) (node (lf 7046832169) (lf 114363102445710) (lf 3260771) (lf 7046832169))) (node (node (lf 92919001325703) (lf 133603213598867) (lf 1769680) (lf 15436374118)) (node (lf 100615582834823) (lf 1548349) (lf 7584211023) (lf 133054732320846)) (node (lf 10805829789) (lf 113812943986823) (lf 1121530463204868280) (lf 10805829789)) (node (lf 783720904639398026) (lf 14027432081) (lf 100065222246416) (lf 783720904639398026))) (node (node (lf 918828892453707914) (lf 1499191) (lf 1892455) (lf 11677769774)) (node (lf 50031738724379) (lf 12953559221) (lf 132506990739632) (lf 16107044965)) (node (lf 811043) (lf 58829040082955) (lf 1056863) (lf 811043)) (node (lf 495422350444281894) (lf 1744981) (lf 105563317338136) (lf 495422350444281894))) (node (node (lf 113811198828687) (lf 31339772715033) (lf 108807456308923179341512744) (lf 133053121708086)) (node (lf 8043618172539944263818) (lf 1433759) (lf 134156727894226) (lf 8043618172539944263818)) (node (lf 56628540203047) (lf 14027432077) (lf 3260709) (lf 56628540203047)) (node (lf 62126769446959) (lf 423386199232135190) (lf 10469687324) (lf 62126769446959)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 14698561738) (lf 11677319203)) (node (lf 954862087250813074) (lf 33539064487979) (lf 4501501009324950700106) (lf 136352327729216)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 66527500640313) (lf 720663361889681550)) (node (lf 12416589993) (lf 62127843418129) (lf 3285391) (lf 12416589993))) (node (node (lf 900812294652559497) (lf 8929061900174174208146) (lf 14497218720) (lf 16107462768)) (node (lf 3246879176145877778452) (lf 33539064504349) (lf 7449960495) (lf 15435874390)) (node (lf 12953329823) (lf 126457260597382) (lf 8255266907) (lf 12953329823)) (node (lf 4094042157) (lf 132505178546321) (lf 9664380944) (lf 4094042157))) (node (node (lf 43433863553039) (lf 30790016876566) (lf 495452590436827174) (lf 133052584837166)) (node (lf 50031738740763) (lf 12685058205) (lf 1990771) (lf 131956831289446)) (node (lf 1859747) (lf 120410416455883) (lf 70376932360286) (lf 1859747)) (node (lf 11879702695) (lf 7852466261) (lf 126454038577176) (lf 11879702695))) (node (node (lf 97317584773263) (lf 66524816023577) (lf 136904835915977) (lf 113262180548666)) (node (lf 3394471143134332141588) (lf 576496490458316848) (lf 133605831098546) (lf 3394471143134332141588)) (node (lf 127005338443943) (lf 61028197556295) (lf 3162419) (lf 127005338443943)) (node (lf 62126769446929) (lf 66526426882121) (lf 131951865233436) (lf 62126769446929)))) (node (node (node (lf 11208417415) (lf 63225878470707) (lf 1567303803253391388) (lf 12483584058)) (node (lf 47830836387863) (lf 549472143847866394) (lf 1941613) (lf 16107044931)) (node (lf 35736342749213) (lf 14228750536) (lf 576527279736946744) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 114912858316945) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 4094107701) (lf 106994141352965631956762658) (lf 16644333688)) (node (lf 119309428007061) (lf 11658630518499585720364) (lf 1974385) (lf 16643981398)) (node (lf 12953329821) (lf 15638012103) (lf 16443613373) (lf 12953329821)) (node (lf 15906250925) (lf 50033618231379) (lf 131951059927056) (lf 15906250925))) (node (node (lf 113809185431691) (lf 12282388647) (lf 127558852821190) (lf 12214362166)) (node (lf 120409073885339) (lf 1581239) (lf 549502933931933778) (lf 16241279082)) (node (lf 1482915) (lf 113263389532298) (lf 3162371) (lf 1482915)) (node (lf 1450033) (lf 14564368533) (lf 136349643374616) (lf 1450033))) (node (node (lf 3025491222364862709779) (lf 136902151184567) (lf 132506789159081) (lf 126456320278586)) (node (lf 103914654638229) (lf 12953559225) (lf 16712114419) (lf 103914654638229)) (node (lf 127005875364007) (lf 4058707078016750108686) (lf 3227973) (lf 127005875364007)) (node (lf 132503030849681) (lf 14564368537) (lf 95668115193886) (lf 132503030849681))))) (node (node (node (node (lf 1204359) (lf 132504104607913) (lf 136903761928345) (lf 10603905054)) (node (lf 12013756563) (lf 136901614280857) (lf 1117020816129196200) (lf 113262583201856)) (node (lf 846764701413179532) (lf 106115557171361) (lf 16712114389) (lf 846764701413179532)) (node (lf 1384489) (lf 114363102478534) (lf 3244381) (lf 1384489))) (node (node (lf 22541666230281) (lf 133602810945683) (lf 6376054815) (lf 1335382)) (node (lf 87421443301523) (lf 103916399648923) (lf 131957301805228) (lf 126457662455886)) (node (lf 35736342732825) (lf 56630687883271) (lf 136905574121656) (lf 35736342732825)) (node (lf 58827831894059) (lf 14027448465) (lf 86871082516496) (lf 58827831894059))) (node (node (lf 112711552966797) (lf 12685090997) (lf 860261) (lf 113261375242286)) (node (lf 17044376608787) (lf 12685107373) (lf 132507057856689) (lf 133055537627226)) (node (lf 319523) (lf 8560262142083443769480) (lf 16376496316) (lf 319523)) (node (lf 61026184060971) (lf 133605361344659) (lf 95667712540696) (lf 61026184060971))) (node (node (lf 113811198697611) (lf 35737953558569) (lf 127008761233574) (lf 126456051843126)) (node (lf 120409073868939) (lf 1532063) (lf 134706483716275) (lf 120409073868939)) (node (lf 1368103) (lf 15906480331) (lf 3350935) (lf 1368103)) (node (lf 26941189333009) (lf 423386749323591750) (lf 102265050841116) (lf 26941189333009)))) (node (node (node (lf 1335443) (lf 8855234388183685070992) (lf 4501428942933745877018) (lf 131951999451166)) (node (lf 29139004497941) (lf 7084382990303170461848) (lf 61030076604459) (lf 12885770304)) (node (lf 10805829783) (lf 614467) (lf 2039929) (lf 10805829783)) (node (lf 11879653543) (lf 113813011087502) (lf 3342691) (lf 11879653543))) (node (node (lf 110511187370119) (lf 6863008549520194945170) (lf 1769632) (lf 868387)) (node (lf 100615985488019) (lf 35738222026805) (lf 7584210991) (lf 136353267253326)) (node (lf 88521357598865) (lf 127007083520135) (lf 8255332459) (lf 88521357598865)) (node (lf 837764100167843978) (lf 132505178579089) (lf 102264245534736) (lf 837764100167843978))) (node (node (lf 1171471) (lf 31339772796967) (lf 57731273252903) (lf 126455514972206)) (node (lf 32437673615379) (lf 106115557073053) (lf 132506990543024) (lf 16241279077)) (node (lf 1368227) (lf 58829979639883) (lf 1007727) (lf 1368227)) (node (lf 495422350444281870) (lf 6241820755) (lf 113259898847256) (lf 495422350444281870))) (node (node (lf 6420178585566483398790) (lf 66524279136281) (lf 136905372803303) (lf 136351656640566)) (node (lf 8043618172539877081226) (lf 864793395251757214) (lf 134156727894194) (lf 8043618172539877081226)) (node (lf 56628540137479) (lf 15906480269) (lf 3309861) (lf 56628540137479)) (node (lf 62125695688721) (lf 1777753) (lf 119857237147676) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 32439284441139) (lf 14698561690) (lf 11678277678)) (node (lf 954862087519248530) (lf 67624059232307) (lf 4501501009324950700074) (lf 13825065027)) (node (lf 1318945) (lf 1679561) (lf 576527280542384216) (lf 1318945)) (node (lf 15637815465) (lf 62127843385361) (lf 3277173) (lf 15637815465))) (node (node (lf 2730307288387953983499) (lf 8929061901273685835922) (lf 1859683) (lf 16241279011)) (node (lf 3246879176145877778440) (lf 33539064438813) (lf 7449927759) (lf 868438)) (node (lf 88521223381137) (lf 7047159881) (lf 8255266875) (lf 88521223381137)) (node (lf 15906218155) (lf 16174948497) (lf 119856431841296) (lf 15906218155))) (node (node (lf 25840603750411) (lf 30239925518358) (lf 128108608643239) (lf 136351119769646)) (node (lf 120407194837147) (lf 12684992669) (lf 67627817787475) (lf 133056342933606)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 8658034801) (lf 10773348927599370633250)) (node (lf 11879702671) (lf 14564368595) (lf 10201415704) (lf 11879702671))) (node (node (lf 7674638247921714299016) (lf 101717107974297) (lf 136904835915945) (lf 12482953274)) (node (lf 88521223397525) (lf 576496490458316832) (lf 2007157) (lf 88521223397525)) (node (lf 100616656707719) (lf 4058707078566841499718) (lf 3277107) (lf 100616656707719)) (node (lf 132503030849709) (lf 48934106505241) (lf 133051376877596) (lf 132503030849709)))) (node (node (node (lf 13355901063) (lf 63225610002451) (lf 6376087639) (lf 12886237248)) (node (lf 47832447000599) (lf 549472143847800858) (lf 13429734148748914294828) (lf 16241279043)) (node (lf 18144022437905) (lf 1630279) (lf 136905641238745) (lf 18144022437905)) (node (lf 1400875) (lf 14027448521) (lf 3219847) (lf 1400875))) (node (node (lf 13624270987) (lf 7852236853) (lf 106994141370980030466244642) (lf 100067235512366)) (node (lf 6789122479188201341064) (lf 11658617006051033448476) (lf 4722875450107926216784) (lf 14630559834)) (node (lf 10805780625) (lf 14564335817) (lf 1999084) (lf 10805780625)) (node (lf 12684992653) (lf 63228026216531) (lf 133050571571216) (lf 12684992653))) (node (node (lf 113809185431687) (lf 828762948696850582) (lf 127558852821158) (lf 113261912113206)) (node (lf 120407194820755) (lf 1581231) (lf 549502933931933746) (lf 16643981418)) (node (lf 1417385) (lf 119860459298954) (lf 3187075) (lf 1417385)) (node (lf 35737416622125) (lf 16443416725) (lf 86871887822876) (lf 35737416622125))) (node (node (lf 10403094675) (lf 101717107875993) (lf 136904835670185) (lf 12483117114)) (node (lf 720662262378037388) (lf 12953559217) (lf 136905641320661) (lf 720662262378037388)) (node (lf 127005875298439) (lf 114912858300615) (lf 3260741) (lf 127005875298439)) (node (lf 106114751766673) (lf 136903762026649) (lf 100066161770526) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9e0f781f50c85 0x1b9c2d581ed0b61 0x12ac25686a68dcf 0x1bae19f831c8dd3) (w 0x73a376c6e70985 0x7ac17d46ef80a2 0x1bce15982f88de3 0x1bd6031839d0715)) (q (w 0x145a37bc1f505f5 0x9d417d46f988d6 0x1bf629c85548df7 0x122237fc26b04a1) (w 0xd9437547018326 0xc72381c38d0dd7 0xbea1cec39d0746 0xacc2fa470583da))) (q (q (w 0x441e3835e8e0f 0x14d429b86788e13 0x12a425886d48e17 0x1c0e381838e8e1b) (w 0x73a376c46b0dd9 0x17f4300870f834e 0x54c11680108e23 0x15d62ce8574845b)) (q (w 0x8860ab82210ad2 0x1baa389c241045d 0x105c217843107ae 0x13f427847158832) (w 0xb8416f85fc8e2f 0x1c6e31380108e33 0x182238ec27f017d 0x18ac008471f883e)))) (q (q (q (w 0x1c8630f80108c57 0x160a30ec61d0021 0x160e2b883150ace 0xc74391c3990861) (w 0x1c96217840307fa 0x1ac2393c3550831 0x3aa394c421084a 0xc72075c0ed0016)) (q (w 0x1cae34380ed8732 0x1cb630284270d41 0x1cbe30184270d11 0x1cb421484250c0d) (w 0x37c07080108e5b 0x10c437584148e63 0x186e30d80108e67 0x1a24330826b0d79))) (q (q (w 0x88c2b185768e6b 0x189c0b245638ada 0x55c2b385708c4f 0x15c61ad84188acf) (w 0x1c8239bc4fd0a51 0x1284265473980ca 0x1ce639c86868e77 0x13ba229c51508a5)) (q (w 0x1564309473d89fa 0xeac216473f8c06 0x1d062838479063a 0x1af23a1c5290a56) (w 0x13f429247458ab2 0x155c2ad86948e8f 0x1d2e25084ce8e93 0x5d43a6c47308c9))))) (q (q (q (q (w 0x1d461bd86468e9f 0x1d4e2fe84270c91 0xe341c3803f00dd 0x19fc29c86c28eab) (w 0x1c7c303470b8e16 0x109c21186b08e3f 0xd6c20a471f8e3e 0x183c254860c8eaf)) (q (w 0x1814259860c8eb3 0x184c21386bc8eb7 0x185e30b80108ebb 0x1832311c6230021) (w 0x13423afc6110872 0x121a3b0c18f0326 0x1d8e26784cd0682 0x1d9625884ab0db5))) (q (q (w 0x1d9e19f834309a1 0x1da636d84b50ca5 0x1da425784a90ca1 0x1dae198838c8ed3) (w 0x1bc23b6c1a7053d 0xfe428d476f8a9a 0x1dce10e829c8ee3 0x1dd6331816d0d81)) (q (w 0x1dde2a8821d09bd 0x15a43bcc59d0ab9 0x6a43bdc1570006 0xf94129477d8346) (w 0x25a1f2c55109c2 0x9ac347477f87ba 0x157400147818dbe 0xce419a455d8abe)))) (q (q (q (w 0x2c405780108abf 0x2c610e829a815f 0x157e1c7855f0715 0x94a3c1c1dd05f1) (w 0xab417b4785842a 0x1e260b382548f0f 0x17723c5c1dd05f5 0x195a3c6c26904d6)) (q (w 0x190a3c7c685034e 0x105a3c8c63f04d6 0x5b412a479381c6 0x1e5e137851a8f2b) (w 0xa823ccc3a10639 0x5b40e9479b843a 0x1e7e13582fa8f3b 0xbda3d0c4f70a7d))) (q (q (w 0x1e962a687a38566 0x150a3d3c21d04a1 0x180a3d4c4f7055a 0x127426047ab84d6) (w 0x1ebe0f781ce8f5b 0x14323d8c5530f39 0x5b40e847b387b6 0x1ede04d82528f6b)) (q (w 0x87412947b984de 0x1e823dec26f0f77 0x150a3dfc4dd093a 0x39420b47c189ee) (w 0x1514125853e8f87 0x1f1e24e853e8f8b 0xe323e4c3d90795 0x132425347cb8742)))))) (q (q (q (q (q (w 0x2ac05380108f9b 0x1f3e23884ca814f 0x1f462a985510935 0x13423e9c2ad05f1) (w 0x13dc28d47d583ba 0x1f661d2842c8faf 0x1f6e034806d0c2d 0x1bda3eec4690a39)) (q (w 0x1b432147df8a9a 0x7ac2de47e18e5e 0x7140f687e38ca6 0x1f8e37387e28fcb) (w 0x106404480e10e41 0x1a2c39787e7882a 0x7323f4c689083e 0x1a41c747eb834e))) (q (q (w 0x1094343872f0fd2 0x1cc420c47e98d12 0x107c345872f0042 0x1fa630f87e90d12) (w 0x1a523f5c6e70fd5 0x1fac34847ed84de 0x19c432183a7074a 0x8417382ed071a)) (q (w 0x1a3c39781670aa6 0x1fae34484250d0e 0x110c18e832b08b9 0x441aa8709078a) (w 0x6140c9841706b6 0x1cc417582ed0302 0x1fa4397861f0fd6 0x107c34584250d0e)))) (q (q (q (w 0x10dc3e847098d12 0x19c40c981a708ba 0xbac17381850302 0x1b403487e1070a) (w 0x1a1c397861f0e12 0xd243478689084a 0xe7c39541858fd2 0xec1c543858d0e)) (q (w 0xe2a395c4190e13 0x1a439c406d80da 0xb642a247398d0e 0xd40af8161094e) (w 0xe34011839f074a 0x65c2434035830a 0x1262243c4cb099e 0x43439747d1893a))) (q (q (w 0xf6c18e47e18862 0x1f861bf87e08fd3 0x1fae1ed83450639 0xd242a985510fa1) (w 0xf6c21747ef8d1e 0x14fc3978385021a 0x1041b2835d06e6 0x8c398872e8fe3)) (q (w 0x61430f835f0fd6 0x107c34441858082 0x61429f47318d16 0x1a1c1aa87f1085a) (w 0x6163988689084a 0x1f8602087e106b9 0xd54075810d0861 0x109434440eb86ca))))) (q (q (q (q (w 0x3ac3f8c6870fd7 0x3ae3f781850fc2 0x69c32182ed0e5d 0x3ae338868f01d6) (w 0x10c20c2c0d70e5d 0xd9430187e1825a 0x614345835f0846 0x38c39741858082)) (q (w 0x108c17386028fdf 0x61407587ef0d16 0x6161d284ce81d7 0x423f7c4010639) (w 0xdfc1c28035078a 0x4c420b835b0c3e 0x454173812d0266 0x1cbc3f5868706aa))) (q (q (w 0xcec18e403581d6 0xd41c6842d07ae 0x1a1c0758355082e 0x1cba01ac7310fd6) (w 0xd41c084310222 0xf1439c40358fe2 0x1a1c1c3838f070a 0x1cbc212841501d7)) (q (w 0x45639880350d12 0x10521e2c24305b1 0xec39087318112 0x45401a838b0036) (w 0x1a2c20c87f10d16 0x4441c54115806a 0x108434380350862 0x45608a84230c06)))) (q (q (q (w 0x846109815f0421 0x10541eb810d085d 0x1a2420f868b0832 0x1fac08a8035070a) (w 0x87427040358e5e 0x84e3df8494822b 0xa3a087c10f085d 0x66424247bf8482)) (q (w 0x1252242c5250a52 0x44c39747eb886e 0x107c3458417006a 0xf5c08741138d12) (w 0x7c39c838d070a 0x29c08980850166 0x1094343835b015e 0x187c344841f0d16))) (q (q (w 0x3aa053c0350e5e 0x1a2c3f38415003e 0x1a24212841f014e 0x3b201ac0350e5e) (w 0x154c38740a7873e 0x2ce1d28386815f 0xc5400187790af5 0x234014802501d7)) (q (w 0x49405a80b70122 0x85c10d877a804b 0x43e0ac80108123 0x10ba089c3b10639) (w 0x56618b831b0812 0x1ca4351841f0d41 0x15ee2c18156870b 0x160e218833f085d))))))) (q (q (q (q (q (q (w 0x14fa30fc2ad0a89 0x109435b472987b6 0x10942d9472f8d52 0x109432447398b6a) (w 0x109435547798c8e 0x107c325477b8d72 0x107c2e947e78c92 0xcec19947f18ba2)) (q (w 0x1fd61e184168fe7 0x14a23fbc54905ed 0x16b23fcc5250332 0x55a3fdc63f00a2) (w 0x158e11d84d90ac6 0x129a3fec55107d1 0x14fc1b387ff8382 0xa9c07448018a86))) (q (q (w 0xeb42184803810e 0xd4407548058286 0xce423248078696 0x32414f48098682) (w 0x150c0e0853e9017 0x1054020835c901b 0x13a4286480f882e 0x156417b4811848a)) (q (w 0x10bc09d83b89027 0x205618d8319085a 0x145a40bc55b0aa9 0x81c266481989ee) (w 0x207623784d09037 0x3ae1e083bd01d5 0xef620183fd0639 0x207e0ee846909a1)))) (q (q (q (w 0x208613a82fb0a3a 0x44a3f7c3fb0fdd 0x643aa41138756 0x1043844823871a) (w 0x209625d85548e13 0x13b2413c0a507d5 0x1be432948298a06 0x20ae23584508df3)) (q (w 0x1492416c1410e49 0x10842aa482f898a 0x20ce37e86409063 0x16ac2fe80530ea1) (w 0x10b409f81310722 0x193a3a8c647085e 0xc8c1bb46f98df2 0x1d463a885c6906b))) (q (q (w 0x20de1c5801b070d 0x20ce2a182a31065 0x20da3cbc3f90f2d 0xfe43a84839874a) (w 0x20dc19a475187de 0x2741f5483b870e 0x20fe1ec8484907b 0x191c420c32307cd)) (q (w 0x21161b5842c9087 0x20fe18e87ef107d 0x11dc22f81910a55 0x11dc0bc845e908f) (w 0x15f62be83149093 0x117422f80210665 0x213619884669097 0x1c0622e870108cd))))) (q (q (q (q (w 0xe32427c46f0a49 0x5042e348518032 0x214e31f879104de 0xc5242ac4fd0a7d) (w 0x4d421745818b02 0x216609382f690af 0x216e23585570a2d 0x121a42ec79105ed)) (q (w 0x14c1bc485f8756 0x218e029837a90c3 0x190a432c0a504a5 0x49c3d2485d90ba) (w 0x219e281853e8f4b 0x132a434c0a50c7d 0xfbc37c486b88de 0x21be13a881290db))) (q (q (w 0xbea438c0cb081d 0x155c32b487384d2 0x14c2d5487590aa 0x11060aa844090ef) (w 0x60211ac1530469 0x5542214181829e 0x8ce0a982328887 0x6b20d7c151035d)) (q (w 0x53c0c1415182a2 0x6b60a982368307 0x8ba118c1530461 0x54c389422f82a6) (w 0x1c4e17887e2846f 0x11b23edc0650fb5 0x112c27c446d888e 0x13ee22584fa89f3)))) (q (q (q (w 0x127a111c14b0445 0x51c0b9449f8892 0x5c60a3817082e7 0x10f2194c30d0651) (w 0x53421d443d829a 0x5360a6843e8877 0x158a110c14b0441 0x12ac376443f8896)) (q (w 0x1bb60a4877c8ac7 0x3aa187c30f100d 0x10a443140eb8622 0x15962b280028623) (w 0x55a001c5610005 0x15ac0ab45618ad2 0x15ae2b681568ad3 0xc520abc56f02ad))) (q (q (w 0x168429d43158afe 0x15b62ce858a8a77 0x15a2001c59f0005 0x166c2be45698b3e) (w 0x15f62ca858c8adf 0xc522b5c5950ad5 0x16242c243158b2a 0x15962c485648aff)) (q (w 0x422c0c5890b01 0x574008414f829e 0x5560aa801082bb 0x420a9c1530021) (w 0x17ec008415b82b6 0x162631680108b0b 0x422c5c6390021 0x1784008458d8c6a)))))) (q (q (q (q (q (w 0x166e31e80108b2b 0x422cec6310021 0x240b240118b52 0x3600681648013) (w 0x10f2007c00f02c9 0xc4c21d41658626 0x536189814c8877 0x10ea0b2c44502c9)) (q (w 0x11140a64313888a 0x10ee1ec8810829b 0x10fa21ec36b0f99 0x155c2b1443f8296) (w 0x158e2138826888b 0x167e1fa83f10b01 0xf222d0c4e50a7d 0xd3c41a45a98116))) (q (q (w 0x11ac3e384be8bc3 0x178225fc6510962 0x12fc32b45e18962 0x191a25fc653107e) (w 0x17861c883a50bc2 0x140c2fdc44109d9 0x178425f462d863a 0xc7432483d90ca2)) (q (w 0x150a25fc3910c9e 0x156432186318602 0x195c2f0883e8c6b 0x10b421784bf0c6a) (w 0xf5c328864b0c9e 0x18b43f3864907b2 0xf0c41444bf863a 0x110418e84bf0bc3)))) (q (q (q (w 0x340048152897f 0x18e625885548c5b 0x155231ec2750f45 0x16a4277477d8a6a) (w 0x12fc18d84410b53 0x128429f45fb8bf6 0xe6441886468f9b 0x12fc32784b1085a)) (q (w 0x1be23f1c6510a6a 0x128424346f98756 0x12fc37c886d100f 0x1f8c1f7865709ee) (w 0x17ec27e864b0bf6 0x1f8e429851a8df3 0x1042408c0d50539 0x128442f4827869e))) (q (q (w 0x13f432b85570ca6 0x17ee25f85fb0df2 0x4c4321886f0b8d 0xa9c07c80e9026a) (w 0x21c32b8545055a 0x10c427e811709ea 0x10541ac836706ca 0x1be6220841709da)) (q (w 0x1062418c3590831 0xfa241ac3650552 0x4c42fe883f814a 0x10c421683ef0812) (w 0xc6c114863f106a 0x17ec32483bb097e 0xc8c3a8885a906b 0xeac1cc86530c8e))))) (q (q (q (q (w 0x1d46328864f0962 0x10b41f782e30fc5 0x13bc27b87510862 0x1be43248441106a) (w 0x1d4632b85fb097e 0x1d4c3bc80e30e4d 0x1d462fd84bf0ea2 0x14dc31cc6390c9d)) (q (w 0x1d4632887510c82 0x10c421681310811 0x1d443a987790732 0x17f23a8c4bf0636) (w 0x191c191810d0622 0xd941cc85ab0832 0x10bc2168391075a 0x20d6328864f0962))) (q (q (w 0xe22421c3991085 0x191c2fe83550fb6 0xfa418f8323013a 0x210e421838987ce) (w 0xe6442dc3551075 0x10142e388430ef2 0x19243a8883507de 0x193c37c83bb078e)) (q (w 0x102237cc4bf0bf6 0x10c421687518282 0x155c32186530756 0x12fc18d86570ab2) (w 0x21d432948358df2 0x13b2421c36b0756 0xf1c1c4485f89fa 0x19242e3885f0776)))) (q (q (q (w 0x210c21683ef080a 0x193c37c854d106a 0xe2625f85fb0882 0x13d225fc59f02ad) (w 0x1df22fdc4ef07b2 0x1da42aa46f98966 0x218e2598554906b 0xe341c3803f06bd)) (q (w 0x10dc3e3849490db 0x140c1a785350966 0x19441b9880f0c96 0x1da44194495863a) (w 0xbda3e3c4f10fb2 0x45c180864304ea 0x70425383a50862 0x195c29f8543055a))) (q (q (w 0x1f1c1fe87ef0b8e 0x1f1e24a8647063a 0x10c417580f901d1 0x200412183a5045e) (w 0x1d5c15480870a86 0x1f1c3258415082e 0x140c24a864709e2 0x125618e8829063a)) (q (w 0x1f1e29f87ff0a85 0x1be632886f90c8d 0x192c37c87d90f8d 0x12541e183d707b2) (w 0x43420b4495863a 0x20063f387530df3 0x10ba419c3c30fcd 0x1e443d248019002)))))))) (q (q (q (q (q (q (q (w 0xbac32185e30c82 0x105c17080d705ce 0x1f9c3a985c70cae 0x20041fe87ef0f4b) (w 0x125618e84951066 0x213a400c8630ca1 0x21dc1bc483389fe 0x1bea437c391076e)) (q (w 0xe4c43048758dce 0x10c243bc5ab10c3 0x21ee1d688798276 0x133a3bec7690ef9) (w 0xc14267478b8f16 0x3c004861690fb 0x12743f5487f801a 0x220e1d588349103))) (q (q (w 0x22163288535085a 0x220e32885351105 0x14140dc82e305b1 0x14fc2a284cf10a6) (w 0x190c41a84a10f16 0x10c408b81390282 0x195c44284091106 0x125432885350636)) (q (w 0x2154250877c9107 0x1df624a86511106 0xde2441c3010a89 0xb0c2a248858692) (w 0x1c6416e8868910f 0x222629b855490d3 0x1944443888b8c82 0x1e4408e82fa911b)))) (q (q (q (w 0x37417185fd0bc6 0x1b9c445864301c6 0x1df43258651111a 0xeac20c86530ed2) (w 0x192c1d6836506d6 0x223632b84950efa 0x10b4218831b0ea1 0x11cc0dc820c8ea3)) (q (w 0x128426584cf0a8a 0xbec1718790911f 0x1c4c41a85370c82 0x1944204813f111e) (w 0x45c32b831b0712 0x1d44321842d0862 0x17f23a8c495111a 0x49c09085e301ae))) (q (q (w 0x22361b284148f23 0x224604e87fd0aa9 0x38c41a85370c81 0x1da432888910bfa) (w 0xeec1f784050b8e 0xdac20a8419085a 0x192442a84a106ce 0x12543be864b0ea2)) (q (w 0x1df61cc87788ea3 0xe2c20a83c70fb5 0x1df43a9877906aa 0x125624a87510fce) (w 0x13c42e382150f71 0x1c641eb83fd0c7e 0x18d4321842f05ba 0x140c3e346358ab2))))) (q (q (q (q (w 0x20ca3bec31d0ea3 0x18d432b47db87f6 0xc74281877d0fb6 0x10c231ac389092a) (w 0x128443e477d874a 0x15642ab86430ca6 0x190c27e86308fb7 0x10c43ed86570ab6)) (q (w 0x20ce24a86351086 0x194c39dc46f0e75 0x10c43ed86571066 0x125431a88430712) (w 0x125629885548713 0x1f8a3edc8710bf9 0x1f8e0a085c707f2 0xe323edc1350fb5))) (q (q (w 0x20ce01f8005066a 0x21c641d884386be 0xfe443ec09d07d1 0x4b42e385fd1127) (w 0x12b42aa48958272 0x19542988647112f 0xbea44cc6530712 0xb8c32186e710a6)) (q (w 0x227608b82db1137 0xb7418087c10fc5 0x190c37386f28fc7 0xe9c44e86410fc6) (w 0x45c44a85e31132 0xefc329842d085e 0x1f8e32b83890caa 0x1eea44ac3d90a85)))) (q (q (q (w 0xb242a148998136 0x1f8e3f18648913b 0x4d444fc87d0bf9 0x228e2e383f91143) (w 0x4d42fe83bf1125 0x53a452c1410b8e 0x21a41f448a78032 0x1b9c17a486987de)) (q (w 0x12542568647074e 0x190c13a8543055a 0xf6c329843110d2 0x19241df83fd0b8e) (w 0x195c1c48655063a 0x1e1c2a148a98fc6 0x229432182751157 0x171c4548117115b))) (q (q (w 0x1f8c1fe83db0c92 0xe2432a8657063a 0xd3c06684108fc7 0xb0c32885e30c82) (w 0xefc43448a985a6 0x21a61c486550c92 0xedc2d5812b1155 0x21a432182750862)) (q (w 0x10bc1fe83db0b8e 0x21a63f18657063a 0xfb405180a1061d 0x32c2aa841106ea) (w 0x4c409c85fd0bc6 0x19341fc83f50b8e 0xdd41f340a18c2a 0x178c06585550822)))))) (q (q (q (q (q (w 0x28409881390bfa 0xbdc3d4851a8147 0x17f4175863e86eb 0x171c1f4809d013e) (w 0x14c41df80a10146 0x11b2050c7d90c8e 0x1922051c5690b22 0x195418e83cd0142)) (q (w 0xefc42040a18712 0x192445685c688db 0x45c05083fd07b6 0x195c18e87e310d2) (w 0x20d2050c3890caa 0x19542c8c6510a5e 0x194a3f1c3890c2b 0x20dc30b4841912e))) (q (q (w 0x146a434c4130e12 0x18fc429825309b6 0x22be3ec880e915b 0x218a451c1411145) (w 0x22c632a86510a5e 0x1f8c3ec86470712 0x22ce29985548fc7 0x150c156879105ed)) (q (w 0x22b41f4479184ea 0x4d42fe809d05ba 0x22b43c88642915b 0x164440783a50862) (w 0xf6c32484170b8e 0x1f8c1f783d707fa 0x195c18e80a10c96 0x1f7a050c3890caa)))) (q (q (q (w 0x190c2d5865304ea 0x4d409987d90b8e 0x45c3a987790262 0xff43d24791885e) (w 0xc74050879107ae 0x4cc44f40a18cae 0x150c41787fe8f23 0xfec21685070a7e)) (q (w 0x1f1a050c31d0142 0x141c29f47a58a0e 0xeec1a484148fc7 0x1436125850c913f) (w 0x41c081807f0129 0x14fc2868544915b 0x117a45ac36b0a1b 0x1fac27648b782ce))) (q (q (w 0x133c0dc85448fd7 0x164e2b385929173 0x1faa45dc7290a19 0x19423f5c50307ae) (w 0x22fe24a88bd8966 0x117a0bcc17908c9 0x151219ec467067a 0x98417b48c1854a)) (q (w 0x6dc02181509187 0x192c29a8650918b 0x106404483ca918f 0x232e08984309193) (w 0xfbc201887d0b8d 0x9d41f7851c90fb 0xec41d580a0919b 0xeec27048cf885a))))) (q (q (q (q (w 0x12842c844e1882e 0x164618d86550a1a 0x282468c4a10a19 0xd7420c45918b22) (w 0x203c1e5800b0112 0xc6418b837306bb 0x22fc32545918b22 0xe222c8c6550b22)) (q (w 0xbda45fc5910b06 0x22442fe48d38f52 0x190440783bb05ce 0x200429a85370c96) (w 0x100c32485c70ca2 0xdcc45e88cf07de 0x20062c88389062e 0xd3c1bc48419082))) (q (q (w 0x1904451889a917b 0x194440785370776 0x195c1b9842d0766 0x45c2c88389062e) (w 0x21044008653117e 0x226e3248841118e 0x4cc09a88750c85 0xeec43e4875822e)) (q (w 0xe243248317101e 0x21f429a864a90fb 0x171c43a85fd0ca2 0x194c420889b0806) (w 0xe2432b83731002 0x6022c8c8bf0b22 0xd2410948018042 0x84e20b84190776)))) (q (q (q (w 0x200622f880108b9 0x117c423852b04b6 0x210623a845c84b7 0x21d622e833b1095) (w 0x21f620383ff0639 0x14aa44dc8c90829 0x36420b428b8516 0x96e237825a917f)) (q (w 0x231e28482790a4d 0x150a464c2c70a89 0x226a467c509058a 0x11a422e48d586ca) (w 0x236613c852891af 0x11dc46dc2810a55 0xc6418d80a091bb 0x171c04f863e91bf))) (q (q (w 0x2362470c281051a 0xf1c27a48d98a02 0x2396237844091c7 0x1502473c3670829) (w 0x128442a48e98946 0x23b61e188eb863a 0x13b243bc8770bf9 0xd0421645a98b52)) (q (w 0xe2420084fd0a4a 0x193a2c8c5911162 0x1944258876908de 0x23be1df83e69163) (w 0x23c61c3833b1075 0xc74479c3551135 0x121247ac40707fe 0x13ea242c3190a0e))))))) (q (q (q (q (q (q (w 0x8ee26e84e30476 0xc7247bc5070639 0xc6c47948f98f4a 0x23f63f1831c91f7) (w 0x21a201ec03d0715 0xb3443f48698112 0x24062a188ff85a2 0x240e13e80190301)) (q (w 0x24162788087082d 0xc723ccc39b0f31 0x6e42a049078e52 0x90c1174909899e) (w 0x206e239881a9217 0x13c2486c2430a85 0x21fc30b8505044e 0x119425187610032))) (q (q (w 0x105a113c4710996 0xf0c2a184f3054e 0xb0c42e42a78a06 0x5fc42644f3855a) (w 0x21761e388be909b 0x22fe0bf833108c9 0xe84238885108c9 0xf0c30b831d0662)) (q (w 0x106420b835b06aa 0x243e0c7846490a3 0x14aa468c31b11a1 0x14c441a4911851a) (w 0x21061958840906b 0x1ffa489c36b0639 0x24562a1853f06d6 0x149a48bc0a50ff9)))) (q (q (q (w 0x105248cc4770502 0x246e1aa872710d2 0x1d36198817f0e99 0x90c30b822f10fe) (w 0x105c27882a5010e 0xe8443446178eae 0xf0c1e3831d10a2 0x150c25184a10c2e)) (q (w 0x139411346178a7e 0xe1c1c6845d06b6 0x246c18e832b08e2 0xcb41c642278a06) (w 0x21a61df83e890a3 0x20d632a88350c95 0x247608381c3094d 0x155248fc09d10d1))) (q (q (w 0x1fbc25084cb1162 0x164432388df014e 0x22c446880a09163 0x21b2490c6550a62) (w 0x2484491c3170676 0x191c46f80a7106a 0x29c216864b0b22 0x20d62c8864711be)) (q (w 0x191c46f80a710d9 0xe2419d83170b22 0x237c053842d106a 0x18e241ac5910c8e) (w 0x14bc221882308c2 0x1d41a186550ca2 0x2843b3833b071a 0x10c421686151236))))) (q (q (q (q (w 0x191c46f80a7106a 0x118432746398b22 0x8342aa818f0962 0xe3403a8639026a) (w 0x128c1a1833b0ece 0x22c448d850d0142 0x1954221852f0c2a 0x20d43288431085a)) (q (w 0x164432388df014e 0x146c27987c08143 0x45c1f782e310a6 0xe2420086570862) (w 0x237c053842d0142 0x185a279c5910c8e 0x1da4258864f044e 0x13cc44542278ca2))) (q (q (w 0x20d405082270ca2 0x164432388df014e 0x89e28485288143 0x13ce23d851f1201) (w 0x23fc2c8c5090a85 0x1344251820710fe 0x23da279c4f30996 0x18562a285430942)) (q (w 0x21da30bc3bf0fb5 0x190c2a581350286 0x194231cc0a10ab6 0x10c431c8651869e) (w 0x193a31cc6470c96 0x247c38c47c188da 0xe2432485c70caa 0x1f6e1f7833f080a)))) (q (q (q (w 0x20d61dc88451105 0x190c3ed842f0286 0x194c2ab86570ab6 0x226432a48538142) (w 0x9842e384fd0c7e 0xa2c29282dd0c82 0xa2e38c82db0a56 0x18e43ed88530682)) (q (w 0x155c2ad86570c86 0x18e6050864b0ca6 0x1954265846f0f81 0x1fbc1c484a10c92) (w 0x192c21683ef0802 0x229432446418c8e 0xe2432a84310e33 0x195c2ac86430686))) (q (q (w 0x14142a147c18142 0x10c445286550fb7 0x192405085590c86 0x128c10388ff10fe) (w 0x190c3e084cb09a2 0x10b405086570ab2 0x190631c864b0c82 0xefc32188a90a85)) (q (w 0xf6c32b86490ab2 0x191c05085490fde 0xe2432a81130756 0x131429f47c18762) (w 0x141c29281130a0e 0x21ba43bc11310a7 0x190c09a85fd0ca2 0x10bc43b86570ab2)))))) (q (q (q (q (q (w 0x152c31c86410f82 0x18e605086470c96 0x178c05085490c2d 0x1e441064617827a) (w 0x65c28f85470372 0x194c25084cf0996 0xefc45086430ab6 0x19242e386550862)) (q (w 0x1fbc20283890732 0x18e432580a10802 0x1c6432a464187de 0xe94218864b0712) (w 0x190c31c85570ca6 0x28432086570ab2 0x155c32983a51246 0x18e405086410cae))) (q (q (w 0x119a328c42d0c83 0x121429487f91206 0xe3c11d84370a0e 0xc541a4831f0b2e) (w 0x22841fb841107da 0x185c04e83bf0836 0x1524322864d0c92 0xe6431a8655079a)) (q (w 0x29c2ab8657073e 0x17f406581410b8e 0x4f42f1864b026a 0xe94329855b0c86) (w 0x190421780a10ca2 0xf5c407423b8c72 0xf36250831d062b 0x17f42d588610ca5)))) (q (q (q (w 0x152c09a814309e6 0x132c32943f78142 0x147c1fb86430ab6 0x226c1a483670a7e) (w 0x10043f783fb0712 0x28411d86470862 0xe241e688ba87ef 0x19241dd88a2879b)) (q (w 0x194c1e68317101e 0x195c2ac85570c86 0x8ec050843107ee 0x1fbc1fd88d487ef) (w 0xf342ab865289e7 0xcfc1c484f30cae 0xf3611d80a107ee 0x1fbc1fd838911e5))) (q (q (w 0xe261e6823b0802 0x1d521fbc3990fdd 0x13440038473066a 0x23fc18482c301d2) (w 0xf5c2a18757082e 0x4f409a831d07b6 0xe9448d84310286 0xc2418287668613)) (q (w 0x190c32983a50862 0xe2432b85590aae 0xc2611d80a1079a 0xd0441a4335885a) (w 0xcd4145842f0286 0xc24329855b0c86 0x23841f6428b8142 0xc8c1dd824710fe))))) (q (q (q (q (w 0x1314327880f0a5a 0x213c2a186490946 0xeac1d8850711fa 0xc2411d828b0226) (w 0x1052145c3350c8e 0x152c45183bb110a 0x4d42fe80530722 0x190c184823b085e)) (q (w 0xedc2d586470ab2 0x195c19a85570ca6 0x8ee32480a10516 0xe641cf83a511f1) (w 0x194a19ac42d0517 0xcd432b85570fb2 0x28605083090476 0x14fc11dc51f0995))) (q (q (w 0xda402543098942 0x74042814e866b 0xe2629a8668803b 0xf3633484b30cbd) (w 0x19ba279c19f039d 0x7d417c452d84ea 0x171e1a786628b57 0x1d2a2f1c1ed05f1)) (q (w 0x7940ab45fd875e 0x3430d41e583be 0x12cc3344617801e 0x199c0ea84648c6b) (w 0x1d9c25a84b10c7e 0x19ac19d83430cd2 0x241231cc6690952 0xc6c43683db07ae)))) (q (q (q (w 0xe340ec84668c83 0x12cc32f84b50c7e 0x110c33484b10cce 0x191e0eb84ce8c8b) (w 0x1914320831d06ce 0xe3401f806b0c36 0x12d431f8639070e 0x12cc32f84a90cd6)) (q (w 0x2430b403f8cd2 0x191625b865e8c83 0x13b2325c3bd0289 0x17fa326c3db07ae) (w 0xe94335464f85da 0x12cc32f803f0952 0x12a4334403f8cd2 0x23bc33646518cd6))) (q (q (w 0x195e48585428ca7 0x19c1c583a50ca1 0x1d2e32686528e33 0x110c27882e50cad) (w 0x154c1f7874a8caf 0x2c32b803f063e 0x18e418e83d707b6 0xd6c1ab86630cc2)) (q (w 0x12d433443578e32 0x17221abc3570c7e 0xfbc1de8661107a 0x17fc01f831f0aa6) (w 0xf5c20b80df0caf 0xcc430d8639063a 0xd5c01f84b10cce 0xf1c20a40df8cd2))))))))) (q (q (q (q (q (q (q (q (w 0x37c18d83551136 0x12c433383310c36 0x37e1ab803f0cd2 0xbe238cc7310831) (w 0x133c0ee861f8c3e 0x45c0a0865b0942 0x152c18d84091196 0x19a4254866b0c72)) (q (w 0xd7c03686568e63 0x12d431f80df06ae 0xb542a1406d8cd2 0xc741ed85428caf) (w 0x1cc4036474b8c72 0x116c0d781da80db 0x1324251864d05ca 0xc7432983db0a7e))) (q (q (w 0x154c1f783830736 0x18fc1ab831f0c72 0x1984254866b096a 0xfc33484b10cce) (w 0x1d2a06fc0df0cc6 0x12842848527048e 0xcc40fd861710d6 0x11bc26881f7007e)) (q (w 0x37c03684b10cce 0x12a433584b50c7e 0x10c201fc3cd0cd2 0xb2c320406d874e) (w 0x1fc08340df859e 0x6f42a242cb8206 0x64c0c142cf8372 0x21d41a1831c8307)))) (q (q (q (w 0xe0e0dc84ce86af 0x3fc08081bf0095 0x6fe195831c81ff 0x125a22dc7a109b9) (w 0x10dc24d44dd834e 0x15442a982128c2f 0x1260dd80488427 0x130a0ddc3a1070d)) (q (w 0x1e24232463983ea 0x57c0fb87628ca7 0x1d2e134876e8e63 0x15343b1c26905ed) (w 0x9a412947918566 0x13b4122822e8f43 0x153443947c189ea 0x119c0c98180906b))) (q (q (w 0x49c3c8418188ba 0x1bce09486f28327 0x126a3c8c12b0fbd 0x1a43b5486f8692) (w 0x21de1a1846480d3 0xbea441c2e10069 0x38420c48858e6a 0x7bc2d7488b86b6)) (q (w 0x91c183828e9133 0xa6a183c5290ff2 0x35c20c48a1834e 0x2be02780ae9147) (w 0x1f2a452c3490931 0x1fd418e47cb865a 0x225644a84169153 0x1fc2458c46f08bd))))) (q (q (q (q (w 0x4c401a85b70e96 0x1c7c08b81350266 0x4ac41a474b883e 0x20d605384308fe3) (w 0xe143f887250ba5 0x16da46fc74b083e 0xe1446f88e180da 0x238246fc74b083e)) (q (w 0x107c1c288df03d6 0xb84345474b8e96 0x1d2e20f871f0e96 0xbe246fc32b10ed) (w 0xbac33148e183d6 0x1d2e20f871f0e96 0x23ce21783f70861 0x1c7a47bc7ef0859))) (q (q (w 0x1d2e3a587e705da 0x137a37dc54d0df5 0xe4c31c47e78872 0x169a31cc4ad0ab6) (w 0x16ca47ec05500b6 0x23f647e860500a2 0x17aa261c3930985 0x23fe33a86050192)) (q (w 0x1a0430780c90be9 0x34004858a9203 0x34004861c9207 0x342c24905801e) (w 0x1c8248dc00f0012 0x2486004800d001e 0x1a22199c33d0665 0x134219ec68d0646)))) (q (q (q (w 0xd8401249258226 0x10c41b68106804b 0x249e1f7851a820f 0x1ca494c4fd0a81) (w 0x1dfc05f40738052 0x2ae055802d0186 0x2fe1a8834b01d5 0xc72075c405085d)) (q (w 0x16121a8c3ad0766 0x13323bfc05d00be 0x128c1c1492b88de 0x24b625185448707) (w 0x203c30484210929 0x141c308873f0eb6 0xeac29f850307b2 0x151430282d10226))) (q (q (w 0x3a2497c3a50946 0x24c620a84170082 0x137a499c1130859 0xeac18449358ebe) (w 0x141c49949378fde 0x24de48d89370ff2 0x87449a4939919e 0xa0422f85ff0c16)) (q (w 0x11ec29584430322 0x13f4308853309ee 0x24d63fc89390c02 0x24e628482470a85) (w 0x24d448d85090a52 0x147c3e687ee926b 0x12843f74935926a 0x24f647e81ce9277)))))) (q (q (q (q (q (w 0x149a49fc7290225 0x91c29349418512 0x24d449b85090a86 0x24de1a78608926b) (w 0x105a4a1c3b50639 0xd0c244494581ba 0x15ea244c5230332 0x1552013c029004e)) (q (w 0x18c1c540298e5a 0xb5c2a34523874e 0x1a141fc85ca8af7 0x19bc1fc85c8928f) (w 0x13a404582349293 0xc6c1dc4235848a 0xdbc025494b8632 0xe941db88fc8097))) (q (q (w 0x253e0fa84c0929b 0x254617182eb0c01 0x190232bc5050cad 0x19a24a9c2070402) (w 0x255e0e78955834e 0x109c330495983ba 0x25761b5854492b7 0x7fe0ff82050c81)) (q (w 0x12bc16d89590cb1 0x1fec4a9866b0c7e 0x7fc16f82e10bfe 0x816064829c83ff) (w 0x10c24a9c4b50aa9 0x12ec4ab4959860a 0x257e285831c92af 0x255a4b0c36b0a86)))) (q (q (q (w 0x16c16d865903ba 0xb842ff82df0c7e 0x83c264854492af 0x132625a870e841f) (w 0x58416f82ff041d 0x83e4ac81ff02c6 0x83c1d189610a89 0x197c4ac81ff05fe)) (q (w 0xdac3f441ff92ae 0x83e19f85450a86 0x10f217fc1330861 0xe419a41bd837a) (w 0x7fe16e81fe866b 0x18b2030c0610efd 0x109c41f43a3801e 0x18b620f8868887b))) (q (q (w 0x248a210c42108d9 0x12b4261446d867e 0x137629b84dc8987 0x216a055c1610155) (w 0x10a4430470f862e 0x1fa621388928eff 0x247a41fc41f0821 0x109c41e44238846)) (q (w 0x216e21283e6907b 0x2242430c3fb1135 0x15643c54869884e 0x20862ac88209123) (w 0x137220fc41f11dd 0x1c05544dd896a 0x1dfe256877e8157 0x3a2449c55b0e09))))) (q (q (q (q (w 0x2492477c005000e 0x12ac415491f83fa 0x7e00f84649057 0x8601084590305) (w 0x216a0c1c1b7035d 0xd2441f41af8646 0x50c2d341b78716 0x248e41888a888b3)) (q (w 0x149a1efc3df0129 0x3c2cd424b8496 0x119a2cdc009001a 0xd3c24c43338666) (w 0x1361b7804c92af 0x5521b7c06300ed 0x2566004800d001e 0x15e24b0c00f029d))) (q (q (w 0xd5447b49638ad6 0x25964a4866091ef 0x14aa4b3c42b11e1 0x169a4b4c341067e) (w 0x81c0c2496b83de 0x25041428958830b 0xa044ac49418a4e 0x314150496d84f2)) (q (w 0x242ce496f8832 0x188a4b8c00f001a 0x188e007800d0012 0x25ce353816d0cbd) (w 0x25d6293853d0999 0x25de295820f09a1 0x15124bcc20708f6 0x25f618e897b8942)))) (q (q (q (w 0x18564bb84790c29 0x131e2a084c70a4d 0x150625c84b50da5 0x18524bbc0c90bdd) (w 0x10e426e44c7898e 0x2606237880092ff 0x8744c087e70b11 0x14bc4ac81ff049a)) (q (w 0x25c416d861d0402 0x3c00680091206 0x131c27b84fd0a12 0x1854100897905be) (w 0x87429988a0898f 0x1f9e16f887e8c2b 0x241415689710c2a 0xe8c39e89030586))) (q (q (w 0xb34168800f12b2 0xb743204615898e 0x131c16682d10c2a 0x21fe02881d08c2b) (w 0x1262450c4fd0a4d 0x25e629b81a7096a 0x1dca4c1c537053d 0x3544bb47738a66)) (q (w 0x81c23d897492ef 0xbf4263c4c70c2a 0x131c29085428c2b 0x128c3f346158c2a) (w 0x25d62638289050a 0x16244bf82db1209 0x18544ba81c51002 0x244b8873d0b16))))))) (q (q (q (q (q (q (w 0x256400683a3001e 0x9f4142849d0946 0x1e9a30ac4c70512 0x240c16d890502da) (w 0x9840a985890e7a 0xa244ac827d0c82 0xa1400484c7050a 0xa2400684c70512)) (q (w 0xa1400784c7050a 0x7144c084c70512 0xa14144895904fa 0xa2414287e7098e) (w 0x1484474427d898e 0xb4410084c7099a 0x1ab2100c61504fa 0x14bc33f427d80aa))) (q (q (w 0x26c2e844c78a66 0x255432c4521814a 0x33406a85de8c2b 0x172404e86608f4f) (w 0x3400847e78a42 0x3c004858892ab 0x3c4814589801a 0x25d61fc84229207)) (q (w 0xdf24c2c3a909a1 0x16c1be49878852 0x9524c4c4b90646 0x484449498b814a) (w 0x48417b498d84ea 0x16c0e8498f84d2 0xefc08a49918976 0x264e420831c822b)))) (q (q (q (w 0x1a424cac2050c0d 0x1aa2373c7e50dce 0x1b8a3f2c4bb096a 0x182a4cbc55b0ab2) (w 0x188a4ccc5d50242 0x10224cdc287051a 0x267e3b3899d87b6 0x268619184b706f5)) (q (w 0x268e35b84a90d71 0xbda4d2c0510c0d 0xf1c3e149a78e6a 0x26ae02f876a9353) (w 0xe2a0c7c18f1001 0x157202ec05d06b6 0x11bc293455d81a6 0x26b620285289003))) (q (q (w 0x26be35e87351025 0x26c6330898f0ba1 0x1c6a4d9c4050ff1 0x204435849b580d6) (w 0x1c0c1ad89b49023 0x1c3c18e833b11e2 0x21ec1de842e936b 0x4742da85ed136f)) (q (w 0x4842e881170246 0x204640886069373 0xf2627a85fb0791 0x3242f6813d0e29) (w 0xe6438749bb818a 0x26fe10285ec937b 0x26ee06a89bb0d61 0x270616a82d70c4d))))) (q (q (q (q (w 0x22844e1c47b0d71 0xbe4130873503ea 0x1ada4e2c68905ee 0x24b44d149c78952) (w 0x16d43a489c49393 0x6540fc86b91142 0xab44e081fb032e 0x27163ed862683f3)) (q (w 0x22124e5c1f703f6 0x156c0ee854309fa 0x7e44e586b90d12 0x221629b86b683f3) (w 0x15524e5c5590f3d 0x239439e49cd8ab2 0x98439a88e59142 0x27462a582f6939f))) (q (q (w 0xa5e2aa829704a5 0x5d435a84b10d6d 0x152c17b868893a7 0x11dc25586b493ab) (w 0x1cd44e788a10d72 0x273e4e089d504c2 0x1cd44eac4fd0a85 0x273e34489cf13a2)) (q (w 0x12c426888090d69 0x128418e86b708fa 0x189c4e989a313a3 0x150c2a285030a0a) (w 0x273c15689a39392 0x273e1b583bc9393 0x14fc09c842f0862 0x13f440986bc93af)))) (q (q (q (w 0x275e156868913ae 0x22844ecc4770881 0x275c13087350e7a 0x221401449d79382) (w 0x1af42ac81390e4a 0x275c344854309fa 0xa633b81f91392 0xbea0fcc9c11389)) (q (w 0x7e40fd86b90ab6 0x198413481dd059e 0x268c156898e83f3 0x268e2e886610a96) (w 0x181a4e2c0a70859 0x21524e4c2ad1362 0x1ae427e87f91276 0x27242ac855b0d7a))) (q (q (w 0xa5c4d8493b9382 0x19842e882690fce 0x237c0ec8702852f 0x10b44da84090676) (w 0x1cb438f80a710ba 0x140c35e8559052e 0x268c49d854309fa 0x19dc2e8860703f2)) (q (w 0x26ba014c6890052 0xacc4d341f989fa 0xa434486770bda 0x91c4d686bd0ab2) (w 0x150c29f81c105b2 0xacc0fc80290d12 0x19dc01485ed0d12 0x10bc107843083f3)))))) (q (q (q (q (q (w 0x11043f7884e852f 0x13f439e88550942 0x15642ad86bd0d72 0x17b42e882b3131e) (w 0xa40fc86890c0e 0x1af2014c6610cee 0x13ea0fcc55901d6 0x12cc35b43d187a2)) (q (w 0x22ce45986ba89f7 0x1a8439684fb03f2 0x7e634481390e4a 0x1cb427dc1390e49) (w 0x14f423d84cc9277 0x271c4e149a39382 0xbdc13087350a4e 0x152c34485431382))) (q (q (w 0x189c4e989d08a4f 0x1ae44d18545125a 0x1cd42848507138e 0x152c344852705ee) (w 0x15644d986bc8a4f 0x1a242a189c11166 0xa7406284e09167 0x22cc27b85331022)) (q (w 0x19dc33086bb043a 0x7e433b44e19276 0x14cc4ca41f98052 0xacc33086bb043a) (w 0xacc10248118d12 0x181c34481f90bda 0xa435d821d0a66 0x1a220fcc6770cc2)))) (q (q (q (w 0x1a22102c54b0f06 0x149c4df4783934e 0x181c33b854f040a 0x13b2102c1f9042a) (w 0xa3404588a113b2 0x150c16a89c1045e 0x814270878309fa 0x7041e2452783f2)) (q (w 0x1e0c27e88550a86 0x7e429385ed1022 0x20bc21a43c58cee 0x138409c84fd10aa) (w 0x10142ad86b9040a 0x1a241e285590d7a 0x19dc1e28549137e 0x8160fc82150c0e))) (q (q (w 0x4142a381370095 0x2040b182450202 0x6b4118800b010e 0x4dc0e1804a835b) (w 0x21c0408101020a 0x139c11a87c10016 0x17b40d685430a8a 0x7e410282ad0566)) (q (w 0x1aea025c6890cee 0x19dc10a821d0052 0x1f9c3d040298cc2 0x1a242e886610c0e) (w 0x181c4dc80290096 0xfec21740298d12 0xbb4014404b9196 0x10c41fe83508053))))) (q (q (q (q (w 0xb443134101885e 0xa616f8028835b 0xbba0fcc34f12f1 0x127426e42058052) (w 0xf161db8430846b 0x1ae42da84358266 0x952270c1ed03d6 0x33c2ae45278fce)) (q (w 0x5ac0b480908abb 0x1ada3c1c1a1034a 0xa43248811896a 0x24ee28387989167) (w 0xf4427149958a7e 0x15b42cc831309be 0x6b21e8c5610ace 0xb8430341ad859a))) (q (q (w 0x268e23b894089c7 0x269e02c80570ac9 0x150a4d7c08b045d 0xab44ea49b18a06) (w 0x26d625c89cc9367 0x1a644d382ff0c0d 0x16d41db87b10c4a 0x7b40f581e50d72)) (q (w 0x86c35b81a705ea 0x156431286b3042e 0x7960b68251136a 0x1ae42da813b1195) (w 0x7360e681ed03d6 0xa5435d85430a06 0xab40b684b9043a 0x1bfc0f282b30bda)))) (q (q (q (w 0xbfc17741e582da 0x7ac35c85b5076e 0x1cd42ac82f503da 0xa432486bd0d12) (w 0x15b40b284dc84a3 0x1adc0e681690ac2 0x15142a1849d0a06 0x87414a86bb1166)) (q (w 0x1cd40f286250d66 0x198401486490d7a 0x17b415782b1055a 0x1a2433b82510566) (w 0x7961db8878839b 0x1c7c1c2812d0ef9 0x1274452896e852b 0xa5635c82950a8a))) (q (q (w 0x4e417fc7e70c0d 0xf7448e4385825a 0x10bc1b583bd0812 0x94c1c284310b06) (w 0x69c14a84bd0a8a 0x12d42aa8661096a 0xacc2f681cd0d6e 0x1cd42ac8251055a)) (q (w 0xa432486770d12 0x50c03641cd8d7a 0x181c4dd829e84a3 0xa5635b81a705c2) (w 0x29c1c2c3ef0859 0x13dc281851b0d33 0x1554170872d0a86 0x87414a82ad0d76)))))))) (q (q (q (q (q (q (q (w 0x140c46546ff8cc2 0x19823d8c1410a86 0xab43d884e30a4e 0x11c410384d089c7) (w 0x1414089831d0c4e 0x150c25184a10a06 0x138c0b686b50a8a 0xab437f85570d72)) (q (w 0x87435d86bd052a 0x155c2aa44e38cc2 0x1ec417086b90e5a 0x17444168295055a) (w 0x1aec45984e304de 0x19243308677043a 0xa560e686bd0052 0x26ec15081a70d6d))) (q (q (w 0x273c45d44e38c0e 0x1342293c431085e 0xb8427146ff874a 0x19dc0e682950c92) (w 0x4c421741cd8052 0xedc2da4295880a 0xbcc08b812b0862 0x174417a855b0d72)) (q (w 0x142404a42f3852a 0xdb41b582cb0a8e 0x1fbc20283fb020e 0x17b40968431085e) (w 0xbca165c2ad0566 0xb2e165864909c2 0xb2c13482950ba1 0x198433b8689040a)))) (q (q (q (w 0x2752102c1cd0052 0x8ba165c289035a 0x16a4179c4ed078e 0x6b423b84410e7a) (w 0x22841fd89d5059a 0x73427e82cb0e6e 0x50421741ad840a 0x1dcc33042cb880a)) (q (w 0xf421b6c6071376 0x1440f782b70992 0x50c09e85b50bda 0x10ba270c6250d66) (w 0x138414b44e3841e 0x95c11e826d02da 0xb2c2e887e70f76 0x143c303836d055a))) (q (q (w 0x198410e82010d72 0x8140d686bb05c2 0xa43248677039a 0x6b602887ae8053) (w 0xa633b88850051 0xbac01441cd85d2 0x189a165c607040b 0x250a1b6c2790502)) (q (w 0xf5427c43af875e 0x127a1eac5190a3a 0xed4268449f8b26 0x14dc4a943b588e2) (w 0x164e35b867709c3 0x238a312c47d0639 0x4e414b46b38456 0xacc13a85ed0ba2))))) (q (q (q (q (w 0x156417c82fb055a 0x174431e85ec8f63 0x10b421883bd0276 0x1ae42da85fd076e) (w 0x1ec40ee81ed03d6 0x1af42ac81cd0c92 0x10b22fec6890cee 0x164c324463d92d2)) (q (w 0xdb43a141cd839a 0xdb625084a30fde 0x141c49981130475 0x156c35c836d0a7e) (w 0x1a2401485fd039a 0xb3c0cb8626839b 0x1cb41d284cf0996 0x81438f423b85d6))) (q (q (w 0x1f1411d4205839a 0x1fbc4e2423b86da 0x2712167c8fb0a0e 0x26f43f7836d890a) (w 0x164e4d982f8890b 0x23ec221884111f1 0x1ae40f684850b26 0x1cb417486490476)) (q (w 0x15342fe820505d6 0x7363448029039a 0x402102c7ef085d 0x35c38a4101827e) (w 0xb3c2a1423b825a 0x7344dc82ca859f 0x1d9436941cd8d12 0x9ac17b42cb8e1a)))) (q (q (q (w 0x1b7425986ac890b 0x17f60f5879e8b27 0xafa386c4731309 0x7ac37742bf92c6) (w 0x1d961f7843c8e87 0x1ec60e081b91255 0x1b1243cc3bb0ff9 0x12a435548a58952)) (q (w 0x11dc23248b38966 0x1e3429685c891c7 0x1e343f685cc8a5b 0x1f9c04f85c48fdb) (w 0x21fe389887e923b 0xa1e28482870a51 0x1b722d4c4fd0b51 0x18b24a1c5310a6a))) (q (q (w 0x12e43da4953814a 0x258e25a868e8f6b 0x1ab2382c26b0e09 0x1aa24b7c6a90a5e) (w 0x1aaa4d9c6a30a6a 0x16b24dac4bb095e 0x7ac4ddc5c104d6 0x16c24dfc2f905ee)) (q (w 0x1b124e0c68700aa 0xafa4e1c5f50196 0x121430941b38366 0xab446144858bfe) (w 0xa7c0e382f89187 0x1ec21f41c78a9e 0x2716237852a887f 0x1ac635880a50cc5)))))) (q (q (q (q (q (w 0x1b1a0e4c1c904a9 0x1b1e4a186c30a5e 0x250e004800f12a9 0x3ba4aac2450745) (w 0x14a2077c005000e 0x1e3c36f49c78a0e 0x27260b689908f1f 0x16924e6c47309a1)) (q (w 0xfbc31649cf8566 0x1c162ac870493a3 0x71a386c2090e19 0x14bc30841c78a96) (w 0x11040bf815493a7 0x27660b6860a93af 0x276e32f826b0d5d 0x2776320826b0b35))) (q (q (w 0x34004800f0b29 0x24007858c8b2b 0x18b4345458d801a 0x2786299867093bf) (w 0x24144f1c53712e1 0x1a0c29b86dc93cb 0x14bc35b49e7898e 0xb4449649e98d76)) (q (w 0x1dfe1a7877e93d7 0x27b633a85370d51 0x27be16882cd12b1 0xb344f249f188ee) (w 0x14dc36f49f385a2 0x14dc30049f58d0a 0x14d436449f78c1a 0x25ac30749f98dbe)))) (q (q (q (w 0xf261d183c892d7 0x27ee32c85370cd1 0x27f634081a70db5 0x27fe33a805b0c01) (w 0x172a44cc8990d01 0x1962500c5d30a72 0xf22501c6630a72 0x18aa1e4c00f12b2)) (q (w 0x18ae007800d0012 0x89a4e9c9d30c19 0xe8c39e422784f2 0x203416689ef140b) (w 0x1a02503c4fd13aa 0x1b4a504c6db0a6e 0x1062505c67d0a6e 0x221433b4a0d86ce))) (q (q (w 0x340048960910b 0x170402a86ae92c3 0x9f613e85be941f 0x1b9a026c1c30099) (w 0x93448e41c3838a 0x247621289a08dcf 0x26224d0c2c313e5 0x14c408a4989884a)) (q (w 0x14c60a58782822b 0x238209bc137136d 0x48c37847838246 0x1126224849e936f) (w 0x2092048c14b0121 0x10a444b449f8852 0x17f62ac85fc8853 0x257a412c2d71259))))) (q (q (q (q (w 0x172a44bc54311a2 0x16da4f9c5d70a6e 0x16ea508c5af0a72 0x284e0d389fd03de) (w 0x226a50ac9470ced 0x232a50bc4310dd6 0x10ba50cc42f07fa 0xe4c48e4a1b9176)) (q (w 0x1adc1fc85d6943b 0x22f645e8678943f 0x1b062f880cd0d81 0x1ba436a84b70d55) (w 0x1b7425886d68dd3 0xe5e1cb85809443 0x288e33f84b10cf9 0x17da1cac395072d))) (q (q (w 0x19d21cbc5db0232 0xa7a45ec67f117a 0x40b94a25855a 0x52c2b482210ae6) (w 0x88625986a68297 0x287a353c7110c19 0x1c4650a89f50a6e 0x289e3d389770c11)) (q (w 0x1a2a514c0550991 0x14dc3474a2b8a6a 0x56c0ae89e2945b 0x16ea30ec61d021e) (w 0x14bc34949e38a6e 0x209c3434a2f8d1e 0x1a3a413c68f0d16 0xf2518c68d0962)))) (q (q (q (w 0x201c18e403d8086 0x28ce25885d68087 0xe1c18b8367090d 0xe6c0214a3590da) (w 0xb8c3854a378636 0x916122890c9473 0x1b4a486c33d0d0d 0x14bc2ed42218442)) (q (w 0x14bc3694a3b8bae 0xb8c4f34a3d8dae 0x29063cc8386947f 0x88425884b70d51) (w 0x290e16a85468443 0x106020803b0abd 0xc72522c24705b1 0xea402e4a4787ae))) (q (q (w 0x2926175871e80bb 0xb3a525c2eb0e59 0x3e447942cf93aa 0x10b2167c8ef059e) (w 0xb642a14a4d873e 0x294627e8a4f901a 0xb3e52582eb059d 0xb3a1b6c36d0e59)) (q (w 0xbac07742cf85c6 0x1ada167c2cf05c6 0x1fba35bc60d084e 0x23dc20c4a5386aa) (w 0x1fbc3ec836c91ef 0x2956175872d137a 0x11d4237872711f1 0x29540bf833108ca))))))) (q (q (q (q (q (q (w 0x2924175872d059e 0x4e437d85c4859f 0x29a52ac427022e 0x295e21784310c9a) (w 0x84a466c8cd0b89 0x214418e421391de 0x29544774a59814e 0x83a3fac7f514ae)) (q (w 0x10bc2188a1b0ffe 0x18443af821314aa 0x26f43058a590fea 0x1adc3ae872d0882) (w 0x84e213860f03da 0xe643fac751014d 0x119c3b584430fff 0xb3c109817f0662))) (q (q (w 0xba43a980350e5a 0x84e17582dd039a 0xd243b587d1090d 0x84c41c83a50f96) (w 0xb3c39685510aa6 0xba43a986b7034e 0x734213895105d6 0x7ac353421385ba)) (q (w 0x84c027805f0b4e 0x1d4c01a872d0aa6 0x73421382eb05d2 0xe44222421385ba) (w 0x171409f83bd085a 0xd421381170df6 0x84e1718212859f 0x412243c1210b9d)))) (q (q (q (w 0x84c52446a781ba 0xd6c057855e8427 0x2544307858503da 0xd40e68753084e) (w 0x1adc16e82e305d2 0xbac22086b30426 0x16ba057ca491496 0x157e17b87df139e)) (q (w 0x1bee38d84270b09 0x1c6e35a84270c15 0x1f7e35c84270c1d 0xb3c29388cd085d) (w 0x23ec2a6875d08d6 0xd40f6871f0e5a 0xdb2167c4270ea6 0xba40e682cf0fde))) (q (q (w 0x1cb447d82dd05c6 0x1f7c38d871f015e 0x1d5c3e487c6815f 0x2c38f872d11f6) (w 0xdb61ac8414859f 0x58c0e087b30a85 0x22ec25388cd9176 0xd9c44d49cf91f6)) (q (w 0x15342af4a1b8636 0x2be17580ae8abf 0x1bec1ad88f10fb1 0x1c7c05783a50426) (w 0x25443af84dc9493 0xb8c3a981cd084e 0x127435b82e905ba 0x1fbc22086b31176))))) (q (q (q (q (w 0xe94387871b0fb2 0xbac524871f015e 0x1c3e0708830815f 0x1062057c0af1495) (w 0x1caa418c35901ce 0x185c359472b86b6 0x15442a986b7034e 0x185e38f87190692)) (q (w 0x254439586fb139e 0xba40e68753084e 0x1cb4171821305ba 0x1bea524c42d0e3e) (w 0x1fbc1aa872b0e32 0x1c7c109842d1492 0x1f4445d4a498e5a 0xd2430b86b7034e))) (q (q (w 0x1bec213871912a2 0xba439581cd0ea6 0x84c2a8855305ba 0x1cb43ec871f05c6) (w 0x1cac03746179492 0x13441c5807505d2 0x21ac23787ef06ce 0x84c3ec84310c2e)) (q (w 0x2924057872d0e3e 0xdb4407461785d6 0x185c1d2872c86db 0x19dc21386008fa3) (w 0x1bec1bf87188cef 0x110c47c82cf0e02 0xe7c05787d10426 0x1c7c30b872d0732)))) (q (q (q (w 0x1f4439683990fea 0x203a057c2eb0c2e 0x230420c4213911a 0x17fa30bc365108a) (w 0x23ba3e8c0af12b6 0x2444b82d5058a 0x64230847108e6 0x1dda230c76b0662)) (q (w 0x150c308875f09ee 0xa433b80f9084e 0x1d7e3e880af11de 0x150c02f83db14b1) (w 0xb6c4a282a5028a 0xef4230871b0ebe 0x273c21888cd0886 0x105c39688fb0fde))) (q (q (w 0x18443de85c4854b 0xa433b84270dce 0x2bc15286fb0f86 0x1cac3ae83bd0fa2) (w 0xa9639688fb0fde 0xe3403a81d70ea9 0x1024003833b0ece 0x10c415283d70796)) (q (w 0x23ec1de87ef139e 0x169a152c42d0e5a 0x1712230c5b5084e 0x4e401a86e70f42) (w 0xd23aac427027a 0x9bc13585c5105a 0x1fc1f084f707ca 0x184410e875501d2)))))) (q (q (q (q (q (w 0x2bc0148677084e 0x10bc3ae80a70fa2 0x1cb415283a5139e 0xdfc380407f882e) (w 0xe94221839f082a 0x111233bc72d054a 0x19dc38d82db05ca 0xb3c3e383d900fe)) (q (w 0x1f7c1cc83a70722 0xa941d2875d014e 0xe7c1cc88f90e5a 0x1c7c39682a5074a) (w 0x2244182803480ff 0x1742152c117099e 0xd40a085c5084e 0xb3e3e8826f04d6))) (q (q (w 0x1bec0a189a905dd 0x1c0c0ec80191046 0x2bc204833b11be 0x76603f872d0e56) (w 0xd241aa83bd0fd6 0x1fc2a88553082a 0x20dc37d44278e5a 0x1116396872b0e32)) (q (w 0xa941e1849d084d 0xb3c216807f03b2 0x1d4a0ecc75d0862 0x75c01a84610ede) (w 0x1d9c381830500ea 0x1104326831d0676 0x11141aa83bd03b2 0x10b435b872d00fe)))) (q (q (q (w 0x1d7421882cf022e 0x76637382fe83af 0x11141aa87d70f8d 0xfbc396854d03ae) (w 0x1d7421882cf085a 0xa961d287fe83af 0x75e03f872d03ae 0x1cb42168a530889)) (q (w 0x2ec14742cf83ae 0xf8427883030482 0xf0c27f85290ff2 0x23cc16780a707ee) (w 0x1fc05781d70e5a 0x50c47e407f8e3e 0x75e0868a0c8177 0x90618d83c3101d))) (q (q (w 0xa20c9c1930ce9 0x1fc057874b05ce 0xbfe173807e859f 0x10241eb86f9059d) (w 0x10b403f84310262 0x11040348154884f 0x17b421285ea80d3 0x197c3f885ce888b)) (q (w 0xa43bc842503d6 0x1ce401a82e705da 0x2bc0988133026a 0x160c213446180fe) (w 0x44438144ff88c2 0x109c18c842d0676 0xbea213c07f09fe 0x109c21844ff8a5a))))) (q (q (q (w 0x2dc0478026884f 0x109432f4027816a 0x1742047c0af0cc2 0x13ba2a9c5cf084a) (w 0x17b629487f90f7e 0x23c2a982ad0ec5 0xd408b854d13aa 0x109c03f8131026a)) (q (w 0x2944121873c8a9b 0x23dc38c80e300d2 0x2754167888b14a6 0x4b4213854d085a) (w 0x19aa2a6c07f026a 0x19de32f85ad0c72 0x2bc01484250325 0x154c1738193811e))) (q (q (w 0xd4098812d088a 0x1184529889a8d6f 0x1534213842d07f6 0xd2213c431059e) (w 0xc1c4ea44618f22 0x215c03f454d89fa 0x1bee15284268dcf 0xf5c37386b7085d)) (q (w 0x109c03f81130426 0x118439c46b7859e 0x4cc09a85530fda 0x1dec047807f0262) (w 0x8f8d6e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,116009685147786),(15,1044962118284271751),(16,128106460790951),(18,279048158010132321621127127005903496290314),(19,9135366580454382876364234625415968725275754283025),(20,12483739734),(26,12885680192),(30,114363102224523),(31,119309226336310),(32,1035941724151701638),(33,9150670554528199868616),(36,797222905616375946),(37,16712081568),(38,130302598029450),(46,1085487920612253835),(48,932325396946477086),(52,8375758671996754477194),(54,13892845713),(57,24181209833117721066348558),(63,1294431),(71,136353267589215),(72,2028404386284037923462673126735878),(80,11677712430),(81,2271889873848535090615370251567138),(83,14228791503),(85,55616823422433217888854151),(87,1499231),(88,4501523500931586908202),(89,132505044336838),(93,7600927841617707393039),(95,2028466291749516073564784185065478),(111,7121294492848293650486),(117,16711418009),(118,116562259992776),(119,981886983952621703),(127,61661120465599488792330378),(128,1253521),(131,923341288442667156),(135,92918531571846),(137,16174973137),(138,4280162589091381600311),(155,10537345169),(165,2312447264809442618846977190068263),(166,194621209395299),(167,91819019944070),(168,95669055742090),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,136353200472216),(173,95117554827398),(174,99515601338502),(178,194621209362531),(184,10847144907794660253702),(185,10847144912192706764806),(188,1044962120432017577),(192,8523413684433464967302),(193,130304611541130),(194,1085497266461483177),(199,70126220951324129169359015),(201,7600896280130190811161),(214,4169459582458711498769),(215,463919145969926223),(217,247606446115881701447854997532),(219,515045623493308057539496787994),(221,1085481323207401670),(222,15906513073),(223,1040448076048335047),(225,1080969473349263407),(227,33550089841283958229434394),(228,4095429416182511689750),(230,12886425686),(235,1067473521968685215),(236,819742003801022487),(242,16174522513),(252,3984978655114472939567),(255,12953460790),(256,16712081601),(258,16711778464),(263,14564335804),(264,1080969475564880016),(265,120410617815246),(272,15436726383),(273,11289920815357093109778),(275,136903694672053),(278,1094477525801844870),(279,837769598330101906),(280,1089973376620331187),(281,1089971177462849682),(282,1067411942136045615),(283,837771247731761298),(285,14698143901),(288,133605361361102),(290,1482931),(293,1121523863249158325),(296,13893116049),(301,9187564043226314375342),(318,8929151952371149299727),(323,136903694655641),(325,16711819471),(330,16711409817),(331,1540256),(338,16309166287),(339,1094498968963555515),(351,247606446115881701997610811420),(357,16108011631),(359,1785951),(377,604188189753721874775044161715),(383,1531999),(387,75264635255000071962632344),(388,1121528812930728141),(391,2028466290842674116885172300431366),(392,4058644027621698166801),(393,194620672491619),(394,986407629701628108),(404,12027736546106405347334),(409,1040455772562309254),(410,111611974123661),(414,1035933472713662528),(424,14228791441),(427,8523413694880838959308),(430,1089991520575668428),(438,120410617790603),(439,62871780364736984255660168),(442,4722911466807431200800),(449,132505111339181),(450,1704025),(452,100063813263414),(458,122407908650548009959440401),(459,8928926776787827171359),(462,116562259992721),(465,98968060395688),(471,132505379938449),(474,1085494517279621265),(478,14564294809),(482,16174547089),(484,1094494568299462824),(486,113261912383542),(488,166077735810094322447788948107276836995106),(490,112434824135641616947281972),(495,1103480874954039442),(498,35063091947850996377903154),(507,136903761993935),(527,517963990832963654),(528,4243215057748501389391),(529,4243161012903637934105),(531,1704031),(532,576527830096666655),(538,16174538897),(541,136355885244595),(542,396364601467789343),(543,37178785865093753489162280),(544,1884387),(545,1982691),(546,113260167421980),(548,33853944681719847509622818),(553,36574064790958443220901926),(556,869283249371987984),(557,1062916589987053650),(566,119861331747017),(578,614073271440088705760091176990),(579,7600743148397011410975),(580,131957033476281),(586,576523981604765787),(591,576527827814703135),(607,20106601897586841678289148997976522786),(609,4722875446807444717585),(611,12483256435),(612,481917598943272974),(622,486447590205251631),(624,576519582484226095),(625,14027292832),(633,770176012641493006),(636,1675403390463148084),(637,13892821145),(639,74960116115567355575533600),(646,136355684122836),(656,83566574952471),(657,113813010899089),(659,136355683500185),(662,1116992773347090489),(664,247607957310063223079140941863),(669,14757949264401084923962),(672,15435948079),(678,9187573042176278667416),(681,113259898986520),(686,117570471193471488694116358),(687,460560848034297685017696337952),(688,14315123789751604543522),(689,396364600662482975),(690,14942159955973048975366),(691,15089887040847405711394),(692,14499591230488700059682),(693,14794739135668052885538),(694,3187043),(695,14647165200672710262850),(696,120410416038027),(698,3186995),(701,134156257697949),(702,3285347),(703,3318087),(704,14942313105852063088706),(705,1646752),(706,711649014735487006),(708,1035926881885814886),(709,1089951383434608754),(710,1080962878159519856),(712,16711647413),(713,133054732320879),(714,810742502202245148),(717,1116991675178483832),(718,80273610948714),(719,122408203798455938494070850),(720,133606502326483),(724,1121529913046417620),(725,4722875425365692776465),(739,8043600130098720235574),(752,133605831172309),(753,4722875425365692899360),(758,616567893005251421378190950552),(765,133605831123122),(766,4464404830053214715921),(778,837769589873303595),(779,986407079677370555),(781,819735405792378934),(782,837749804301860987),(783,1062919885166084128),(785,927840490828922958),(786,1085495617529675945),(787,98967590600790),(789,981883686357368922),(790,517963990832963606),(792,16376144033),(794,100063007858742),(796,508963937799643153),(798,136903694819512),(800,819754099772031030),(802,927841586246377526),(803,1085497266528444559),(805,65591752850455355970519184),(806,133605831155925),(807,100067302621214),(808,131953610055734),(809,8560329690570564231190),(811,16308936861),(827,72543150055170422816120886),(844,14228775001),(851,8080520683829603762316),(856,981884780364947479),(857,1094498968963309715),(864,8486484144393913065499),(867,16242131067),(883,14497095775),(884,131956832059503),(885,119311240405195),(886,2170465435547780508135207559380998),(887,4058499894839557218321),(888,4722659247634904252433),(889,4722659249284238778385),(890,932357836364963985),(891,4722875425365424341009),(892,120410617421983),(893,16309149791),(894,576521231751929915),(895,132506722099376),(897,977397681265098894),(898,4464621008333423632416),(899,8855139778499468304443),(900,114363102093451),(901,14631256187),(902,1085494517682217105),(903,120410281861259),(904,1116994972370821209),(905,1080959577744744497),(906,14698152090),(907,136905506832562),(908,14698496147),(910,55314591967526261657600136),(912,864771402066083904),(913,13893214368),(914,13892845721),(915,120410416455834),(916,15839469781),(917,120410483581067),(919,13825294431),(920,9150670557827942441133),(921,986407629634551968),(922,1116998272918667321),(923,136905506881720),(925,1121528813870252237),(926,136905506963634),(927,1116998271308406814),(928,1121531013564801240),(929,4058576456033222516753),(930,136348099592257),(931,136905507012824),(932,136352327802993),(934,8892371088853662244999),(935,1085494517078286505),(936,133606770647244),(939,120410617798795),(940,131951999442974),(941,113260301770782),(944,132505111175335),(946,977328953398583327),(947,132505715417264),(948,16107552879),(949,1040445877024571527),(950,4501487472134567878682),(952,4722911482202070384665),(953,517946946456313882),(954,8486484158686758821927),(956,113261375381550),(958,16174932128),(959,4169446095851568226321),(960,1116998267818156087),(961,4722659249833927499793),(962,98410049232918),(963,851250702679736352),(964,91812979466262),(965,72846488431803294284185632),(966,1116976274834137143),(967,1116994973847191595),(969,120410617634975),(970,463901551636111382),(971,4722911482202070376473),(972,132505379938511),(973,4501523500381562552346),(974,4058747597217444741134),(975,4722911454162376327200),(977,4722659249284775673885),(978,136905305530572),(979,711654509138894875),(980,958525),(981,7084261359569871495198),(982,8744333213820420489264),(983,4169459582458711384078),(984,1121528813870096557),(985,1117027414004408500),(986,463901001410535438),(987,252231819058208793),(988,544965794837291033),(989,517946396499173398),(992,8966135548799832473746),(993,120410617634963),(994,1933493),(995,16376529100),(996,134706416476306),(997,1085481323139809415),(998,16376537293),(999,1085497268072218825),(1001,851250702679670816),(1002,132506722107441),(1003,1103452285570842680),(1004,16175005903),(1005,16308994229),(1006,1049409090042396728),(1008,13959946397),(1009,16712040661),(1010,13825335343),(1011,100065758928919),(1012,544983389170819097),(1013,601704451177271382268898533450),(1014,1116998270905163831),(1015,16711885004),(1017,119310837670022),(1019,553978492321464352),(1020,136905573990569),(1021,6715398548333900587023),(1022,553991138517336086),(1023,133606770614479),(1024,1121530463808970936),(1025,6973675491067398676618),(1026,13758898321),(1027,9150670554527931408584),(1028,127007620407462),(1029,4501275802401184669725),(1030,1999021),(1031,120410617790668),(1032,7449788463),(1033,544971293066723360),(1034,1080982672120594589),(1035,549501284328915009),(1036,1103452285570973784),(1037,1085497268072095913),(1038,1121528813870252208),(1039,132505110650929),(1040,72845455022300008735309849),(1042,16174653597),(1043,539804123892235168400072507418),(1044,133605831123154),(1045,544997684231815238),(1046,13893116057),(1047,9187577559523492823249),(1048,120410282090635),(1049,8486439136441965019275),(1050,14228775072),(1051,114363102478471),(1052,132505044336775),(1053,1035942277397692616),(1054,396364600662286361),(1055,4501415429385480650778),(1056,1121523315976560841),(1057,69521278345119850548519112),(1058,15906570445),(1059,1121523315976634537),(1060,1121523315976364201),(1061,1044962122311254216),(1062,1040455772629557383),(1063,1121530463808970968),(1064,936862535436583047),(1065,1121528812863660241),(1066,16712098028),(1068,4722659249834531463193),(1069,396364601467985990),(1070,133605360902291),(1071,136905506963666),(1072,1121529362820833482),(1073,576527829694136399),(1074,391843957598208031),(1075,16309387477),(1076,38689684907728951159545881),(1077,1121528814205984976),(1078,981899081869263046),(1079,7489927593560938135594),(1080,8486484172988263006408),(1081,4722659247085215547417),(1082,1044962122311344334),(1083,1040450824424702118),(1084,950327147246575638),(1085,13758603409),(1086,136903761952921),(1087,4868209151535460296665688447377425),(1088,8744779075131332714570),(1089,10671087680),(1090,12483256406),(1091,15839273147),(1092,576521232624369723),(1095,72846303964404896910131344),(1096,72846488431799445993488416),(1097,508942495779250208),(1098,120410818969754),(1100,8855274904080005603375),(1101,133055605539018),(1102,16376094877),(1103,14697521227),(1104,136905507012792),(1105,120410080534685),(1106,1080983764786307162),(1107,91819019985034),(1108,1094495119666118810),(1109,1098948682185113632),(1110,64080005226082965445083276),(1111,1085487921216766156),(1112,1121528813870399654),(1113,131955220668523),(1114,1117025762723635405),(1115,127558852821031),(1116,132506990543021),(1117,136355684122841),(1118,539804123670820196319895175182),(1119,1044962121035997319),(1120,15839223963),(1121,851282042989060128),(1122,130305752416427),(1123,136904768413877),(1124,15839223981),(1125,16174973088),(1127,16711639221),(1128,136355684163789),(1129,576525078096183328),(1130,1089991520575693005),(1131,127008761233513),(1132,1121529912375042229),(1133,1121523865061089449),(1134,1121523315305275561),(1135,1040450824827379878),(1136,4722659249833927507985),(1137,1121523314097201318),(1138,1121529914052772018),(1139,130306826453197),(1140,134156593365165),(1141,1121529914053001416),(1142,9187573055922657452232),(1143,837756402579759239),(1144,1035947225267167434),(1145,16711803040),(1146,9187568540228267925657),(1148,136905305456840),(1149,133055605498061),(1150,927828394320977935),(1151,7600896314770914394139),(1152,8855274911783164182555),(1153,1089970077414260850),(1154,837768498281513018),(1155,129756936372424),(1156,1099010816068944045),(1157,851282596369686674),(1158,1035941176878358592),(1159,1044962120431968425),(1160,1121523865060974745),(1161,130306356682952),(1162,16376529105),(1163,4538295406734017486879),(1164,1121530463137489065),(1165,810742502202261534),(1166,463918595744325646),(1167,1085495067773624465),(1168,864790096045736000),(1169,1094495119397306507),(1170,132506722140336),(1171,977351496004698168),(1172,136905507045564),(1173,1121528814205984944),(1174,16174776493),(1175,1085482420772519966),(1176,8080619762471717273746),(1177,16175005908),(1178,1121528809910419486),(1179,8043492043707663343646),(1180,16711622837),(1181,1121531013564604623),(1182,62265509529859517418168362),(1183,132506990616785),(1184,9187577554575019221164),(1185,810742502202146832),(1186,120410617634973),(1187,9150422813659485626426),(1188,9150404799260976144438),(1189,1080981022584717456),(1190,1085482419764977679),(1191,38689795687284129957158929),(1193,4243161012903638130719),(1194,134702188298408),(1195,36876296268389995665547306),(1196,124806650757288),(1198,14027432124),(1199,134703866249397),(1200,98967590600871),(1201,105560565874735),(1202,1116992773347287094),(1203,1035947225200017569),(1204,136903225057464),(1205,8855148803289835233310),(1206,1121521114201645228),(1207,133054732394574),(1208,98967590600810),(1209,8486430115490425069607),(1210,4464630029828476887065),(1211,981870484633411611),(1212,486447588594638895),(1213,16174915772),(1214,132505379864764),(1215,4243237584543737667631),(1216,75264524642109965081100456),(1217,481918149437243418),(1218,1085495067438088337),(1219,4058639521273291726862),(1220,3800421135787424604191),(1221,391843957598109727),(1222,4464621008332886630425),(1223,4722659249834464370713),(1224,355810761995763743),(1225,9187519004480322003148),(1226,1121528814205804751),(1227,136355549028417),(1228,8486213926217247629345),(1229,9187406391946964574286),(1230,1117027412326547608),(1231,9150688574974358585496),(1232,106115557032059),(1233,75264635322574957832405161),(1234,711616023278788623),(1235,122406174417886809864421391),(1236,133605361148051),(1237,1040445877024596103),(1238,136905573728409),(1239,950361788171845811),(1240,16309199036),(1241,119860592861262),(1242,131955220668463),(1243,4722659247634904244241),(1244,47283362340895),(1245,9150404794861318774800),(1246,126458535731405),(1247,614073270923579871696223854624),(1248,7600923328665922953231),(1249,8855419025868774957083),(1250,1121528813870317752),(1251,136903694917816),(1252,3800385093794521276447),(1253,544971292731113504),(1254,1085494517749383337),(1256,977344347165614102),(1257,133051511169054),(1258,16712097980),(1259,1022417731935420554),(1260,8486213872887242481694),(1261,9150512902143969075257),(1262,74960116241692341310070841),(1263,65893541236683935987531798),(1264,864793391291850816),(1265,79173092073488),(1266,837768498281513083),(1267,16241868923),(1268,16241352790),(1269,16174817453),(1270,113262180917326),(1271,124807523311784),(1272,9187528014429362331837),(1273,102264782938136),(1274,136351925100664),(1275,102265185591326),(1276,136354072584312),(1277,102266796204086),(1278,1080966172666880043),(1279,7600896314764337471503),(1280,981886983549706264),(1281,981886985562972214),(1282,9187573047673702678696),(1283,136905506693288),(1284,131953878589552),(1285,126456320450662),(1287,9150512881256066572303),(1288,981886983012835344),(1289,72542412014223955658661931),(1290,1116994972370542650),(1291,1089991520911261856),(1292,16174547097),(1293,133056813555917),(1294,4169428079254035374094),(1295,83571004751961),(1296,133056342933615),(1297,126456320352314),(1298,851247403742085146),(1299,981871590654828571),(1300,3947959048583220944913),(1301,981890280138301504),(1302,105561371181115),(1303,133053792870464),(1304,126456723005504),(1305,83570333638680),(1306,74962293182698311858643142),(1307,9150670554527864299720),(1308,14631231611),(1309,133051108515864),(1310,133056343007334),(1311,16241844347),(1312,1085484072322023622),(1313,134156257763485),(1314,7084401006901038776476),(1315,119311173255368),(1318,14497210569),(1319,1098983874678390940),(1320,9187573028982407725212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d43bc82ad0ed9 0xdac21282ed0a8a 0x314071831d0052 0x160c217871507ae) (w 0x15443978213011e 0xb3c213807f015e 0x1fc1358882811f 0x2bc21383a50cd6)) (q (w 0x8740718680884b 0x13dc1ec83e5082e 0x1bec3e384250dc2 0x1ae4371866b063a) (w 0xe64167807f015e 0x109c047839f074a 0x38c296855e87cb 0xd408b812d0262))) (q (q (w 0xf64373842f082e 0xf943e380a707b6 0x23c1cc83a5074e 0xb3c213807f015e) (w 0x11140c98034811f 0x154c03f812d026a 0x2be1b58854806b 0x10bc20987ef10c2)) (q (w 0x109c10980350e2a 0x109a01ac2cf011e 0xd20c9c08f0516 0x23c14a819305fe) (w 0x1fe2aa803580fe 0x1b6a047c7ed0cb5 0x16920c9c8b3095a 0x17ba109c123023a)))) (q (q (q (w 0x180a145c609023a 0xb3e2f485cd0232 0x1a3a17fc1210b85 0x1a321f2c6870966) (w 0x282212c687096e 0x109e01a87e505be 0x1aa2222c47b11b5 0x10c20c9c8b30326)) (q (w 0x47417f4461827a 0x103e01a840e85ff 0x1a1c30281230b65 0x1a1c2ac86ae8aa3) (w 0x1b242ac868a8aa7 0x1d244cb86908aab 0x169601a86fc8abf 0x170e36f85570db5))) (q (q (w 0x1ade36485570d89 0x1b9e30985570c1d 0x110237dc7070d21 0x49c2ef46fd9346) (w 0xb3e16782ff0b8a 0xbfe2dc816d0b59 0x11920bac17511c5 0x5b433547018322)) (q (w 0x4a42d347078daa 0x14d42e9471b8bbe 0xe24331471f8bae 0x1cb649b860c8713) (w 0x1c6a397c9591409 0x12cc36f471b8426 0xf9a3a4c6af0e73 0xd420643e7806a))))) (q (q (q (q (w 0xfae01a83ea881b 0xfa21f6c03507d9 0xd420843e9806a 0xde601a83788823) (w 0xdda1bdc03506f5 0xd41be4377806a 0x125601a849486fb 0x2222050c0350141)) (q (w 0xd4270474b806a 0x1d4e01a886289c3 0x22f23aac035102d 0xd4413475d806a) (w 0x20ec1b38842806b 0x1fba3afc3a5099e 0x1db621687638612 0x214a3b7c2e10c21))) (q (q (w 0x1db63b6811307f6 0x7663f381d90bfd 0xfaa3bbc2e70289 0xeec1f44779813e) (w 0xdde1a483768ef7 0x4e00d8013068d 0x6e20a834906f1 0xa7a3c8c3230ef1)) (q (w 0xefc1f647a192ee 0x1efe16e80288f7b 0x16d23e8c2df0141 0x1e7430547df934a) (w 0x1fb617686108fcf 0x2823f8c2ed0141 0xab42f147f585ca 0x205e283884e8bc7)))) (q (q (q (w 0x21aa411c3ab0e75 0xba405048278946 0x215e08b842e90a7 0xdea430c05b10a5) (w 0x20c082486380b6 0x22264e3831c9107 0x240a445c2e30cd9 0x984378488d8946)) (q (w 0x10bc169820e912f 0x22ce08b8431022e 0x1b5a45ec4bb00fd 0xdec0b3844f08ca) (w 0x7bc13e81d10986 0x130e35684ad0b7e 0xe5e45983970edd 0x10c236bc53103a1))) (q (q (w 0xff4217476f822e 0xe5c08b876f0226 0x101445a83bc9167 0x404218842f1296) (w 0xe5c08b87251166 0x11a418f84c2872f 0x1ab413e863906f6 0xe642ac86e1136a)) (q (w 0x10141de86e50756 0x1954218842f0722 0x48c308811705da 0xe5c34981010b7e) (w 0x176c09087ec84fb 0x130e1cb869304fa 0x19540f684350dc1 0x16fc09086110986)))))) (q (q (q (q (q (w 0x1a4c13e85db0256 0x12742a344c3872e 0x9d417a84c1055a 0x1fbc2ad84af0dca) (w 0x1b841c8835107b6 0x45c21a8431085e 0x16fc43d81210c22 0x176c09385f70256)) (q (w 0x1fc41cb869304fa 0x176c09086110986 0x9f61cb869304fa 0x9d42a488d30ee1) (w 0xdd62a4837485eb 0xca1cbc2db0d25 0xdd403f4033868a 0x176c13e82750ab2))) (q (q (w 0xfbc1fd83fd0dca 0x1fa1a2c6dd096a 0xfe441044c39442 0x1d5625787548c73) (w 0x10623f6c4af0359 0x47c2e648b381c6 0x23361c9837a916b 0xde2469c4f70ee1)) (q (w 0x238e2d889c10726 0x180a47bc21d10c9 0x2741f649378846 0x256e1a786da92a3) (w 0x26962a489978822 0x105243ac44310e9 0x152c188437786ee 0x1dc01c804c939f)))) (q (q (q (w 0x7f41b740398716 0xdbe484820c80ef 0x242634285590ce1 0x281634985590dc9) (w 0x1492506c7d90abd 0x156c3494a498a0e 0x2943de4a4b8dc2 0xa3e175828e8f7b)) (q (w 0x141c41789951419 0x28341d0839b063a 0x128423c8870932b 0x11e6267881d09a2) (w 0x2482438c9950859 0x2824cac58d0ab6 0x28323cac2ed0f2a 0xe7c1cc831d0f4a))) (q (q (w 0x292a1cfc871085a 0x26523d2c3bf0ea2 0x4c3e54871848e 0x1f2e200855e8027) (w 0xc6438181110289 0x100c19f84310676 0x15643474a0d873e 0xb243534a538dbe)) (q (w 0x1c04a84c91212 0x284106806f02c2 0x2482037c04f03ba 0x105a353c59b0ab2) (w 0xb540ae80d91106 0x1bc0fd806b0d4e 0x100c50687e114a6 0xc6438187670802))))) (q (q (q (q (w 0x128c19a835b0676 0x1f2c19f83430996 0x1f2c520846d073e 0x1ae1cf83190676) (w 0xe3407c810b0289 0x150c1d28431077a 0xc741eb841707b6 0x1be035839f06aa)) (q (w 0xef407c810d0289 0xdfc1ed85430862 0xc741eb841700de 0x1be1aa806b073e) (w 0xd5403787ef0abd 0x914277406f873e 0x22cc387806905b2 0x275407c84a5028a))) (q (q (w 0xc74218885509fa 0x106438c80a71136 0xe7c2af840507f6 0xf2a034c06f00d6) (w 0x105438c83d711da 0x1a4037806b073e 0x43c0ae86a681b3 0x1cac38c810b82b6)) (q (w 0x1a406c83a51072 0x15642e6406980de 0x734037c83d0bba 0xf6c0a285430592) (w 0x223c39f831d077a 0xe7c1f7806700ca 0x1961d2806b0862 0x177441e81110c25)))) (q (q (q (w 0x3662ac83ef07fa 0xdc409c8049099d 0x12618e84090942 0x3662ac80d90d79) (w 0x56e41e81110c05 0xff406c86890b9a 0xe7c1f780650092 0xe2c059831f1076)) (q (w 0x1261d2806b0862 0xfec41d88230639 0x1ac1cf8049074a 0xe2c18f815a8093) (w 0x156c34485cd070e 0x3b4218840507de 0x1ac2af839f07f6 0x44430740658092))) (q (q (w 0xe1c1c5831f107a 0x10c403286b90bb2 0x157c1fd840501da 0x1ac1cf83ef0092) (w 0xefc21c845a8093 0xd9c42a80659496 0x1a2c34485490fde 0x2ce1cf804900d2)) (q (w 0x132c28f847b06dd 0xe7c1cd84a108f2 0x1a3405987ef00d2 0x210a059c1c5073e) (w 0x3662af8a37074a 0x124034806b0166 0x292c17689368167 0x1fbc2e6836710aa))))))) (q (q (q (q (q (q (w 0x1a2c34483ef080a 0x2841cf804900d2 0x290a088c68f0166 0x132c49081450a3e) (w 0x12840fb81fb05da 0x10143f784310ebe 0x1ac1cf8069074a 0x44434780b30142)) (q (w 0x124034806b01b2 0x1a403580d88167 0x1d8c1cf40d98092 0x19436d411181b2) (w 0x44435c86c50daa 0x15243f7836710aa 0x2cc2ad804900d2 0xfec07680d9073e))) (q (q (w 0x19606c806b073e 0x4b42fc85590bd1 0x2ce06680d50e7e 0x150c06cc2c90eed) (w 0xefc059883e8223 0x152408881cd1212 0xba44bc80a08223 0x12745298909045e)) (q (w 0xf5c278824510ce 0xe942188111140a 0xc6c1af800b0abe 0xd241fe80690aaa) (w 0xe7c1ed83fb0092 0x281427885430546 0x15541d284310222 0xf5c1fd83fd0abe)))) (q (q (q (w 0xd24034839f07b6 0x223c2af41118092 0x7dc3e286a682b7 0x133c265847302b6) (w 0x10241d283bd06ce 0x124035839f0abe 0x19c20adc11100ca 0x17a20aec6810ab6)) (q (w 0x20fa19fc5f50ab6 0xdbe2a483bf019a 0xdc6345855b0d89 0xdfe307855b0c05) (w 0x20fc19f80d50fc2 0x3b21b7c3bf06de 0x572035c11100d6 0x292c06c81cd06de))) (q (q (w 0xd9c1b888550a8a 0x1ac21887ef1046 0xd24032815b080a 0x15241cf80690092) (w 0x17642ad85cc8093 0x1a242ad86b880cb 0x21542118a4a80d3 0xe1c1aa836706e2)) (q (w 0x194034883d063e 0xfbc3f7882306fe 0x10c409f8133085a 0xc6c204406b8092) (w 0x1f3c48340d9862e 0x44603a870281db 0x56e18e83b50676 0xd244bc80770141))))) (q (q (q (q (w 0x127402e8415009a 0x21b418f806e809b 0xb140e68909009a 0x56c1ed83d70a86) (w 0x294c07684a30d4e 0x1cfc386803301b2 0xfbc4d5806b0abe 0x4fc09d8133085a)) (q (w 0xca02ec0490862 0xb64477804d02c2 0x4fc09d81331212 0x294c39484a30092) (w 0xd7c20b83db0a86 0x17421889671066 0x10b41eb83190636 0x82401c40338abe))) (q (q (w 0x42c353805f0056 0xd7c01987c3058a 0x1ca441985430946 0xc6418d83db07ae) (w 0x157c4b380490276 0xae02e8431085a 0x102419d81110ecd 0x4fc216855f0056)) (q (w 0x292a015c0490862 0xd9c1b88855077e 0xc741f48967137a 0x19404e840107f6) (w 0x124099837f027e 0xac3b183ef00d2 0xae216843100ba 0x1a22019c3a70091)))) (q (q (q (w 0xcc01540398e8a 0xce3f78a528057 0x12601587ef0aa5 0x1b62026c76d1409) (w 0x17634685590fde 0x21d202fc3ab0fdd 0x3fa035c02b09aa 0x8bc04382d90016)) (q (w 0x150c17482e5048a 0xedc0358a0509e2 0xf741ed84c50946 0x17c21588cb07ae) (w 0x232a035c3ab127e 0x1ac220842b0c9a 0x134210803880df 0x1554035805d00de))) (q (q (w 0x17c46583d7101e 0xeac1f7802b0092 0x283c1bc405f8856 0xde2035c54b0ab2) (w 0xd3c035806f9382 0x124019880f0aaa 0xe44015854b07f6 0x17c05083b70756)) (q (w 0x1faa02fc11307ae 0x15541a7854b0a92 0xcc024802b101e 0xfec18d8867093a) (w 0x27c32d406b87ae 0x27c33740778b9a 0x36603b85590bba 0x127417189791211)))))) (q (q (q (q (q (w 0x284019834f1176 0x107c18f846702fa 0xff431680d90886 0xe4024842100ba) (w 0x1554035804d07de 0xfec01583d7101e 0x14b404740338636 0x1ae15987728093)) (q (w 0xe41ae84210aa9 0xac2a983ef00ba 0x19bc2ac865a811f 0x23c221835681db) (w 0x134019802b11a2 0x17c18487ef009b 0x3e416c404d809a 0xcc2268042811f))) (q (q (w 0x10e1a1805f0eda 0x3e636c85590d19 0x3e423983830d4d 0x1f143b6805f0086) (w 0x10e02f84cb0a8a 0xfbc3c8865300b9 0xcec1a1802b0aa6 0x1240768033063a)) (q (w 0x1db41de803901b2 0x16c21a873e80bb 0x3660158553141e 0x1db41de805d0bb9) (w 0x3fe0ee876681db 0x1e3a085c033063a 0x2842a581cf05c6 0x364076810b0eda)))) (q (q (q (w 0x2843b680430942 0x1734175805c81b3 0x12841de80d90ab2 0x1194486405d8086) (w 0x1cfc4c8883d02ce 0xac2a983ef00ba 0xc7419d83430072 0x15642e680a10066)) (q (w 0x10c25083bd01b2 0xcc18e80ff0eda 0x51202ec0430942 0x14142a182d505da) (w 0x247c3b381fb0d4e 0xef418e834300ba 0xcc02184a30942 0x17c218804d0eda))) (q (q (w 0x215444085a88067 0xfec2a585490087 0x13620580330abe 0x1b5202ec2e90cd5) (w 0xfbc1f4405f8ab6 0x1344e88a4a81b3 0x1360198069069e 0x1da02fc05f0d19)) (q (w 0x27c02e855b05d2 0x10140328069009a 0x10c2026c0330abe 0x1de099805d86a2) (w 0xac2a588e30d21 0x1dc02680a1069e 0x194034809d06fe 0xcc2af83fb080a))))) (q (q (q (q (w 0x156c175866a809b 0x27404f837f009a 0x157c034840500ca 0xfbc1df83e90066) (w 0x292a026c03300d2 0x152c2a4804d0086 0x102c019855f07f6 0x13240ae4043869e)) (q (w 0x70c02a82e70066 0x157c1fd80770b7a 0x1362ad87f10066 0x17a076c77b11cd) (w 0x20f418f832308ba 0x215429f84430a3e 0x1341bf809d01da 0x1014032806907de))) (q (q (w 0x1f2c2af83fb063a 0x136019804306e2 0xc7c07fc45d1219 0x1941f7802b107a) (w 0x147c221804d080a 0x10c1b88a1b0a7e 0x1a43e583fb063a 0x196a085c0330abe)) (q (w 0x1e4c175815d0ee6 0x105c06282ad1496 0xfec18e8a1b0a8a 0x44601987cb0abe) (w 0x134088810b06fd 0x42e019804306e2 0x1c3f980ff10b5 0x147c08583bb0796)))) (q (q (q (w 0xac2218a1b0a7e 0xfec18e806907de 0x10c1b887cb0abe 0x10c2026c033009a) (w 0xc7442a836b03ae 0xcc3e5855f07f6 0x42e04e80ec81ff 0x13442a80ff06fe)) (q (w 0x1a41f7804306e2 0xfec18e840500ca 0x10e01987cb0abe 0xac343855b0d55) (w 0x10c2ad86da809b 0x10c3478033009a 0x10ba019c033009a 0x2fc1bc40438276))) (q (q (w 0x273c192832107d2 0x1a3a07fc0530a96 0xd2088c6910efe 0x102c01585490f4a) (w 0x32c21683ad06a2 0xd60198043067e 0xd601a81110b61 0x3442c3841d081d)) (q (w 0xde41a5830f0ade 0xd601a806881a3 0x16c4088c05306f1 0xd241c8854b06a2) (w 0x21c20adc033085a 0x225440685290ff2 0x157c019815b0a0e 0x58601a83710832)))))))) (q (q (q (q (q (q (q (w 0x157c1d983ad11f1 0x23e20bec033085a 0x21541a081c3908a 0x5f44a583cb0e8e) (w 0x10b42af802b0112 0x4fc18340898066 0x56c283894b0a86 0x157c0158089082a)) (q (w 0xd4217842d06e2 0xde2044c1610066 0xe442a5834910c2 0x24820b0c033085a) (w 0xf2c27e88d9101a 0x24340be88dd1296 0x105438c83bb07da 0x157c015808902c2))) (q (q (w 0xcc01a842d06e2 0x56c44d408980d2 0x404141894b0e6e 0x27405285cd0cb6) (w 0x157c01580690112 0xcc01a842d06e2 0xd4176837e806b 0x22403780a08113)) (q (w 0xe44015854b0692 0xcc2178133085a 0x2942037c03506fe 0x10bc2af854d11b2) (w 0x1bc459889b0066 0x4b409881331296 0xcc015842d085e 0x1fc2037c03506fe)))) (q (q (q (w 0xac2a5837b1382 0xd4175837e8113 0x57427b811482b7 0x292c32d82e70a7e) (w 0x1bc345803506fe 0xa3a037c06902b6 0x25a429285090e02 0xee409884750672)) (q (w 0x157c015842d085e 0xcc422803506fe 0x226486808882b7 0xdfc015806f02b6) (w 0x1a442d88393006a 0xdfc015808880df 0x1a442d88393006a 0x23e4422853e8113))) (q (q (w 0x1d1c27e808908ea 0x1be2af803300de 0x1bc044c133085d 0xd6019803506fe) (w 0xc9419080bf1349 0x14c188837900d2 0x4e41bf85bd1386 0x18cc2a581310202)) (q (w 0xe4401a855b0d9a 0xdc4019842f085a 0xf8c1f980d080df 0x27402980f101fe) (w 0x152c2a4837f028a 0xe44366869d0c66 0xdc4019842f085a 0xc84192806f00ca))))) (q (q (q (q (w 0x2fe01a855b0b7a 0xdc401a855b12b5 0x28402a837881a3 0xe442a580d105da) (w 0xd42ad85bd085a 0x265a05fc033017e 0xd441bf89c30f4a 0x2fc0998043075a)) (q (w 0x10b401a855b0a92 0x2fe1b88033085e 0xd441bf87a512a1 0x10bc2168133075a) (w 0x1543f840d18066 0x16f44e7837f06f6 0x156c2a580bf01a2 0xcc2168391006a))) (q (q (w 0x1be037806506e2 0x233c2a182c71329 0x1bc35c40bf8abe 0xd72037c0350ab6) (w 0x203427e889b06ca 0x157c0158939132a 0x346019842d00de 0x4ce4b488d50771)) (q (w 0x157c01580d10e6e 0xcc216835100de 0xac146813281a3 0xcc3fc84fd085a) (w 0x1e541bf41338abe 0x27c02f8323139e 0x9840c8866b08ca 0xce41a0896911b6)))) (q (q (q (w 0x1a444d8365063a 0x1fe427e813300ca 0x157c1a885bd01a2 0x10b41c880350ab6) (w 0x291201ac06f0066 0x203429487f9017e 0xd440a85070a86 0xd62af80330056)) (q (w 0x17e1df82e70399 0x2422032c12d085d 0xcc21780b305ce 0x204122809280d3) (w 0x24cc28183e109e2 0x2814032842f0262 0xeec02f876d0066 0x1be4217405f806a))) (q (q (w 0x1db4037c0330aaa 0x17e01a83bb00be 0xd2040c4c50859 0x24e52480331266) (w 0x20601980350102 0x21aa049c0330125 0x1d0429f40b38226 0xcc01a80810126)) (q (w 0x24e015884a8103 0x1524208808100d1 0x1554529834f00be 0x72c3f8405f8102) (w 0x152448e8455092e 0x1a621c83230a96 0x1314034809301f1 0xe45298443093a)))))) (q (q (q (q (q (w 0xe441d883d90a7e 0x102c037842d1266 0xd404084d500be 0x7e42aa405f8066) (w 0x10bc08683b11152 0x28417389090066 0x20402f8a0505da 0x1a601a84a1093a)) (q (w 0x219a037c0330859 0xd4037811300d2 0x294c040805f140a 0x15642d8405f8102) (w 0x212c07c40698b82 0xe401583110646 0xf0c22183b700d2 0x6c1ec853f098a))) (q (q (w 0x17c39f83910762 0x6e01a81130a96 0x15541bc834f14a5 0x10b42a583910036) (w 0xedc216401b8066 0x1cfc00d805300d2 0x6e02f80350066 0x2941f6889f06f9)) (q (w 0x1d1c22188468073 0xe441bc405f88f6 0x1f8c4994069885a 0x20606a841080df) (w 0x6a049c8170165 0x1a200dc0350eda 0xcc0374035869e 0x6c026802b0aa6)))) (q (q (q (w 0x10b44998507105e 0x6c026802b0aa6 0x128c049401b8066 0x213c284805f0c46) (w 0x256425089928057 0xac3cc882710d6 0x213c40b805f0a12 0xce00d807e8057)) (q (w 0x17ac093878711d1 0x984141857b0b9e 0x89c31184a30a52 0x14cc03f404d888a) (w 0x17c171867480bf 0x13427e86ad0442 0x1f6400d802b0d0e 0x23a4163822e809b))) (q (q (w 0x13bc143899b0116 0x1cdc27e85ed09da 0xca026c7d9009a 0x17e01587d90442) (w 0x17c220804d12dd 0x21ca015c02b0fb2 0x276c343404d8242 0x1a608e85ea80bf)) (q (w 0x181a037c3a9099d 0xbc44dc81cd05ce 0x1a2416d87be8127 0x1efc0e640938126) (w 0xb4056871c8167 0x3461728028817f 0x3e60da8189057d 0x189a086c2470495))))) (q (q (q (q (w 0x12343f64133858e 0x7bc254807f0982 0x1360f6804c82b7 0x224a0aec2db0051) (w 0x27a403f41618e6a 0x4c6098872482fb 0x5820e5c2e70fbd 0xe9c09f8433080a)) (q (w 0x16c02686a10ba2 0x1a240e582e70c0e 0x24c01482db0036 0x1ed20b0c6490cc2) (w 0x1924330868903da 0x5860b0802905b6 0x224a0e5c0e30e29 0x11dc09941d78126))) (q (q (w 0x1cd445089d5119e 0x58435a802903ae 0x4ce0ae86490d12 0xe2c1c68355037d) (w 0x4cc0be4161873a 0x19240ae801b095e 0x9840eb86488267 0xb6c34441338266)) (q (w 0x1fa099c0290266 0x141c053417d8952 0x4ca0dfc42d0a86 0x28a099c02905ca) (w 0x4e450c40a3831a 0x75e1358812831b 0x14a20fcc5fd0b69 0x89e28385431186)))) (q (q (q (w 0x344324881100fd 0x12d403f40d193d2 0xa3e16d801a8497 0x7e2068c02901a2) (w 0x7e6049878b075e 0x16d40ee83af09a1 0x11f404985fd05f6 0x11ec45042bf863a)) (q (w 0x4cc35c82610e6a 0x7e2184c15d01a2 0x24a428186bd0e6a 0x198416384a311d2) (w 0x6c06881330d72 0xb94324815d0d12 0xaa420b430f8052 0x128415f42a989d2))) (q (q (w 0x189c35e873503f2 0x198428284fd0a06 0x6c06881330d72 0xb94324815d0d12) (w 0x3462a1830f0052 0xb14313830905ed 0x1a2418780d1055a 0xa4049815d0036)) (q (w 0x34633b865a8053 0x7440e98a131131 0x57617880328267 0x4420fcc2e10035) (w 0x4743d14111869e 0xc261b18448857f 0x19c2145c28b0d15 0x180a187c68504d6))))))) (q (q (q (q (q (q (w 0x1a02188c01b05f6 0x1b92190c6c501aa 0xce633686930e0a 0x60a19fc3f90ef1) (w 0x92a01ec1db007a 0xbb405086dd13ce 0x60e170801b05ce 0x15120edc4b50db9)) (q (w 0x5f436e434f8bc6 0xf21abc2f10036 0x2614037838d0042 0xea417481fd00c6) (w 0xf600d824a8043 0x76c03f436385e2 0x284178801b03b7 0xdbe1ab86e10042))) (q (q (w 0x27121b1c3630141 0x9ac2ed86e510fa 0x1aea1b8c26104d2 0xe6c435437b814a) (w 0x9ac1b886e50942 0x9f40ae8a2105f6 0x20721bec2f10036 0x9ac1b886e50736)) (q (w 0x11bc1ea86e486e3 0x15ac22f859708d2 0xbdc12a82af02ce 0x18dc367837b06e2) (w 0x6c0c1861104fa 0x7cc0f884c305e2 0xbc400d837d03ba 0xba433684430dc2)))) (q (q (q (w 0xd5c34186dd06c6 0xfb20f8c36f0b7e 0x164c03f41f3814a 0x7c6178801b03e2) (w 0xd5e169813d052d 0x24424e83530931 0xadc0b4816b0a8a 0x260c15081d3055a)) (q (w 0x1a7c1ab85f70192 0x184402d84bb0d9e 0xb7c05081a70306 0x18f21a9c2dd0cda) (w 0xc0e2c184010606 0x2821a9c3530db9 0x7c434982df03b6 0x133c11a86dc86c7))) (q (q (w 0x15c0b281cf03ba 0xadc2b080910ada 0x5a40b58531053e 0x94c12a821702da) (w 0x8041d286e504de 0x28431b86cf0d3e 0x176c064809b05be 0x18441a986ad105a)) (q (w 0x17dc16e866d0306 0x132436e405786ae 0x50c2df805103de 0x184416f80a10862) (w 0xc1c0df41838306 0x29c1fb8507085e 0x1b842ab86e50306 0xd8c2a5882d00ae))))) (q (q (q (q (w 0x1a4c1a986ad05ba 0x6ea02bc68303e2 0x153c0e741838656 0x6ec14c82f88377) (w 0x15a0dfc54900b6 0x7b40df405793ce 0x7c616d8056837f 0x30211ac2e70c21)) (q (w 0xc8c1bb42b7805e 0x21404180c0860f 0xc443e828d0796 0x10c2018c319062e) (w 0x15243e940838272 0xd4e13487b6810b 0x225a1b1c2450465 0x13643cb436f8a92))) (q (q (w 0x45c14b43718a92 0xdee2a486f086ef 0x16aa1bec1010b6d 0x1fa1bfc55b0246) (w 0x4ec10243878d8e 0x277c344420590f6 0xe7e215838c8737 0x197a1d6c3fb138d)) (q (w 0x140440043b1906a 0xf6c089427984f2 0xf2e40089c5103a 0x166a020c0050081) (w 0x18121eec58d0aae 0x29341ae43e1890e 0x279a1f1c31d0fde 0x9f43fb43f385ca)))) (q (q (q (w 0x1894492440f855a 0xc743b389328823 0xd141ec88ae883b 0x284135840f0a86) (w 0x1b9451f866d07e6 0xe5c36388d1083a 0x21cc51d440f93ce 0x203c2df803103d6)) (q (w 0x11ec268893b075e 0x28bc13e866d0a92 0x150c283831d0402 0x28fc20785450942) (w 0x223436383f30142 0x279c20788cf0a8a 0xc641d0835c8063 0xc741a28226875f))) (q (q (w 0x1344266836b075e 0xc4163890308f6 0x103c1008a2f119e 0x279c363854904fa) (w 0x28ba018c3f30142 0xb8c0f8866d10e6 0x77413e89e70a92 0x23d401542278062)) (q (w 0xd1610086c712de 0x9f42a484a10c3d 0x804517803103ba 0x96c4e48a3c875f) (w 0x110c1a283af10fa 0xfcc01881dd0142 0x89e33682270bb6 0x77413e85490f3d)))))) (q (q (q (q (q (w 0x89c372866d0062 0x279c17189e7072e 0x162a018c9e7046a 0x7b41cb422781ce) (w 0xce212dc54f03a2 0x118c23a834585b6 0xc437089e70886 0x28f4197824d04fa)) (q (w 0x1b8412d816702da 0xe3212dc9e70062 0x25bc2df832d073a 0x96c027805b00a2) (w 0x222c4f387f50632 0x13e4f3823513ce 0x286c443834f145d 0xc437089e70a92))) (q (q (w 0xd1211ac6c704fa 0xfcc050823511f2 0x9f401886e113ce 0x89a027ca3f009e) (w 0x22c20b422781ca 0x162c3638227046b 0x13ca12dc9e7009e 0xb1c0ab82ab134e)) (q (w 0x98c133854f0362 0x54404282aa84c7 0x1b3c34f863704c6 0x1b1c4f3822704fa) (w 0xc437081ed038a 0x162c03c8a3f0cda 0x1b8413e8893009e 0xb9c4e9825b0062)))) (q (q (q (w 0x20c447c408593ce 0xb1c0d582aa82a3 0x3423f89108357 0x1342ed8407050e) (w 0x1b842a482e713a6 0x279c018808502a2 0x3651f866d0d8e 0x340b182330355)) (q (w 0x13c11380850016 0xce451f86c713ce 0xc437082f1147e 0x1fd44f3839704fa) (w 0x286c1f1400d93ce 0xc62a185070a8a 0xab42a4826910b1 0xb242f982c3145e))) (q (q (w 0x14bc51f866913ce 0x45c293404d801a 0xab436f826b1026 0x19a44f382c3145e) (w 0x14bc02685d7147e 0x1524470404f801a 0x10bc2dd81170fea 0xab402784050202)) (q (w 0x175c4f382c3145e 0x136006852f009a 0xe62a783230071 0x1dc2027c1010b75) (w 0x287c13a886909ae 0x14bc2a785491476 0x279c07189d3001a 0x285a042c9e90d8e))))) (q (q (q (q (w 0x1b6a0a8c42f07b6 0xbec2dd87d903ea 0x2141358101077a 0x1f2450d86df101e) (w 0x28fc33485490062 0x3742f9811d01ca 0x38c4e9800d0a5e 0x150c4f385450d8e)) (q (w 0xb944624031809a 0x22c1b140858556 0x151420b8419010a 0x1344f386c70062) (w 0xb6c3474031947e 0x3429789e70062 0x1a2c14582f6801b 0x28b433840318a92))) (q (q (w 0x27604e87fc809b 0x13dc27e851b13e9 0x152404e83bb09e2 0xb8c17589f7001a) (w 0xb8c4f981cd01c7 0x20344b640e584c2 0x394388873d09fa 0x396171800d05ba)) (q (w 0x281c3e3810b0399 0xfbc220885508ee 0x1cdc450873d09fa 0xbac4fb870b001a) (w 0x42e07282e313e6 0x2214388827501c5 0xb7402689f513e6 0x42e171810b01c7)))) (q (q (q (w 0x42c47282e301c5 0x3b2071c00d01ca 0xc7422b825f0132 0x101c220888510aa) (w 0x228439e83ef07fe 0x1c2c00682830e6e 0x13c2072c0e305c6 0x13c2085c5030786)) (q (w 0x27d42a488791032 0x11a400682e301ca 0xd04201842c8357 0xdac2d0836c839b) (w 0x734216831d014e 0x2cc0aa81ab07de 0x97c04c80ad0152 0x1c2c08580e308ae))) (q (q (w 0x266220800d05c6 0x1524109871305f1 0x1f34054c2ad0202 0x36c20a84e50a86) (w 0x27dc006892306b2 0x97a0d5c04d0e16 0x11044eb8155003e 0x151426580a8803f)) (q (w 0x1c6442e88e706ca 0xba40d5801f078e 0x26407182eb13ee 0x34385810b063a) (w 0x7e17182dd009a 0x203a04cc9e30b5d 0x24cc05387c709ca 0x7c18b8403085a))))))))) (q (q (q (q (q (q (q (q (w 0xb8c385810b01c6 0x29c407401f801a 0x1f1c21684e50153 0x6ae00683170806) (w 0xab416b82131025 0x73618e84a50a8a 0x73420189330355 0x9fc13b89e50202)) (q (w 0x7c130827b009a 0x3944fa800d0216 0x1c2c17589f701c6 0xdbc026401f85c6) (w 0xba405082e305ba 0xdec22983e68357 0x2640d5825f02ce 0x27d4071854f0202))) (q (q (w 0xb7402684f50776 0xc8c17480a101ca 0x3400f88851416 0x235c28b41ab85c6) (w 0x7361f3831f0a92 0xef4393870901d1 0x27b40538083085a 0x1e6443f80988427)) (q (w 0x89e050854f073a 0x264408081130e25 0x97c0b3822713da 0x42c07182eb13ee) (w 0xb74026800d0e16 0x89e17480a105c6 0x9844db83510131 0x42c17589f7044e)))) (q (q (q (w 0xb74026800d0e16 0xba405082e30a92 0x10b41f781cc844f 0x13dc07289f50356) (w 0x221427a83bb09de 0x89c171800d003e 0x42c07182eb0426 0x34385801f0d66)) (q (w 0x2e4218401f85c6 0x1eb42a240b9885a 0x28240fa837f055a 0xe441a881130132) (w 0xb74026801f0172 0xbac4fb854f0a92 0xb8c385810b01c6 0x48c026401f801a))) (q (q (w 0x10c41a882dd0132 0x27dc085801f022e 0x34171870b05d6 0xeec21e8028803f) (w 0x10bc1f789fb0e66 0x42c00640b98e16 0x43a072c70b01c7 0x9ac02689a10156)) (q (w 0x35c27b851b04c2 0x27dc2a2853f0e1e 0x2e438c815906d6 0x27d407286eb063a) (w 0x160c00f89fb0a92 0x1c2c38a842f07de 0x2ac05787ee8157 0x45c055c00d085e))))) (q (q (q (q (w 0x1062057c1170862 0xb2406e8545010a 0x180c08d85b0810b 0x40405cc71b0bd2) (w 0xb0c0e580d7859e 0x244a072c085022e 0x160c2a185450a06 0x1dbc08b800d01ca)) (q (w 0x13c2eb40e5815e 0xb9c30681210246 0x1c7a027c68f015e 0x17bc093812906fa) (w 0xb241bb410f8d16 0x2bc0278535021e 0x13e05782db01ca 0x6a015c2010055))) (q (q (w 0xc6c3a840af8402 0x43e25d886281cb 0xdb20acc4ad1199 0xa4c50941ab8eae) (w 0x4e1d080128397 0x20ea0e6c13f0e49 0x156c37b42139066 0x28e22380a2844f)) (q (w 0xd2119c5570a39 0x156403f40358966 0x9e092802684b7 0x496178801b05f1) (w 0x146a131c123044d 0x9de2a483e9087e 0x1a3a13dc2ad0249 0x2ac218427d9456)))) (q (q (q (w 0xbb42fe80a08157 0x13c055812f0132 0xb9c00f89fb13ea 0x13f4455412f852a) (w 0x9a4027800d0a92 0xb9c4fd812f13e6 0x15243b84287803e 0x1dec278428b84d2)) (q (w 0x27d4388828b09ee 0x4bc4f9809f050e 0x7c17389fb001a 0x110440689a2825f) (w 0x3439e84fd140e 0x4bc170804c850f 0xb6c055412f85ce 0x152446984f08517))) (q (q (w 0x5044f9826f001a 0x27ec14389f50516 0x1c4443c801f05b6 0x27dc05282870282) (w 0x7c14582db13f6 0xfe404e4287825e 0x24cc1318a08813b 0x4fc04c83e907de)) (q (w 0xf0c055809d13e6 0x294385800d0776 0x27ec135812f13ee 0x276143804d003e) (w 0x105421683650151 0x13c4281870b07de 0x13dc28d800d013a 0x1524135809d09e2)))))) (q (q (q (q (q (w 0x27ec143804d001a 0x7044f2409d803e 0x1fe42a18855048e 0xeec48b83ef0e6e) (w 0x2744fa84fd09e2 0x7c00689fb13ee 0xb144ac409d825e 0x2ae2a180a9858e)) (q (w 0x3439e84fd0ff2 0x8241da413f813a 0xb9405087830b82 0x11041e1831d0f8e) (w 0x1fd2104c0a9055a 0x1f3437182f903da 0x13bc2a182ad0412 0x274027800d0a92))) (q (q (w 0x184c4fc82870d2a 0x8261f7813f025e 0xe74371815b0b81 0x10b42a483910f32) (w 0x2841e186df0517 0x4bc30989f905ca 0x3404e83ef027e 0xaac07b8096852b)) (q (w 0x67c16380c10186 0x74c4b082910f1a 0x5ec00e801504aa 0x604002805b02ce) (w 0xc7c19186d908ce 0x1a541dd854f03e6 0x16050866f014a 0xb9400282950d5d)))) (q (q (q (w 0xf0c104850509ca 0x4fc30989f9078e 0x4bc00f800d07de 0x19ba002c09d050e) (w 0x4bc00f8613087a 0x196a00ac0050776 0x11dc055401d887a 0x275400640ab89fa)) (q (w 0xa340ec87fc8183 0x2ac45080c10152 0x1400a873d0882 0x4bc00f800d0776) (w 0x230420b4005813a 0x13c44fc809d0a7a 0x5600680050e2e 0x203c0a780190e05))) (q (q (w 0xcec18b81ab1352 0x3427a844108ca 0x1c5c4fc833b0686 0x151200cc00d0a06) (w 0x5400c831d11ce 0x13c428189f9013a 0x5600680050e2e 0x230200cc02d0339)) (q (w 0xc7404e841711ce 0x27e4054c4f10a06 0x2ae00680050e2e 0x1438b880f13f1) (w 0xdcc0558317001a 0x30618b880e8157 0x1b7c172828b0141 0x2ac357800d0e2e))))) (q (q (q (q (w 0x4bc309809d002a 0x1438b84f10a06 0x2a40064005801a 0x2a63d585fe802b) (w 0xbdc19b82390145 0x77c0f685190a36 0x95417d8865028e 0x30400a40a3814a)) (q (w 0x8fc25f401586e6 0x28c17b81b50896 0x9540b4814705f6 0x21142d040ab814a) (w 0xfbc055868d08ce 0x59c186831f087a 0x9541b081f30072 0xb94050831d00b6))) (q (q (w 0x2941e183bb0a92 0x1404e8287009e 0x19aa01cc00d002a 0x10b2055c5ad04c6) (w 0xc741ba83ef0c2e 0x13c00f80390cb6 0xf0c002809d050e 0xdd201cc00d002a)) (q (w 0x7c32d8005009e 0x24cc05540c1850e 0x3041f789490202 0x143c143801f0cb6) (w 0x3400a83c3000a 0x541dd81f28157 0x1e2423140c18156 0x16e413186d481ef)))) (q (q (q (w 0x10b41d980f7067a 0xc7c1f780a508d2 0x139406085190646 0x342a487c709ee) (w 0xc5c00a8005050e 0xf0c49980ab0072 0x10f41f7800d002a 0xe600a83bb0156)) (q (w 0x169a055c3750c05 0x24cc080860f0dee 0x2ac1f783f90b8a 0x13c2a480390c06) (w 0xf0c0028287025e 0x34201cc00d002a 0xdcc1f785151266 0x56c05040ab84d6))) (q (q (w 0xe4c2a482e50183 0xef4172888e81a3 0x34433589330226 0x2ac1f383230cce) (w 0x9ac28780491376 0x27413586690202 0x3400a83c30776 0xe4054850f0092)) (q (w 0x7c0978287000a 0xe4406086908157 0xfbc216893305ca 0x1a3c08085b1087a) (w 0x12405480ab0cb6 0x541dd83c30072 0x4bc00f800d0a92 0x14287809d050e))))))) (q (q (q (q (q (q (w 0xe63ff842c802b 0x192c39940ab8fb2 0x13c420a850306aa 0x21405587650776) (w 0x196c04e812f001a 0xa1c00a8687003e 0x2ac02489268183 0xeec27884f70202)) (q (w 0x14287800d0a92 0xa1c00a8687003e 0x7c00e40c18182 0x2aa00ec0c1050e) (w 0x1a1c00e80c187de 0x7600a8287001a 0xfb2068c44f0651 0x32068c0d100f6))) (q (q (w 0x89c35540c18182 0x40412081130b66 0x3042e789db085a 0x7c00683ef07f2) (w 0x54002850f009e 0x276c1ba40c1803a 0x14287804f003e 0x3de060801d002a)) (q (w 0x10f41dd87d709e1 0x304002800d0a92 0x4fe00e800504d6 0xd5441888370c35) (w 0x29c1ba8049077a 0x3dc4d4813f0156 0x13c00f800d0182 0x14287809d050e)))) (q (q (q (w 0x34200ec01d01c6 0x15d41ea82230002 0x159c2b0857f0b32 0x62411c82bb02ae) (w 0x262c43282f705f6 0x2142060c26b014a 0xef418e814500c2 0x1cac2c2883706aa)) (q (w 0x29c4d48431014e 0x7430280850156 0x4bc006801501c6 0x182200ac09d050e) (w 0x9da00ec60d0a6a 0xfd415d80618312 0x95406082f705f6 0x294135854910ca))) (q (q (w 0xbec11c80f8810b 0x294432825505ee 0x13542a4808501a3 0x274149804f001a) (w 0x9f400f838904d6 0x5400e8005050e 0x14d4365862f025e 0x13c2a480d0810b)) (q (w 0x9f4135809d0526 0x4bc00e8005050e 0x7c00a80e38712 0x3de29a86cb0c5e) (w 0x106c1a583c10819 0x9dc2bb859f0446 0xaec0c4856b02ae 0x95417b82fb0572))))) (q (q (q (q (w 0x21407b80cb10ca 0x14d431786cb0d36 0x13c00684d50a92 0x9f4135809d0526) (w 0x740528005050e 0x7c00a8389025e 0xc8c0518170810b 0x88c000807b07da)) (q (w 0x15dc2b983f109f2 0x15ac2b482770b32 0xaec17d81890ace 0xc443282550572) (w 0x3c435f8629014a 0x3426a854904d6 0xe2404e8293009e 0x14143827d003e))) (q (q (w 0x54042812f003a 0xa4c027854901a2 0xa1c13e826b013a 0xe24097801d000a) (w 0x21435f8629003e 0x7c0714001802a 0x5404286bf0c52 0xfd403082fa80f7)) (q (w 0x219412a82bb0182 0x403d80f10062 0x29404286290d7e 0xe2413e826b003a) (w 0x2741498005002a 0x7c2a4812f050e 0x6027800d09aa 0x5638582db04f9)))) (q (q (q (w 0x7e00f80010051 0x1a12018c13d085d 0x24042ab85f90192 0x155c2de404f8212) (w 0xeac18a40618b82 0x1f6a03dc4311196 0x155c2fa4085859a 0x155c342409d8bf2)) (q (w 0x9141d140a38d02 0x172c13a86848183 0x1a8c06a867481a3 0x2a430940e38c0a) (w 0x3de18786588153 0x19ac348826b0dc5 0x27540e0885481f3 0x183c0fa85a6825f))) (q (q (w 0x133c0cb84ca827f 0x1a44255868c828f 0x7c22082f2829f 0x23c218415b801a) (w 0xd9c1b582dd0832 0x11ec23b88f902b6 0x275442a88a10686 0x7c12283a30ff2)) (q (w 0x3427e870b025e 0x8dc42e82d8811f 0xe8c04782890502 0x4bc385801f048a) (w 0x13c2047c00d13aa 0x56e2828245148e 0xe8c4ac85fb0639 0xb24167415b82b6)))))) (q (q (q (q (q (w 0x37438a41718586 0x606006807e82f7 0x626178801b11c1 0x2820cfc2db0c01) (w 0xa0c4d641ab8eaa 0x77e1728a228383 0x7b634084a90cfd 0x19e406587a70bcd)) (q (w 0x13f43fc40cb92ee 0x88e10a801e8413 0x452113c2071399 0xca11bc7730f52) (w 0x48c2d6423f85ba 0x48c2db42778cb6 0x12cc4b8427d8d16 0x183c08e85f48503))) (q (q (w 0xa1e1c9894e8507 0x1152144c3e10d0d 0x5be2a5832702de 0x1cdc10482470e5d) (w 0x183a104c12f13aa 0x91e34885bd0246 0x22d213bc2770bfd 0x168a145c5b1031a)) (q (w 0xa2c0908123031a 0xa36026807e8517 0xa46347804d0495 0x282146c01b0519) (w 0x6c17182e90522 0x12c42ea429185ba 0x9f430442958bae 0xb8c047823e84fb)))) (q (q (q (w 0xaae23788be847f 0x23e41aa8399106d 0xae645f82ab08ea 0x25438987d30209) (w 0x6c174825f044a 0xae417180ef0522 0x1c8c0a2811707f6 0xaac24482eb05ba)) (q (w 0x26ac28f81c1000e 0x1fbc1fb883706d2 0x1dac00b88bf02fe 0x5e155803907ee) (w 0x110a01cc2e90355 0x8fa00bc84d002e 0xba405080170a82 0x2561aa8a38802f))) (q (q (w 0x26dc04c83a90c71 0x27dc09082750166 0x27cc17480a105d6 0x6c171804d13ea) (w 0x22e2077c01705ba 0x3425188670f32 0x219c3cc814682ff 0xc742018012828f)) (q (w 0x22fc22085e1032e 0x4e0a384a1032e 0x22a418e84131051 0x273423e84410357) (w 0x51c250883709a2 0x704262819c8383 0x279401681470026 0x8a412e825902fe))))) (q (q (q (q (w 0x3400f80ef044a 0xe0420a40139472 0xcc4426802309d6 0x5dc00b83410902) (w 0x3f42a240238336 0xd0c15b80c3012e 0x2542538867063a 0x1c0568023106e)) (q (w 0x6640cd8a390026 0x7c112822913ca 0x26344f94023801a 0x13417589f70046) (w 0x282400b89f505ba 0x3400f82290026 0x8a400b87108047 0x8cc016c00d003e))) (q (q (w 0xb7402689f304ea 0x282400b89f508d6 0x4c006801f0452 0x25c13f8018812f) (w 0x28401188bf1416 0x8a44f2817705d2 0x66006801f044a 0xb7417481010421)) (q (w 0x65c45f8a0b012e 0x89400989e50032 0x66006801f0452 0x25c50587dd117d) (w 0x6c4f9802d04ea 0x5c4fa82dd009a 0x8e006801f0452 0x6442684e71019)))) (q (q (q (w 0xd1a016c00d003e 0x32017c32d005e 0x2540d540978ffe 0x28e404b802f106e) (w 0xb40af84830882 0x640118013002e 0x2541de4019801a 0x1ffc00c8023106e)) (q (w 0x7a009c013001a 0x4c171861d0456 0x10ec5274013801a 0x106406d801f044a) (w 0xb8c04782dd082a 0x28e4006801306b6 0x6618f85628027 0x203422089f11281))) (q (q (w 0xfec27e85a90a86 0x16ec0fa868e8047 0x25844ac88b0805b 0x2560c7845e805f) (w 0x9e01383d30169 0x1fba02bc2e500ad 0x76a04bc42f100a 0x1b5c37740ad801a)) (q (w 0x7c400d80ac816b 0xb1c49640ad8caa 0x15e02b80ac8187 0x263a056c197121d) (w 0x201a077c2f10036 0xba432140fd862e 0x258c019414785ba 0x8e40f4814a82ef)))))))) (q (q (q (q (q (q (w 0xa7c15084c903a6 0x33c001414b834e 0x5cc0a5857301a6 0x73c0e981e903c6) (w 0x3342f44003834e 0x34e2578146819f 0x15a0a3c4a90e95 0x1241ba414b8412)) (q (w 0x5fe0fe898482e7 0x15a0c7c4b50bad 0x14c32f419793aa 0x6b42db40538b5a) (w 0x1b220cdc6090d8a 0x21c11a419d8c5a 0x1c2c00f8245045e 0xc140a0899e8357))) (q (q (w 0x140c2e188cb1266 0xab402b854313aa 0xa406a829d046e 0x1e3a0d6c54905ba) (w 0xeec4ea843d0a26 0x3c426f893100ae 0x163c03c82c10626 0x159c27b85650af2)) (q (w 0x8f42a181570ad6 0x1b2c0a48109055a 0x4f42f940798a92 0xa7406280c90e2a) (w 0xbc40d686c300f2 0x1b2c0d080910052 0x69416e8615034e 0x1e616d85490142)))) (q (q (q (w 0x175c192882d0d51 0x326289826f07d6 0x1cf423b89ef0a85 0x3243c784fd1142) (w 0x5bc4c586d304c2 0x15c2b3858f029a 0x29410a821d042e 0x6840a482dd0052)) (q (w 0x2840b581a70d96 0x262c0e8818b05b6 0x29402c816b04ae 0x152c05082dd0052) (w 0x262c0c581d080b3 0x1a6c03c40c982d2 0x21940b680a1034e 0x6940d0809104ae))) (q (q (w 0x2840d3869b0d96 0x1aa441685d680f3 0x3244c5805b04da 0x2840d3807902d2) (w 0x9442dd40798a96 0x32602d80510d52 0x5b428783d1032d 0x15742a4829d055a)) (q (w 0x5240d081690ac2 0x1a6c365853102d6 0x2841498615034e 0x10ba0b7c01b05ba) (w 0x1e203dc77d00f6 0xa433481c500b2 0x183202cc01b05ba 0x27c02c807985c2))))) (q (q (q (q (w 0x6c16e86690052 0x175c0a08a1880b3 0x1b6c00d867f00b2 0x5ba02cc01b05b6) (w 0x74404fc7b704ca 0x72c30680c9016a 0x50c09a85d70b76 0x19a40e2854b0282)) (q (w 0x19fc34d86cb05ba 0x16425e85c305b6 0x3941a840b58036 0x87429880570266) (w 0x1b2c16e86690a96 0x6c16d867f0d36 0x16425e80b50862 0x4cc04f82568267))) (q (q (w 0x19a40e280c90136 0x170c16d867f05ba 0x1e400d8059097a 0x2d4075801b0bae) (w 0x16602c84bd0b86 0xb6c0758a190145 0x1e602c81a70036 0x3fc42a889b0cf1)) (q (w 0xfbc375836b0052 0x10bc2d783b91296 0x19d41c880970b06 0x52410088f30862) (w 0x1e42e5809b0cf6 0x1640d382e10c02 0x6c16e82db0c2a 0xedc07f85ae813f)))) (q (q (q (w 0x285433c84310722 0x1df403d86750052 0x172c04d809f0146 0x185433d860100f2) (w 0x6c16e82db05c2 0x1e602c81a70292 0x5ac10f82190dd9 0x27e12a825302d2)) (q (w 0xb7433585570cdd 0x1cc2c040b58036 0x3d402283cf072a 0x31c03e82bd01e6) (w 0x15ac3768579011a 0xbc43db826502ae 0x68c0d381490036 0x152c0e8816b02d2))) (q (q (w 0x1fba022c0510136 0x15c10483ef004a 0x744022824f013e 0x2264300809b00a2) (w 0x4d42e585e70b5e 0x28c0a0813d0286 0x185433d867313fa 0x6c16e854b051e)) (q (w 0x1640d481a70292 0x2412012c079022e 0x128c25085030822 0xc0404285450a86) (w 0x9bc04f8057060a 0x50405785cb0f1e 0x71400d867b0ce6 0x9403c8059034e)))))) (q (q (w 0x1962012c01b05b6 0x11600d82dd051e 0x26c14781410b95 0x1e4022801b004a) (w 0x67a012c059034e 0x69c03c801b026a 0x182012c02500b2 0x152c0a180458dde)) (q (w 0x13c15040598036 0x6c1828296809f 0x17643dc86e280e7 0x50c02c806103de) (w 0x1b9c05a82970282 0x3cc01b05c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11946385495),(1,747943139193203493313626833524281784881847930743523753990),(2,97864790245463),(4,98967590600839),(6,1982587),(7,98967590600851),(8,657604719695413264),(9,13893034107),(10,14630740032),(11,136903090692231),(12,896264710197272607),(13,1572993),(14,119857371635742),(15,1458299),(16,1085481322133446801),(17,1121529912509538497),(18,8657428523),(19,9135366579093253408680480771562470295548681437201),(20,1491030),(21,136905372663886),(22,864770300876505137),(23,9187564043223227007144),(24,14497095837),(25,12885901422),(26,972836349491666958),(28,100613502148673),(30,105561304424495),(31,119309226336310),(32,126457729998987),(33,14496800913),(34,5030631836450560509190887696580639),(36,1116998272919207993),(37,16712081568),(38,105565599522880),(39,41210936108198115941855641619839402015),(41,7600878292668978028559),(43,1982578),(44,614090800975158076578287927327),(46,14228390033),(47,9150512907648506642489),(48,1117024658647949328),(50,14496817309),(52,7600761162795520892959),(53,4243043903368260198426),(54,13892845713),(55,1085497266461343889),(57,12617916545),(59,14228381841),(60,74962256100010041218031658),(61,16175030432),(63,8590934126),(64,4501415426636164587551),(65,13959930009),(66,16309035189),(68,14496817297),(71,16711630971),(72,2028404386284037923462673126735878),(73,704545),(74,8560329705972183736494),(75,136902150979729),(76,102264246067216),(78,1117024659453255708),(80,1425454),(81,1117024661466521658),(83,14228791503),(84,9150449851754554531870),(85,16309223631),(86,127006882013353),(88,4501523500931586908202),(89,1523798),(90,136355549028406),(92,864778000343892001),(93,7600927841617707393039),(95,6752269527285920596103),(96,12013895848),(97,16174768301),(100,869253005353148431),(101,8043618172539943247899),(103,7084252335878412132379),(104,9150422813657874776121),(105,100612898152512),(107,105563720744993),(108,119302850756630),(111,7121294492848293650486),(113,8043708259925788049435),(114,16309420245),(118,8744743091962569744406),(119,292766964819157017),(123,9150449853955188408377),(124,9150666030035837517881),(126,1117025214175772877),(128,1253521),(131,923341288442667156),(133,133605361361074),(134,136904768463029),(135,360331405596942367),(136,33249408052505628006146065),(137,16174973137),(138,4280162589091381600311),(146,35738154827808),(151,16712097965),(152,13892837529),(155,10537345169),(159,8855148803290908991518),(163,70376328355899),(165,16711876722),(166,194621209395299),(167,1080990367291924544),(168,134706416541856),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,508950193299922958),(173,8966095013105590698152),(174,8188182593),(176,8523382166934332252302),(178,194621209362531),(184,851283144514666529),(185,5030513005692433007837795261620256),(186,1121523314097250473),(187,105561304072239),(188,1044962120432017577),(189,120409073909917),(190,70376932384875),(191,1085495067438080145),(192,16241393774),(193,1085494517682487497),(194,1085497266461483177),(196,292766964282294289),(198,16174522521),(199,83570333179928),(201,16107815023),(203,16711647346),(205,594277111143971235359340486698),(206,74961444137018329305636886),(213,12483739771),(215,463919145969926223),(217,247606446115881701447854997532),(219,515045623493308057539496787994),(221,553969145600098318),(222,15906513073),(223,304567404733485990960005644319),(225,1121528264517157064),(227,33550089841283958229434394),(228,4095429416182511689750),(230,13892788369),(235,544971293066715168),(236,100066162573335),(239,126455582154810),(242,16174522513),(246,131953878491194),(249,391858252256043039),(252,1302657),(255,12953460790),(256,16712081601),(258,16711393425),(263,14564335804),(265,1035942277397676171),(272,15436726383),(273,1007667),(275,1085494517749522601),(278,1094477525801844870),(279,837769598330101906),(280,1089973376620331187),(283,4243161012352003268634),(285,14698143901),(288,133605361361102),(290,1482931),(291,8855301933380123099169),(293,70376932335663),(301,67078330368065),(305,508942495779119121),(315,7084369466307731963937),(316,9187573055923462529205),(317,103908211294240),(318,8043645194136902647841),(320,810742502201876559),(321,8855148809891133005857),(323,38689795687284129890050065),(324,7600923336368410181665),(325,8892195420977785741343),(326,105565599416384),(327,1532033),(330,126454038650904),(331,1540256),(338,16309166287),(339,1094498968963555515),(340,1103515514066919603),(351,4722659249284775665693),(357,16108011631),(359,864778000343957537),(378,4538444025520579674137),(383,8486322008206566809616),(385,16711753921),(387,66196436751864495025553487),(388,33853944677216247882252322),(392,7084261323835139424286),(400,8855419042361449373723),(409,1040455772562309254),(410,111611974123661),(415,544983388365709337),(424,14228791441),(425,292764215704543257),(427,1581213),(430,1089991520575668428),(440,37178933583177474428526617),(442,4538444026070335684640),(444,495439944778072078),(447,508942496047554577),(449,132505111339181),(450,1704025),(451,133055537741934),(452,119858982248502),(461,8043645170493644341270),(462,116562259992721),(463,977394931881746574),(465,98968060395688),(470,16711852216),(472,954863187298730038),(478,14564294809),(482,16174547089),(484,1094494568299462824),(485,1121528813870055600),(486,113261912383542),(488,166077735810094322447788948107276836995106),(494,9150666023438097121409),(495,1103480874954039442),(498,113262583472192),(500,48384350765078),(507,136903761993935),(520,1085484072120484009),(526,132505379897520),(530,1035941176878686272),(531,13826007151),(532,576527830096666655),(538,16174538897),(544,1884387),(545,1982691),(548,33853944681719847509622818),(556,869283249371987984),(560,13960224925),(566,119861331747017),(578,614073271440088705760091176990),(586,70376462598235),(591,576527827814703135),(611,12483256435),(612,481917598943272974),(622,486447590205251631),(624,70375925309487),(625,14027292832),(637,13892821145),(639,74960116115567355575533600),(646,136355684122836),(656,83566574952471),(657,113813010899089),(659,136355683500185),(662,1116992773347090489),(669,14757949264401084923962),(672,15435948079),(678,9187573042176278667416),(680,7600923336367873310753),(688,14315123789751604543522),(689,396364600662482975),(690,14942159955973048975366),(694,3187043),(696,120410416038027),(702,3285347),(705,1646752),(706,711649014735487006),(708,1035926881885814886),(712,16711647413),(714,810742502202245148),(717,1116991675178483832),(718,80273610948714),(722,70376126898235),(737,136355549028458),(739,8043600130098720235574),(765,133605831123122),(778,837769589873303595),(785,927840490828922958),(789,981883686357368922),(792,16376144033),(794,100063007858742),(800,819754099772031030),(802,927841586246377526),(803,1085497266528444559),(806,133605831155925),(807,100067302621214),(808,131953610055734),(811,16308936861),(844,14228775001),(856,981884780364947479),(857,1094498968963309715),(859,1117024663614005338),(864,8486484144393913065499),(867,16242131067),(883,1117024659587473438),(884,131956832059503),(885,119311240405195),(887,4058499894839557218321),(888,4722659247634904252433),(889,4722659249284238778385),(890,932357836364963985),(893,8855301932278463569979),(894,9187577551823958278313),(895,132506722099376),(897,977397681265098894),(898,4464621008333423632416),(899,8855473083357954695207),(900,114363102093451),(901,14631256187),(902,1085494517682217105),(906,14698152090),(907,136905506832562),(908,14698496147),(911,119856968982552),(912,864771402066083904),(916,15839469781),(918,981871585487577118),(919,1121529909959033000),(920,9150670557827942441133),(923,136905506881720),(924,136347495817295),(925,1121528813870252237),(926,136905506963634),(929,4058576456033222516753),(931,136905507012824),(932,136353267253359),(934,8892371088853662244999),(935,1085494517078286505),(937,70376932335695),(938,67077793128495),(940,131951999442974),(941,113260301770782),(942,65894058065285667556376590),(944,132505111175335),(946,977328953398583327),(947,132505715417264),(948,16107552879),(950,2040049),(951,1703969),(953,517946946456313882),(954,8486484158686758821927),(957,116004383023126),(958,16174932128),(960,1116998267818156087),(961,4722659249833927499793),(962,98410049232918),(972,132505379938511),(973,4501523500381562552346),(974,4058747597217444741134),(976,65892213102620431249391647),(977,4722659249284775673885),(983,4169459582458711384078),(984,1121528813870096557),(985,1117027414004408500),(987,252231819058208793),(988,544965794837291033),(989,517946396499173398),(990,4243161012352741466143),(992,8966135548799832473746),(994,1933493),(995,16376529100),(996,134706416476306),(998,16376537293),(1000,1581102),(1002,132506722107441),(1004,16175005903),(1010,13825335343),(1011,569500174699681124342946840590),(1012,544983389170819097),(1014,508932599234945041),(1015,16711885004),(1016,1302574),(1018,1531950),(1019,553978492321464352),(1021,6715398548333900587023),(1024,1121530463808970936),(1025,6973675491067398676618),(1026,13758898321),(1028,127007620407462),(1029,4501275802401184669725),(1030,1999021),(1031,120410617790668),(1033,544971293066723360),(1037,1085497268072095913),(1038,1121528813870252208),(1039,132505110650929),(1040,72845455022300008735309849),(1042,16174653597),(1043,1121528813870252205),(1045,544997684231815238),(1046,13893116057),(1056,1121523315976560841),(1060,1121523315976364201),(1062,1040455772629557383),(1065,1499182),(1066,16712098028),(1067,1769505),(1070,133605360902291),(1071,136905506963666),(1074,391843957598208031),(1075,16309387477),(1078,981899081869263046),(1079,7489927593560938135594),(1083,1040450824424702118),(1085,13758603409),(1086,136903761952921),(1092,1121515068162900152),(1095,72846303964404896910131344),(1096,72846488431799445993488416),(1097,508942495779250208),(1100,8855274904080005603375),(1101,133055605539018),(1102,16376094877),(1103,14697521227),(1104,136905507012792),(1105,120410080534685),(1106,1080983764786307162),(1107,91819019985034),(1110,64080005226082965445083276),(1112,1121528813870399654),(1115,127558852821031),(1118,70376932106287),(1123,136904768413877),(1124,15839223981),(1125,16174973088),(1128,136355684163789),(1135,1040450824827379878),(1139,130306826453197),(1141,1121529914053001416),(1144,1035947225267167434),(1145,16711803040),(1147,4243142982560129671199),(1148,136905305456840),(1149,133055605498061),(1150,927828394320977935),(1151,7600896314770914394139),(1154,837768498281513018),(1157,851282596369686674),(1162,16376529105),(1164,1121530463137489065),(1165,810742502202261534),(1168,864790096045736000),(1170,132506722140336),(1173,1121528814205984944),(1174,16174776493),(1175,1085482420772519966),(1177,16175005908),(1178,1121528809910419486),(1181,1121531013564604623),(1182,62265509529859517418168362),(1185,810742502202146832),(1186,120410617634973),(1187,9150422813659485626426),(1190,1085482419764977679),(1193,4243161012903638130719),(1194,134702188298408),(1195,36876296268389995665547306),(1196,124806650757288),(1198,14027432124),(1199,134703866249397),(1200,98967590600871),(1202,1116992773347287094),(1203,1035947225200017569),(1205,8855148803289835233310),(1208,98967590600810),(1209,8486430115490425069607),(1210,4464630029828476887065),(1213,16174915772),(1214,132505379864764),(1215,4243237584543737667631),(1216,75264524642109965081100456),(1219,4058639521273291726862),(1220,3800421135787424604191),(1228,8486213926217247629345),(1230,1117027412326547608),(1236,133605361148051),(1237,1040445877024596103),(1239,950361788171845811),(1240,16309199036),(1241,119860592861262),(1242,131955220668463),(1243,4722659247634904244241),(1245,9150404794861318774800),(1246,126458535731405),(1247,614073270923579871696223854624),(1253,544971292731113504),(1254,1085494517749383337),(1258,16712097980),(1260,8486213872887242481694),(1262,74960116241692341310070841),(1264,864793391291850816),(1269,16174817453),(1270,113262180917326),(1274,136351925100664),(1275,102265185591326),(1276,136354072584312),(1277,102266796204086),(1279,7600896314764337471503),(1280,981886983549706264),(1281,981886985562972214),(1284,131953878589552),(1285,126456320450662),(1288,981886983012835344),(1293,133056813555917),(1294,4169428079254035374094),(1295,83571004751961),(1297,126456320352314),(1298,851247403742085146),(1299,981871590654828571),(1300,3947959048583220944913),(1304,126456723005504),(1305,83570333638680),(1306,74962293182698311858643142),(1319,1098983874678390940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c250841112a9 0x140c03c8113099e 0xb741188543042a 0x6c16d8073004a) (w 0x152406582a080e7 0x1ce122807280f3 0x1cc2c889d50461 0x1ce00d82db05ba)) (q (w 0x10c203ec8650051 0x17447e408d854a 0x1e84051408d811a 0x1cda04fc5490dce) (w 0xb4c20b809f0046 0x242c11880870116 0xb7416d82e105fa 0x90c15680250036))) (q (q (w 0x81c007402380e6 0xa6c300400f8036 0xb8415682150a92 0x6c03982c3004a) (w 0x15243d0875c813f 0xe941c880250a96 0x50423e8408815f 0x140c216843109a6)) (q (w 0x273422084ed0a7a 0x105c10082ad015e 0x21c00783a3013e 0x8c4485808b05a6) (w 0xb4401182dd0586 0x21e03982430036 0x14f421881850175 0x1104276894d0036)))) (q (q (q (w 0xe8c043894d139a 0x8c404582e1001e 0x8c16182d11216 0x1cc121801b05ba) (w 0x8e2a480b0801f 0xe2a039c54b0f39 0xc1437f4087874a 0x73a045c01b0efa)) (q (w 0x50c09a88fd0faa 0x27e00d854b0862 0x127424b843708bd 0x7740b38973099a) (w 0x152c2a486ef03a6 0x23f4302801b05ba 0xb8404f83b70b66 0x9400d808b0d52))) (q (q (w 0x19d451285468117 0xb6c1ed84c501c6 0x10bc218807b1196 0x27e0fc801b0a92) (w 0x244038834d006d 0x19d447f80b7004e 0xa416d83f90fd2 0x17ac31086a50d2e)) (q (w 0x197c04d826f0f6e 0x5ac302801b05ba 0x1bbc0e981e103ce 0x50c2e785b311fa) (w 0x27c08b8141027a 0x197c35481f90c0a 0x9416e854b0d5e 0x9e045801b0402))))) (q (q (q (q (w 0x1f641a1899d0c61 0x22c013877d105a 0x95a013c01b0402 0x152424c4037916e) (w 0x15244ab40718a96 0xb8448d408b8a96 0x250c51489048123 0x82c147808512e2)) (q (w 0x1514251801b03ba 0x21400d409b804e 0x25642fd841c813f 0x128c250809b013e) (w 0x162204dc00f0a8a 0x246c02d80730666 0x1904004896105c2 0xdcc00d802505ba))) (q (q (w 0x128c04d8443004e 0x150c285841c80e7 0x24f2039c0730942 0x9c1b980250a96) (w 0x1cc10581dd05c2 0x242039c5450036 0x241400d85491016 0xb4c16882cd0b2a)) (q (w 0x9403982ad0586 0x22c33c40738036 0x22e01380250cfe 0x1cb2048c7a10c19) (w 0x152404880710f42 0x253422c84308123 0x15600d805b00aa 0x940fc80910115)))) (q (q (q (w 0xb4c16182ad004e 0x24629f849d0036 0x14f41038113099d 0x26e039801b0122) (w 0x15243d080350cfd 0xd44ec85fe806b 0x26c39481d30eea 0x14f440d81f900aa)) (q (w 0x9416e854b0122 0xb0c1568073004e 0x1ea01ac01b05a6 0xd600d80350602) (w 0xf641a484150b8d 0x25ec24e841d0932 0x152c2a485450a86 0x19a400d82dd040e))) (q (q (w 0x1cc013802505ba 0x1342048c0350036 0x81c185819909c6 0x1e6c045409b8036) (w 0x140c40780570196 0x104424e854307b2 0x152416d854512f6 0x4f410381f906e6)) (q (w 0x1cc01a809b0036 0x22e0488025004e 0x1c41ec880f0e59 0x249424e84a10a86) (w 0x18341b984731036 0x1f9c00d820703f2 0x7e404585ff004e 0x6c16e8073006a)))))) (q (q (q (q (q (w 0x9c02a80250a96 0xd34224402783f2 0x5942b284dd0936 0xd610d816d02d6) (w 0x73c44c821d00f1 0x15601380250a96 0x152c33587af0b59 0x9c012801b05ba)) (q (w 0xbfc0f7870680e3 0xb742a581d3039e 0x1ce01380250036 0x152409a880b0dcd) (w 0x1e601380250036 0x31406687150d6d 0x24647988fc8117 0x66a04dc8990ddd))) (q (q (w 0x942a580cb046e 0x201423080ed004e 0xfbc2a287ef041e 0xa416d89d500ae) (w 0x6c16e82e103b2 0x26c2d7409f880a 0x27c3f788050137 0xb6c01380250a96)) (q (w 0xdc305409f8036 0x764300821d12fe 0x70c202851f013e 0x15142a18303093a) (w 0xb844ea80570886 0x9c00d82dd05b6 0x286c2308054806f 0x70c18e820f100a)))) (q (q (q (w 0x15142a183030a0e 0xb6c4ea8057004e 0xdc170860d0192 0x50c04b40378036) (w 0xb743fd807080ab 0x1fb2038c1c50036 0x1542d6866b004a 0xdc00d82dd004e)) (q (w 0x25c17085fe812f 0xde00d82dd006e 0x4d44798a290cbd 0x1c42d685ff03de) (w 0x19a4335865900aa 0xdc161802705ba 0x24426440718036 0x7e4306896b0c02))) (q (q (w 0x6c01b82c3004e 0x6c18080368123 0x13f437e872e812f 0x94011409f8e7a) (w 0x27c02b8071055a 0x3c01b82d1059a 0x152c04d400f8036 0xdc1618027004a)) (q (w 0x242007c00f0036 0x6a007c00f012e 0x1ca007c00f00aa 0xb84072805d011a) (w 0x1ca011c0270036 0x8c0a1806100a2 0x6c17086e7089a 0x125a011c00f004e))))) (q (q (q (q (w 0x15b40b2849b0612 0xad431986cd0ac2 0x4f4030809d03de 0x942a585490286) (w 0x61c14780a30b86 0x6d400780270036 0x8e02b8023052e 0x152c02c805d0089)) (q (w 0xb8437380e5004a 0xde00780270036 0x272022c80b0139 0x8c14b813d00f2) (w 0xa3c051801b006e 0x8e007802700ae 0x8c15682d30089 0x6c2a482e10dce))) (q (q (w 0x9c14780a3004a 0xb4414b4023801e 0x9c042800f07ba 0x15b401a40378036) (w 0x158413787b703a6 0x1a7437185d902ae 0x79c0f786330d9a 0x1e402886ef056a)) (q (w 0x4d4030809d0dce 0xdc0a08143027a 0x152c2a483dd0362 0x28c2e180b5004a) (w 0x15c042800f051e 0x8e011801b004e 0x8740128549009d 0x3c05a80230146)))) (q (q (q (w 0x22c1504035804e 0x27401a86e7026a 0x28c10e80250a92 0x2d4011801b05b6) (w 0xc2a012c027001e 0x15143d981bd0492 0x6c01882d30a86 0x8c26a80250862)) (q (w 0x4f4012400f801e 0xa5a007c01b001e 0x26742a1402385a6 0x15a012c42f0b06) (w 0x3c3e840278e2e 0x6e03f800f8036 0x1c00f822d0019 0x3c3a940078016))) (q (q (w 0xde3ac8032806b 0x2a4301813f0621 0x13e0348686808b 0x1a32028c00f1179) (w 0x168a02ac5b90246 0x171202cc5a70242 0x16602c812b0246 0x19f2030c00f093d)) (q (w 0x214a034c6811056 0x3c0a340718976 0x1e6282805680e7 0x15a03fc4ef00ad) (w 0x1354221408b89e2 0x24600782fa811b 0x15a04bc4fd00ad 0x3c28d409b8a06))))))) (q (q (q (q (q (q (w 0x27e0078518813b 0x15a051c3c300ad 0x13a402b40af878e 0x2d600784c08163) (w 0x15a05bc22900ad 0x3c17b40bb8456 0x32626a87c8818f 0x15a065c4d50f65)) (q (w 0x219c02b40cd90aa 0x396072805681c7 0x1252075c4d50a19 0x13541ae40f3801e) (w 0x3fe26a889a81eb 0x15a099c4d511a1 0xa9c02b41358c9a 0x50642e8056827f))) (q (q (w 0x16920a1c00f0de5 0x1cf402b4147801e 0x55e45080568293 0x149a0b2c7c100ad) (w 0x3c270416989aa 0x5b639b805682d7 0x15a0b7c4d511f5 0x3c21441859352)) (q (w 0x62e0078484830f 0x1e0a0ccc00f0de1 0x3c4db419b801e 0x6863598056833f) (w 0x15a0d1c00f09fd 0x153402b41a58482 0x6a61e48056834f 0x15a0d6c85f00ad)))) (q (q (q (w 0x23ac02b41b18e8e 0x6f600782be836b 0x26fa0e0c00f0f45 0xaa402b41c3801e) (w 0x74613c80568397 0x542055c0ab00ad 0x1354363415189aa 0x3626a800c83a7)) (q (w 0x15a085c10b00ad 0x21402b412f825e 0x76e32b8056810b 0x92a0f0c00f050d) (w 0x13541c341e3801e 0x56c02b41e7801e 0x7a64d8805682b7 0x15a0bec00f02f9))) (q (q (w 0x3c0c04057854a 0x26ec2d8400f89aa 0x7c637d86808303 0x8820fcc1930035) (w 0x19fa0fec19308de 0x82633a82078966 0x82e32c80730cd5 0x15142a184a112bd)) (q (w 0x84625a80a0841f 0x6a10bc8a50d85 0x1da400d42198596 0x87e01f800e8437) (w 0x8962ff82e10cb5 0x3920ffc1ff0615 0x22403b8229843e 0x179408c85ff086a))))) (q (q (q (q (w 0x8a2044c1010b92 0x2240218077086a 0x484011865a80ef 0x172404480770bfe) (w 0x41a011c1170202 0x10bc0ff83bd017a 0x9dc08f82d30b92 0x8c2d681170bfe)) (q (w 0x6a044c2e100ef 0xfc45180bd9406 0x1941fe82e70dd6 0x196c09585c90862) (w 0x16b408b80770112 0x4a411240778046 0x16b403b85e50236 0x12bc00d40238046))) (q (q (w 0x196c02480c680ef 0xd440f482ad05a6 0x87c10281370046 0x10e09d84310086) (w 0x6c16d81730cb5 0x19bc01181470cb2 0xb4c012408992ca 0x6ac12d4025827a)) (q (w 0x9633780250cb6 0x5ec09687e90bfd 0x198c01289450776 0x172433780290112) (w 0x2260cc863e804b 0x196c33581f50345 0x16b401180310fb2 0x96012803f0086)))) (q (q (q (w 0xc60a382e50cb1 0x41e16d81470cb1 0x22208cc64f0c7d 0x41c018865b0092) (w 0x16b401f80230cc6 0xeec40740318086 0xa420487e9062e 0x87c33785c9034a)) (q (w 0x94018823b0bfe 0xfc17380bc8063 0x10b2032c0650476 0x18d40074089843e) (w 0xe9404440bd8cbe 0x9841d64107817a 0x196c01281f50122 0x16b4053813d0272))) (q (q (w 0x19ac0218089085e 0x8c10f80bd020e 0x7d413d81968113 0x8c1fb84610cb6) (w 0x19ac02185ad0112 0xdfa05ec0890296 0x1942ff8197055a 0x41e02185ad0112)) (q (w 0x5d431f80030cd1 0x199c32e86190cca 0x190402388ac8007 0xc06f81ff050a) (w 0x28740ac831f064a 0x10143f783fb0052 0x4f42d68089085e 0x10c02981070cb6)))))) (q (q (q (q (q (w 0x2f432f80650bfe 0x23c32c866b0ca2 0x10041fd81b48007 0x14e047801a808f) (w 0x10b205ec65f0c6a 0x2f4023c3a5008e 0x92001c0890006 0x2f6001802589f6)) (q (w 0x63433589fb030d 0x2f432f842f0062 0x37e00180650bfe 0x172417a80350cd1) (w 0x19bc01180df0272 0xd5c32d80bd0cbe 0x20a001c0290006 0x10bc1de82c912ba))) (q (q (w 0x10ba041c003006b 0x2f604180318062 0xec41c981110cd1 0x2f4328842f07f6) (w 0x16b403285ff0cd6 0xc0bd86630086 0xc604180310096 0xc0cf82e50c7d)) (q (w 0x4f4024865b0b5a 0x17fc02180310272 0x9c40d9408380ca 0x6643a1819b04e6) (w 0x1994172863f0976 0xc14980f10c32 0x8c2e4813d0cb6 0x10c01881390b5a)))) (q (q (q (w 0x11c32f80650bfe 0x68a023c0890106 0xc011889d012e 0x196c0fa81390112) (w 0x11c3358031027a 0x8ba001c0430b5a 0xc612285430546 0x38c2a281130705)) (q (w 0x147c01540438946 0x11e11084cd06e6 0x6a032c0c50ee5 0x1ec40dc808f008e) (w 0x128c2a280c3101a 0x2f608b807a8107 0x3ac1ec8065082d 0x24b425182ad101a))) (q (q (w 0x204a032c0430106 0x1a1433880f7017a 0xab44f5824d00ca 0x196041892d058e) (w 0x2032041c5410035 0x10c0b188570196 0x2f408b804a817b 0x24ac0fb89808097)) (q (w 0x9ac3dd40bd82be 0x32e03281e6818b 0x37e33e85410fe9 0x37c25c81df0141) (w 0x11c29f40df8196 0x12e405081f70e62 0x1ac34640478946 0x209402386c10be2))))) (q (q (q (q (w 0x79c06f806513d6 0x33c345404780ca 0x128c04680bc80d7 0x3dc0638670817b) (w 0x17c04f86ae819f 0xbb45138772813f 0x33c06584bb0142 0x27ac464892d055a)) (q (w 0x11c05e84a30096 0x32e1268065104a 0x1ac17681c30141 0x27c0378773144e) (w 0x33c40684f70196 0xab40dc84cd08d2 0x11c05e892d1192 0x12c03284a3049a))) (q (q (w 0x11e02189eb104a 0x6a025c33b10ed 0xbac01140658422 0x1be03b80a080d7) (w 0x64c0fd82810c45 0x2f6009801a813f 0x6a065c2110c19 0xacc0e340cf8eb2)) (q (w 0x844347867f0be6 0x38e3c2801e81bf 0x2d43f6848d0035 0x4e41ef40b583de) (w 0x3a2075c103020a 0x180a074c4190e32 0x1642e685b1023e 0x3c609381c080b3)))) (q (q (q (w 0x242081c0a50051 0x2dc50441058392 0x9a05bc00d003e 0x31a013c0af0176) (w 0x3c2057c69101f2 0xb7c3b440f184d2 0x44634c809c820f 0x8208dc2930165)) (q (w 0x12b40f0402185ca 0x16f41ce8708823f 0xb7434881f10312 0x180a093c2e90142) (w 0x12bc2d8868f016a 0xe2c0b083910eaa 0x35c093803b06b6 0xbac05180db05ba))) (q (q (w 0x4c17480a105c6 0x1e641c540418082 0x28c1ad803b0082 0x16ec0c4868e8083) (w 0x15c40208414816b 0xa2c05c404186b6 0x49e2a088528173 0xf640b780870f8d)) (q (w 0xd6c020841501fe 0x1f1a020c5710076 0xe6420a80a30192 0xe2c0058087014e) (w 0x17ca005c35b00ce 0x82c33440678952 0x29e4fb801a810f 0x1832064c4c70035)))))))) (q (q (q (q (q (q (q (w 0x32c05340ff83c6 0x15c407080e70016 0xd6c02b838a8197 0x19a2070c5710076) (w 0x10541dd81f300ca 0x32c1c7831f0016 0x10401d835b0052 0x15c407380e1098e)) (q (w 0xee2a080a08017 0x9ac04e84db04a5 0x2764f0801a8083 0x1762065c101143d) (w 0xa0c1238121026e 0xa82070c6910c1e 0xefc0798081091e 0x87412686db0052))) (q (q (w 0x4ae43280b28253 0x4f63408139843a 0x56635184ad0d89 0x83a0afc21d0f71) (w 0x1c2c00d416385aa 0x44091872082e7 0x48c2dd40118b0a 0x12b407941878c1a)) (q (w 0x66601080a08313 0x66e0c081230151 0x25c20cfc1e30bad 0xb743348047010a) (w 0x7f400d4085844e 0x5d60ba80a08347 0x6a0d9c8930cd5 0x6a071c26f01c6)))) (q (q (q (w 0x1041f441b9802a 0x6720e0c0a50083 0x46c052839b0082 0x46e237817e8083) (w 0x1b7a0bfc6450ccd 0x19a20cec6d90962 0x12ac33341c38962 0x9ac0de41c78cd6)) (q (w 0x72633185ef0d92 0x17d20efc1ed0035 0x7d40c0406780ce 0x174a0f0c125018e) (w 0x9ac09541ef831a 0xdcc1e6821d0257 0x81c1b9873907ca 0x2e2038c17300e2))) (q (q (w 0x7a449241f1878a 0x27c0778473055a 0x6340ed85d712e2 0x82402381bd0be6) (w 0x214c1f283cd0f02 0x12ec05084b306e6 0x214a038c07102e6 0x63406f409f8fca)) (q (w 0x2cc06a89750bae 0x284108867f0dbe 0x4e2077c1e705d2 0x19d409cc65f00be) (w 0x254c01f41f380e2 0x2cc1d2842d07de 0x3be0f380ef03e6 0x7ce41281db12b1))))) (q (q (q (q (w 0x7de03881470ce9 0x774238880909a1 0xab404881e912fa 0x29412a80c702ce) (w 0x214c32f805f0166 0x1c434381f70fca 0x11cc0bc405f81de 0x20940ed890482f3)) (q (w 0x2f425a867e83ef 0x1bfa0fec2e90142 0x7dc0ffc47303f6 0x5144bd83bc83ef) (w 0xe943be842d055a 0x3dc01081f7018e 0x42433881fd05de 0x51a0fbc05f01de))) (q (q (w 0x80c0d440df81be 0x128444784cf0f8a 0x5e6174817910da 0xba405080d501bd) (w 0x9ec0f440df83ee 0x273444781dd063a 0x58c41281a90e1a 0xba40bc832b01be)) (q (w 0x2d206fc0ef00be 0x26c2a182ad00ca 0x14e406f83a90f32 0x17c0fb82e90142) (w 0xba4050817701de 0x191a05ac1f70a72 0x37e436838d0942 0x572077c1fb1399)))) (q (q (q (w 0x10b41f78563007e 0xc7c05981f70a72 0x42405a82ef01be 0x58e02f83a500be) (w 0x37c18f83850ac5 0x2cc0b1865b074a 0x42402f80b505de 0x2d6174806480bf)) (q (w 0x4c17480650d85 0x196038805f0d46 0x2cc1fc81ef0391 0x1b2434586790082) (w 0x10602f80650cc6 0x7240ed81ff0c55 0x1a8c084804705de 0x198c345867900e2))) (q (q (w 0x106020805f00ca 0x424144818d009d 0x2e41d4876e808f 0x1040238109009f) (w 0x624340404180e2 0xba4037405f8cea 0x19ac07c813c80cb 0x214a038c04100df)) (q (w 0x214a06fc1d300a2 0x58e079813d895e 0x37e02080df0d56 0x4e40c4804100de) (w 0x17e02080df00be 0x10402f81590035 0x58c340405f83a6 0x37e09d829680df)))))) (q (q (q (q (q (w 0x1be020806f0cf1 0x1da209cc13d03cd 0x1bc0a3813d85d2 0x194362406f8082) (w 0x1960e9804100de 0x8741e8406f80e2 0x1c4133809080e3 0x7d409282b1055e)) (q (w 0x1b440398071889a 0x1ce33786850c76 0x566024852104a5 0x87403985c10202) (w 0x2ca039c6850cde 0x18c1c6831f0f7a 0x28413185af074e 0x1cc32c80f70e0a))) (q (q (w 0x74c02f806500de 0x7d40a185e482c7 0x9ac0c080890287 0x50c2d6407380e6) (w 0x1cc05988f70112 0x2cc1df81b680e7 0x6c25780a100c6 0x58c06a8073074e)) (q (w 0x19402f81d300de 0x9ac35887ba80bf 0x17c33c86c90cc6 0x424070405f80ca) (w 0x4e4032c05f0082 0xa24080855080df 0x194084801b095a 0x1762032c05f03a6)))) (q (q (q (w 0x172a039c247039a 0x1eea044c5af039a 0x6da070c0230336 0x28407083a700c6) (w 0x1cc04480d500ee 0xefc0378023014a 0x24c0e980410212 0x19402f81210246)) (q (w 0x9f40e685d28047 0x17c09080650046 0x34c0a340238212 0x144408a405f8ce2) (w 0x874059895310ca 0x19c4345805f0cb6 0x10401186950d22 0x1c2c02081f88047))) (q (q (w 0x4c05a86da80bf 0x17c00980410072 0x1c2c02081de8073 0x1be254814680cb) (w 0x19440a340778dbe 0x12c4ce408984d6 0x15c21684fb0a86 0xab437d825502ce)) (q (w 0x3e405980af014a 0x17c01180410cd6 0x242011c0650072 0x19c15680df005a) (w 0x51c0de84a9018e 0x19401180770112 0x572011c0390082 0x104011870b042e))))) (q (q (q (q (w 0x1a44037868e8047 0x8c016c68b0ce2 0x42403940238082 0x7342eb40398242) (w 0xe40b984a9030e 0x8c020812100be 0x5f434740238212 0x8c01640398d22)) (q (w 0x14434340238082 0x96c1b887b8805b 0x98c2d781010b96 0x45c08481f08083) (w 0x1961f2801a80bf 0x19e36f84a90dc5 0x214a037c86f0305 0x4f405e407793fe))) (q (q (w 0x128c03c89dc8113 0x25f2057c5450a86 0x26e15685430136 0x42c03c87cd0639) (w 0x2bc1c180c113ba 0x1e404540af81de 0xc7c3a780c11242 0x3a021c0430ac6)) (q (w 0x4044474079813e 0x974025831d0812 0x44c499801b003e 0x8c03c82e9034a) (w 0x251c0688374816b 0x47c24583788183 0x30408080990726 0x2dc02d81bf0cfe)))) (q (q (q (w 0x2d400d89f513da 0xa3417480b30142 0x2454218409f813e 0x2205ac07b02a2) (w 0x151416b80fb017e 0x102406d836b0022 0x76c38a8351063a 0x45c2188583085e)) (q (w 0x1e40d280d70282 0x260118109013e 0x12d40c788210dbd 0xe9417480a1001e) (w 0x5bc3ec83bd07de 0x4c0bb80230012 0x86c00482e90142 0x46004801305d2))) (q (q (w 0x8c00881170169 0x107403a81608023 0x26ac0aa80bb0216 0x3a41aa83bd028a) (w 0x1e603d83a50016 0x5040f9874d02a9 0x2203cc00b00f2 0x21342ce84b5017a)) (q (w 0x2c05580790342 0xba405081090012 0x22008c0230022 0x10c2004c0110112) (w 0x75c1e6401180ae 0x150c156801b0e92 0x4cc40780f507b2 0x7e4004800d0046))))))) (q (q (q (q (q (q (w 0x7540254079801a 0x226499841d063a 0x151444883830b35 0xc5c25080af0f8a) (w 0x69408980ef0112 0x8c03c800905de 0x6ac00d40798212 0x1e40c980090113)) (q (w 0x1e4026806480f3 0x23dc0e0868480f3 0xfbc1de80b30092 0x1e409987d9043e) (w 0x104340409f8012 0x1a140f6865901ee 0x10604f80b30012 0x10b415983a703c1))) (q (q (w 0xc10f85e50cd6 0x57406280668007 0x2cc0208003014a 0x240d58079013e) (w 0x5141aa83bc8007 0x592020c00b01d2 0x7cc05985210ef6 0x104012818d0282)) (q (w 0x4402b802101de 0xbbc01180ab07de 0x2408480790006 0x9603181608043) (w 0xcac46f88a7073d 0x10427d81410812 0xbbc01080e5004a 0x42400180ab0022)))) (q (q (q (w 0x8c03c800b0012 0x1f641de81588007 0x19c410e80790266 0x8600480030cb6) (w 0x84012c17d0d21 0x86001868f009a 0x94052877b0085 0x42405583ef05de)) (q (w 0x196c059868f009a 0x2403c80030042 0x45c05a80228007 0x440fc40218006) (w 0x45c010805f0356 0x162001c0090006 0x45c27d800980da 0xc0ce801a8023))) (q (q (w 0x70c3334021801a 0x17c40c685d48047 0x2082020ca33004b 0x8843ec83ef074a) (w 0x3f41de82950087 0x6c11083a50fb2 0xc10c80210006 0x28c404e8021801a)) (q (w 0x172010c0210006 0x2c420b405d8276 0x16e2031c2ad0a86 0x1142033c5d50202) (w 0x124c24881cf103e 0x261c08783910cfe 0xc8c17480a100b6 0x19f400986750166))))) (q (q (q (q (w 0x5342be853a80db 0x1dc4c380690922 0x19d4059832300da 0x102c08486850cfa) (w 0xa6409240698026 0x227c0d7406d8376 0x282c4f680cb1312 0x1b40f585bb13ea)) (q (w 0x28429b80130006 0x27b2036c0b305d2 0xba4050806d00b6 0x5cc00d80690026) (w 0x4aa02dc0030042 0x27d400f89fb042a 0x288a02dc01b00b6 0x259a034c05b0006))) (q (q (w 0x3f4218821306be 0x8841d287d908da 0x442036c05b0006 0xab42a181e909ee) (w 0x1ba40e3826b018e 0x16c0ce812700da 0x16a010c0030042 0x102036c0030442)) (q (w 0x26f402181bd077a 0xba401187d904d6 0x1a40ce806d0076 0xb2c010800300b6) (w 0xa32010c00300b6 0x8600180211462 0x1ba402384b70049 0x2662012c121023a)))) (q (q (q (w 0x940848055039a 0x2608b80088077 0x2802020c1cd048d 0x102021ca11026e) (w 0xec2558009031a 0x35c021801b004a 0x48409180030212 0x28c18340098042)) (q (w 0x40402e83910512 0x35c04981170862 0x24033800d0132 0x48c090801b0212) (w 0x35c00880030042 0xb2a004c0210212 0x84001800900be 0x2e2008c28d0013))) (q (q (w 0x53c21284b90332 0x84004868d0022 0x14c004c1090006 0x1d840ea820c8023) (w 0x56a010c827103a 0x1cec01081950096 0x55c0d88827103a 0x2464017402188de)) (q (w 0x960e88097025e 0x222017c9fb0035 0xb7c108403b85ba 0x10e083803a8083) (w 0x1b8c0af882d0bb1 0x12bc16e866b0d02 0x1f62025c03b0142 0x67a01fc2dd007e)))))) (q (q (q (q (q (w 0x1b7c10e87b9105a 0x844050854f0cfe 0xfe01d804b007e 0xfc3b483a50109) (w 0x109c16f803b0422 0x804021403f8076 0x150401d403f807e 0xfe01f82df0142)) (q (w 0x6b2021c75b0035 0x832025c149135e 0x7141774055838a 0x17e0e2876880b7) (w 0x282033c6f50141 0x7144c040698a46 0x1de0e2809480db 0x222203cc11b0141))) (q (q (w 0x104306408588ea 0xee170803b007e 0x1fbc02c887b059d 0x180a01fc857080a) (w 0x21429540418fe2 0x3c42f9408590fa 0x131c10c40938bae 0x131c01d8038812b)) (q (w 0x19e1a480668133 0x1d6204ec16f11f1 0x25401d80030fe2 0x19c2dd40038192) (w 0x85c1df80710102 0x143c0c984c702de 0x7b400180290eb2 0x1b2c12680950132)))) (q (q (q (w 0x19e06484a90c5e 0x19c13480850bad 0xa425488f704c2 0x25404c81ed0006) (w 0x19e0648759049a 0x27410b83210251 0x2104263875900ce 0x7b4001808d0326)) (q (w 0xe3f880950192 0xec3ac803f0011 0xc06487f100cf 0x1c602f801a8007) (w 0x1642001c4c70006 0x12e0a4804b0486 0x222040c003049a 0x2260f68085849a))) (q (q (w 0x10202dc03b00b5 0xe2020c03b0012 0x177a01cc03b009a 0x1140c5805d0566) (w 0xc07280090fe2 0xec12680890072 0x256400c81748073 0x11043f881db006e)) (q (w 0x1a40d14019825e 0x645278145021a 0x65c1b583670862 0x10143f780290a7e) (w 0x25c0a587f107de 0xec0d580390102 0x212001c003049a 0xe001801980be))))) (q (q (q (q (w 0x6ac00180670035 0xe00c87f1049a 0x1a3c026803d0081 0x20842e240198076) (w 0xfbc44884a1077a 0x3243ad83a5085a 0x93405480030032 0xde01d80090c26)) (q (w 0x1df4304875b01e5 0x2401b811700f6 0xde3f880030076 0x7744bd81e90839) (w 0x2a40c58091055a 0xdc00c803b0012 0xde3f88003049a 0x1fc408b877d0085))) (q (q (w 0x2412681ab006e 0x78a01bc0030076 0xec004860d13ee 0x4b40494039806e) (w 0x1f9433f877d0262 0xdc00c8085096a 0xf2a00cc0030072 0x117c03680770322)) (q (w 0x1db4001403788de 0x214c2ff40038032 0x6601d80090006 0x214c01cc003010d) (w 0x1060048118807b 0x8e0018023005d 0xdcc020821f0055 0xbe001803b007a)))) (q (q (q (w 0x2403c83a50041 0xc01e803b0bfe 0x214c3f8802f0046 0x17fc00980ff0043) (w 0x4e01d80090006 0x27ec33481e30041 0x4e00982eb0006 0x4a011c05b0041)) (q (w 0xbe010805f00a6 0x9c0aa815300fd 0x2e04b80170016 0x8400bc54100a5) (w 0x24ec2a340278026 0x258425188270f62 0x231c04688b11092 0x8c009802708de))) (q (q (w 0x4d40da4027805e 0x1f64005846d0882 0x9c01780130046 0xbc0118027004a) (w 0x1d402a400b8026 0x98404d80c68047 0x10dc220806f1002 0xac10f80970096)) (q (w 0x196c009808f06e6 0x19a425a86150076 0xbac01780210006 0xc005806b0016) (w 0x4e01d80108017 0xc01d80110bfd 0x86202814a8023 0x29a008c8530021))))))))) (q (q (q (q (q (q (w 0x26d4175803b0012 0x14c01c800b007a 0x96005803d136a 0x2c30280510031) (w 0x2601d800913ee 0x214c005800302fd 0x4600480170022 0xc00988530799)) (q (w 0x1f9400940178016 0x209a005c00b002e 0x440128935125e 0x19a2004c00b0012) (w 0x196400487f102d6 0xe00482eb0006 0x39c001400985b6 0x4606e80028017))) (q (q (w 0xa009c2c90005 0x1fd4001401785c6 0x9617380028033 0xa013c2a30005) (w 0x614001402b827e 0xe60e58002805f 0xa01dc17b0005 0x2274001403d82e2)) (q (w 0x10e06180028083 0xa003c0070005 0x272c3014003806a 0x9ac03e40358bfe) (w 0x541c4801d042a 0x184a022c9f9003e 0x239c4074035806a 0x200c2a185450162)))) (q (q (q (w 0x62005c00b0022 0x62025c00d0106 0x412026c00d00e2 0x12d434787810206) (w 0x13401b8009001e 0x3fc046804b0032 0x19a2007c00d0032 0x64007803783c6)) (q (w 0x1e04082400d801a 0x29400d84b50d1e 0x3600b800c801f 0xb3a025c009007e) (w 0x45c00481690076 0x12e025803b801a 0x13600c89b503ce 0xee006803f0075))) (q (q (w 0x2402581d300c9 0xfc178803a807f 0xbc402384bb03ce 0x3400c804d007e) (w 0x1a440908072807f 0x12c00c81e7095e 0x11e004800d007e 0xfc023804f0019)) (q (w 0xec0e9403f8012 0x16201dc03f019e 0xec06b818d03ca 0x360128009001a) (w 0x16401e81e900b9 0x197a01dc00d01ae 0xc201ec5cf04d2 0x88c03040318072))))) (q (q (q (q (w 0x1d940d3403f86a6 0x105c38a80490776 0x5410a800b04a6 0x6432d802d0002) (w 0x560ec8029001a 0x3341f780ed0fdd 0x1c7c130852d02da 0x854006803f04a6)) (q (w 0xb600c80610002 0x19bc1dd80d9034d 0x2c17a84170e2a 0x401685c90712) (w 0xb6006801900c2 0x26cc00580630fed 0xb401e815d0002 0x643f2800d002a))) (q (q (w 0x2e01d81d90052 0x400e80390a85 0x184c0eb82ad0036 0xa4449860f0eda) (w 0x9a400c87e5001a 0x180c01d85ff0b8a 0x2e01280170016 0x6a00ac027032d)) (q (w 0xa42878015000a 0x6402f800d002e 0x196c0718694800b 0x200ac0170b9a) (w 0x6402f815d0f0a 0x40d980188003 0x17c0ec8029002a 0x5c00280490032)))) (q (q (q (w 0x8a002c76d0003 0xcac3b38703015a 0x9c04540158632 0x10244ce83d70a86) (w 0x1df42168043002a 0x3400c800500ae 0x10200ac0010016 0x4c00881db01d6)) (q (w 0xe3403a8145066a 0x10c20e802f0676 0x1f6401588f10812 0x15c07e877d0882) (w 0x1400a800b001a 0x15040dc40118002 0xcfc4fc40138032 0xca00dc15d0e3e))) (q (q (w 0xc7c009801b0712 0x1402b8011146a 0xa400080150a82 0x3400580170032) (w 0x600480250076 0x82002c00f0031 0xc2005c001001a 0x114003801f001a)) (q (w 0xa400280078016 0x1c00c80370016 0x7ac0058034800b 0x40400286030b4e) (w 0x35a002c0010032 0x400281170006 0x48025002e 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h95 h97 h107 h110 h112 h114 h117 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1223,(R u112 Z2266 112),Z3965⟩,⟨(R u65 Z440 65),Z1429,(R Z2694 u114 114),Z4061⟩,⟨(R Z720 u110 110),(R u95 Z1635 95),Z2995,(R Z720 u110 110)⟩,⟨Z964,Z1988,Z3639,Z964⟩⟩,⟨⟨(R u65 Z130 65),Z1259,(R u63 Z2396 63),Z3993⟩,⟨Z525,(R (R Z1473 u31 31) u157 157),(R u126 Z2793 126),(R Z4103 u107 107)⟩,⟨Z783,Z1751,Z3112,Z783⟩,⟨Z1025,Z2043,Z3870,Z1025⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),(R (R (R Z2537 u97 97) u114 114) u117 117),Z4018⟩,⟨Z615,(R Z1526 u62 62),(R Z2883 u184 184),Z4127⟩,⟨(R u112 Z822 112),(R u98 Z1837 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u112 Z822 112)⟩,⟨(R u82 Z1120 82),Z2077,Z3916,(R u82 Z1120 82)⟩⟩,⟨⟨Z335,Z1394,(R Z2643 u119 119),(R Z4039 u107 107)⟩,⟨Z659,(R u127 (R u95 Z1589 95) 127),(R (R Z2935 u59 59) u185 185),Z4162⟩,⟨(R u82 Z907 82),Z1905,Z3319,(R u82 Z907 82)⟩,⟨Z1185,(R Z2166 u110 110),Z3942,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1227,(R Z2273 u107 107),Z3971⟩,⟨(R u65 Z450 65),Z1438,(R Z2699 u114 114),(R Z4068 u107 107)⟩,⟨Z724,Z1646,(R u126 Z3004 126),Z724⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3756,(R u18 Z971 18)⟩⟩,⟨⟨Z159,Z1274,(R u63 Z2402 63),Z3997⟩,⟨Z541,(R u95 Z1485 95),(R u63 Z2808 63),(R Z4109 u117 117)⟩,⟨Z791,Z1769,(R (R Z3120 u123 123) u128 128),Z791⟩,⟨Z1039,Z2047,Z3899,Z1039⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),(R Z4023 u107 107)⟩,⟨Z621,(R u126 Z1536 126),Z2901,Z4131⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R u63 Z3232 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1136,(R (R Z2112 u97 97) u107 107),Z3923,Z1136⟩⟩,⟨⟨Z344,Z1400,Z2647,(R Z4045 u117 117)⟩,⟨Z665,(R u127 (R u95 Z1597 95) 127),Z2948,Z665⟩,⟨Z922,(R u98 Z1938 98),Z3488,Z922⟩,⟨Z1189,(R (R Z2193 u59 59) u171 171),Z3946,Z1189⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1232,(R Z2302 u173 173),Z3978⟩,⟨Z472,Z1442,Z2717,Z4075⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1668 1) 34),Z3087,(R u95 Z758 95)⟩,⟨(R u82 Z998 82),Z2011,Z3794,(R u82 Z998 82)⟩⟩,⟨⟨Z187,Z1283,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z4008 u117 117)⟩,⟨Z555,Z1502,(R u63 Z2817 63),(R Z4114 u107 107)⟩,⟨(R u112 Z810 112),Z1791,(R u63 Z3136 63),(R u112 Z810 112)⟩,⟨Z1076,(R u112 Z2054 112),Z3903,Z1076⟩⟩,⟨⟨Z308,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),(R Z4029 u117 117)⟩,⟨Z631,(R u126 Z1541 126),(R (R Z2910 u119 119) u128 128),Z4149⟩,⟨(R u82 (R u65 Z862 65) 82),Z1867,(R u63 Z3239 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u34 Z2125 34),(R Z3929 u107 107),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z365,Z1406,Z2679,Z4050⟩,⟨Z671,Z1606,(R (R Z2961 u123 123) u125 125),Z671⟩,⟨Z940,(R Z1955 u110 110),Z3496,Z940⟩,⟨Z1196,Z2226,Z3955,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1239,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3983⟩,⟨Z512,Z1456,(R Z2724 u181 181),(R Z4081 u107 107)⟩,⟨Z778,(R u98 Z1736 98),(R (R Z3093 u59 59) u188 188),Z778⟩,⟨(R u82 Z1011 82),(R u112 Z2039 112),Z3849,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),Z2499,Z4012⟩,⟨Z598,Z1512,(R u63 Z2824 63),(R Z4120 u107 107)⟩,⟨(R u112 Z816 112),(R u98 Z1826 98),(R u63 Z3140 63),(R u112 Z816 112)⟩,⟨(R u82 Z1113 82),Z2060,Z3912,(R u82 Z1113 82)⟩⟩,⟨⟨Z317,(R u95 Z1368 95),Z2630,Z4034⟩,⟨Z651,Z1547,Z2919,Z4156⟩,⟨(R u82 Z901 82),Z1887,(R u63 Z3271 63),(R u82 Z901 82)⟩,⟨(R u95 Z1172 95),(R u98 Z2151 98),Z3936,(R u95 Z1172 95)⟩⟩,⟨⟨Z406,Z1424,Z2690,Z4055⟩,⟨Z700,(R (R Z1630 u31 31) u160 160),(R Z2990 u62 62),Z700⟩,⟨Z952,(R Z1982 u167 167),Z3602,Z952⟩,⟨Z1214,Z2233,Z3959,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1224,(R u112 Z2267 112),Z3966⟩,⟨(R u65 Z441 65),Z1430,(R Z2695 u114 114),Z4062⟩,⟨(R Z721 u110 110),(R u95 Z1638 95),(R u126 Z2997 126),(R Z721 u110 110)⟩,⟨Z967,Z1991,Z3641,Z967⟩⟩,⟨⟨Z139,Z1260,(R u63 Z2398 63),Z3994⟩,⟨Z530,(R u95 Z1474 95),(R u126 Z2794 126),Z4104⟩,⟨Z785,Z1763,Z3117,Z785⟩,⟨Z1027,Z2044,Z3895,Z1027⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),(R (R (R Z2539 u97 97) u114 114) u117 117),Z4019⟩,⟨Z616,(R u126 Z1530 126),(R Z2884 u184 184),(R Z4128 u117 117)⟩,⟨(R u112 Z823 112),(R u98 Z1839 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),(R u112 Z823 112)⟩,⟨(R u82 Z1121 82),Z2096,Z3918,(R u82 Z1121 82)⟩⟩,⟨⟨Z336,Z1395,(R Z2644 u123 123),Z4040⟩,⟨Z660,(R u127 (R u95 Z1592 95) 127),(R (R Z2938 u59 59) u185 185),Z4163⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),Z3324,(R u82 Z910 82)⟩,⟨Z1186,Z2172,Z3943,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1228,Z2276,Z3975⟩,⟨(R u65 Z452 65),Z1439,Z2708,Z4069⟩,⟨Z752,(R Z1658 u128 128),(R u126 Z3010 126),Z752⟩,⟨(R u18 Z981 18),(R (R Z2008 u111 111) u119 119),Z3765,(R u18 Z981 18)⟩⟩,⟨⟨Z173,Z1277,(R u112 Z2479 112),Z3998⟩,⟨Z543,(R Z1498 u125 125),(R u63 Z2811 63),Z4110⟩,⟨Z794,Z1778,(R (R Z3122 u123 123) u128 128),Z794⟩,⟨Z1057,(R u112 Z2051 112),Z3900,Z1057⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z4024⟩,⟨Z622,Z1538,(R (R Z2906 u119 119) u128 128),(R Z4143 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,(R u63 Z3234 63),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1141,(R (R Z2114 u97 97) u107 107),Z3924,Z1141⟩⟩,⟨⟨Z345,Z1401,Z2652,Z4046⟩,⟨Z667,(R u127 (R u95 Z1598 95) 127),Z2958,Z667⟩,⟨Z934,(R u98 Z1943 98),Z3489,Z934⟩,⟨Z1190,(R (R Z2195 u59 59) u171 171),Z3949,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1233,Z2320,Z3979⟩,⟨(R Z506 u66 66),Z1447,Z2720,Z4076⟩,⟨(R u95 Z762 95),(R u34 (R u1 Z1669 1) 34),Z3090,(R u95 Z762 95)⟩,⟨(R u82 Z1000 82),Z2021,Z3817,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1285,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4009⟩,⟨(R Z562 u107 107),Z1503,(R u63 Z2820 63),(R Z4116 u107 107)⟩,⟨(R u112 Z812 112),(R (R Z1794 u97 97) u107 107),(R u63 Z3137 63),(R u112 Z812 112)⟩,⟨(R u18 Z1081 18),(R u112 Z2055 112),Z3906,(R u18 Z1081 18)⟩⟩,⟨⟨Z309,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2619 u59 59) u179 179),Z4030⟩,⟨Z632,(R u126 Z1542 126),(R Z2911 u128 128),(R Z4153 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1868,(R u63 Z3244 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1155 u31 31) u151 151),(R u34 Z2126 34),Z3930,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R Z378 u136 136),Z1411,Z2680,Z4051⟩,⟨(R Z692 u142 142),(R (R Z1627 u31 31) u160 160),(R Z2963 u125 125),(R Z692 u142 142)⟩,⟨Z941,Z1958,Z3500,Z941⟩,⟨Z1199,Z2227,(R Z3956 u117 117),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1247,Z2338,Z3984⟩,⟨Z518,(R (R Z1469 u31 31) u157 157),(R Z2726 u181 181),(R Z4093 u117 117)⟩,⟨Z779,(R u98 Z1739 98),(R (R Z3094 u59 59) u188 188),Z779⟩,⟨(R u82 Z1012 82),Z2040,Z3854,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),Z2511,Z4013⟩,⟨Z603,Z1514,(R u63 Z2826 63),(R Z4121 u107 107)⟩,⟨(R u112 Z818 112),(R u98 Z1827 98),(R Z3149 u62 62),(R u112 Z818 112)⟩,⟨(R u82 Z1114 82),Z2064,(R Z3913 u117 117),(R u82 Z1114 82)⟩⟩,⟨⟨Z320,(R u95 Z1372 95),Z2636,Z4035⟩,⟨Z653,(R u127 (R u95 Z1583 95) 127),Z2922,(R Z4158 u117 117)⟩,⟨(R u82 Z902 82),Z1893,(R u63 Z3273 63),(R u82 Z902 82)⟩,⟨(R Z1178 u119 119),(R u98 Z2157 98),Z3937,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z426 1),Z1426,Z2691,Z4057⟩,⟨Z703,(R (R Z1631 u31 31) u160 160),(R Z2991 u62 62),Z703⟩,⟨Z953,(R Z1983 u167 167),Z3632,Z953⟩,⟨Z1215,(R u112 Z2261 112),Z3962,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1225,(R u112 Z2268 112),Z3969⟩,⟨(R u65 Z447 65),Z1433,(R Z2696 u114 114),Z4063⟩,⟨(R Z722 u110 110),(R u95 Z1640 95),(R u126 Z2998 126),(R Z722 u110 110)⟩,⟨Z969,Z1997,Z3649,Z969⟩⟩,⟨⟨Z146,Z1265,(R u63 Z2399 63),(R Z3995 u107 107)⟩,⟨Z531,(R u95 Z1476 95),(R u126 Z2799 126),Z4106⟩,⟨Z788,Z1764,(R (R Z3118 u123 123) u128 128),Z788⟩,⟨Z1037,(R u112 Z2045 112),Z3896,Z1037⟩⟩,⟨⟨Z262,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z4020⟩,⟨Z618,(R u126 Z1533 126),Z2897,Z4129⟩,⟨Z824,(R u98 Z1840 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z824⟩,⟨Z1129,Z2097,Z3919,Z1129⟩⟩,⟨⟨Z341,Z1397,(R (R Z2645 u119 119) u123 123),Z4042⟩,⟨Z663,(R u127 (R u95 Z1594 95) 127),Z2946,Z4165⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1932 98),Z3325,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1187,Z2183,Z3944,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1229,(R Z2298 u173 173),(R Z3976 u117 117)⟩,⟨Z460,Z1440,Z2709,Z4073⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1663 1) 34),(R Z3015 u114 114),(R u95 Z753 95)⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3771,(R u18 Z983 18)⟩⟩,⟨⟨Z175,Z1280,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z4006⟩,⟨Z546,Z1500,(R u63 Z2814 63),Z4111⟩,⟨(R u112 Z807 112),Z1779,(R Z3123 u128 128),(R u112 Z807 112)⟩,⟨(R Z1072 u117 117),(R u112 Z2052 112),Z3901,(R Z1072 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1341,Z2594,Z4026⟩,⟨Z628,(R u126 Z1539 126),(R (R Z2907 u119 119) u128 128),Z4145⟩,⟨(R u18 (R u1 Z840 1) 18),Z1862,(R u63 Z3235 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2117,Z3925,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z346,Z1402,Z2670,Z4047⟩,⟨Z668,(R u127 (R u95 Z1599 95) 127),(R (R Z2959 u123 123) u125 125),Z668⟩,⟨Z935,(R u98 Z1944 98),Z3493,Z935⟩,⟨Z1191,(R (R Z2196 u59 59) u171 171),(R Z3950 u107 107),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3981⟩,⟨(R Z509 u66 66),Z1452,(R Z2721 u181 181),Z4077⟩,⟨(R Z772 u111 111),(R u34 (R Z1729 u2 2) 34),Z3091,(R Z772 u111 111)⟩,⟨(R u82 Z1007 82),Z2027,Z3823,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1286,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z4010⟩,⟨(R Z588 u140 140),Z1506,(R u63 Z2821 63),(R Z4118 u107 107)⟩,⟨(R u112 Z813 112),(R (R Z1796 u97 97) u107 107),(R u63 Z3138 63),(R u112 Z813 112)⟩,⟨(R u18 Z1087 18),Z2056,(R Z3907 u107 107),(R u18 Z1087 18)⟩⟩,⟨⟨Z310,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2620 u59 59) u179 179),Z4031⟩,⟨Z634,(R u126 Z1545 126),Z2912,Z4154⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1160 95),(R u34 Z2131 34),Z3934,(R u95 Z1160 95)⟩⟩,⟨⟨Z387,Z1413,Z2681,Z4053⟩,⟨(R Z694 u142 142),(R (R Z1628 u31 31) u160 160),(R (R Z2964 u123 123) u125 125),(R Z694 u142 142)⟩,⟨Z950,Z1970,Z3553,Z950⟩,⟨Z1202,Z2231,Z3957,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1248,(R (R Z2355 u48 48) u62 62),Z3986⟩,⟨Z519,(R (R Z1470 u31 31) u157 157),Z2753,Z4095⟩,⟨Z780,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3096 u59 59) u188 188),Z780⟩,⟨Z1021,Z2041,Z3866,Z1021⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),Z2512,Z4014⟩,⟨Z607,(R Z1522 u62 62),Z2859,(R Z4122 u107 107)⟩,⟨(R u112 Z819 112),(R u98 Z1828 98),(R u126 Z3221 126),(R u112 Z819 112)⟩,⟨(R u82 Z1115 82),Z2065,Z3914,(R u82 Z1115 82)⟩⟩,⟨⟨Z330,(R u95 Z1378 95),(R (R Z2641 u119 119) u123 123),Z4036⟩,⟨Z654,(R u127 (R u95 Z1586 95) 127),(R (R Z2933 u59 59) u185 185),(R Z4159 u117 117)⟩,⟨(R u82 Z903 82),(R (R Z1901 u97 97) u117 117),Z3317,(R u82 Z903 82)⟩,⟨Z1182,(R u98 Z2158 98),Z3938,Z1182⟩⟩,⟨⟨(R Z429 u137 137),Z1427,Z2692,Z4059⟩,⟨Z709,(R u95 Z1633 95),(R u126 Z2992 126),Z709⟩,⟨Z961,(R Z1984 u167 167),Z3635,Z961⟩,⟨Z1218,(R u112 Z2262 112),Z3963,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1226,Z2269,(R Z3970 u107 107)⟩,⟨(R u65 Z449 65),Z1436,(R Z2697 u114 114),Z4067⟩,⟨(R Z723 u110 110),Z1644,(R u126 Z3003 126),(R Z723 u110 110)⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z3745,Z970⟩⟩,⟨⟨Z158,Z1271,(R u63 Z2401 63),(R Z3996 u107 107)⟩,⟨Z539,Z1479,(R (R Z2802 u114 114) u117 117),Z4108⟩,⟨Z789,Z1766,(R (R Z3119 u123 123) u128 128),Z789⟩,⟨Z1038,(R u112 Z2046 112),Z3897,Z1038⟩⟩,⟨⟨Z293,(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z4022⟩,⟨Z619,(R u126 Z1535 126),Z2898,Z4130⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,(R (R u126 (R Z3229 u110 110) 126) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1133,Z2109,Z3922,Z1133⟩⟩,⟨⟨Z342,Z1399,(R (R Z2646 u119 119) u123 123),Z4044⟩,⟨Z664,(R u127 (R u95 Z1595 95) 127),Z2947,Z664⟩,⟨Z917,(R u98 Z1937 98),Z3328,Z917⟩,⟨Z1188,(R (R Z2191 u59 59) u171 171),Z3945,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1231,(R Z2299 u173 173),Z3977⟩,⟨Z471,Z1441,Z2716,(R Z4074 u117 117)⟩,⟨(R u95 Z756 95),(R u34 (R u1 Z1666 1) 34),Z3071,(R u95 Z756 95)⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),Z3774,(R u82 Z997 82)⟩⟩,⟨⟨Z176,Z1282,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z4007 u117 117)⟩,⟨Z550,Z1501,(R u63 Z2815 63),Z4112⟩,⟨Z808,Z1782,(R u63 Z3135 63),Z808⟩,⟨(R Z1074 u117 117),Z2053,Z3902,(R Z1074 u117 117)⟩⟩,⟨⟨Z300,Z1343,Z2604,Z4028⟩,⟨Z630,Z1540,(R (R Z2909 u119 119) u128 128),Z4147⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,(R u63 Z3238 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u34 Z2122 34),Z3928,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z347,Z1404,Z2678,Z4048⟩,⟨Z670,(R u95 Z1600 95),(R (R Z2960 u123 123) u125 125),Z670⟩,⟨Z937,(R u98 Z1950 98),Z3495,Z937⟩,⟨Z1192,Z2223,Z3951,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1236,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3982⟩,⟨(R Z510 u66 66),Z1454,(R Z2722 u181 181),Z4079⟩,⟨Z777,(R u98 Z1735 98),(R (R Z3092 u59 59) u188 188),Z777⟩,⟨(R u82 Z1009 82),Z2030,Z3847,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z218 u133 133),Z1287,Z2488,Z4011⟩,⟨(R Z590 u140 140),Z1508,(R u63 Z2823 63),(R (R Z4119 u107 107) u117 117)⟩,⟨Z814,(R u34 Z1813 34),(R u63 Z3139 63),Z814⟩,⟨(R u82 Z1109 82),(R u112 Z2057 112),Z3908,(R u82 Z1109 82)⟩⟩,⟨⟨Z314,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2624,Z4032⟩,⟨Z648,(R u126 Z1546 126),Z2918,Z4155⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,(R u63 Z3269 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1163 95),(R u98 Z2145 98),(R Z3935 u117 117),(R u95 Z1163 95)⟩⟩,⟨⟨Z402,Z1423,Z2682,(R Z4054 u107 107)⟩,⟨Z698,(R (R Z1629 u31 31) u160 160),Z2965,Z698⟩,⟨Z951,(R Z1979 u167 167),Z3559,Z951⟩,⟨Z1212,Z2232,Z3958,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1251,(R u63 Z2394 63),Z3988⟩,⟨Z522,(R (R Z1471 u31 31) u157 157),(R Z2779 u62 62),Z4097⟩,⟨Z782,Z1746,Z3111,Z782⟩,⟨Z1023,(R u112 Z2042 112),Z3868,Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),Z2513,Z4017⟩,⟨Z612,(R Z1525 u62 62),(R Z2880 u184 184),Z4125⟩,⟨(R u112 Z821 112),(R u98 Z1836 98),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),(R u112 Z821 112)⟩,⟨(R u82 Z1119 82),Z2076,Z3915,(R u82 Z1119 82)⟩⟩,⟨⟨Z333,(R Z1391 u123 123),(R (R Z2642 u119 119) u123 123),Z4038⟩,⟨Z657,(R u127 (R u95 Z1588 95) 127),(R (R Z2934 u59 59) u185 185),(R Z4160 u117 117)⟩,⟨(R u82 Z906 82),(R (R Z1903 u97 97) u117 117),Z3318,(R u82 Z906 82)⟩,⟨Z1184,(R u98 Z2163 98),Z3940,Z1184⟩⟩,⟨⟨(R u65 Z437 65),Z1428,Z2693,(R Z4060 u117 117)⟩,⟨(R Z719 u110 110),(R u95 Z1634 95),Z2994,(R Z719 u110 110)⟩,⟨Z963,Z1985,Z3637,Z963⟩,⟨Z1222,Z2265,Z3964,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
