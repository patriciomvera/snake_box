import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138553498501216) (lf 155659) (lf 155659)) (lf 102816082649227) (lf 119311441748167) (lf 3547567)) (node (lf 9731956871) (lf 101717107957927) (lf 1810525) (lf 3440987)) (node (lf 963870386017198226) (lf 499769) (lf 958565) (lf 119856968712216)) (node (lf 2214846493) (lf 8707854109071898132620) (lf 139104933028053) (lf 1425475))) (node (node (node (lf 9597689991) (lf 16644915320) (lf 9597689991) (lf 9597689991)) (lf 11745443982) (lf 53332287348761) (lf 3227941)) (node (lf 1204243) (lf 8120639513) (lf 139103053766869) (lf 3359091)) (node (lf 7969822190145161576584) (lf 1468213065706651654) (lf 136904835915945) (lf 117658213859356)) (node (lf 319523) (lf 14027432081) (lf 141303956283577) (lf 12214640694))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 119311441666201) (lf 3440955)) (node (lf 10182981059645553156114) (lf 1414163272303001626) (lf 15101321435) (lf 3391869)) (node (lf 120407060603019) (lf 14564335817) (lf 130307900154029) (lf 14362001438)) (node (lf 1876141) (lf 120410819158163) (lf 1711436585662906428) (lf 136351925076026))) (node (node (lf 11476885643) (lf 12416622771) (lf 1558296054712582170) (lf 3162439)) (node (lf 47830836371475) (lf 8389107771) (lf 141302345441441) (lf 15033565280)) (node (lf 103914386186381) (lf 15772246155) (lf 134156727894226) (lf 1335363)) (node (lf 8486285992611741450374) (lf 16443416787) (lf 2105567) (lf 136353804124246)))) (node (node (node (node (lf 1335431) (lf 1917157) (lf 1335431) (lf 1335431)) (lf 6862972516324592599178) (lf 118211661586583) (lf 3277079)) (node (lf 783705509597364358) (lf 828762948696850582) (lf 53332555816989) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 680003) (lf 2007269) (lf 15436283928)) (node (lf 6509830175) (lf 14027382927) (lf 9298276040563618513076) (lf 1425509))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 66526963769429) (lf 3244331)) (node (lf 3422773267) (lf 136901614297257) (lf 139103053766813) (lf 3539315)) (node (lf 50029859676187) (lf 127008023060679) (lf 130307900334283) (lf 15369207836)) (node (lf 1368227) (lf 123709085556881) (lf 141303956185305) (lf 133053121708086))) (node (node (lf 1812062219) (lf 8929061901273753084066) (lf 136903762026649) (lf 3350935)) (node (lf 99516339626131) (lf 103916399648923) (lf 1827035) (lf 3539325)) (node (lf 837755303000948874) (lf 14564270217) (lf 1067481769849749676) (lf 1875998)) (node (lf 161630826807302) (lf 133605092909203) (lf 141304224719037) (lf 15033172035))) (node (node (lf 86321394720907) (lf 12685090997) (lf 121510733439179) (lf 3244363)) (node (lf 47832446984199) (lf 8389107741) (lf 9445746397716005191840) (lf 16241524850)) (node (lf 6936696433977169445004) (lf 6241755211) (lf 2007157) (lf 14631067738)) (node (lf 15637749927) (lf 14564368533) (lf 17249018081) (lf 15369715802)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 11611234445) (lf 999917878962077846) (lf 3522841)) (node (lf 114909770817679) (lf 100617260679318) (lf 68725987057749) (lf 3490145)) (node (lf 119307280490633) (lf 1679561) (lf 127008828350631) (lf 138548666662936)) (node (lf 6509830169) (lf 14966939791) (lf 2039929) (lf 16241770610))) (node (node (lf 13355901063) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3277107)) (node (lf 14161191059) (lf 833265998702641304) (lf 123709890863261) (lf 3375481)) (node (lf 32437673615371) (lf 15503777927) (lf 129758144512202) (lf 136349911810076)) (node (lf 160535408967714) (lf 63228026216531) (lf 1153058410180968664) (lf 117660227125306))) (node (node (lf 5033385995) (lf 1482805) (lf 136903761928345) (lf 3506497)) (node (lf 954862087519248530) (lf 103366643826858) (lf 193520556802136) (lf 1179678)) (node (lf 981886983751221386) (lf 1486229663507824650) (lf 64329148424243) (lf 16643981342)) (node (lf 100616656707719) (lf 1089988771796639890) (lf 139104664527037) (lf 16912449603))) (node (node (lf 112710479126669) (lf 16443220149) (lf 122610245066907) (lf 3342675)) (node (lf 118207768879251) (lf 103916399599773) (lf 1859683) (lf 10200793112)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 112434676543674628493180980) (lf 1884323)) (node (lf 1400875) (lf 9003002018649834406036) (lf 3227907) (lf 136354072559706)))) (node (node (node (node (lf 2617368583) (lf 16242229362) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 66526426882133) (lf 3440927)) (node (lf 936828446616682632) (lf 8120639543) (lf 123709890978005) (lf 3260771)) (node (lf 6789122479188201341064) (lf 1876173) (lf 1044962122311188646) (lf 11678220316)) (node (lf 123705863905425) (lf 122059750981774) (lf 1693419988130136120) (lf 12214362166))) (node (node (lf 92918464454791) (lf 102816485367955) (lf 123709622509769) (lf 3506487)) (node (lf 12013756563) (lf 1116994424494424216) (lf 9298167940976811344076) (lf 3506553)) (node (lf 50031738707979) (lf 14027399367) (lf 1062978719843958954) (lf 1425438)) (node (lf 1417385) (lf 120410953392339) (lf 1153058409375531192) (lf 15369453626))) (node (node (lf 13624254603) (lf 7852204085) (lf 1794139) (lf 3227973)) (node (lf 30238650343447) (lf 102816283967642) (lf 123710025179297) (lf 12483428410)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 1666395090623021106) (lf 12214255651)) (node (lf 127005875364007) (lf 6241820755) (lf 1153060609204125884) (lf 15369683030))) (node (node (lf 148435076464646) (lf 1396146674501828646) (lf 999920078253867162) (lf 3490135)) (node (lf 118209782145171) (lf 139100905906333) (lf 1053968771944571042) (lf 100065759117336)) (node (lf 1288047087694561294) (lf 14027432077) (lf 136905641320629) (lf 16644333688)) (node (lf 129204361732267) (lf 1540279456911474710) (lf 3326211) (lf 15436873824))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1884261) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 119311441748119) (lf 3383707)) (node (lf 11745239183) (lf 101717107957911) (lf 53332555817045) (lf 3490139)) (node (lf 963870386017198214) (lf 175925887434784) (lf 1876195) (lf 123155503644696)) (node (lf 53328528793629) (lf 14027415751) (lf 139104933028021) (lf 14362722390))) (node (node (node (lf 10134560903) (lf 16913350780) (lf 10134560903) (lf 10134560903)) (lf 11745411214) (lf 66526426882121) (lf 3260709)) (node (lf 1812111379) (lf 101717107974297) (lf 121510733455517) (lf 3391859)) (node (lf 7969822190145161560200) (lf 14430052551) (lf 136904835670185) (lf 119857237147676)) (node (lf 352291) (lf 15101206729) (lf 136905641238745) (lf 15369420854))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 136903762043033) (lf 3506491)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 15101321431) (lf 3416479)) (node (lf 120409073885339) (lf 15638077641) (lf 139104127393965) (lf 14630469662)) (node (lf 1876149) (lf 133604958691475) (lf 208915598639164) (lf 138550948364346))) (node (node (lf 13624369291) (lf 12685058227) (lf 1558295504352788506) (lf 3260743)) (node (lf 30238650327047) (lf 68723570860085) (lf 141302345375905) (lf 1876112)) (node (lf 121508719730843) (lf 129207314768011) (lf 134156727894194) (lf 14362001443)) (node (lf 8486322021408760414342) (lf 14295916693) (lf 2097374) (lf 138552827412566)))) (node (node (node (node (lf 1204363) (lf 16241279077) (lf 1204363) (lf 1204363)) (lf 8633859947400709554314) (lf 999917878962176198) (lf 3375385)) (node (lf 114908697059469) (lf 101167352135846) (lf 68725718605909) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 811075) (lf 128108608643271) (lf 15704719384)) (node (lf 2214830105) (lf 14966988943) (lf 9150688575524852891828) (lf 1876142))) (node (node (lf 11208351879) (lf 63225878470707) (lf 53332287332377) (lf 3309867)) (node (lf 10134659219) (lf 136901614297241) (lf 139103322218709) (lf 3277173)) (node (lf 50031738724379) (lf 118210990497927) (lf 130307900334251) (lf 15436316700)) (node (lf 1400995) (lf 123709085524113) (lf 141303956185273) (lf 136351656640566))) (node (node (lf 2885804043) (lf 8929043885775664726162) (lf 136904298930377) (lf 3375425)) (node (lf 99516339658901) (lf 103916399583387) (lf 1827031) (lf 3383707)) (node (lf 981870491076804746) (lf 15638012041) (lf 1135037413527748780) (lf 1884190)) (node (lf 100617059377319) (lf 133605361344659) (lf 141304224653533) (lf 1884227))) (node (node (lf 112709673787531) (lf 12416622741) (lf 121510733439131) (lf 3260747)) (node (lf 84022336846697872777953286) (lf 11658900734477227950108) (lf 9445746397716005126304) (lf 16644178040)) (node (lf 8117288054694580748428) (lf 1495245658989871116) (lf 68727597867123) (lf 15033172003)) (node (lf 12416524425) (lf 16443482325) (lf 141304157634784) (lf 15436824666)))) (node (node (node (node (lf 1006706695) (lf 16912449637) (lf 1006706695) (lf 1006706695)) (lf 15906218155) (lf 999917328870719638) (lf 3490077)) (node (lf 114908697043081) (lf 1515577) (lf 68725987057741) (lf 3514795)) (node (lf 119309428007061) (lf 1745097) (lf 127558852821190) (lf 10469228572)) (node (lf 88521223381137) (lf 14966907023) (lf 66528305946681) (lf 16644423800))) (node (node (lf 13356032135) (lf 102816619602099) (lf 123709622509781) (lf 3359031)) (node (lf 10403111059) (lf 1116994424628740264) (lf 139103322218653) (lf 3408249)) (node (lf 50029859659787) (lf 127008023044231) (lf 129758144512170) (lf 138548935098396)) (node (lf 1384611) (lf 102157552558725185994768402) (lf 1153058410180968632) (lf 119859250413626))) (node (node (lf 5033517067) (lf 3825639475) (lf 9150593986187843240136) (lf 3522881)) (node (lf 1237015) (lf 103366643826842) (lf 1585320401323098144) (lf 1335440)) (node (lf 1286173) (lf 14698520779) (lf 1666395641519816786) (lf 16912449566)) (node (lf 127005875314855) (lf 1089990970819895442) (lf 139104664395965) (lf 119861129461846))) (node (node (lf 918828891648401546) (lf 16443154581) (lf 120410684874907) (lf 3359063)) (node (lf 100615582834823) (lf 139100906021037) (lf 1594329250314862626) (lf 10200834072)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 112434676557187076642734132) (lf 1916963)) (node (lf 163830118498314) (lf 1761367) (lf 3260675) (lf 138553095848026)))) (node (node (node (node (lf 4764852231) (lf 16644882552) (lf 4764852231) (lf 4764852231)) (lf 96218744414351) (lf 48934106603545) (lf 3490079)) (node (lf 936836693155233932) (lf 66524279136281) (lf 123709890977997) (lf 3309923)) (node (lf 7969714099905612644488) (lf 1876181) (lf 127558852591782) (lf 100066027552796)) (node (lf 88521156264080) (lf 122059750949006) (lf 206716306915384) (lf 117659958689846))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 136904298930391) (lf 3522871)) (node (lf 14161240211) (lf 1531963) (lf 8265136760400524181660) (lf 3539321)) (node (lf 102814874558611) (lf 14564270279) (lf 129207784521898) (lf 12214255646)) (node (lf 1482921) (lf 133605092925651) (lf 2072701) (lf 15436562490))) (node (node (lf 10403045515) (lf 4094074901) (lf 51133398278171) (lf 3260741)) (node (lf 47830836387863) (lf 1548349) (lf 141302345474265) (lf 1179715)) (node (lf 103914654638235) (lf 120410282221707) (lf 134706483716307) (lf 12215148598)) (node (lf 127005338427527) (lf 7852466261) (lf 1153060608667254972) (lf 15436791894))) (node (node (lf 96216999387275) (lf 1396146674501828630) (lf 999920078253801626) (lf 3539287)) (node (lf 118209782145159) (lf 851282596235411612) (lf 1089997568963535010) (lf 102264782405656)) (node (lf 1288046537603203086) (lf 15906611405) (lf 139104664576213) (lf 16912769148)) (node (lf 102815948431499) (lf 1540279456911376406) (lf 3350935) (lf 15705309280))))) (node (node (node (node (node (lf 1138823) (lf 1884389) (lf 1138823) (lf 1138823)) (lf 129204361715851) (lf 119311441649815) (lf 3244303)) (node (lf 11745222795) (lf 101717107859607) (lf 53332555817037) (lf 3539291)) (node (lf 963870385950048390) (lf 581699) (lf 1908965) (lf 10201374744)) (node (lf 2214846489) (lf 14966989003) (lf 136905641074869) (lf 14631157850))) (node (node (node (lf 11208302727) (lf 136355683172466) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 48934106505241) (lf 3326245)) (node (lf 1812127763) (lf 136901614297269) (lf 139103053766861) (lf 3424627)) (node (lf 1269787) (lf 15503794375) (lf 1049465172316979368) (lf 123155772080156)) (node (lf 417827) (lf 14027399313) (lf 136905641238713) (lf 15436529718))) (node (node (lf 1138699) (lf 133603213598867) (lf 136904298930389) (lf 3522875)) (node (lf 99516071190675) (lf 1414162721943142426) (lf 1843423) (lf 3441021)) (node (lf 120409073868947) (lf 14027399305) (lf 1135037413930598604) (lf 15033171998)) (node (lf 1026919682631073954) (lf 133605361377491) (lf 141304224719085) (lf 14362001475))) (node (node (lf 13624500363) (lf 12148170901) (lf 122610379350227) (lf 3342663)) (node (lf 47830836371463) (lf 68723570860061) (lf 9445746397716005191888) (lf 1884304)) (node (lf 121506572181645) (lf 1053962173263995018) (lf 134156727763122) (lf 14362632278)) (node (lf 12416524455) (lf 14832836821) (lf 17249050873) (lf 123159932829786)))) (node (node (node (node (lf 1335435) (lf 16242221170) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 8191327264458147414166) (lf 3424537)) (node (lf 88520417992841) (lf 101167352135830) (lf 68725718605901) (lf 3408225)) (node (lf 101715094462613) (lf 630857) (lf 128108608643239) (lf 133051108442136)) (node (lf 53328528777241) (lf 14966939847) (lf 9298262528114529304756) (lf 1884334))) (node (node (lf 13355835527) (lf 63225878437907) (lf 66526963769417) (lf 3326251)) (node (lf 10403094675) (lf 136901614280857) (lf 123709890928797) (lf 3342709)) (node (lf 32437673615379) (lf 15503909063) (lf 130307900137643) (lf 15704752156)) (node (lf 1466531) (lf 1008921229187940496) (lf 141303956054201) (lf 138550679928886))) (node (node (lf 5033287691) (lf 8929061900174174208146) (lf 123709622395033) (lf 3408193)) (node (lf 117108525703317) (lf 102816351084699) (lf 1843297) (lf 10201727000)) (node (lf 981886983818403986) (lf 8560262142083443769480) (lf 1990771) (lf 1916958)) (node (lf 96218610196615) (lf 1089990970954121427) (lf 141304224653501) (lf 1916995))) (node (node (lf 112710479093899) (lf 16443187381) (lf 121510733373595) (lf 3342667)) (node (lf 84023517546404981246148614) (lf 103916399665309) (lf 9445746397715736690848) (lf 16912613500)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 68727597867061) (lf 15033720928)) (node (lf 15637881001) (lf 14832803989) (lf 3162371) (lf 15705260122)))) (node (node (node (node (lf 4764803079) (lf 16913309820) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 1777753) (lf 3359007)) (node (lf 720655664502898824) (lf 3825655861) (lf 68725987057693) (lf 3539297)) (node (lf 101715631349897) (lf 1876169) (lf 127558852821158) (lf 10469269532)) (node (lf 123705863938201) (lf 122059750981830) (lf 206716307144792) (lf 16912859260))) (node (node (lf 7305658333200028598407) (lf 100617462112403) (lf 136903762043093) (lf 3408183)) (node (lf 12013723795) (lf 1116994424628740248) (lf 139103053717661) (lf 3424633)) (node (lf 50031738740763) (lf 1035945575462789254) (lf 1062978719843958954) (lf 286750)) (node (lf 1417379) (lf 102158438002440724053245970) (lf 1153058410180837560) (lf 123157785346106))) (node (node (lf 9597722763) (lf 4094074931) (lf 8265118743802991411352) (lf 3547567)) (node (lf 17044108140563) (lf 103366643761306) (lf 193520556802080) (lf 1425552)) (node (lf 51131384569883) (lf 15772262603) (lf 1666395641519816754) (lf 1425443)) (node (lf 127004935774343) (lf 1089990970954113170) (lf 1153060609204256988) (lf 123159664394326))) (node (node (lf 918828892453707914) (lf 9002857885867424759956) (lf 999920078253867210) (lf 3408215)) (node (lf 118207768879239) (lf 139100906021021) (lf 13060808269526108487714) (lf 10939990040)) (node (lf 1288047087694594070) (lf 14832771277) (lf 139104933028083) (lf 1917091)) (node (lf 102816082665643) (lf 48934106587159) (lf 3285391) (lf 15033213024)))) (node (node (node (node (lf 2617434119) (lf 16913318012) (lf 2617434119) (lf 2617434119)) (lf 11745444006) (lf 53332287348809) (lf 3522847)) (node (lf 936836693155233928) (lf 3825639449) (lf 139103322218715) (lf 3342691)) (node (lf 7969822190145161576596) (lf 125358554317000) (lf 127008761233574) (lf 102265050841116)) (node (lf 123156108116112) (lf 122059348295822) (lf 141303956283625) (lf 119858981978166))) (node (node (lf 110511187435657) (lf 133602810945683) (lf 123709622509721) (lf 3359035)) (node (lf 14161436819) (lf 33539064487963) (lf 9298154428528259072156) (lf 3187075)) (node (lf 120407060603027) (lf 15638012103) (lf 139104127639757) (lf 12482723870)) (node (lf 1876137) (lf 118211795902611) (lf 208915598835804) (lf 15704997946))) (node (node (lf 11476787339) (lf 7852236853) (lf 1558296054712647754) (lf 3293509)) (node (lf 47832447000599) (lf 4094124085) (lf 141302345474257) (lf 14362476630)) (node (lf 103914386186389) (lf 15772377291) (lf 134706483716275) (lf 12482723875)) (node (lf 127005875298439) (lf 14564368595) (lf 1139544861982818492) (lf 15705227350))) (node (node (lf 9731956875) (lf 1396146674501730326) (lf 990912328639266970) (lf 3359067)) (node (lf 819738705199775878) (lf 1135011022429913260) (lf 1089999767986790562) (lf 10201096216)) (node (lf 1318945) (lf 14832738445) (lf 139104664576181) (lf 12215238710)) (node (lf 129205167038635) (lf 1540278906820018198) (lf 3449251) (lf 133055940280416))))) (node (node (node (node (node (lf 1204359) (lf 1917029) (lf 1204359) (lf 1204359)) (lf 129205167022219) (lf 122609976631495) (lf 3178773)) (node (lf 11745222791) (lf 100617327796375) (lf 68725987057755) (lf 3277149)) (node (lf 1253401) (lf 614467) (lf 1941733) (lf 15369175064)) (node (lf 53328528793625) (lf 14027415695) (lf 139104664330421) (lf 15033811040))) (node (node (node (lf 13355786375) (lf 138554706460786) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 66526426882073) (lf 3326247)) (node (lf 3422740499) (lf 101717107875993) (lf 121510733389981) (lf 3506547)) (node (lf 32437673631771) (lf 13490512007) (lf 1117020815994978472) (lf 10469810204)) (node (lf 811043) (lf 15101206673) (lf 136905641107641) (lf 15704965174))) (node (node (lf 1006739467) (lf 6863008549520194945170) (lf 123709622493337) (lf 3277117)) (node (lf 117108257235091) (lf 103916399648939) (lf 14967070935) (lf 3506557)) (node (lf 120409073868939) (lf 15638143177) (lf 1135037413930598572) (lf 827422)) (node (lf 1368103) (lf 120410953375891) (lf 141304224719069) (lf 14630469699))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 122610379350219) (lf 3162443)) (node (lf 47832447049751) (lf 8389107765) (lf 8302034753247350751392) (lf 1917072)) (node (lf 121508719730829) (lf 1679437) (lf 133605831098546) (lf 14630469667)) (node (lf 11342766217) (lf 16443449557) (lf 17249050849) (lf 14630559834)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 999917878962176150) (lf 3490073)) (node (lf 114908697059465) (lf 101167352037526) (lf 68725718605853) (lf 3440993)) (node (lf 119307817394325) (lf 11953940565911115726914) (lf 128108608413863) (lf 136349643374616)) (node (lf 6509830173) (lf 13624729743) (lf 9298276040562678857908) (lf 1917102))) (node (node (lf 11208417415) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3162419)) (node (lf 12013707411) (lf 136901614182553) (lf 139103322218701) (lf 3252619)) (node (lf 50029859659795) (lf 14430036103) (lf 129207851638955) (lf 133051376877596)) (node (lf 1859747) (lf 1728595) (lf 136904835801273) (lf 12482797626))) (node (node (lf 2885902347) (lf 8929061901273685835922) (lf 136904298930329) (lf 3440961)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 53332555800609) (lf 10470162460)) (node (lf 981886983818403978) (lf 1663051) (lf 64329148555315) (lf 16241279006)) (node (lf 127005338443943) (lf 981902380739747986) (lf 141304224522429) (lf 16643981379))) (node (node (lf 95118293082253) (lf 12685058197) (lf 122610245066955) (lf 3375437)) (node (lf 100615582834835) (lf 139100906021045) (lf 9445746396616225063072) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 112434528969722038816768052) (lf 1884195)) (node (lf 15637749897) (lf 16443416725) (lf 3187075) (lf 133055537627226)))) (node (node (node (node (lf 1543626759) (lf 1917158) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 53332287348821) (lf 3408159)) (node (lf 7674566190327676371080) (lf 3825655833) (lf 105181121531399715324264476) (lf 3162467)) (node (lf 119309428007049) (lf 1745101) (lf 1044962122311188646) (lf 10940022812)) (node (lf 123705863938193) (lf 114362766901390) (lf 206716307144760) (lf 102266795671606))) (node (node (lf 84122371432583) (lf 133602945179827) (lf 119311441764505) (lf 3424567)) (node (lf 14161207443) (lf 1116994424628641944) (lf 139103053652125) (lf 3449251)) (node (lf 50031738707987) (lf 1646665) (lf 129758144315562) (lf 1335326)) (node (lf 1482915) (lf 102158438020455122562727954) (lf 1121530463204868280) (lf 12483076154))) (node (node (lf 11476770955) (lf 7852171315) (lf 9150593986187708924056) (lf 3178821)) (node (lf 17044108140551) (lf 846779546229620890) (lf 193520556769312) (lf 12214992950)) (node (lf 33537319477261) (lf 13758980235) (lf 1666395641519685682) (lf 1425571)) (node (lf 100617059360903) (lf 1744981) (lf 1153060609204256956) (lf 14362124374))) (node (node (lf 1171471) (lf 1499191) (lf 8191345281055680184474) (lf 3424599)) (node (lf 118209782161559) (lf 139100905971869) (lf 133606435250403) (lf 11678187544)) (node (lf 1288047087694594062) (lf 15906513101) (lf 136905641320661) (lf 16241680498)) (node (lf 96218878664843) (lf 1540279456911474758) (lf 3293443) (lf 15369764960)))) (node (node (node (node (lf 4764917767) (lf 16242262130) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 66526963769431) (lf 3178789)) (node (lf 936836693155217544) (lf 8120639541) (lf 123709890977949) (lf 3285391)) (node (lf 7969822186296669536392) (lf 1630279) (lf 136904835915977) (lf 10469531676)) (node (lf 123156108083344) (lf 15101206733) (lf 141303956283609) (lf 123157516910646))) (node (node (lf 756688309946753158) (lf 102816619585683) (lf 136903762043081) (lf 3391803)) (node (lf 7748434236364146507923) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3375485)) (node (lf 102814874558603) (lf 13490512009) (lf 139104127639725) (lf 548894)) (node (lf 1482925) (lf 133605361361107) (lf 208915598835772) (lf 133053390143546))) (node (node (lf 13624270987) (lf 7852171285) (lf 1558296054712647706) (lf 3342661)) (node (lf 30238650327059) (lf 4094124061) (lf 141302345441489) (lf 14630912090)) (node (lf 121506572230805) (lf 14698504331) (lf 134706483585203) (lf 12483584058)) (node (lf 6715398561535624495238) (lf 14832804051) (lf 9445872510601273245884) (lf 133055269191766))) (node (node (lf 96216999387271) (lf 1396146124410372118) (lf 999919527894007962) (lf 3391835)) (node (lf 963853893275631750) (lf 1135011022027194524) (lf 827491) (lf 117657945423896)) (node (lf 18144022470681) (lf 15906480269) (lf 134706483601589) (lf 12483674170)) (node (lf 129204227498123) (lf 122610110882003) (lf 3514795) (lf 136354475212896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b92415c3c50815 0x20be3c6882d8106 0xd54418c3410639 0x20ce2f0839d0736) (w 0x20d61ce83390731 0x3d400848378bc2 0xc8c20584110792 0x17841b08355063a)) (q (w 0x20ee36586149073 0x20fe0ba883d8c96 0xe64420c3a10da9 0x3c4008805d040a) (w 0x156c2078537065e 0xc8c18e83550a62 0x10542e285090af6 0x10c438448438bc2))) (q (q (w 0x211e09a8174908b 0x1fc43a887c10312 0x212e02e80889093 0xe62426c0b305a5) (w 0x2146041884f8742 0x180432948538bc2 0x215621886cc8ca7 0x211640d88450ff1)) (q (w 0x179c2f2832d1086 0x215e09282d29087 0x193c42cc6b70d69 0x1b8442a86ea90b7) (w 0xc74014839b074a 0xd841aa88390022 0x10441e4855b0a62 0x178420a88430816)))) (q (q (q (w 0x17142f385e50a12 0xe9437048438af6 0x21562f080290736 0x5d442ec1350f69) (w 0x2cc3a282d3030a 0x1f9418e88550022 0x34c1b0835d06aa 0x102c1a0845690bf)) (q (w 0x178429883950ab6 0x15ec2e285e70bca 0x166430086ba90c3 0x4405a885f0c3a) (w 0xd84150856910aa 0x21562848355063a 0x4242fc4f70a25 0x102c20880290792))) (q (q (w 0x17841a183470736 0x44043878690c7 0x104420988330792 0x1c0c2e485e110aa) (w 0x17942f387ff1086 0x21841b085090af6 0xd5402e853690ab 0x3c407a831d0022)) (q (w 0x102c20984411066 0x110418e48658bc2 0x14c41aa883910cf 0x171428488650ab6) (w 0x20ec35848398af6 0x1b52432c59902f2 0x20cc434c0870102 0x1adc347486b8a12))))) (q (q (q (q (w 0x135a437c6b510db 0x1a3c36888718312 0x1fac09a87ba90e7 0x18540ba812505a6) (w 0x624438868b0c06 0x21ac20880d30e96 0x17841e4855f0022 0xd7442a88430b92)) (q (w 0xd5418e88630a26 0x21841b085090af6 0xa400848639072 0x104c2b38833016a) (w 0x14242f088630816 0x20e443083610af6 0x218e41d868a90c3 0x2192435c6cb0d61))) (q (q (w 0x1c243a581910542 0x20cc06980771036 0x13dc2ad840b0826 0x178441c885510c2) (w 0x15ec2f285690a12 0xa842cc48339086 0x17f435a85989073 0x206c3d288730532)) (q (w 0x2186365868a90ab 0x215231ec6cb0c79 0x17942f083990742 0x82442986e490ab) (w 0xe2402e83810422 0x14dc2b4832d10aa 0xc741aa85c70b8a 0x1e3242ac5090646)))) (q (q (q (w 0x14dc19688550406 0x1424191831d06aa 0x7e40f048558b8a 0xa4414681e5038a) (w 0x44102878c90cb 0xcb442a886501f2 0xd542e28537065e 0x1fe42848323063a)) (q (w 0xc741aa85310aba 0x210c419832d0646 0x15ec2e285e70a12 0x6bc29948338afa) (w 0x90c00848438356 0x7e401581df10ab 0x7a41a181c50736 0x21ce192851d0a26))) (q (q (w 0x7a40e281f90f05 0x1f6c192851d0a26 0xd5418e85330afa 0x20cc29885090af6) (w 0x21ca43ac5c51086 0x21ac31948738bc2 0x21de1ae847490d7 0x21d443cc4f70fb5)) (q (w 0x20ce2e288431066 0x149a43ac2930519 0xe541a1887b83d2 0x1784196851d0a26) (w 0x14243ee88170bca 0xf1423a487d9066 0x2206014839a90ff 0x220e014805f0021)))))) (q (q (q (q (q (w 0xe6c442c36d1061 0x104c05a8883110f 0x205a444c5e10816 0x14242b38889065a) (w 0x20cc3ee87750af6 0xd5c008488990fa 0xc8c197888b863a 0x223e04086e6911b)) (q (w 0xd5c1b680110736 0x1b9a448c7750bc2 0x17c1cd8893874a 0x22344488365063a) (w 0x21f444483c50792 0x1dd42bd85090bc2 0xd9243ec8330fba 0x115c23c88898622))) (q (q (w 0x17c44180f10166 0x104c20588850736 0xe8437348838bc2 0xe541a0888d863a) (w 0x156c196840b1106 0x1dd43ee887d09f2 0x179428485e11066 0x20ce2bd85c70bce)) (q (w 0xe8443ec3a50639 0x17841ca86e71107 0xce444648918a12 0x20c3c7488d8a12) (w 0xa3244bc6e7112b 0x226e07788998486 0x224444688970731 0x5ca446c57b0bc2)))) (q (q (q (w 0xd5c1b980110186 0xcc43858193063a 0xa84373872d064a 0x134c2cc8489102e) (w 0x15a4284868b0d62 0x22643d3489d8eea 0xa4244cc2930532 0x90c2b3889f8a22)) (q (w 0xc94198888a9143 0x1ad42cc88171132 0x34c26b868f0bfa 0x2274301867307f6) (w 0x17242e385690a12 0x208420f87750af6 0x20cc2f387fb0bca 0x159a445c31f111a))) (q (q (w 0xc9c27c80110172 0xd7c1a9831d064a 0x1d3244ec5e108f2 0x1fb444588a38312) (w 0x15ec2e38509113a 0x22342f387fb0eea 0x224e449831c9117 0x1784447839b06da)) (q (w 0x224c1cd488f8a12 0x14242f0805f06ae 0x21c443785989127 0x11e4059874d1132) (w 0x22762f0836d06ca 0x226438580ef0f4d 0xe6a44cc2a10532 0x224c008889d112e))))) (q (q (q (q (w 0x1784446888b111e 0x1dd42bd85c70ad2 0x1fec2f28821083e 0x149a445c8330bce) (w 0x144c28e81cf0622 0x224440b878f06ca 0x180c33983f7063e 0xf2c44c85990d62)) (q (w 0x15ec2b485090016 0x1fec2f28821083e 0x156c1d788330bce 0x223c448488d9116) (w 0x1ae62ff86b8911f 0x223e4478331102d 0x180c449c68b09ad 0x1d3444cc6730312))) (q (q (w 0xd7c448831f07ee 0x22341e7888f0022 0x1fec20f888b075e 0x179c2f287751042) (w 0x222e41983f30af6 0x13dc1ce88370669 0xd8429b853100ba 0x1b92446c5e1000a)) (q (w 0xc741aa83990742 0x17841988327005a 0x2234008857b0a12 0xc9e2e2884307e6) (w 0x21f230ec6010c39 0x2041ce839b06aa 0x80c112487d8bc2 0x3cc0eb828e911f)))) (q (q (q (w 0x11d42ad85309123 0x171c2e285e106ba 0x229612082d0913b 0x44193887d0dc9) (w 0x210c41983f3111a 0x14242bd888b0b8a 0x7a4439852690fb 0x144c28e85330ace)) (q (w 0xc9c1e7887d09ee 0x15f42bd85e50a12 0x222c446889d1086 0xc9e2e2883307e6) (w 0x5dc18181550e31 0x198c2fa860901d6 0x134c182801f0642 0x1e1c20f83f707f2))) (q (q (w 0x1854339864f0d1e 0x1ac435a86030bfa 0x46c0be87930b2e 0xa3414982b9020e) (w 0x1dc0ef817104ee 0x7141cd81f90422 0xebc05b80b10176 0x7a41a1834b068e)) (q (w 0x21cc289851d0ace 0xd5418e8337064a 0x14242f084f70a62 0x171c2f385e50ad2) (w 0x210c2be857b0b92 0x1c2e283f3111a 0x6243a540eb8142 0x17f434784d702ab))))))) (q (q (q (q (q (q (w 0x21922fac5990d6a 0x1c243d280ef0486 0x107c2fa82a10532 0x15a4284881b0ff2) (w 0x210c2be85e70bca 0x3ae07580070b8a 0xe72331c2030ef9 0x39c4234843863e)) (q (w 0x1cf2439c18910cb 0xa3243ec7390406 0xa6438487a501de 0x22362cc82930542) (w 0x1e9414980d30519 0x4d443985f502ea 0x18543f5874b0312 0x107c44686b10c06))) (q (q (w 0x179c2f287f91036 0x13dc2ae82d10f76 0x15a419380eb0a66 0x22742e288330b92) (w 0x3d420840eb9116 0x17d609a8176864f 0x221c1ce46158312 0x11ea443c5e11067)) (q (w 0x17841af839d00b6 0x146c0f6828a9117 0x624370488d83a6 0x6b41228010913b) (w 0x22a61d3839a914f 0x1af431748ab8bc2 0x8c60d882310c3e 0x163a317c29904f1)))) (q (q (q (w 0xb8c2df48ad84da 0xd0420842e38ada 0x17c29b48af8672 0xb6c42b48b18442) (w 0x61c06c817890af 0x22d613082469167 0x22de10782130bad 0xafc45cc63d0c95)) (q (w 0x22ee0c482e10606 0x22f6391835d0e59 0x145245fc3dd1109 0x15d42b248c183b2) (w 0x1b04361868c9187 0x231e17a82d2918b 0x42464c1950e89 0x180c35f48cb8eca))) (q (q (w 0x1a463498690919b 0x234626a88cf8ca2 0x13522fec5fd0c6d 0x1b0c326463790c6) (w 0x1b2c33e48d38d82 0x190a46bc68b11ab 0x1b0c31f48d98bfe 0x1a0a46dc6170c7f)) (q (w 0x1da400848d991b2 0x237646a86be8ed3 0x4246fc4a91001 0x1db400848e18ef6) (w 0x1d7e3af80108edb 0x189418785fb0cbd 0x23961d1831c91c7 0x13a427684af0956))))) (q (q (q (q (w 0xcb41ca48e78bce 0x239624d88e491d3 0xc74257839f09d5 0x1314473844d088e) (w 0x12ac18e48eb8bce 0xd4c23d48ed895e 0x10dc43348ef894a 0x23c60ec821c90cf)) (q (w 0x532479c7e911d5 0xc720a6c14f0016 0x1b2c319414f873e 0x1ae635c859891eb) (w 0x192a42dc85b0b31 0x89c16048f791ea 0x23ee2ff863891f3 0x175247ec61b04fa))) (q (q (w 0x19da47fc5070a12 0x240e30c89018d6e 0x1b2c339490587f6 0x1862484c6b1120f) (w 0x23ec13f490b8bfa 0x2cc082490d8c36 0x1d6e3ad8010921f 0x88235cc6b90cf1)) (q (w 0xa643f0491183ee 0x76414849138f36 0x245e252831c922b 0x1e7c3cd841f0f55) (w 0x246e483868a9233 0x186a48ec6c30d81 0x7a40e245ff8bfe 0x1e7c14c87fe8c37)))) (q (q (q (w 0x1f643b281c4923f 0x195e32b830e8ecb 0x248628385090bad 0x1dee40a877b0389) (w 0x17ee0d885fb0c49 0x178a312c0850449 0x16c11249238bce 0xb4405c82810022)) (q (w 0x16d2492c1f505aa 0x15e430d49278aea 0x6a42da85b90a12 0x24a628485628c37) (w 0x184168492b8a06 0xf1c207492d85a6 0x6a40d68290925f 0x24ce101821c9263))) (q (q (w 0x18d249ac2030a6d 0x9fc16089378c7e 0x24ee2ba85629273 0x14ca49ec0610021) (w 0x13142f1493f89ee 0x250e0ec82229283 0x19d44a2c6c30cfd 0x159a4a4c45f128f)) (q (w 0x15d42d8494b89ee 0x253e1af8474929b 0x1944a8c1d90449 0x2141cd8399066a) (w 0x20641d887ea92a7 0xb8416f873292ab 0x1eec16f872a92af 0x1c64174879492b3)))))) (q (q (q (q (q (w 0x25763ab801092b7 0x342498c9310021 0x57e05683ed02be 0x1f92132c26501a1) (w 0x15824afc7250252 0x8824b0c5030a12 0x259604289638402 0xd540fc85410a69)) (q (w 0x10dc1de840e8a6b 0x7860d481e092cf 0x25a628285090b65 0x25ae077823f0519) (w 0x25b63c1841f0f25 0x1c94400848f0fc9 0x83c10b853692df 0x141c1bb854a92e3))) (q (q (w 0xc4c18b83ac92e7 0x25de198839a92eb 0xad615b81bb0569 0x25215bc6b70d49) (w 0x1a82352c05700ba 0x25ee32589798d96 0x25f60dc81bf0565 0xc0a4bfc0830da1)) (q (w 0xba4469c5c111a6 0x1a8c36186349303 0x261611382d09307 0xb4a466c8cd0d41) (w 0x1aca4c3c26104d2 0x7d411046b3923a 0x262e32583029313 0xc0c4c6c8b90581)))) (q (q (q (w 0x26461118782931f 0xc30f86bd0bd9 0x15ac3a849938362 0x1a8e36186a2932b) (w 0x1552435c86b0b31 0x3424cbc6030d42 0xd24020499987d2 0x26564ca87529337)) (q (w 0x17b62f785ed0005 0x155a2f7c3390669 0x24dc13f499d8ad6 0x17bc1cc4937857e) (w 0xa6438745ef873a 0xa643be499f852e 0x180630086449343 0x13ea322c56b0b81))) (q (q (w 0x1afa27dc1af0a06 0x18c29d49a38c7a 0xd741ce49a580c2 0x17402f853a934f) (w 0x71c0f882249353 0x26b610182209357 0x26be2b482db0bb1 0x245a4d8c22b0ab1)) (q (w 0x26ce23a89178942 0x10324dac8f704f5 0x11e2206c86701e2 0x9c42ea49b7828a) (w 0x83c11049b98bb6 0x26f611582c09377 0x16624dfc3eb0bb5 0x1af433349c18ad2))))) (q (q (q (q (w 0x239624c88e48ccf 0x103c19184330639 0xc8c20849c38826 0x9b415c49c58872) (w 0x27261e2847e938f 0xc724e5c32d0739 0xcc20949cd8936 0xf9418e49cf805e)) (q (w 0x10cc21c831c93a3 0x2756197841293a7 0xae24ebc44b0639 0x1a842a949d98372) (w 0xf7c18e46a18c06 0x16e4136858c93b7 0x12644e649dd8b62 0x2786213859893bf))) (q (q (w 0x16c42da81ed0a49 0x27960ef851493c7 0x7820a7c3a3029d 0x27a614689e783ca) (w 0x170a37ac6f50021 0x180e30189eb8d7e 0x174e2e982710b1d 0x27b620783df09d1)) (q (w 0x27720d9c1b30021 0xa424f7c5b10a12 0x90416c49f18482 0x238e47181b093e7) (w 0x1bda4fac3e70ba9 0x13e24fbc77d052e 0xf1420744f98a06 0xc9e433832693f3)))) (q (q (q (w 0x11e44fdc3eb0ac1 0xd741ca49fd877e 0x280624e85d893ff 0x280e2d881ed0b69) (w 0x1b52502c5e11395 0x218c2694a078442 0x11e2505c1751413 0x5d2506c47f06de)) (q (w 0x9042b34a0f81b6 0x284e28884fa9423 0x185a50ac2350519 0xce428d4a178d86) (w 0x13dc2b04a198686 0x287646d82c29437 0x103a50fc127141e 0x242c0bc4a218876))) (q (q (w 0x85c0e24a2384f6 0x16d450185d504d2 0x289e1748302944b 0x19f242dc85b0605) (w 0x135a301c45d0c06 0x285c33f4a299236 0x4d423088470cff 0x1134223831c942f)) (q (w 0x275e22289d69457 0x73c00881f70389 0x9c41684a2d83b6 0x218c26b4a2f84ce) (w 0x28ce09381749463 0x27c04d80210085 0x132c19684128087 0x28de2438460946b)))))))) (q (q (q (q (q (q (q (w 0xe6251cc0eb0ac9 0x134a51dc06300b6 0x28fe22f8a3d91ae 0x1a0c2a986930d4d) (w 0x17e4324866c9483 0x14c2521c00306a2 0x291e1aa8a458a7a 0x29262f08353109d)) (q (w 0x1ce2525c2410ac5 0x15dc2934a4d8312 0x23ee47d8678949f 0x9ea528c2d30efd) (w 0x294e0ba890b9216 0x19de33b886d09a5 0xfe4436c90302f1 0x295e518817494ab))) (q (q (w 0x39c482c90502e9 0x296e073873894b3 0x27ca52ec06900cd 0x25c417f4a5f840e) (w 0x298e0c386f694c3 0x123c16d81710e31 0x1c62532c5bd0b7e 0x12243ca8a6785ea)) (q (w 0xa9c1474a69890e 0x197c1874a6b83a2 0x29b601985148cbf 0x152c0dc8a4f0a26) (w 0xc5c27b85610af6 0x29c607b86f694df 0x16f2319c8610c65 0xb843bf4861918a)))) (q (q (q (w 0x29d603e86d494e7 0x19e253bc3a70da9 0x81c4534a798d26 0x91c005820894f7) (w 0x29fe4d185c294fb 0x2a0634a8653144d 0x1ce231dc6550c75 0xc42074a838252)) (q (w 0x17ac2f14a858816 0xe640168394950f 0xcbc014839c9513 0x17942f149d593aa) (w 0x2a3617282c09517 0x296e3be8a5b04f5 0x1ad635a86b70d01 0x2152547c2cd0411))) (q (q (w 0x14ec28a81df06c2 0x13dc0dc8213149e 0x1e2c53783170a96 0x15842bd85670eae) (w 0xcd242ac78d09ee 0x134a527c3951512 0xcd41cb4a6f949a 0x27c36a4a918996)) (q (w 0x17a421d89e29527 0x2a5e06d8738952b 0x78254cc5e90bc5 0x2a6e145828d005e) (w 0x29f2547c061151d 0x145401981d314f6 0x7142c785210a26 0x15842b3853b04ce))))) (q (q (q (q (w 0x14f42a0878d09ee 0x1d5c42a831d06e2 0x235c26a48558f16 0x2a76073817494fb) (w 0x180a54fc1990ded 0x2dc1464aa1869e 0x14540f285b89547 0x15040e24aa58a42)) (q (w 0x2a9e1f08579063a 0x2aa627b8aa50b6a 0x150400582090a75 0x2aae18e83cf06e2) (w 0x1484556c1d30a29 0x15e411b8562955f 0xf7c51285d89563 0x14f42ba831d07ba))) (q (q (w 0x134c0be8a92944b 0x16f436086c30d1a 0x24f423d46c1890e 0x79c36087850796) (w 0xdfc28a853b03aa 0x14841b8837b06ee 0x15d4553831d0f2a 0x1e2c3ab856907c2)) (q (w 0x1b0e3c684f710aa 0xf3c1b8837711d1 0x2f43c5893d863a 0x1e3427b86c30ac6) (w 0x1a2c2684a9390aa 0x2ad633e8ab38d96 0x84c29d834f08ba 0x121c54983170a96)))) (q (q (q (w 0x21541d7878b08b2 0x2a4e2dd878d09ee 0x150429d8a8f08f5 0xefc18e837106f6) (w 0x17945124a8f89ee 0x158c5478784944b 0x1e3427b86c31526 0x1e2c42a8a250f2a)) (q (w 0x2a643c346c38eae 0xc3a361c6c31527 0x1abc20e84170cb2 0xd4419686690f06) (w 0x19f422e845f00a2 0x1afc1b385130d96 0x2a9c2de831d0a42 0x1e243c0856907c2))) (q (q (w 0x121c3c684f7075e 0x1e2c42a8a250f2a 0x24f43c646598eae 0x215405e878b08b2) (w 0x5f40b987188cd3 0xc3c1b584d502ae 0x15bc355869f0cb6 0x1a2c35f85bd04ba)) (q (w 0x180c33e86cb0cde 0x107429d834f08ba 0x1e0c10982170432 0xeec1f183df0a96) (w 0x158c334831707ae 0x1e243c084870cb2 0x1e3427b83af0a9a 0x28943ca86c30b22)))))) (q (q (q (q (q (w 0x2a4c3ab878b10aa 0x14540ea801082af 0x14ec23d852100c2 0x158c1b8837b154e) (w 0xefc1e58a8f063a 0x1e2c3ab81570f0a 0x55e3c684f710aa 0xdfc28a81e70d81)) (q (w 0x2a9c18e852106ee 0x1e3427b856907c2 0x1e2c42a8a250f2a 0x1a2c537425d8eae) (w 0x117433e86cb06d7 0x152c109853b069e 0x2f426583cf062e 0x13dc1d7825d0ac6))) (q (q (w 0x121c22c81570f1a 0x1e2c42a8a250f2a 0xaac52d425d8eae 0x108434986f70c72) (w 0xeec22e87830d06 0x150429d831d069e 0x98411381c50426 0x2a9455485630526)) (q (w 0x121c12e84150cb2 0x17843c684f7075e 0x2154512879502ae 0x1e1a12ec7570f16) (w 0x9760ab825d098a 0x55c12e84c90f09 0x74c53d824682af 0xc7429e8a8684bb)))) (q (q (q (w 0x15be26681570f16 0x145401983610021 0x84c293853b0a26 0xcc40ef46038372) (w 0x7142898515046e 0xcc412e46598a4e 0x6ec27b85130a2a 0xfdc559867284bb)) (q (w 0x9740f4851d063e 0x14ec3c587570cb2 0xcc428e466989ee 0xd8400881d50cdf) (w 0xebc32c86690cfb 0xf842b1896d0f06 0x15bc1e183bb0c06 0x1e3427b815710aa))) (q (q (w 0x135a334c7570f16 0x1b2c0b5868b02fa 0x44339806100ae 0x147418f833107ee) (w 0x13dc29d825d03d2 0x1c6427b86590cfa 0x158c30186690912 0xf841ef878312da)) (q (w 0x15bc1e183bb07c6 0x21541d7878b0eae 0x9760ab878d09ee 0x15be289887b0a39) (w 0x1e542b1856914c9 0xdfc05d80bd0162 0xc741e7853d06f6 0x1e3427b88550f16))))) (q (q (q (q (w 0x4d4161465988b2 0x14ec53d81f10efe 0x13dc1c683310e72 0x158c2a585d905b6) (w 0xf0c1f083df0c06 0x1afc3218659062e 0x19cc33c86cb0d26 0x101c3c1896d07ee)) (q (w 0xebc3ab825d0bc2 0x55c2b7831f10aa 0x9763c5878d09ee 0x158c203c5690b29) (w 0x1ac426484f7151e 0x25b41fb86730d96 0x9743c283c50f06 0x1e4c42a83af0eae))) (q (q (w 0x13dc0ab856f063e 0xb4a12ec78b0f1a 0x158c2c7865984e2 0x2aac29e80bb017a) (w 0x21543ab831d079e 0x13dc2b7832d08b2 0x19a60ab878d0f16 0xf0c30189230a95)) (q (w 0x21543ab8669062e 0x1e2c27b825d0f0e 0x1e1c26281570f1a 0x149c536460384ba) (w 0x163c03081bb0022 0xdec2b1853b08f6 0xc7454783710a7a 0x1e141df83cb0982)))) (q (q (q (w 0x15bc12e87870c06 0x21543c5875702ae 0x17520abc78d09ee 0x1ce212ec5e50aea) (w 0x44078860394c6 0x126c23a46698eae 0x7a4292467386b2 0x19f62b485c08cf3)) (q (w 0x1592360c1970da9 0x1182361c579046e 0x197418746cb826a 0x159c133858e8cbb) (w 0x62c18148558ac2 0x21bc2ca487b8542 0x4a4533877e90df 0x11242da493d826a))) (q (q (w 0x1a0e3498682944b 0x9ea52dc14708fd 0x3341f84a6381ce 0x299654084d287e3) (w 0x299e4d082a114e1 0x1e52536c4ab0ba9 0x29c624084870baa 0xe72540c49910ed)) (q (w 0x149c4f24a8f8a5e 0x4410482430372 0x176a4f2c331114e 0x27942b74a938bce) (w 0x1d5e032878b0eae 0x1d5a4f2c32d0815 0x15842b3893f0aee 0x1e340ab84f70a62))))))) (q (q (q (q (q (q (w 0x2a9e4d185c08eaf 0x1e2c3ab83550639 0x55c3c684f70a62 0x2a0e541845e8eaf) (w 0x2aa6146802f0515 0x1392555c17f141d 0x2bc1324ab394ee 0x13e60d784f884cb)) (q (w 0x77a126c1ad0499 0x14242c541df8352 0x1636284858c8b17 0x92a27ec1af09f9) (w 0x6ac104424b835a 0x8360d5820c8413 0x78a105c1ab0415 0x6b412741e38352))) (q (q (w 0x16262848588849f 0x91a124c1ad0491 0x14244564247835a 0x163e284858e915b) (w 0x14922a4c5070a91 0x141429345258a0a 0x152e283854a8a4f 0x151a2a2c5070a89)) (q (w 0x132447745478a0e 0x22d60d688b491df 0x23a24e4c4c71391 0xfac2e948e98996) (w 0x7ce0d181f28ba7 0xd422b8c5010ae1 0x14042b94351860e 0x8be0d2822e8ae7)))) (q (q (q (w 0xeca1dbc309076d 0xc241da43b38612 0x7260d081c8876b 0x13ca190c3050641) (w 0x69c27a44f3834e 0x13d60788966834f 0x27124a7c4c9129d 0x3cc53549678986)) (q (w 0x21de2648876938b 0x8c2473c4c511cd 0x6ac51641a5834a 0x28b61838a428463) (w 0xa492c1b51249 0x17e400145f78bee 0x17c62f880028bf3 0x6c2001c5f30005))) (q (q (w 0x18840d845f38c3e 0x6c631181b08c3f 0x1832187c65b061d 0x1a4c307460d8d6e) (w 0x184e34986128c1f 0x1a5a308c6550c21 0x1af433046218d7a 0x17c635785f08c47)) (q (w 0x1a6230fc6af0c3d 0x1a7c33546558d3e 0xe34f80028cb7 0xc3a0d8c69f0361) (w 0x1a242fb430f8d3e 0x1976344865c8bef 0x18b2313c6490c4d 0x19242fc462d8c92))))) (q (q (q (q (w 0x6a60d480108bf3 0x420dbc1b70021 0x6ac00841af835e 0x6b60d680108357) (w 0x420dac1b50021 0x1cdc00846498ec2 0x19ae3b880108cc3 0x42344c7770021)) (q (w 0x1de400846938e2e 0x1a663ba80108d2f 0x712008c6d30021 0x340e240098012) (w 0x3e00781c4801b 0x69a0e2c30b09e5 0x13fc0e241a78616 0x69e27f81a6838b))) (q (q (w 0x174a279c50309f9 0x179c50044fd8a12 0x1a7e00289528ba7 0x287a357c4c31385) (w 0xc7c1ca46b782fe 0xcc454c856e8d7b 0x19418e83c30356 0x6b419983ce8da7)) (q (w 0xcc0d44717817a 0x82416985150176 0x6ec0df82710a4e 0x15bc38b85630b1e) (w 0xd642f185e70bd2 0x1d5c3c586d3062e 0x13dc298893f00ca 0x1b4e262878d02ae)))) (q (q (q (w 0x6b238bc12b1519 0x1c6239bc00d0012 0xb7c18147618d82 0x1dd61508a268ee3) (w 0x1dde1e780bd0ac5 0x26823bcc20f05fd 0x24241fc4953851a 0x2a5c1fc49098b32)) (q (w 0x28061a98a4e9387 0x27ea50fc1291539 0xf842b349fb87be 0x5dc39c4a438ac6) (w 0x2a3602f836494d7 0x152254bc39b072a 0x2ae62ec8ab7842e 0x3842fc4a6d94da))) (q (q (w 0x1a7255dc17901ca 0x23742304abd8bf6 0xb94247812b0b86 0x2b0618f856e957f) (w 0x1e3a561c3bb13c9 0x22b414646d38da6 0x24b6496820a958b 0x12c41d4819709d5)) (q (w 0x3c004895c958f 0xebc2b24ac9801a 0x2b360948a0e9597 0x1dfa43ac22710e9) (w 0xc0c38c82e10286 0x194c1814acf944e 0x2b4e46e845e95a3 0x36c22f894707f1)))))) (q (q (q (q (q (w 0x1e0a56ac3b1084e 0xec45414ad793ca 0x170435f88d515ae 0x15ac38c848112b6) (w 0x1e5436987910f26 0x235435f85bc9507 0x1ce41d8812908be 0x120454184c30f06)) (q (w 0x12b438c83df07ca 0x1e4c2b584990f0a 0x12ac3ca86d30f22 0x2a0e3c6878b063a) (w 0x2a62484c0dd1211 0x2a0e5418ad7898a 0xb940958ad30b81 0x2b6641e830295a7))) (q (q (w 0x1ce437b812915a9 0x2aca56ac6d50332 0x29dc2734adb9506 0x25042f08add9506) (w 0x1c642478ad495bf 0x179c3ca8adf0d82 0x1b4c3c887931282 0x2b7e1158a5295ab)) (q (w 0x1762570c1750e71 0x130c56d4ae385ea 0x152a572cad50f06 0x2ba629d8ae78426) (w 0x130c56e4aeb8a62 0x1bda56acad50f06 0x1b240cc86530eea 0x123c17485c10daa)))) (q (q (q (w 0x1d843bac17d0ad6 0x2b942f3879515aa 0x1d8636987910f26 0x6a256ac0dd07f1) (w 0x29dc2754ae58056 0x270a53bc4c51506 0x15ac2cc86b1120e 0x29dc2f387950542)) (q (w 0x111c37b84150f26 0x1d8421987830762 0x1b4c3c8878b063a 0x242614d89089387) (w 0x270c27084d90bc5 0x26bc2cc44d98ec2 0x241c32986b10606 0x17c4ae44e18cf6))) (q (q (w 0x2a14059895c8ec3 0x11d423c8063081e 0x130456d49c38772 0x2b6e43b878e94ef) (w 0x13643c284c115b9 0x28ec544895c95bb 0xd743c74aed88e6 0x2b6c1e08aed08f6)) (q (w 0xc7453b8add09c6 0x1e142608a830f16 0xf7456d44e389b2 0xc7426c878509c6) (w 0x2b4a26cca830f16 0x24742df44e3891e 0x160455c85d494ef 0x14fc1348ac89573))))) (q (q (q (q (w 0x280c2da85d50bb2 0x2aca569c78b0b02 0x111454184c50bd2 0x11163c5831d09b2) (w 0x103a26cc35d15d5 0x123c22f4a83875e 0x9c42c54ab38252 0x2bae15b868095bb)) (q (w 0x104a520ca4108b9 0x2b742ed4aef805a 0x1e2c5644add8baa 0x120453485da9593) (w 0xa4c113895295e3 0x1dfc115877c92a7 0x12d425b831c95e7 0x14c4278855895eb))) (q (q (w 0x2be61d7845c95ef 0xebc298834f08b9 0x27d257dc75709ee 0x2bf656e89f587ca) (w 0x104420580b707a5 0x2c0613382d295ff 0x144a581c1c50aa9 0x13dc42a4b058652)) (q (w 0x2c2627b8530960f 0x2c2e2bd83bb0ac1 0x8dc586c57d0ac5 0x2c460e9828e961f) (w 0x1e2c18e83bf0ead 0x2c5617b8ac89627 0x11ec1e3814112b9 0x180a58bc4c708ea)))) (q (q (q (w 0x2b82301c66901ea 0x2314269466981a6 0x1d5a58cc5c115c3 0x2c6e3c58b070626) (w 0xca442f83470815 0xd8c23d4b1d8eae 0xc442a54b1f828e 0x2c2429d81570426)) (q (w 0xcf428a4b2189ee 0x6e40ef4b238a3a 0x2c9e138858e964b 0x92a594c3330821) (w 0xb6416a8b2b84c6 0x2cbe31b8174965b 0x2cc62be823b0ac5 0x81c599c13f05a9))) (q (q (w 0x3d4078895c966b 0x2ce606180be966f 0x2cee23d80bb07a1 0x2c8458d834f15f1) (w 0x1c644ad887a95f3 0x1b0636086d5153e 0x1e2c5908469160d 0x2a7e0fe82d490f7)) (q (w 0x2bfa58dc4f10aa5 0xa2a59ec3130652 0x2ac0684b3f8482 0xc725a0c1210246) (w 0x2b9a5a1c4a70946 0x2b9e298853b06f6 0x187e30f862903e5 0x1454289803303bd))))))))) (q (q (q (q (q (q (q (q (w 0xa3c130824c8c53 0x105426b4b458522 0x2d2620a85b4968f 0x2d2e21f84350639) (w 0x14ec2a080610411 0x147c2894b4d8a62 0x2c1628f8b04969f 0x2d4622884490639)) (q (w 0x20c61f283751061 0x176a59dcb3b08e9 0xc0a5a9c53f12e2 0x4f423c4b5585c2) (w 0xd6c4ae83c716af 0x16ca5acc4c7162e 0x2d6e2f28583054a 0x176a522c3591489))) (q (q (w 0x17625aec53f05e6 0x2d7e2f2858305de 0xb4416a80b90495 0xc4c1a189dc96c3) (w 0x2d9611f829096c7 0x176a5b3c2a50b69 0x2a925b4c53f05f2 0x160c2a98ac909e2)) (q (w 0x2c525b5c5e50ad2 0x2c562f285d91406 0x4825b6c2a90b71 0x160c5644b6f8076) (w 0xc4c18b844496e3 0x14940dd858c96e7 0xbdc17c8ac896eb 0x150e2a185da96ef)))) (q (q (q (w 0x17625bcc50d051d 0x1204244871916ee 0x12245b4871896f7 0x16bc5bc4b7d8902) (w 0x2d9e2bc8b6696f3 0x2dfe12081fd05a1 0x159a552caa50c51 0x85c2ec4b818796)) (q (w 0xdec1b884749707 0x2e1e1ba831c970b 0x15925c4c24105a5 0x17ea5c5c5790476) (w 0x25c416a4b8d85ce 0xabc5648acf03fa 0x16dc5268293055a 0x1bc04a4b8f8f2a))) (q (q (w 0x175c17a84ba9723 0x2e4e2ba85e504ba 0x2c123bbc7770ac1 0xb4c5394b0589ee) (w 0x69e55e81a694e7 0xcb41aa88410729 0x1af61a786bc957b 0x11725cac05d0411)) (q (w 0x241c46a83f70d7a 0x210642088e88d7b 0x136457383171675 0x293c1ca850b172f) (w 0xf7459d450b86ba 0x2e6e4188b9990ee 0x144a1b5c6bd06d5 0xf7443b4b9d865a))))) (q (q (q (q (w 0x2e8603b8a6a973f 0x1e3a5d1c3531675 0x1e2c5a5878d157a 0x19941868320957b) (w 0x29605285f9145a 0x117422f801f00a2 0x2354186c3f907ee 0xec4268868b120e)) (q (w 0x1d543c08abd0f06 0x1e3255ec791082a 0x1e2c5a583531082 0x29ae0928a6a9083) (w 0x1dc1fb83af08fe 0x2e961ca8399063e 0x1874483835d1736 0x134c34a868b0f1e))) (q (q (w 0x1e144208783149a 0x1e1c3c58415157a 0x2af610982089083 0x220619788810821) (w 0x2b4a5cdc58113c5 0x2ea618e8ba7896a 0x25725cdc3131735 0x29f25d5c08100fa)) (q (w 0xd3c1b0845d0c06 0xef44ba8bab073a 0xcb41d78aff0822 0x180e22c878713ca) (w 0xd42425c0291095 0x14c2333c6570cce 0x95c2b94bad89f6 0x1a6c0e285530ab2)))) (q (q (q (w 0x95e187865d0d56 0xfdc1fc801f0149 0x1bc0b440a580a2 0x2b244ad80cd0326) (w 0xb6c2da8a03055a 0xeb42de85c30ad2 0x199c37b8367063a 0x29420e84170842)) (q (w 0x117422f812500a2 0x1a3448388d5123a 0x1e043c4878b0d16 0x1e541d887870eaa) (w 0xfac1f08876861f 0x19762108ad48ae7 0x1aae2dc82ab1549 0x2e8a552cab90639))) (q (q (w 0x1d841cd4ab9862e 0x1d8619688e91102 0xef43b086030f1d 0x1e144f2832d15fe) (w 0x2b5605a82d28c07 0x180e42086030f19 0x13525d7c0510ccd 0x29f422e4bb18d1a)) (q (w 0x2ed634584d49767 0xd3c22e8a4d14f9 0x89c2a58af6976f 0x1dfc16a82d303fa) (w 0xd9c2e182db05c2 0x14420e84170cce 0x117422f8125014a 0x241c46a8979123a)))))) (q (q (q (q (q (w 0x293426a868b0d1a 0x1e543aa87810f12 0x1e3c1d88bb70762 0x1e1430187830bca) (w 0x180e3c885e30f0e 0x1dc57bc1790e71 0x18743c7835d140a 0x104406984d50d2a)) (q (w 0x2ede526878d065a 0x2e5a5dcc3f515ed 0xa445794b9786ba 0x15642b48227171e) (w 0x2ee41fe80d30aa6 0x25e45d284210dee 0x1a2c329861d120e 0x1dc1ca831f0d2a))) (q (q (w 0x144426a835d0732 0xc942858b9709e2 0x17941ae8395149a 0x142e5db87830f22) (w 0x1e5456783010b85 0x2bce1d286d4959f 0x11ec1ef8375063a 0x194c48e8acf08fe)) (q (w 0x142c26a86950d1a 0xd745cb84fb149a 0x17943018bb70f1e 0x21043c3878b0bc6) (w 0x180e13386588a17 0x11ea420c1251741 0x2bcc48b4acf9686 0x104c0698af695e7)))) (q (q (q (w 0x187446a845d075e 0x64426986950d16 0xd5403b88670dee 0xcb4474839b069e) (w 0xc8257bc4150f16 0x7e1fc83f7003e 0xcb43b080b70821 0x15ac2ca476193ca)) (q (w 0xc361d8830c971f 0x2e96189832315fd 0x14ec5dbc05d0731 0x13c43504bb986c2) (w 0x13442b783af0d16 0x23a41a0883115b6 0x1e2c20a878d065a 0x1a863c987910ad6))) (q (q (w 0xe5256dc3e5173d 0x21645c74b9f864a 0x1d825ddc4d10d1e 0x2eac4ba4af795ee) (w 0xcb44f28aff077a 0x28d40698178977b 0x2eac18e83bd0e72 0x2efe03b878b0742)) (q (w 0x1a5430e8a4d0daa 0x2ef420a834109a2 0x2bde3c3878515ee 0x10c42088b370ded) (w 0x299c2cd4b37882a 0x216422e83af146a 0x1344345868f11aa 0x28141a78361166e))))) (q (q (q (q (w 0x1e4c3c3832d15ee 0x1e343c285e30a16 0x2ee4440895c94cf 0x2864592854a95ef) (w 0x3dc1ba83ad0a6e 0x1bdc445807d00ba 0x10442188b370052 0x1e1c2dd86a11776)) (q (w 0xcb428587930f22 0xd7447485e3140a 0x210423d46a194ce 0x212c29b488b86ba) (w 0x245c2e588af074a 0x135434a861d1116 0x23a4502878b149a 0x1a843ca45cb86ba))) (q (q (w 0x299c2f187870b96 0xec41b545cb8f1a 0x1a865dd879086d7 0x21dc23d80bb15d9) (w 0x1a843ca484b86ba 0xe54192884b122e 0x1e2c1b5878506ba 0x210a1b5c7830f22)) (q (w 0xebc09283f71742 0x1a861ae887708f6 0x2eec3ca8a4d15e6 0x1e1434a861d0f16) (w 0x1a2c48388d5061a 0xdac3c0875509a2 0x25b43c687830f22 0x142c3c987870b96)))) (q (q (q (w 0x142e1a3856e86d7 0x77c1dc80f91469 0xd7c015831d12ba 0x23a41cd834706a6) (w 0x7a4196878b0ec2 0x31e06380be8b97 0x5e21b5c36b0f1d 0xec435e484381ce)) (q (w 0x2354483830c8d7b 0x281612981a4861b 0x1d5c28f832510bd 0xd743c2845d075e) (w 0x1e34533cb21069e 0x2bb634588d506d6 0x1d5c579c3c30639 0x1e2c198832512ba))) (q (q (w 0x1e1c5768a6e964b 0x1d8422186f695db 0x2bb43c74bc18322 0xd545844aed8f26) (w 0x2c145858157063a 0xc72582c4f70f16 0xe841d284431586 0x6445e086d50dee)) (q (w 0xdbc4e84ac38f16 0x1e4c5458aec9783 0x1e3c55a8af895db 0x2f0e1ae8b20956b) (w 0x2ad45e2c7850f1e 0x1e1c1b58aed0b22 0xd1c57b4ab58f1a 0x217c2b783c90686))))))) (q (q (q (q (q (q (w 0xcb43c584f7163a 0x164458ec78f15ef 0xfda5e3c36b15da 0x1ddc1d783131582) (w 0x3ac2f14ac18ac2 0x1e2c34589071582 0x13dc22c85910f06 0xc5c592856e9583)) (q (w 0x2f2627b878b0626 0x29be3c78ac114dd 0xc9442f83430729 0x13dc1ae8a451626) (w 0x29bc3c28ac18f1e 0x2ad45768787178e 0x1d5a537c78d06d6 0x117442f83af0a3e))) (q (q (w 0x2354533878e956b 0x1352533c7930d16 0xa4c13c4ac39586 0xbc012877d023e) (w 0x2574113863b03ba 0xf8c1e18a430d0a 0x1d5c0ab831d15f6 0x217c28e851f038e)) (q (w 0xd541b08785164a 0x1e3c27b8b211786 0x2b0c3c184210dee 0x1e4c20a878b14ce) (w 0xf2407c840e804b 0x299e2bb8560823f 0x2b0e1e5814508fd 0xdac3c380250f19)))) (q (q (q (w 0x963c98a8b14de 0x1e342c88b1d12d9 0x943c3836b14de 0xdae1aa884e804b) (w 0xe6a427c3550729 0x29be19688e9151a 0x28d406988470e71 0xc4418b8452951b)) (q (w 0x2bee1918a9695db 0x276a589c24505b1 0xc3434549db86de 0x218426a430d89a6) (w 0x1bdc15585b50ad2 0xc3420a896d0842 0x132c3c187810eaa 0x2c762f084c90f0a))) (q (q (w 0x2c96480868f09a9 0xe5c03b863702f1 0x39c59283fd063e 0x2ecc1a78b1d0efa) (w 0x13243c283b10e72 0xc3a58ec4cb0f06 0x10544b684d516c6 0x1e043c58b1d061a)) (q (w 0x1e142f087870eaa 0x1e0c3c887950992 0x1e1c0c480250996 0xe3455a430f8e72) (w 0x23543c68b21069e 0x13243c284d30d16 0x2ecc1d78756871b 0x2c84355834f0a3e))))) (q (q (q (q (w 0x108437b878d09ee 0x1e0c2f0838d082a 0x1e3c26487850996 0x1e3446a8af8871b) (w 0x134c345878f0d57 0x1e14265838d12da 0xc3c01287870992 0xc3e39c87870312)) (q (w 0xc745b5851f0b61 0xd9c16a8ba703fa 0x4a412b877f0e32 0x1e34092893d026a) (w 0x1e2c46a897908be 0x16442dd87810f12 0x105420e8417176a 0xec43aa8781061a))) (q (q (w 0xe344b6830c871b 0x1e0c3aa87810f1e 0x2ad61138558871b 0x132c2f0838d0f21) (w 0xe3626487850e72 0xebc51f80a508b9 0x241c3c684f70ac2 0x296269868b11aa)) (q (w 0x2be63aa87810aea 0x1d543c084070149 0x1e4c269868f10b2 0xe343c2878315f2) (w 0x12ea052c4cb0992 0x24fc5bb83551736 0x22dc2eb825d0a6e 0x280c1568ac90a7e)))) (q (q (q (w 0x10842ba86f70b6a 0x1e2c052841512da 0x132c3c184c90bc2 0x1e1c012830f071a) (w 0x4d452840258f1e 0x92052c125127a 0x963c387390312 0x1a541ce861d1115)) (q (w 0xd7458b84d7065e 0x132424a87190902 0x1e1c01284870f0a 0x2d3426c430f8f1e) (w 0xe740148b2909f6 0x11ec58b8143065e 0xc721c6c4c906ba 0x14741a1802f16b2))) (q (q (w 0x2e744e187610822 0xe34279878d065a 0x12043c5830f082a 0x1e1426484950e32) (w 0x1e1c0128795090e 0xe36198839c861f 0x5044ba895d1756 0x11ec59d84fb0176)) (q (w 0x212c43b835d172e 0x1204187878f0992 0x125438c84870f0a 0xc3e3ca8787004a) (w 0x1a2c30e89070d41 0x12043c384d70d2a 0x19ba203c4c9004a 0xf2c5ab466f83ba)))))) (q (q (q (q (q (w 0x2946198851a8d43 0x1e1c3ca84871789 0xc3e187878d004a 0x28d457cc3dd07a5) (w 0xe6c02f895d0052 0xcb426588e90ec2 0x2c762658a8a962f 0x5c40b7810f08ad)) (q (w 0x1541a0893d12ea 0xe745de8ba11756 0xcb4265878506c2 0x29a43bf410f962e) (w 0xf9c2948a8d0bba 0xd04419856f07ba 0x1a5430e84810f16 0x115e19684cb073a))) (q (q (w 0x14a40ba893d0bb9 0x2bfc2b780d307c2 0x115c5d28411150a 0x2c7458b878b073a) (w 0x120419686950c3a 0x1e1c3c284cb004a 0xf4c4ea493d861e 0x24f45d5838712ea)) (q (w 0x2c7458b810f12ba 0x122438c86950c3a 0x1e1426580250902 0x43e39c830f0f0e) (w 0x1dfc3be823f0149 0x1ce40bb85f51166 0xd5443380770dee 0x1e2c47487610736)))) (q (q (q (w 0xcb4265830f0f0e 0x104405b89e4814b 0x22249ec32d0996 0x24f41a08457177e) (w 0x1c00580a5163a 0x9434a861d021e 0x1e1c18787850f06 0x2963c7878709ae)) (q (w 0x43e05d80b31469 0xd944f28b4b08ad 0x18c23183af06da 0x23545d0839d069e) (w 0x135c34a868b0c3a 0x294092810f162e 0x1e14187878b065a 0x1e0c2658787004a))) (q (q (w 0x179421a8ba6814b 0x296052878c88af 0xe743c98361166d 0x1d8457f8bbd08ae) (w 0x10542658787065a 0x1e1424487190f1a 0x2943c780250f0e 0x2dea052c30f0f06)) (q (w 0x115e2f285210b46 0x154c4fb8ad10d51 0xb6c5bb856903a6 0x13c429485db14e2) (w 0x2d4422b85130a36 0x122438c84810f16 0x79c28d44578bca 0x160c28f834d1592))))) (q (q (q (q (w 0x115c5d38b15063a 0x12043c585e516fa 0x144a4eac4890e32 0x28a400f450b8a16) (w 0x1e043c486570c46 0x34c4a949f78762 0x21641fc85590b36 0x1a2c347890712f2)) (q (w 0xcdc2b784d709e2 0x120c242878b13ee 0xe541aa89d50f26 0x1e443c280a50762) (w 0x254e3c38025061e 0x14da437c86f09ad 0x27565be8af1172a 0x2b4c1f48a6b02d5))) (q (q (w 0xeb418e80910116 0xe7403b89d50a7a 0x122438c84810f16 0x2ea2048c5e50f0e) (w 0xcdc048836d08ae 0x1e2c2c885e504ae 0xc3c2dd87810f12 0x122438c8483090a)) (q (w 0x7a048c787004a 0xa3200fc6570c46 0x15bc4d084f1156a 0x7c19b859b0526) (w 0xfe406980910f26 0x1874483897910b2 0x135c34a868b0d1e 0x1e043c4878b12a6)))) (q (q (q (w 0x1e1c0128483090a 0x1e143c880a50762 0xc7c51483f68123 0x2941d887870122) (w 0x1a9a048c7850f22 0x95c00f83ad94f2 0x2dec2b48556803f 0xa3c14681d3044e)) (q (w 0x39c37b877d0556 0x25e41fc80d301b6 0xec426b868b120e 0xa4c5888b7a84af) (w 0x21bc3be859b0ad2 0x21641fc80d301ce 0x135c345868f120e 0x1ce412b84578f26))) (q (q (w 0x1e1c01280910bc2 0x1e143c880a50762 0x2463c7878d061e 0x95e29082af0b71) (w 0x17945be8b7116f5 0x1e1c01282570f1e 0x108437b878d0bca 0xfcc048841512da)) (q (w 0xc3c3c38785014a 0x1a2c5a38b288123 0x222c4ae883b0052 0xf1c23d839d00b6) (w 0x12043c3887706ba 0x29619684c9004a 0x11e451a81250cd1 0x21041ce46238992)))))))) (q (q (q (q (q (q (q (w 0xee418e835311de 0xcb4264878b0c46 0x257402d839c8773 0xc74017835311de) (w 0x10544e1893d0822 0xee441d868b09ae 0x2e7428e85cb0686 0x1e2c19680a509e6)) (q (w 0x132401284810f0e 0x2b4a052c30f0122 0x2cec20a896d0bca 0x12043c3835d080e) (w 0xc3c04884c9004a 0x2d3a048c0a50f06 0x2443c740a5864a 0xee626485e28123))) (q (q (w 0x2ada203c3770639 0x172e2ec85d506ee 0x2bda048c0910f19 0x7a45644623960a) (w 0xc9459182670a26 0x13dc3ab85670ac2 0x97405281568cd3 0xebc22b484189ee)) (q (w 0x2df424086691082 0x1e1c012830f0122 0x132c3c187390f1a 0x115e3c787850bc6) (w 0x19a62ba8a0316f5 0x25b4420c4cb0bc5 0x2443c284150cd2 0x1e1c22b8025061e)))) (q (q (q (w 0x115e18b8548804b 0x178404886230f1d 0x2c22311c30f004a 0xc4c5e4815706c2) (w 0x179427b80eb0eee 0x9404886230f1e 0xc3a012c78d061e 0x9426480911582)) (q (w 0xec41fc40258f1a 0x1e1c52680248123 0xc3e1d883f6804b 0x1e3a311c9410049) (w 0xcec222866986aa 0x53c26288ab0732 0x5b2437c78b16e6 0x1dfc09d82d3015e))) (q (q (w 0x1e0a445c2db05c2 0xa8435e86f7087a 0x222c2e088d30d7e 0x1e4c2b5886f1756) (w 0x53c27384150bd2 0x13140cb878b16e6 0x222c18148ef804a 0x1aac1508bab0c96)) (q (w 0xcec37b88ab152e 0x1e443698311089a 0x17a43c9879511de 0x2dcc0a784e70c46) (w 0x9426281970f16 0x21bc01248ef8f0a 0x1c405c816a90df 0x3bc51580c3051a))))) (q (q (q (q (w 0xa4c15089a10dee 0x216a4a9c1970f16 0x2aec3c1495d8ad6 0x1b4c19b84390cbe) (w 0x5dc099895d0f22 0x254c181864b1076 0x1dc5d5888b0e72 0x23bc246848b10de)) (q (w 0x1d543c087890f0a 0x188c2f487930f2a 0x2dcc0a784e7082a 0x9426281970f16) (w 0x292419d84448eab 0x25743c847899156 0x2eac350888b12a6 0x1e4c3ca87550f12))) (q (q (w 0x139c20a86230bd2 0x65c3c58b73029e 0xc3a3aac025098a 0xd544838395063e) (w 0x15ac2cc878f0d62 0x28ac3c186d30f22 0x61437b843d089a 0x21bc5d589530e72)) (q (w 0x139c20a85e90f26 0x65c3c58b73029e 0x1e3a3c4c025098a 0x1d543c487851096) (w 0x1e2c5b9814f098a 0x1d5601286230f2a 0x53c455833f0139 0x1e26012878b16e6)))) (q (q (q (w 0x131435e86b1171d 0x1e2c0128b73029e 0x234c16d8a7290df 0x48c05980b50526) (w 0x1bdc061803d0236 0x2e943c1886f084e 0x65c262854d0ad6 0xb4a437c785004a)) (q (w 0x1dfc09d888b914e 0x27aa3bfc2db05c2 0x1e443bf878f0d56 0x2eac040807d10de) (w 0x17a43c981970f12 0x111431184db0902 0x1d5424f87850962 0x165a355c795004a))) (q (q (w 0xe541a7845d0d6a 0x1ad4192878c8d6b 0x15943c8856b0762 0x2d414988ad0f06) (w 0x46c09180f1016e 0x61437b80c3007a 0x1aac3c48bab0e72 0x127c26d84450f0a)) (q (w 0x1e4c3aa84810962 0x13140cb86230bd2 0x1e2c0128b73029e 0xec452a46ab8f2a) (w 0x19a447446b581b6 0x1e2c5b9814f13a6 0xd542794669804a 0x1bde188856f072a)))))) (q (q (q (q (q (w 0xc3c48386b10b29 0x15ac2a686f7063e 0x1aae35586d48def 0x1e0a3aac8d90585) (w 0x131420a86690d7a 0x1e343c58b73029e 0x2c6c5734669804a 0x12f43c1836f0762)) (q (w 0x1e3433484e70ec2 0x17043c786bf12f2 0x13143c2848f0eea 0x1c643c58b73029e) (w 0x1e4c2b586ab12b6 0x1e5401286230bd2 0x1af619284fa8cd3 0x126c1ca8ae7088a))) (q (q (w 0x19a43c7884b06ba 0x2dcc0a784c50a9a 0x1e32222c78b004a 0x217c3c7466990f6) (w 0x1b4c1a3833b0f1a 0x1d8601284450f22 0x1dd6326891d0b85 0x12f424784e70d82)) (q (w 0x2dcc0a784c50f0a 0xc4438c87950f16 0x1e4c22287910da6 0x94311895b0bd2) (w 0x212a355c7610d56 0x2dcc0a784c50cd2 0x188c35585e90f16 0x1e3c2228791004a)))) (q (q (q (w 0xf14191840a888b 0x19a62f389408c47 0x16d2012c025088a 0x160c2ec44458b06) (w 0x1b0606c8a228d57 0x1632369c57d0bb1 0x15ba3b0c5b307ce 0x6fc2a5477f89ee)) (q (w 0x6a22e2c5c50b1e 0x10423c2c02f016e 0xbd438d4789865e 0x1e2e24384890f5a) (w 0x1e923c9c0650441 0x12042e04795865a 0x21be0c4873a9097 0x178443dc43d0821))) (q (q (w 0x254e24a8a6491df 0xb624adc2a10f55 0x13dc29d496d8406 0xe741d083649343) (w 0x27560f882209387 0x27ae09681310bf1 0x27de14f82e70605 0xb9c18182590b81)) (q (w 0x1b5c041822085cf 0x1b2c3cb86630efa 0xd743ce868b11aa 0xc72331c73b069e) (w 0x1394524c4b1095a 0xb7414e8302949b 0x21461aa8850853b 0x299616a826305b1))))) (q (q (q (q (w 0x1e8c007800d0eb5 0x29ae2b5855294d3 0x13241ca835d0f4d 0xd0419d84870f3a) (w 0x29ce04186d694e3 0x164400f4a8d8efa 0x2b741d88483090a 0x1324294879b0f3a)) (q (w 0x2a341cd83970996 0x1e9c24087a10f32 0x221a00fc7a90f5a 0x217c289801f14e6) (w 0x29c43d2877d0f4e 0xcdc18984150f46 0x7e1a0833b068e 0x1e7419bc1890619))) (q (q (w 0x132c264873b0f36 0x217c3d48a8d0736 0xd0420a87590f32 0x1e9419d8347003e) (w 0x2a34419401f8f4e 0xcec00f879f098a 0x28fa00fc7a30626 0x2453445298912)) (q (w 0xf9c1ee8560910f 0x23a426483ce94e3 0x15841aa80bd072a 0x29c42d1831d0ac6) (w 0x2ad642f84f70efe 0x1df41aa8a73072d 0x27d42968220956f 0x2b6c3ce84870f5a)))) (q (q (q (w 0x1e6c5468397066e 0x1314265873b0f3e 0x1e743be87590f32 0x1ea455b831d15b6) (w 0x7c20a87a5156a 0xe6a19bc7a70f46 0xcde3be833714e6 0xcdc2f08a8d0735)) (q (w 0x29ce03f8222866f 0x1b5a55ac20305a9 0x14ea55bc337074e 0x13dc5384abb89f6) (w 0xbdc35b871a9583 0x11242ec86f905b6 0x7c4293854b14d2 0x14ec0f481db0426))) (q (q (w 0x7c289851d0a62 0x1cec3d183371062 0x88235bc3e7062e 0x117a534c9f50a56) (w 0x1eb246bc4d111ae 0x1adc46b848714d2 0x2b043d483b1026a 0x1e7c1c2838b0f4a)) (q (w 0x105419b873b156e 0xe162f184cb0f36 0xe2c1c289ad0f2d 0xe163be83370bc6) (w 0x1e8c18e83a10dad 0xe721c5c337003e 0x134235bc5e1151a 0x134620a84870cc6))))))) (q (q (q (q (q (w 0x1794285852f0441 0x1e943be84d10f5a 0xe2c1c286b7070e 0x1e8c19b8ab70f3e) (w 0x1d6c043877c870b 0x11ec419805b0176 0x132456d835d10ee 0xcde3d183371062)) (q (w 0x1e9c19b83850f39 0xe16042839c866f 0x8921c3c3dd079d 0x81429d83370a22) (w 0xe2e04287a50f4e 0x1e9a268c2630bb1 0xe2e3be838b06c2 0x1eac37c856b1071))) (q (q (w 0x15a42ef87ac8cc7 0x154c16d8481090e 0x251435182c308be 0xec433d86750c02) (w 0x1e743cf8135061e 0x1e5c2f184c9098a 0x24d427887a903e2 0xc7c2988b090a6e)) (q (w 0x1ade39d832d0f36 0x89246bc8510dad 0x14ac28888d70726 0xc3c1d8894891af) (w 0x14540e7800e94d3 0x1ea43bb85a30af2 0x2bb409a848714d2 0x1324262879d0f3e)))) (q (q (q (w 0xc5c18f84150f46 0xcc43ad832d0f36 0x1e5c2f1838b066e 0x1eb446b853b0406) (w 0x1cec35b85410a7a 0x10543d2877d06aa 0xd3c35b48d7866e 0x198a35bc48708ba)) (q (w 0x1adc3cf89d71456 0x1ac433a89450762 0x2b6c3ce830f120e 0x1eb419b831f082a) (w 0x7c46b831d13ea 0x1ea43d2877d0f46 0x3940268a2c8cc7 0x5d40bb80a1091a))) (q (q (w 0x5f43ad8a6908c6 0x5c40b98331024a 0x152c10c82170f4a 0x1d642dd8ab30e36) (w 0xec41f483e50716 0x19d44a2867b0c3a 0xc7456d879d061e 0x10543d1801f11ae)) (q (w 0x198c19b831f0f52 0x62424b46638f36 0x196c0728687108e 0xda40298351145a) (w 0x4d453484630586 0x1d640a982f50f2e 0x19ec300861d0762 0x1eb41878675128a))))) (w 0x15385b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(15,119310501986358),(18,174),(33,62871522074282909435568268),(72,12618090910408166268950),(82,136904701657289),(99,64383048328715367900954771),(117,141304224719091),(135,127008022683795),(143,8966117537701804040339),(166,119859250954395),(167,125359426797777),(169,17266017672502288800973364194523347942655603761170),(170,15435833377),(171,1094505017351143598),(175,121508115734677),(210,4206308038458818846738),(211,513465339745828898),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,220458792681506),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,2900067),(228,19730325510),(239,819750800968704134),(240,1035923583082487942),(241,1035927981128999046),(249,19998793738),(260,837765199746654346),(261,1053937981860438154),(262,1053944578930204810),(279,11289668611578937106450),(280,69823878608786598065922194),(291,837769598330101906),(292,1089973376620331187),(293,1089971177462849682),(294,1089973376486105234),(295,1089973376620322962),(299,9445854489054595588249),(302,1139547611231781084),(306,116560246309013),(334,1441184319908610073),(346,136351858475160),(347,3449203),(369,1711436585998180405),(371,14020966716625668972576),(390,2332717292596215017449750878502944),(391,12618090910408166268998),(400,179225227747334),(403,68916963040788673358667911),(411,119310300659766),(424,181424519471114),(437,1058467971981254798),(450,999910181239644299),(451,981904030141407378),(453,119309226565686),(454,1040453573270421639),(470,3039575),(473,12470404365078758055954),(474,12470512451469814947858),(475,12470512453668838203410),(476,2097371),(504,73752592536779443454320793),(515,1067478470241165512),(518,564567761230167837053526679699),(546,9445872513348709843125),(555,130307833110700),(616,9445872510600199184563),(620,1135036313882026188),(624,849304247537269564589394559008),(625,4612208486017445355549),(633,16242262243),(634,999917329071677587),(636,15705358563),(637,16242229475),(638,136355885326525),(645,9150625517433354133702),(658,128108541313192),(659,136355079848104),(660,29319808829438021958082586),(666,1058470171004756141),(673,9445872497405053075629),(674,138554371817676),(675,138554371817644),(676,130307833036972),(677,138554371571884),(695,9150625517433353994438),(696,13724936101522781667380),(697,134705946779861),(708,1135043461982863540),(709,1117027414004367540),(710,1135041812513849524),(711,1135043461982617780),(738,9482743481300378353868),(741,9445872510601139028177),(745,1139544861244612796),(758,14351864145614343323654),(759,8486502190684971319430),(760,14647012050793696149510),(761,213311967100962),(762,10551947470165694996494),(763,14942159955973048975366),(764,15089733908562725388294),(765,224856839192610),(766,3449143),(767,3514655),(768,3547451),(769,134702725243034),(774,3449113),(775,3514649),(776,3547417),(777,3514653),(778,10551974509357457203214),(781,77380440028378443594170535),(782,3547423),(783,450388552925331466),(784,3187043),(785,8966117539351138853065),(786,96218677297291),(787,3350823),(788,8560329705972183711912),(790,3350827),(791,1396182408629731366),(793,2892087),(795,157786428899360),(797,3547447),(798,3383611),(799,3416379),(802,14020088512500852293692),(804,80273610948675),(809,3547457),(810,3285347),(811,14315123807345938333762),(812,1103484725191131290),(814,12618009843415447429145),(815,15052993570294320398402),(816,80273610948638),(817,5192896092546240505741385669197855),(819,30226244885684920770904074),(820,2072801),(821,126453636219014),(823,127008761110663),(825,8670983146620136865997),(827,1544788004676763680),(828,1049465172316979367),(830,1711502556964552764),(831,2842911),(833,3514715),(836,1089951383434608754),(840,3514721),(841,702641815480746012),(843,1116972981198831736),(844,128652659474566),(847,67103279131934152822481035),(848,8966117539901095518355),(849,3416435),(850,770203506942501000),(853,9445872513348978311349),(855,8412728725739308417174),(857,3121529),(858,284753715345052483775252078606),(860,1544801200426909752),(862,133056142319815),(864,16926990841650492131713038),(865,1121529911972389045),(869,12765561280205473407007),(873,9445872510050443428021),(890,684627416971264024),(891,2765606863412333306537800675742742601909600343),(907,11585118278274758623261),(923,8412526043962317013138),(938,1562782060006162458),(939,1094503916161794222),(941,819735405792378934),(943,837749804301860922),(944,633901471628318969761451409588),(946,963869287847886934),(948,981864992377716826),(950,1008886590141939808),(952,1441184320109936669),(954,176480005619772),(955,9003105606939157643476),(956,1135011022027186332),(957,1135006073687965820),(959,74962366992199753001402566),(962,116009685147786),(964,999917878961684615),(965,57128644878783260614418486),(969,111612175433867),(970,118210856140854),(1045,8966117539351138853062),(1046,15436472463),(1047,1884303),(1048,125359158403281),(1049,8412715216040072102030),(1050,122059348320398),(1051,141300801806478),(1052,1693419988130136089),(1053,3383583),(1054,2629919),(1055,1445673074652561430),(1056,2097367),(1057,10551929453568162258958),(1058,1117019166458708057),(1059,10551947470165694996502),(1060,86447346669393527331102742),(1061,1711489362825216060),(1062,846779546229465235),(1063,1058467972183072966),(1064,1058467971981500561),(1065,1157537817733488785),(1066,76171477315282266889027794),(1067,102816283074587),(1068,3449209),(1069,4464634531777025081376),(1070,8264979067335235330075),(1071,1094503917638443206),(1072,194072191860828),(1073,2892063),(1074,86441553801713007995387935),(1075,1026940026482163865),(1076,1171591),(1077,1400686012351053880),(1078,1544752266454679566),(1079,100062068129825),(1080,193520556769311),(1081,86441775180671684450902047),(1082,100615380738099),(1083,129207382008018),(1084,1094503917302759510),(1085,8302034750497363271830),(1086,129204092354590),(1087,8966117539901095993546),(1088,999917878962159751),(1089,125358554357905),(1090,1026940026280878283),(1091,8412535051711327567926),(1092,1053962173196869770),(1093,8965964399367460831366),(1094,1040440377856114857),(1095,1058448728514674830),(1096,828762948495417479),(1097,226505905602592),(1098,15704662159),(1099,1917071),(1100,188572754444319),(1101,1094475876802961555),(1102,123154966257695),(1103,8523418188582915293334),(1104,73450766883216111613165715),(1105,15704268833),(1106,1094478076094898346),(1107,1094477525801844870),(1108,1013431975237787790),(1109,1157548812581085326),(1110,1135043461982617785),(1111,999917328803635350),(1112,1062978716421144715),(1113,10551974489564368805902),(1114,837771247731761298),(1115,1153060609203740843),(1116,2629947),(1117,37782510797050629058805791),(1118,111610899939356),(1119,1026940026213769419),(1120,1044962122311065775),(1121,1139547611231568050),(1122,3121505),(1123,1139513522008596634),(1124,725165861937872926),(1125,963850593868234838),(1126,3121523),(1127,2892097),(1128,176478126571552),(1129,4612208486565724749856),(1130,3383643),(1131,9445791430962492915766),(1132,2842939),(1133,2580767),(1134,3121499),(1135,8265136760946588352608),(1136,1134987379708313724),(1137,30226244885683271100694562),(1138,1026944424931451089),(1139,1139536065151565984),(1140,127008023118026),(1141,1139536065151107225),(1142,1139536065151606984),(1143,9482639882013656686742),(1144,127005875364010),(1145,9335065931070697578586),(1146,3383607),(1147,2629943),(1148,1414228693312036890),(1149,2810167),(1150,1292563883072208918),(1151,140754468774108),(1152,3449175),(1153,2810143),(1154,26599578080260235488083990),(1155,3383639),(1156,36574286084332234618626073),(1157,1292563883072307222),(1158,1292563332980850710),(1159,963870386218524806),(1160,96218878427275),(1161,1117010367546572857),(1162,1040432131183337622),(1163,1139536064883155144),(1164,9150593984536427307062),(1165,2892119),(1166,3416445),(1167,1117015865104793657),(1168,140754468774076),(1169,16980386014),(1170,56826413437437686706446470),(1171,9445872513350522044600),(1172,133606032556210),(1173,16309330098),(1174,70729097265498520043225259),(1175,8191340775807120490643),(1176,824241204979908742),(1177,129205167055014),(1178,1062978718233223343),(1179,18136064257745605462638614),(1180,18136064257745605194104854),(1181,1139547611231699122),(1182,127008090284179),(1183,1094504467595583658),(1184,2097377),(1185,127005875363982),(1186,3416411),(1187,2842967),(1188,1544785255830536218),(1189,1094503917571162290),(1190,9445872513350522175704),(1191,120960977617035),(1192,1040432130981970062),(1193,4612122915973512822813),(1194,1089997568291299411),(1195,138548934582331),(1196,126456320720957),(1197,1116992766971658265),(1198,37783396492985339107278880),(1199,8265123215508995563547),(1200,16309330130),(1201,102816082411659),(1202,12550791307),(1203,123709488177302),(1204,140754200338616),(1205,842274297670213779),(1206,1058448728716075162),(1207,9298167939323382202461),(1208,129206173802669),(1209,138554371612844),(1210,123159598211216),(1211,1040453573673074823),(1212,3383667),(1213,3039553),(1214,136351858475181),(1215,11745222686),(1216,4612208486565456117789),(1217,3039543),(1218,103366643761203),(1219,102816753819802),(1220,102816082665614),(1221,226503422312480),(1222,1445688469694595098),(1223,2213875032012842336282),(1224,117658885406806),(1225,30225580694789332557447174),(1226,1135043453391888414),(1227,1860050425496748082),(1228,977380085656101010),(1229,977373487780929670),(1230,13651153631026661179442),(1231,136349642858551),(1232,1094503917571096746),(1233,3121467),(1234,129207784136843),(1235,1058467972921213070),(1236,129207784038539),(1237,96216797241383),(1238,129205167054990),(1239,1153060607592669245),(1240,13651108582383788974135),(1241,76472970805842434749710536),(1242,1445686270402904086),(1243,8191345281055680061587),(1244,1153060608667254965),(1245,103915594293390),(1246,11585073225236054728730),(1247,9445872511151029002428),(1248,1693488158186602552),(1249,579423041812268357892854366346),(1250,100616656593031),(1251,1117027410178801816),(1252,1094495120404332698),(1253,1040453574143328398),(1254,8412728729038447345864),(1255,999917328870465671),(1256,1026942225639637192),(1257,1026944424662982860),(1258,11745214507),(1259,1121521666642092236),(1260,1116994424494465176),(1261,1026942225236975816),(1262,633901471628318969762189869268),(1263,1026944424931451080),(1264,13872496542762007986201),(1265,77380440032889742756085960),(1266,1040453574210543826),(1267,1035929630799093894),(1268,69519986937908557633470598),(1269,123615100291544634567647238),(1270,633893310382795288097777254550),(1271,77380550735878780488450260),(1272,1094477526070509718),(1273,1094477526070542490),(1274,1153060608667230421),(1275,1441220608355901472),(1276,8966117539351138853014),(1277,133605831188693),(1278,8966135555399117086874),(1279,1058467972921295046),(1280,69521425968615884685156552),(1281,1153058410180837545),(1282,4206308040108220506130),(1283,11409686670),(1284,1292586425544015904),(1285,29319845722898681519357974),(1286,999919527894032538),(1287,10551929440923711389721),(1288,1094498968359362743),(1289,133056142303399),(1290,828762948898046099),(1291,27808651491856696322809878),(1292,127007620407462),(1293,1099011915513651410),(1294,1292566082363932698),(1295,86441553801710807428620317),(1296,9187491980683735875734),(1297,16926990841650492131688462),(1298,9445854496201219965081),(1299,1441220603993653277),(1300,188572754444320),(1301,1026944424662892697),(1302,2804242887868810346502),(1303,134702725243050),(1304,157786428866592),(1305,10551803340134145040406),(1306,127008023134358),(1307,12765709902292852490266),(1308,1157564208764305586),(1309,122059750596747),(1310,1562802403186245664),(1311,29319845736440270149648410),(1312,35063091961364546388115530),(1313,133605831123122),(1314,1139539913509396685),(1315,139103993348301),(1316,1026944424931295389),(1317,1099011914909311159),(1318,633894217187867485659100414109),(1319,8486502190685374464200),(1320,127558852329607),(1321,16926990841650492131721238),(1322,26599578134303431016497166),(1323,3579064684661128249366),(1324,26599578080272879938953242),(1325,8191340772507713495179),(1326,61057026490673648194666635),(1327,8966176068551893532811),(1328,9298217470125405536412),(1329,11437373169657520209951),(1330,102816485294234),(1331,1121529913046376658),(1332,34760011924706101771681818),(1333,13651153631026661310546),(1334,633901773675270400036541472972),(1335,70730683843136839006945484),(1336,133605831155925),(1337,96218408689799),(1338,11678113931),(1339,229256563949628),(1340,3514711),(1341,8966176068551625236614),(1342,190771777732640),(1343,173181470736444),(1344,8670983146620136890578),(1345,999917878961684563),(1346,999917878962176135),(1347,138555109933278),(1348,122059750981767),(1349,16980582622),(1350,12214984758),(1351,8670992153817982001294),(1352,69521462812557838596030598),(1353,1139540463198109884),(1354,75264635318071910108684488),(1355,8634076145474074149062),(1356,16711950558),(1357,8486331036855090659496),(1358,10551929453568162258970),(1359,1058449279075852442),(1360,7489941094463141724220),(1361,950360688727310483),(1362,633901773859737842422904357064),(1363,1418702609883824188),(1364,101167352135815),(1365,10551929440373821358105),(1366,1044962122311065769),(1367,1121523315976364201),(1368,1121529913046130869),(1369,12765709898993713274909),(1370,1058449279075868826),(1372,8929224051753676882125),(1373,1090000317876617386),(1374,1067455377946534026),(1375,562999986166915101),(1376,1094503917571219669),(1377,8966117539350199099539),(1378,76171477324280667164786838),(1379,9445746397714998075537),(1381,134156727500883),(1382,86441553801698162977775641),(1383,68916963058801972490772634),(1386,846779544618852499),(1387,2040033),(1388,157783945576480),(1389,129207314882773),(1390,77380587624863328548651220),(1391,284744042757759830836367278102),(1392,1715924790516842528),(1393,9445872510600199233693),(1394,91819019985034),(1395,1135036313882042570),(1396,9298226495469085360330),(1397,3039579),(1399,8191322758105713991815),(1401,8966144556550051135635),(1402,1139536064882999453),(1404,1089990971155439762),(1405,70730351783727463988297929),(1406,77380587624863328548651225),(1408,1103485275349622938),(1409,1666526483470770226),(1411,623996742166823858302160109778),(1412,1094504467595583690),(1413,1139544311555875029),(1414,1139544311555596466),(1415,1139544311555612853),(1417,1094477525197996179),(1420,37783211944482009621430304),(1423,8670969634721742938251),(1425,127008761258150),(1427,1135043461982617789),(1428,8523395679932774531207),(1429,1089975025887764626),(1430,8929066404872709161106),(1431,3579082699059637731350),(1432,1139544311555645621),(1433,846779545692643467),(1434,1058449279075721355),(1436,63475173277808086433841299),(1437,73148203431966121018425546),(1438,73148535482366097423524041),(1439,1094477526137757862),(1440,534854176828936409132123234440),(1441,1026942225773822109),(1442,8929061901822569136274),(1444,1153058410180575321),(1445,1121521666105204940),(1448,1121521666105114777),(1449,9445872505652397031597),(1450,1441220604195176480),(1453,1139547610493149365),(1454,9445872505652396908717),(1455,1139547609687875765),(1456,8929070911221921120426),(1458,842273746773524627),(1459,9445854495651665469621),(1460,9445872505652396794013),(1462,9445854489604351516841),(1463,65288783422205408773849233),(1466,76171366630316974051852488),(1468,75264229494205337832972438),(1471,8966176069101918019757),(1472,1094498968963268755),(1473,9445872510601340354733),(1474,1067475172176052429),(1475,1026942225304133832),(1476,1094478076094898330),(1477,1121529911972421813),(1478,1842040973782655010),(1480,6383294111765278867592),(1481,5132066197314388150353245138157755),(1483,76171255918323485575438550),(1484,599234011597371693571340157130),(1486,127558852821207),(1487,1040453573673566409),(1489,73148203431966121018425549),(1490,8929224050653963935945),(1493,95667310698639),(1494,1090000867968205002),(1495,30226244885684920770904091),(1496,228704928890912),(1499,999913480042930315),(1500,1058470172145877131),(1501,4612231017210728644696),(1504,1026942225639629000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7c5158aab0df1 0x1c6c0948a690912 0xcc43ad80a102a6 0x198c3d685d90f4a) (w 0x1e6c187867b0c3a 0xe2c19b831f082a 0x1e741f383e507ae 0x7c46b831d15b6)) (q (w 0xcdc3ca87a90f46 0x2b043d241538e76 0x1e8c46b831d02a6 0x15345094153803e) (w 0x114c2cf87768717 0xc3a1ebcac109ee 0x11641eb87a91452 0x105400f8153099a))) (q (q (w 0xc7c3d2832d0f36 0x1b5a1ebc86f066e 0x54c3be845390a6 0x1e7456d831d06ba) (w 0xf5e3d1801f07ae 0x2b0418e835508a5 0x1e943be801f0f46 0x20e437c401f82a6)) (q (w 0x1bdc4838a2b0d62 0xc7c20a87a3061e 0xcb43cd84df0bc2 0x1ea42b583370f4a) (w 0x1eac2f387ad003e 0x54c1eb879f0bd2 0x1e741ae8b9888a7 0x1e94196801f08a6)))) (q (q (q (w 0x17841eb879f09b6 0x273200fc33702a6 0x2ec23a415387ca 0x7c3d3433788f6) (w 0xf5e0e78514803f 0x88a229c36d06c9 0x251c1fb4475805e 0x1e8c443449788c6)) (q (w 0x198e1d384ea8cb7 0x5ca343c24505a5 0x2ba235bc16f015a 0x2e0237bcb0909ee) (w 0x158a3cac75b114e 0x87241cc23b0af2 0x2e41684853839e 0x854039488785aa))) (q (q (w 0x5da46bc16b02da 0xc9418e49cd8252 0x29a648b84789453 0x278a2aac22b0aa9) (w 0x9f24eec9dd16ea 0x15a414985531306 0x1042555c5b10b72 0xbfa55bc40b0f0a)) (q (w 0x71c1114ac984c6 0x2b4e57c841095a3 0x2e1a574c0b50359 0x2bb623f847b07be) (w 0x99c1234af18672 0xe6a57bc5670ac2 0x22fc208445388a6 0xf142b348bf8736))))) (q (q (q (q (w 0x1584133856695ff 0x91c2b34b05878a 0x2cb2582c3c5160a 0x8141104b118402) (w 0x2c5e0ec828e962b 0x2c6e0d581a90449 0x144c28e81e903bd 0x14ec55e8530963b)) (q (w 0x2c861a3851a957b 0x16ca592c32d0a39 0x2bc41cc45258a4a 0xca418e4af1873a) (w 0x2d1e1d78558966f 0x20425a6c22b0aad 0x8ac13c4b4f92d2 0x14145ce880496af))) (q (q (w 0x22fc51a4b598a06 0x20ca45fc32d1396 0x146a5b1c3dd0802 0x8640334b6b865a) (w 0xb428e4b718426 0xca42084b738056 0xc444578afa96eb 0x2bee018851c915f)) (q (w 0x296c1e883df08f5 0x1ace35985be87a3 0x23b25bbc0b70ac9 0xcf419a4b7b864a) (w 0x14e4163824696fb 0x17542eb836f04c6 0xb1c29c4b878a7a 0x14e62ea85d708d2)))) (q (q (q (w 0x1762237c46f0bc5 0x14ec16385e308ca 0x1ddc2d988b508de 0x2e1c18e8b4b068e) (w 0x15d42b18561017a 0xac25c7ca710bca 0x14e43bb8b93087a 0x6f42838b4f048e)) (q (w 0x16445388b8f0386 0x158c2b080bd170e 0x175a29cc5e50aea 0x141439b853f05e6) (w 0x280c2d888b504c2 0x2f429c85e50b6a 0x14e62ba85630ac2 0x2d3e29983710a75))) (q (q (w 0xfe25c3c2030049 0xba43924b8f81ce 0x2e560ed82229727 0x13243bb4b9996e6) (w 0x29c42b085e307fe 0x2dcc11081569737 0x14ec16a8063035a 0x7f44f18533042e)) (q (w 0x22d450182610e6e 0x14142b180bd0b6a 0x55e2b08b9b0b62 0x21042b0846f0eed) (w 0x7f429d81570626 0x16d41308737116a 0x2e6c2d885051406 0x55e2b18561017a)))))) (q (q (q (q (q (w 0x203400680090d11 0x34004875e88df 0x6a410e475f8f72 0x278e00680090356) (w 0x88410e805b15c9 0x1d7e007875e95cb 0x278a5cdc88715c9 0x2e6c16a49e3801e)) (q (w 0x278c5d0c1f51737 0x343304ba78e92 0x1d2400787490012 0x175c1f5858a9753) (w 0x2ed635985969767 0x2ef62b18a431159 0x2efe16c820f05a5 0x79413082810565))) (q (q (w 0x2f1627b851c9787 0xb425e3c4f70a29 0x2ec2b24bc984d2 0x2f360f2821c9797) (w 0xbcc29f8bb316b9 0x2ece18f851c96bb 0xf3a5e7c2f316c1 0x26fc2c54bd187be)) (q (w 0x175c1bd8548937f 0x84c2a44bd38bb2 0x2e0e5c185d497ab 0x7e45ebc53f0a65) (w 0x7d44dd82d497b3 0x2f261308bc897b7 0x1cca2c4c9bf0b11 0x1bba4dfc4870912)))) (q (q (q (w 0x1c725eec7310862 0xa425efc7b50912 0xef418e4be183ae 0x1c8c24a87f297c7) (w 0x15d42eb4be5937e 0x19de33b809097cf 0x266609089990231 0x2b2a5f4c2030a75)) (q (w 0xc4c25e4acb8ad2 0x2f944b744bd8622 0x2fae1018bcc92df 0x2f425e5cbcb0d0d) (w 0x7345394bed88d6 0xea41d5831c97df 0x11d6014847497e3 0xa3c1458bf395d2))) (q (q (w 0x12ee48b84ba97eb 0x85c0dc81bf174d 0x16d41a38678974f 0x19e42dc4bf78b66) (w 0x2fdc2c683e70626 0x2fee0a0847a97f3 0x1841694bfd86c6 0x2ffe1338271145e)) (q (w 0x832600c2130439 0x2f34601c22300ba 0x46a602c1e50372 0x130c43d4c07807a) (w 0x302617b85d890f7 0x1d0a605c3470a4d 0x28d43a54c0d890e 0xd1c19d885e981f))))) (q (q (q (q (w 0x91c0058abc9823 0x29ec5d481d3039e 0x13dc2b085670af2 0x14540e787389827) (w 0x13dc2bc8ba90a42 0x2ee62648bb8982b 0x13dc18b83770eee 0x2ea260bc3611612)) (q (w 0x1bdc29c8237155e 0x2f43308361182e 0xcb427b8c150ac6 0xd545794c158662) (w 0x84c0ff8b090cc2 0xc941988749182a 0xc741e1866095e7 0x2bcc29d8b4f06c2))) (q (q (w 0xc9419884f70e92 0x3056290851495e7 0x2c242a08c131752 0x15e418e8b4f06aa) (w 0x1d2457985610aee 0x2bce192833109ee 0x117c20c8423175d 0x241c46a83f708ba)) (q (w 0x1c4c24785bd0d7e 0xf2c05d874302e2 0xebc3a087470e7e 0x19845dc83ce8833) (w 0x163c1388418975f 0xf2c05887770ad2 0x14f43a98855175e 0x2c241bd837f06ee)))) (q (q (q (w 0x1d2418b836706aa 0x1ce220cc75109ee 0x19841b0853b040a 0x1c4a5d7c4f70786) (w 0x2afc10c821702e2 0x18a25dcc7530a96 0x6e40fc8c138a4e 0x8240e78222982f)) (q (w 0x2ee449f8c171752 0x229c12180b90e7a 0xd3c1c783610cc2 0xfbc2bd87430dee) (w 0x2ebc2b088770afe 0x106418e89fb1486 0xcb4198832515e6 0x106618f84f70e92))) (q (q (w 0x2bce5d481f90e71 0x2ebe1e583630cc1 0x24225dcc0990da1 0x22dc49f4909884e) (w 0x8dc5578ba90a7e 0x15d429c85e50ac6 0xc4437b4aaf89ee 0x15e460cc57d0a4e)) (q (w 0x2c745d482370ac6 0x14032820503fe 0x217c27b851d03d2 0x76c33041ff8832) (w 0x15842b18209017a 0x82260dc5791072 0x2f411d866103b6 0x306460ec5610ac6))))))) (q (q (q (q (q (q (w 0x84c2968ba91836 0x217c27b851d03d2 0x5b260cc1ff0832 0x120424387131192) (w 0x2326231845d0256 0x1a0442c82990b2d 0x1d0448486f11192 0x2ebc1e480bb0e86)) (q (w 0x1ce40ed887d0cc2 0xebc3c2828d0e76 0x9cc2be88550ea6 0x15fc133827104da) (w 0x306c60e87510ad2 0x13dc28e8749037e 0x2c241a781ff0832 0x12042ed41ff9832))) (q (q (w 0x7a40ff8af284e7 0x106442f84f70a3a 0x26a402c8bb883ff 0xd2c39c81db0cc2) (w 0x7a455785270686 0x14ec20c885f0a3a 0x91a464c4f703fe 0x1ce40df81d9174e)) (q (w 0xc4c2c785630e73 0x217c28e81e90a4e 0x2d3c2a581bf0832 0x13dc0ff85331192) (w 0xc7439c8a429213 0x1d242a589090a3e 0x14cc20c851d10be 0x232427b81ff169e)))) (q (q (q (w 0xc4c2bb877e8e73 0x215428f831c9193 0x15845d4853f1192 0x7a43a480bd047a) (w 0x14cc20c885f0a3a 0x1ce427b81ff169e 0x2ea429f858e8e73 0x6fc2be854a9193)) (q (w 0x290c18e851f1192 0x14cc5a787390ac6 0x217c28e81e903fe 0x7fe3a484f70832) (w 0x13141d380830731 0x1eac21386f88833 0xd0e1a185268e73 0x232620f84270e05))) (q (q (w 0x232438784210ffd 0x1f5421886fe9213 0x157c05e824c955f 0x2abc3f0455f84ce) (w 0x99c14549099212 0x1fec210870a95e7 0x1c3421087fc974f 0x2ee602e821c975f)) (q (w 0xa3c14580b50499 0x306e1a280409833 0x88a458c2051161 0xdfc0394bb99772) (w 0x30760ff874e80e7 0xec404883ad0ab1 0x30860f48222983f 0x2ba2611c23905a5))))) (q (q (q (q (w 0x309616982d50402 0x309e240847912dd 0x102336c62d0cd9 0x22743684c29867e) (w 0x30ae1018a2e913b 0x13b2616c05900e9 0x32c0914c2f93a6 0x54e21c81529863)) (q (w 0x30ce188831708a9 0x2eaa33cc5050cf1 0x131c4154bab8106 0x272e26589ca9057) (w 0x2f9a464c8c9155d 0x132c4f24aaf8bca 0x1cde007873693cb 0x22025f0c0fb17c1))) (q (q (w 0x132c5d248818996 0x2b360bf8acc974b 0x2d72311c4cb0c45 0x258442a4b5d837e) (w 0x29be2658a6e90ab 0x22ba333c3070ccd 0x132c45f48af8996 0x2f9e4b48bf6917f)) (q (w 0x2bc2500c3111401 0x17945524af18992 0x4040038102954b 0x40e26086728203) (w 0x2a02339c4c913fd 0x10fc5d249ff898a 0x2a061228bca887f 0x2d8a588c00b1621)))) (q (q (q (w 0x132450043ff87fe 0x2d8e2648b969403 0x1e2536c5e714d9 0x1d7a03cc5f10c0a) (w 0x163c2b145f18f72 0xa457746059486 0x2bbe0eb8b448ebf 0x2e5e00280070291)) (q (w 0x1ae25e5c35d0831 0x11e235cc30f0ad6 0x30844f14bf78902 0x30de1ae8af0986b) (w 0x786126800703c1 0x125a126c1d917cd 0x125e1cc831f069e 0x30e628a8b230a4d))) (q (q (w 0x1dda61dc8dd0c89 0x1342fb4c3d93f6 0x31062648742987f 0x14cc29880650411) (w 0x311627985129887 0x311e04380850cc1 0xa2a624c2e50c89 0x93611b8579049a)) (q (w 0x312e2998b4f0a95 0x1a5a626c00f1635 0x2044004800d001e 0x141b085ee989f) (w 0x1f9404887d498a3 0x1f7c2b587e298a7 0x315e059814a98ab 0x237655988dd0b81)))))) (q (q (q (q (q (w 0x26262cc4c108f5 0x3dc1464c5b8106 0x317e1208bbc98bb 0x6ba630c3b10aa5) (w 0x140c004800d001e 0x3196119873698c7 0x34633c00f0351 0x1cbc24787ee98d3)) (q (w 0x6c60d8864698d7 0x52a323c56b0f55 0x31b644382d500c6 0xe32637c0db0121) (w 0x80c5cd438d810e 0x31ce264847e98e3 0x296a63ac3c51509 0x19f42da4a5b86c6))) (q (q (w 0xb541788c6498ef 0xbc1464c7985b2 0xa3263dc241167e 0x31f601781d118ca) (w 0x175a63fc1f50439 0xcec4e845898b12 0x162a640c40f0826 0x115e5e9858908ae)) (q (w 0x17942c083e50b69 0xac014828e8b13 0x10ec22780fe9907 0xb6402d89ba990b) (w 0x32260eb8224990f 0xb62643cc8705a1 0x8fc1468c8b8166 0x75c6418222991b)))) (q (q (q (w 0x324607c828c991f 0x2fda649c1d90515 0x74c6324bf7875e 0x191264ac28d051e) (w 0x2b2c2e048cd919a 0x5145724acb88be 0x32660ff874c992f 0x8ac13d4c9b8e9e)) (q (w 0x2f245e68c62993b 0xa941548c62993f 0x328e17782d29943 0x1bd232cc6591495) (w 0x24383800d001e 0x2434c4ca58e0e 0x329e404800f001a 0x32a615381cb051d))) (q (q (w 0x6aa655c1f5110d 0xa2a656c00f0012 0x49c3914235846a 0x32c60bb85f5195f) (w 0x32ba659c5750b65 0x7c410e4caf826a 0x36437f4cb5838e 0x243b64cb781ce)) (q (w 0x1c4a65cc00d001e 0x1c7265dc12b026a 0x36c3cd4cbd8252 0x1b8265fccb70df2) (w 0x1fdc65c4cc1830e 0x3c004866a9973 0x11ba661c805001a 0x320423c446f801e))))) (q (q (q (q (w 0x320626383c5141a 0xcf619e83471055 0x159405a835f0359 0xc745e083eb18ea) (w 0x283464089c9067a 0x33161e284c708f2 0x2432663c0e704f9 0x2ba42074cc981ce)) (q (w 0x2f5e0fe8bd69997 0x333662f85a11495 0x333e14b81850605 0xafc160804f03e5) (w 0x90c5bb828c99a3 0x2dde5748b7699a7 0x9c45ff884d0351 0x9b4145828d005e))) (q (q (w 0x1c425c484d84ce 0x2d3225cc16d02d2 0x268c6684b4d8762 0x2d225ffc2e10b7e) (w 0x17042698b498ad2 0xd14047804099ab 0x142428285b099af 0x336e005824699b3)) (q (w 0x337638481850e95 0x2376174848f11b9 0x103a66fc2410ac9 0x33862f080bd016a) (w 0x2762671c5e113f1 0x1d5423049d9837e 0xfec00a89928eab 0x1a2c30889070216)))) (q (q (q (w 0x1a3a672c4d30d2a 0x30408484d70c1a 0x4c409685ed0c0e 0x20ec30540c1824e) (w 0x5400d810b02f2 0xfe41fd83d90182 0x12042f087f309c2 0x1f1c3b380db19ca)) (q (w 0x4b409881350fce 0x27ac3384015830a 0xfe41fd801b076e 0x192c41d890702f2) (w 0x1244170895d0606 0x4b40c28ce5002a 0x1d9c3e387e70262 0x42200ac0db026a))) (q (q (w 0x216c327825f0c1a 0x36c00a82dd053a 0x61409a87d30fca 0xa4200ac1071192) (w 0x18f40ba80d311f2 0xae432581e51076 0x61412882dd053a 0x135a060c107056a)) (q (w 0xc0c328825f8d22 0x27042ec42b5830a 0xede14985e10902 0x35406b804d1325) (w 0x23540ba81770d96 0x134c34a868b0c3a 0x1dc4c840d7830a 0x187415c817703ca)))))))) (q (q (q (q (q (q (q (w 0xedc2ec86bb04da 0xb843f180d70902 0x41c2c885e105b6 0x1d8c3eb87c5030a) (w 0x23243ea87d3056a 0xa4c00a80c1020e 0x21642cd40c18b22 0x283c15ac61901af)) (q (w 0xa4c46480150182 0x2b7a00ac185020e 0x1f72060c79b197e 0x764600410796d2) (w 0xf6610c809a876f 0x69a303c1cd0445 0x1d020d3c56b0ada 0x17345cd456d8312))) (q (q (w 0x2e6a306c2030a66 0x80c2998c4b042e 0x26463d887831193 0x197a306c60d0f05) (w 0x312a248c4930922 0x121c3e949c183e2 0x15342a78b630b82 0x1d922a7c5bb09e2)) (q (w 0xc7428a8535039e 0x158c521859d0af2 0x294113854f0fbe 0x13c43ec878319a2) (w 0x1a7431687dd0fb6 0x18f448e85eb038a 0x1f542dd864b0c9a 0x3cc147454f85c2)))) (q (q (q (w 0xb8c2fd459d83ba 0x1f5c2a785e90fc2 0x24740e2869d0ec6 0x16ec27889910c9a) (w 0x94c5ff42e38fba 0x17ec2b6830304b2 0x1d8c3eb85e90faa 0x2ed212cc2e10c5a)) (q (w 0x1f5c2fd81a7053e 0x9643f082e10ec6 0x26440e2869d05c6 0x69e3ee85bb09e2) (w 0x232a12cc54d1831 0x2c5c0ec84751772 0x153e09d8c2285c7 0xb8c58b80b50515))) (q (q (w 0x23040ec8c3903da 0xb8e2f287db09e2 0x18b631e822b19a1 0x18bc13d801d0391) (w 0x8a4181864b11ea 0x1a7431385fb05ba 0x1f843b187d7038a 0x1e6c2f387d50ada)) (q (w 0x1f8c2f282e31226 0x7263c187b1034e 0x1f8c278860d0fb9 0x30e20d3c1c9034e) (w 0x321a0e4c5151842 0xb457442e38402 0x30845dc8b170516 0x76428e8c3903da))))) (q (q (q (q (w 0x4ec465460d9182 0x189610286248c4f 0x15524c8c0830db9 0x26da2aac7df18aa) (w 0x2044bb49b78796 0x121c09a875492ef 0x136429887d3069e 0x17943f185e90faa)) (q (w 0x2a3e2888a8e8eab 0x152c17087410eaa 0x7c410181f90f62 0x20c42882230442) (w 0x1f8c36e85e10fb6 0x1d563ee87830bca 0x15a462a823d0ac5 0xb8420c8bb50a5e))) (q (q (w 0x1ec43f087e30bd6 0x4d41d94bb58406 0x21c416285590852 0x18d4348863f0d46) (w 0xece5ab822b0c72 0xecc3ef823d1619 0x1f5405081a70e82 0x19c45da8a8f0bce)) (q (w 0x1ec43b282510bf6 0x7e43cd89131196 0x73c0f88203040a 0x8840e381d903b6) (w 0x1f5c3ed80830446 0x1b743c185e10ec6 0x69e3aa87e10fba 0x2c521d9c1f9127d)))) (q (q (q (w 0x1ec4b147559352 0x244603d891092c7 0x814547c0850441 0x2ffe1ae8336976b) (w 0x88a643c1bf0c09 0x2144654cd1810e 0x339e1af878499cb 0x2502544c35d1511)) (q (w 0x17b2674c7d5034e 0x21e42b14ceb8262 0x10544384ced8fba 0x69c45d89130b6a) (w 0xb8415f86430d22 0x33c64a087d499df 0x5e2679c44f0b69 0x27ac071827d0032))) (q (q (w 0x20ec47a863d0586 0x234c216864b0922 0x1f84489885b0606 0x1e6c3b187d70f8a) (w 0x3052248c18905c2 0x305627b885b839e 0x12442bc87650fb6 0x7e40f88ced0ad2)) (q (w 0x15a42df44918fba 0x18f414986bf19de 0x1f7c11582bf1176 0x7c4170879b0922) (w 0x1d92248c74119d2 0x12443d84ced982a 0x1f4c09a8a368923 0x312a677c34f06ba)))))) (q (q (q (q (q (w 0x21e62dd8879190e 0x2d3c52180a50639 0x1f6443c87db09ee 0x27ac34e48798fba) (w 0xb042aa801d038a 0x18f44bc862f193a 0x16ec3b187c511ea 0x15563ef822b05c2)) (q (w 0x31542aa86bf0b7d 0xb842dd87e11226 0x18ac31645558f36 0x7406f804f0bee) (w 0x18f413c8c9d0582 0x22ec181864b11ea 0x33c411582e10312 0x1f7c0d387630f8a))) (q (q (w 0x13c45a38c72803b 0x49409a853b0fa6 0x23544bc82c119de 0x2d242df462b8c7a) (w 0x18ac34586bf10e2 0xa4c67882e1034e 0x1f740d38555003a 0x763cd87df0456)) (q (w 0x155626283a709d9 0x7643c801d0e81 0x13b427484ad17e1 0x18b65638a2b0c57) (w 0x7236ec6dd0e42 0x1f5200ec7b10922 0x5f40c481810dba 0x61437f81a70fb2)))) (q (q (q (w 0x1b760d385e28923 0x21e62b38a43079d 0x121c03b86370be9 0x24744a28aca9177) (w 0xb0c03b89d49597 0x1dc11149d582ee 0x28061cf8a00968f 0x190c5a4c69109a9)) (q (w 0x321e09a8c558582 0x126c5d14cef890e 0x24da5d1c4c1062e 0x88411181f1038e) (w 0x33c626486dc926f 0x89c6778cf58fa6 0x33a43d882e1003a 0xa5c4da8cce803b))) (q (q (w 0x26d63cd86ff197e 0x62424884c50fa9 0x763a0801d19d3 0x3152677c39f1455) (w 0x31561728127092a 0x33de09a8487165d 0x33e617b82f90ec9 0x275641d863d13a9)) (q (w 0xeca083c1a7020d 0xece3ee87db0a7e 0x33ee11183930a39 0x1f6c2f181cf09ee) (w 0x15a42cb4cfd8fba 0x33f60d38cfc99ff 0x15243ed84f71619 0x15f42ec85d7096e))))) (q (q (q (q (w 0x33f467c83b30eca 0x340600e87e3034e 0x340e20a88710fa9 0x244a682c53f0ec9) (w 0x1f6c18184f71276 0x1f8c4ea864b0fba 0x1c8409382df003a 0x34063a08d010f62)) (q (w 0x23aa683c1cf0fb5 0x1d92684c7d5032a 0x1b4e0d38cf90da6 0x1d92685c14f09c9) (w 0x4d467a4d0d8b06 0x264411149d593aa 0x69c2ec8cf91a0e 0x33d612b87649323))) (q (q (w 0x1f6c4388b69082a 0x26442c181a70fba 0x192c34583031226 0x743f187b113aa) (w 0x743f187d91a12 0x27560d385d89323 0x1a7435881c5132d 0x1f8448985fb0b2e)) (q (w 0x33d24cbc7630fae 0x14f44cb8b510b06 0x1f6408387dd0fb6 0x8ac00e87e3034e) (w 0x15a43d8879b0fbe 0x1f8c0d389d50bb6 0x264416e82db003a 0x265e68087410f62)))) (q (q (q (w 0x69c6798d030b69 0x83c10985da93ab 0x69c4ea85830eca 0x1f8c1118d070442) (w 0xa4c4898077003a 0x192c348830302ee 0xb0432185ff0c7a 0x49c3cd87df0456)) (q (w 0x33d63d8872105be 0x265e6808741132e 0xa4c489857513a9 0x18f4348864b0606) (w 0x33d409382c10c86 0x1f8c3d889910e42 0x265c1138741003a 0xecc67e86d29323))) (q (q (w 0x177c0c980728767 0x6fc133816d02e2 0x92400580b9015e 0x8640394249849e) (w 0x2bc0b681710326 0x157c57b800b0172 0x9242ec85db0aba 0x264416d82df0e42)) (q (w 0x1f8c3d881a7132e 0x34043ef4073803a 0x1e6c3d882270456 0x8664da874082e3) (w 0xb7c39083b30fc5 0x740b880730432 0x14b42a442498f62 0x49423e83710442))))))) (q (q (q (q (q (q (w 0x41c51180c100ee 0x18e42ff88470fa6 0x155c1d7801d0fc6 0x327431a86a30ad2) (w 0x3063d8879b197e 0x176a083c4c108f1 0x9243ef85d90182 0x86416d82df0e42)) (q (w 0x69c03986ff052e 0x743f1879b0f62 0x1f52039c1710e82 0x12a425987d3190e) (w 0x2632060c4810e82 0x11c2f64219824e 0x28cc0bb80df01c6 0x17fc0ac85f3024e))) (q (q (w 0xa5416086430c26 0x1d8c3eb87c50606 0x86409384810f36 0x11e3a080c10e42) (w 0x13416288d90d95 0x37c07185ed0096 0x17cc09a817502ee 0x18dc3b187d70f8a)) (q (w 0x12a425987d30faa 0x11c16f82dd0e42 0x1cc24087410f36 0x743f187b102e2) (w 0x2fc200ec74119d2 0x11e27484eb088e 0x33aa039c5750bb1 0x275c27640c1825a)))) (q (q (q (w 0x37e25684b1029e 0x13ac27684b113ad 0x56631081c481c7 0x14e200ec01d0f05) (w 0x2f4123417189ee 0x9262bd85d88433 0x2b2a127ccbf0e81 0xa321d9c487026a)) (q (w 0x29dc326447d977a 0x250c3ed45398606 0x26a40308af08abf 0x23e41d945df8a76) (w 0x22ec2af43b3826a 0x743d884c90fa6 0x1d043ea86dd0312 0x1d922afc7e30f06))) (q (q (w 0x211a309c2a50552 0xee458b87d301a6 0x743d881a70fb6 0xa2c5dc8bf28da7) (w 0x2fd23b1c1d9162e 0xa9c3b248bb9772 0x87437f81f90546 0x1f6c1dc81d9002a)) (q (w 0x1f8400e87b1034e 0x563a081a70bc6 0x1f7247cc0ef1195 0x339200ac783002a) (w 0xb140f889511906 0x1b4c09a86170c7e 0x1d043e98227016a 0x1f6c1dc8b171926))))) (q (q (q (q (w 0x1e0c00e87b1034e 0xe444dd4015802a 0x7e429b8aaf0da7 0x23c427d498d8a7e) (w 0x14fc0fc8533131a 0x69c00e85e30c26 0x2f9c0fc8d0c9323 0x69c11182210396)) (q (w 0x160c6828532932f 0x2fd40e58be70436 0x265e4cb81a71352 0x13ec2ba8be71175) (w 0x26440d3801d132e 0x9344c68cec932f 0x12ea126c1a70bc6 0x176429e858915ea))) (q (q (w 0x160c131851f0bae 0x324c1268c1916b6 0x1f644c8899703b2 0x543ee801d034e) (w 0x2ab200ac55f0f06 0xf6c2b8424d83da 0x521edc5970b36 0xa2a00ac7d50ada)) (q (w 0x2e0225dc26304d2 0x131400a455f8486 0x7e410e40158dba 0x16260e58c188ae3) (w 0x46a023c199008d 0x15ac39946dd868a 0xa64181498d8e5e 0x265e14c871a9323)))) (q (q (q (w 0x26a641484870fe1 0x2cca2abc3b10aad 0x6a414849b58402 0x31940078009001a) (w 0xb4c3bc82d893ab 0x24742f08cd48ef3 0x288e41d868b0c2e 0x2ab6182830907f9)) (q (w 0x71c599c2230049 0x8840124b5b80ee 0x2e560438b949703 0x7fe3a681ff0e95) (w 0x242e073890b1539 0x6c612a81b105d5 0x1c6a12ac4870b81 0x150429b42eb81ce))) (q (q (w 0x170605d83868a83 0x80c16a8ac905b1 0x2fd6504884297e7 0x2aca641c0870449) (w 0x4a45054ab38762 0x321e290851a9417 0x11523b0c7610b71 0x16d42d983e5068e)) (q (w 0x3396290878c99ab 0x256e4cf895b0df1 0xfcc65f80dd0de1 0x33a60e58222933f) (w 0x16d2656c00d1959 0x33ae2f08583055a 0x14da676c5750eed 0x282267ac53d06aa)))))) (q (q (q (q (q (w 0x52a504ca1f0912 0x14da50fc00f001a 0x13240fe853f18da 0xbcc1778cb899f3) (w 0x34061b0853699fb 0x340e15382a313a9 0x33e2680c2071a01 0x340c1464cf985e6)) (q (w 0x282e2448a0a9a07 0xb424b0c9611019 0x2034237492d925a 0x2a7e1798a9e88df) (w 0x341637582990dad 0xa2a683c3630a6d 0x240068d098352 0x303660687529a1b))) (q (q (w 0x2c02687c05b0295 0x287c16c4b0185da 0x31946814d11995a 0x10545fa801e9a07) (w 0x344e0e98c1897eb 0x34563e980e70f39 0x189a68bc1fb05a9 0x1bc0b74627827e)) (q (w 0x14003814a9a33 0x344639b8d109a37 0x1cda68bc2f11a2d 0x1c0a84d1d84ce) (w 0x13dc3c74d1f800a 0x4d43cb4d218f1a 0x3496038816a9a47 0x5aa68cc2f91a31)))) (q (q (q (w 0x150a693c4a3019a 0x12de17c85e1096e 0x16e449381e91831 0x1cdc68645438bc2) (w 0x34260d68d089a1b 0x2aba5b7c2a716dd 0x472694c53f05f2 0x4ec3b64d2b8196)) (q (w 0x1a404b4d2d827e 0x17642958c3c9a5f 0x198261ec5e10bae 0x7740d74d3181de) (w 0x15e42da4d3389f2 0x107c2cd4d35855a 0xbb45d44d378532 0x265c3984d3985e2))) (q (q (w 0x34ee0668122932f 0x34004800f0d25 0x1124066811c9a7b 0x8ac1d885589a7f) (w 0x208c24387ec9a83 0xbf410a816a9a87 0x158c05e88b4842b 0x8642b14d458ac2)) (q (w 0x4e42fb4d478ac2 0x17de15981208273 0x4e26a4c2170a65 0x148c18e4137826e) (w 0x352e0e38bb28273 0x353639b800f10f1 0x158a6a7c73710f1 0x34326a8c26304e2))))) (q (q (q (q (w 0x60c5194d0d801e 0x2aa407781a89aa7 0x2822554c28d0516 0x15f45e94a098306) (w 0x17626aac5e1037e 0x6443784d5799aa 0x318c6a74d598312 0x243b44d4f801e)) (q (w 0x30623b4c00f001a 0x17840e985211966 0x61c0c186ee9ab7 0x1bc40c687129abb) (w 0x1fa43b4418d9aba 0x26841098b088ed3 0x1c4421087e29abb 0x1b440c386cc9abf))) (q (q (w 0x358e21087089ac3 0x115249dc7371275 0x32cc4938a710a46 0x24448188468a47) (w 0x359e01489f09acb 0x1fca6b4c36f00cd 0x10426b5c7c3026a 0x3ec0d74d6d8a16)) (q (w 0x2d646b64d6f81f2 0x339c4744d6d865a 0x15bc1a189e5167a 0xcb45ac8b9d0a16) (w 0x6ec689456f9872 0x344e282851299cf 0x319a6b8c32d0821 0x2f9a633c00d0012)))) (q (q (q (w 0x2f7c3d94d738aea 0x1c7409487b297bf 0x28560778a149aeb 0x103c08e83e304c9) (w 0x3062132c0f718ba 0x1c8a0f0ca9b03c2 0x1bd254dca33108e 0x6ac29d4c198276)) (q (w 0x34f63948d3c9aef 0x1f726bcc3611a11 0x10843d84d7b974e 0x10843904d7d8df6) (w 0x147c22a4d7f8dde 0x335e0108cd69b03 0x32ca63ac4c718e9 0x14146624cb38bca))) (q (q (w 0x153e176854e998b 0x249a039c5e500e5 0x9dc4cf49278bca 0x345e09f8d16933f) (w 0x33ca4d3c4c9134d 0x8cc32c4cf38bd2 0x2dde0038b768cb3 0x38a255c4ab14d9)) (q (w 0x64c31640e38bd2 0x150e15485428c5b 0x3152536c2a91ab5 0x131406f4c558306) (w 0x356e2658d6c81bf 0x15ba5fcc96917f1 0x15ec255456f8996 0x150e0dd85428957))))))))) (q (q (q (q (q (q (q (q (w 0x35ca536c1bb14d9 0x17a406f4d6d8bca 0x60e0c18a0a81bf 0x2b4a4a9c18f12a5) (w 0x32b2505c75f005a 0x4ac2944ad38426 0x35ce30082c08a53 0x221627588851675)) (q (w 0x13aa556caad0f89 0x8fc0d64d83893a 0x361e0ec8c389b0b 0x1ec63d8841f0f69) (w 0x1a226c4c0b501fd 0x2146284d8b866e 0x200420f87e29b1b 0x5fe0bf87249b1f))) (q (q (w 0xb0a6c8cbdd0e49 0x8826c9c22103e2 0x6ec2c44d9583f2 0x356c0f4856e8b13) (w 0xb022b7cb9d164a 0x365e1728d5b824e 0xea45f889d313d9 0x2a0e20a8a8293db)) (q (w 0x872624c48f1891 0x107c65c4c039806 0x1f02627c765189e 0x32bc3a14d998f62) (w 0x8fc6484d9b9976 0x3fc0598c249b3b 0x367e5da8816984b 0x2c526d0c2431921)))) (q (q (q (w 0x6ac6254b1580f6 0x9044f489f09b47 0x36962668a8693d3 0x369e0d78c5f1a11) (w 0x2b862438ae104a9 0x36a61ae8ae7066d 0x36ae14880bd1689 0x2b3a628c07d18a1)) (q (w 0x122433b4acf8282 0xb4c11f81aa9b5b 0x3dc47c4daf85aa 0x36c61ae8abc91f3) (w 0x34640b682f7001d 0x30c01d803d15ea 0x107c20780149a33 0x367c0124db3882a))) (q (q (w 0x36d61dd85649b3f 0x36de030800b15c9 0x36e6101823f05b1 0x224e23188d51125) (w 0x25541218a390bc5 0xd3c4494955875e 0x4d44aa882f0bde 0x20b457848938fd6)) (q (w 0x543a5889306ba 0x205c6dc87bb100a 0x135c06b868e9b77 0x3384523886681af) (w 0x3684146870909f6 0x178c06b82930542 0x201440b8dbb01f2 0x2e94523831c9b77))))) (q (q (q (q (w 0x47c27a83c709f6 0x211400a80f7081e 0x36e46dd8415083e 0x133440b866b100a) (w 0x291e6cf80251b4a 0x1f6c20f8955147d 0x105406b49558fd6 0x25546ce840f0526)) (q (w 0x4ec3f5872b0912 0x2cc0928da5028a 0x291c6cf866b0176 0x36cc449874a92ab) (w 0x291c33580bb0166 0x367c4aa87db0f76 0x20bc2f748939b4a 0x224e449881706ba))) (q (q (w 0x32445d2c29301ad 0x2ec4aa8db31126 0x367c33580b90166 0x6243894893948e) (w 0x624330418f831e 0x291e254847892ab 0x462449c1551125 0x364a4cdc11d1336)) (q (w 0xf404b4c918c02 0x224e449881a812f 0x2eda6c9c1890ea1 0x6b416c4bb780ca) (w 0x4726cecdb90406 0x2f45514da58326 0x99e13384d09547 0x1346031805b0bdd)))) (q (q (q (w 0x36e605c80bb0acd 0xb026ddc1890e91 0x1944321830310ea 0x36f60eb8cd090eb) (w 0x1c720adc15b0ba5 0x282a2e9c2e105d2 0x15ec6da4a0b800e 0x53c1dd86ae8af7)) (q (w 0x21453a4db5873e 0x2c0a383d094eb 0x259c5f186ae87a3 0xe9c371814e8d5f) (w 0x2f8e1f1811a8dc7 0xdc618b83711675 0x36fe1af8a3b08f5 0x2c92285cd130a15))) (q (q (w 0xcb449e8ab7035e 0x274c1bb8afc927b 0x9346734afd8876 0x339e1a989d2849b) (w 0x274a1e8c35f07a1 0x267c1274d1386aa 0xe7c255814e849f 0x23a41b78a6e8957)) (q (w 0x29be65d8722933f 0x30e26d1c1b51b45 0x368a6e0c1a90366 0x2cdc4154da3835e) (w 0x2cde1b2839c9057 0x46c090826b01a1 0x370e1bb853081a3 0xb601680290821)))))) (q (q (q (q (q (w 0x117a6e2c1810d9d 0x211c33f8dc7826a 0x1c0c66087449b93 0x6243fd4cc19ac2) (w 0x372e0c287029ac3 0x1d326e6c1890e85 0x6043914dcf9ac2 0x6143774dd18e86)) (q (w 0x333c06c883e9ba7 0x375e6e687e49bab 0x317263bc29318ed 0x18fc1d94c5d8556) (w 0x374a6ecc6170767 0x28f43654dd38302 0x66427646cb8312 0xcac1934a3d8756))) (q (q (w 0x6f42828628864f 0x6043a246298a06 0x159a6edc18f0e4a 0x37762078af7016a) (w 0x46a47ec8fd02e9 0xf6a6efc0c301e2 0x130c2f143db8d5a 0x35cc34a46ad8bce)) (q (w 0x378610e80249ae7 0x91e12388b51861 0x374c378818b0e25 0x22d60c087328317) (w 0x30c611d81f50e6d 0x222a6f1c4751651 0x30c4169488b936a 0x76c5394c3185aa)))) (q (q (q (w 0x77407d89f094e7 0x18409d81aa9bcb 0x1cf26f3c8a51712 0x6ba6f4c7b50312) (w 0xbc46314deb8276 0x321e0e78c869bdb 0x229c09d81ab05a1 0x37aa445c9b51116)) (q (w 0x345c0064deb827e 0x37be10081aa9a2f 0xc0c6f8c2db1735 0x364e6c987fe9be7) (w 0x1d12437c86f0f3d 0x24ea6e5cd591b96 0x321c012493b98c6 0x2e6e5cd80249beb))) (q (q (w 0x37de5c480611149 0x1b426fcc2f316fd 0x268c38b4dc59b8a 0x89c4c747179892) (w 0x76458b82910526 0x31945e4828c931f 0x2f3414749a393aa 0x32224d1c9a30396)) (q (w 0x19fc2304c498052 0x32fc127873a88c3 0x1ddc2bc8d4c849f 0x322648183fc98cb) (w 0x117a6a6c02b03c5 0x32f26fdc617128a 0x14ea65ec175108e 0x23a26fec20318da))))) (q (q (q (q (w 0xa45054dff86a6 0x87e10f80249417 0x5aa700c0830dd1 0x65c3744e0380d2) (w 0x10ac217865e9c0b 0x10be5aa87be8857 0x381e2fa883d16a9 0xa4c704c7630049)) (q (w 0x2bcc2da4e0b8606 0x3ec3c44af3854a 0x49c0bb4e0d8996 0x1400580fe9c1f) (w 0x384e1e38a349c23 0x5d26b8c4cb1ae1 0x28e06a81090146 0x27a06ac1890e9d))) (q (q (w 0x27a70ac11b1062 0x335c08d4e1782ce 0x34be03e8d2e99af 0x29241cd83251031) (w 0x386606a87fd101a 0x137470c80830f21 0x1d3c0c0872f0c5a 0x3543fe880d0dd2)) (q (w 0x3541d387fc9c33 0x3876041809a9c37 0x1d3c0c0872f00e2 0x5f470d84e71456) (w 0x1ff44068e19004a 0x1d3a06ac6e901aa 0x35606a870d030a 0x5e270cc2a308dd)))) (q (q (q (w 0x11a45734e1b8c3a 0x387e1c9822288d3 0x388630c85fd198d 0xd061a0833b0ce5) (w 0x2ebc20f8ceb1049 0x337a5d7c7fd082a 0x2140d64e23875e 0x8fc6454e259906)) (q (w 0x389e62480fe9917 0x38a65dc828105c5 0x872715c4530739 0x6a2716c201050e) (w 0xa3c14681d7047e 0x15942d085e29c5f 0x388e2b48e229c63 0xff2719c1d90a39))) (q (q (w 0x17f4480827f1a96 0x38d603b8b329a97 0x118a71bc1271215 0x9a42ec4e398762) (w 0xff271dc5830b6a 0x19fc23143ad875a 0x340048c4c9c7b 0x2a5e5bd8a96989b)) (q (w 0x2dee15782ad1959 0x117a71fc8c10049 0xec422f4aeb95d6 0x2a6c65e87b29c83) (w 0x1c0c4af8dd49537 0x2f242da4cbd8f3e 0x39162f285831c87 0x22ea6eac1851ba9))))))) (q (q (q (q (q (q (w 0x92723c2a90396 0x72c0124e49839e 0x22ee45d80249c97 0xfe2726c2031be5) (w 0x7ca727c42701b6 0x14c1b483510cda 0x1a0c1628dc708c6 0x156435486a70c02)) (q (w 0x123c5654053826a 0xd465ad8cc683e7 0x283a336c2e10b7d 0xc0c42b8e51830a) (w 0x215e0c286530c3a 0x92729cb870a65 0x98c2b24e559956 0x7e46a44e5784e2))) (q (q (w 0x3966286821c9a93 0x272639c35d18e5 0x12c46924e5b806e 0x1d0426284909a4b) (w 0x3976038809e8923 0x1f5272fcbf1013d 0x134a248c4910ada 0x121c26a456d890e)) (q (w 0x2e2c05d81b69cc3 0x399641d81769cc7 0x290c05d8471079d 0x8ec6a882d30ace) (w 0x399e10b8c7088e3 0x24fc73388530ec9 0x178c23887830406 0x69c00e87dd09ee)))) (q (q (q (w 0x353410e4e698fb6 0x39ae0fa8d4d8442 0x2aea736cb51124d 0xd4c5144abb8a9a) (w 0x28a644183990736 0x39be18e83250ce5 0x28f2738c0bd0495 0x11c4768a3d889a)) (q (w 0x39a673487de9ce7 0x16045e781390ec9 0x33d42da8e450b72 0x1e0c3ec81a70406) (w 0x33d45a8801d0a9a 0x1bfc48982930fb2 0x1f74101879b052e 0x170a09cc783003a))) (q (q (w 0x15b4346891d1be2 0x741018491082a 0x35226f8c4870f06 0x28bc5b087651cb2) (w 0x37c412b85b50b72 0xee44a087d30faa 0x80c09c87e30fb6 0x743c181a70fba)) (q (w 0x1bfc48982930a9a 0x4e6734879b052e 0x2612489c4c91571 0x23d43ee82790406) (w 0x192c72687dc930b 0x743c181390922 0x80c42987da9573 0xbcc17787650fba))))) (q (q (q (q (w 0x1e0c3cd8ab9130a 0x320a4c2c139003a 0x154422f4ab983b6 0x189c390848f1302) (w 0x49467887d31572 0x9e411387db12da 0x393432588f511aa 0x1f8c3ee84910406)) (q (w 0x1e6c7348139130a 0x1f7209cc01d0f06 0x1e0c09c81c71266 0x2fb42b2401d803a) (w 0x2a040dd823b1862 0x11ac05d83ce8273 0x1954318427987be 0xb4410184f88c63))) (q (q (w 0xbc417689e28cab 0x32742c98b4c8f07 0x1a1431d80e7171e 0xec434082b71202) (w 0x1e6e0bc873a8b27 0x1f4e20b841d0cbd 0x223c4b6802f15d1 0x135c48d8090930b)) (q (w 0x15ac271491b8842 0x4c12d899289c7 0x5e408580a30212 0xe6c19d8bc08027) (w 0x45401f40a38732 0xe6c0f2808d0042 0x13b42dc834d0a36 0x17a4225851f064a)))) (q (q (q (w 0x6043b84021898a 0x4e0098302807f 0x2842046c83f0605 0x2cfc0ec878509f2) (w 0x1d0a084c2010406 0x42e18783fb1a2a 0x1cb208ac2990f81 0x604398425b8252)) (q (w 0x1d3c06a8842869b 0x236c6cb444b8f52 0x20fe47d8c9c8ee3 0x37621380dd07f6) (w 0x264e64e88f716a9 0x1f7a0efc1df0a35 0x203406980e7117e 0x177e1ae85de97db))) (q (q (w 0x301a56ac0b315a9 0x2b940124c078326 0x320e1ae883495cb 0x28be2ec8a2f16c1) (w 0x23e2678c0771359 0x179c73948f981e6 0x365e04189ac9a93 0x1b02687c0b91a1d)) (q (w 0x2742360c297030a 0xd2608c811d0692 0x210a4e8c13b02d1 0x36126f8c0e71912) (w 0xa0e0128283191e 0x30b2647cc8f0049 0x4fc63c4c2d86e6 0x94716828298f3)))))) (q (q (q (q (q (w 0x303660687448507 0x69a6ddcdbb0fed 0x4fc4b74e2d865a 0x7645fc4e45828e) (w 0x2ee25fccbb91c52 0x2fe44d189690502 0xa0c11982410402 0x80c2994969804a)) (q (w 0x2fe62f088409347 0x27ec2b084650eed 0xb9e17385f29c53 0x39660f289871959) (w 0x92734c1090049 0xe9c0714e73922a 0x39de0cb84c51ceb 0xaac2f4844f0b71))) (q (q (w 0x1844a884d09cf3 0xe741b6839a89a3 0x1dc63b88a329cf7 0x95273ec12502d5) (w 0xb0412acdc70aa2 0x185c31f8945123a 0x39fe24385f5026a 0x104a141c283051d)) (q (w 0x3a0619683c901f2 0x2ddc6698e590521 0x2e244f9820f0482 0x27c2741ccdf0176) (w 0x149a742c0330062 0x223428d8a190b56 0x11cc2e48b888b57 0x13e45088563199a)))) (q (q (q (w 0x31ec002824106ca 0xbc465085ea86cb 0x229416c8c5705ea 0xd944d388790a5e) (w 0xe6c73d839d0b56 0x90401780fb0052 0x3a1463d8007000a 0x22360eb802488e7)) (q (w 0x11ce23982410522 0xa440e88ded1a35 0x389c0124a198482 0xb645e48a1901e6) (w 0x9044d3852f114a 0x286663d8e85000e 0x28641b281dd0b55 0x39ec1ce84df1c1a))) (q (q (w 0x333474282410736 0xd9663d84730bce 0x24b2239c02b1acd 0x16842e489d90446) (w 0x16ae1208563199a 0x2b521b2c47306c9 0x292a239cc8b041e 0x3842496c5a11942)) (q (w 0x2cfc2d584f91396 0x149c28a83348b57 0x16ac15380f718c6 0x1941ce8837125a) (w 0x2cfc107820700ba 0x87a25dcdf70976 0x90425d82d900b6 0x16ae6db80248977))))) (q (q (q (q (w 0x17bc27c84091421 0x14246344837873a 0x74c28885630cb2 0x174032839d106e) (w 0x16ac4f98a5f041e 0x1766fb82410976 0x83c72c8c631251 0x9a40f2824113e6)) (q (w 0x158c2e48ccc8977 0xb8c4f346598482 0xe7432c851118c6 0x9a425d806300b6) (w 0x174148828d03ca 0x2cda02ec2411bee 0x26ec4f4894b0a22 0x7941368c630ab6))) (q (q (w 0xc5c14884bb028a 0x3a0c2d085c9115a 0x9041468503035e 0x1c4c0f98752906f) (w 0x193441d81770e86 0x139a494c3030c96 0x1dc494817d19ae 0x17ac45683e7106e)) (q (w 0xbc40928145015a 0xb6c25d85c909fa 0x318c2d082b90526 0x1740d78e8304da) (w 0xa4414681e50a06 0x9b46318e550482 0x17428181af1d06 0x904148828d03ca)))) (q (q (q (w 0x2e246dc81a88573 0xa4414682b90cb2 0x6aa15cc05d0482 0x2cfa41bc8a515aa) (w 0x196650886590f0a 0x19640d78e691915 0x24b602e82b9106e 0x17bc52783a70111)) (q (w 0x82e10584f70a5e 0x5f456c817903fd 0x88c041807711ae 0x17ac18983170416) (w 0xa142d084fd0b1e 0x17243bc892d0526 0x2cc055847304e2 0x35bc0d78e831916))) (q (q (w 0x20dc16d86590a06 0xd9402e82b901a6 0x12ec5c4405d8482 0x82e120828d0522) (w 0x325a15cc05d0bc5 0x6fc5e743658596 0x13f65ea85490977 0x134a2a4cdbd0049)) (q (w 0x107c26b4659883e 0xa0e141828a925b 0x22120e8c1d10552 0x13a46c183e715fa) (w 0x22165d0802487cf 0x2b4a41bcdf7106d 0x291c6ed49d98a0e 0x27a60c4880093cf)))))))) (q (q (q (q (q (q (q (w 0x34c250cc00b16ed 0x131c43f4a4781e6 0x25362f2894c90ff 0x38a2010c3a30041) (w 0x178402e4a4b97f2 0x28561518a1480bb 0x360a527c5e51c75 0x65c6924a5f8982)) (q (w 0x11162f2844495a7 0x36fa1b8c37b06e1 0x13241e8437b8992 0xc9e188832687a3) (w 0x24f256cce671345 0x68c30f493d8996 0x187e2618c2e8347 0x134206ec29b01b9))) (q (q (w 0x13f42a244d180b6 0x151626189ec89fb 0x42a4f6c5e1145d 0x33644ee410b87e6) (w 0x28be2f38a5e93bb 0xc9a52fc5911125 0x13246d44327862a 0x134600284d095fb)) (q (w 0xff2291c5e50a45 0x21c3034b37863e 0x2dde29084f88c0f 0x318a270c4e107f1) (w 0x1cea5d0c2f305de 0x2e842ec4bcf8532 0x1fdc2f388fe97ab 0x20d4203839897f3)))) (q (q (q (w 0x20d61d8899c880f 0x235a617c7430ea2 0x121c380419f833e 0x135c26a84211abe) (w 0x5fc38148d787e6 0x99c39b417f831a 0x117c33f8176831b 0x31a61d7845e8cff)) (q (w 0x18561708dd90c29 0x325e38080d90f39 0x222a10ac21502d9 0x26240124ccd85ea) (w 0x346e0ec802499af 0x3532692c1ed1871 0xdcc2984d3183f2 0x336c104437f86fe))) (q (q (w 0x32c46ba817699b7 0x26964d281509963 0x1e5a6b3cbcf0ea1 0x85c12e4115822a) (w 0xa645aa425d80e6 0x36a64a180249b07 0x377a6dfca3102ed 0x6744cc4dd990ce)) (q (w 0x31a60928c689333 0x1f0a6f6c0f1017d 0x255e4ab871d05d2 0x21d2604c57d1811) (w 0x38941124e118d22 0x13be2f084ee9c4b 0x3bc57482051c49 0x389e58b8c9303b2))))) (q (q (q (q (w 0x276629889d90a75 0xb12567c35f159d 0xec4115846311b2 0x9fc47d83fc9c53) (w 0x28544488d0891f7 0x8ac4134e3b8546 0x396616182c505c2 0x1d2a635cc6b104d)) (q (w 0x2e02733c7a501ce 0x25c45574e6980ee 0x2ac40ab4aaf8a7e 0x6bc2b34e838af2) (w 0x103c23c8ae90166 0x21fc1e28a8506c6 0x13c0d143638996 0x68a027c2c1057e))) (q (q (w 0x1d42000c1a50002 0x1d2a542c6f10542 0x3a160418223039e 0x2f02743cc710e99) (w 0x10642aa8047147a 0x30b404d4e89898a 0xe9c20c80831312 0x3a2e0be8ddb185b)) (q (w 0x3a2c7428d391d0d 0x274606189d09a73 0x2e4603f80371721 0x2b1e56383a70c3d) (w 0x289a4bfc97f0049 0x1bc415087130316 0x714318822e944f 0x138c22f85530152)))) (q (q (q (w 0x1d443a183b1185e 0x1d0407b8d708153 0x235413b829f0152 0x1d4432286bf12f2) (w 0x10f43a0422f85d2 0x165c14f822f0152 0x23544bc8859144e 0x1b2435f86c50ca6)) (q (w 0xba413b89950c8a 0x326c3a887530e26 0x23b44ef848115ae 0x1c5a054c7491492) (w 0x3a2c012422f8456 0x260439e86319b8a 0x1d444ca8d67045e 0x1d0c24089410bd2))) (q (q (w 0x1c4c476875313be 0x2a439d87491492 0x33ca054cc990e9e 0x2a43a5422f8556) (w 0x191640288ec8153 0x1c24566812908c1 0x1d2c3f5872b0fb6 0x28f41cd834f0646)) (q (w 0x12042f380830832 0x13143c6849d0966 0xe8e37286450746 0x2a4230c1810e51) (w 0x118623087488c8b 0x46a38bc83d141d 0xb42135c12104d6 0x23b2513c2d51a1e)))))) (q (q (q (q (q (w 0x35d2566c4b30e52 0x240c7274c99995e 0x32be6fd81749207 0xbaa679c5751405) (w 0xbae658817b0302 0x18fc4de89af1699 0xa5c38049af8d46 0x343e691879c9963)) (q (w 0x1bc20e9c1d30505 0x24f2691c751084e 0x2204474839b00be 0x37ee155859c9aeb) (w 0x2a6c0698b4910e9 0xb7c09584590c6e 0x2d262f089408257 0x2d243ff84890255))) (q (q (w 0x132439887c10fe2 0x2a7426580148257 0x1f04093812b0f56 0x32a4681412b8e62) (w 0x340e15086ee9693 0x33cc66c82691275 0x1ce2f28073124e 0x103a49dc4f71b71)) (q (w 0x336626583bb086e 0xca46088ab71645 0x332a194c4f70996 0xeec2658a4314e2) (w 0x92625a82489997 0x12d63cf890b0e89 0xc72742cd4d0049 0xb0a56dcadb0682)))) (q (q (q (w 0x229c4b64aa7954e 0x3a2e51e89de9d0f 0x3352039c25d00e5 0x1794736892713ae) (w 0x164c6e34cd58aea 0xd841c24e6d8762 0x3a3e49e832d1d1b 0x142a748c56b1699)) (q (w 0xc72749c5130b52 0xafa560cac11822 0x9bc0b74c118c02 0x33e0058069019e) (w 0x46a74ac13508c5 0x23fc0c64e9787ba 0x202c63087d6831b 0x13fe28084ff0fce))) (q (q (w 0x1bb2280c41f07ed 0x1f5e36f86eb106a 0x1d42405c2a101ad 0x20943f8870f18de) (w 0x334401248358fc2 0x2d5441e884698c3 0x334620a8d6498df 0x3a5a577c00715dd)) (q (w 0x13245444e9787c6 0x17645c182fa9513 0x2ec05b820a9d33 0x28461208a1110f2) (w 0x9274dc9510049 0x92268c47b09a2 0x1d540124e9d870a 0x3a865da80249d3f))))) (q (q (q (q (w 0x3a8e05b80b318e5 0x13b427486450a89 0x130c6e2817d147a 0x15166ed818b087a) (w 0x24c400689110049 0xc7427a8e97004e 0x2dbc43d83ab0752 0x994151840f1b8a)) (q (w 0x10f4261817d01ee 0x996230818b1bb6 0x284c573899f102d 0x21ec1e980bd0522) (w 0x277c20789db07be 0x179c23084e701ee 0x62c21e826509da 0xea66ed84c302fa))) (q (q (w 0xe64440807d1261 0x37144ed83a9023e 0x3dc20784e708c2 0x5f40c5843d04ca) (w 0x21ec1918ddb0986 0x9960c58ddb01ee 0x11fc04e835d1129 0x34425e815f0162)) (q (w 0x3524273811b04d6 0x5f4189844d007a 0x11846e2818b1bb6 0x9ae041802482bf) (w 0x5f42768dc51156 0x326457543a99bb6 0xeae113823f133a 0xe3c0418ae70f1d)))) (q (q (q (w 0x1e3c108853287a7 0xf4c48a809b07b2 0xec41d582911426 0x12441ef88a101aa) (w 0xd342408d49116a 0x139c4ef8dd10bd2 0x376c2768a15001e 0x62c0be8dc516de)) (q (w 0x57c1d4833508c2 0xf4a108c265000e 0xec41d582911426 0x22d4132849101aa) (w 0x62c2308ddb1a92 0xf4e6e884811b8a 0xf4c121889f0eed 0xc742c7836f0732))) (q (q (w 0xd341d483350422 0x139c2f489df142a 0x57c132817d09da 0x376c6e28d49000e) (w 0xa32108c4610316 0x28ac1be809f022e 0xe9c0be82430422 0x62c6ed8dc501de)) (q (w 0x25ac0a643a988c2 0x44408b83ab017e 0xd346e8809f0762 0x113c4ef837d079a) (w 0x8440af8a2b088e 0xe9c132849102fa 0x376c6a488b501de 0x12046e2818b08c2))))))) (q (q (q (q (q (q (w 0x26721d4c3a901aa 0xa4c351828d044e 0xec418786b90cea 0x124406a89131ba2) (w 0x90c44f847c8757 0x3bc18f83350756 0x62c6e280071a92 0x7821d5cddb08c2)) (q (w 0x149c44d896b188a 0x20c04f803b022e 0xe54455884f06e6 0x11c1a68a150756) (w 0xea420a8a2b089e 0x352445a821102be 0x11840c5817d01de 0x37146ed83a704ca))) (q (q (w 0x57e0c08692822f 0xd5c0358bb700cd 0x396a035c07d1476 0xe62040c3a70102) (w 0x57c03e809b00b2 0x5f41d381170102 0x45e6e2818b1bb6 0x1caa0f0c4c51a91)) (q (w 0xfac1ef872d1436 0x99674480248423 0x921d4c72902fa 0xeae736871d185a) (w 0x277c5b186bd0ce5 0xd3439683ab1ba2 0x5f406a83a90bd2 0x7841d3848107e6)))) (q (q (q (w 0x1c6c6e987291b8a 0x1c4c6ed84c5022e 0x6fc4be8b40869b 0x27c04e807d00ea) (w 0x277c24c849b007a 0x17a439483a709b6 0x28ac1a9833680eb 0x1d41bd84e70d26)) (q (w 0x1d63948081074e 0x20c1c78c0b03bd 0xdcc04f809b0076 0xdee20c802483bf) (w 0xe9c515872b03be 0xdea040c7290102 0x12f4108831d06de 0x17a403a808109ce))) (q (q (w 0x37140f083a702fa 0x131408b8dd30e52 0x5f413287131bb6 0x376c6e987291b8a) (w 0x17a404040758e26 0x1d41a683a909ce 0x376c1d384c5022e 0x1c4c0be8dc51ba6)) (q (w 0x36842d6811e80eb 0x22144ab40818bc2 0x1caa08fc30305b6 0xa2c0efc02503b2) (w 0x2ba40ef828e8423 0x84600580070422 0x1b3c132c07b0049 0x1cb21bdcb81069b))))) (q (q (q (q (w 0xdee1bd8025040a 0x8441bd8c8f0d25 0x120445e83368423 0x26f21bdc4590bc2) (w 0xecc5d843a994fe 0x25bc64c83a90e5e 0x1c6c2f487250e46 0x1ccc17082bb0422)) (q (w 0x110c67143a98bca 0xdec59743ab81e2 0x1bbc1d5872101ce 0x1c6c2f487251baa) (w 0x179439982e10422 0x22f423f437b8752 0x17841e5837b024a 0x24da1bdc3a908b2))) (q (q (w 0x179439982e10106 0x84438d872f0456 0x74221892e8757 0x34c06c80e70dde) (w 0x1c6c2f0837b0756 0xea436780250422 0x1a4c539872a86f7 0x1c4c01286cf06f6)) (q (w 0x1cb21bdc5e91bb6 0x2b221d4c02512da 0x1cb455a80831b2a 0x1b3c2f283a9004a) (w 0x721d4c37b0e3a 0x2cbc073872b146a 0x8442f487250e36 0x51405980bb12de)))) (q (q (q (w 0x1c4c6ed83a9024a 0xdec38e85e50bd2 0x1cb41018ab88423 0x29cc012437b804a) (w 0x1cac10886930d9e 0xdee1bd872a8423 0xea610883610e59 0x18921d5c5e91bb5)) (q (w 0x1cac3aa83850a22 0xea410885e1004a 0xf1461342118e5a 0x2e021d4c5e117ca) (w 0x1b3a1e9c06500be 0x2d54012871d12c6 0x84414985e50e66 0x1c941d588d107b3))) (q (q (w 0x80c39643df8bd2 0x111e1088bc907e7 0x8441588bef0d9d 0x34f4468811e88b3) (w 0x17942a48459055e 0x111c10882930e4a 0x1cb222cc5e91bb6 0x11643498cab12e2)) (q (w 0xfcc443447f87be 0x1164349847f05fe 0x941ef85e5088e 0x1ccc3ba830287bf) (w 0xf7c4ab82110526 0xf7e2f48ddb0bca 0xcdc349837b0291 0x1c942f28be508f6)))))) (q (q (q (q (q (w 0xf7c24085e10bd2 0x26f443f872e87e7 0x10ac3e980ed034e 0x29c00185f90c12) (w 0x5d41608871002e 0x20ec31e869102ee 0x1c741ec864b0ca2 0x1140a3871312ae)) (q (w 0x124c38f87150e4e 0x2f9423d81250e66 0x17842f487250bca 0xfcc1d583df0902) (w 0x25bc53e8a368007 0xdec34981450e46 0x179439985e90e4a 0x3b60018063069e))) (q (q (w 0x2f6c32580771cc9 0x2fcc396411f823e 0x3b414985e5023e 0x3b601287130422) (w 0xb5417f8bdb0049 0xc2f2806500be 0xeac0768125130e 0x1524349411f8422)) (q (w 0x261c2f28779047e 0x8441d580ed024a 0xea426a411f823e 0x298c0d38ce10496) (w 0x192c32888f50d22 0x16b414985e90e4a 0x261c2f28779044e 0x8441d580ed024a)))) (q (q (q (w 0x3b608f871b0e26 0x9416d8c710e59 0xa4c1d580ed0606 0x121c2e140ed8422) (w 0xc0c326891d117a 0xa4c39985e90e4a 0x17944ab80030422 0xe2f48ddb01da)) (q (w 0x1d52076c9650049 0x1cb439586250a22 0xd342f0839d0e32 0x2e54395411f87a6) (w 0x11e42e388548423 0x17841e589fd0ac2 0x2a8c4cb434d9b72 0x1c4a1d4c0030526))) (q (q (w 0x2d54325883b10ca 0x1c6c169871d00ea 0x179c399847d164e 0x2dc1a687231b72) (w 0xc1e487210786 0xeae1d480bd0ac6 0x376c1e9c41f01ad 0x1c8439883ab0e4a)) (q (w 0xea61d480030792 0xeae1d480eb0ac1 0xc03a89971215 0x89c3898cbb0e36) (w 0x1c8c122871d0486 0x163c6658721069a 0x8f42b080030756 0x47c00383a90ace))))) (q (q (q (w 0xeae0178afa8753 0x7221ecc07f0d9d 0xf6439583df83b6 0xc08f83a90d26) (w 0xf665b983de8753 0x921efcd250a29 0x7bc29343a98752 0x88c38c434b8696)) (q (w 0x18ec1a8884287e7 0xcdc4b743518c3a 0x1a4a215c5e10902 0x13dc395444781e6) (w 0x1a4a1d4c3a90e5a 0x1caa22cc0f101ea 0x1c6423ec72d1d1e 0xfca25ec5e108ff))) (q (q (w 0x104425e802d0066 0x107c5ee81a708b2 0xc398811f0bc2 0x17843c443f3882a) (w 0x16b60178b32897b 0x11fc2f0802d097a 0xb6c53b447f8bc2 0x80c72688870c9a)) (q (w 0xfd44bc899c897b 0x2d5411589930c96 0x1c6439684bd0e3a 0x1ccc4c6871b132e) (w 0x11fc39083a90e5e 0x10541f987250bce 0x2e3c0030e62 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4206308038458818846763),(1,141303955554332),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(9,29233222134314316329596796922178171858345584148490),(10,14362820694),(14,14362787926),(15,14564114486),(16,136904701649097),(18,174),(22,999917878961627271),(31,1441184320109928477),(33,62871522074282909435568268),(35,77379665184065855450980497),(39,11585005671241644146738),(41,34760233285631685872205855),(46,141303553155255),(53,999913480244043915),(57,1139547611231650008),(58,85767745708060),(60,2435123350013602775046),(64,9482747983799017463955),(70,2213861508018545573910),(72,12618090910408166268950),(75,62871558931738411075223692),(81,8412715218239430983822),(82,136904701657289),(84,123709890822174),(96,117570471193471488694116358),(99,64383048328715367900954771),(103,4462655047742850250367179798225035),(104,534854175943384603354314457224),(106,133055806062625),(107,544988887131815968),(110,36574249186331140179812377),(111,9187505493132287672477),(113,75264044999740253589995677),(117,141304224719091),(118,1532043),(128,117659959230615),(129,1058469622188753101),(131,1013430877135978650),(132,73449143452635238231269527),(133,103371201177185291808202822),(135,127008022683795),(138,1116994974383554617),(139,999899733059444767),(143,141297714290716),(149,708176664100139236426242064415),(155,122407096840672632358789126),(156,4949509651067026421044859769364655),(166,119859250954395),(167,125359426797777),(169,8412728729038447386839),(170,15435833377),(171,77380440032896890051510454),(172,3186787),(173,76473561115163589048770715),(175,5756041752418271371295),(184,9335174031210683621558),(191,1008892088638775327),(193,3579078226246335963158),(197,10470228001),(198,9445872497403308114088),(199,10469777441),(207,4543804506496269513908288044007562),(209,54979071401994),(210,4206308038458818846738),(211,17248731222),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,37480390031619712855851036),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,2900067),(228,9150625516330419536014),(232,1121499123834757255),(233,1040434330609311913),(239,100616522399772),(240,1139536065151049873),(241,1035927981128999046),(249,1032515441575152628214060523546),(255,1990686),(260,837765199746654346),(261,1094477526070411414),(262,1053944578930204810),(264,96217737519132),(266,623988277582909994478114914452),(268,950361788171845811),(271,11409866894),(279,1121530462734835865),(280,69823878608786598065922194),(282,828762948898177171),(291,4381461043096104420541146531512456),(292,9445872510049973665949),(293,1089971177462849682),(294,8929264587446643253417),(295,117659959230487),(298,517286689366230118061172669833153459150879),(299,9445854489054595588249),(300,6863017558368784269427),(301,1053928080818823195),(302,1139547611231649965),(303,235851754438688),(306,9731956875),(307,1153060607593193651),(309,1187983),(313,1153060608666992733),(316,121510397894811),(321,102816686727334),(334,1441184319908610073),(346,157788039479352),(347,3449203),(348,133605562474679),(369,842270998598623371),(371,960756330244797695202607513632),(373,5801308944723272096581229492781070),(390,2332717292596215017449750878502944),(391,12618090910408166268998),(400,179225227747334),(403,999917328266371207),(404,8966176092743297212554),(411,999920078253801619),(414,1094502817254269129),(416,129207314882761),(417,136355079921832),(420,564567458592767445992035500180),(421,16644907145),(422,9482743480200128585875),(424,15975272211790069760031),(433,8966176086696251818199),(434,986392234793754779),(437,1058467971981254798),(440,8929291606847599067341),(445,102814807285788),(447,129207784546445),(450,999910181239644299),(451,981904030141407378),(453,124807925784691),(454,1040453573270691975),(465,139103657795805),(468,141303552901148),(469,127008760848519),(470,1670883296013762582),(473,1032515439619671655611281924127),(474,12470512451469814947858),(475,1067480117562171565),(476,2097371),(488,1089991520709730443),(489,544988887064707104),(491,1044962122311000233),(492,1117019716348928135),(493,123324306110748487301136436),(495,1117019716349010086),(499,42540427921410799480190833937457307808),(504,73752592536779443454320793),(505,1157510872651472924),(511,1026940026482221198),(515,8744783633713387356302),(518,564567761230167837053526679699),(524,123708615549073),(533,77682782078170451764469853),(535,96722994631040267217993760),(543,1121529362753708233),(546,1139547609419415733),(547,55314112320654048037519388),(549,86447125326476841899974670),(553,70730351783720866246934666),(555,633901773822880386368891420844),(556,7932802597359751086108),(560,15369207841),(564,9298217483321692872915),(567,1089970077414260850),(568,8966135555948537143477),(569,842273747243294867),(570,11745288327),(574,67103352950421899344658460),(575,1157543865919701020),(584,14362001441),(587,4503209975216312363331333216944154),(597,9335147004664647262417),(602,554652147266809534891753209882),(603,1139533315029967005),(604,41875225666782005104206695762565955729),(605,9335142475223409205418),(606,581888342203218236787334250528),(616,67103500542410331094704267),(620,1135036313882026188),(624,42540427859477222344168563295893323798),(625,37783396492986989851140125),(631,8302039256846978121888),(633,16242262243),(634,999917329071677587),(636,15705358563),(637,16242229475),(638,8929291613443661979830),(639,1666464917665529957),(640,12618117935304398225478),(645,1117019716349272262),(657,5132066197314019215469570044534936),(658,77380440032889740876775592),(659,136355079848104),(660,29319808829438023770046493),(666,1058470171004756141),(668,563013729122713632),(672,1058458625931321514),(673,76473745573595479300038825),(674,1153039712577044513),(675,138554371817644),(676,1499271),(677,138554371571884),(679,102816485187731),(682,1153045214161797265),(683,13651113095329869389874),(687,1094498968963309715),(694,12987070831177367224352),(695,1117025763998843095),(696,129204361732262),(697,134705946779861),(701,1139544310817661106),(708,8929061902373466005673),(709,1117027414004367540),(710,1135041812513849524),(711,1135043461982617780),(713,859166961513258265664530341919),(718,1040432681274515591),(725,1269899),(726,10134601863),(736,981904030141407387),(738,9482743481300378353868),(739,77680199227725116699050012),(741,9445872510601139028177),(745,102265051390013),(751,1058471271926030475),(758,14351864145614343323654),(759,8486502190684971319430),(760,837768498281513018),(761,213311967100962),(762,10551947470165694996494),(763,5030572426815351926442546225660040),(764,15089733908562725388294),(765,224856839192610),(766,3449143),(767,3514655),(768,3547451),(769,134702725243034),(770,9298276039463032750258),(771,11745435783),(774,1117019716348993711),(775,3514649),(776,3547417),(777,9187442420744721891414),(778,73446855664506345344983054),(781,77380440028378443594170535),(782,3547423),(783,77379665184062006355394720),(784,3187043),(785,1094495120471548105),(786,129204361674891),(787,7896048723000072126550),(788,127008962429102),(789,633894217187867485655878836369),(790,77379665184065851223122065),(791,1396182408629731366),(792,12550635553),(793,2892087),(795,157786428899360),(797,3547447),(798,3383611),(799,3416379),(803,9150404784419448447030),(804,80273610948675),(809,3547457),(810,8486524694388450672815),(811,14315123807345938333762),(812,12987052816778924843040),(813,819754099772031030),(814,12618009843415447429145),(815,15052993570294320398402),(816,80273610948638),(817,9445746397716004733073),(819,3689727158897085054986),(820,2072801),(821,126453636219014),(822,208915598835771),(823,127008761110663),(825,129207314809030),(827,284755528881373903497283764246),(828,128108541313191),(830,1711502556964552764),(831,27808651527870649867649038),(833,3514715),(835,1094478076094660755),(836,1089951383434608754),(840,3514721),(841,702641815480746012),(843,1116972981198831736),(844,128652659474566),(847,67103279131934152822481035),(848,8966117539901095518355),(849,3416435),(850,770203506942501000),(853,9445872513348978311349),(854,16980386007),(855,8412728725738905321619),(857,207266331394108),(858,284753715345052483775252078606),(859,8117414157133615882380),(864,247725469376651278),(865,1121529911972389045),(869,29319845736440269612998687),(873,1004414330018848941),(878,65289705903524282327285908),(881,15101231313),(890,684627416971264024),(891,9298253517067185127626),(907,11843201526083380002841),(923,1026919683100868776),(924,9150404799260976144438),(938,129207784300683),(939,1094503916161794222),(941,819735405792378934),(943,999917328870269063),(944,77380550735878780488188084),(945,127005942538415),(946,963869287847886934),(948,981883686357368922),(950,1008886590141939808),(952,37781108803955435071840278),(955,9003105606939157643476),(956,9298001285247925452954),(957,1135006073687965820),(959,74962366992199753001402566),(961,8412566580757211185309),(962,116009685147786),(965,57128644878783260614418486),(969,111612175433867),(970,601707171482019217629267410998),(973,10552357294983006568462),(984,8265105217604838694970),(1001,123314123386405015691821122),(1003,916151800548384049514618216498),(1029,544988887131619353),(1045,601708682971479263127449272524),(1046,15436472463),(1047,1884303),(1048,125359158403281),(1049,8412715216040072102030),(1050,846825949201222249091968204888),(1051,8965964399369407094918),(1052,1121529913046163637),(1053,3383583),(1054,2629919),(1055,12654984380961251581974),(1056,2097367),(1057,10551929453568162258958),(1058,1117019166458708057),(1059,10551947470165694996502),(1060,86447346669393527331102742),(1061,1711489362825216060),(1062,134702725259445),(1063,1058467972183072966),(1064,1058467971981500561),(1065,127005338452137),(1066,9298276039463033012434),(1067,130873119857255741720354841),(1068,3449209),(1069,1121523315976298665),(1070,8264979067335235330075),(1071,1094503917638443206),(1072,194072191860828),(1073,2892063),(1074,86441553801713007995387935),(1075,1026940026482163865),(1076,1171591),(1077,1400686012351053880),(1078,1544752266454679566),(1079,123157516566561),(1081,86441775180671684450902047),(1082,129361814882669232803545114),(1083,129207382008018),(1084,8966135553199758000274),(1085,1013428126947156118),(1086,129204092354590),(1087,1094495670428688586),(1088,118761685909639),(1089,125358554357905),(1090,12617998509),(1091,103366643761299),(1092,1053962173196869770),(1093,8965964399368870273158),(1094,12282290311),(1095,1058448728514674830),(1096,828762948495417479),(1097,9150621010532305518689),(1099,1917071),(1100,188572754444319),(1101,1094475876802961555),(1102,15033565217),(1105,15704268833),(1106,1094478076094898346),(1107,1094477525801844870),(1108,1013431975237787790),(1109,1157548812581085326),(1110,1135043461982617785),(1111,1053962174002176150),(1112,129758144094347),(1113,10551974489564368805902),(1114,1134992876326101023),(1115,1153060609203740843),(1116,2629947),(1117,12349530278),(1118,111610899939356),(1119,1040456872677785742),(1120,1044962122311065775),(1121,1139547611231568050),(1122,3121505),(1123,1139513522008596634),(1124,1135036313881764015),(1125,963850593868234838),(1126,13688047119174080364604),(1127,2892097),(1129,4612208486565724749856),(1130,3383643),(1131,106394770266968805148909600),(1132,2842939),(1133,2580767),(1134,4612208486017445126173),(1135,8265136760946588352608),(1136,1134987379708313724),(1137,30226244885683271100694562),(1138,1026944424931451089),(1139,1139536065151565984),(1140,127008023118026),(1141,1139536065151107225),(1142,1139536065151606984),(1143,9482639882013656686742),(1144,127005875364010),(1145,9335065931070697578586),(1146,3383607),(1147,2629943),(1148,824242854582894678),(1149,26297162157928486757777430),(1150,16926990787607296603275286),(1151,140754468774108),(1152,3449175),(1153,10588976081698453446681),(1154,26599578080260235488083990),(1155,3383639),(1156,1117015867252736089),(1157,26296202859679909463449626),(1158,1292563332980850710),(1159,963870386218524806),(1162,1040432131183337622),(1163,1139536064883155144),(1164,9150593984536427307062),(1165,34760196392146285420027926),(1166,3416445),(1167,1117015865104793657),(1168,140754468774076),(1169,16980386014),(1170,56826413437437686706446470),(1171,1139547611231617208),(1172,41875611032554197435435990198681550862),(1173,16309330098),(1174,1585333595798167584),(1176,824241204979908742),(1177,129205167055014),(1178,1062978718233223343),(1180,18136064257745605194104854),(1181,1094503917570711699),(1182,1040450275607920774),(1183,1094504467595583658),(1184,2097377),(1185,127005875363982),(1186,3416411),(1187,2842967),(1188,1544785255830536218),(1189,1094503917571162290),(1190,1139547611231748312),(1191,120960977617035),(1192,1040432130981970062),(1193,563003285641297949),(1194,657601420891791393),(1195,138550948626493),(1196,126456320720957),(1197,136351656902713),(1198,37783396492985339107278880),(1199,8265123215508995563547),(1200,15369650290),(1202,12550791307),(1203,123709488177302),(1204,77380550735848540630048907),(1205,842274297670213779),(1206,1058448728716075162),(1207,1135030266030686301),(1208,129206173802669),(1209,138554371612844),(1210,123159598211216),(1211,1040453573673099399),(1212,3383667),(1213,3039553),(1214,136351858475181),(1215,1171486),(1216,4612208486565456117789),(1217,3039543),(1218,71031291772857638706069642),(1219,102816753819802),(1220,102816082665614),(1221,226503422312480),(1222,9298248970029465772060),(1223,571983612963129055019895357466),(1224,1441218405239021600),(1225,37783174879837282938126358),(1226,1135043453391888414),(1227,1116992773615460380),(1228,4543715367559849150847873566507144),(1229,455612715245090992391564951686),(1232,1094503917571096746),(1233,1062978719843836079),(1234,8670987648018525937810),(1235,129207314727054),(1236,9298276025712023183453),(1237,96216797241383),(1238,129205167054990),(1239,69291202203611429744381709569011146778),(1240,13651108582383788974135),(1241,76472970805842434749710536),(1242,846779546028187787),(1243,8966117539901095764115),(1244,1153060608667254965),(1245,103915594293390),(1246,11585073225236054728730),(1247,1134992874514653275),(1248,1135036313881641003),(1249,579423041812268357892854366346),(1250,100616656593031),(1251,1117027410178801816),(1252,1094495120404332698),(1253,127008023068814),(1254,10551947455322220896270),(1255,999917328870465671),(1256,56826413324833400894414988),(1257,1026944424662982860),(1258,68915671624575129729958038),(1259,1121521666642092236),(1260,1058470170803470504),(1262,633901471628318968661872902344),(1263,1026944424931451080),(1264,13872496542762007986201),(1265,1026919682832433320),(1266,127008090284242),(1267,76472823231889845072904225),(1268,1135030259721445407),(1269,123615100291544634567647238),(1270,626470808118727856323151970474),(1271,77380550735878780488450260),(1272,1094477526070509718),(1273,1094477526070542490),(1274,1153060608667230421),(1275,1441220608355901472),(1276,8966117539351138853014),(1277,133605831188693),(1279,1058469622188777682),(1280,1035951624051933389),(1281,1153058410180837545),(1282,4206308040108220506130),(1283,11409686670),(1284,29319808829440772280672285),(1285,8929224050653896237191),(1286,999919527894032538),(1287,10551929440923711389721),(1288,8966135553199758074039),(1290,100617461899411),(1291,27808651491856696322809878),(1292,134156727279763),(1293,1099011915513651410),(1294,1292566082363932698),(1295,68916815309192502525001883),(1296,9187491980683735875734),(1297,5821668117791996939387748397580320),(1298,9445854496201219965081),(1299,8043627195683057139855),(1300,69823878797961974422577294),(1301,1026944424662892697),(1302,2804242887868810346502),(1303,1139534415481405600),(1304,157786428866592),(1305,10551803340134145040406),(1306,127008023134358),(1308,1157564208764305586),(1309,122059750596747),(1311,29319845736440270149648410),(1312,35063091961364546388115530),(1313,133605831123122),(1314,1139539913509396685),(1315,824242854582894622),(1316,1026944424931295389),(1317,1099011914909606109),(1318,633894217187867485659100414109),(1319,1139547609688113333),(1320,127558852329607),(1321,16926990841650492131721238),(1322,26599578134303431016497166),(1323,3579064684661128249366),(1324,26599578080272879938953242),(1325,8670969634171383144587),(1326,61057026490673648194666635),(1327,8486502173637977514081),(1328,9298217470125405536412),(1329,11437373169657520209951),(1330,102816485294234),(1331,1121529913046376658),(1332,76472970805842434749694106),(1333,13651153631026661310546),(1334,76473745609628124609700009),(1335,981870484633387035),(1336,133605831155925),(1338,1171595),(1339,229256563949628),(1340,3514711),(1341,8966176068551625236614),(1342,190771777732640),(1344,1099011912359174291),(1345,999917324843294803),(1346,136349642858526),(1347,138555109933278),(1348,129207314808967),(1349,16980582622),(1350,12214984758),(1351,11745443979),(1352,69521462812557838596030598),(1353,1139540463198109884),(1354,75264635318071910108684488),(1355,42041582022542434195060576601761251532),(1356,16711950558),(1357,86446239720617418101612566),(1358,10551929453568162258970),(1359,1139539910891774106),(1360,7489941094463141724220),(1361,116010826260627),(1362,76473745623141674552754376),(1363,37783211921946417352228890),(1364,828762948696744074),(1365,42540346759578081664725561123516235798),(1366,188030850195478),(1367,9335174031210683383981),(1368,1121529913046130869),(1369,104576695600647841765384221),(1370,1058449279075868826),(1371,8191327264457341853834),(1372,127005338452103),(1373,1058472369826644083),(1374,8670987639222433071242),(1375,562999986166915101),(1376,8966176092744169758924),(1377,8966117539350199099539),(1378,76171477324280667164786838),(1379,633894217187867485106123022481),(1381,1032515441575152628765896966170),(1382,1139534415615557660),(1383,8412715217138778087563),(1384,11745214503),(1385,8301958157414907936913),(1386,103366643605651),(1387,2040033),(1388,1058470169796796589),(1389,1058471271456252108),(1390,77380587624863328548651220),(1391,284744042757759830836367278102),(1392,37783211944481459865616416),(1393,9445872510600199233693),(1394,11409776786),(1395,1135036313882042570),(1396,98416425255046),(1398,68916963058805820916039834),(1399,8929061901823173116039),(1400,1026941125120966798),(1401,9445854480806043885734),(1402,1139536064882999453),(1403,8966135548799832473746),(1404,1089990971155439762),(1406,1135036313882026131),(1407,1094498968963571890),(1408,1103484725190959258),(1409,1666526483470770226),(1410,73450582456316567458594962),(1411,623996742166823858302160109778),(1412,1094504467595583690),(1413,1139544311555875029),(1414,1139544311555596466),(1415,1139544311555612853),(1416,8929066404873044705419),(1417,1094477525197996179),(1418,129204361502859),(1419,1040432681274695830),(1420,37783211944482009621430304),(1421,788210208669253766),(1422,8523413684433464967302),(1423,8670969634721742938251),(1424,1040450824424702118),(1425,127008761258150),(1426,127008761372838),(1427,1135043461982617789),(1428,8523395679932774531207),(1429,1089975025887764626),(1430,8929066404872709161106),(1431,3579082699059637731350),(1432,1139544311555645621),(1433,1360014),(1434,1058449279075721355),(1435,1540340479806816278),(1436,63475173277808086433841299),(1437,73148203431966121018425546),(1438,73148535482366097423524041),(1439,1094477526137757862),(1440,534854176828936409132123234440),(1441,1026942225773822109),(1442,8929061901822569136274),(1443,11745411087),(1444,68915671624572380950765718),(1445,1121521666105204940),(1446,111829918476942290041921591),(1447,129207784546474),(1448,1121521666105114777),(1449,9445872505652397031597),(1450,1441220604195176480),(1451,11437499272096421175334),(1452,1876183),(1453,319503),(1454,77380587624863328481271981),(1455,1139547609687875765),(1456,8929070911221921120426),(1457,9298249013467222335702),(1458,842273746773524627),(1459,9445854495651665469621),(1460,9445872505652396794013),(1461,127558852731046),(1462,9445854489604351516841),(1463,65288746528717261354746001),(1464,8744666513181148037259),(1466,8523395679932774949014),(1467,1121524965713928361),(1468,75264229494205337832972438),(1469,9187505471138766872729),(1470,1049465171377447046),(1471,8966176069101918019757),(1472,1392782),(1473,1153060609204125869),(1474,1067475172176052429),(1475,15772115115),(1476,1094478076094898330),(1477,1121529911972421813),(1478,1842040973782655010),(1479,12617969311018801094687),(1480,52896887902251792209158279),(1481,1008892086827352125),(1482,15503581319),(1483,102265051635847),(1484,127008761045127),(1485,12617998506),(1486,127558852821207),(1487,1040453573673566409),(1488,1139535512979595432),(1489,1089994819580379341),(1490,833232458027302944),(1491,1053965468308283479),(1492,98967590600734),(1493,9799082127),(1494,1090000867968205002),(1495,626470808155634851416262778967),(1497,127008760971335),(1498,15772016779),(1500,11745411211),(1501,4612231017210728644696),(1502,9298276039463032791218),(1503,102816283992218),(1504,1026942225639629000),(1505,136351858450599),(1506,1094503917571063974),(1507,1094503917638443174),(1508,102816753819818),(1509,1058469622188466321),(1510,101716571013289),(1511,100063678767134),(1512,995415378779332754),(1513,9445872510601138765996),(1514,77380587606840682627948712),(1515,1139539913509134509),(1516,1139539913509036205),(1517,842269349196808334),(1519,8265123232005697019962),(1520,968374537145409671),(1521,65289853522512868277403784),(1523,9445854496202360815783),(1524,1058470170803527855),(1525,1058448729185837225),(1526,73148535122020941823205399),(1527,96218610016391),(1528,1026944424327389329),(1529,76170997447705630625464474),(1530,537320986753730234229943689230),(1531,999919524135018579),(1532,139103590645856),(1533,8191345281055142944907),(1534,8670969634721742692491),(1535,1058467972988493971),(1536,130303873360038),(1537,1053944579131539622),(1538,1053944579802652841),(1539,65289410557456870878118033),(1540,9445872510050443370653),(1542,1135030266030170142),(1543,118211594076190),(1544,1950091627960090666),(1545,74961924229792541808378024),(1546,9187573052624927580329),(1547,614089292400864661346956189867),(1548,56523075042764573104979992),(1549,941344690761965702),(1550,129208119345182),(1551,34760233285634986286137366),(1552,128104850071694),(1553,846779546430816403),(1554,64684468167423723425685638),(1555,76170591776981236353024093),(1556,896308694488260742),(1557,1103511113872875695),(1559,916150590515340939752727003166),(1560,73450656103665879947215002),(1561,1008925627905581208),(1562,8597209658031483486350),(1563,1058471271455735950),(1564,1117019716348870822),(1565,12802603403636021887036),(1566,5132053817913958398558749234528427),(1567,122406506544848528683950086),(1568,14966013982),(1569,8707921672960638042284),(1571,96217066496030),(1572,824254950485975175),(1573,1135036313881641130),(1574,8412526041763293757582),(1575,74961665921321318558793817),(1576,8671005664617937641611),(1577,846818694760842776950768074774),(1578,4612122900030191558685),(1579,981870491076845706),(1580,1013430877135913114),(1581,936844939492425864),(1582,1121514516997619865),(1583,76171477315281164759933111),(1584,1360007),(1585,124806650757288),(1586,5050921699085469258634026959601832),(1587,1026919682631073959),(1588,1558361479949549659),(1589,9298249004116675018845),(1590,8043694750228364476572),(1591,37782289436121743336136726),(1592,129205234262191),(1593,129207314825370),(1594,1094495120471548039),(1595,940911810296795740143035580473),(1596,68915671624569631903293579),(1597,1094477526137757831),(1598,68915671629080378624761991),(1599,102816082665638),(1600,8966144560948835467414),(1601,1058467972921237646),(1602,9187491977930661314694),(1603,1121523314097250473),(1604,1292580927314640918),(1605,842273747041968275),(1606,842274297670353043),(1608,15975668575836614123546),(1609,1040432681274720431),(1610,69823878640316744065187990),(1611,8043600154838469697559),(1612,981886983817388059),(1613,15503081502),(1614,11437499272096421175318),(1615,8375664084311025746090),(1616,1121521114201645228),(1617,1139513522210095258),(1618,810742502202212376),(1619,128654941454504),(1620,824254950418882710),(1621,846779546028318867),(1622,1026919682631098536),(1623,27808651527870649867649046),(1624,981868287690743863),(1625,1139547611231748280),(1626,11744403495),(1627,963853886832238615),(1628,1008905284121591904),(1630,4543799548086983461980589080707103),(1631,963870386016215063),(1632,123155504037921),(1633,126455918198952),(1634,1094502817254269082),(1635,11437373169657520111647),(1636,10588822941716789379103),(1637,8966135551550423122054),(1638,9335146978822566682758),(1639,1441184869798633497),(1640,537300737024868226915453100054),(1641,1099011912090706067),(1642,626472924476817991813362712760),(1643,12550774926),(1644,1094492921246458006),(1645,56221766037669437796352171),(1646,15436283937),(1647,1099011913835569335),(1648,1157543865919889555),(1650,136904835449001),(1651,8412728727938801524939),(1652,100617059377294),(1653,9335174020214291865753),(1654,76473745663672971553325268),(1655,1026944424662933657),(1656,129205167054863),(1657,9445872513350522044585),(1658,139103993176234),(1659,37782510941167465194053654),(1660,9335110969817562456220),(1661,1040455773703233702),(1662,9335061411529963667552),(1663,206724628684856),(1664,129758144192651),(1665,702645112874147868),(1666,136351656837177),(1667,1062978719373934731),(1668,828762946549137542),(1669,77379665184065855451496660),(1670,8412544060560386654376),(1671,8043618185727237677083),(1672,68916815340722098231640220),(1673,8670996659068152242379),(1674,8043744286519219970071),(1675,8412557569709195894923),(1676,5132014178744612506526785484234889),(1677,15503646887),(1678,1103507265045233832),(1679,119859250946183),(1680,16309313710),(1681,1116976276444995614),(1683,66196547657538609962229900),(1684,9335174031210683146397),(1685,65288783476248604570755222),(1686,8264983604474263158880),(1687,7674566196924947456136),(1688,8671005642625088069800),(1689,8634098644228005576842),(1690,9445854495651665453209),(1691,1693419986855059511),(1692,842269347316768798),(1693,65289853400915678606860424),(1695,75263491412736369298186390),(1696,111829881506892948957519927),(1697,1135035763588341853),(1698,9003105606937009922230),(1699,9003105606937009897652),(1701,1042415336882693115867868577814),(1702,1035927981598785704),(1703,73450656238788712510881960),(1704,133605830926517),(1705,10551974491763392094230),(1706,9335147004664311414965),(1707,5192923331459341321992208565862552),(1708,10201341985),(1709,11584825526706189361181),(1710,1094503917571096749),(1711,9298122867041077305433),(1712,128657893105695),(1713,1035911483689214039),(1714,284753715345052498618726211606),(1715,136351656124446),(1716,66800715464475091397607563),(1717,9298140900131283918875),(1718,9335174031210347692199),(1719,1022435325195247754),(1720,127008090284182),(1721,1589803657770450970),(1722,8523395679932775006406),(1723,8670987639219748421766),(1724,8670884046535197343878),(1725,1053965472469549145),(1726,7896044216647773003834),(1727,7895909108658951888924),(1728,616564568016516616730908983448),(1729,11806479223651947700256),(1730,842273747645841542),(1731,9150625516330956480680),(1732,963868736749756550),(1733,599230082514666456780905693298),(1734,8671005664617937887371),(1735,9298167937122211668057),(1736,9150593952648576835612),(1737,136354475212833),(1738,129204361732238),(1739,129205167054993),(1740,9150593984536695742522),(1741,119857236893723),(1742,71031291808897980798419078),(1743,1884299),(1745,1135036308512653446),(1746,65288783368158364753363089),(1747,623996742166607659126263726214),(1748,15503646862),(1749,8929174493463661822102),(1750,284755528844466903997535723542),(1751,6936818045460759527558),(1752,8670987648568281907338),(1753,67103131458874879391834201),(1754,8966144564247370801302),(1755,11745321099),(1756,133605830647955),(1757,15369764897),(1758,12282355847),(1759,3579064684661128249358),(1760,9150625516328473149574),(1761,1058470171273437386),(1762,10470162465),(1763,12765561280206010277919),(1764,27808651527885493341773846),(1765,15033630753),(1766,119853277724705),(1767,15705309217),(1768,119857237147681),(1770,270246216292581401),(1771,123159932780577),(1772,564565645203929936007949082760),(1773,15033663521),(1774,601707171592830304607492587702),(1775,65289927079803932852248712),(1776,1392806),(1777,8523395679932774736007),(1778,8966158069546815512711),(1779,8965964399369407144070),(1780,123157785034785),(1781,1022419930287661190),(1782,64987511238522682488291475),(1783,842269349062525062),(1784,26297162157928485549760526),(1785,11806758476523107713056),(1786,136904701427881),(1787,1094478076094898315),(1788,9335147005211651268781),(1789,1121523313090437255),(1790,71032730812568866141888668),(1791,1040451924875935949),(1792,133052652183666),(1793,66496823744058005491163275),(1794,1089994815687598194),(1795,37782289436121743336136718),(1796,15503655095),(1797,1441278886632980512),(1798,118761685704839),(1799,10551803340134145040398),(1800,106694455764894935777804314),(1801,1040451924875460755),(1802,4624936607492623158634518515122312),(1803,66800826230511226116513928),(1804,73146838206245638688153714),(1805,1950076232918024206),(1806,936844940499099788),(1807,122608902594726),(1808,10588822942266880737311),(1809,1094477526070108243),(1810,806240551976616082),(1811,71032915126884466322251910),(1812,284753715308100463677694885914),(1813,8634076145473402552458),(1814,141302747947094),(1815,6899911046515867697290),(1816,9187573045476692795570),(1817,1040455772025577647),(1818,1359887),(1819,215419400557778545337688121373),(1820,12765664862997775466522),(1821,824258249356419210),(1822,1292583126337929242),(1823,127558852821175),(1824,12765664863547799822362),(1825,77380440032882043422941354),(1826,9298167922280885215325),(1827,136901480013993),(1828,15503532199),(1829,12282306727),(1830,11806974655902626807840),(1831,12618117929806504124441),(1832,1288077324264357913),(1833,129758144512187),(1834,103366643785875),(1835,133604757184693),(1836,94909975088665088936460314),(1838,7674768860558251925640),(1839,68917073707718123921178760),(1840,1585335794821455904),(1841,75264598230903135491145862),(1843,126456051720215),(1844,1392655),(1845,8486344547104015622312),(1847,71032915325062643619332300),(1848,1089987120515678387),(1849,127005875388566),(1850,75264044999740250368745617),(1851,1121521666641600657),(1852,1121523865665069209),(1853,122059549622414),(1854,8117288054694178029595),(1855,2535585955985303143781221217329166),(1856,8966158073396985258131),(1857,9445854495652940890293),(1858,126456052400296),(1859,73450914353572713774268550),(1860,77379665184040012901195921),(1861,633894217187867488408617296017),(1862,1058467971511738507),(1863,71032915298039396788723846),(1864,916113412467674390415538610231),(1865,1157552112995606726),(1866,12765556771658043711519),(1867,7859263322892843270280),(1868,77380587606836832055492764),(1869,127005875323022),(1870,122059348295819),(1871,15772434571),(1872,1925259),(1873,129207314342035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e44c78c7314dd 0xa4438e89571b56 0x1cb4395871916ca 0x171c07783a903be) (w 0x11fc39084270dde 0x10541f987250bce 0x1c620efc0030e62 0x47c0ef86930422)) (q (w 0x24f2108c07503bf 0x47c2f0872b1652 0x47c10881a708b2 0x62c0ef41a7882a) (w 0x1de44c3811c83bf 0x1de2108c0bb0162 0xa4610880bf018a 0x25720d3c1a703bd))) (q (q (w 0x1c942f3873312ae 0x1cc41d4872f01ae 0x1a4a0efc1a70006 0x26341bd872d097a) (w 0x35c39285e70e66 0xc39883a9023e 0x38ba0d3c1df034e 0x77e08f896b088e)) (q (w 0x1caa1bdc0f315dd 0xdec34980ef162e 0xa4c681899703be 0x47c0018731034e) (w 0x22aa001c7190752 0x1c6403a80831c5a 0xc6ed8dc50e56 0x80c55c86928007)))) (q (q (q (w 0x11f208fc4c9163e 0x105420f8721172e 0x1acc2ca41a78e32 0xcdc08f81a70ba6) (w 0x1cac39684c908f6 0x12042b58719117a 0x16ec4b785bb137e 0x11f208fc7250e62)) (q (w 0x1cac6b884cb01ea 0x364420f87210e32 0x2eec3928731082a 0x47e3988725023e) (w 0xebc4ff814f1cdd 0x2e8c5b184f10aa6 0x250408f41a78a9a 0xd3c365411f8006))) (q (q (w 0x13244b787230e26 0x1c942658721083e 0xfda0efc731098a 0x215418f83af1292) (w 0x1bdc18883170efe 0x25bc20f8c9903be 0x1c9439087130e46 0x1ca426284cb0992)) (q (w 0x13dc464871d0e62 0x1c64395872d0bc6 0x47c39785bb0006 0x13ac67784e883bf) (w 0x170c46284d48753 0x109e4678b5487e7 0x111e2f1859f1435 0x13b222cce7b0639))))) (q (q (q (q (w 0x364423447d8876 0x12f65aa86ec88ff 0x11661968b5908b1 0x25422cacd630ff1) (w 0x1a0c22e45c78402 0x8de11b88788ba7 0x2b1a304c2f51149 0x177c6d84645832e)) (q (w 0xd745448d8a8bbf 0x3d46b846938992 0x10c6218880a8d67 0xa4c6d58db301ad) (w 0x1a2471380ef16ca 0x3540ec8b950c4a 0x1e4440c8a8b104a 0x1f7c3598e8e8d73))) (q (q (w 0x1ace3c88415083e 0x1acc35ec29901ad 0x10c438686b90f52 0x2064545882501aa) (w 0x1ace42886e88863 0x1ae60178029111d 0x1b2e3c88203103d 0x190c2ff8bed1465)) (q (w 0x7c40ec82c30f52 0x5f43c882210446 0x1d3c40c812705ca 0x38043df88270e5e) (w 0xcc45d642e58f22 0x21c68f89a706ba 0x9d615682748d9f 0x1c5603b81770e9d)))) (q (q (q (w 0x38c2738a2b12b5 0x21442408c6b1c16 0x170c40c8bcb074e 0x1e44406881f0dd2) (w 0x38e26285bb0606 0xaec172ce0505c9 0x18f432586bf01c6 0x38e2dd82e10586)) (q (w 0x1a4c34489730d9d 0x13245fe833708f6 0x120424387ef06ba 0x1cbc0fc85bb0f22) (w 0x1e441f98495103e 0x190c2ff87150442 0x38c3fe82e10586 0x9d2344c2bb0f22))) (q (q (w 0xa9c70c46938196 0x1aae2f086aa8d9f 0x4d439787830f7d 0x1c663c8880d0252) (w 0x207a38fc6cb05a9 0x214c1c884fb17d2 0x1c7c38c86cb0442 0x4d43df81250f22)) (q (w 0x1b2c26487ee8d97 0x1ea43678b168d97 0x34c06d80e70e1a 0xe4429d46cf8f22) (w 0x2ebc52b470d8442 0x7e436781cf08de 0x1f7c34488271032 0x13143fe81890996)))))) (q (q (q (q (q (w 0x1b2c3c882030f7e 0x3804111446f83e2 0x882237c79108de 0x207c3c8846f1c02) (w 0x80c07187be88df 0x2452071c79103e2 0x11bc3a746cb84c2 0xe740328e2a88df)) (q (w 0x1e44726842e8d9f 0x10be14c846f01aa 0x1d8c14781d714bd 0x1c660ec8b6483af) (w 0xd7419780870739 0x7644e58104865f 0x2c5dc808500ca 0x10c4413471f972a))) (q (q (w 0x8840f884318d12 0x380423780d50f22 0x1a263a78791026a 0x1e444068e01186d) (w 0x1efc70089ac8e4f 0x1e4439387ef0d12 0x10c43df4689903e 0x20c11089ad03e2)) (q (w 0x11bc06a87910dd2 0x10c640f8689024a 0x1ff21cfc39f109d 0x1a2623784311246) (w 0x1f7c6f18e8f103d 0x213a393c79108de 0x10cc40f832d029e 0x20343ef872713a6)))) (q (q (q (w 0x1c9e21887fd08de 0x1ace3c8846f0d65 0xb9621882e50ff9 0x17a417285550dd1) (w 0x10c43fe880d13ae 0xb96359846f1516 0x10c43fe8bcb0dd1 0x4d43a746b38f22)) (q (w 0x20ec38a82248dd3 0x3540ec8e0b0c96 0x1d3a38ac79108de 0x10bc325883b10ca) (w 0x1ba407187150f52 0x209c17086b30fde 0x10c43fe846f01aa 0xb9441287bf0e4e))) (q (q (w 0x10c43fe846f1246 0x38e23785e281ab 0x26b423780770895 0x2094217864b1076) (w 0x1ff43d480e30bd2 0x1a2441387270862 0x80c47880d50f22 0x206440f879101aa)) (q (w 0x38e1d8805281ab 0xee42b285a1138d 0xd54474870885cb 0x1c1c4e9814f0e16) (w 0xb2454943b98866 0x10c61138c92885f 0x1c2c3848e8f0049 0x11be5ca80248897))))) (q (q (q (q (w 0xee4261844b0e12 0xb8463b8b548773 0x1a2635c80248897 0x2b52359c1d90505) (w 0x2f1406a46b985da 0x133c1fa845e8dd3 0x120c24286568e0f 0x1c566ac87028907)) (q (w 0x352393caff01a9 0x131454b43b38766 0x23d43054729893a 0x1cbe06c83b88c17) (w 0x41a3a7c5091a39 0x159c06a4775893a 0x26bc2408dc88acf 0x1e2646180d48ef3))) (q (q (w 0x32da3c8c90d1085 0x3044354472f8e5e 0x1efe04186ea8f53 0x1fbe10187df8442) (w 0x2c9a3fecb1301a9 0x158c52186870b92 0x1ca2406c2451b72 0x113c2aa4729895e)) (q (w 0x376c6e285e90316 0xa404e481982fa 0x149c0f68122903f 0x6040ef48258696) (w 0x7fc0f081df916a 0x376c0c58dc508c2 0x2e8444244619032 0x64438a481998c6)))) (q (q (q (w 0x213e69c889c904f 0x92438c4cd1139 0x26ec012488583f2 0x1b440c286cc911f) (w 0x25c40fe8b608d9b 0x388c4f04895837e 0x215c33d86bb1c9e 0xb0242bc0d50482)) (q (w 0x318a44fc13505c2 0x15fc50d48a185da 0xa54027457f960e 0x1ec52e404f8456) (w 0x22ae49f80d480f7 0x35245ec4f71d05 0x8ec06a43c5878a 0x8f611e80d48477))) (q (q (w 0x3522bcc57901a9 0x158c06a457d8afa 0x15862b080d48ac7 0x3522b2c56501a9) (w 0x15342c544f789ee 0x16362a6858c8b17 0x13ca453c8a701a9 0x157406a44f38a9a)) (q (w 0x156e2ad80d48abb 0x352125c54d0495 0x3ac06a45758aea 0xeee1dd80d481d7) (w 0x3521dfc3bf01a9 0x15341e643c38786 0xf562a683d4879b 0x3521e5c3cb01a9))))))) (q (q (q (q (q (q (w 0x90406a43c98792 0x15de2bb80d48483 0x352122c24501a9 0x186c06a42438486) (w 0x230e4e480d48c37 0x27ba27dc54d09f5 0x215406a48c58a9a 0x233e53d80d490ab)) (q (w 0x352468c9f101a9 0x28e406a46c38d86 0x244658380d4921b 0x352489c54d15b9) (w 0x217c06a492f9616 0x1d5e3ab80d490bf 0x35249bc9fb01a9 0x2c2406a493f9486))) (q (q (w 0x258e2a68b3c92bb 0x3524b5c54d1675 0x2d9c06a47778eee 0x267656180d4931b) (w 0x3523bfc77f01a9 0x188c06a499f94e2 0x10fe2a6843e8c47 0x352350c6a101a9)) (q (w 0x15345a249af960a 0x55e0ab80d4937f 0x277237bc6f701a9 0x20e406a49c78a9a) (w 0x27262a68b109073 0x3523cac79501a9 0x15345ae46878d0e 0x276e54080d493af)))) (q (q (q (w 0x3524eecbbd01a9 0x181406a49e198be 0x27be63a80d48c0b 0x3524f8cc7b01a9) (w 0x2cfc06a48a5914a 0x27f658680d493f7 0x35222bc54d08ad 0x334c06a49ff99be)) (q (w 0x28de65980d49427 0x35251ccb8b01a9 0x2dfc06a4a3d95ee 0x297666280d49487) (w 0x352537cc8101a9 0x286406a4a719662 0xcf619e80d49433 0x352539cab101a9))) (q (q (w 0x2c3c06a4927924e 0x21e643c80d494f7 0x35253fcacb01a9 0x15345d1417182e2) (w 0x26864d080d49503 0x3524dbc9b701a9 0x305406a489b9136 0x7fe0ff80d49527)) (q (w 0x2d8254bcd2101a9 0x351406a4ab18a9a 0x2b1e6a380d49587 0x352564cd5101a9) (w 0x357406a4acb987a 0x2bae6aa80d495bb 0x3522b7c54d0add 0x148c06a4a1b9436))))) (q (q (q (q (w 0x2bde6b680d48a47 0x3522c4c54d0b11 0x15ec06a455f8abe 0xdc62a683708af7) (w 0x36aa505c54d1415 0x36d406a4afb8a9a 0x2c166d380d495ff 0xf42126c54d0499)) (q (w 0x36e406a43d18a9a 0x2c266f280d4960f 0x352445c88b01a9 0x21fc06a4b0b9bba) (w 0x2c366fb80d490ff 0x352587cde701a9 0x34a406a4b119862 0x2c7e6fc80d49627))) (q (q (w 0x352595c54d1655 0x27cc06a482b9056 0x2cc66a780d493e7 0x35259dce3101a9) (w 0x319406a4b3d99da 0x25364a680d4967f 0x3525a2ce6301a9 0x42406a447188e2)) (q (w 0x27b62a689ec8213 0x3525aecbc701a9 0x2e2406a41398272 0x2d8e72b80d496c3) (w 0x35227ec54d09f9 0x292c06a42b98572 0x1d862a687609497 0x3520f9c1f301a9)))) (q (q (q (w 0x20dc06a420b8416 0x2cb62a68b2c906f 0xf9a57cc54d15f1 0x17406a43e78a9a) (w 0x24a649480d480bb 0x352495c92b01a9 0x153425d4b659d02 0x299e53380d48977)) (q (w 0x35212ec25d01a9 0x2abc06a4b67999a 0xd8e1b180d4955f 0x39625b9cc0901a9) (w 0x33cc06a4b7f8a9a 0x185630a80d49713 0x352124c24901a9 0xca406a46098c12))) (q (q (w 0x2e2e66a80d48653 0x35211bc23701a9 0x2b0406a493b9276 0x13fe2a684fe9583) (w 0x2bba41ac54d1069 0x15341bd4aef8a9a 0x1ce03980d486f7 0x3525cbce8701a9)) (q (w 0x27e406a4ba19996 0x2e8e66c80d493f3 0x3525d6c54d1ce1 0x12ac06a40818102) (w 0x284650880d48957 0x3521a6c34d01a9 0xb9406a4447888e 0x252e4a580d485cb)))))) (q (q (q (q (q (w 0x352406c80d01a9 0x118406a4baf9a6a 0x15362a6889488c3 0x3522bfc57f01a9) (w 0x3a2c02340d5917a 0x139e27784e6808f 0x2c0038b4b1279 0x1a1c6f782d489df)) (q (w 0x134c64886948d0f 0x83413382d2912b 0x107c3f8420d837e 0x5440b742678fca) (w 0x301401241518d6e 0x283c1d889028d6f 0x1e8c0f0886e917b 0x1be40c2873a9207))) (q (q (w 0x240e36b89031763 0xd2618b83ed0691 0xfb638d81810e75 0x2fc25dbc17d0139) (w 0xde44378a2b1a76 0x2ef61f6817d0f46 0x18b45f884df1a75 0x2edc5de8094978b)) (q (w 0x2f144374bb782fa 0x2ef63d1817d07da 0x48a014c0290eb5 0x34ba5e2c17d003e) (w 0x2ef60be83ed177a 0x2ef43ad807f0ef9 0xfb45db8bc50186 0x5f43d18e5e80ff)))) (q (q (q (w 0x21ba5dbc86f062e 0x1e8c5db8bbd9456 0x2edc0388bbc976f 0x139a5dbc3ed0f46) (w 0x3340b28bbd97e2 0x207e0be881e82cb 0xb8409a8c3b08bd 0x286400e87970762)) (q (w 0x207c3ad80f115aa 0x12040b3849f0f3a 0x1eb45f888ad09ce 0x46c3d580691206) (w 0x5f43d183ed02ca 0x196c0f28b3282cf 0x2cc1f8816d04e2 0x5f408d83ed016e))) (q (q (w 0x207c2d6875a903f 0x59c25684e70116 0x21bc73a81650236 0x1e8c034806f0e76) (w 0x2edc03f83ed02fa 0x4fc01480948117 0x5cc059826905fa 0x39d4256897d02d6)) (q (w 0xfb4481817d0f46 0x1fc086808b10de 0x1e8c72f886e8053 0x22c014817d00ff) (w 0x334045807e8053 0x2edc0be80290236 0x7c273402987da 0x1e8c047886f1492))))) (q (q (q (q (w 0xa401e83ed02fa 0x22e13482b280ff 0x2cc3ad8db70ef9 0x5f404d84df023a) (w 0xec01b815d0116 0xa40be8e7500fe 0x1fe3d183ed0c5a 0x292406681111779)) (q (w 0x28ac273408b807a 0xf452480710126 0x5cc03f816a811f 0x1e8c524808b011e) (w 0xa401e83ed02fa 0x21ba014c6d710de 0x2ec4014c029098a 0x22e27b8a4a80ff))) (q (q (w 0x7c049c1970c55 0x2d52086c7a3098a 0x93a088c07f12b6 0x53a0aec0d31ae2) (w 0x13142058d750776 0x43608686d6829f 0x5c61f41658bd2 0x4d4423822d1c72)) (q (w 0x232434d87970bea 0xec42a984f1038a 0x69c00e879d0aae 0x2e543d686471d1e) (w 0x25e408685e70bd2 0x1e643ac883b11aa 0x7c39d807f0f46 0x1df43d384c50f4a)))) (q (q (q (w 0x654574811c82cf 0x256c4e4896d0186 0x23246f58b2d0526 0x19b43cb82031c9a) (w 0x17a45ca87ad0c8e 0x1e9400f807f0bce 0x1afc325877d0f4e 0x4420b3c10d02ce)) (q (w 0x44603f86f90e2e 0x192c44f89f70349 0x1e8430b883b0c7e 0x2f0c4ee41a780fe) (w 0x1dc06981c9023a 0x30c0d385f5108e 0x1e7409a8111032a 0x1d6c00e80a1069a))) (q (q (w 0x1df41ec87551d1e 0x7c3d387a509ee 0x131408685e70f5a 0x1e5c0b3873b00fe) (w 0x1e92088c1650f56 0x1e9c3be88c909ee 0x69e27b88c882cb 0x44408685e702c9)) (q (w 0x2b342ee410d82ce 0x1ec4504873c8223 0x7438e87b30f6a 0x7dc547416784ee) (w 0x8b617b86aa83ef 0x2c821a6c51f1299 0x12cc6e543d98676 0x60405443ed8316)))))))) (q (q (q (q (q (q (q (w 0xec44a4809089bf 0x18ae3ba89e68b5b 0x18b63d1882b0f49 0x12943168ac10f49) (w 0x29ba250c7a30942 0x26bc3938b07016a 0x2e142178a0c894b 0x10ec4e988550936)) (q (w 0x267c39383c50996 0x1d6c52d87a6885f 0x132c5068b4b13de 0x12943938245078a) (w 0x26436b462d8f46 0x34c03b8413004e 0x1cec03f817502ee 0x1054269868b1076))) (q (q (w 0x1e541ba837d13de 0x4940a18147097e 0x132c03f88550c5a 0x13343d184a5078a) (w 0x1e9204cc9370902 0x245c19e832b0a32 0x273c217879f0132 0x132c0a3879513de)) (q (w 0x2663d184a5078a 0x18b442a84a10f4d 0x26604c83c5126e 0x1e5419ec01f13dd) (w 0x129404c8479028e 0x2661e284cb0f46 0x27e21bec12514ad 0xcf43ad80b3003e)))) (q (q (q (w 0x132c43f847900c6 0x34c3cd433d878a 0x1a5430e846d14de 0x1e8c0a9879f09a6) (w 0xcf4240841500fe 0x5dc39d442f80ee 0x1dc21788c3024a 0x187441884cb0146)) (q (w 0x54c3cf84d30d2a 0x120420a807f0f46 0x2cbc39d442f867a 0x13e43cf8c73024a) (w 0x1fc31189e513be 0x120404c83c50f46 0x10bc4fc80d3067a 0x64c36b40998996))) (q (q (w 0xf361ee83cc867b 0x10be5ab89831a81 0x13ca236c8cd1d21 0x26a43ff44a18406) (w 0x14662108786897f 0x1fea316c2970e15 0x2e62323c82307e6 0x2312250cab90942)) (q (w 0x3902355c3130a3e 0x1afc2254717891e 0x12745fc444b8ca6 0x44440a46bf899a) (w 0xc5416d82e105be 0x2012088c5070a12 0x330a18ac0251182 0x1df60e181bd0382))))) (q (q (q (q (w 0xc5628285030629 0x4d449c822b0eed 0x140c4d187b90222 0x1fa4283831b0a12) (w 0x70c0e0876501ce 0x1e8c5ce8809037a 0x141428a81c7062a 0xc5440286290a06)) (q (w 0xc6e5ac87d88223 0x2022088c1110e91 0xc6618c850309b2 0xbea088c1110d7e) (w 0x36f452f45098952 0x24ac10c89608c53 0x330a10cc3150386 0x6f428181c31182))) (q (q (w 0xf4a35fc5050382 0x142447f43d38532 0x14260e081c31242 0x1e8a3cac1111b75) (w 0x4443fb86bf07a6 0x14242f288110f2a 0x224c07d8aee8a13 0x1426284831a81f7)) (q (w 0x204218ac3150f45 0x4443fb83d31516 0x44435f87a31b76 0x39c18a46bf8636) (w 0x12046dd8ba91b92 0xec435f85e111fe 0x70c28487e90636 0x1ee408881c1037a)))) (q (q (q (w 0x1d22088c0250432 0x1d941d888fb01ce 0x8ac18c87e916b2 0xc7c01288c10f46) (w 0x140c28a8513038e 0x6f408887b90a0a 0x8643be81c30382 0x140c4d188088223)) (q (w 0x44601281110a0e 0x25543b641bd83c2 0x22740e1c07d0383 0xae41e883d483c3) (w 0x1b44628874c8433 0x152407f4315948e 0xc5605b83150633 0x7fa18cc0b70631))) (q (q (w 0xc6e05b84c907aa 0xc5405b8c471285 0xe1218ac0250636 0x1f4012831b8f26) (w 0x198420484cb0da2 0x2dc18a84031c1a 0x1f44418396862b 0x1e140d5821c8a07)) (q (w 0x100c70680b7010a 0x5ac6e24505804a 0x14141ce450782fa 0x4d471e45058996) (w 0x1e4c58d4509908e 0x9405b84031c1a 0x87404446bf8a0a 0x1afc02f87850356)))))) (q (q (q (q (q (w 0x14142018e0d016e 0x383458d80248113 0x2dc5d580b70806 0xa1410f46bf8112) (w 0x19435f808900fa 0x205a10fc5050d7e 0xd84044807d1d36 0x87c684850500ca)) (q (w 0x22605b84031c1a 0x3cc335421f8632 0x6ba10fc0b7043e 0x2dc10f851d0a92) (w 0x154283421f8f0a 0x18c0b5405580b6 0x13e411b428580b2 0x7dc58a871f195a))) (q (q (w 0x940428ce9151e 0xf541e789750222 0x87c2628089016e 0xa1c27c88788633) (w 0x21418c83968a0b 0x89218cc21f004a 0xd8403289510a0a 0x87c01280850632)) (q (w 0x22605b808907aa 0x9410f8065151d 0x22610f80891d3a 0x3a72112c1110a05) (w 0x87c04484c906be 0xff403b886c8113 0xd7c18f83af15e2 0x87e088846b002a)))) (q (q (q (w 0xce419f8d2f1139 0x5f408b8acf093e 0x134408884c9043e 0x132410c835f0992) (w 0x102405b831501a6 0x64c70141178112 0xc666f78024843f 0x49410f8a9b13e6)) (q (w 0x171c012433982ea 0x664273446b802a 0x18474d44d1874e 0x187419c8461043e) (w 0x11ac03e83fd0cf6 0x2f4418f83af00fa 0xc4c19a83d507c6 0x1bdc3734061879e))) (q (q (w 0x5f4230828511d6 0x15c4a8421f8222 0x1dc012819502d6 0x5d40bc8a9b024a) (w 0x86400a821f1912 0xf545e883af098a 0x8661e783e3062e 0x250a10fc69f0049)) (q (w 0x25d410f80250726 0xcd403082190626 0x34c08b83cf0626 0xc407f831f062a) (w 0x1860448409016e 0x10240d983d51661 0xc403081b7036a 0x45e08880b70112))))) (q (q (q (q (w 0x297c52a80771d35 0x6cc0d58697189e 0x13240db81b51196 0x342210cc76d0312) (w 0x8661d782190556 0x147c1f089df1a15 0x39e411785e916fa 0x45c10c84c9190a)) (q (w 0x102401880ff00c2 0x34c05b83150112 0x30e433541178222 0x1e140d981af022e) (w 0x2dc044803100c2 0x4140178c608063 0x20a2017c031016e 0x22641fc40319b1e))) (q (q (w 0x6dc49e8cc280c3 0x376a044c1b3036a 0xc7208bc17d050a 0x8941ab8059012e) (w 0x166088888300fa 0x22203ec5e71b45 0x31840178403016e 0x21418d40898f0a)) (q (w 0x132c2048089004a 0xa4c145402f805e 0x101421b88328113 0x159204bc1110996) (w 0x35a40b74219964e 0x44418e406d80da 0x87e08888ea82df 0x23b2112c11111cd)))) (q (q (q (w 0x444433422f8222 0xc560888916850b 0x274a18dc1110819 0x444118431d8222) (w 0xcd608888328463 0x244219cc1111529 0x44400743578222 0x36088800c801f)) (q (w 0x2d2a004c1110011 0x44455243d58222 0x101608888308807 0x2d42206c1111685) (w 0x4443bf446b8222 0x14160888a4c8a07 0x22fa283c11115e9 0x44457645c78222))) (q (q (w 0x1afe0888af08d3f 0x26ca38fc1110e6d 0x44453447378222 0xffe08883fe8e93) (w 0x2f023bec11111c9 0x4444f1477f8222 0x1e560888c7c8f27 0x37a3cdc1111929)) (q (w 0x4444ea40df8222 0x1ec60888d108f47 0x32b23dcc111143d 0x44468647d98222) (w 0x1fde0888afe8fd3 0x339a357c1110d5d 0x44468948058222 0x20460888b109013))))))) (q (q (q (q (q (q (w 0x20aa40ac1111a2d 0x4444ef481f8222 0x20c60888a489057 0x3852419c11116f5) (w 0x44462648558222 0x21b60888b3090cf 0x1e0a437c111167d 0x44405147838222)) (q (w 0x187e088861e8147 0x4e2441c1111105 0x44463c41398222 0x22b60888e769133) (w 0xf9a45fc11118cd 0x44420343e78222 0x23060888b48880f 0x3a22462c1111451))) (q (q (w 0x44461b48cd8222 0x1916088864491cb 0x2b02473c1111715 0x44468548eb8222) (w 0xea608883a891db 0x177a255c1110955 0x44456d45df8222 0x11e088804691f7)) (q (w 0x1ca22bfc1110afd 0x44427747298222 0x23fe0888d1889df 0x23a1a4c1110691) (w 0x444049408f8222 0x53e088814e8127 0x1292481c1111bb1 0x4440a944a58222)))) (q (q (q (w 0x4460888c3482a7 0x39c01f883d1465 0xb6c2df403f8302 0x232455c8deb156a) (w 0x1d342b585bb0406 0x16fe36280250e96 0x19b639e86c50cd9 0x123c389856b0b7e)) (q (w 0x19841e8866c8b7f 0x311c1ce89cb0662 0x1d0c620835d066e 0x1d34240856b0b7e) (w 0x389a1e8c0250e96 0x16445e78a8506f6 0x93c48d45bf8526 0x3032336c6f10e82))) (q (q (w 0x2ab2362c48116be 0x29aa488c7c501ce 0x35c248bc3090616 0xf5448dc9e5005e) (w 0x394415e8a6287ab 0x5b215ec297199e 0x26c2490c40d027a 0x3a52495c3090616)) (q (w 0x2cba49cc309060e 0x24e439f493d81a6 0x25262bb816e9273 0x246a4a6c9110e7d) (w 0xc1428049558876 0xd0431145018612 0x188e1e2835d0e6e 0x1b6a39bc6831271))))) (q (q (q (q (w 0x2a2c46446db8106 0x214c45f8c3892c3 0x80c0b88a7117ae 0x24424bec4f7034e) (w 0x1f1c51a8939128e 0x1cfc4a58c73016a 0x2e643aa86491276 0x1e043e587cd09ee)) (q (w 0x19d44a289389297 0xf241e589110f8e 0x1d54324873f1296 0x1f2c3c084f71732) (w 0x24ae353892b0f9a 0x1f1448889471c71 0x514087873f0f8e 0x89c4b68125060e))) (q (q (w 0x9dc3e5897d0ab2 0x1f34184830b0d4e 0x24463c0892b0f5e 0x2ae44888a8f0c91) (w 0x1f3449587af0406 0x1f1a488c7810f96 0x4943248463028e 0x80c4b6892b9572)) (q (w 0x1f2c3e68309060e 0x251e3c089110d06 0x1f34101892b1569 0xc2418389471656) (w 0x1a0c3e5878104ee 0x2ed43c043079222 0x269c49c87c69257 0x251e3e680870662)))) (q (q (q (w 0x1f344a3892b0c91 0x1f2c3c083070f5e 0x2532183c9110d06 0x11fa495c91114f2) (w 0x1f243d7873f030e 0x20244c286fd0f8e 0x272c2e38097134e 0x2c48885ff0f02)) (q (w 0x24ac087832d1236 0xe7c18e447f8f96 0x1e0436d847e873f 0x1dc459873e88ff) (w 0x110c73d87c90dfa 0x13cc28584ef0876 0x132c48d832d08fe 0x17fc3e583071256))) (q (q (w 0x12944a643079222 0x1a0c53c89390f8e 0x25f43d784f71222 0x9dc3c087cb060e) (w 0x13dc3e643078f9a 0x1ca4272443b8c1a 0x327c4f0447f898a 0x13be4cf8776894b)) (q (w 0x183236dcdeb05fd 0x10ec3c0472989ee 0x164418387990f96 0x27641c782228877) (w 0x2a4c0ec8e3314e6 0x1e043e6859189ee 0x1f3c18387990f96 0x2c5c3c0443b8876)))))) (q (q (q (q (q (w 0x10843e786fd0556 0x2ab41fb850101a6 0x1e6418483050f8a 0xb7c6ad4305860e) (w 0x5d40928c7287ef 0x23a2280c0d3005e 0x36ba37ec91b080a 0xa4c58b47c5966a)) (q (w 0x10547468d6f0b36 0x2c94196891b0996 0x35bc5bc480983b2 0x2dac4048e8d0f9e) (w 0x2c94196891b0996 0x25e453c86b1060a 0xc2c11385590d4e 0x7643e4843b0612))) (q (q (w 0xc1c3cc87cb0f02 0x2d1c0bc43098f9a 0x2ee4324430b8c3a 0x19ec1828be101f2) (w 0xc2448a80d30616 0x7643e4873f0312 0x1f2c3c083070f32 0xc260ec8932860b)) (q (w 0xcb448d84330669 0x1cdc3534335898a 0x361a2acc43b122e 0x1cde279824d849a) (w 0x1f1a39fc9410609 0x2e43d78c730ab2 0x192448a8719017a 0x2e54556862501a6)))) (q (q (q (w 0x1f343e5880903b2 0x1a9c4bc8a790d62 0x179c3e787d1122e 0xc1c3cc873f0bd2) (w 0xc163c083050876 0x1ba4183c1db0049 0x3a4c3aa8ab68877 0x2c7437484cb1082)) (q (w 0xe6a2acc43b09ee 0x1ddc2e285330436 0x149c1a183110626 0x217c0f485e10bd2) (w 0x10ec27b8b1d0dd2 0x156626285e30ab2 0x2a64281831306ad 0x15842b3874f0a7e))) (q (q (w 0x1ba442f81e909ee 0x2a6428146499156 0x158a39fc4c50626 0x147c2f182870b8a) (w 0x1cfc1e7816f0822 0x22ac5a788eb0c92 0x156442f86e909ee 0x1bda143c00b098a)) (q (w 0x29cc53d85270622 0x13dc143806513b2 0x1564374885f03d2 0x6fc4918604850f) (w 0x28440d482090486 0x10ec27b850b156e 0x1314374855903b2 0x8262628a99050e))))) (q (q (q (q (w 0xf3e49f82430351 0x53c3bb85c50bc5 0x8244558b4f11d6 0x131414383cf1532) (w 0x13dc374843b0ab2 0x2d3c192816e829f 0x6a2104c14f09ee 0x6e461c803306c2)) (q (w 0x22ac143c4f70a96 0x13dc0a78b4f1342 0x6e4609443b95ae 0x90c1c7854b0442) (w 0x2d3c4d088ab0876 0x82449f8313029e 0x8263348ad709ee 0x53c192835502dd))) (q (q (w 0x4441eb443b92ba 0x8f460b8cdb0fb2 0x233c03e85e90486 0xe3c198838309ca) (w 0x267c49f8937098a 0x2574032843b0626 0x446104814f09ee 0x14b433483170ded)) (q (w 0x9221dc2090222 0x1314203821b8436 0x10ec10481110a5a 0x6ec290858e880f) (w 0x13944378c3889cb 0xcb420387770a2a 0x19a408882130876 0x44627b814f0412)))) (q (q (q (w 0x20420a7c2ed1845 0xaa43b042099142 0x74400442138a42 0x744252802483a3) (w 0x34c04641d193e2 0x6a449881850112 0x2c1443c8c5d0dea 0x4ec0928deb0cc2)) (q (w 0x744120813f0286 0x182416d82ed05e2 0x16140b74089914a 0xd746e18a8883a3) (w 0x1e540d5440789b2 0x522103c20703fa 0x5ba0a4c47b066e 0x10ee29e852b125e))) (q (q (w 0x230a26cc3c90355 0x191436644e586ba 0x31a28acdcb0316 0x1dc3c840c7877a) (w 0x1e4a1dec221038e 0x13dc06a870d03f2 0x6e4698452d9526 0x366c50e8a9a8ab3)) (q (w 0x28740ba458f8576 0x182654980248b8b 0x2b4a324c7ed0fd6 0x13146e546f7819e) (w 0x88c23a81e08e7f 0x48405584c5004a 0x186c2dc81ef0246 0xabc0be81b90bc2))))))))) (q (q (q (q (q (q (q (q (w 0x220c04e41218e7e 0x5f444e803b0106 0x484224844f004a 0x222c5c941218e7e) (w 0x321a0f0c2db1002 0x316a0f7c1cf1c3e 0x220c548846b06e6 0xdce22884490106)) (q (w 0x7be01281ef102d 0x79c0e683730dc9 0x178461082230b72 0x940f78a93055e) (w 0x31c436d8b9683cf 0xdce0dc81bb17d2 0x7fc3dd86151039 0x2a4c32483730dc2))) (q (q (w 0x214043807703de 0x940f3839104d6 0x175428382fa83cf 0x24cc59e852b0bae) (w 0x2bdc2248451043a 0x17840f38b890aea 0x132c15781b90376 0x131401281ef1526)) (q (w 0x34c147824e83cf 0x148c5bb8a3683df 0x11541f28402855f 0x17845c48c3307b2) (w 0x79c26282af03ca 0x267c59e42af8996 0xabc27c42fb8996 0xabe2f08b8905f6)))) (q (q (q (w 0x14ac1898bcd0ead 0xf7417d82af13ea 0x1d5a1b9c5e11712 0x14ac1b98af7043a) (w 0xbec18983dd13ea 0x131461982af11d6 0x17845c484cb03ce 0x93c42381fe86e7)) (q (w 0xb6c4c5883b0f76 0x2f345f5852b0bae 0x28dc14982a9004a 0x23ac1b98455068e) (w 0x15d461982fb055e 0x192426585e11712 0xabe26281e70242 0x1eec00f886503fd))) (q (q (w 0xdce265883b003a 0xdcc1eccbeb0049 0x30cc47581210c92 0xf9626581e7098a) (w 0xfea201c4cb09dd 0xc7c483801d049e 0x79c1f284f90a36 0x7940f684cb082a)) (q (w 0x134a0f2c5a70806 0x79434587fb1a86 0x48426282af082a 0xf9626b880083db) (w 0x15b45aa83d90f69 0x1314090864907ca 0x1eb21ecc293055e 0xf640f643e58ada))))) (q (q (q (q (w 0x10540f2864b0d16 0x7b62b485bc83cb 0x339427c893306e5 0x100c2d9852103d2) (w 0x1a2c346891d03da 0x10542f084870ada 0x7b6324812103ca 0x15dc22a833b1be9)) (q (w 0x1fe419dc5210b66 0x13140f285e103da 0xcea0f6c4cb03ce 0x13140f284cb0bc2) (w 0xabc0f6881d03ce 0x3fc725828e83cb 0x132c0f382a90486 0xa2a0f6c1e50a92))) (q (q (w 0x79415481ed1c96 0x7b6723802483cb 0x9440e8a931045 0x121c430856c851f) (w 0x1fec54987f88677 0xa3c19d8373804a 0x11d617083f287b3 0xf641b984871afa)) (q (w 0x280c2b484cb051e 0x69c411428f8bc2 0xa3c1b9c025103a 0x79c26282af03ca) (w 0xcea1ecc6490242 0x178450185690842 0x9219dc4cb003a 0x1c2c0d3c709034e)))) (q (q (q (w 0x7940f6828f0676 0x4840f384c5055e 0x87219dc64907b2 0x17845f582030c36) (w 0xcec01287fb0372 0x131415781e5051e 0x486324812103ce 0xa64400803101ad)) (q (w 0x7963df82228063 0x1dc18f8c210a35 0x1874483884307f6 0x39c0e786950d16) (w 0x79c2b6803083cf 0x7420f87a703fe 0x1d4a018c1210996 0x3e470941e78312))) (q (q (w 0x2fa41c889ac81f3 0xa3e0c28752843b 0xf141b181030639 0xabe67f85628207) (w 0x132c0b788eb16e9 0x103c59484d88677 0x16a40ab43638996 0x1ba40ee85030b46)) (q (w 0x2ca4199832910be 0x55e27b84cb000a 0xcec29e835512b9 0xd5a194c4f7125e) (w 0x13dc00583c91742 0xcec1dd840e8667 0x9219dc4cb11d6 0xccc0d583bb840a)))))) (q (q (q (q (q (w 0x13dc19d8b4f02ae 0xcec1dd8b4e8667 0xf2422343bb89ee 0xccc1dd81ab06c6) (w 0xcec5a781570996 0x34ca0abc32909ee 0x2844468813b09ee 0xca60798b0d16c2)) (q (w 0x13e41a3877f0a81 0x28dc49388b711ce 0x17942ba825d1496 0x15fc2be8a1a8667) (w 0xd1e17087a88677 0x21b21b1c5e10a59 0x132c58782ed05e2 0x2d8463489fe8777))) (q (q (w 0xb6c17085690f7a 0x1a2c46a85c30b7a 0x1354243868d123a 0xf6624384cd104e) (w 0x132c223c5950fb5 0x7a414144d9899a 0x9620f4c2a916da 0x33c44214235846a)) (q (w 0x114e22989ca89df 0x15ba281c32d0a15 0x472291c91b0886 0x10f40ca8ddf03d6) (w 0x19f42b241eb8186 0xc6e191831a8a5b 0xa5c06c81851325 0x354c46d83f68aff)))) (q (q (q (w 0x16562f086aa87ef 0x168e3c781110f19 0x134a226c44d1061 0xd5440b45a99c22) (w 0x210a1ccc3990b8e 0x26a2dec991107a 0x186e1d3809d011e 0x1b8a1d4c44d0751)) (q (w 0xea427684e9095a 0x137470b4195832a 0x113626286628753 0x71c18f84f30a39) (w 0x331c1fe8e4d102e 0x20ec2fe89010c96 0x84420744ad8c32 0x187c25784ea8423))) (q (q (w 0x103a257c4c50bce 0xf246f644dd81e2 0x17e618285f889d7 0x197a30fc3050cad) (w 0xc142f64649860a 0xc36182830c8bdb 0x30232bc30513d5 0xc1409b40c1860a)) (q (w 0x4e1828012826f 0x1e232fc3050fa5 0xc142414079860a 0xc1618288e28907) (w 0x2882044c08913e5 0xaec00a46638986 0x189e31380148cfb 0x320a238c4cb08e1))))) (q (q (q (q (w 0x131c4fc46ab8992 0x1b6e2658b64898f 0x11a322c4c30c89 0x132c19740478982) (w 0x13062f08968865f 0x2c2a39fc4c511d9 0x132c565474f8996 0x5fe0bf8cbc8eaf)) (q (w 0x355a175cc9905d5 0x2be451a45e58bca 0xd7c35f47619236 0x62a1afc5ab14ea) (w 0x5f46ed8dc5119a 0x39c6448a9c8eff 0x1d3407387a68f03 0x1e5631b88428f27))) (q (q (w 0xd7c2648bff1aed 0x132419b835f035e 0x1e661558762866f 0x11e20f3c1e71001) (w 0xe9c37647a9878a 0x10f445a883109ce 0x1d4c0be828f0e22 0x1ebe3a989e90622)) (q (w 0x2c40b7832b11c1 0x13d4470432b819a 0x301c08d816f004e 0x79a195c40f0656) (w 0xcac47744c38986 0x22d40c488010126 0x1c44142875302fa 0x1bb43d784c3051e)))) (q (q (q (w 0xa9455183868657 0x13ea261c98d0d86 0x8143aa808512a2 0xa3408480248d87) (w 0xca23d7c0890482 0x2d8458781431612 0x1dec0fe820f09f2 0xaac15182a70c0a)) (q (w 0x118438880890f5e 0x920fec241030a 0x1dc494420f935a 0xd9409283299376) (w 0x25b404484a505b6 0x904012820305a2 0x22641182930f86 0x9044f888370519))) (q (q (w 0x36c0c1873286cb 0xaa43888d5f0776 0x1fcc15d80890556 0x132c2a487e30992) (w 0x1744a088010572 0xeec5b18a6080bb 0x4240178c8b1af2 0xa341b288230396)) (q (w 0x17426489fb13e2 0x17612080250572 0x1d4a044c2010049 0x7f43a9405d80ba) (w 0xec4657405d80ba 0x1ccc3f9896f0252 0x16642a8827a8213 0x16540e841fd8532))))))) (q (q (q (q (q (q (w 0x178423582ad0b6a 0x8065f7802483a3 0xd9606985c70029 0x134a252c04b0345) (w 0x241c34883f917ee 0x97a2a8c64b0ca2 0xd7419b4187830e 0xec41d6425f9512)) (q (w 0xeb627884f71a82 0x174a2cac4f71479 0x350460f86a7099e 0x12441d8851d09e2) (w 0x37341a780d301ea 0x269c1ce80350456 0xcc401b81db00fe 0x13340c887150a92))) (q (q (w 0x9469c873d183a 0x1c1c187403590e2 0x35043538a790d06 0x4944d284f1075a) (w 0x3734033849100fe 0xd8418f832d12a2 0x3a34102806906be 0x34e439e80350cc2)) (q (w 0x21c4012818f183a 0xd64388bab0312 0x19e03782f902e5 0x63e16188d91c81) (w 0x341a0c8ce330049 0x176c606430f840a 0x36452943ad8902 0x176e41d8174899b)))) (q (q (q (w 0xb12328c6cb162d 0x2642365c62f1356 0xb12383c9bd1172 0x18e4321862f196a) (w 0x178445b88f08ef7 0x13602680788f5f 0x84c53682a903a5 0x7a42a141d38bc2)) (q (w 0x3340b742138bc2 0x8f42bc85648a87 0x9b413085648f8f 0x9b620486e884c3) (w 0x6ca08fc11f0e65 0xdb434f8a0b04ca 0xa140388095013e 0x27e01d84cb0882))) (q (q (w 0x132c0688be3081d 0xdb60418d9484cb 0x246a204c1c704fd 0x166204bc5c7012e) (w 0x6b43024599882a 0xe241c0469f835e 0xde404a4381871e 0x397418e409d813a)) (q (w 0xe402147c98d9a 0x1f2e0aa87f88073 0x376c44e80371cb9 0x22040be843d050a) (w 0x372c3e488808f9b 0xe43e6818b02fa 0x1b3421c831d00e2 0x22043e68dcb0316))))) (q (q (q (q (w 0x20c4274403982fa 0x22746e2843d11de 0x9c0be84cb0d9a 0x8e01c83450046) (w 0x8c01b83a71b95 0x308401240238072 0xe9c36640278686 0x33437143458072)) (q (w 0x10f407a811b0072 0x994011817d068a 0x5f41a280f5087a 0x5ba132c023000e) (w 0x3340168327013a 0x372c01180f50236 0x5f444e84cb1bb6 0x804004402d84ca))) (q (q (w 0x44c033817304d2 0xde42028ddb02fa 0xe444e85eb050a 0x9946e5802d0886) (w 0x24100889c80cf 0x46406585eb05f2 0x266e58ddb02fa 0x162c2ad850b0f95)) (q (w 0x46406580090bba 0x8c0be840100ce 0xddc20280f51bb6 0xe421b85eb050a) (w 0x9946e5802d0886 0x243af809c8013 0x2274011817d0996 0x9946e5802d050a)))) (q (q (q (w 0x11da004c4cb0bc6 0x8e26583c7027a 0x132c0118bfb0381 0x1ea011cddb0012) (w 0x7040be80250d4a 0x372c01e8ddb0012 0x504011840d113a 0xb66ed80090382)) (q (w 0x30c2068285180d 0x8c253802d01e2 0x8e44e8ddb1b96 0xf1c09e862b0655) (w 0x372c265800b01e2 0xf404a402d9bb6 0xd6c066803982de 0x12a4034811700be))) (q (q (w 0x5f401681e70382 0x22746ed8dcb0012 0x349c01c402d8046 0x5f4034805f06b6) (w 0xe644e8ddb1b96 0x129c206803d1205 0x5b4131821480cf 0x30c1e38ded00ce)) (q (w 0x240be80390382 0x16ec44e8ddb1b96 0x50409e81c08073 0x376c011802d0072) (w 0xe9c27340238012 0x441dc843d005b 0x240be8661030a 0xe9c5034039893e)))))) (q (q (q (q (q (w 0x139c62c806500be 0x127c0be8141087a 0x253a032c0230072 0x1a40b580cf07c6) (w 0xe40a080650d9a 0xe6011817d093e 0xe41af815f0cc1 0x10f426e40398012)) (q (w 0x1961e384cb0316 0x19424f813d020d 0x8e0118039078e 0x1d4a01cc4151235) (w 0x7ac60d4065916a 0x240be80f11bbe 0x246c3e54067887a 0x372c44e83a1050a))) (q (q (w 0x10f448d86e4813b 0x27604e83a70d9a 0x259c191802f0815 0x10f42738831019f) (w 0x132c366889d1b8a 0x132c06740f582fa 0x44e0c0811e819f 0x33c054883103bd)) (q (w 0x3d40be84e7037a 0x92054c7cb013a 0x5bc038817d1c3a 0x27407a8441086e) (w 0x2a6054843d1bb6 0x10c0dd81b905f9 0x12c4038806b02a2 0x33c41840438622)))) (q (q (q (w 0x10c18e84e700d7 0x2a46e5818b095e 0x8c0be84cb01ea 0x17a423e40a9813a) (w 0x2a40be87cb0996 0xdbc37e40a9813a 0x132c05484f502de 0x45e2208c0681eb)) (q (w 0x3d4038810f02d5 0x3c40be811702de 0x30c26580a909ea 0x21ec6148dde81eb) (w 0x3d444e843d03d6 0x3d6078800902fa 0x258c00184df09cd 0x376c2308545087a))) (q (q (w 0x5f426580f101ea 0x3d6054809d0046 0x70a054c91b0151 0x10f444e800901ea) (w 0x704034809b0152 0x2a421e8ddb113a 0x274004817d01ea 0x2a4021831c81eb)) (q (w 0x372c0c586cd095e 0x132c011809d01ea 0x30c275402382fa 0x240e088a70276) (w 0x10e6ed8dcb0046 0x9204ec96d0049 0x2274021813f00f6 0x5a203dcddb0046))))) (q (q (q (q (w 0x10a054c0cb05da 0x25207ac0230112 0xc8c0b740958076 0x1b40668059022f) (w 0x25400682f102d2 0x2a407a807b00be 0x5f4021813f00d2 0x22746ed8dcb0046)) (q (w 0x226412582d68087 0x27440e0813f03f6 0x6fc0dc806f05e2 0x372c011800902fa) (w 0x166021889d1bb6 0x376c44e817d013d 0x4fc00580431b96 0x376c0118059001a))) (q (q (w 0x2c596804280bf 0x10e0118ddb027e 0x3402180f716dd 0x5f46e5889d00b2) (w 0x376c09f80a900be 0x1a940be80231b96 0x4fc054800d0076 0x376c6e5802302fa)) (q (w 0x2152006c059113a 0x2a40b5800f0076 0x70409d80f10186 0x8c004817d001a) (w 0x16444e8ddb1b96 0x3c11c80c6801b 0x30c603803b02de 0xa14481813b01e2)))) (q (q (q (w 0x3403480710382 0x372c6ed889d00b2 0x36011800902fa 0x1c40478903036d) (w 0xee006800902fa 0xbb401d89d1036d 0xee011800902fa 0x6dc07882390421)) (q (w 0x5f4265803b037a 0x3421e80230012 0xa4401e88308077 0x2f405884e70236) (w 0x3c420783a70176 0x132c0de802302fa 0x1f4653403d887a 0x6d4330815f0126))) (q (q (w 0x10f400484cb007a 0x6ca01dc03b001a 0x34004803b007a 0x13b461488ee8077) (w 0x3c40338ddf03d6 0x10f401d8dc50022 0x34004817d0996 0x2c456986ae8077)) (q (w 0xea201ec4cb081e 0x102c2738831067e 0x3384169803d016e 0x19140be80230276) (w 0xec0c586cd001a 0xec36683a70996 0x614330403d801a 0x2ac0c28c0e8087)))))))) (q (q (q (q (q (q (q (w 0xf418e8ad30162 0x2402180230276 0x1b34006818b0772 0x1ac01640098076) (w 0xb6006843d02fa 0x1540b58057140d 0xe9c37186cd019a 0xee0be883109ce)) (q (w 0x371408f84df09a1 0x33c01d84610316 0x342f485bb0012 0x62c37b86cc8077) (w 0x10f421984db063a 0x24006817d0076 0x28ec1d38dc48077 0x8c265803b027e))) (q (q (w 0x3712004c009001a 0x14540ca843d0aaa 0x8e006817d0996 0xa3c1dc802d0dd9) (w 0x8c00485e700ca 0x34e40124009801a 0x8e0db869e801b 0x132c20883ff0825)) (q (w 0x25dc19889c2805b 0x197c26b4005800a 0x228c06b403b8926 0x10e115827e807b) (w 0x1c443f180db0211 0x19440ae40558ea6 0x21342da405781a6 0x178400e8015054a)))) (q (q (q (w 0x27646bd40598996 0x11742a9834f09e2 0x132c37f87010762 0x1354345897911aa) (w 0xfb4264805f8e06 0x15d40dc85830902 0x1962b484cb1212 0x12243778b69174d)) (q (w 0x1c0c2f0870100be 0x15d40dc86ff0b06 0x1c542b484cb1212 0x1c0c6af84c900ca) (w 0x219437840658996 0x1bfc5a686a90c3a 0x2ad46bd40678996 0x93c6578125004a))) (q (q (w 0xec40338d7d0de2 0x1c0c26586ff0e02 0x1c5403340698df2 0x4a46bf40678e02) (w 0x1bc412782f5195e 0x19c6be871500d2 0x242410986f90e06 0x1bfc38083b1082a)) (q (w 0x219433640678996 0x132c5a686a90c3a 0x941018d7a80d3 0x1a46be82f51562) (w 0x19c24484cf0dde 0x1be437f87030e02 0x105426589090426 0x160c0328ca50992))))) (q (q (q (q (w 0x357c48485690aea 0x371a032c7030996 0x1c0438186f114fa 0x1ebc65240678e2a) (w 0x111c1018bc90562 0x19c6be80251af6 0x280c2da87031abe 0x10542f0890900ca)) (q (w 0x132c37f87010762 0x293c5c18ca480d3 0x1a2035c5e11406 0x19403584810992) (w 0x132c48487031abe 0x9e451c4069882a 0x292c2658819130e 0xa0460085d680db))) (q (q (w 0x2343c482db152e 0x19c09a83af07ea 0x120414986ff0de2 0x1c54501806d0df6) (w 0x1a45258ca10e02 0x16d43818d5f00d6 0x132c48485e100ca 0x89c3c44071882a)) (q (w 0x19c09a83af14a6 0x120414986f1049e 0x280c035806d0df6 0x1a438a85e10b6a) (w 0x24243818d5f00ca 0x1be438084150996 0x2abc27c406780e2 0x1e24130851f0e3e)))) (q (q (q (w 0x19c2328467062a 0x280c03580691496 0x357c03285b10b6a 0x132c48484150bc2) (w 0x34c43a40658e06 0x371c1708dc90d06 0x13046c24067826a 0x235434588d680d3)) (q (w 0x32945df812508be 0x17842da8a03054a 0x1c5438087030dfe 0x1ae265854900d2) (w 0x329440a8c19177d 0xaa433c828280e3 0xc4c03881d316da 0x2374377884d0b1a))) (q (q (w 0x35f4034806b0ad2 0x17842a4871500ce 0x121c2dd8909082a 0x1bfc1d880650e06) (w 0x19e26586f10e02 0x16d450189870561 0x132c48484150bc2 0x2c042b4805e80d7)) (q (w 0x37246be812500d6 0xec465781290dde 0x19438184870dfe 0x1c042658067049e) (w 0x365c0cf405f8de2 0x35ec2a58d01004a 0x16341f583ef062e 0x4a4377806b1602)))))) (q (q (q (q (q (w 0x35f42dd8caf024a 0x194243824f1b92 0x1bc438086ff0762 0x6e403384cb0e06) (w 0x9202fc71500be 0x13641ec806786c6 0x17c03287030e02 0x33da035c4cb1212)) (q (w 0x1c0c03586f1049e 0x1ae26580650e02 0x1ac6be81a71af5 0x132c03285bb0e06) (w 0x9202fc71500be 0x2044012406583ea 0x17e264805e80d7 0x5454f862719f1))) (q (q (w 0x15d403640718996 0xa74182406d924e 0x1ca03dc64b06d2 0x1c43ee406d80da) (w 0x1c6265801d0a92 0xe4427d89d90fb9 0x52c62b89bb0e32 0x740fa82e305a2)) (q (w 0x132c00a8765177e 0x1a45df8627004a 0x7a43b2854900e2 0x108400e801500b2) (w 0x132c48484150bc2 0x764223405980be 0x10542f08af30a32 0x132c3ea805f1212)))) (q (q (q (w 0x372441d807a80e7 0x372c06d8509108e 0x10943a287f50ed6 0x17c3f283b10836) (w 0x1ee26580590faa 0x111c4928c25162d 0x24240f48cfd004a 0x23e2f084150996)) (q (w 0x494696896f195d 0x32e40478069177e 0x7a403985491b96 0xec448484150bc2) (w 0x17c3a280db0fca 0x1ec3da84cb0faa 0x7d43c3407380b2 0xb6c178817e811f))) (q (q (w 0x23e3a2808f1562 0x946bd84ad09dd 0x1f941d882970faa 0x1f5402f874501b6) (w 0x1ed4039879f0996 0x1666e5805900f6 0x946bd8363088d 0x132402c84cb1212)) (q (w 0x261c30185b480b3 0x131402c405f8bc2 0x80c6158e4280b3 0x2443f840738bc2) (w 0x24e55a802480f7 0x9204ac7ef0049 0x202c3ea409f9c9a 0x155a054c4cb0fc2))))) (q (q (q (q (w 0x231c57182270ad2 0x49424084bf0e62 0x1a8c33b8dad1092 0x19d406d861d141e) (w 0x1fc441a87510cf6 0x2a426585e10ffe 0x120427040ab80b2 0x31e2f083b10cee)) (q (w 0x194c30e86110025 0x2ac02c880a81eb 0x4cc07a867a81ef 0x36c45e82a107f2) (w 0x1fd43f287450762 0x2a405580f70ed6 0x242054c4c900b2 0x192c72640ab907e))) (q (q (w 0x2a207ac4ef1076 0xbd458740a99b96 0x426213856c81ef 0x1f0408dc13514ad) (w 0x5063a887f101b6 0x2c64017856913fd 0x20a44d4820b05b6 0x152407b8deb161e)) (q (w 0x60c39881411422 0x132c3f0875101b6 0x2a402c880b0fe2 0x54615088568283) (w 0x5020aec2930ec5 0x5443a241418992 0x36c15a884682a3 0x132c3ea815f8e8a)))) (q (q (q (w 0x1ed43f287ff0542 0x2a40a8814100b2 0x5043ff84cb0faa 0x92054cdcb0992) (w 0x2b4413e414189de 0x940c387bf0c72 0x256c02c87ab0ea2 0x16406b84cb049e)) (q (w 0x1ed20a8c0a912b6 0x132c00e87e502be 0x920afc79f0536 0x132c00e874501ea) (w 0xa6c0af87fb0f3e 0x1640a887ff0f3e 0xbc440840a98152 0x132405441518412))) (q (q (w 0x1f12054c4c51b96 0x49437d82f50a92 0x19ec30e8175108e 0x1c3c063809112b6) (w 0x60c37784cb0dfe 0x3da0afc0a900b2 0x15a443540f78a92 0xb54113875704f6)) (q (w 0x256c52b8125118e 0x1bec17a80f70df2 0x1bbc387815f0236 0x2a402c87010306) (w 0x6c2f682e681ef 0x5e41fd8133025e 0x1874483891d02ea 0x1a54345868d0ca6))))))) (q (q (q (q (w 0x3dc38884870ada 0x1bfc379870500b2 0x3de05487010996 0x2da40c685890049) (w 0x14a451f86ef0902 0x1642f086fb026a 0x132c05486ff0762 0x35e41038aba825f)) (q (w 0x275c2a4823f0f36 0xa4c0f7828d025e 0x2a437880d30bc2 0x16406b84cb049e) (w 0x16a2097c0a90e1e 0x17ca0afc48905be 0x1bd20b5c6f30e0a 0x5ac2f68045111a))) (q (q (w 0xa7c0f7828d0486 0x34c38786f30526 0x1bc407280e1049e 0x11626580a90dfe) (w 0x1c3c02c812f01ae 0x121c186412f8152 0x28442a48dea82d7 0x254c37d86ef0416)) (q (w 0x1c440b580450212 0x3dc069824f025e 0x1bcc02c87030e2a 0x1c0437884cb0dfe) (w 0xfe2022c4c50152 0x21642fe890103fa 0x112084c61901ef 0x25f401240458992)))) (q (q (w 0x2a4022870a825f 0x2a66498024808b 0x189c14989530e41 0x1f540348bbf051a) (w 0x11402c84c50a92 0x132c3f18015003a 0x1874734817880d3 0x1fea0b6c5e1116e)) (q (w 0x1a5426987f909ee 0x9742408a4b02da 0x5b602280590aea 0x60e26585e10985) (w 0x132c2ba82f30bc9 0x187808a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4206308038458818846763),(1,17248256028),(2,70730683843136834308784263),(4,1761313),(6,102814068252702),(7,98967590600851),(8,80274013634694),(9,3568508561317665567574710873074544053856681994),(10,14362820694),(14,14362787926),(15,14564114486),(16,136904701649097),(17,9298275986130812846194),(18,174),(19,136355079921806),(20,100065826226209),(22,118210788769934),(23,1728663),(24,188590164292469383061191492918899881483491669879513120),(26,8671010168213001216033),(28,15503908953),(29,1010265462141132823407740248096),(30,1053908839768457272),(31,3209999211993493659677),(33,11437499272096353927190),(34,16644825240),(35,1153045214363066513),(38,337788664958541830),(39,94904920041278295457079351),(41,34760233285631685872205855),(42,5111721883152173875303812917256224),(43,8523368639090872483863),(44,14966521945),(46,1135009922716500082),(47,9187482970184066965658),(48,3579064714901120606230),(50,12550774955),(51,1121525515335491698),(52,9298163410984475213910),(53,846779545558401138),(54,76473745573595479367024754),(56,139103187607638),(57,75264303245146786324979887),(58,85767745708060),(60,153132283941961734),(61,846825948315337126360306606102),(62,9482684923503998746758),(63,12214255649),(64,9482747968403706896498),(68,12550758539),(69,9003069580891253350514),(70,2213861508018545573910),(71,4543799549599100093333835384512608),(72,12618090910408166268950),(73,129205234262170),(74,136355213959288),(75,127008022667406),(76,986406528108871734),(78,129205167079578),(79,1441281085924638752),(81,999920627875446926),(82,136904701657289),(84,127005942538418),(85,284753715345052498620337020950),(96,14351832620417824284678),(99,344402810008828547125588884544371296567318),(103,123709555400905),(104,534854175943384603354314457224),(106,9445854491254625575026),(107,544988887131815968),(110,36574249186331140179812377),(111,1121520017105748125),(113,34760233285634434651275295),(117,141304224718962),(118,1532043),(122,581888342202947982872447025183),(123,127243907144467899847467030),(124,1040451924875731091),(125,5030607101227001466399133969309793),(128,117659959230615),(129,8670983145520625279090),(131,1013430877135978650),(132,86744892187377822494810134),(133,103371201177185291808202822),(134,123707273224246),(135,127008022683795),(136,1058472921126355058),(137,9298275991626826653727),(138,1116994974383554617),(139,118211728736455),(141,29319808829425377574379542),(143,1135043456009134108),(144,1121518917392867442),(149,708176664100139236426242064415),(151,1058472918575923314),(155,14942272559708702466054),(156,604181540218852525506794217586),(160,86446866914381592246091807),(164,67103500542403732950974602),(166,119859250954395),(167,842272646657949843),(168,68613440133636077340803186),(169,1013431426891849943),(170,15435833377),(171,1058472920454709362),(172,3186787),(173,76473561115163589048770715),(174,127005875363897),(175,3712052368799850131090194296971290),(178,1135009922649309238),(179,554663031953063579293235757111),(181,309519770017737215563647959072),(182,5132004294265470169196707048579094),(183,14228750536),(184,9335174026812368273522),(191,554663030772336848386302378015),(193,9187482971283310157938),(195,626465367952390969504199540850),(197,10470228001),(199,284754017687187867269845041178),(200,127008761233591),(202,1153045214564425881),(209,54979071401994),(210,4206308038458818846738),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,37480390031619712855851036),(217,92918531571846),(218,95117554827398),(219,99515601338502),(222,139103321661585),(224,1008886590141939745),(226,2900067),(228,9150625516330419536014),(232,623997043955502846148334526579),(233,75264155671176054236848243),(235,67102172214685993454739553),(240,623989486545600564960034553917),(241,1035927981128999046),(242,136351187255416),(243,138553498501153),(246,16711606441),(249,1032495794575179479080858001434),(251,11745468555),(255,933918),(256,11342585991),(262,5192923326924983892574081433944202),(263,15772115086),(268,76171477175660780352585842),(269,11476983951),(270,1058470172212813999),(271,139103321718937),(274,139103322177696),(278,9335174020214560301213),(279,139103322218696),(280,8523206506205483950226),(282,6863017558367844589683),(283,68312352552513623454531698),(285,102816485367922),(286,99517816004722),(288,102816619585650),(289,100617327632498),(290,102816350888050),(291,4381461043096104420541146531512456),(292,9445872493555621273714),(294,74961924229784845294100595),(295,117659959230487),(298,517286689366230118061172669833153459150879),(299,9445854489054595588249),(300,6863017558368784269427),(301,1053928080818823195),(302,1139547609687761010),(303,129207382008016),(304,115461137539186),(307,9150593986729276547159),(309,1187983),(310,71032915266511447329529970),(313,1153060608666992733),(314,75264635128894884081246356),(321,102816686727334),(322,119311441690777),(323,41875712491661167147222279074931163250),(343,13872969454810024525880),(347,3449203),(348,122058341539954),(350,792375327445592965465208250393),(369,842270998598623371),(370,66196437089675704200790130),(373,708167595791415050852200865806),(381,76473745587110128620609650),(387,15503515783),(388,1058472918575931567),(389,15975668589028874379286),(390,284755528881373903497283780640),(391,1062978719373975691),(394,139103053766856),(396,102815814008966),(397,67103316034431699727360147),(400,179225227747334),(404,2810190652645435676833033607178301731993026586),(407,1058466323385147527),(409,626472923997180124048473301106),(410,127008694263950),(411,1058466873409618054),(412,9187577553475373555912),(413,9150643533480057020530),(414,819743653404811318),(416,129207314882761),(417,136355079921832),(419,1670904185191022634),(420,8154420248466060157078),(421,16644907145),(422,9335174024612338540658),(424,15975272211790069760031),(427,76171477279255118197964914),(431,1794187),(433,9187537021628348489842),(434,1040433778034130967),(437,1058467971981254798),(438,129204361732241),(440,8744756610466489933939),(441,138551015473266),(445,6863013050369298194547),(446,5718927560394475298838),(447,129207784546445),(448,8707854107422227554444),(450,999910181239644299),(451,981904030141407378),(453,124807925784691),(454,1040453573270691975),(460,8191322757009893408910),(463,8670983146620002689222),(465,139103657795805),(469,127008760848519),(470,77379960327465234005205022),(473,1032479775902164654429017956383),(474,12470512451469814947858),(475,1067480117562171565),(477,552187150878355134563725918322),(478,3549842630728262303589297627062294),(479,120410819158130),(481,117112149532786),(482,120410953375858),(484,118211661160562),(485,120410684416114),(486,981904030141407347),(487,68312167945452498931728498),(488,15495828038397616431134),(489,544988887064698912),(490,136904701567180),(491,1044962122311000233),(493,123324306110748487301136436),(495,1117019716349010086),(498,871585956698595177194806755360),(499,5192923330249714517098879788515443),(504,73752592536779443454320793),(505,563003285909766176),(507,3578934090167539179542),(513,9003029044096224927858),(515,1135036313882026119),(516,1396207697397170198),(518,121510733349021),(524,123708615549073),(533,77682782078170451764469853),(535,284755831075917288663650066470),(536,1040432681274695731),(541,76473302905780356982857842),(543,1121516168412733555),(546,1139547609419415733),(549,8783303498353984353646896386367520),(550,1153045214430232721),(553,579425762042976985144225808522),(555,633901773822844332282568081523),(556,8523395679382817800334),(560,10469916705),(564,9298217483321692872915),(565,136903761952921),(566,2535600816705977789725482202652727),(567,1892487),(568,1017936123883069554),(569,842273747243294867),(570,563003285909757984),(575,77380587561806885713281232),(577,14315123814493904920648),(584,14362001441),(587,4503209975216312363331333216944154),(592,1040434330004938867),(594,54979071401999),(597,1139539363686391922),(602,554652147266809534891753209882),(603,1139533315029967005),(604,41875225666782005104206695762565955729),(605,9334894774494520754291),(606,11807051193449007480864),(607,9298276029017134923869),(611,986407080079573106),(614,16926990841650492131721241),(624,42540427859477222344168563295893323798),(625,37783396492986989851140125),(626,1058466323384975474),(627,1013430876934635680),(631,708172733763010338040922243103),(633,15705333875),(635,129208120270962),(636,15705358563),(637,15436898419),(638,8744810645413869043827),(639,1666451723256750181),(640,10552596076480952533023),(641,1117019716349272279),(642,77379554490087314971754653),(643,139103053611165),(657,1040455773166182515),(658,77380440032889740876775592),(659,136355079848104),(660,29319808829438023770046493),(662,114855701297610190408613948),(666,1058470171004756141),(668,563013729122713632),(672,1058458625931321514),(673,918844285683703957),(675,138554371817644),(676,1499271),(677,138554371571884),(678,8670879544584770527347),(679,102816485187731),(680,6511203194343999572902320936321046),(684,1058472368484507821),(686,134705409581170),(687,1017933924591100018),(688,134155586912370),(689,134155586650226),(690,134154512908402),(691,124258908258418),(694,12987070831177367224352),(695,1117019716349255795),(696,129204361732262),(697,134705946779861),(698,139104933027954),(699,136905641074802),(700,136905640812658),(701,1139528917520367730),(702,139104664068210),(703,4612203964823819771929),(708,6863017558368448749683),(711,539789007449265794708884676630),(712,9187537021625664135282),(713,859166961513258265664530341919),(714,71032915243979706371031154),(716,1693472765024043064),(718,1040432681274515591),(721,123709689282674),(725,1269899),(726,34760011924706101771321366),(734,36573216047057574356574222),(735,581901640793188465920342171678),(736,981904030141407387),(738,18136064199188913963876374),(739,127008022642830),(741,9445872510601139028177),(745,1932094823784398922),(749,1860004240370647062),(751,1058470171944370350),(759,8486502190684971319430),(760,837768498281513018),(761,213311967100962),(762,10551947470165694996494),(763,5030572426815351926442546225660040),(764,1841990940500246534),(765,224856839192610),(766,3449143),(767,3514655),(768,3547451),(770,9298276030114096889970),(771,11745435783),(772,1121525515335049330),(773,2547993),(774,1117019716348993711),(775,3514649),(776,3547417),(777,9187442420744721891414),(778,37783138157505163081015310),(781,8301755495431609131150),(782,3547423),(783,1747451636638908488),(784,3187043),(785,9335110969269954470002),(786,129204361674891),(788,8486502173640728977505),(790,128653061464119),(791,1396182408629731366),(792,12550635553),(793,2892087),(795,157786428899360),(797,3547447),(798,3383611),(799,3416379),(803,9298212978613895528480),(804,1837523629186318408),(808,1040432131384664214),(809,3547457),(810,8486524694388450672815),(811,15089702383366206349318),(812,12987052816778924843040),(813,819754099772031030),(814,12618009843415447429145),(815,15052993577442018517068),(816,80273610948638),(817,1121520016703504534),(819,3689727158897085054986),(820,2072801),(821,126453636219014),(823,127008761110663),(825,129207314809030),(827,284755528881373903497283764246),(830,14362001467),(831,27808651527870649867649038),(833,3514715),(835,6936818041062712983666),(836,129205166858375),(840,3514721),(841,75264635128894884081279129),(843,1116972981198831736),(844,128652659474566),(848,8191345281052122964082),(853,129207314751630),(854,16980386007),(857,1040434330609311919),(858,284753715345052483775252078606),(859,128655344214185),(860,842272646657925267),(862,544988887131807776),(863,120410080493710),(864,247725469376651278),(865,1058446529491198067),(866,75263897394243223256014878),(869,6369444191266725477314828463128602),(870,10201727009),(871,8634076145473402790030),(873,1004414330018848941),(877,1040449723704696946),(878,65289705903524282327285908),(881,15101231313),(884,1058472919313989746),(894,127008425828554),(899,36574249064727902658232346),(902,1058470172212715690),(906,123155503128600),(907,104576695600647841765367834),(915,1017933926738837618),(916,9150643533478245032050),(919,1013393482733314071),(923,74962034932767285688262771),(924,9150404799260976144438),(927,1153045214430691540),(932,9335052420824927109274),(935,68312278770055771986509938),(938,129207784300683),(941,819735405792378934),(944,8523377664980147126387),(945,127005942538415),(948,981883686357368922),(950,1008886590141939808),(952,37781108803955435071840278),(954,1139534415481421978),(955,9003029041347177382002),(956,38093241262706934047789485999509050500698362560534),(957,129361519604159114232872986),(958,123709890978001),(959,140749233684513),(960,26297162157928485549760538),(961,851283145655648413),(962,116009685147786),(965,57128644878783260614418486),(968,215418191410521430734661664782),(969,128655074975767),(970,29319845718407726342856718),(972,1121523313090617497),(977,6899906541266771706006),(980,8191345281056015335538),(984,8043622688235273388188),(988,8043591158639566749851),(995,1121511768084078706),(997,15436873761),(1003,916151800548384049514618216498),(1004,98967590625448),(1007,136351187288184),(1012,828762948831117480),(1019,1013428127685329010),(1022,842266599142613106),(1026,1013430327245988043),(1030,9482743470851661914226),(1032,6936818041063652671602),(1034,842272097640358027),(1036,1139535512845320360),(1039,69823546729544850863652978),(1042,74961997971732838896312468),(1045,123709890977992),(1046,15436472463),(1047,1884303),(1048,123709890822301),(1049,1121498023584948377),(1052,1121520564580032626),(1053,3383583),(1056,2097367),(1057,10551929453568162258958),(1058,1117019166458708057),(1059,10551947470165694996502),(1061,1711489362825216060),(1063,1008909132612509726),(1064,1058467971981500561),(1065,127005338452137),(1068,3449209),(1069,1121523315976298665),(1070,8264979067335235330075),(1073,2892063),(1074,86441553801713007995387935),(1075,810744151738220686),(1076,1171591),(1078,8043744285425212391538),(1079,616562451916671906465533198450),(1081,86441775180671684450902047),(1082,129361814882669232803545114),(1083,129207382008018),(1084,8338910223695174844530),(1086,129204092354590),(1087,990912328974811250),(1089,14228791441),(1090,15772000427),(1091,103366643761299),(1092,1053962173196869770),(1093,6936818041062914310258),(1095,12684992654),(1096,828762948495417479),(1097,9150621010532305518689),(1098,3549773284930045095102916887576602),(1099,1917071),(1101,828762947018973298),(1102,15033565217),(1103,11585118278274758623263),(1106,846779546565165170),(1107,842271545871089778),(1108,1013431975237787790),(1110,136904298438801),(1111,1053962174002176150),(1112,129758144094347),(1117,12349530278),(1119,98967590600871),(1120,6899906538517992513686),(1122,8523395681581840605326),(1123,1139513522008596634),(1124,1135036313881764015),(1125,963850593868234838),(1128,842273746773524594),(1129,4612208486565724749856),(1130,3383643),(1132,2842939),(1133,2580767),(1135,8265136760946588352608),(1138,129207314366606),(1141,1058472920589369458),(1144,127005875364010),(1145,9335065931070697578586),(1146,3383607),(1147,2629943),(1148,824242854582894678),(1149,129207314882764),(1150,16926990787607296603275286),(1151,626446022704158281875865084041),(1152,3449175),(1154,26599578080260235488083990),(1155,3383639),(1157,26296202859679909463449626),(1158,1157564206549450866),(1159,963870386218524806),(1161,77380587624860028939960435),(1162,1040432131183337622),(1164,9150593984536427307062),(1165,15503917271),(1166,3416445),(1167,1117015865104793657),(1168,66196068168295132548989075),(1169,16980386014),(1174,1585333595798167584),(1178,1062978718233223343),(1181,1058472916428152946),(1182,5571353610003822141466),(1183,124259109585010),(1184,2097377),(1185,127005875363982),(1186,3416411),(1188,1121531011081502834),(1192,1040432130981970062),(1194,136904701649111),(1195,138550948626493),(1196,126456320720957),(1197,136351656902713),(1199,8265123215508995563547),(1200,9187537018879502409903),(1202,12550791307),(1205,67103500542410331765948531),(1206,1058448728716075162),(1207,1135030266030686301),(1208,129206173802669),(1209,138554371612844),(1210,123159598211216),(1212,3383667),(1213,3039553),(1214,8671010148973964288114),(1215,1171486),(1216,4612208486565456117789),(1217,3039543),(1219,102816753819802),(1220,102816082665614),(1223,571983612963129055019895357466),(1224,1441218405239021600),(1225,37783174879837282938126358),(1226,1135043453391888414),(1227,1116992773615460380),(1228,4543715367559849150847873566507144),(1229,455612715245090992391564951686),(1230,8191340768108660023410),(1232,1058472919582457970),(1236,9298276025712023183453),(1238,129205167054990),(1242,846779546028187787),(1243,8191345281054136230002),(1244,1153060608667254965),(1245,103915594293390),(1246,11585073225236054728730),(1247,6863013045421294633075),(1248,1135036313881641003),(1250,100616656593031),(1251,633901471628264917769494528115),(1252,6899902034917157068915),(1254,10551947455322220896270),(1260,1058470170803470504),(1261,1098981675721973874),(1270,626465065610260106654147494003),(1275,1441220608355901472),(1278,1139534962686836850),(1280,1035951624051933389),(1282,4206308040108220506130),(1284,29319808829440772280672285),(1287,10551929440923711389721),(1288,8338910223695779127410),(1289,1098979476430282866),(1290,100617461899411),(1291,27808651491856696322809878),(1297,5821668117791996939387748397580320),(1298,9445854496201219965081),(1299,8043627195683057139855),(1302,2804242887868810346502),(1303,1139534415481405600),(1304,157786428866592),(1306,127008023134358),(1308,1121511768487010418),(1309,122059750596747),(1312,35063091961364546388115530),(1313,8670816494190054449266),(1314,1139539913509396685),(1319,1139547609688113333),(1320,127558852329607),(1321,16926990841650492131721238),(1322,26599578134303431016497166),(1323,3579064684661128249366),(1324,26599578080272879938953242),(1326,1049459124130234482),(1327,8486502173637977514081),(1329,11437373169657520209951),(1330,102816485294234),(1331,1121520566325100658),(1338,1171595),(1339,229256563949628),(1340,3514711),(1343,1032495794575179479632694444058),(1344,1013430327044579443),(1345,999917324843294803),(1347,138555109933278),(1349,16980582622),(1350,12214984758),(1358,10551929453568162258970),(1360,7489941094463141724220),(1363,37783211921946417352228890),(1364,828762948696744074),(1365,42540346759578081664725561123516235798),(1368,6936818044912748806259),(1369,104576695600647841765384221),(1372,127005338452103),(1374,8670987639222433071242),(1375,562999986166915101),(1377,9003029023753044934770),(1378,76171477324280667164786838),(1379,9003029023752843591794),(1380,124257498996850),(1387,2040033),(1388,1058470169796796589),(1390,1058472919582482546),(1391,284744042757759830836367278102),(1392,37783211944481459865616416),(1394,11409776786),(1395,1135036313882042570),(1396,98416425255046),(1397,9335106466218002260082),(1401,9445854480806043885734),(1405,7785363769252576936051),(1406,1135036313882026131),(1409,1666526483470770226),(1411,124255217016946),(1417,9335174026808475754610),(1418,129204361502859),(1419,1040432681274695830),(1423,9335110950026084720754),(1425,127008761258150),(1426,127008761372838),(1430,6899902032168378056819),(1431,3579082699059637731350),(1433,1360014),(1435,1540340479806816278),(1436,63475173277808086433841299),(1437,9187478463285770469490),(1440,534854176828936409132123234440),(1442,75262532168530987465097330),(1443,11745411087),(1446,111829918476942290041921591),(1449,9445872505652397031597),(1450,1441220604195176480),(1451,11437499272096421175334),(1453,319503),(1454,1058473471284396146),(1459,9334894770645156020338),(1460,9445872505652396794013),(1461,127558852731046),(1464,8744666513181148037259),(1465,9445872497403442208882),(1471,94909974516707936260407322),(1472,1392782),(1475,15772115115),(1478,1842040973782655010),(1479,12617969311018801094687),(1480,52896887902251792209158279),(1481,1008892086827352125),(1482,15503581319),(1483,71031291772857637833588850),(1484,127008761045127),(1485,12617998506),(1487,1040453573673566409),(1489,968391028141899890),(1490,833232458027302944),(1492,98967590600734),(1494,950359589014364275),(1495,9445854480805909438578),(1497,127008760971335),(1498,15772016779),(1500,11745411211),(1501,4612231017210728644696),(1503,102816283992218),(1508,102816753819818),(1510,101716571013289),(1511,100063678767134),(1513,9445872510601138765996),(1514,77380587606840682627948712),(1516,1139539913509036205),(1517,842269349196808334),(1519,8265123232005697019962),(1523,9445854496202360815783),(1524,1058470170803527855),(1529,76170997447705630625464474),(1530,537320986753730234229943689230),(1534,8670969634721742692491),(1535,1058467972988493971),(1537,1053944579131539622),(1542,1135030266030170142),(1550,129208119345182),(1551,34760233285634986286137366),(1555,76170591776981236353024093),(1556,896308694488260742),(1557,1103511113872875695),(1559,916150590515340939752727003166),(1564,1117019716348870822),(1568,14966013982),(1569,8707921672960638042284),(1572,824254950485975175),(1573,1135036313881641130),(1577,846818694760842776950768074774),(1578,4612122900030191558685),(1579,981870491076845706),(1580,1013430877135913114),(1585,124806650757288),(1590,8043694750228364476572),(1591,37782289436121743336136726),(1592,129205234262191),(1593,129207314825370),(1599,102816082665638),(1603,1121523314097250473),(1606,842274297670353043),(1609,1040432681274720431),(1611,8043600154838469697559),(1612,981886983817388059),(1613,15503081502),(1614,11437499272096421175318),(1617,1139513522210095258),(1618,810742502202212376),(1619,128654941454504),(1620,824254950418882710),(1621,846779546028318867),(1623,27808651527870649867649046),(1624,981868287690743863),(1631,963870386016215063),(1632,123155504037921),(1635,11437373169657520111647),(1636,10588822941716789379103),(1640,537300737024868226915453100054),(1643,12550774926),(1646,15436283937),(1652,100617059377294),(1653,9335174020214291865753),(1658,139103993176234),(1661,1040455773703233702),(1666,136351656837177),(1668,828762946549137542),(1671,8043618185727237677083),(1674,8043744286519219970071),(1677,15503646887),(1681,1116976276444995614),(1685,65288783476248604570755222),(1691,1693419986855059511),(1695,75263491412736369298186390),(1696,111829881506892948957519927),(1697,1135035763588341853),(1701,1042415336882693115867868577814),(1702,1035927981598785704),(1712,128657893105695),(1714,284753715345052498618726211606),(1715,136351656124446),(1717,9298140900131283918875),(1719,1022435325195247754),(1721,1589803657770450970),(1725,1053965472469549145),(1728,616564568016516616730908983448),(1729,11806479223651947700256),(1730,842273747645841542),(1732,963868736749756550),(1734,8671005664617937887371),(1735,9298167937122211668057),(1737,136354475212833),(1738,129204361732238),(1739,129205167054993),(1740,9150593984536695742522),(1741,119857236893723),(1742,71031291808897980798419078),(1743,1884299),(1745,1135036308512653446),(1746,65288783368158364753363089),(1748,15503646862),(1750,284755528844466903997535723542),(1758,12282355847),(1759,3579064684661128249358),(1760,9150625516328473149574),(1762,10470162465),(1763,12765561280206010277919),(1765,15033630753),(1767,15705309217),(1768,119857237147681),(1770,270246216292581401),(1771,123159932780577),(1773,15033663521),(1776,1392806),(1780,123157785034785),(1781,1022419930287661190),(1784,26297162157928485549760526),(1785,11806758476523107713056),(1786,136904701427881),(1789,1121523313090437255),(1790,71032730812568866141888668),(1791,1040451924875935949),(1795,37782289436121743336136718),(1796,15503655095),(1797,1441278886632980512),(1799,10551803340134145040398),(1805,1950076232918024206),(1808,10588822942266880737311),(1810,806240551976616082),(1811,71032915126884466322251910),(1812,284753715308100463677694885914),(1813,8634076145473402552458),(1817,1040455772025577647),(1818,1359887),(1819,215419400557778545337688121373),(1820,12765664862997775466522),(1821,824258249356419210),(1823,127558852821175),(1826,9298167922280885215325),(1828,15503532199),(1829,12282306727),(1830,11806974655902626807840),(1833,129758144512187),(1834,103366643785875),(1840,1585335794821455904),(1843,126456051720215),(1845,8486344547104015622312),(1849,127005875388566),(1853,122059549622414),(1854,8117288054694178029595),(1855,2535585955985303143781221217329166),(1858,126456052400296),(1862,1058467971511738507),(1867,7859263322892843270280),(1868,77380587606836832055492764),(1871,15772434571),(1872,1925259),(1873,129207314342035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6363288d891925 0x135c629419f804a 0x764185867b0d2a 0x36c01284cb00b2) (w 0x70e2658015034f 0x70c3dd8d650fd5 0x132c00a80db00b2 0x16942b241c3898a)) (q (w 0x6d428d83af0486 0x1dc042839314aa 0x1643b181d90446 0x5401280450a92) (w 0x114090818310da 0x97440e41df8996 0x1642b684d30902 0x36c4238863008a))) (q (q (w 0x21b43dd87f90fd6 0x77c02281210306 0x1314265801501b6 0x4cc00941c38386) (w 0x18743088297141e 0x1e5c3ae87b70ca6 0x36c0488d650cf6 0x17fc325801283bf)) (q (w 0x18e447a81310c1e 0xa5c1158c9d14a6 0x1d9c3f3879d0f66 0x1ef20efc0db03be) (w 0x7a62f0804501aa 0x143416281f11c49 0x15842b285b3044e 0xfe41d782610f8e)))) (q (q (q (w 0x185c30c863f1202 0x17840f48135108e 0x132c00a80db00b2 0x3543f680450af2) (w 0x132c00a81c303be 0x942f0804500b2 0x7c14b827a83d3 0x9842b285b5044e)) (q (w 0x17f448083f9075e 0x1142bc80590bc2 0x36c42387ba83d7 0x4a0f7c4cb002a) (w 0x1ecc65882bd0c16 0x1243b387e70f3a 0x7bc06d8179141e 0x7a40f5864f0c32))) (q (q (w 0x540e181df01b6 0x1ef2009c0590996 0x15b4411404980ce 0x1a2c3fd816d03d3) (w 0x1643f688471076 0x2941aa894882db 0x5b427b8add158e 0x114090886d0092)) (q (w 0x1564012416d8996 0x1fe20f7c7bd03d7 0x20ec345855903d2 0x9402c87eb108e) (w 0x36c0b6833303de 0x48400982b110da 0x132c00a81c303be 0x4e262804500b2))))) (q (q (q (q (w 0x152426582a5033d 0x3fc3d1416d808a 0x5b40e9819f801e 0x5b602285490996) (w 0x132c0e1c47301fd 0x69c038806883bf 0x1a62a4816d03be 0x80c3aa8c8d1195)) (q (w 0x132c3ee8613004a 0x36b43fc40718a92 0x3fc35c872b0fd6 0x1641528233051a) (w 0x3fe02284cb0a92 0x5b614181cb0fd1 0x3fc0b682a9033d 0x132c27d80710a92))) (q (q (w 0x1c406d8025008a 0x1c603484fb008a 0x9427d8ad9102d 0x1314009806900e2) (w 0x192c14b8e4c80d3 0x1cc00f84ef1076 0x1a400e8013008a 0x8e405f40718996)) (q (w 0x6ac1e6845507d2 0x132c532805f1392 0x2443f640db808a 0x49450786191202) (w 0x1c427980a501b6 0x32fc00e804500b2 0x4c25080690202 0xbd446440718996)))) (q (q (q (w 0x88206dcc630f62 0x2ac406d8c870726 0x1dc35a40db8406 0x13cc42d876910ce) (w 0x11402c807101b6 0x132c034801d0026 0x87440b4071804a 0x1c427d801301ff)) (q (w 0x288c0bc4071804a 0x26ec4b7805500ee 0x12ec55882db05e2 0x132c65f804503ea) (w 0x23c1588025037e 0x4c03881bf0372 0x21b202ac4c500d2 0x60c2a489150386))) (q (q (w 0x11409084cb0482 0xf746c085b280d3 0x283c092805f130e 0xebc1fc867b0c3a) (w 0x1642f085791472 0x132c65f801d008a 0x49416d8dd480e3 0x16cc2ae8bbf05a2)) (q (w 0x7d42f08c7f0a1a 0x14742fe8408811f 0x2414507831f0c32 0x20441688125044e) (w 0x5fc4b783f28203 0x23c08082db05e2 0xd8c0c387a706e6 0x1c443682b103ea)))))) (q (q (q (q (q (w 0x164034801d197e 0x11402a81210026 0x172034c0250996 0x1fe44b782db07e6) (w 0x21b41dd8a43163e 0x28440c1854909f2 0x17626580450242 0x13e44b685c100e5)) (q (w 0x132c11d8a391072 0x1c4735886c80e3 0x48400984cb00ba 0x94034804500aa) (w 0x6c03c4013898a 0x4a00dc131025a 0xa940c640138992 0x327439e40558a92))) (q (q (w 0x19dc33d863b0d8a 0x1cec12782970cba 0xec43a2802500aa 0x7e429b40558e82) (w 0x88c1c8874d00bb 0x2ea401281d9076e 0x9ea034c04503a6 0x18ec1818c9d0362)) (q (w 0x36b433d84870ca6 0x93c14b865d0cee 0xec402a80690e76 0x13142648c410e8a) (w 0x132c3a087470e6a 0x1d2c009804500b2 0x372c00981ff0026 0x35943cb4013898a)))) (q (q (q (w 0x19c3f640558e76 0x1c4411686ee80cf 0xc3424084870912 0x132c37f86f3008a) (w 0x1a602c80130e02 0x93c06d8d650df5 0x1bbc5b48ca503a6 0x120424384890e22)) (q (w 0x1a4012870b061a 0x11402c85e10e02 0x1bfc38a87030de6 0x132400986f10996) (w 0x1a65f4802480b3 0x16600980590e11 0x16401283630e15 0x4c3848013008a))) (q (q (w 0x4242774013898a 0x1665ed8866808b 0x13a038c85d0fc9 0x34aa027cc9d0602) (w 0x20c4a14079855a 0x4c5dc8e3a811f 0x14f44dc410183b2 0x23e446041098bc2)) (q (w 0x4b600984cb002a 0x36643e08ba504b1 0x1b0c71d83090996 0x4c6009802503b2) (w 0x4c40b6c4f319f5 0x1f0a098c02503b2 0x1e5c0b580e7018e 0x36643e0875d022a))))) (q (q (q (q (w 0x31e265801d0f66 0x1eb2022c0e70089 0x5ac240878b13da 0x1143ce8759061a) (w 0x31c10187df083e 0x4c400e84c9004a 0x4a465740458996 0x240407b807a8307)) (q (w 0x27241068a6480f7 0x5d426981250902 0xbbc2f086190d1e 0x29940a781aa830f) (w 0x1a3c269818712de 0x18640ba81251392 0x16602c814f804a 0x22fa0c3c41f1041))) (q (q (w 0x72409281cf17b6 0x18640a7807702ea 0xec40c3807b14aa 0x31c3f687a70f26) (w 0x7402284f31732 0x132401284cb0262 0xe441db805c808b 0xa9c1ef822318c6)) (q (w 0x4c3618e271c76 0xdec39b805d83b2 0x4c615d8013004a 0x4d44078483195d) (w 0x107c20e80e70762 0x53e33e891904ce 0xec44328d4b0c31 0x99c073818d8456)))) (q (q (q (w 0x67e265867d1232 0x8ac1d884f100a5 0x19f448c8267033e 0xcf408e419f8996) (w 0x214a0d3c0130196 0x154c2b485d50a56 0x6c627885e1056e 0x1a040bb804d1c71)) (q (w 0x2ecc085404d8c32 0x73c02689010362 0xa4c5b481a70cb6 0x39438d84810f5a) (w 0x5ac06b80d301c2 0xec402a8529061a 0x1eac00f87591a1e 0x19f415d85e10f3a))) (q (q (w 0xf4c3f8404d8996 0x1340738d6500ab 0x19f42648025033e 0x13602281310996) (w 0x61c3c98d650fd9 0x11433e8131009a 0x172022c4c90996 0x13601287b50942)) (q (w 0x13415d837b00b9 0x7640b68013004a 0x67c6b2404d804a 0x1f9401280f50f6a) (w 0x132c3ea879f01ce 0x3862408cae80bb 0x13448f805d0ff5 0x1ef2022c4c9008a))))))) (q (q (q (q (q (q (w 0x5457987ed19a2 0xa0c12c8e2701a6 0xaac0ec8dfb162e 0x132400984cb0bc2) (w 0x199c0e28a40809b 0x32bc30f81330c42 0x7442b4848706ce 0xab467585b50f86)) (q (w 0x1763db80130bc2 0x17840e3850d1555 0x7e42b8870d09e2 0xec4073805d0be2) (w 0x105c26487b30f2e 0x95c265801d083a 0x17600985e1082a 0x36c072c6d312e1))) (q (q (w 0x80c06dc0731562 0x176264841500ba 0x1e5c1d880e700c1 0x1e2c55840618f66) (w 0x7c3ac8073061a 0x80c265801d0f3a 0x3d451884ee81eb 0x74264805d00c2)) (q (w 0x153202ec4cb009a 0x36a030cab10da6 0x18644808b8f082a 0x1e7c1d8820309de) (w 0x132402e87e50f6a 0x94022804d003a 0x121c23a405d8996 0x4c67580db8f5a)))) (q (q (q (w 0x29044dd827281eb 0x16c41a783910ad2 0x14fc278850d0a6e 0x15c40fc85e117b2) (w 0xec407a865b01b6 0x13400e84c90f3a 0x4c2f082570996 0x18642788d4a81eb)) (q (w 0x39c1d8886500a6 0x17ec32f41318456 0x94467581d106ce 0x1f9c3b384150026) (w 0x7e41de85708267 0x8ac09881330ed2 0x105412b80f501ce 0x7426480130bc2))) (q (q (w 0x3d2099c4cb009a 0x8b207ac04d003e 0x1804027416b8a0e 0x6c085416d8c76) (w 0x17fc53c81751086 0x190c027401b81ce 0x1d9c3f3801b0c72 0x4cc07a80e70262)) (q (w 0x132c026801d0992 0x1f94098879e8037 0x74264805d0036 0x132c0128045009a) (w 0x4946a18cae8037 0x13e009805f19d6 0x350c178825b195d 0x329c0fa84bb1562))))) (q (q (q (q (w 0x132c00e83b1009e 0x13cc42d84c90f7a 0x7400d87a701ce 0x132c0128045009a) (w 0x49402c87bc809f 0x240403b861d02ea 0x10540488a550cf6 0x2e6426483b1009e)) (q (w 0x1e9c07384f310b6 0x114026801d0036 0x13243f684cb004a 0x13e00d87fb0036) (w 0x1e9c3c9818d0fd9 0x13c27984cb003a 0x94022804d0036 0x221c330401b8992))) (q (q (w 0x21f425082f5136a 0x16fc06b40458e7a 0x122438980450576 0x1324012830d181a) (w 0x1d0420f8c410e6a 0x1d3400d87450996 0x1aca022c01b0ea2 0x1845d4404d8556)) (q (w 0x21f42f0825700e6 0x13e009873d009a 0x11ac1868cf51819 0x9443e804f082a) (w 0x1d1439a84c90026 0x13e62084cb0e82 0x4c1558dfb1c4d 0x303423a875280b3)))) (q (q (q (w 0x1763a2801319d6 0x1745d4836d0da1 0x9426485e104ae 0x6c022804f0026) (w 0x6c432082be80bb 0x2ea41d6853105b6 0x33d4084853d03e2 0xd542408c0d16a6)) (q (w 0x17420a846b061a 0x13c02c873b0456 0x132400980250bc2 0x31041d887450e6a) (w 0x114265801b0e82 0x9200dc01b0e9a 0x11600d889d1b2e 0x352c0f886410589))) (q (q (w 0x14c1a784f10a76 0x39c2c9822b1c72 0x375c01483b1026a 0x1146f484c9011e) (w 0x132c2488013004a 0x373c00d8d93113a 0x2704162404f8036 0x352c433864102d6)) (q (w 0x14c27880a510b6 0xec409a80e70456 0x1646eb8d950052 0x1146f484c90106) (w 0x132c2488013004a 0x13c00d889d1bb6 0x34da022c01b1b9e 0x35044bc804f8d62)))))) (q (q (q (q (q (w 0x18bc47a804e80bb 0x17427881c9038e 0x364c04780290456 0x20c4278de90e8a) (w 0x310444e8013004a 0x132c00d8491008a 0x199c1b381d0809f 0x117c433805119d6)) (q (w 0x105c20e825708ba 0x4c2f08415099e 0x14626584910762 0x11ac4418355072d) (w 0x219c15680791a7e 0x42c069831f190e 0x29e43418051183e 0x12440be8d410d4e))) (q (q (w 0x20c6ca84c90996 0x4c02c80290456 0x2b9c73e818e8053 0xb841aa837f03e2) (w 0x79c60681d11896 0x294433816b0196 0x13c01484f110b6 0x13240418c411b2a)) (q (w 0x376c265849102fa 0x37a43a28747113a 0x4c0128045109e 0x6e022874d0036) (w 0xa6265812d0039 0x1cf2021c0e70085 0x112a022c4c9018e 0x371c027c68511aa)))) (q (q (q (w 0x6c2f0881d090e 0xa9c2c440518762 0x7e438640598026 0x27641c8886680bb) (w 0x4c71d821d00b2 0x107c40d40598eaa 0x1d446b380d680bf 0x1847338d6480c3)) (q (w 0x1af43ce405f80be 0x11402f82670fe2 0x1643aa80290992 0x9400d84fb00ba) (w 0x39c3bc8616808b 0x4d402887a510ca 0xa41d880590bc2 0x6c27d875500ba))) (q (q (w 0x14600d874b004a 0x1d2c02fc0e71ac9 0x1eec0288415003e 0x17402c87550052) (w 0x114012801b09f6 0x1fe400d84c90fd6 0x13ec012821d0036 0x2d6c02140298036)) (q (w 0xa440b40459086 0x6c0aa40298036 0x6e00d87f90052 0x1fcc3d688650f85) (w 0x1e74559871a8053 0x20c42734051821a 0x6e262801a80b3 0x138c383810d0e35))))) (q (q (q (q (w 0x1dc175407385c2 0xb7c24488950c6e 0x54012871b1232 0x46a03ccc990996) (w 0x2460738731083e 0x244063c489165d 0x132c00a807901ce 0xa6401f40799932)) (q (w 0x2463ce87230fe2 0x1e7c48f803f0e49 0x132c00a809100f2 0x16cc2868c02807f) (w 0x2ebc2bc80d50806 0x2d1c4e64079855a 0x1f0432c86950c3a 0x940ec84cb002a))) (q (q (w 0x16443de40d58f6a 0x1ecc5ef871d01aa 0x1cb206ac0250036 0x35c149859d1c4e) (w 0x132c00a8731083e 0x263a07ac013004a 0x3d416f8489127a 0x42601280d51932)) (q (w 0x263c32580d30bb5 0x46e39282df1c16 0x1fb407982931c4d 0x1fc4133898f01ae) (w 0x5407a810905be 0x326406a811b0996 0x943cc8013004a 0x59c3e040d58026)))) (q (q (q (w 0x132c01fc03f0f2e 0x6c02440f381aa 0x1cb406387fa8093 0x3cc1b180670f26) (w 0x132c00a802501aa 0x6ba033cc990036 0x8dc44884f9176a 0x132c06ac2a3142a)) (q (w 0x4aa079c01b0026 0x21d40af85ff083e 0x132c00a80c701a6 0x326439587eb05be) (w 0x2dc207ac7bb0ff2 0x2aa4458808506c2 0x1742b88be70aba 0xaac00d85e1102e))) (q (q (w 0x3d4090886d0026 0x132c012801b01e6 0x15e4228852481e7 0xfa07ac2ad175e) (w 0x132c0a6806701e6 0x1cac16f858e807f 0x1eec74281f11cce 0x19c079803f0242)) (q (w 0x53400d84cb002a 0x19e1538762807f 0x6d412180ef1ce5 0x21b46de8223010a) (w 0x764080801b0996 0x19c079c013004a 0x352033c013004a 0x132c00980250036)))))))) (q (q (q (q (q (q (q (w 0x389410281b281ab 0x27140e580ef0516 0x40600982a71952 0x205c0fc882d0441) (w 0x205c080886d004a 0x19c01280d50996 0xf4c3e040678036 0x132c00a87b50f2e)) (q (w 0xb841d940d580ce 0xb8403b88948203 0x6c41484bf0c2a 0xa2084c135004a) (w 0x1a54346861d0202 0xa626580150036 0x371c11e89fd1351 0x2e641d781b7128a))) (q (q (w 0x13dc19d87550c2e 0x24640c3841f10e6 0x46e012801b0996 0xbdc2be808b15d5) (w 0x22e00d85e116e6 0x42401483d307c9 0x22c26580150236 0x31bc04588008053)) (q (w 0xa43cf891f01ce 0x33ea014c4cb002a 0x17432d8109839e 0x46e00d87a709ee) (w 0x13dc02e810910d9 0x208202ec01b0996 0x9408d805d07a6 0x42601484cb002a)))) (q (q (q (w 0xa4084805d0ff5 0xfc033802501aa 0x1f9402a879c8053 0x19c26580150052) (w 0x1e941e9881a8053 0x19c01484cb002a 0x1eea014c0290ff2 0x6fc03c40498092)) (q (w 0x4c012801b0bc2 0x141c235834c80ab 0x6c009825d096e 0x185c080882280f3) (w 0x35600d87a710ca 0x17403c87fb0fda 0x54012805510da 0xa402481210996))) (q (q (w 0x1e600d803f00ce 0x48400985e101e9 0x13e456140f58036 0x132c19985751626) (w 0x156406a41018036 0x942ac87fa81ab 0x42406a87ea8213 0x1e407a886d0202)) (q (w 0x19c01481210092 0x132c00a8025007e 0x2c5427c40298036 0x132c50a82371c76) (w 0x220a01fc01b0026 0x12604d84f9079e 0x1bc6ca81f70446 0x33a4079803f10da))))) (q (q (q (q (w 0x11840be80250a92 0x132c44e826b0036 0x24ec1e184b8807f 0x2b2462587550356) (w 0x6c27b833b1732 0x4c06581bf004a 0x11840be8d610116 0x19e014889d0036)) (q (w 0x26c48783491105 0x1bc4dd816902e6 0x73c45f80c30566 0x2e5411082230462) (w 0x11840be802500ce 0x132c44e826b0036 0x1f2c014803f0026 0x1746b0403f8052))) (q (q (w 0xfc014802500aa 0x7dc02481e280ab 0x88c5c8806f1b2a 0x48402a80f510da) (w 0x118444e826b007e 0x94265802902fa 0x7fa014c01b0026 0x1fb2014c0290036)) (q (w 0xfe39681871412 0x2140d540498236 0x234411188f101de 0x6c00981d90a92) (w 0x15f409c8bd480ab 0x132c2f0847105de 0xfc0b2405d8036 0x740dd805d03fe)))) (q (q (q (w 0xa402a897d0996 0x266a01fc0250036 0x9ac111405d833a 0x12400e4067804a) (w 0xa402a897d0996 0xfc0ff80250036 0x22241cb403f8036 0x76c28d83430a4e)) (q (w 0x26d44458331010e 0x1544be81bb05da 0x2ae444540498036 0x132c43681f505e2) (w 0x1e72024c0490036 0x2d9c0f2803107a6 0x73c033889d0c0e 0x7401f897d0092))) (q (q (w 0x9400d84cb00aa 0x20c02e40318052 0x3142868223007f 0xbc1c385b3000e) (w 0x11c45d78579055a 0xa426585e11472 0x94018801b0242 0x206417d40498026)) (q (w 0x1b600d812100da 0xb4409282db0651 0x16c4149855d177e 0x6c23085e10b72) (w 0xfc4dd406f83ea 0xb4462b814b015a 0x16cc2ae8bbf05c6 0x1a543298df30526)))))) (q (q (q (q (q (w 0x1434037841509a6 0x2ae423085e118fe 0x484265886d03ea 0x124036896f0036) (w 0xa40188013004a 0x34474b8a66807f 0x6c00984cb020a 0x6c58387fc80db)) (q (w 0x26642d3840280df 0x4140ce804100da 0x48443681f500de 0xa400980250036) (w 0x9ac4c440418996 0x2ae401f80a50082 0x132c024886d03ea 0x4c0148025009a))) (q (q (w 0xfe00d80310242 0x28e42a78387175d 0x6c00984cb0bc2 0x25f455c86988083) (w 0x32ac0fa804d102a 0x21b4009802505e2 0x132c014803f0082 0x4e00d80310242)) (q (w 0x159405d89650295 0x8ec27c8c2b12da 0x13e2018c01b08e2 0x132c50888a501ca) (w 0x7d46a681f50036 0x6c01fc4cb10da 0x17442b240418062 0x229c49a82ff0176)))) (q (q (q (w 0xe4451381b3172e 0x13e410189ad010e 0x25940dc80310036 0xa401280ff0082) (w 0xbb432a40318026 0x10600d84710476 0xa40098031007e 0x2e5a01fc01b004a)) (q (w 0x13e44d680871bd6 0x2594303866a8093 0x940148013007e 0x9145b38604809b) (w 0x2594024804d000e 0x10400d803f0242 0x9401480130062 0x1544be87fa800f))) (q (q (w 0x6c0038029004a 0x1e26480070ff2 0x90c077813d1671 0x388442140138796) (w 0x1e26280068037 0x26f2014c2df0e0d 0xc63d5882905c2 0x10c201fc0d3131d)) (q (w 0x18fc637889f0526 0x1c1a020c8470c2e 0xfc020404985c2 0x1d3a01fc13505c2) (w 0x363c0e3815704da 0x13dc52b88fd082a 0x55c00a40419002 0x102026c0d301ce))))) (q (q (q (q (w 0xa6409a804d18de 0xdc05b81048083 0x9202ac123023a 0xe400a403f807e) (w 0xa1406c870e8073 0x1b620a87ff14ae 0x107c11582990969 0x125c1cd406f9232)) (q (w 0x1dc1b24079800e 0x17fc2fa884710ca 0x4d43d580310c86 0x21e0d48b248063) (w 0x2542045c23d13f9 0x38cc0d780850d9e 0x1eb2042c0071b7a 0x212020c8290082))) (q (q (w 0x9204dc32d0db6 0x34636c80c5811e 0x35620a891b1b31 0x20c279852f12a1) (w 0x94072c419049a 0x79207ac6d901e7 0x5207fc02503b2 0x35c20a841f1236)) (q (w 0x94047815d0dc2 0x19a4376408f81fe 0x34401f802501ca 0x39436f40d1811e) (w 0x23e04780d1004a 0x1f0408a80d70f69 0x5640a740d181aa 0x541d8805f00a6)))) (q (q (q (w 0x3563d5822b0ffe 0xdac06a806d1235 0x1eac41086eb0106 0x23c0688135004a) (w 0xe406b406d800e 0x1b5c37083d30073 0x3346d240d59a0a 0x14a406988830e36)) (q (w 0x24641d88d6500f2 0x247c00f8097002a 0x4d4149829912b6 0x7c0698ade819b) (w 0x1e7a07fc91b0b8e 0x54037805f01ae 0x35404180cd01fe 0x94068813500da))) (q (q (w 0xa6401c406d811e 0x1fc43f2879d07a6 0x294a01cc08f00da 0x6f44ad806d8e5e) (w 0xc409a822b0dd6 0xe7a018c7c10f56 0x1be003891b065a 0x39c1fe83510cf5)) (q (w 0xcd418f80150762 0x1b641d380830736 0xe43cb8115004a 0x1b2066c007011e) (w 0x246c00f843d0456 0x1b5c115890a80db 0x4d4682806d002a 0x1ce40de87ac80db))))))) (q (q (q (q (q (q (w 0xec403c878100e6 0xcd44548015063e 0x1b41d380250106 0x23c01880cd026a) (w 0x1c02018c0070072 0x3740cb87f311e6 0x345418f80911326 0x20c19a88a9002a)) (q (w 0x1e7414c80250dbe 0xe401887b30fe2 0x2272018c007011e 0x2cdc1ce4039818a) (w 0x941a78a790106 0x164c64e84630c72 0xe403f891f01ce 0x375c44e80710762))) (q (q (w 0x6242488de91b26 0x1b600380310012 0x189448a80ef0021 0x1b340298dbd044e) (w 0x93407284f109e6 0x1b407a802503b2 0xc400484910762 0x23e135861a80e7)) (q (w 0x1f5a048c6d90df6 0x341410f8c9d1306 0x24248817d0d9a 0x162066c07f0456) (w 0x1e41cd8415064a 0x9406683a70106 0x39c03a8091026a 0x5f41d8807300fe)))) (q (q (q (w 0x240c281810922 0x166003806d0062 0x374436f808f0e01 0x5f40c2806d00b2) (w 0x1ca401240318062 0x1b6281891a80b3 0x34c042831f1209 0x35c1498b171426)) (q (w 0x543fd80eb030e 0x1c04d88230bc6 0x4d401f8821004a 0x1ce01880590f7a) (w 0xc403981110f79 0x1e6334882280eb 0x1cc0888075007e 0x1643f640738062))) (q (q (w 0x3f2039c0730062 0x171c04b84530016 0x160038083000a 0xc4088807301a1) (w 0x216078815680eb 0x30c0c988ff0245 0xb8416f8041132e 0x1064ad82931276)) (q (w 0x30c0c980550acd 0x31c1608997044e 0x1bac42888eb0082 0x4d4149895b010a) (w 0x185c31f81110ffe 0x2e643aa8697108e 0x1cc3d5804d004a 0x1c01884f700ea))))) (q (q (q (q (w 0x1bac428816e80ab 0x71c1138b23127e 0x9402a88fd14a6 0x1cc27b87ab009a) (w 0x1c03a81350062 0x24b40d28d72809b 0x5400f86d70082 0x1e843ad80850142)) (q (w 0xa644ad891f053e 0x1d409a80730222 0x13dc3aa8b99009a 0x246406b40418062) (w 0x216415740558f3e 0x21944858619044e 0x5409a84f700aa 0x2140208024810b))) (q (q (w 0x13dc03a804d00da 0x10603980310222 0xa643d3404d8f7a 0x9400286e080eb) (w 0xcb420a807501ae 0xf4c3fd40859236 0x5403a80550123 0x1040398821010a)) (q (w 0x9400286e680ab 0x31bc03c4005865a 0x5403a87a701ce 0x13402a8821000a) (w 0x52002c0730082 0x1f94036804187a6 0x1fb43f8811109ee 0xc403980050f3a)))) (q (q (q (w 0x2c8c2a18824800b 0x13647584f716ba 0x113202ac03100b1 0x1b9a036c5e70966) (w 0x15602a8073818a 0x13dc5ec808b10d9 0xb0c11484a480eb 0x1d40f382e1113e)) (q (w 0x18d42ff863f02f6 0x71c0e78cc70c72 0x2e643aa804d0382 0x1fd448f802510a2) (w 0x37a46eb889d00e2 0x5f408884f71b96 0x39c0c4803108c2 0x24248805500fe))) (q (q (w 0x186a02ac007000a 0x168c373870b0106 0x5f40c280551b9e 0x16018800508c2) (w 0x31ca018c007150d 0x245457d89bf0172 0x3a8c0d7405583b2 0xd7c1268055172a)) (q (w 0xe3202ac005004a 0x1dc3ca4075800e 0xfdc398840d0d56 0x120437e801501ce) (w 0x8ac0128075066e 0xd743e087ab0ffe 0x21607380f680f3 0x383c18a80770d55)))))) (q (q (q (q (q (w 0x2eec3d684a90e36 0x1a3c30e80850f2e 0x5420f86590d2a 0x2161ae84810dfa) (w 0xcdc045c0750049 0x2161ae8085012f 0x38dc4c988df0e49 0xcdc37e801501ce)) (q (w 0x247c115802500ea 0x1e404287b50f3e 0x156002835d00aa 0x6ac1e5893b18e5) (w 0x13dc4d085df1732 0x141ae835f00aa 0xa1c0dc8c4280ab 0xd640ee86e91872))) (q (q (w 0x13dc2af8abd1b46 0x15cc0ad40798e52 0x89439f8c590292 0xd7c1ae849d0bce) (w 0x1df45cf4085800e 0x1b5204dc0071056 0x97c19b83a700ea 0x1402a835d0136)) (q (w 0xc941d2839480ab 0xdc74b4075800e 0x21dc19b896b005e 0x141ae8075081a) (w 0x376c6e5800902fa 0x2e60038055113a 0x128c254846906ad 0x132061c4f71bb6)))) (q (q (q (w 0x13dc03c81dd148a 0x7544fe85f680f3 0x23ac02682470f0a 0x1e42ca84f7148a) (w 0x1a843b68037150e 0x5f400280c317fa 0x62444e8ddb1b96 0x13600380b900aa)) (q (w 0x11a03cc40d066d 0x11e6e2818b0006 0x25e24f835d012d 0x1540268181008e) (w 0x9340124047800a 0x3e40d4404d89e6 0x156337835f164a 0x2e60ec82351a11))) (q (q (w 0xa643fd841f0079 0x1e9c2b780151042 0xf602384f3009a 0x28d2026c0471041) (w 0xd7c1e280551ade 0x30e00385e280ab 0x6bc07582931425 0x30c2f5860d01ae)) (q (w 0x11c20f878f1b7a 0xf402a801506be 0x11c3fd804d000a 0x152400981c080ab) (w 0xf402a8dcb1bb6 0xdf2009c00506be 0x156069891b082a 0x71c269863304f9))))) (q (q (q (q (w 0x29743d48b6b0902 0xa6451a80d300aa 0x246c04c83c5082a 0x11c3d34055800e) (w 0x541e980130133 0xf4026801300aa 0x373c02387fb000a 0x54c40f4013808e)) (q (w 0x28ba01ec4990936 0x12742f383e70b96 0x11c039404d800e 0x3162558a2e80ab) (w 0x31e00380831189 0x4a066c80510fd 0x262068c0071246 0x11c3de409980aa))) (q (q (w 0x37614c882081ab 0x35406e89931045 0x15bc00a809901ce 0x35602380d109e6) (w 0xf648d803d0199 0x2343de81270e59 0x108c19040cd92ae 0x195c5c783fd0cca)) (q (w 0x41c0d08019075e 0x23d44838125198e 0xb84325808d0b7a 0x1ef441088231b06) (w 0x39c06e80cd093e 0x35404c803d002a 0x4c023800501a2 0x15ac1708a76807b)))) (q (q (q (w 0x1ef464e88230c6a 0x124407380dd1042 0x13402a807f0012 0x11c009803d02fa) (w 0x1134366404d800a 0x156003817d032a 0xd7c3c78b950045 0x118424f80c50d42)) (q (w 0x4c01e817d009a 0x160038047000a 0x1eea009c0070c51 0x17fc3bd4023800a) (w 0x1b2a01ec1350bea 0x1922026c8f50c7a 0x1a2c2fd84d5090a 0x10b401e8077009a))) (q (q (w 0x35c401876f0852 0x8ac14c870705ba 0x4d43c680130f4a 0x8c40d87f90fd6) (w 0x1c07d403d800a 0xf1c18d8314809b 0x54197866b066e 0xa6406b83d3108a)) (q (w 0x206c3c680130f4a 0xd741af84fb148a 0x1401e87f9000e 0x17ca009c005102e) (w 0x95444f403d8182 0x193431e88d5123a 0x68a04cc2e10c96 0x2643d0804b13ee))))))))) (q (q (q (q (q (q (q (q (w 0x121c73f8049154e 0x126170856b026a 0x9204ccae10fd5 0x1faa026c005009a) (w 0x107c00a804d0092 0x206c2b582e10132 0xd7c3354049800a 0x20740248afd080e)) (q (w 0x4c00284fb0f76 0x205a009c0050ff2 0x212009c013000a 0x19a440e404991f6) (w 0x52026c013000a 0x2afc08f4085887a 0x1064041834f0c36 0x1fac38486e50332))) (q (q (w 0x36f45da866b15fa 0x13ec14c82a10f4a 0x205c3c6881b0b76 0x15ac3dd82e10a72) (w 0x14009804d1036 0x13600381d68027 0x122041c0070c45 0x94c00040499402)) (q (w 0x171430b863f113e 0x4d41708c6f108e 0x2d540538a048003 0x20ec31f864b113e) (w 0xd3c20c40998c2e 0x15a44258102814f 0x89c393856509f2 0xf1431f891d0582)))) (q (q (q (w 0x117c541856c8183 0x185c41d89450d16 0x1fe2062c007090e 0x248c003878d0c52) (w 0x33d408b40d1800e 0x89c0f8802d0af6 0x5dc16082c300ee 0x192c069883b0c7a)) (q (w 0xf6a06ac303011a 0x2164401876f0bf6 0x177206ec2990c32 0x884191843b0a0e) (w 0x5dc0698077005a 0x210407580dd02ea 0x35416d82dd12b2 0xa6409a88170f1a))) (q (q (w 0x206c3fc80410f4a 0x8c00287a50026 0x15a42cc873e805b 0x256442c85d90492) (w 0x2a74046861905b6 0xe8c356801501ce 0x4d414c802d0bce 0x206c06887eb0f4a)) (q (w 0x207400280130046 0x1404026402d800a 0xf4c06b87a50526 0x24b420f86950c3a) (w 0x20c00a80490ff2 0x1440d878d102e 0x1440e8013005a 0xb42dd8a86805b))))) (q (q (q (q (w 0xfd42cd4041800e 0x17e42318671076a 0x1234245804b145a 0x18f453f88590586) (w 0x2d54325864d0c9e 0x17d43418293002e 0x34c04c8875051a 0x90c401876f0002)) (q (w 0x36f45da807d0142 0x4d417082771282 0xe640b74001902e 0x10f43fb80cf1746) (w 0x34c073872f002a 0xa647038c6f00ee 0x206c02080010f4a 0x4c00280250fd6))) (q (q (w 0x6003802d0046 0x14ec0598c49035d 0x17142ff81f110ea 0xbc639812502ea) (w 0x5e1ae835f01a6 0x126092807711c9 0x90c24c8ac50ac9 0x5c6d183370796)) (q (w 0x5e1ae835f1b7a 0x12e27281250181 0x542de80491539 0x192c326883b0096) (w 0x10400b87a51b06 0x43c688171036 0x8c01685bb05c2 0x186a000c013000a)))) (q (q (q (w 0x1b943958cdd105e 0x6243fc818102fa 0x2a2a000c001000a 0x33a44334013800e) (w 0xaa42c440179b2a 0xb622184c68047 0x1162020c1af010d 0x126003891b086a)) (q (w 0x159a025c5771449 0x1b9a026c02f15d2 0x1cb42478a17014e 0x325c70d407d8fda) (w 0x36fc26b81350d2a 0x330405886dc8107 0xd0403a8c730ce6 0x5f4206813d064a))) (q (q (w 0x1e5203acea306ba 0x39c04240878902 0xdd443f40858e5e 0x12204ccdff06a6) (w 0x1c20840a1887e 0x2c600384ec814f 0x11ea060c0070735 0x1c23c40cf800e)) (q (w 0x3560038a3a81a3 0x214206bc0071339 0x1c28240dd800e 0x3ae00386a081cb) (w 0x309a077c0070e91 0x1c2f740f1800e 0x3de00389b681eb 0x224a07cc00714bd)))))) (q (q (q (q (q (w 0x1c1ce40fb800e 0x406003838481ff 0x3632081c00706e1 0x1c59d4105800e) (w 0x4560038e2a8213 0xae2051c0070145 0x1c73d4117800e 0x48600388c48237)) (q (w 0x3a32091c0070d9d 0x1c5ff4127800e 0x4b600389608257 0x652098c0070291) (w 0x1c2a84133800e 0x1e00380348273 0x26c1ae835f0261 0x6bc6e0403586ba))) (q (q (w 0x4c60e680248137 0x920a4c5350049 0x214c01240dd81ba 0x53e5e68024829b) (w 0x92080c1010049 0x36740124105820a 0x556445802482a7 0x920acc85b0049)) (q (w 0x1e0c012415b9bfa 0x57e638802482bb 0x920b2cab90049 0x3894012416787ae) (w 0x5ae615802482d3 0x920b9cb990049 0x2324012417b972e 0x6365f98024830f)))) (q (q (q (w 0x920c7c7df0049 0x724012419396ce 0x6663438024832b 0x92093c1270049) (w 0x4b4012419f909e 0x68e1858024825b 0x920a8c1510049 0x1dfc01241a583c2)) (q (w 0x6ae1878024834f 0x9202bc0570049 0x8c0124017802e 0x2e605c80248047) (w 0x92063c0c70049 0x24248402580fa 0x6c64ca8b4c80fb 0x6ce2788d4109ed))) (q (q (w 0x4c0dfc0010e95 0x640d0803c8387 0x664218043153a 0xfca01ec35d00f1) (w 0xb843f58043890e 0x101c573833680f3 0x1e440e41a186ba 0x70c3fc81a100f3)) (q (w 0x1f2c0e4c7bb09f6 0x18fc44f881c8397 0x8ac0e181750c2e 0x271a0e6c7eb026a) (w 0x10fc331833907c2 0x34c0738085003a 0x9dc0d0874b039a 0x72c2f484fb0386))))) (q (q (q (q (w 0x152042c7bb037e 0x5f42f480df81be 0x17a406f81a6839b 0x2140be81bf0396) (w 0x740168708810b 0x9dc06980e701b2 0x4942408b2e805b 0x37e1ae84e510fe)) (q (w 0x23940678077010d 0x17ec01d408786ba 0x1a2c14a80cf87e6 0x4940ba883b011a) (w 0xb406f801d010e 0xb8413b876f1006 0x207404281ff037e 0x1eec3fc80790386))) (q (q (w 0x2b5c0df402d8386 0x6fc56b87cb005a 0x2a740928086805b 0x37e14b84cc810b) (w 0x185c092863f16fd 0x1d4c4008085010e 0x219446d889e82eb 0x72e550853a8387)) (q (w 0x19042ff85fd0089 0x23dc53140458c86 0x49409c41cf8606 0x74607387708273) (w 0x1d443a2841f00c1 0x1d120eac01d03a7 0x18648d841500c2 0x9dc016804703a9)))) (q (q (q (w 0xb4023827700c2 0x184037802c80c3 0x348c12784e083ab 0x742f384b30266) (w 0x25ec6c141d78ea2 0xec40eb87530362 0x9dc00e80970e86 0xa438941d78ea2)) (q (w 0x1cf40eb80351b36 0xb40238751179e 0xa613b81d500c2 0xb12030c0750255) (w 0x71431f869b026e 0x7c45ab842f0c6a 0x3a45998b81038e 0x2ac03e826b0456))) (q (q (w 0x107c00380610e86 0x1f444e8ddb0e8a 0x9dc3a88bcf0052 0xb402387350e7a) (w 0x11b415b83d0800f 0x1d443a981b105c2 0x179c259805480eb 0x1f404b874300ea)) (q (w 0x37442f3807480ab 0x1c02a81a7006a 0x1f401680470e7a 0x11c60e40078052) (w 0x246a003c007005a 0x1c01680298886 0x8ac03880df0e06 0x4c00340478f6a))))))) (q (q (q (q (q (q (w 0xb41ea800680ab 0x1cf46f4808480e3 0x37a431b40758f6a 0xafa03ac7b500ea) (w 0x11d43a282e1008a 0x376a022c22b02ea 0x120403a804500c2 0x22c0f88da3066e)) (q (w 0x6ac02a835d0a6e 0x12541f94045805a 0x9dc022801c80c3 0x1542a58071008b) (w 0xcdc37e804480e3 0xb403883590116 0x40c4b98dfe808b 0x1c402a802d008a))) (q (q (w 0x1a2c6f48e60808b 0x121c1d8845d11aa 0x1543da87c30f66 0x1fcc6b58e2880e3) (w 0x39843a1407d8ea6 0xadc27f80190e8a 0x19042ff86910bfa 0x1f417082bf0c86)) (q (w 0x74038822b00aa 0x7c43ec825104ee 0x1540038c4b02b2 0x1fca00cc045005a) (w 0x33a03ec75301c6 0x73c0b682950d2a 0x1f9c3a187671a2a 0xb841158277003a)))) (q (q (q (w 0x10e1708043010b 0x10c3a281c30fc9 0x8ac13b801d00fa 0x15400c804389e2) (w 0x9dc00e834f00e2 0x236415f4019808a 0x4d460682e108ba 0x25e1d8822b1c52)) (q (w 0x14c3538c0d0ba5 0x7c429984f10366 0x375c0f383b1012e 0xd3c03880190456) (w 0x74016804500aa 0xc7c07f401984ee 0x241c42183fd00ee 0x135434a868b0c3a))) (q (q (w 0x121c39e805381ce 0xec402a87c30f6a 0xb41ea801d0f66 0x25e6f48277000e) (w 0x6ca055c5111665 0x1f40218dd7068e 0x13c40f880970456 0x7400c85310a6e)) (q (w 0xb4003827707aa 0x6602a854b008a 0x20a04bc3b11be1 0x11c20a844300ee) (w 0xb413b891b0142 0x2143f24047800e 0x70c37640838fe6 0x1b44023801d0106))))) (q (q (q (q (w 0x37436c822b04ee 0x227402a80450032 0x1cca00cc01901ba 0x21c073813d07ee) (w 0x1b22022c4750ea6 0xb8407385c302da 0x1143fa88010e8a 0x7424080750456)) (q (w 0x22c1ea81b5066e 0x9dc1af835d0a82 0x221402a8007005a 0x11c36840458032) (w 0x1c41a78052808f 0xf5439e801d0762 0x1ecc36c848701ba 0xb413b87b50f86))) (q (q (w 0x14e0228055000e 0xb4050826b008d 0x11e0298045000e 0x1884657841d0905) (w 0x71409a805f01ce 0x1fcc03e87530762 0x20a02fc22b1026 0x9dc00e822b0386)) (q (w 0x30341d881ca80e3 0x17c17080710e86 0x9dc00e8019110a 0x11402380530086) (w 0x1c43a2404380aa 0x11402a80431002 0x2e02021c04700a6 0x11e44e804584d6)))) (q (q (q (w 0x2b5c0218019110a 0x7340d34019800e 0xf0c53340438bd2 0x21bc0a4816e80a7) (w 0x368c026815700a6 0x68430481731d3e 0x5c4029c4f7014a 0xb400c8277000e)) (q (w 0x660cb806c800f 0x2082016c007102d 0x143a640558122 0x1c2a002c007005a) (w 0x12403b874d0d82 0x17e27980a50a46 0x191a036c0130009 0x5b42fd86950076))) (q (q (w 0xa543b988070ff6 0xee11582e1039e 0xec38585e90265 0x743c981d10e5a) (w 0x1d34000805f0afe 0x1b4411802d04ee 0xee00387bd0456 0x373c3a680430001)) (q (w 0xee003803b00bf 0xc2038c0070f79 0xefc1f8407580da 0x31c2bb84a30892) (w 0x1b4003882280fb 0x36463787ec8107 0x1c2c04c874d052e 0x1b9a042c02907aa)))))) (q (q (q (q (q (w 0x39c03680cd00fa 0xb40418085003a 0x1c01d807100ea 0x89c62a408784ee) (w 0xefc02580030aca 0x9ac090807d0aee 0x20c04382930dce 0xec0388075005a)) (q (w 0x4e4046407d800e 0xfca043c2e116aa 0x26617080071a86 0x35ec3858297010d) (w 0x1b4073809900fa 0xb40418085003a 0x1c01d807100ea 0xb84030407584ee))) (q (q (w 0xec03a8c9a80c3 0x373c00387fb005a 0x20ac39f402d800e 0x334149804b004a) (w 0x208c2f4844f0266 0x1b9a012c8170042 0x1c0168005115a 0x12c31680cc8097)) (q (w 0x255400e8793004a 0xec13b874d102e 0x1c036802d00e2 0x16003805f000a) (w 0x3aa003c30714a1 0x152407d4025881a 0x4002873b0e8a 0xee00287a4805b)))) (q (q (q (w 0x346c025c97f1665 0x401680050e76 0x205a02fc013005b 0xaac44d406d8392) (w 0x1eec03c87f880e3 0x368c04080f506ba 0x1b406180131d42 0x205c01d802d0a92)) (q (w 0xa342d0856480eb 0x368c1218ea30796 0x1e606180130a92 0x1e427c855f0021) (w 0x18543f540798a92 0x1dc3dd86e1103a 0x4c53a80790da2 0x9ac016806d0076))) (q (q (w 0x9ac008403b80ea 0x1843d6401194ea 0x1aac01e83150e36 0x22c546835d066e) (w 0xf63d3879f06ba 0xab4527805701c1 0x17c06d4057888a 0x1e5c3cf803d0f3a)) (q (w 0x378201ec03b000a 0x346c008800f110a 0x36a453a80b9054a 0xec01e80230a92) (w 0xec01e8073005a 0xf5418880488047 0x2a435b82e48093 0x17e12183cb00e2))))) (q (q (q (q (w 0x6bc0d6804d1ce5 0x1362a4835f00be 0x17e01d8da90079 0x5e441d864b0979) (w 0x2a4739829301a6 0x9ac36880110486 0x15243de805f00ee 0xb4011801300a6)) (q (w 0x5a008c03b007a 0x372c0e0826b142a 0x240828549113a 0x373c002801100fe) (w 0xe403f40098022 0x260088009000a 0x1cfa008c1bf15ae 0x8bc02b8e990b02))) (q (q (w 0x842f487971b36 0xec439d8001003e 0x43401a81110f3a 0x24008806f002a) (w 0x123c0274017800a 0x7c00b87ad00a2 0x4088879d0bd2 0x1c6c3cb873b006a)) (q (w 0x440378015021a 0x143d380050012 0x16407986d0802b 0x4400a80090002) (w 0x12a00bc00915ae 0x54000cd1b0002 0x66c05840238022 0x2e415585af01ca)))) (q (q (q (w 0x38fc1358a750712 0x15242798da90322 0x842f48015002e 0x8600880090046) (w 0x1b44376803f0dbd 0x19a43de8da904d6 0x240118021009a 0x5600a80170022)) (q (w 0x1fc00480430001 0x60088005002a 0x87c36680190315 0xf243e3400582fa) (w 0x1a443481ae8013 0x3b41ae8b8101ae 0x1a427d8001170e 0x2008c00106ba))) (q (q (w 0x8ec00040158472 0x661778000802f 0x2010c2ed0001 0x229c0004023970e) (w 0xd60a38000805b 0x201cc1450001 0xb34000403b8286 0xfe1648000807b)) (q (w 0x2025c13f0001 0xb44000404d8276 0x14616a8000809f 0x2029c2d30001) (w 0xb64000405785ea 0x17e167800080b3 0x2030c0650001 0xb1c00040658112)))))))) (q (q (q (q (q (q (w 0x1be179800080db 0x2038c2f10001 0x3b400040738596 0x1e64c3800080eb) (w 0x203ec7fd0001 0x20e4000407f910e 0x20e5cd80008103 0x2042c9db0001)) (q (w 0x31b400040879792 0x22e51c80008113 0x204ccca30001 0x153c00040a19caa) (w 0x2c607b80008153 0x205cccd70001 0x55400040c782a6 0x33e6f58000819b))) (q (q (w 0x2035c06b0001 0x2ac400040d78f62 0x36e0ad800081b3 0x2049c0930001) (w 0x2d14000409d813a 0x37e0ae800081bb 0x2070ce530001 0x83c00040e382be)) (q (w 0x3a627e800081cb 0x2075c1170001 0x391400040ed965a 0x1a6034800081e7) (w 0x207ac4bb0001 0x27c000400d801a 0x3de5138000813f 0x207dc16b0001)))) (q (q (q (w 0x61c000410382f6 0x4460c68000820b 0x208bc6890001 0x20340004095812a) (w 0x4ae53280008243 0x2099c1930001 0x66400041358632 0x4e60cf8000826f)) (q (w 0x209dc6310001 0x4bc000412d825a 0x4f66c28000825f 0x209fc1510001) (w 0x5040004143834a 0x646380008283 0x205a0a2c8691701 0x173406141478022))) (q (q (w 0x205c27d809301c2 0xce01981148293 0x52408ac105102d 0x804035414989f6) (w 0x376c44e813300ae 0x54601188168267 0x5a40378131117d 0x4ac0288059035a)) (q (w 0x52403a815100fa 0x1640a281ac8263 0x4c4018414580fa 0x5dc03b80e48263) (w 0x27c325883b0293 0x4943a587a50532 0x5440988817031e 0x5a44348032813f))))) (q (q (q (q (w 0xce027807f005a 0x11e0a88047013d 0x13ec08a409f8026 0x45c0674115813e) (w 0x3140a4411798ae 0x740738b2e818b 0x20743f58487018a 0x45c092874b0f4a)) (q (w 0x8c0a28075025a 0x45403a809f028e 0xe040b74047808e 0x151c5c080a7115e) (w 0x584038859f005e 0x159c43c893f02c6 0x2c1c01f814b0ac6 0xbe06181450066))) (q (q (w 0x4e2019c047102d 0xce3fc80330312 0x8c2a480f9031d 0x6da01fc0330ff2) (w 0x205a023c04b009a 0x9ac05c403f807e 0x13ec0968816813f 0x1f6415288ba814f)) (q (w 0x2e60f680610436 0x28201fc0a7007d 0x3aa037c00f00de 0x41a019c033007e) (w 0x41201fc499077e 0xcc40b84fb0cd2 0xac6cf8102814f 0x29c0a880e51bc2)))) (q (q (q (w 0x19a4019402b902e 0x1340dd82fe8067 0x7ac0718ae51d0a 0x205c01580330046) (w 0xce0268ae48057 0x53c14440a788c2 0x6462b80d71c96 0x414011804f00ae)) (q (w 0x4f4063804f042e 0x3ac27d80e11d3e 0x8c01585490022 0x1dd41e089128023) (w 0x205a015c5e7093a 0x1543d340118022 0x13cc008856f003a 0x15604e8dcf013a))) (q (q (w 0x208c14c856b0a71 0x3a401587a71042 0x15bc0298a8105b6 0xae04e84f30022) (w 0xb6c046c1290119 0x600080530e5a 0x15ac1a886bb0b2d 0x1fb414c80011046)) (q (w 0x1e9c410874d0f26 0x442b7801d0056 0xae02a809d09e6 0x1f6472488970329) (w 0x13cc030813b0152 0xae0158011013a 0x21a406080270a2d 0x4d4013c3070662)))))) (q (q (w 0x27400884f30056 0x1fb414c80008057 0x74c3d388210f26 0x159405883c9003a) (w 0x2742f585c90b9e 0x17aa000c0c300a6 0x606180010266 0xfe01f83cb0431)) (q (w 0x246c1e484330431 0x208471a85bc80ab 0x43409f8e4903fe 0x30c09082db013a) (w 0x14c3348055003a 0x163 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74961665777205029763178610),(1,17248256028),(2,16980385825),(3,15571148935),(4,1121514516863148146),(6,9731055646),(7,98967590600851),(8,230),(9,2072825),(10,12148170899),(11,12148170866),(12,16980091061),(13,26296202859673312393682958),(14,14362787926),(15,14564114486),(16,12685058205),(17,1925291),(18,986398280094212210),(19,136354945843335),(20,136904701567129),(21,9150404813560130781299),(22,98415552807026),(23,623997044066196829085317021810),(24,16913465568),(25,11409793179),(26,14698111115),(28,14698111123),(29,14698127515),(30,12013887643),(31,5111781306389864373956429594386546),(32,1040449721221595270),(33,16711950369),(34,1392785),(35,99516339675270),(36,136904701567118),(37,10537361547),(38,10537361555),(39,12617924778),(40,12617859226),(41,12617924762),(42,5111781308203474581406897107263602),(43,16980091037),(44,11946770586),(46,4543715363933071692003986176606342),(47,103366039781530),(48,1417387),(50,1400971),(51,1360017),(52,15772434634),(53,103365368561778),(54,12685041835),(55,139100301885587),(56,12684992669),(57,12684976283),(58,139),(60,12416622746),(61,1042420474522404676952757035030),(62,93468824330354),(63,12617859219),(64,136904365744242),(65,1540266),(66,134153036259442),(67,12416622762),(68,981896331814846620),(69,136903292002418),(70,27505276257740832270163990),(71,1013397887625928849),(72,8634085099338893549600),(73,15772123290),(74,16644923512),(75,284753715308082447078618554382),(76,139100369076378),(77,1117019710979915910),(78,15772041370),(79,1417361),(80,12617883795),(81,121510599196814),(82,136904701657289),(83,93468891168801),(84,12147990675),(85,127008828350606),(88,41210753663078865966847580070151602208),(92,136901479981199),(97,256),(102,103364630200434),(103,124805107114118),(104,120960977617050),(106,13959913611),(107,981883686357368988),(108,846776797584769139),(109,1058470171877277852),(110,9187293785461324038258),(111,12684951709),(114,1925262),(117,1499250),(118,819748601005752435),(119,1139531116342476954),(120,9298167934925336166493),(121,1135030261802688605),(122,1139510772894089331),(123,981888084269564047),(125,16443596981),(127,13557612686),(128,13557612683),(132,1121511768352768114),(133,103371201177185291808202822),(134,123707273224246),(135,127008022683795),(136,1135036310257631386),(137,9298275991626826653727),(141,13758939278),(143,1135043456009134108),(145,1053962172861079694),(147,15772205195),(149,12148097178),(150,16712032482),(151,129208119902322),(154,11476811910),(155,103364428873842),(159,1022409484927189106),(160,10552596003906742648863),(161,9298167893141075263549),(166,15503540393),(172,136904701657257),(178,15503540359),(179,127558852821161),(180,98417700552850),(183,14228750536),(185,15503999111),(191,554663030772336848386302378015),(193,27808651527870649867673622),(197,10470228001),(199,16644391032),(202,1117019716348854414),(209,1950149900264267798),(212,91819019944070),(215,124804368777350),(218,95117554827398),(219,99515601338502),(222,139103321661585),(231,26296350438138848754270239),(233,9150593966937865453598),(249,1032495794575179479080858001434),(255,933918),(269,11476983951),(295,117659959230487),(309,1187983),(314,75264635128894884081246356),(387,15503515783),(421,16644907145),(453,124807925784691),(469,127008760848519),(485,120410684416114),(486,981904030141407347),(495,1117019716349010086),(533,77682782078170451764469853),(555,633901773822844332282568081523),(560,10469916705),(567,1892487),(575,77380587561806885713281232),(604,41875225666782005104206695762565955729),(633,15705333875),(657,1040455773166182515),(662,114855701297610190408613948),(695,1117019716349255795),(700,136905640812658),(725,1269899),(726,34760011924706101771321366),(734,36573216047057574356574222),(767,3514655),(782,3547423),(803,9298212978613895528480),(820,2072801),(831,27808651527870649867649038),(841,75264635128894884081279129),(844,128652659474566),(863,120410080493710),(870,10201727009),(881,15101231313),(907,104576695600647841765367834),(944,8523377664980147126387),(955,9003029041347177382002),(968,215418191410521430734661664782),(969,128655074975767),(988,8043591158639566749851),(1004,98967590625448),(1049,1121498023584948377),(1053,3383583),(1057,10551929453568162258958),(1095,12684992654),(1102,15033565217),(1129,4612208486565724749856),(1154,26599578080260235488083990),(1155,3383639),(1158,1157564206549450866),(1159,963870386218524806),(1165,15503917271),(1168,66196068168295132548989075),(1186,3416411),(1194,136904701649111),(1199,8265123215508995563547),(1207,1135030266030686301),(1208,129206173802669),(1210,123159598211216),(1213,3039553),(1216,4612208486565456117789),(1224,1441218405239021600),(1226,1135043453391888414),(1229,455612715245090992391564951686),(1254,10551947455322220896270),(1306,127008023134358),(1324,26599578080272879938953242),(1338,1171595),(1343,1032495794575179479632694444058),(1358,10551929453568162258970),(1387,2040033),(1394,11409776786),(1396,98416425255046),(1409,1666526483470770226),(1425,127008761258150),(1431,3579082699059637731350),(1433,1360014),(1440,534854176828936409132123234440),(1472,1392782),(1478,1842040973782655010),(1481,1008892086827352125),(1494,950359589014364275),(1513,9445872510601138765996),(1530,537320986753730234229943689230),(1556,896308694488260742),(1559,916150590515340939752727003166),(1593,129207314825370),(1624,981868287690743863),(1636,10588822941716789379103),(1677,15503646887),(1697,1135035763588341853),(1715,136351656124446),(1725,1053965472469549145),(1745,1135036308512653446),(1762,10470162465),(1765,15033630753),(1767,15705309217),(1773,15033663521),(1776,1392806),(1784,26297162157928485549760526),(1786,136904701427881),(1796,15503655095),(1818,1359887),(1820,12765664862997775466522),(1828,15503532199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e4c3f682990119 0xc3d381ff1042 0x30c16d809d0162 0x14c3348055003a) (w 0x1b9c047870a80ab 0x5f423081ff030a 0x4334803f00aa 0xac029846f026a)) (q (w 0x210a000c09d0022 0x402c402b9c6a 0xfe0b981348003 0x15601184f30022) (w 0x2363f680970f4d 0x74c03b831f01de 0x179c0ca851d1646 0x15bc00e806d08ae))) (q (q (w 0x392405e802309e6 0x402a80150fb2 0x2c0a036c01100c2 0x68c5c686a90d3a) (w 0x15ac3b98807039e 0x1d343c988230532 0x392403687a71042 0x15400e80150fb2)) (q (w 0x18411380110ade 0x1b601184f30002 0xd2c13581190d99 0x39240b3819507be) (w 0x2bc00a80b50fb2 0x13cc030801100aa 0x4036817d0046 0x154237802c80ab)))) (q (q (q (w 0x156000801100ca 0x4ac008814d00dd 0x1862036c05501da 0x123c4c0406f80f6) (w 0x1d0c3a9899500f7 0x47c36b85bd1ace 0x30ba047c2db01be 0x16f43a9899112f6)) (q (w 0x23c0dc8111021a 0x31cc51a801d0062 0x1dc04a822704d6 0x2eb404982db01ca) (w 0x1b407680b50256 0x6008800100aa 0x9ac36885bd0f4d 0x2e0416d803180ee))) (q (q (w 0x15bc00e818f00a2 0x427980550022 0x9ac0388dc48003 0x4ac5c080ed001e) (w 0x602a800100a2 0x2006c1130019 0x602a8011029a 0x378418380750351)) (q (w 0x402a807d0022 0x2ccc28781228003 0x123c46940558046 0x1d0c3a989950e26) (w 0x2443d3406d9ace 0x1bc54e4075803a 0x11fc20a801f01ce 0x179c5e985870dc6))))) (q (q (q (q (w 0x13cc2b7801d00ea 0x1cc03081250e9a 0x13cc01381350072 0x7e00880010046) (w 0x1fb4037c9450e2d 0x1f654e86171046 0x47c047c74d0f4e 0x13401c801f0123)) (q (w 0x744108027026a 0x8c27980110ade 0x1d200fc001024a 0x24441084570bce) (w 0x4d401c804d003e 0x442b7801d004e 0x40398061024a 0x376a00fc02309e6))) (q (q (w 0x6043a64005800a 0x4d40268005023e 0x8c2798011004e 0x30a002c001003e) (w 0x7cc30b401f921a 0x208c3f68a9d05d2 0x1d4a013c0230f4e 0x9c6b3874300f6)) (q (w 0xc00e8569003e 0xe408780bb010a 0x4942378135019a 0x30c000803d00e6) (w 0x118200fc011000a 0x1cc008846f019a 0x16002801f0002 0xe401a81af00d1)))) (q (q (q (w 0x15c06c401f86ba 0x13402581b71b46 0xcb4093809a804f 0x3fa02bc011021e) (w 0x3dc04481690716 0x1a606d804f00fe 0x3d400c814d01ad 0x59400f802700d2)) (q (w 0x6600280010022 0x1dc13585bd0dad 0x15c00e806d01ca 0x9c03482db0032) (w 0x440b2818f003e 0x2e0200cc0050002 0x15bc00e818f0062 0x6404182db09e6))) (q (q (w 0x1c6a00cc011000a 0x185c3d6879d00de 0x3200dc1770036 0x376c0c58dc5037a) (w 0x6400280010066 0x192c4c887a6801b 0x1dc16d81771076 0x1b440c78b810106)) (q (w 0x1140978001024a 0x29c0088005001a 0x6002800d0002 0x1668d83df1c11) (w 0x346c27980231bc1 0x3ac0088001000a 0x23436840018002 0xf040788646800b)))))) (q (q (q (q (q (w 0x86c02a811b02de 0x17a404c85130a3a 0x5402982db0152 0x29403081590fb2) (w 0x8c27980110002 0x28c1e080d0801b 0xe0c1a985b702de 0x4459986bf0a1e)) (q (w 0xe3c21586468033 0x17a404c80230032 0x9c416d80790152 0x1f6409a801500a6) (w 0x4052806102b2 0x257c48240198022 0x34c34584d30e9a 0xf3408580bf120e))) (q (q (w 0x12018c01d082a 0x16dc02a807704d6 0x7400c896f0062 0x264006831f065a) (w 0x9bc05480790bd2 0x54061805304e2 0x13cc0ac87d9026a 0x18400880010046)) (q (w 0x36094807c800b 0x8c27981730021 0x12e42c282748033 0x227406480211242) (w 0x10c0528ddb1b96 0x5400880010026 0x6409a800502fa 0x8c27981590fb2)))) (q (q (q (w 0x1603080110002 0x8c2798039007d 0x5ca00ac011000a 0x7200cc02309e6) (w 0x11c001810f011e 0x4c00a8019026a 0x8c27981590fb2 0x14061812500c2)) (q (w 0x46200ac0010022 0x20cc01b80cb0756 0x376c6e5889d008e 0x30c2f4801502fa) (w 0x13cc0ac87d9000a 0x4008802300c2 0x12046398646800b 0x17a416d8bad01a2))) (q (q (w 0x30c095805900a2 0x5600280010026 0x663b0852301f9 0x8e4478a750369) (w 0x1cb2018c00501d9 0x1c4028400d801a 0xce1968df5001e 0xde049814d01bd)) (q (w 0x1dc3d387930f21 0x1b446f08b81038e 0x37c02f8227013e 0x3c00e8037029a) (w 0x440008033029a 0x502019c031000a 0x4a433f40379992 0x1b4401b879d0762))))) (q (q (q (q (w 0x28d46f0801d038e 0x2ba403b826b12de 0x17a40018227175a 0x4c061809d01ca) (w 0x5400280110002 0x2e01980310016 0x1cb434a861d1399 0x5fa01bc4d30fda)) (q (w 0x1b4401b88011726 0xa44b7841500ee 0x4c4aa891b0092 0xa604f80110002) (w 0x1b443d3800d0fd9 0xa400e809f001b 0x4c002814d001e 0xcc00580110002))) (q (q (w 0x140958031002a 0x38e465886d68017 0xa4c30b805d128a 0x71c368801b02ee) (w 0x741a78de100ee 0x6e44b8809f111e 0xbfc05980ad021e 0x36400f85e915ca)) (q (w 0x400980c3004e 0x2c09280050022 0x3640da82fe801f 0x4c01d8039006a) (w 0x1340258698802b 0x6200dc00b001e 0x1f43964019821e 0x7200fc7a70e9a)))) (q (q (q (w 0x1ee404f8019001a 0x13cc0a680150036 0x440008013001e 0x6da006c00b000a) (w 0x5fa007c039006a 0x143402e85b717ea 0x3946f0807704d6 0x4c06185e912de)) (q (w 0x93c20a85ad0e86 0x9ac286805d0b6e 0x43c00e80e51bc2 0x2b94137896f0166) (w 0x1a404385e905b6 0x4c09680c301f6 0x49400280110002 0x3400780470376))) (q (q (w 0x7c00e40158016 0x3c00a84f30032 0x4009800d008e 0x2e00581250022) (w 0x402280431139 0x4400281650016 0x2e2ff802a800b 0x37c41d7845b0a59)) (q (w 0x2c3638b3300ee 0x1fec6a18a7e8017 0x1fb40058a9d0c2e 0x2b5c3a687a71046) (w 0xcb4012801d05b6 0xc7c7248013064a 0x1409780011bea 0x4dc01682ff0022))))))) (q (q (q (q (w 0x1940028013026a 0xcc400080610fb2 0x403087d91bea 0x29d4016400b8022) (w 0x140058b8100b2 0x2e008800b02ca 0x47436b8d7b14b1 0x674084859f0da2)) (q (w 0x243c05d80ad010a 0x19c09a80cd003a 0x2b5c0618007065a 0x14847248073024a) (w 0xc7c002812f007a 0x1f6400880011bea 0xba003c00b00c2 0x13c17f803b019e))) (q (q (w 0x4c5c0805b005a 0x3600881650002 0x102007c0710199 0x56087804900b6) (w 0x8c01c896f0c8d 0x4bc56b801305b6 0x440008005001e 0x2cbc0a1817e8033)) (q (w 0x167c2d08b41049e 0x25d42888c290eee 0x35407986d10202 0x6d40b4803500c6) (w 0x5400c80a1009e 0x340dc800f033a 0x30c0098165008a 0x14097800115ae)))) (q (q (q (w 0x1c00581250022 0x4bc0008ad71b9e 0x48a003c011000a 0x4ac097826b0156) (w 0x1c040808b0796 0x2e0088001000a 0x1b4412781830fd9 0x2c4b7819d1336)) (q (w 0x6bc00483cb016e 0xebc0978ad70026 0x4ac03280790116 0x4fc001806b04de) (w 0x400380810376 0x11bc00880050186 0x16ac06e40038022 0x4003800308de))) (q (w 0x1a4a001c0050022 0xc2308dcb0042 0x2b5c00380170af2 0x3782001c001000a) (w 0xc68d8b330172 0x110002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h79 h95 h97 h103 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u54 := (R u56 (R u55 (R u24 Z2863 24) 55) 56)
  have u52 := (R u56 (R u55 (R u24 Z2866 24) 55) 56)
  have u40 := (R u56 (R u55 (R u24 Z2869 24) 55) 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4140,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1063,Z2198,Z3339⟩,⟨(R u103 Z333 103),Z1369,Z2329,Z3737⟩,⟨(R Z561 u79 79),(R u32 (R u24 Z1617 24) 32),(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨(R u32 Z780 32),Z1955,Z3003,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4160 u53 53),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2230,Z3491⟩,⟨Z406,(R u32 Z1413 32),Z2361,Z3833⟩,⟨Z616,(R (R Z1769 u39 39) u51 51),Z2682,Z3950⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z2041 103),Z3110,Z4042⟩⟩,⟨⟨(R Z190 u66 66),Z1274,Z2258,Z3593⟩,⟨(R Z484 u2 2),(R (R Z1470 u31 31) u61 61),(R u127 Z2411 127),Z3874⟩,⟨Z653,(R u98 Z1836 98),Z2789,(R Z3970 u79 79)⟩,⟨(R u82 Z912 82),Z2097,(R (R Z3200 u61 61) u64 64),Z4063⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3642⟩,⟨Z525,(R u32 Z1504 32),Z2480,(R Z3909 u8 8)⟩,⟨Z705,(R u103 Z1894 103),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨Z966,(R u98 Z2151 98),(R u127 Z3251 127),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4144 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1070,Z2211,Z3427⟩,⟨(R Z347 u79 79),(R Z1388 u95 95),Z2333,Z3756⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),(R Z3934 u51 51)⟩,⟨(R u32 Z787 32),(R u103 Z1991 103),Z3013,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,Z2235,Z3521⟩,⟨(R u1 Z423 1),Z1429,Z2365,Z3841⟩,⟨Z622,Z1780,Z2732,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),Z2052,Z3114,Z4047⟩⟩,⟨⟨(R u1 Z205 1),Z1283,Z2265,Z3613⟩,⟨Z491,Z1479,(R u127 (R u103 Z2422 103) 127),Z3879⟩,⟨(R Z665 u79 79),(R u98 Z1840 98),(R Z2802 u120 120),(R Z3974 u79 79)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),Z2106,Z3216,Z4085⟩⟩,⟨⟨Z275,(R u82 Z1325 82),Z2307,Z3665⟩,⟨Z532,(R u32 Z1516 32),Z2484,(R Z3915 u8 8)⟩,⟨Z718,(R u34 Z1910 34),Z2965,Z3998⟩,⟨(R u82 Z1000 82),(R u98 Z2158 98),(R u127 Z3296 127),Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1108 82),(R Z2221 u123 123),Z3439⟩,⟨Z388,(R (R Z1393 u95 95) u123 123),Z2341,Z3762⟩,⟨Z606,(R u98 Z1735 98),Z2636,Z3939⟩,⟨(R u32 Z796 32),(R u103 Z1999 103),Z3071,(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z129 65),Z1259,Z2242,Z3559⟩,⟨(R u65 Z441 65),(R Z1441 u96 96),Z2370,Z3858⟩,⟨Z632,(R u103 Z1791 103),(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2076,(R Z3118 u123 123),Z4054⟩⟩,⟨⟨(R u1 Z212 1),Z1288,Z2269,Z3618⟩,⟨(R Z510 u66 66),(R (R Z1495 u95 95) u125 125),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z3897 u8 8) u79 79)⟩,⟨(R Z670 u79 79),(R (R Z1875 u39 39) u53 53),Z2922,(R Z3979 u79 79)⟩,⟨Z951,(R Z2114 u97 97),Z3221,Z4101⟩⟩,⟨⟨Z288,(R u82 Z1332 82),Z2315,Z3706⟩,⟨Z542,Z1534,Z2488,(R Z3919 u79 79)⟩,⟨Z722,(R u98 Z1937 98),Z2990,(R Z4006 u51 51)⟩,⟨Z1023,Z2166,Z3321,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4155 u51 51),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),Z2226,Z3463⟩,⟨(R Z402 u88 88),(R u32 Z1401 32),Z2356,Z3771⟩,⟨Z612,(R u98 Z1740 98),(R Z2644 u123 123),(R Z3943 u23 23)⟩,⟨Z821,(R (R u103 Z2008 103) u119 119),(R (R Z3094 u59 59) u64 64),Z4036⟩⟩,⟨⟨Z173,Z1267,Z2254,Z3578⟩,⟨(R u65 Z449 65),(R Z1446 u96 96),Z2376,Z3863⟩,⟨Z638,(R u98 Z1826 98),(R Z2751 u125 125),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z906 82),Z2091,(R Z3122 u123 123),Z4058⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),Z2276,Z3635⟩,⟨Z518,(R (R Z1499 u95 95) u125 125),Z2468,(R Z3902 u8 8)⟩,⟨Z695,Z1886,(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨Z961,(R u34 Z2122 34),(R Z3226 u125 125),Z4117⟩⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),(R (R Z1363 u31 31) u59 59),(R Z2325 u125 125),Z3722⟩,⟨Z554,Z1546,(R Z2537 u97 97),Z3923⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1944 98),Z2995,Z4014⟩,⟨Z1053,(R (R Z2193 u47 47) u59 59),Z3327,(R Z4135 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4141 u51 51),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,Z2200,Z3341⟩,⟨(R u103 Z336 103),Z1370,Z2330,Z3739⟩,⟨(R Z563 u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨Z781,(R u103 Z1985 103),Z3004,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4161 u53 53),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2231,Z3493⟩,⟨(R u1 Z411 1),Z1423,Z2362,Z3835⟩,⟨Z617,(R u103 Z1777 103),Z2693,Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z2042 103),Z3111,Z4043⟩⟩,⟨⟨(R Z191 u66 66),Z1277,Z2259,Z3595⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R u127 Z2414 127),Z3875⟩,⟨Z654,(R u98 Z1837 98),Z2799,(R Z3971 u79 79)⟩,⟨(R u82 Z914 82),Z2100,(R (R (R Z3201 u54 54) u61 61) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3647⟩,⟨Z529,Z1507,Z2481,(R Z3911 u8 8)⟩,⟨Z707,Z1898,(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨Z967,(R u98 Z2152 98),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1072,(R Z2217 u123 123),Z3432⟩,⟨Z383,(R (R Z1389 u95 95) u123 123),Z2335,Z3758⟩,⟨Z590,(R u34 (R u1 Z1669 1) 34),Z2623,(R Z3935 u53 53)⟩,⟨(R u32 Z789 32),(R u103 Z1993 103),Z3015,(R Z4027 u23 23)⟩⟩,⟨⟨(R u65 Z126 65),Z1248,Z2236,Z3524⟩,⟨(R u65 Z434 65),Z1430,Z2367,Z3847⟩,⟨Z628,Z1781,Z2733,(R Z3955 u51 51)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2055,Z3115,Z4048⟩⟩,⟨⟨(R u1 Z206 1),Z1285,Z2266,Z3614⟩,⟨Z497,Z1481,(R u127 (R u103 Z2425 103) 127),Z3881⟩,⟨(R Z666 u79 79),(R u98 Z1841 98),(R Z2805 u120 120),(R (R Z3975 u51 51) u79 79)⟩,⟨Z948,Z2109,Z3217,(R Z4091 u51 51)⟩⟩,⟨⟨Z277,(R u82 Z1328 82),Z2309,Z3666⟩,⟨Z533,(R Z1525 u22 22),Z2485,(R Z3916 u8 8)⟩,⟨Z719,(R (R Z1929 u40 40) u54 54),Z2966,Z3999⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),(R (R Z3316 u96 96) u120 120),(R Z4127 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4151,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1109 82),(R Z2222 u123 123),Z3456⟩,⟨Z392,Z1394,Z2343,Z3763⟩,⟨Z607,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨Z814,(R u103 Z2002 103),Z3087,(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z130 65),Z1262,Z2250,Z3572⟩,⟨(R u65 Z443 65),(R Z1442 u96 96),Z2371,Z3859⟩,⟨Z633,Z1792,(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨(R u82 Z901 82),Z2086,(R Z3119 u123 123),Z4055⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),Z2270,Z3619⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),(R Z3899 u8 8)⟩,⟨Z671,(R u103 Z1880 103),(R (R Z2933 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨Z952,(R Z2115 u97 97),Z3222,Z4114⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1334 82),Z2320,Z3716⟩,⟨Z546,Z1535,(R (R Z2511 u51 51) u53 53),Z3920⟩,⟨Z723,(R u98 Z1938 98),Z2991,(R Z4007 u53 53)⟩,⟨(R (R (R Z1046 u22 22) u23 23) u53 53),Z2170,Z3323,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4156 u51 51),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,Z2227,Z3465⟩,⟨(R Z403 u88 88),Z1404,Z2357,Z3773⟩,⟨Z613,(R u98 Z1742 98),(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨(R (R Z824 u79 79) u96 96),(R (R u103 Z2009 103) u119 119),(R (R (R Z3096 u52 52) u59 59) u64 64),Z4039⟩⟩,⟨⟨Z184,Z1268,Z2255,Z3579⟩,⟨(R u65 Z450 65),Z1447,Z2377,Z3864⟩,⟨Z650,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125),(R Z3964 u79 79)⟩,⟨(R u82 Z907 82),Z2093,Z3177,(R Z4059 u51 51)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1305 18),Z2283,Z3637⟩,⟨Z519,Z1500,Z2473,(R Z3904 u8 8)⟩,⟨Z700,Z1887,Z2946,Z3984⟩,⟨Z962,(R u34 Z2131 34),(R Z3227 u125 125),(R Z4118 u51 51)⟩⟩,⟨⟨Z329,(R (R Z1364 u31 31) u59 59),(R Z2326 u125 125),Z3724⟩,⟨Z558,(R Z1547 u96 96),(R Z2538 u97 97),Z3924⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1948 98),Z2997,Z4016⟩,⟨Z1057,(R (R Z2195 u47 47) u59 59),Z3328,(R Z4136 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1065,Z2205,Z3385⟩,⟨(R u103 Z342 103),Z1375,Z2331,Z3741⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨(R u32 Z783 32),(R u103 Z1986 103),Z3007,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1181 u95 95) u119 119),Z2232,Z3496⟩,⟨(R u1 Z417 1),Z1424,Z2363,Z3837⟩,⟨Z618,(R u103 Z1778 103),(R Z2696 u120 120),Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z2044 103),Z3112,(R Z4044 u51 51)⟩⟩,⟨⟨Z194,Z1280,Z2261,Z3596⟩,⟨Z488,(R (R Z1473 u31 31) u61 61),(R u127 (R u103 Z2416 103) 127),Z3876⟩,⟨Z663,(R u98 Z1838 98),(R Z2800 u120 120),(R Z3972 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2102,Z3214,Z4081⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),Z2303,Z3651⟩,⟨Z530,Z1510,Z2482,(R (R Z3912 u8 8) u51 51)⟩,⟨Z715,(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125),Z3996⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),(R u127 Z3291 127),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,Z2218,Z3434⟩,⟨Z384,(R (R Z1390 u95 95) u123 123),Z2337,Z3759⟩,⟨Z594,(R u34 Z1719 34),Z2624,Z3937⟩,⟨Z790,(R u103 Z1995 103),Z3016,(R (R Z4028 u23 23) u51 51)⟩⟩,⟨⟨(R u65 Z127 65),Z1254,Z2240,Z3525⟩,⟨(R u65 Z437 65),Z1436,Z2368,Z3849⟩,⟨Z630,(R u103 Z1789 103),Z2736,(R Z3956 u53 53)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2063 u120 120),Z3116,Z4049⟩⟩,⟨⟨(R u1 Z207 1),Z1286,Z2267,Z3615⟩,⟨Z498,Z1490,Z2435,(R Z3895 u8 8)⟩,⟨(R Z667 u79 79),Z1850,Z2912,(R (R Z3976 u53 53) u79 79)⟩,⟨Z949,(R Z2111 u97 97),Z3218,(R Z4093 u53 53)⟩⟩,⟨⟨Z282,(R u82 Z1329 82),Z2311,Z3670⟩,⟨Z536,Z1532,Z2486,(R Z3917 u8 8)⟩,⟨Z720,(R u98 Z1932 98),Z2978,Z4000⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3317,(R Z4128 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1119 82),Z2223,Z3460⟩,⟨(R Z400 u88 88),(R u32 Z1395 32),Z2345,Z3764⟩,⟨Z608,(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3941⟩,⟨Z816,(R (R u103 Z2005 103) u119 119),(R (R (R Z3092 u52 52) u59 59) u64 64),(R Z4033 u23 23)⟩⟩,⟨⟨Z139,Z1264,Z2252,Z3574⟩,⟨(R u65 Z446 65),(R Z1443 u96 96),Z2374,Z3860⟩,⟨Z634,(R Z1796 u97 97),(R Z2749 u119 119),(R Z3961 u79 79)⟩,⟨(R u82 Z902 82),Z2088,(R Z3120 u123 123),Z4056⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1293 18),Z2271,Z3620⟩,⟨Z513,(R (R Z1497 u95 95) u125 125),(R (R (R Z2459 u40 40) u47 47) u64 64),(R (R Z3900 u8 8) u23 23)⟩,⟨Z681,(R u103 Z1881 103),(R (R Z2934 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨Z953,(R Z2116 u97 97),(R Z3224 u125 125),Z4115⟩⟩,⟨⟨(R Z298 u66 66),Z1337,(R Z2323 u125 125),Z3718⟩,⟨Z547,Z1536,(R Z2513 u53 53),Z3921⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1942 98),Z2992,(R Z4008 u53 53)⟩,⟨Z1051,Z2174,Z3324,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4157 u51 51),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2228,Z3467⟩,⟨(R Z404 u88 88),(R u32 Z1406 32),Z2358,Z3774⟩,⟨Z614,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨(R (R Z827 u79 79) u96 96),(R (R u103 Z2010 103) u119 119),Z3108,Z4040⟩⟩,⟨⟨Z185,Z1271,Z2256,Z3589⟩,⟨(R u65 Z452 65),Z1453,Z2380,Z3866⟩,⟨Z651,(R u98 Z1828 98),Z2787,(R Z3965 u79 79)⟩,⟨(R u82 Z909 82),Z2094,(R (R (R Z3198 u54 54) u61 61) u64 64),(R Z4060 u53 53)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3639⟩,⟨Z522,(R u32 Z1501 32),Z2475,(R Z3907 u8 8)⟩,⟨Z703,(R u103 Z1892 103),Z2947,Z3985⟩,⟨Z963,(R u98 Z2145 98),(R Z3228 u125 125),(R Z4119 u53 53)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3733⟩,⟨(R Z559 u79 79),(R Z1548 u96 96),(R Z2539 u97 97),Z3926⟩,⟨Z777,(R u98 Z1949 98),Z2998,(R Z4017 u23 23)⟩,⟨Z1058,(R (R Z2196 u47 47) u59 59),Z3333,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4143 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1069,Z2207,Z3412⟩,⟨(R u103 Z345 103),Z1381,Z2332,Z3746⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z784,(R u103 Z1988 103),Z3010,(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,Z2233,Z3506⟩,⟨(R u1 Z420 1),Z1428,Z2364,Z3840⟩,⟨Z621,(R u103 Z1779 103),(R Z2699 u120 120),Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z2046 103),Z3113,(R Z4045 u53 53)⟩⟩,⟨⟨(R u1 Z195 1),Z1282,Z2262,Z3602⟩,⟨Z489,Z1478,(R u127 Z2420 127),Z3878⟩,⟨Z664,(R u98 Z1839 98),(R Z2801 u120 120),(R Z3973 u79 79)⟩,⟨Z917,Z2103,Z3215,Z4083⟩⟩,⟨⟨Z244,(R u82 Z1323 82),Z2304,Z3661⟩,⟨Z531,(R u32 Z1513 32),Z2483,(R (R Z3913 u8 8) u53 53)⟩,⟨Z717,Z1905,(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),(R u127 Z3293 127),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),(R Z2219 u123 123),Z3437⟩,⟨Z386,(R (R Z1392 u95 95) u123 123),Z2339,Z3760⟩,⟨Z604,(R u34 (R Z1729 u2 2) 34),Z2630,Z3938⟩,⟨(R u32 Z793 32),(R u103 Z1997 103),Z3017,(R (R Z4029 u23 23) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),Z1256,Z2241,Z3553⟩,⟨(R u65 Z440 65),Z1440,Z2369,Z3854⟩,⟨Z631,(R u103 Z1790 103),Z2745,Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3117,Z4051⟩⟩,⟨⟨(R u1 Z211 1),Z1287,Z2268,Z3616⟩,⟨(R Z509 u66 66),(R Z1494 u95 95),Z2448,(R Z3896 u8 8)⟩,⟨(R Z668 u79 79),Z1852,Z2921,(R Z3978 u79 79)⟩,⟨Z950,(R Z2112 u97 97),Z3219,Z4099⟩⟩,⟨⟨Z287,(R u82 Z1331 82),Z2313,Z3671⟩,⟨Z541,Z1533,Z2487,Z3918⟩,⟨Z721,(R u98 Z1936 98),Z2989,(R Z4005 u51 51)⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3318,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4153 u51 51) u53 53),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),Z2224,Z3462⟩,⟨Z401,(R u32 Z1400 32),Z2355,Z3765⟩,⟨Z611,(R u98 Z1739 98),(R Z2643 u119 119),Z3942⟩,⟨Z818,(R (R u103 Z2007 103) u119 119),(R (R (R Z3093 u52 52) u59 59) u64 64),Z4034⟩⟩,⟨⟨Z172,Z1265,Z2253,Z3575⟩,⟨(R u65 Z447 65),(R Z1445 u96 96),Z2375,Z3861⟩,⟨Z637,Z1799,(R (R Z2750 u119 119) u125 125),(R Z3962 u79 79)⟩,⟨(R u82 Z903 82),Z2089,(R Z3121 u123 123),Z4057⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),Z2275,Z3632⟩,⟨Z517,(R Z1498 u125 125),(R (R (R Z2460 u40 40) u47 47) u64 64),(R Z3901 u8 8)⟩,⟨Z685,(R u103 Z1882 103),(R (R Z2935 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨Z960,Z2117,(R Z3225 u125 125),Z4116⟩⟩,⟨⟨Z300,Z1341,Z2324,Z3719⟩,⟨Z548,Z1545,Z2525,(R Z3922 u23 23)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1943 98),Z2994,Z4012⟩,⟨Z1052,(R (R Z2191 u47 47) u59 59),Z3325,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4159 u53 53),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1178 u88 88) u119 119),Z2229,Z3488⟩,⟨(R Z405 u88 88),(R u32 Z1407 32),Z2359,Z3823⟩,⟨Z615,Z1746,Z2681,Z3947⟩,⟨(R (R Z828 u79 79) u96 96),(R u103 Z2039 103),Z3109,Z4041⟩⟩,⟨⟨(R Z188 u66 66),Z1273,Z2257,Z3591⟩,⟨Z455,(R (R Z1469 u31 31) u61 61),Z2381,Z3873⟩,⟨Z652,(R u98 Z1829 98),Z2788,(R Z3967 u79 79)⟩,⟨(R u82 Z910 82),Z2096,(R (R (R Z3199 u54 54) u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3641⟩,⟨Z524,(R u32 Z1503 32),Z2478,(R Z3908 u8 8)⟩,⟨Z704,(R u103 Z1893 103),Z2948,Z3986⟩,⟨Z964,(R u98 Z2148 98),Z3229,Z4121⟩⟩,⟨⟨Z332,(R (R Z1367 u31 31) u59 59),(R Z2328 u125 125),Z3735⟩,⟨(R Z560 u79 79),(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z778,(R u98 Z1950 98),Z3001,(R Z4018 u23 23)⟩,⟨Z1059,Z2197,Z3337,Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
