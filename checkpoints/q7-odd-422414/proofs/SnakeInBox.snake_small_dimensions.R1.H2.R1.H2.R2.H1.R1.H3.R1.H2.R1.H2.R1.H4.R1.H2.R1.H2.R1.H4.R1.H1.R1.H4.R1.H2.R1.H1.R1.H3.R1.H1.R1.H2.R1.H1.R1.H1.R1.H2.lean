import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279077) (lf 90119) (lf 90119)) (lf 1466419) (lf 66526963769429) (lf 3440961)) (node (lf 113811198697611) (lf 136901614297257) (lf 1053968771944571042) (lf 3482023)) (node (lf 50029859676187) (lf 1630279) (lf 1135037413527748780) (lf 86871887822876)) (node (lf 123705863954589) (lf 44535523139599) (lf 1711436585126035516) (lf 1876142))) (node (node (lf 4764917767) (lf 133603213598867) (lf 12765570287955625000986) (lf 3342667)) (node (lf 5570256915) (lf 12685107371) (lf 1612345848116297766) (lf 3219847)) (node (lf 120409073885339) (lf 1646665) (lf 134706483716275) (lf 138548935098396)) (node (lf 1859747) (lf 5436465225) (lf 3449251) (lf 136351656640566))) (node (node (lf 5033287691) (lf 16443220149) (lf 53332555767837) (lf 3178845)) (node (lf 1237015) (lf 139100906021021) (lf 13282196222757368004680) (lf 1425552)) (node (lf 103914386186381) (lf 58829174300683) (lf 112434676543674628493180980) (lf 138549069316126)) (node (lf 127005338443943) (lf 63228026183699) (lf 3178789) (lf 15704342595))) (node (node (lf 112710479126669) (lf 12282388631) (lf 53332287299617) (lf 3506535)) (node (lf 10671546515) (lf 466977) (lf 129207851638955) (lf 10200834072)) (node (lf 10805829787) (lf 1053955576194228362) (lf 66527500640313) (lf 15436374118)) (node (lf 1342130965958639626) (lf 7852433491) (lf 3391797) (lf 126458467762266)))) (node (node (node (node (lf 1138823) (lf 16912449637) (lf 1138823) (lf 1138823)) (lf 63225878454323) (lf 53332287234073) (lf 3195205)) (node (lf 6420178585566483398790) (lf 833265998702641304) (lf 827491) (lf 3424627)) (node (lf 50029859659795) (lf 12027628456416746422278) (lf 860241) (lf 100066027552796)) (node (lf 123705863938201) (lf 114912858300615) (lf 16980476092) (lf 16644423800))) (node (node (lf 13355835527) (lf 4094074931) (lf 14698561738) (lf 3490127)) (node (lf 10403111059) (lf 846779546229620890) (lf 128108608643239) (lf 3359103)) (node (lf 120409073868947) (lf 5973352521) (lf 1099011914909499570) (lf 100066161770526)) (node (lf 1482915) (lf 123709085573325) (lf 3383707) (lf 119859250413626))) (node (node (lf 10403029131) (lf 31339772796951) (lf 68725718556701) (lf 3375457)) (node (lf 30238650343447) (lf 1135011022429913244) (lf 1049465172316979368) (lf 13825605710)) (node (lf 846763051944411276) (lf 99740291233316286277107722) (lf 136905641320629) (lf 12215148598)) (node (lf 127005338427527) (lf 16309199059) (lf 3309861) (lf 119860592590926))) (node (node (lf 43432789794823) (lf 1515577) (lf 12986944728738332016672) (lf 3359083)) (node (lf 12282159239) (lf 680003) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 720663361889681550) (lf 6241755211) (lf 1693419987324829752) (lf 16241680498)) (node (lf 129204361715851) (lf 7852499029) (lf 3473719) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 136354877866086) (lf 1335435) (lf 1335435)) (lf 63225878437907) (lf 12691900403601361141784) (lf 3342661)) (node (lf 936836693155233932) (lf 33539064487979) (lf 1876195) (lf 3309941)) (node (lf 85232590957988797898440714) (lf 113812943986823) (lf 64329148555315) (lf 119857237147676)) (node (lf 1335331) (lf 936862535504150670) (lf 3187075) (lf 113261912113206))) (node (node (lf 84122371432583) (lf 7852204085) (lf 120410617757850) (lf 3342675)) (node (lf 14161240211) (lf 8389107771) (lf 1044962122311188646) (lf 3473791)) (node (lf 8043618172539944263818) (lf 13490512009) (lf 66528306159701) (lf 119857371365406)) (node (lf 1482925) (lf 123709085573265) (lf 3211543) (lf 126456320278586))) (node (node (lf 13624270987) (lf 1396146674501828630) (lf 6510338127) (lf 3514795)) (node (lf 10256632912558071889926) (lf 1532063) (lf 59930565173291) (lf 1876112)) (node (lf 18144022454287) (lf 129207314784459) (lf 139104933028053) (lf 13825761358)) (node (lf 12416524455) (lf 16309248211) (lf 3309863) (lf 126457662455886))) (node (node (lf 113809185431691) (lf 8120639543) (lf 15101198496) (lf 3178861)) (node (lf 101715631349911) (lf 11953940565911115726914) (lf 7315742797) (lf 123155503644696)) (node (lf 53328528793629) (lf 14027432139) (lf 136905574121656) (lf 16912769148)) (node (lf 12684992683) (lf 134154714497172) (lf 3359035) (lf 128657893703776)))) (node (node (node (node (lf 1543626759) (lf 138554169589866) (lf 1543626759) (lf 1543626759)) (lf 133603213615283) (lf 51133398278171) (lf 3342663)) (node (lf 1812127763) (lf 1414163272303001626) (lf 1892455) (lf 3424633)) (node (lf 102814874558611) (lf 13893165191) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 811043) (lf 1712209) (lf 3285391) (lf 15369420854))) (node (node (lf 900812294115631238) (lf 12685058227) (lf 53332555816989) (lf 3359067)) (node (lf 117108525670547) (lf 8389107765) (lf 8121032807) (lf 10470162460)) (node (lf 85837127663781805736280076) (lf 50033081294923) (lf 68727597867093) (lf 126454441230366)) (node (lf 1368103) (lf 941365585509941392) (lf 3408159) (lf 138550948364346))) (node (node (lf 7453250302387237781643) (lf 101717107957911) (lf 6375989279) (lf 3342691)) (node (lf 100615985504407) (lf 102266796621982) (lf 1630362445917274154) (lf 16644178040)) (node (lf 10551960966121102983182) (lf 120410416439435) (lf 9298276040562678857908) (lf 15033720928)) (node (lf 1044936279962468488) (lf 1089990970819895442) (lf 3309867) (lf 138552290541646))) (node (node (lf 96217938927759) (lf 8120639513) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 1269787) (lf 1745101) (lf 139104127639725) (lf 128653061865496)) (node (lf 2214830105) (lf 14027432077) (lf 68726792364093) (lf 13825851470)) (node (lf 15906218125) (lf 1720470) (lf 3277117) (lf 15435874405))))) (node (node (node (node (node (lf 155655) (lf 16242221170) (lf 155655) (lf 155655)) (lf 32439284441139) (lf 53332287332377) (lf 3522881)) (node (lf 113810124955783) (lf 136901614297241) (lf 1089997568963535010) (lf 3539313)) (node (lf 32437539397643) (lf 56630151028807) (lf 7315726417) (lf 10469269532)) (node (lf 123705863954585) (lf 12322848423588720623686) (lf 16980541676) (lf 15436464230))) (node (node (lf 4765048839) (lf 6863008549520194945170) (lf 12765570287955624935450) (lf 3359055)) (node (lf 5570453523) (lf 12550824107) (lf 1612345848116068390) (lf 3375485)) (node (lf 120407194820755) (lf 5436416071) (lf 134156727894226) (lf 10603487262)) (node (lf 160535408967714) (lf 6510223439) (lf 3482023) (lf 138550679928886))) (node (node (lf 2885902347) (lf 16443154581) (lf 68725987057741) (lf 3244381)) (node (lf 17044108140563) (lf 139100905971869) (lf 136904835915977) (lf 12214992950)) (node (lf 720662262378037388) (lf 58829979607051) (lf 112434676557187076642734132) (lf 1425443)) (node (lf 127005875314855) (lf 12470404363979179180050) (lf 3195173) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 12986944728738600517712) (lf 3211625)) (node (lf 12282159251) (lf 175925887434784) (lf 129758144512202) (lf 10939990040)) (node (lf 10805829783) (lf 1053962173263995018) (lf 1693419988130267224) (lf 15704342563)) (node (lf 129204361732267) (lf 6241853525) (lf 3359031) (lf 128657491050586)))) (node (node (node (node (lf 1204359) (lf 16913309820) (lf 1204359) (lf 1204359)) (lf 32439284424723) (lf 66526963769369) (lf 3227973)) (node (lf 720655664502898824) (lf 1116994424628740264) (lf 860261) (lf 3506547)) (node (lf 32437673615371) (lf 12027736542807803314182) (lf 202317388120144) (lf 102265050841116)) (node (lf 123705863938193) (lf 114912858300559) (lf 139104597409980) (lf 16912859260))) (node (node (lf 11208417415) (lf 7852171315) (lf 120410617757850) (lf 3539279)) (node (lf 12013723795) (lf 1548349) (lf 128108608413863) (lf 3383707)) (node (lf 120409073868939) (lf 7047159881) (lf 133605831098546) (lf 102265185058846)) (node (lf 1417385) (lf 114912858316945) (lf 3211535) (lf 123157785346106))) (node (node (lf 13624254603) (lf 31339772698647) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 30238247673863) (lf 1135011022429847708) (lf 1117020815994978472) (lf 14630912090)) (node (lf 846764701413179532) (lf 120410416455883) (lf 139104664576213) (lf 12482723875)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 3326245) (lf 123159127523406))) (node (node (lf 1216014781350232070) (lf 3825655861) (lf 1843408) (lf 3391851)) (node (lf 6715326495144419672198) (lf 811075) (lf 129207784521898) (lf 10201096216)) (node (lf 1318945) (lf 6241787981) (lf 16712106216) (lf 16643981347)) (node (lf 129205167022219) (lf 16443416787) (lf 3506487) (lf 15033213024)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 92484965266054652776169490) (lf 1794139) (lf 3162439)) (node (lf 936836693155233928) (lf 33539064487963) (lf 1908965) (lf 3342709)) (node (lf 87421711769747) (lf 15503794375) (lf 64329148424243) (lf 123155772080156)) (node (lf 319523) (lf 114363102478478) (lf 3195139) (lf 119858981978166))) (node (node (lf 92918464454791) (lf 7852236853) (lf 53332555817045) (lf 3178841)) (node (lf 14161436819) (lf 68723570860085) (lf 127558852591782) (lf 3506559)) (node (lf 8043618172539877081226) (lf 15638077641) (lf 66528306159669) (lf 123155906297886)) (node (lf 1876141) (lf 123709085556881) (lf 3244315) (lf 128655343566906))) (node (node (lf 11476885643) (lf 1396146674501730326) (lf 6510338079) (lf 3539297)) (node (lf 87421443301523) (lf 1499311) (lf 58830516477995) (lf 15436218470)) (node (lf 18144022421519) (lf 120410282221707) (lf 139104933028021) (lf 14630469667)) (node (lf 15637749927) (lf 14698569875) (lf 3162411) (lf 128656685744206))) (node (node (lf 87420906365063) (lf 66524279136281) (lf 15101198496) (lf 3244397)) (node (lf 720660063086346376) (lf 1679561) (lf 8389501005) (lf 10201374744)) (node (lf 2214846489) (lf 15906480331) (lf 16712007864) (lf 12215238710)) (node (lf 11611234445) (lf 14161600663) (lf 3391803) (lf 133055940280416)))) (node (node (node (node (lf 2617368583) (lf 136355683172466) (lf 2617368583) (lf 2617368583)) (lf 133602810945683) (lf 51133398212635) (lf 3162443)) (node (lf 3422740499) (lf 1414163272302936090) (lf 57731273482311) (lf 3449251)) (node (lf 120407060603027) (lf 127007486173319) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 1368227) (lf 53331750412365) (lf 3293443) (lf 126456051843126))) (node (node (lf 1138699) (lf 16443154611) (lf 68725718605909) (lf 3391835)) (node (lf 99516339658901) (lf 8389107741) (lf 7047274569) (lf 10604380190)) (node (lf 103914654638235) (lf 58829174317131) (lf 68727597867061) (lf 128653464518686)) (node (lf 56628540137479) (lf 1008921229187940496) (lf 3440927) (lf 14630469699))) (node (node (lf 86321394720907) (lf 12416639143) (lf 1843297) (lf 3359079)) (node (lf 10671562903) (lf 499769) (lf 1630361895557480490) (lf 16912613500)) (node (lf 10551960966121102950414) (lf 129206509461643) (lf 2039929) (lf 1876003)) (node (lf 1400875) (lf 1744981) (lf 3326251) (lf 123159932829786))) (node (node (lf 113810124972175) (lf 11511308765289750364184) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 17044376608787) (lf 1876173) (lf 130307900154029) (lf 133051108442136)) (node (lf 6509830173) (lf 15906480269) (lf 1711436585663037532) (lf 14631157850)) (node (lf 11745452199) (lf 14094483606) (lf 3350935) (lf 15436914790))))) (node (node (node (node (node (lf 286739) (lf 16643981413) (lf 286739) (lf 286739)) (lf 63225610018867) (lf 66526426865689) (lf 3547567)) (node (lf 113811198697607) (lf 136901614280857) (lf 1089999767986790562) (lf 3359091)) (node (lf 50031738724379) (lf 56629748359175) (lf 893033) (lf 10940022812)) (node (lf 123705863954577) (lf 12322848423588720623630) (lf 139104597409980) (lf 15704899690))) (node (node (lf 10134560903) (lf 1482805) (lf 12765570287405265141786) (lf 3408207)) (node (lf 10403094675) (lf 12550758555) (lf 1612345298024710182) (lf 3391869)) (node (lf 120407194820747) (lf 5973286983) (lf 134156727894194) (lf 10940039198)) (node (lf 1384611) (lf 6510223437) (lf 3514795) (lf 12482797626))) (node (node (lf 5033517067) (lf 1499191) (lf 53332555702301) (lf 3342685)) (node (lf 30238247673875) (lf 139100905906333) (lf 136904835915945) (lf 12483428410)) (node (lf 846764701413228692) (lf 99739700883462732043010058) (lf 139104933028083) (lf 1425571)) (node (lf 127004935774343) (lf 12470512450370236071954) (lf 3227941) (lf 16643981379))) (node (node (lf 1171471) (lf 12282290327) (lf 12986944728738600517664) (lf 3309929)) (node (lf 10671546503) (lf 581699) (lf 129758144512170) (lf 11678187544)) (node (lf 10671579287) (lf 1679437) (lf 1693419988130267192) (lf 15704809578)) (node (lf 129205167038635) (lf 7852466261) (lf 3408183) (lf 133055537627226)))) (node (node (node (node (lf 1335431) (lf 128658296356966) (lf 1335431) (lf 1335431)) (lf 63225878470707) (lf 66526426767385) (lf 3260741)) (node (lf 7674566190327676371080) (lf 1116994424628740248) (lf 893029) (lf 3539315)) (node (lf 50029859659787) (lf 13893181639) (lf 1990771) (lf 10469531676)) (node (lf 123705863905425) (lf 113813078204559) (lf 3129438) (lf 102266795671606))) (node (node (lf 13355901063) (lf 4094107701) (lf 14698561690) (lf 3162451)) (node (lf 14161207443) (lf 4094124085) (lf 127558852821190) (lf 3408255)) (node (lf 6862900449933387776138) (lf 14027399367) (lf 2007157) (lf 10603749406)) (node (lf 1482921) (lf 123709085573321) (lf 3244303) (lf 12483076154))) (node (node (lf 10403045515) (lf 30239992635415) (lf 105181121517887267174711324) (lf 3440993)) (node (lf 30238650327059) (lf 1532087) (lf 1925227) (lf 15033565280)) (node (lf 1302559) (lf 129206509478091) (lf 139104664576181) (lf 12483584058)) (node (lf 8486322021408760414342) (lf 133605361361107) (lf 3162407) (lf 13825253454))) (node (node (lf 87420906365067) (lf 66524279136309) (lf 15101198496) (lf 3441003)) (node (lf 1253401) (lf 630857) (lf 1941613) (lf 113259898847256)) (node (lf 18144022470681) (lf 5436448781) (lf 136905574121656) (lf 16644333688)) (node (lf 6862972516324592599178) (lf 14295916693) (lf 3522871) (lf 15369764960)))) (node (node (node (node (lf 89070240874630) (lf 133056611369066) (lf 89070240874630) (lf 89070240874630)) (lf 92487031319405306755432466) (lf 52233044189259) (lf 3211591)) (node (lf 936836693155217544) (lf 32439015923739) (lf 1941733) (lf 3252619)) (node (lf 87421711769739) (lf 13490512007) (lf 63228563054643) (lf 10469810204)) (node (lf 352291) (lf 114363102445710) (lf 3227907) (lf 123157516910646))) (node (node (lf 92919001391241) (lf 93091568025198314593337364) (lf 53332555817037) (lf 3211609)) (node (lf 46732801122323) (lf 68723570860061) (lf 127008761233574) (lf 3539327)) (node (lf 1286173) (lf 15638012041) (lf 68727329415253) (lf 10604027934)) (node (lf 1876149) (lf 123709085524113) (lf 3490077) (lf 133053390143546))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 6376087631) (lf 3162467)) (node (lf 10268893331) (lf 1499295) (lf 1630362445917470794) (lf 15704653930)) (node (lf 17044242358287) (lf 129206375243915) (lf 9150688575524852891828) (lf 14631067738)) (node (lf 12416524425) (lf 16309182611) (lf 3195179) (lf 133054732320846))) (node (node (lf 96216999387271) (lf 3825639449) (lf 1859683) (lf 3309933)) (node (lf 828750302635278484) (lf 1745097) (lf 13429788191944845590604) (lf 15369175064)) (node (lf 53328528793625) (lf 13758980237) (lf 2072701) (lf 12483674170)) (node (lf 15906218155) (lf 1720518) (lf 3440955) (lf 136354475212896)))) (node (node (node (node (lf 4764852231) (lf 138554706460786) (lf 4764852231) (lf 4764852231)) (lf 133603213631667) (lf 50033349713947) (lf 3195211)) (node (lf 5570224147) (lf 1414162721943142426) (lf 57731273482279) (lf 3539321)) (node (lf 102814874558603) (lf 15503777927) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 1400995) (lf 5436465229) (lf 3326211) (lf 128655075131446))) (node (node (lf 1812062219) (lf 12685090997) (lf 68725718605853) (lf 3490139)) (node (lf 117108525703317) (lf 11658900734477227950108) (lf 66527500755017) (lf 1179683)) (node (lf 86322065875085) (lf 58829979639883) (lf 66528305913909) (lf 133051511095326)) (node (lf 1324087979878400006) (lf 1728595) (lf 3490079) (lf 15033172035))) (node (node (lf 112709673787531) (lf 12416639127) (lf 53332555800657) (lf 3424615)) (node (lf 10268893319) (lf 4094107681) (lf 130307900334283) (lf 85772107743256)) (node (lf 10551960965571011592206) (lf 129207314768011) (lf 66528306077785) (lf 1876131)) (node (lf 58827831861259) (lf 5973385299) (lf 3162419) (lf 14630559834))) (node (node (lf 113811198713999) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 17044376608779) (lf 1876181) (lf 139104127393965) (lf 136349643374616)) (node (lf 6509830169) (lf 1062963875027697804) (lf 1711436585663037500) (lf 15033811040)) (node (lf 11745452175) (lf 1622166) (lf 3375425) (lf 15704342629))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644874360) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32439150206995) (lf 66526963769417) (lf 3178821)) (node (lf 113811198828687) (lf 136901614182553) (lf 1876069) (lf 3391859)) (node (lf 32437673615379) (lf 56630151012359) (lf 893009) (lf 11678220316)) (node (lf 88521223381137) (lf 12322848423588720590862) (lf 16980541628) (lf 16241770610))) (node (node (lf 10134610055) (lf 3825639475) (lf 120410684874907) (lf 3457359)) (node (lf 12013707411) (lf 102816351084699) (lf 128108608643271) (lf 3416479)) (node (lf 120409073901723) (lf 7047028807) (lf 134156727763122) (lf 11678236702)) (node (lf 1417379) (lf 6510223433) (lf 3547567) (lf 113262180548666))) (node (node (lf 9597722763) (lf 31339772796967) (lf 68725987057693) (lf 3318163)) (node (lf 17044108140551) (lf 851282596235411612) (lf 136904835670185) (lf 1179715)) (node (lf 846764701413228684) (lf 99740291179273090748661770) (lf 136905641320661) (lf 12214255651)) (node (lf 127005875364007) (lf 14698586323) (lf 3260709) (lf 16912449603))) (node (node (lf 43432789794827) (lf 828762948696850582) (lf 12986944728738600452128) (lf 3342697)) (node (lf 12282224791) (lf 614467) (lf 129758144315562) (lf 100065759117336)) (node (lf 10671546511) (lf 5436448843) (lf 1693419988130136120) (lf 16241279011)) (node (lf 129204227498123) (lf 5973385237) (lf 3424567) (lf 136354072559706)))) (node (node (node (node (lf 1204363) (lf 133056342933606) (lf 1204363) (lf 1204363)) (lf 63225610002451) (lf 12691792317210304249880) (lf 3293509)) (node (lf 936828446616682632) (lf 1116994424628641944) (lf 958565) (lf 3277173)) (node (lf 50031738740763) (lf 127007486189767) (lf 64329148555347) (lf 113260167282716)) (node (lf 725166411895472272) (lf 114363102478534) (lf 3162371) (lf 12214362166))) (node (node (lf 13356032135) (lf 3825639445) (lf 14698496154) (lf 3293523)) (node (lf 12013756563) (lf 4094124061) (lf 127558852821158) (lf 3441023)) (node (lf 8043618172539944263826) (lf 15638012103) (lf 68727597867123) (lf 113260301500446)) (node (lf 1876137) (lf 114912858284177) (lf 3326223) (lf 15369453626))) (node (node (lf 11476787339) (lf 1396146674501828646) (lf 6510338139) (lf 3490145)) (node (lf 30238650327047) (lf 1532079) (lf 59930565173323) (lf 1179749)) (node (lf 18144022454295) (lf 113813212455051) (lf 134706483601589) (lf 13825064995)) (node (lf 8486322024707295297670) (lf 133604958691475) (lf 3211559) (lf 15369617486))) (node (node (lf 96216999387275) (lf 3825655833) (lf 1843360) (lf 3457387)) (node (lf 84122774184073) (lf 696393) (lf 8389501035) (lf 119856968712216)) (node (lf 2214846493) (lf 7315628109) (lf 16712106168) (lf 16912449571)) (node (lf 8633913990596238000266) (lf 16443416725) (lf 3211577) (lf 126458870415456)))) (node (node (node (node (lf 1105927) (lf 136355146301546) (lf 1105927) (lf 1105927)) (lf 133602945179827) (lf 51133398278219) (lf 3293511)) (node (lf 1204243) (lf 1414163272303001642) (lf 2007269) (lf 3375481)) (node (lf 120407194837147) (lf 15503843527) (lf 1666395641519816786) (lf 15369207836)) (node (lf 417827) (lf 113813011087502) (lf 3260675) (lf 12214640694))) (node (node (lf 110511187435657) (lf 12416622771) (lf 68725987057755) (lf 3342681)) (node (lf 86321931657363) (lf 4094074909) (lf 1908841) (lf 10201727000)) (node (lf 85837127663781805736280084) (lf 1663051) (lf 68727329415221) (lf 15369224222)) (node (lf 1026919682631073954) (lf 1008921229322191048) (lf 3359007) (lf 136351925076026))) (node (node (lf 13624500363) (lf 12416639155) (lf 6376087583) (lf 3309923)) (node (lf 87421443301511) (lf 1433759) (lf 1630362445917470762) (lf 16241524850)) (node (lf 10551960966121102983190) (lf 129207314800843) (lf 9298262528114529304756) (lf 15033172003)) (node (lf 15637881001) (lf 133605361344659) (lf 3244331) (lf 136353267253326))) (node (node (lf 113809185431687) (lf 8120639541) (lf 63229100089443) (lf 3285391)) (node (lf 828750302635278472) (lf 1876169) (lf 139104127639757) (lf 126454038577176)) (node (lf 6509830175) (lf 15906513101) (lf 68727329366109) (lf 1425475)) (node (lf 15906349229) (lf 14094483606) (lf 3522875) (lf 138553498501216)))) (node (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (lf 133602945163411) (lf 12765570287955625001034) (lf 3244363)) (node (lf 3422773267) (lf 12685107379) (lf 1612345848116297798) (lf 3187075)) (node (lf 120407060603019) (lf 1035941177416278150) (lf 134706483716307) (lf 136349911810076)) (node (lf 1466531) (lf 53331750412361) (lf 3350935) (lf 133053121708086))) (node (node (lf 2885804043) (lf 16443187381) (lf 68725987057749) (lf 3539291)) (node (lf 954862087519248530) (lf 139100906021037) (lf 8121032777) (lf 1335440)) (node (lf 103914386186389) (lf 50033081278475) (lf 112434528969722038816768052) (lf 136350046027806)) (node (lf 1324114368157466630) (lf 63228026200147) (lf 3522847) (lf 1876035))) (node (node (lf 95118293082253) (lf 101717107859607) (lf 53332555800609) (lf 3457383)) (node (lf 12282175639) (lf 499745) (lf 130307900137643) (lf 86871619387416)) (node (lf 88521357615255) (lf 981897982156300426) (lf 66528305946681) (lf 15435874339)) (node (lf 1342104577679573002) (lf 6241820755) (lf 3277107) (lf 15369715802))) (node (node (lf 113810124955787) (lf 101717107875993) (lf 133606435250403) (lf 3457393)) (node (lf 32437673631771) (lf 125358554317000) (lf 1067481769849749676) (lf 138548666662936)) (node (lf 88521357631633) (lf 1695823) (lf 1711436585662906428) (lf 1425509)) (node (lf 96218677297294) (lf 14094483606) (lf 3408193) (lf 15705350250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d2410c3d107e9 0x13d42854823891a 0xe8c2288382904b 0x20962468824904f) (w 0x20a60c981990941 0x20ae1cb832d0725 0x16da416c6ab0cb5 0x20be2fe85b78d56)) (q (w 0x1fd2418c3ab0d81 0x55a419c7ef0972 0x113c0bb8835821e 0x20de3f3873f0f6e) (w 0x1f441cc3ab0725 0x180e2d386029077 0x180441ec69b0d31 0x1b32420c565107f))) (q (q (w 0x43c3d54843875e 0x211e23f84ac908b 0x193634c869b0c99 0x12e42b1469988d2) (w 0x1f8408787b09093 0x16de2db86489097 0x21362d486a90b19 0x1924427c6ab0d51)) (q (w 0x11a4429c58d10a3 0x127c416869690ab 0x17c242bc4b91092 0x168c32f45f18d56) (w 0x1a5a42dc4a510b3 0x21762c6884f909e 0xd5c214485f9092 0x218e0e984ca90c3)))) (q (q (q (w 0xe52432c3d10851 0x1aac33c4867804e 0xeac1d782fe90d3 0x21b62d385be90d7) (w 0x13d430586950ce5 0x1acc2c644f585e2 0x16342d386b48d67 0xabc38845bf8b7e)) (q (w 0x3741fe486f85c6 0x21ce087815890e3 0x114c398487582ee 0x115c3994877889e) (w 0x1b3243bc8770fb6 0x88400a487982ee 0x1a7c2ee487b833e 0x21f6138824e8bbb))) (q (q (w 0xff243fc23f0ab1 0x21a432d4881865a 0x3240ad48698a16 0x8dc111488382ea) (w 0x7c40fa8584910b 0x22262f885fc910f 0x192a445c1c7095d 0x193a446c6a50d4e)) (q (w 0x1a04313464f8ca2 0x18a2448c6b1111f 0x16842f346298ca2 0x179e2db84668b43) (w 0x224e35286a70bfd 0x225608d811f0029 0x192444bc6ab0c71 0x226e35385f29133))))) (q (q (q (q (w 0x22543d4489d8b72 0x1d5400a48958e9a 0x48408c811d0eab 0x225c351411d912a) (w 0x227e3b88014912b 0x52450c7590029 0x167c308474d8e9a 0xe3a451c5cb05e2)) (q (w 0x1abc2c648a5862e 0x22a61a5842e914f 0x4be098800f025d 0x52098c3a905fd) (w 0x1aac2f1475d8eba 0x20fe41f85668bc7 0x17aa455c5e30bf9 0x17ae2de82530b4a))) (q (q (w 0x22b624a84970b05 0x522ddc5a10b75 0x1a9c35247498e92 0x16962d285bc915f) (w 0x16f63ca82710fe9 0x171c10a85990bbd 0x22c630382f08b33 0x1dc64058771036d)) (q (w 0x167e0d1859f0b95 0x8be178822f0c22 0x15ba2e5c0ad0859 0xfcc1cb48b38a8a) (w 0x22de1e983f8916b 0x139245cc5450a49 0x1aac31148bb88fe 0x18ea45ec6490c47)))) (q (q (q (w 0xc341ca48bf8d4e 0x230e2a2856a9183 0x23163bc84590e4d 0x1c82463c3590851) (w 0x1c62464c2b1055e 0x1e2a465c7b1055e 0x1f9a466c7070576 0x128a467c73f08ae)) (q (w 0x11643eb48d18972 0x1d1400a48d38e7e 0x1d463a8801491ab 0x1cf446bc4770e75) (w 0x236e23b87f091b3 0x237639b84530fd9 0x1d663ac84530e49 0x1c6246fc3cb07f1))) (q (q (w 0x23863d8873901fe 0x15b2471c5bf02b5 0x19fa472c493092e 0x7dc27345a38b46) (w 0xddc28048e783e2 0xbe41dd48e9892a 0x1aac33443bb85ea 0xa32475c6970cd3)) (q (w 0x1a22146c28f035a 0x17d62fa828f8d36 0xe52342c6ab0d09 0x13bc2c046898632) (w 0x224e44982e291db 0x1792477c6850cf1 0x52478c6870d4e 0xe52479c0e501c2)))))) (q (q (q (q (q (w 0x222414c48f58732 0x1a7c2c748f785c6 0x68c00385c111f3 0x23f6298856691f7) (w 0x1a1a47fc52f0e7d 0x23c412846878d4e 0x23fc3a049018a32 0x16442c7800691ff)) (q (w 0x1646457867a8b1f 0x146a33dc02d0729 0xaac17149038a5e 0x9bc13886fc920b) (w 0x24261388772920f 0x1352485c4ef0af5 0x169c2fb490d89de 0x17de13887d68b4f))) (q (q (w 0x120e0d084910905 0x13aa487c2b10531 0x93a488c05300aa 0x7d44744913893a) (w 0xe5a48ac4eb09c6 0x144275491786ae 0x12e42b44919809e 0x1144229872e9237)) (q (w 0x1f2c22c8732923b 0x14b42c1491d923a 0x23de15788f6923f 0x248629682ab0b0d) (w 0x1472491c20d11ed 0x1d6400a4925841a 0xb8c45582508eb3 0x1c9c229877c9157)))) (q (q (q (w 0x145c276891e924f 0x24a60408926923f 0x19ba495c52d0b0d 0x9042c1466f8d02) (w 0x83414c492d8b12 0x24c6227877a925f 0xa62335c6a70cd5 0x169c14b4933855e)) (q (w 0x18b634f862c926b 0x1a7c30d49378c0e 0xbc41a286070c37 0x20c04388d4868b) (w 0x21e1ab84308107 0xff249cc5510b0d 0xf44218493b861a 0x24fe34d865c927b))) (q (q (w 0xfe24a0c317072d 0xc641ff49438152 0xdc419682fe928b 0x155a4a3c46b07fa) (w 0x8fe2b58573047e 0x13524a4c38907e9 0x58c237491f923e 0x2536296856a9297)) (q (w 0x75c264494f896e 0x4c24a8c56b0ade 0x1b8c00a4131875a 0x16a435185808dc7) (w 0x1c47c86068b53 0x82c47d460785e2 0x69400a48f98406 0x15ac24b823e834b))))) (q (q (q (q (w 0x228e45181a292a7 0xaac2c449558a72 0x1dcc13786e492af 0x1206248848092b3) (w 0x256e3bc84510ef9 0x10ba4aec3d107f1 0xf34216495f86a2 0x258e1ab838e92c3)) (q (w 0x75e2b581d70add 0x16122ccc5990345 0x3a400a49658542 0x137427f496781c6) (w 0x160c291837303ee 0x1a9c2dc49698b0e 0x1634427856692d7 0x11924b6c52f109f))) (q (q (w 0x22fc356496f90a6 0x25ce2c6841f12e3 0x181a4bac44f086e 0x12ca303c339067e) (w 0x148a4bbc333065a 0x1541b0497988fe 0x6da4bdc42d0852 0x75c2c1823d03ee)) (q (w 0xaec171497d8ade 0x20fe41f82e292ff 0x11ac237818b0771 0x14724c0c2f905ea) (w 0x18e24c1c4db052a 0x261620f86398b52 0xe8c1c288bd08c5 0x18ee4b5863a917b)))) (q (q (q (w 0x1a044b5c6b10b19 0xcf40808422930f 0x16de2db84689313 0x15a24c5c0ff02ad) (w 0x1a6625c840b0d32 0x263617f83c706bd 0xe4a4c7c4370845 0x1a2a4c8c055009a)) (q (w 0x1a2e31e85170ca2 0xd344c9c4f709c5 0x17262e481a2932b 0x16041f282331145) (w 0x16024cbc6a30af6 0x142a4ccc46705be 0x132a4cdc4bb074e 0x1a5c48d499d8a8e))) (q (q (w 0x267e25c849e9237 0x16dc0ab46618cc2 0x26861d1850a8b6f 0x11a24d1c17b0e0d) (w 0xe8c23449a5873e 0x163435486ab0c92 0x1a6c32e899e934f 0x1b924d4c58d0d5e)) (q (w 0x52438349ab82ea 0x26be2df8834935b 0x1c1a4d8c6ad0b19 0x10e43c589b38582) (w 0x10dc4b749b5886e 0x26e60bb8726936f 0x1ab635286a70d59 0x26f62bd89bb8b1a))))))) (q (q (q (q (q (q (w 0xbc24dfc3a308cd 0x3d437246118c22 0x12b401784ae9383 0x152c28081ab133a) (w 0x270e17c847f0a46 0x151c293826107f1 0x79c23a84ea938b 0x1e0c3c0850110ae)) (q (w 0x55c2d2866090af 0x11bc295816b08ea 0xb343ba810f04c2 0x115c42b840b0efa) (w 0x39c4b386e50e4e 0xfe418080c101be 0x1d14296854b07ea 0x19863c1878905f2))) (q (q (w 0xc0439384571351 0x1e0c1fc83f501ce 0x259e06f86e490af 0x1984291847510ad) (w 0x2542330c9c50f12 0x151c4a848578f02 0x1a5c4848564938b 0x11d424f865b0d56)) (q (w 0x140425c81f509d6 0x14b42a583f50602 0x196e3c182f90f02 0x9424e3c39908cd) (w 0x197c34085e91212 0x1e0c3b984b9093e 0x21a424f45e98182 0xfd418085e890d3)))) (q (q (q (w 0x149c23a820107f2 0x27143c4865b0a46 0x17a63bd87810cc2 0x1dd232dc54710ad) (w 0x1c436046618562 0x1b024e4c01510af 0x1a8c4cc49cb8762 0xac42d449998c92)) (q (w 0xb442c687750d52 0x1ab42c045a98e4e 0x7ac43d46ad8b1a 0x273e0c283b8939b) (w 0x11b24d4c9a90f05 0xc7c1fa49d1831a 0x88c00781ec93a7 0xa742d386b493ab))) (q (q (w 0x10a42f449d78b1a 0x2ac1ad80148bd3 0x27661fa83f9063e 0x1c9a4edc85f0f05) (w 0x1a9c4d849dd85a2 0x1d144ec852a93bf 0x15a22f4c5e909ba 0x278e34b89e19212)) (q (w 0x1ad42f6c6050bd9 0x142a302c58d04a2 0xb41fc49e58732 0xa41c749e787ea) (w 0x214c23149e98726 0x17a64f385e893d7 0xc644f6c027072d 0xb4433049ef928a))))) (q (q (q (q (w 0xad414c46618e4e 0x278e35589e293e3 0x72a153c2a703d9 0x11fc4ce84af04c6) (w 0x26740d58500933b 0x1e044e182f907f2 0x148c2a5852b0e8a 0x274a2f4c5e908fe)) (q (w 0x14b44de499d93ce 0x29c0b889ac9387 0x1ec00a8727015e 0x160415586c100e2) (w 0x25bc35486ab0d46 0x265a4d6c7450b1a 0x1aac33c89d39336 0x1ddc2c689ad0d52))) (q (q (w 0xe4c3c1877f0e86 0x274c23149ad93de 0x1aa435586490cf2 0x1dfc3a187770b1a) (w 0x274e3bc83a30f06 0x27a44e449ad935a 0x26b24f9c7450726 0x26e24d6c437089e)) (q (w 0x149a4fac6c100f6 0xd9427689ad1386 0x113c1bd837706e6 0xbfc27b878b086e) (w 0x1aa24d6c7810bd2 0x1df24e1c58d13c6 0xbfc1bb89ad08d6 0x11aa4d6c5e90f02)))) (q (q (q (w 0x27de17f89e386ee 0x1dea153c053054d 0xdcc4d689f98852 0x26b63c085e905fe) (w 0xbc0e189cd13a9 0x156426284ad095e 0x14ac275823b036e 0x13ec4d6847f0a46)) (q (w 0x17a417f837309ee 0x27222f4c7810e8a 0x1d141c989e907aa 0x26b62f484ed13a6) (w 0x5dc210889908cd 0xb543ba8727021e 0x26b24e4c44f059a 0x13dc1bb878b086e))) (q (q (w 0x19fa4d6c44f06ca 0x1df233fc50b130e 0xf2417f4987935a 0x17a43c08987135b) (w 0x1e041b989ac930f 0x1dea4c3c9870bd2 0x17a44c389d387a2 0x27561e489f6930f)) (q (w 0x261a42ec85d0ad1 0x17a43c089ad13c6 0x27de12b856e930f 0x131425781d10ae5) (w 0xbfc27d81b693f7 0x14924fec3eb0a92 0x70c257425784ae 0x25f42c349ff898a)))))) (q (q (q (q (q (w 0xa9c217497d8a8a 0xbfc1b984fb09d6 0x1df2153c47f079a 0x182c1784a0193aa) (w 0xe8c42689988c17 0xdcc1bb88a50ef2 0x113c4c384ed05fe 0x1e044be878b086e)) (q (w 0x28042f483c90e8a 0x524bec7810bd2 0x131402984af038a 0xdcc4fe84eb085e) (w 0xf5c15382ff0a4a 0x1d144be877b079a 0x261c23f85e90f02 0x25f61d189ea854f))) (q (q (w 0x10dc22788a50ef2 0x5ac07a49998f16 0x12b432583f308ce 0x6b435284cb0d4e) (w 0x21fc2ac82430af6 0x16442bd42438a5a 0xc740e545918a16 0x6dc25684af042e)) (q (w 0xa8c11146a58996 0x1a940d687451392 0x1de41d182430a4a 0x102c1ea88a50dca) (w 0x13ac3c584371332 0xdcc27b837709f6 0x13b43c0874505fe 0x261c23f85e9077a)))) (q (q (q (w 0xf2422782a70f12 0x218c25a42438bd2 0x12dc28542a7895a 0x17a412189d28d4b) (w 0x17ce4ef85f28487 0x1e044ea48638536 0x90e121877d0bd2 0x90c271834d1339)) (q (w 0x21fe2a285828bd3 0x21fc3c5843713d5 0x113c02783930732 0x15ea4c3c34d09ce) (w 0x127c25b8503129a 0x118c1cc838f0602 0x1a6c32486a30cba 0x163435486af0d56))) (q (q (w 0x26662278783086e 0x15144b2888703d9 0x1d144c389990f16 0x1c9a4b2c34d09ce) (w 0x19403d898791c6 0xe6423083930d82 0x26ae4d587269333 0x1d1400a88f301aa)) (q (w 0x3c41889f29393 0x19244cc84671392 0x10dc2c686a90d56 0x20c6060834d089e) (w 0x20c43c5854512a1 0xd344f7896507f2 0x17a423a82430f02 0x17a63c082ff133a))))) (q (q (q (q (w 0x1dec418c3510851 0x17a63c082ff0bd2 0x26744b2c13108d5 0x17a63c085e90efa) (w 0x19244ccc17708cd 0x274e2c686a90d56 0x11ac4eac3b30d81 0x27ce087842293bf)) (q (w 0x127c4fec30107e9 0x1634357869b0cba 0xbfc1a684e308ea 0x280622782430f02) (w 0x280e3be87890972 0x7b429381b10ab1 0x14c00a8129015e 0x139c501877b085a))) (q (q (w 0x90c3a2834d13de 0x4a62ba878105fe 0x2672307c60f05e1 0x4a62f487830252) (w 0x1d1439388f307f1 0x280e22b858c91e7 0x1a0435888f313f2 0xc04027849f0cbe)) (q (w 0x139c1c7839308ea 0x12e41a683a909c6 0x11d4291465f8f06 0x1974424849f0a5a) (w 0x1abc355869b0d2e 0x156232ec4b90d52 0x1a6e291852b0476 0x90c094865f1339)))) (q (q (q (w 0x17a43c4878105fe 0x197e500877c8253 0x19763c1865d0b19 0x1e2425c865f1339) (w 0x7b22f4c7830bd2 0xdf41c982a1008e 0xd341d484e711ce 0x1d142f48589133a)) (q (w 0x1e2c3c082ff0486 0xbfc418877b0252 0x19342b141298f02 0xfe406a86e48543) (w 0x26cc3ba45e98816 0xbc2326c10f0202 0x194431e465f926e 0x4a632d81288c7b))) (q (q (w 0x14844f389d909c5 0x26a2290c2430e8a 0x4a43c483f50602 0x1484295812988ea) (w 0x1dec0b2842c8a43 0x59622d844f124e 0x1c9c21484570ef5 0x1df4235894b0712)) (q (w 0xfe41fa899d02ca 0xfc2290c52102cb 0x17cc14c465b817a 0x1aa62c1878a8be7) (w 0x59429081290a45 0x138c02b835e8253 0x9e44b3416589ca 0x27d41c945219212)))))))) (q (q (q (q (q (q (q (w 0x1abe2a585828d57 0x119a479c4370d51 0x214621b8a0310a2 0x24de2c689710841) (w 0x524b3c37108d5 0x1d141fc89e70156 0xc5c1fa474580ae 0x14ac3a288ba92e3)) (q (w 0x4a4121847f09c6 0xe0c448858c8253 0x189c18083868e8b 0x1ac4060868107fa) (w 0x11aa313c58d11c6 0x1ac63bc86819396 0x72a240c1a10901 0x66c0e741cb8336))) (q (q (w 0x155624b8554839f 0x12122abc4970aad 0x6740f644858342 0x7be0ce81ee83db) (w 0x88a0e6c19b0399 0x125c2ac4223833e 0x13fe24a84fe8ab3 0x132a264c4930991)) (q (w 0x125428044cb8926 0x22160cf88848a03 0x78203fc07f0105 0x123c2a04083832a) (w 0xc2e172830a83c3 0xd1a1a4c2e70691 0x122c260434785ce 0x150624785428983)))) (q (q (q (w 0x85229fc48f0a7d 0x65c1094215832e 0x6f60c981bc8427 0xf121e1c2e90785) (w 0x6540ef43c585d2 0x6fe0c981be83bf 0x11ea184c2e50611 0x66423c447b8332)) (q (w 0x11f60cc847c88f3 0x237a2a1c4531105 0x115c41a488381aa 0x2246227898e906b) (w 0x181a43ac45310e9 0x113c4db460785ce 0x16de22985b6931f 0x1a428c45310a1))) (q (q (w 0x1674003459b8b36 0x164e2c980068b3b 0x1a2cac595000d 0x17040d140078b2e) (w 0x17062e181a28b2f 0x68a2e1c5c50345 0x178411a41a38b8e 0x171630482f0846b)) (q (w 0x1632178c60d05e1 0x1a9c11a458d8d6a 0x16d632885b4846b 0x184a2e3c69f0ca9) (w 0x1a7c2e645e18d3e 0x174e34f85d28b9b 0x18722eac6a10ba9 0x1a842c946098d42))))) (q (q (q (q (w 0x170635085c08b27 0x16522e2c6a10b89 0x1a542e145958d2a 0x182e34a860a8b87) (w 0x68a003c677000d 0x19dc17841a38cee 0x1836323861685e3 0x166a309c6470c5d)) (q (w 0x191c307459b8c8e 0x16be2fd85ae8c1f 0x16722edc5fb0bb5 0x66c00a459d8bf6) (w 0x6a60d480148337 0x520d0c1a10029 0x67400a41918322 0x67e0cf8014833b))) (q (q (w 0x520d3c1a70029 0x1d8400a45fb8e4a 0x18763b480148c2f 0x52317c7050029) (w 0x1d9400a46478eda 0x5635f80148ca3 0x6da006c00d036d 0x4c0db40118022)) (q (w 0x6de175847a8027 0x11f223cc2eb08f1 0x12240db447b85d6 0x11e62448478836f) (w 0x121223dc48908f5 0x114445e447d8922 0x1e044d68128890b 0x4144f8465593be)))) (q (q (q (w 0x1a5612c88848cef 0x1a7e32a84810a45 0x159439380e71211 0x19f4426883d08ae) (w 0x12e4277850b0cf2 0x1e24235839907f2 0x14b42a585470f16 0x1e0417f87830d3e)) (q (w 0x1a7e32a87850ef6 0x15f4350c2db0ac9 0x26c442688af0d2e 0xbfc1e4869e8d4f) (w 0x279c0cf469f8f02 0x2bc214897b06b2 0x1a7c1e689610a56 0x1954240878105fe))) (q (q (w 0x44006819e8d3f 0x1afe426891a8d6b 0x1c1a382c2af05c5 0xca44514725820a) (w 0x1d9642685fc8ec3 0x235234fc9df0d3d 0xd4c2174769869e 0x22f607f82988edb)) (q (w 0x17b41284909855e 0x14941f5852a9237 0x25ac337890c92c3 0x26ce0ac8726935b) (w 0xe3c4dbc05106c5 0x7dc27f49d9872a 0x160c4fcc58713e3 0x26b64d687849403)))))) (q (q (q (q (q (w 0xcf41fa83010e89 0xe643bc897b0ef6 0x272c32a878508d6 0x1e0417f83c908d6) (w 0xf244bd877a8e8b 0x25c2501c77908aa 0x1d145018a058792 0x1e0417f869f0caa)) (q (w 0x160444a84228cab 0x1a7e15a843d020a 0x26223a2c301054d 0x1c1c466843d0c72) (w 0x277c32a46398aea 0x18e631c87268cab 0x235244ac59d0c61 0x280e0088013001a))) (q (q (w 0x55a503c3bd0a4d 0x13bc35645bf8b7e 0xdcc2c446ad8f0a 0x282e18e88d49413) (w 0x10b2506c1210ee9 0x284607c8a0f877a 0xf44509c3710851 0x26ec2bf4a1588d6)) (q (w 0x286630182e2942f 0xb8a50dc5bf0e4d 0x144c21047658eca 0x226c45f857f0cee) (w 0xad442689b10d46 0x61431c4a1d820a 0x287e289857e8c73 0x1642510c2cd0ee9)))) (q (q (q (w 0xfac2c34a2389da 0xb8c1fc82ab119a 0x9e42df85fd0182 0x1c9c3728101109a) (w 0xee43838185031a 0x11ac3c082ff1302 0x1c9a466c46f02d6 0x272c4664a2582ae)) (q (w 0x1402466c78908d6 0x138c513c4eb03ea 0x148413c89c09453 0xc5c153452184d2) (w 0x28ae29685169383 0x19d2332c60f0cc9 0x3243b946758c1e 0x14446a4a2d859a))) (q (q (w 0x2124475890c945f 0x2352475c52f08ee 0x28c61fc89e70152 0x28ce214842d00aa) (w 0x1e0417f8a35878e 0x26444f488d4946f 0x28dc3bd4a39884e 0x115435848cd919a)) (q (w 0xbfc4668a350ef6 0x13cc45146b18f02 0x49409188d4919b 0x9e4158883e946f) (w 0x28f6277850a9477 0x1e2c51fc5511401 0x16fc51687749483 0x2876080843d143a))))) (q (q (q (q (w 0x1b9233bc5a70ced 0x6343838727143a 0x5ac1dc8981030a 0x11ac32a878708de) (w 0x28763bd878105fe 0x161c27c823d1405 0x15440eb856f0b06 0x28743c54a2d8f02)) (q (w 0x1e0417f86b1145a 0x26042778638943b 0xbfc23587790772 0x1ac4520846f0f02) (w 0x28743c2878105fe 0xbfc51a86810ef6 0x15442c146398f02 0x287619b84288d63))) (q (q (w 0xfe2514c3571451 0x273c4624a41877a 0x11ac4e5846b08de 0x14bc35446398c72) (w 0x275431c46a98a5a 0x273e12085549397 0x107a4e5c9cb08d5 0x273c2c4468b8d16)) (q (w 0x90c4f849cf8b06 0xbfc2a588f30b0e 0xe8c3c389eb0f02 0x171430a830a93ab) (w 0x209c1c284bf003a 0x1acc41e86290ac6 0x1dfc21983a3114e 0x276c24c83650eee)))) (q (q (q (w 0x27ae3bd833d0f12 0x18c418582ef0789 0xf4050859d0c32 0x209c20f8423003a) (w 0x12143248623112e 0x1ddc19e89eb08c6 0x1dec4ea83a30e86 0xbbe3c489db0932)) (q (w 0x138c15383551415 0x90c094847f07aa 0x1e044ed82ef0f0a 0x1dec4ea87870f12) (w 0x1941c242ef8ef2 0x1e14360833d0122 0x23cc1bd84f706ee 0x1acc314864f08c6))) (q (q (w 0x2754177852d0746 0x280a177c77b0ef2 0x197c1e244858f02 0xbbe177878a8c47) (w 0x25ca32fc9b50b11 0x741854973867a 0xe8c1c28827136b 0x27ae29985c893ab)) (q (w 0x145a4f8c7430efe 0xcf423c89f1082e 0x183c30a865713aa 0x142c25c84bf0b8a) (w 0x10cc21a87770efe 0x18a4453828f0746 0x27c642686790d66 0x1aa41f78521109d))))))) (q (q (q (q (q (q (w 0x27c427688f3139e 0x1de43be87890a1a 0x1dd410687729407 0x280c4be4a0b85aa) (w 0xbbc3c587790efa 0xb8a177c77b0efa 0x16241f782ab0a42 0x14863c488f3139e)) (q (w 0x180c29084ed13e1 0x117c3c4850d0b1a 0x742ce86188a43 0x27541e0804311e7) (w 0x13642118827070a 0x19ac45f833d12e6 0xe8c35986291362 0xf0401e88f293e3))) (q (q (w 0x108c413838513aa 0xfe2479c3a3083e 0x840ae4a0381b6 0x280c3938069070e) (w 0xef41e0841d0c0e 0x183c32b84790a2e 0x12e44f888f30672 0x1ddc3bf850b0aba)) (q (w 0x1b9420084070e86 0xa3c2c6886d0816 0x18a44d888bf114e 0xe8c42686790d66) (w 0x3e403281688043 0xef41808421070e 0x1c9c06d8a0307fa 0xe8c23389f182ee)))) (q (q (q (w 0x26c445f840b0dca 0x290e359864f0c52 0x1de24f8c46113e1 0x11d428e4a439486) (w 0x1de42908a42948b 0x1c9a290c7890ef6 0xe142338a0302a2 0x18a432783bd0846)) (q (w 0x26c43598973117e 0x90c3c28151867a 0x290e1d1840b0dca 0x18a432789f108cd) (w 0x27c64d886b3117e 0x291e2718337083d 0x2926094847f077a 0x1b943bd83a313e1))) (q (q (w 0x292e3c487790816 0x2754413849b0a15 0x19ac314867909aa 0xcf44d886b3109a) (w 0x101c27682430f0a 0xb8c13b85c8949b 0x1624155858d0c06 0x117c3c38743149a)) (q (w 0x183c2e2861508ba 0x10043bb877f086a 0xf2432d4a4f880e 0x293c5254a518a96) (w 0x1e243be82ef0a42 0xbbe3c5877b0ef2 0x26d2290c9830849 0x17141c283830c2a))))) (q (q (q (q (w 0x1b92525c40708ba 0x5f41714a4f82fa 0x1e1c29789bc94a7 0x11e252ac4ed0486) (w 0x8b428c85650972 0x183c32b85c90452 0x10042bd857f09e6 0xa3c41e88af080e)) (q (w 0x14bc45389b112fa 0x27c136825094af 0x6f430385c90132 0x11ec4d484a1060e) (w 0x1e0c2e786570972 0x292421085c50c1e 0x22fc20384010672 0x25f44ba85ed127e))) (q (q (w 0x29542c688a71362 0x295c3c38129077a 0x1dfc3bb8743086e 0x295a04cc7890f0a) (w 0x22bc21b852f1216 0x105c5254a499362 0x14cc13b8517109e 0x183c32b85c908f2)) (q (w 0xe8c28584b9097e 0x229c14786b30c52 0x10cc21a896b0b46 0x116c1bf82ee94b3) (w 0x1d0c3c48a490826 0x1b0252dc77f0eee 0x102c38386e5030e 0x5ac23384690872)))) (q (q (q (w 0x297e1de83f494bb 0xc843bb877f09e9 0x298e1808a5e94c3 0xce4532c827083e) (w 0x5443c4840114c2 0x1d0c524863d0c52 0x297452d877f0eee 0x1b941d186b30c9e)) (q (w 0x1e244be80210816 0x29245308a588043 0x296c3bf87770e86 0xe8c359864f14ba) (w 0x8421984350f12 0x16741e085208673 0x11dc26d803f03be 0x209c1c28a4b060e))) (q (q (w 0x18a43a18339067a 0x19ac453828f0c7a 0x182c2eb86111362 0xc843bb877f086a) (w 0x1acc3278a5d14b6 0x8421987890746 0x27544f588489493 0xce419e88a7107a)) (q (w 0x171430786151492 0xc8401084350866 0x18a43278a5d14b6 0x1ddc3bf83a30d66) (w 0xf62010c7890e86 0xce61fe83f5015a 0x275601580df0395 0x11fc524c3130959)))))) (q (q (q (q (q (w 0x12dc25c878314b3 0x5442d187850a16 0x290c52dc3a312d6 0x290e20586e509da) (w 0x10842c2864d0e4d 0xff41de851f01b6 0x11fc4d4830107ea 0x26c445f878b08ea)) (q (w 0x5941d181510f0a 0x29743c282ef05e6 0xdfc35981510c9e 0x102c372841308b6) (w 0x843c38a430746 0x9b42b24a438f12 0x12840de85c90a76 0x1e0c4d484b9060e))) (q (q (w 0x20f449f87430efe 0x11fc0b2426d914e 0x173c32b847b04da 0x13b427985c50c1e) (w 0x1e1404c82f314b6 0xdfc3bb877f02a2 0x1e1c20084070826 0x1e2420586e50042)) (q (w 0x59204cca430746 0xcf43c2415185e6 0x290e06d83fc84db 0x26d61c289b50705) (w 0x25f252dc31d10e1 0x211c3c240998132 0x1e0c5258313067a 0x168c28584b70972)))) (q (q (q (w 0x2934359896b0c52 0x101c2e2861508ba 0x10cc21a87770efe 0x280c50d4a4d89da) (w 0x286e1de8419013a 0x138a530c0db02d1 0xcf43c28a6788fe 0x1dfc3c18a4b066e)) (q (w 0x29a621984350eee 0x1ddc3bf8a1b0c45 0x42453087269437 0x109407c803d0b3a) (w 0xe1418380651436 0x142c411833d104e 0x168c52e8a690972 0x25ac45f86290c9e))) (q (q (w 0x10dc3a189b10d66 0x1b94308845d08be 0x101c30586730816 0x10cc21a87770efe) (w 0x1e240108787149a 0x296412146738132 0x18544da833d0f0a 0x142c25b84bf0b8a)) (q (w 0x1e0c3bb877f09da 0xbcc3a288269437 0x11fc2718165066e 0x286c4da826d06fe) (w 0x104c3c487810f06 0x1dfc2e286150746 0x8c40f0426d8eee 0x12e442487458ad2))))) (q (q (q (q (w 0xc84178868f04da 0x193c2d18a5d05de 0x1acc4b5883d0c52 0x1ddc3bf83a3114e) (w 0x104c22d878906fe 0x26421b8433086a 0x8633980210f0e 0x2662a583c90a45)) (q (w 0xff2136c7450ac5 0xc4c25942ef81be 0x19ce2a6852485e3 0x1a3e1b583690705) (w 0xe0c02080190b39 0x2b446a4745870e 0x286e170896c9093 0x1132526c2c30909))) (q (q (w 0xf0a321c60b0c86 0x296628c85170146 0x10a4216835d1461 0xf4c08f88d494bb) (w 0xd22530c429085e 0x29a61c383830082 0x28ca535c3750119 0x286c2344a3387a2)) (q (w 0x1e2451987870746 0x1acc32780210ef6 0x11a4170884e9437 0x26d2427c6b30c9e) (w 0xda42e484b90c1a 0x142c25f817b0c86 0x213c29986a909da 0x18a43a187770efe)))) (q (q (q (w 0xe8c234896b0b46 0x23f2427c6b30c9e 0xe8c234884f05c2 0x193c453883d0f12) (w 0x213e0108a1b0d66 0x272407280dd1355 0xe0c18083ff11fb 0xcdc02a83a308d2)) (q (w 0x1e1c1e88429085a 0x1acc314864f109e 0x21c2427c0210ef6 0xd7417f88d50626) (w 0x29824d5c78106a2 0x1e0c525833714b6 0x1b9420087770efe 0xf4c46a49c98816))) (q (q (w 0x286e1ae8a5d10e2 0x111c38384431391 0x146c1de8a5c9393 0x15943c285c9044e) (w 0x29644e484b908ee 0x1acc147883d0c52 0x183c458862d114e 0x1ddc3bf84430a5e)) (q (w 0x1004203877b0e86 0x29a4000830a9393 0x292c30a861f0692 0x100420385c50c16) (w 0x21c4530400188ba 0x111434787070602 0x29741e989ab0002 0x1b943bb877f099a))))))))) (q (q (q (q (q (q (q (q (w 0x1dec3c18a350816 0x30406d8a248003 0x147426989d68693 0x1dd42df87450422) (w 0x235451b812b0e4e 0xd241fe8301063a 0x10bc1de83d301f2 0x184452583370852)) (q (w 0x101c3a187770efe 0x1b9422e845f0802 0xa3c2c6886d0816 0x1e0c3598629114e) (w 0x172410481de8257 0x183401f851b0baa 0x13641de855d0c2a 0x25ec2858385136a))) (q (q (w 0x4ac1b2836f06d2 0x1d0c3bf80010f0a 0xa3c22e840706fe 0x18a44d8866b114e) (w 0x213c4b585a30d66 0x6010877b0f12 0x142c095c36f09e9 0x133426cc4b90693)) (q (w 0x13d63c487770efe 0x13522eac30107f9 0x2962306c36f06d2 0x183c458862d13d6) (w 0x13d43c284770c1a 0xa3c33585a30002 0x272445389b112d6 0x843a187770efe)))) (q (q (q (w 0x213c22e8401080e 0x1dec51987870f12 0x167c33340018042 0x199e000897c89eb) (w 0x4a43a2c31307e9 0x29640518894909f 0x6ec44ac5170a32 0x127c252803b0aba)) (q (w 0x37c18088d50ee6 0x17a41fc83f513ce 0x1b9420087430eee 0xec47d49c98816) (w 0x3743b988d5041e 0xc0418383fd01be 0x14742ae8533093e 0x27241de83d30a2e))) (q (q (w 0x1dec3a187770efe 0x23ee23b840b0dca 0x142c17f84b71491 0x272627184ed09ee) (w 0x157428584ed139d 0x26ac4e484750a2e 0x29741de83d3078e 0x1e2420586e50f02)) (q (w 0x23f42ea49ab8f0e 0x138c19b835d104e 0x120c25c850b09da 0x295c3c589ab0f06) (w 0x1d0c3bb877f099a 0x1e2433380210ef6 0x168c31488a7051e 0x1acc327846712d6))))) (q (q (q (q (w 0x17563c383a30002 0x209a4d5c52f1215 0x292e1fa8301143a 0x268a52bc0db1371) (w 0xc74413833714c2 0x295c1fe4a5d8602 0x1b94010877b14ba 0x119c31486670816)) (q (w 0x41d186b30c9e 0x23ec3c14a5d8f12 0x1e1c2ea878514ba 0x24fc3c486670042) (w 0x24f22eac8a7051e 0x5c419b8707023e 0x23f41808727104e 0xf441fc83f51406))) (q (q (w 0x18a432784670baa 0x1dec00083a30d66 0x199c20586e50042 0x1cc0b440018f12) (w 0x1c1c36080d7022e 0x5ac0be817b0dca 0x14c27540218e4e 0x199e1ae85d5885e)) (q (w 0x23ee25a832f095d 0xff252ec2cd0ee5 0x179c0ab4a6d863a 0x210642082e28bcf) (w 0x29be06e80d511a9 0x11ac538c3b50d81 0x29d618084ac94e7 0x233253bc4d1052d)))) (q (q (q (w 0x16042bf853b0a72 0x14ee2af857e8a73 0x29cc00089cb0ef9 0x1952000c0010efa) (w 0x13cc285465594e6 0xcb419c4a73873a 0xc4c19c4a7985ea 0x3045204a7b85ea)) (q (w 0x29fe1de851a94fb 0xb8a4f5c60f13d5 0x29f42104a819242 0x2a162cf86929507) (w 0x2122543c3e503c2 0xe14032816901ae 0x10b4217833706ba 0x5f438386e5022e))) (q (q (w 0x25ac447816b02f6 0x9a417148498746 0xa5a544c56f0cc2 0x13b410684e503b6) (w 0xb542d487750ee6 0x226c393866105a2 0x175c04145a99362 0x39453645c38b86)) (q (w 0x2a2e07283fc8baf 0xd744c688d5062a 0x10b421783d306a2 0x111c3838117151b) (w 0xe8c359864f08ce 0x1e2c393837f0f02 0x119a547c7271092 0x2a4e1d18a9190a6)))))) (q (q (q (q (q (w 0x2532547ca8f0ef9 0xef417f851b0986 0x1c1a4a6c42d12be 0x3e408b8299055e) (w 0xa3c44d8a2d129a 0x1dcc10688a71362 0x1e0416882d50eea 0x2a324a6c0010e4e)) (q (w 0x8344994a8d8f02 0xb4416a87750ee6 0x2a56108851a9267 0x10430f852d0b2a) (w 0x209c1c38a6912a2 0xff41de8301062a 0x3944f384450eea 0x45c00b8707024e))) (q (q (w 0xe8c2338a8d146e 0x1acc147888f0c9e 0x1e044a688a712d6 0x1e1c1bf87430eee) (w 0x4266877b0e4e 0x25344248726929b 0x5ec54948498ef6 0x1df44248a8e929b)) (q (w 0x199426048498ef6 0xcac21f84430ccb 0x193c285846708d2 0x2a364b586b30b46) (w 0x1dfc24c83a309de 0x1e14000855b0eee 0x284428e4a8f8f16 0x1dd43b9820d0532)))) (q (q (q (w 0x1c9c33082d105aa 0x145c2bb84d49527 0x10b421783bd066e 0x26fc2238707022e) (w 0x1acc147866b0c9e 0x1e0c23b88a71362 0x1e14393877b151e 0x22342c04a8f8f16)) (q (w 0x223622382b508ce 0x21243be8a8f0f0d 0x6e4170824e951f 0x12bc2be87730a22) (w 0x1c9c33082d51526 0x22bc2d1850b096e 0x25ac2d0828f1136 0x1e1427788a71362))) (q (q (w 0x2a4a54bc3a30f16 0x229c4d8828f1136 0x1e1454b878308ee 0x1dec3c38a8f0f16) (w 0x2a3e424847d0efa 0x282a549c02f0395 0xcdc48f4a0b85a2 0x247e216842f077a)) (q (w 0x2a4e2578a930959 0x14b41558a770a31 0x142c27685830b12 0x27ec3ba8a93096e) (w 0x2a5e16882d51416 0x2a5a54cc32b1145 0x25ac147889b0b46 0x43c388a71362))))) (q (q (q (q (w 0x45c4998706952f 0x226c335891f01f2 0x11dc45389b1051e 0x1e1c1d18a970f06) (w 0x2a3c3bd878508fa 0x212642487270efa 0x14b42c686031511 0x26c445786610afe)) (q (w 0x2a2618983fc9267 0x2a4a547c2690add 0x12bc4fd857304b6 0x146c107858e84b7) (w 0x100c2bb87731162 0x2354234846701d2 0x1b941de83d311fa 0x19c50d83f507fa))) (q (q (w 0xe1418083070606 0x2a5e19b835d104e 0x13ec54dc05303d9 0x12b227dc4e309d6) (w 0x209c17f83010986 0x2a76271833706a2 0x15dc54e84751129 0x19c0348467087e)) (q (w 0xa3c447864f09da 0x25ac3598a8d0c4e 0xe8c24c855b114e 0x189e2618a488aef) (w 0x235418983d307e9 0x1e041a8835d05fe 0x1e0451a8576912b 0x1e1c3a187770efe)))) (q (q (q (w 0x1df4000877b1092 0x1e2c424877d02ee 0x1ddc3bf8a968aef 0xa6c5064a498e86) (w 0x3e422385790e0e 0x10bc27481db1332 0x142c53984ed1492 0x1e2c3c0823f096e)) (q (w 0x26c444d88a7051e 0x193c4b585a3111e 0x28d41d187870d66 0x1dec424877d0002) (w 0x13a62bb87830906 0xa6a2bbc2a51535 0xac259457981fe 0xbfc536831d0986))) (q (q (w 0x22563c08351112a 0x239c506c23d0909 0x14b42c3856f03ae 0x22544e484750a2e) (w 0x1e1c3c08a4b077a 0x162244ac3a3145a 0x22524e4c4f911ce 0x25ac147888f0b46)) (q (w 0xbfa44ac001114e 0x28ac2b54a4989ee 0x100c1a484b70936 0xef447e846908ce) (w 0x286c1fa83fd0dca 0xd741c183010606 0x13343bb877f066e 0x15dc2754a1b8746))))))) (q (q (q (q (q (q (w 0x20944cd45779392 0x186c30586710656 0xc043478a690c3e 0x119c06083e307fa) (w 0x5dc1d1846902ae 0x1dfc50d842f01f2 0xa3c2ba84cd0eee 0x25ac2d1888f114e)) (q (w 0x1dec359864f0b4a 0x1e1c44a87830002 0x13a43bd88490efa 0x1dfc0bb8a8c89d3) (w 0x182e24c855b0eee 0x10b230dc2b105c5 0x20961e9861f8236 0x2256530835311aa))) (q (q (w 0x1e2c1d184ef0c15 0x1462305c7850002 0x167c0ef85370412 0x14de3a1877f0bb6) (w 0x184421f85350af5 0xcec4cd84d70a6e 0x1dfc4d684ef0682 0x1a8c33c84770eee)) (q (w 0x19ac453828f109a 0x182c3c187851362 0x21243be87870f16 0x253c24f453789d2) (w 0xff41de83010a2e 0x3e42df80c107f2 0xa3c49f8001123e 0x11dc4d8866b114e)))) (q (q (q (w 0x182e4ab82e28bb7 0xafc38385790ee9 0x145c24284d1058a 0x162429685530556) (w 0x131428584ed0b06 0x292c1de825b096e 0x1acc314884d0cf2 0x26c444d88a7051e)) (q (w 0x1e1423e85370746 0x1e1c3bd884909d2 0x176a268c0010efa 0x1e1c268878302ee) (w 0x13a43c288490efa 0x99a268c77b0a6e 0x9f42b642678402 0xd444c9427d8aa6))) (q (q (w 0x14de2bb842e89d3 0x15b617a8333047d 0x15de2cb85d303bd 0x18e22bcc9df09a1) (w 0x1344235857914e2 0x229c147851689a3 0x176e25b84ac8af3 0x147437283bd1405)) (q (w 0x282c499847502fa 0x229c14787270b52 0x134421b87871093 0x253e3c5877d0002) (w 0x19244a783a31331 0x1df43c58437109a 0x2a0c0ab494f89a2 0x13e416285889333))))) (q (q (q (q (w 0x161c0eb8a4c93bf 0x17f427b860a9437 0x5f4189884d05fe 0xa1c0e886e50966) (w 0x1214262857304d2 0x1c1c4ef8a1b0aa6 0x182e3c08439145a 0x25f40be89f10dc9)) (q (w 0x2134324846702d6 0xe8c00084d10c16 0x1212305c77d129e 0x12dc2b9827d0502) (w 0x9f627684f90a16 0x172411489130a31 0xa1c372817d05c6 0x183c25b857304d2))) (q (q (w 0x9f44cd850b0ee6 0x1d0c3bb877f09da 0x174c041829a84fb 0x209c338833f0836) (w 0xd2428583031046 0xb8c1348573096e 0x10cc21a87770efe 0xd407b42818746)) (q (w 0x1b0406d828701ef 0x5dc0be87270dca 0x1dd4155828102d6 0xe8c13e865f0b12) (w 0x286c2968553090a 0x10cc21c870713be 0x15d43be84cd086a 0x19e42fe894f0002)))) (q (q (q (w 0x16843598629109a 0x26c444d88a7051e 0x182c3c1878709a2 0xa061438a4e84fb) (w 0x15cc2a9833f890a 0x13e428584b70ad6 0x102433a434989da 0x1b941b288230806)) (q (w 0x131c28589f105fe 0x1ddc3bf8781096e 0x25f400086790aea 0x19241d1846702d6) (w 0x15ca2e9c4d1109a 0x119c24285d30502 0x154442686490746 0x1322140c0010aa6))) (q (q (w 0x1c1a0a8c48302a2 0x1334140894d13be 0xa063be894f04fa 0xa042b581d702a1) (w 0x9f41d184670692 0x182c42686490cf2 0x41bf877d129e 0x18e20a8c4d10826)) (q (w 0x272a13ec2f505f2 0x13442098339065e 0x9f43c0823f0503 0x155a1a4c1510002) (w 0x6b64a884c9035a 0xa060a8827d0501 0x11bc2c4816b1209 0x155e134863909ee)))))) (q (q (q (q (q (w 0x17f42ab8a7908d5 0x15cc2688413109a 0x5441a482810002 0x13bc287859082a3) (w 0x25cc19e89ad0746 0x1e143c384d1086e 0x14b44854281896e 0x442686a30ad6)) (q (w 0xa0426884370f0a 0xa060a8877d0f16 0xd2616182c50909 0x143e21c87070b12) (w 0x143c4be832511e5 0xe8c413850b09da 0x1d0c3bb8499098a 0xa043be833d0002))) (q (q (w 0x18a44268679096e 0x5443c286b30c7a 0x16722abc78709a2 0x1dd429081dd0782) (w 0x10d4219865f0c22 0x136c3a187770efe 0x25ca1e0c4d509da 0xc1c18183c114be)) (q (w 0x1e0c23b849f0602 0x24fc147866b0aae 0x1acc45389b10c7a 0x5443c2833d0f0e) (w 0x12dc140877d09a2 0x142c19386648a43 0x1dfc27683a3104e 0x155e24c855b0eee)))) (q (q (q (w 0xc0428781d10961 0x10d42b98557104e 0x294c37244b18866 0xa4410687730506) (w 0x15cc29682690a32 0x13b432f87750ad6 0x1e0c23b84d509b6 0x18a4147866b0962)) (q (w 0x229c4d885fd0cf2 0x11f43c3884d0d66 0x13440a88785067a 0x148400082810efa) (w 0x18a431e8a648503 0x5443c2833d0d66 0xa06140877d09a2 0xa02258c3010671))) (q (q (w 0x96c00084c31396 0x96e000815108fa 0xe0c24f850309a9 0x26c4314893f0cd6) (w 0x11dc25886b3114e 0xa0413e825b0f06 0x104c0a88785067a 0x28920a8c78709a2)) (q (w 0x161a073c0c101ce 0x96e21c87070692 0xa06094832f07f5 0x28821fdc8930afd) (w 0x1b940be83fb0562 0x2a4a258c2690506 0x7dc2c344d193f6 0x14861a489a28a1f))))) (q (q (q (q (w 0x10a22abc0c902ad 0xe8c51e459186e6 0x182e0d584fe8ba7 0x30412c86050ee5) (w 0x9a429382810402 0xa14527425982a2 0x51c3924281890a 0x239c0f281f30eea)) (q (w 0xa040f9c0f909ce 0xef4210841f066e 0x1e14276816b04b2 0xe8c2e986a508ce) (w 0x19e4324877d086e 0x1e2c359863d109a 0x40eb856f096e 0xe8c16f846684b3))) (q (q (w 0x10dc12c852d0afe 0x213435186490efa 0x147c52342598f16 0x13b4359863d077a) (w 0x14b42bd84ef0f0a 0x1df421b884d0d46 0x274302448582a2 0x28e1ee86230146)) (q (w 0x107c19b81f3067d 0x4a419080a30842 0x5ac2588773090a 0x13bc27984670f0a) (w 0x1ddc3bf83a312fa 0x1524359863d0a1a 0x15ec276857304d2 0x54412c856b0a5a)))) (q (q (q (w 0x1df421b80010c92 0x28e3c5884d0d46 0x5440518a330ef5 0x7ce15c859e8147) (w 0x15ca12cc17713b9 0x7dc506433f84d2 0x75c2b7887f0b0e 0x40a880a30a8a)) (q (w 0x28e199846a8003 0x11aa242c47f0c4d 0x19540a844b1865a 0xb7c35640018002) (w 0xc5c256415192de 0xd1602283448cab 0x197e032807f1365 0x2902332c1f503d9))) (q (q (w 0xcdc1ad897511fa 0x11dc24f46718d56 0x229433ac3010f06 0x19d41fa46a5871e) (w 0x25d433ac3bd12e2 0x1e14392c6a5066e 0x263c453893f0ce2 0x208e3c380010ef2)) (q (w 0x1b940f5888311a9 0x120c17f854309d6 0x27a4452830d00ca 0x7ae3c0838f0726) (w 0x265a411c4b71045 0x120c1b284e309da 0x1ddc3bf88a503d6 0x145430241eb8e86)))))))) (q (q (q (q (q (q (q (w 0x304537849f12b2 0xfd41fc87830602 0xd6c4ba83bd12e2 0xb343b981eb066e) (w 0x2664194810f0eea 0x1e14338893308ce 0x12dc00087790e4a 0x169442686491046)) (q (w 0x229c49f86b30c7a 0x219c1fe41eb8f0e 0x7ac3c542cd8632 0x181428a849e83d7) (w 0xcdc3b9850312ea 0x138c338825d10a2 0x9a427787850b52 0x25c424187830ae6))) (q (q (w 0xfd418080010ef2 0x8fc1f583f90182 0x13b4453893f0f02 0x1e1c42686a30af6) (w 0x1e2c0f5856b0a5a 0x16a62a8895083d7 0x120c27184f705fe 0x19c61c788a5061a)) (q (w 0xfd41868a2d05fd 0xcdc1a6841f077a 0x107a392c7810ce2 0x19d635283370cea) (w 0x8140bb8a9912dd 0x282c12e87270ee6 0xef41df836507f2 0xc3428b851905fe)))) (q (q (q (w 0x15443c1833908ee 0x15ac2b986550a5a 0x1e1423e8675096e 0x1ddc3bf87810e4a) (w 0x104c00087790e86 0x24fc359863d03d6 0x7ae3c388a7051e 0x1dca12ec2f50b51)) (q (w 0x1c41cb45a98376 0x25d453783370ceb 0xef419c83fd0776 0x104c3be8971062e) (w 0x119c0bb88488e4b 0xe643c3884d0c92 0x208e3c5877d03d6 0xf6c2f086330821))) (q (q (w 0xc0419283390612 0x18ce250849f0046 0x12dc392878308ee 0x104c2ad87870ef2) (w 0x5dc33047258dca 0x19862b5852d0afe 0x24fc41187250f09 0x1e2c3308463114e)) (q (w 0xe64324846702fa 0x442686a303d6 0x28b419c46618efa 0xe244c94725862e) (w 0x208e53c833905fe 0x1e04392848304ba 0xff44ea84b49093 0x219e18b8655098a))))) (q (q (q (q (w 0x14640bb8a0b0e4d 0x18cc25b856b0a5a 0x11f4433878308ee 0x156c3c388490f0a) (w 0x19843bc817d0dca 0x24fc147846308ce 0xe6442688a70c92 0x1df4000841303d6)) (q (w 0x1dc03888d483d7 0x147411585408c67 0x13e42c246618a2e 0x1b02424c2810a42) (w 0x1de41ab83970c66 0x271c35248e78002 0x192449f817d0696 0x229c37282ff096e))) (q (q (w 0x219c3138655109a 0xf1c473878508fa 0x1e044b8831707a6 0x1a9600087790f0e) (w 0x1df2433ca3f05fd 0x1a960f5877b0d4a 0x7b41e982a50861 0xb341c9804f11aa)) (q (w 0xa9429b88e8854b 0xd5c27184eb03ea 0xec107859c854b 0x23f430c851d0ee6) (w 0xff418483bd01be 0xc04192802307ea 0x1d0c3bb849f0942 0x145c52b8a4091d3)))) (q (q (q (w 0x23a425b856b0a5a 0x119c231817d0dca 0x241647e896e91e7 0x17141c883e506b2) (w 0xf4c30a85170c66 0xfd41fe8309077a 0x127c25083010046 0x43bc87770efe)) (q (w 0x242e453828f127e 0xcdc28b83bd0851 0x140c2b584d50a5a 0xe9c360890b096e) (w 0x19ac4798399074a 0x26c4324893f051e 0x1e1423b884d114e 0x1dec0008779054a))) (q (q (w 0x1ac417f42a58f0e 0x1e0c24182a48d63 0x7ae3be81eb0d4a 0x22941668a2f0729) (w 0x9a42b842a5862e 0xa92479c52d0d4b 0x1c9a485c97107a6 0x2b41fe491382b6)) (q (w 0xa964b88317054a 0x244a499c0010ef2 0x244e03280c102ce 0x253617f84f7139d) (w 0xcdc26e86a90d15 0xf2c23a8633072e 0xef419c82a70776 0x1e044b8831714f6)))))) (q (q (q (q (q (w 0x24cc3bd87870f12 0x1a2e0f580010ef2 0xfe43c583cb1491 0x13c4898a5511aa) (w 0x138c27586ab061a 0xb343c0838f0726 0x2412354c0010ef2 0x23541de83f90bd2)) (q (w 0x1aa419b835b083e 0x16940008779059a 0xff22f4c6b30c7a 0xe241ad86a991fa) (w 0x119c28584ed09c6 0x43bc85e90732 0x25ac2d186b30c9e 0x1a2c3c184830972))) (q (q (w 0x1dec0f587890efa 0xbd418683388bd3 0x13e02783928d17 0x138a355c35b09d6) (w 0xe3c241830d14aa 0x43bc83571216 0x25c41e988e6920b 0x239e0008779062e)) (q (w 0x120c25c8a2309c5 0x24141cc88e70f06 0xd5c3c487870a5e 0x14da482c0010ef2) (w 0x24143c588e70906 0x7ac000877906ae 0x18cc1dd45e98bd2 0xc5c4b883390796)))) (q (q (q (w 0xff453786e4920b 0xb3446a490b8816 0x2c451c46ab8d56 0xccc0f589c09227) (w 0x17a423e86551266 0x24ce3c080010ef2 0xc224a7c52f0afd 0x12842e280230c2a)) (q (w 0x12e41d383a50a62 0x1ddc3bf89a913b6 0x229c49f87830002 0x25ce1de83fe92b3) (w 0xcdc028841f11fa 0x118a47ec38f072a 0xd64354497d92b2 0xe942e246a9871e))) (q (q (w 0x8c23383090c2a 0x27aa474c4a111d2 0x276c1d383a50a62 0x264e3a187770efe) (w 0x25f6426864912f9 0x23a24cbc5c50c29 0x1ddc3bf89a90972 0x213432487830002)) (q (w 0x101c453828f127e 0x25f420586e50802 0x1e14499878308ee 0x7ac3c4877d0bd2) (w 0x91c2b241eb8f0e 0x1c9c07c81588bd3 0x24ce284856891d3 0x18cc4bec3370725))))) (q (q (q (q (w 0xef41ea89751333 0x23f647e830d0252 0xf44094c30d0251 0x18f447e877b0d52) (w 0x1de43c581eb0d66 0x1b041cc84650002 0x1aa63be885308c6 0x14fa4bac2d51371)) (q (w 0x5424d1c60f0d22 0x5463be878b0d52 0x90c17f834d14cd 0x11fc3c084850132) (w 0x15bc0eb8848890b 0x1aa62a2885308ca 0xeac1d78a0505fd 0x21263c082a50d82))) (q (q (w 0x161431981f90119 0xa04290833507aa 0x15ac0eb89510a46 0xa9436084810ade) (w 0x1194231816b0732 0x43bc878110a6 0x1e240a886a90a8a 0x15aa0a8c77d03d6)) (q (w 0x27e443f4281894e 0xa92290c5450696 0x214c23186a98732 0x26ce3be80010ef2) (w 0x228a4e0c3d110c1 0x1aaa4e3c3a5074e 0x211c15383d50666 0xc5c3c0847f109e)))) (q (q (q (w 0x11944ba89c28d57 0x26cc3c184b910a6 0x1de20a8c77d02a2 0x14fa424c0011092) (w 0x8cc1f2884f950a 0xf944d149b38af6 0xd6c1c949c38466 0xfe24e5c63311aa)) (q (w 0x1b024eac3d501c6 0xe644eec2cd1396 0x16044e1857a93d7 0x4a609483f49387) (w 0x1b043c0886b11f9 0xf541e489eb08ce 0x1dec359863d0252 0x1df400087791382))) (q (q (w 0x272a47ec78b03d6 0x18cc1d783950622 0x214e42988fc8623 0x213435686a31365) (w 0x1e2c429878509de 0x7ac28687430efe 0x90c43f46ad82a2 0x87c16c48538986)) (q (w 0x1dc03d852710f6 0x107c36083bd0c66 0x43bc86b30c7a 0xcdc1ab835b0ef6) (w 0xcbc199838f072a 0x1de43c0885312a2 0x1ab42a2856b0002 0x7aa429c78903d6))))))) (q (q (q (q (w 0x107c3bd48499092 0x18cc1c883370a42 0x1de4359863d0d82 0x149405983bd0002) (w 0x120419783330a46 0x15ac429884912a2 0x1e043c486ad0a8a 0x274c393452183d6)) (q (w 0xa941fe839901b6 0x1de420586e5062e 0xd3441c40db8002 0xc4431982ff0d5b) (w 0xf241ea86c10f02 0xc4600087790252 0xc2241cca031371 0x133c4d484a10046))) (q (q (w 0x185441c83bd083e 0x119c28584f10b8a 0x1e0c25c87770efe 0x18f442686790c92) (w 0x4453893f0d66 0x56c0dd806a899f 0x1c9c3b9803b0946 0x30406f8a6f0602)) (q (w 0x20e61fc83f51406 0xef41ea8999083d 0x1b0430885af1072 0x133c1cc8461074a) (w 0x1e1425c87770efe 0x101c20087830622 0x24fc359863d0b4a 0x1de420586e5114e)))) (w 0x28cc3bd80db0002 0x7ac3be81510a42 0x1b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712463),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80274013634694),(16,8080457604843490779166),(39,936862535503929483),(63,113810124980367),(65,163834346430474),(67,1058466323049865370),(76,139104530219221),(81,15638208713),(109,123156980023388),(115,86444948394486318286241818),(123,6789163015433339715729),(142,707150362641645626),(148,1094503916161851566),(149,307042076882518961542083969090),(151,981886983952629915),(152,1026944424327389391),(178,8707921672962785788108),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,220458792681506),(210,92918531571846),(211,95117554827398),(212,99515601338502),(214,623997044361376266063024128200),(219,194621209362531),(222,161631833481222),(223,161635054706694),(229,819750800968704134),(230,1035927981128999046),(231,1035927981531652230),(235,16712106153),(239,163831125205002),(240,13724936101522781667380),(246,837765199746654346),(247,1053944578930204810),(249,1842040973782655010),(265,11289668611578937106450),(266,11289920815357093109778),(273,837769598330101906),(279,247613398103517356857225396245),(282,126034796609696959604080660),(287,9298280542513307353300),(289,1094505017351143598),(299,1099011914909294775),(300,102816014934049),(301,76473560885451966210875483),(302,1139547610359300309),(307,828762947891413043),(310,931043344219167655751412547668),(318,15101239470),(320,1121530463137849543),(326,136351858475160),(327,3449203),(336,1589837196700745816),(338,127007553347758),(339,9150625517433353994438),(358,13960339591),(375,13289054361),(376,127558852616358),(388,1468216364308684806),(389,1468229558448218118),(412,133055538430150),(415,16712007737),(418,2028463814962558657141726528421931),(419,12175328513094859710474),(420,1139514621251879069),(477,123159598211216),(480,2268364312648779157644852073799253228896760648434318901254),(481,1522266157712302098),(482,1522279351851835410),(509,4612208486565724749856),(572,194620672491619),(573,194621209395299),(574,16242262243),(576,15705358563),(577,16242229475),(578,76473745663677920228008110),(600,15101141191),(608,1621361843598311496),(612,128108541313192),(613,136355079848104),(616,9187523510829667762350),(620,500916249595990120877827675837286534676546),(628,1139539913509396685),(634,198468560125986),(637,71032730754029767500349595),(639,130307833036972),(640,138554371571884),(647,139104597418157),(667,9335110971468977619118),(668,7707625170971151912696707281289250),(669,114852565094394337404878905),(671,13724918087124272185396),(672,13724936103172250435636),(673,10551974489564368805902),(682,1117027414004367540),(683,86441664338047417159204889),(684,1135043461982617780),(694,9298280542513038762185),(699,3689610052110486093834),(700,522480785271013458),(710,3539038),(711,14351864145614343323654),(712,130306826453197),(713,14499438098204019736582),(714,14647012050793696149510),(715,213311967100962),(716,34458075469069042502090770),(717,14942159955973048975366),(718,15089733908562725388294),(719,224856839192610),(720,3449143),(721,3481969),(722,3514655),(723,3547451),(724,819750796605579271),(730,3514653),(731,29319698112917294823981078),(733,2547999),(734,1117015865104793657),(735,423355959239458838),(736,216060746170402),(737,3911160132179350274058),(738,14499591248083033849922),(739,3187043),(740,222108060123170),(741,120406859243667),(742,3186983),(745,13577366647034503503951),(746,1058470171944501387),(747,15503450247),(749,127008761233513),(750,3186995),(752,3187015),(753,3383607),(755,240188780772685932243049463830),(756,113643491678315715204898855),(757,1292563883072208918),(758,3547447),(760,3383611),(761,423371354281492506),(762,3039547),(763,1117005962520502327),(765,711649014735487006),(769,3547457),(770,423369154989801494),(771,2028466290842674116885172300431366),(772,3219787),(773,130307833036969),(774,1630361895557636173),(775,14942313105852063088706),(776,15052993570294320398402),(777,3318099),(779,1035908187906162790),(781,1441220604195176480),(782,1089951383434608754),(783,120410617389203),(785,282280555201983913344918634514),(787,136904701657289),(788,3514703),(790,3187027),(791,702641815480746012),(793,932340790176391311),(796,123708749971630),(797,2842911),(798,3514715),(801,2515266406971510306941989988876316),(803,1116972981198831736),(806,9334903777290224918555),(807,3514721),(808,1053922586415644778),(810,127558852821199),(813,1098995421160906905),(814,601708380075738858598456557638),(815,708164270802527116120000036890),(816,921139219441970303187357958226),(818,1067455377946534026),(819,129207784661131),(820,3383659),(821,3416427),(823,3481963),(824,626472924439956032711223271626),(825,1139544311555596466),(826,932356186828841099),(827,15975443367817631907869),(829,936862532081139847),(831,59380607991888),(832,15101190318),(834,3383667),(835,3416435),(836,114363101986951),(837,133055538389193),(839,12322848430735546228806),(842,837771247530205330),(844,299612622926008835875686055961),(845,76171477315282266889027794),(847,37782916783065480691146781),(848,1693419988130267197),(850,136905574121529),(851,4612231017761222754398),(852,127007485968465),(853,9150679564477508739246),(854,1058459725644046478),(855,139104530301141),(856,9335174027361922941128),(857,3506270),(858,8412526043962317013138),(863,544992186069614648),(881,684627416971264024),(898,1441184320109936669),(914,626472924439956034361161801902),(930,15503868105),(932,819735405792378934),(934,837749804301860922),(936,927821796849270862),(938,981864992377716826),(940,8264852994036614611039),(942,125903880405126),(944,247614909555980318217855205410),(946,51681073496096),(948,7637875396051473678470),(950,120410281820299),(952,1135006073687965820),(1040,16309248198),(1041,5132048863735691376902158102962383),(1042,14698127507),(1043,1504255607157899334),(1044,196819561537571),(1045,113813011112078),(1046,3383655),(1047,2629919),(1048,129207314825421),(1049,1117019166458323040),(1050,10551947470165694996502),(1051,708176663915671796788658708502),(1053,932357836364963985),(1054,3449209),(1055,4464634531777025081376),(1056,4464634540573118103584),(1057,1008921229389275232),(1058,8264979067335235330075),(1059,1094503917638443206),(1061,8486484160886587252763),(1062,3383390),(1063,36272091640017462015459362),(1064,4612122917624390877215),(1066,436900846807679008),(1067,113811131588747),(1068,3481959),(1069,1914086473058533414),(1070,544992735825428536),(1071,544999333499224152),(1072,129207314825423),(1073,423371354281426970),(1074,16309248202),(1075,9335174026262411313352),(1076,3984965150913935835206),(1077,1026937277300465809),(1078,3547423),(1079,96722109052197495193927712),(1080,13288808583),(1081,86441664500191847218667534),(1082,10551974509357457203214),(1083,123159933337695),(1084,123154966257695),(1086,1396182408629731366),(1087,139104933011692),(1088,14027399318),(1089,14295441555),(1090,837771247731761298),(1091,139104596893867),(1092,2629947),(1093,1044962122311065775),(1094,309517654397566396361548759069),(1095,3481935),(1096,12765709902292852490266),(1097,209460992081952),(1098,986401030014214278),(1099,3383643),(1100,2892123),(1101,3416379),(1102,2580767),(1103,1134987379708313724),(1104,1008886590141939808),(1105,30226244885683271100694562),(1106,127007553347786),(1107,3440734),(1108,120410416455834),(1109,2213861520664204410902),(1110,2072805),(1111,3416445),(1112,14315123807345938333762),(1113,139104933011640),(1114,950373334385877134),(1115,14698070163),(1116,1139547611231699122),(1117,1094504467595583658),(1118,11584825526706189361181),(1119,3416411),(1120,114363102470286),(1121,139104933011688),(1122,113261375897695),(1123,120410617798795),(1124,138548934582331),(1125,1035930179346415677),(1126,309517956739656724067249455138),(1127,1117012564959494239),(1128,1612355193964904486),(1129,1117005967889727583),(1130,95667310641286),(1131,8633787858466026315806),(1132,8929278060856559296542),(1133,8634085096041432768608),(1134,125909115060319),(1135,14295416979),(1136,8486340030308973068315),(1137,423355959239426062),(1138,16711983288),(1139,1058472920723341406),(1140,86444616281037596499640334),(1141,37783396492995787353686090),(1142,1711436585058926652),(1143,3039601),(1144,3039543),(1145,136904767873081),(1146,113812742193233),(1147,2176968029766798254106),(1148,247607957310063223078268256262),(1149,127008761258150),(1151,9298275992726473170974),(1152,35063091961344752762634262),(1153,13651153631026661179442),(1154,599232802745330042539519361167),(1155,136349642858551),(1156,1414162721943052317),(1157,7305694355398568190041),(1158,1630371791766306890),(1159,1414199006430904346),(1160,129207784136843),(1161,8080624278169261031579),(1162,1135036313881944266),(1163,1058466322848465038),(1164,129207784038539),(1165,1950089428668399638),(1166,123159128031327),(1167,916185046192895401651203825762),(1168,16979501117),(1169,34758794281953104350126106),(1170,13651108582383788974135),(1171,123156980547679),(1172,8265073677015761117279),(1173,16980082805),(1174,16980476085),(1175,11585073225236054728730),(1176,119858445164639),(1177,1693419986251030584),(1178,1950091627960090666),(1179,423388948615282714),(1180,139104932765884),(1181,13893181590),(1182,133605361270938),(1183,3449191),(1184,127007486197902),(1185,14094131347),(1186,115462613680263),(1187,1026944424327340182),(1188,115462748365003),(1189,15100797079),(1190,76473708765686172980248776),(1191,14020088512500852293692),(1192,1121530463070748872),(1193,1135044011537268948),(1194,2535600817310735779875735797661730),(1195,16980475965),(1196,4665385048547804745729114527957073),(1197,123159128162399),(1198,16309248150),(1199,129207314784410),(1200,133605831123122),(1201,1058466322915647686),(1202,125359426797775),(1203,15101173963),(1204,9335151513212076835019),(1205,3473502),(1206,4612231017210527285304),(1207,436900847076180000),(1208,15503868111),(1209,13288783955),(1210,100616991678497),(1211,127007620407462),(1212,1099011915513651410),(1213,1053962723422486732),(1214,114363101986891),(1215,1441220603993653277),(1216,123709354000541),(1217,7505387856700126030729720984199195),(1218,309517654286876930768894509116),(1219,6420178558071242670094),(1220,856686849419560108616812060701),(1221,86441664356061815668711446),(1222,68916557171886655438127242),(1223,563003285842886688),(1224,114363102093451),(1225,569505010809058195950178861137),(1226,1139539913509298381),(1227,12064621030353373036610),(1229,1657384043413250121),(1230,126457931743432),(1231,1612355193965133894),(1232,1657384043480358991),(1233,2434178864865468816033824912195636),(1234,106389051217824415813804064),(1235,436900846807670816),(1236,8486285966768587128902),(1237,14020088512500852416604),(1238,8633859921557286797386),(1239,3468397745861227175958),(1240,3407966),(1242,827042477460491789297842208840),(1243,1053962173263995023),(1245,3121246),(1246,563013732344250460),(1247,12986944728738600443936),(1249,517249969341432039186687935647780430217282),(1250,9187573049875947495624),(1251,30226724537062932370325538),(1252,139103993151661),(1253,71032066680234917363851398),(1254,8966176068551625236614),(1255,1139547061408858324),(1256,123709018022033),(1258,16308953235),(1259,423370803921633306),(1260,8634058125577939419334),(1261,8486285966769795088472),(1262,1058460275534315666),(1263,139103992914077),(1264,13872771294227396886616),(1265,15906644173),(1266,202324166148200),(1267,1720455),(1268,114363102478471),(1270,932356186828890247),(1271,115462614106247),(1273,104575551798932479471476767),(1274,932340789974671393),(1275,136905573720243),(1277,136904701657257),(1278,1720391),(1279,1121523315976364201),(1280,139104597393612),(1281,14094164121),(1282,133606166667471),(1283,134156727500883),(1284,139101979893948),(1287,14698102867),(1288,14697521179),(1289,120410617815245),(1290,133605764063437),(1291,563013731404709948),(1292,238048294404128),(1294,14698561611),(1295,114852565067372739238002739),(1299,9298226495469085360330),(1300,9298217483321558556876),(1301,1666466560019808338),(1302,1139547610694721710),(1304,115460399128714),(1305,16309248174),(1306,14698586286),(1307,986383986577334406),(1309,37783396497488938667343897),(1310,1657393389530579024),(1311,1139547610627612876),(1313,13288857753),(1314,1666456664415027250),(1316,9335119983616638746824),(1320,1139544310682984601),(1324,111838108835827811588194388),(1325,15503401095),(1326,12550783030),(1327,1622099),(1328,986399380746772614),(1329,680007),(1331,1094504467595583690),(1332,6775141880085588885621298107613254),(1333,62871706699349633019265160),(1334,15503376519),(1337,1657393389329047629),(1338,127558852821063),(1339,94904698711896048877920306),(1341,133056410894537),(1342,679959),(1343,1666447868389384242),(1344,1441290976831668256),(1346,205065629892642),(1347,37481017459632091525709858),(1348,15503794326),(1349,13288857735),(1351,16712106041),(1352,436900847076114464),(1353,8560329705972183711912),(1354,13651113095329265180691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe520a8c3d507f1 0x7ae18b88a5136e 0x88a188c30d13b1 0x29743ba44618472) (w 0x84e2ef8212899f 0xd12290c60f0d21 0x19ac2d184d71336 0x11dc4d8896b135a)) (q (w 0x13bc00087770efe 0x13ec51443458f0a 0xe5c0138a6d0906 0x10bc53081210632) (w 0x225417f412186ae 0xff425a83330056 0xc5c32a8a35054a 0x48423e83450f06))) (q (q (w 0x1c1c221843f0f02 0x1e2c21b877b088e 0x43bc877d01b6 0xc6c1cb41218f0e) (w 0x13ee10688aa868b 0x4822d7c1dd09b5 0x1e2c21b877b1466 0x187a090c77d01b6)) (q (w 0x24141cb43d787ae 0x177e152831706b6 0x13740ab864d0b15 0xce415380c107d6) (w 0xe5c34583fd13ce 0x194c43687250f02 0x1de4090877b062e 0xf644f7461f8002)))) (q (q (q (w 0x187c319838b0776 0x1de415285df11aa 0x175c46a45df8002 0x1c9c03f839706b6) (w 0x43bc83170bbe 0x21cc2a184ce8bbf 0xff40568970899f 0x1de42ef8543862e)) (q (w 0x1aa423445df8002 0x1df400087790bbe 0x229450481ea8bbf 0x19241a484690732) (w 0x12d4256884d03a6 0x10e438385df08fa 0x36c090877d0ef6 0x7ae0008779062e))) (q (q (w 0x1a221a4c3bd12e1 0x5122efc9cb0c66 0x1b9432680b7030e 0x1ec39384cf02b2) (w 0x14b41f844cf80ca 0x2e4516878913b6 0xd3418682ff0796 0x177c2678393072a)) (q (w 0x10e438381210f02 0x1694000877901b6 0x1b0423483990d66 0x2e63be884d0c92) (w 0x140c2508023093d 0x198420b84d50782 0x1e0c2ba84771326 0x1a1c33586b30c7a))))) (q (q (q (q (w 0x1a44453893f1362 0x1ddc3bf83a70c1e 0x36c3be84350866 0x14544ac87888797) (w 0x109417f829d145a 0xcdc1a6830d007e 0x641c983950b3a 0x1c9c0ac883500ca)) (q (w 0x46408980f90eea 0x1e142ef80b9012e 0xe9c36086110796 0x18f444d84690732) (w 0x1acc4d886490b4a 0x1ddc3bf8781109a 0x10cc21a81210e86 0x1df406d84390e0e))) (q (q (w 0x1e1c0f580010ef2 0xd6c48540b98ef6 0x241451683970f12 0x1df418b82a50672) (w 0x117420384d88233 0x208c1a6867083d7 0x1e24516868b05fe 0x120c426867903d6)) (q (w 0x1e0426681190f06 0x10cc2ba87770efe 0x1de406d877d0ef6 0x97c2b741198002) (w 0xa9c0e9802b0396 0x12b419c83fd07d6 0xc5c4b88a7b096a 0x39c2d441eb8f02)))) (q (q (q (w 0x105c20c83f90782 0x15ac2968517077a 0x12943c484b70656 0x36c3be89a9093e) (w 0x18f42d284770242 0x26c4343866b0d66 0x39e3c188a7127e 0x128425c8a5f0cc1)) (q (w 0x178434883090046 0xc0419288b10c1e 0x15d43bb877f01ce 0x36c21984350242) (w 0x1a1c23b80010efa 0x1e0c453893f1362 0x4643c2847d03d6 0x48400087790172))) (q (q (w 0x158a05cc77b0f0e 0xa8423440e78d2e 0x1ec47484ce8233 0x15ca0f5c0650c66) (w 0xe5a12fc4c5050e 0xd2c45488d5009a 0x150c1fe82ff0056 0x12d41528333146a)) (q (w 0xc5c473847d0caa 0x43bc80b90f02 0x56409187268543 0xf0603280f90cbe) (w 0x13521e5c3570a6d 0x1de2267c3370a0e 0x48405c80010796 0x28c21e5c2a10906)))))) (q (q (q (q (q (w 0x28c229bc9131322 0xddc17f45a9918e 0x14b419685830bbf 0xef42138517072e) (w 0x14dc3c08a350b52 0x11dc335891f0782 0x16944d886870242 0x1e0c1e587850d66)) (q (w 0x1de405c87870542 0x121435540b98002 0x4a41ea89dc8543 0x19743c441298732) (w 0xe544b483010a8a 0x1e0436081eb0726 0x48405c80010ef2 0xe6406d84390e0e))) (q (q (w 0x11a21e0c77d08d2 0x1de442686490252 0x4a605c877d0002 0x171c1c981b7099d) (w 0xe9c36088b103d6 0x193c33584690732 0x1dfc35989b10b4a 0x143400087790eee)) (q (w 0x10cc21a81210172 0x1df406d84390e0e 0x4a43bd84990f0a 0xc643b482fe836f) (w 0xe4c04c83d5061a 0xf0436081eb072a 0x2e421c87070f02 0x43bc80db0242)))) (q (q (q (w 0x193c3be84690732 0x6dc24086b30b4a 0x2782094c77b0252 0x182c2c141b78972) (w 0x1954132851f0396 0xbfc004833312ee 0x7ae1e4837106c6 0xe5c0328167130d)) (q (w 0x25c41fe80c103d6 0xa843c08317054a 0x43bc81210172 0x15140eb825a82cf) (w 0x159413b859e83d7 0x142c27685830a5a 0x229c426883d0cf2 0x117409087430972))) (q (q (w 0x1ddc20387830c22 0x1df421a84330efe 0x7ac3c4816701b6 0x36c3bd80b90242) (w 0x11a2094c1290efa 0x229c327883d1266 0x28cc05c41678d66 0xc5c52140b98252)) (q (w 0x5f437281770e4e 0x43bc877d0172 0x7ae02d80908253 0x220c17f83750121) (w 0x7ac186831911aa 0x27d43c08393072a 0x1c1c0b5817d0dca 0x1df405c80db0872))))) (q (q (q (q (w 0x1e2212dc0010ef2 0x1e0c3c0825d036e 0x20f405c845f12ea 0xeac1d782ff114e) (w 0x4843be812904b6 0x43bc877b01b6 0x235206dc6c10f02 0x10bc069812186b2)) (q (w 0x5dc08b81690042 0x9644ba816b05b2 0x43bc817d0dca 0x27d43be80b901b6) (w 0x43bc877d0172 0x1df405c817b0e0e 0x2e635185388043 0x43bc86810041))) (q (q (w 0x862a9856e8003 0x108206dc54d0b09 0x11fc1534129820a 0xac056819a836f) (w 0x1e603c877284b3 0x96e38484470f45 0x8ba132c3a30f21 0x4e409b836d07ce)) (q (w 0x44e0898748826f 0xf4c1ff838d0861 0x8be13c87a08273 0xe5a150c47f09d5) (w 0xa964a28319084e 0x233216cc31907f9 0x454089436d897e 0x41c085859c8227)))) (q (q (q (w 0x9dc15c82e2871b 0xb8c118857e8783 0x4342cd43cb8572 0xd3441d43e78212) (w 0x4c008874887ff 0x1f436144858f32 0x3424244cf8ee6 0x147e16b8772890b)) (q (w 0x161a29bc081072d 0x2c421445398472 0xdc41b145a9885e 0x9b6290826c8c17) (w 0x11c2242c7990909 0x2940a545218762 0x11fc51340a5828e 0x1524292461f94ce))) (q (q (w 0xc3c17f464d8432 0x197e49487588cbb 0x21dc330c3d31285 0x1a06060891a8ce3) (w 0x10a2344c1b903fd 0x237443b82ff078e 0xbfc1e3891d1292 0xeac1d7887711ba)) (q (w 0x10a443b4691923a 0x247403883928d53 0x1dc1c846ab8d22 0xf4c35447078632) (w 0x1aac3ac46a990ee 0x1a4448e87070d52 0xc6403b83948d53 0xe5403e89268d57))))))) (q (q (q (q (q (q (w 0x2474186891d0d22 0xc644a187588d23 0xbfc1e3842d07ea 0xd641a588dd0d22) (w 0x1a4648e88770d52 0x19861e986610859 0x142a0d6c1ad047d 0x14b42b8423f91de)) (q (w 0x145c47882528ae3 0x15ac2b9852d04d2 0x6ac0e681fe8d53 0x1a4435d4707858e) (w 0xfd412c83fc8d23 0x1d0e1a584288e4b 0x1d6443b86710859 0x231c48e83f50632))) (q (q (w 0x1b32338c877123a 0xf1c17f891d0756 0x114c46e88770ce2 0x197c1c943ab8d22) (w 0xf4c48e83ab059a 0x197a1d5c8770ce2 0xc341fe8397004e 0x19c41e9891d0756)) (q (w 0x210c17f43ab90ee 0x237433883c70696 0x21dc1d5869108a6 0x24343fb465f923a) (w 0x1d6432f82cc8d23 0xf4c48e83ab06b2 0x22aa1d5c8770ce2 0x67a32fc2af04de)))) (q (q (q (w 0x8ec11146718156 0x1da629585230eb3 0xeaa305c60b0729 0xf44295477385ae) (w 0x148c11d852a8eeb 0x88c295477f87a2 0x72a3bfc3d10efe 0x1e0625684b503a6)) (q (w 0x1dea3c1c17d0ddd 0x2dc07a47858ee6 0x1e14227877c8f17 0x1df2411c7730f0b) (w 0x199427148398ee6 0x1dcc3bc466589d6 0x12d241dc83908a2 0x1fc1d54843862e))) (q (q (w 0xeac41d80e100ff 0x1fe03f883a9093 0x208c03f81230271 0x1fe42483ab1076) (w 0x280c07a83c7017d 0x2fe134826f0dc6 0x187405f817b1245 0x18bc0d081a90efe)) (q (w 0x1de205fc7490e9a 0x11443b980bf054a 0x3e416882d51072 0x208c0b48125022e) (w 0x129205fc3ab00fe 0x22d421841398602 0x39446a8359024a 0x10c618982fe854b))))) (q (q (q (q (w 0xeac05f82a50ef1 0x20e422888230ee6 0x3840b440bf80fe 0xeac03f80bf0246) (w 0xc5c3c0407f9046 0x1dcc51b8930817f 0x48e3b9877d0756 0x146a152c4770a2d)) (q (w 0xb6409144a58bea 0x1fe03f83ab02be 0x201a091c359085d 0x265c184451791ca) (w 0x1a1c28d42e585ca 0x1e1403f81228beb 0x38407288d50ee6 0x93a1d5c3ab0ee6))) (q (q (w 0xf4c090462f841a 0xb643bd83f9085e 0x1dcc1d5877d089e 0x19543fd407f80fe) (w 0x2042090c4910926 0xeae13482730ae6 0xff2371c31707f9 0x1fc4ad477d865e)) (q (w 0x2204188407f8ee6 0xacc14b431185e6 0x11bc03f42b38406 0x197e106865e8ee7) (w 0x16123c2c4770a31 0x124c35a84f9057e 0x75c2b58885046e 0x149429180b30ade)))) (q (q (q (w 0x6ac28042bf8a8a 0x13941b984ea8b0b 0x20e61d186c89047 0x90a41dc377076d) (w 0x22140f284e5059e 0x75c2b782370d6a 0x148c059856b0926 0x1fc00042438a4a)) (q (w 0x1df414480f108e6 0x22141218333059e 0x15ac0eb856f046e 0x8de29285230166) (w 0x1632121c3a30709 0x1762424c2b1126a 0x18720efc1df0b36 0x214e4018011001a))) (q (q (w 0x1ebc008800d0e99 0x442fd48778026 0x1cdc0098737001a 0x221623f84b490f7) (w 0x160a44ac47f095d 0x13e4272450f8a1e 0x10e439048a983c6 0x102c37748ab886e)) (q (w 0x10e438548b58fce 0xcf41c148d58f56 0x239e29786d691bb 0x11dc3cd48e98db6) (w 0x23f62968a0691df 0xbfa482c4ef0e75 0x1d821d9c3b3076a 0x15ec285822d06d6)))))) (q (q (q (q (q (w 0x47c21743b58afa 0x17ea3b0c35d0af7 0x3ca03bc07100ee 0x17842cb490b806e) (w 0x246e25383f49227 0x147248ec0550259 0xcf4398491f851e 0x24a619e8422924f)) (q (w 0xf6419c800b063d 0x19fe277867e9263 0x1492499c2c30b0d 0x24d626e823713ee) (w 0x95e23f8257046d 0x1cc24a2c2d30e4d 0x3c3324959886e 0x21ec0e181c10446))) (q (q (w 0x148c2958549139a 0x131425741c388fe 0x25a60f4872692b7 0x524380497589d6) (w 0x140434f81f903ee 0xfe234fc74109da 0x264e05989878156 0x264c4cbc31d0bf5)) (q (w 0x78c393499380ae 0xf542fd499990f6 0x14ac4d6c31d1353 0x264e23f80571326) (w 0xd741e68987132d 0x208c18982ff12c2 0x261e23f87371326 0x1cac167821d1525)))) (q (q (q (w 0x258427284cb0d3e 0x11fc39b882305fe 0x26429183ef0b0a 0xd7c22a80550792) (w 0xc4c17f89870e62 0xcdc4c984e51046 0xc5c397847f0e6e 0xbe404c861e87df)) (q (w 0xfbc4ba458588fe 0x292434d469f88fe 0x11fc39b89ad0b0a 0xfbe34f83ef14ce) (w 0xfba047c08f0d75 0xbc0e143ef8626 0x7d443d84c5095e 0x70e1f7847f14ce))) (q (q (w 0xbc0e089cd03d9 0x11fc43d84c5095e 0x19dc315402f87de 0x1ccc0a488270e02) (w 0x17ec23580af014e 0x29e100872f0602 0x29c00589450445 0xbc0f881e50e56)) (q (w 0xd441b883750e62 0xbfc41181c3066e 0x15242a383170e6e 0xc4c23f852b07de) (w 0x8da005c741135a 0xbe23f8525042e 0x149405989f70445 0x8da053c47f0a46))))) (q (q (q (q (w 0x149401780a7043a 0x2e1f7847f0016 0x21ec27c88871175 0xafc292821713fe) (w 0x13aa017c47f0a8a 0x2c0f384e5126a 0x29e23f83ef005e 0xbfc1968331011d)) (q (w 0x208c02580a70a8e 0x27fc43d81e709d6 0x2c48c8737042e 0x29e23f83ef005e) (w 0xbfc26182cf09a1 0x152411189cd1046 0x2423f87370a8e 0xfbc017800b001e))) (q (q (w 0x11fc0538237014e 0x208c21840a787de 0x11fc05389610e6e 0xfbc017800b12d2) (w 0x132c179861e8017 0x85c29285490a9a 0x7a40f3878110f6 0x12d40e9800900ae)) (q (w 0x29e005884708fe 0x7b405981c90bf5 0x152432685230a4a 0x17ec0e481ec8387) (w 0x148c29280b30432 0x1c9c0e489a883cb 0x7942a7854d0d36 0x12d439b81b10386)))) (q (q (q (w 0x2664053800b08fe 0x211c23f84b503a6 0x12c04740a78016 0x1c9c0e485fb1232) (w 0xbc2658333066a 0x2c42384b503a6 0xbe23f80a709d6 0x6c40e382cf0445)) (q (w 0x1564292808f8e4e 0x12d40e984cb05ea 0x14040d8800b108e 0x29c272802f1046) (w 0x23c4b041c388fe 0x14040e184c305fe 0x2c25a88470e6e 0x11fc053882309ca))) (q (q (w 0x151c0db402f805e 0x130c17f408f85ea 0x21ec27c808f0d36 0x1cdc059821b0a46) (w 0x2c42384b503a6 0x11fc053882309ca 0x13e42ac402f805e 0x1534280408f90f6)) (q (w 0xbfc261808f0362 0x208c017852512c2 0x12d40e980a709ca 0x1cdc23f800b108e) (w 0xbe02a81328017 0xb2a047c3570725 0x25aa053c2c90362 0x132a059c47710b6)))))))) (q (q (q (q (q (q (q (w 0x102c36f41b78666 0xbd417c83b88387 0xfd4197899c838f 0x79e098839283cb) (w 0x148c05582610eb1 0x7c64b083c907f2 0x155a10bc00b0e79 0xcc401c416d82da)) (q (w 0x86643c86ba8073 0x1c2210ec4f70b11 0xddc273423781fe 0x35c3a442bf86e2) (w 0x1f431940d381a6 0x1de03d80768593 0x27ca03dc0d901a5 0x4c35a40d388ae))) (q (q (w 0xb2e22a898881b3 0x1aca197c45710e5 0xba4311433588a6 0x97617e825c87df) (w 0x77a268c48f1345 0x5e432f41df832a 0x153624688cc8a93 0x90a1b6c48b06d9)) (q (w 0x11444df424388a2 0x16542d6806a8a9f 0x16163d788768aaf 0x15664b085590a49) (w 0x10ba2d6c4770941 0x7d40f7462386ae 0x5920f7c4df00ae 0x18ce24882fb092a)))) (q (q (q (w 0x132a326c31f07f9 0x6f232fc4af11f6 0x13d426046778b9e 0x1394411850089eb) (w 0x4400986468d37 0x136a34fc807001a 0x14bc40546b5867a 0x214a3acc8071006)) (q (w 0x4c323889f0a5e 0x214e3ac800d0022 0x3400880130341 0x4c0cd485b8922) (w 0x68e0d185f88337 0xd122fcc4b90ac9 0xf442914345810a 0x21de1e889e690e7))) (q (q (w 0x3ee07e80fb0b39 0x253a063c0c70b39 0x23f42bf40fd9376 0x213431e86a30842) (w 0x2c39d48798d66 0x834128400b8e7a 0x1b9616b86e4910f 0xa72466c3b30d6d)) (q (w 0x10a407c83bd094a 0x340ce44a5885e 0x343a848fb8026 0x23f63e780130022) (w 0x1f6a48cc0ff0e21 0x246249ac7cb067a 0x344504919821e 0x524a2c0110026))))) (q (q (q (q (w 0x25a60088013001a 0x25d6082810f0e01 0x261e22a84570e5d 0x1b324c4c1010e15) (w 0x1fb44a2499382ea 0x4c0068616928b 0x10b24cbc7fb0022 0xab42cf499987a2)) (q (w 0x9bc0b982e29347 0xdee1bd85009353 0x26b606a80dd0339 0x26ce24b84930ad5) (w 0x183a111c00f0445 0x10fc30849b7887e 0x8c442749b98886 0x26ee1ae84ea909f))) (q (q (w 0x26da4d2c4071349 0x7c0df49b78886 0x270603e808e937f 0x272e2cb85cd037d) (w 0x135a4e6c4391521 0xd5c2d449d38cde 0x1004203854c93b7 0x27861ac825893bb)) (q (w 0x163a4f5c35713d1 0x7044ad49ef8216 0xa16142856e92b7 0x27c627789d312d5) (w 0x27ce22981770ec9 0x11ba4fac3c30a39 0x5ac23949f782d6 0x27fe067858e93f3)))) (q (q (q (w 0x6e4501c1db03fd 0x43c21b85e6940f 0x1945014a0988a6 0x28360c4846e9417) (w 0x1502094c4390251 0x17342cb43e187c2 0x28862968a7e9437 0x27ba511c5450b0d)) (q (w 0x3344ff49ef820e 0x289623d84a093ff 0x1472513c6130785 0x11e41f0c51907c2) (w 0x165c2cf85c70d26 0x11e42998518945b 0x1042517c6570b92 0x782518c5c50c6a))) (q (q (w 0x7862b2856907ca 0x15a624f83250ac5 0x28ce2c3852d0bf1 0x11ba51ac4b90d41) (w 0x9c41714a37831a 0x290613887089473 0x290e40f84370fcd 0x4462ca85b30221)) (q (w 0xaf22cac4370d95 0xaf611481a38346 0x165a2bfc4370afd 0x1a408845b384d6) (w 0x131c2b9411180ce 0x10dc50b44c785fe 0x241c11786e6942f 0x23ee00888fa845f)))))) (q (q (q (q (q (w 0x1b0a142c5530509 0x139a483c6d904e2 0xcf44484a4786ba 0x16562ca86da9493) (w 0x190a4acc9590e81 0x11043084a4b8fba 0xadc2cf4441888a 0x29362f7827a888b)) (q (w 0x1d92527c2010be5 0x294e39f872904e2 0x2a4445f83670845 0x51a1b3c4351362) (w 0x7cc4dc405f80be 0x295e087878c94ab 0x15ba52ec0610285 0xb1402f4a5f8aa2))) (q (q (w 0xdf4052802e80bf 0x47c08d8750805f 0x3de13f80f6814b 0x232068c5b101a1) (w 0xbc0a3427f80b6 0x16c610685f2805f 0x1f4a530c03f0b35 0x290438f4a6589de)) (q (w 0x17de2fb87909483 0x1a7e24282710d3d 0x29be16282c30b09 0x29c640c84370fc5) (w 0x176e18085db1341 0xb2a263c25d098d 0xd0c21242cb8872 0xb2c3854343821a)))) (q (q (q (w 0x17e43db42cb8f66 0xcbc3a04a798f62 0x5c44c54a7f8f72 0x5dc0be86de9507) (w 0x2a3620587b682fb 0x1ba24b4c6d112d1 0x5d435b4a8d951a 0xd5c33241758d76)) (q (w 0x36606c88b88ccb 0x1fa2136c3e904d9 0x43c3f44a7f94fe 0xd6c33a4a978f72) (w 0x29ec4f088a48ceb 0x195415381b712e2 0x197c24c83170242 0x25c41f58338836f))) (q (q (w 0x340cd42a7862e 0xfac4bd400d8022 0x161c2c4855509fa 0xe941d3826c8337) (w 0x21544b7885f0d2e 0x1ea2136c4b9109a 0x13bc4de45558202 0x2a660ce84ea93c3)) (q (w 0x29ba0fcc1f906f5 0x115446e42c18582 0x4a6227812886f7 0xd0a46ec4531505) (w 0x11444d2434388ae 0x15b617b856c88a3 0x15da27ac48b09e9 0x12340954577832a))))) (q (q (q (q (w 0x26960c3846e8257 0x179a525c7bb1495 0x65c47c445388a6 0x23e622a89288bcf) (w 0x285a494c54b1401 0x7d447d444f889e 0x285e27787f083eb 0x84a537c1f70d35)) (q (w 0xed42b24007800e 0x128401182e48427 0xed62a683b49507 0x210c37181d3036d) (w 0xad445e41b78caa 0x1d163a282fe83a7 0x22f64ba89190e61 0x1a6a164c2c90729))) (q (q (w 0x38c45b469b833a 0x1d8c3e0854c916f 0x51416180129537 0x4e05b803500be) (w 0x26ea02fca8503c1 0xb4c00041e183d2 0x5ec0bb87009377 0x2a760bb872e950b)) (q (w 0x17ea54fc1770e71 0xdc0464aa182ee 0x172400c8a609547 0xf7411388a294c3) (w 0x25bc1b385f3074e 0x4144e6812905c6 0x21342fe82af0872 0x1932094c6b30c7a)))) (q (q (q (w 0x1472326c3d905ea 0x13a4e6c1970332 0x19341fc404f80ae 0x8ee11d85388c9b) (w 0x14aa29cc23d058d 0x1cda057c0af0162 0xb1c2c34aa582ee 0x278c2c44aa78a1e)) (q (w 0x2aa603f82ff035a 0x261c39884590f91 0x27a61a589e8930f 0x27a2555c63900fd) (w 0x1fc49d8aab0752 0x1f3a49dc2d301d2 0x1f424f4c73708b2 0x2312555c73908b2))) (q (q (w 0xb5449d88c585a6 0x1f8422b87389277 0x1fa422b8740955b 0x261c07482d8955f) (w 0x115c3ef40e99276 0xb54074493b8e6e 0xf44130852a81d3 0x1d42130c3d107f2)) (q (w 0x1f623a8c5fb08b2 0x10a2558c74108b2 0x27540d08ab386ba 0x3a41e882610902) (w 0x1dec22b872684c3 0x1fa4eac2d30e4f 0x9844ea4ab588d6 0x2ade1e483f884c3))))))) (q (q (q (q (q (q (w 0x20442b4ab98262 0x87c1ea852a90af 0x98616a8260843f 0x20f433c86a30425) (w 0x2434202866d0cd2 0x11dc27784b911d6 0x267c53182a48427 0x11dc351882d0d0a)) (q (w 0x23ae4a484288cdb 0x11ac4a4c131078e 0x1d743a88a6380fe 0x1cea3aec8b701d2) (w 0x275245bc7e308ae 0x1340f3475d8eba 0xd64463842f078e 0x66a0f3c07f115a))) (q (q (w 0x273c27f81b103ee 0x23120cdc97b078e 0x4c20d8c75d03ce 0x13fe1d881e78da2) (w 0x10bc1e3807f1322 0x2aee3ae8359118e 0x10a2336c66d1355 0x11643ea49ab86a6)) (q (w 0x243446c8477157b 0x13bc28586790cd2 0x1cec22c87d28cd3 0x2af655e873c91b3) (w 0x10a434283bd0549 0x19a428583370cf2 0x236427784b90a5e 0xf1c4ce4669957a)))) (q (q (q (w 0x234c2b681ad11b3 0x1fc23583990cd2 0x6c45588aab13d2 0x19b20d8cabb04c2) (w 0x120c2ea46698a5e 0x1d740d8826106ba 0x23a42b241b193aa 0x1cf2130c4b904f2)) (q (w 0x2ad2336c7e508ae 0x1d7603f825d0262 0x8fe277823f0549 0x6c2152c2d30d81) (w 0x4943b641b185aa 0x1c940d0884291a7 0x1444eac3170a86 0x229418b8aab872a))) (q (q (w 0x3a646281b101d2 0x3a20d8c9ab12f5 0x11543bd40e985aa 0x116435d44558ef2) (w 0x2acc4bd44598d92 0x11661d984588ef3 0xa923bdc3c70261 0x1fc07488c50762)) (q (w 0xa96502813081d3 0x15f2074c2d501d1 0x284c4bd42d59126 0x273c4f1819a9127) (w 0xf1c22c419b80fe 0x27a403f889308b3 0x2a43a848c5956a 0xfe4418842d0ef2))))) (q (q (q (q (w 0x76c273475193ce 0x1fc1b889e3094a 0x1a343408880894b 0x834252890305fe) (w 0x11643a844a58a5e 0x231455a89e900fe 0x20f4540856488b3 0x1a06341867d0c06)) (q (w 0x1a3622c88eb1569 0x1ffc3fd84b9047d 0x202c40188070eb2 0x1a341de83c70262) (w 0x2ad41cc847d036e 0x4c211fc45900fe 0x218451483c70922 0x26cc531468d8752))) (q (q (w 0x116455a868d047e 0x22b44a4423f80fe 0x116403f8ab5047e 0x1ca422b8792847f) (w 0x17a43c2445981d2 0x20b4342883d0942 0x11dc28586790cfa 0x6dc2778aad0972)) (q (w 0x22dc23e8ab50732 0x233c2978459130e 0x27522f4c23f0cda 0x19f6452835b059a) (w 0xb3c3d484570e55 0xb8c39382b10d1b 0x9c42b2869d0c06 0x2ab425c846d02d6)))) (q (q (q (w 0x11644c3807f0cfa 0x17a433688cf0a5e 0x1b022f4c23f155e 0xff401389d50102) (w 0x116233ec987062e 0x115c35d469d84e2 0x17a422bc3b10d96 0x17a611f898700fe)) (q (w 0x15bc01580f101d5 0xa9c2a1884307fa 0x1e164c380e9062e 0x2404106868d0e4d) (w 0x21a425b857304d2 0xfe41fa80c10602 0x254423b852d07d6 0x11f42778785155a))) (q (q (w 0x2abc22c866d116e 0x24ec09883990ada 0x1b0222cc98700fe 0x9c4a084e103fe) (w 0x15ac07884a901d6 0x150c3c283fd0ade 0x261c0748317054e 0xfd41c489148a87)) (q (w 0x150c241895107d6 0x11bc1d8813108b2 0x1fc2f4846b0ada 0x116611f893b130e) (w 0x1a5c41689fd133d 0x280429683eb0aca 0x11641d4869d0262 0x19b445b84771276)))))) (q (q (q (q (q (w 0x11f40db8aad0972 0x261c03f8ab5119e 0x1e143ae45e9847e 0x261c23e846f0bd2) (w 0x8fc03f84591276 0x137433e89408bd3 0xec40db82a70b06 0x1fc22c85e9156a)) (q (w 0x142a153c23f130e 0xe6427184ed0d02 0x120c237869d02d6 0x233c1538aad0972) (w 0x1fc22c85e9156a 0x2864341466d847e 0x161c27682ab0a16 0x5ac1fa83eb0b06))) (q (q (w 0x2ab425c866d0712 0xe64467869d054e 0x116455a846f0262 0x8fc4c3807f1276) (w 0xa9c2a1875c854f 0x17a455a83b108de 0x8fc4c3893b08b2 0x23ac449423f80fe)) (q (w 0x8fc153c3d1156a 0xf44430875088b3 0x2ad211fc459047e 0x8fc4c3807f08ae) (w 0x1b0a22bc161047f 0x1fc11f818501d2 0x1c6449187b088b3 0x8fc0c0816b101e)))) (q (q (q (w 0x13bc54d454380fe 0xaec474883e8bd3 0x1fc11f818502d6 0x11e452c88148cdb) (w 0xb542e3862d09de 0x122c2ae84b91162 0x1a0647385648cfb 0x10b233ec7c10cf9)) (q (w 0x23a416a468382be 0x1fc11f818502d6 0x8fc34183f88d1b 0x67c0d485588d07) (w 0x60c117897e8ab3 0x8fc074807f02d6 0x1c9e16b823e8d3b 0x3840a847518d82))) (q (q (w 0x6842ac475d847e 0x69c34d45598eba 0xc4c0b183fc8d37 0x68434d475d847e) (w 0x1e16168823e8d37 0x2a2a218c4311041 0x1152410c23f0632 0x175c11f44558e4e)) (q (w 0x1c9e0c1846e8baf 0x27d2416c23f00fe 0x16742fe86310d0a 0x40c17187bb0ea6) (w 0xabc06280cb020a 0x152610685491246 0x2ad424c81210549 0x252c55c42a580fe))))) (q (q (q (q (w 0x115403f8ab5047e 0x1fc22a83b10da2 0x1054109483f956a 0x1b5c47486d30cd2) (w 0x1b5436586cf0db6 0xec436c86bd0d8e 0x115441f847d036e 0x1ada109cab500fe)) (q (w 0x11541d8823f0306 0x84c2378ab500fe 0x22b4098421380fe 0x1fc55a83a91252) (w 0x105623b85488753 0x1c643d881050a85 0x1fc11f81810fc2 0x1ae420a86c48a87))) (q (q (w 0xec42a186d50dae 0x6040b58ab508aa 0x3a4361807f047e 0x2ad403f84550762) (w 0x1b740828922882b 0x1ba437786e70df6 0x6dc1ed8785082a 0x8bc22a83a908fa)) (q (w 0x5ac0748213105a 0x79c03f823f0302 0x1fc22a8ab50762 0x2fa0f3c07f08de) (w 0x3a4152847d05ae 0x84e22a8821047e 0xfac11f894b07f1 0x4c41d6821312a2)))) (q (q (q (w 0x11540f3807f1366 0xf4444941e7956a 0x19f2109c1e7156a 0x12fc27984ef0892) (w 0x1a04336868d129e 0xaec0b581e70826 0x8fc0c281810d72 0x1a1436b86d900fe)) (q (w 0x20f42ff88af0bfa 0x8bc35c869d0c02 0x6140c1818101d2 0x84c3b9807f047e) (w 0xf1c1d986da8427 0x79c55a807f1126 0xb5c31c42138426 0x1fc10982f705f6))) (q (q (w 0xf1c0cd4213847e 0x2ad4109889307a2 0x298c0f3419b83ce 0x66c1d886d10336) (w 0xee20cdcab500fe 0xfe40af842b12ce 0x6144d98a63156a 0x57e03f823f08de)) (q (w 0x10ba109c2b109f5 0xbfc1b8846f08ae 0x15b40af83c71366 0x66c0f382a7156a) (w 0x252c11f415f80fe 0x13242b942a580fe 0x6ac0d382890bae 0x16242c18241058e))))))))) (q (q (q (q (q (q (q (q (w 0x10bc1bb88d3024e 0xa94440894710ce 0x57c44981c707a6 0x20b42378181030a) (w 0x1fc0cd89b314c6 0x79c55a823f01d2 0x57e1d88750824f 0x21941ae88770ab1)) (q (w 0xbfa0cdc455024e 0x49c3ae845712be 0x129440741c7878e 0x20f411f818504c2) (w 0x5ac15882e30c02 0x1a0c0e383c7077a 0x1b64093807f156a 0x6140cd845508b2))) (q (q (w 0x3a4117807f047e 0x1fc11f81850d8a 0x8fc03f81850db6 0x1672093c07f08de) (w 0x32c47b86110206 0x1014206836f018a 0xfec16a84fb0e2e 0x1fc0b581811476)) (q (w 0x1efc3ad8487047e 0x3a43cc820d0562 0x1d643d7880308de 0x8bc09388071016) (w 0x3160cd80e900fe 0x1a1407c8a0f1205 0xb8c36e85fd11ee 0xac4237816b0302)))) (q (q (q (w 0x1bf411f807f045e 0x1bec07486e7041a 0x66c06286ff0dd2 0x1a0c23740c588aa) (w 0x32e22a807f07a2 0x71c05383c71551 0x11bc2b681810d06 0x26cc03f8ab5047e)) (q (w 0xb4422a80c50196 0x57c03f40a7847e 0x8fc39380a7156a 0xddc27140a780fe) (w 0x10bc1e38946818b 0x1dcc0b081630d06 0x1fc05388ad047e 0x2ad403f815f08aa))) (q (q (w 0xff2053ca5300ff 0x1ae2014c029004e 0x32437a40cb82de 0x43c21040e98f32) (w 0x62c362410380fe 0x20d431d8102824f 0x1bc44c9873282bf 0x2a743e5416182ea)) (q (w 0x5d60bb87f082c7 0x1cc20cdc1730de1 0x5d439d41c782ee 0x1cc40b7871082eb) (w 0x8fe0b986dc83cf 0x90603f8a4f10f1 0x98603f82d70001 0x25bc4f988af0a75))))) (q (q (q (q (w 0x1f6a144c07f1362 0x41412041c7838e 0x2ac34a4105856a 0xa964d989508483) (w 0xa9e2b584a70a45 0x8fa168c07f1521 0xe8c168423f82de 0xbde01a809485ab)) (q (w 0x21c217dc3a30f91 0x5bc3994315862a 0x14aa1d4ca850e26 0xfee1fc87690156) (w 0x105603f85eb02ad 0x112605b80d501e5 0x2a4422ac3a30e5d 0x25d414c445780fe))) (q (q (w 0x1fc117876488b3 0x1b7c0bc8700890f 0x1fc4d8423f847e 0x603f8000894b) (w 0x72425a44c9859e 0x285c3fb44fb863a 0x150e45f84a48a77 0x1cfa2a4c07f1375)) (q (w 0x1ca22acc7f502ee 0x1cca2b6c79502ee 0x24da0bec17d0336 0x249c39d419b80fe) (w 0x36642d80d88baf 0x1a22065c0cb0d75 0x17b40ad825300ca 0x55a2f5c07f10da)))) (q (q (q (w 0x1fc0ad415780fe 0x11a603f846882b7 0x562232c07f08c9 0x1fc0ae415980fe) (w 0x108e03f842282bb 0x107a210c07f0841 0x1fc233441f80fe 0x118e03f846288cf)) (q (w 0xe12212c07f0849 0x1fc1c3438580fe 0xe0e03f8382870f 0x26122ffc07f11c5) (w 0x1fc4b7460180fe 0x19a603f896c8c73 0x1a62336c07f1315 0x1fc302467d80fe))) (q (q (w 0x1a0603f884c8c0b 0x1632341c07f0d4d 0x1fc453458d80fe 0x1a2603f86b28d0b) (w 0x29a2346c07f12d5 0x1fc4da469580fe 0x1a7603f89d68d33 0x1a3a2dfc07f0b7d)) (q (w 0x1fc446468f80fe 0x1ace03f88548d4f 0x19fa368c07f1091 0x1fc059467f80fe) (w 0x15e603f85788167 0x217a08cc07f0231 0x1fc0b6472780fe 0x1d4603f89bc82db)))))) (q (q (q (q (q (w 0x17ca07ec07f01f9 0x1fc4f845f380fe 0xd9e03f83668eb3 0x16c23adc07f10c5) (w 0x1fc13645b180fe 0x1afe03f86be84db 0x21723aec07f13c1 0x1fc4d3476580fe)) (q (w 0x59e03f81668ee7 0x4a23c2c07f135d 0x22fc210407f80fe 0x20d44c441298b72) (w 0x1c9442147bf82ae 0xd6418b835708fa 0x208602d8142862f 0x1e1a416ca7d0849))) (q (q (w 0x1024308483f85ae 0xc041c344038806 0x212616987868813 0x119a071c0e311bd) (w 0x161a426c39b086a 0x3fc0ac48558aa6 0x217e061859c90bb 0x5dc41fc83f0e79)) (q (w 0x21a6436858c90c7 0x43c3f2487182ba 0xac434080b890f3 0x9fe038827e8173) (w 0x269438e816f107d 0x20fe36b88630fe6 0x1cf2431c8af0949 0x20fc37d817305ae)))) (q (q (q (w 0x4540a1483f8f0e 0x21243cf411580b6 0x2206322844a9093 0xe5a446c3a308d1) (w 0x8f42c3460b8c16 0x1092449c5530ade 0x21b40ac463b8c76 0x62c23748a78c56)) (q (w 0x229e4538384916f 0x2316087863b065d 0x1c4a467c89d0535 0x592469c7ab0e0a) (w 0x1a1246fc4e306e2 0x10f408248e3851e 0x10f61068604820b 0x1292473c8630af9))) (q (q (w 0x66426d45f58bea 0x28642c648e9832a 0x24061d9809491ef 0x50a417c82f02ad) (w 0x19bc3464915816e 0x239e27788e69247 0xe4c1ca834b0cb9 0x26c2cc465d90d6)) (q (w 0xb8c12782530452 0x249e2c686030bda 0x28d22ccc2290b31 0x18a434449378a5a) (w 0x252619e84249277 0xa6a2c0c8630b01 0x16942df815914c2 0x252e252889b0d12))))) (q (q (q (q (w 0x90c01e801d0b35 0xe743084243904e 0x111c168494f8742 0x1606158858092d7) (w 0x10b23a8c52f0ea1 0x1c1248ec429123a 0x20bc171496d82de 0x248e49184da905f)) (q (w 0x21ba4b7c2710f6d 0x239a0f3c7a903ce 0x83434e486f8562 0xbac26a87c0930b) (w 0x6ec424498785ce 0x268c4f94849901e 0x1cf416787b504e2 0x1f0c1d2861105ae))) (q (q (w 0x101c3cf87671002 0x20724c4c81b0802 0xdcc40a89cf0cfe 0x187444182ff0d5a) (w 0xe4c1ca804f061a 0x21e434e498b9006 0x15c02985e7085e 0x21ac441861d0076)) (q (w 0x1bec0ff81db1316 0x200c40087c30cfa 0xb3c3da807d107e 0x12e413882d70e7a) (w 0x126442481b91036 0x59a424c2d30f3e 0x206c138883f1312 0x212616988490f3e)))) (q (q (q (w 0xe6406e867d0df5 0x21e641f86ab05b2 0x10543f280f90245 0xab44f941238f0a) (w 0xec09189ff0b2e 0x1f0c43588830c3a 0x20fc40187671002 0xb3c3da82d30f3e)) (q (w 0x1a32091c2d70e7a 0xe5418088d110b2 0x19f437d8123082b 0x1e7c138807d1092) (w 0x48e40d883f05a6 0x105230ec3b108d5 0x1f442481230732 0x21e440d861d0fe6))) (q (q (w 0x206c138861d0fe6 0x1092091c2d30f3e 0x1f9431f810f0692 0x138406083570bd6) (w 0x2504371847d066e 0x9c4091880f036e 0x1e7c03e883f1036 0x1cf416787b505a6)) (q (w 0xef4212412385ae 0x43c2dc8971117e 0xc5c06087e5106a 0x20fc4a086e3066e) (w 0x1cf416787b500fa 0x23ac3f2431785ae 0xa9440e83eb10a2 0xec443587f304ba))))))) (q (q (q (q (q (q (w 0x20fc4018399075e 0x20d4087882c8693 0x974437881c882b 0x23c1a5881505fe) (w 0xa9429684150fca 0xe4c19b883f1006 0x22fc4368395061a 0xc5c1a484a50b1a)) (q (w 0xb3c3da807d0246 0x14fa091c2d70e7a 0xac42c0857d07d2 0x1fca18bc6810d46) (w 0x1bec2e489a50486 0x20043e1826f04d6 0x27fc30242438ece 0xb8c15682930b2e))) (q (q (w 0x10bc38e83370486 0x3e407f810b020e 0x20fc3b388010f86 0x1a042fe82610e7a) (w 0x1722121c6890c52 0x179c2cd8299055a 0x56406680cf00ce 0x16342d3886d0b7e)) (q (w 0x43c12187e48693 0x1f0c09187d50692 0x1cf441f87671002 0x1b5c169879f04c2) (w 0x165a091c7b50f0e 0x27fc14c8243855a 0x27bc2d9434982aa 0x179c1a485bf0c0a)))) (q (q (q (w 0x17521a4c58d0b4e 0xdc4535441586ae 0x16e605485ca8b67 0x1e12204c40907f9) (w 0x61c48545cb8192 0xce019808a8bab 0x20aa30ec3a30f4d 0x2a34446463f86ae)) (q (w 0x1b5e46d87ee8cfb 0x1cec39785d30e81 0x1bee1f583d88ba7 0x2564399471d8ade) (w 0x1d9e55287ec8e7b 0xcba3cfc8390d99 0x62c29047b590d2 0xc8c193850a8a43))) (q (q (w 0xe5c1b883948647 0x1f0e07c814286e3 0x10b23eac07d0729 0xf1c4bd47e5878e) (w 0x7d23f6c3b30762 0xe641c341f5892a 0x148e2a285228fe7 0x452400c2f91251)) (q (w 0x231c0d8411582fe 0x6c6463877882ff 0x170a3bcc2f51389 0x26cc0d645c3832a) (w 0x1fe0bd807e835b 0x17e20bdc2fd0ef1 0x1ca217ec7ef0b7a 0x21ac355477984e2))))) (q (q (q (q (w 0x20ac2ef83929007 0x109407c81468bbf 0x155648c8554901f 0x1c2a353c4ef0d4d) (w 0x104c223842f023a 0xa9e2a382a6902b 0x1e4a210c3bd0841 0x52a40dc6ef0192)) (q (w 0x126099812f0092 0x4be37482790f6d 0x1cbc3e4810f0f4d 0x20b608789489057) (w 0x1e5437885cb0f55 0x7b241cc7330fb6 0x88429541ed8446 0x134099422187aa))) (q (q (w 0x20fe2ca82d08447 0x21260b581470751 0x1cfa17ec2fd0fe9 0x25bc3c648518ef2) (w 0x1ce42fc873e90d3 0x288c0fb887e90f3 0x231e138861a911b 0x172c37648db8fce)) (q (w 0x1cbc3e487910f4e 0x115e39e845691d7 0x1ee2485c4370fb1 0xaee464870b0576) (w 0x1f22024c0490289 0x7d427541459216 0x83440e41f589c6 0xa7614d829d0562)))) (q (q (q (w 0x14aa40ec8a90001 0x10b433880a90342 0xf444f3835d07f2 0xe7c4dc48c990ca) (w 0x170a232c46508d2 0x242e14c82970086 0x116638082af08b1 0x23b209bc329026d)) (q (w 0x1324395432990c6 0x24a62a188f890c7 0x1ea408089750e15 0x4a40ab41019232) (w 0x24662a281d68253 0x1bba4b7c2af0e1d 0x1441be497584de 0x262652b879292f7))) (q (q (w 0x1c624c5c4ed13c9 0x22924c9c71f0e4e 0x127a452c2cd1556 0x1dcc3fa49a79506) (w 0x9e436e49ab8fae 0x26cc11e80d8935f 0x36651188b31232 0x24663d984770f61)) (q (w 0x362477c8ef0f39 0xd6c29b40d9911a 0x1cc06b8168911b 0x21861e6886081af) (w 0x1a424d8c10f0849 0x19ea348c7f10dae 0x14dc000467b804e 0x26ee4fb83a8936b)))))) (q (q (q (q (q (w 0x1624dec07d0001 0x26441a7805d009e 0x141c2c0405980e2 0x157c227405d85a2) (w 0xed24c8c8f70c72 0x1d421dac2770ac2 0x1a0432484630a06 0x15f4116859e88c7)) (q (w 0xdb41138a2e8a07 0x26e44db850309de 0x1c543938563097e 0x10fc297870d0e06) (w 0xa3c34086a30d2e 0x101c1da45038d0a 0x1a0433c86a30a06 0x14bc38687030e2a))) (q (q (w 0x19a438f4503887e 0x11e40f988e6938b 0x17e4342828f14b2 0x195c31686810d2e) (w 0x101c4dc89b71162 0x10fc2218503138a 0x1c3438187151156 0x1c4c38f852f0aea)) (q (w 0xdb41148a2e8a07 0xed429785650bf2 0x1a8c14784f30c1e 0x1a1407e87510cf2) (w 0x1c3438187150d02 0x1a5c279c52f0eba 0x1c7c20084070d02 0x39a455c5030e26)))) (q (q (q (w 0x140c455868108c6 0x39e38f852f0e26 0xefc38888310e89 0x196423c8579077a) (w 0x8b41b6859f07b6 0x1c5438b80fd0ea2 0x1d7438d870d0e06 0x1c9c2b385630a5e)) (q (w 0x1a0434b422d8a5e 0x1c7c2978993045a 0xdb625f86a0845b 0x118e237818d0d71) (w 0x13cc20284bf8dba 0x1a0407e869706da 0x39c38f852f045a 0xdb623180e6845b))) (q (q (w 0xec41b486990e1d 0x167c35c86190c22 0x1c3438187150782 0x101434486290bfa) (w 0x1a0434b85f9081a 0xe64237816b0a5e 0x19a411686dd08d6 0x39c38f836d135e)) (q (w 0x8b653784e481cf 0x14a21b6c67f0e81 0x151c1fc856f0482 0xf5423042418792) (w 0x10162a285230a4a 0x39407081250341 0x3861e8895d085a 0x107a072c4051445))))) (q (q (q (q (w 0xa041fa44059132 0xf2448d82408503 0x1dfc070891c8483 0xa9c1fa40e187a2) (w 0x129c1fd42a785fe 0x129c11043fb87ea 0x1b121fdc3f507f6 0x1ad43b14185830a)) (q (w 0x1f2a206c1950332 0xc5a230c7f11252 0x167c28883178d26 0x13bc15984d70da2) (w 0x16342d3868d0cde 0xc5a159c2b111ce 0x53c12843178b3e 0x9ac101861b0be6))) (q (q (w 0xac42c685ed0c06 0x74c087844a829f 0x1844106892f074e 0x169c2cf83170c8a) (w 0x16041b582b10b1a 0x6dc3eb41d3829e 0x143431484d30706 0x105c05083c28407)) (q (w 0x2044101851d121a 0x1f1430883270976 0x1a343378689100a 0x239c1f484a50d0e) (w 0x1edc27785810562 0x11dc27a40a18c62 0x142405082ed0c1a 0x167c2c0868d0cde)))) (q (q (q (w 0x1dac3db84ef062e 0xb5c39f40a1900a 0x28433f81d30407 0x1434106892f08fa) (w 0x1dac15983170002 0x16342d388050f8a 0x160415888e707d2 0x2863db881709de)) (q (w 0x2840a782030f11 0x277408c40a18f6e 0x48a08cc5050a0e 0x10543324123859e) (w 0x16fc04e8424829f 0x74e344863d0212 0x10b407c8a1d114d 0x48e09187868407))) (q (q (w 0x3242df829304a1 0x23da159c58d0bda 0xe8c4b5432784de 0xe5c02b860a882f) (w 0x134e42f84028897 0x7cc473823111ed 0x2141cb44d78b3e 0xdea042c3570632)) (q (w 0xa4c30244f39276 0x260a27ac5bf11ee 0x10b41de842f066e 0x14462a4822e8a07) (w 0x1b74291c8b70d6d 0x151629788e68a53 0x158e47b89210bf1 0x159e45b80ff0db9)))))))) (q (q (q (q (q (q (q (w 0x144637e85110ac5 0x1b9c35b85670b61 0x1b9436f82db0a92 0x1b7c4b685288ac7) (w 0x1a042fe85630dca 0xb842b245298246 0x14a629486e88ac7 0x148e3728523047d)) (q (w 0x1bd42b585471199 0x23322b3c46b0a52 0x1bd423585670482 0xb4c24342418a52) (w 0x11fc04c45678562 0x1bd423588cd1002 0x152424346198a52 0x1ba430c86ff0562))) (q (q (w 0x1442120c2410a46 0x90437b86970a46 0x121c2b386fe890f 0x144600085230dd2) (w 0x1bd4288817b12c9 0x11aa288c2410a52 0x1bd40bdc17b119a 0x239a2b3c2410a52)) (q (w 0xac41e083a112aa 0x12e437f8a3d14e6 0x1b842b386fd090e 0x148c37486f30dd6) (w 0x19e42fe82410dee 0x159e34085110dda 0x226c03385c30535 0x12943da82b10782)))) (q (q (q (w 0x1bcc37e84870dfe 0x144437685fd0a46 0x2324377810f0d02 0x1b7c29485670df2) (w 0x1bd40bd86e90dca 0x5ee26482410a52 0x22c2120c8850245 0x48a14dc433086a)) (q (w 0x28442fa44878eea 0x5ea288c20d130a 0x14ac09145238192 0x14ae2f382968a53) (w 0x48a263c8e5098d 0x1a8c50f415182a2 0x159e34085f30336 0x186635d81730d6d))) (q (q (w 0x1ec2332c10f121d 0x9ac4854669933e 0x5c435346a1841a 0x1a9e45d812282e3) (w 0x48a0e1c1c30e7d 0x86c09143d187a2 0x149629281228437 0x48a293c5270245)) (q (w 0x143423e447f88fe 0xf6628683d888fb 0x48a2a5c54b0245 0xf3409143c98792) (w 0xf3e1e78122879b 0x48a1eac3d50245 0x24f409145478a8e 0x120e28684828d6b))))) (q (q (q (q (w 0x48a36ec50d12a5 0x1abc09146e590fe 0x1bd640081228d5f 0x273a386ca150245) (w 0x143419c47458a1a 0x26604c81228673 0x48a3a8c8470245 0x2584091477594a2)) (q (w 0x1e2653381228f0f 0x1a2a400c50d14f5 0x14344a6468b8a1a 0xf5e1eb81229063) (w 0x48a3bfc77f0245 0x14340d6461f8c3e 0x95e12b8122835b 0x48a423c8b90245))) (q (q (w 0x21cc091485f90ee 0x214e286885290e7 0x48a0f8c1f10245 0x1da409146738ce6) (w 0x21de4cc81228ed3 0x48a43fc95d0245 0x22cc09148859446 0xa8615081229133)) (q (w 0x48a0dbc50d036d 0x87c09148ab92f2 0x22ce55c8122843f 0x48a326c50d0c99) (w 0x219409140af815e 0x10c6218812290cb 0x24c2082c1050245 0x230c09148b98a1a)))) (q (q (q (w 0x225644a81229177 0x1bea38ec50d0e39 0x232409146fb8a1a 0xa76286829c9187) (w 0x48a110c2210245 0x38409140e581ca 0xa9e153812281c3 0x48a06cc0d90245)) (q (w 0x2184091450d956e 0xfee1fd812290c3 0x274a06dc0db0245 0x20b2091c68d08ee) (w 0x2cc3d848c9877a 0x12e42d648cd8f66 0x1eac3b987a68b5b 0x576034815c921f))) (q (q (w 0x71618e81c50965 0x1ca248dc5450f45 0x1c240b7851f8a3e 0x1b4039874882df) (w 0x24864d2856c80e7 0x2dc09e80d70e91 0x16c0b5807b01e6 0x35e0b7892102de)) (q (w 0x15b403d806d0115 0x1b606b816b13ee 0x22a09ec9010ad9 0x4f2480c16b01ae) (w 0x35c3cc890100e6 0x1b407980b7017a 0x15b2036c16f02d6 0x1ce0b789a500f2)))))) (q (q (q (q (q (w 0x5ba03cc23d0515 0x45403d40d7934a 0x15b4089816901de 0x1b4018816f02d6) (w 0x1b636180d700e6 0x1b437381730a3d 0x1e8c15888f680e7 0x1b0a03dc78d00e6)) (q (w 0xb3c54940d7916e 0x45621b82d08227 0x210209ec5bd11a5 0x26fc127416984e2) (w 0x1ed4394416f84a2 0x21fa11ec78d0f26 0x2ae3bf84870156 0x217c3a480a910fd))) (q (q (w 0xf44432842d00aa 0x46c08f87488517 0x1e443b987948adb 0x84c3f446e780e6) (w 0x1fd2109c78312ea 0x25fc38b477f9486 0x48a38bc16b0312 0x162c405412389de)) (q (w 0x125424b82ab0562 0x1e0e1008524892b 0x195624884930ca9 0x168412989d101d1) (w 0x1ffc1bd86850732 0x6d40d989690fbe 0x18cc49d8799035e 0x19543e789b30d3e)))) (q (q (q (w 0x6e40d981b5035e 0x12442498549095e 0x18ce249849114ea 0x94c32ac0c107f9) (w 0x6d40d789b30d3e 0x1a7a3efc7990366 0x6bc0da826911ca 0x17b42c647ff8366)) (q (w 0x234431987fa9017 0x1f7c1808685127e 0x15244d988071016 0x3a438b846e8c67) (w 0x15243ff86810bfa 0x3a43c1825081d3 0x1e643ff84970922 0x12bc3fd40e98a92))) (q (q (w 0x1dc407488530bf2 0x6bc3ff84930922 0x18cc0dc81b3036a 0x26cc4038685107a) (w 0x1a142d088ad0a92 0x3a4130873681d3 0x1ebc24a88f681d3 0x125626482450ffe)) (q (w 0x424a82d30f31 0x11b40a987f2892b 0x21ec0dc830104a6 0xb5c3e784af095a) (w 0x5ac24987fb0242 0x12443ff8799092a 0x17e40da81b3035e 0x1a142d0883d0ffe))))) (q (q (q (q (w 0x21cc429868d111e 0x6cc0da8491092e 0x201c0d780e9115a 0x12e42b141219366) (w 0x201c090888b132e 0x20f443989b310a6 0x124c24b84910d0a 0x12540d981b5035e)) (q (w 0x3a600080e9115a 0x1d9a090c2690a2d 0xb42074c0e905ae 0x3a40004153938e) (w 0x186c51c812081d3 0xac42a4879901d2 0x1a042fe88ad0ee2 0x6d40d781b30f5e))) (q (q (w 0x2282074c001059e 0x86403881219542 0x6ce2028466835f 0x6d6038886b0721) (w 0x94e0b581430195 0xe4641a810f0c75 0x11e026804704a5 0x13602580550285)) (q (w 0x94e3ed83910f55 0x6d2202c1890099 0x61c41041b581d2 0xe6419b81b28923) (w 0x9c016867b072e 0x2b443582c8805b 0x6ce07483c907e6 0x405680810029)))) (q (q (q (w 0x52164c0dd0366 0x374164839706b6 0xb260d983f3015a 0x7fa1adc4370059) (w 0x8e406d449389c2 0x7bc0ec88fb0ce6 0xa3424988a903fe 0x20e441f80e91176)) (q (w 0xac01281b302c2 0xbfc1998399072e 0xf241f9802706e2 0x3ac00082cf059a) (w 0x3a405685490592 0x1cc44ac802c804b 0xeec166402d8e66 0xce4056854901d6))) (q (q (w 0x17fa06dc3f3004a 0xeec0d9c39500ca 0x223400041d98672 0x8640ec85fb03df) (w 0x2b406080db01ba 0x142a06dc3f3004a 0x12e433c806511ea 0x191c34085ff09da)) (q (w 0x7660d0825d09ca 0x13b419b82ab0c01 0x1d3427284eb0552 0x10dc094815f01f2) (w 0x1d544cb81d9113e 0x69c0d489d51142 0x17ec0d281a10ce2 0xef406080dd135a))))))) (q (q (q (q (q (q (w 0xfcc0128339015a 0xd6c26487b88253 0x94a0afc0c10722 0x3040af81d98992) (w 0xb3c10987a882bf 0x57c3c987db0002 0x941de80c1005a 0x3ac0138397066e)) (q (w 0xfcc05685490252 0x210c26e8582805b 0x22d4359415f84ba 0x59c41b42138fb6) (w 0x30400082cf045e 0x8e6234865310da 0x8bc3c288870e51 0x406082cf151a))) (q (q (w 0x84c11c858d0bda 0x84c0ec87328427 0xe5c19b802d02be 0x3ac35580270732) (w 0x15241de80c10252 0x9419c80ad0df6 0x9612c80db07e6 0x2b401280dd0241)) (q (w 0x36c33a802502fa 0x684275402587e6 0xd5c01381ef033a 0xfcc0568025122e) (w 0x2284550815a804b 0x30403280270bf6 0x16941cb802d815a 0xfcc4da83f30d12)))) (q (q (q (w 0x8ac04f800681b7 0x15e428e8983007a 0x23bc00b85ff0b7e 0x1e3c3a480730f3a) (w 0x19ac342828f0e8e 0xb3c3d24007894a 0x83436a84db03be 0x1a14147851d041e)) (q (w 0x13d2094c4a50cd6 0xb3c2b987b304d2 0x57e37c840b102e 0xb3c48c83ab110d) (w 0x11a40af84770dee 0x16fc01e81290dae 0x5c06e81610bfe 0x17b434086490182))) (q (q (w 0x5e23e88430b1a 0x1c00b819d03fd 0x41ca83990666 0x30434485a5005a) (w 0xcdc1f980ad077a 0x210c1e3834b05fe 0x11f406d835904b2 0x3a41e88549004a)) (q (w 0x16940168394800f 0xfcc003886b0d12 0x3a406d8359078e 0x24145008740800f) (w 0x19ac2bc84d50a5a 0x1cec39c84a511ae 0xd6412c8843000e 0x11f406d83370696))))) (q (q (q (q (w 0x1e01283bd07a2 0x5e4ac875d0e81 0x17ec016c0270c15 0x9400383f3015a) (w 0x1cfc3bc887881b7 0x1a0434b8481108e 0x2142094c73b002e 0x80412882691132)) (q (w 0x30400b812902bf 0x16342f687330e76 0x152401280070e52 0x3040af8524802f) (w 0xcdc1cb41298e52 0x14b40948959083e 0x1ccc1f983bd002e 0x1a2431e84810e62))) (q (q (w 0x1c2a4858d0bda 0x8344314017804a 0x215c00b88d70a3a 0x1a1414783bd01b6) (w 0x942a487290e72 0xf2443586ba802f 0x5c1f988a501d2 0x6dc433836c81b7)) (q (w 0x11f434583990e76 0x12b425b80e905f2 0x229406d833908fa 0x1c01283f3002e) (w 0x1e4c1c8878c802f 0x1f9c13884f481b7 0x17ac2c641298722 0x36e06d812910d2)))) (q (q (q (w 0x73a094c1010b7d 0x2fe01582cf017e 0x124405f83a90251 0xeec038839700aa) (w 0x1c9401580eb13b2 0x2b400b85490182 0xfb417c802508fa 0xae00383f30672)) (q (w 0x1560b5804d0751 0x4040844b03fd 0x94015800707e6 0x1a14106891e817f) (w 0x194430b874d08ee 0xd8c4f687490253 0xbe405683bd017e 0x210c00383f30672))) (q (q (w 0x1524012847d0056 0x3040d9402b8992 0x36c06c883e817f 0x14dc225833704a6) (w 0xef42ff80650002 0x3a41e4839910d6 0x1c06084c9017e 0xfcc0158017004a)) (q (w 0x2a8c17f40178a92 0x1c40da834f0096 0x5ac10c80e910d6 0x2b400480eb002e) (w 0xac1e483f30a92 0x2b40168014802f 0x5c012800707e6 0x403e860a8057)))))) (q (q (w 0x9400380170056 0x1f400a400787e6 0xe5200bc0ad004e 0x5c30580258ef6) (w 0x5e074800707e6 0x2012c0e90049 0xb3c3a64017802e 0x5ac0c688c50112)) (w 0xe3c3aa833708e6 0x1941f983bd12c6 0x9c2fd854901d6 0xae0568007002e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,1008922328900550807),(5,1040418382992457758),(6,1026919682631073959),(8,1026919682631073931),(9,5132014178744612506526785484234889),(10,80274013634694),(11,8634026599827503243402),(16,139104932528309),(18,8302021237500062253198),(20,1171591),(21,63778511762538346558120074),(23,39216647955993635042601702099306913932),(25,6235720152578331345031),(28,896308694488260742),(35,5829837739211504050209),(36,539798683504857145659517730962),(38,914318695823736971),(39,114363102224523),(42,8265055662617587179553),(44,936862535705043083),(46,563003285909757984),(47,7626493056676983223133020365422626),(54,100065826226209),(57,12214255649),(59,932325396946477086),(60,1116996623853338792),(61,1135009372893020214),(63,30226724568579882954801181),(65,163834346430474),(66,1058466322848276615),(67,1058466323049865370),(71,1058466322915647630),(76,139103389261938),(80,9150639005135713271863),(81,15638208713),(82,8080601732130087682126),(83,9150404802557564420126),(85,1017933924792713330),(87,124255217016946),(89,517972787932479526),(92,309521583517151596751792594978),(98,1058470171273437386),(99,1012654900665982928595003260938),(101,86871888756769),(104,14462490561363849658374),(105,12765561280205473407007),(107,123707273224246),(108,16980582514),(109,337596333221434944063491687049899888861206),(112,8080511673881502826610),(113,14295687315),(114,9335174021861546049650),(115,1116978477884399644),(116,229),(123,6752269527285920612497),(125,123615100178952994481725446),(126,563016481593065532),(128,8043618172539943247899),(129,12765561280206010277919),(130,563012631691485213),(136,14955417426364607916704153666395979791),(137,8560329705972519321768),(138,563003285842821152),(140,2535600817008836460937697976139808),(142,707150362641645626),(144,8264852994036614610977),(145,563013182521401386),(147,1013412181545558074),(148,4746653355892999837050313785360439),(149,37480722275694266527842370),(151,1116994972370288697),(152,1026944424327389391),(155,3166841946426044148030950735741811172514701338),(156,1612398074918617126),(158,792356586808438597562869219360),(162,9298140911124588765262),(167,8670987648569691291822),(168,10067533938),(169,247617327702780957955941744672),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,10551893411576601034759),(177,1008919576832491553),(178,8707921672962785788108),(179,544988887131815968),(180,4464634540573118095392),(182,10551785325185745502233),(183,11438305440069220491314),(184,37782879903082083833339933),(186,1053965468711075873),(189,15100739608),(190,123155906756641),(191,128657559011467),(194,1013412181545574458),(200,80273610948643),(205,50583642456090),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,37480390031619712922959900),(210,92918531571846),(211,95117554827398),(212,99515601338502),(214,9298280535914895179891),(215,67707483562114764608946209),(216,120410617774219),(219,1117019716349190259),(222,161631833481222),(223,161635054706694),(225,9150296712870456139806),(226,127558852354183),(227,1008926173902356513),(229,819750800968704134),(230,1035927981128999046),(233,409868250168680467),(235,16712106153),(240,1058470171944280203),(242,128108541395150),(243,96722109187342873920225336),(245,7674566196924947480715),(246,56221766037669437796352171),(248,124259109650546),(249,1842040973782655010),(250,1058470170803470504),(252,16913375373),(257,66196436616743308373516302),(266,11289920815357093109778),(267,1058472916629209118),(268,123155906691105),(269,99517816004722),(270,139103993176252),(271,124257096065138),(272,124257364500594),(273,8043618172539877081231),(278,1135036313881780394),(279,136351656902713),(282,126034796609696959604080660),(283,6715317436811363737627),(285,16980025523),(286,65893320177534707198853134),(287,86871888822305),(288,1058472919313989746),(289,1747451635095265314),(299,9187577556224555032690),(300,116009685147786),(301,9297978754050212732982),(302,139104932905173),(303,136904701190297),(304,159),(306,927841585306673206),(307,828762947891413043),(310,2515318406800500533305395351404576),(318,15101239470),(319,62871780292669494613074056),(320,1121530463137849554),(322,139104932503705),(324,37783396411922744837668895),(325,120408737988662),(327,3449203),(333,117269494288334069109948482),(334,94909974516707936260407322),(336,1058472919582457970),(338,136905574105288),(339,75264155693708897391542386),(345,18438295717155610491609113),(349,138550948626493),(350,37480390031619712855851036),(351,129206643695786),(352,1139514620849135674),(357,7018293135022669957784852675117087),(360,53332488618016),(362,53332488609824),(364,13892763783),(370,30226244894692669781499910),(375,13289054361),(376,127558852616358),(379,7674606730971398152332),(381,981897974974726225),(382,113648177664786774172270688),(388,1468216364308684806),(389,1468229558448218118),(392,1053962173465305238),(394,13490135175),(395,309521281802277600145097261090),(401,202317387866183),(403,32989040082969),(404,68726658138172),(407,10551947470165694996494),(410,28723388447),(412,119860996128883),(415,16712007737),(417,12765628834200420605963),(418,1040445326933483655),(419,12175328513094859710474),(420,16616688732438838041762871605100363782),(435,436899196801646618),(440,113813212414094),(445,12322906976431257542726),(449,1504246261309063238),(450,1504246261309063182),(451,1504246261309030414),(454,123615100291544634567647238),(468,123155906789409),(473,1026944424327389329),(474,4237642504136567911243672469065987765041569826),(480,1441220608355901472),(481,1522266157712302098),(482,1522279351851835410),(484,14295916658),(485,14020966716625668972576),(486,120410819158130),(487,117112149532786),(488,14698569842),(490,14161174642),(491,120407060537458),(492,981901281160478835),(496,921139219441970303187357696050),(499,122407096840658888262115334),(503,34458075586179676921987090),(509,8597223185323509571698),(511,1058459725644292241),(513,123314123386405014953541657),(514,8301949150215586087051),(516,1504284744283185166),(518,1630431714076123171),(522,1058470171944542347),(523,563003285037121565),(527,1558296054712647754),(528,1558361475721682970),(529,1558296054712582170),(530,1558295504352788506),(536,8523422703179605311602),(542,517946396499173398),(544,123314123386407213708361757),(546,1842027227269840925),(548,720662262310920328),(551,563013731606028348),(552,12987052816778052313120),(553,29319845686869884500394006),(554,927828391167139870),(555,623989487689438322311473397790),(556,94906506713487256041439262),(560,70730425516595134570651674),(561,123705528360988),(562,8276094665860160089353458796740640),(563,1585320401323032608),(572,194620672491619),(573,194621209395299),(574,15705333875),(575,129208120270962),(576,15705358563),(577,15436898419),(578,819754099772031030),(579,124259512238194),(584,5792971277609987088523),(585,8670992143371077992590),(594,416),(600,15101141191),(607,123705527336984),(608,1621361843598311496),(611,9335174024061777281193),(612,187),(613,136355079848104),(615,113811668459574),(616,297140974714950986839901093940),(617,136129065463146919049809389030130734678022),(619,15089999661078417784864),(620,500916249595990120877827675837286534676546),(628,1139539913509396685),(633,481935193277063238),(634,2176968032515577339926),(637,127008761045127),(639,123709286916303),(640,138554371571884),(641,7505387888133931411227947395670043),(646,14295416946),(647,16980541613),(648,8080196385067437056042),(655,12214255646),(656,123708950945937),(657,1013393482733314071),(659,134154512908402),(660,124258908258418),(661,6368924223503971487847260660776966),(667,932356186829086859),(668,851282596570955932),(669,1135035763991093344),(671,13724918087124272185396),(672,13724936103172250435636),(673,347),(674,563016481593188412),(675,136905641074802),(676,183),(677,139104664330354),(678,37782953631507185939152930),(679,1585320401323024416),(682,8043618171432042995739),(683,23576488605835282509545478),(684,1117015863494377505),(689,1693419988130267169),(691,37783175028475312430604314),(692,931039112868096016611281748041),(694,8080493645739030790198),(696,136904768422005),(699,450391852064268298),(700,63779392733266),(701,120410080518283),(703,14020088509750865256508),(704,68726725247035),(706,837768498281513018),(710,432),(711,14351864145614343323654),(712,130306826453197),(713,14499438098204019736582),(714,1135026962529263709),(715,213311967100962),(716,34458075482583139919085586),(717,14942159955973048975366),(718,15089733908562725388294),(719,224856839192610),(720,3449143),(721,3481969),(722,3514655),(723,3547451),(724,14698496147),(726,13208413755560050876454),(727,13355924648406880313355),(728,517946946456313882),(729,7564079388915934544008),(730,3514653),(731,29319698112917294823981078),(732,14698078355),(733,2547999),(734,1117015865104793657),(735,17594266632214),(736,216060746170402),(737,477436539572674570),(738,14499591248083033849922),(739,3187043),(740,222108060123170),(741,3357573164031870754841),(742,3186983),(745,911200039874679658851469107230),(746,7416298266895443984529),(747,8634058098081557733406),(749,111229698818180833809653831),(750,3186995),(751,8744783628215493673102),(752,3187015),(753,3383607),(755,30225580726326077035724806),(756,8633639236378512916532),(757,1072108970797892674968132771862),(758,3547447),(760,3383611),(761,32989308665882),(762,63779392602162),(763,1117005969499996217),(764,1693419988130259000),(765,711649014735487006),(767,17594266599438),(769,3547457),(770,30790016974870),(771,2028466290842674116885172300431366),(772,3219787),(773,8634058125027579117706),(774,1630361895557636173),(775,14942313105852063088706),(776,15052993570294320398402),(777,3318099),(779,1035908187906162790),(780,86871620321313),(781,1441220604195176480),(782,927843784329928762),(783,9298217486069330952306),(785,129207314800794),(787,136904701657289),(788,3514703),(790,3187027),(791,11437499272096421175334),(796,53332488683552),(798,3514715),(799,1058466322848489614),(801,2515266406971510306941989988876316),(803,1116972981198831736),(806,69521278336081311319507059),(807,3514721),(808,1053922586415644778),(810,1622039),(813,1098995421160906905),(814,69823878784447326914224270),(815,1117019716348870822),(816,1794195),(818,11585118278274758623263),(819,129207784661131),(820,108207347195519275251580986),(821,3416427),(822,10551803340134145040406),(823,3481963),(827,215507903242246),(830,871584747920597216432744775712),(831,68726658236496),(832,413),(833,563016481660305512),(834,420),(835,3416435),(836,428),(837,119860660609139),(838,424),(839,1504253408134668358),(840,896344759403363218228358414410),(842,827043686533867342118183862342),(844,100957333674368742474727496),(845,1135036308512653446),(846,32438948806682),(847,9150404814659709632569),(848,777461105199692869803893530679),(850,136905574121529),(851,1062978720179241074),(852,616564261504849560192244039702),(854,1058459725644046478),(855,139104060350578),(856,9335174027361922941128),(857,53332220182560),(858,120410080493682),(863,66527366414392),(872,68723436568618),(875,8634112177563386011744),(878,1135044010866016371),(881,15503843478),(882,139104932954226),(883,1008919578443186230),(890,139103926132850),(893,1103501769634365555),(898,1441184320109936669),(899,38219138714800128892264596842663231622),(902,123709756645490),(910,9187460449436949430387),(915,66528238952536),(926,9298167939323516395550),(929,120410617798861),(930,1139547061006008435),(932,819735405792378934),(934,837749804301860922),(936,1058473471284658290),(938,981864992377716826),(940,68726658187306),(941,32989308600346),(942,68727262240860),(944,129207314391179),(946,66527433523256),(948,8338874179505261527154),(950,120410281820299),(953,53332220174368),(954,1139527814250438770),(956,819742001720664094),(958,15638012054),(959,9298276029017134923869),(960,8523413684433464967302),(962,409860003831472150),(963,124259109585010),(964,1062978720179503218),(965,6789122481387425939603),(975,123159127916625),(986,409860003831472142),(991,86445058993852977741291542),(993,720662261975318555),(1002,936862535235526801),(1010,14698586266),(1014,70730573176183744984875153),(1024,127008224387187),(1025,1026937277165740167),(1031,856711332602670283501880361034),(1034,542278794823679445675146977338),(1037,8043600154838469697559),(1038,139103993348269),(1041,129207784546474),(1042,14698127507),(1043,1504255607157899334),(1044,196819561537571),(1045,8043708259925788049435),(1046,104576031409769848825667615),(1047,2213861508018545573910),(1048,76473708734157126224117875),(1049,1117019166458323040),(1050,10551947470165694996502),(1051,708176663915671796788658708502),(1053,1067476271016558792),(1055,9298140877039728197664),(1057,127008761307302),(1058,8264979067335235330075),(1060,8264988108623579283489),(1061,8486484160886587252763),(1062,12986944727088460570656),(1063,36272091640017462015500322),(1064,1116992773749678110),(1066,139104932561077),(1068,3481959),(1069,124806650757288),(1070,10551803340134145040398),(1071,14697947250),(1072,1058466323251191922),(1074,14698496114),(1075,9335174026262411313352),(1076,1116994974383554617),(1077,1026937277300465809),(1078,3547423),(1079,68727262240827),(1080,17044175241230),(1082,10551974509357457203214),(1083,14698102898),(1085,810742502202261534),(1086,1396182408629731366),(1087,14698070130),(1088,123313975794438577060413468),(1089,14295441555),(1090,139104932561010),(1091,11437499272096421175318),(1092,2629947),(1096,12765709902292852490266),(1097,16980582581),(1098,1058473471284396146),(1099,3383643),(1100,139104932528242),(1101,3416379),(1102,2580767),(1103,1134987379708313724),(1104,1008886590141939808),(1105,30226244885683271100694562),(1107,24181431311140196295327758),(1108,1139539913509036205),(1109,1099007517198532722),(1111,3416445),(1112,14315123807345938333762),(1113,8412728722440571764850),(1114,9150566928848098377817),(1115,15100780689),(1116,69521278363136448215449715),(1118,981871590654828571),(1119,3416411),(1120,114363102470286),(1121,15772377202),(1123,11806479223651947700256),(1124,104579868404599722252656671),(1125,1035930179346415677),(1126,70730646787462470421659686),(1127,1292566082363932698),(1128,1612355193964904486),(1130,8264979100320718872634),(1131,8633787858466026315806),(1132,1035948325114331336),(1133,792356586586802898517040226336),(1134,10551974491763392094230),(1135,8707921672962785812686),(1136,8486340030308973068315),(1137,371),(1139,68727262240828),(1140,199018785882147),(1141,539804123671144490682269941792),(1142,1711436585058926652),(1143,8634112154473641828406),(1144,3039543),(1145,136904767873081),(1147,4026990624),(1148,12765628834750780792858),(1149,1026919682631098536),(1150,927840490828922958),(1151,9298275992726473170974),(1153,13651153631026661179442),(1155,136351656837177),(1156,1414162721943052317),(1157,94904587999884968685109298),(1158,1630371791766306890),(1159,8265069188805604884512),(1160,129207784136843),(1161,179776862453794),(1162,5903665253401217884300),(1163,1058466322848465038),(1164,8634112156672665083962),(1165,76169041795563252294844470),(1166,8080619762471717273746),(1169,58830449360938),(1170,13651108582383788974135),(1171,282280554242631612774928891936),(1173,16980082805),(1174,16980476085),(1175,11585073225236054728730),(1177,139104596959389),(1178,8265123242997524987979),(1179,1693488158186725437),(1180,139104932765884),(1183,3449191),(1184,127007486197902),(1185,14094131347),(1186,1008905284121591904),(1187,1026944424327340182),(1188,12765628834200420999194),(1189,16616688734915927710245041187701604370),(1191,15052993570294656000066),(1192,1121530463070748872),(1195,16980475965),(1197,1121523315976298665),(1199,129207314784410),(1202,125359426797775),(1203,15101173963),(1206,1441184320109928477),(1207,927827290380279867),(1208,15503868111),(1209,13288783955),(1211,127007620407462),(1213,8707800064222940987531),(1214,114363101986891),(1215,1441220603993653277),(1216,123709354000541),(1217,7505387856700126030729720984199195),(1218,517946396431958042),(1219,199027308986435),(1220,8043618185727237677083),(1221,202326046023784),(1222,68916557171886655438127242),(1223,563003285842886688),(1224,37783396411922746918273056),(1226,1139539913509298381),(1229,1657384043413250121),(1230,126457931743432),(1231,1612355193965133894),(1232,1657384043480358991),(1233,1842027227270045730),(1234,123705595469969),(1235,7261360160768999016160686343028808),(1236,1441184869798633497),(1237,9150593980134220038176),(1238,94018513068170),(1239,702645112874147868),(1240,12765556771658043711519),(1243,122408351372412926619615298),(1244,123315045737123898500644930),(1245,10604478497),(1246,13892722831),(1248,8670956117324985655441),(1249,517249969341432039186687935647780430217282),(1251,30226724537062932370325538),(1252,139103993151661),(1253,3763586179589405425670),(1254,203417369329699),(1258,127007485673606),(1261,129207314800787),(1263,139103992914077),(1265,15906644173),(1267,1720455),(1269,1058466322915647623),(1271,117570471193471488694116358),(1273,53330340937759),(1275,1843233),(1276,15101198369),(1277,136904701657257),(1279,117570471175457090184601610),(1280,139104597393612),(1281,96218408665131),(1283,96216797241383),(1284,309514329630138465305336471574),(1285,96218407854095),(1286,15100780697),(1293,162184676409378),(1296,1666466566462398514),(1298,108211921663782136115421222),(1299,1824007332746125330),(1300,9298217483321558556876),(1301,1666466560019808338),(1302,61479310120983581885907998329176211490),(1303,8195009592078595304595242908794914),(1304,297135835857880420980431011864),(1305,13873091057497521578040),(1307,15100747921),(1308,1441218405239021600),(1310,1657393389530579024),(1311,1139547610627612876),(1312,1116992773615460380),(1314,1666456664415027250),(1315,1062978719373934731),(1316,104576695564622343550132250),(1317,539779337260333621221463228444),(1318,14462787817083278622744),(1322,309515236545922659105995464738),(1324,111838108835827811588194388),(1325,15503401095),(1326,7563885732483294199953),(1327,139104932765880),(1330,1053955570891857998),(1334,15503376519),(1336,9298212975316300472413),(1339,94904698711896048877920306),(1340,113648177664765879021682744),(1342,679959),(1343,708177872841491411418101317646),(1347,37481017459632091525709858),(1348,15503794326),(1350,9150422813660022513722),(1351,16712106041),(1354,13651113095329265180691),(1355,9298140900131283918875),(1356,8670987639219748421766),(1359,1035914782559707169),(1363,1139544858627047580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x684015838b09d5 0x5c0568027033a 0x1a7c0b585ea804f 0xa94237858d0002) (w 0x69c0d489d50e92 0x3042fd819d034a 0xfac1d68549015a 0x9c00383950262)) (q (w 0x23da015c0e907e6 0x8bc0a4802d8556 0x18c237816b031e 0xec44a881ff03c6) (w 0x4c41f583ed075a 0x124c421404b81d2 0x245c16781330096 0x41ca8371072e))) (q (q (w 0x5c013802b01ba 0xfcc2a480ad04b2 0x10141cb4017800e 0x36a013c0470196) (w 0x3c42b786bb059e 0xfb41f5802708de 0xcdc02b83b10262 0x20429b8025072a)) (q (w 0x5c00480eb0002 0x3042a483f3000e 0x98407480ad077a 0x5e07482fe800f) (w 0x2632012c0e9128d 0x3a4008402781d2 0xae07486b08023 0x20c2023c0e910cd)))) (q (q (q (w 0x3a41d9404b81d2 0x18e07488fa80af 0x10c2038c0e91165 0x3a4435408981d2) (w 0x36e0748802817f 0x32075c0e90fd9 0x3a42ef400d81d2 0x4c6074865c81e3)) (q (w 0x2592099c0e9054d 0x3a4009414981d2 0x23dc1f4884e8027 0x1b8a074c8e70652) (w 0x1cb20afc971000e 0xbac492416185ae 0xb9c4d8418f85d2 0x6a60b081a585d2))) (q (q (w 0x1b1c3de8a370dd5 0x63a0b9c17702e6 0x150c0d2418f91c6 0x1e9446181a58f76) (w 0x1dda0d9c777059e 0x2ac0d241b5859e 0x6cc24081b50f4a 0x5863bb8161048a)) (q (w 0x63e0da818f0f49 0x255c51c416182c2 0x1ddc16b872d02e6 0x5cc37287c482e7) (w 0x180c337898709da 0x1eea0b9c58d0d1a 0x1a2431e81a90156 0x63c16787a508fe))))) (q (q (q (q (w 0x586122877702c2 0x19bc48681730f8d 0x63c0b087c10d1a 0x2aa0b0c2eb05ce) (w 0x1e3a0b9c47f059e 0x5863bb816105a6 0x9e1a880270859 0x63e12081c90001)) (q (w 0x7c441180a3002d 0x1d4412082cf03f6 0x28e0c7847f0f02 0x28a0c7c2f30c3d) (w 0x12c400b40a38a92 0x28c23f8823034b 0x151c12b856e8353 0xf240d441b38352))) (q (q (w 0x98c0898768836b 0x6ac1fc865f0996 0xbd441186a70a02 0x6cc23f81a90f0e) (w 0xe242354113836a 0x3c0dac35f0367 0x28c41182a10226 0x2604163411388fe)) (q (w 0x8ec235829f0712 0x44c27c854b0b0e 0x1a9c15081a90f0e 0x2a9a089c0a308fe) (w 0xee400b88b70a96 0x6a6235823b065a 0xf3c0ce81e904f9 0xc3c00b854b1156)))) (q (q (q (w 0x44c15181a90636 0x6920d4c0a309ee 0x11fc27b81a90f0e 0x13fc46f41a58146) (w 0x69435781a988d6 0x11fc0d441a588fe 0xbe40d981648353 0x28c23f87890352)) (q (w 0x69417c861e8147 0x6a608980a309be 0x6a405189e3002d 0x137c0d2818e8353) (w 0x28e0d481130146 0x44e033810d02b1 0x30e0b080c3018d 0x127c28e830112e5))) (q (q (w 0xd5c06289ea818f 0xe6c23340c59452 0x6961e38016831f 0x6a621785a90259) (w 0x11aa0d9c3c700ad 0x6cc48e41c980ae 0x5a007c00f08d6 0xd5c35a41b38132)) (q (w 0x8fc45b8618839f 0x77e467815683b3 0x54e0b082df02a5 0x1c120f7c1a30872) (w 0x2a2400b417982f2 0x7a400041f18a1a 0x84e23f81f11046 0x7ec0e581ab03d9)))))) (q (q (q (q (q (w 0xfec29488950436 0x6741ea8221043e 0x7c44118a6d0426 0x12f42b4419d88fe) (w 0x44c4ff829a8357 0x1acc31c85a5073e 0x13ca0e5c1610d12 0x58422e829b064a)) (q (w 0x9442dd815683db 0x7ee3be82f083e3 0x3d2109c3dd083d 0x2dc0c4844903aa) (w 0x71626281c483ab 0x86e46e889d1211 0xfe20bcc26f02f1 0x5842cd421f81aa))) (q (q (w 0x8e60b0859c8443 0x190a11dc16109b1 0x584307424182c2 0x95e0b088b084a7) (w 0x1712131c1610c21 0x5842c7427d82c2 0xa7e0b08592851b 0x1342150c1611385)) (q (w 0x5842a642a382c2 0xaa60b083e6854f 0x3ea164c1610719 0x5844db40fb82c2) (w 0xb5e0b089b8859b 0x179a173c16113fd 0x5844f742e982c2 0x4ae0b0812a85d7)))) (q (q (q (w 0x442178c1610881 0x584136411182c2 0x1fe0b0807e84db 0x2e217fc1610805) (w 0x5844a540b982c2 0xc6e0b08348861f 0x253a199c1611461 0x5842ab434982c2)) (q (w 0xd6e0b089c6869f 0x119209bc161026d 0x5841da435f82c2 0x4660b0811886c7) (w 0x14aa1b6c16114a9 0x58414d437182c2 0xe260b088a28537 0x15520b0c16109a5))) (q (q (w 0x534080438b826a 0xe3607f875a8203 0x3c449687070b11 0x47c1678429078e) (w 0xd644a0854900a6 0xc3a004c0810012 0x84439480730f2e 0x17cc2d881970412)) (q (w 0x7fc18081b9119a 0x3e429b8483082a 0x14c16780090576 0x2041ac89410a92) (w 0xd64432811f024a 0x20648382e28013 0x10ba078c58d0c06 0x1e52004c3590012))))) (q (q (q (q (w 0x1e3438487a302e2 0x231c40b41258f3a 0x5c640c879d0f66 0x2a62004c0090001) (w 0x240d0800913b6 0x5dc3a042cf8b52 0xd042d743598fee 0x2d410382348683)) (q (w 0x170415682770a7a 0x6f42e7829f04fa 0xa5c0218298816b 0x17cc12485be8087) (w 0x81e01f85c2837b 0x8d613589850f6a 0xb3a14bc28d0b2d 0x1da21c7c9eb06ae))) (q (q (w 0x5dc395439188fe 0xa0e14180f48757 0x291a101c3a30405 0x3240f841e983d2) (w 0xfc1a7427384e6 0x9ce1068272875b 0xece49788891471 0x44c22882e70535)) (q (w 0x1dbc40485a50c9e 0x16d409b43b5886e 0xcd431c82d113e6 0xe141b482d0826f) (w 0xcd634486290736 0xda6245848d1341 0x150413a823305c5 0xc94146829a85c7)))) (q (q (q (w 0x106c1c18385003a 0x34214dc1130212 0x20d403480d1853e 0x95a197c113065e) (w 0x44c17381cb0802 0x21a1c2c6890b4a 0x1c82043c3d30236 0x35448e40e781ce)) (q (w 0x22a1dcc3d110fe 0x8621ddc09306f2 0x2a7c3f743cf88e6 0xeae1d587aa87cf) (w 0x9840b5846f0431 0x5f445b823e87d7 0x9841f58031047f 0xc541dd80168063))) (q (q (w 0x37407980bd0052 0x8641d4817d0062 0xa613089f702d6 0xc61e9811b0855) (w 0xa4018857b0241 0xb8421e40dd8752 0xeee41283a88237 0x2f400b80370115)) (q (w 0x16c02a805106a6 0xa40b583bb0242 0x37410c83a902fa 0xe4a028c26113ee) (w 0xd403c4055817e 0x16c203cc0f501e6 0x28440f40dd917a 0x16c416e843c8143))))))) (q (q (q (q (q (q (w 0x20b439e841e81e7 0xdec19e8625117e 0xde448a83d881eb 0x124409042dd85f2) (w 0xb7400b80e3017a 0x8641d4802902d6 0xbe41db40e382fa 0x38c058837987b2)) (q (w 0x15d407a8175033a 0x1440e383ab0732 0xa418f830102c6 0x27dc0be80df065a) (w 0x4a071c3bd04c2 0x6721ddc4490162 0xb0c008437986f2 0x22fc40782c3858a))) (q (q (w 0x5d41bd833d0c4a 0xeec090805b06f2 0xef407b80e306b2 0x8641d4839902d6) (w 0xc040b18051038e 0x37c1968029063e 0xfe413089f702fa 0x9844fb817d01be)) (q (w 0xfcc08d839081c7 0x38c03980c101aa 0xcb4014831f0756 0x3de13089f702fa) (w 0xbe416e80b107b1 0x3dc1fc819d076e 0xc7c1d4817d02d6 0x27dc028832d0052)))) (q (q (q (w 0x57417440f784c2 0x224414c87eb0e66 0x23b208dc33d0562 0x48401d811b0832) (w 0x22bc1fc80c101aa 0xef443685a7117e 0xdec07a862b0c4a 0xd6415880f702ea)) (q (w 0x71c1d5817d0732 0x9844fb816300a2 0x38c03980290602 0x97c42d88de81ef) (w 0x46e142883b13be 0x30407c82dd07f1 0xafc0ed843d130a 0x5ac46f847f076e))) (q (q (w 0x1cc27981750756 0x71c0b183990602 0xea41968029063e 0x14413089f702fa) (w 0x574138855882bb 0xa418f817d0236 0xea427981751076 0xe6418080e300e6)) (q (w 0x98402881c702c6 0x38e4fb832d01ee 0xfd207bc54900e5 0x1f0c079411b8792) (w 0x46c0b583fd0182 0x734353817481e7 0x14c21281ff067a 0xedc0a1837701f2))))) (q (q (q (q (w 0x22c01a803701de 0x58c0be816b00de 0x410c83a900b6 0xbbc0e386890c7a) (w 0xff4014812102fa 0x27dc1fa8339077a 0x1be02880e304c2 0x16c03780bd01e5)) (q (w 0x8641d480290242 0x38c17780730756 0x1be13089f702fa 0x38c03780d507f9) (w 0x1be13089f702fa 0x162c32d800700f1 0x2e4276852d06b2 0x117c203850b0bf2))) (q (q (w 0x1a043b286790d2e 0x15642a488510972 0x5f405e821902d6 0x5dc39187350752) (w 0x14b4152407987ce 0xd64158844f0117 0x57c0e3807904ba 0xf242a3852680f3)) (q (w 0x1b406f82828173 0x199410080b90b62 0x5ac12e83590562 0x226c08783a9017a) (w 0x1b60be815f094a 0x6e4207832511a1 0x76c2cf81ff0c6e 0x17cc3ad87650456)))) (q (q (q (w 0x158c03e82df05c2 0x1b42ac88330002 0x1a043428697127e 0x1d5c3f58733021e) (w 0xf6c0af83e700f2 0x71c07683af017e 0x1440be82190756 0x1b6037839904c2)) (q (w 0x98430c8a0d0195 0x1b6036806f0762 0xf3a003c00707e9 0x1b44fc406f82d6) (w 0x4840d781ea80f3 0x220c03080168173 0x5ac02781210122 0x1bc03e83a90052))) (q (q (w 0xc0446881b903fe 0x1a1449f807d072a 0xf9c2ac806d00de 0x13e000826100f2) (w 0xdc13f84490241 0x5ac03c83a9009e 0x984036806f0052 0x1b4130806f047e)) (q (w 0x1be0ec817c809f 0x14bc34140cb84c2 0x4844d6878a81c7 0x138c0b284e506aa) (w 0x17e413480e309da 0x32c014816b0972 0x1a0434b83a90906 0x14bc02783e700a2)))))) (q (q (q (q (q (w 0xd6413080790ab2 0x3da071c07904c2 0x5d423b8519041a 0x156429784a50d0e) (w 0xeac1f3835901c6 0xe22071c26100f2 0x83428c85330a62 0xc0418182ef00e6)) (q (w 0x20a423b84f1133e 0x1234342893f0972 0xc7c1dd83f681e7 0xd541798121135a) (w 0x5ac271816509ca 0x46e10c83a90052 0x11dc19e80f309a9 0x103c13e863481e7))) (q (q (w 0xe8435f856507ca 0x142c3f582e1073a 0x5d408d84ed1342 0x120c07684b901e6) (w 0x1a5c33c8559038e 0x1294343866b0d02 0xeac071816307ce 0x98402780cb00f2)) (q (w 0x3540a840e380a2 0xc7c198809481e7 0x1b40b5811b87fa 0x32c079812100b6) (w 0x38c4dd8029009e 0x2520aec2610432 0x3be02d809581de 0x13b441983810a15)))) (q (q (q (w 0x1cf41be843710e2 0xf24212819b002e 0x1a2431e81c7077a 0x26741ac86810cf2) (w 0x23401a80370586 0x52c02680f90446 0x57406080ef0286 0x8640b1812100b6)) (q (w 0x26ec036802902d6 0x38c079805104c2 0x5ac236804f0196 0x7942b9403580da) (w 0x1cc21e82690e3a 0xa432680c101be 0xfe42ea88b8809b 0x13406a80b71106))) (q (q (w 0x1360be82190752 0xfe400b80b114b9 0x13e06a80b71106 0xa4026868b0172) (w 0xeac0be82190752 0x1b401a816b08e6 0x2e201ac05104c2 0x13610c83a902d6)) (q (w 0x1244039c2230121 0x5ac077408d80b6 0x13402d808d0236 0xa401a80f30242) (w 0x5f410c83a900a2 0x9840b5806d08e6 0x5ac2ea804e806b 0x1122026c0b701aa))))) (q (q (q (q (w 0x8640ea83fd0072 0x984014816b009a 0xe613089bb01aa 0x1b40b580730285) (w 0xe4090805b00a2 0x1e410c83a90052 0x5ac04a404d84c2 0xe4090805b00da)) (q (w 0xea402682190052 0x242046c26100f2 0xbdc00881f712f6 0x2341fe8313002e) (w 0x16c01a806d02d6 0x86401480390242 0xea402680bd0176 0x212201ac26100f2))) (q (q (w 0x48402d803500e6 0x5ac03c83a90432 0x1b413080510052 0xa6130806f0072) (w 0xa201ac30d002d 0xf9415140398992 0x159c4c883cb073e 0x10dc08a898f0afe)) (q (w 0x129445783670562 0x5d2026c6810bfa 0x66a028c45b04c2 0xe12036c5bf14fa) (w 0x1a043248785109a 0xa6c1c285be80df 0xb442d28629086a 0x1dcc1d18689080e)))) (q (q (q (w 0x1443fe87630fa6 0x1ce03482c880a3 0x1e609982f50111 0x1574297812b0a15) (w 0x100420386810cf2 0x127423c408988ba 0x10d40d18a590c5e 0x184c129865905e2)) (q (w 0x146a046c5c90b3e 0x234102825114fa 0x1d8c044856506da 0x1a1c34086970ffa) (w 0x101c2c685ed094a 0x14242b240898802 0x2542998152812b 0x100447b808905a2))) (q (q (w 0x1a0434b87fd0ec6 0x6c00e80b28113 0x2c61588326812b 0x174205bc36d064d) (w 0x2ee0df80b98442 0x1a8205ec8450fb5 0x35644380cb85b6 0xa7c033810b10e1)) (q (w 0x83412a81bf0b9e 0x59a071c58d0bda 0xd3a077c73f10a2 0xe9c35940f38686) (w 0x17f4065861a8237 0x486252889b0d02 0x1fc4099c2b101d1 0x1d5c3f587f70287)))))))) (q (q (q (q (q (q (q (w 0x57609987e28297 0x17203fc07f0e01 0x4cc3ce41638e7a 0x5963cb87470f1a) (w 0x108a0baca1b02dd 0xe120bbc2d10702 0x1eb43db878d08a2 0x5f6344864f109a)) (q (w 0x205c0e582e703d9 0x169408988050f42 0x23241fc419b8d12 0xed43d141a38f3a) (w 0x16fc0bb877f086e 0x6be34485a502b2 0x71e3d58a490f65 0xa320bec17d0f55))) (q (q (w 0x1e7412b833d03a6 0x1a242d281130f2e 0x75651b8522839b 0x1e8440f82b1125d) (w 0x7ae3cb85c283b3 0x1c2451b822f12d9 0x3040ce41f78d86 0x86651b86c48403)) (q (w 0x261406781dd0635 0x1f4c3c887850f6a 0x1f343a787a71056 0x231c3ec4223829a) (w 0x8ae3d387d70f22 0x181408a820503dd 0x10041d1817d11ee 0x1edc3c688690f56)))) (q (q (q (w 0x1eb43a5890f0f4e 0x97e1738596847f 0x1e1413fc2ad007e 0x8342f9869d0f6a) (w 0x43c402876b0f42 0x1bc20381ca8507 0xf641f6804880df 0x61c1fc8801009e)) (q (w 0x157454a86068093 0x273409589a10916 0xc041de84f3104e 0x1a406083fd07f2) (w 0x100431486790d0e 0x1ed43c282d1080e 0x1dcc3448681094a 0x72e14185750746))) (q (q (w 0x72c344863d035d 0x12436441af821e 0x1bb4155896f0182 0x83413983b303e2) (w 0x6bc3eb87910bee 0x152411f810f029a 0x72e033831a835f 0x7c414cc0cf0f6a)) (q (w 0x16f43ab87eb041a 0x43c0d787cb0f2a 0x1220d7c549047e 0x1b2c06081f18556) (w 0x22d430288f703ce 0x1dcc10682710c06 0x1f9c3ed87930b1a 0x15240d787c90f52))))) (q (q (q (q (w 0x22dc3df41af829a 0x16943628a370a46 0xc6a11fc78d0d12 0xa8e36186bd0d9e) (w 0x148c15fc0d703ed 0x19c03482a3146e 0x16343da87850c06 0xb0e0d78549047e)) (q (w 0x9cc4b78a0d0dd9 0xb0c3eb87910766 0x6bc2a4823f021e 0x206c51b86ca847f) (w 0x15243c98271110e 0x1ea43f3858d0bda 0x1b2a0d7c1af047e 0x59c3d5423f916e))) (q (q (w 0x6ba161c7b710d2 0x1e120d7c03902be 0x268c131406f80de 0x100411481ee85bb) (w 0x1dcc0be88f70c0a 0x1e343db874b0f5a 0x21a43d583a3022a 0x1dac100819a85bf)) (q (w 0x73441680508337 0x6741fc840d077a 0x153c1f1819b08a2 0x1a4087877306ce) (w 0x19243c280c10f6a 0x146344863d0d02 0x1e5447b82e70485 0x1443ab87eb0b7a)))) (q (q (q (w 0x1e1425280670cd6 0x6bc2a482df0f6a 0x18f407987d280a3 0x6410080cd07de) (w 0x1ed43c283670d12 0x10043d3874f0f9a 0x1e442fb8167080e 0x14441587d70f96)) (q (w 0x1460d78549029a 0xff452583010d1d 0x100406082b1055e 0x13d447b8629080e) (w 0x1ea4344877305a2 0x1e4c17d80f384e2 0x1443e487e70fb6 0x33c05c40518a92))) (q (q (w 0x74c2cc860502de 0x21a43d98a39067a 0x180c3d687b70f1a 0x163443681130bda) (w 0x2e6252866b081a 0xf120cdc1d50f39 0xf7c0cec2390c62 0xcf441688f903a6)) (q (w 0x1e1403482a30336 0x103405c810f0f6a 0x18f42c6886d0226 0x2e6252866b0d12) (w 0x1e4c138823f03cd 0x1634301814d0fce 0x1b220cdc0510a92 0x66c05c88eb146e)))))) (q (q (q (q (q (w 0x53402880a30a92 0xe40af81af0932 0x2e602b847080a3 0x66e1cd844308cd) (w 0x9d42cf82ff06bd 0x111c07e41af8336 0x7363dc870b0576 0x20e04182210bb1)) (q (w 0x174451788f102dd 0xf4c3b0874883cf 0x10ba11fca6d07f2 0x289a013c761004e) (w 0x146c12881e7013a 0x26842ae808d0452 0x19e42f686870256 0xb4447b84070802))) (q (q (w 0xb0c340858d094a 0xe8c3db874b0f5a 0x1524434878d0f56 0x14420984990aea) (w 0x167a046c7a7099a 0x101c2fe82d70782 0x1ee43b9868105a2 0x1edc3d583a3011a)) (q (w 0x2363d6874b0f4e 0x32c51682ad11ed 0x163425285a70d0e 0x20143b587a1041a) (w 0x14443a385c0813b 0x1a418585c30c2a 0x90419a868f00ce 0x157447b896d055a)))) (q (q (q (w 0x4ac4d0848b0ac2 0x10042fe86790c52 0xb443408689080e 0x152404e83a30ee6) (w 0x14426684130932 0x9a0f3c575011a 0x1c3c53681fb014a 0x221c48481b90182)) (q (w 0x8342f185f10c5e 0x1a1c4958a58814b 0x18b423c816f0bca 0xab42cb85c70b9a) (w 0x2942fe8a390556 0x17dc10681670802 0x1f5c00082d30f22 0x12640f387cd0e9e))) (q (q (w 0x23402884cd0826 0x1e84090881e814b 0xd8c3d141e7900a 0x9c42af87970e8e) (w 0x8a6156817483f7 0x23dc106876f1012 0x17b40fd807b0c36 0x10042fe86790d46)) (q (w 0x1dcc340858d080e 0x133424c854903ce 0x1e42121c0a5011a 0x1f6400082d30242) (w 0x133405282430f9a 0x8a451c40a5811a 0x1e542de820d0487 0x17f42f6854904eb))))) (q (q (q (q (w 0x1fac3fa86810b1a 0x126404680a50eae 0x41698172811b 0x23604680a580a2) (w 0x5ce03380690635 0xd1416742a38bfe 0x14404683570002 0x2742ba81e6811b)) (q (w 0x9644bb409d8f6e 0x10b4012804b06ba 0x9623587e5085e 0x3e0a6800f0d89) (w 0x6a409684271285 0x11bc0938025001e 0xf6c02b400f829a 0x18c4236847914b2))) (q (q (w 0x167c36281270cb2 0x14bc14782b90576 0x3c3dc868511ee 0x104c3d6874b10d2) (w 0x152404e8051011a 0x8ba007c499099a 0xabc07888f7146e 0xabc25f404b8e12)) (q (w 0x79e02583b304e6 0x35c0c4827302f5 0x9423780f903ce 0x170c033885c804b) (w 0x1a243ad82770b4a 0x3fc1d9879700f6 0x1a6a0f3c0e70576 0xff418e83f907a6)))) (q (q (q (w 0x1d84138843d0182 0x23426681e701ae 0x4843ec41e780a2 0x940f387cd0f22) (w 0x274028808d001e 0x3e24c84cd0a92 0x292012c20f0221 0xd14360400f801e)) (q (w 0xd5c1c782cf0762 0x3e028808d001e 0x236083806901c5 0x1eaa007c039001d) (w 0x1e8a04ec7a705aa 0x3fc49781d901fa 0x163447b85a71482 0x1c3c0468708814b))) (q (q (w 0x23742df85ff139a 0xff41fa80c1077a 0x1a1414786890b4a 0x10b43b681a4811b) (w 0x83448440e3823e 0x47e3db87a10e3e 0x7340528a3904b5 0x47c34085fd0576)) (q (w 0x191a052c58d0b4e 0xff41e9831301c6 0xa8c06084fb07f2 0x1edc3d08001023e) (w 0x11f4402876b0fae 0xbc20d2c58d0b4e 0x16c1b041cd888a 0x4741b28147085e))))))) (q (q (q (q (q (q (w 0x7343858241030e 0x1b14155836d09f6 0x19f451c83e30002 0x1e34487809d08a2) (w 0x1eb43a587a70f56 0x19242fe847d0826 0x122c1c4405b8d02 0x13f400889a1044a)) (q (w 0x5c3a281c109da 0xef41e381ff139a 0x6a4217842900a6 0xe1c347833700ca) (w 0x2341808313104e 0x18a433c8499029a 0xe8c342828f0d12 0x1a04324854f07c6))) (q (q (w 0x176c34740538ee6 0x4d4120408d86de 0xf8c209857500a6 0xda43b986490a9e) (w 0x902029c6810cf2 0x2940fd81350c36 0x4046836900a6 0x11442a7877307c6)) (q (w 0x17f423e80510826 0x1a0435186790c92 0x14e00786890c52 0x1e444f9820d0451) (w 0x14c3e6874f0bee 0x14e24c86850b42 0x14c3ab87eb04e9 0x17f42d081a500b6)))) (q (q (q (w 0x12642a486810d0a 0x14e01c800f00a2 0x6da02dc3db06b5 0x14e029800f08fa) (w 0x3fc15781bd12d9 0x21fa046c6810bfa 0x1f5c15180a58182 0x1dac402805300a2)) (q (w 0x1e843db814d0ab2 0x121a0a3c15f0a92 0xf5c0bf819f0342 0x33c0ad417f87a2) (w 0x5fe0bf83b882b7 0x534161885f151a 0x1524029800f00a2 0x69605284f4833f))) (q (q (w 0x67c14581b784e2 0x15240a3805300a2 0x88423a8340828f 0x19ac15685c90156) (w 0x129447b80cf019a 0x1f2c3ca85bd0546 0x1fc43d587570fd6 0x14c0078051028e)) (q (w 0x14e0af80390a92 0x1ce2ff80730b7d 0x1cc06780cd0471 0x28dc04686c2828f) (w 0x23dc434822f1482 0x1e9a0cfc54900a6 0x17fc2df874b004a 0x9609a843d0c0a))))) (q (q (q (q (w 0x1b1423589e301d5 0x3c0cf82ab0b12 0x1ae2075c05100a6 0x1c5415181c183aa) (w 0x25bc157804b0e06 0x14c2a4819f01d6 0x8bc29180248097 0x11bc02580d70312)) (q (w 0x152402980510826 0x47c51c891a8097 0x15c00a40eb8576 0xc4c1e383d301c6) (w 0x13ec1fe846d07f2 0x9406085230312 0x35c05082710002 0x169c025817101d6))) (q (q (w 0x11f4340858d0bfa 0x14c00780510826 0x72436240158a92 0x13d2025c053004b) (w 0x7dc0468a410382 0x3c202bc6810bfa 0x6941178a3705b6 0x1bd4025805701ae)) (q (w 0x14400a854900a6 0xc10a404b801e 0x17342ee816f037e 0x1ee449383c10b2e) (w 0x1d2c3db878d10d2 0x168400a84990f5a 0x152434085fd0d0a 0x26c18740038096)))) (q (q (q (w 0x1e5c3a38057844e 0x3fc04689090cda 0x169415d88f71482 0x3ae2c685a70d12) (w 0x3ac06b81b70141 0x14400a804b0006 0xe2a48053001e 0x28200ac07d0261)) (q (w 0x57c001404b84e2 0x1eaa001c05313ee 0x1463d487a70596 0xe32029c4610fb5) (w 0x1c54037407d855e 0x2344b781950e22 0x4f408f892f130a 0x17f4122810100a2))) (q (q (w 0x169c344863d0d02 0xaf430240518b1a 0x1edc434817d1472 0x1ea43d6874b0f4e) (w 0x4d434085fd048a 0x88c3e4405180a2 0x94c178818e8143 0x3ae15b85c90b3e)) (q (w 0x10ba078ca030001 0x3e4281410181f2 0x100429981ee823f 0x21a41618a3914f2) (w 0x1a5c2a481318f1a 0x1eac3d486810bfa 0xc3d6874b0f6e 0x15243d041358aea)))))) (q (q (q (q (q (w 0x10041d1823a827b 0x1e5c373854f08a2 0x4f42a4879b0f22 0x1a0433c86490aea) (w 0xa0c3f3417d8006 0xbac1b48596831f 0x26120cfc14d1056 0x7c0cf81591416)) (q (w 0x13d415681b90326 0x63c1388a3910fa 0x5f4122820d0002 0x169434086790bfa) (w 0x5f634285a10d12 0xbf44c285330b85 0x44c00082d30f2a 0x2f43f587f50f96))) (q (q (w 0x1a0434b817d0fb6 0x44e00186890b4a 0x3340bec03f0105 0x642a487a1130a) (w 0x1f9c41b810f0f6a 0x1a242d2814d0ed6 0x144c0d589a6833f 0x109434e84330a2a)) (q (w 0x1a5c020803f01a6 0x24fc344863d0d02 0x18241a340d38d0a 0xd3c03581d30b56) (w 0xd9c00c80d3034b 0x262425c87b50f0a 0x1e6c3cb87470f26 0x1f742cb40d38006)))) (q (q (q (w 0x3c20dbc10f05d6 0x6dc0ac898500ca 0xab40dc8193003e 0x9c451c887d09ea) (w 0x67c2a480d3041a 0x1a242d286810bfa 0x7e1bf86850b42 0xbf44c28533040d)) (q (w 0x1fd43da85490f2a 0x7c3ed80bd0fd6 0xc34086970226 0x56200fc135099a) (w 0x165c17382eb00ce 0x32c06788f7055a 0x1f5c2a487a10546 0x16943db876b100a))) (q (q (w 0x34e2c685a70d12 0x4040ed89850279 0x1edc069835709d6 0x8ea069c4cd0906) (w 0x3c633c8401080e 0x1eb4340809d0ee6 0x13342ba87a70746 0xc3d8801f01a6)) (q (w 0x1b141cc89c0826b 0x13b434086790a16 0x4d40a7835709c6 0x34c24187b10972) (w 0x272a09ac003003e 0x28e443e80cf055a 0x1d7c3cd820d0546 0x1a042fe87d10ff2))))) (q (q (q (q (w 0x8ea0cfc6850b42 0x1dcc2a784510802 0x8ea0dfc3690746 0x1004203815306b6) (w 0x17dc51c8167055a 0x20a40df87cd0f22 0x15d42a4819f0972 0x17f400f80d3099a)) (q (w 0x24fc34086790c92 0x70600181350d0a 0x26140e4c0f90c45 0xe641c741d58f36) (w 0x75425c81d98a16 0x13ac27681db0a92 0x19e40e0835709c6 0x34c24181350d02))) (q (q (w 0x142a09ac003003e 0x162c2cf84ed0692 0x14b429985310556 0xb4c3ca82fd1472) (w 0x1fac3ab87cb0002 0x7c06987ef0972 0x1a0434b86790bfa 0x7620e0c003026a)) (q (w 0x7041ab84e309da 0x1fbc34084b90cf2 0xc24180d3026a 0x63c3db401f803e) (w 0x15d4028878c81a7 0xb9c0394051803e 0xc1c12b8263016a 0x64c1a0849f0c1a)))) (q (q (q (w 0x16b420084b908ee 0xda43b9854f033e 0x34c22880510226 0x19e432485490142) (w 0x19ac342893f0d02 0x146001801f094a 0x1d2c3db81310f51 0x1a0434b85fd0f5a)) (q (w 0x34e0ee834e8143 0x1ed406780cd130a 0x205c41b87a1021e 0x16940a6876b0fce) (w 0x74c1a741138d12 0x182c1cb803b066e 0xc04098c06506fe 0x23bc11e899f012a))) (q (q (w 0x1e743cd87470f26 0x44c342893f029a 0xdfc2a485750142 0x256001801f00a2) (w 0x6dc4c280d302b1 0x64c06780cd0112 0x21f41288167055a 0x25410682711472)) (q (w 0xdfc2a480a10226 0x1a042fe857500a2 0x1a142d086890b4a 0x95a028c003003e) (w 0x18340e9828d077e 0x24d41a0882d0606 0x1a2431e87cb00a6 0x1fac3ab87f10fb6))))))))) (q (q (q (q (q (q (q (q (w 0x16b418080230262 0x1fd43f7899f0f6a 0x2f43f887ab0eae 0x24fc02886d70fb6) (w 0x7c252866b0d0a 0x3ac12040518006 0x11443068a390802 0x1e9c04e878d121e)) (q (w 0x1d2c3db87b31232 0x1a0432485fd0f5a 0x11340a3864480a7 0xf8c04683410c1a) (w 0x26ac3d084770a9e 0x1dac40888170fae 0x2d204ac6810c92 0x267c1a0860d0046))) (q (q (w 0x23bc2d684510a9e 0x19243ce87910f2e 0x12e4414866b0d02 0x31a04ec685127e) (w 0x59c060808908ee 0x83413882510113 0x2540cf84b9013a 0x16842ba854900a6)) (q (w 0x19ac342828f127e 0x104c001801f094a 0x244c184405380a2 0x29e420380230466) (w 0xb0c33485ad1472 0x1ec448c878d10d2 0x1eb43a587b70f66 0x24fc34086970bfa)))) (q (q (q (w 0xd2c50040958d0a 0x147429683bd0852 0x1e8423b820d0a32 0x1a141478811102e) (w 0x8341388242813b 0x17f43fc875f0f36 0x28634285a10d02 0xf6c203860d05c9)) (q (w 0xe6405f86b305a2 0x1f5400040b586fe 0x267c1808023016a 0x1e5c36188ef0b5a) (w 0x284252866b0f3a 0x2d60018685127e 0x834138808909e9 0x27405084b9016a))) (q (q (w 0x14c1bf8549012a 0x7c342828f127e 0x1952029c0510006 0x47c4cf85bf0602) (w 0x1fc43d587f50fde 0x19ac02880530dae 0x1a14252893f051e 0xa7200fc003003e)) (q (w 0x15243d18a3904fe 0x20243b78a7f0f0a 0x17f40a687e9152e 0x169c34485a50d02) (w 0x2143a640518b1a 0x1592029c009010e 0x1a8c200840706c6 0x1a0439386790d2e))))) (q (q (q (q (w 0x1ee43d884b90a5e 0x2263d6874b0f6e 0x53c00480850d35 0x6fc3ec805113b6) (w 0x207c34086490cf2 0x22426684831026 0x2014090813c80a3 0x1f740908792812b)) (q (w 0x1d1c2038362813b 0x10fc13887270f2e 0x23dc05086790d46 0x14bc15886810512) (w 0x22402880950a92 0x146266801f0006 0x40b482d30f29 0x1fdc29784b90562))) (q (q (w 0x1443d587f50fde 0x25ca028c01f0006 0x9c4302851d0182 0xc042a487a3041a) (w 0x207c40c8477133e 0x1a14147893f1026 0x2d64cd82d6812b 0x23b405ec4d709de)) (q (w 0x20143b58811102e 0x34e34086a30cf2 0x15f42a287630231 0xac4069852f0782) (w 0x1a042fe86a3012a 0x14400f80030112 0x18341ef83888113 0x19ac07e83c10356)))) (q (q (q (w 0x15e42fe8697127e 0x1a0434284a50562 0x1fd43f787f70a5e 0x1fc43d587570fd6) (w 0x7c02880890dae 0x10b43f3401f8006 0x82418780f9021e 0x15e428c83bd0422)) (q (w 0x1a14147876b100a 0x22616987a080a3 0x1edc40280cb0279 0x256266858d0b4e) (w 0x1c1436c88b70e3d 0x1a042fe87b7012a 0x640208220812b 0xa442df81591246))) (q (q (w 0x1a4c1f082110526 0x1694156859f0b92 0x106342828f0d12 0x40c19b81010fcd) (w 0x144c1f4830f1306 0x1bf41f082e30422 0x1b642cf8a370d26 0x201402080510462)) (q (w 0x18f434085fd0ed6 0x11dc342828f0d12 0x14402088f680a3 0x19ac04a881708ee) (w 0x1dac40887b7094a 0x14600f8003100a 0x29e204ac523110d 0x1a5c15582db1256)))))) (q (q (q (q (q (w 0x4ba069c0030d02 0x34c075c8f70432 0x24dc2c340d3803e 0x40645b86d281fb) (w 0x1a0434b8a330e32 0x118a081c2af0556 0xb6c0814113941a 0x1f4103885c8207)) (q (w 0x26ba08cc6890b4a 0x1bcc35b8119116e 0x20a08fc27904ee 0x65401f80190422) (w 0x1f4336885d1212 0x16342d386890b4a 0x23dc08f81130107 0xc02884cd0206))) (q (q (w 0x1b4a081c0d3003e 0x8c33b411f946e 0x16b423b85c1093e 0x1c0c38a80238972) (w 0x162a098c8cb0e36 0x17e4296846b1316 0x25409881010972 0x168434086970cf2)) (q (w 0xabc1558685127e 0xabc08982db055a 0x1b8401186f6812b 0x1fe2011c6f90de6) (w 0x7fc18781b90b5a 0x76c03282110002 0x21744848083032a 0x169423180ff00fa)))) (q (q (q (w 0x169c342893f0d12 0x283447b82770b1a 0x28e413b82790046 0x34c081809511ee) (w 0x1a042fe8051003e 0x8e0018685127e 0xaec03ec8b70db5 0x28e42a487a2812b)) (q (w 0x17f4028801f012a 0x222011c0230d02 0x440284cd0242 0xc8c24f40518f6e) (w 0x183429a82630976 0x11dc19488e709ae 0x19bc028881709de 0xac434685a310b2))) (q (q (w 0x20143b588110f6e 0x240c0dc826680a3 0xfe418083bd11a2 0x21a409780df05de) (w 0x24fc147856504d2 0x1a0434284b90d2e 0x35a044c52f0f62 0x15d404180e70a92)) (q (w 0x14415888f704e2 0x1a04351857d09de 0x14404482b10a5e 0x7e0118003003e) (w 0x17cc04d8209061d 0xa6c2a740238b7e 0x8cc0f740518746 0x1e344348a3914f2))))) (q (q (q (q (w 0x1eb413684010a92 0x1ea43d887b70e96 0x7c34086970bfa 0xaac07e40898006) (w 0x2243d580eb012b 0x1edc3d886810d2e 0x6da044ca970006 0x28e427a82ad019e)) (q (w 0x17f4087875304e2 0x15244c440d38d02 0x34e08787e701a6 0x22205cc18b0171) (w 0x7c43b408981a6 0x1b12044c08901f2 0x8cc54340d3916e 0x21a447b86bf14f2))) (q (q (w 0x7c34086970a92 0x1ec43db874b0f5a 0x230400b40df8006 0x1ab436c40e7817e) (w 0x3041fe830d002e 0x191c057801281d7 0x39c02a803b0b66 0x1943b582d9069e)) (q (w 0x1b640c387d70eea 0x72c3eb80eb0902 0x19438f86fd0eea 0x172c06080cd019e) (w 0x1e842df87b5011a 0x1dac40f87e70a92 0x22400f8003100a 0x47c37b401381be)))) (q (q (q (w 0x25243c840af8fde 0x1f82075c7930f3a 0xda43af879b00de 0x1a0433c8649037e) (w 0x100420382dc80df 0x1d3c136836711ee 0x1f443e485f70f9a 0xafc3ca406f80de)) (q (w 0x1a5c04a80ae81fb 0x17f451c85bf0192 0x1a042fe80fd0d02 0x20b41d180f2812b) (w 0xc6a079c6890c7a 0x1f243e6874f0686 0x1da41de80eb01e6 0x64060863d02a2))) (q (q (w 0x16fc34485a502b2 0x25403784cd0902 0x4c00f80030a92 0x39a037c08901be) (w 0x1b4c04ac6ad0a1a 0x26540d940eb8182 0xc34075899f08ea 0x1a1449f83fd0602)) (q (w 0x1a242d2815900ca 0xba075c5bf0182 0xaac1b98375030e 0x2fc02a87190dee) (w 0x1b4c04680c91472 0x1a042fe814d0f36 0xec1a18754805f 0x195c2d5847b00d6))))))) (q (q (q (q (q (q (w 0x94c13e83bd07aa 0x9b4200840707f2 0xd94017899f0912 0xc441fe80170602) (w 0x1a2431e837f05b2 0x640328685127e 0x3ac24080990182 0x1bc06f8013003e)) (q (w 0x1a242d281590b7e 0xbe04480030a92 0x16fc3cd80c9015d 0x1e54038846a8077) (w 0xd3c01f869c80d7 0x234403580cd049a 0x3041bf83fd0602 0x56425c88290032))) (q (q (w 0x24fc2df86890b4a 0x1524017803b0d0a 0x22400f800300de 0x1f62009c01301be) (w 0x1ed43b788090396 0xdc00b402f8fd2 0x2fc048809300c2 0x1b6c2868187005e)) (q (w 0x23406487210dfe 0x6406085490f46 0x1fa43da85bf00ca 0x37c044801f0026) (w 0x2242df801f014a 0x1b0c43080be8027 0x6f447b402f811e 0x1f9c08785490f42)))) (q (q (q (w 0xde00987b70562 0x249c2e481bb0551 0x1eb43a587b10f52 0xf044c488c704e2) (w 0x1e32030c6810bfa 0xf043d6874b04be 0x1ae00986810bfa 0xac446381eb0eb5)) (q (w 0xf04266806700d6 0x5642df86810bfa 0x169400f803700c2 0x4c00185490d12) (w 0x1c408a87aa80d7 0x5c1a683930732 0xff418687a90a1a 0xfc068406f8182))) (q (q (w 0x1d6c13c87470136 0xac430d88c70be6 0x64035822b00de 0x1842df815900ca) (w 0x1a0434485fd0b4a 0x4c2ba80030a92 0x172201bc037003e 0x10ec0ce40618552)) (q (w 0xcf447c81d3084a 0x56400c863d00ce 0x1ae2df86890b4a 0x42412f859904a1) (w 0x10dc036406f821a 0x624038846c8113 0x8ac37480890f56 0x16fc03580c10192))))) (q (q (q (q (w 0xf0451c82bb00de 0x1edc3d4878d10d2 0x1a142d087ad0e96 0x15d434085fd02e2) (w 0x7c2a480370026 0x262408788da806f 0xd3c197879280d7 0x65c04d803f0032)) (q (w 0x17cc3ad8159037a 0x8bc076806b0b7e 0x169401b82b10c36 0x4c34085fd0d12) (w 0x12342be40138a92 0x27c0884037891e 0x4a035c6050bfe 0x16fc07c801f10ee))) (q (q (w 0x4e009801f014a 0x3041fe850d0069 0xb4200fca9702ae 0x1be340877301e2) (w 0x43c3658a370ddd 0xbb41b5823a80e3 0x4e01c8012811f 0x15bc134802d0b0d)) (q (w 0x2074031402d8026 0xce427b84a709ca 0xb42a98551002e 0xb600984c50986) (w 0x23dc048c2ab0439 0x15cc400801704d2 0x4c016856b0aa2 0x1b2c27986c8805b)))) (q (q (q (w 0xc6c36140938daa 0x229c033806905a6 0x1b3c35e833d021e 0x1b5436286cb0d92) (w 0xb63cf802d0d82 0x1b34016879f107d 0x1c3c0f886ec805b 0x2342e585b10182)) (q (w 0x1e9c41580998f0a 0x26e17d814d0746 0xb404d854904c9 0x1e5414c82a28137) (w 0x1f2c3ed8549013f 0x26c3d587570fd6 0x1f2c04f87da8137 0x27e3d587570fd6))) (q (q (w 0x30406480490dd1 0x235414d81570582 0x1a2416885a50c52 0x1d2c3d4878d121e) (w 0x1132057c14d0f5a 0x55406fc645066a 0xb44151814707c6 0x43c3a987dd0d66)) (q (w 0x3ae1c589890216 0x1e7449681e300c5 0x273441681ff0396 0xff427683bd0956) (w 0x1a4060850b07f2 0x19e431e828f00ca 0x1a2434287b50f0a 0x3b626284b70d02)))))) (q (q (q (q (q (w 0x3c61b486810cf1 0x12440d40ed81da 0xa8c38882ab0182 0x1d4c3c9808d0b62) (w 0x2bc07580f101da 0x15242ba814d098a 0x23dc048847c81db 0x2462a480af12b6)) (q (w 0x3441fc80970df5 0x27340e581610182 0xfe40338069077a 0x169414780c102b2) (w 0x1a2434286b30b7e 0xd9404880eb01e2 0x15ac1348551002e 0x20042ba80ed0ae6))) (q (q (w 0x4c016809b0a92 0x20ac04c87908123 0x53404887c90f4e 0x27c000802d0a92) (w 0x834332402d8a92 0xe8c2d387a70fb2 0x24613282fb0b1a 0x2663d481150f71)) (q (w 0x1e8c54b82990b7d 0x108204dc7e90ede 0x30432483f9112e 0x43c21b8a0908ce) (w 0x33c13581b6815f 0x1e4c2d882a311ee 0x26c15880af0ea6 0x1f6204dc09901e2)))) (q (q (q (w 0x26404d87c9015e 0xb42a4809f0122 0xcac51e86948123 0x26e304827d064a) (w 0xe8c3ec814500b9 0xf2c03040af8c3a 0x1a6034815a80c3 0x1840e3820108a5)) (q (w 0x21b444b88af00d2 0x194c324864b0c06 0x1e9c3c6843708ce 0x1863d6874b0f72) (w 0xff41de830101e9 0x304100881907f2 0x1f6408a814d0f0a 0x3640578061022a))) (q (q (w 0x1f743a982a280c3 0x8040ae40af8f52 0x1d4c009855b015e 0x1fa43d487930fba) (w 0x24406c80610f92 0x50a030c5490026 0x1f6c3fb87850402 0x1843d587570fd6)) (q (w 0x4c2ad809101b2 0x10623b804080c3 0x239c30d84b711e5 0x93a057c2b10cfe) (w 0x83411a829d140e 0x2243d188090002 0x16843da810f00ca 0x3462c685a70d0a))))) (q (q (q (q (w 0xccc12e83211171 0x16fc06080c907f2 0x21342a783e30132 0x1e34487861d00a2) (w 0x1eb43a587a90f4e 0x169434086490ab6 0x181a028c6890c52 0xe0c4e680970642)) (q (w 0xc041de83d91172 0x3c412e83fd07f2 0x18a40bb84330746 0x1a1414786890c7a) (w 0x4c26680d1021e 0x1e143da80190182 0xab401f8296812f 0x1e444978985019a))) (q (q (w 0x6404b87cd0e9e 0x169c3c287b5021e 0x3ac0ac403f8b1a 0x1f243c980690396) (w 0x2743a987dd05f6 0xfc04bc6890b4a 0x1524030801300a2 0x2243ec403f899a)) (q (w 0x45406c87b8813b 0x72a068c7a90c3a 0x643d188090ede 0x43c3c287b5009a) (w 0x43c06c804d813a 0x72c204409d81a2 0xa8c06786290182 0xbec3e487930d12)))) (q (q (q (w 0x34404e87530fba 0xfe2a48013007e 0x68c20680f10395 0x6406086890c7a) (w 0x24ba04ec7b50f0a 0x1d3c3c887d30082 0x22404e87d10f9a 0x16342d3855b021e)) (q (w 0xccc25d80c68083 0x11dc1f1860d0182 0xb4410682a30192 0x1f243c980970d66) (w 0x1f843a987dd05f6 0xa3c33580510082 0x156c34284a5127e 0xfc2a480610026))) (q (q (w 0x1204072804c8083 0x1fa2026c0d1021e 0x1f743f1813301ca 0x104068804d0ea6) (w 0x4c2ad803f0902 0x152404f854900c2 0x162427e88fc807f 0x7942b5404190aa)) (q (w 0x14603585be809b 0x1863fe81211031 0x3040dc83bd0d51 0xc4c54484b307ea) (w 0xb0429c406b8986 0x24e427c856f03ae 0x22600b802b0aa2 0x1d340fe803300c5)))))))) (q (q (q (q (q (w 0x272409681410276 0x7a449684e70b52 0x13dc1a8895f043a 0x11d423e806b0112) (w 0x22627480888067 0x10bc1e983530e99 0x9ac0b74097885a 0xa7c2cb85cf040a)) (q (w 0x16fc03380cd05ce 0x11c04b80f902b2 0xcc27d86270112 0x16942d0800100d2) (w 0x1e3434486850d8a 0x15243d6874b0f4e 0x4c24c814d007e 0x15bc09f85388067))) (q (q (w 0x1f941e383f109f2 0x5c01585511272 0x19e27486270057 0x167c2e082ff1499) (w 0x86c41785b70412 0x71442d409781fe 0x277c2dc809d8342 0x20c384823f0ec2)) (q (w 0x20e449847d099a 0xaac16282370045 0x121402384fd0b12 0x20c033895b0c4e) (w 0x1e5c3a380011126 0xef414040838026 0x11d428c851d0a5a 0x72c1648158813f)))) (q (q (q (w 0x39634485a500d2 0x18b400283c31399 0x1134320864501ca 0x3c43b9854f07c6) (w 0x104c313804706ca 0x23434086490aea 0x1a14147820d013e 0x11c1628040800b)) (q (w 0x1064ad862711fa 0x402085531265 0x27c03380050e1e 0xa3c041808d041a) (w 0xfc2a480330d0a 0x126c52c40058026 0x4ac34786311342 0x1c1415682410b3e))) (q (q (w 0xc84134852d11ee 0x121400b84c703ae 0x104c26688a909d2 0x19e42fe84830aea) (w 0x1a1414786890c52 0x9743a387970f36 0x1a04324854f1126 0xa941de8a2a8067)) (q (w 0x1ca041c99d0083 0xc8413183330186 0x23bc30683410106 0x41f180330f3a) (w 0x1e343a386e70a9e 0x19242ad87910f2e 0xce342828f0d02 0x1ba40e680c900a1))))) (q (q (w 0x131c134828711ee 0x22a427483210b0a 0x1d2c3d684130112 0x1a04324854f1126) (w 0x3ec0b640518026 0xc8413182410666 0x1ecc48c860d0106 0x153c00083e300a2)) (q (w 0x1d2c3d3890f00d2 0x15d4209855b0f5a 0x1a242d286810c92 0x19ac0198685051e) (w 0x15240028483094a 0x28c013007e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,136354945515551),(2,5132021625729469257656019208896543),(3,13893157015),(4,14698537099),(5,1040418382992457758),(6,98967590600871),(7,1117021915707818015),(8,98967590600843),(9,16644522015),(10,8523382166934332498065),(11,14228750536),(15,47525012556335289243958113809715167263),(16,139104932528309),(17,284756434395002848873172688922),(18,123709286727738),(19,8670956116225004118170),(20,1523745),(21,76473745627640325304025274),(22,5132021625729912069624814656290847),(23,71032472508608936751808566),(24,120410080518291),(25,270903672240855039591393941677329424254921473234567199),(26,116562125750471),(27,208915598712892),(28,33),(29,69519949702103948520054810),(31,8265123243002826063903),(32,111834825828845832211685474),(33,1414163272303001611),(35,1139547610627539144),(36,38385880409104717546043189541492367475),(37,9298276034512545062967),(38,1121530463070601422),(39,7379418291746131566737),(40,5132004289128014884537919187714079),(41,71032472508611137990008890),(42,954876934013198478),(43,16616567037981821221848441492389183511),(44,936862535705043083),(45,7858763388694756229154),(46,563003285909757984),(47,7626493056676983223133020365422626),(48,76170960229920369300398112),(49,98967590625448),(51,76473745627646923850342586),(52,10551893424771143294983),(53,9187518990729916203063),(54,414381195644887066),(55,2515318404382648894076136465227808),(56,8302016650325738610712),(59,932325396946477086),(60,9187519000631897063538),(61,1135009372893020214),(62,138553565880444),(63,391236204210930851343440822302),(64,11807033199946923212832),(66,1058466322848276615),(67,1058466322848129171),(69,136904634335349),(70,265742616732360733),(71,7464233779847474707332665858228301),(72,571996006039452366160080928799),(73,8634058124474198917190),(74,8670902042239458984050),(75,89805166255798293937877035857107898468705178172497942),(76,76170370253860637745037344),(77,534985032062155693550524029840168015487052),(78,75264155689188802941829258),(80,69519949787682791498407968),(81,1058472921126355058),(82,14697775127),(83,9150404802557564420126),(85,1017933924792713330),(87,96723252610727823995789344),(88,562982392705581081),(89,517972787932479526),(90,1010270297844447314020462764125),(91,2535548817784198423390265721225241),(92,123709286490257),(93,3763311450115121692678),(94,7464236251496202215465123137732640),(95,116562259992721),(98,9298217483321558556807),(99,916183833466578105988018880562),(101,94904920068321883453857847),(104,616560033622184664767484346400),(105,123707541659706),(106,777520040665467519890929147926),(107,123707273224246),(108,16980582514),(109,116562125267079),(110,65892287042749350055206967),(111,67793143044010040792688822061474480142),(112,8080511673881502826610),(113,120409946300555),(114,1012665178195782736859827011615),(115,954876934147416206),(116,309521281802273096545536852000),(119,74960116142571912452898846),(120,6778789967),(123,442401),(130,563012631691485213),(138,563003285842821152),(140,32040223834343382504955933),(141,53332220125216),(142,707150362641645626),(144,37783175091530654948974624),(145,563013182521401386),(146,5111746643765315411758913308508191),(147,1013412181545558074),(148,4746653355892999837050313785360439),(153,309521281802273096545469743136),(155,2028481148540296019733353320390682),(156,1612398074918617126),(164,15101231311),(165,623992510224960954011648221216),(169,30226724573093378321186850),(172,1288047087694594062),(175,1892559),(177,5111721883150107700325728066469918),(178,579412160151347907671460593696),(185,247611886318976961277103169551),(186,767553655654936990042514931746),(188,1441184320042803225),(189,15100739608),(190,3910903417103307628550),(191,70730240959116493882179698),(194,1013412181545574458),(200,80273610948643),(205,12987070831176561827872),(208,124804368777350),(210,17614116836565684591598752830926700550),(211,95117554827398),(212,8080583733674698309770),(214,9298280535914895179891),(215,7139717695721933848829895180025881),(216,120410617774219),(218,8302016730051875758218),(222,18136064266755552825303066),(225,9150296712870456139806),(228,129207314800667),(229,2028436572725059266782029164961798),(231,1058466322848104562),(235,16712106153),(239,18136064199188913963876374),(240,1058470171944280203),(242,128108541395150),(244,1062978719373975691),(246,960673812940915499691307376719),(247,2515266408180473020036519305838626),(249,1842040973782655010),(250,1058470170803470504),(252,16913375373),(256,129208119345175),(257,66196436693304502038814734),(265,12765561280206480253002),(267,1058472916629209118),(270,139103993176252),(271,14094114963),(278,1135036313881780394),(282,19109802622441665846501988808920391706),(297,1824012830304206920),(302,139104932905173),(304,159),(305,1837523629186318408),(306,927841585306673206),(322,139104932503705),(325,120408737988662),(327,3449203),(336,63140865398124028221031242144504447048),(337,247611886318976961277103169558),(338,136905574105288),(339,4612176956971091918882),(345,18438295717155610491609113),(349,138550948626493),(358,14942425704640249831496),(359,1058466322848497798),(360,53332488618016),(364,13892763783),(373,14351832620417824284678),(394,13490135175),(395,309521281802277600145097261090),(403,32989040082969),(409,36271464338120168576712728),(412,119860996128883),(415,16712007737),(423,2877845207782632013830),(428,1135030262003892257),(429,3689785710090689871906),(436,202316918300751),(438,37782621648672199597858850),(440,777456570030584209828567138310),(469,1008908581716049953),(470,2877885748975572738054),(485,14020966716625668972576),(486,120410819158130),(488,14698569842),(511,1058459725644292241),(523,563003285037121565),(552,12987052816778052313120),(554,927828391167139870),(555,623989487689438322311473397790),(556,94906506713487256041439262),(572,194620672491619),(574,15705333875),(575,129208120270962),(576,15705358563),(577,15436898419),(594,416),(608,1621361843598311496),(611,9335174024061777281193),(612,187),(615,113811668459574),(619,15089999661078417784864),(628,1139539913509396685),(634,2176968032515577339926),(637,127008761045127),(647,16980541613),(655,12214255646),(656,123708950945937),(657,1013393482733314071),(669,1135035763991093344),(671,13724918087124272185396),(675,136905641074802),(676,183),(679,1585320401323024416),(694,8080493645739030790198),(696,136904768422005),(699,450391852064268298),(700,63779392733266),(704,68726725247035),(710,432),(712,130306826453197),(714,1135026962529263709),(715,213311967100962),(719,224856839192610),(720,3449143),(722,3514655),(723,3547451),(728,517946946456313882),(732,14698078355),(735,17594266632214),(737,477436539572674570),(740,222108060123170),(745,911200039874679658851469107230),(747,8634058098081557733406),(752,3187015),(756,8633639236378512916532),(758,3547447),(761,32989308665882),(762,63779392602162),(765,711649014735487006),(767,17594266599438),(770,30790016974870),(779,1035908187906162790),(781,1441220604195176480),(782,927843784329928762),(785,129207314800794),(787,136904701657289),(788,3514703),(791,11437499272096421175334),(796,53332488683552),(798,3514715),(799,1058466322848489614),(807,3514721),(808,1053922586415644778),(813,1098995421160906905),(816,1794195),(819,129207784661131),(821,3416427),(831,68726658236496),(832,413),(834,420),(835,3416435),(836,428),(837,119860660609139),(840,896344759403363218228358414410),(842,827043686533867342118183862342),(844,100957333674368742474727496),(845,1135036308512653446),(850,136905574121529),(857,53332220182560),(863,66527366414392),(872,68723436568618),(875,8634112177563386011744),(878,1135044010866016371),(883,1008919578443186230),(890,139103926132850),(902,123709756645490),(929,120410617798861),(932,819735405792378934),(934,837749804301860922),(940,68726658187306),(941,32989308600346),(942,68727262240860),(953,53332220174368),(956,819742001720664094),(958,15638012054),(962,409860003831472150),(1024,127008224387187),(1034,542278794823679445675146977338),(1038,139103993348269),(1041,129207784546474),(1050,10551947470165694996502),(1060,8264988108623579283489),(1061,8486484160886587252763),(1064,1116992773749678110),(1069,124806650757288),(1071,14697947250),(1078,3547423),(1079,68727262240827),(1082,10551974509357457203214),(1085,810742502202261534),(1087,14698070130),(1088,123313975794438577060413468),(1090,139104932561010),(1091,11437499272096421175318),(1097,16980582581),(1100,139104932528242),(1101,3416379),(1103,1134987379708313724),(1104,1008886590141939808),(1115,15100780689),(1121,15772377202),(1131,8633787858466026315806),(1132,1035948325114331336),(1136,8486340030308973068315),(1140,199018785882147),(1143,8634112154473641828406),(1147,4026990624),(1150,927840490828922958),(1151,9298275992726473170974),(1153,13651153631026661179442),(1157,94904587999884968685109298),(1158,1630371791766306890),(1159,8265069188805604884512),(1160,129207784136843),(1163,1058466322848465038),(1164,8634112156672665083962),(1174,16980476085),(1180,139104932765884),(1183,3449191),(1186,1008905284121591904),(1199,129207314784410),(1203,15101173963),(1211,127007620407462),(1214,114363101986891),(1215,1441220603993653277),(1218,517946396431958042),(1223,563003285842886688),(1226,1139539913509298381),(1232,1657384043480358991),(1234,123705595469969),(1236,1441184869798633497),(1246,13892722831),(1252,139103993151661),(1254,203417369329699),(1261,129207314800787),(1263,139103992914077),(1267,1720455),(1273,53330340937759),(1275,1843233),(1277,136904701657257),(1280,139104597393612),(1281,96218408665131),(1286,15100780697),(1296,1666466566462398514),(1298,108211921663782136115421222),(1307,15100747921),(1308,1441218405239021600),(1311,1139547610627612876),(1314,1666456664415027250),(1325,15503401095),(1327,139104932765880),(1330,1053955570891857998),(1334,15503376519),(1336,9298212975316300472413),(1339,94904698711896048877920306),(1343,708177872841491411418101317646),(1351,16712106041),(1355,9298140900131283918875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18bc25084b7067d 0x16840c981990ebe 0x37a039c685127e 0x153c0e580e507c6) (w 0x1a0432480f10ee6 0x1a242d28069011a 0x2262ba84130107 0xa1c47b82b30dd9)) (q (w 0x224c47e84c704d2 0x23438789df09d2 0x28042c88582813f 0x146428e852d077a) (w 0x27c3e984770187 0x83403980890fa2 0x1a14147803300a2 0x152401f84a50cd6))) (q (q (w 0x1600980050906 0x279c2dc81b10341 0x5a019c3c707f2 0xce01986dd0986) (w 0x3e403a8a0303bd 0x1c24071842f0342 0xfd406080ad012e 0x1b7425484a707fa)) (q (w 0xbcc17c836506a2 0x1d1c3cb855b0066 0x11f43c687a30562 0x1a6a019c2650d86) (w 0x1d22028c1e10cc2 0x38c216807587a6 0x13ec02881250ada 0x99400080330c4e)))) (q (q (q (w 0x4c2a48005007e 0x16fc0608a6c8067 0x1ac01380f9023a 0x104c3dc84170e16) (w 0x13d2044c47d08ea 0xfd406084a70d4a 0x147429683bd07f2 0x1a14147820d0a32)) (q (w 0x2243d3409788ea 0xcac2604089812e 0x198c02887b30cfe 0x421f84fb0136) (w 0x243c30e819b0a9e 0x104c2ad87ad0f72 0x1a0433c86490932 0x1404486890c52))) (q (q (w 0x1460198013007e 0x484044c76f0105 0x25e20984cd01e2 0x17f404180af00c1) (w 0x1dba041c3a30d02 0x6540cc87630eb2 0x14404b8083015b 0xfc00280330826)) (q (w 0xd6c05740518026 0x17430d843f04d6 0x1e9c3a787d90242 0x1a042fe80510f9a) (w 0xce00980050066 0xc842f980f9004d 0x1e7413d84110412 0x1c242f78635035e))))) (q (q (q (q (w 0x66c21f809b015e 0x994158841700ba 0x1d1c3d186e700f6 0x156c3c887970f1a) (w 0x19e432485fd0826 0x9e34486290d02 0x1461f180b70665 0x14419088d90359)) (q (w 0x1ee4487819b0a9e 0x19242ad87ad0e96 0x48203dc0270d02 0x22434085fd015e) (w 0x104c03d83a301e2 0x135c05a407b804e 0x22605e805c8107 0x1e9c3a787d90242))) (q (q (w 0x9c03d87d10f9a 0xcc013c6810cf2 0x152401f8013000a 0x47405480e08067) (w 0x104c43f885f085a 0xda40e5407b87a2 0x16940348203015a 0xf4434086890cf2)) (q (w 0x1f4a04bc47f01b2 0x1f343a787d90266 0x36423f807b012e 0xfc2ad828b0156) (w 0x1ee00980330a92 0x1e204bc1930175 0x95203cc3d10e1a 0x25e1068107012e)))) (q (q (q (w 0xcdc28e83bd0855 0x23bc091890d052a 0xb4204dc0f90f36 0x5f2047c3a5011e) (w 0x644c280cd032a 0x2a6203811a8033 0x23a057c2ab0eb5 0x1da047c6810cf2)) (q (w 0x87a03bc91713b6 0x291448840b587a6 0xd74214842f077a 0x18e205bc0b50bf6) (w 0x195c166825307ba 0x23fc481851908f2 0xa3c39a873f08a2 0x193c3a0819b0d0a))) (q (q (w 0xef402640bb8d12 0x235c28c851d0a5a 0xa3c3958739041a 0x178434c40bd8d0a) (w 0x18a439885d703da 0x5fa06fc7350d12 0x3863b981c310be 0x1ce429688d70a31)) (q (w 0xa3c345815f054a 0x296c05b40eb8d0a 0x1cd439f806f0e72 0x1154342828f0e5e) (w 0x31a037c575099a 0x235c10688870182 0xa3c49f858d0bda 0x37408240b78d0a)))))) (q (q (q (q (q (w 0x31e38082b50e62 0x206ec1fd0001 0x13ec00040ed87fe 0x216042800081e3) (w 0x2079c1e90001 0x14c0004015802a 0x94c11985c88003 0x101c2b28a39011e)) (q (w 0x17f434b80390802 0x1cd439186810d7e 0x91442885750972 0x4c399873f0e72) (w 0xe447b4053899a 0x14c39587410562 0x984009824510a2 0x1a5c156805e80a7))) (q (q (w 0x17e138868111ee 0x1aec15788b70e01 0x914047c85111ee 0x27dc009872b00a6) (w 0x562029c26100a6 0x28840f240198032 0x13aa07ac5730ade 0x1a2c1ab863f01ba)) (q (w 0x120c4ca825d002e 0x226207dc05301bb 0xaac44240fd84d2 0x14c07d80fd11ee) (w 0x1cac00287aa81fb 0x228418a86f08203 0xac15186610192 0x13a4333809f0fd6)))) (q (q (q (w 0x1cc241803f000a 0x28840eb407380a6 0x224c060887b07f2 0x1334039873501aa) (w 0x17b425286871136 0x120c40e80530b1a 0x36407e8101041a 0x1ce130803900a6)) (q (w 0x27e345825d002d 0x32624784890a31 0x14b4152877d0ad5 0x3041fc83bd0bea) (w 0x83407a8269110e 0x17b4039825d004a 0x14c342828f0b1a 0x984395407381f6))) (q (q (w 0x14c03980d881ab 0x26402d80e680e7 0x1b1400080ed137a 0x25fc4f9870b0572) (w 0x17f43dc87ad0e96 0xe940d2405b8d02 0xf431180990f52 0x6ec2ff85bf01f2)) (q (w 0x1ec43a584cd0496 0x12dc2b840fb86fe 0xc041de84a30bea 0x95406083fd07f2) (w 0x1a1449f858d0bda 0x263c1ed833281fb 0xe9c1d280ed01ce 0x188c04c86c50f52))))) (q (q (q (q (w 0x17fc2df806501f2 0x9bc07d80fd0492 0x1cac019805b04d2 0x1ee43d587ad0ab6) (w 0x9843d8805300e6 0x165c175801880b7 0x27cc27a82ad019e 0xa3c064858d10da)) (q (w 0x32c00cc20d0d0a 0x4843a0876f0fee 0x1a142d3828f0192 0x83403984cd0b1a) (w 0x314167405b80b6 0x98402d40c586ae 0x8b40fc884880b7 0x16c40ed80f909ca))) (q (q (w 0x8341ac82b10da2 0x16c24180730756 0x634362405b84c2 0x49c15d83270dd2) (w 0x3b603980e788de 0x1f439040fb80b6 0x3240908741011a 0x3ec1068685051e)) (q (w 0x98402d8073099a 0x1f44fb805a80fb 0x3e440a813680b7 0x73c04282bb0e16) (w 0x1ee43d6874b0002 0x6039805b06ae 0xa8415383370425 0xe9c1d283cb0726)))) (q (q (q (w 0x4544c784370732 0x436287a9137a 0x1eb43a5805b0ab6 0x1cc3dc86890c7a) (w 0x14c34085fd0d46 0x446180d08003 0x16c02987ab0e56 0x21c042889e8003)) (q (w 0x1d0404687210012 0x2160e481bc80fb 0x1ce435d813900ed 0x9ac4858247010a) (w 0x1f4158861b006e 0x17f426680c508ea 0x16342d386810d46 0x1b6a03bc685127e))) (q (q (w 0x1942df80c1012a 0x1cc3a08a7f152e 0x1962c6886d00b6 0x141400ec01d0945) (w 0xf44258317069e 0x1a1449f85ff037a 0x9ac35182b1006e 0xf634085fd0c36)) (q (w 0x82c01e81630e65 0x242c0cb82470492 0xac430d803704d6 0x13341bf807700ca) (w 0x402d80730ab6 0x169c34086a30bfa 0x1f42000c0530b1a 0xa8c1a78505003a))))))) (q (q (q (q (q (q (w 0xdc342893f062e 0x42c2ff826b0d46 0x1a042fe861b037a 0x92412381970562) (w 0x169c135890b0416 0xdc2fe861b0b1a 0x7615886810d46 0x230c01f84570e65)) (q (w 0x602d80730002 0x21430d403d81da 0x17f4039807d0562 0x1f6203bc03d0d02) (w 0x743b788090546 0x156c2668077014a 0xf402d807300a6 0x1aec51b86de80ef))) (q (q (w 0x1cc03b87410162 0x6f203bc03d0002 0xac4058861b00e2 0x434085fd00ca) (w 0x1f6403481ca80cb 0x743b7880914fe 0x1cc2ad84cd00ca 0x14c2c6886d00b6)) (q (w 0x1b7a00ec077007a 0x31c05886bb134a 0xf403b801d0e82 0xe4130800100e6) (w 0x9bc15989a88003 0x1a042fe87410dfe 0xf600780d4803b 0x2029c0ef0e65)))) (q (q (q (w 0x1bc024405b82be 0xabc0e180c10e02 0x1aec30280bb0556 0x1ccc39780a700a6) (w 0x1334122873f0ef2 0x834000800f0932 0x402d803d04c2 0x914047872a807b)) (q (w 0xf41308001001e 0xab40c98174807b 0x16342f688f70c5e 0x834342828f0192) (w 0xa3c06480cb0093 0x8342c686850b4e 0xf601c803c80cb 0x40078261042d))) (q (q (w 0x124395400f807a 0x40af8004807b 0x424c803d000b 0x14010887a807b) (w 0x27ec40e803d04d2 0xaa002c00f0002 0x86000800f00d6 0x6a401889c90139)) (q (w 0x13dc1a880f3125a 0x11d400780010042 0x242018c0050057 0x143a01ec00102be) (w 0x1a640080170aa2 0x1ae00b855103ad 0x122037c0310079 0x126414286df04de))))) (q (q (q (q (w 0x131419f804880e3 0x277c03f40738932 0x1c8c038807310b6 0x1bc39587310e6a) (w 0x3c00080050062 0x20744498944800b 0xac000800f13f6 0x14399803d000a)) (q (w 0x19c23a8020800b 0x1aa010c001001e 0x98400240319002 0x6d425a40058072) (w 0x224c008800d03ea 0x27ec031400d93f6 0x3427b8823125a 0x5a006c81d00ce))) (q (q (w 0x11ac0e8855112ee 0x46262857303ae 0x8740158117058d 0x3442d801112be) (w 0x3c00080051126 0x27241a880208023 0x224c42d40118022 0x3c00880308043)) (q (w 0x9a447b402b8002 0x87415584c50ae6 0x1400680210056 0x3601c8001001e) (w 0x4007801100d2 0x444b389c88023 0x1caa002c005001a 0xeac006c7ab0066)))) (q (q (q (w 0x86130800c8023 0x1a52015c2610755 0xc63108263064a 0x126401084cd00c9) (w 0x8601c800100b6 0x1264266806501cd 0x1601080050002 0x1600289f70041)) (q (w 0x1f2a010c07b0f55 0x17fc3ab87eb02e6 0x16c010820100f6 0x400284cd0016) (w 0x1e4051400b84c2 0x14000800f0016 0x12e405b40018072 0x1cfc39c872b10a2))) (q (q (w 0x1600082450026 0x2e00280010179 0x1e16c8319000d 0x1d0c51f803507e9) (w 0x24330874c801f 0xf4c0944021800e 0x194201ac001077a 0x228430b81910112)) (q (w 0xf63408679113e 0x160437b80830de1 0x18400e84ef0162 0x83406486810cf2) (w 0x2d40568685051e 0x32401a800f007a 0xa3c0038021041a 0x2400280010d0a)))))) (q (q (q (q (q (w 0xd613585768043 0x2c01986d70185 0x441068685051e 0xf7c440405b8002) (w 0x1604072851d0676 0x1fdc3e586d70d22 0x9c04687570a76 0x104c252866b048a)) (q (w 0x1a14147820d0192 0x12ec02840278002 0x174c02e87730336 0x1ccc391872f0e82) (w 0x19e432480270e72 0x16c002855b0d02 0x1a14147820d0192 0x16c03080010022))) (q (q (w 0x4600080210022 0x8141df81ef11ed 0x2cc28c8579048e 0xce415283010a5a) (w 0xa3c04f868b05f2 0x1ec43d6874b0d0a 0x1ea400087b31232 0xe644be40218aea)) (q (w 0x1b1404c890d137a 0x1ecc3d580210f72 0x4252866b1232 0x8d2010c011000a) (w 0x1d8c00c87e3021e 0x1a14147820d0192 0x11dc04585188033 0x9e342828f041a)))) (q (q (q (w 0x261406680cf0759 0x1f84425883510ea 0x642c6886d004e 0x10744c240518002) (w 0x6544e688e90ea6 0x1a14147801900a2 0x6600084a50cd6 0x643f780270fe1)) (q (w 0x3ac000837f0d16 0x841068011000a 0xfc00540058002 0x1601c8011000a) (w 0x12005c0a11021 0x974012400584c2 0x11bc0c2872b0026 0xae42bb4011800a))) (q (q (w 0x6401a88f68033 0x1ee4091890d008a 0x1ec448c87b30022 0x4252866b0f5a) (w 0x4c12e81488023 0x98400280010e76 0xec50688e08033 0x12439c826f0dee)) (q (w 0x914130801908ee 0x148a010c00508b6 0xa8c38d86d5134a 0xd639d87d3011a) (w 0x238413781890ded 0x11dc02487390076 0x32422d8245006a 0x664342828f041a))))) (q (q (q (q (w 0x5e438d403b8002 0x9bc37b40458df2 0x60402284770092 0x30c010803b0306) (w 0xa3c34085fd08de 0x83400280010d0a 0x283438c40218022 0x1ce4137808d0dee)) (q (w 0x2c40bd403b8092 0x2a3c0404045803a 0x283451b82bb11ee 0x14634085fd048a) (w 0x11202dc01311fd 0x11dc28c852d00a2 0xec1068685051e 0x40108061000a))) (q (q (w 0x3d2010c2610022 0x11dc024800b04d2 0x1a14147820d048a 0x14b434582a48017) (w 0x148422c40458a32 0x14600986bb0e62 0x64028868b004d 0x16342d382610076)) (q (w 0x441068021000a 0x1464022805a8033 0x1a14147803b08ee 0x14010820d00c2) (w 0x98400880010032 0x863b180348033 0x1341228013011d 0x147428c83bd0a5a)))) (q (q (q (w 0x83406480210016 0x4400c8685051e 0x2e1308001000a 0x1600589f70009) (w 0x2e085801b012d 0x46002800301a9 0x36002815f0019 0xbe4023401984c2)) (q (w 0x11f43138001004a 0x6400880050002 0xc13088508023 0xe24c8049048a) (w 0x2d407181a71289 0x23437887131126 0x66137802d0066 0x19e44d082db14ed))) (q (q (w 0x1ccc2b7852d0a32 0x12dc00c872f0e76 0x189c078815f067e 0xa3c2c685a70d02) (w 0x124134820d0d0a 0x423e89fb0932 0x98400280110006 0xfd418080928033)) (q (w 0x14b42fa83bd0852 0x15bc51b89670732 0x189c0bd801708d6 0x52452f820d08fa) (w 0x6452f826f0002 0x4402482690006 0xaa008c0050932 0x4200bc16b08de)))))))) (q (q (q (q (q (q (w 0x39c00640118072 0x2c2df400d8022 0x17b410682550bfe 0x21bc3a0400b8b1a) (w 0xef41fc80c10016 0x8342b7852d0bea 0x184001804904d2 0x440028499001a)) (q (w 0xe01c82610002 0x364002c01301a9 0xf9429f400b8006 0x19fa006c75d0c72) (w 0xdb41d386b30656 0xae40f98693001a 0x1eac002855b01d2 0xaea006c7ad0e96))) (q (q (w 0x1d2c2ad80e901a6 0x1ee400680050f5a 0x2c00180010f66 0x12e402f4005802e) (w 0x1ce439f87230e6a 0x142ba801304c2 0x37a005c0390006 0x1cbc22a815301c2)) (q (w 0x2a40af8401055a 0x29c39f87230e6a 0x4399873b00a6 0x2c24c8013000a) (w 0xe41308003048a 0x2c00180d88017 0x3613087408017 0x1a042fe804b0c36)))) (q (q (q (w 0x400580050023 0x196a00bc0390026 0x5600a8547079a 0x61c02c804f0079) (w 0xbe42ca80bf01b6 0x1fa400f806d05e6 0xc12280ab152e 0x20242c6886d0902)) (q (w 0x53400e808d0e42 0x66000800b000a 0x91400c80ab007d 0x6600084810006) (w 0x20340dd83050945 0x170c1b885e90a0a 0x17418b8133087e 0x24fc2c685a7015a))) (q (q (w 0x1a8c15880370d0a 0x1a042fe861b04d6 0x186c0de810b0037 0x1400180190562) (w 0x1a042fe80170ab6 0x3200cc0010016 0x289200cc0190016 0x141432c880d048e)) (q (w 0xc5c2cf81330086 0x16342d380ad0036 0xac401b8685127e 0x17f430d826b0d46) (w 0x1400180190d02 0x5c2ad80010016 0x640af807a8033 0x2992006c00b001a))))) (q (q (q (q (w 0x1b5435980150062 0x141c538871b0df2 0x111c21f84370886 0x17418b859f0266) (w 0x1a24314855b015a 0xac434086a3006e 0xc05888f704d6 0x6400b80010016)) (q (w 0x52c002800d0562 0x400580050006 0x2e01c80170ab6 0x29c05c82af0e01) (w 0x1bd400982610d76 0x4002800b0006 0x3600180d9048a 0x1400680130021))) (q (q (w 0x1c0c09940118002 0x2834390871b0e2a 0x2c0028003011a 0x400680110ab6) (w 0x1c8c39a8132802b 0x4ca00bc7410e76 0x2c401b86f90dc2 0x1a8c00a801d0562)) (q (w 0x442ad80170d02 0x40018005001a 0x600589f704c2 0x4c00085490e51) (w 0x10dc02e400384c2 0x1e343ca87a30f26 0x3e405740058002 0x26f402a86231272)))) (q (q (q (w 0xd5c27581db0d86 0x374002400b818a 0xc000878d0016 0x3a005c5490906) (w 0x4004800700ea 0xfe2003c0030016 0x1e14060868b0082 0x23bc3c680070f26)) (q (w 0x2c0018685051e 0x8a003c0010e52 0x1e8c00282b10136 0x1e5c3a38729000e) (w 0xa3c000878d0f3a 0x2c252866b0d0a 0x364003c54904c2 0xbc00240098006))) (q (q (w 0x5940008009000e 0x1e8c00380030ab6 0x426780010012 0x1e8a001c15f0a92) (w 0x3dc001400582ca 0x89c08c40038002 0x3fc15785f311ee 0x1c243cb878d099a)) (q (w 0x147c000800301ae 0x8c3c640078002 0x2600087970e8e 0x156c00480d90009) (w 0xabc394801301fe 0x1e3400180d70e12 0x15241308001000e 0x1e52001c00101ee)))))) (q (q (w 0xc00087290066 0xa2c01f40058a92 0x152400180010e52 0x23da001c261000a) (w 0xabc2df85f300ae 0x35c394870901fe 0x43c687470f2e 0xa413085490006)) (w 0x992 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h24 h32 h55 h56 h59 h61 h95 h97 h107 h108 h110 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4147,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1235,Z2235,Z3616⟩,⟨Z342,Z1429,(R Z2537 u97 97),Z3830⟩,⟨Z622,Z1746,(R Z2805 u120 120),Z3940⟩,⟨Z807,Z1962,(R (R Z3201 u61 61) u64 64),(R Z4027 u23 23)⟩⟩,⟨⟨(R u1 Z103 1),Z1280,(R Z2299 u61 61),Z3670⟩,⟨(R u1 Z424 1),(R u95 Z1475 95),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z654,Z1799,Z2947,Z3960⟩,⟨(R u82 (R u65 Z866 65) 82),(R u56 Z2017 56),Z3333,Z4048⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1332 82),Z2342,Z3742⟩,⟨Z512,Z1536,(R Z2671 u20 20),(R (R Z3900 u8 8) u23 23)⟩,⟨Z705,Z1868,Z2990,Z3980⟩,⟨Z950,Z2083,Z3488,Z4093⟩⟩,⟨⟨Z288,(R u95 Z1379 95),Z2453,Z3791⟩,⟨(R u107 Z551 107),(R u32 (R u24 Z1623 24) 32),Z2745,Z3920⟩,⟨(R u95 Z753 95),(R Z1901 u97 97),Z3091,Z4006⟩,⟨(R (R Z1046 u22 22) u23 23),(R u34 Z2125 34),Z3564,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4151,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1242,Z2241,Z3633⟩,⟨Z347,(R Z1441 u96 96),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z631,(R Z1768 u43 43),(R u56 (R u24 Z2878 24) 56),Z3944⟩,⟨Z816,Z1985,(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1293 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3686⟩,⟨(R u65 Z443 65),(R Z1498 u125 125),Z2624,Z3880⟩,⟨Z663,(R u34 Z1810 34),(R Z2962 u123 123),Z3964⟩,⟨(R u82 Z903 82),Z2039,Z3341,Z4055⟩⟩,⟨⟨(R u65 Z225 65),Z1344,Z2348,Z3758⟩,⟨Z518,(R Z1549 u96 96),(R Z2696 u120 120),(R Z3906 u8 8)⟩,⟨(R Z722 u110 110),Z1877,Z2995,Z3984⟩,⟨Z962,(R u107 Z2093 107),Z3495,Z4104⟩⟩,⟨⟨Z318,Z1394,(R Z2460 u64 64),Z3801⟩,⟨(R u107 Z558 107),(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125),Z3924⟩,⟨(R Z772 u111 111),(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4012⟩,⟨Z1065,(R u34 Z2134 34),Z3577,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4156,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1254,(R Z2247 u43 43),Z3641⟩,⟨(R Z403 u88 88),Z1452,(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨Z643,Z1779,Z2921,Z3951⟩,⟨Z830,(R Z2006 u111 111),Z3318,Z4038⟩⟩,⟨⟨Z172,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨(R u65 Z450 65),(R u32 Z1504 32),(R Z2644 u123 123),Z3884⟩,⟨Z668,(R u98 Z1829 98),Z2968,Z3971⟩,⟨(R u82 Z910 82),Z2046,Z3424,Z4059⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2390 63),Z3763⟩,⟨(R Z536 u43 43),(R u127 (R u95 Z1595 95) 127),Z2707,(R Z3911 u8 8)⟩,⟨Z726,Z1886,Z3003,Z3994⟩,⟨(R u82 Z998 82),(R u107 Z2102 107),Z3505,Z4108⟩⟩,⟨⟨Z330,(R u32 Z1401 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3810⟩,⟨Z597,(R u34 (R Z1729 u2 2) 34),(R u56 Z2756 56),Z3931⟩,⟨Z781,(R u98 Z1932 98),(R (R Z3121 u108 108) u123 123),Z4016⟩,⟨(R u82 Z1107 82),(R (R Z2166 u108 108) u110 110),Z3589,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4161,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1268,Z2283,Z3651⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2594,Z3860⟩,⟨Z650,(R u107 Z1790 107),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3324,Z4043⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1319 82),Z2333,Z3733⟩,⟨Z492,(R u32 Z1513 32),(R u56 Z2652 56),(R Z3896 u8 8)⟩,⟨Z695,Z1854,Z2977,Z3975⟩,⟨Z917,(R Z2060 u120 120),Z3462,Z4064⟩⟩,⟨⟨Z244,Z1370,(R u63 Z2402 63),Z3774⟩,⟨Z544,(R (R u95 Z1600 95) u96 96),(R (R Z2724 u55 55) u61 61),(R Z3916 u8 8)⟩,⟨(R Z748 u31 31),Z1893,Z3017,Z4000⟩,⟨(R Z1021 u88 88),(R Z2115 u97 97),Z3524,Z4113⟩⟩,⟨⟨Z334,(R u32 Z1413 32),Z2511,Z3826⟩,⟨Z618,(R u98 Z1739 98),Z2788,Z3935⟩,⟨(R u32 Z789 32),(R u98 Z1944 98),Z3197,(R Z4022 u23 23)⟩,⟨(R u82 Z1121 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3602,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1236,Z2236,Z3619⟩,⟨Z344,Z1430,(R Z2538 u97 97),Z3832⟩,⟨Z626,Z1752,(R u56 Z2871 56),Z3941⟩,⟨Z810,(R Z1979 u55 55),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4028 u23 23)⟩⟩,⟨⟨(R u1 Z104 1),Z1282,(R Z2300 u61 61),Z3680⟩,⟨(R u1 Z426 1),(R u95 Z1484 95),(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨Z657,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z3961⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u56 Z2019 56),Z3335,Z4049⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1334 82),Z2343,Z3745⟩,⟨Z513,Z1545,Z2681,(R Z3901 u8 8)⟩,⟨(R Z719 u110 110),Z1872,Z2991,(R Z3981 u23 23)⟩,⟨Z952,(R Z2086 u43 43),Z3489,Z4097⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R Z2456 u64 64),Z3794⟩,⟨(R u107 Z554 107),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨(R u95 Z756 95),(R Z1903 u97 97),(R (R Z3092 u59 59) u64 64),Z4007⟩,⟨Z1053,(R u34 Z2128 34),Z3572,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1247,Z2242,Z3635⟩,⟨(R Z400 u88 88),(R Z1442 u96 96),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z632,(R Z1770 u43 43),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3945⟩,⟨Z818,Z1988,(R (R Z3228 u110 110) u125 125),(R Z4033 u23 23)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R (R Z2324 u110 110) u111 111),Z3688⟩,⟨(R u65 Z446 65),Z1500,Z2630,Z3881⟩,⟨Z664,(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z3965⟩,⟨(R u82 Z906 82),Z2041,Z3384,Z4056⟩⟩,⟨⟨(R u65 Z227 65),Z1349,Z2351,Z3759⟩,⟨Z520,(R Z1550 u96 96),(R Z2699 u120 120),(R Z3908 u8 8)⟩,⟨(R Z723 u110 110),Z1880,Z2997,Z3985⟩,⟨Z964,(R u107 Z2094 107),Z3496,Z4105⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u32 Z1395 32),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3803⟩,⟨Z559,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3926⟩,⟨Z777,(R u34 Z1916 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4013⟩,⟨Z1069,(R u98 Z2151 98),Z3578,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1256,Z2276,Z3642⟩,⟨(R Z404 u88 88),Z1453,(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨Z645,(R u107 Z1780 107),Z2922,Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2008 u111 111) u119 119),Z3319,Z4040⟩⟩,⟨⟨Z173,(R u18 Z1306 18),Z2330,Z3725⟩,⟨(R u65 Z452 65),Z1507,(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨Z670,(R u98 Z1837 98),Z2969,Z3972⟩,⟨(R u82 Z912 82),Z2052,Z3445,Z4060⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2392 63),Z3764⟩,⟨Z539,(R u127 (R u95 Z1597 95) 127),Z2719,(R Z3912 u8 8)⟩,⟨Z729,Z1887,Z3004,Z3997⟩,⟨(R u82 Z1000 82),(R u107 Z2103 107),Z3517,Z4109⟩⟩,⟨⟨Z331,Z1404,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3813⟩,⟨(R Z613 u108 108),(R u98 Z1735 98),(R u56 Z2767 56),Z3932⟩,⟨(R u32 Z783 32),(R u98 Z1937 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4017 u23 23)⟩,⟨(R u82 Z1108 82),(R u107 Z2211 107),Z3591,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4165,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1271,Z2285,Z3661⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2597,Z3861⟩,⟨Z651,Z1791,(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨(R u82 (R u65 Z859 65) 82),Z2013,Z3325,Z4044⟩⟩,⟨⟨Z194,(R u82 Z1323 82),Z2335,Z3735⟩,⟨Z497,(R u32 Z1516 32),(R u56 Z2653 56),(R Z3897 u8 8)⟩,⟨Z700,Z1855,Z2978,Z3976⟩,⟨Z937,(R Z2063 u120 120),Z3463,Z4083⟩⟩,⟨⟨Z275,(R u95 Z1372 95),Z2435,Z3784⟩,⟨(R u107 Z545 107),(R u32 (R u24 Z1617 24) 32),(R (R Z2726 u55 55) u61 61),(R Z3917 u8 8)⟩,⟨(R Z749 u31 31),Z1894,Z3071,Z4002⟩,⟨Z1023,Z2117,Z3525,Z4124⟩⟩,⟨⟨Z335,(R Z1418 u20 20),Z2512,Z3827⟩,⟨Z619,(R u98 Z1740 98),Z2789,Z3937⟩,⟨(R u32 Z793 32),(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64),(R Z4024 u23 23)⟩,⟨(R u95 Z1166 95),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3613,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4149,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1239,Z2239,Z3620⟩,⟨Z345,Z1436,(R Z2539 u97 97),Z3833⟩,⟨Z628,Z1756,(R u56 (R u24 Z2872 24) 56),Z3942⟩,⟨Z812,(R Z1982 u55 55),(R (R Z3225 u125 125) u128 128),(R Z4029 u23 23)⟩⟩,⟨⟨(R u65 Z116 65),Z1288,(R Z2302 u61 61),Z3682⟩,⟨(R u65 Z437 65),(R u95 Z1487 95),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨Z659,(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z3962⟩,⟨(R u82 Z901 82),(R u56 Z2025 56),Z3337,Z4051⟩⟩,⟨⟨(R u1 Z213 1),Z1341,Z2344,Z3749⟩,⟨Z515,Z1546,Z2682,(R Z3902 u8 8)⟩,⟨(R Z720 u110 110),Z1874,Z2992,(R Z3982 u23 23)⟩,⟨Z953,(R Z2088 u43 43),Z3491,Z4099⟩⟩,⟨⟨Z300,(R u95 Z1384 95),(R Z2458 u64 64),Z3799⟩,⟨(R u107 Z556 107),(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3922 u23 23)⟩,⟨(R u95 Z762 95),Z1905,(R (R Z3093 u59 59) u64 64),Z4008⟩,⟨Z1058,(R u34 Z2131 34),Z3574,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1248,Z2243,Z3637⟩,⟨Z401,(R Z1443 u96 96),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z633,(R u107 Z1777 107),Z2912,Z3947⟩,⟨Z821,Z1997,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4034⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3697⟩,⟨(R u65 Z447 65),(R u32 Z1501 32),(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨Z665,(R u98 Z1826 98),Z2965,Z3967⟩,⟨(R u82 Z907 82),Z2042,Z3385,Z4057⟩⟩,⟨⟨(R u65 Z231 65),Z1355,Z2354,Z3760⟩,⟨Z524,(R u127 (R u95 Z1592 95) 127),Z2700,(R Z3909 u8 8)⟩,⟨Z724,Z1881,Z2998,Z3986⟩,⟨Z967,Z2096,Z3498,Z4106⟩⟩,⟨⟨Z328,Z1398,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3805⟩,⟨Z565,(R u34 Z1719 34),Z2753,Z3928⟩,⟨Z778,(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128),Z4014⟩,⟨Z1070,(R u98 Z2152 98),Z3579,Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4159,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1260,Z2278,Z3644⟩,⟨(R Z405 u88 88),Z1464,(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z646,(R u107 Z1781 107),Z2932,Z3953⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2009 u111 111) u119 119),Z3321,Z4041⟩⟩,⟨⟨Z184,Z1311,Z2331,Z3726⟩,⟨Z469,Z1510,(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨Z671,(R u98 Z1841 98),Z2971,Z3973⟩,⟨(R u82 Z914 82),Z2055,Z3456,Z4062⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3765⟩,⟨(R u107 Z542 107),(R u127 (R u95 Z1598 95) 127),(R (R Z2721 u55 55) u61 61),(R Z3913 u8 8)⟩,⟨Z735,Z1888,Z3015,Z3998⟩,⟨(R u82 Z1010 82),(R u107 Z2106 107),Z3519,Z4111⟩⟩,⟨⟨Z332,(R u32 Z1406 32),Z2488,Z3816⟩,⟨(R Z614 u108 108),(R u98 Z1736 98),(R Z2778 u22 22),Z3933⟩,⟨Z784,(R u98 Z1938 98),Z3177,(R Z4018 u23 23)⟩,⟨(R u82 Z1109 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3593,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1274,Z2294,Z3663⟩,⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),Z2598,Z3864⟩,⟨Z652,(R u107 Z1792 107),(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨(R u82 (R u65 Z862 65) 82),(R u56 Z2014 56),Z3327,Z4045⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1325 82),Z2339,Z3739⟩,⟨Z498,(R Z1525 u22 22),Z2655,(R Z3898 u8 8)⟩,⟨Z702,Z1866,Z2981,Z3978⟩,⟨(R (R Z938 u20 20) u23 23),Z2064,Z3465,Z4085⟩⟩,⟨⟨Z277,(R u95 Z1373 95),Z2446,Z3787⟩,⟨(R u107 Z547 107),(R u32 Z1618 32),Z2732,Z3918⟩,⟨(R Z750 u31 31),Z1898,Z3085,Z4004⟩,⟨Z1043,(R u34 Z2119 34),Z3553,Z4125⟩⟩,⟨⟨Z336,Z1424,Z2513,Z3828⟩,⟨Z620,(R u98 Z1742 98),Z2799,Z3938⟩,⟨(R u32 Z796 32),(R Z1955 u110 110),(R (R Z3199 u61 61) u64 64),(R Z4025 u23 23)⟩,⟨(R u95 Z1169 95),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3614,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4150,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1241,Z2240,Z3632⟩,⟨Z346,Z1440,Z2541,Z3835⟩,⟨Z630,Z1765,(R u56 (R u24 Z2875 24) 56),(R Z3943 u23 23)⟩,⟨Z814,(R Z1983 u55 55),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1290 18),Z2320,Z3684⟩,⟨(R u65 Z440 65),Z1490,Z2623,Z3875⟩,⟨Z660,(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),(R Z3963 u23 23)⟩,⟨(R u82 Z902 82),(R u56 Z2028 56),Z3339,Z4053⟩⟩,⟨⟨(R u65 Z221 65),Z1343,Z2345,Z3756⟩,⟨Z517,(R Z1547 u96 96),Z2693,(R Z3904 u8 8)⟩,⟨(R Z721 u110 110),Z1875,Z2994,Z3983⟩,⟨Z961,(R u107 Z2091 107),Z3493,Z4101⟩⟩,⟨⟨Z315,(R Z1391 u123 123),(R Z2459 u64 64),Z3800⟩,⟨(R u107 Z557 107),(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u95 Z767 95),(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),Z4011⟩,⟨Z1059,(R u34 Z2132 34),Z3575,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4155,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1251,(R Z2245 u43 43),Z3639⟩,⟨(R Z402 u88 88),(R Z1445 u96 96),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨Z634,Z1778,Z2920,Z3949⟩,⟨(R Z824 u96 96),(R (R Z2005 u111 111) u119 119),Z3317,Z4036⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1302 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3704⟩,⟨(R u65 Z449 65),(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨Z667,(R u98 Z1828 98),Z2966,Z3969⟩,⟨(R u82 Z909 82),Z2044,Z3390,Z4058⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2385 63),Z3762⟩,⟨Z529,(R u127 (R u95 Z1594 95) 127),Z2706,(R Z3910 u8 8)⟩,⟨Z725,Z1882,Z3001,Z3993⟩,⟨Z969,Z2100,Z3500,Z4107⟩⟩,⟨⟨Z329,(R u32 Z1400 32),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3806⟩,⟨Z593,(R u34 Z1720 34),(R u56 Z2755 56),Z3930⟩,⟨(R u32 Z780 32),(R u34 Z1922 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4015⟩,⟨Z1074,(R u98 Z2163 98),Z3582,Z4135⟩⟩⟩,⟨⟨⟨⟨Z88,Z4160,Z88,Z88⟩,Z1265,Z2281,Z3649⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨Z648,(R u107 Z1789 107),(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),Z3323,Z4042⟩⟩,⟨⟨Z185,(R u82 Z1316 82),Z2332,Z3732⟩,⟨Z486,(R u32 Z1512 32),Z2647,(R Z3895 u8 8)⟩,⟨Z694,Z1852,Z2972,Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2058 u120 120),Z3460,Z4063⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1368 95),(R u63 Z2398 63),Z3773⟩,⟨Z543,(R u127 (R u95 Z1599 95) 127),(R (R Z2722 u55 55) u61 61),(R Z3915 u8 8)⟩,⟨(R Z747 u31 31),Z1892,Z3016,Z3999⟩,⟨(R u82 Z1011 82),Z2109,Z3521,Z4112⟩⟩,⟨⟨Z333,(R u32 Z1407 32),Z2499,Z3823⟩,⟨(R Z616 u108 108),(R u98 Z1737 98),Z2787,Z3934⟩,⟨(R u32 Z787 32),(R u98 Z1943 98),Z3194,(R Z4020 u23 23)⟩,⟨(R u82 Z1120 82),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3596,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1277,(R Z2297 u61 61),Z3665⟩,⟨(R u1 Z423 1),(R u95 Z1474 95),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨Z653,(R Z1795 u97 97),Z2946,Z3959⟩,⟨(R u82 (R u65 Z864 65) 82),Z2016,Z3328,Z4047⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1329 82),Z2341,Z3741⟩,⟨(R Z510 u66 66),Z1535,(R u56 Z2664 56),(R Z3899 u8 8)⟩,⟨Z703,Z1867,Z2989,Z3979⟩,⟨(R (R Z940 u20 20) u23 23),Z2070,Z3467,Z4088⟩⟩,⟨⟨Z287,Z1375,Z2448,Z3789⟩,⟨(R u107 Z548 107),(R u32 (R u24 Z1620 24) 32),Z2736,Z3919⟩,⟨Z751,(R Z1900 u97 97),Z3087,Z4005⟩,⟨(R (R Z1044 u22 22) u23 23),(R u34 Z2122 34),Z3559,Z4126⟩⟩,⟨⟨Z341,Z1428,Z2525,Z3829⟩,⟨Z621,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2802 u120 120),Z3939⟩,⟨Z805,Z1958,(R (R Z3200 u61 61) u64 64),(R Z4026 u23 23)⟩,⟨(R (R Z1178 u88 88) u119 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3615,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
