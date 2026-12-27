import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2088310 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13825851470) (lf 155655) (lf 155655)) (lf 123708011454621) (lf 53331750412305) (lf 66527500640313)) (node (node (lf 87420906365063) (lf 13825253454) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849681) (lf 14564384967) (lf 3359007)) (node (lf 47832447049751) (lf 102816283967642) (lf 139103322218653) (lf 3244381)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 136905372803273) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 12214550582) (lf 10134610055) (lf 10134610055)) (lf 1324087979878400006) (lf 132506252353737) (lf 1024091)) (node (node (lf 114908697043081) (lf 827482) (lf 114908697043081) (lf 114908697043081)) (lf 3825639475) (lf 53332287234073) (lf 3211569)) (node (lf 7895918115861830975622) (lf 138551150198940) (lf 53332555800609) (lf 3211625)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 129207784521898) (lf 133051108442136))) (node (node (node (lf 900803498022609030) (lf 126456320278586) (lf 900803498022609030) (lf 900803498022609030)) (lf 1515697) (lf 133605092925651) (lf 14020088509751603462204)) (node (node (lf 10134659219) (lf 16643981413) (lf 10134659219) (lf 10134659219)) (lf 101167352135830) (lf 123709622395033) (lf 3506497)) (node (lf 7969822186296669536392) (lf 598083) (lf 133606435250403) (lf 3342709)) (node (lf 720663361889681550) (lf 7315628109) (lf 1657386792527921200) (lf 138548935098396))) (node (node (node (lf 15944059559947) (lf 136352327729216) (lf 15944059559947) (lf 15944059559947)) (lf 96218744414351) (lf 14832836821) (lf 3326211)) (node (lf 117108525703317) (lf 12953526425) (lf 53332555817045) (lf 3457359)) (node (lf 85232590957988797898440714) (lf 56630687883271) (lf 127008828350631) (lf 85771570872336)) (node (lf 53328528777233) (lf 1504246261309030414) (lf 134156727894194) (lf 138549069316126)))) (node (node (node (node (lf 1138823) (lf 1425509) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 62128917192777) (lf 1693419987324829752)) (node (node (lf 113811198713999) (lf 133054732320846) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607889) (lf 14430036119) (lf 3490079)) (node (lf 118207768879251) (lf 35738221977629) (lf 1008927826794610844) (lf 3473761)) (node (lf 103914386186389) (lf 5436416009) (lf 1117024664621465800) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 128655075131446) (lf 13355901063) (lf 13355901063)) (lf 15503581351) (lf 8855446076609906966728) (lf 942139)) (node (node (lf 7674566190327676371080) (lf 16241279066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 136903762043093) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 1441187618913452064) (lf 1585320401054597152) (lf 3309933)) (node (lf 10551681742394114621454) (lf 58829979639883) (lf 110016824868412175078228012) (lf 11678220316))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 1908921) (lf 1744981) (lf 139104127525053)) (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 35737953558553) (lf 8265118743802991411352) (lf 3195205)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 827491) (lf 3449251)) (node (lf 35736342749213) (lf 13758980237) (lf 132507057660081) (lf 105563719991326))) (node (node (node (lf 85771571798154) (lf 737347) (lf 85771571798154) (lf 85771571798154)) (lf 96768768655502) (lf 14832803989) (lf 3514795)) (node (lf 1237015) (lf 1116998273120780440) (lf 51133398229021) (lf 3162451)) (node (lf 102814874558611) (lf 113812943986823) (lf 127008761233574) (lf 102264245534736)) (node (lf 53330676293657) (lf 14027448519) (lf 68727597867093) (lf 12885426211)))) (node (node (node (node (lf 1105927) (lf 16241770610) (lf 1105927) (lf 1105927)) (lf 8265006124671624741008) (lf 114912858316945) (lf 136904835801273)) (node (node (lf 113811198697607) (lf 123159664394326) (lf 113811198697607) (lf 113811198697607)) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3227941)) (node (lf 100615582834823) (lf 68723839311901) (lf 1843415) (lf 3162467)) (node (lf 121508719763613) (lf 14564270279) (lf 130307900334283) (lf 113259898847256))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 8855446076609906933904) (lf 13946297028757492023354)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 1396146674501828646) (lf 123709622509721) (lf 3473719)) (node (lf 119307280507029) (lf 106115490054320) (lf 15101304993) (lf 3441009)) (node (lf 1288046537603203086) (lf 129206375243915) (lf 139104396091597) (lf 113260167282716))) (node (node (node (lf 13624254603) (lf 117660629778496) (lf 13624254603) (lf 13624254603)) (lf 129205167055019) (lf 7852466261) (lf 139104060407996)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 51133398278171) (lf 3211591)) (node (lf 32437539397651) (lf 14228750536) (lf 1892455) (lf 3187075)) (node (lf 53328528793625) (lf 15906611405) (lf 132506722107568) (lf 10603937822))) (node (node (node (lf 17043571204107) (lf 15704342595) (lf 17043571204107) (lf 17043571204107)) (lf 62125695672337) (lf 48934106587207) (lf 3375385)) (node (lf 47830836387863) (lf 3959840795) (lf 68725987057741) (lf 3424599)) (node (lf 711654513434574986) (lf 127007486173319) (lf 66527500755017) (lf 117657408552976)) (node (lf 88521357598865) (lf 13893165199) (lf 136905641320661) (lf 15704342563)))) (node (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 434221) (lf 132505178595473) (lf 136904768684216)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 66526426882073) (lf 3162407)) (node (lf 118209782145171) (lf 139100906021021) (lf 1761439) (lf 3424615)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 129758144512202) (lf 10201374744))) (node (node (node (lf 10268844169) (lf 117660227125306) (lf 10268844169) (lf 10268844169)) (lf 1450151) (lf 47834460741651) (lf 8389501021)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 101717107957911) (lf 136904298930389) (lf 3350935)) (node (lf 119309428007061) (lf 581699) (lf 123709890896033) (lf 3539313)) (node (lf 10805829775) (lf 1679437) (lf 1974385) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 126456722931776) (lf 11476885643) (lf 11476885643)) (lf 128654538793098) (lf 14564368595) (lf 3227907)) (node (node (lf 15944596496403) (lf 138554706460786) (lf 15944596496403) (lf 15944596496403)) (lf 136902151184567) (lf 6107586587) (lf 3162443)) (node (lf 50031738724379) (lf 56630687899719) (lf 13208337187768711561254) (lf 3391869)) (node (lf 18143888220177) (lf 1695823) (lf 134706483716275) (lf 128653464518686))) (node (node (node (lf 9961593089371192508422) (lf 16912449603) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879702673) (lf 1540278906820018198) (lf 3326235)) (node (lf 47830836371475) (lf 102816351084699) (lf 139103322218709) (lf 3211609)) (node (lf 1286173) (lf 1035941177416278150) (lf 16175145191) (lf 128652524994576)) (node (lf 106113677893785) (lf 62127843434573) (lf 136355885498580) (lf 12215238710))))) (node (node (node (node (node (lf 548871) (lf 14362722390) (lf 548871) (lf 548871)) (lf 106113677861009) (lf 62127843434513) (lf 1693419988130267224)) (node (node (lf 96216999387271) (lf 126457662455886) (lf 96216999387271) (lf 96216999387271)) (lf 12953460881) (lf 14564384919) (lf 3408159)) (node (lf 47832446984199) (lf 1548349) (lf 139103053717661) (lf 3318163)) (node (lf 88521223397525) (lf 5973286983) (lf 16712081641) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 1324114368157466630) (lf 123709085524113) (lf 1024059)) (node (node (lf 97317584773261) (lf 15435874394) (lf 97317584773261) (lf 97317584773261)) (lf 4094074931) (lf 66526963769369) (lf 3244337)) (node (lf 7896026202252887867526) (lf 138551351550108) (lf 1585320401323098192) (lf 3342697)) (node (lf 8117414157133615890572) (lf 1663051) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 1450121) (lf 133604958691475) (lf 139104664527069)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 101167352037526) (lf 136904298930329) (lf 3522881)) (node (lf 7969822190145161576584) (lf 630851) (lf 15705358563) (lf 3252619)) (node (lf 1318945) (lf 14027432139) (lf 1657386792527724592) (lf 11678236702))) (node (node (node (lf 24740957921293) (lf 138551351017536) (lf 24740957921293) (lf 24740957921293)) (lf 792729753094504590) (lf 16443449557) (lf 3350935)) (node (lf 116558434312338) (lf 16711688377) (lf 53332555817037) (lf 3490127)) (node (lf 87421711769747) (lf 98531217785703672605851654) (lf 127558852821190) (lf 86871082516496)) (node (lf 53330676293661) (lf 1504245711217672206) (lf 134156727763122) (lf 1425443)))) (node (node (node (node (lf 1204359) (lf 15436464230) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 62128917192721) (lf 136905641238745)) (node (node (lf 96217938911371) (lf 136353267253326) (lf 96217938911371) (lf 96217938911371)) (lf 1466419) (lf 972895731106496662) (lf 3522847)) (node (lf 87421443301511) (lf 68723839311925) (lf 1135030266232471708) (lf 3490145)) (node (lf 103914386186381) (lf 7047159881) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 12282290311) (lf 8265082710607389065360) (lf 876635)) (node (node (lf 7674638247921714299016) (lf 16643981402) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 119311441764505) (lf 3326259)) (node (lf 84628054252200188107210760) (lf 1441187618913386528) (lf 12986944727638820388896) (lf 3342701)) (node (lf 1288047087694594070) (lf 50033081278475) (lf 139104396091627) (lf 100066027552796))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 1908873) (lf 5973385299) (lf 139104597410012)) (node (node (lf 12013723795) (lf 133056611369066) (lf 12013723795) (lf 12013723795)) (lf 66524816023607) (lf 9150562459341049888920) (lf 3227973)) (node (lf 17044376608779) (lf 1679561) (lf 860261) (lf 3473785)) (node (lf 53328528793629) (lf 14832771277) (lf 132506990739664) (lf 10603749406))) (node (node (node (lf 112159850864778) (lf 15033172035) (lf 112159850864778) (lf 112159850864778)) (lf 96218677297294) (lf 16443416725) (lf 3547567)) (node (lf 17044108140563) (lf 1531963) (lf 68725718605853) (lf 3227987)) (node (lf 102814874558603) (lf 127008023060679) (lf 1908841) (lf 105562780467216)) (node (lf 53330676293649) (lf 14027448463) (lf 68727597867061) (lf 548899)))) (node (node (node (node (lf 1006706695) (lf 16644423800) (lf 1006706695) (lf 1006706695)) (lf 319523) (lf 132505178595529) (lf 136905574121688)) (node (node (lf 113811198828687) (lf 126458199326806) (lf 113811198828687) (lf 113811198828687)) (lf 102816619585683) (lf 66526963769431) (lf 3260709)) (node (lf 118207768879239) (lf 95509714816837451367415836) (lf 1843407) (lf 3309923)) (node (lf 121506572181645) (lf 15638012103) (lf 130307900334251) (lf 117657945423896))) (node (node (node (lf 10268778631) (lf 105565599039546) (lf 10268778631) (lf 10268778631)) (lf 127005875364007) (lf 8855446076609772716176) (lf 2072701)) (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (lf 1396146674501828630) (lf 136903762043081) (lf 3506487)) (node (lf 101715631349911) (lf 106115490054304) (lf 15101272273) (lf 3457393)) (node (lf 88521357615247) (lf 129206509461643) (lf 131957302051020) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 12885639232) (lf 10403045515) (lf 10403045515)) (lf 129204361715851) (lf 7852499029) (lf 3162371)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 66524816023577) (lf 6241869899) (lf 3293511)) (node (lf 50029725442067) (lf 1630279) (lf 57731273252903) (lf 3219847)) (node (lf 35736342749201) (lf 14832738445) (lf 1990771) (lf 123155906297886))) (node (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 1540279456911474758) (lf 3490073)) (node (lf 47830433718279) (lf 103916399648939) (lf 53332555702301) (lf 3473751)) (node (lf 837756402579759250) (lf 127008023044231) (lf 13282160193960349040712) (lf 9664413712)) (node (lf 106113677910169) (lf 936862535504150670) (lf 139104664576213) (lf 16241279011)))) (node (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 1315106070263595042) (lf 132506252353741) (lf 1121530463204868280)) (node (node (lf 18143082831881) (lf 136353804124246) (lf 18143082831881) (lf 18143082831881)) (lf 102266796662930) (lf 66526963769429) (lf 3211559)) (node (lf 100615985488007) (lf 139101174472861) (lf 1695903) (lf 3457383)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 129758144512170) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 12482986042) (lf 110511187435657) (lf 110511187435657)) (lf 1515687) (lf 63228026216531) (lf 8389369917)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 101717107859607) (lf 123709622493337) (lf 3375425)) (node (lf 6789122479188201341064) (lf 614467) (lf 1013430876934635680) (lf 3178869)) (node (lf 10671579287) (lf 7315497035) (lf 62129722499121) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 128655746220096) (lf 13624369291) (lf 13624369291)) (lf 128655344099466) (lf 14832804051) (lf 3260675)) (node (node (lf 29139004497941) (lf 138555109113976) (lf 29139004497941) (lf 29139004497941)) (lf 12416639129) (lf 6107521051) (lf 3342667)) (node (lf 32437673615379) (lf 56630687948871) (lf 1612345848116068390) (lf 3416479)) (node (lf 35736342732825) (lf 43435743043599) (lf 134706483585203) (lf 131951999451166))) (node (node (node (lf 87420906365067) (lf 117661569302606) (lf 87420906365067) (lf 87420906365067)) (lf 16174686383) (lf 14564384979) (lf 3375389)) (node (lf 47832446984211) (lf 103366643826858) (lf 123709890928797) (lf 3277145)) (node (lf 33537051025429) (lf 1035945575462789254) (lf 136904835915977) (lf 131951059927056)) (node (lf 123705863938201) (lf 53331750412361) (lf 138554908754132) (lf 12483674170))))) (node (node (node (node (node (lf 548875) (lf 1425498) (lf 548875) (lf 548875)) (lf 123705863905425) (lf 62128917192781) (lf 1693419988130267192)) (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 16174817457) (lf 14430134471) (lf 3440927)) (node (lf 87421443301523) (lf 35738222026781) (lf 139103053652125) (lf 3375457)) (node (lf 103914654638235) (lf 5973352521) (lf 16175145161) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 12282355879) (lf 132505178546321) (lf 942187)) (node (node (lf 114910844559497) (lf 15704342618) (lf 114910844559497) (lf 114910844559497)) (lf 7852171315) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 7896026205551422750854) (lf 1581121) (lf 1585320401323098144) (lf 3178861)) (node (lf 1302559) (lf 50033081294923) (lf 68727060930637) (lf 138548666662936))) (node (node (node (lf 1812062219) (lf 131953878499386) (lf 1812062219) (lf 1812062219)) (lf 1908913) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 100617260679318) (lf 136903761928345) (lf 3547567)) (node (lf 7969822190145161560200) (lf 696387) (lf 16242229475) (lf 3375481)) (node (lf 18144022470681) (lf 14832738507) (lf 1657386792259289136) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 13825065027) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688294) (lf 14564368533) (lf 3449251)) (node (lf 116558702747794) (lf 136902151184537) (lf 68725987057755) (lf 3539279)) (node (lf 87421711769739) (lf 98531217821732469624815622) (lf 127558852821158) (lf 11678122000)) (node (lf 35736342700049) (lf 14027448523) (lf 133605831098546) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 15704899690) (lf 1204363) (lf 1204363)) (lf 8265006124671624773784) (lf 101553310987325458780586000) (lf 136905641238713)) (node (node (lf 113811198697611) (lf 138552290541646) (lf 113811198697611) (lf 113811198697611)) (lf 32439284424723) (lf 1777753) (lf 3178789)) (node (lf 100615985504407) (lf 35738221912093) (lf 1135030266232406172) (lf 3514795)) (node (lf 121506572230797) (lf 99135754527527676485877768) (lf 7315742819) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 133053121708086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15503646887) (lf 8855378520966094717072) (lf 876603)) (node (node (lf 7674638256168252850312) (lf 16912449626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 123709622509769) (lf 3359031)) (node (lf 84122774184073) (lf 1441187618644951072) (lf 15101305049) (lf 3285391)) (node (lf 1288047087694594062) (lf 99740291233316286277107722) (lf 132507057873101) (lf 102265050841116))) (node (node (node (lf 10403029131) (lf 12885450816) (lf 10403029131) (lf 10403029131)) (lf 1044936280432230536) (lf 6241820755) (lf 139104597409980)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 9150593986187708924056) (lf 3293509)) (node (lf 32437673631771) (lf 1745097) (lf 893029) (lf 3506553)) (node (lf 18144022437905) (lf 15906513101) (lf 132506990739632) (lf 113260301500446))) (node (node (node (lf 112160656171146) (lf 827459) (lf 112160656171146) (lf 112160656171146)) (lf 1450033) (lf 9003002018649834406036) (lf 3383707)) (node (lf 17044108140551) (lf 4094124083) (lf 68725987057749) (lf 3342675)) (node (lf 102815008776339) (lf 118210990497927) (lf 66528037642343) (lf 9664225296)) (node (lf 88521357631641) (lf 13893198023) (lf 112434676543674628493180980) (lf 737315)))) (node (node (node (node (lf 1543626759) (lf 16912859260) (lf 1543626759) (lf 1543626759)) (lf 417827) (lf 114912858284177) (lf 136905574121656)) (node (node (lf 7600770206283894702214) (lf 128657222615126) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 133603213631667) (lf 53332287348761) (lf 3309861)) (node (lf 118209782161559) (lf 106115557187741) (lf 1843359) (lf 3342691)) (node (lf 121508719730837) (lf 13490512009) (lf 130307900137643) (lf 10201284632))) (node (node (node (lf 110511187370119) (lf 12482797626) (lf 110511187370119) (lf 110511187370119)) (lf 127005338427527) (lf 1728595) (lf 8389566557)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 1396146674501730326) (lf 119311441666201) (lf 3522871)) (node (lf 119307280507017) (lf 106115489988768) (lf 15101272225) (lf 3482023)) (node (lf 10805829787) (lf 113263389532298) (lf 138554371817676) (lf 10469720092))) (node (node (node (lf 11476787339) (lf 123158187999296) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 6241820693) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953526455) (lf 6241869851) (lf 3375433)) (node (lf 32437539397643) (lf 47834058006599) (lf 1612345848116297798) (lf 3244411)) (node (lf 53328528793617) (lf 15906480269) (lf 7852679219) (lf 10604027934))) (node (node (node (lf 43432789794827) (lf 16241279043) (lf 43432789794827) (lf 43432789794827)) (lf 1369155862660481040) (lf 1540279456911474710) (lf 3522841)) (node (lf 47832447000599) (lf 103916399648923) (lf 68725987057693) (lf 3490135)) (node (lf 837756402579759242) (lf 1035945575865450695) (lf 136905372803303) (lf 123154966773776)) (node (lf 106113677910161) (lf 1712209) (lf 139104933028053) (lf 16643981347)))) (node (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 123709085556881) (lf 1024115)) (node (node (lf 114908697059465) (lf 138552827412566) (lf 114908697059465) (lf 114908697059465)) (lf 133053122240658) (lf 53332287332377) (lf 3309863)) (node (lf 118209782145159) (lf 105565801365660) (lf 123159665295518) (lf 3506535)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 129758144315562) (lf 128653061865496))) (node (node (node (lf 13490069641) (lf 123157785346106) (lf 13490069641) (lf 13490069641)) (lf 1368201) (lf 50033618214931) (lf 68727329366109)) (node (node (lf 5570256915) (lf 15704342629) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 136903762026649) (lf 3440961)) (node (lf 7969714099905612644488) (lf 680003) (lf 1859683) (lf 3277173)) (node (lf 10671579279) (lf 6241787981) (lf 62129454063665) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 131954281152576) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 16443416787) (lf 3285391)) (node (lf 86321931657363) (lf 16711622839) (lf 12765561280206010400794) (lf 3359055)) (node (lf 32437673615371) (lf 47834057990151) (lf 1612345298024710182) (lf 3383707)) (node (lf 53328528777241) (lf 1504246261309063238) (lf 133605898215603) (lf 133051511095326))) (node (node (node (lf 96216999387275) (lf 13825163342) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783057) (lf 119311441748167) (lf 3391773)) (node (lf 30238650327047) (lf 103366643826842) (lf 139103322218701) (lf 3359067)) (node (lf 51131384569883) (lf 1035945575865442438) (lf 16712016103) (lf 133050571571216)) (node (lf 106113677893777) (lf 62127843434569) (lf 138555110105300) (lf 12886327360))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033811040) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454617) (lf 53331750395921) (lf 1693419988130136120)) (node (node (lf 96217938927759) (lf 131955220676686) (lf 96217938927759) (lf 96217938927759)) (lf 16174686353) (lf 14430134423) (lf 3473695)) (node (lf 100615582834835) (lf 68723839311931) (lf 1135030266232471756) (lf 3440993)) (node (lf 86322065875085) (lf 7047094345) (lf 16712016073) (lf 11678187544))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 11745419399) (lf 132506252353681) (lf 942171)) (node (node (lf 6493974569610265067656) (lf 16107044954) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 103972048137830297449857048) (lf 3277107)) (node (lf 1253401) (lf 1441187618913452080) (lf 1585320401323032608) (lf 3244397)) (node (lf 17044242358287) (lf 58829174317131) (lf 68727060930605) (lf 86871887822876))) (node (node (node (lf 5033287691) (lf 133053390143546) (lf 5033287691) (lf 5033287691)) (lf 1515657) (lf 117661972979858) (lf 139104664395965)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 1515577) (lf 9150593986187843240136) (lf 3178821)) (node (lf 1269787) (lf 696397) (lf 16242262243) (lf 3424633)) (node (lf 18144022470673) (lf 15906480331) (lf 132507057856721) (lf 102265185058846))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 16443482325) (lf 3482023)) (node (lf 116558702772373) (lf 16711622809) (lf 53332555816989) (lf 3244369)) (node (lf 102815008792731) (lf 127007486189767) (lf 127558852591782) (lf 100065222246416)) (node (lf 53328528744465) (lf 114912858300559) (lf 2007157) (lf 12482723875)))) (node (node (node (node (lf 9799024774) (lf 16107552880) (lf 9799024774) (lf 9799024774)) (lf 8265006124671624773776) (lf 132505178595533) (lf 136905641107641)) (node (node (lf 96217938911367) (lf 14362034262) (lf 96217938911367) (lf 96217938911367)) (lf 63225878470707) (lf 66526426882133) (lf 3195173)) (node (lf 118208171548823) (lf 68723839311917) (lf 1135028616360984732) (lf 3539297)) (node (lf 103914654638229) (lf 14027399367) (lf 7315742795) (lf 10201096216))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 15503515783) (lf 8855446076609906966672) (lf 745531)) (node (node (lf 7674638256168252833928) (lf 15033213024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772698647) (lf 136904298930391) (lf 3424567)) (node (lf 101715094462613) (lf 106115288670369) (lf 15101305041) (lf 3375473)) (node (lf 1288047087694561294) (lf 129206509478091) (lf 139104127639757) (lf 105563585773596))) (node (node (node (lf 11476770955) (lf 113262583201856) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 6241853525) (lf 139104597278908)) (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 66524816023605) (lf 6241869907) (lf 3342661)) (node (lf 50029859676187) (lf 1745101) (lf 958565) (lf 3539321)) (node (lf 35736342749209) (lf 14027432077) (lf 132506990543024) (lf 117658348077086))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 1761367) (lf 3244303)) (node (lf 30238650343447) (lf 4094124059) (lf 53332555767837) (lf 3359063)) (node (lf 102815008776331) (lf 127007083520135) (lf 62129454243913) (lf 113259361976336)) (node (lf 106113677910173) (lf 13893197967) (lf 139104933028083) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 811043) (lf 132506252353743) (lf 136905573990584)) (node (node (lf 7600842271574514024582) (lf 131955757547606) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 133602945163411) (lf 66526426882121) (lf 3326245)) (node (lf 100615985488019) (lf 139101174472891) (lf 1761487) (lf 3359079)) (node (lf 121508719730829) (lf 14564335817) (lf 129207851638955) (lf 123155503644696))) (node (node (node (lf 13490004103) (lf 113262180548666) (lf 13490004103) (lf 13490004103)) (lf 127005875298439) (lf 50033618231379) (lf 8389566525)) (node (node (lf 3422724115) (lf 133055940280416) (lf 3422724115) (lf 3422724115)) (lf 1396146124410372118) (lf 136903762043033) (lf 3277117)) (node (lf 119309428007063) (lf 106115221553312) (lf 15101206689) (lf 3506545)) (node (lf 10805829783) (lf 128656552321162) (lf 138554573168844) (lf 123155772080156))) (node (node (node (lf 13624270987) (lf 12885729344) (lf 13624270987) (lf 13624270987)) (lf 102266259726474) (lf 7852433429) (lf 3195139)) (node (node (lf 1220629) (lf 136355683172466) (lf 1220629) (lf 1220629)) (lf 106115288719513) (lf 6107586635) (lf 3490121)) (node (lf 50029725442059) (lf 56630151028807) (lf 1612345848116297766) (lf 3342715)) (node (lf 53330676293663) (lf 8707854109071898132620) (lf 134706483716307) (lf 126454441230366))) (node (node (node (lf 43432789794823) (lf 16643981379) (lf 43432789794823) (lf 43432789794823)) (lf 12953460911) (lf 1540279456911376406) (lf 3244315)) (node (lf 30238650327059) (lf 103916399583387) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 837756402512576650) (lf 963883583378350214) (lf 132506789404873) (lf 126453501706256)) (node (lf 88521223381137) (lf 53331750412365) (lf 138555110105330) (lf 16912449571)))) (node (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 132505178579089) (lf 1024107)) (node (node (lf 114909770817679) (lf 15033172058) (lf 114909770817679) (lf 114909770817679)) (lf 133053390676114) (lf 66526963769417) (lf 3326247)) (node (lf 6715326495144419672198) (lf 138551351550138) (lf 1843297) (lf 3539303)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 1062978719843958954) (lf 131951596797976))) (node (node (node (lf 13490135177) (lf 12483076154) (lf 13490135177) (lf 13490135177)) (lf 1908903) (lf 102158438020455122562727954) (lf 68727329235005)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 101167352135846) (lf 136904298930377) (lf 3473729)) (node (lf 7969822190145161576596) (lf 811075) (lf 106994141370980030466244642) (lf 3309941)) (node (lf 10671546511) (lf 7315529805) (lf 1657386792527921232) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 133053792796736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315267629) (lf 14295916693) (lf 3293443)) (node (lf 117108257235091) (lf 136901614297241) (lf 1810525) (lf 3440975)) (node (lf 50031738740763) (lf 56630151012359) (lf 128108608413863) (lf 83572547584016)) (node (lf 35736342732817) (lf 1504246261309063182) (lf 134156727894226) (lf 136350046027806))) (node (node (node (lf 113809185431691) (lf 123159127523406) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607919) (lf 119311441748119) (lf 3522845)) (node (lf 47830836371463) (lf 103366643761306) (lf 123709890863261) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 15638257865) (lf 136349106503696)) (node (lf 123705863938193) (lf 62128917192783) (lf 2039929) (lf 1425475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff22a6c54d0b51 0x237e3b288dd84e6 0xd42470c3ff07b9 0x237c2e248e3872e) (w 0x239e3ae871691cb 0x1aec474c75d0d01 0x22e2476c1ab11d7 0xcaa477c8b10ada)) (q (w 0x128c3cf48f191d6 0x6aa479c8d3116a 0x19ac36148f582be 0x1c643a486848d87) (w 0xcb433486c091ef 0x51c17e48f98d12 0x23f63a4874691f7 0x240630288ff8d7a))) (q (q (w 0x1d243984903865a 0x241e2e289058e8e 0x158a484c3970999 0x12d41a8490b8a82) (w 0x243e4748744921b 0x1d1c488c7490e0d 0x181c48ac5291227 0x24662b68602922f)) (q (w 0x1d1248dc8e90e09 0x239c3a2491d8eba 0x15b448c8555123f 0x1b3438186949243) (w 0x1c6a491c3490436 0x8ec16049258cce 0x1ab2494c2c5124f 0x1d74397491d923a)))) (q (q (q (w 0x104420a83509257 0x1056335868a8823 0x1a44335c7430e4d 0x1b2a496c21b0b52) (w 0x19ae1a485a90cd6 0x2462497c25104d5 0x15b4139840b120e 0x24c614a82c0920f)) (q (w 0x24ce08882310585 0x1eea49ac5d70b31 0x1ed249bc8a709ce 0x1f1a49cc329060a) (w 0xb0249dc7c304a2 0x18b441d493d81d2 0x57c0d6493f8c56 0x23962b688e49283))) (q (q (w 0x250e0eb81d30ee9 0x1e4c27381ed0f65 0x149c24984a3111e 0x17124a2c1c30a52) (w 0x1cbc19685290c02 0x3a4a3c6bb0e0a 0x1d4435249498532 0x252e16582b08d4b)) (q (w 0x16fc4a6c92b0e2d 0xde42078350929f 0x15c2ce4951871e 0xc0c47d495384ce) (w 0x74407781ae92ab 0x25662d585ca92af 0x15924adc7430d95 0x12dc30c495d8466))))) (q (q (q (q (w 0x25862f785e292bf 0xcac475c8eb035d 0x218c18a884a92c7 0xc6c18c883292cb) (w 0xc6417e496592ca 0x25a616d813a92cf 0x1b044b5c70d0e15 0x1b824b7c52712db)) (q (w 0x1c3437149718e6a 0x1abe33286ae92e7 0x6a44bac91b0a4d 0x5a40b5800e8353) (w 0x1bf63ae86fc92ef 0x25e641d86211095 0x25ee41e83191175 0xcaa4bec9771075))) (q (q (w 0x13e41a8496f92de 0x12ac486497f89fa 0x2014049887c921b 0x5d400681729303) (w 0x5d63ae86ac82e7 0x1aea4c1c8ff0c0d 0x261e15a898582ea 0xad44c4c6690d65)) (q (w 0x1d24378498b8d12 0x11dc4c7c685131b 0x264e3ae86ee9323 0x1abc34249958e8a) (w 0x1a244c482b6932f 0x266e4c686de9333 0x226a4cec3e108ee 0x267e428881f0596)))) (q (q (q (w 0x1d624d0c9930e09 0x19a434447598eb6 0x215416588b89347 0x1c2c29349a59046) (w 0x24c13346698cd2 0xa4432e86a6934f 0x1b1c1a4465d8d26 0x86c33186969353)) (q (w 0x1a5e029826a8cc7 0x18624d5c5ef0c2d 0xc5c17e49ad847e 0xbf402c82fa935f) (w 0x5bc0b6800e9363 0x26d612882649367 0xcc24dbc2510b39 0x17bc2f049b984fe))) (q (q (w 0x26f63a286069377 0x1b724dfc5410b35 0x270e38289c18eba 0x1a1a4e2c5ef0c25) (w 0x27261f089c792e2 0x272e11485790acd 0x3924e6c9250de5 0x6ba0cac469032a)) (q (w 0x27263e188011392 0x22924e7c991035d 0x24fe49f88430c5e 0x27463e189cf1005) (w 0x1f324e9c7490dbd 0x211a4eac7cf133a 0x156a4ebc7bd060a 0x23e40d749d98ada)))))) (q (q (q (q (q (w 0x11dc1f0887a93b7 0x199433386f10dc2 0x27540d786850d0e 0x93c34b82fe8ccb) (w 0x21444ce884e8d2f 0x1edc0a7889e933b 0x2776127826693ab 0x17424a8c9510ba1)) (q (w 0x1cca4efc3970736 0x16742a349e18cce 0x124c40949e380b6 0x13ac44f49e59006) (w 0x16da275c7b71176 0xd3c21949e7879a 0x15405349e9869a 0x244c29549eb809e))) (q (q (w 0x27b63a886528a57 0x27be10d80070d1a 0x181a4f8c56b0c09 0x119407249f38946) (w 0x1954329800688cb 0x46c08b800e8ca7 0x19b435682b28cab 0xad448e86088cdb)) (q (w 0x27de181832893eb 0x27e616482cb0f45 0x27ee14283210661 0x27f63fc82cb0ff9) (w 0x181a4ffc41306a1 0xb344f94a01859a 0x14ae251852b13e7 0x1682358c6670d61)))) (q (q (q (w 0x1682501c05900b6 0x166a502c05500ae 0x24ac36e4a078b56 0x199e33386be9257) (w 0x99a504c5e70c95 0x199c3994a0b84a2 0x179c181864e8ccf 0x28362d5864a8e67)) (q (w 0x17e2507c2cb0f91 0x26141594a1188c6 0x8e41334a138652 0x1ac6358871a942b) (w 0x168c38dc5e70c99 0x286616a8330942f 0x93250dc5c90b65 0x119c3284a1d873a))) (q (q (w 0x1ba63a886e8943f 0x193a36cc7510db1 0x9b42e14a21862e 0xe541c9824c9447) (w 0x289e46f880e944b 0x2182514c9930e5d 0x1d2438c4a2b859a 0x172c12285ce945b)) (q (w 0x28c625f8350945f 0x181a519c45b06a1 0x92430b4a358932 0x91430c4a378c26) (w 0x28ee129826a9473 0x1b1a51ec7310b89 0x27b61a4800713da 0x143a51fc6470bf9))))) (q (q (q (q (w 0xcca520c317062a 0xd42521c3350482 0x14f42f04a458842 0x292614a82c4948f) (w 0x192a525c2950601 0xb243c34a4d88c6 0xf41a84a4f8ff2 0x29461c88376807b)) (q (w 0x142e285834f0a19 0x2012286c40b0a51 0x29563fd8a538c5e 0x1c3439b4a5782de) (w 0x296e14a892894b3 0x149252ec4670bbd 0x12cc3094a5f892a 0x193c40a4a618b0e))) (q (q (w 0x197632e821a94c7 0x229a532c2a50baa 0x263c23a4a678c56 0x4740074a698356) (w 0x246c2924a6b8232 0x6aa537c1ab14db 0xa542f24a7181e2 0xe941d589ec94e7)) (q (w 0x29de2a085de94eb 0xacc53cc997035d 0x29f6188832894f7 0x180a4c1c9830651) (w 0x158c2ef856b0bce 0x2a0614285cc94ff 0x2a0e23b89a10a51 0x1b9a542c1f90665)))) (q (q (q (w 0x256e206834912b6 0x2a1e21e843713d9 0x2a2626084bb06a1 0x2912518c4b91461) (w 0x246c2944a458836 0x1004546c1ad1517 0x5340d54a8f80e6 0x128c48a86089523)) (q (w 0x71c3c149158ada 0x28541354a938ebe 0x2a5652c870a942b 0x16fa54bc2950bc1) (w 0x86a204c56f0812 0xcac194826f059e 0x2a6e31088049533 0xbfc2e886450b6d))) (q (q (w 0x1794116829b0472 0xe3c22385650bbe 0x166c1bb834d0726 0x18bc3fd4a9d8a82) (w 0x15a2550ca5b153f 0x2a962b18aa3847e 0x188440a4aa78a82 0xd44555c5f31553)) (q (w 0x2a74242836b0bbe 0xec402d8805154e 0x342a085a10766 0x179412a829a953b) (w 0x2ab60068541153a 0x3bc24584ab0f0d 0x1acc1594aaf81d2 0x19cc2f1870d0516))))))) (q (q (q (q (q (q (w 0xb34245812b08c6 0x2abc3c3811f0946 0x178a339c7f90f86 0x19242364ab18516) (w 0x1fec2f9825505fe 0x4b4310862f102a 0x3433984ab0916 0x4b65568379005e)) (q (w 0x7443b280390f0d 0x1f0c28e812d03aa 0x4aa096c807100a 0x1bbc0e1875d0ce2) (w 0x3d403d84770382 0x1e1c0918041059a 0x200c01787f9001a 0x7c40e040418a32))) (q (q (w 0x270c1ee467380f6 0xe43b24ab38a52 0x17fc4f28ab30802 0x202c28c880306b6) (w 0xacc4c486f4956b 0x1ff255bc4771313 0x7ac1218ab9866e 0x2ad40e180390eca)) (q (w 0x200c4f2835b0082 0x202c403812d0a32 0x1062ff8801155a 0x4ac0e181cf1571) (w 0x11dc377875d0ce2 0x1e1c24c82cd0486 0x11e255ac101005e 0x1a1c37981b109b2)))) (q (q (q (w 0xf8c55dc6e10e6a 0x2ad401c876500e6 0x1f0c401810106b6 0x202c02085150a22) (w 0x1fe44028801155a 0x139c3d44041848e 0x1d9438280650a4a 0x1bc039875d00be)) (q (w 0xa2c1598a7b0d5a 0x7442ef85e30b26 0x122c403848d08c6 0x2ac2356c0ef0a22) (w 0x181c558c2b30bce 0x1d7438687450d66 0x126423b86ef0dea 0x3bc356880306b6))) (q (q (w 0x202c00687c3023e 0x1fe43c382cd155a 0x164c051805e8d5b 0x177c0e087650ba2) (w 0x1bc1fa8401101e 0xf7447085e70ad6 0x1b7c4f9860907c6 0x1bc43ae87490e8a)) (q (w 0x126407a84770dde 0x200c091880706b6 0xb3435685190a2a 0x2ab4405800d0f0e) (w 0x19ec0bf40a38ff2 0xbfc34083030eba 0x139c2c9829b0356 0x1ea42ef85e3029e))))) (q (q (q (q (w 0x35e06b80e108d6 0x72c0a280e10f51 0xbf43fd41238386 0xacc18182ed0516) (w 0x1c3435d86b30652 0x6ac34086890eba 0x27f433dc7a9029e 0x51410181f70ffa)) (q (w 0x35e3fc812301ae 0x29c05485c90851 0x178c1458a7a8b93 0x66c2e4846700de) (w 0x75c33d834f00ca 0x4bc09982e10ffa 0x1fe400680d7058e 0x271c0d740d7900e))) (q (q (w 0x1cc20081d507be 0x201c24580d70eca 0x20042888aaf0956 0x271c0d5412f8ff2) (w 0xfd40a781c907ba 0x3843fe853b0f52 0x50c09e82e108d2 0x271c1f1467b8976)) (q (w 0x8143b28073035e 0x4041ad867b0386 0x4bc401851d024a 0x202c3fc800d0f86) (w 0xde440280a30082 0x4ea097c801155a 0x1ff43d482e101c2 0x2acc0e181eb03c2)))) (q (q (q (w 0x201c33987650802 0x78c292467b8a2a 0xa2427287a90ffa 0x1724056881500ca) (w 0x100440787650b56 0x1b7c1ee88e107ea 0x1bc43ae87490e0a 0x6dc0df84770dde)) (q (w 0xd6c4f2867b01d2 0x146428a8803100e 0xd3c02080a3025e 0x2004556880b06f2) (w 0xaca020c5ff100a 0x2ac44f940a38516 0x1d7438687450d66 0x3d423b86ef0dea))) (q (q (w 0x200c403835b0932 0x1ab416685190a2a 0x1fe4556880b0f0e 0x144428c812c825f) (w 0x136c26981a8825b 0x1d94039840103aa 0x122c557812d01ae 0x144425587c3100e)) (q (w 0x4bc02087f90a32 0x20045568379100a 0x100c2e8880e81af 0x74c55c412d87ea) (w 0x90c09689c90386 0x1d94039824b048e 0x6a63e188010072 0x6ac0dbc9970565)))))) (q (q (q (q (q (w 0x53c0e4828b0cf7 0x11ac3fe87a90bc6 0x4f416382e101c2 0x16ac40a46ad8286) (w 0x289c4e4c621132f 0x1ff44fe807313b6 0x70c10282070eca 0x40425d81a90d5a)) (q (w 0x343e1851d024a 0xde4402812f0ff2 0x200406b880306b6 0x10220d4caad1016) (w 0x1b5c407870d0e6e 0x92c121838d0ba2 0x29d4215857107f6 0x3a407d81030ce6))) (q (q (w 0xd3c40487e30ffe 0x201c400835b0892 0x1ff2017c02f0a2a 0x2a0c4a2833703d6) (w 0x1d9420082470486 0x1bbc3ae87050072 0x1fe42d1802f08ee 0xde4402812f0082)) (q (w 0x202c400880306b6 0x145440389e5155a 0xbe2ff80d70352 0x203c05682890ff9) (w 0x14942b683f503c6 0x1c1438e85550a46 0x1d74386853d09ce 0x1bbc37a85a10f52)))) (q (q (q (w 0x172423b804f00ca 0x7c4339807b01d2 0x1454403880106b6 0x14a404d83e080f7) (w 0x1b5438286df071a 0x1c5c38c875d0e92 0x1c0c389853f0aaa 0x1c53a865f0ae2)) (q (w 0x10041ad80fb0206 0xc6c27288148137 0x1c1417083330a46 0x7843ae87fd0f52) (w 0x2a0c37781c303d6 0x1d94200809b08ee 0x201c4f2802f00f6 0x200c1ad81a90a2a))) (q (q (w 0x17fc020812f01ae 0x174c40487e30ffe 0x10c224834f0b16 0xde4400880b0ff2) (w 0xaca017c805155a 0x15542b58615058e 0x1bd438686b30e3a 0xa2c3fc804188ee)) (q (w 0x12f407a878680f7 0x12a4401835b00f6 0x178c29e8a37091a 0x202c3fc85f10bbe) (w 0x26e4cb880e80f7 0x35e37889110a49 0x200403d802f1025 0x1bc1f9402f955a))))) (q (q (q (q (w 0x146c54189d107ea 0x144c40385171006 0x1c3c20a8a7081f7 0xfd43d48529029e) (w 0x1fc02f83f300ca 0x74440285171006 0x146c3e18513100e 0x6ac26c847480bf)) (q (w 0x1b143ae868b0dde 0x404081c70f0e0a 0x1434272809a825f 0x17c3b2812f0a4a) (w 0x123425e878703a2 0x17c42ef8593146e 0x1f0c2898807100a 0x17e28b88030a36))) (q (q (w 0xfd420c8915101d 0x201c0e8807f07e6 0x6a628d87c30a26 0x1bc23a898f12ad) (w 0xfd420383f3150e 0x4bc294438d8202 0x6a43b2838d0bff 0x74407d835906c2)) (q (w 0x20243f187ff059a 0x144c40388050086 0x200c28d87c30202 0x29642df41a98a2e) (w 0x14a4407870b0ada 0x1fc1f983f50832 0xe3628988071016 0x19ce23a898f035d)))) (q (q (q (w 0x101c1f98a8700de 0xe343b285ff07ea 0x1ffc07d835906c2 0x10c2d188090fc6) (w 0x144c40388051016 0x200c28d87c30202 0x29409d40438a2e 0xb8419b80e107e6)) (q (w 0x1d943fe87a900fe 0x70c0ea81d70396 0x27940d487870086 0x145c405805f1026) (w 0x144c403851b0f86 0x145c28d837b024a 0x2ab43fc800d005e 0x1e1c0e885fe805f))) (q (q (w 0x17c451b848d097a 0x17e54581aa8087 0x296199831b13cd 0x1ff43d4841905c2) (w 0x7540eb81cb0eca 0x6a43c3805f0386 0x202c021881313ca 0x4042898807100a)) (q (w 0x145c401851b0f86 0x145c1bd83f307ea 0x14c0a38aad0ff2 0x12a451b4043805e) (w 0xffc2df40fb8be2 0x16ac407856d0353 0x1d743978621102a 0x1722203c5a30d02)))))))) (q (q (q (q (q (q (q (w 0x7443b287870072 0x101c0d581c303aa 0x201c55780fb1026 0x146428887c3100a) (w 0x1726400880b069e 0x12f43c380f50081 0x178c1458a37091a 0x1063fc880b0be2)) (q (w 0x4042ffc9910355 0x1f0c0b287a88d5b 0x147236ac1d103ba 0x1f0a36bc51f034a) (w 0x26a36bc6d714ae 0x1c742aa86210ada 0x14ec27c8aa88137 0x10f453a83dd07ea))) (q (q (w 0x1dc0e1848d092e 0x6c40d5847708f2 0x1c3434486e30dea 0x20143e181010136) (w 0x204c36b88070a2a 0x1724401835b0082 0x112440487e30ffe 0x14c02681470ff2)) (q (w 0xbc02c85a10a7a 0x202c021880106f2 0x2a84402402f955a 0x10e12a8a4a8083) (w 0x57c0d580e90081 0x10c20387c30ff6 0x201428888070a32 0x122a020c5171002)))) (q (q (q (w 0x17263c381150956 0x202c1bc804103a2 0x14643e18517005e 0x3ec4098511100e) (w 0x1a262bc85648083 0x177c2f985b7045a 0x14a2378c34f0a82 0xa5454f491187f6)) (q (w 0x118c4c8c5e3128b 0x265e40280e90916 0x1f0c4cb84070355 0x144440388050a32) (w 0x101e0a385171002 0x10420386d50b91 0x201c07d881306f2 0x1bc440585170a22))) (q (q (w 0x72c3d44041805e 0x1c4c29f8554880f 0xbc0218a548b93 0x1b54078805e8087) (w 0x28dc24684bd0f0e 0x265e3e181470be2 0x168c1c689c90865 0xe362898805069e)) (q (w 0x2924e4c31b0665 0x1ff43d4841905ae 0x75c0e587870eca 0xe340e186d503aa) (w 0xfd44cb881313ca 0x144c1f987c3100e 0x29602988030a36 0xe362f1829514a9))))) (q (q (q (q (w 0xcdc16082070241 0xc8c2db828505aa 0xa542f182fb0be6 0x2a7c28a834f12ee) (w 0x3436b8807100a 0xdec02180a500b2 0xbe01786f10082 0x2014020caab0bbd)) (q (w 0xbe01785910087 0x25242f285930601 0x2a6c40a40a594aa 0x178c36ac5f30b23) (w 0xbc00780a5019e 0x2961bc848a805f 0x205436bc3190f51 0x298c378c4e509ce))) (q (q (w 0x4bc292899789ca 0x74454f82950ff2 0x274628d88050f86 0x2744400838d00f5) (w 0x12f423088070f0e 0x200c51b848d1462 0xd3c2f880fb0bc6 0x75c163898280f7)) (q (w 0xc5411587fd057e 0xc042f3830302e2 0xa542c985e305f6 0x1f0c005800914e6) (w 0x274616d82c2871b 0xe3454f4a558456 0x137c4cb438d900a 0x4be0978524932f)))) (q (q (q (w 0x295e17083151509 0x72c3c387fd0f52 0x265c09781d103ae 0x1fe452987fb1556) (w 0x1f0c40389e5071a 0x146c2898803100a 0x1e1a529c8130a2e 0x29ac1c684a314aa)) (q (w 0x201c28c802f0012 0x2a542df438d8a22 0x265c2b683ff0a4a 0x20542d585f3101e) (w 0x48a52cc5a30c42 0x1ff4255803105c2 0x7540eb87870eca 0x201c28c87c303a2))) (q (q (w 0x29643fd41238a22 0x7dc0364a598c5e 0x1d9414380ab015a 0xfd41ff8401101e) (w 0x1c2c14d89970a4e 0x178c29e809b0e1a 0x7c0128aab0bbe 0x1e1c089848b06a6)) (q (w 0x48c52c848d0946 0x14444028807071a 0xbc0058009069e 0x8ac52440ab9002) (w 0xe3636783488247 0x2a7a367c13f0f0d 0x201428e86550246 0x298e3fc851f0012)))))) (q (q (q (q (q (w 0x20401882870159 0x10043c3880f0eca 0x148c07a83f507fe 0x1c3437a870b08ee) (w 0xd6c52c809b0386 0x14f414d8aab132e 0x147455585df0bc6 0x2004401800b100a)) (q (w 0x1492040c2ad0a3e 0xc6c5424407880e 0x27940408a6294b3 0x2aac2f140819026) (w 0x298e4028a9f052a 0x10604d853d0081 0x2a429d84fb00d9 0x1cc3b282050062))) (q (q (w 0xf741f183f500de 0x126421e878714ea 0x11dc23c848d092e 0x10438686e30dea) (w 0x1f0c53187f90202 0x2044038515100a 0x2004055880306b6 0x1ffc03d881314a6)) (q (w 0x11241a788090fc6 0x202c01780110012 0x16dc11786888083 0x15042ef85f300f7) (w 0xbe0178041069e 0x1822020c1150f0d 0x203c2b68555123e 0x253c2aa40819016)))) (q (q (q (w 0x3d40f48a828157 0x15b41ff80aa8d13 0x253e38686f48dc7 0xcda529c2551291) (w 0x24142df4a6385c2 0x202c407856d1232 0x1ad636286b49517 0x2a2a556c2df0c2d)) (q (w 0x148a545c80f07fe 0xfca557c5bf152a 0x2aa21bdc51706f6 0xbc558c3510b5e) (w 0x2ad614a87f8805f 0x28da017c02f1009 0x28a42394ab988ba 0x28a61ff835b0b7e))) (q (q (w 0x2ae255ec1010355 0x1b1a55cc3511462 0x1b1e1a487110ea2 0xd4455fc5af0b21) (w 0x1ff2560c02f0882 0x2b0e0e181d7066a 0x17b436687030e7d 0x10141538ac58692)) (q (w 0x10242df86030c12 0x10262b6872f0e8a 0x3a40808aa10ff1 0x10243ae86ef08ea) (w 0x200428d87c30c42 0x204c4f2856d1452 0x116422e8805146e 0x200c55f83510892))))) (q (q (q (q (w 0x174c40487ff1582 0x202c01784350b46 0x15b42aa4409901e 0x14ec10287649453) (w 0x144c40083f5025a 0xfe41fe86c6825b 0x1cbc04d85bf0a7e 0x1bbc37a875d0e1a)) (q (w 0x162c40487e30ffe 0x4b204dc56d0b46 0x1bd62df85c104da 0x874550c2410585) (w 0x1c5c1ee855b025a 0x1bd4397875d0dba 0x4043c38a750ff2 0x126407480ff01f2))) (q (q (w 0x26c2398479092e 0x116c40985890ada 0xd4455c844908b2 0x20243f187ff157e) (w 0xbc21a85a30ba6 0x14543e18805101e 0x200c289880106b6 0x202c20488070a22)) (q (w 0x1e1c1448a628137 0x7540e887fd0eca 0x11d207cc1c303ae 0x16ac2c840ff931a) (w 0x186204dc09b025b 0x15f42b284098476 0x2afe11685649573 0x116451b4ac18afa)))) (q (q (q (w 0x2b1e2d785ef06a2 0x2b261da800906ed 0x2aa2365c6cb0691 0x2b1e402802f158e) (w 0x2b2e2b2802b06ed 0x294c54f4acd8ac6 0x15041f683710b42 0xffc2b585be87db)) (q (w 0x17841f68801159a 0x1d743978ab108ba 0x200c4f284730dde 0xbc21a85a3090a) (w 0x2b1c5528353101e 0xfb6402809b0a82 0xa6a558c485005d 0x16843278ac785e6))) (q (q (w 0x116c1da807b0bc2 0xb0c223834f08ba 0x924004800b0052 0x144c5668377047e) (w 0x1504552802f1562 0x4b41f688070136 0x26e2f7864a805f 0x53c3c380ef00bd)) (q (w 0x1ea424684b70396 0x17bc04d8505146e 0x2642096c621102a 0x1fe431088150bde) (w 0x200440283ff025a 0x146428b88070f86 0x203c1a8802f0a22 0x15bc38185c8825b))))))) (q (q (q (q (q (q (w 0x540038a870cbe 0x11cc23b83ab087a 0x1b7437788e107c2 0x1c14386875d0e3a) (w 0xffc1ad85230e16 0x11dc078878687db 0x11dc4d085228adf 0x2402a837a8b93)) (q (w 0xbcc1f682571002 0x12342ce8805100e 0x137c1e283cb09fa 0x26c32685e3146e) (w 0x200c54d88150bde 0x20243f187ff025a 0x202c017858b0ba6 0x4b640783510772))) (q (q (w 0xd5c1bdc6cd0691 0x14f434a85550e06 0x17a42f585df0436 0x1d3438e89190bce) (w 0x148c2d3870b0e1a 0xd5e1ff856d155e 0xfb62f3853d0bbd 0x23822d3c5fd0bbd)) (q (w 0x97c51e45e989a6 0x1d1c2d487490bd7 0x1d443018a8b0e4a 0x14fc2ef87110bce) (w 0x20243f187ff0a7a 0x202c2b6858b0ba6 0x192a2d4c80f07fe 0x1d74382852309be)))) (q (q (q (w 0x155449087170bce 0x203c1ff880b0ada 0x246426f8a088e23 0x264638287450a46) (w 0x20041ad85a90e21 0x1794179859a9413 0x97c3354a3d8a7a 0x171424f849b0cd7)) (q (w 0x1ffc39789910b7e 0x264640a856d1012 0x148c54dc9130c05 0x194432684df0bce) (w 0x2b3e4fe83289563 0x1c3407486c11492 0x53c0e5870b0356 0x1bc43d487fd0a46))) (q (q (w 0x2ac41818319062e 0x15b42d48557043a 0x1fec38b8681102a 0xffc4c8875d0c5e) (w 0x16a6407880b0b16 0x3c1d882550b39 0xd4c24581130212 0x1c0c389853f0aaa)) (q (w 0x126c3c383490d9a 0x16a424684a3093e 0x1f8c3ff862f0ff6 0x1c5c2b685d31012) (w 0x203c1ff89910eba 0x18842c5880b0772 0x201c3e18801100a 0x204c28885190a2e))))) (q (q (q (q (w 0x178c179864c8b53 0x137c282840695a3 0xc64378840695a7 0x1d243838ad30ca2) (w 0x2b442f386030e8e 0xebc3e1859d153e 0x2054504856d0a36 0xee440589e50c42)) (q (w 0x16a44018813101e 0x166c17987fa880f 0x248429e862f0bca 0x1ff40e48a988e8f) (w 0x1fec18c83170f52 0x1c5c3ae86bb0c5e 0x1a54389853f0aaa 0x123c1a486cd0e06))) (q (q (w 0x179c1818747092e 0x20544bf864b0ca2 0x20043e1835b0c42 0x101c40385130a2a) (w 0x174c40487e30ffe 0x204c2b683b90b16 0x16a4401880b101e 0x20140178351025a)) (q (w 0x101e20f85ce825b 0x26c1e585830b95 0xf7c4e185268b53 0x1b3620081d500e6) (w 0x2aa238bc2df1261 0x4b41a8802f0b52 0x53c36b87fa8b53 0x134c1ef46d782be)))) (q (q (q (w 0x1c1437087478a4e 0x1a04343875d0e6a 0x205432886d7035a 0x1f0c0ea80730c42) (w 0x10dc53a46818a32 0x11cc2b88019087a 0x1bbc2aa855d07ba 0x1c343ae871d0dba)) (q (w 0x148c2e4870b0e0a 0x24f44fe401986b6 0x7ac4c18a83058e 0x179c2ec83030ffa) (w 0x1ea432586510636 0x6427284e7102a 0x1a0440189e506b6 0x166440387650a7a))) (q (q (w 0x29141e5841f1002 0x28bc1fa840f0786 0x1f8c3ff85a91026 0xd44405802f1012) (w 0x1a1c0d6412d825a 0xf842b8c6e10e6a 0x4b440245a980e6 0x1a062308a36825b)) (q (w 0xbc31088150136 0xaca36ec12d0be2 0x1b7440246e18202 0x1bbe56787fc8dbb) (w 0xed22d2c5a5155d 0x1cd62cd859900ba 0x1d264058a29101d 0x15b41ab83ff0b49)))))) (q (q (q (q (q (w 0x27f4169804086af 0x18f449040418ffa 0xd5e1ad83570dc6 0x1d2447089d30e31) (w 0x13e432545a5901e 0x2aa238cc5f30c7b 0x20523aec8050c7a 0x1ffc40783570e22)) (q (w 0x177c29e88090fc6 0x20521abc80b06b6 0x6426f84e50c96 0x1c4640487e30ffe) (w 0xd5c51783f5100a 0x20043ae880713ca 0x14f440188131016 0x25143fc43578bbe))) (q (q (w 0x140c3d481cb025e 0x188440a864b09be 0x20143e1880713ca 0x178c1ab851b0a26) (w 0x200c017812d0dba 0x122a097c12d0daa 0x1d240d5835301d2 0x1c34362871d0d16)) (q (w 0x72c293870b0e1e 0x1b5c26f84610f52 0x2054326864b0a06 0xd5e40783ff0c42) (w 0x1fec18b82950ddd 0x1c2c38686c10c5e 0x192c18184df0a4e 0x3e431088150c9a)))) (q (q (q (w 0x178c1ab8a2f07ea 0x14f455587c31026 0x201c40088050e6a 0x4bc28885190a2e) (w 0xbc096834f0dba 0x4be4bf864a825b 0xbcc12b43578b22 0x1b563288aa88d17)) (q (w 0x10a36ec3f50a51 0x1b52021c12d0a82 0x26fc2f2805d0d16 0x10c1a88805078a) (w 0x4b401785410b32 0x4b62ba85ca8087 0x11ca2bac21d0aad 0xb4c4c1468b932a))) (q (q (w 0x1bbe03981ac8dab 0x1c2e1608027057d 0x185a386c0730ec9 0x314072475d85b2) (w 0x25161928a26927b 0x15ca4e9c467147d 0x153c2f645738a96 0xd9619c83648bdb)) (q (w 0xa421d6c33b0759 0x84c1104291842a 0x10fe19e843e8443 0xd8a109c2130445) (w 0x85c29f42238672 0xd8e0458a3a842f 0x299229fc11114a9 0xcf45434a098a9e))))) (q (q (q (q (w 0x1a2624a8688944f 0x1a00cc4930031 0x1984003465f8cbe 0x195e32b80068cc3) (w 0x1a32cc659000d 0x1a3410d40078cb6 0x1a36347821a8cb7 0x86a347c6910435)) (q (w 0x1a5410d46918d26 0xd2636483488437 0x18c2349c7550c61 0x1d6c33e46318eae) (w 0x19d636286748cfb 0x1a6233fc6c50cfd 0x1d4c32b46958ea2 0x1a363a9868c8caf))) (q (q (w 0x1baa1a4c7530691 0x1d0c32c46998e86 0x1a3e3a1868e8cb3 0x1a362c7430d95) (w 0x1cb434840078e5a 0x1b2638186d28d23 0xdea32fc7030cbd 0x1ae433c437b8e06)) (q (w 0x1a7e35c869e8cf3 0x1982355c6b90d55 0xcfc10b46618d72 0xf3450d42178a92) (w 0x1ae610a8a088a93 0x2a3a365c05913c5 0x27342aa46d383aa 0x1c0e0978aa88dd7)))) (q (q (q (w 0xbc1a8845d06ad 0xbc38143578086 0x125c247837a8e07 0xf742dd86f48e5b) (w 0x25cc39887870656 0x1c7451684990d86 0xd6c3a489210e3e 0x144440185131002)) (q (w 0x16ee405880f0ada 0x85a345c68b1231 0x123439685bb0e26 0x202440785890d16) (w 0x144c400835b0ffe 0x204c40585111006 0x1ea43fe81c9145e 0x17bc1818319062e))) (q (q (w 0x18843fd881505fa 0xe8c1e183c50c5e 0x1c0c2f385d70b32 0x10d4017858b0ba6) (w 0x14543e188050772 0xd3c22380d301a2 0xd5e288804306ae 0x34c0078373088d)) (q (w 0x2c1bb8aa28b77 0x2b341da834f088e 0x166402e85110a26 0x10c1ab8541137e) (w 0x941bc4357805e 0x1c0e18283288deb 0x20123a1c3d10b9d 0xd5e1ab880d0c56))))))))) (q (q (q (q (q (q (q (q (w 0x28ba3a8c2d30659 0x16412c47538b62 0x1d5e06689288eab 0x1d6e17e805902e1) (w 0xc024e6c17105f9 0x199c2e149e384b2 0x197c3544a098656 0x181c4ca84749437)) (q (w 0x28ee47e8608932b 0x2af251fc6b50565 0x116c52e4a55829e 0x178422e85e494bb) (w 0x18f62d9863c94cb 0x66a53ac16705f9 0x27842e14a87809e 0x2a660668446951f))) (q (q (w 0x178a554c0d3088d 0x23fc3044aab8bfa 0x172c136856b065a 0x19843764acf8b9e) (w 0xa2c21a85e295a3 0x2b561168a4895a7 0x100c2b8c57107bd 0x53c5384ad780e6)) (q (w 0x291e1458a4695b3 0x2b6e14b81170581 0x3fa56ec62b1019 0x194207fc6850932) (w 0xdcc0074adf862e 0x2b8e0788a6895c3 0x2652572c6c30651 0x189c402499581ea)))) (q (q (q (w 0xf72574c81115cf 0x288a575c5bf1256 0xc5c32883350b46 0x2bb60d587c29447) (w 0xb1c02082d30d9d 0x2a9440546cf8ffa 0x9b4163833095df 0x2bce0a787a895e3)) (q (w 0x11d207fc0f101fd 0x8c0074af581ea 0x2656166899495ef 0x181a57cc5ab0e69) (w 0x2bee3a283290e66 0x2bf637b89930d86 0x1c8634687210ae5 0x2bbe1a9835b15dd))) (q (q (w 0x29c24e3c9c70ddd 0x16cc3254aff839a 0x199c2e24b018bea 0x34c3ab4b03865a) (w 0x237c3a887868eaf 0x70c10081fb0ffa 0xb5c542475183fe 0x67c06180e2960b)) (q (w 0xf142cc4b078346 0x2c2e1fa85ca9613 0x202c51783f50e21 0x204c29e85410bae) (w 0x1cd2388c043005e 0xf2c5064b099612 0x1942586c5d7145e 0x2bba587c4df0de2))))) (q (q (q (q (w 0x2bbe1ad880b0a82 0x2c46021843508e6 0x150412a8ae11549 0x10c222802f137e) (w 0xc5c0ca86ce95c3 0x179c55886090c96 0x2b8440589190ada 0x23f45888803088a)) (q (w 0x148c38287071326 0xbc409880f07fe 0xf0c51741958086 0xbc367c7350b32) (w 0x2c345198a0c9563 0x2c3c0ca8ab10bae 0x1fec406802f0086 0x2014400862f0c56))) (q (q (w 0x201c3138811102a 0x14141a84195900a 0x2c4e3288a338a06 0x75c3d487fd0636) (w 0x2c4c3d44b158396 0x137236bc14f0dae 0x6b43a483db0dfa 0x2c5436b88e911ce)) (q (w 0x202c28c87c31322 0x204c4078ae107fe 0x10d401788151002 0x10c22083510772) (w 0x2c345584b13901a 0xdec38982171626 0x10c22083510772 0x18ac3fd880d005e)))) (q (q (q (w 0x20143ff88090c5e 0x204c24d849f13ca 0x2c4e40a8ae71022 0x2a7a58bc02f15b9) (w 0x2a7e4088b17161e 0x201c0ca8ae71626 0x24b20cac815100a 0x18242e2825f054e)) (q (w 0x24b648c856d155e 0x131c1dc8ae11016 0x2034021845906a2 0x2044317862b0ff6) (w 0x1c1c4f088fd0c4e 0x1f8c40485230e12 0x203c1ff848d1026 0x8b44e84ae7900e))) (q (q (w 0x2b9c3138a9e93a3 0x2a7e40a8801100e 0x10a526c4611499 0x18ac4068ab1161a) (w 0x204458b8a4d06a2 0x65454f88150c4e 0x7a41944195900a 0xdac2bb8562953f)) (q (w 0x146407c87c28aef 0x2c4e144833495cf 0x1cd258bc31b0ff9 0x15042bb4b198696) (w 0xe4c1c785ca8aef 0x173c1cc85cc9637 0x2c7e14485d0963b 0x1662590c5410b4d)))))) (q (q (q (q (q (w 0xa9c2f64b238a82 0x11042ef4b258c12 0x2c943014b278be6 0x11c00a8660964b) (w 0x1bb400ac3e107ba 0x11cc23b80b9087e 0x2ca60fe83348173 0x1ff43b28283066d)) (q (w 0x2cae0e181e303c2 0x13de362870109ed 0xf841ee80470759 0xeb61e480a8808f) (w 0x2cac3fe82e10f0d 0x2bb2380c1e303ba 0x19aa576c0e9021e 0x15b42df85c50782))) (q (q (w 0x19ae32185ca8783 0x2cae194896d0a49 0x10a596cae50e1d 0x67a597cb21069a) (w 0x5436d4b3180ca 0xb6c1604015808e 0x2cce2f38a208db7 0x159259ac5e70bc1)) (q (w 0xbf259bc5690726 0x256259cc5e30c8e 0xffc4078b3b8b0a 0x2c2c2944b3d87ea) (w 0x16ac49a8a0c9617 0x2cfe03a89ec926b 0x2ac25a0c0191015 0x134c29147118e22)))) (q (q (q (w 0x26344b8870707ba 0x2d025a1c4730de6 0x1cd4587853d0a82 0xf643f187ff1012) (w 0x294c54e4b0f900a 0x2cdc14c822f001e 0x8be02185410bca 0xd6c2b683ed0155)) (q (w 0x203c117880b1516 0x2cf458785a30b56 0x2ac2055c0430696 0x16ac50685d71632) (w 0xffc5778b42845f 0x2ac21a822f101e 0x2794401881307b2 0x189c408862f0ff6))) (q (q (w 0x18ac4068621102a 0xf1439a40ab900a 0x19321f6c5411646 0xc640b382fd0bb2) (w 0xd2c1a685090e6a 0xf642d587111517 0x158a388c8050a3e 0x294c2c9880b06de)) (q (w 0xbfc17e856b0ada 0x168c3248167155e 0xd2c1a68a8b0a12 0x148c38289931622) (w 0x1474388880f07fe 0x205440680ab09be 0x188431587fb1022 0x2794402862f0c4e))))) (q (q (q (q (w 0x147c40983d91006 0x1a5634a82208157 0x1d042a683471649 0x97c15386630e56) (w 0x23f42e289190c12 0x2abc384870713c2 0x6aa153c56d0a46 0xe6c4ac471192ea)) (q (w 0xb341594a8b872e 0x2a7614582950ff2 0x2abc2c7858d0b49 0xffc3f18809054e) (w 0x1636407880b0ada 0x1cc439f88fd1649 0x138c27083c106f6 0x1b1a1e0c56d054e))) (q (q (w 0x1b8c5758217074a 0xca22c7c3ff0ada 0x1ff44fe81cb1202 0xc0c18c83170f52) (w 0x169632586510bce 0x1d242a68a2d0bd5 0x1b1e2bf890a8bd7 0x148457646e386d6)) (q (w 0xc640cf452189aa 0x1ea43b2816b00ca 0x149c0e1870103aa 0x1cdc20a896b0a42) (w 0x1fec2d185bf0e72 0x1f0c31088150c5e 0x1c344ed410f821e 0x9b414380e90082)))) (q (q (q (w 0x2c7457387fd0916 0x10c18b8a8b1636 0xf642d5822f0ca2 0x1b6c106422f9026) (w 0x176c18c83170b4a 0x202c32586510ada 0x2b840178195090e 0x205428f88130086)) (q (w 0x65640785190f86 0x44c2d2810f001d 0x18bc3fd8109022a 0x128c3c38621102a) (w 0x85c2ba802c821f 0xdec1ef871300de 0x18ac31384e309a6 0x1ff2106c8e71382))) (q (q (w 0x70c0eb814305c2 0x202401a820d0a4e 0xbea106c37f0ffe 0x148637889970bb6) (w 0x1d944b2816b1661 0x1c040ea81d70f52 0x95429085270386 0x1cdc4b5820d001e)) (q (w 0x1fec2d185bf0e5e 0x188431388110c5e 0x14861ff862b101a 0x148432585d70e69) (w 0x14643e1848b088a 0x2034371880b0696 0x204431088150c56 0x14861ec88050c4e))))))) (q (q (q (q (q (q (w 0x16942ec89271491 0x163c2d1864b0e6a 0x1e1c087852106a6 0xf04246849b0946) (w 0xdfc371880b0ada 0x203c1ff81950696 0x202428c87c3045e 0x204c1ec87e30ffe)) (q (w 0x188440a862f0ff6 0x189c408862b101a 0xd42087c0ab100a 0x10c5588441161a) (w 0x175c32641958b56 0xf060b582fe845f 0x85c2f5452184aa 0x163c1bd87130e52))) (q (q (w 0x15b424f849b0772 0x1104405858d06a2 0x1ffc404804315c2 0x18bc3fd86211026) (w 0x189c408862b101a 0x13722c6c80f07fe 0x23a437e81ad07b6 0x202c1ff83b91322)) (q (w 0x11041f6880f06a2 0x163458a86d7086a 0xf64021802f032a 0x205431388111026) (w 0x2014315880d0c42 0x14643e1810f09be 0x1aec19641958156 0x2a0447487fd0082)))) (q (q (q (w 0xbf40a381ab0b0a 0x122c13685d901d2 0x2c7407c87350c9a 0x204c2d58b1b1516) (w 0x3a020c3190696 0x35207cc1130212 0x3c4a4816901ba 0x1e1c07c848b06da)) (q (w 0xffc153848d0946 0x1f8c4048041101e 0x14643e184df1026 0x189c40886e31016) (w 0xc6429083d90156 0xd2c2848621102a 0x43c0ca834d0a3e 0x18bc3fd862b101a))) (q (q (w 0x8bc39a4041900a 0x1e1c4b5820c845f 0x126c251872f0e6e 0xffc2b682a70b7e) (w 0x8bc2d185ab101e 0x1214243847b001e 0xc642908041088a 0xd3437185091016)) (q (w 0x14643e181950696 0x2054406810f09be 0x188431587fb1022 0x2ac402862f0c4e) (w 0xf643f188090a3e 0x13042b740419026 0xd6c23b40ab891a 0x2034485880a821f))))) (q (q (q (q (w 0xf7c1f083a906b6 0xe641c7876500e6 0xafa0cac3f50846 0x27f410e820d852a) (w 0x239c196855b058e 0x77c39c872f0d86 0x1d943fe88e511be 0x3cc110422f8ada)) (q (w 0x11dc2ad869f01ea 0x85c4c988e70e2a 0xb4c30480810e8a 0x206407880b0ada) (w 0x2032079c2c71261 0x1644210862b1676 0x201c4028ae906ae 0x6541ab42218082))) (q (q (w 0x1cbc51188e4832b 0x65448589c11016 0xfd41cc8423071e 0x14f459a419586ae) (w 0x1d1454e85551232 0x1bcc4c986b5124a 0x15b41ad80ab0dee 0x1e1c48580f11016)) (q (w 0x123426083910736 0x65429d40ab86ae 0x178414c8446832b 0xfb42a086430bbe) (w 0x51406080e4854f 0x126404043db8286 0x1ff41ed80818f0e 0xe7c1248245066e)))) (q (q (q (w 0x8ba1cfc34d1026 0x2ce2117c7650806 0x5c4223813d127a 0xdf4004800b0052) (w 0x156e1a6803b0742 0x14bc3fe822f0102 0x202c1ad839f0f52 0x14041ec834d054e)) (q (w 0x1fec40680ab032a 0x204c28a87c30c5e 0x88440788050c56 0x174c1ab85111006) (w 0x104403859115d2 0x2045208a428103 0x1fec40680ab032a 0x884407862f0c56))) (q (q (w 0x145440187c3100a 0xd2c2c888130a22 0x201c5748357069a 0x1ccc19440818082) (w 0x17142b5890a8157 0xd4c1ad89e11016 0x100c37785a90d0e 0x237c3d48765029e)) (q (w 0x201c10381fb040a 0x2040e18ae90082 0x150447e8a7e832b 0xd6c538880b0d0a) (w 0x11dc21a84d906a6 0x2040e18ae908ea 0x204c24c862b101a 0x2bcc0d5422f81e2)))))) (q (q (q (q (q (w 0x1bdc36184150ea2 0x6543c380f1045e 0x18ac40685150f86 0x1044038813100a) (w 0x88440780810386 0x20428888028103 0x26a2020c041100e 0x2cfa040c0470db2)) (q (w 0x12a41a8419587ee 0xe4456642218966 0x12f41a8422f8ac6 0xb9419b42a7898a) (w 0x11841e588e2873f 0x15be2d685ca8953 0xca22c6c5af06a1 0x1a6c109458f860e))) (q (q (w 0xbfc067829c8b4b 0xa4c16245eb85f6 0x173412086188d3f 0x50a36bc5ab0b06) (w 0x3d43fc46f18072 0x1c0652289588dfb 0xfd41ff8959101d 0x1c561fa85d08e1b)) (q (w 0x15ba394c02914a1 0x11f4021456f948a 0x242c2a08391045e 0xbc1f6809a8e63) (w 0x3bc0d5402f8af6 0x1cce4b585288af7 0x293a3a4c29505f9 0x1ff419482c71262)))) (q (q (q (w 0x1b0c31787fb062e 0x1ea40ee85250e1e 0x11fc26f85050606 0x1e1c04d864d100a) (w 0x12cc25b85af0086 0x17bc24688070442 0x1d4657485910082 0x1bcc29e89250aa9)) (q (w 0xd6c06984730bc2 0x202c21a8459088e 0x15ac1cd802f0086 0x200c2f7848d07b2) (w 0x1e1c14a86fc805f 0x10d402185e3098a 0x2d0c3fd84cf0b92 0x202c1ad848d0c5e))) (q (q (w 0xf6401787310e1a 0x164402085ef100e 0x20143a8880315d2 0x2b4c23a402f95ba) (w 0x1aec0ba89930566 0xbc40246fd8652 0x193418c8508805f 0x28da386c5ef0136)) (q (w 0x1d462c887318bde 0xbe0208ae9005e 0x1f8e2ef8aa90bc1 0xbc1ab84bf0ea1) (w 0xd42017c04115d2 0x1a3435040418b5a 0x125457a46a184ea 0x202658083508ea3))))) (q (q (q (q (w 0x16ac5458a4d098d 0x203610583369017 0x1422407c9130a49 0x9bc33148e3869a) (w 0x240618b82fa91cb 0x6ba489c1470359 0x2c5c3d449318202 0x265e2f885de9323)) (q (w 0xd42207c40f13fd 0x27f62d58a8b149a 0x131a4ffc2410ba1 0x23d2511c34b069e) (w 0xa641804a4f8202 0x1fe438b878694ff 0x1d941418ac28e2f 0x1d960eb87fd03aa))) (q (q (w 0x2ad2545c37b0e7d 0x10d426c85e3157a 0x1c5a54ec62f0ff6 0x11d4074810101e2) (w 0x17bc31787fb153a 0x1c144c9870f082a 0x3cc30347178a4a 0x6ac2f387f901d2)) (q (w 0x200c26c8a9d157a 0x1fec28d87c30a2e 0xbc40088050c5e 0x40452d87f881e7) (w 0x3cc23a8a9d81d2 0x1c5c409862f0ff6 0x1c1c20a899311fa 0x200c292870f0e0a)))) (q (q (q (w 0x2ba4402851b0f86 0x3ce01788010a2e 0x3cc246873113c9 0x2ba401788010a2e) (w 0x1d92079c8070b22 0x3cc0eb81cb1322 0x200428d87c30b22 0x14a2079c807005e)) (q (w 0x159a2c8c5bf152a 0x201238bc23706e2 0x3cc403881509ca 0x264611c85669027) (w 0x186254dca9b0a51 0x2a743fd4aa985ce 0x133c26a862f14d2 0x145c28d88030f86))) (q (q (w 0x20040798ae9100a 0x145c4f247fb805e 0x204c574848d0e62 0xbc40088070ff6) (w 0x279615486048ff7 0x1712487c90f13e5 0x102c2868a95952a 0x2ac621d8474953b)) (q (w 0x1f0c0eb8b170ec9 0x139c3d487fb0a36 0x20040798813100e 0xbf2079c805005e) (w 0x144c40047659292 0x29ea017c0f3005e 0x182c2e540f381de 0x1aa3d4c5b10c96)))))))) (q (q (q (q (q (q (q (w 0x269430247fb8792 0x9c066800e900f 0x9a411a85429027 0x18ac4144ab584a2) (w 0x2b4e129859c9587 0x20ba56ec163001d 0x9441804ae185a6 0x2ba62a085a095cf)) (q (w 0x2b72575ca0b0ff1 0x954180416582ca 0x128c1698b2a95bb 0x56c0ae866095db) (w 0x13fc27d835095df 0x2bd60e4832a95e7 0x2c0623184590bbd 0x159a586c08304d1))) (q (q (w 0xa041334b0f8452 0x2c5612882fe9623 0x4ea58bc5411601 0x94c50a4b19841e) (w 0x273e07889ce9657 0x15be25c856f1461 0x2a62598c2290ac9 0xf1c1da4a9988b2)) (q (w 0x26da59ac5a10b36 0xf7a59cc5a30746 0x2a2c59249c39386 0x2cee1418a629517) (w 0x20c259ec29905f9 0x2d064108b3f8c42 0x2d0e0cf80c30345 0xd425a2c5b71645)))) (q (q (q (w 0x150458b822f0736 0x2d260fa8336968f 0xbea5a5c22904c9 0x28ba5a6c2ff019e) (w 0x1ac0cd4b4f87a2 0x2d4e0a781ac96a3 0x1cfc14886230bd9 0x16fa354c2a50d52)) (q (w 0x25cc1fc83dd0776 0x1cfe473872f0e3a 0x28da5aac1e10f4d 0x25342ab45fb8bf6) (w 0x15ac10e89f496af 0xcb25acc5630ad2 0x32c0074987930e 0x2d7614d85e496b7))) (q (q (w 0xb0a138c2710435 0xb244c34b5f8466 0x2d860f48794930f 0x16825b1c56d1155) (w 0xe6c2b34b6584ae 0x2da61a9855c96cf 0x193c32683d10a11 0x8c012856896d7)) (q (w 0x1064ef804096db 0x186030806313dd 0x18e0a980d902fd 0x19341e28ac70b3d) (w 0x1f8a0a9c5af0c96 0x177c06981530442 0x28dc58085ef0bc2 0xf1c2d041538bde))))) (q (q (q (q (w 0x100c2d443c78b36 0x2b1e20185c48b3f 0x16425b7c251005d 0x1884429459187fe) (w 0xffc4e1852896e3 0x2dce08084749387 0x21543e481d50ed5 0x177c23d87e296eb)) (q (w 0x13d42924b779602 0x2dee120861496f3 0x28da5bec10114f5 0xffc1ef4b7796ee) (w 0xf1c2db859a96ff 0x9940298af69703 0x93c0074af784ce 0xbfc5a68af69707))) (q (q (w 0x178453285fc970b 0x2e26047800e970f 0x17342e883cd0b69 0x2e260458b889717) (w 0xdda5c6c80f0c0d 0x15042b44b8f966e 0x21641ad88509723 0x2e562a085649727)) (q (w 0x2e5e120823b04c9 0x111a5ccc8e70aad 0x287c2fc4b9b88b6 0x90411d8262943f) (w 0x17de50f85f6973b 0x287e200840b110d 0x2e7e27284e70f81 0x2e8645584a30f29)))) (q (q (q (w 0x24525d1ca450ba1 0x1eb25d2c1e70816 0x17325d3c83d09ce 0x8c41624ba98b56) (w 0x1ed427a88ac9757 0x17bc3264bad973e 0x35e06b8ab0975f 0x29c05683cf00d9)) (q (w 0x50c232813a9763 0x2ece085803308cb 0xeae1d583a5144d 0x2cd25dac3d10b65) (w 0x9442d04bb784a2 0x172624a85c89773 0x143a50ec39b1439 0x13aa287c34b069a))) (q (q (w 0x9445cb44eb975a 0x2eee1718336975b 0x2ef659e80d10bc5 0x2ed63268bb50c9d) (w 0x2efe13282511715 0x111a5e0c3170669 0x8d41344bc38a22 0x89c5864bc596da)) (q (w 0x89c0418262978f 0x108c1a84bc984f2 0x9c1344423883a 0x2f365ad8bcb8042) (w 0x14225e7c2c3057e 0x119c51983cb12fe 0x2f4e11f861497a3 0x10be217834b0861)))))) (q (q (q (q (q (w 0x1732218c34f0855 0xffc2934bd58482 0x1f8431087d097af 0x96a5edc97f17b3) (w 0x2e5c5eec26900aa 0x17025efc2410476 0x17642a245c18ada 0x11cc4cd83dc97c3)) (q (w 0x2f8e18b83309337 0x2f963ee86270fa1 0x2f463268bd10ca1 0x1f625f3c62f0fa1) (w 0x16ac5f4c7d10c56 0x2fb631287dc97d7 0x28dc30c864317a9 0x160c4ff4bd58b06))) (q (q (w 0x18525f7c4a913ff 0x2f542548bef0cd6 0x9ec3e1466b8b06 0x2fbe1718be297ab) (w 0x1b044b587150a51 0x1f243c281e90652 0xb8c17382410606 0x160c30a864f058e)) (q (w 0x25ac5854bf1891a 0x9b42e64b0b8d82 0x1e9c0f18b0b0656 0x2c2e32883030632) (w 0x16c45ea89df06a1 0x2fc42fa848d1616 0x2f8a585c5830cd6 0x183c58587c9050a)))) (q (q (q (w 0x1ea2307c66b17e2 0x1f4c3d4ca310836 0x2fb2307c66b0c1e 0x1b5c51b87d90bde) (w 0x2f9c3e3460f8c1e 0xd42307c60f0cd7 0xe444854425884a 0x345b246d78736)) (q (w 0x2c2e11682290536 0x15925eac2290f85 0x16bc5ec4be78afa 0x1f0a5f6c3af1646) (w 0xecc3e1c5a104a6 0x110e2a08443001e 0x294c2bc8b0b0ac9 0x294e2a085a1168a))) (q (q (w 0x9a2585c6210fc1 0x2f625f8c565048a 0xd4422185df0be6 0x15041b8836717da) (w 0x19ac175893a8887 0xddc00584469277 0xdcc222800e97db 0x15045ea8b3697e7)) (q (w 0xddc5938b0a97ab 0xd443e883b50012 0x150449d83c717aa 0x2c9c529493b8886) (w 0x294e2a0834f14ca 0x1f0e2a0893b0f85 0x2fcc529858d0b4d 0x24ec591854106e6))))) (q (q (q (q (w 0x2fb42d785a694a7 0x2c8a2d3c54106a2 0x1ee2a0834f00f6 0x16fc1fe83f91515) (w 0x1bcc4c989e10e8a 0x5043c2849908e6 0x177c124843508be 0x18cc2d585f30fb6)) (q (w 0x169c2248b1700f6 0xddc2b5801f0052 0x1f0c52987cf159a 0x15042e987d50f96) (w 0x1f7c22187cd06a6 0x1ee49d8b230b46 0x1e141fcc4991329 0x10d440980c70282))) (q (q (w 0x1f145b282990bca 0x150411d822d0452 0x1f0c00787e30bce 0xdbc1ca8b370f9e) (w 0x1ec1a6839106d6 0x1ee2a087df1276 0x2f642a08ac102a5 0x137c328407b80f6)) (q (w 0x1ec551890a86df 0x12643c5407b8a82 0x12643c443fd9092 0x12643cb4443905e) (w 0x125445c445f8926 0x1e4a2d3c45f0f46 0xcda3e1c8910946 0xd3c21647d585aa)))) (q (q (q (w 0x1f0c44d493b869a 0x9dc19845a78b4e 0x294e02a8264932b 0xb0c15f80cb053d) (w 0xcc0898142853f 0x254e12989529517 0x1aa529ca5304d1 0x68c328804d07aa)) (q (w 0x1ec3ee4aa3833a 0x185423180409583 0x9a2020c6191716 0x15ea5b2c245047e) (w 0x8a42a1457b838a 0xbfc1278b5a97ab 0x7ac3e94bf385fa 0x25ba4a1c9430ec6))) (q (q (w 0x3a4b7c30503c6 0x13225fac1050216 0x2a625fbc34b069e 0x1443fd447f88fe) (w 0x1fee4a18b7480a3 0x1f0a4a1c2031675 0x1754354445f88be 0x1aa608e8baa8bab)) (q (w 0x143a3e1c1c515b1 0xa645de450f8ab6 0x2a660058bb28ab7 0x1e256cc1e915d9) (w 0x17f203cc6590cde 0x1504565466f862e 0x17412d4acb9216 0x2f741324aed8b2a))))))) (q (q (q (q (q (w 0x2dd610e82689677 0x231a5d5c3c30769 0xb125d9c88d06b6 0xb0a5dec117052e) (w 0x7743d74bf997a6 0x231c2b688da97f7 0x2ffe52e87e297fb 0x166c2cc805d04ad)) (q (w 0x27260f789c89803 0x300e3ba840310fd 0x15a2602c2d11749 0x9445c24b8f971e) (w 0x203e4078608980f 0x1b2604c0c902e1 0x32417e4c0b87aa 0x1d563aa82fc981b))) (q (q (w 0x2862607c5ab15bd 0x4541604a19850a 0x304e128859a9823 0x265235bc6910d6d) (w 0x16c0b84c1585c6 0x181202dcb4d05fe 0x36c0304c178ada 0x1860c0817f01b2)) (q (w 0x3660a581490cc1 0xb020c0c29505f5 0x306614a820d004e 0x1f4a2fbc5f70c99) (w 0xdcc2b34c1b8a4a 0xe5c30c4c1d8a86 0xda41f94c1f8732 0x308e502892e9843)))) (q (q (q (w 0xb0a612c233057d 0x8b45c74c27845a 0x30ae20b85d09853 0x1f32616c2771695) (w 0xd6c05c4c2f86b6 0x30c618b8bd88173 0xcda616c2511859 0x30d61708c33840e)) (q (w 0xb3424c80f513e9 0xb6c11282c293eb 0x30e628b887c986f 0xa1461dc22704c9) (w 0x30fe0a687b4987b 0xba4a0c1ad1282 0x17bc30a49b99372 0x310e153861a9883))) (q (q (w 0x24fa61fc15f187d 0xa142c18ba9062e 0x1e4a4dcc2e31372 0x1aa622c10101de) (w 0x311e0d1819d009a 0x5660ac815f0f4d 0x20e2624c14f0f59 0x312e3c587c701e2)) (q (w 0x31143c480f1103d 0x7340e88774988b 0x106620c85d0989b 0xcd2627c1010569) (w 0x8e41354c5183ea 0x155c2f38a4698a7 0x1abc51686051296 0x1ac42ab4a4791fa))))) (q (q (q (w 0xb240e783288d63 0x1aae355874098ab 0xf7c1ad83a91185 0x13fc5444c5787c2) (w 0xcd2258c4b10f66 0x316e1048c5984fa 0x2c4262ec2950bc5 0x9444664b11810e)) (q (w 0x317e317862b1092 0x19c2630c35b07c1 0x18bc447467191d2 0x3196113826898c7) (w 0x319e047810b0381 0x2a7a634c6c3153d 0x189c4474c6b85a6 0x9a4041894898db))) (q (q (w 0x23943a04c6f94a6 0x1d5e3ab844691cb 0x3a488c49f1221 0x2cdc1a84c7182d2) (w 0x31d6129826698e7 0x2e3a4eec07d13b9 0x8c41344c7796da 0x130c30b4c798122)) (q (w 0x2f9e1148be698f7 0xebc2ce4c7d8a82 0x9cc5634c7f8b5a 0x4140b181c09903) (w 0x17945328446820b 0x2c7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(10,454634856302932895936409607748017654521874),(12,1349335297463611990350640413746811213680492578),(23,174),(30,116561923940489),(32,76171514199768163258138800),(33,1094503916161794222),(35,827043686533867342118183862342),(40,13624279181),(45,7490224873471770607772),(47,29319698112917294823981078),(48,3166841946425577600606912657635398490756620294),(49,703177750965524787600633831443),(60,193138594659002634868287946758),(61,1094503917570736158),(64,454634856505781752285016908601761049657410),(77,1139547611231781084),(81,1396214294534086678),(82,569517707998579937309006938246),(85,96723400612527874823880736),(92,3813882065134531181969828853543102339344777250),(107,284755528881373903497283764246),(108,123615100178952994481725446),(121,16926990841650492131713038),(124,118207768879242),(125,136905506873557),(127,10588976081698453446681),(129,106691061284777037918363670),(130,5903674262249740066958),(135,12618036865563303206934),(145,1094477526070378631),(150,1121528814205984976),(151,1139544861982859464),(169,9335174031210683580598),(172,711654509138894875),(177,1094498968627724434),(178,87421711769734),(185,102265185861787),(186,3383607),(192,1094478076094898346),(202,1115169303443433507736411460740919381498912774),(212,13577312604388730871887),(219,1292563883072307222),(262,1094477526137757862),(265,161635054706694),(267,194621209395299),(269,1819509228529090594),(272,136903762043084),(273,12027736546106405347334),(279,8560329705974532849870),(312,122105677195626758331973649),(328,11289920815357093109778),(335,1089973376754573478),(339,136903761952921),(420,14499591248083033849922),(427,133605763907758),(433,1058442130840871051),(434,12027736550504451858438),(439,139104060145757),(445,14942313105852063088706),(454,15052993570294320398402),(463,1121502421899804825),(469,2028466291749516073564784185065478),(470,62871706699349633019265160),(480,846779545692643467),(483,129207784546474),(493,65289816507427531120648328),(502,8966180598543021744334),(508,4464634531228745654297),(510,9150422813659485626426),(515,1085497266327126161),(516,136904768684199),(519,132505379938511),(520,116562259992721),(522,3547423),(524,1085495067438088337),(529,123709286916241),(530,1085484072456257681),(535,1080987069898670224),(536,8265100726655300206736),(543,12470512453668838203410),(545,9150404799260976144438),(559,1008923974476701785),(562,55616491363022193669849224),(575,14564352151),(596,14832836817),(600,8302030247994227081244),(629,138553498763357),(635,2515266406971510306941989988876316),(645,138553499295900),(646,12987016787981636993041),(647,1489759289743683247312242387753747607716418384246697304209),(656,1058449279075721355),(661,299616551934913576221182001177),(671,12282175623),(676,130307833077937),(678,13429788191944845393964),(685,1099011912359174291),(695,9187564045425740357849),(696,24181431311140196295327758),(697,1621357445551800392),(698,1612380482799722594),(699,8966203116541158547657),(701,10551785325185745502233),(710,1139541013624946888),(711,11806479192865622130720),(712,34156139369260888915304480),(719,34155069304946488477171729),(722,215511124467718),(723,1117015867252736089),(724,24181431293125797785845777),(733,8523350641186648252554),(736,13577348635934797389872),(740,29319845718421472788291606),(746,1819518576525467666),(756,100949475338882491699814470),(757,1089974476467519658),(758,13724936101522781667380),(763,1139547061408858300),(765,1135044011537137876),(767,26599578080260235488083990),(775,1139547611096924190),(792,15053101673180065120314),(798,76473561182725834091962572),(809,14351864145614343323654),(810,100615985488010),(811,14499438098204019736582),(812,14647012050793696149510),(813,1747451634491162658),(814,282280554242613596177798807570),(815,14942159955973048975366),(816,15089733908562725388294),(817,1842027226665943074),(818,4340945734233459909459250740641806),(819,3023169),(820,1932097572630560800),(821,12483543070),(822,1860017436120989718),(823,9150688559029829476539),(824,2351385),(825,26599578134303431016497166),(826,3547417),(828,3350811),(829,16926990841650492131721238),(830,3416349),(831,3547421),(832,136905574031573),(836,29319661219450040407744537),(837,299616552525258930575983132742),(838,1769969632628015138),(839,1787984031137497122),(840,1805998429646979106),(841,14610379815411035881530),(842,213858635800582),(843,846779546028261515),(844,3252563),(847,842273746773524627),(848,33853612532238480413310992),(850,3186995),(852,968374537145409671),(853,3055923),(854,26599578080272879938953242),(855,3449143),(856,1400676665629884454),(858,3547447),(859,1427696060947857442),(860,526953045662466066),(865,3547457),(866,14647165200672710262850),(867,1094503917571088582),(868,3318087),(869,1090000867430719627),(870,3579082724901046706193),(871,1085497268340801742),(873,3579064710499651502097),(874,36574286084320138514137113),(875,1094503917571219657),(876,3187019),(877,100617260572822),(878,1585381974309797920),(880,11437373169657520209951),(881,1094503917571203273),(884,3187027),(885,1544791853705740358),(887,10551893412126692425745),(888,7969822190145161576593),(890,1035941177416278159),(894,40546382714877364928629657437309501462),(896,9335137998015416770772),(897,11806208973589243494429),(901,101167352135815),(902,626472924476854022259514900667),(904,29319845686869884500394006),(906,132506721845329),(907,1044962121035997319),(908,1139544312227045589),(909,139104060145781),(912,277330306866276256178634063906),(916,977398780709626007),(918,122408203798455938494070850),(920,139104933011672),(921,1932097572362125344),(922,1062978719843991756),(927,13245271208861257801798),(929,1085489020191482032),(931,871610736541923756916582121486),(932,1094478076094898330),(936,12618009843415447429145),(937,139104395854029),(938,8633923006042299809963),(939,117661972979895),(940,3416445),(941,56826413405905891104096402),(942,1121530462130938039),(946,8965964399367460831366),(980,9335174030110500815065),(993,10551947485558790660121),(1002,106115154444448),(1009,1099011914909532372),(1021,1008911880251637793),(1027,7626800096939443895885715120914528),(1028,76473745650166570851860680),(1029,76473708761182573084483798),(1030,554655475059841308543908249744),(1031,36573843403009611417452576),(1033,116009685147786),(1134,864786793550454801),(1135,864786795631353905),(1136,12322934001327489499206),(1137,1008927826257715356),(1138,112736502093620529255030818),(1139,3383655),(1140,3383583),(1141,1445673074652528654),(1142,1445673074652561430),(1143,9150621011627119288416),(1144,1292568831210160160),(1145,9150666047626010296409),(1146,10551947470165694996502),(1147,2941215),(1148,1292568830941724704),(1149,103366643826715),(1150,3449209),(1151,3088705),(1152,1139516821147631786),(1153,36574286156377732283760672),(1154,3088753),(1155,299616552525258935523852427281),(1156,9150593986187708997784),(1157,1094503917638443206),(1158,119311441690777),(1159,10588976097642378879001),(1160,12987052816778052313120),(1161,1288114707726852110),(1162,299615645461932312132019552281),(1163,36574286124865180886564896),(1164,13872496542763753201752),(1165,2892063),(1166,3088695),(1167,3088743),(1168,36574286196931022469922886),(1169,247613398103517356856889933858),(1170,3481959),(1171,100617260687510),(1172,12282380438),(1173,3023183),(1174,281390219126316311108330459184358956596295704282497058),(1175,1058448728514674830),(1176,10551929453568162258958),(1177,828762948495417479),(1178,76473524293741835720483018),(1179,1080949679992873053),(1180,96719821358681035907727392),(1181,1080981022584717456),(1182,116560246309013),(1183,1917114),(1184,10552240204141474078734),(1185,12953264273),(1186,1080959577744744497),(1187,1020099166546597742856454406176),(1188,1094477525801844870),(1189,11437526296992653131814),(1190,3023207),(1191,3514711),(1192,72846340956976084891861126),(1193,1062978716488294539),(1194,102816283074587),(1195,10551974489564368805902),(1196,1139543212648366288),(1197,2028478670243140771177216585777168),(1198,1044962122311065775),(1199,1121523864993988761),(1200,1139547611231568050),(1201,19647258394216945615552526),(1202,851266649557827642),(1203,1139513522008596634),(1204,6752228991040782237832),(1205,3514721),(1206,2892097),(1207,29319845686888028321480733),(1208,3481935),(1209,3514703),(1210,1292586425543950368),(1211,102814874558598),(1212,16912957498),(1213,8264992611671437213754),(1214,707150362641645626),(1215,139103322218696),(1216,87420771713102),(1217,36574286084320138514333728),(1218,2629943),(1219,19647073926779507122053142),(1220,1544765462205054998),(1221,1292563883072208918),(1222,3449175),(1223,2810143),(1224,127558852591793),(1225,3383639),(1226,106115490054319),(1227,1121529913046376658),(1228,1292563332980850710),(1229,26599578134329822517215302),(1230,4340945744509329376183600873127950),(1231,9150548936445525671993),(1232,2892119),(1233,3514655),(1234,9150593972441799458873),(1235,932341891634380959),(1236,14315123807345938333762),(1237,1139547611231617208),(1238,136903694680231),(1239,1139516821147631770),(1240,103366643826827),(1241,102815008776326),(1242,1058448728581857446),(1243,1062978718233223343),(1244,139104932995265),(1245,1139547611231699122),(1246,1855549574715473976),(1247,1094504467595583658),(1248,3383631),(1249,34155733468823776722681870),(1250,1139547611231748312),(1251,12359674331350228484113),(1252,1139516820946149533),(1253,132506654916783),(1254,56826413405898744144216202),(1255,26599578080260235488075790),(1256,127005875183766),(1257,136355885326525),(1258,1008892084880662555),(1259,8929061886975671803965),(1260,13208413754460270542886),(1261,19647110820264355939139598),(1262,842269899086766219),(1263,132505715417264),(1264,3481969),(1265,8633918497494601515146),(1266,13872496536163193389109),(1267,138554573168849),(1268,1080987070167130256),(1269,6494024117452704669832),(1270,2028448957264014187361744988487686),(1271,247607957051759257103510880262),(1272,1693481561117065272),(1273,13872496542762679066649),(1274,4464580488031405129753),(1275,1441255788969918496),(1276,1116976274834137143),(1277,9298244486775166140572),(1278,1139543212648243404),(1279,136905372598457),(1280,13872496542762075086873),(1281,129207784136843),(1282,129207784038539),(1283,1139543212648317098),(1284,34156139261156903793066016),(1285,1058448728581857422),(1286,1139544862318485724),(1287,7084261359569871495198),(1288,136355885498585),(1289,19647258430258388293386262),(1290,11745443982),(1291,139100838338669),(1292,132504104698039),(1293,11326598117525976858630),(1294,977391632407462054),(1295,1080977166776803345),(1296,1139544860908855483),(1297,1117015867454570701),(1298,905332938857906342),(1299,2028466291749516060052333485178886),(1300,13208413754460270772294),(1301,9150449786876590481433),(1302,3449191),(1303,16175169744),(1304,136904298930380),(1305,139103053611165),(1306,13872496542762007986201),(1307,16712106200),(1308,136903694680241),(1309,1896081970556502072),(1310,73450951463252887109853283),(1311,1950089428668399638),(1312,8154415755863763951803),(1313,12953551008),(1314,132506252378321),(1315,8539496118570289373311757392994342),(1316,1094477526070509718),(1317,1094477526070542490),(1318,139104060383445),(1319,86441553801713007995387935),(1320,977398780709625990),(1321,96768768655499),(1322,86441553801710807428620317),(1323,106115422724249),(1324,1139516820946133145),(1325,133603213631638),(1326,133605831188693),(1327,12986944727638752886809),(1328,136905573982409),(1329,106114684551321),(1330,133605831123122),(1331,16107044971),(1332,26599578134303431016529942),(1333,118209782145162),(1334,1292586425544015904),(1335,29319845722898681519357974),(1336,10551929440923711389721),(1337,1094498968359362743),(1338,846779546229530781),(1339,1099011915513651410),(1340,1400637078378823694),(1341,16926990841650492131688462),(1342,11806479192865420607517),(1343,1094477525197996179),(1344,132506990739649),(1345,29319698144468883111936022),(1346,869298094524833945),(1347,66497229585940075653529739),(1348,123709622419609),(1349,7969961814928219381895),(1350,29319698112917294823981070),(1351,1914091971287842864),(1352,10551803340134145040406),(1353,5756068777307792465944),(1354,1589832797848731696),(1355,1099011914909311159),(1356,6789122482487138918535),(1357,36574286156395326617550880),(1358,34155991763778151360233489),(1359,11806353092076122865689),(1360,100617193570454),(1361,76472675504782428916056208),(1362,15503999174),(1363,133606435250374),(1364,136904768684185),(1365,9298276039462093471922),(1366,1121530462130856089),(1367,34156139369260889183813712),(1368,12618090910408166268950),(1369,29319698112943136233275424),(1370,68613440138143526198296711),(1371,26599578080273431238426646),(1372,136904701657304),(1373,101250895091998261088796686),(1374,10551929453568162258970),(1375,127558852821175),(1376,1058472916629209118),(1377,128655075008566),(1378,2515308503280075497729613917339700),(1379,13577312602188029493265),(1380,7896134317234737184967),(1381,73450914556265487358607560),(1382,8560329705974331457736),(1383,596758433233301074223644999712),(1384,12507189738243388162054),(1385,1062978718233125003),(1386,1094501715594895510),(1387,34155069322960886986653713),(1388,4464548965583463874585),(1389,1094475876803010707),(1390,1058448728715903115),(1391,1139540462862344379),(1392,9150404751430072582169),(1393,26599578134303431016529945),(1394,1950094376806318112),(1395,1058448728716075162),(1396,1094503917571096746),(1397,8670811987841177993270),(1398,130305752514731),(1399,123615100291544634567647238),(1400,106115489013809),(1401,123709890822301),(1402,11806208974138462429213),(1403,792729753094414482),(1404,9335137998015013961932),(1405,8357145114802306061043868258205728),(1406,849303339624973870246088081440),(1407,10551929440373620023313),(1408,133605831155925),(1409,34155991687204313848217632),(1410,869298094457725081),(1411,66498742345056558871937164),(1412,1062978719844114638),(1413,138549069045790),(1414,792729752825897095),(1415,127558852591791),(1416,1085463728873529489),(1417,1085473625686147217),(1418,1058449279075868826),(1419,1094503917571219669),(1420,37222278560231238344995998789048336520),(1421,132506990485703),(1422,132506990485680),(1423,1085495067505336465),(1424,76171477315286115515269330),(1425,1094504467595583690),(1426,931043344219167655751412547668),(1427,1139544311555875029),(1428,869298093987963025),(1429,129204361478283),(1430,1589806406616678432),(1431,76171477315286115515252910),(1432,127558852821167),(1433,1139531664957333621),(1434,1058470171071824010),(1435,127008761258150),(1436,1058448728514207819),(1437,1053944579198673062),(1438,1094478076094660755),(1439,138550679658550),(1440,16912924726),(1441,8117414157133615882380),(1442,76171292834334579537576138),(1443,73450914551754191149842636),(1444,869295894964723857),(1445,127005405601962),(1446,103366643761299),(1447,132505983910093),(1448,544755278406032920444406988938),(1449,10551947455322220896270),(1450,5829873742162616893457),(1451,1661885444017373222),(1452,571996609764109550677930729494),(1453,98416425255046),(1454,8966135548799832473746),(1455,1040432681274695830),(1456,684600475714592801),(1457,1116954837042126938),(1458,15637799054),(1459,1040450824424702118),(1460,1612398074918617126),(1461,9335151502765642449052),(1462,127008760782983),(1463,15772115115),(1464,12885925952),(1465,12617969311018801094687),(1466,96768768458791),(1467,136905574211810),(1468,12987070831177165439005),(1469,136905574121649),(1470,26296202859679909463449614),(1471,12322934001327489499150),(1472,1135039063265132714),(1473,842269349062525062),(1474,846779546095444138),(1475,1135043461848514738),(1476,96217938935951),(1477,1135039612953886896),(1478,36574286124867380446691360),(1479,8523413693231168536710),(1480,1094503917571063974),(1481,8486466149785069477952),(1482,1094503917638443174),(1483,12416573610),(1484,1860043827621675046),(1485,121510397894802),(1486,101716571013262),(1487,1134992874514653275),(1488,1116976276981891161),(1489,1085495068646342832),(1490,36574175471427282584936465),(1491,8264979100320718872634),(1492,1139543212648366256),(1493,114912791191690),(1494,129205167136943),(1495,1139547611231781052),(1496,53198639723788536736989320),(1497,9298194954321929101383),(1498,1139544862251368636),(1499,8670987641421523443850),(1500,1058470170803527855),(1501,136902151110816),(1502,1094475325906346131),(1503,76171219011303095710113958),(1504,1139516821147615392),(1505,123709286932626),(1506,1040455770549117063),(1507,96768768483463),(1508,96218677125255),(1509,96768768532615),(1510,806241102067851402),(1511,6789226074625692450954),(1512,1139540462124204220),(1513,136905573728423),(1514,128658095595687),(1515,12987016787981905813536),(1516,16912728094),(1517,1013431425616298014),(1518,8633913992795529765030),(1519,128655344214191),(1520,134705611301043),(1521,1139516821147680944),(1522,16241639454),(1523,136904701657263),(1524,15704768542),(1525,1139543212781977630),(1526,7896161342680993431751),(1527,1139547607875936432),(1528,1040455770481934478),(1529,6936818041062713122950),(1530,87421443301514),(1531,1008925627905581208),(1532,1121530459983372438),(1533,7084252339176946802713),(1534,9298276032309361516649),(1535,1099011914909589718),(1536,1062978719843827886),(1537,8265069165717538734161),(1538,36574175471427282383609873),(1539,1058449279075877039),(1540,711654513434615946),(1541,130302598029450),(1542,846779546229465235),(1543,9335137998014611202235),(1544,968375087236792473),(1545,1062978719843836079),(1546,136902151209135),(1547,13872496542763753201720),(1548,1094477526137757831),(1549,106393736979051713818525726),(1550,8634121186418619629703),(1551,136903225057464),(1552,7674777890850203615367),(1553,8670987630975357599883),(1554,1040432681274720431),(1555,127005942538390),(1556,8523413693231168675974),(1557,1085495068646301872),(1558,1058472918978617519),(1559,7600770183740147687454),(1560,869298644481982494),(1561,1013416031379914905),(1562,123708011577497),(1563,100617059246230),(1564,14429143118),(1565,96768768688263),(1566,1085473624813813895),(1567,85765866643483),(1568,1139547611231748280),(1569,9187577554573475643545),(1570,963870386016215063),(1571,66498447197151379519078544),(1572,6862891406993494630427),(1573,7896044219949998620695),(1574,1008885483583037465),(1575,11437373169657520111647),(1576,869298093987979409),(1577,97318524502158),(1578,11806208974138932191257),(1579,827014676888993628745944915982),(1580,869298093920878737),(1581,1013416031648342161),(1582,1099011913835569335),(1583,1116988926331912283),(1584,12322888959833724805134),(1585,14362001467),(1586,96768768458887),(1587,6457081089160232771719),(1588,15975317252734481530905),(1589,11806461196059701379097),(1590,14362239062),(1591,73449143430113391803678865),(1592,842259452384067718),(1593,1040455772965273766),(1594,1058442681200525451),(1595,8523413693231168536719),(1596,932345739992227975),(1597,1121530462734844057),(1598,1121529913650503855),(1599,1085496716705767594),(1600,13577312602188029632529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088310,get4 s2088310 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088310 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298a641c2530b41 0x1bc1344c8583f2 0x2f765ee8b4a990f 0x3212644c21d04c9) (w 0xe3c1bb4c8584ee 0x323628a88909917 0x2ca2647c0fd0ca5 0xfc42b44b2984fa)) (q (w 0x16ac49f4c9184d2 0x149c2d1836e9927 0x1b044f0896b0b86 0x179c4f8436f8d7e) (w 0x318e6318838992b 0x14ea64bc541166d 0x18ac4474c99891a 0x23a417881aa9937))) (q (q (w 0x327e35d8c54993b 0x193a646c1eb1919 0x2ea45ef4ca18bde 0x7cc5314ca38492) (w 0x32961ff891494c7 0x323a4f8c8fd13e1 0x85c2ab4c8f81ee 0x127c2914ca78e26)) (q (w 0x32ae2d883509953 0xa6a656c54102a5 0x17cc3274caf81a6 0x32ce2d585ce9963) (w 0x31ce2a085f318e5 0x31ea65acc450f9d 0x15045c74c7b85ca 0x32e630e8898996f)))) (q (q (q (w 0xd261a486f90949 0x2f3220fc41f0849 0x8cc5af82bf14a6 0x129613d8ca2884b) (w 0x89437cca53179d 0x2f3e1128b3a979b 0x3102651c31d17a1 0xe6c5194cbb848a)) (q (w 0x32f64d58c411942 0x31ca55fc249157d 0x11442f64c738b5e 0x173265fc6050c12) (w 0x16141a84cc18492 0x323664687ce9987 0x2292020c0410b99 0xca2662c6210c3e))) (q (q (w 0x2dc44314cc78596 0x332616587aa96e3 0xa42665c61d1151 0x18844554a1b9436) (w 0x18d44c14ccd91b6 0xca431f86068c6b 0x93c1e0463f8e8a 0x10662bc84188783)) (q (w 0x582667c32305f9 0x9a232cc6590cee 0x188444f46778122 0x58433c86ec99a3) (w 0x11e20b0c0bd087e 0xba33cc339067a 0x1bc10e8cd384d2 0x2ec50d4cd584da))))) (q (q (q (q (w 0x160c2e84a1b842a 0x3366132802e99af 0x6de08081b71579 0x29a2189c6b70625) (w 0x189c46c46b7899e 0x24ce499802e91b3 0x332a66dc08d1429 0x2f2c0174ccb8c42)) (q (w 0x337e2c1804099bb 0x1a5c0174ce1850e 0x339631087b499c7 0x339e128832305fd) (w 0x2dde2ed85dd16ed 0x13d65cf84f50f69 0xc025cfc279178d 0xfec5414ce996de))) (q (q (w 0x9aa248c3550922 0x53c3b04ceb8122 0x337e1428cde99db 0x287c3b783ff0ef5) (w 0x332c46c88ac943f 0x29be0a78a6e91b3 0x159a665ccd11175 0x3d45094cd18afa)) (q (w 0xe6c2644cef8592 0x33c630b861508c2 0x2b864fc8ae10f11 0x27e64fc8a2b0f19) (w 0x1e12515c7ed0cb1 0x33ce2378c4501ea 0x33d613c822504d1 0x33de1128aa104d1)))) (q (q (q (w 0x29b267cc5ef0fc5 0x232a536ca5509ce 0x2332465c6270c56 0x286a67dc8d30b56) (w 0x139c5374cfd854a 0x33fe31588b294df 0x22123aac75505f5 0x1d9a442c87d0c56)) (q (w 0x1a1a680c77f0596 0x2a545eb4a8f951e 0x11ac49e4a9587fe 0x341602981709a07) (w 0x341e3dd814f114d 0xe32684c8a109ed 0x21c2277c4f309de 0x198a279c8690c56))) (q (q (w 0x342e194838d0612 0x1ae2686c66109dd 0x188c45646b9817e 0x153c2a586029a1f) (w 0x344e16382c29a23 0xa5460c89b1001d 0x223c08088209a2b 0x1ade26a86b69a2f)) (q (w 0x149231ac63b0c69 0xc4a081c1030d6e 0x306400746b793ca 0x229431288a893cb) (w 0x2c0b848cb9196 0x14844a44d198012 0x2c0bb4d1b85fa 0x19c0cd4d1d8012)))))) (q (q (q (q (q (w 0x34862c186189a3f 0xa7a691c03b015d 0xa7e30c89ab047e 0x343a692c23d0585) (w 0x18bc4554d0f8c5e 0x34a603280a69a4f 0x1b6a378c2db0de1 0xa1c20c4d2b852a)) (q (w 0x26c408381708833 0x30a2696c6db05fa 0x8ec2b24c298a82 0x146c3e84d2f8492) (w 0x7ac3b04d3190fa 0x164c5ff4d3383c6 0x1572326c64d0c9e 0xfec6544d358a7a))) (q (q (w 0x32a61738d2087f7 0x2e2203c5ad080d 0x233a690c9c11326 0x233e66288ad0c56) (w 0x331616584930c11 0x2082533ca671191 0x18844534ac39586 0x25b45eb4d3791aa)) (q (w 0x33243df4d398656 0x2074165888a9993 0x34f607081449a77 0x2cd269fc57d0c29) (w 0x21a44914d41940a 0x1782491c8a10fda 0x30a2657c5df195e 0x34940a1453f8a7e)))) (q (q (q (w 0x25943d74d2585b6 0x35162ec86149a87 0x1eba6a3c1cb0f5d 0x189444a4d4989ce) (w 0x53c56b46259132 0x305c4244d4b8752 0x2d4a6a6c841108a 0x1d826a7c4e712ea)) (q (w 0x22aa6a8c1cb03aa 0x228a6a9c8cd0c56 0x122a6aac8c30c56 0x187c3f04d57891a) (w 0x2d543b14d598fb2 0x343c4bc4b559aa2 0x22343108c3892f3 0x354631087729873))) (q (q (w 0x1e026adc6211145 0x17641804d519aa2 0x71c3db4d5d9702 0x1c2c083800e9abf) (w 0x72c536470b8582 0xbf44d8817094db 0x1e7c0f4885c9ac3 0x189c31788469ac7)) (q (w 0x75c0e8878c908f 0x20ec31488a89acb 0x7a43c24629908e 0x18bc3c5484783ae) (w 0x189c3d04d678f2a 0x18bc40b47a18f2a 0x12540814d699042 0xb7469f410381e2))))) (q (q (q (q (w 0x7440e587829a7f 0x1e140ee87a69ad7 0xa241054d6b9ad6 0x222a6b6c3330662) (w 0x21226b7c7910946 0x79c3b84d718946 0x3140714d738f26 0x1e9425188da9aeb)) (q (w 0x35c66b8878a9aef 0x35e614181fd066d 0x149c6b783ff11e5 0x1e12479c51f0a4a) (w 0x1d7a6b7c1d503ce 0x35be6b7876303a2 0x1dbc4438ba51105 0x38a6bdc7911116))) (q (q (w 0x11a60cc819f08d2 0x1322589c1fd1625 0x31044d58b010b0e 0x35fe0108a489afb) (w 0x177a6c0c3cb0a0d 0x360e2f789ab08fe 0x361641b862f10f9 0x17bc5e94d8787fe)) (q (w 0x21145d287689b13 0xb0a6c5c8491082 0x2e2a6c6cbe30472 0x53c41d4b8b8af2) (w 0x4ea6c8c7ad1b1f 0x23d43da4d9381ba 0x9142b24d959522 0x1e2a6ccc22d1b2f)))) (q (q (q (w 0xab46794d8b9b16 0x30e628b8c3899e7 0x13d2082c1ed0209 0x32c60644f58c66) (w 0xa7e16e829e981b 0x3422515c8691455 0x71c6a54d0990d2 0x337e4dc8cde9a97)) (q (w 0x18f2030c1d900c1 0x72c537463d8be6 0x353e0e58d4e94df 0x10c26cdc40107bd) (w 0x17044534431869a 0x1dcc27387609b3b 0x2a762b68a9c9b3f 0x36863b481e70f15))) (q (q (w 0x36323eac2830fa9 0x30bc3eb4d8d85aa 0x1da43178772985f 0x2a460788a909b47) (w 0x1f443b981cd0f29 0x369e0e687609b4b 0x369a549ca930f09 0x228a6d3ca93038a)) (q (w 0x100c6304da986b6 0x36b633c88669b57 0x36be44a84990f39 0x24162e089051231) (w 0x21226d8c277005d 0x8944da4db39a4e 0x20e4249883c9b6b 0x2ecc03989ce9073))))))) (q (q (q (q (q (q (w 0x1f843c087a5111a 0x357c3e94db7913a 0x22725aacb550eea 0x2cea6afc8bb0926) (w 0x203c41e4db9847e 0x7143db480f9092 0x15d647385749b77 0x36f616a8d990849)) (q (w 0x109616a82770849 0x16426cecd9d1155 0x18bc4514dbf8ada 0x7643b14dc19082) (w 0x2a4e6d38a930f4e 0x21244228a9d1081 0x1c60388660953b 0x234c44b84931169))) (q (q (w 0x19442d189049b4f 0x20e44244dc38bce 0x371e13b83369b8b 0x1c607680eb00e1) (w 0x2a726e4c1d50a19 0x2a763b48d711b42 0x31d26d0c22514a5 0x211c3e44c7580fa)) (q (w 0x79c3b54dcb9aca 0x20cc0f4878a9b9b 0xa4c493869e9b9f 0x8945ce820c8d3f) (w 0xa54127830100a6 0x2e763158852924f 0x374617e8293001d 0x374e444862710f9)))) (q (q (q (w 0x4ea6e6cdcd0f19 0x1f226eac0dd03ee 0x18bc4294d479a8e 0x11042f14dd79066) (w 0x94414983009bb3 0x35266a488529bb7 0x351c0f181d70f4d 0x37760eb8dd69a8f)) (q (w 0x21146efc62f114d 0x1d4e3a983509bc3 0x9926d0c27b1b41 0x5026f1c27b044a) (w 0x213a1cac391072a 0x32e444e4de59726 0x379e313885e9973 0x37a606780d10bc9))) (q (q (w 0x1d7a1f3c3e70769 0x214a6f5c1eb03d2 0x37743354de79bce 0x37b652e85069bbb) (w 0x34cc3d781e10ed5 0x370e6e1864e9a67 0xd5a6f7c24104d1 0x16bc0974df18696)) (q (w 0x17cc6ec4df38696 0x37d622285e49bb3 0x9b41324df7852e 0x32d66798cb49bf3) (w 0x194a02dc05b0b41 0x325a0a8c15102aa 0x93c50a4155843a 0xc9e3338326992f))))) (q (q (q (q (w 0x2062333c0e50279 0x7243b04dfb93f2 0x10c46c0476183a6 0x1e5c62687d29b03) (w 0x9fc0174c4d9ade 0x22cc0eb885a9adf 0x37fe0eb88529bfb 0x38063b981eb10a5)) (q (w 0x1f626ffcdff0fa1 0x7243da4dfd9bfa 0x7143e44e038fa2 0x1e0a702c7af0f1a) (w 0x2d844294e07839e 0x38261668b5896c3 0x315662a80ef11d9 0x37ac3cb81e50ee9))) (q (q (w 0x20c14b800e9bd7 0x15041e88dec9c17 0x1be40174ded87da 0x10044ba86ee9c1b) (w 0x1d0e1e5874292eb 0xf2c5a74d6f9ade 0x2c06580a4969f 0xb8c51c8bba814b)) (q (w 0x381e0e48e069c1f 0x2eea708c2c7153d 0xffc4534e1384ee 0xb846e34e1590fa) (w 0x32062b68c809b8f 0x213c3e681d30edd 0x1ed40f1889e9c2f 0x7243e94e1990a6)))) (q (q (q (w 0x351e6a388550f6e 0x386e5ae80cb0bc9 0x30da70ec2eb127d 0x38860178e1f822a) (w 0x4f24c5c98b0355 0x2c72711c0dd0212 0x2c9c2844e258b56 0x389e1f6854107a2)) (q (w 0x38a63178511113d 0x1f6a471c34b11c5 0x28ba715c7cd07fe 0x27ba651c5ab1946) (w 0xb3c03b80750166 0x19fc194894102fe 0x1c3c13786c3082a 0xffc5eb896f0e22))) (q (q (w 0xc1461f8ca3114e 0x22ac42987b50fa2 0x21a445087ed10fa 0x146417584df0c5e) (w 0x2ce28f88e31a1e 0x141428186e306a1 0x343c70e8e290166 0xc161408e24859f)) (q (w 0x3894371c27b005d 0x2bbc395854c92df 0x33545bf81ad0776 0x14f42aa855706be) (w 0x9bc0d485a30e6a 0x10544e088e713c2 0x1c3c3828709152a 0x25bc4538bd70ada)))))) (q (q (q (q (q (w 0x22ac42988a30fa2 0x18bc43487ed10fa 0x14142818351059e 0x137c71485190166) (w 0x38742c58d0f0c66 0x214c0f187b48167 0x20c10e802c859f 0x1cae317889e8777)) (q (w 0x2cc28c8ddd1c51 0x373442a40b385d6 0x1cc4059496f9bd6 0x28a43eb4aef9a1e) (w 0x122c2b08b3a96ff 0x29746ec829b0196 0x144413f87430a12 0x17926e6c2eb005e))) (q (q (w 0x37342a18b5d014a 0x373628888e305d6 0x373422d8d6f0a11 0x35be2888d0f15de) (w 0x37646e6c0a50535 0x2d3c714c50908b6 0x343c1758d6f1c4e 0x1e526b7c51111c6)) (q (w 0x1c443b980ef1286 0x72c1ff8c3f12ea 0x1ed445387d11042 0x1464317887d113e) (w 0x2bbc6b7851109be 0x70c62c8c4c9adf 0x3892716c8f318b3 0x327451f4e2f850a)))) (q (q (q (w 0xb343878705147f 0x1e5462c8e2d01de 0x32763e8889f1156 0x3274542c2e11509) (w 0x18bc410802f0636 0x35bc70e8a331c5e 0x14445778d0f09be 0x10942a14c9d8a32)) (q (w 0x9fc3a1850914ba 0x38326b7c02f0a22 0xa245d482d5047e 0x16ac51785090862) (w 0x14446878d6f169e 0x97c16889ee8513 0x3ac076891500ea 0x27846b389410b7e))) (q (q (w 0x1c2454a8e1f082a 0x15b401787110e1e 0x72c1ff8bd7187e 0x1ed445387d11146) (w 0x1fb443e88ab113e 0x389c31788691142 0xbac26f82891c3a 0x14642888aef1a1e)) (q (w 0xc6c50c4289993a 0x28667178a3285a3 0x327457782d11a1d 0x15046de42d18512) (w 0x30141388a949adf 0x197c36883650ada 0x5740ad80ed0cae 0x1cc37781af07c2))))) (q (q (q (q (w 0x2ca420a89c10ee6 0xdfc017870f0e0a 0x28cc1ff852303a2 0x229c3e88ba10f2a) (w 0x1fb443e88ab113e 0xb4431788691142 0x3274144831b160a 0x137c23785110a32)) (q (w 0x343c3988d0f15de 0x9c6256897e81db 0x27f2144cae10659 0xee449642d1969e) (w 0x18cc71385091146 0x27842c587ed1142 0x148c38388fd0e12 0x227c26f887d07fe))) (q (q (w 0x246450b8aae86cb 0x28cc36b88a30ada 0x1c1c47e83650636 0xb4445383ff0a46) (w 0x22ac138889f1c3a 0x137c059862f10fa 0x3b4230848d1a1e 0x9c61ff8d628167)) (q (w 0x11845b582eb0639 0x2cc2578d0f0bde 0x5440bf436581da 0x1a3c02380db06be) (w 0x153439287270db2 0x15ac0d48a9504be 0x310433f89c113c2 0xb8c38787050e12)))) (q (q (q (w 0x26e445383ff17ae 0x1ed445181dd06ca 0x1fb443e889f0f2a 0xc0c31788691142) (w 0x389c2848b6b0772 0x12bc230863309be 0x2cc25b8d0f0bde 0x28cc70e858b01da)) (q (w 0x343c07680b30966 0x1e140ed87a6808f 0x142a059ce051c0e 0x72443140ed8a22) (w 0x7143c841518f82 0x2d4c3e6435f8f62 0xf043b243658f62 0x12be11a8b0c895b))) (q (q (w 0x2922259c94913c5 0x31c2285c237023a 0x195e0c0874900b2 0x317411684871491) (w 0x1b661148cd08da3 0x1d961b982350ad1 0x24b61e08c710959 0x2e124f1c96b17ad)) (q (w 0x285e194826d0606 0x2bbe1e883c5136d 0x8fc03e8d810ba1 0x9941338227001e) (w 0x27dc5c24b0584f6 0x2a54387826d0d86 0x1f8416581d717ae 0x22ec41888db17fa)))))))) (q (q (q (q (q (q (q (w 0x30e43108d3710c6 0xc545c249f78a32 0xa6458289f704ee 0x116c2338c5d0bc6) (w 0x14446f68aef0a0e 0x233c07684df04a2 0xb2c52349f792f2 0x27de4fb802e948f)) (q (w 0x2c3622d846718b9 0x141c1108467146d 0x25e40178c0595de 0x27de46789f70a22) (w 0x31c62838aef1009 0xa6440282511609 0x141c22d84670bc6 0x9446444507969e))) (q (q (w 0x1c1c402826d148e 0xffc2b68bd71606 0x14646ff8507114e 0x14446f6889f1146) (w 0x233c26f88530596 0x2084023883b10fa 0x2a52582c9f71156 0x321462c8c0704da)) (q (w 0x229c2b68805062a 0x37b444f88a30a0e 0x137c58285190a22 0x20ec43e88cf01da) (w 0x3b64fb88ab008e 0x3b42888c051009 0x11c4fb883b119e 0x2c342888c7081db)))) (q (q (q (w 0x233c4fb883b01da 0xb2463440ed808e 0x2dac3c5870f0606 0x123423084b70a4a) (w 0x20f43d681e309be 0x1da4594802e8a0f 0x127c3618d0a93ef 0x203c387826f0936)) (q (w 0x21142b68bd7152a 0x1f9c26f83b9169e 0x212441a883f106e 0x210441e87ad03c6) (w 0x203e02380ed1c4e 0x116c6ec84611b99 0x238c713880f0a12 0xb2c49f851101da))) (q (q (w 0x11c42488171066 0x1da4182802e901f 0x1b044b585270802 0x20f4712826d065a) (w 0xac40aa8d4c860b 0x9bc18982a30552 0x1ad447e832d0652 0x2f5c38787070d86)) (q (w 0x1f1c0eb8305108a 0x203c0bc8a330a32 0x18cc26f88330596 0x20fc41b87e701da) (w 0x20f44248817127e 0x38a20aac0470a22 0x389c4718b4f05a2 0x203e288893f01da))))) (q (q (q (q (w 0x3dc473865f194d 0x1c1403a807719aa 0x2f5c6a78711152a 0x203c42283ff0ada) (w 0x14643e3814f0396 0x137c3d68e271082 0x20ec3f380ed0ba6 0x24fc2c58835106e)) (q (w 0x144441e8849102e 0x136c4ba480f808e 0x27dc582c6cd03aa 0x203c18d85190f8e) (w 0x20ec07684df02aa 0x11c288883d106e 0x17bc2838a3682ab 0x298451945079066))) (q (q (w 0x17bc40b8507101f 0x55c06d817e8a0f 0x1c9439386530d1e 0x155c12f854d043e) (w 0x31042b58a950b22 0x19fc473806305c6 0x1c3c382830303ba 0x148c5b5878b0772)) (q (w 0x123423084b70442 0x18cc26f87ad146e 0x20d441f883b0fce 0xffc420853d0bde) (w 0x203c41e89b9108a 0x17bc0a98cad0a0e 0x144449f858b02aa 0x3b40238837102e)))) (q (q (q (w 0x36e315885a80c7 0x556039827313b5 0x1d403b80f70cc1 0x127c5a981ab071a) (w 0x22cc474814f0936 0x1aec3f888bd0fb2 0x2b3c136832d0c56 0xee41e583d10e86)) (q (w 0x3dc0ca41578596 0x2d4c1fd852701fa 0x1b04474896b0356 0x1a820bfc14f0d76) (w 0xcb4194830d0612 0x22cc0a7897502fe 0x18ac3f888bd0fb2 0x16e40ab85090892))) (q (q (w 0xb2c26f84f30a32 0x55c31587b882af 0x14646a380db1aa6 0x1dca0abc8850a22) (w 0x25ac2938401050e 0x1d0c136832d0d82 0x294c4a4417f89be 0xbc1b98287032b)) (q (w 0x3a4200848b0ee6 0x252c1598527043a 0x1aec360817512d6 0xa2c45582cb113e) (w 0x23f42b98cbe84bf 0x149c48b8707093e 0x1c8c3a083f50bda 0xc242bc86630ba2)))))) (q (q (q (q (q (w 0xcb4194826d061a 0x116c6ec846104be 0xb2c0bf85090892 0x1ed44558853113e) (w 0x22140ab88a10fda 0x137c2dc85191a8e 0x18c07686330ba6 0x196a0abc5510a22)) (q (w 0xcb4194826f0612 0x1c3c03a86c3191e 0xffc5eb87111a9e 0x1ee43ec88c9029e) (w 0x33fc31587f1117a 0x351c06d8d530596 0x33540d640db89e6 0x2cf414881471296))) (q (q (w 0x93c352800f0162 0x1dcc5c2865b095e 0x9cc13783030612 0x1ad4196832904da) (w 0x201438786c3082a 0x229c44f82cb17ae 0x1ed445588530fa2 0x351c2e988a10fda)) (q (w 0x55c28c888501b6 0x1444031804709be 0x78c42d40b19586 0x238c3a941578f72) (w 0x150c59385090796 0x5fe28880ed0162 0x248a06dc51901b5 0x1824184849f0936)))) (q (q (q (w 0x9bc36188fd0652 0x2f5c54a870f0e0e 0x229c44f856d0596 0x1ed445588531146) (w 0x55c67f40db81b6 0xee406d8e190c56 0x3b42a18b270a12 0x1444058817f110a)) (q (w 0x389a058cac309be 0x291a06dc0ed0a22 0x1d8a0bfc6bd0ada 0x31d212fc7a703be) (w 0x26dc21883b50502 0xd92143c5ab145e 0x994037826d11f2 0x252a1fdc251125e))) (q (q (w 0x15b41fd821d0d62 0x14f41458287110e 0x2bbc2848a5d1bb2 0x34ec40e8883005e) (w 0xfee28c887d1116 0x2d3c2848287005d 0x285c196428781da 0x24bc37a848a893f)) (q (w 0x252c159821d01d2 0xb2c24f86bb02ea 0x9e4133450784a2 0x353c4ba806f0efe) (w 0x1f7c45c83ff029e 0x141c45587bf11a6 0x116c6ec84610516 0x137c1288aef0a12))))) (q (q (q (q (w 0xbc28c88e301da 0x1bc1368aea8a0f 0xffc2b68d4f152a 0x208c413882b0f8a) (w 0x141c410882f0f56 0x137c28c83fb050e 0x2c406d806301da 0x14646a343fb8a22)) (q (w 0xfee28883fb0a0f 0x9b40378a0b0ff9 0x15b41ff8a951a9e 0x146414387c910ba) (w 0x1ebc427885309be 0x141c42a886110b2 0x2c406d806307f6 0x24543ce40b18a22))) (q (q (w 0x75c3e240db9186 0x15fc60e42879046 0xc6449682350eca 0x227a283c02f07f7) (w 0x136c515454d99fe 0x27040d683df0092 0x149c3878705082a 0xa2c53d80f70a9a)) (q (w 0x190c16385e117d2 0x2c74037824d07ea 0x319411380370ba2 0x11c26f858504f6) (w 0xde00885430a32 0x299c31583ff01b5 0x291c1dd877881b7 0x2f5c2b68b050e0e)))) (q (q (q (w 0x2fa431588c91186 0xb2c06d8113006a 0x1adc194403586da 0x1c1c13786c311fa) (w 0x15b45eb8a950e1e 0x22843f688a3114e 0x15346a982cb006a 0x24b40bc8633006e)) (q (w 0x28cc0238507110a 0x3b428083190a32 0x2b0c26f80630162 0x2e7c4964035805e) (w 0x1fec06dc02f0632 0x18c28c8501006a 0x306a01ac0ed0162 0x1b04474896b035a))) (q (q (w 0x123425a82890d76 0x1fec13583a100de 0x8e41228243085e 0x16ac136814704f2) (w 0x26dc5c282ff06da 0xbc18c8251125a 0x137c01a8521076a 0x28cc28c85010a0a)) (q (w 0x3b405880630632 0x1b3406d876a806b 0x2154427885b0752 0x1daa06dc5190f92) (w 0x9445c28279160a 0x21543e480db005e 0x146401a8853109e 0x2c418c850109be))))))) (q (q (q (q (q (q (w 0x21fa01ac0ed00c6 0xc5c5da40b19af6 0x1e74315879481b7 0xeec2958ac28777) (w 0x1d6c48045079aa6 0x167c3b3452b862e 0x334a2b9c7c51056 0x15e411d8b1f013e)) (q (w 0xc5c6b6820b065e 0x146428883171486 0xf840d68e2a813f 0xd4c17e806f028e) (w 0x8ec2b389491bde 0x2e142578249049e 0x290c0e1827d17c6 0x10544e0802f062e))) (q (q (w 0x82c479870f0e0a 0x2214521854d0386 0xd418b84df013e 0x146428880ed00c6) (w 0x141c1ff8a66813f 0x179c0e187530a9a 0x14245b58a430796 0x27c2a18885164e)) (q (w 0x18c01a831709be 0x27e28888e301da 0x9dc197c2e117c5 0x18c01a809f005e) (w 0xdc561409f81da 0xfec62c88850a22 0x5e428c8511125a 0xd418b809f1466)))) (q (q (q (w 0xde01780ed00c6 0x7f42a68a1f0a0d 0x36c52185e70386 0x27c28884df006e) (w 0x3b40318035062e 0xd4031809f14ae 0x94413b8b84806f 0xf442cc409f862e)) (q (w 0x36e5938509078a 0xd41e5c09f005d 0xd601b80ed00c6 0x1f4a01bc2411975) (w 0x22cc45a87751a96 0xba1fdc89f0f6e 0x177c2a185078db2 0x17bc51b847b0902))) (q (q (w 0x25822bfc0ed006a 0x16741798a3708f6 0x2dac2848649078a 0x15fc34085110bde) (w 0x3b401a85ef00c6 0x184c2c085b28aff 0xba329c5ef0442 0x19fe2c98661972e)) (q (w 0x141465e865302a6 0x140438683191466 0xd42bf85050a06 0x60201ac0ed00c6) (w 0x2922031c74900b2 0x140e119892714d6 0xa544d886470da1 0x2b5408c81708aff))))) (q (q (q (q (w 0x142c281857f0966 0x18c0b844b38a32 0x37dc54b89d30e92 0x3b428c84b30a86) (w 0xba259c035127e 0x12cc18c86570d52 0xd4076893f052a 0x2a5466a8b988967)) (q (w 0x2f5c2b68d4f0e0a 0x2104651884507fe 0x36c4718e270a7a 0x12cc07684df0f5a) (w 0x75c42488371076 0x144441e85190f8e 0x1642281c0471066 0x168c4228d710ad6))) (q (q (w 0xfb42bb8e211216 0x20f441b803506d6 0x122a285c0470a22 0x1e2c08a8c110bba) (w 0x2c6c39a82c705a6 0x137c2d5830505a2 0x212441b803501da 0x20f428c87c703ae)) (q (w 0x9a208ac0470a22 0x155c10e82c51c16 0x254c39a8a6b0a7a 0x9b40d4802f0b46) (w 0x2a543b488e713c2 0x15b458287050e12 0x210408a884517ae 0x140c2828a330a16)))) (q (q (q (w 0x146441e87c703ae 0x20dc42488330a22 0x3b402384df1076 0x296a08ac4b3006a) (w 0xf142ce825514d6 0xd4586850907a2 0x47409142d18a22 0x45416883190cae)) (q (w 0x45601a80ed0966 0x48e11282d50df1 0x87437c430584fe 0x17142ab82c704da) (w 0x21141ff856d122a 0x389c29e8841060a 0x1c14473883701b6 0x35c4292870913c2))) (q (q (w 0xbc70f878b03a2 0x20f428c87c71092 0x20ec31588430a22 0x11c01a811501da) (w 0x2bc46c540db89be 0xc6c6b78b29153a 0xbc70f80db1432 0x18ac4218511107a)) (q (w 0x45407680471076 0x4746c64047806a 0xc5c25982d10cae 0xd40768115008e) (w 0x36e2f7880e808f 0x28dc230831d16d5 0x11c2f780db0a22 0x11fc16040db81da)))))) (q (q (q (q (q (w 0xa5462e82dd1356 0x254c2a141158bde 0x109413b8d8314d6 0x8841e8802f17f2) (w 0x45406d82d90eba 0x3b401a80470bde 0x11e3b0825e806b 0xb143548119001d)) (q (w 0x8945cb82c281b7 0x3c010826a81db 0xba08ac293057a 0x97e03781199bde) (w 0xb466228cb50f89 0x11e216cc5f1146d 0x741d04305931e 0x2df43e6401d804a))) (q (q (w 0x209a1e8c87b103a 0x109644987d716fa 0x11fe3c28b7d0f11 0x12ce20d85c70e69) (w 0x2252281c23f04c9 0x31221d4c3a918ae 0x1dca282c1ab11ea 0x1cc0d7450999da)) (q (w 0x16e128805a8a17 0x15de039827312c5 0xe322bfc593172d 0x2b421c6c49d0942) (w 0x9045d1449d80ee 0x344c58144a18bea 0x149a2afc56b0abe 0x2922e3c3f709c6)))) (q (q (q (w 0xdbc19640a58a2e 0x17d60a681ac86df 0x194e004800d0241 0x2f622680bd13d9) (w 0x6aa096c12d0a89 0x2d60758129016a 0x2042075c16f15b9 0x94450a468184ee)) (q (w 0x1bc358c02f0d43 0x1aec0558a348d6f 0xb4c34288e911fa 0x1bd635d8afa8da3) (w 0x1aae2f686ab0521 0x1c361028a890a75 0x14921f3c3c307cd 0x123429247118946))) (q (q (w 0xafc08a82c28e47 0x1f72392c251044a 0xc0c0748963037e 0x24bc34b885f00de) (w 0x2e5c392826d04ee 0x9440768db5044a 0x217c0e987dc81db 0x9dc497808b0efa)) (q (w 0x8945cb872504f2 0x232c12880ed1b6a 0x1c9e40880ed8c52 0x3172118c231125d) (w 0x2340074743886a 0xa4c06483008ea7 0x1d0e2f387428527 0x5b428e475b88ea))))) (q (q (q (q (w 0x1cd427e86508ebb 0xf0402d47618a26 0x16e2898515176e 0x1732407c9771a35) (w 0x1742421c5830dc6 0x6da42fc58316f6 0xa3e14788b3829a 0x32a2461c353156d)) (q (w 0x128430c48c9854e 0x1ea2250c5830c26 0x1c02250c4a10a5a 0x1b8c5d146139986) (w 0x53c6a146e38b0a 0x1b8c1a8470182be 0xf161e283b48dc7 0xba3d4ca53005d))) (q (q (w 0x27fc30c48f38466 0x27b65708dfa9247 0xba4cecde51339 0x26dc01749f7925e) (w 0x271e4e383de93ff 0x285e44f862f1079 0x14166ca85051075 0x208c3cb89d518a9)) (q (w 0x16ac5e849d590aa 0x16641e187349433 0x54c14a8d849457 0x261a52ec5ef0bc2) (w 0x374a4c3c0ef039e 0x151254ac88514ba 0x297254aca950e62 0x2a544428dd30a82)))) (q (q (q (w 0x2a560e78c5494bb 0x2f3254ecd5b118d 0x18844464ab785ba 0x221256ac87d15a3) (w 0x7245724add8a26 0xc642df87b10e72 0x193c2b6884f0606 0x17cc2d188831442)) (q (w 0x189c44487191596 0x92456a8add1b0a 0x221c29783f5058e 0xd3428a87cd10fa) (w 0x16fe28985111116 0x276126809d19a5 0x274572c279005d 0x2762df85131276))) (q (q (w 0x1e44575cd3d0f61 0x2baa578c1cf0392 0x27d44c58791029e 0x2004112881d0202) (w 0x2bc410e88830ada 0x8a40174aeb847a 0x8e419b884f15d6 0x14dc28a809d0f9a)) (q (w 0x21ec43e88870a66 0x16fc28985111116 0x2bae1698790813b 0xcdc126884f0072) (w 0x144c445853715ca 0x2c36112802e95f7 0x8e419b884f1a76 0x24ec29b809d15f6))))))))) (q (q (q (q (q (q (q (q (w 0x34ea04ec5bf0a26 0xcdc427823f1c1a 0x14dc2df809d048a 0x37c0a24afb8a26) (w 0x23f430484990f22 0x1bc40e89310d0a 0x9a425786f9001e 0x2bc457d880114a6)) (q (w 0x16241228337109e 0x2742b5823f0496 0x21ec29985370b7e 0x24ec1a685150f9a) (w 0x27628985111116 0x158a06fc251093d 0x24ba2b1cacd071e 0x15841c78377004a))) (q (q (w 0x2b36139832a8b7f 0x1504578c6271111 0x2b76289887d15ba 0x213c2af8d3b1605) (w 0x2f1401488df1c2e 0x34bc1bb8423066e 0xe64552809d048a 0x144456e85630ad6)) (q (w 0xfd428988870a2a 0x16c01743998a6e 0x222404e87e30c8a 0x18843138a2b111a) (w 0x144443e8d85110a 0x9446c2405b8a26 0x14dc19b8513172e 0x157e1cc805b0a86)))) (q (q (q (w 0x34ec39785750df1 0x9cc58185c5058e 0x14542af884f1c2e 0xe64441856d07ea) (w 0x16c29e888b110e 0xcb22afc5130ede 0x8344278e171a76 0x9444468b97013e)) (q (w 0x155c6c28621043a 0x1ce439786c311ce 0x14542af826d0b8a 0x220c2b683f510fa) (w 0x14f4289888b110e 0xe6402d85450a86 0x274211405b805e 0x8245e0405b80b6))) (q (q (w 0x1c7c20a8364813b 0x14f43d885570392 0x2cd410e806f0632 0x31d41328267170a) (w 0x274427880104a2 0x36144428621111a 0x14543e6887d0ada 0xd9613685131116)) (q (w 0x221440082511695 0xe6613685131b0a 0x157e40e8d3b189d 0x144c1b283991105) (w 0x14ec0cb835e86cb 0x94528806f0cca 0x2b4057849906a6 0x91c3c88c450ace))))) (q (q (q (q (w 0x250c3ea82490476 0x144443d8209066a 0xd7e28a85130f9a 0x1b41ccc50115a1) (w 0x12c1bb853b0696 0x2b4057802514a2 0x92411d82470ace 0x144c288805b10fa)) (q (w 0x1aec47487c28aeb 0x7fc19687910f62 0x15d4332c1c3040a 0xb1c445835f109e) (w 0x1f34443805b06ca 0x21f4288887b0a2a 0x82419b435f8a26 0x13e432187e28aeb))) (q (q (w 0x1504288851307da 0x1794179876087db 0x2a945f685af078e 0x14ec36b8b47162e) (w 0x2234444854107da 0x361444286210c4e 0x220c02d887d0a22 0x2bac33247618a26)) (q (w 0x213c3b082050ccb 0x21ec43e835f0aea 0x222c28a87cd0a22 0x144c441888706ca) (w 0x814332884e86bf 0x91411746658412 0x150444683ed0a76 0x21f428888850c42)))) (q (q (q (w 0x21f4578805b0a26 0x199428988830a26 0x1f34445888706ca 0x21f4288887b0a2a) (w 0x1e42117c35f0a26 0x25fc3d8850f0f86 0x21ec43e852d0a02 0x145428987cd0a22)) (q (w 0x213c57a87b086bf 0x143e18183170632 0x1d8629d848d1b85 0x1f0c12483db0f21) (w 0x13e41af87b10496 0x143c3b0852d0a02 0x1884313888d1112 0x1ce436184151b0a))) (q (q (w 0x8bc2a8856d0b8a 0x21f444383650cca 0x222c28a87cd10f6 0x8be02d85130a22) (w 0x1e44125824907b5 0x21ec43e87c306be 0x16c28a87cd0a22 0x1ec427c85310a5a)) (q (w 0x1c6a1afc5130a02 0x1b1424789190a1e 0x168c1df840d0dce 0xd9643288810b82) (w 0xf145c286490b39 0x9b44008c7504a2 0x278435d888506ca 0x1a1434388e911fa)))))) (q (q (q (q (q (w 0xdfc313888906be 0x21f4443851f12fe 0x222c28a87cd10f6 0x8bc04c85130a22) (w 0x144c43e8ad10aa2 0x22241f6888486bf 0xd7c4418ad50c4e 0x144c6c2851310fa)) (q (w 0x1e44695881c86bf 0xd9607480f10202 0x2884206cd3b109d 0x182430185e718ba) (w 0xd9423b89930e8a 0xe046c28621111a 0x14543e68385070e 0x10ec44484351116))) (q (q (w 0x144c43e851110f6 0x6c466a8556891f 0x1d3c3a2841511ce 0x220c2b68919120a) (w 0x29cc2f3853d0a82 0x290c427466598ba 0x1ec40e181cf0632 0x1d3c20a87c30356)) (q (w 0xb3407885e7146a 0x1b164458791103a 0x213c18181cf19dd 0x178c510864f0516) (w 0x2234332881d0d8a 0x3614442862109b2 0x1c343c8849901e2 0x123c4ad83b9077e)))) (q (q (q (w 0x10d421d84371112 0x21f443288810a3e 0x222c28a87cd10f6 0x26604c85130a22) (w 0x288442781cf0de9 0xb345b985e71326 0x26f21dfc49907f2 0x2dcc42789931a76)) (q (w 0x16bc24685e715be 0x814386853b1be6 0x21ec40e83bf0f22 0x144444585150f9a) (w 0x188444688851b0a 0x16721dfc51310fa 0x1c2c11c89eb0762 0x16bc09a8137041a))) (q (q (w 0x81438686db0a76 0x5a40b14135852a 0x6043a486510b26 0x10543e187b10632) (w 0x1e4424c84750dee 0xd941df8295026a 0x1884313888d1112 0x21ec43e8d85110a)) (q (w 0x144444585150f9a 0x3c423a41358a26 0x26409a41378932 0x144c443822f06be) (w 0xd94444409980b6 0x4d643e8d850c4e 0x9cc427422f88ea 0x213a1afc3170a1e))))) (q (q (q (q (w 0x81c10e822d0abe 0x2a24441853b18e6 0x19442f385af1232 0x1884446835f0c9e) (w 0x189c4448d85110a 0x264c36186b50e8a 0x1f3443d887d0dee 0x144c288888b0a2a)) (q (w 0x123e13985c2877f 0x1f3443d83bf045d 0x144c3b785110a2a 0x4cc2878d14845f) (w 0x23a436d86bb020e 0x4d444481ab052a 0x70c43d887d0c4e 0x1ec40a785110267))) (q (q (w 0x14543e6887d03f6 0x144c103884f04e6 0x34ec47c8a54877f 0xefc568455f903a) (w 0x213c139855f1b0a 0x70c0fd82070f62 0x21f4117848d0a76 0x144428a87cd10f6)) (q (w 0x3452117c5130ede 0x41c196850f058e 0xa5447486db0d76 0x189c09a88890356) (w 0x2b4428087b1029e 0x14543e6887b10fa 0x1ec209ac5130a22 0x4d42af83998732)))) (q (q (q (w 0x361443d887d04e6 0x144c28a87cd0a22 0xc5c1708332826b 0x4d44278ad1077f) (w 0x3614298876f10fa 0x71c1cc41358a26 0x1f3443e822f026a 0x4d6289876f0a2a)) (q (w 0xefa117c51315a9 0x274c69643998a62 0x9cc2af8c5d052a 0x1ec40e38399109e) (w 0x14543e6822f0a02 0x10ec44484350ede 0x221c02d8099026a 0x144c43e851110f6))) (q (q (w 0x8be28987911b0a 0x22121ccc5131b09 0x2a2418c86510b5e 0x7ec29d8ad10a26) (w 0x157a1dfc51310fa 0x81c42782730266 0x19442d78a890a76 0x6ac47486bb06be)) (q (w 0x2214310888d06ca 0xefc3d881c7029e 0x10ec444822f0732 0x21f44438791026a) (w 0x144428a87cd10f6 0x144c04c876f00b6 0x150448c888280b7 0x4ce62e8a730bce))))))) (q (q (q (q (q (q (w 0xb342f1828b036d 0x2234099881d0d8a 0x221431088fd1112 0x2b8c34284350876) (w 0x49c43e814f0f86 0x4ce6c2888b0932 0x6840a386650d89 0x2c03580e3088e)) (q (w 0x203c2f985a30b5e 0xc6432786510a42 0x189c44688890a02 0x21ec43e88850c42) (w 0x144444585150f9a 0x361409987b10a26 0x49c0e6849901e2 0x221c04c876f00b6))) (q (q (w 0x222c28a87cd10f6 0x308a02dc5130a22 0x144c2a08b350452 0x31dc5f8409984a2) (w 0x4d613b82688267 0x29c2117c2830ae9 0x37cc518435f839e 0x22342f789c506cb)) (q (w 0x144c43e88850c42 0x144c43e8af100b6 0xca44aa835e8733 0xefe0e786c3082a) (w 0x22342f783651355 0x144c43e88850c42 0x143e2898dd300b6 0x143a1b2c3650c2d)))) (q (q (q (w 0xf7a1ccc3990492 0x53c2bd43a98752 0x157e18a8b288a1f 0x15d612882791709) (w 0x2edc4bb8a7f0a89 0x2d2c63a8bc9001e 0x1996631825104f2 0x1b1616187290c31)) (q (w 0x224236dc0df005d 0x9ec5a546e78a4e 0x2b2394c2510e37 0x1f3a39cc0830062) (w 0x7243a4c8910a2a 0xe4057476183c6 0x7143a4476f80ca 0xb843d9879303ba))) (q (q (w 0xa0c19a8337062a 0x21423a4c1c318c6 0x2a223b0c7490ec2 0x22523e1c52d1a3e) (w 0x223c04b86650c56 0x347a332c7610f66 0x9e469147d589fe 0x20060cd8af30a5e)) (q (w 0x65c01d8bf30279 0x8ec0a2487b95e6 0x1c3413c80a104d2 0x1994631880110f6) (w 0x3743ea85130f86 0x1f3c0e78793001e 0x1ecc3a488510a2a 0x28640181c30ec2))))) (q (q (q (q (w 0xec3b782410289 0x1f0c0cd8af30a5e 0x1940e787930386 0x14543e787610f66) (w 0x227201dc74910a2 0xbfc18c819b8c42 0x1dbc12180a900aa 0x19401d80e10846)) (q (w 0x1ecc63181c30142 0x223c0e787930ec2 0x1d2442885150f9e 0x2a404188028077) (w 0x384211803100ab 0x14543e781cf0f26 0x1d843d9874910a2 0x1c32050c03b0386))) (q (q (w 0x108c05080670326 0x1e4c3b087b301c2 0x214428a87cf039e 0x37bc40140a18e92) (w 0x51409e80270042 0xec01880a10f86 0x14543e781cf0f26 0x1ecc3a488510386)) (q (w 0x8408c403b8ec2 0x14cc0a2813d004e 0x73c3c980310386 0x25dc42881670f9e) (w 0x318c3b087b30076 0x90409d40a18e92 0x19c05480af0042 0xc40e180a10e1a)))) (q (q (q (w 0x59c3e781cf0f26 0x1ecc01d897710a2 0x2863a48c630ec2 0x63409e80210151) (w 0x70c05084b10a5e 0x1f3c0e787930062 0xec4bb885102ce 0x1d2463187610f66)) (q (w 0x61c21180548143 0x1e4c01880a101c2 0x25dc0b387cf039e 0x214463181c30076) (w 0xee3b087b30e92 0x4140858c97001d 0xbc0b380870382 0x7a40eb87930f9e))) (q (q (w 0x1d843d9803b1122 0x70c3a48c6310a2 0x156642802e8077 0x7ac42881e10f66) (w 0xec4488d730ee2 0x6360b382fe8143 0x7343d980550f25 0x1dc428a87cf038e)) (q (w 0x323202ac0a10076 0x1dc402a885103a6 0x4444b4403b8076 0x2e5c40140558066) (w 0x160c4a240a18276 0x9b412680a704c6 0xca419582c7133e 0x840d588e90d76)))))) (q (q (q (q (q (w 0x15405080e9004e 0xbdc0c588510066 0xec18183150312 0x2864bb81470f9e) (w 0x223a0c4c4e50a49 0x8409e41938c42 0xc405780ad030e 0x2860c280a083c3)) (q (w 0x14720c2c8eb0651 0x15e42e842638112 0xcb42de85288963 0x23f435d87050c12) (w 0x2252272c68511d2 0x123436e46659936 0xec2f789c510be 0x1d2606884468dbb))) (q (q (w 0x1d861148d971695 0x1504401876f84a2 0x17023d9cc630cca 0x291c4f0821d1bf2) (w 0x15b424f86bd0d7e 0x27c44d8851133e 0x166c5c085a302a6 0x318c40f803b04a2)) (q (w 0x1f0e3d988930b72 0x100c205805b1121 0x226c4cf856d1606 0x9cc42885b90076) (w 0x1f0c332405b90a2 0x66e0cd888e8f87 0x1f3c54a80a10f25 0x51c0de83030646)))) (q (q (q (w 0x18542ec8ae705f6 0x214402d892f1882 0x2e5c13b8239048a 0x224c40f82790ee2) (w 0x1ecc3e1854304a2 0x5fc24f405b98c6 0x3624428899f1136 0xec0c9889d013e)) (q (w 0x8ec10e8893103e 0x150c128805b04ca 0x16e3d98c630f86 0x149a050c2a71355) (w 0xffc294417f8816 0x200c02d88988327 0x8d4675405b98da 0x1f0e04382688f67))) (q (q (w 0x281a3eac08f0f9d 0x318c312880184a2 0x189665c805b112e 0x18942a387290a89) (w 0x189602d889718c6 0x172c136856b1205 0x27c435e47298b9e 0x1896312880290f7)) (q (w 0x105400789570fa9 0x14a42f3870f0ab6 0xec44885a7122e 0x1f5603787931136) (w 0x1f545d185391961 0x9a452985d107ea 0xb8416383351372 0xa14198823b0492))))) (q (q (q (q (w 0x189440f8803062e 0x14e602d889718c6 0x28842f1855b1735 0x2e1412886648ab7) (w 0x16c44b8c6304f6 0x28dc254885e8fab 0x224459686dc903f 0x160c62084a1058e)) (q (w 0x362250c8510076 0x1b760d681af01fa 0x16c44b8a0d0cc9 0xfd409786e68ccb) (w 0x137c32485cf163a 0xca4360896b0cca 0x189401d84a1133e 0x9ec181853910a2))) (q (q (w 0xca2097c05b112e 0x226c4cf85cd10f6 0x4bc2f385ef0c8a 0xec3ea830304f6) (w 0x2144312805b112e 0x107c2e8403b8a72 0xee01d880280b7 0x4be2f28de9088d)) (q (w 0x32aa22dc45b0e91 0x90422c85cd13be 0x160c62089c50bc6 0xec0cd44a18bde) (w 0x1f4468b81b08077 0x189649c88528a73 0x233a332c073138d 0x10e400a46e78632)))) (q (q (q (w 0x264c6908473068e 0x1c14317862d1382 0x11ca00ac35b0a52 0x150459a4347944e) (w 0x18b62af802e8873 0x294a381c1c90e05 0x23b419447498482 0x9ac02981148fab)) (q (w 0x150c5394115857a 0x94410682331026 0x380c42942bd849e 0x212416588329007) (w 0x20ec401862490f7 0x21840e487be8c4b 0x225e6b288549103 0x10ca091c2770245))) (q (q (w 0x145c44c4433872e 0xffc444849311bf 0x112c21f488991ae 0x320a225c47708f2) (w 0x12c03648eb8766 0x23b605680af0097 0x262c17882ef1425 0x13ba47cc0ef0592)) (q (w 0xeb21c1c3e10706 0xf0440843ad8786 0x2562481c6290632 0x64a482ccb3048a) (w 0x7bc52149399ae2 0x3bc4ed49458632 0x2ce42e149558592 0x25a618b8a4292b7)))))))) (q (q (q (q (q (q (w 0x18a446c83cb1195 0x2d2c2a28d40933f 0x1a84037896304da 0xc0c18c87bd0392) (w 0x40440882510bd6 0x267c6f38727105a 0x14542888be51132 0x232c46c86290a26)) (q (w 0x191430d88888e4f 0x166c46885250e46 0x23a42a28ba90e0a 0x2d4c5cb8b4b047e) (w 0xc643de84e71a9e 0x22a446c8c0704ca 0x232c1288727116e 0x151459a461b8c52))) (q (q (w 0x3c08a8c270122 0xbfc5a682fb0bd6 0x353c3de83191206 0x9e4468877d0816) (w 0x23645cb86a104f6 0x94439388b71152 0x75c30d86291196 0x1a8230dc727116e)) (q (w 0x232c30d872380de 0x139c69c461b8c52 0x2d2c3de88d104da 0x151418183190e36) (w 0x374c5db81eb169a 0x23c049877d001e 0x236435080870116 0x94439388b71152)))) (q (q (q (w 0x186c3ee86291196 0x63618c818c8c37 0x168c2d585c311a1 0xba38dc8cb11b2) (w 0x1c41c6461b8c36 0x1e843be81ad0356 0x25140fc81fd17ca 0x135427184e70f7a)) (q (w 0x1cdc4b585270a52 0x22fc43a87f30e36 0x2b7c39388b71152 0x379c18b8a430386) (w 0x1c631488d90c36 0x2f943d0810311bd 0x1df46e981f50406 0x1c40fac40b07fe))) (q (q (w 0x234439388b71152 0xc5c52181c3181e 0x2364465861b1bce 0x7d42e140718c52) (w 0x22a4038868713c2 0x2b7c2d18727116e 0x290c0e18c0f11a2 0x232c30d8de7062e)) (q (w 0x1df2038c62911b2 0x139c20587bd03fa 0x235c2518b8d122e 0xb1c17087a117de) (w 0x70c038826d0662 0x288446885e71486 0x186c6f38317181e 0x22a446588d90c52))))) (q (q (q (q (w 0x1512038c727116e 0x301c324859b1696 0x9b40fac02f04a2 0x1c446588d90c52) (w 0x1c244f0871a871b 0x137c39388b70a4e 0x149230dc38d00e2 0x1c6e360896b1112)) (q (w 0x232c46c81f50c51 0xc5c2f541f580e2 0x379c34081f48e6f 0x1b0438d86688d03) (w 0xb2c076882c8cd3 0x1c9c45b8669065a 0x1a041c6807109be 0x17da38dc02f11ae))) (q (q (w 0x236438d88d10b56 0x9ec46845f79196 0x17dc181832b0cd2 0x1c426f8727116e) (w 0xbc34081f5071a 0x19a613c877c8bef 0x25ac01781f502fe 0x1a041c6832b0d82)) (q (w 0x1c426f8727116e 0x20042d5812c8e37 0x149c1fa871b11a2 0x18a419586c112d6) (w 0x1c9c45b88cb11b2 0x1a041c6807109be 0x3a096c5f7005e 0x1b2c2a283c50f66)))) (q (q (q (w 0xe36128859b136e 0xe3430d840b0cd1 0x2c545a6827b11a2 0xbc128812d0606) (w 0x1c9c45b88cb0c52 0x1ef2038c1f500e2 0x75c0f187dd031a 0x94407687371bce)) (q (w 0x1c9c45b8071005e 0x1c646588d90c52 0x37fc0f1818d0f69 0x15d43b940ed864a) (w 0x2f9470181d30632 0x2364076889f0a2a 0x232c12880710c4e 0xb5c2f540ed8c52))) (q (q (w 0x3b46f383170666 0x232c12888d90386 0x45416140ed8c52 0x301c14e8b970472) (w 0x9445a682fb162a 0x2eda08ac6291196 0x22403e8b4b0a8a 0x4b6350825104f2)) (q (w 0x75e50283ef176d 0x9445a585450b42 0x7d631488cb0d42 0x168c3228c431b39) (w 0x151445183c70b36 0x145c68b429d84a2 0x2f944b180e916be 0xa74350806f0126)))))) (q (q (q (q (q (w 0xc0c19586bf13c2 0x914076809f1bce 0x2e5c0fa826d04f6 0x1c4313811504a2) (w 0xa7631488d91196 0xb5e201895b07bd 0x27044f0829d1ba6 0xcac45386bb0d7e)) (q (w 0x1dcc0fa826d04f6 0xc0c350806f025a 0x3b404f8de7022a 0x236446580710c4e) (w 0x9cc45340ed8c52 0x379c0968ba90ee6 0x301c1328317047e 0x1c431388d904da))) (q (q (w 0x45631488cb04a2 0x28143e880930769 0x15144c383c70b42 0x36d45a5821d1042) (w 0x944038862704ca 0x1a8408a80ed0f42 0xb5a049c6291196 0x1afc4f086bb1382)) (q (w 0x51c6ed882083eb 0x2f9400781ad12aa 0x374c4c0808d0122 0x794350806f022a) (w 0x18a4465812d0ee6 0x3b43d080710c4e 0x45435d81f511d2 0x4b43b986a100de)))) (q (q (q (w 0x9ec45386291196 0x24e03886270126 0x17ac1288b970e49 0xcac1818b1500a6) (w 0x4b43b981e50126 0x94403886270d42 0x3b43d086291196 0x27c6f34071822a)) (q (w 0x232c46c862900e2 0x24e0678d0480e3 0xf9a076c56d1605 0xc6453a411580ae) (w 0x7d64c98750825b 0x24c2038c071005d 0x2b3214ec101060a 0x74c2bb42d78606))) (q (q (w 0xcce2c887d2860b 0x17fa1c6c29500e1 0x279c51543e786b6 0x22c40e8879a8aeb) (w 0x73c44b45778fae 0x16466e587970fa6 0x224c45881030f35 0x4822fbc8a30fae)) (q (w 0x1f6a110c221054e 0x300c45a43338666 0x2c3415f461b943e 0xd628b80348c4f) (w 0x1e2a091c123005d 0x100c1f04629922a 0x1a0607a84768cd3 0x8c6bf46cb892a))))) (q (q (q (q (w 0x73c24c89828047 0x1c9624c84768e37 0x1e32393cc0d001d 0x1aec1948861146a) (w 0x1cde34288e911fa 0x4da3bec927005d 0x330c5d147a18e86 0x1ef613c8b748f67)) (q (w 0x17423eec4930a49 0xe3415f47f38502 0x204616580ec9003 0x20b61398a8f0ddd) (w 0x11d243ac2bd0581 0x832444c8951b5e 0x2e5c01788cb044a 0x2222449c02f05ee))) (q (q (w 0x179c4c98c5d086a 0x36bc19489830d76 0x216c466879d039e 0xb7416d87d901b6) (w 0x1954163823b05aa 0x292c074824f057a 0xc0c017889314b6 0x8c6f740db9196)) (q (w 0x21d41128a490e4e 0x232c06d818100c6 0x18c39340db805e 0x8cc12c8292857b) (w 0x204c5398543001e 0x834160877d1196 0x1f52149c8cb1832 0x1c9e3e888531006)))) (q (w 0x25f418188cf062e 0x1df60a382eb1366 0xb7439b87a110c1 0x1aec194878d10a2) (w 0x6ac34288e9131a 0x737858e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(10,1271282688770091462077457424766480533688680471),(12,1349335297463611990350640413746811213680492578),(14,8560262142083443318919),(17,1094477526070321287),(23,174),(26,16309264599),(27,139104933011633),(29,14362787926),(30,116561923940489),(32,9298280541963551178928),(33,1094503916161794222),(35,711654512695713825),(37,112160656187533),(40,13624279181),(42,824246703007891591),(45,1085495067773632657),(47,29319698112917294823981078),(48,386577386038278515699086004265310388101126),(49,1094478076094898315),(56,242),(60,193138594659002634868287946758),(61,1094503917570736158),(64,454634856505781752285016908601761049657410),(73,806231205188165775),(76,8966176092743968186543),(77,1139547611231781084),(78,9335065917328614359185),(79,1139539911294541999),(80,9335174031208602861721),(81,1396214294534086678),(82,69521204589670402100715667),(85,96723400612527874823880736),(88,5030631862445970944682165109637176),(89,864778000343957537),(90,708186330525489717430808944659),(92,3813882065134531181969828853543102339344777250),(94,16617236416925606785221221818539524102),(107,284755528881373903497283764246),(108,123615100178952994481725446),(109,1053945129424273514),(111,96722736381154319414001696),(117,1058448728715944075),(118,299615645461855742692017176608),(121,16926990841650492131713038),(124,118207768879242),(125,136905506873557),(127,10588976081698453446681),(129,3579078225696647274521),(130,716158662683549838),(135,12618036865563303206934),(138,14027415695),(140,12416499854),(145,1581239),(150,1139513522008613021),(151,8966135551000600527003),(153,8523413693231168610470),(154,106114617491598),(155,12618117929806504124441),(168,9298023790048297885727),(169,9335174031210683580598),(170,279798327561762279809043578897),(171,8633941003393546592289),(172,711654509138894875),(176,282277532887434866873424109578),(177,1094498968627724434),(178,87421711769734),(185,102265185861787),(186,3383607),(191,12987016787981905428497),(192,1094478076094898346),(194,19647258430245742634516494),(196,12987070831177367224352),(198,1139513521471742109),(201,12987016787981637378080),(202,73449143430113391803678854),(205,16913186902),(212,13577312604388730871887),(219,26296202859679909463449626),(235,8670987639772256002191),(240,4381515510643743258064598974210183),(250,15237447501882203758617),(262,1094477526137757862),(265,161635054706694),(267,194621209395299),(269,1819509228529090594),(272,75263639076759851607670918),(273,12027736546106405347334),(279,123708011643025),(280,8670811988390866698375),(303,12416499727),(305,8265105211560008229007),(312,72542633411202530060918817),(323,8264961087019841667105),(324,96723215973969593341706272),(327,284752505349182113926925770781),(328,11289920815357093109778),(329,1053945129491423410),(334,26297162157928485549760526),(335,1139547609419432119),(339,136903761952921),(350,8965964399369407094918),(359,864776896872398881),(360,963870386419859479),(363,11806767449630455365649),(364,136905506881749),(386,34155069282443883503075345),(393,307039355139028688265558638620),(403,1661864000654606384),(407,1139516821147615385),(409,4868332949770555592031013840355358),(419,465522895143708307142464802077541291606022),(420,2434136767347830231678982132613144),(427,133605763907758),(431,10551929459065653248025),(433,1058442130840871051),(434,9335174031760439386296),(439,5131915129334377353029298560565280),(445,14942313105852063088706),(449,555396320112276741453518686258121924648974),(454,12550856883),(458,7416487435122425118868),(460,16107970638),(463,1121502421899804825),(468,827014676889547573699134742542),(469,2028466291749516073564784185065478),(470,7564079388915934544008),(477,15704719384),(479,1072112597870639041122626953241),(480,846779546028187787),(482,121509860958346),(483,129207784546474),(485,139103993077947),(488,4340945741489597362302450498011150),(493,65289816507427531120648328),(499,255042247670909129261354008598),(502,9335147005214604402909),(508,4464634531228745654297),(509,594281949282282987292875030607),(510,9150422813659485626426),(515,1085496716571312273),(516,136904768684199),(518,9150512907648506642489),(519,132505379938511),(520,116562259992721),(522,3547423),(524,132506654990481),(527,132505379938449),(529,123709286916241),(530,4665484102188652763256395961466894),(535,1080987069898670224),(536,1008923428546789520),(537,8855446081008154804368),(540,8966176092742692978826),(543,12470512453668838203410),(545,9150404799260976144438),(549,846853145309220564801958363154),(557,121510397894811),(559,1008923974476701785),(562,55616491363022193669849224),(564,56825417187140972361957516),(575,3691789782859409328379071029248014),(583,13577312604387119996945),(584,3579060206902842753046),(590,839347225355548572468436393994),(591,96720965439677298989531168),(592,1139547611231822002),(594,1139543209359646895),(596,14832836817),(598,73449180359629785277874310),(599,1040428282691068039),(600,132506654998704),(601,72846451650959024357777614),(626,710614156725252678529719926816),(629,138553498763357),(631,123314123386407213708361757),(633,1916995),(634,85770296369245),(635,2515266406971510306941989988876316),(641,128104917229738),(642,10552375365456609140758),(643,16711999686),(644,702640708787593232),(645,10551893412126692392977),(646,12987016787981636993041),(647,10551947467966604615705),(656,1058449279075721355),(661,76471679376108744644722834),(668,86446092128651533319618574),(671,73450914551752541345341593),(676,130307833077937),(678,15705309280),(685,626471413319480407737203384498),(687,869297544165040273),(689,8560329705974331482318),(695,9187564045425740357849),(696,24181431311140196295327758),(697,4868228962808583673061341435002906),(698,9298240006267967512782),(699,8486511167094544711713),(701,10551785325185745502233),(703,1067482319538299055),(710,1139541013624946888),(711,11806479192865622130720),(712,1008911880251703329),(719,34155069304946488477171729),(722,215511124467718),(723,1117015867252736089),(724,24181431293125797785845777),(733,8523350641186648252554),(735,4766938253770728806273945974562991),(736,13577348635934797389872),(739,12986944727088460570656),(740,29319845718421472788291606),(746,1819518576525467666),(756,100949475338882491699814470),(757,1089974476467519658),(758,13724936101522781667380),(762,10551803340134145040398),(763,69521499733043391301992480),(765,1135044011537137876),(767,26599578080260235488083990),(775,1139547611096924190),(777,9335137998014946902220),(781,1080987069696835665),(786,96721149956651041023541304),(787,12349530290),(788,30907634127874694560850266265867452448),(790,106115422724241),(792,15053101673180065120314),(794,37783396393906147640672288),(798,76473524289237686672859340),(799,8357145076113027251948350610014240),(806,76473561196237181991485611),(809,963857191877664907),(810,100615985488010),(811,8965964399369407144070),(812,1825580289944514897476308764278790),(813,1747451634491162658),(814,282280554242613596177798807570),(815,14942159955973048975366),(816,1515690),(817,1842027226665943074),(818,24181431311140196295327761),(819,534854175943384603354314457224),(820,12322933991431280402446),(821,12483543070),(822,1860017436120989718),(823,9150688559029829476539),(824,2351385),(825,26599578134303431016497166),(826,3547417),(827,932341891634348167),(828,188022327369750),(829,16926990841650492131721238),(830,3416349),(831,130307900334265),(832,12617969311017995788313),(836,29319661219450040407744537),(837,299616552525258930575983132742),(838,1769969632628015138),(839,1787984031137497122),(840,1805998429646979106),(841,14610379815411035881530),(842,213858635800582),(843,846779546028261515),(844,3252563),(847,102816619348115),(848,129205167054990),(850,3186995),(852,968374537145409671),(853,307044495029234019142147137554),(854,26599578080272879938953242),(855,3449143),(856,15772115086),(858,3547447),(859,15772114959),(860,526966790027632684),(865,3547457),(866,616564265157791339876579729574),(867,1094503917571088582),(868,3318087),(869,12618009843414642122777),(870,3579082724901046706193),(871,1085497268340801742),(872,710654055225011278907630157849),(873,3579064710499651502097),(874,36574286084320138514137113),(875,1094503917571219657),(876,136904701427887),(877,11806974655895244832800),(878,8296213649545309759541139105619982),(880,11437373169657520209951),(881,132506252378316),(883,128655545557149),(884,3187027),(885,1544791853705740358),(887,10551893412126692425745),(888,7969817686545534206097),(890,1020139065046356348182167224352),(892,828762948562706598),(894,40546382714877364928629657437309501462),(896,58035412769258448464633883),(897,11806208973589243486237),(901,828762948696744074),(902,8302025739450220486801),(904,12987052816778924392473),(906,132506721845329),(907,1044962121035997319),(908,1139544312227045589),(909,299616551565857086562002788377),(912,277330306866276256178634063906),(913,129205167054863),(914,12618117929805698768918),(915,475416733411250311366615187478),(916,596758433233301089616807788576),(917,15033172027),(918,122408203798455938494070850),(920,139104933011672),(921,1932097572362125344),(922,1062978719843991756),(923,2709831855232820202548306730769888076315705366),(924,62870636662092568835793031),(927,13245271208861257801798),(929,1094477526070108243),(931,871610736541923756916582121486),(932,101716570980491),(936,12618009843415447429145),(937,932341339932188806),(938,1053945679448522926),(939,117661972979895),(940,3416445),(941,846824436014648203379881992214),(942,8265105228604384698515),(944,127008761045162),(946,1040455773166362759),(951,1058472921193210031),(958,579413067030315175064229052438),(980,11812520075),(985,1085491219483164848),(990,96216999378983),(993,792729752826011793),(1002,19647258430245742634549270),(1006,12987052816778924843040),(1009,1099011914909532372),(1017,1085495067505189009),(1021,1008911880251637793),(1024,102816686727334),(1025,864778000343449633),(1027,7626800096939443895885715120914528),(1028,76473745650166570851860680),(1029,76473708761182573084483798),(1030,554655475059841308543908249744),(1031,8966176069101917806726),(1032,299615645461855742691950067744),(1033,116009685147786),(1039,136905574195421),(1046,2292179704442555670653217255145489),(1052,8265105217604838694970),(1057,16712081644),(1059,711652310518341665),(1071,136905574195408),(1085,9150449853946866901047),(1088,9150449837458353037343),(1090,15705161806),(1113,215419400557778545337688121373),(1121,60147306544628731920924694),(1124,136905372565657),(1125,1982698),(1127,2064618),(1134,864786793550454801),(1136,12322934001327489499206),(1137,123160135016604),(1138,112736502093620529255030818),(1139,3383655),(1140,3383583),(1141,1058470171138973835),(1142,62871669684264296399380616),(1143,9150621011627119288416),(1144,1292568831210160160),(1145,15503646887),(1146,10551947470165694996502),(1147,2941215),(1148,19647221532257294190108697),(1149,103366643826715),(1150,3449209),(1151,3088705),(1152,1139516821147631786),(1154,139104396075216),(1155,299616552525258935523852427281),(1156,9150593986187708997784),(1157,1094503917638443206),(1158,119311441690777),(1159,10588976097642378879001),(1160,12987052816778052313120),(1161,1288114707726852110),(1162,299615645461932312132019552281),(1163,36574286124865180886564896),(1164,13872496542763753201752),(1165,2892063),(1166,3088695),(1167,3088743),(1168,36574286196931022469922886),(1169,1121528813937426640),(1170,3481959),(1172,12282380438),(1173,3023183),(1174,8965964399368870273158),(1175,1058448728514674830),(1176,10551929453568162258958),(1177,101167351931015),(1178,76473524293741835720483018),(1179,1080949679992873053),(1180,7140022254965532469084536254709792),(1181,1080981022584717456),(1182,116560246309013),(1183,1917114),(1184,10552240204141474078734),(1185,12953264273),(1187,1020099166546597742856454406176),(1188,1094477525801844870),(1189,11437526296992653131814),(1190,3023207),(1191,3514711),(1192,72846340956976084891861126),(1193,1062978716488294539),(1194,19647073926776208520060942),(1195,10551974489564368805902),(1196,1139543212648366288),(1198,1044962122311065775),(1199,1121523864993988761),(1200,1139547611231568050),(1202,851266649557827642),(1203,1139513522008596634),(1204,139101174456480),(1205,3514721),(1206,2892097),(1207,1008911879848984609),(1208,3481935),(1209,3514703),(1210,29319845682366284873023505),(1211,102814874558598),(1212,2064570),(1213,8264992611671437213754),(1214,707150362641645626),(1215,139103322218696),(1218,2629943),(1220,1544765462205054998),(1221,16926990787607296603275286),(1222,3449175),(1223,2810143),(1224,127558852591793),(1225,3383639),(1226,106115490054319),(1227,1121529913046376658),(1228,1292563332980850710),(1229,26599578134329822517215302),(1230,4665484109443461996503983555002382),(1232,2892119),(1233,3514655),(1234,9150593972441799458873),(1235,932341891634380959),(1236,14315123807345938333762),(1238,136903694680231),(1239,1139516821147631770),(1240,103366643826827),(1241,102815008776326),(1242,1058448728581857446),(1243,1062978718233223343),(1245,1139547611231699122),(1247,1094504467595583658),(1248,3383631),(1249,34155733468823776722681870),(1250,1139547611231748312),(1252,1139516820946149533),(1253,132506654916783),(1254,56826413405898744144216202),(1255,26599578080260235488075790),(1256,127005875183766),(1258,4543735175204940622206294326247455),(1259,8929061886975671803965),(1260,13208413754460270542886),(1261,19647110820264355939139598),(1262,842269899086766219),(1263,132505715417264),(1264,3481969),(1265,15827815375333176762400),(1266,8965959894120512241802),(1267,138554573168849),(1268,1080987070167130256),(1270,1116998272919207993),(1271,247607957051759257103510880262),(1273,13872496542762679066649),(1274,4464580488031405129753),(1275,129205166981262),(1276,1116998270905163831),(1277,9298244486775166140572),(1278,1139543212648243404),(1279,129758144315579),(1280,13872496542762075086873),(1281,129207784136843),(1282,129207784038539),(1284,34156139261156903793066016),(1285,1058448728581857422),(1286,1139544862318485724),(1287,7084261359569871495198),(1288,136355885498585),(1289,19647258430258388293386262),(1290,11745443982),(1291,15033909344),(1292,9335137998013873062076),(1293,282270278373146871828672757766),(1294,977391632407462054),(1295,1080977169931051089),(1296,1139544860908855483),(1297,1117015867454570701),(1298,905332938857906342),(1300,13208413754460270772294),(1301,1062978719844016334),(1302,3449191),(1303,16175169744),(1304,136904298930380),(1305,139103053611165),(1306,13872496542762007986201),(1307,16712106200),(1308,136903694680241),(1309,1896081970556502072),(1310,73450951463252887109853283),(1311,1072180897788982561040507330582),(1312,8154415755863763951803),(1313,12953551008),(1314,132506252378321),(1315,1042418959786412277015595376678),(1316,1094477526070509718),(1317,1094477526070542490),(1318,139104060383445),(1319,86441553801713007995387935),(1321,96768768655499),(1322,86441553801710807428620317),(1323,106115422724249),(1324,1139516820946133145),(1325,133603213631638),(1326,1139547609419595854),(1327,12986944727638752886809),(1328,136905573982409),(1329,106114684543129),(1330,133605831123122),(1331,16108044400),(1332,26599578134303431016529942),(1333,118209782145162),(1334,29319808829440772280672285),(1335,3579078226246335963158),(1336,10551929440923711389721),(1337,1094498968359362743),(1339,1099011915513651410),(1340,1400637078378823694),(1341,16926990841650492131688462),(1342,11806479192865420607517),(1343,1094477525197996179),(1344,132506990739649),(1345,29319698144468883111936022),(1346,106115489833113),(1347,66497229585940075653529739),(1348,123709622419609),(1349,7969961814928219381895),(1350,29319698112917294823981070),(1352,86441406101644783734988825),(1353,711654513233231905),(1354,2398346975798534291481),(1355,1099011914909311159),(1356,6789122482487138918535),(1357,36574286156395326617550880),(1358,16913317990),(1359,11806353092076122865689),(1360,100617193570454),(1361,76472675504782428916056208),(1362,15503999174),(1363,133606435250374),(1364,136904768684185),(1365,9298276039462093471922),(1366,1121530462130856089),(1367,34156139369260889183813712),(1368,12618090910408166268950),(1369,29319698112943136233275424),(1370,68613440138143526198296711),(1371,136901480022191),(1372,136904701657304),(1373,101250895091998261088796686),(1374,10551929453568162258970),(1375,127008761127095),(1376,1058472916629209118),(1377,15704965174),(1378,2515308503280075497729613917339700),(1379,13577312602188029493265),(1380,7896134317234737184967),(1381,73450914556265487358607560),(1383,596758433233301074223644999712),(1384,138552290271310),(1385,1062978718233125003),(1386,16913121358),(1387,34155069322960886986653713),(1388,4464548965583463874585),(1389,1094475876803010707),(1392,1116992773347090489),(1394,1450129),(1395,1058448728716075162),(1396,1094503917571096746),(1398,130305752514731),(1399,1058467422225785007),(1401,123709890822301),(1403,792729753094414482),(1404,9335137998015013961932),(1406,849303339624973870246088081440),(1407,10551929440373620023313),(1408,133605831155925),(1410,3579082731498452017169),(1411,66498742345056558871937164),(1412,1062978719844114638),(1413,138549069045790),(1414,1499303),(1415,127558852591791),(1416,1085463728873529489),(1417,1085473625686122641),(1418,1058449279075868826),(1419,1094503917571219669),(1420,37222278560231238344995998789048336520),(1422,132506990485680),(1424,76171477315286115515269330),(1425,1094504467595583690),(1426,931043344219167655751412547668),(1427,1139544311555875029),(1428,869298093920854161),(1429,129204361478283),(1431,76171477315286115515252910),(1432,127558852821167),(1433,1139531664957333621),(1434,1058470171071824010),(1435,127008761258150),(1436,1058448728514207819),(1437,1053944579198673062),(1438,1094478076094660755),(1439,138550679658550),(1440,16912924726),(1441,8117414157133615882380),(1442,76171292834334579537576138),(1444,869295894964723857),(1445,127005405601962),(1446,103366643761299),(1448,544755278406032920444406988938),(1449,10551947455322220896270),(1450,1008893188419747873),(1451,1661885444017373222),(1452,571996609764109550677930729494),(1453,98416425255046),(1454,8966135548799832473746),(1456,864774697849143329),(1457,1116954837042126938),(1458,15637799054),(1459,1040450824424702118),(1460,1612398074918617126),(1461,9335151502765642449052),(1462,127008760782983),(1463,15772115115),(1464,16913006656),(1465,12617969311018801094687),(1467,136905506840755),(1468,12987070831177165439005),(1470,26296202859679909463449614),(1471,886434587192676242981432901662),(1472,1135039063265132714),(1473,842269349062525062),(1474,846779546095444138),(1475,1135043461848514738),(1476,96217938935951),(1477,1135039612953878704),(1478,36574286124867380446691360),(1479,8523413693231168536710),(1480,1094503917571063974),(1481,8486466149785069477952),(1482,1094503917638443174),(1483,12416573610),(1485,121510397894802),(1486,12885778496),(1487,11745239175),(1488,1116976276981891161),(1489,1085495068646342832),(1490,36574175471427282584936465),(1491,8264979100320718872634),(1492,1139543212648366256),(1493,114912791191690),(1494,129205167136943),(1495,1139547611231781052),(1496,53198639723788536736989320),(1497,9298194954321929101383),(1498,1139544862251368636),(1499,8670987641421523443850),(1500,1058470170803527855),(1501,136902151110816),(1502,1094475325906346131),(1503,76171219011303095710113958),(1505,123709286932626),(1507,96768768483463),(1508,96218677125255),(1509,96768768532615),(1510,101167352119471),(1511,1053944579668443311),(1512,1139540462124204220),(1513,136905573728423),(1514,128658095595687),(1515,12987016787981905813536),(1516,16912728094),(1517,1013431425616298014),(1518,8634116660276386717862),(1519,128655344214191),(1520,134705611301043),(1521,1139516821147680944),(1523,136904701657263),(1524,15704768542),(1525,1139543212781977630),(1526,7896161342680993431751),(1528,1040455770481934478),(1530,87421443301514),(1531,1008925627905581208),(1533,7084252339176946802713),(1534,9298276032309361516649),(1535,1099011914909589718),(1536,1062978719843827886),(1539,1058449279075877039),(1540,711654513434615946),(1541,130302598029450),(1542,103366643605651),(1543,9335137998014611202235),(1545,1062978719843836079),(1546,136902151209135),(1547,13872496542763753201720),(1548,1094477526137757831),(1550,8634121186418619629703),(1551,136903225057464),(1552,7674777890850203615367),(1554,1040432681274720431),(1556,73450914551752541345341574),(1557,1085495068646301872),(1558,1058472918978617519),(1559,8486430102296889712670),(1560,869298644481982494),(1561,1013416031379914905),(1562,123708011577497),(1563,100617059246230),(1564,16913195086),(1565,96768768688263),(1566,1085473624813813895),(1567,85765866643483),(1568,1139547611231748280),(1571,66498447197151379519078544),(1573,7896044219949998620695),(1574,1008893188151312417),(1575,11437373169657520111647),(1576,869298093987979409),(1577,97318524502158),(1581,1013416031648342161),(1582,1099011913835569335),(1583,1116988926331912283),(1584,12322888959833724805134),(1585,14362820694),(1586,96768768458887),(1587,6457081089160232771719),(1589,11806461196059701379097),(1591,73449143430113391803678865),(1593,76473598089726430331855014),(1594,1058442681200550027),(1595,8523413693231168536719),(1596,932345739992227975),(1597,1121530462734917785),(1598,1121529913650503855),(1599,1085496716705767594),(1600,111225640025575109828288529),(1602,106114617417881),(1603,96768768655375),(1605,963885233048445062),(1608,8523413689380864647334),(1609,139104396091578),(1610,1693488165703065656),(1611,102816082411659),(1612,1013430876397371481),(1615,15200409883701489688601),(1616,1139547611231649980),(1618,299615645461932311582263738393),(1620,136905372663961),(1623,1099011914909302966),(1625,1139543212648169648),(1627,73450914551752541345202310),(1631,931043344219167655751412285492),(1632,132506990354608),(1634,113643491624268673533354039),(1635,11806461178467179749408),(1636,9150404801458388541468),(1637,16913268832),(1638,16913465464),(1639,9298023807094353002650),(1641,11812520078),(1642,3288653839),(1643,136905372598448),(1644,11812552870),(1645,113811198918795),(1646,11812397191),(1647,136905372475576),(1648,1135044011469766801),(1649,103366643728523),(1650,10470006812),(1651,76170997470230226033410202),(1652,129205167079578),(1653,932341341542989959),(1655,26296534923593984359268377),(1656,75264635291046463315312792),(1657,711652309847171095),(1658,100617059180686),(1659,100617059221646),(1660,9335174031210079502548),(1661,9335169524304802873450),(1662,289712426013869455805281026054),(1664,9150404794861318774800),(1665,134702188167317),(1667,1080949679992332315),(1668,37480131907821365445066780),(1670,16617317571321613030285861654378921990),(1672,206716307021912),(1675,963870381855465495),(1676,86871888846983),(1678,102265185853575),(1682,972878135564640406),(1683,16643981371),(1684,53198639728292136364368008),(1687,15503999161),(1688,6040436766),(1689,864776900026572833),(1690,1612413468081176614),(1691,16913399920),(1695,136905574113463),(1698,9187573050975391776947),(1699,1008911880251736097),(1700,864776896872423488),(1701,34156102417216046910119953),(1702,931005871798895159290219675704),(1703,3579078221848289452046),(1704,16912613392),(1705,16644915320),(1706,15705358438),(1707,968389381894357081),(1708,138554169868318),(1710,623995835472481667524687380634),(1711,9298167937122211668057),(1712,6936818042712249041042),(1713,8855301930079440609313),(1715,12483493912),(1716,12483739702),(1717,711654513232846881),(1720,9150422813660022513722),(1722,116560246276245),(1723,9298275989428407902297),(1724,106115221397649),(1726,626472924476808986263375249560),(1730,13825949774),(1731,927843785403801681),(1732,1139547611231355047),(1735,837701418608730139),(1736,837755296490446875),(1737,55616491367525793297227912),(1740,127008761110705),(1741,12322861933837510909966),(1743,702640713217318928),(1744,132503433502859),(1745,12483428368),(1746,711652313672663073),(1747,9150666047630171045977),(1748,1035877398157582407),(1749,100949475365900790123339790),(1750,188030850195478),(1752,1581233),(1753,16644522104),(1754,1058448729051627695),(1755,41875347351334292204376094934687219744),(1756,1053970418393022639),(1757,8264843959342521901081),(1759,299615645646426783814875996192),(1760,15436562534),(1762,9150593984536695742522),(1763,106114617442457),(1764,12987016787981636984849),(1765,864778000075071521),(1767,7084387477404552478753),(1768,6936818045460759527558),(1770,55616380669045303061651592),(1771,12886425664),(1772,1139544310817661106),(1774,864793393640513569),(1775,16107044923),(1776,16107651184),(1777,132503433502890),(1778,8486466157489234174016),(1780,133605830647955),(1781,1008889889078911009),(1783,101716570980494),(1784,133605763948718),(1785,1139544861915750605),(1786,1094498968694833299),(1787,1094498968694874259),(1788,96218677297201),(1790,8634085138376321482785),(1791,864777996384026657),(1792,864770299802632225),(1796,571996609764109550677863374870),(1797,73448995856160250357997706),(1799,136903694753952),(1800,11806749426435853090841),(1801,136902151102624),(1802,1080977166776877137),(1805,8966135548799832473751),(1806,1916987),(1808,14429905049),(1809,65289927079803932852248712),(1810,1139543212648112304),(1813,8855364983771751915550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088310 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264c47e875b0c0d 0x1f7c35d86bd0932 0x1f3c3e482dd0652 0xc5c05987370f0a) (w 0x218a39bc303058e 0x23a435d832905aa 0x22743d281c514e2 0x232c39b8d590f82)) (q (w 0xa4c16380db0c3e 0x44408d86e70606 0x292c0a3877d023a 0x36c31588cb0302) (w 0x46e0748293058e 0xa4c15d8def04b1 0x46c46580230012 0x214c12f81848047))) (q (q (w 0x36c31580b30fa2 0xc0c15d80e9058e 0xaf418c83170526 0xba06dc8cb0046) (w 0x36c08b800f0e92 0xa4c01182db0576 0x8ec5244023919e 0x8e46580230526)) (q (w 0x115c2f688e50e41 0xcb4094825d0552 0x20d432c40db8652 0x114009817b0fce) (w 0x2d4095812905de 0x105433a8329035e 0x29a423a86f70d86 0x24fa009c0f1039e)))) (q (q (q (w 0x71c3b540238046 0x11e02387af0f92 0x2d6167862b02ad 0x4b46ff862b1bf9) (w 0x2d649f851f016a 0x2d0c08bcb9f001d 0x1c3403389b10eaa 0x17cc3ce87790846)) (q (w 0x1f6432781cf03a6 0x232c18c812d0a02 0x1f6208dc93f0386 0x46c3dc81c90a2a) (w 0x46e05a854d10b6 0x1ce20abc5151005 0x1dcc211875504f2 0x74c2f9897d0776))) (q (q (w 0x1f4432782fd039e 0x55c18c812d0a02 0x153408d862b10a6 0xbac0e188cb016a) (w 0x24fc0e18969127e 0x17bc2ef40b5919e 0x55e01a8bfe8237 0x2a420bdc34f0c79)) (q (w 0x73c4aa4185838a 0xaa61718cde8527 0x29215dc1d512e9 0x7dc0f040a581a6) (w 0x40e0e8810281a7 0x20b205ec33d0179 0x15dc2fb41e18806 0x5560e98154859f))))) (q (q (q (q (w 0x325a16ac4170965 0x74c0f044178116 0x12ce47881ac83c3 0x15de23a86b90c0d) (w 0x1b84303801719f9 0x31922fbc045189e 0x2e7442d461f8122 0x133c4e588a28c7b)) (q (w 0x14941a9835b14ce 0x25ac3a886cb0326 0xca435d86c11326 0xeec31e84950592) (w 0x146c561854d110a 0xbf418183170a2a 0x196646780b50046 0x1b2c1a982430059))) (q (q (w 0x3284144876a8d73 0x137c200827f0502 0x64c292852914ce 0x1bdc4c986c30e0a) (w 0x9a417b826d0d72 0x3c24a823504d6 0x58c2a688850a86 0x146c0de8ac30376)) (q (w 0x233c05a80230a2a 0x19640b683bb02de 0x1aaa0b7c8cb08de 0xacc1528457016e) (w 0x3d41668a010252 0x1bdc35a86750932 0xba0ddc9930e8a 0x23c50a416f82de)))) (q (q (q (w 0x196618089b308af 0x4b40da82411531 0x19640478ab5119e 0x6d6465800b02c6) (w 0x354c249896b0325 0xcac6208a670d82 0x2d9413d863d0d57 0xbf409a82410606)) (q (w 0x2ad411a826d036a 0x2c04781630a86 0x232c0b788cf016a 0x146c44285150a9a) (w 0x1aaa0dac46f0cb2 0x9b4120827b048a 0x196646780b51196 0x14a42b5871514cd))) (q (q (w 0x23f44b58cc50326 0x124c19486bd0d82 0x15f42a146ab8596 0x26ec1738c410d73) (w 0x18f432c86ab1aa6 0x26cc17e8303062e 0x146c2a68885036a 0x233c05a88cb0a2a)) (q (w 0xbc0118ac302de 0x6d657e847482df 0x156a0b7c16f127d 0x124c5c6455b862e) (w 0x1aae13b82588cb3 0x3c04a8c5b0eb9 0x4d42b3802507e2 0x2f8c3aa823b0492)))))) (q (q (q (q (q (w 0x1640b785430d56 0x11bc480831705fa 0xc5c17e812f119e 0x233c237855b0be6) (w 0xd2c265412f9196 0x4be097893e8997 0x232a009c4990025 0x12346a988cf0e62)) (q (w 0x193c22d82fc8dcf 0x233c49f85ef08de 0xca431e445b9196 0xb4423a86f70d86) (w 0xb1c22d830305ce 0x26ec2a1857d1882 0x232c21a86e71aa6 0x11bc46780b50046))) (q (q (w 0x354a22dc12f02de 0x233c465845b12c2 0x15e413d85cc88b7 0x283c3e246e78b62) (w 0x1c864b687dc8e2b 0x1a7439bc35b0425 0x264c32f8c4f08f2 0x1aec10a80bb02ea)) (q (w 0xbf418183291426 0x2af40228077028e 0x2aa05dc1011262 0xffc38789170d86) (w 0x154c11140ab8326 0x85405f8478842b 0x11400b8a1a842b 0x2af462786e10612)))) (q (q (q (w 0x105435a83291262 0x410a40178d86 0x1d043528cbf0522 0x86c331865b0d92) (w 0x1b8419482a3061a 0x23a435786bb189e 0x85616581010d0a 0xca424b830d0aed)) (q (w 0x1d3c111c6bb042a 0x5c0db88e90dee 0x404165814f14aa 0xa8c12e83128cb7) (w 0x1aec194825d865a 0xa8e0db8abd11d2 0x1ee4189c31911f6 0x232c2e9865b0cbf))) (q (q (w 0xbac4678633016a 0x8c56182cb127e 0x2fa422d812f0c7a 0x21c445e87f102de) (w 0x2d432f465b8c56 0x24fc17588cf0c66 0x116c097863d0596 0x8c561816f17d2)) (q (w 0x197e31588bd0fe2 0x13a41d2843d09b9 0x15dc353872d0522 0xc2418686910436) (w 0x1bfc3a786bb0652 0x5c0db88e90dee 0x196c32f814f14aa 0x18ac3f888bd10e2))))) (q (q (q (q (w 0xbac05a88cb0ba6 0x4bc31e82cb127e 0x5bc5f4810108b6 0x11e210dc0231586) (w 0xa4400080bf0e6e 0x1a4434686a70d36 0x6dc4c58309061a 0x22843f681010e4e)) (q (w 0x21a400b86f702f2 0x335462742918596 0x1aec47481751262 0x1fb432e83090652) (w 0x174c17582cb1142 0xc244f743a59196 0xe9453d8a1300ee 0x21a43f681010596))) (q (q (w 0x1dc49843a59142 0x284c35d8a1b11d2 0x40410c830d0652 0x11c422542198296) (w 0x5d437685f70176 0x1dc35d80d911d2 0x1bdc08089db065a 0xbac16580170e9e)) (q (w 0x52c10c83a50292 0x232c2e982910292 0xb2c49f82eb016a 0x4bc31e80231586) (w 0x1fb40b78be908b6 0x1ed205dc21b10d2 0x2d405d82198626 0x24fc17588cf0c66)))) (q (q (q (w 0x116c097863d0596 0x8c561816f17d2 0x2ee10d88a10fda 0x233c31980b50431) (w 0x18f4165893f05d6 0x5bc5f4845b025e 0x22843f680231586 0x144c2a642198436)) (q (w 0x1aec0ba85f70926 0x221417e83030652 0x86400b874f0176 0x116c165821b10d2) (w 0x4bc31e80231586 0x24fc175816f17d2 0x51c46585d3016a 0x2df447482228627))) (q (q (w 0x233c31983131262 0x2ec45087ed0202 0x86400b874f0dee 0x116c165821b10d2) (w 0x4bc31e80231586 0x24fc175816f17d2 0x88e46585d3016a 0xc3410a84970aed)) (q (w 0x88c39381b7157a 0x5e400b86f70e9e 0x21a445080bb0432 0x2fa4080821b0fda) (w 0x116c561863d0596 0x5bc097893f05d6 0x2d446585d30046 0x153205dc8cf0c66))))))) (q (q (q (q (q (q (w 0x114c292812f8a22 0x181c33187410bda 0x18cc2e987050e8a 0x8c05d803b119e) (w 0x35820b7c0b51196 0x150c2f2893f088a 0x1a6c15882130aa2 0xec2e9868d0cba)) (q (w 0x3f446580230176 0x23a40ba81ab01ee 0xc0c184830d02de 0x6940bc80b50652) (w 0x139c4348d0c82df 0x14442a685251222 0x3f428b888500ea 0x25ac0d581ad01ee))) (q (q (w 0x5bc35d86c111d2 0x8c05d803b016a 0x22f431588a082df 0x8c70e8ac302de) (w 0x1a6c000821282df 0xc24186868d0cba 0x181415983290a96 0x23a447e86af0d76)) (q (w 0x60d5898b0d0a 0xf84109c26d190d 0x1a1c4748971128e 0x83c0a1421587fe) (w 0x97c13482790486 0x299c10a81ad00de 0x15842a683510dce 0x1444017835306d6)))) (q (q (q (w 0x3a4077848b0776 0x154428b88850002 0x178c2f285e70a86 0x233c6ec80b50ba6) (w 0xc9446580bb0076 0x8c56181a502f2 0x5bc246893f05d6 0x12145b28b0e842b)) (q (w 0x2d40d6806f005e 0x86601180bb0076 0x197434685a50561 0x181407b80fd0a96) (w 0xca418683090002 0x17b4348873c8003 0xc34000854f08a2 0x1abc35d83290612))) (q (q (w 0x86434288e911fa 0x2d446585d30aa2 0x8c56188cf0c66 0x8540b7893f05d6) (w 0xbc52989cc8003 0x145c44240fd843a 0x268c0d6827500e6 0x1a8c07e894b0d66)) (q (w 0x152c2b6868f0cba 0xc0c184830d04da 0x1d14194832d0c0a 0x5e405a85d30d76) (w 0x24fc1758ac3034a 0x179c6aa8215088a 0xec00085430bc2 0x5be46580230176))))) (q (q (q (q (w 0x93c10cc227001d 0xbc10dc26704d2 0x88e037893f04da 0x299c017827b0435) (w 0x1af447e86050ada 0x6b40378223065a 0x2d407b816f11d2 0x8542228ac3127e)) (q (w 0x150c2f085e71aaa 0x8c05d803b0002 0x9b407e40019196 0x1aec194832d0606) (w 0x40d5898b11d2 0x24fc5618215088a 0x8c05d803b016a 0x60d281791196))) (q (q (w 0x43f8862b0fd9 0x8c1658ac28003 0x2de05b865c81ef 0x8c05d85190075) (w 0x607b800117d2 0x3f63dc862b0f69 0x5be467893f025a 0x232c10ac92d005d)) (q (w 0x88e467893f0632 0x299c3bc827b178d 0xaea12fc3ff0802 0x20c2b8877909a6) (w 0x299a13ac62b00de 0xac6136827b06de 0xd443bc83cd01a5 0xd4c1b682b10b52)))) (q (q (q (w 0x44c0198275005a 0x245c24684a30776 0x89c315831904be 0x4bc49f8517110a) (w 0xbf4328864f0bce 0xec6ec80b5005e 0x3dc46580230176 0x88c467893f0632)) (q (w 0x40b78be901fa 0x232c05d803b006a 0x97415940d38046 0x1a1447486af0d76) (w 0x88e0778a950356 0x8c05d85170075 0x7dc13c80a684bb 0x19c486813c84bf))) (q (q (w 0xc417e825f030e 0x1bc3b9802f03ee 0x61e08981ad0dde 0x86e005821b127d) (w 0x244424d83a71a11 0x153415d86d31b36 0x1bc04185110ee6 0x1a1c4b888a50436)) (q (w 0x1aec196826d0e0a 0x974442818711d2 0x1fb445082230776 0x34c3198ac305d6) (w 0x2fa407e88cf0632 0xec49f800102de 0x3dc05a80230176 0x3f418c8215005e)))))) (q (q (q (q (q (w 0x232c4678001127e 0x1534487857a8003 0x2f8c17085110776 0x11142f185e70d56) (w 0x25f40078be90f6a 0x232c05d803b1366 0x16417580231586 0x24fc480831705fa)) (q (w 0x34e000863d119e 0x153401a8b3313e5 0x6ac34288fd0a22 0xeec28c8be901de) (w 0x14aa07bc93f1196 0x2c07b8a850a32 0x2ec01d80b501a6 0x18f418b80231586))) (q (q (w 0x34e49f88cf0002 0xbf402c86ab065d 0x233c49f8901062e 0x23f44f9812e81ef) (w 0x178c0d585e70d0a 0x3c5f4844501de 0x2ec01d80b51366 0x1640118ac31196)) (q (w 0x24fc480831705fa 0x18f407b83bb119e 0x128c36940598002 0x7f410087790a9a) (w 0x221428c8be91a32 0x3dc1dd82fd0a2e 0x290c02c80d30c56 0x18f449f88cf062e)))) (q (q (q (w 0x8c05d803b0002 0x15f423d89c48003 0x354c4dd89610a86 0x2ec01d88cf0002) (w 0x23ec000c8cb0046 0x19142f14059927e 0x9ec2bc84850b9a 0xe0c5eb40d39396)) (q (w 0x1aec4e083ff0326 0x1ca207bc6c112d6 0x179c322852707ea 0x150c48885e109de) (w 0x299c25080d31aa6 0x2b0c05a86dd01ee 0x232c01783170c7a 0x145c44285110a9a))) (q (q (w 0x53c45088690fda 0x2ec01d851917d2 0x16418c80fd0046 0x23a400088cf127e) (w 0x34e360896b0d76 0x1cc15a87bd0ee5 0x2b0c069806f034e 0x53c28b8885005e)) (q (w 0x2ec01d851917d2 0x16418c80fd0046 0x5d400088cf127e 0x12dc39840018d76) (w 0xb2c1648d530776 0x2b0c05d803b1196 0x16418b863d0046 0xca205dc8cf127e))))) (q (q (q (q (w 0xc0c05a80bb0002 0x24fc02c83170c7a 0x2f3c0174001919e 0x2ee03d8be880b3) (w 0xea41f08da9111d 0x234c67d8a2e81a7 0xa5449f40f78b16 0x30bc4ec40238046)) (q (w 0x1f3c3ef87db0fae 0x229c6d588a2825f 0x363a0b7c88f0ee6 0xc6c5214187987e) (w 0x7f66e7883c834f 0x2afc11d85d90589 0x35ac6dd8796842b 0x1f4c38887de8437))) (q (q (w 0x88c30787da8447 0x3102111c7d317ae 0x28842b587c91c22 0x18bc3ed87c70352) (w 0x32842d183030c1e 0x1c3c36185ef0136 0x1f5a12ec70913c2 0x1f34199856d0176)) (q (w 0x1f1205dc7db0fbe 0x31ac4f987c90246 0x194432583030bce 0x168c5f580ba84bf) (w 0x9743ef84a304be 0x1c3c38386c311fa 0x1e9c27387cd0446 0xd458587d10fa6)))) (q (q (q (w 0x14443e985171ad6 0x2ee28c87850fa2 0x88e5db8a050d41 0x173212ec5791661) (w 0x37641a8425f8afe 0x2cec52985b11292 0x17345c5836b06e6 0x15e413d89cb0452)) (q (w 0xac62d686ce84eb 0x2c9c2db825d005d 0x9761a785170e6a 0x145c39a8b270b6d) (w 0x942454309869e 0x1be400782b9061b 0x9ec1128da104d2 0x9740528441005e))) (q (q (w 0xc24580834d14ca 0x1e5407788208573 0x1e9407788308613 0x2cd450182fe8627) (w 0xcce111802e865f 0x97405282b916ba 0x2994580834d0a2e 0x37bc0a040a58882)) (q (w 0x122c00f80250056 0x8e45c2401f8226 0x233a12ec24f0d2e 0x68a052cb27014a) (w 0x1360bb8173009a 0x212215cc31f0339 0x2e321b6c78b05a6 0x9140ca43838946)))))))) (q (q (q (q (q (q (q (w 0x18f20cac2291662 0xffc05589171666 0x221456182cd0946 0xe961dd8d5314ce) (w 0xba1d3c3191259 0x1d940174195832a 0x12145524195832a 0x6560ca83a98bca)) (q (w 0x1f3443e815f106d 0xa6c479856888a3 0x6541d48485088a 0xb0c244856888a7) (w 0xba22dcd2f045a 0x270a12dc25b0ec2 0x11c641b88451ae2 0x35a407982cd1155))) (q (q (w 0x20f2242cd670c5e 0x2bc0e1848508e2 0xe8c1e4806f012a 0x30045158b2316ca) (w 0x1ec2bc824b048a 0x92c0a0825b18e6 0xd442b285ef0516 0x15a42408249166e)) (q (w 0x144428c85170aca 0x314006800b014a 0x65422d8b5d0196 0x1ee22985df0752) (w 0x8a412b843904b5 0x2d74006851700f6 0x25e40ca845308b6 0x37d4072407b832a)))) (q (q (q (w 0xffc6f041959a06 0x25046c881ac84b7 0x10e650181768753 0x114e22282990bc9) (w 0x145c017822312f1 0x11c611c8aa088b7 0x233a0bbc05302ed 0x3404a445b88b6)) (q (w 0x3146fa44858016 0x60c256449b81c6 0xa8450d44a1831e 0x140c02d84848543) (w 0xa7a02dc27b04ce 0x121c70d429f88f6 0x22e447788068947 0x171c1a444ad916a))) (q (q (w 0x18041c588771156 0x1c543ef43498a96 0x12de43d88168717 0x20ac42e82cb11a5) (w 0x220c60b888a89bb 0x1dcc61f866489d3 0x16641d1862f0fa2 0x70c50f83310c8a)) (q (w 0xbc6e3894304ee 0xc245d0805e89df 0x2ec12d8c3f0c5e 0x3614277852b9ad6) (w 0x146422d893f195e 0x80c09f44ef8a2e 0x2a6c3b4848d1ae2 0x15b41ff8b050396))))) (q (q (q (q (w 0x21044228ba70f5a 0x65427787c71076 0x179c6c284a3014a 0x1464288807b195e) (w 0x36c419844a38a2e 0x128c424454b8636 0x128e22d854b09de 0x35340e589e30e99)) (q (w 0x20ec4228ba70f5a 0x144428c852b0f8e 0x370448a8db289df 0x70c6f0825b1ace) (w 0xb84277831b1486 0x179c6c284a3058e 0x145c03d845b195e 0x128e62f88aa84b7))) (q (q (w 0x31d40d48b350ada 0xbc3288da30b46 0xcb4181826d04e6 0x27846e08dd70652) (w 0x6a63a7874b0d86 0x18bc277cc171155 0x13bc451452b9b82 0x6a42958d4c89df)) (q (w 0x35a2295cde11b0a 0x12dc6938dd70596 0x377465785e70a56 0x116c01a851704b6) (w 0x285c03d8519127e 0xac457c425b8a22 0x229c5d08dbe8563 0x6a4304452b90fa)))) (q (q (q (w 0x20cc1b68d710ada 0x14ac3178837108a 0xb4c48a41a98246 0x372c0d48dc08a57) (w 0x38846d98123142e 0x145c15887350b46 0x33da0d4c5190a22 0x47426685db061a)) (q (w 0xec40078e210d52 0x16bc32585991802 0x96c6fb81a90696 0x1ec05280350a22) (w 0x145c22d893f0562 0x46c14f8152823b 0x47622d893f023a 0x17bc08d847b146d))) (q (q (w 0x145c19941a988b6 0x3bc509425b823a 0x18f414fc3bb1586 0x14646a389ed0176) (w 0xe4107430d8a22 0xbc5cb8141027e 0xbcc072825b061a 0x288414583030632)) (q (w 0x14642f08a970c9e 0x116c05280350a22 0x121c0d4811d08a6 0x14c6298af684b7) (w 0x2186c30102e2 0x145c08e802f0446 0x217212dc25b0bb6 0x2164430878d194a)))))) (q (q (q (q (q (w 0x2e92199c855109e 0x1e143ed8763059a 0x1f4c3eb87c50fbe 0x107c1c7842a8763) (w 0xe3e2e685d10b62 0x152e32882f30cc1 0xd2c2d98255065d 0x4622a7c00906f2)) (q (w 0xe3c2a78949004a 0x145c03d80a50a22 0x116c322811d0bca 0x337424541198bbe) (w 0x474229800f0232 0x9242a5864519c6 0x116c01a82410476 0x47412d85df0bca))) (q (q (w 0x90c10783da8233 0x294c18c831704f2 0x4722a8c02f0d2e 0x83a2b0c5e51292) (w 0xc5c13383db00fa 0x97411c823d0632 0x44c2b0824f0aa2 0x2942888519005e)) (q (w 0x46408e825b08b6 0x154466e811e8aa3 0x474229825b14e6 0xe941fd45658a32) (w 0x8440588aa30ad3 0x9e44f682f3189a 0x88c09a826b04f6 0x9c0108565005e)))) (q (q (q (w 0x14642a8849b023e 0x116c05280350a22 0x29cc2f284530a2e 0x1ec0d4811d04b6) (w 0x2c40d08568823f 0x9ac13c82f9189a 0xf54015802518ca 0x88c2a785b31292)) (q (w 0xe3a058c9ed0ca2 0x16c413d83510b0a 0x8444ca80b08423 0x35241c140b18ca2) (w 0x275414f88610f1a 0xc5c05d8d4713da 0x88c05883030632 0x116c01a85110a32))) (q (q (w 0x179c2f2828b0a2e 0x6a408e8a730bbe 0x47c245811900f6 0xbc052849b04b6) (w 0xe0e33789948163 0x299c1658a1f06dd 0x18f42a68d531586 0x70c1368279071f)) (q (w 0xac0128a8b04d2 0x1944108854f1292 0x88c03d8a73006a 0x1444058802f0706) (w 0x177c08c811f0916 0x4740d4825b0bca 0xae052851708b6 0x6541ca801f06f1))))) (q (q (q (q (w 0x2c4017802b0632 0x177c08c811f0916 0x116c03d80a504b6 0x2c6200fc11d0a2e) (w 0x994133823d00fa 0x90c13c8b188057 0xac11385608163 0x120c28c80b104ca)) (q (w 0x29418c8195062e 0x177c322854b05e6 0x47400f847b0bca 0xae288803508b6) (w 0xe6c2e5829f0665 0x133448480bb13da 0x14642888d470a2e 0x2c4015802e8163))) (q (q (w 0xc5c17986450b36 0x1ec05283030632 0x29cc2ef81a908b6 0x11ec2f2828b023a) (w 0x9740b8402b803e 0x46623d85608163 0x354c2a68a1f122d 0x16c4107813b058e)) (q (w 0x89c016890d0106 0x14446a381190066 0x179c2408483091a 0xd422d86510352) (w 0x177c0ca85170446 0x2c417f824f014a 0x1464229801f08f6 0x265208fc11d0056)))) (q (q (q (w 0x9b41c7419585c2 0x4e40d042118ff6 0x8445c2824d05f2 0x20c2d883d50b12) (w 0xcc113802d121a 0x65408f83c10232 0x1ec2888519096a 0x179424084830352)) (q (w 0x194400f847b14e6 0x88c01a845b0056 0x277a03dc517023a 0x13341a585b304f6) (w 0x144428b822300f6 0x7c0d4811d014a 0xd422d802b0ca2 0x118c2fe401f805e))) (q (q (w 0x11ec2558aaa8057 0x146410d80ba80f7 0xb2c2c740a58a22 0x4762a0893e8233) (w 0x33d45358e0b0589 0x28941bc411f844a 0x122c50e84cc8343 0x144428b82e90342)) (q (w 0x285c6ee8a8c8343 0x62c33583d707ea 0x354246890d028e 0xe40fb80dd1c46) (w 0x2e7c28885190342 0x194413c826900de 0x375c64f8d668317 0x19ac0d788e91ad2))))))) (q (q (q (q (q (q (w 0x62c07481090b22 0xc0c18e85d90be6 0x1bc328809b0c96 0x9a412885930b2e) (w 0x146401a851104ca 0x3c222811f0a82 0x9e463a801f173e 0x23e448a88488317)) (q (w 0x285c4f68de11ace 0x37046eb8d690b22 0x6a60848dd48343 0x37846c283ff0341) (w 0x2da424541a1942e 0x16bc516890d1b82 0x351c1d486510d0a 0x42608481a9063a))) (q (q (w 0x1bc328859304cd 0x6840d48109063a 0x144428b866b0a7a 0x3c2228519006a) (w 0x2ea411e821d173e 0x62c11f823b1882 0x31d408f801f0a82 0x270c3ed410984f2)) (q (w 0x1ec20d0c7cd0fa6 0x385449b84e707fe 0x1c1425685290a4a 0x6b434288e911fa) (w 0xde4245848d0342 0x26dc1d183b50696 0x51c60485e70c8a 0xc6453f85e31a8e)))) (q (q (q (w 0x301c128894900de 0x31045d481091416 0x145c0c5823b047e 0x47c2a085190a22) (w 0x7c5cf800f088a 0x25e2084c27918ea 0x29fa08fc323180e 0x47c4bc825112ee)) (q (w 0x9e463a8b9f001e 0x164c28141098212 0x25e208fc5cf0ba2 0x3b43ef418b95ce) (w 0x1632076c7c90716 0x17bc04d80fb14c2 0x9cc5ec80ed01f7 0x1f5c3b18e2b0fb6))) (q (q (w 0xd428b87d30f92 0x14643fd801f0a82 0xd407d40ed8a22 0xca452386bc81f7) (w 0x1ddc680821d0ada 0x9cc13287670efe 0x15c20d0ca0904da 0x2c1426a81f789a6)) (q (w 0x221c453877b00e6 0x2c120d0c1a1116a 0x1dac380807303ee 0x68442a8853109e) (w 0x193c2d185930606 0x6862a086330c96 0x211425b827306dd 0x9cc40841f7907a))))) (q (q (q (q (w 0x208445188a71156 0x368c6eb81f70c5e 0x15042c9864505f6 0x23fc60b41f78bb2) (w 0x1ddc3bd8d010652 0x135437742118efe 0xd2210dc4ef09d2 0x86c4f6840d024e)) (q (w 0x17142948527089e 0x23f44f0896b095a 0x1af435f86c111d2 0x49e139832b0d76) (w 0x18bc49b83191089 0x22d444388a7160a 0x49e1818211024e 0x375c58283191a91))) (q (q (w 0x2154429884f0ed6 0x179c0fb8651024e 0x145c23780fb0342 0x1fec00f8541006a) (w 0x42407685110a32 0x946ab8a8c824f 0x203c2ee81470226 0x44e12882fb162a)) (q (w 0x1b044e0896b0e8d 0x1a8408982d70d76 0xa4c42587c10f4a 0x1cc139862f1a9e) (w 0x188444688d50f02 0x4243fd8ccb003e 0x68628b85110a32 0x1b0431c896b02fd)))) (q (q (q (w 0x5fe139832b1412 0xc0c18881130f69 0x20ec3ca86a102fe 0x1cc13986230526) (w 0x21f445688a70ee6 0x2dc46658b410342 0x1fec00f8517024e 0x42407685110a32)) (q (w 0x36d4120820c81db 0x9146a24113844a 0x89416e8ab7057e 0x1e5429588aa824f) (w 0x7c2a0862f1146 0x377c28885190ff6 0x68628b85110c36 0xdb442086291089))) (q (q (w 0x49c6eb81a11092 0x3b47108113142e 0x7c2a085170c36 0x144428c81090ff6) (w 0x1be42c98cc081db 0x68613d82251bc6 0x122c2468a9b0945 0x25e450689350bce)) (q (w 0x144428c87fb006a 0x942b58a1704a2 0x165c04a85cd1796 0x294c13482510b26) (w 0x144428c851704ca 0x3a453c82b683ef 0x84614585dd0916 0x1bc1cb8b410316)))))) (q (q (q (q (q (w 0x16c133842b15ee 0x25445ec85930b5a 0x8fc1138ba90b9a 0x14643fd81f7043a) (w 0x9ec0d0811f0862 0x145c00f854101da 0x10202dc5110212 0x7c2c180fb04be)) (q (w 0xfd402d404184f6 0x3b413d811f0082 0x18841894041803e 0x104017405b8612) (w 0x11c452480588083 0x7c0208543045a 0x159c12287a880b3 0x8b402c848914d6))) (q (q (w 0x16600f80410a86 0x15f436c84810c31 0x426020893e81db 0xe452981a9001d) (w 0x351c2c88279095e 0x8a428885190ff6 0x6a663780008317 0x1042a182290212)) (q (w 0x83c23241f7803e 0x299c16580aa8437 0x18f42a68d531586 0xbf2055c885119e) (w 0x5040c185dd031e 0x2ac2468a8b0916 0x12141b980330436 0x9a407c81f7012a)))) (q (q (q (w 0xd4288851714a6 0x8a408480590a32 0x7c02085430316 0x504250820e8307) (w 0x307424484810286 0x91412182790ace 0x42428885190306 0x7c02085430452)) (q (w 0xe941fd887e8307 0x91460e88cf074e 0x42402c8519006a 0x1042a1818b0452) (w 0x145c2888183003e 0x122c2ee80008307 0x9a404a83731796 0x146428b818314a6))) (q (q (w 0x7c02085430452 0x42413c81a88307 0x7c02085430452 0x60c24680aa831f) (w 0x144428b818b031e 0x1042a18059006a 0x25240004059803e 0x9041248a53183a)) (q (w 0x150c114810900b2 0x233a02cc01f0082 0x15f436c8481138a 0x7c020854300b2) (w 0x9d40174059805e 0x1042a180590157 0x2ac2a14041803e 0xc6c50c4059803e))))) (q (q (q (q (w 0x2ae14289051c4a 0x16428c80bb17b2 0xc544bc41098082 0x18845d041838082) (w 0x1adc0d7418b9aee 0x1c3c20a805b031f 0xc84275818b0a4a 0x1640848183014a)) (q (w 0x144402081230552 0x336202dc5111996 0x92454081098b26 0xa1402d83310476) (w 0x16e020801f00b2 0x17cc124841f1019 0x24145068ba90156 0xd4288851900b6))) (q (q (w 0x16e02c8041050a 0x1c1430185291171 0xea434288e911fa 0x94245848d0cd6) (w 0x2d9407c809500de 0x254c2f385d70ad6 0x303c2d58a0d1752 0x2d5415480350a2e)) (q (w 0xfd428c8c851286 0x164288802f023e 0x104142805b003e 0x24341088b408157) (w 0xc3410e89510b5a 0x140c1328c3d136e 0x9440378115090a 0x2ac4fd8bd90d42)))) (q (q (q (w 0x321408f8b550862 0x16c017894305c2 0x145c14280590a82 0x48c00f85110a32) (w 0x2d8c55740598082 0xaec366848d09b6 0x30e469b8d510422 0x186c5aa8b41153a)) (q (w 0x8740378c3109d6 0x168c091823f12be 0x254c2db834b06f2 0x1a84242830d1292) (w 0x89c02c85191286 0x3214190825104ca 0x10413b82e10662 0x7c2a08511005e))) (q (q (w 0x16e2888ccb0a2e 0x504245844101c9 0x121403d83730066 0x9a407c82f3012a) (w 0x2f545a580ed14a6 0x145c190805b0a86 0x7c64289430a32 0xbc13b82e10662)) (q (w 0x2f545ee405b8082 0x23dc1d4407b8a86 0x368c6e080730aba 0x289410e866b1b0a) (w 0x2434245835106a6 0x192c1eb85d70be6 0x164c2cb80f900d2 0x2d5429e803504a6))))))))) (q (q (q (q (q (q (q (q (w 0x145c4a1842f190a 0x1ec2a080590a32 0x9dc170805b17c6 0x10400f8511005e) (w 0xe84243839480d3 0xd44072890d0bc6 0x254c6ec85af0c8a 0x89c24280950536)) (q (w 0x994133823f047a 0x16c5f1807b00d2 0x9dc642842f0662 0x145c017894305c2) (w 0x48c00f85110a32 0x2e8202dc0590082 0x25c438281930e8e 0xffc1d4868711d2))) (q (q (w 0x24e43178ba080d3 0x2ae47487050326 0x141407380e901a9 0x192c2ec80ab0be6) (w 0x1a403782670b26 0x31d45cf800f088a 0x5cc6f08d85142e 0xc6c0e1820b0176)) (q (w 0xd428b8331066e 0x3ec02c851100b6 0x10400f809f04ee 0x1a450b40ab8a32) (w 0x29405d8de11b0a 0x164c03786510636 0x2ac11d8b9704d2 0xd428b8277013e)))) (q (q (q (w 0x3ec02c851100b6 0x1a60178041003e 0xd451085d90001 0xd600f80690082) (w 0x27e017827700f5 0x10400f8069006a 0x2f62034c8cf006b 0xba052c0350a32)) (q (w 0x1864055c245136a 0x255a05dc2e3135a 0x105413b8a0b00de 0x1234294870f005e) (w 0x48c41089790176 0x329206ac79503a2 0x35445580e7859a 0x229c70a879503a2))) (q (q (w 0x48c43e88211146 0xbc4b28c1481ab 0x2ec2468a6f0f82 0x18bc42580e711b6) (w 0x223446380ef03a2 0x188441888d50f4a 0x164192851701aa 0xd4020812300b6)) (q (w 0x29400f80690a82 0x7e28880351996 0x11ca01ac04d0339 0xb2c509404186b6) (w 0x166584853a809b 0x16e41381010fad 0xf6a034c0f50b91 0x9c429140a5807e))))) (q (q (q (q (w 0x37ac37e40bb8a4a 0x35a46eb80af01ea 0xc740c881971ace 0x17bc16e82e30482) (w 0x356163830300e2 0x1edc42a81df0ee9 0x4740ab40ed9a66 0x3be03889790bde)) (q (w 0x2861a582e70141 0x49c2468a6d1ad1 0x1c400f8c63146e 0x28451987ad01f3) (w 0x19ac0818d67005e 0x144c28d883b107a 0x3bc420835b106e 0x17bc0ab801f18c6))) (q (q (w 0x1a2077c07112f2 0x19ac6b4851b1b0e 0x359c678810305ba 0x1c400f8c6309be) (w 0x19ac0f9839e80d3 0x1eb45b580f9063a 0x1a4262802f1466 0x14b44228037107a)) (q (w 0x20ec51b881f08c2 0x1c44bc85ef02ae 0x19fc5d7406981de 0x1c42f78157127e) (w 0x2841ce8cf101aa 0x123400f8c631466 0x28603885ef0952 0x19ac2fa891b1b91)))) (q (q (q (w 0x298c0378da316aa 0xdc5b28943114e 0xb9c620831d103e 0x238c3da84c9005e) (w 0x123423080a116d6 0x227c03885ef003e 0x17bc51b80690c5e 0xb946b340a180e2)) (q (w 0x1b0c20a8625030a 0xd6c2b585550e3e 0x19ac4e287b5058e 0x14b428083651b0a) (w 0x370405085130a2a 0x7c631893f0a82 0x55c29e80690c5e 0x1a64bc80710bde))) (q (q (w 0x2860e18dc70ff5 0xb206ac27b19ad 0x35f2077c10b011e 0x1844122823f0212) (w 0x16bc51882a7003e 0x17bc0348a370136 0x54a07cc07112f2 0x90411d82dd0212)) (q (w 0x1a404d80f91882 0x1a649f807112f2 0x359c0f4872b03f9 0x268402040f99bae) (w 0x1a46d940418326 0x17044a68a2881f7 0x18c12c81808213 0xc6460c865680c7)))))) (q (q (q (q (q (w 0x47613d8bcc822b 0x35d2050c0a11899 0x49e0ce82fd08d6 0x2bc17b8c0b0ca1) (w 0x4ec2968533172e 0x5a406480c3027a 0x9aa0a9c00d0072 0x352c4144173846a)) (q (w 0x60e41587ab0ece 0x616410828f0fa1 0x1cd20c5c7e300e1 0x30346b041918c86) (w 0x13f4280804a8353 0xbfc04982fa8097 0x7de2f180708127 0x2ba0fec0570789))) (q (q (w 0x14c4297804b0482 0x12c12080ac8097 0x14041ed85310a5e 0x12e296853109f2) (w 0x13e4280824107b5 0x492108c52d0a62 0x8ec669424d99ba 0x14b429884f907b6)) (q (w 0xf6a108c2110a02 0x1404296853109f2 0x199c010812505b6 0x144c0258211090a) (w 0x14c427c85010a22 0x1eb2025c5150a5a 0x25fa0acc14f02b2 0x20ea025c04b007e)))) (q (q (q (w 0x19aa108cc3f02b2 0x141212cca431482 0x178c2ad843501fe 0xa2c07fc1230076) (w 0x20ec0c288b31152 0x22ac3238a41059a 0x1e5470781c51486 0xb4401d87b51042)) (q (w 0xb3437041858246 0xa2c357862f102e 0xec28280ff0d0a 0xf447640ff8246) (w 0x3fc6b3425b8506 0x3fe549812305a2 0x1cc030835d0cd1 0x23043df87a311a6))) (q (q (w 0x3fc3bf8dad0fea 0x1a1c33e898d12e2 0x2a4c28286830d0a 0x28bc0ac839904b6) (w 0xc0c32386491482 0xec26f8e0f1486 0x9640c2812305a2 0x14c4296804b0a5e)) (q (w 0x144428084f909fa 0xba030c0710a2a 0x145433580ff8226 0x11da0acc51517d2) (w 0x1e143e784990376 0x27120c2c7c505a2 0x30bc0c242598b0e 0x19ac1758be907da))))) (q (q (q (q (w 0x18cc12c87df02b2 0x12c03080b30a5a 0x14443e785d30a02 0x1c428a8bdb0a26) (w 0x111c0668a4882b3 0x20c2cc5d045a 0x96656181b70516 0x2b0c1dd828b19dd)) (q (w 0x2ed4181863d0002 0x145401d85010166 0x150c0c280610096 0x144427c893f0fc6) (w 0x13f427c86e300e2 0x3c5cf8508830b 0x18f40aa802f049e 0x51c6838b3d05fe))) (q (q (w 0xec16889ed04b2 0x89416241558166 0xa5403181a904b3 0x191c517839902aa) (w 0x145449f81850c86 0x12c29785010a22 0x1c4398815900c2 0x1a7c6b041558a5a)) (q (w 0x1d5c2f141858352 0x6a603884f90a22 0x9245e5837d0741 0xafc16282470482) (w 0x15044bf802f044a 0x144c0d4864300b2 0x14b403885110a62 0x1c202cc52f02aa)))) (q (q (q (w 0xf9a0d4c15507da 0x359c6e0849901e2 0x318c10881a901f6 0x2cc2888059052a) (w 0x1404025851500c2 0x24141cc807102b2 0x15da02cc52f02aa 0xa240db849904de)) (q (w 0x35a407d8d670c5e 0x263435d86251bae 0x1a144748de111fa 0x140405982110a0a) (w 0x14bc0aa890502b2 0x27b428a82d10076 0x144402c80610096 0x97629680710e62))) (q (q (w 0x2e4c1aa87ef01b5 0x28d42ff860906b6 0x1d3436084991a22 0x36c36d886081b7) (w 0x1e3206dc6c10076 0x19c406d425f8db6 0x7f42ce40db8356 0x2c5435082510c92)) (q (w 0x36c0fec147005e 0x27b431986c104be 0x268c0fe81aa81b7 0xb4412e81a901b6) (w 0x554482839900b2 0x1c42e981590e62 0x14b429785110a26 0x12c28a80610166))))))) (q (q (q (q (q (q (w 0xb4c07d404b8a02 0x1efc381884880b3 0x193c65085e7146a 0x164194830313ae) (w 0x1aec34288fd0096 0x14446318a7111d2 0x16628a80b30422 0x164030c5d300e1)) (q (w 0x28a202ccd671bae 0x36e45188ab06b6 0x11c0aac4230e19 0xbc1148c7282b3) (w 0x37840f08da28353 0x168c1cc81551bae 0x24fa0fec04b0be6 0x145410881fd0b5e))) (q (q (w 0xc74327865100b2 0x2ba02cc0710096 0x109c38641fd95ca 0x166649805884bb) (w 0x12c02c831d0ca1 0x19aa02cc5150cd6 0x2914482425f8a2a 0x28ba137c5ab0e32)) (q (w 0x2f7c1984271948a 0x16c43d9427584ee 0x9d613a802e8513 0xe841be801d19a5) (w 0x9d42d78c7306a2 0x14d4123823b0492 0x144c19a83310a6e 0x16428886510be6)))) (q (q (q (w 0x7602c8db10096 0x368c0398dab1bc1 0x8a409942759b82 0x17fa147c5411802) (w 0xd6c10484231932 0x1a1c4b88dc104ea 0x96a104c2110a0a 0x2a4c211853b0996)) (q (w 0xa3c49f425b8386 0x30d4168825b0412 0x191413883991b62 0x144c2f785f3003a) (w 0x145412f851118c6 0x7602580590246 0x48c6578541013d 0xa4e518873084eb))) (q (q (w 0xb442ff835b1b81 0x318c108848d1512 0x3142368208853f 0x11e421a85e30536) (w 0x1a144c68dc106b6 0x15ca104c1230a0a 0x40402d894306b6 0x16bc14f820905a2)) (q (w 0x318c13a854304de 0x32bc28a825f0422 0x144400e864b0246 0x10b202dc04b00b2) (w 0x250c170893b014a 0x2a4c330822e814b 0x70c28a853b014a 0x3403640a58a26))))) (q (q (q (q (w 0x178c123829b015e 0x2a4c22c8283045e 0x2942998a8904b6 0x145413785af0b26) (w 0x740918caf0c96 0x70c02580590a22 0x48c657809f00b6 0x2a4a036c059003a)) (q (w 0x1b463d8bbb0506 0x7428a805b0386 0x16ac04f405b80b2 0x192c657805b0732) (w 0x164091804b003a 0x1bc67a401d80e2 0x142c0d7802f0ee6 0x20840918853039e))) (q (q (w 0x1454289845102be 0x1dac67a802e80b3 0x69c02dc06f1032 0x29c40d88aff0386) (w 0x318c078805906be 0x16612f801d0a22 0x162036c201034d 0x3ec6b381cf0da2)) (q (w 0x1444631804b1bae 0x16600e806d04be 0x27e11682150585 0x12c04d85af0525) (w 0x3ec38d8d668137 0x1944181866b1bae 0x318c6f985af0bce 0x144404d89f90a2a)))) (q (q (q (w 0x29600e806d0096 0x1d144c9810f1b81 0x349c6b38a350932 0x43e2888c630732) (w 0x57e2d587190c25 0x73c54a82f11425 0xc0c3358d671bae 0x27e408785e70c9e)) (q (w 0x24fc04d80a502be 0x33cc00e806d0096 0x14542888c6300b2 0xa3c0d48cae814b) (w 0x144c49f80a50a82 0x1662888059055a 0x214a052c5490a75 0x1c2087c7950592))) (q (q (w 0x13641af405980b2 0x21241b681b50da2 0x20cc0e7806907fa 0x1f1c3c58c630096) (w 0x144402c8c4b1076 0x16600e806d0a2a 0x7402c82e114b1 0x1ac01c813c834f)) (q (w 0x6740d1800d0192 0x28441a780e1006a 0x19c0aa40358bf2 0x7ec02581a31546) (w 0x16ca064c01d00b2 0x14ec2f283cd0cfe 0x37409c829b1786 0x9041248ba30192)))))) (q (q (q (q (q (w 0x7402c81fb05b6 0x12c32785f30ca2 0x7402c81fb006a 0x326025864f0a2a) (w 0xddc1ea8d1d033d 0x14ec2b385b30982 0x2cec2a4824504f6 0x1444289802f0452)) (q (w 0x7402c81fb0a2a 0x2d7209cc04b0ca2 0x144c09c85410a7e 0x2a8c06e8bc30a22) (w 0x17cc00e805903f6 0x29209cc04b0c9e 0xbc61b8bcf0262 0x3745e1854316ba))) (q (q (w 0xd409c85f31546 0x1640fd86510c9e 0x29628a804b003a 0x144035804f0b41) (w 0x67a027c439033e 0x4940048d1d00d6 0xd4401f86270286 0x16bc02785d91512)) (q (w 0x2a8c06e85f3014a 0x194432780350192 0x12c00e805903f6 0x5da01fc5110a2a) (w 0xf54054819f1686 0xfc01c8155079a 0x194432780350be6 0x1640fd85150096)))) (q (q (q (w 0x10740fe4035803a 0xe400e81fb00ce 0x31846e0403f80b2 0x904126404f9382) (w 0x11b40a280cd05b6 0x2a242f980e1027a 0x12c01c803f02aa 0x144400e805903f6)) (q (w 0x32046e0403f8a2a 0x13c3978dd701f6 0x318c6d180730806 0x205a027c66b1bc2) (w 0xc14074810113a2 0x274468b40519066 0x18bc429830501d2 0x37846d18c6300a2))) (q (q (w 0x14441cc804f0cd6 0x13e0d380590a2a 0x14ec51785b11511 0x7402c81fb0096) (w 0x106c0af893e803b 0xc0c01f804f003a 0x74c3b9401d806a 0x74038403590a6)) (q (w 0x1cc4038401d80d2 0xddc0128cd2807f 0x33e404d85430ace 0x904124823b00e2) (w 0x12fc25c85110a26 0x31041b286b8809f 0x1c428885ef19f2 0x13e01f84b9009e))))) (q (q (q (q (w 0x146059825d008d 0xec14581010099 0x8c0008ac31aa6 0x144181804d97d2) (w 0xc5c18c807102be 0x13c28a804b003a 0x1bbc02d40518a22 0x57c028863c80b3)) (q (w 0x14600e831700e2 0x1441a785b104e1 0x8c128835680a3 0xb6c3298c091496) (w 0xafc112835680b7 0x145414a892900b6 0xc0202dc34b0a22 0x3c4a4826102a6))) (q (q (w 0x8144ee8b9f1762 0x27b41398d01005e 0x13c194832b09ba 0xc5c18c830300e2) (w 0x7411c823d00a2 0x1bc48983008137 0x254c50582511292 0x1341ab8239044e)) (q (w 0x1aec47488e7025e 0x16c1a5821d0136 0x1c418183190a2a 0x144c288801d009e) (w 0x9e4242405b80a2 0x9442ec8265061a 0xbc026892f1826 0x12c325851300b6)))) (q (q (q (w 0x1c418183190a2a 0x16e288801d009e 0x144428a80990099 0x741a5805b06ae) (w 0x16e02780710606 0x150411f8c770759 0x2961a58acb1646 0x2a65f481c901f9)) (q (w 0x25241e489b70169 0x9e44ee8b9f015e 0x11c01c84231be2 0x1c402d81c30166) (w 0x145400e83170632 0x10d451e405b869e 0x2e4c42c868b1242 0x14ec246863d014a))) (q (q (w 0x2cc02380390846 0x21441a785130386 0x6b2052c5150a22 0x1663e48a5500b2) (w 0xa7205ac11306ad 0x3792064c3e309ae 0x32207ec353154e 0x2d440c80fd0d6e)) (q (w 0x18f402c868712e2 0x217438087af014a 0x21443e4885310c2 0x18cc32585e700b6) (w 0x1c402785110a26 0x7418b804b0632 0xd2c02883990a2a 0x136054804c80b7)))))))) (q (q (q (w 0x144402d85af0c7a 0xc641818071009e 0x16e28a801d062e 0x36437b835d0895) (w 0xb2c14880170292 0x223c3e888211a2e 0x1a6407f88690fda 0x200c3da86310d26)) (q (w 0x162c2e982eb1156 0x2a66178b7e814b 0x3665a989310f55 0x3643ed80a90fbd) (w 0x37e2054c8e911ce 0x2a435d832b0136 0x88c350853d00de 0x294017809904a2))) (q (w 0xec31983990a26 0x14402d85b301fe 0xc0c18c8515062e 0x144400e804f00e2) (w 0x133 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(3,14794586003383372562438),(9,3772827794972758805009603550765081),(10,1271282688770091462077457424766480533688680471),(11,589388002770738417019819339684221330645021),(12,1349335297463611990350640413746811213680492578),(14,16980385978),(15,1990871),(17,16309371063),(21,138555110105305),(23,174),(26,864770299332403231),(27,139104933011633),(29,14362787926),(30,116561923940489),(31,16980582616),(32,279805582297415733729571758112),(33,1094503916161794222),(35,864778000343892001),(37,16980386013),(38,614091710363130288760544567356),(39,16980582625),(40,139104395993277),(42,824246703007891591),(44,47523795463171202263698188341661114394),(45,139103322087613),(47,29319698112917294823981078),(48,115),(49,8966171565502290649262),(52,2039994),(54,139103321989277),(56,242),(60,193138594659002634868287946758),(61,1053967119858139311),(64,454634856505781752285016908601761049657410),(73,6936818038314202529935),(76,9335119978116462157856),(78,9335065917328614359185),(79,1103515514872193174),(80,1008902534402801697),(81,1396214294534086678),(82,2765623198128857708999498887473644097984127041),(84,37727776632717841101008942714610157514019970482190),(85,129208254161062),(88,56826413392387945262178450),(89,864778000343957537),(90,8966176089443755581623),(91,282280554242613596177798807573),(92,3813882065134531181969828853543102339344777250),(93,871582330290318916059782643791),(94,2028471242300489109506482273075206),(100,6774550139003859338272456862588942),(105,100953940049993599566864398),(106,136905372598447),(107,284755528881373903497283764246),(108,708156714351824009264122552334),(109,886440030015159618383001608271),(111,96722736381154319414001696),(115,299615645461932311582196629529),(117,1058448728715944075),(118,1008911880117420065),(119,59848285179034902077702279),(121,16926990841650492131713038),(123,9335169523211196891248),(124,1008911882130751521),(125,1523832),(126,73450914475186948693090368),(127,133606434889911),(129,436899197472727065),(130,716158662683549838),(132,36574175493948582075613232),(135,864774697379110967),(137,1094503914618151087),(138,9335146978823170875549),(139,96217066512522),(140,96718677800160054364004384),(141,1139547611231699154),(142,132503500677295),(143,8892389114248965783727),(145,1581239),(147,606657117106733172121756975256),(150,1139513522008613021),(153,8523413693231168610470),(154,106114617491598),(155,12618117929806504124441),(168,9298023790048297885727),(170,8302025741649243742353),(171,134156727894237),(172,4564086918519506988644507254464545),(176,282277532887434866873424109578),(177,1094498968627724434),(178,87421711769734),(183,827016490278277024780626026510),(185,1040427732599685255),(186,3383607),(189,9335147007963584798933),(191,309519165554777856006963855377),(192,1094478076094898346),(193,4868357715826667284900997350473759),(194,6936818045462370304156),(195,837755294678491163),(196,12987070831177367224352),(197,134155586945236),(198,1139513521471742109),(199,10552596058880780525590),(200,76473598053691585059209420),(201,12987016787981637378080),(202,106115489980569),(205,16913186902),(208,1085496718047764655),(218,42041297796418856933272514776873041942),(219,26296202859679909463449626),(221,6957173539756478022558477596229657),(235,8670987639772256002191),(240,34156139256653302219358225),(250,15237447501882203758617),(251,16376283314),(262,1094477526137757862),(264,837756402578743323),(265,96218407903247),(267,194621209395299),(268,96218475806858),(269,37222278560231238344995998788914118792),(272,75263639076759851607670918),(273,1058470171071963311),(280,8670811988390866698375),(294,7896026215447497203858),(300,100617260753046),(305,8265105211560008229007),(323,8264961087019841667105),(324,9335137999114458529968),(334,26297162157928485549760526),(336,282270278373169389826809610246),(337,1382782329712339964563768907027334258929926170),(339,136903761952921),(340,16712081601),(344,1139543212648317134),(348,623988277804297944960393756820),(350,8965964399369407094918),(359,8486511197881273352294),(360,963870386419859479),(362,8892389117548709028049),(364,136905506881749),(390,56523849896097558400565394),(403,1661864000654606384),(407,8670987641421590651050),(419,465522895143708307142464802077541291606022),(433,1058442130840871051),(445,14942313105852063088706),(453,9150449851754554531870),(454,12550856883),(458,7416487435122425118868),(460,16107970638),(463,1121502421899804825),(467,9335146978822566682758),(469,2028466291749516073564784185065478),(470,7564079388915934544008),(472,5030631862445970836599073125040158),(477,15704719384),(479,1072112597870639041122626953241),(483,129207784546474),(485,139103993077947),(488,4340945741489597362302450498011150),(508,4464634531228745654297),(515,1085496716571312273),(516,136904768684199),(519,132505379938511),(520,116562259992721),(522,3547423),(523,102816082550923),(524,132506654990481),(527,132505379938449),(529,123709286916241),(530,4665484102188652763256395961466894),(537,8855446081008154804368),(543,12470512453668838203410),(545,9150404799260976144438),(549,846853145309220564801958363154),(555,96218677239943),(559,1008923974476701785),(564,56825417187140972361957516),(575,3691789782859409328379071029248014),(578,927828394523099279),(583,13577312604387119996945),(584,3579060206902842753046),(590,839347225355548572468436393994),(591,96720965439677298989531168),(594,1139543209359646895),(600,132506654998704),(601,19647258394216945615585294),(603,9150449853955188408377),(626,710614156725252678529719926816),(629,138553498763357),(633,1916995),(634,85770296369245),(635,2515266406971510306941989988876316),(641,128104917229738),(643,16711999686),(645,10551893412126692392977),(646,12987016787981636993041),(647,10551947467966604615705),(656,1058449279075721355),(668,86446092128651533319618574),(678,15705309280),(687,869297544165040273),(689,8560329705974331482318),(695,9187564045425740357849),(698,9298240006267967512782),(711,11806479192865622130720),(712,1008911880251703329),(719,34155069304946488477171729),(723,1117015867252736089),(733,8523350641186648252554),(735,4766938253770728806273945974562991),(736,13577348635934797389872),(746,1819518576525467666),(756,100949475338882491699814470),(757,1089974476467519658),(765,1135044011537137876),(783,113811266068615),(787,12349530290),(790,106115422724241),(794,37783396393906147640672288),(798,15705047104),(799,8357145076113027251948350610014240),(806,76473561196237181991485611),(810,100615985488010),(811,8965964399369407144070),(812,36574286124867380379582496),(816,1515690),(820,12322933991431280402446),(821,12483543070),(822,1860017436120989718),(825,26599578134303431016497166),(826,3547417),(827,932341891634348167),(828,188022327369750),(829,16926990841650492131721238),(832,12617969311017995788313),(836,29319661219450040407744537),(842,213858635800582),(843,846779546028261515),(848,129205167054990),(854,26599578080272879938953242),(855,3449143),(856,15772115086),(858,3547447),(859,15772114959),(860,136904903041251),(865,3547457),(866,616564265157791339876579729574),(867,1094503917571088582),(869,12618009843414642122777),(872,710654055225011278907630157849),(874,36574286084320138514137113),(875,1094503917571219657),(876,136904701427887),(881,132506252378316),(884,3187027),(885,1544791853705740358),(888,7969817686545534206097),(890,1020139065046356348182167224352),(896,58035412769258448464633883),(901,828762948696744074),(902,8302025739450220486801),(907,1044962121035997319),(908,1139544312227045589),(912,11843354684208932642848),(913,129205167054863),(914,12618117929805698768918),(915,475416733411250311366615187478),(918,122408203798455938494070850),(920,139104933011672),(921,1932097572362125344),(922,1062978719843991756),(927,13245271208861257801798),(929,1094477526070108243),(936,12618009843415447429145),(937,932341339932188806),(940,3416445),(944,127008761045162),(951,1058472921193210031),(985,1085491219483164848),(993,792729752826011793),(1002,19647258430245742634549270),(1006,12987052816778924843040),(1017,1085495067505189009),(1021,1008911880251637793),(1024,102816686727334),(1025,864778000343449633),(1028,76473745650166570851860680),(1029,76473708761182573084483798),(1031,8966176069101917806726),(1033,116009685147786),(1052,8265105217604838694970),(1057,16712081644),(1059,711652310518341665),(1071,136905574195408),(1088,9150449837458353037343),(1121,60147306544628731920924694),(1124,136905372565657),(1125,1982698),(1127,2064618),(1134,864786793550454801),(1136,12322934001327489499206),(1139,3383655),(1140,3383583),(1141,1058470171138973835),(1143,9150621011627119288416),(1146,10551947470165694996502),(1147,2941215),(1150,3449209),(1154,139104396075216),(1155,299616552525258935523852427281),(1157,1094503917638443206),(1163,36574286124865180886564896),(1164,13872496542763753201752),(1166,3088695),(1167,3088743),(1169,1121528813937426640),(1170,3481959),(1172,12282380438),(1173,3023183),(1174,8965964399368870273158),(1175,1058448728514674830),(1176,10551929453568162258958),(1177,101167351931015),(1181,1080981022584717456),(1182,116560246309013),(1183,1917114),(1188,1094477525801844870),(1191,3514711),(1196,1139543212648366288),(1198,1044962122311065775),(1203,1139513522008596634),(1205,3514721),(1206,2892097),(1207,1008911879848984609),(1208,3481935),(1209,3514703),(1211,102814874558598),(1212,2064570),(1213,8264992611671437213754),(1218,2629943),(1220,1544765462205054998),(1221,16926990787607296603275286),(1222,3449175),(1223,2810143),(1224,127558852591793),(1225,3383639),(1227,1121529913046376658),(1228,1292563332980850710),(1229,26599578134329822517215302),(1230,4665484109443461996503983555002382),(1234,9150593972441799458873),(1235,932341891634380959),(1236,14315123807345938333762),(1238,136903694680231),(1239,1139516821147631770),(1241,102815008776326),(1242,1058448728581857446),(1243,1062978718233223343),(1247,1094504467595583658),(1248,3383631),(1250,1139547611231748312),(1252,1139516820946149533),(1253,132506654916783),(1254,56826413405898744144216202),(1255,26599578080260235488075790),(1261,19647110820264355939139598),(1262,842269899086766219),(1266,8965959894120512241802),(1267,138554573168849),(1268,1080987070167130256),(1270,1116998272919207993),(1274,4464580488031405129753),(1275,129205166981262),(1277,9298244486775166140572),(1278,1139543212648243404),(1279,129758144315579),(1280,13872496542762075086873),(1284,34156139261156903793066016),(1285,1058448728581857422),(1286,1139544862318485724),(1290,11745443982),(1291,15033909344),(1292,9335137998013873062076),(1297,1117015867454570701),(1300,13208413754460270772294),(1302,3449191),(1303,16175169744),(1304,136904298930380),(1306,13872496542762007986201),(1307,16712106200),(1308,136903694680241),(1309,1896081970556502072),(1311,1072180897788982561040507330582),(1313,12953551008),(1314,132506252378321),(1316,1094477526070509718),(1317,1094477526070542490),(1318,139104060383445),(1319,86441553801713007995387935),(1321,96768768655499),(1322,86441553801710807428620317),(1323,106115422724249),(1325,133603213631638),(1326,1139547609419595854),(1327,12986944727638752886809),(1330,133605831123122),(1331,16108044400),(1334,29319808829440772280672285),(1335,3579078226246335963158),(1336,10551929440923711389721),(1337,1094498968359362743),(1339,1099011915513651410),(1341,16926990841650492131688462),(1342,11806479192865420607517),(1343,1094477525197996179),(1345,29319698144468883111936022),(1347,66497229585940075653529739),(1348,123709622419609),(1353,711654513233231905),(1358,16913317990),(1359,11806353092076122865689),(1363,133606435250374),(1364,136904768684185),(1366,1121530462130856089),(1368,12618090910408166268950),(1369,29319698112943136233275424),(1371,136901480022191),(1372,136904701657304),(1373,101250895091998261088796686),(1374,10551929453568162258970),(1375,127008761127095),(1376,1058472916629209118),(1377,15704965174),(1378,2515308503280075497729613917339700),(1379,13577312602188029493265),(1380,7896134317234737184967),(1381,73450914556265487358607560),(1383,596758433233301074223644999712),(1384,138552290271310),(1385,1062978718233125003),(1386,16913121358),(1387,34155069322960886986653713),(1388,4464548965583463874585),(1389,1094475876803010707),(1392,1116992773347090489),(1394,1450129),(1395,1058448728716075162),(1396,1094503917571096746),(1398,130305752514731),(1399,1058467422225785007),(1401,123709890822301),(1403,792729753094414482),(1408,133605831155925),(1411,66498742345056558871937164),(1414,1499303),(1416,1085463728873529489),(1417,1085473625686122641),(1419,1094503917571219669),(1422,132506990485680),(1424,76171477315286115515269330),(1425,1094504467595583690),(1426,931043344219167655751412547668),(1428,869298093920854161),(1429,129204361478283),(1431,76171477315286115515252910),(1432,127558852821167),(1435,127008761258150),(1436,1058448728514207819),(1437,1053944579198673062),(1438,1094478076094660755),(1439,138550679658550),(1440,16912924726),(1442,76171292834334579537576138),(1444,869295894964723857),(1445,127005405601962),(1446,103366643761299),(1448,544755278406032920444406988938),(1451,1661885444017373222),(1452,571996609764109550677930729494),(1453,98416425255046),(1456,864774697849143329),(1458,15637799054),(1459,1040450824424702118),(1462,127008760782983),(1463,15772115115),(1464,16913006656),(1465,12617969311018801094687),(1467,136905506840755),(1468,12987070831177165439005),(1472,1135039063265132714),(1473,842269349062525062),(1474,846779546095444138),(1475,1135043461848514738),(1476,96217938935951),(1478,36574286124867380446691360),(1479,8523413693231168536710),(1480,1094503917571063974),(1482,1094503917638443174),(1483,12416573610),(1485,121510397894802),(1486,12885778496),(1487,11745239175),(1489,1085495068646342832),(1490,36574175471427282584936465),(1492,1139543212648366256),(1493,114912791191690),(1494,129205167136943),(1496,53198639723788536736989320),(1497,9298194954321929101383),(1498,1139544862251368636),(1499,8670987641421523443850),(1500,1058470170803527855),(1502,1094475325906346131),(1503,76171219011303095710113958),(1505,123709286932626),(1507,96768768483463),(1508,96218677125255),(1509,96768768532615),(1512,1139540462124204220),(1513,136905573728423),(1514,128658095595687),(1516,16912728094),(1520,134705611301043),(1523,136904701657263),(1524,15704768542),(1526,7896161342680993431751),(1528,1040455770481934478),(1530,87421443301514),(1531,1008925627905581208),(1533,7084252339176946802713),(1534,9298276032309361516649),(1539,1058449279075877039),(1540,711654513434615946),(1546,136902151209135),(1548,1094477526137757831),(1551,136903225057464),(1552,7674777890850203615367),(1554,1040432681274720431),(1556,73450914551752541345341574),(1557,1085495068646301872),(1558,1058472918978617519),(1559,8486430102296889712670),(1561,1013416031379914905),(1563,100617059246230),(1565,96768768688263),(1568,1139547611231748280),(1571,66498447197151379519078544),(1575,11437373169657520111647),(1576,869298093987979409),(1581,1013416031648342161),(1582,1099011913835569335),(1584,12322888959833724805134),(1585,14362820694),(1587,6457081089160232771719),(1589,11806461196059701379097),(1596,932345739992227975),(1598,1121529913650503855),(1599,1085496716705767594),(1602,106114617417881),(1605,963885233048445062),(1608,8523413689380864647334),(1610,1693488165703065656),(1611,102816082411659),(1618,299615645461932311582263738393),(1620,136905372663961),(1623,1099011914909302966),(1625,1139543212648169648),(1627,73450914551752541345202310),(1635,11806461178467179749408),(1636,9150404801458388541468),(1638,16913465464),(1639,9298023807094353002650),(1645,113811198918795),(1648,1135044011469766801),(1650,10470006812),(1651,76170997470230226033410202),(1652,129205167079578),(1653,932341341542989959),(1658,100617059180686),(1659,100617059221646),(1660,9335174031210079502548),(1665,134702188167317),(1672,206716307021912),(1675,963870381855465495),(1682,972878135564640406),(1684,53198639728292136364368008),(1688,6040436766),(1690,1612413468081176614),(1691,16913399920),(1695,136905574113463),(1699,1008911880251736097),(1704,16912613392),(1705,16644915320),(1706,15705358438),(1710,623995835472481667524687380634),(1711,9298167937122211668057),(1713,8855301930079440609313),(1715,12483493912),(1716,12483739702),(1724,106115221397649),(1726,626472924476808986263375249560),(1730,13825949774),(1732,1139547611231355047),(1737,55616491367525793297227912),(1740,127008761110705),(1743,702640713217318928),(1745,12483428368),(1746,711652313672663073),(1747,9150666047630171045977),(1749,100949475365900790123339790),(1750,188030850195478),(1754,1058448729051627695),(1755,41875347351334292204376094934687219744),(1756,1053970418393022639),(1760,15436562534),(1762,9150593984536695742522),(1763,106114617442457),(1768,6936818045460759527558),(1771,12886425664),(1774,864793393640513569),(1776,16107651184),(1778,8486466157489234174016),(1780,133605830647955),(1781,1008889889078911009),(1783,101716570980494),(1791,864777996384026657),(1792,864770299802632225),(1796,571996609764109550677863374870),(1799,136903694753952),(1801,136902151102624),(1810,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088310 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25240a188130bc5 0x27745cf8b9704ca 0x1eea04dc03904a2 0xe2a097c7db0392) (w 0x170a098ccc90392 0x26c0174139864e 0x4bc098813904da 0x11c544870d07ea)) (q (w 0x3fc04c81c30166 0x13c2d186450b66 0x12c18c830300e2 0x14428a801d062e) (w 0x564059409980b6 0x7418c804c8137 0x144402780710606 0x1bc054404d8a2a))) (q (q (w 0xca401786bb0d42 0x145407f803b13da 0xc32054c5130a22 0xbc12886a1090a) (w 0x176405280a902aa 0x13439a853d0a82 0x26432587190136 0x13c28885130c66)) (q (w 0x12c18c830300e2 0xe6428a801d062e 0x3792026c05b00a2 0x1c9204cc3530d8e) (w 0x1dac0aa878d01e2 0x1a144c680990b3e 0x26c1a8863d00b2 0x144402588510a26)))) (q (q (q (w 0x14543e488530e02 0xc5c18c87af0c66 0x32440c40a5803a 0x1643438971016a) (w 0x214c3e4851110a2 0x2062054c5150d6e 0x6c407481011a4a 0xfd41f086e5082a)) (q (w 0x2cc02384bb0e1a 0x3f435b80a90386 0x1ebc052834d02f6 0x214c430885d0e02) (w 0x16c02688510f92 0xc5c18c80510732 0x144428985150c66 0x1c4027801d0096))) (q (q (w 0x6042c98a72808f 0xfe4386878c809b 0x19a41d583f50ed6 0x40455d83e307c2) (w 0x445e1804d1032 0x1f2428888510016 0x1fa442b88530a2a 0xd441bf8513109e)) (q (w 0xa5415e89288023 0x1a1c4b880c91032 0x1ebc04d814f00b2 0xd4404c8011101e) (w 0x16ac2d786b710ba 0x193c2f985e70ca2 0x14543e4801d008e 0x1c4289884f10a6))))) (q (q (q (q (w 0x2184288804b10a2 0xcc2008c63d009e 0xbc13b81350476 0x12144e6404d80de) (w 0x29ec09a86970516 0x2a4c19882c70476 0x316c0ca827700da 0x145400e80470a26)) (q (w 0x1444091803b0202 0x74141809c80a3 0x134028802e80b3 0xa143d9404d808e) (w 0x19441cc80518b62 0x1c4023864f0be6 0x1345f4405b8096 0x1440c1404d8a2a))) (q (q (w 0x194402687c51042 0x193c02c81230be6 0x14540258071008e 0x741e5806d00b6) (w 0x14614a8184809b 0xcba02ccb6f0039 0x144c02c82fb0bb2 0x12c023864f003a)) (q (w 0x74c151405980e2 0x1fc441487790596 0x16e46687d9117a 0x1a1c315897102dd) (w 0xec56181010362 0x5e4037805b17d2 0x9e411c80b104d6 0xe640178b850ec2)))) (q (q (q (w 0x144401d851505d6 0x16e17f8147169a 0x176402d85b10dc5 0x17cc328863305f6) (w 0x12c023864f0022 0x13c038804d00b2 0x18ac3b9404f803a 0x100c247405b8ef2)) (q (w 0x17cc144865080db 0x1c402580470c9e 0x26e17c80008133 0x276027801d00b2) (w 0x13c017824f022d 0x11c04e8071167a 0x9ec04c40a5803a 0x34c0398be88133))) (q (q (w 0x1b4201872f1382 0xe64533813300b6 0x93c00782270132 0x2cf42ec80a5005e) (w 0x168c027809d05fa 0x11c32780110ca2 0x13402c85130096 0x1454288801d00e2)) (q (w 0x195c1208bca8023 0x24a40318051022a 0x11c02c8011052a 0x4600e851500e2) (w 0x2b9a00ec1db0f6d 0x7c03840479292 0x2c5c36b83508097 0x232c5e38948809b)))))) (q (q (q (q (q (w 0x13e4ee8a0b0002 0x146091851b0b21 0x16601780910461 0x11ca02dcc79005d) (w 0x146c3fd40638926 0xd43e8406d8246 0x8e01180708133 0x8a04ec2490585)) (q (w 0x102c0bf405980b2 0x2a602c8068814b 0xb40708369098d 0x351c11580550de2) (w 0x21401885170a36 0x2a409181c300da 0x24cc6b3402d8222 0xc607d82c705a6))) (q (q (w 0x16642ce81a104ad 0x2402c89790b56 0x1541f2890480ab 0x156011805912f2) (w 0x370202dc26d00b5 0x37842b5856d0e2e 0x14202ac0fb00aa 0x16c196402d805a)) (q (w 0x124c304874f0d86 0xc40168a1718c6 0x375c02a8513003e 0x164091807101f6) (w 0x58c0668a5a805b 0x1e92018c29514e6 0x1b52028c7950c42 0x3fc000405588be)))) (q (q (q (w 0x96202dc071052a 0x3c038802f052e 0x23467b406d805a 0x1702036c06d005e) (w 0x14f4136821d16ae 0x94c475826704d6 0x29c2042c56d011a 0x1b44058c83b05de)) (q (w 0x179c321810300aa 0x33408385e31ace 0x168c042800f0196 0x25e407d806d005a) (w 0x1c400f8c630cd6 0x144c50b8ddd005e 0x16c0118dd70a36 0x139405840858246))) (q (q (w 0x179c169810300aa 0x33408385e31ace 0x48c6eb800f16b6 0x318c50b849300e2) (w 0xecc56940b181f6 0xb404280b10167 0x19ac038801f00da 0x144c50b8ddd005e)) (q (w 0x48c02d80230a36 0x3340d085e4810b 0x16ac059800f16b6 0x370401780851bc2) (w 0x1c44bc806d005a 0x3242016c05b0046 0x150401782251b32 0xb60118071005a))))) (q (q (q (q (w 0x2fc202dc08d192d 0xb0a036cb6d046a 0x18fa042c237157e 0x2c637b89930d86) (w 0x163a059c2511701 0x160c49140b592da 0xd3449e839481a7 0x3fe0378a0a81fb)) (q (w 0x2b1a08ac2771415 0x261415b412f9256 0x4d618a8b128263 0x4e61ad849308ed) (w 0x4f60138021125d 0x28620a9c4990d01 0xb7c16041559c4a 0x57e12888ca82b3))) (q (q (w 0x63a0b7c04502c1 0x5546594177882a 0x5ee122899082ab 0x30920bfc5f10845) (w 0x375c128838d172e 0x60609187fd0246 0x19a20c1c1cd0a15 0x48c5ce412f825e)) (q (w 0x606091818110b6 0x1e720c2cdb90ba1 0x94407c41958c56 0x9e46f540f9832a) (w 0x6765c88070832b 0x2d840ca80f904cd 0x211c6f58087064a 0x9e413440f98f2e)))) (q (q (q (w 0x3e607c8786832b 0x6cc0478949135d 0x301c04d8b84833f 0x44411409b862e) (w 0x179c20189170343 0xb1c0918bb51056 0xc5c19a81c30662 0x273c1ad84248347)) (q (w 0x20bc3b381a31396 0x11fc17180f30886 0x70c00f803b0516 0xc5c19882c7066a) (w 0x159c61740f38246 0xacc359894f08ee 0x3cc3ef87c50932 0x19dc01283d108fe))) (q (q (w 0xa2c4a48249178e 0x1bc130809b135e 0x301c19a81c3058e 0xb8c01d8b85049e) (w 0x48c16883170662 0x8ec134819f003e 0xcd41988b85049e 0x1cc445409b862e)) (q (w 0xb8404d40f38efe 0x26e13b83170662 0x17aa0cfc0890415 0xc5c04d812302be) (w 0x1004541409b805e 0x367c292415f86b6 0x144416841a38a1a 0x310435c811a834f))))))) (q (q (q (q (q (q (w 0x6a62f280708237 0x6c62e78b1d17a1 0x26da0d9c0731b55 0x236c50a864507de) (w 0x1c400086210bc6 0x22ac06780d1169a 0x72453f80708393 0x285466d8091001e)) (q (w 0x168c4db8d528393 0x234c0e984031412 0x9dc13d877f10c2 0x99403e805704da) (w 0xc0c0e4888b04d6 0x15e20b87df05fe 0x226a0edc9990a15 0x76e0ed8101003e))) (q (q (w 0xc04145888b03a6 0x87441784170fbe 0x292c11c89dd0efe 0x76a0fec1c900ae) (w 0x218418a87bf038e 0x8e44ee877f03fa 0x105c3ef8057043a 0x20bc17f81c91116)) (q (w 0x15e180828b1496 0x22aa0edc2771875 0x6b420183df09b6 0x23a44e080f30efe) (w 0xcac46986bb1792 0x222c61d826d04f6 0xbfc3ef83030392 0x74c5e4877e81e7)))) (q (q (q (w 0x76c3ef886101e6 0xc0402b894908ae 0xd6c064405780e2 0x7c343889b12e2) (w 0x1514455882f035a 0x2d2c6da806f118a 0x72444582790d42 0x1f7c440814704a2)) (q (w 0xc5c31088da81e7 0x3cc13e8c071156 0x6b65ca807081e7 0x301a02bc25100ad) (w 0x76e02b82f504f6 0x74c56b8b3903c1 0x76c469827710c2 0xbd4603888b028e))) (q (q (w 0x7243bf87df00ae 0x3c047808304a2 0x76e02b8053019e 0x9dc43081d30965) (w 0x1f7c2428af704da 0x15c0a381c900de 0x9440ed82fb0606 0x23c4d941db8efe)) (q (w 0x5a40798bb683c3 0x14c0ed8083001e 0x15c0f082510392 0x252446540539aa6) (w 0x15e006800b0002 0x440a886211005 0x445ec40839a8e 0x20e6a3808301e7))))) (q (q (q (q (w 0x14720a8c01116e1 0x5a60a8801f005a 0x214c310873110c5 0x2154246849310c2) (w 0x72600f885102a2 0x20640e48a6d10a5 0x1f240a8885502d2 0x54600f88510f5e)) (q (w 0x233a0b4c281080d 0x23dc2ae41c98022 0x834074821d0356 0x1e520edc2950582) (w 0xb1c39380f105b6 0x20c018853d03b6 0x7c447835b01e6 0x1c9a0f0c51310fa))) (q (q (w 0x7f64108d170596 0x7f40f0c1e112f1 0x3cc0088151003e 0x81614a8cce83fb) (w 0x23a4225849d035d 0x29f400b86bb0dee 0x8144108d170596 0x5340c3814b0292)) (q (w 0x22ac1ad81fd028e 0x1fb4447887d1146 0x174c188862110d2 0x144c0a8801f0106) (w 0x5e672801101e6 0xc4431081e11145 0x526008815119ca 0x1554017853d0445)))) (q (q (q (w 0xb1c51686190ad6 0x1c9c342848d12f2 0x144c0418abd0d5a 0x345c41081c90022) (w 0xec451835b01e6 0x339c017414b803e 0x52c0a381870022 0x7240a883110c42)) (q (w 0x5e672801701e6 0x1bec16582c9094d 0xbc003838501be 0x10dc03a807707ba) (w 0x11e406484d7087a 0x25e44c689710d76 0x1ab4342868711d2 0x2ecc0a7810114aa))) (q (q (w 0x21e43e088ad1062 0x54404180170fee 0x72400885130a3e 0x2b5400f803b01e6) (w 0x842003c5130022 0x3cc0088147040a 0x2eb40e44017800e 0xc429e81db005e)) (q (w 0x2ecc46380f30106 0x5c0a4889d0a26 0x25e400f8011000e 0x150403640078022) (w 0x5c1148cb6802f 0x1b6289801f005e 0x1a03ac2390961 0x1cc2003c1c900da)))))) (q (q (q (q (q (w 0x7c4678cf91602 0x159c07a88c280db 0x1234163823b0776 0x1cc408d857d05ce) (w 0x1b42ee8ac3119e 0x1a414a803b0516 0x1b200fc01f0002 0x290a00fc01f0a86)) (q (w 0x3e43c6406d862a 0x326131802e80ef 0x24ea08dc17f146d 0x52629985131952) (w 0x52e12285331551 0x52c0a6cab7005d 0x50c06e824c829f 0x17ec003824b028a))) (q (q (w 0x52c1cf85150022 0x53c29986190a6e 0x52617381490a22 0x52408dc11b00e1) (w 0x14cc16c41498a66 0x14cc51b414b8846 0x1ac00680e2829f 0x5fe58383cf188e)) (q (w 0x1454289848513ed 0x29144f341878476 0x2eac5a882f70b3a 0x14dc29780110a26) (w 0x5ac5d18d5c83b7 0x76a0b5c01104aa 0xc7c0b5818701c6 0x44297814902fe)))) (q (q (q (w 0x145429b8e0f000e 0x17c4306814b0482 0x27fa071c533029e 0x5ac5d580e3079a) (w 0x904003817f063e 0x53c2f8860d1c1e 0x14bc28a80110a26 0x52c0a485330a6e)) (q (w 0x38e0388011119e 0x1c20a5c00700e1 0x185c522814f8be2 0x383a0b5c0e30a66) (w 0x4ba0c3c5330a6e 0x26dc1ad807311ba 0x2f6469b8a9d1aa2 0x145421683c3003e))) (q (q (w 0xe642b58c1f0a26 0x5ac4f3857d030e 0x8fc106803b0022 0x1c429980e30c32) (w 0x14cc08d412f8a22 0x5fc097831e8237 0x17c40c380070236 0x524071861700e2)) (q (w 0x14cc29780110a2a 0x73c3af40e38a6e 0x74c3c2411b8ec6 0x2b2a08dc11b03ca) (w 0x25e2097c54105aa 0x446a841498022 0x5fe0808b3e82d7 0x61e1ad8c611576))))) (q (q (q (q (w 0x1084038812f1539 0x76e55d83e0825f 0x440388aa71539 0x1cc0c381db06a6) (w 0xfd4288803b02d6 0x144401d817f0022 0x5fe00888cf0022 0x11e402481c702c1)) (q (w 0x10544c685391262 0x318422486e50dbe 0xfd40978a4506b6 0x345c41080730076) (w 0x27fa024c8ad0c3a 0x144c1d1804913ce 0x72417585150022 0x524288816b02fe))) (q (q (w 0x4be03687b48093 0x105449881c7006a 0x208402483df0dca 0x14dc1fa807302fe) (w 0x5ac288803b0292 0xd628a801117b2 0x144c43e801115a1 0x28d201ac0350093)) (q (w 0x1bdc3a781370e86 0xb4c0388295077e 0x25dc5438a4a826f 0x34940888107001e) (w 0x14cc2978a4501c2 0x145409180070a6e 0x3172003c0350292 0x296c08385fd1786)))) (q (q (q (w 0x144c003893b0022 0x1c401a814901c6 0x3c40c0899c800f 0x21843c680730932) (w 0x38609188510ed6 0x25742b385bf0a8d 0x14442898a49013a 0x27601a82330292)) (q (w 0x1dc43bf81370ebd 0x2ecc0ed41118a22 0xc444e80f10a82 0x1c4011862100a2) (w 0x3840a4811100e6 0xfd407180350092 0x1c28980110a22 0x2f2c242800e8223))) (q (q (w 0x8cc04e8a5304d2 0xd6c017826d1146 0x1cc07889cf13b6 0x1dcc3ca849905a6) (w 0x46c088888f1156 0x1444289800701c2 0xd407183f50a2a 0x4428a8bd90092)) (q (w 0x442898574800f 0x444678007084e 0x44288819a806b 0x27606d888e8093) (w 0x227446d8bb31451 0x27654e809d0c42 0x1bc136804f005d 0x22745fe8c610b8a)))))))) (q (q (q (q (q (q (q (w 0x1cfc24b8080809f 0x1fb41ad80b90ada 0x223c45588a110d2 0x253c397804f0c42) (w 0x27438e88e712e6 0x174c2c58541153a 0x1c446789791a6e 0xd421184490a7a)) (q (w 0x38c00384270732 0x44288851307ea 0xd616d811c800f 0x1c2027c9bf00e1) (w 0x177c03840818bc2 0x36e2a080708173 0x1c2070c94900e1 0x17bc03840e38bb2))) (q (q (w 0x4762f980708223 0x1c20b0c44100e1 0xa5c038416b8532 0x606524807082ff) (w 0x1c20c3cb2100e1 0x2b6c038419b9216 0x10e0218070838f 0x1c20e4cb2f00e1)) (q (w 0x2c8c03841db94ca 0x796580807083c3 0x1c20fecb4500e1 0x2e1c0384205967a) (w 0x82e56580708413 0x1c2106cc1900e1 0x58c03842159882 0x88e574807082c7)))) (q (q (q (w 0x1c2112cc7d00e1 0x32bc038422b93ca 0x8c66148070845f 0x1c211ac64d00e1) (w 0x35f4038423794ee 0x9366c48070848f 0x1c2127cde900e1 0x195c0384257925a)) (q (w 0x96e5bb807084b3 0x1c201bc03700e1 0x33e4038425d9496 0x9864e2807084bf) (w 0x1c20abc15700e1 0x265c038426394b6 0x9be1d3807084d7 0x1c204fc09f00e1))) (q (q (w 0x13403841138226 0x11e0238070809b 0x1c2018c03100e1 0x5440384271977a) (w 0x5e00b807082a3 0x3ea00fc01f00e1 0x2caa038cd690596 0x2f540b142758116)) (q (w 0x124c455427d8536 0xffc5594289913e 0xa4604d8830851f 0xa4e11482790f85) (w 0xa5618d8b290ff1 0xa5e17082831691 0x6820f1c1e30341 0xa5440c41cb8396))))) (q (q (q (q (w 0x2fd2143c011050e 0x21c0e082791a52 0x7045cf81648383 0x70c1438039005e) (w 0x206414b87c482cb 0x5943d581e30396 0x1eac0ee81a082cb 0x31420e0c1650f12)) (q (w 0x6820e5c31b0506 0x1e240e5881903d2 0x6820e0c1c102ca 0x1e240e087c503a2) (w 0x7540d0416582ca 0x7060b287670f8a 0x6820e5c2e10f11 0x5943b381cb03ce))) (q (q (w 0x6820e0c1c11392 0x1d9c0e0881903d6 0x371c3fc41a182ca 0x7640ef87891032) (w 0x5943b381a10f56 0x28e20b2cb410386 0x445a041a18482 0x72e06d80b28383)) (q (w 0x20f441c8a6d0f8d 0xab401d87ad1076 0x77e1428ba883b3 0x720f1c39116cd) (w 0x2fec42a401d83d2 0x6a203bc077003a 0x11ac68180e5018e 0x3960478172818f)))) (q (q (q (w 0x3a0b9c721198d 0x236a03fc7fb00fe 0x144c4f441e79abe 0x192c4bc428387e6) (w 0xbc675813d15da 0x9c0048283076e 0xb409280210052 0x111c22e834f1736)) (q (w 0x9ec5e54021819a 0xb40928021005e 0x2e7c0174021819a 0xb406681250042) (w 0x19aa010c51b0a2e 0x36b2013cbd90136 0x21a2014c8670202 0x18bc43440cd8c56))) (q (q (w 0x1bc3588834824b 0xcf419c829d149e 0x105443480cd10e2 0x219c08086790dee) (w 0x10643b6413d8a2e 0x147209ec13d03aa 0x4f40d282838096 0x1884434413d90d6)) (q (w 0x4f4008828590f2 0xa1e3118834827b 0x331c136830302a9 0x20d20aac2cb065a) (w 0xac443c4125824a 0xa5606d88690c42 0xa5e09e851b0f95 0x15e42b180750359)))))) (q (q (q (q (q (w 0x33443880db052e 0x1d609e87cb0a32 0x24bc41a8a4f10d1 0xcf419c829d00de) (w 0x4f64978124819b 0x1db40ea851310d5 0x874066813d0112 0x1bdc20a86b5189e)) (q (w 0x146c3e581011b5a 0x1fcc3b6413d90ce 0x155403983f50ad6 0x25c449283e307ba) (w 0xce40808dad0de6 0x21bc433833f0676 0x188c43c407380ea 0x15ac4978959106a))) (q (q (w 0x155410e806f07ea 0x24941f183dd0aba 0xcec19c86f312e2 0x35443b4297867e) (w 0x11cc28a886b0926 0xa6619c833d052e 0x2ea443c8bbf050d 0x7ac28a886a850f)) (q (w 0xa04426876d065a 0x15ac143826d04fe 0x28b42ae8555043a 0xf7437286df0d86) (w 0x1cc3e5829907ea 0xce4433813d10ca 0x1d4437833f0676 0x219a039c7ff0096)))) (q (q (q (w 0x1f2c050829d0a2e 0x269c03780891856 0xcf419c8a0b0a06 0xa9c30c413d84a2) (w 0xa061288c7f03d7 0x16041a8814f0c2d 0x21dc3c782a70502 0x9fc42682cb0592)) (q (w 0x1ffc1288c7f027a 0x1e3a09ec073058e 0xb2c164887703d6 0x172c13f85ad109a) (w 0x7ae03982c70ba2 0x9fe128827b0a05 0x1574157804b1b59 0xfd41ee86df145a))) (q (q (w 0xce414b827f03d6 0x21bc039833f0676 0x4f443287ff00ea 0x18a039c4f3024a) (w 0x1db2031c33d0672 0x33449781d50112 0x1a4289801f10d6 0x28a42ae8877043a)) (q (w 0x1bdc3798415124a 0x219c28d87cb0052 0x1ffc19f83390a2e 0x1d6039887310de) (w 0x21ac01485150f95 0xce44b9894f11c2 0x219403988730676 0x11a039c04b00ea))))) (q (q (q (q (w 0x23c066c00f02da 0xa43e58275027b 0x1bc1f186df131a 0x21943ff833b125e) (w 0x874025812500ea 0xcfc039871d0aba 0xa6279886f0672 0x494039c0db0edd)) (q (w 0xa601484f30ffe 0x1e3c43b80e902b1 0x263424a84931b5a 0x23841ff86df1336) (w 0x206c19e833b0672 0x9a203ac8670052 0xa5401140e984f6 0x496014881b005a))) (q (q (w 0x156459286950e75 0x1bcc4c989250e8a 0xcfc19c849300c6 0x18e01483450006) (w 0x56619f83390dd5 0x123424a8aad0f1d 0xd1a0eac0291036 0x21dc08881d502b2)) (q (w 0xd0c19c856b00c6 0x1400187eb10da 0x49443788690682 0x7940c540038c66) (w 0x4444fe8543000b 0x137c291406384c2 0x4964ac8a0d07ea 0xc279827b1751)))) (q (q (q (w 0xe008886b10ce 0x21e20acc62f1069 0x1ffc43480030c42 0x25dc19140038096) (w 0x7ae016886483ab 0x12c03a801110d5 0xe34142800310e6 0x206c0f580291036)) (q (w 0x18443481590052 0xa62908dd08007 0x10541968213035d 0x26c42a40758d86) (w 0x8fc0cd41599176 0x2ae40c3419b833a 0xed400684470022 0x88c1a8836706d6))) (q (q (w 0x66c06d83c7009a 0x76c12d826a801b 0x2b22026c0db001a 0xf1c11181610a26) (w 0x36c006834d0336 0x15e459881c8801b 0x16dc026800d01b6 0x4406d83c7009e)) (q (w 0x13623e8bec801b 0x13e1b383af06a1 0x61c288860b0415 0x66c06d804d0172) (w 0x36c55c404d8022 0x822026c04d02c3 0xd2c02681870b76 0x66c06d804f0e6a))))))) (q (q (q (q (q (q (w 0x340f0805d0022 0xd3c2898734809f 0x82a027c0db009e 0x144c1a6804b0af2) (w 0x1654008834f03fa 0x2fb202ec00d009e 0x66c02681870096 0x2e8a026c05d0022)) (q (w 0x2cdc1c981fd0472 0x440cd80db0696 0x174006804f0b2a 0x34289804c801b) (w 0x5c2026c8cf001b 0x8a4074404f849e 0x25dc330820c80bb 0x5c6059802e81d3))) (q (q (w 0x7c0348113005d 0x239c69a81a8830f 0x64c0208705086a 0x34c428a835b113e) (w 0x66e025888f0fa2 0xd6c23b81770ded 0x33a20bbc48d111e 0xa820cec6ad028e)) (q (w 0x24c415b8c4f008a 0xc20a86b5157a 0x2fc098832a808b 0x1ba42ab843f0b7a) (w 0x35e44d4853d10a6 0x3544276863b0352 0x149421a87b5080a 0x11d45bc85290a1a)))) (q (q (q (w 0x11437b870f0e3e 0x227c0ce835906c2 0x66c68b81770732 0x16e4025888f1142) (w 0x87403482eb003e 0x18642468215115a 0x8ec0c38821047e 0x2f840b840458006)) (q (w 0x1a42dc88a3008a 0x8fc30a8215003e 0x72c01740458476 0x8fc11d8215008a) (w 0x11600f80690b72 0x29205fc57d0359 0xbec42987730606 0x994071827704f2))) (q (q (w 0x227c01782510166 0x5da052c8ad0b72 0xe6426187d1034e 0x85430a80a50a2a) (w 0x1a42dc804b030e 0x7c02280bf1146 0x4c65d6802e814b 0x7c09880a50c31)) (q (w 0x7c02280ab00d2 0x15bc069404580d2 0x2da052c583000e 0x22b4183830b061e) (w 0x18c54f81290566 0x1b6436186750d6a 0x3d429483530e1e 0x1e5408784950d12))))) (q (q (q (q (w 0x1c1e6889f1192 0x3542e6882107ea 0x214c402827b156e 0x11445382a90b06) (w 0x12c44788a10fda 0x32a425e841e808b 0x227c1548b611c02 0xf3c2144063800e)) (q (w 0x21c13c8039014e 0x307c6ff8e010a36 0x227c0e182e71b8e 0x1f42031c063000e) (w 0x2d840e7889f0a2a 0x2bca055c8530f2a 0x130c30c853b0b0e 0x2de17385150296))) (q (q (w 0x9e401c80870159 0x2dc44f8dff1c02 0x70c70980ab00c6 0xba022c02f008a) (w 0x1f22031c1c31c26 0x46c3c6876b039a 0x94032809681ab 0x161c1d080ad015e)) (q (w 0x53c27f8af3007a 0x1c28a8a370a76 0x53c26440258a26 0x8ec0568615183e) (w 0x21c5b28269047a 0x12c2c8896f04f2 0x26d400f40658386 0x2c1c11e831f012f)))) (q (q (q (w 0x9e45188067015e 0x52c29684b901aa 0x19428a8011000e 0x19601780630386) (w 0x8945f3825700f5 0xe84057837d032e 0x2bcc5cf803d0b0e 0x14ec0d080d509fe)) (q (w 0x145400385130296 0x28dc0a781c30096 0x2d942048268807b 0x16444b78279010e) (w 0x18c0178065007a 0x32403f8094807b 0x294c1348bcb1712 0x1c05b4063805e))) (q (q (w 0x5140a180c100c6 0x26b430c824b048a 0xb9c0e1804b1c1e 0x10440564063807a) (w 0x28413c80390112 0x19601781c30506 0x2b405383cf054d 0xbc0328039010e)) (q (w 0x18c25e84c30386 0x6fc6c94067807a 0x1fe01781c31712 0x2e0c007825304f9) (w 0x9a450a8105044e 0xf4c0cc40958096 0x25c050c31f0572 0x374125823d042a)))))) (q (q (q (q (q (w 0x2545c481bd00fe 0x19c0768351156e 0x384c03284c505ce 0x12f426181c3005e) (w 0x3a033c03d00c6 0x89413a837501de 0x3b403f8105003e 0x19c11c82790486)) (q (w 0xbc70980650a36 0x18c25e84c50986 0x12c0e1803d05ce 0x3bc0668068807b) (w 0xd8c30c84c506ea 0x12c11c8243048a 0xbc112851b05ce 0x19609e8a0a80c7))) (q (q (w 0x21c0f880951761 0x19403440678072 0x7c017806304ea 0x7c350806880c7) (w 0x7540234065805e 0x22ea03fc069180e 0x12342f386410a4a 0x2f4c2d187590e0a)) (q (w 0x26dc34188e9135a 0xc8427580d9136a 0x9c01d81f90606 0x1fc091839f0662) (w 0x7c173803d008a 0x12c046809100de 0x18c141806507de 0x26d40344065805e)))) (q (q (q (w 0x7c1738065049a 0x75417d4065805e 0x24404680e3008e 0x1a435082510166) (w 0x9dc12280370c2a 0xa0c00f806504f6 0x18e173802f00c6 0x30cc0a581fb016d)) (q (w 0x1c2618619048a 0x18e17380630a2a 0xb7411686c50acd 0x2b946db40658afa) (w 0x91430c848d0c42 0x18c01e80450482 0x3402585130022 0x9203fc515003e))) (q (q (w 0x35441f181ff01fe 0x11e40d9848d09ae 0x1a1c4c6897108ee 0x2940c78d370d0a) (w 0x22744468bb301e2 0x18840288bd9153a 0x18c01e804500d2 0x3402585130022)) (q (w 0x1fc28a814b003e 0xc844d689b4804b 0x384c60a82010a6a 0xbc171801104ee) (w 0x22ea012c01f004a 0x1fe31080510206 0xc540dc819f0505 0x384c60a80690d42))))) (q (q (q (q (w 0x7c0128063005e 0x91c35c8214811b 0x10ac149802e812f 0x202442f83e90a3a) (w 0x159c0f184c908c2 0x924088803f17ee 0x18c01280970476 0x79412f40978096)) (q (w 0x25c2a140a58096 0x10a04bc03f014a 0x29342c9834d172e 0xfc22c80a5012e) (w 0x9341328042814f 0x11645268593014e 0x25c01b80a5069a 0x2eb40344037807e))) (q (q (w 0xe6c10a8043805e 0xfc04b80370992 0xde01280630096 0x7a002c04b0009) (w 0xe44283403f8086 0x15f430a814f0992 0x25e31080448087 0x9401f804b0085)) (q (w 0x338469b404380c6 0x57c3448d5107fe 0x1f8428d888d1766 0x3d402188c70206) (w 0x25c45d87a510c6 0x12c01d803f167e 0x94031803d008a 0xf62468037011a)))) (q (q (q (w 0xfe02084d7051d 0xe3411580eb0a85 0x32c11040418062 0x27c28d80a9057e) (w 0x12c0328d3f045a 0x2c34161404385ba 0x18c16e817f0242 0x9414180a90096)) (q (w 0xf416e8627007a 0x71c025804080cb 0x10c03282dd00d2 0xf4025806317ee) (w 0x9140a6403d804a 0x10601e82dd0c32 0x10e06983cd1085 0x8ec34480bf1765))) (q (q (w 0x18641fa840f0b6a 0x53c2c180d30086 0x2eca021c843146e 0x23541ff868902c2) (w 0x2f6428d888d0086 0x218c418801f00fe 0x12c01d88bb0f4a 0x23401b803d0082)) (q (w 0x18840228063004a 0x2d942b3401f808a 0x24c423b806f06a6 0x1c3c38284151326) (w 0x2b1201bc1010452 0xf600184e309c2 0x157410e813d125d 0x2ecc36586f3124a))))))))) (q (q (q (q (q (q (q (q (w 0x1f84017851b04ea 0x25e4456889d0206 0x1d2020c8c7119e 0x157c43182c9039e) (w 0x15743e08d51043a 0x1054492850f0306 0x25e445686f70de6 0x54c00f88da8087)) (q (w 0x231c07a80610086 0x1f8440a8bb3111a 0x10445d85150a26 0x2274467853d01b6) (w 0x75c35040418096 0x10440a80439772 0x202020c8cf12f2 0x406d81ad192a))) (q (q (w 0xacc15a828b043a 0x1a82031c6af11fa 0x3ec00f8d5300a6 0x18428c803b0926) (w 0x5c1148b8e80a7 0x14542a6401781b6 0x1c4c1dc872c80cb 0x162c29e82170e6a)) (q (w 0xe41d6407f8006 0x7c428d85990e6a 0x192c0f34039810e 0x285c31085e715de) (w 0x28a447387450c0a 0x23645888b911de 0x146404681691b4d 0x26dc50b40978a2a)))) (q (q (q (w 0x22c41ad8097076a 0x1fc01c80db04ea 0x22e401d88af0a36 0xe628c85150b4e) (w 0xd6c13681091b4d 0x164c45882671622 0x22e428c853d01b6 0x1fe2d180870a2a)) (q (w 0x1fc04bc043142d 0xec28a80650072 0x25c03240398a32 0x94450b407f8a2a) (w 0x28bc6d340978a2a 0x14645d583b5011a 0x1672046c51b0a2a 0x22c41ad808d012e))) (q (q (w 0x9cc084408d8a2a 0x18840f385ab1b4e 0x22c41ad808d0b46 0x1fc29e80db04ea) (w 0x269403280390eea 0x14c42a801f1172 0x18428c803b0a2a 0x146c5684039805e)) (q (w 0x146c445851b14ba 0x123401c887f0926 0x146401d85150a36 0x22ac03080448073) (w 0xec01c889f0926 0x14a201cc5150a32 0x1c8c4984045892a 0x19648e860680a7))))) (q (q (q (q (w 0x378203fc23304e1 0xf2046cd370136 0x181c2928189054a 0x23a41c088fd0e0a) (w 0x1ab402f81b70d0a 0xf204bc101157a 0x14940c482a5070e 0x23f438286070c12)) (q (w 0x17c33d868511d2 0xc00c409f8356 0x29600184f68033 0x52053c00306f5) (w 0xc03c40158006 0x1e6074825c8007 0x812054c6b50145 0x69410840ad82da))) (q (q (w 0x2ce28a814a815f 0x8c205bc061003d 0x47c2a140bf8096 0x32e02582348183) (w 0x351a04ec3d90139 0x195413140cd8a26 0x4402640d381d6 0x4141298218809b)) (q (w 0x35613d8a1504d2 0x36601781170ff5 0xa074cddd142d 0x26c4674003843e) (w 0x25ac02240eb927e 0x28c0fb40ed87ea 0x196438785e70d6a 0x7c2d340a38a4a)))) (q (q (q (w 0x12407fc04b00c2 0x41424c8ccc820b 0x20c2082c0ff0022 0x42600886210082) (w 0x18407f80250209 0x9607f801100a2 0x6d2052c3bd0149 0x35e21d80d709be)) (q (w 0x55456780ed0d81 0xc6412c40ed8b56 0x416016828281ff 0x414087c0d30045) (w 0x4460258c63071a 0x622004c009017d 0xb4c6eb40b5816a 0x3a05fc0fb0246))) (q (q (w 0x1954042802f00fe 0x146c01180db0012 0x642698ab28013 0x2b3c29e801987ea) (w 0x32946f085ab0562 0x20fc0048dc106b6 0x8c3178d850fce 0x48c05f8dd70a36)) (q (w 0x9408280fb0222 0xfd400a8a8280ff 0x32946f085ab159e 0x8c0048dc106b6) (w 0x21f4429883b05a6 0x444091807f0fda 0x184082851b01f6 0x43a004c979004a)))))) (q (q (q (q (q (w 0xe340694015871a 0x41400a80088047 0x1c3c3618c6a8013 0x104c50c80450606) (w 0xb4c2d58acf07ea 0xbbc0be816e802b 0x113420a8a71035e 0x181c02a8b8d0e9e)) (q (w 0x4c21a82370bce 0x1962009c0f105a6 0xb4c31a8ad90c6e 0x4dc01187d280ab) (w 0x22e40258891142e 0x1534004812310aa 0x21c67a40098012 0x48c2c8896f005e))) (q (q (w 0x82c1a6818a80ff 0x21628d804b01b6 0x4a004c07f0011 0x940258ac10206) (w 0x5740ad80028027 0x2e9455e893113ea 0x1fb441d84e50ada 0x19ac0768103114e)) (q (w 0x4c16789791ad2 0x3ec030828307b2 0x24025803b15c2 0x18c3834003804a) (w 0x378407381931b82 0x25e46b480ed01ea 0x3ec001851b1b0a 0x2401d802515c2)))) (q (q (q (w 0xbc44c440038096 0x1a141a98abd0d96 0x3d406d80631c12 0x28fc3a24013859a) (w 0x15b46f0407f8e9e 0x18242b581df017f 0x20ec00982cf00fe 0x9402580270206)) (q (w 0x4e16680f512f2 0x370403fc0db16b1 0x3d4365813906a6 0xfdc05340d3859a) (w 0x280422a828d0baa 0xacc02285251a22 0x1ad438287450252 0x1bdc4c981bb0cea))) (q (q (w 0x146c6c2849101a6 0x18cc07a82cd0026 0x3ec6eb89791ad2 0xec03080250006) (w 0xe49f804b0012 0x28c382843503e9 0xfac5b240138a4a 0xf2022ccb31752)) (q (w 0x344451a82ab0712 0x4a409585250312 0x264c33a87050e8a 0x3d43658a830dee) (w 0x22ac08187de807b 0x208408187c48147 0x22413c8a0a814f 0xba044c3b1005e))))) (q (q (q (q (w 0x229c27280e780a6 0xd4c03f80890206 0x1040dd80150d96 0xb440518055014e) (w 0xec03080250506 0x2b8400182eb0096 0x10c01740158012 0xfc1fa80f68113)) (q (w 0x36c462835b0d12 0x222c31088db0112 0x12c01d88ab105e 0x16ac00c8ace81db) (w 0x209c1ad8ca51056 0x20c4044853d01b6 0x1543f28825103a 0xba00cc04b0076))) (q (q (w 0x179c36180cb093e 0x2b6432c870f0606 0x1043a884cf14be 0x15417580190376) (w 0x66012804b0076 0x4e41a9807f1145 0x208407a81bb0d96 0x3b402a801910fa)) (q (w 0x18401280150a36 0xc175804b0076 0x1bd200ac00915c2 0x4c26f828b0cda) (w 0x233c561800101ea 0x12c01d80251aa6 0x5600a800915c2 0x663e4809b17b1)))) (q (q (q (w 0x10d40fb85e71401 0x1a1433980e111fa 0x454029806f0122 0xbc025803b00b6) (w 0x29c00c810310a6 0x9414182d10146 0xc02580090076 0x26c46d4055802a)) (q (w 0x1be45588610c42 0x2eca044c2911031 0xd4c03f8de50136 0x22407a82cd007a) (w 0xf6025803b0c42 0xd4c14589890d95 0x3d406d807f0412 0x13d429240a3859a))) (q (q (w 0x35440468705026a 0x4e40af8ca51326 0x26c45680a31146 0x208442980f5059a) (w 0x15428d803d10fa 0xc00a806f00c2 0x12c01280090076 0x15604d863c807b)) (q (w 0x2dc427581ef00d9 0x3d4166801300aa 0x40c31080190112 0xec001801500de) (w 0xf402580250012 0xc07588528007 0x28ea001c015007a 0x2af44c586850aa6))))))) (q (q (q (q (q (q (w 0xd6c43f851b0fa6 0xd4c26c807f1162 0x18840dd815308ea 0xb3444f854d0c5e) (w 0xc45c882301ea 0x2401d8061004a 0x1b407d40038096 0x7740e187bf10c2)) (q (w 0x3702009c00303d2 0x15ac0428125017e 0x1d1450086090bce 0x361406989930e0a) (w 0xb3433589790a36 0x660138590802b 0x358c42985e90175 0x1c1c36f809b06a6))) (q (q (w 0x18c051807f0562 0x146c00a81e901b6 0x4c07a82cd0032 0x94004803b02ca) (w 0xf6025800303a2 0x1b2c09680a90ded 0x3d404d8de500ee 0x4bc055405583d2)) (q (w 0x5940e180410c42 0x10600181dd0012 0x26c02a803d109d 0x5400c851b0082) (w 0x5940128013059a 0x74402580090076 0x18f2004c00303d2 0x7a4004801381d6)))) (q (q (q (w 0xf4c0c840098006 0x32c23480e3024e 0x59c28d818d015a 0x742c8897b025a) (w 0x188445d81590136 0x227c0e18a170c5e 0x242a680030012 0x2608488208007)) (q (w 0x14540a4813717b1 0x24008812316e2 0xc0248011199a 0x39c4c781528013) (w 0x2f6454e887d06b6 0x145400881490212 0x3466682ad0a26 0xc00880490012))) (q (q (w 0x218c0e787e08013 0x2409180ab0c42 0x3600180110a2a 0x1ed200ac1090155) (w 0x25e46d281c50c5a 0x1454008810917b2 0xc004800d002a 0xe0018011119e)) (q (w 0x1e2c18c80590051 0x10540d588f5028e 0x35c5588ae10dee 0x1e0c02587930f46) (w 0x26001802514de 0x192006c05901fd 0xa2c06582b30bce 0x27c0a3896705fe))))) (q (q (q (q (w 0xc64006878913da 0x1e64004862f0f16 0x29bc3c1878d0f46 0x14400180250f2a) (w 0xb416840098006 0x1e5c07c851d0012 0xc3c2878d0096 0x2400880508013)) (q (w 0x1b0c06f40098006 0x359a006c02f0f16 0x5600180090046 0xc6b38073005d) (w 0x1b041fa87328033 0x1e7c2d58155159e 0x643cd835b007e 0x12c3c987a3004a))) (q (q (w 0x1e3428a80f90f2e 0x243ca851b0f22 0x544f680030f12 0x2d4006870e8033) (w 0x27b400c87a50312 0x1e5c07c8795002a 0x943c680090a2a 0x26c6b340098006)) (q (w 0xc02880030012 0x18400f80030776 0x1d410e82b48007 0x3613d81848013) (w 0x371a00acdc70005 0x212200cc0030386 0xa00ec81703b2 0xbb43ea4023806a)))) (q (q (q (w 0x35a40db810103b2 0x2bc07d802d00e2 0xa0c0258c6302a2 0x2635a8008804b) (w 0xa602e83f11395 0x14a41c0801b0179 0x25ac23b8b73056a 0x2c4278815d02ea)) (q (w 0x5cc3ea86bb0d82 0x6e16583070232 0x1c3c5b984d10fb9 0x40404b80090dee) (w 0x20fc42484b71b8a 0x18441e88171066 0xb60258c63005e 0x34117811d081d))) (q (q (w 0x3613d804500f6 0xb6082862f0059 0x1f741c0844d0149 0x1c3c23b8b730a52) (w 0xb2c00d80090dee 0x345c41d88ab0512 0x1fb4450889f1042 0x318c017802d10a6)) (q (w 0x41401281790096 0x6e33580e900d2 0x961418029005d 0x27ea00cc019005d) (w 0xbc642800d05c2 0x6c09182830006 0x1dcc1018014801b 0xa24453805f0816)))))) (q (q (q (q (q (w 0xc017862f1a2e 0x2bc006801918c6 0x12c00d8123003a 0xc0178c85142e) (w 0x1a400d80270036 0x24fc0258016801b 0x56006851b005e 0x16ac18e827b0361)) (q (w 0x5e0178979127e 0x4fc11e880b1675 0x6fc00780dd0276 0x129404a808f0116) (w 0xbc025802304f6 0x66001800d03da 0x3740cc80a100d5 0x22c0de8087001e))) (q (q (w 0x7b406a831f011e 0x119c15c401b8006 0x17f414d80cf018a 0x150c011822f0412) (w 0x5c0f680190036 0x540068003005e 0x182448f8a28802f 0x3784038856d06b6)) (q (w 0x375c07d8d851b82 0xbc0868c368033 0x19a00dc00d0006 0x241c13a8da304f2) (w 0x3ec49f8dc11bc2 0x179c001802f1bae 0xe400c853d045e 0x3428d8015002e)))) (q (q (q (w 0x285c00d804b18c6 0x5e0f98dc6802b 0x34001802f002a 0x41c3a9400d80d2) (w 0x16440081811bde 0x65200ac0030466 0x66017804b0192 0x354c24980370345)) (q (w 0x645f48a671586 0x1cc025803b0452 0xbc0068283002a 0x187a00dc083004a) (w 0x233a00ec37102f6 0x76039801d04de 0x3401782830036 0x12c40478c8a8037))) (q (q (w 0x12c02e827b1396 0x8e00d851b005e 0x38c07282f31769 0x36c467800101c2) (w 0x8c20b82290266 0x146c006802f0096 0x6030801f0036 0x12c01881130a85)) (q (w 0x34432281f68037 0x11c07089b70646 0x2441f78093001e 0x16c2a182510d42) (w 0x28bc32282088047 0x8140ed8081081e 0x9ec30f800f02d6 0x10cc610402580b6))))) (q (q (q (q (w 0x288c0f284c7076e 0x8405c80c7028a 0xcc120820f0436 0x3c30f8091173e) (w 0x3402182830096 0x9402b8003005e 0x16c0118043009e 0x4006802f0506)) (q (w 0x150c09e86a08043 0x3420b800e804b 0x15a013c021005e 0x8420b80250086) (w 0xb6017800d0002 0x37bc07780fd06e9 0x42c04782270066 0x940168163004e))) (q (q (w 0x12c010851b082e 0x40068003005e 0x11a010c061003e 0x1a84048802792ee) (w 0x243a7402d8a86 0x40424982cb1232 0x299c56180131aa6 0x2ed42f38be91aaa)) (q (w 0xbcc467804b0076 0x187c048827b142a 0x12c0b180d9001e 0x16c0168043003e) (w 0x401082830036 0x260178061001a 0x4e0b5826f0411 0x16c01680090016)))) (q (q (q (w 0x840308283003e 0x26017800d0002 0x3a005cc670005 0x7c012800b0026) (w 0x240f68167082e 0xbc03080010042 0x1dd2000c00d0006 0x6445a832d04e6)) (q (w 0x7c1148029134a 0x33452a88e90d76 0x215402588910f6e 0x5441187d3113e) (w 0xbc00680610506 0x34017801d0002 0x10c2a640098506 0x3401780230017))) (q (q (w 0x4e00080090506 0x4c02d802d0015 0x3401782830012 0x1cc2a640098002) (w 0x4e000800d005e 0x105c00080250015 0x24017800d0026 0xbc61680ea8003)) (q (w 0xa004c00d0002 0xac0a0400b94ae 0x344061823d03ee 0x150c57389b51812) (w 0x187c00780e10412 0x16c00f82e104ee 0x26c03082830012 0xbc00680010016)))))))) (q (q (q (w 0xbc00080170006 0x260a480018006 0x1c2a005c04d0001 0x1e42a1825505b6) (w 0xc0258031071a 0x1c13d80c0801b 0x27469b400f8002 0x1a14516800f0732)) (q (w 0x233c02180530a7a 0x704025803b0022 0x2400080b3001a 0xbc030801f0016) (w 0xc1038dc6801b 0x34001c02f0002 0x36000851501e6 0x4427d85fd02ad))) (q (q (w 0xac002400f8002 0x218a002c00f0a76 0x2646a8862103a6 0x3400085150022) (w 0x2e7c03e8026801f 0x4059800f0d42 0x150c00240098012 0x70c00880070012)) (q (w 0x2c00080b3001a 0x445ec80b7005e 0x180010a2a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h23 h59 h61 h84 h95 h97 h109 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2088310 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4022 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z819,Z2020,Z3091⟩,⟨⟨Z331,Z4106,Z331,Z331⟩,Z1218,(R u111 Z2201 111),Z3460⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),Z2371,Z3745⟩,⟨Z695,(R u34 Z1800 34),Z2690,Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4040 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z938 u20 20) u23 23),Z2054,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z392,(R Z4125 u109 109),Z392,Z392⟩,(R u18 Z1290 18),Z2241,Z3546⟩,⟨Z560,(R (R Z1551 u86 86) u90 90),Z2448,Z3794⟩,⟨Z722,Z1850,(R (R Z2752 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4059,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u84 (R u82 Z1007 82) 84),Z2093,(R Z3203 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1390 u95 95) u123 123),Z2267,Z3618⟩,⟨Z615,(R u34 Z1714 34),Z2525,Z3849⟩,⟨(R Z771 u95 95),(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨Z249,Z4077,Z249,Z249⟩,Z1167,(R u98 Z2154 98),Z3327⟩,⟨Z498,(R u84 Z1437 84),Z2330,Z3684⟩,⟨Z643,Z1766,Z2636,Z3896⟩,⟨Z792,(R (R Z1983 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4026 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,Z2028,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z336,Z4111,Z336,Z336⟩,Z1228,(R u111 Z2214 111),Z3465⟩,⟨Z542,Z1512,(R Z2377 u109 109),Z3761⟩,⟨Z703,(R u34 Z1812 34),(R Z2694 u114 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z950 84),Z2058,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z401,(R Z4130 u109 109),Z401,Z401⟩,(R u18 Z1306 18),Z2252,Z3560⟩,⟨Z588,(R (R Z1629 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3816⟩,⟨(R Z746 u47 47),Z1866,Z2778,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u84 (R u82 Z1011 82) 84),Z2117,Z3223⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1400,Z2271,Z3633⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z780,(R u98 Z1938 98),Z2901,Z3966⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R Z4083 u109 109),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3337⟩,⟨Z512,(R Z1443 u90 90),Z2338,Z3697⟩,⟨Z650,Z1779,(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨Z796,(R u111 Z1989 111),Z2977,Z3987⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4031 u23 23),Z88,Z88⟩,Z828,Z2041,Z3117⟩,⟨⟨Z345,Z4115,Z345,Z345⟩,Z1260,Z2228,Z3491⟩,⟨Z546,Z1516,(R u127 (R u111 Z2414 111) 127),Z3765⟩,⟨Z713,(R u98 Z1827 98),Z2732,Z3928⟩⟩,⟨⟨⟨Z172,Z4049,Z172,Z172⟩,Z960,Z2062,(R u61 Z3149 61)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R (R Z1363 u31 31) u59 59),Z2256,Z3577⟩,⟨Z595,(R (R Z1654 u95 95) u128 128),(R u111 Z2465 111),Z3828⟩,⟨(R (R Z750 u31 31) u47 47),Z1888,Z2793,Z3949⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4068,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1064,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1410,Z2283,Z3644⟩,⟨Z624,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2594,Z3866⟩,⟨Z784,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z302,Z4093,Z302,Z302⟩,Z1198,Z2172,Z3432⟩,⟨Z519,(R u61 Z1466 61),Z2343,Z3719⟩,⟨(R Z666 u109 109),Z1791,Z2655,Z3907⟩,⟨Z808,(R u111 Z2002 111),Z2994,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z894 18),Z2047,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,Z1280,Z2233,Z3498⟩,⟨Z554,Z1536,(R u127 (R u111 Z2427 111) 127),Z3787⟩,⟨Z718,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4054,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 (R u82 Z997 82) 84),Z2068,(R u61 Z3185 61)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1370,Z2261,Z3613⟩,⟨Z607,(R u34 (R u1 Z1663 1) 34),Z2476,Z3832⟩,⟨(R u111 Z759 111),Z1905,Z2859,Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4073,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1072 u81 81) u86 86),(R u98 Z2145 98),Z3321⟩,⟨⟨Z460,Z4166,Z460,Z460⟩,Z1427,(R u61 Z2295 61),Z3661⟩,⟨Z628,Z1754,(R Z2618 u59 59),Z3874⟩,⟨Z788,Z1958,Z2947,Z3976⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4101,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u84 Z1214 84),(R (R Z2196 u47 47) u59 59),Z3449⟩,⟨Z525,Z1490,Z2367,Z3726⟩,⟨Z671,(R Z1795 u97 97),(R u84 Z2680 84),Z3913⟩,⟨Z815,Z2014,(R (R Z3015 u90 90) u114 114),(R Z4017 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4023 u23 23),(R u1 Z11 1),(R u1 Z11 1)⟩,Z820,Z2021,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z332,Z4108,Z332,Z332⟩,(R u84 Z1225 84),(R u111 Z2203 111),Z3462⟩,⟨Z532,Z1500,Z2374,Z3756⟩,⟨Z698,(R u34 Z1801 34),(R u84 Z2691 84),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z940 u20 20) u23 23),Z2055,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z393,(R Z4127 u109 109),Z393,Z393⟩,(R u18 Z1293 18),Z2242,Z3547⟩,⟨Z562,(R (R Z1552 u86 86) u90 90),(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z723,Z1852,Z2753,Z3938⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,(R u84 (R u82 Z1008 82) 84),Z2100,Z3220⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1392 u95 95) u123 123),Z2268,Z3619⟩,⟨Z616,(R u34 Z1715 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3854⟩,⟨Z777,(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z261,Z4078,Z261,Z261⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3328⟩,⟨(R (R Z509 u66 66) u90 90),(R u84 Z1438 84),Z2331,Z3686⟩,⟨Z645,Z1769,(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z793,(R (R Z1984 u47 47) u55 55),(R (R Z2961 u123 123) u125 125),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z825,Z2031,Z3111⟩,⟨⟨Z340,Z4112,Z340,Z340⟩,Z1235,(R Z2220 u123 123),Z3467⟩,⟨Z543,Z1513,(R Z2378 u109 109),Z3762⟩,⟨Z705,(R u34 Z1813 34),Z2700,Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z951 84),Z2059,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z402,(R Z4131 u109 109),Z402,Z402⟩,(R u18 Z1308 18),Z2253,Z3561⟩,⟨Z590,(R (R Z1630 u31 31) u64 64),(R Z2461 u64 64),Z3817⟩,⟨(R (R Z747 u31 31) u47 47),Z1867,Z2781,Z3944⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 (R u82 Z1012 82) 84),(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1401,Z2273,Z3635⟩,⟨Z620,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨Z781,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z3967⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4085,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3339⟩,⟨Z513,Z1447,Z2339,Z3701⟩,⟨Z652,Z1780,Z2647,Z3903⟩,⟨Z797,(R u111 Z1993 111),Z2978,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4032 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z833 1) 18),Z2043,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z346,Z4118,Z346,Z346⟩,Z1273,Z2229,Z3493⟩,⟨Z547,Z1525,(R u127 (R u111 Z2416 111) 127),Z3773⟩,⟨Z715,(R u98 Z1828 98),Z2733,Z3929⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4050,(R u84 Z175 84),(R u84 Z175 84)⟩,Z961,Z2063,Z3177⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1364 u31 31) u59 59),Z2257,Z3578⟩,⟨Z597,(R (R Z1655 u95 95) u128 128),(R u111 Z2466 111),Z3829⟩,⟨Z752,Z1894,(R (R Z2802 u86 86) u114 114),Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4069 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1065,(R u34 Z2134 34),Z3317⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1413,(R u61 Z2284 61),Z3649⟩,⟨Z625,Z1746,Z2604,Z3868⟩,⟨Z785,(R u98 Z1949 98),Z2912,Z3972⟩⟩,⟨⟨⟨Z309,Z4095,Z309,Z309⟩,Z1202,(R (R Z2191 u47 47) u59 59),Z3437⟩,⟨Z521,Z1478,Z2344,Z3721⟩,⟨(R Z667 u109 109),Z1792,(R Z2670 u20 20),(R Z3908 u109 109)⟩,⟨Z809,(R Z2007 u119 119),Z2997,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u18 (R Z900 u2 2) 18) u20 20),Z2051,(R Z3123 u128 128)⟩,⟨⟨Z358,Z4122,Z358,Z358⟩,(R (R Z1282 u81 81) u90 90),Z2235,Z3500⟩,⟨Z555,Z1542,(R u127 (R u111 Z2428 111) 127),Z3789⟩,⟨Z719,(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨Z185,(R Z4055 u109 109),Z185,Z185⟩,(R u84 (R u82 Z998 82) 84),Z2076,(R u61 Z3187 61)⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1375,Z2262,Z3614⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R Z2487 u128 128),Z3842⟩,⟨(R u111 Z763 111),(R u34 Z1911 34),Z2875,Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4074,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1074 u81 81) u86 86),(R u98 Z2148 98),Z3323⟩,⟨⟨Z471,Z4167,Z471,Z471⟩,(R u84 Z1428 84),(R u61 Z2296 61),Z3670⟩,⟨Z630,Z1763,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z789,Z1971,Z2948,Z3977⟩⟩,⟨⟨⟨Z328,Z4103,Z328,Z328⟩,(R u84 Z1215 84),(R u111 Z2197 111),Z3451⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),Z2368,Z3729⟩,⟨Z677,(R Z1796 u97 97),Z2681,Z3914⟩,⟨Z816,Z2016,(R (R Z3016 u90 90) u114 114),(R Z4018 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4024 u23 23) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,Z821,Z2025,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z333,Z4109,Z333,Z333⟩,(R u84 Z1226 84),(R u111 Z2207 111),Z3463⟩,⟨Z539,Z1503,Z2375,Z3758⟩,⟨Z700,(R u34 Z1810 34),(R u84 Z2692 84),Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z948 84),Z2056,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z398,(R Z4128 u109 109),Z398,Z398⟩,(R u18 Z1297 18),Z2247,Z3553⟩,⟨Z564,Z1606,(R (R Z2458 u47 47) u64 64),Z3810⟩,⟨Z724,Z1854,Z2767,Z3939⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4061,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u84 (R u82 Z1009 82) 84),Z2106,Z3221⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1393 u95 95) u123 123),Z2269,Z3620⟩,⟨Z617,(R u34 Z1716 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3858⟩,⟨Z778,(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨Z275,Z4079,Z275,Z275⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3333⟩,⟨(R (R Z510 u66 66) u90 90),Z1439,Z2332,Z3688⟩,⟨Z646,Z1770,(R (R Z2642 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨Z794,(R u111 Z1986 111),(R (R Z2964 u123 123) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4029 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,Z826,Z2033,Z3112⟩,⟨⟨Z342,Z4113,Z342,Z342⟩,Z1247,Z2223,Z3488⟩,⟨Z544,Z1514,(R Z2379 u109 109),Z3763⟩,⟨Z706,Z1824,(R u61 Z2705 61),Z3925⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R u84 Z952 84),Z2060,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z404,(R Z4132 u109 109),Z404,Z404⟩,Z1341,Z2254,Z3572⟩,⟨Z593,(R (R Z1631 u31 31) u64 64),(R u111 Z2462 111),Z3823⟩,⟨(R (R Z748 u31 31) u47 47),Z1877,Z2782,Z3945⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4065,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u84 Z1021 84),(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,Z2275,Z3639⟩,⟨Z621,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨Z782,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),Z3969⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4087,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1182,Z2166,Z3341⟩,⟨Z517,(R u61 Z1454 61),Z2341,Z3706⟩,⟨Z656,Z1781,Z2652,Z3904⟩,⟨Z804,(R u111 Z1995 111),Z2990,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4033 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z838 1) 18),Z2044,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z348,Z4119,Z348,Z348⟩,Z1274,Z2230,Z3495⟩,⟨Z548,Z1529,(R u127 (R u111 Z2418 111) 127),Z3774⟩,⟨Z716,(R u98 Z1829 98),Z2736,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z176,Z4051,Z176,Z176⟩,Z962,Z2064,(R u61 Z3183 61)⟩,⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1366 u31 31) u59 59),Z2258,Z3579⟩,⟨Z600,(R (R Z1656 u95 95) u128 128),(R u111 Z2468 111),Z3830⟩,⟨(R u111 Z754 111),(R (R Z1900 u97 97) u109 109),(R (R Z2804 u86 86) u114 114),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4070,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,(R u34 Z2135 34),Z3318⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,(R u84 Z1425 84),(R u61 Z2286 61),Z3652⟩,⟨Z626,Z1751,(R (R Z2615 u55 55) u59 59),Z3869⟩,⟨Z786,(R u98 Z1950 98),(R u61 Z2919 61),Z3973⟩⟩,⟨⟨⟨Z315,Z4097,Z315,Z315⟩,(R (R Z1205 u20 20) u23 23),(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨Z522,Z1479,Z2345,Z3722⟩,⟨(R Z668 u109 109),(R Z1793 u97 97),Z2678,Z3909⟩,⟨Z811,Z2011,Z3003,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,Z917,Z2052,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,(R (R Z1285 u81 81) u90 90),Z2236,Z3505⟩,⟨Z558,(R (R Z1547 u86 86) u90 90),(R u111 (R Z2430 u109 109) 111),Z3791⟩,⟨Z720,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4056,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 (R u82 Z999 82) 84),Z2077,Z3194⟩,⟨⟨(R u1 Z424 1),Z4143,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1381,Z2265,Z3616⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z2488,Z3847⟩,⟨(R u111 Z765 111),(R u34 Z1916 34),Z2878,Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4075,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R u98 Z2151 98),Z3324⟩,⟨Z486,(R u84 Z1429 84),(R Z2298 u47 47),Z3680⟩,⟨Z632,Z1764,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z790,(R (R Z1979 u47 47) u55 55),Z2958,Z3978⟩⟩,⟨⟨⟨Z329,(R Z4104 u109 109),Z329,Z329⟩,Z1216,Z2198,Z3452⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),Z2369,Z3733⟩,⟨Z681,(R Z1798 u97 97),(R u84 Z2682 84),Z3915⟩,⟨Z817,Z2017,(R (R Z3017 u90 90) u114 114),(R Z4019 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4025 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z822,Z2026,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,(R u84 Z1227 84),(R u111 Z2209 111),Z3464⟩,⟨Z541,Z1504,(R Z2376 u109 109),Z3760⟩,⟨Z702,(R u34 Z1811 34),(R u84 Z2693 84),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z949 84),Z2057,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z400,(R Z4129 u109 109),Z400,Z400⟩,(R u18 Z1303 18),Z2249,Z3559⟩,⟨Z565,(R (R Z1628 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3813⟩,⟨Z735,Z1855,Z2768,Z3940⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4062,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u84 (R u82 Z1010 82) 84),(R (R Z2112 u97 97) u109 109),Z3222⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1394,Z2270,Z3632⟩,⟨Z618,(R u34 Z1723 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3860⟩,⟨Z779,(R u98 Z1937 98),Z2897,Z3965⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3335⟩,⟨(R (R Z511 u66 66) u90 90),(R u84 Z1440 84),Z2333,Z3691⟩,⟨Z647,Z1778,(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨Z795,Z1988,Z2965,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4030 u23 23),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z827,Z2040,Z3113⟩,⟨⟨Z343,(R Z4114 u109 109),Z343,Z343⟩,Z1248,Z2226,Z3489⟩,⟨Z545,Z1515,(R Z2380 u109 109),Z3764⟩,⟨Z709,(R u98 Z1826 98),(R u61 Z2708 61),Z3926⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u84 Z953 84),Z2061,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,Z1349,Z2255,Z3575⟩,⟨Z594,Z1649,(R u111 Z2463 111),Z3826⟩,⟨(R (R Z749 u31 31) u47 47),Z1881,Z2787,Z3946⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4067,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1407,(R u61 Z2282 61),Z3641⟩,⟨Z622,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z783,(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,Z1197,Z2170,Z3385⟩,⟨Z518,(R u61 Z1457 61),Z2342,Z3716⟩,⟨Z658,Z1782,Z2653,Z3906⟩,⟨Z806,(R u111 Z1999 111),Z2992,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z840 1) 18),Z2045,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z352,Z4120,Z352,Z352⟩,Z1277,Z2231,Z3496⟩,⟨Z550,Z1530,(R u127 (R u111 Z2425 111) 127),Z3784⟩,⟨Z717,(R u98 Z1836 98),Z2745,Z3931⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4053,(R u84 Z177 84),(R u84 Z177 84)⟩,Z963,Z2065,(R u61 Z3184 61)⟩,⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1367 u31 31) u59 59),Z2259,Z3602⟩,⟨Z601,(R (R Z1657 u95 95) u128 128),(R u111 Z2470 111),Z3831⟩,⟨(R u111 Z757 111),(R (R Z1903 u97 97) u109 109),(R (R Z2805 u86 86) u114 114),Z3952⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4071,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1070 u81 81) u86 86),(R u34 Z2137 34),Z3319⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,Z1426,(R u61 Z2293 61),Z3658⟩,⟨Z627,Z1752,(R (R Z2616 u55 55) u59 59),Z3872⟩,⟨Z787,Z1955,Z2946,Z3975⟩⟩,⟨⟨⟨Z318,Z4099,Z318,Z318⟩,(R u84 Z1213 84),(R (R Z2195 u47 47) u59 59),Z3445⟩,⟨Z524,Z1481,Z2354,Z3724⟩,⟨(R Z670 u109 109),(R Z1794 u97 97),Z2679,Z3912⟩,⟨Z814,Z2013,(R (R Z3013 u90 90) u114 114),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,Z937,Z2053,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z388,(R Z4124 u109 109),Z388,Z388⟩,(R (R Z1286 u81 81) u90 90),Z2240,Z3506⟩,⟨Z559,(R (R Z1548 u86 86) u90 90),Z2435,Z3792⟩,⟨Z721,(R u98 Z1841 98),(R Z2751 u125 125),Z3936⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4057,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 (R u82 Z1000 82) 84),Z2089,Z3196⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1389 u95 95) u123 123),Z2266,Z3617⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2513,Z3848⟩,⟨(R u111 Z768 111),(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨Z244,Z4076,Z244,Z244⟩,(R u18 Z1089 18),(R u98 Z2152 98),Z3325⟩,⟨Z489,Z1430,Z2329,Z3683⟩,⟨Z634,Z1765,Z2630,Z3895⟩,⟨Z791,(R (R Z1982 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨Z330,Z4105,Z330,Z330⟩,Z1217,Z2200,Z3458⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),Z2370,Z3741⟩,⟨Z694,Z1799,(R u84 Z2683 84),Z3916⟩,⟨Z818,Z2019,Z3071,(R Z4020 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
