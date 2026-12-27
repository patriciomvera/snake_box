import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664503824) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 13490512009) (lf 1657395038596497456)) (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (lf 63225610018867) (lf 5436465169) (lf 16980541628)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 66524279119897) (lf 12765570287955625001034) (lf 3408183)) (node (lf 10671546511) (lf 139100905906333) (lf 128108608643271) (lf 3162467))) (node (node (node (lf 4764917767) (lf 119856968712216) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 129206509478091) (lf 1099011914909499570)) (node (node (lf 7674566190327676371080) (lf 16912769148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 63228026183699) (lf 3162371)) (node (node (lf 50031738724379) (lf 128657491050586) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 68725718605853) (lf 3375425)) (node (lf 53328528777233) (lf 35738222010401) (lf 108807751456828358694338600) (lf 3375473))) (node (node (node (lf 1812062219) (lf 113260167282716) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 6241787981) (lf 136905641320629)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 12416622741) (lf 6241820755) (lf 3326223)) (node (node (lf 120407194820747) (lf 133056342933606) (lf 120407194820747) (lf 120407194820747)) (lf 12685107371) (lf 53332555800609) (lf 3342663)) (node (lf 123708011454617) (lf 630857) (lf 130307900334283) (lf 3252619))) (node (node (node (lf 86321394720907) (lf 113260301500446) (lf 86321394720907) (lf 86321394720907)) (lf 11745452175) (lf 12322848423588720590862) (lf 13872528070710125068344)) (node (node (lf 30238650327059) (lf 126456320278586) (lf 30238650327059) (lf 30238650327059)) (lf 12416639127) (lf 1622166) (lf 3326245)) (node (lf 846764701413228684) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3342681)) (node (lf 1482915) (lf 15503794375) (lf 110016824868412175078228012) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 1044949476249747592) (lf 64329148424243)) (node (node (lf 113810124955787) (lf 14631067738) (lf 113810124955787) (lf 113810124955787)) (lf 63225878470707) (lf 123709085573325) (lf 1056863)) (node (node (lf 101715631349911) (lf 16912449603) (lf 101715631349911) (lf 101715631349911)) (lf 94298575369917379513745432) (lf 120410684874907) (lf 3522871)) (node (lf 18144022470673) (lf 1581239) (lf 127558852821158) (lf 3424615))) (node (node (node (lf 13355835527) (lf 128653061865496) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 129206375243915) (lf 66528306159701)) (node (node (lf 7674638256168252833928) (lf 1425475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074931) (lf 16309199059) (lf 3260675)) (node (node (lf 50029859659787) (lf 15033213024) (lf 50029859659787) (lf 50029859659787)) (lf 9150449853405433495704) (lf 53332555702301) (lf 3506497)) (node (lf 53330676293657) (lf 11806492703664571351072) (lf 136355080093896) (lf 3482023))) (node (node (node (lf 5033385995) (lf 126454307012636) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 14027432139) (lf 139104933028053)) (node (node (lf 14161240211) (lf 12214640694) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 5973385237) (lf 3490077)) (node (node (lf 6862900449933387776138) (lf 136355146301546) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12550824107) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 319523) (lf 1745097) (lf 129758144512170) (lf 3473785))) (node (node (node (lf 918828891648401546) (lf 126454441230366) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362477613) (lf 113813078204559) (lf 136905574121656)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 12282290327) (lf 66526426865689) (lf 3326247)) (node (lf 18144022454295) (lf 68723839311901) (lf 133056612294818) (lf 3539291)) (node (lf 98967590600866) (lf 127007486173319) (lf 139104127393965) (lf 85771570872336)))) (node (node (node (node (lf 1335435) (lf 10200834072) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 58829979639883) (lf 1666395641519685682)) (node (node (lf 113811198828687) (lf 15436374118) (lf 113811198828687) (lf 113811198828687)) (lf 92487031301390908245950482) (lf 123709085573265) (lf 8658067553)) (node (node (lf 828746454143238280) (lf 126457662455886) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184567) (lf 14698496154) (lf 3440955)) (node (lf 35736342749209) (lf 1532079) (lf 1908841) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 129207314768011) (lf 68727597867093)) (node (node (lf 3422740499) (lf 1425509) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 133604958691475) (lf 3350935)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 33539064422427) (lf 6510338139) (lf 3195205)) (node (lf 123705863954577) (lf 12953559201) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 14027432077) (lf 1135041812513849524)) (node (node (lf 117108525670547) (lf 136351656640566) (lf 117108525670547) (lf 117108525670547)) (lf 30239992635415) (lf 14295916693) (lf 3473695)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 15101198496) (lf 3490127)) (node (lf 1368227) (lf 56630151028807) (lf 1941613) (lf 3375485))) (node (node (node (lf 17043571204103) (lf 138549069316126) (lf 17043571204103) (lf 17043571204103)) (lf 4362477585) (lf 114363102445710) (lf 2072701)) (node (node (lf 10268893319) (lf 123158187999296) (lf 10268893319) (lf 10268893319)) (lf 66524279136309) (lf 66526426767385) (lf 3309867)) (node (lf 10551960966121102983182) (lf 106115557187741) (lf 958565) (lf 3318163)) (node (lf 10846928731713944436742) (lf 5436416071) (lf 138554371571884) (lf 11678122000)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 99739700883462732043010058) (lf 134706483585203)) (node (node (lf 97316510998665) (lf 16241680498) (lf 97316510998665) (lf 97316510998665)) (lf 133602810945683) (lf 941365585509941392) (lf 8658034753)) (node (node (lf 17044376608787) (lf 138552290541646) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184565) (lf 53332555817037) (lf 3244349)) (node (lf 53330676293663) (lf 1433759) (lf 66527500755017) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 1679437) (lf 112434676543674628493180980)) (node (node (lf 5570453523) (lf 16644423800) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 133605361344659) (lf 3547567)) (node (node (lf 102814874558603) (lf 16241279077) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001626) (lf 6376087583) (lf 3342661)) (node (lf 123705863938201) (lf 581699) (lf 1630362445917470794) (lf 3178869))) (node (node (node (lf 11476885643) (lf 100066161770526) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 44535523139599) (lf 66528305946681)) (node (node (lf 1237015) (lf 113262180548666) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 1720518) (lf 3195173)) (node (lf 103914386186389) (lf 68723839311931) (lf 1859683) (lf 3293523)) (node (lf 368681) (lf 12027736542807803314182) (lf 68726792478765) (lf 3359103))) (node (node (node (lf 9961593089371192508422) (lf 12215148598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524493969) (lf 5436465229) (lf 14020102025498824769596)) (node (node (lf 10671546503) (lf 133053792796736) (lf 10671546503) (lf 10671546503)) (lf 66524279136297) (lf 51133398278219) (lf 3277107)) (node (lf 10805829787) (lf 139100906021021) (lf 1612345848116297798) (lf 3473761)) (node (lf 127004935774343) (lf 7047094345) (lf 7047094321) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 126453501706256) (lf 155655) (lf 155655)) (lf 8486322021408760414342) (lf 15638077641) (lf 1990771)) (node (node (lf 113809185431687) (lf 13825064995) (lf 113809185431687) (lf 113809185431687)) (lf 32439150206995) (lf 6510223437) (lf 16980476092)) (node (node (lf 48932092846103) (lf 15704342595) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023593) (lf 12765570287955625000986) (lf 3424567)) (node (lf 720663361889681550) (lf 7084401006900703232156) (lf 128108608643239) (lf 3309923))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 113813212455051) (lf 133605831098546)) (node (node (lf 7674638247921714299016) (lf 12215238710) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061900174174208146) (lf 12470404363979179180050) (lf 3187075)) (node (node (lf 32437673615379) (lf 133055537627226) (lf 32437673615379) (lf 32437673615379)) (lf 7084382990303170461848) (lf 68725987057749) (lf 3408193)) (node (lf 53330676293661) (lf 35738221944865) (lf 136904835915977) (lf 3408241))) (node (node (node (lf 2885804043) (lf 119857237147676) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 7315529805) (lf 139104664576213)) (node (node (lf 12013723795) (lf 113261912113206) (lf 12013723795) (lf 12013723795)) (lf 16443187381) (lf 7852433491) (lf 3211543)) (node (node (lf 120409073901723) (lf 136354877866086) (lf 120409073901723) (lf 120409073901723)) (lf 12685107355) (lf 53332555735073) (lf 3162443)) (node (lf 123708011454609) (lf 696393) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 112709673787531) (lf 119857371365406) (lf 112709673787531) (lf 112709673787531)) (lf 792729753094504590) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (node (lf 30238650327047) (lf 128655343566906) (lf 30238650327047) (lf 30238650327047)) (lf 101717107859607) (lf 14094483606) (lf 3162407)) (node (lf 846763051944411276) (lf 35738221977629) (lf 133606435250403) (lf 3359067)) (node (lf 1417385) (lf 13490512007) (lf 139104127639757) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 1663051) (lf 63228563054643)) (node (node (lf 113811198697611) (lf 15033172003) (lf 113811198697611) (lf 113811198697611)) (lf 63225610002451) (lf 114912858316945) (lf 25636634718)) (node (node (lf 101715094462601) (lf 119860592590926) (lf 101715094462601) (lf 101715094462601)) (lf 94300641405253634983526424) (lf 14698561738) (lf 3211577)) (node (lf 35736342749213) (lf 1581231) (lf 1044962122311188646) (lf 3457383))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 129207314800843) (lf 66528306159669)) (node (node (lf 1204243) (lf 13825851470) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 14295916691) (lf 3285391)) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 68725987057693) (lf 3522881)) (node (lf 53330676293649) (lf 11806492703664571285536) (lf 128108541313192) (lf 3506545))) (node (node (node (lf 5033517067) (lf 128653330300956) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 15906480331) (lf 139104933028021)) (node (node (lf 14161436819) (lf 126456051843126) (lf 14161436819) (lf 14161436819)) (lf 31339772796967) (lf 7852499029) (lf 3359007)) (node (node (lf 8043618172539944263826) (lf 138554169589866) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12550758555) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 352291) (lf 1745101) (lf 129758144315562) (lf 3539321))) (node (node (node (lf 918828892453707914) (lf 128653464518686) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288702993) (lf 114363102478534) (lf 16712106168)) (node (node (lf 10268893331) (lf 12885450816) (lf 10268893331) (lf 10268893331)) (lf 828762948696850582) (lf 66526963769417) (lf 3162411)) (node (lf 18144022454287) (lf 95507501207548606221221916) (lf 827491) (lf 3178845)) (node (lf 1368103) (lf 15503777927) (lf 138554371817676) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 50033081278475) (lf 1666395090623021106)) (node (node (lf 6420178585566483398790) (lf 15704342563) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 92487031319405306755432466) (lf 123709085556881) (lf 8658067521)) (node (node (lf 828750302635278472) (lf 128656685744206) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107875993) (lf 120410617757850) (lf 3506491)) (node (lf 53328528793625) (lf 1532063) (lf 8121032807) (lf 3359083))) (node (node (node (lf 92918464454791) (lf 10469269532) (lf 92918464454791) (lf 92918464454791)) (lf 129205167038635) (lf 981897982156300426) (lf 68727597867061)) (node (node (lf 5570224147) (lf 15436464230) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 16309248211) (lf 3449251)) (node (node (lf 120407194837147) (lf 138553498501216) (lf 120407194837147) (lf 120407194837147)) (lf 32439015923739) (lf 6510338127) (lf 3227973)) (node (lf 123708011454623) (lf 12953526433) (lf 59930565173291) (lf 3424627))) (node (node (node (lf 10403045515) (lf 10603487262) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 15906480269) (lf 1135043461982617780)) (node (node (lf 99516339658901) (lf 138550679928886) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828646) (lf 16443416725) (lf 3490079)) (node (lf 85837127663781805736280084) (lf 35738222026805) (lf 1843360) (lf 3539279)) (node (lf 1400995) (lf 56629748359175) (lf 8389501035) (lf 3391869))) (node (node (node (lf 43432789811215) (lf 1425443) (lf 43432789811215) (lf 43432789811215)) (lf 11215908654132547092496) (lf 113813011087502) (lf 68727329366109)) (node (node (lf 12282175639) (lf 12885729344) (lf 12282175639) (lf 12282175639)) (lf 35737953558569) (lf 12691792317210304249880) (lf 3326251)) (node (lf 10551960966121102950414) (lf 139101174472891) (lf 1892455) (lf 3375457)) (node (lf 10847144904496058220550) (lf 5973286983) (lf 7315726417) (lf 100065222246416)))) (node (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 99740291179273090748661770) (lf 134156727894226)) (node (node (lf 114908697043081) (lf 16643981347) (lf 114908697043081) (lf 114908697043081)) (lf 133603213631667) (lf 1008921229187940496) (lf 1056865)) (node (node (lf 17044376608779) (lf 123159932829786) (lf 17044376608779) (lf 17044376608779)) (lf 136901614280857) (lf 68725987057755) (lf 3277117)) (node (lf 35736342732825) (lf 864793395251757214) (lf 66527500754985) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 102265050841116) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167022219) (lf 5436448843) (lf 112434676557187076642734132)) (node (node (lf 10134659219) (lf 16912859260) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 1089990970819895442) (lf 3383707)) (node (node (lf 120407060603019) (lf 16643981413) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272302936090) (lf 6375989279) (lf 3162439)) (node (lf 123705863938193) (lf 614467) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 13624369291) (lf 102265185058846) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 43435743043599) (lf 66527500640313)) (node (node (lf 17044108140563) (lf 119859250413626) (lf 17044108140563) (lf 17044108140563)) (lf 12416639155) (lf 14094483606) (lf 3227941)) (node (lf 103914386186381) (lf 68723570860085) (lf 63229100089443) (lf 3342675)) (node (lf 10773348927599370633250) (lf 13893181639) (lf 59930564993069) (lf 3383707))) (node (node (node (lf 96216999387275) (lf 12482723875) (lf 96216999387275) (lf 96216999387275)) (lf 864788446778294416) (lf 53331750412361) (lf 14020102025498287898684)) (node (node (lf 12282224791) (lf 136352327729216) (lf 12282224791) (lf 12282224791)) (lf 66524279136281) (lf 51133398278171) (lf 3309875)) (node (lf 10805829783) (lf 139101174472877) (lf 1612345848116297766) (lf 3490145)) (node (lf 127005875364007) (lf 7047159881) (lf 1657395038865129552) (lf 113259361976336))))) (node (node (node (node (node (lf 286739) (lf 128652524994576) (lf 286739) (lf 286739)) (lf 8486322024707295297670) (lf 14027399305) (lf 64329148555347)) (node (node (lf 113810124972175) (lf 13825761358) (lf 113810124972175) (lf 113810124972175)) (lf 63225878454323) (lf 6510223433) (lf 139104597409980)) (node (node (lf 88520954929301) (lf 16241279043) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023577) (lf 12765570287955624935450) (lf 3473719)) (node (lf 1318945) (lf 9298023808194401697964) (lf 128108608413863) (lf 3342691))) (node (node (node (lf 10134560903) (lf 10201374744) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 129207314784459) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 12483674170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 12470512450370236071954) (lf 3195139)) (node (node (lf 50029859659795) (lf 136354072559706) (lf 50029859659795) (lf 50029859659795)) (lf 9150449853405433594024) (lf 53332555767837) (lf 3440961)) (node (lf 35736342700049) (lf 35737953509409) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 5033287691) (lf 123155772080156) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 5436448781) (lf 139104664576181)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (lf 16443220149) (lf 6241853525) (lf 3277079)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 53332287299617) (lf 3195211)) (node (lf 7084274890716363292816) (lf 11953940565911115726914) (lf 129207851638955) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 123155906297886) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 114912858300615) (lf 136905641238713)) (node (node (lf 10256524826167014998022) (lf 133053390143546) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282388631) (lf 66526963769429) (lf 3211559)) (node (lf 846764701413179532) (lf 68723839311925) (lf 128658297348258) (lf 3391835)) (node (lf 1482921) (lf 15503843527) (lf 139104127639725) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 50033081294923) (lf 1666395641519816786)) (node (node (lf 113810124955783) (lf 15033720928) (lf 113810124955783) (lf 113810124955783)) (lf 63225878437907) (lf 123709085573321) (lf 8658067577)) (node (node (lf 720660063086346376) (lf 123159127523406) (lf 720660063086346376) (lf 720660063086346376)) (lf 94300641436780481642561560) (lf 120410617757850) (lf 3359035)) (node (lf 53328528793629) (lf 1581215) (lf 127558852591782) (lf 3211625))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 10994520700901422022666) (lf 120410416439435) (lf 68727329415253)) (node (node (lf 1543675923) (lf 14631157850) (lf 1543675923) (lf 1543675923)) (lf 4094107701) (lf 133605361361107) (lf 3293443)) (node (node (lf 50031738707987) (lf 128657893703776) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487979) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 123705863954589) (lf 11806492703664302850080) (lf 136355079848104) (lf 3539313))) (node (node (node (lf 9597722763) (lf 133051376877596) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 13758980237) (lf 136905641074869)) (node (node (lf 46732801122323) (lf 128655075131446) (lf 46732801122323) (lf 46732801122323)) (lf 31339772796951) (lf 7852433429) (lf 3408159)) (node (node (lf 8043618172539944263818) (lf 136355683172466) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 102816351084699) (lf 106390194929471083827036192) (lf 3408207)) (node (lf 417827) (lf 14228750536) (lf 1062978719843958954) (lf 3187075))) (node (node (node (lf 1171471) (lf 133051511095326) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 87421443301511) (lf 113262583201856) (lf 87421443301511) (lf 87421443301511)) (lf 1515577) (lf 53332287234073) (lf 3195179)) (node (lf 17044242358287) (lf 95509714816837451367415836) (lf 860261) (lf 3244381)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 138554371817644) (lf 9663963152)))) (node (node (node (node (lf 89070240874630) (lf 11678187544) (lf 89070240874630) (lf 89070240874630)) (lf 11879653543) (lf 58829174300683) (lf 134706483716307)) (node (node (lf 44533509398543) (lf 15704809578) (lf 44533509398543) (lf 44533509398543)) (lf 133602945179827) (lf 123709085524113) (lf 1056889)) (node (node (lf 828750302635262088) (lf 133054732320846) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297257) (lf 120410617757850) (lf 3522875)) (node (lf 35736342749201) (lf 1499311) (lf 7047274569) (lf 3391851))) (node (node (node (lf 92919001325703) (lf 10940022812) (lf 92919001325703) (lf 92919001325703)) (lf 129204227498123) (lf 1053955576194228362) (lf 66528305913909)) (node (node (lf 3422773267) (lf 15704899690) (lf 3422773267) (lf 3422773267)) (lf 93091568025198314593337364) (lf 14698569875) (lf 3482023)) (node (node (lf 102814874558611) (lf 15435874405) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 6510338079) (lf 3260741)) (node (lf 88521223381137) (lf 106115557171361) (lf 59930564976683) (lf 3506547))) (node (node (node (lf 11476787339) (lf 10940039198) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 1062963875027697804) (lf 2039929)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828630) (lf 134154714497172) (lf 3522847)) (node (lf 85837127663781805736280076) (lf 35738222026797) (lf 15101198496) (lf 3162451)) (node (lf 1466531) (lf 56630151012359) (lf 7315742797) (lf 3416479))) (node (node (node (lf 43432789794827) (lf 1425571) (lf 43432789794827) (lf 43432789794827)) (lf 106114751783085) (lf 1712209) (lf 14020102025498824900700)) (node (node (lf 10671546515) (lf 126456722931776) (lf 10671546515) (lf 10671546515)) (lf 35737953558553) (lf 12691900403601361141784) (lf 3244337)) (node (lf 10551960965571011592206) (lf 139100906021045) (lf 57731273482311) (lf 3408225)) (node (lf 127005338443943) (lf 7047028807) (lf 7315726385) (lf 102264245534736)))) (node (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 99740291233316286277107722) (lf 134156727894194)) (node (node (lf 114910844559497) (lf 16644333688) (lf 114910844559497) (lf 114910844559497)) (lf 133602945163411) (lf 1728595) (lf 1056833)) (node (node (lf 32437673631771) (lf 14630559834) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184553) (lf 53332555816989) (lf 3326269)) (node (lf 53328528777241) (lf 1581121) (lf 8121032777) (lf 3309933))) (node (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 6241755211) (lf 139104933028083)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 1744981) (lf 3211535)) (node (node (lf 120409073885339) (lf 16912449637) (lf 120409073885339) (lf 120409073885339)) (lf 1414162721943142426) (lf 1843297) (lf 3211591)) (node (lf 123708011454621) (lf 680003) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 13624500363) (lf 105563719991326) (lf 13624500363) (lf 13624500363)) (lf 11879702699) (lf 12322848423588720623686) (lf 13872528070710125199448)) (node (node (lf 17044108140551) (lf 123157785346106) (lf 17044108140551) (lf 17044108140551)) (lf 101717107957911) (lf 1720470) (lf 3260709)) (node (lf 720662262378037388) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3178841)) (node (lf 1384611) (lf 127007486189767) (lf 8389501005) (lf 3408255))) (node (node (node (lf 113809185431691) (lf 12483584058) (lf 113809185431691) (lf 113809185431691)) (lf 1466419) (lf 5436465225) (lf 16980541676)) (node (node (lf 12282159239) (lf 138551351017536) (lf 12282159239) (lf 12282159239)) (lf 35737953542169) (lf 51133398212635) (lf 3391797)) (node (lf 10805829775) (lf 139101174472861) (lf 1612345848116068390) (lf 3514795)) (node (lf 127005338427527) (lf 14027399367) (lf 1657395038865129520) (lf 119856431841296))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133050571571216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 15638012041) (lf 64329148555315)) (node (node (lf 113811198713999) (lf 14630469667) (lf 113811198713999) (lf 113811198713999)) (lf 32439284424723) (lf 6510223377) (lf 139104597409980)) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (lf 66524279021593) (lf 12765570287405265141786) (lf 3506487)) (node (lf 18144022470681) (lf 1581243) (lf 127558852821190) (lf 3359079))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 120410282221707) (lf 68727597867123)) (node (node (lf 7674638256168252850312) (lf 12886327360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639475) (lf 14698586323) (lf 3227907)) (node (node (lf 32437673615371) (lf 138553095848026) (lf 32437673615371) (lf 32437673615371)) (lf 9150449853405433594008) (lf 68725987057741) (lf 3473729)) (node (lf 53328528744465) (lf 11806492703664571351088) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 2885902347) (lf 10469810204) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 7315628109) (lf 134706483601589)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (lf 16443154581) (lf 7852466261) (lf 3244315)) (node (node (lf 120409073868939) (lf 133056611369066) (lf 120409073868939) (lf 120409073868939)) (lf 103916399648923) (lf 106390194929471084095537232) (lf 3244363)) (node (lf 1335331) (lf 1679561) (lf 129758144512202) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 10604027934) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 114912858300559) (lf 16712106216)) (node (node (lf 10256632912558071889926) (lf 136351925076026) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 100617327796375) (lf 53332287332377) (lf 3309863)) (node (lf 1302559) (lf 68723839311917) (lf 133056343859362) (lf 3490139)) (node (lf 1482925) (lf 13893165191) (lf 130307900154029) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 86871619387416) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 58829174317131) (lf 1666395641519816754)) (node (node (lf 113811198697607) (lf 15435874339) (lf 113811198697607) (lf 113811198697607)) (lf 92484965266054652776169490) (lf 114912858284177) (lf 1056893)) (node (node (lf 828750302635278484) (lf 13825253454) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614297269) (lf 14698561690) (lf 3391803)) (node (lf 18144022437905) (lf 1532087) (lf 127008761233574) (lf 3309929))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 10994736873683535806474) (lf 129206509461643) (lf 68727329415221)) (node (node (lf 1812127763) (lf 15033811040) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 120410819158163) (lf 3326211)) (node (node (lf 85232590957988797898440714) (lf 133055940280416) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 123705863954585) (lf 12953559217) (lf 1925227) (lf 3359091))) (node (node (node (lf 10403029131) (lf 136349911810076) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 15906513101) (lf 1117027414004367540)) (node (node (lf 86321931657363) (lf 133053121708086) (lf 86321931657363) (lf 86321931657363)) (lf 31339772698647) (lf 16443416787) (lf 3440927)) (node (node (lf 8043618172539877081226) (lf 138554706460786) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 846779546229620890) (lf 1843408) (lf 3457359)) (node (lf 811043) (lf 1630279) (lf 129207784521898) (lf 3219847))) (node (node (node (lf 17043571204107) (lf 136350046027806) (lf 17043571204107) (lf 17043571204107)) (lf 4362477609) (lf 114363102478478) (lf 16712007864)) (node (node (lf 10671562903) (lf 119859653066816) (lf 10671562903) (lf 10671562903)) (lf 35737953558581) (lf 66526963769369) (lf 3244331)) (node (lf 10551960966121102983190) (lf 95509714830349899516968988) (lf 893029) (lf 3342685)) (node (lf 56628540137479) (lf 1646665) (lf 130307833036972) (lf 10939924496)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 58829979607051) (lf 134706483716275)) (node (node (lf 79724190736521) (lf 16241279011) (lf 79724190736521) (lf 79724190736521)) (lf 133603213615283) (lf 1008921229322191048) (lf 8658034785)) (node (node (lf 1269787) (lf 136353267253326) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 53332555817045) (lf 3178813)) (node (lf 53328528793617) (lf 1499295) (lf 7047274537) (lf 3457387))) (node (node (node (lf 92919001391241) (lf 11678220316) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 1053962173263995018) (lf 112434528969722038816768052)) (node (node (lf 5570256915) (lf 16241770610) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 16309182611) (lf 3514795)) (node (node (lf 120407060603027) (lf 15704342629) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001642) (lf 6376087631) (lf 3293509)) (node (lf 106113677893785) (lf 869298094524989600) (lf 58830516477995) (lf 3539315))) (node (node (node (lf 13624270987) (lf 11678236702) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 1695823) (lf 66528306077785)) (node (node (lf 954862087519248530) (lf 12482797626) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501730326) (lf 14161600663) (lf 3178789)) (node (lf 103914654638235) (lf 35738222026781) (lf 15101198496) (lf 3277139)) (node (lf 1859747) (lf 12027628456416746422278) (lf 7315742765) (lf 3473789))) (node (node (node (lf 43432789794823) (lf 12214255651) (lf 43432789794823) (lf 43432789794823)) (lf 97318524526737) (lf 53331750412365) (lf 14020102025498824900668)) (node (node (lf 12282159251) (lf 128655746220096) (lf 12282159251) (lf 12282159251)) (lf 66524816023607) (lf 1794139) (lf 3162419)) (node (lf 88521357615255) (lf 139100906021037) (lf 57731273482279) (lf 3440993)) (node (lf 127005875314855) (lf 5973352521) (lf 7315529777) (lf 105562780467216)))) (node (node (node (node (lf 2617434119) (lf 113259898847256) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 120410416455883) (lf 134156727763122)) (node (node (lf 6493974569610265067656) (lf 16912449571) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213598867) (lf 63228026200147) (lf 8657838145)) (node (node (lf 50029859676187) (lf 126458467762266) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184537) (lf 68725718605909) (lf 3350935)) (node (lf 35736342732817) (lf 35738222010417) (lf 8121032745) (lf 3285391))) (node (node (node (lf 1006739467) (lf 10469531676) (lf 1006739467) (lf 1006739467)) (lf 8633913990596238000266) (lf 7315497035) (lf 136905641320661)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 5973385299) (lf 3244303)) (node (node (lf 120407194820755) (lf 128658296356966) (lf 120407194820755) (lf 120407194820755)) (lf 12685107379) (lf 53332555800657) (lf 3293511)) (node (lf 123705863905425) (lf 811075) (lf 1630361895557480490) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745452199) (lf 12322848423588720623630) (lf 13872528070710125199416)) (node (node (lf 30238650343447) (lf 12483076154) (lf 30238650343447) (lf 30238650343447)) (lf 12416639143) (lf 14094483606) (lf 3309861)) (node (lf 846764701413228692) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3211609)) (node (lf 1417379) (lf 113812943986823) (lf 8389500973) (lf 3441023))) (node (node (node (lf 87420906365063) (lf 12885426211) (lf 87420906365063) (lf 87420906365063)) (lf 32439284441139) (lf 6510223439) (lf 139104597409980)) (node (node (lf 6715326495144419672198) (lf 14630469699) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023605) (lf 50033349713947) (lf 3359031)) (node (lf 10671579287) (lf 139100905971869) (lf 1612345298024710182) (lf 3539297)) (node (lf 127005875298439) (lf 15638012103) (lf 1657395038864932912) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17824a9c4b309b1 0x9c445349558ade 0x11724acc7f112af 0x15ea4adc47f0a66) (w 0x11ba4aec1c9039e 0x13624afc47307fa 0x25643004961879e 0x25963ed878692c7)) (q (w 0x1c84365c7db0d95 0x24ac2c9893092cf 0x25ae3ed872092d3 0x5ba4b6c9670755) (w 0x14c40cc896f8256 0x25c6492886f11ce 0x21c4b9c48b08dd 0x1cae35c872a92eb))) (q (q (w 0x1b4c1d686b70e51 0x25e63e387c492ef 0x9c41d647258e4a 0x25f609588dc92f7) (w 0x1dda4bfc5630b0d 0x15343bbc7c50f8e 0x66429a854c8f8b 0x260e2c9865c9303)) (q (w 0x261648f812b11c1 0x5cc4c3c6cb0ee5 0x1aec3ec868a9313 0x26363ed87d89317) (w 0x2646345898f8ee6 0x1f6c38649938a9a 0x1cdc3b886de932b 0x26661e2899783b6)))) (q (q (q (w 0x15fc4cdc6b50f15 0x26364c687c2933b 0x26864c1899f8d16 0x16b24d1c42b0a15) (w 0x9c23849a58432 0xf342118014934f 0x1e824d4c3db07ce 0x123c1e649ab8fb6)) (q (w 0x1ae436a49ad8916 0x26c63e0879a935f 0x26ce0ed85e10db6 0xf142f089b10e65) (w 0x1f8e3f1868a8bc3 0x1b5434586b90fc9 0xea41ab88428dab 0x121c0d3854c9363))) (q (q (w 0x26de07884e0936b 0x6644dcc12b02e1 0x258e2c989629377 0x26f6298853510c5) (w 0x26f448d853910c9 0x6640ca87fe937b 0x270632d8600937f 0x1dcc3d083ad0a9a)) (q (w 0xa7c00a49c38e42 0x1f3437b49c583aa 0x271e17b82d28def 0x194a4e4c359074d) (w 0xd6c33b49cb8586 0x13824e6c68d0c66 0x26ac3c349cf87fa 0x37c0b949ab8bf6))))) (q (q (q (q (w 0xadc15049d18326 0x93c129867e93a7 0x275e4ca872093ab 0x27660db81b911e1) (w 0xdc647e837111d1 0xdc41be837911a9 0x1f4c3ea877486e3 0xe341c5885693b7)) (q (w 0x277e3be877a93bb 0x1ea43a747298e52 0x1d424f1c7e113c3 0x1acc38147518efa) (w 0x1c0e4c3854a8d67 0x27963e987d50e45 0x4ec00a49e78756 0x1f6c3b149e9826e))) (q (q (w 0x1c4a4f6c77313d7 0x1f5438749ef8d6e 0x1d9a4f8c6cd0e1f 0x27a446d49ef93de) (w 0x222400a49e990fa 0x4f409a81391113 0x27ac3e8413993d2 0x2286450801493d3)) (q (w 0x524f9c8810029 0x21f400a49f5911a 0x27de1f2846a90fb 0x23b24fcc7df0d15) (w 0x107c28849fb885a 0x534007814a93fb 0x53624483cc8297 0x50400a49ff91da)))) (q (q (q (w 0x1f6c37f4a01827e 0xce2501c7210dff 0x1adc3834a0584fa 0x1b3a383c6d305ae) (w 0x21e400a46cf8d66 0x281e3ea87d290f3 0x24c235bc6b70da5 0x1b4e46388f105ee)) (q (w 0x76c38587cf0db1 0xa4c35586f89413 0x1cbc1e246ab8dba 0x76c35886e09417) (w 0xf1415789968d63 0x1b862168510855f 0x19aa4cbc0c50a1d 0x135c2394a0d8c7a))) (q (q (w 0x284625a84dc941f 0x1872509c70f0e01 0x158c2e44a158c7a 0x1d2e3ed874a942f) (w 0x1f543b24a198ee6 0x28761ed84709437 0x23ea50fc63d0ccd 0x1b42510c6950d3a)) (q (w 0x28962308a2393c2 0x289e34a869b1261 0x24a514c2ed0cd5 0x28ae238846b00ae) (w 0x28b6455853b10ad 0x2142517c42d0a15 0x1f62518c35906ae 0x25ae34583ab12d6)))))) (q (q (q (q (q (w 0xd5c4244a3386d2 0xd5c4724a3591c2 0xda445d4a37909a 0x14e44924a39906e) (w 0x164c2be4a3b90de 0x21bc29d8916947b 0x25de4bb8172947f 0x52520c8750029)) (q (w 0x14d44344885910a 0x156c4354a439256 0x24b2523c86d148b 0x14d44978a498ab6) (w 0x14d442a4a4b948e 0x12ac26e488d911a 0x21a408e8848949b 0x1b540b94a4f91c2))) (q (q (w 0x294e35a87a694a3 0x295602d85cb0ad1 0x295e12782590b95 0x126a52cc44f0be1) (w 0x1e4a52dc3c90796 0x79419347938fb6 0x1f1c3d943278652 0x10da388c7110653)) (q (w 0x1ece23884730892 0x11c23d7c7db0f5d 0x27941d44a5d87ce 0x2184047885693cb) (w 0x1e8252fc5350a66 0x129c1e64a618f5e 0x1ec43ea870094c7 0x3e407a801494cb)))) (q (q (q (w 0x29a623a847094cf 0x29ae1d489d70671 0x1b5c536c7cd0d41 0x1982537c1db000e) (w 0x189c4374a718c52 0x1ec63ea87b094e7 0x29d63078a6505a9 0x1a539ca7310e1)) (q (w 0x1e8a350c6a30d42 0xb423846a3940e 0x29e6313861094ef 0x29ee17a82f71059) (w 0x29f645182f7114d 0x159a35cc6b90e29 0x16c2e7456783ae 0x15dc169471580b2))) (q (q (w 0x2a06215847294ff 0x173a541ca650c21 0xeb2542c05500ae 0x164c3314a8785ee) (w 0x1ad635a87269513 0x2a2e299853510c1 0x2a2c486853b10c9 0x2a364de842b1517)) (q (w 0x29aa547c6250cf9 0x1e9a535c68906ae 0x2a461d686b58d6a 0x1894549c3510d01) (w 0x29ae1448a6a952b 0x2a5e40785351045 0x216254cc2f710b9 0x184a54dc8c70a6a))))) (q (q (q (q (w 0x297c4574a9d8512 0x223400a4a5f811e 0x22bc29a8856911b 0x18342e88a8e953f) (w 0x2a8e0458a9e9543 0x143a552c6250d01 0x14d44354aa7828a 0x1ea43cb4aa9925a)) (q (w 0x1a0c162867c8f2f 0x2ab614483389557 0x1e52557c5311159 0x1ae419b47958faa) (w 0x1d563e687549563 0x1f343a14ab38e5e 0xf1420c872f0e87 0x2340488a408833))) (q (q (w 0x2ad62158514811b 0x1a024bdc68912f5 0x174c33d4ab78c92 0x2aee17d88fa9573) (w 0x138255ec399114d 0x11942704abf87b6 0x12cc28a4ac18a9e 0x2b162e985fe9587)) (q (w 0x11ca563c7c70f11 0x12344ff4ac987ca 0x14c23749ff91da 0x2b361ed83cc9597) (w 0x2172567c3611079 0x2b4e29d8ad1957a 0x136256ac0c109b9 0x27fc2384ad7896a)))) (q (q (q (w 0x100c2a74ad991da 0x14cc4fd88ee95b7 0x79c13d49fb8a62 0x2b7e1f384e295bb) (w 0x138422483fd0799 0x26a42704ae18a9e 0x137444084a7096a 0x2b424d4cad311da)) (q (w 0x26a4569c8ef0a72 0x19bc16186509353 0x32426e42c38cce 0x27fc25384dc95c7) (w 0x217429c853b11de 0x1442572c54f157a 0x14d442e83e71402 0x14c447789a91102))) (q (q (w 0x1384478853311da 0x22450749a995ca 0x21744408a6713f6 0x23c429988ed0a6a) (w 0x27ec0a085151352 0x23c429a885d14ce 0x23da4fdc9a91102 0x1362500c8f50ab6)) (q (w 0x2b9606089f3005a 0x143a573c46509b1 0x142a574c9a915ca 0x2ba6574850f00b6) (w 0x14ec47689ff08d9 0x16c0a0805310ba 0x2a8655085b893ff 0x2174575c17b0aa5))))))) (q (q (q (q (q (q (w 0x144421688ed0a76 0x26a426b89fb13fe 0x2b624ffcae9094e 0x27cc42e80270a76) (w 0x31425389ff14ce 0x22044fd8ae909ae 0x189433348819352 0x19ba4fdc5911353)) (q (w 0x2b6617689ff8b22 0x199c33582230b55 0x22064408ad295d3 0x532569c2010b11) (w 0x94c52c414d891a 0x2902576c5c70b9e 0x204c00a4aef827e 0x1aec3e8867a9027))) (q (q (w 0x2bc629b88ac8d77 0xf140038a6d0e5d 0x29b657888aa8e5f 0x2bc613f828714dd) (w 0x1a0a0eec1dd0029 0x1ae419c4af386a2 0x228c17a881495eb 0x174c290867a95ef)) (q (w 0x14cc4574af98d12 0x121c2a64afb9156 0x1eae3be87aa95fb 0x144257fc4b309b9) (w 0x12b42874b01884a 0x2c16215846a9607 0x2c1e33382230cd5 0x2c2616a8a030759)))) (q (q (q (w 0x76a585c6811175 0xd0433f46ab8d56 0x9642e085ee961b 0x1a0433e861b0896) (w 0x2c463ea86cc961f 0x2636345898d0cc1 0x26442a44b138c4e 0x2c5e50d87dc962b)) (q (w 0x146c58cc68b0a02 0x1cba58dc5310d22 0x163258ec40d0826 0xcea58fc40307fa) (w 0x96433e4b2193e2 0x142c02d84349647 0x9640f44b258a1e 0x19ac583867d057e))) (q (q (w 0x1a4c1b483a8964f 0x154c0dd84989653 0x2cae1e583c90a9e 0x2cb62df83330c25) (w 0x14043b1c6bb0ec5 0x2cc626b84d4965f 0x11fc22f8a190a8d 0x2cce2e985b89433)) (q (w 0x1a2a3b2cb110ec9 0x2cd63d48b118fc2 0x47c2824b378f16 0x261c2a64b398822) (w 0x2cf608e816e9677 0x164c27787c50cc5 0xf3425384328f8b 0x2d061f284e2967f))))) (q (q (q (q (w 0x2b2a5a1c51b0a09 0x1df43da4acb80b6 0xeb23dac7670c1a 0x178c2e34b4592b2) (w 0x1dea5a4c421168f 0x9bc2fe477b8f56 0x1dc436f81db0b2e 0xacc1b383c50e6e)) (q (w 0x1f4433a867b098e 0x12142fd47ab8f42 0x12cc4564b4b8b2a 0x2d3e31f85ac969b) (w 0x2d460b786cf05a9 0x17ea59dcb3b02dd 0x11ec2a64b5388fe 0x2d5e0c9881496ab))) (q (q (w 0x1a2a5acc6d512dd 0xde441b4b5b8fba 0x146c28e88bb16bb 0x2c2e28d8b0b16bf) (w 0x1f725b0c51b1629 0x1a2c3eec7d30faa 0x146c5b2c67516c7 0x2d9e31286431176)) (q (w 0x205239cc7390789 0x1f4433b4b69821e 0x161c017858896d7 0x190c2f881e3169e) (w 0x2db61e585630c36 0x15e25b7c6d502dd 0x205259bc593166e 0x274c3354b7181e6)))) (q (q (q (w 0x2dd631f8ae896e7 0x2d9e2e8853116cd 0x17ec5bbc4750a9d 0x15e43c387db0f42) (w 0x164c12985cf0ab2 0xf3c5b388af0be2 0xf2c2e8864309b2 0x277445347879166)) (q (w 0xa8415d84d496cf 0x2dee23a854a96f3 0x22ca5bec1c10aa5 0x215c29c8b7f966e) (w 0x26ae4d585789703 0x22423784750b26 0x30c1e780151702 0x187c2ac84dd09b2))) (q (q (w 0x2dd445c87870c36 0x22b445985d110ea 0x2e061ac88a48f0f 0x215c4ee8393114e) (w 0x2e161c388a49707 0x17ec3d3cb350f4d 0x15e42c88666966b 0x164c23f89aa970f)) (q (w 0x1f641ac86ba9713 0xe4c34588a7114a 0x19ea35dc85713ba 0x27123eec68b0fba) (w 0x148441b4b8b8476 0x2e3e1f684d8971b 0x3c11e47878f0e 0x1ae43f24b918542)))))) (q (q (q (q (q (w 0x2e56345833d1727 0x1e2433a86570af1 0x1f7c3ed87c70fa2 0x142c3c34b978fb2) (w 0x30c21780148f0f 0x2e6626c84dd07da 0x188a5cdc39310ad 0x1e1c2e088751732)) (q (w 0x1c2639687088f0f 0x1cb634582d50fca 0x2e7626c802d09b9 0x2e7e237802908d5) (w 0x1a2a5d0c9910a8d 0x2e743c34b97972e 0x2e8e01384728f0f 0x2bd25d2cadf07ce))) (q (q (w 0x1a2c42b87e50256 0xae445282a1072e 0x21d43408351067e 0xd8419c4af584fa) (w 0x17ec3bd8546974f 0xd361a6823c8ef7 0x8025d4c2530be1 0x158c5a7858905ce)) (q (w 0x2eae0f185f0969f 0x2db41e584dd169e 0x186c321862310ea 0x2ba23c3c7870ac6) (w 0x22e431f861b0ac6 0x2e3a3c3c7870d2a 0x18945b24b4f973a 0x22ec347861b16db)))) (q (q (q (w 0x1fc40428856971f 0x2ba459b88b8975b 0x22cc347846b079e 0x22e44b08b88966f) (w 0x1a3c59b88ab15d2 0x261c0b84b379166 0x4ac24381970a96 0x22403e88570fe2)) (q (w 0x11bc5cf806d002a 0x261e452853110ea 0x15642988617166d 0x6641c488a6966f) (w 0x2cdc5b6861e9713 0x113c22585d1171e 0x22ec28d85310d1e 0x2cde3c383cd0bc6))) (q (q (w 0x113c59b854f115d 0x153a59bc787079a 0x2ebe1e68b8f889e 0x22b21a6c0590699) (w 0x112c59b8bb18a16 0x2e4259bc787079a 0x162401781f71716 0x7a432985a50b0e)) (q (w 0x186c31185cf057a 0x178c2f38b370ac6 0x21d43c383cd0896 0x2ba434d8b6c8f0f) (w 0x27b42a54b378ba2 0x229c09581990a06 0xe5c1c488a510ae 0x215a5b6c531071e))))) (q (q (q (q (w 0x146c59b4b918332 0x2cde29885e31176 0x2ece1e684cf15d1 0x1dea59bc787166e) (w 0x1fc42ac8487172e 0x5411d807d0b9e 0x2e7c1e784b7130e 0x174443a846b08de)) (q (w 0x146c227869b0a62 0x22cc2c985e31176 0x11fc59a477b8f0e 0x14c42e8877b1156) (w 0x22cc45c85930d36 0xf323bdc8af166e 0x1e1c3bd8b378952 0x1dec2258b368ef7))) (q (q (w 0x1dee3c38b4d0f0e 0x20525cbc4a9175d 0x2e3c3bd4bb5837e 0x15e23bdc787166e) (w 0xb6c3354bb78b26 0x162410b866e9773 0xd244e94bbb8b4a 0x7a4320861d0cd6)) (q (w 0x11fc43a8b6d1776 0x179c2e789f71156 0x7a25dec44b089e 0x133c32083cd0bce) (w 0xb6e16d861c977f 0x2f062d281f70b11 0x2c9e31e8b270d01 0x179c2e7834d0a21)))) (q (q (q (w 0x158c25683cd0896 0x2f0e5cb88ae869b 0x2efa399c7330789 0x1e1c3bd85631776) (w 0x2ef41e64bc590ea 0x146c3bd8563093a 0x32c43a8b271176 0x2f1430e84a90f0e)) (q (w 0x2f0c3c3877b0ac6 0x7e400a4bbd8f0e 0x14442d280590b12 0x18742258bbf0b9e) (w 0x12b425c834d079a 0x1e1c43a8bbd115a 0x2e821a6c77b0ac6 0x27dc4558bbd88fe))) (q (q (w 0x2efe45d851b0a62 0x135c2a58185021d 0x16b43ea85870eea 0xb1c33a81e50fa6) (w 0x1f4e31289cb0ca6 0x1a8e2fd86a30ce9 0x162414a83eb0401 0x272e2d681e90b0e)) (q (w 0x21d45b683490541 0x1f4c30e89cb03ca 0x27dc40a88ab08fe 0x146c5df84ef096e) (w 0x113c2f385cf1176 0x21d41e6844b0bc6 0x158c3c3849d0ba2 0x14c41a688b90ef6)))))))) (q (q (q (q (q (q (q (w 0x163a1a6c7870952 0x17ea3bdc587134a 0xd345a647d38b22 0x2e5c3c3434d8f0e) (w 0x22ea1a6c34d115e 0x22e459387878d1e 0xd3643a834d0d2a 0x29f417d81c11029)) (q (w 0x4ac5c149a59146 0x2c9e19b833d1397 0xd342e38421169d 0x2e5e31e867c96db) (w 0x2e5c45d851b1741 0x14c402a846f08ea 0x19d25dfc4210b96 0x15e42c885f31352))) (q (q (w 0x151c23a846b079e 0x1f1c3b987d10f12 0x1a2c3ec87df0fb6 0x2f0e29888b30a36) (w 0x18f458689d50479 0x21d45df8bc31176 0x215a586c4210b96 0x1b40428bbf94a2)) (q (w 0x121c2a2846f0fe2 0x2d5c42b4bc388ea 0x5453380eb16af 0x6ac5b34bc590ea) (w 0x2f263f88bc7832e 0x3c11d89870916 0x1dcc5e1854b178a 0x146c34587d90fb6)))) (q (q (q (w 0x1f6606c84210a62 0x1f6445d863d15d1 0x172c5d28b0d09ba 0x2db42ac834d0842) (w 0x142a3ecc3cd169e 0x1f644568987884a 0x5342a747d9879a 0x1f644578b4f161b)) (q (w 0x2db61e784de8fb3 0x2f0e3478b971175 0x6b40d98a39114d 0x18945744bcb8aa6) (w 0xd345e187d8979b 0x2f3e09585048fb3 0x1f1c3c489610af1 0x171c2ac868b0fbe))) (q (q (w 0x14c41a683cd0842 0x22e42c986950f13 0x79c32947c7915e 0x514063823d0c3e) (w 0x22b42878059002a 0x10845d285cb0f8e 0x19c41e6834d10ea 0x1cde39b83c4828b)) (q (w 0x1f644598145169d 0x215c53384dc828b 0x14e434547c790ea 0x1f843e38bb10fbf) (w 0x1542bc878b0f52 0x11ac2378559079e 0x108424485c70b96 0x1e2e45985930d2a))))) (q (q (q (q (w 0x18943e3c5590c35 0x188c15e865294cf 0x267c3314bd18c36 0x5143c58b4e933f) (w 0x1f6445c83cd069a 0x1e2e0d98552828b 0x1a545a78789115d 0x22cc3ec88b90b26)) (q (w 0xd04026823c8f13 0x172c52b845508de 0xea21a0c4210912 0x2d3a3ecc3050336) (w 0x21d43c486830682 0x51445d83cd069a 0xd0635a83aa828b 0xf344c381451159))) (q (q (w 0x1e2612585e0828b 0xea23bbc7770cb9 0x6a45b34bd394fa 0x6ac5d64bd58326) (w 0x3ac40a4bad8332 0x22925ebc4ef09ba 0x2d76095811f16ba 0x2dca559cab30789)) (q (w 0x542e5823b05ca 0x13745ce80c31732 0xe3c4514b7390ea 0xeac4534bd9914a) (w 0xd2459388a497b7 0xea2593c27d044e 0x27745c188a71452 0x2f7e3be876697bb)))) (q (q (q (w 0x18fc30f834d16e5 0x2e6c4524b73828a 0x2e4e5c9868a97c3 0x185c5ce8b990b8d) (w 0x2dfa30bc34d10ea 0x2f8e45c84d9079e 0x2f8a5f2c9a11165 0x185c311855916e6)) (q (w 0x22b40bf850e8c2f 0x5fe29e8531153e 0x215c28585391159 0x22bc2a78aeb08ca) (w 0x137426c8b4f02fe 0x4845f0417f8c2e 0x35426a4617823e 0x2e4e5c9833897c3))) (q (q (w 0x2de25f1c67d1175 0x2e6400a85cb0476 0x13745ce80c305ca 0x187c0a2834d10ea) (w 0x174219417f82fe 0x2dc25bcc5c90b8e 0x2dc64538a7d060a 0x1a3445d86430cf9)) (q (w 0x2f9e28d8be29733 0x2fa62ac840b0b8d 0x146c3ef898f0a95 0x22e45cc817e8fbf) (w 0x5161a6814516e6 0x5fe3458b170a05 0x263e0638b9d0029 0x2c5e02e84330a1e)))))) (q (q (q (q (q (w 0xa740f185ad15a5 0xfa44e28015047a 0xf2c31f877b162e 0x2b4e02e86230c36) (w 0xd161a2824f0479 0x153a569c87515a5 0x2b4c1e68b178892 0x51450b85630b8e)) (q (w 0x263c5814ad3869a 0x174219862310ea 0x272c5a1498f8796 0x1df43e887670cf2) (w 0x229438687130fb6 0x146c2988349164e 0x1d9e1f284d88e1b 0x263c215870d1159))) (q (q (w 0x189450b86431176 0x171c205861b0c46 0x22bc0a2834d0ac6 0x1c3445d47db95a6) (w 0xf3421288ad0d06 0x189456988af0fb6 0x1741a2840b0c36 0x285c2b186230b8e)) (q (w 0x1c3643a834d028a 0x1741a286830f0d 0x171c38688750c46 0xd340a28563142e) (w 0xd164f1868a828b 0x1182386c07302e1 0x1ea4270874f079e 0x1a2c52887e101b2)))) (q (q (q (w 0x28940b8474f80e6 0x1a5445c47a980e6 0x22e23f0cbc30fb7 0x2e0c1cb818517a6) (w 0x229c42b85530cce 0x12444b1487593ba 0x75c2b2498f88ea 0xa8e0ea82a28acb)) (q (w 0x812100c1d10401 0x75c2b4420583a2 0x8f60e9823c8ad3 0x80a11fc1d3047d) (w 0x754150420383a2 0x272e0ea89d28543 0x2324e9c39d12b1 0x72c11740898112))) (q (q (w 0x8be34a8982811b 0x260231cc5710c71 0xee41ec49818d3e 0x10761dd841c87b3) (w 0x168220dc3bb0835 0x15c431d45a18ada 0x18de2b886368c77 0xa42149c1cd0525)) (q (w 0x7341474291839a 0x7c60e481f0851f 0x1292251c3bd0945 0x72c11644a5877a) (w 0x7ce0e481f2845b 0x157a1ebc3b907ad 0x73c2ae455f839e 0x15860e785608abb))))) (q (q (q (q (w 0x29324c1c53513a1 0x14e44b749d181d6 0x278e2988b4292df 0x2bf24dac69b1369) (w 0x14d44dd4a258d36 0x286634d8a189377 0x2c72526c1d714a9 0x14c45b04a558776)) (q (w 0x2bf629a8b3a95a7 0x28ca3d4c53b0f51 0x14d43ef4a338d26 0x1f1634b87c48fbf) (w 0x1eaa4e1c6991385 0x1ab400347ab8d26 0x1abe35780068d5b 0x1a352c6a5000d))) (q (q (w 0x1aa400346a78d4e 0x1aa636b81da800f 0x76a36bc6d903b5 0x1b740ed46d98db6) (w 0x76e36f81da8db7 0xf1215ac6fd0569 0x1cd41e246dd8e62 0x1a2e3f2868a878b)) (q (w 0x1b2215ac7d50569 0x1f343c046c98efa 0x1bf63e6873a8dbf 0x1baa371c7cd0dc5) (w 0x1f3c37646eb8f9a 0x1cc63e787448ddb 0x1b5a352c7cf0d49 0x1f3c36e46d78f9e)))) (q (q (q (w 0x1a9e3e086a68dbb 0x1cca36cc7c10db1 0x1e7c00347338f82 0x1b6e3cf86da800f) (w 0x1cfa1e2c79f0789 0x1dc43ac47358ee2 0x1ab63b886ac8e77 0x1b0239bc7710e6d)) (q (w 0x1c7c37446c18e3e 0x1bce38f86f28dd3 0x1aba38ec71f0e39 0x74400a46af8e3e) (w 0x7860f0801483a3 0x520ebc1d70029 0x74c00a41c7838e 0x7560ea801483a7))) (q (q (w 0x520efc1df0029 0x224400a471f90aa 0x1d1644c80148e7f 0x523acc8350029) (w 0x225400a4771913a 0x563f780148efb 0x7a2006c00d03d1 0x4c0f440118022)) (q (w 0x7a61df855e8027 0x15822aec3bf0ab9 0x15ac0f4455f877e 0x15762b5855c83d3) (w 0x27222afc56b0abd 0x14cc50c45618d26 0x1e7e34a89628f03 0x2b4a3e0c0591499))))))) (q (q (q (q (q (q (w 0x1a443ef47cd8d22 0x1f5659b81448f9f 0x1f7e30a8b170b8d 0x1d3c345872b10e9) (w 0x6143f88ae90b52 0x153c2a984750926 0x153c24488aa8b53 0x19f445d85a90fcb)) (q (w 0x1f7a2d4c7d5069a 0x16a40a287d5069a 0x1084044846e8b53 0x14e445588570912) (w 0x51425b85a90a6e 0x22b41a687e10faa 0x272a2d4c1450966 0x163c33581ff0692))) (q (q (w 0x74c30e83e90ef6 0x12b425884cf0866 0x285c58b805d079a 0xd342b185c7028a) (w 0x174c5f141ff8b52 0x22d42c985fb0ba2 0x4845d344b183fe 0x1f5616e89ca8b53)) (q (w 0x1f7e0ff85650c35 0x197c42b80fb1349 0x1e944c589790a72 0x164c2e985fb0f42) (w 0x154c346847509ba 0x18fc45d88b90a9e 0x22cc3ef86250c86 0x7fc45a88ad079a)))) (q (q (q (w 0x1fbe1cf865e8fbf 0x281c3e185fd0cee 0x2c445ad898b14a6 0x14840de8836906b) (w 0xf3425487de90ab 0x10b45ce81d48fbf 0x188c063850b164a 0xf343ef84ad1606)) (q (w 0x7523efc1ff0aca 0x12c243ac011001a 0x2c44529854f08ea 0x12c429b87e48963) (w 0x22461ab83a88963 0x22cc45684b10fbd 0x225609088368963 0x12c657484b11171))) (q (q (w 0x12c434a8ae91171 0x22661fb89988963 0x266244ec3050759 0x229a4b1c5990b36) (w 0x12245a749c9970a 0x1c8250cc7df0a9e 0x1d3c4ee4a4d9316 0x14dc4c587a10f3e)) (q (w 0x124c24487f11156 0x22cc45c854f08ea 0x1f7c2a98185115a 0x1e9e3d385fe8f3f) (w 0x2c0e1c38ad392b2 0x19dc28383310b79 0x2d6c3e88a1b0f2a 0x104458188a51316))))) (q (q (q (q (w 0x122445585d30a6e 0x22ec2a784750926 0x22b43ef879f0c7a 0x127431281ff116a) (w 0x1e1a3cfc4b11432 0x1bea50cc7db0c7a 0x28643cf46fb8d5a 0x108c52044b18962)) (q (w 0x28661ac83388f3f 0x1442581cb170a15 0x47419c4b1d884e 0x2c0a59bc357164f) (w 0x1f7c2588b038966 0x153c22787e08963 0x2cee38482d48fbf 0x2d0e30e84cf0c45))) (q (q (w 0x18fc45d868d1171 0x288c0b84b618c86 0x2e160b8885696e7 0x11ac5ccc057086d) (w 0x2bac07f4ba788e2 0x13745ce810505ca 0x187c26a80bf0aa6 0x1d343ca8b32820b)) (q (w 0x11d426c83cf08ba 0x414321854f1176 0x115c59288ad0822 0x15640ff83cd116a) (w 0xe241c382a0820b 0x22ec2e985ff12ae 0x1fc44c58af50f42 0x11d424882bb017e)))) (q (q (q (w 0x22d430f854f09aa 0x41445583cd03fe 0x2ccc3cb8b108577 0x2c3c45d4af5916a) (w 0x22b4285840b15ea 0xaee2ac81ff0576 0x17fc33a885512ad 0x21565d887a10fa2)) (q (w 0x174c57a898b0816 0x22ec23a84910fe2 0x1894321854f0aa6 0x156408288ab0576) (w 0x4160ff83cd116a 0x13641e7834508b9 0x22ac59288ad0822 0x7fc45a854f08ea))) (q (q (w 0x11944c588548577 0x12443bd87f10ba6 0x154c45d84750576 0x1894321863f0a9e) (w 0xf3445a81050c36 0x17ba082c1ff0962 0x215634082bb84b2 0x12a40824bb18cfa)) (q (w 0x2c944564105879a 0x2f0e45585370952 0x2f0c5e9c4a90ecd 0xf3425881ff020a) (w 0x2f0e4ac85fe820b 0xeaa5f5c3670d61 0x14125f6c9591472 0x1484090867b13d2)))))) (q (q (q (q (q (w 0xf3c3bd49e986c2 0xd061ac834097df 0x2ce25f8c3e91481 0x12743e34bf38a42) (w 0x120452985fe8f8f 0x19ec3f889590fae 0x19c43c58bcb0362 0x154c0d68b8d0aa6)) (q (w 0x20dc0de89568faf 0x286c3d08bf30bfe 0x1cc22f874d0e96 0x1fc42e987d710ae) (w 0x154c2a784750926 0x1d8c59c47d78822 0x19c441b8a390a42 0x22d43eb81048ec7))) (q (q (w 0x12745a047d783fe 0x2e3652683ac9683 0x1f5e08287d70fc9 0x229a3f2c1bb0aa9) (w 0x2e023b1c8570ec6 0x27dc4554b81871e 0x1d6a5e5c40b0822 0x345204bf38d5e)) (q (w 0x187a5fac0110026 0x2dcc22f4bf7893a 0x2fe65ae807316e7 0x1e2c453895912d5) (w 0x154c0c28bf910ae 0x22ac20883510fe2 0x124c22784890d06 0x22ec0ff88b508ea)))) (q (q (q (w 0x2dca3ebc1050fae 0x1a0a5b9c0730902 0x1f5c2a74bf98762 0x2fee11489988faf) (w 0x1f7645a85d30fb9 0x1e9a5fec3730d05 0x12cc28547a78ba6 0x1f5c456844917ff)) (q (w 0x112c34147d7820a 0x300e1f58a409803 0x143a3ebc7d70a9d 0x301e08b8c05893a) (w 0x138a604c4490a15 0x11c404480f5096e 0x22ac42b848907ca 0x302e45685370a72))) (q (q (w 0x290407c83eb09c5 0x109c20f8a2d027e 0x302c259850f0a16 0x41625881050fae) (w 0x7fc5d885eb0fc1 0x1f7c08283cd16c2 0x6243d44105820a 0x12c61e7845c83ff)) (q (w 0x2dba3ebcb630cf1 0xea23efc4dd01b2 0xc745fa47e18e56 0x29341d443198632) (w 0x2d8617d865e949b 0x19e42d486090a05 0x1f443878a1b1817 0x4841b0898b16b6))))) (q (q (q (q (w 0x6c40e18762981b 0x303e30486788ec7 0x171a608c5d10d45 0x133c3404c138ba2) (w 0xea426e83511472 0xc145b7872101b2 0x229c40a811f1316 0x6c40e181bf10ae)) (q (w 0xf345958499106e 0x30562a981850a9e 0x229406f828916a1 0xe1c40a88a3134a) (w 0x6140e089dd0712 0xda44f38678934b 0x215a5a8c6270a42 0x1f7e26e87df15d6))) (q (q (w 0x25aa60bc16f10ad 0x1f7c267868106a2 0x229c4ac8b511176 0x154c0c28617134a) (w 0x2e3230bc54f0922 0x229c4ac8815060a 0x185c41b81bd0372 0x154c0c28c150922)) (q (w 0x22dc45c83cd0a9e 0x2ea42e74617820a 0x159c4d2c5c70fbf 0x2d4626c876708ca) (w 0xbb45b8830516d1 0x3642704b69914e 0x167c12389989753 0x17fc33b89cd0b3a)))) (q (q (q (w 0x30563d087d10bf6 0x1e3a60cc6250c19 0x1cdc3ce4c1b8e6e 0xe3c06f88a28f3b) (w 0x307e02b8a40983b 0x13745ce80c11481 0x142c287805b1843 0xf34612c4a71847)) (q (w 0x2b2c5cf8a40984f 0x309c4564c298a12 0x1b5438646178c2e 0x25641828a909857) (w 0x6c440a88a7131e 0x153c0c281af0366 0x22ac29c88570aa6 0x2bac270498f8a6e))) (q (q (w 0x22ac4c788b307ca 0x22b429c88570a6e 0x22e41e68617184a 0x263e1be815e8c2f) (w 0x17744cc4a91906e 0x5045774aeb8bbe 0x30b62e985fa95df 0x30345b78c1d1149)) (q (w 0x16a2606c11f0a42 0x303440a4c1d8d72 0x6c40df883710ae 0x154c0c284991656) (w 0xf342a78105116e 0x30c63a78856985f 0x16a2617cc2f1159 0xea41448721132a))))))))) (q (q (q (q (q (q (q (q (w 0x229c45288a315ee 0xe4c1cb8b83106e 0x59c0d681af0366 0xafc5fa45a9830a) (w 0x19f434085e51867 0x30d63248b070cd6 0x185c61a8c2f1175 0x174c3b14c2f879a)) (q (w 0x153c45584991656 0x2ec23b1c553079a 0x30e645d8c378c92 0x22d41e686170ec6) (w 0x20da3b1c8ad185e 0x7040de8815181a 0x30362d48857030a 0x25641d68ad90c01))) (q (q (w 0x1c843d08c0d114e 0x11d4606c1851316 0x30d445b84911176 0x303445b4c2f8a9e) (w 0x22b42a7849108ea 0x185c3b181050aa6 0x154c0828c2f1872 0xf3430b8763115a)) (q (w 0x303608b85108ec7 0x30943b14c2f8816 0x192433e4763879a 0x30f6205850a9877) (w 0x13724d2c42b1349 0x18943354c3f893a 0x4846054c4185da 0x1ad43004c0b8a42)))) (q (q (q (w 0x30944564c43875a 0x31161e688ab0a6e 0x16a661a85a91175 0x30e41b489e715f1) (w 0x20dc0c285a9116a 0x6cc4ac88a7035a 0x154c456853910ae 0x3114613854f0922)) (q (w 0x22dc1e686170ec6 0x189c5f145a9820a 0x227440a46178c4a 0x6f40dc88a712b2) (w 0xb143274763830a 0x1d8e0dd8762913b 0x1a0a3dac7b50a01 0xaea44ec67d113a))) (q (q (w 0x190c5f38681069a 0x22dc5d082bb879a 0x1cf41ec49e788fe 0x117c2ce801d0dba) (w 0x25e43a8865d12b6 0x145c23f89f90fc6 0x15cc21c88a91162 0x22b420888b917ca)) (q (w 0xf641e184a495f3 0x2dc35787410eb6 0x1404282801d0082 0x1dcc3a589eb12b6) (w 0x104457c85470f02 0x279c23f88731152 0x22e45f28573115a 0x1dec2148c028787))))) (q (q (q (q (w 0x5142b184b70b8e 0x2f941e188b5069a 0x22b44f388b71172 0x1b422f43c39156) (w 0x9944e98411014a 0xdf42ff88b5114e 0x174422985e3089e 0x14745f38681106e)) (q (w 0x1d444ef87a10a8e 0x114e23f87e31316 0xf3c3c0c49d09b1 0x114a57cc95b0a02) (w 0x22ac4f383c30c4a 0x8f42e443c3915a 0x20dc30a8b5f0702 0x114e28e8be70d06))) (q (q (w 0x171a4f3cab30949 0x2f9c22986150852 0xf0e1e188ba88a7 0x2c62559cb5f0d05) (w 0x741ec4b198822 0x11fc22f895b16bf 0xd44120833a9743 0x2c2c34081db114a)) (q (w 0x21cc45886250c56 0x2c2c27c860c9617 0x2e8420884fd0aba 0x1b7439b873d0f06) (w 0x17fc2c9859f0b3a 0x146445488b10bf6 0x1a2c35c847f0a2e 0x1f8c3a889f90652)))) (q (q (q (w 0x2da2585c98b0f42 0x1a0c269898d06fa 0x17445f3889d0c2e 0x20dc45c86031616) (w 0x2f8e45588af0a3a 0xe5c45282891145 0x22bc5f18bbc9807 0x22bc1e188bb1156)) (q (w 0xea445343c3915a 0xd441be8b6917c7 0x2f9c44e868309a6 0x2da628e88371172) (w 0x2da4585c5d11615 0x22e4301868b0e56 0x1abc3a04b698a82 0x12840238c39803a))) (q (q (w 0x14144ad845f1742 0x286c2088b190b7a 0x1f8c3a88b5b0f2a 0x10461c4c4588fe) (w 0x256c22f8ba10942 0x30e623f85010a0a 0x5d2623c0ef09b9 0x215c03b84610042)) (q (w 0x128427f8a55188e 0x1e0c2ae860d093a 0x311461c840d0e6e 0x22c42fd86570b26) (w 0x139427588731152 0x1a2c4d784ef102a 0x2d6c50d89f90652 0x262c3d087e30ea2)))))) (q (q (q (q (q (w 0xdf43414c4588fe 0x6340cc8837114e 0x45c03681829893 0x12741e7850308c2) (w 0x215c0778c4709c2 0x31142e88c4b9892 0x13bc40a847f0a96 0x277c3a88b5b1436)) (q (w 0x15146254c4d8fc6 0x313662688aa9897 0x184a627cb5d0d05 0x2da46264c518ab2) (w 0x2da645c88ad1156 0x152c623816b10ad 0x277c24e850508be 0x1f8c58c8a1b0ea2))) (q (q (w 0x22d40b5c41116b6 0x11fc2778815069a 0x277c625854a989b 0x2d6c3f18a1b0ea2) (w 0x171c20585009897 0x5142b1849d18a7 0x11fc6268c4a98ab 0x22ac2778815115a)) (q (w 0x22ec5b488b71172 0x256c2ba85fa98af 0x1d443d085b91742 0x2d6c3f1898b0f2a) (w 0xd3445a84111743 0x51262cc4eb0ba2 0xaee45b82bb08a6 0x175c1d482ff03b5)))) (q (q (q (w 0x10443458ba10e56 0x229c10382bb116a 0xd441be838117ea 0x31645f386830c8a) (w 0x14fc2a088b710e6 0x1b7439e851d106e 0x22a445885190e6e 0x2f8215dc4eb09ca)) (q (w 0x315a229c6430952 0x22bc1e18b690576 0x22ec45688ab1172 0xf0e24e84e28577) (w 0x2d7a5b4cb2d0a0d 0x1b7422f845d0e7a 0x20525d0c4eb0a7e 0x6a41d44be78352))) (q (q (w 0x22dc3138b6498af 0x197a62dc5d1069a 0x31762cf8601041e 0x183c32f85930ab9) (w 0x31740ed82a9055a 0x177c2ee87370f06 0x13ac27286750cf2 0xca44bc8a0714a6)) (q (w 0x27e45ad8b11177a 0xb5262fc47f0c4e 0x76c05780b505e2 0xf5410481f114aa) (w 0x18045bf857b0bbe 0x1e0c2c9855f0bf6 0x1b7439b88b30dca 0x13942068c550a06))))) (q (q (q (q (w 0x2b1c50d8a5309d6 0x2c445de8b1b0e12 0x11fc34589f916b6 0x22dc0a2849d18b6) (w 0x22a4439851b18be 0x2be45c88b51162 0x317c62ac5d30ce9 0x2d6c503851b0c4e)) (q (w 0x14f422b82ba98c3 0x21cc45c8c6109ee 0x270a631c8b11152 0x6dc0da88a712b2) (w 0x14742778837102a 0x31960c2854b0a9a 0x15741f087810c19 0x18042c986571166))) (q (q (w 0x1e6c3c189550496 0x22a445887330e6e 0x103457c479b87de 0x22e4272847f0f36) (w 0xca45ef875102d6 0x22a44398c6113f2 0x262c6328c631162 0x205423f87e313be)) (q (w 0x294c5de8c4509de 0x2272206c8b91622 0x318c1e486031616 0x262c3f189df18ca) (w 0x318445d840d08fe 0x22c445488731172 0x1e6e10481da881b 0x138426c80c50975)))) (q (q (q (w 0x31161e483e11617 0x318601580f30401 0x158c631c3e10b0d 0x16442c988b318cf) (w 0x5ac52988b50bf6 0x1382634c47f1622 0x31a46264c6b81e6 0x313627788150ba2)) (q (w 0x140c33f8b5d10ad 0x138424e861501de 0x158c5bf83cf09b2 0x2d6c50d88bb0ab2) (w 0x2de423f816b116a 0x319445a82bb078e 0x1f8c4c5816b13be 0x205427b853d08ae))) (q (q (w 0x22dc626847f09de 0x1382626c8b9081a 0xbc432f4c6d87c2 0x8240f881db0c66) (w 0x164c1ea857b0c02 0x21cc45888b316fe 0x294c4fc8979158e 0x158c5bc4c6f9622)) (q (w 0x1b943c1855f18de 0x177c2ee86dd0e6e 0x2bc1e38c690ba2 0x22a4458816b116a) (w 0x139427584f708ae 0x13bc40a840d116e 0x2be626847f1172 0x22d20b5c3c716f1))))))) (q (q (q (q (q (q (w 0x1d5c2524c4d8822 0x31be07784e098d3 0x2d7e22f8b5f08b9 0x2ef2638c3eb136d) (w 0x2dc41d640af815e 0x10444bf88b496e3 0x164c4598ba107c2 0x1d4452985fb0b22)) (q (w 0x14fc62c87e31622 0x22c427586dd0e7a 0x174428b85191152 0x31ce2b185c698b3) (w 0xcec19b812d0521 0xbfc17b81db0482 0x1cac35c83a90756 0x229c5fa82070d16))) (q (q (w 0xe041be837f114a 0x31643418ab306a2 0x22ec28e883710e6 0x103445b85410a36) (w 0x13ac1e286f90e6e 0x146445488b11172 0xd32148c0af0a2e 0x2d7c20888b518ce)) (q (w 0x16442ce86dd0e7a 0x22a445885d10bf6 0x2fbc4ad4c599166 0x171c5bc840b078e) (w 0x2d7c62684570ac6 0x13dc45c88b318b2 0x22c436e873d08fe 0xac431c4bef9152)))) (q (q (q (w 0x164c1178c4d8cc6 0xfbc1e287bb17de 0x277c5298c650576 0x2c444c589790ea2) (w 0x22c423f89f90fc6 0x14f445c84571152 0x146c28b851909ee 0xa4420688b7015e)) (q (w 0x190c254861a815f 0xaee626865c8523 0x16321e2c37d076d 0x191430e440d87c2) (w 0x110421e845c97df 0x11400c86ae989b 0x2d9a62cc46108ba 0x14425b3c18d0346))) (q (q (w 0x10c42884c658266 0x12b40a24c678276 0x6645c14c75879a 0x31e60628a4098ef) (w 0x177c2ff82470ced 0x157430782a703b6 0x19742ce87370f06 0xca43138b1318ba)) (q (w 0x2d6c50389f912f2 0xdaa63dcb1114a6 0x30541d282ad048e 0x30563138b130cee) (w 0x9941d283c5114d 0x31f622383c58bfe 0x14ba63fc37f17e9 0x186a3b6c7330eda))))) (q (q (q (q (w 0x2e42514c81893a 0x3082641c60f0c1a 0x3216285850f0862 0x144425a813b1481) (w 0x109c6104c878a16 0x1072644c50b0a1e 0x322e230845d008a 0x308a646c44d0141)) (q (w 0x30542ff4c238966 0x31ec39985d30e32 0x11fc2a6822f0b3a 0x308c45b86270cba) (w 0x22c429585270a46 0x22b445c88731152 0x27e44bc898b015e 0x1f8c4ef8b5b140e))) (q (q (w 0x1db2117cb1114a6 0x16745b3883718fa 0x22c44c6865d05da 0x294c4fc89791152) (w 0x15340c288bb1622 0x2d7a38cc7e313be 0x9a40ed85930e6a 0x1db41be843d114e)) (q (w 0x167c2ce8b67106e 0x1a042e885fb0bfe 0x1c64312862b0c2e 0x1d4443988a91162) (w 0x153445d8b1114a6 0x1c663f189df08fe 0x20dc17685d10789 0x12f42928a71113a)))) (q (q (q (w 0x11fc2a681850e32 0x27e44bc88b90c06 0x2c4452987e313be 0x8be057822f1176) (w 0xf164568c23116d 0x2f1407c80f116ad 0x2bc11783c48e33 0x29041f089b6845f)) (q (w 0xf162128431079a 0x2e842058c71190d 0x139445488b11166 0x29024c6c4ef102a) (w 0x32144db8a71896a 0x3c46434b578862 0x322c1e784e116ae 0x14fc4c6855b116a))) (q (q (w 0x22a445887330e8e 0x13bc40a84eb09ca 0x14ac41b8527115a 0x1f8c19487511906) (w 0x189c505875513f2 0x13ac45488b10a4e 0x41ec498d89ca 0x1cf43a3841d1916)) (q (w 0x13ac36e87331742 0x321a000c53f09ca 0x313441b83cf136e 0x12d41e280010a52) (w 0x22a445885af190a 0x22cc61284ef102a 0x3bc60b4001915a 0x16dc5ca4bc581b2)))))) (q (q (q (q (q (w 0x2dbc62c828d0c26 0x2bbc0a38857114a 0x13841e783eb1482 0x127425a8117178a) (w 0x2e84205850b0a22 0x21cc45488b10e72 0x14fc2a084e509d6 0x1a2c4d784ef102a)) (q (w 0x1f8c3a889f90652 0xa141164ba19166 0x90430886ed03b6 0x167c39e87350086) (w 0x2d7c2de849d0cae 0x2c942fd85ff08be 0x2e8421c8447087a 0x21cc4588001116a))) (q (q (w 0xca429f84eb08ae 0x1d445ad879513f2 0x8bc5888a530fc6 0x605788ad1172) (w 0x17ec30084470f11 0x16bc376c5930b7b 0x1cd645c88a91162 0x16e23c4c3cf09c1)) (q (w 0x1e6a5d0c447087a 0x15ec2fd86010bae 0x1d54641862b0cae 0x156c5d087371416) (w 0x294c0008735116a 0x2c4456383290f2a 0x22c44c689f916b6 0x13ac05788731152)))) (q (q (q (w 0x22e4117853f09ca 0x2bc4568c23116e 0x8be5b388368003 0x136239ac6b10f21) (w 0xf8426c47918b02 0x26360008bbc8f37 0x2fca5e2c79b0289 0x18343078c830172)) (q (w 0x15fc01e865703de 0xf3c52088a30af2 0x137426c8b9d01e6 0x139443988a917ae) (w 0x16e25f9c4ef102a 0x1ce4354840f0bb6 0x7b401e86af0d42 0x3c44518a410516))) (q (q (w 0xf3c1ea84e101e6 0x195c31585790af6 0x127425a860d0c26 0x21cc45488b117e6) (w 0x205445684e509d6 0x176e459855b09de 0x17ec1e6859118c5 0x30562e385d10bc6)) (q (w 0x195c2fd85d11139 0xf1460a85590c1a 0x321424e84b5094e 0x22dc45c84ef102a) (w 0x256c38c8788878b 0x17442e3840b0862 0x22cc2b385930bf6 0x16bc62f88bb078a))))) (q (q (q (q (w 0x22b443988a91162 0xca445c898d015e 0x2c44529875113f2 0x43f189df0a96) (w 0x31521e2c8b708fe 0x30f44ad4c598c4e 0x58261ec4d9079e 0x1fc40a3837300c2)) (q (w 0x65c45288a7106e 0x215c1448199031a 0x3cc07787191146 0x321c1174c5f830a) (w 0xf3c1f5895b0816 0x1cb432c8610845f 0x3640798c5f1146 0x30f424e822f09c2))) (q (q (w 0x13bc40a80af115a 0x1d444fc8329131a 0x11fc3f189df0a96 0xf1445a8c591176) (w 0x45ad8a07116e 0xf1445a85db1172 0x22e44c680af116e 0x1e544fc8329158e)) (q (w 0x4ec561422f96b6 0x256c0c6840b106e 0x311c38c83cf10ae 0x8bc25984dd09b2) (w 0x1f8c3a889df0a96 0x2bc456800108fe 0x22e44c684ef102a 0x4cc03f81828003)))) (q (q (q (w 0x205441b87f101da 0x6145ea81a30356 0x1fe4ee88a710ae 0x2be28880590b9d) (w 0x6140c68a91114d 0x1622117c54d1302 0x1a0a1e2c58f07fe 0xfac27043438686)) (q (w 0x1c0e381816e8bb7 0x2de24c0c387114d 0x1c841d6498d8c2a 0x3c40758a409523) (w 0x31ee1fe854e98b3 0x281263ec1bd0aa5 0x2816287861f022e 0x323e13783030ac1))) (q (q (w 0x25aa648c5b3066d 0x196433c4c9386b2 0x2fb65f688a6992b 0x1f6641b8a390fb1) (w 0x20dc453819f17d9 0x1f645da4a398fe2 0xe9a3ecc8a71472 0x18c4575830304de)) (q (w 0x28e633d86790c66 0x17ea3b1c7630fb1 0x2ed623c87d98bba 0x1a2c39587630aa5) (w 0x1d8e45c8001115e 0x2fb61e483fd1615 0x184264bc0d9187d 0x30bc22f4c99893a)))))))) (q (q (q (q (q (q (q (w 0x6cc42b80730e1a 0x44578553030a 0x1f8c3a886b70ec6 0x47c4564c2f8902) (w 0x215c3f8870d185e 0x6f40d981c3106e 0x22bc3b18553030a 0x1d8e3f186b70002)) (q (w 0x30be0008553115d 0x22bc3b18b8f1139 0x22bc2d483cb0002 0x6cc6184c9b8002) (w 0x61444e85d115a6 0x1fc423a83c9185e 0x326c3b1854f092a 0x2dc23b1c001115e))) (q (q (w 0x215c0d988a712b2 0x12544e787f10e9e 0x1a2c395854f08ea 0x22bc3b181051172) (w 0x661781850002 0x31e23b1cc970a05 0x117c036818301da 0x143c288840b0862)) (q (w 0x6a441b88150266 0xcda076c1850346 0x174414485c9044e 0xe5c35d88a51146) (w 0x1c3c42b8b830726 0x189433446bb96b6 0x2325b8c2ed15a7 0x90436cc6d90dde)))) (q (q (q (w 0xeac023820f05de 0x1cac19b83390752 0xa245ad868b0e1e 0xe4c1cb88a51146) (w 0x22c44ee88a71706 0x16bc42b88b710e6 0x3e42ed4c2f9176 0xf8c07c84e098f3)) (q (w 0x326e2188b3f1482 0x10c459f83ff0585 0x144461284e1084a 0x205457780ef190a) (w 0x30bc42b8bd500fe 0x152a617c00108ae 0x30bc4574c859322 0x18442d189a8985f))) (q (q (w 0x143c580849d079a 0xce41ab88369353 0x30d44d481170266 0x27e45ad83290e1e) (w 0xe5c45288a30512 0x215c4ee88a70726 0x12d464d49a98002 0x326e28785111602)) (q (w 0x228c14483570671 0xe4c1cb88a7114a 0xa343084c9d871a 0x1d1c31286a7193f) (w 0x11846458ae9008a 0x12741e783e312b6 0x2e7429488a509c2 0x5c41b814301f2))))) (q (q (q (q (w 0x152c64d8aef0266 0xca44f089df08fe 0x26a44fc8b110fc6 0x22dc22b88731152) (w 0x42d788ad10ae 0x11fc1a280ec8e8f 0x215c3a389dd114e 0x22b44578c2f115a)) (q (w 0xd1660d85a081db 0x8441fd85230a4e 0x17ec2ff854b0a9a 0x2c443f18a5313be) (w 0x15cc23f85d30e8f 0x432a88a91162 0x184a4d4c8bb116a 0x228c1448339180e))) (q (q (w 0x2e0c1c98397114a 0xca43878c1b90ae 0x22cc2ad89f916b6 0x22d445689a9185f) (w 0x276c33d49a99176 0x276e29583610a96 0x3b445789a9116d 0x7ac1d282d29353)) (q (w 0x19dc45388a30c0e 0xe341cb8c1b0b12 0x17fc2c888571706 0x1c3c5038a530bf6) (w 0x2d6c58886b30652 0x22ec45a85d313f2 0x22ec45a8c2f08fe 0x22bc45688b71352)))) (q (q (q (w 0x8024d4c0ed0ad2 0xe4c6014c1b805e 0x12742058aa09807 0x161a550c50f0a22) (w 0x183a60dc5891836 0x1a0c31283511922 0x16442fd85d10cfa 0x300c5dd88a51836)) (q (w 0x2662617c393072e 0x294c6174ca187f6 0x2d6c58883290e1e 0x30be00088b713f2) (w 0x45c0998c9d106d 0xca438787951542 0x22cc2ad89f916b6 0x15a445b847f185e))) (q (q (w 0x22bc4d488ad116a 0x2f72076c0ed10ae 0x19e4312868b0e56 0x26a65ad8a071706) (w 0x20525eecbbb1835 0x19bc617c8a7063e 0x277c2a581a3033a 0x327623f80010fc6)) (q (w 0x2eec33782df1835 0x109461342df8b12 0x168c2fd85d10b8e 0x328e23f82df0b22) (w 0x152c0c98199185d 0x183431286730cd6 0x16042fd84d9093a 0x27e419480010b22)))))) (q (q (q (q (q (w 0x1f8c4ef8b1114a6 0xb0a617c55908fe 0x46518c2f184a 0x2c4452988bb116e) (w 0xa2c3504c2f915e 0x19cc4518a0b0c22 0x15342a580fd09ce 0x127425a87191482)) (q (w 0x2d5c26c84e1102a 0xf3c1ea83d100ea 0x102c218895b08be 0x17ec5da85d10b8e) (w 0x22c461282c30b22 0x22ec45b88731152 0x30bc459856708fe 0xca44f08a5313be))) (q (q (w 0x44fc8b110fc6 0x30be45680ed115e 0x179c651c0590479 0x318a2f3c5c70b9e) (w 0xf8456b4c638b46 0x109421883cd1482 0x328e1a58ca295af 0x1632652c11d0675)) (q (w 0x176c1f585a30056 0x2b5e2128ad7079a 0x19ac5838a571865 0x156430686250d02) (w 0x30f424e8ad7182a 0x2b5e23f8c35116e 0x30562f28a570d05 0xca44f08a5315ad)))) (q (q (q (w 0x2b5e00089f91622 0x199a653c5e30799 0x16f42c885751832 0x1c642a6854b09ce) (w 0x13642708815093a 0x11741e783d116ae 0x22a4458840b0862 0x173a5abc47f0b5e)) (q (w 0x328e2888c151946 0x27e4194867116ae 0x277c5888a5313c2 0x2d5e00088ad0fc6) (w 0x2d5a654c31f0cdd 0x22dc56b88b30ace 0x2b5e61788ad115e 0x205445385911951))) (q (q (w 0x1e840c981990bf6 0x22a4458898b0e8e 0x13623a3c5730caa 0xd641d44a7194e2) (w 0xd16108834496af 0x445d847f0e8d 0x32ae09b850e985f 0x109c5208cad896a)) (q (w 0x174c6174caf990e 0xd641d54c2f9176 0x30be61788b49963 0x183a659c4cf1649) (w 0x1ac4116862f050a 0x18be43988b10de6 0x1ce4291862d0ce9 0x17fc12085970c5e))))) (q (q (q (q (w 0x103c5a585bb0bf6 0x2bd423f85d3082a 0x1e842ad88a91162 0x27e4194898b0fa2) (w 0x22cc45a8b5b0f2a 0x22bc45b88bb185e 0x15e2317cad701da 0x12741e7860d13f6)) (q (w 0x2dbc06c84dd09c2 0x2b1c0008aa1022e 0x2d6c3ca89f90652 0x2bcc1d446f38ab6) (w 0x20dc65288a493f7 0x2fd42d9838106ee 0x189432583510c1a 0x17ec2e8867d0d06))) (q (q (w 0x8022d9c5910b4a 0x162c015821705c6 0x16cc16f4c2f89c2 0x262c3d08c3d093a) (w 0x27e419487e30ea2 0x18bc23f8b5b0e1e 0x3b456b88b50ad2 0x445788b7115a)) (q (w 0x19bc2e887d285bf 0x229c1be831f0d06 0x64c0cc8837102a 0xb7c45986f3031a) (w 0x22dc4c587a108fe 0x2b5c45a80ed115e 0x3b6456862f0002 0x19a216fc27d05d5)))) (q (q (q (w 0x2d1a2d9c64b061e 0xdd4340462f884a 0x28cc45343758c96 0x6c40d9883712b2) (w 0xb0a334c185035a 0x1fc2379c3c90806 0x1bcc2d484930e9e 0x215c2a78475030a)) (q (w 0x3b445d85530cd2 0x1bac11646698002 0x159c2e64a338d52 0x5dc1c185db049e) (w 0x10943c5814315de 0x1fc43258c3102ae 0x124c580867d0d06 0x11d42a981850bc6))) (q (q (w 0x22b433480010a9e 0x5dc64d414381da 0x12543f889cf1862 0x61422b81430b52) (w 0x22b42a784750aa6 0x5e4618414381da 0x124c22487f10a22 0x153c23a8553030a)) (q (w 0x18322e6c0ed115a 0x156c334c9f90652 0x19bc3128c2f1166 0x100c1fe849d0cce) (w 0x15a42e685a9164a 0x115c2a78143116a 0x22b40768001116e 0x50e039897681db))))))) (q (q (q (q (w 0x311a2e6c5910b0d 0x2f543098815093a 0x1aec60189a90ab2 0x22dc4fc832910ae) (w 0x22bc00080ed0a36 0x2fa430749779176 0x4ac144862513c6 0xe1c18f88a50cd6)) (q (w 0x174440a88a71146 0x1d1c0c981991712 0x1dcc4bb847f0a96 0xca43f18bdf1316) (w 0x22bc45d851b13f2 0x1d1e00080ed116e 0x278c2fd840b1825 0x2294337812b0b22))) (q (q (w 0x20544538387063e 0x11fc2a581930332 0x1e845ef87470ace 0x25dc4c587e30ee6) (w 0x3b445788bb0a36 0x1d8c0b7431f8002 0x17941c086828e8f 0x1a045838c7e8ec7)) (q (w 0x1c842f189fa92ef 0x6a41f0898b079a 0x85c45388150b1a 0x19bc17683190642) (w 0x25dc3258bf50b4a 0x147461a88370ec6 0x1644324866693f7 0x17442f185fb079a)))) (q (q (q (w 0x31145ea88151896 0x6143d08bbd09ee 0x27ec4c587730a96 0xc7c23f800101da) (w 0xc545fa49fb915e 0x17ec2c8866f0b66 0x183a18ac5d10bca 0xea40ed82a914fe)) (q (w 0x205445381a904d2 0x19bc1768321063a 0x17ec45187370b22 0x174418a8b4b0bfe) (w 0x81c43988a91162 0x1bac046833a862b 0x256c3cc841309fa 0x16f42fd83d112aa))) (q (q (w 0xbb4134866f0b22 0x22a445883a90756 0xc7623f85170a32 0xc84209c0370225) (w 0x215c40a87f101de 0x6140cc81a90356 0xd441be88a7063a 0xc545598683114a)) (q (w 0x18943258bf508fe 0x147441b876312ee 0x22bc2d785190a2e 0x1c8418f80010ce2) (w 0x1f8c3a8898b0f42 0x1c3c4fc83290d66 0x22cc45b80ed16b6 0x31593f6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116988373690204239),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(63,8080457604843490779166),(68,113810124980367),(70,1342130966025822218),(87,1058470171944501387),(118,8929007828385638596687),(130,133605763907758),(156,707150362641645626),(161,21269554674675570541391111796107165713),(162,1094503916161794222),(165,981886983952629915),(166,123709286916303),(181,8707921672962785788105),(191,4722789871818260496410),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(244,194621209362531),(248,1324087979945549830),(249,1324114368224616454),(255,24181431293125247895814161),(256,819750800968704134),(257,1035927981128999046),(258,1035927981531652230),(278,1342104577746755594),(279,479159612989568655823380710178697578676255),(286,837765199746654346),(287,1053944578930204810),(327,11289668611578937106450),(328,139104530219221),(329,11289920815357093109778),(336,837769598330101906),(337,1089973376486105234),(343,16617053857906804222971012032785301525),(346,126034796609696959604080660),(349,7627107077052457967525339046019156),(353,1135044011537268948),(365,1099011914909294775),(367,828762947891413043),(394,599234011670951454247284875343),(396,1121502422503899308),(399,623994928482896960240350904399),(403,1116998273120780440),(404,3449203),(416,111528129788918102520889376),(417,139104060137627),(418,2434149150677748508063339809095729),(422,1094505017351143598),(440,851266649557827642),(442,139104932552885),(481,13288783955),(482,127008761258150),(491,1468216364308684806),(492,1468229558448218118),(518,127558852616358),(521,6789163015433339715729),(524,2028463814962558657141726528421898),(525,12175328513094859710474),(526,12175328519691929477130),(553,1139544310682984601),(593,1522266157712302098),(594,1522279351851835410),(600,12323321309246243070026),(686,194620672491619),(687,194621209395299),(688,11806479192865622130736),(690,15705358563),(691,16242229475),(692,16242262243),(720,13282196222757367775272),(724,1013422079767593088),(742,127008761233513),(749,15503376519),(752,2515288693821595292415957181939756),(755,71032730754029767500349595),(779,1062945177692184691),(791,1139539913509396685),(795,13724918087124272185396),(796,13724936101522781667380),(797,13724936103172250435636),(820,4722888963654916227154),(837,28992077918),(848,14351864145614343323654),(849,38690238436163498361454672),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,3023169),(859,3514655),(860,3547451),(861,4766925858348895624244278850191390),(864,3350799),(868,3514653),(869,3383583),(871,2547999),(873,9150593972441799458873),(874,19261292638),(875,14499591230488700059682),(876,262473513392650549699564290058),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(880,120410416038027),(881,3186983),(884,3350823),(886,4103511361706986547238525150220001306152075330),(889,1135044011537080521),(891,3186995),(893,11326598117525976858630),(894,3187015),(895,3383607),(897,2596388618048186500197491214073878),(899,1292563883072208918),(900,3547447),(902,86441664446133808216096785),(903,3416379),(904,3039547),(906,129207784136843),(908,783709357552181281),(910,3350845),(911,711649014735487006),(914,3088705),(916,2892097),(917,3547457),(918,4722789852024635015190),(919,2028448957264014187361744988487686),(920,3219787),(921,14647165200672710262850),(922,13318999609771288756258),(923,14942313105852063088706),(924,15052993570294320398402),(925,3318099),(927,1035908187906162790),(929,3187019),(930,1089951383434608754),(931,856740948849987863269226045466),(933,3383631),(935,38689094575885394032975889),(936,3514703),(938,3187027),(940,702641815480746012),(945,139103992914077),(946,2842911),(947,15503868111),(950,2515266406971510306941989988876316),(952,1116972981198831736),(955,13023977843319485825112),(957,1117019716349132998),(958,1053922586415644778),(960,1622099),(963,16912859265),(964,1228871),(965,15101075615),(968,128108608643282),(969,3383659),(970,3416427),(971,3481963),(973,15503868105),(974,13466573579955298959426),(975,7637875396051473678470),(979,4722929491653247500336),(980,24181431293125797785845777),(981,4594123670027436115289446492514289964676554786),(983,3383667),(984,3416435),(985,8634058125027579117706),(986,287236849347507371761057022026),(992,1090000867430719627),(994,299612622926008835875686055961),(995,134156726853715),(998,563003285842886688),(999,4612122917624390877215),(1001,1657452764567797840),(1002,837771247530205330),(1003,4722929496601049923644),(1004,13577380167728990126157),(1005,16644423809),(1006,70728580490922935733420092),(1007,9298226495469085360330),(1008,15975456864322930016288),(1009,28723642462),(1010,123709018054801),(1015,930969599633468175431185702961),(1033,684627416971264024),(1050,316950433453554850310979829825),(1066,1139544862050042060),(1082,810746350761476242),(1084,819735405792378934),(1086,837749804301860922),(1088,12885680192),(1090,927821796849270862),(1092,981864992377716826),(1094,8264852994036614611039),(1096,96718788228419618752167965),(1098,783712103176822811),(1100,16617155289764583561958767352223170594),(1102,1139547061408858324),(1104,1134987379708313724),(1193,16309248198),(1194,13429788191944845393964),(1195,105564793610257),(1196,105564794388529),(1197,1504255607157899334),(1198,196819561537571),(1199,113813011112078),(1200,1720391),(1201,20106703344301110340738612848971055138),(1202,3383655),(1203,2629919),(1204,1117019166458323040),(1205,4722789856972772868128),(1206,10589007594799740878880),(1207,10551947470165694996502),(1208,5801383230797183359292692140400662),(1209,932357836364718222),(1210,932357836364963985),(1212,3449209),(1213,11806344084876599492625),(1214,8264979067335235330075),(1215,1094503917638443206),(1216,12550783040),(1217,10551974489564368805902),(1218,8486484160886587252763),(1219,129207314825421),(1220,13023824671998182866958),(1221,27717009502),(1222,606664070201299591987203784908),(1223,9334921783996583198868),(1224,23690477662),(1225,4722803383716452892704),(1226,3383611),(1227,120406859243667),(1228,2028448957264014187371642338213922),(1229,3481959),(1230,1914086473058533414),(1231,4722911475605470642232),(1232,4722911482203144437848),(1233,129207314825423),(1234,9298217483321558556876),(1235,936862535235330183),(1236,616546732560202097775150891038),(1237,38689611192819047526432838),(1238,116562259992721),(1239,3547423),(1240,6490910862178492698276088439570464),(1241,2515288693821595256373964144181282),(1242,12986944728738331566097),(1243,13288808583),(1244,86441664500191847218667534),(1245,86441775180659589822799886),(1246,123159933337695),(1247,1008885485730537503),(1248,111225898316013242266624048),(1249,1020099165956288421698866642976),(1250,1094477525801844870),(1251,11437526296992653131814),(1252,11677466682),(1253,837771247731761298),(1254,14020088512500382261301),(1255,14027399318),(1256,14295441555),(1257,95667175825457),(1258,139104596893867),(1259,2629947),(1260,725165861937872960),(1261,2596457946921811380661609713369117),(1262,1581086),(1263,3514721),(1264,3481935),(1265,12765709902292852490266),(1266,14056995480657136648224),(1267,282280555201983913344918634514),(1268,316950432973840415854866948125),(1269,3383643),(1270,2892123),(1271,2842939),(1272,2580767),(1273,864771402066083904),(1274,1008886590141939808),(1275,127007553347786),(1276,28186771550),(1277,599234011929431076551636271183),(1278,120410416455834),(1279,16711614569),(1280,8634112159971199967296),(1281,2629943),(1282,94909679945351480543248443),(1283,3416445),(1284,11548112178695171801122),(1285,14315123807345938333762),(1286,139104933011640),(1287,950373334385877134),(1288,14698070163),(1289,2580791),(1290,1139547611231699122),(1291,1094504467595583658),(1292,11585118263981107462170),(1293,3416411),(1294,114363102470286),(1295,139104933011688),(1296,16644571265),(1297,2744607),(1298,12986944728738331623441),(1299,16644833409),(1300,16712106041),(1301,62871780463815627174445190),(1302,113261375897695),(1303,120410617798795),(1304,1134992872366907451),(1305,247605539200120032794440384522),(1306,8486340029205837258813),(1307,8929061886975671803965),(1308,4237577170420660731495846063642204999273381922),(1309,1117012564959494239),(1310,1612355193964904486),(1311,1117005967889727583),(1312,95667310641286),(1313,1035951070201561183),(1314,8633787858466026315806),(1315,8929278060856559296542),(1316,8634085096041432768608),(1317,73148646171804746002489439),(1318,4722789856972772933664),(1319,8486340030308973068315),(1320,4722789838828884639758),(1321,3481969),(1322,2028466290842674116885172300431366),(1323,129206173802669),(1324,138554371612844),(1325,123159598211216),(1326,114363101986951),(1327,8265073677015761084511),(1328,3039601),(1329,120410684883144),(1330,3039543),(1331,133604756594787),(1332,113812742193233),(1333,2332712332674627857776404397793306),(1334,119860593279071),(1335,2028404384168011861222355525255174),(1336,986397181723361414),(1337,9298275992726473170974),(1338,35063091961344752762634262),(1339,936862532081139847),(1340,13651153631026661179442),(1341,1116976274834137143),(1342,864791195691196473),(1344,1058466322848465038),(1345,1400683263504826418),(1346,129207784038539),(1347,96718788480624496352821280),(1348,13872528070709252653112),(1349,123159128031327),(1350,1058469071358771295),(1351,16980476021),(1352,15200693613226860347424),(1353,16980541501),(1354,16979501117),(1355,1008893188150911000),(1356,7084261359569871495198),(1357,1008906382693097526),(1358,13651108582383788974135),(1359,123156980547679),(1360,916185046192895401651203825762),(1361,8265073677015761117279),(1362,16980082805),(1363,120410617634963),(1364,1053965468711075935),(1365,16980476085),(1366,11585073225236054728730),(1367,119858445164639),(1368,1950091627960090666),(1369,76473265796096880548749403),(1370,1058466323049865370),(1371,139104932765884),(1372,14020102025498220789820),(1373,9150449786876590481433),(1374,12886204480),(1375,13893181590),(1376,123708951322774),(1377,133605361270938),(1378,13577380167729191452720),(1379,3449191),(1380,127007486197902),(1381,114363102093451),(1382,116562125750471),(1383,7084252354570109820987),(1384,12885426206),(1385,136904768422005),(1386,14094131347),(1388,16710967353),(1389,15638208713),(1390,864790646137094288),(1391,115462613680263),(1392,123709286867094),(1393,10403102867),(1394,7748497287308752535616),(1395,115462748365003),(1396,136905574105288),(1397,2535571101611267883558907536539682),(1398,1135036313881944266),(1399,986383986577334406),(1400,16616688732438838669006218255830958086),(1401,16980475965),(1402,70728580490922936001871946),(1403,819750799894126649),(1404,856755456070512711014550200394),(1405,123159128162399),(1406,316941969755170267668999782422),(1407,16309248150),(1408,129207314784410),(1409,133605764063437),(1410,1058466322915647686),(1411,16712106153),(1412,316932297167909149824252117014),(1413,133055538430150),(1414,15101231311),(1415,1139544862452498635),(1416,28455207006),(1417,38690238458685344117882936),(1418,4722803383716721393696),(1419,15101173963),(1420,38689574254288856049926223),(1421,563003285842837578),(1422,120410281820299),(1423,127007620407462),(1424,1292566082363932698),(1425,139104597024941),(1426,1053962723422486732),(1427,11584825526706189361181),(1428,11806479192865420607517),(1429,123709354000541),(1430,7505387856700126030729720984199195),(1431,2596457946921700691196017059119164),(1432,1098995420422660244),(1433,1630371791766306890),(1434,576520132911415376),(1435,11584848044704326213661),(1436,856686849419560108616812060701),(1437,1950089428668399638),(1438,86441664356061815668711446),(1439,7785453852792479875210),(1440,127007485771859),(1441,133605831123122),(1442,792339660002100404506197426208),(1443,1139539913509281994),(1444,1139539913509298381),(1445,13577380158383074320457),(1446,133604824170586),(1447,126457931743432),(1448,76171255918314688609902796),(1449,13577380158383141429327),(1450,871548476862227118711013711904),(1451,96718788498638895130804256),(1452,38689094625413994817773590),(1453,27918336094),(1454,9334903777290224918555),(1455,827042477460491789297842208840),(1456,113643749955257345633607705),(1457,25569525854),(1458,4722929496601989464156),(1459,95664021446685),(1460,503678057627796674783938580335646133010491),(1461,15200693646216236204092),(1462,14094090311),(1463,4722789838828884672534),(1464,136904767873081),(1465,28412671679791398406799377),(1466,1121529913314812104),(1467,1843281),(1468,8707921672962785788108),(1469,106393183441624262893076512),(1470,15101075609),(1471,69519654671306107803910214),(1472,824254397709557821),(1473,95665900724254),(1474,86444616281004057234194446),(1475,13208990287230585815110),(1477,8966176068551625236614),(1478,4722789856972504432672),(1479,15906644173),(1480,783713203091152929),(1481,4722789854223926706202),(1482,4722789853673566847002),(1483,139104933011692),(1484,1053962173263995023),(1485,12550783006),(1486,1720455),(1487,114363102478471),(1488,1630361895557636173),(1489,932356186828890247),(1490,115462614106247),(1491,8634058125577939419334),(1492,1622039),(1493,138554371571881),(1494,7637735751472508313633),(1495,130307229122760),(1496,139104597393612),(1497,1121522765214089416),(1498,13577380167728990117965),(1499,1612355193965133894),(1500,136905573720243),(1501,136904701657257),(1502,4722803383716721393743),(1503,52594102900876092815622158),(1504,1121523315976364201),(1505,111228259737975697131274320),(1506,1094503917571162286),(1507,95664021446673),(1508,95667176087585),(1509,8523332606440998920267),(1510,136904634335349),(1511,104575551798932479471476767),(1512,9298276039463033012434),(1513,133606166667471),(1514,95664021446681),(1515,7748416218115399753817),(1516,11677417526),(1517,96721149902591346377883680),(1518,9187523510829667762350),(1519,3514715),(1520,1098995421160906905),(1521,96721149902591346377949216),(1522,69519654671306109011869784),(1523,783709904556269601),(1525,1012672734756945604285477224482),(1526,133055538405577),(1527,1139544311555596466),(1528,8523328116589763641482),(1529,503677390255537157385878224133682094620761),(1530,98967724851368),(1531,134156727500883),(1532,139104060186785),(1533,145657470096019569166547312004427082432546),(1534,139104060186811),(1535,16309248202),(1536,139101979893948),(1537,95668182868019),(1538,14698102867),(1539,14697521179),(1540,120410617815245),(1541,517286693199637728055689100903967571271709),(1542,14698496027),(1543,940873120095320660024565923891),(1544,71633577741663380322353232),(1546,139103993151661),(1547,86444616281004057234194454),(1548,1666466560019808338),(1549,8560329705972183711912),(1550,15975443367817631907869),(1551,914326391666892934),(1552,115460399128714),(1553,16309248174),(1554,14698586286),(1555,120410215088302),(1556,66196474086762586370695314),(1557,38689094571355955815202833),(1558,13577380167729191649360),(1561,851282046076944552),(1562,1139547610694721710),(1563,1139547610627612876),(1564,31608697288275768628423763933222192532570883244066),(1565,139104932954325),(1567,1228883),(1568,16711065657),(1569,38689463510759173253365792),(1570,133056410894537),(1571,14094164121),(1572,9335115446473114001439),(1573,23112626365091444048040947848731360804801396473935),(1574,12322848430735546228806),(1575,9335115446472711331867),(1576,1666456664415027250),(1577,856725842479827993193997885522),(1578,14020102025498824892508),(1579,96718788372538105631539225),(1580,95667780509834),(1581,4807512968336621043403290703544412),(1582,113652604423940673194557481),(1583,5131991900054998150848756775804961),(1584,783718705347633303),(1585,136904701657289),(1586,120410080534685),(1587,129207314391179),(1588,1801502528748806162),(1589,13289054361),(1590,15503794326),(1591,13288857753),(1592,15503401095),(1593,1094504467595583690),(1594,8966176086145489240238),(1595,6420029940935021797409),(1596,15503450247),(1597,15101141191),(1598,15101075613),(1600,134156727894099),(1601,111838108835827811588194388),(1602,4722803383716721328160),(1603,986399380746772614),(1604,120410617782446),(1605,6775141880085588885621298107613254),(1606,62871706699349633019265160),(1607,11806479223652350386217),(1608,94904698711896048877920306),(1609,38690238337060664039047200),(1610,940873120095347681622732800057),(1611,679959),(1612,1666447868389384242),(1614,574456771224373067639014678557),(1615,13651113095329265180691),(1616,17448145906016103238116823905534804002),(1617,9335110971468977619118),(1619,1139541013624946888),(1620,136904768495769),(1621,120410617389203),(1622,14698127507),(1623,986401030014214278),(1624,96718788498638895130738720),(1625,9039958558841304105164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc76453832117cd 0x192c2d9c31917ea 0x17ec2c886670cde 0x1e722dec5d10bca) (w 0x10e44aa84e709da 0x312c1e6824b102a 0x16442d386010bf6 0x1e8433888a91162)) (q (w 0x152c0c28bbd0002 0x3b44c5877308fe 0x1e665f388a68dd7 0x1bac33783190639) (w 0x1dcc23f854b17ea 0x432586491316 0x159c0b585aa863b 0x32743b1883682d7))) (q (q (w 0x16bc18e81e302d6 0x11fc3b9854b0b7a 0x1e8418a845709ee 0xc7c4fd80ed1316) (w 0x5aa18ec001115e 0x16f418e8667160e 0x1e8418a847f0a96 0xc7c4fd898b0ee6)) (q (w 0x13dc0008457115e 0xf2c2d4416b81da 0xd0430043158792 0x2c5c2c085c6863b) (w 0x2c2c1ff85a9171e 0xc5416180ed09ee 0x194218fc16b0002 0xd0657485ab03ca)))) (q (q (q (w 0xb0c58583ff063e 0xc5400080ed09ee 0x1e2c4ab431f82d6 0x1d3c3d088570c02) (w 0x1fc42a981851316 0x16a42a784750926 0x13dc585859107fe 0x16f60b5831501da)) (q (w 0x6141da835117c5 0x16a42f185530d06 0x2d14453465185da 0x19445f6854e8dd7) (w 0x3b427b898b0e42 0xc7c2de80010cde 0x1814351416b82d6 0x104457a847f0ba6))) (q (q (w 0x22dc076851b1632 0x315218fc591116a 0x1f442dec6670c4a 0x146c45a80011316) (w 0x22bc45d831f01da 0xe045fa431f82d6 0x20dc341860586fe 0xfcc61c46518a3a)) (q (w 0x17ec2e88651177a 0x15cc2d2847f12b6 0x104400088731152 0x1e842c8831f115e) (w 0x1f8c5ef87511316 0x22dc076816b116a 0x8ac25086ae8d47 0x2acc39c88a516d2))))) (q (q (q (q (w 0x22a445885190a2e 0x16e42e885bf10e6 0x1d3c3c08b188e9f 0x15e41e783d507a2) (w 0x1e5435188b30ab6 0x2d6c5ef8ac70652 0x104445b87e313f2 0x22bc076816b116a)) (q (w 0x215a351c591063e 0xfd41a2478b9892 0x11fc4ad85ff0bf6 0x195445488b10ba2) (w 0x11d425843458ae6 0x194410b858a8963 0x19bc1a2895b079e 0x229a1a2c5170a32))) (q (q (w 0xc5c188881518ae 0x183c19682891146 0x199c337862505da 0x16fc2e88ab3114a) (w 0xd14459855b0b72 0x1e843a883290f2a 0x1f8c4fc8b5b0e42 0x10442b488b71316)) (q (w 0x22bc076816b116a 0xc7e3518001063e 0x1f8c3a88bdf15f1 0x3b40b588b50822) (w 0x2c2a18fc31f115e 0x1f8c3a8854f0962 0x5ac45a841109ee 0x3b618f831501da)))) (q (q (q (w 0x3ee06c80fb182d 0x147441b86050d01 0x5141ff84de82d7 0x2e044f28678863f) (w 0xc5c45388150352 0x19fa188c2ed0622 0x68c45343458ba2 0x18145fa883706f6)) (q (w 0x37c0b744b1857e 0x162e225850a89bf 0x228a328c47f1859 0x9f406c82dd0e5a) (w 0x3b4176861f063e 0xc6418d879885bb 0x58444a431997ea 0x295c1198251114a))) (q (q (w 0xc64128c1170b96 0x127428185010816 0x22d42e8818505ba 0x11fc32887d30a96) (w 0x1e843b988af0a36 0x22ec3f18bdf1316 0x4583866b0b22 0x6141db88a685bb)) (q (w 0x18042a582650746 0x314a18fc35108fe 0x19e2351c49d0c2a 0xb743128665063e) (w 0x1dcc457851b0002 0x16444c587d10f42 0x2f7c35142dd9176 0x174c45a85d10fc6)))))) (q (q (q (q (q (w 0x262c3e886250cea 0xc7e07688af0a36 0x279c05c80b30e59 0x9442d940b9897e) (w 0x2e428185010816 0x228c18f814507de 0x152c45a81850622 0x11fc5de85d30bba)) (q (w 0x2f7c30188a91162 0x19bc17686410fc6 0x199c31286750ba2 0x43b980ed05ba) (w 0x262c3e888af0a36 0x308c45640b99176 0x2e607680b904a3 0x19ba16ec1991735))) (q (q (w 0x12c41a2431185da 0x1dcc3d0854b0bf6 0x1a0412c8c32863f 0x18f4583866b172e) (w 0x2e600080ed0172 0x3b405c8adb0209 0x115c4c684d8868b 0x158c63145b3878e)) (q (w 0x17442d981048ccb 0x18944c587d10cea 0x22d463d80b901da 0x262c3e886750ba6) (w 0x4141a286670c4a 0x22ec00080b901da 0x1baa2d9c0ed1846 0x154c24a8185037a)))) (q (q (q (w 0xbb44c587210a9e 0x148441b83450cde 0x4142d988bb115a 0x308c00080ed0172) (w 0x2b6c333434581da 0x2e408283450c7a 0x302a000c00101da 0x26e445240b986c2)) (q (w 0x161a076c38713ba 0x12c20c410587ca 0x1066205846a868b 0x16ce03680891709) (w 0x154351c2530479 0x229c2e785c7070e 0x11bc4fb8bad0ace 0x2c6c38c8c3e8dd7))) (q (q (w 0x1e66375840b085e 0xf3c459855b0af1 0x1f4e23589f70f3b 0x12743b3879d09b1) (w 0x1f4c2058b1b0f3b 0x2b1c3cc88b5112b 0x445587cd13f2 0x27445204955916e)) (q (w 0x260c2e788150476 0xf6c0368567079a 0x11ac2378b9f13ee 0x25562c889548477) (w 0x10e42e385d10f55 0x27dc11d88b30ace 0x8ee43988a91162 0x15e457b860b0e59))))) (q (q (q (q (w 0x22cc1e780d918b2 0x12743b384d909ba 0x8ec205842f1636 0xe3c1c388a3114e) (w 0x1d1c1fb812b114a 0x22d43cc89a90a96 0x164400088ab112a 0x1adc4c5877312aa)) (q (w 0x27e456387e317be 0x269c270423b916e 0x8ec45d474787ce 0x1cb430585788477) (w 0x102c45185f31636 0x171c3cc82e10f9e 0xbb42e988b50d76 0x1d9c2b388b30cde))) (q (q (w 0x13641e780011156 0xb0c26784dd01b2 0x19d42e889f9158e 0x189445b898b0fa2) (w 0x8ee45d823b0cce 0xf343ccc64915d1 0x159c2e385e30f57 0x225623589f707b6)) (q (w 0x13641ed8c350799 0x102c2108501093a 0x1e742804955912a 0x32823cec7d30816) (w 0xea41d68b15048e 0x22941c388a70332 0x215c45182890502 0x10e426e8c0305c2)))) (q (q (q (w 0xf34106849d093e 0xf6c2bf860d0c1e 0x22cc585855b079e 0x414312864905da) (w 0x1e742c886670cde 0x22c44aa88b50ad2 0x445588731152 0x262c390823b09ee)) (q (w 0xca456387e317be 0x1e6211dc8b713f2 0x7bc45147998792 0x255e03e847292ab) (w 0x296c58d8c590816 0xf9424e8b0b09c2 0x25de27b88af0ece 0x1fc42458bb316a1))) (q (q (w 0x22ac2b386bb032e 0x1dcc2a588b70002 0x25dc45d84751316 0x152c5ea881517da) (w 0x8ec23a898b0ee6 0x445588af09ee 0x1d7427a46bb9176 0x2c2c1eb84bd0dfa)) (q (w 0x15e401183cf07e6 0x22cc2ad875d8af6 0x22dc455859112ee 0x25de40a84f70caa) (w 0x18944538c770cf1 0x22d24c6c6671952 0x27e456386bb12ee 0x205445d898d0a8e))))))) (q (q (q (q (q (q (w 0x11d43b9854b17aa 0x44c587d10476 0x30d458546bb915e 0x11945a3497787ca) (w 0x269e5f68b0b079a 0x26a64bb85670f32 0x16942708c610b1d 0x215a4f2c3e5020a)) (q (w 0x229c30781991806 0x16443338ca90c4a 0x2794459855b0eba 0x22dc4d488b50ad2) (w 0x22ac5ea88150caa 0xca42a3854b0d76 0x262c4fc8773158e 0x427b823b08ea))) (q (q (w 0x1f4520423b915e 0x1d0c20d46bb8106 0xaac31d47439416 0x19fa3aec60d0c26) (w 0xc6425889a98bca 0x65c4c4854a93f7 0x1aec0c087f110ae 0x11ac239847500da)) (q (w 0x36400088ab0856 0x107c5bd87d29313 0x16443b98ac717aa 0x262c4fc8815079a) (w 0x15a44f28c63020a 0x129c2708989116a 0x22dc3b383e5096a 0x268a4f2c0011156)))) (q (q (q (w 0x30dc1e64a57899e 0x22b44f288ae94ff 0xd2c28a49e58476 0x154520823d096a) (w 0x309a559c74708de 0x2acc651844f0de6 0x10ac2e385cf04a6 0x22ec2de88b49567)) (q (w 0x10b41e78a708b7b 0x1d1c2ad87d30af2 0xf6c64483cc8fa7 0x1924306849d09b2) (w 0x164433385bd0c4a 0x22dc45a855b0fa6 0xf414586ae8b7b 0x1c643a086131146))) (q (q (w 0x13841eb849d01e6 0xf3c1f9802309b2 0x21cc45485790af6 0x183c62f8c3e94e3) (w 0x263431288bb0c1a 0x205453885910cce 0x26362a5854717aa 0x16f256bc7191629)) (q (w 0x2b1c194898d08ea 0x262c4fc87730fa2 0x22ac55988b50ab6 0x16f645b88ad0002) (w 0x16f24c6cc3b0799 0x8ec4f288b30ace 0x307c238423b915e 0x16f61f289f70e8e))))) (q (q (q (q (w 0x19b24f2c0490e85 0x12d42de466d85da 0x5cc42b4ab38ece 0x16f406284e095ef) (w 0x22ac2dec76707ca 0x60457b4af98002 0x227257bc06d01b2 0x1ed258cc3cd0bc6)) (q (w 0x11cc20585c10c2e 0x296c25585590d76 0x311424e8b0b0ef6 0x22dc45c876707ca) (w 0x44558af9115a 0x12ac65346178476 0x316c52084dd1176 0x1bac1ed805515ee))) (q (q (w 0x11ac23785c70b9e 0x1bae00088ab0e8e 0x127426e8bd715ad 0x102c21785011482) (w 0x445587470dd6 0x1bae3f18bdf0d6e 0x10bc3dac71909c1 0x17ec2e885c708ca)) (q (w 0x22ac37584750a96 0x294c3f189df0002 0x22cc2b385931622 0x8ec45c88af0c2e) (w 0xf6c5854617915a 0x15423746eb8792 0x2d1621785cf15af 0x159c1ed8c5b0b8d)))) (q (q (q (w 0x22ac2158ab308d6 0x12d44c44ab38002 0x22ac1f2876709c2 0x30442e349898002) (w 0x262445985670b26 0x22dc3138ab308ea 0x4455842b1172 0x26242b38ca29567)) (q (w 0x22ac2158ab31176 0x185c11d88af0002 0x12ac35d8a5a8c2f 0x26261f287671616) (w 0x13bc2708c591029 0x2d143a38a409567 0x2d460648c28968f 0x2da621589a30a22))) (q (q (w 0x100c11d83e50ef5 0x185c2b4810515f2 0x19e25bdc0011156 0x1cf41eb4b818c4e) (w 0x18a42bd86dd0046 0x2f942c984850906 0x445488b116fe 0x2e164fc8ac71166)) (q (w 0x15c28087190785 0x1c6623584710816 0x1dcc2ad8b850a8d 0x2e2645c88b31316) (w 0x445585930f39 0x27e456387e317be 0x22e445688b71166 0x11ac21687b48f3b)))))) (q (q (q (q (q (w 0x183432b87d28f6b 0x13dc5c48bf3093a 0x156c00088ab0f3a 0x22cc4fc8329158e) (w 0x29c23cec8b71172 0x152c27788150b26 0x43ce84750a8e 0x2b1c4c587730ab6)) (q (w 0x22e445989f90652 0x9042dd479d916e 0x82c0ed85d70bfa 0x18ac331857b0e6e) (w 0x164c24284830c52 0x21cc45488b117ca 0x262c3e187a10ab6 0x2d6c3ca89f9158e))) (q (q (w 0x1e7445a47d39166 0x29c636e873c8f3b 0x22bc30b8b7b0f39 0x9bc358423b8476) (w 0x7b42bd461784d2 0xb2c32f459b8b36 0x215c08b81708f3b 0x2e261be868096f7)) (q (w 0xb744c04b9b906e 0x2606205846e85bb 0x12dc58d8bb38d76 0x1c641ed8145093a) (w 0x5161ed81449637 0x2c6c45687b50966 0x22ec11d87e317be 0x11d42a480011156)))) (q (q (q (w 0x26442a384870fe2 0x2e4445347b5915e 0x29025c8c389072e 0x1f1c2804bbd87be) (w 0x1ef431b47c79666 0x26043e34bd78e6e 0x12cc25b88ad0d76 0x1e5433a86250c36)) (q (w 0x1f8c5ad87d117be 0x22ac2de85651316 0x1fc445a85d30002 0x26442a38475090e) (w 0x8ec45788bb0f6a 0xf342108c728f6b 0x158c3328291069a 0x19ac58389fa8ccb))) (q (q (w 0x18f44c885490f8f 0x2bdc5a085009303 0x1dfc4d784711796 0x27ee1f2877313d6) (w 0x126c42b844f189d 0x2bdc35d8089139e 0x1404281840b08e6 0x27ac3bf89af13f6)) (q (w 0x12dc5a683e50ee6 0xf3224dc767093a 0x1fc4245848f17a6 0x126c4fdcbc70b7a) (w 0x96c050449b915e 0x101c25b867f0d76 0x2ba430d83190962 0x15943358667160e))))) (q (q (q (q (w 0x11d424385bd0fe2 0x26442a48547030a 0x260431e80011156 0x22bc11d88b90f6a) (w 0x12c62c086668633 0x59c0c68b9b0735 0x107c42a8b968f6b 0x11d42de48558c7a)) (q (w 0x22ac4c885471303 0x268a57bc8af0002 0x100c5a34b418966 0x2f144bf877b096e) (w 0x20da5a3c3e50ac6 0x12e442b818d1956 0x140a5a6c6bb010a 0x2dfc09585591902))) (q (q (w 0x1c6453e83cf13ba 0x18943e18bdf0cc6 0x22945f2898b0fc6 0x151c23a8b9105ba) (w 0x445589910a92 0x94612888b30b26 0x1c665f28a6716fd 0x22bc18c8af704a1)) (q (w 0x27ec2a542518476 0x264418cc5bd08ea 0x2f5a4fdc0011156 0x11ba533c2b3098e) (w 0x1aec5208af7885e 0x121c3a387f11737 0x19d25e3c475178b 0x1362533c67b14ce)))) (q (q (q (w 0x26b458d4145828a 0x12a45e3854b1792 0x1f8c5ef8145096e 0x44558b41115a) (w 0x2c6e45d823b115e 0x123c23883df1735 0x122c63a43df8d76 0x10ac35d83df08de)) (q (w 0x26464c88b1a87bf 0x1eec2cb82470db5 0x120c31b85fb0bfe 0x19d453384c70566) (w 0x1f743d087d11696 0x264445a85d31316 0x22c445d89fb1166 0x180c45788731152))) (q (q (w 0x2e5a3ddc2510476 0xe6a4fdc5a3069a 0x21430f89c5053a 0x1fc424e86bb0106) (w 0x2f7c24380ed0a02 0x262c3f1831f0d6e 0x22b403680011156 0x11c4205842b085e)) (q (w 0x2ba41ff840308d6 0x445587c713f6 0x1644583866b115e 0x8ec3dd863d0cce) (w 0x126c18c40ed9172 0x1eec45780011156 0xc6607688b50476 0x102c42a85011159)))))))) (q (q (q (q (q (q (q (w 0x121c3f886bb08da 0x262c3f1831f17be 0x127431e80011156 0x100c30d861d0196) (w 0xc64574856507fe 0x199c583859101da 0x22e43dd863d0cd6 0x2722076c23b115e)) (q (w 0x152c28181990256 0x262c3f1877317be 0x11d445680ef10ae 0x16f44a984e1093a) (w 0x13bc40a83e50ece 0x2e0a077c0011156 0xf5c010801d02e6 0x76c39e82090afa))) (q (q (w 0x91c31987370dba 0x17f433a85450906 0x1f4435b8ac70bf6 0x1f8c4fc87dd0f42) (w 0x264445a85d31316 0x21cc45488b11176 0x164c00084e509d6 0x8ec12880ef1166)) (q (w 0x2792010c0ed115e 0x17ec2818501087e 0x262c3f187a117be 0xc7e21089728633) (w 0x12dc4568bc70631 0x16bc0a2849d0966 0x445588a91162 0x311c3c543198b26)))) (q (q (q (w 0x15ec01183d6887f 0x14042d88b7f0937 0x1b7439e843f093a 0x152c2fd85d10baa) (w 0x22cc2c988a91162 0x2f7c4c587a10ee6 0x44fc8ac70fc6 0x5cc0f78078887f)) (q (w 0x215c451803d0afa 0x3640798c59079e 0x18ce26e84d9188e 0x127425b8bb30a01) (w 0x1fc439c86c10c66 0x11d42a284870906 0x164c45488b1087e 0x13944598319116a))) (q (q (w 0x1f8c5ef86b709d6 0x13bc40a89f9158e 0x22b407780011156 0x94407680211846) (w 0x1372010c23b115e 0x2e6423840ed896e 0x2e9a077c3e513ee 0xae4150423b87b6)) (q (w 0xa3e37c828e84a3 0xd1218cc7370f79 0x1e5452985bb1696 0x156c5ad8b1115ea) (w 0x174c00088a91162 0xfe42bc4345916a 0x159c2f389a4887f 0xf9c23980270bb6))))) (q (q (q (q (w 0x10ac2888c87027a 0xac65783cc8a8b 0x16f4270858f0806 0x22cc1f28105184a) (w 0x148c2a28569068a 0x22b429588370a4e 0x22bc01088bb0a36 0xd1645b80011156)) (q (w 0x16fa1f4c3e908e5 0x308c1a245458456 0x8445d851b115a 0x12e46554345915e) (w 0x10bc4c484728bcf 0x1a12319c5bd07ca 0x133c2e0816f16ba 0x2e74585877b01b2))) (q (q (w 0x25dc23986eb09c2 0x22b41f2877f135e 0x1b0600088ab068a 0x119c52d84bb1749) (w 0x18cc52086c10d76 0x18ce00088ab0b7a 0x11cc2178c791481 0xf9431988570112)) (q (w 0x2f62319c0011156 0x1d9a360c9b91306 0x1be61f284e1018a 0x18ce00088ab0c66) (w 0x22ac31989810a99 0x3ba319c8af0002 0x153423a89f71802 0x262c10c87730c0a)))) (q (q (q (w 0x18cc2b4858f0b0e 0x22bc456851d106e 0x22ac1f28021068a 0x8542c640ef8002) (w 0x18ce24e8766842b 0x1e2e5cd86bb14b9 0x2d7406781b502bd 0x215c3608171102a)) (q (w 0x1352360c06d010a 0x30d445c8be50c4a 0xf6c1e684ab01a2 0x1b0423784710842) (w 0x147441b83450f16 0x1adc00088ab0042 0x1fc42a684750fc6 0x22bc4c58773144a))) (q (q (w 0x15ec011857881a3 0x13e42dc874f0be6 0x19c42ad87d30eba 0x1e543f18bdf1166) (w 0x27e45638b5b0f62 0x22c424287370f7a 0x22bc28c85171152 0x2e1445c44ab8042)) (q (w 0xf3419e8c350c16 0x10841ed80430a0e 0x11bc23886af0816 0x5c44b7806d0032) (w 0x4c408b88a510ae 0x1e2c06880ab026a 0x1fc439c84ab116a 0x15345128475090a)))))) (q (q (q (q (q (w 0x1dcc35b8bdf0e1e 0x22c44c587e316b6 0x14641a288731152 0x8428e88370a2e) (w 0x3bc00088ab115e 0x2aca068c8ad116e 0x30d423988b9085e 0xf942de8b0b1312)) (q (w 0x13ac37640ef915e 0x108444a41318a7e 0x30d437583cd134e 0x262c3d081311172) (w 0x16bc07788b30ace 0x145c33888a91162 0x22ac01088af115a 0xb8c33540ef8002))) (q (q (w 0x1dec10c802b0402 0x161c58584e1099e 0xf943b38c450b1e 0x1d3c07d8954826b) (w 0x127427c84fb09ba 0xfec33386250c1a 0x15e42bf88b90b22 0xd1401088af16fe)) (q (w 0x1f8c5ef86b70ab6 0x2b1c5ad87b10f2a 0x1d7207dc8b313f2 0x8c2bd85930f02) (w 0x1cdc37e87bd07ae 0x3ec1e783f31416 0xd1433888a91162 0x22bc01085170a32)))) (q (q (q (w 0x2d6c3d8855b0002 0x4d445989f9158e 0x34407788b50ad2 0x22dc1a280011156) (w 0x1f0c32e40d1915a 0x3ee3bb854c81df 0x1aec0428b7b0d81 0xdf45ed413580da)) (q (w 0x189430842e386a2 0x1694190866e8957 0x290401385da89f7 0x12d4288847300a6) (w 0x22ac1f289a30856 0x14c23946c18002 0xac20f89fd1482 0x309437c84e1079a))) (q (q (w 0x4142c785bd0806 0x3441f286c10ad2 0x215a360c0011156 0x45c2d98171027e) (w 0x10ac65145b380da 0xd1406880011156 0x30823a7c6c10ace 0x30823aecb511596)) (q (w 0x113c1e64777945e 0x18941fe867d0f03 0x1274284860d08e6 0x16cc3ae8c250eee) (w 0xd142ad87951542 0x1f8c35b8b5b0f62 0x1b04459874f116a 0x445580d1116e))))) (q (q (q (q (w 0x16ce3328b4681a3 0x11d40a284b71789 0x18f438c88b8828b 0x11bc2388b0f079e) (w 0x22ac51287f1026a 0x20dc1a280d10002 0x153423a80210a3a 0x5142a64665915e)) (q (w 0x4455898b0ee6 0x1a0a0a2c0d1115e 0x16e42e885f705c6 0x1b7c23781e90816) (w 0x12143f88a0b026a 0x1e542a68a2508ea 0x2d6c35b89df0e42 0x22a445887e31316))) (q (q (w 0x34430180011156 0x20dc28b8519068a 0x22d445780210a3a 0xb8e45681450ae6) (w 0xf6c1f3879f0799 0x11c42378291096e 0x199451287f1026a 0xd14068851d106e)) (q (w 0x11d400088ab0042 0x1adc4ef88af0a9a 0x51417185650fc6 0x2f9445c4135915a) (w 0x17ba0a2c6250c7a 0x1854100867d03c6 0x100c58f810505d2 0x112421b83cd0012)))) (q (q (q (w 0x6045df42e38952 0x364171847300da 0xf942de876709c2 0x22ac1a280d10b66) (w 0x2c1c0b541818002 0x126c2bc416b8c7a 0x4c42af87a112ca 0x1ac2098c59309d6)) (q (w 0x81c453865f05fe 0x19f4302837d0c4a 0x17ec2e885d70d06 0x27e44c589790f42) (w 0x443985930262 0xd1406886030ce2 0x1ce429f851d106e 0x282c37e86df1166))) (q (q (w 0x145c45888a909d6 0x60401088af0a32 0x3441a2816b1172 0x4d44578021115a) (w 0x198c2fc83ac8263 0x277c4bc87210a9a 0x4d63f189f91316 0x3460988c2301a1)) (q (w 0x107c4fe8b510a15 0xd1c5c988a48263 0x9f42f789fd022e 0x1a0430e835104b2) (w 0x5ae00088ab0cfa 0x6061e684af1955 0x11bc238842d17e1 0x30404b810c85c7))))))) (q (q (q (q (q (q (w 0x1840a7409782ca 0x3541be815f02ca 0x64c0cc8815114e 0x31ba174c18502ce) (w 0x2054174885707ca 0x123c1e68bd505ba 0x147441b8af90916 0x3441a28021115a)) (q (w 0xd1e00088ab115e 0xd1c5ea89d11029 0x2be4245848f079a 0x445588af01a2) (w 0xd1e45780d11792 0x294050821d0c09 0x2b2c0308161043b 0x113410e86828937))) (q (q (w 0x29044e883cd0896 0x11c424d83db07ce 0x25c117421d88de 0x229c067885706fa) (w 0x8745d686bb010a 0x15040c28bd5102a 0x8428e88370a86 0x22ac45780d1068a)) (q (w 0x25e3f189df0002 0x277445c8a7d1511 0x22cc4e882e90f32 0xb745ea88151722) (w 0x27e44bc80d10a82 0x25c245848f079a 0x22bc28e8837068e 0x22ac4568021068a)))) (q (q (q (w 0x22bc0688bc90002 0xd341c085ee812f 0xf34321867d0d02 0xb8a10ec48b091e) (w 0x60623883dd0302 0x2a8453f81371779 0x2dfc19487951172 0x22cc2ad89f916b6)) (q (w 0x126c45a83cf0302 0x6145b4813108e2 0x25c00088ab01a2 0x96c2f74131868a) (w 0x31243da816514ae 0x2e440c289dd06fa 0x2f5440a83cd01aa 0x8be2168a408303))) (q (q (w 0x60c03f851101d2 0x229c1cd81990266 0x4c4245848f0302 0x205416e8b91030a) (w 0x25c00088ab17aa 0x1fe45780d1068a 0x229c09b80cf131d 0x61403f8bad0d76)) (q (w 0x3445ea8815068a 0x445588af012e 0x15940a2816a80ff 0x2d3410e82e307be) (w 0x150403f88b70bce 0x2d9c41b80011156 0x840688345012e 0x3444578bc9115e))))) (q (q (q (q (w 0x22ac18a8b0c8043 0xa4a000c0210002 0x192c33540218dee 0x25e34d88ae80ff) (w 0x3a600080d18a9e 0x19ba098c7870001 0x2e3c5fc41458766 0x229c2a981c30932)) (q (w 0x154a0b5c0010d3a 0x3a40b58403028a 0x1a5434e88b9114e 0x25e0988001012e) (w 0xcea074c6450cfd 0x30d453f41318d72 0x534246868f1176 0x1a6c45780d10912))) (q (q (w 0x600080970fb6 0x1dea04bc1210a05 0x1b4c32f40d18ac6 0xac06281d0828b) (w 0x20e429588d282d7 0x111426482ae8303 0x5540a9820f0492 0x138c2348514843b)) (q (w 0xc144684249896a 0xb762b185ce855f 0x2b7c1f3850908e5 0xba61f384e085c7) (w 0xc562ce859f15d5 0x1aba1a2c6b51589 0xea21a3c123024e 0x19e21cdc2ff06ca)))) (q (q (q (w 0xf7e1b283a90562 0x11a609281290d59 0x21e224dc42112e9 0x12be00680130022) (w 0x11ca264c3991145 0x113c2e544e38116 0x16ce26488588a87 0x16f628880c90a15)) (q (w 0x2162302c37f0d01 0xaea332c8bf071a 0x12442aa42bb8632 0x155634f87e28633) (w 0x1ad60b080bd02c9 0x1b0663985630fbd 0x1c6614b86410c39 0x22321eec3dd0799))) (q (q (w 0x12d456a474f9546 0x1dde1c88a9e8ebb 0x1e023c3c0d91675 0x1e2e58285c7139e) (w 0x11ca0d0c1a11061 0x1e7e54583e714be 0x142a3dac26504c5 0x2b9c4de83cd094e)) (q (w 0x26f41e684a71516 0x122e545848b091e 0x2a2c2378087153d 0x20c23847bb8916) (w 0x1d7444647bd87ce 0x1eec216848b0f7a 0x12d42878a8b137a 0x10b424587bd111a)))))) (q (q (q (q (q (w 0x122e4de8a8b0f76 0x1eee07b80fd1119 0x1f1e3ca87b11541 0x2a7a204c5910811) (w 0x143a3e9ca9b072a 0x1f6e25a875d8eba 0x223426e80c10a29 0x2a2c26c83e7137a)) (q (w 0x1f764de8a8b145e 0x1f74216875d1119 0x2a2c26c83e7137a 0xd061a082c28ebb) (w 0x164c3068a610bf5 0x1f76344886f14e6 0xd023efc6f30799 0x12cc25387df078e))) (q (q (w 0x107c23547df937a 0x2cca3f8c9bd1516 0x17ec3d087930832 0x1fac2438a8b0d12) (w 0x10662e988650916 0x94235842d1119 0xf3427084190812 0x15cc54587df0fe2)) (q (w 0x121c3ee84a7096a 0x174c432848b0fd6 0x21b45258aa910e2 0x1d7424e89bd0966) (w 0x10241ed83408813 0x292c24385d30fba 0x127425984a710da 0x26f45458aa90eba)))) (q (q (q (w 0x15cc24587eb10ca 0x113c5a2440990e2 0xf9c1ed888d079a 0x10665468a8b0b8e) (w 0x94c20c8a591609 0x129c2b385c70b9e 0x26f454584b50966 0x268c54547dd951a)) (q (w 0x15cc20487dd137a 0x9c02a888c8813 0x173c20c878b08e6 0x12d425984a70ace) (w 0x26f45458a8d0a16 0x11cc3cf874e8f17 0x26f425a8a8b0f3f 0x183453282d68fbb))) (q (q (w 0x199c337862505da 0x95410182628fbf 0x192c3f8c38303c6 0x227434183950716) (w 0x2a7c565844f0cfa 0x16402981470276 0xf6c44683cd0a22 0x15cc54587dd07ce)) (q (w 0x129c25984b50812 0xbd44bd47dd937a 0x1f1c1c587231102 0x11c44e787bb1536) (w 0x292c4368aa9011e 0x15cc204878b0966 0x26dc54b81a70a12 0xf6c25a842d111a))))) (q (q (q (q (w 0x1f7420f84a7079a 0x122c3f589bd1516 0x10263ae8a9f10ca 0x2a2c204876710d1) (w 0x21a41f2879e8917 0x122c25a8a8b0812 0x5ac1e24723937a 0x107c2168569079a)) (q (w 0x129c2708723151a 0xf944de848b0966 0x1026545840910d2 0x122e26c816b09c1) (w 0x1e7a391c41f0a15 0x2a2c4de875d096a 0x164416189688f17 0x1a2433885d31356))) (q (q (w 0x26f43ae84b3094e 0x1f1e52184090a6a 0x1ae419c82890fa5 0x18941a8860d0f6e) (w 0x24bc24e867d0d06 0x14d44de875d0966 0x23743e389330812 0x292c2888117028e)) (q (w 0x159c44684191552 0xf3c1f283e71486 0x2a2c23a844f0f16 0x129c1e684b3096a) (w 0x102429a89bd0eba 0x1d1c3a7846e8833 0x1d7425a8a8b0832 0xf6c3cf4419937a)))) (q (q (q (w 0x1d7425a8a8b0832 0x19bc4984419937a 0x1c2416a82ed05f6 0x237414486130f6e) (w 0x2a5c497849d0eee 0x36425a888d136e 0x100c27087bb1536 0x122c58f8a431496)) (q (w 0x129c20f83cd07b6 0x102429a8a8b085a 0x2a344de875d0966 0x2ccc49944098832) (w 0x223420487468e9f 0x12d45458419085a 0x2c22204c9bd0eba 0x30c0ea441985ea))) (q (q (w 0x1dde15e82a08ebb 0x19da3c5c6230c36 0x12cc31145d98bb2 0x186c15e86228f3f) (w 0xa8431147bb8966 0x10623ddc4b30f76 0xd1465844198d12 0x10d4286434584e2)) (q (w 0x1f4e1cc84088f8f 0x161c2c782190401 0x21560d488208fbb 0x43a439c7d31159) (w 0x14c4457488d819e 0x22963e9889590e6 0x171a458c7d3115d 0x22aa351c5cf0d46))))))))) (q (q (q (q (q (q (q (q (w 0x22ce45885330fa6 0x21f2044c0890811 0xf942c748b58512 0x22cc07a80889173) (w 0x22445949558812 0x22409f82488113 0x255420488b3114a 0x43c25380d68113)) (q (w 0xbb417a8813188e 0x9240d18a6a8493 0x75c0f087bb0e8a 0x92643c887d0eb2) (w 0x1f4c12482e31155 0xe4c1cb88b10a66 0x60c0a08133022e 0x2241c68881114a))) (q (q (w 0xf3c2bf42498812 0x145650785148727 0x3e4520842d0282 0x204e1f083cc8aff) (w 0x1024124857f1155 0x22c429988a50fa6 0x3d40c142498112 0x10240448249027e)) (q (w 0xf943ee4089914a 0x1f4c5778aae827f 0x60e3e988af0812 0x1832124c53110e5) (w 0x1c44308457f8ab6 0x60c171824890e7 0x22bc044840902ee 0x29c41eb41838fa6)))) (q (q (q (w 0x1ec430842498772 0x60c216851485c7 0x3e452087d3112a 0xee620487d301ea) (w 0x8ba28ac28905a5 0x22b426e8511096a 0xee4457853105d2 0x250a0c1c1830fa6)) (q (w 0x8be17682fb0cde 0x16321dcc3e509c1 0xffc270489587ca 0xafc1da8322914b) (w 0x2bea1dac66b160e 0x22020c1c7d30306 0x273c11d47d38752 0x5f40c1423b878e))) (q (q (w 0xcda044c0890812 0x2220bec27f06b6 0x156c30741838aa6 0x17941bb867e86b7) (w 0x2c1c4e582b710ea 0x187430d80cb0cd6 0x112c2e744098c7a 0x1204300467f8b92)) (q (w 0x21740cb87f69157 0xe441a648af91e2 0x21d44e582330b92 0x32c583866b056e) (w 0x21a6c61d0c36 0xc8c08485570112 0x100c1c88387114a 0x19ac15b89cb069a))))) (q (q (q (q (w 0x186c0658667160e 0x1a3c2fd42b78c3a 0x22c623f845e869b 0x1a2a459c69b16a5) (w 0x1bc24aac3591562 0x21f24b9c22d0d5a 0x25d60098011001a 0x4c00680110e3d)) (q (w 0x4400989f292ef 0x158c2c74981801a 0x26262b185889307 0x263e11885e50b91) (w 0x264628d851d10a1 0x269e49284ef1041 0x26f646e851d1075 0x232a4e2c41108b9))) (q (q (w 0x114403549c98ab6 0x2fda035c09f014e 0x174c43549cb8c4a 0x124c24a83cc93cb) (w 0xab422088988927 0x19d42fd8247041e 0x125634785fd0cee 0x1c7a33ac13b0a21)) (q (w 0x152a041c07d0106 0x164c2fe489988fe 0x283e01c810c93f7 0x522512c6fd0d51) (w 0x2906285850f00b6 0x2c1a521c3290c25 0xafc3404a4b8c92 0x295e325866b0c96)))) (q (q (q (w 0x141252ec41110c5 0x8c442b4a5f8822 0x2c2c00583ec94c3 0x174c59a4a6b8976) (w 0x2ee430e4a718d1e 0xada53ec5c1056e 0x215a16dc56305b6 0x146c4314a89872a)) (q (w 0xa8400786a29517 0x2e2c4bb81f703ea 0x158c30d86230c82 0x2a362d2858883ef) (w 0x173c54bc23910ad 0x9640b188309537 0x17442f889e904b6 0x30c26e49e990e2))) (q (q (w 0x1c7a550c0cb153f 0x1745508aa387d6 0x298653089769543 0xfac554c4b70e3d) (w 0x1745508623155f 0x10c438f4aa18ac6 0x2a7c55144b98972 0xf345a18431095a)) (q (w 0x158c550867f07c2 0xe4414d8c1a953f 0x17242d689e910b6 0x158c33f83cd1686) (w 0x2eac43788710d1a 0x12a4148861b09a6 0x218c219853700b6 0x19fc1f083cd153e)))))) (q (q (q (q (q (w 0x158c2058aa10b92 0x1b024f4c3e510c2 0x2a7e2b183cb0522 0x2a6e2b189e91535) (w 0x2abc54f8ca717a1 0x2a6c4f48c730ac6 0xbc0fb49e987c2 0x94c4bb85a50b12)) (q (w 0x7de4f4856318e6 0xbc0fa8b8b0479 0x158c4bb85a50b12 0x30743a9402f93d2) (w 0x21940b1895b1062 0x1c7c2a780c7017e 0x2fe13e8861079e 0x2fc0058a890541))) (q (q (w 0xbc127823310b6 0x1094224844d10c6 0xf3433f81f70816 0x27a4320863f07ca) (w 0x2abc1f085630c46 0xa5415b400b90e2 0xa82017c5630c3a 0x186c30e80cb1772)) (q (w 0xa6c15b40bf8ac6 0x2c30e802f017e 0x285a005c9e90ac6 0x2f044bb85e513aa) (w 0x18f4204861d052a 0x29f42e7402f8ac6 0xbc00582350b92 0x215a05fc56313d2)))) (q (q (q (w 0x18fc1e683c503f6 0x25dc11a867f017e 0xbc00582951782 0x2f7205fc56313d2) (w 0x19fc1e685a30722 0x18fc32082a11716 0x2c00780090ac6 0xadc05f89e9005e)) (q (w 0x2fe4f48563017e 0x2fc5a1867f1025 0xbc0058a970ac6 0xf1c360400b93d2) (w 0x187432086450b5a 0x8d43ee8977052a 0x864004805d0472 0x2c4bf85630b1e))) (q (q (w 0x32c0fe871e817f 0x1c6430d861d047a 0x7f411e41f78c82 0x187406582970e3e) (w 0x7f455442338c36 0x191c3228bd110ae 0x163c0f381f70466 0x298405f800b0ac6)) (q (w 0x25fc2b1858f0432 0x1efc31c40bf8016 0x120405187ea83ef 0x1e842fe85fb04ca) (w 0x218c43085371316 0x12e4542842f00a2 0x186c42b81fd0e3e 0x1a5420184070c8a))))) (q (q (q (q (w 0x179443785ad12ee 0x163c10c8591005e 0x17442e7800b12fe 0xbe2b180bf0b92) (w 0x79c0fd83910541 0x194c30e80a390ae 0x163c10c85ad0792 0x17c40f3800b12fe)) (q (w 0x2fc2e4802f0cfe 0x28c5a141fb8ac6 0x17c40fd85a3079a 0x1724005858f12fe) (w 0xbc2b180bf0cfe 0xf2431f80d0805f 0x3462d183cc8147 0x25dc2f280a317a2))) (q (q (w 0x86406582990c36 0x1724005897f0b1e 0xbc2b180bf0cfe 0x25dc2f28652805f) (w 0x79c32285f08147 0x2d0c1e685a30146 0x172433f802f0c3a 0x25fc2c78219017e)) (q (w 0x53a005c5630016 0x10ac237402f80b6 0x2fe043846e8147 0x19bc43741fb8922) (w 0x156c4ce8b108467 0x93e20185ac846b 0xa8a14ac4ef101d 0x32e15e86190196)))) (q (q (q (w 0xa5e1e483cb0931 0xa6e26c83ff169d 0x1dda151c14d08dd 0x137430d80c305ca) (w 0x21b215bcb430952 0x61c26f42e58016 0x1fac0d5886487ff 0x178c3414407937e)) (q (w 0x137e23f88c28973 0x150a30cc11d1071 0x34c08a45438892 0x19161c588a2822b) (w 0x21c35d46478712 0x101e20388ae8ca7 0x32c2041c0850105 0x14e45e740858d26))) (q (q (w 0x1b0600988748d77 0x2ae238cc68d1701 0x14dc59c47778d1e 0x1c3629d870c90eb) (w 0xe6a451c5391371 0x14d42aa439b8d1a 0x226634d88988aab 0x2f5a457c3bd13cd)) (q (w 0x1a6c328499d8ae2 0x1d0e1dd87428ca3 0x25ca1a2c69d0689 0x1a544d049738396) (w 0x26e63468b129343 0x31724dfc53b16e5 0x1a3c18e49d58d2a 0x279e2b78aea863b))))))) (q (q (q (q (q (q (w 0xf7a18ac56d0629 0x15b44b143df8d26 0x3ee34b80fa92c7 0x2d2a41ac68d1069) (w 0x1a3c5da49e98d36 0x22c629988b094c3 0x276a44cc5331131 0x1a4c64949db8d22)) (q (w 0x2556349895494fb 0x25aa376c6950dd9 0x1afc03c4a8586ae 0x124c2a846bf8d4e) (w 0x2a5e2ad857a9513 0x8fa54dc42b0a21 0x8fe2e1805d04a6 0x16b22e1c3ed09c1))) (q (q (w 0xc222c4c589078a 0x2542184c6d70e16 0x7c254fc9450b26 0x1cd42d04aa18dca) (w 0x1ffc240890c8e6b 0x23c045871e9547 0x172433f85f09553 0x25042c9894c955f)) (q (w 0x4400987709563 0x10442834ab3801a 0x2b1620885be9573 0x75a183c3071331) (w 0x266600680110026 0x24520e8c01303a1 0x28ca56fc8070902 0x1b6c38d4aeb8486)))) (q (q (q (w 0x1c6e20185aa8db7 0xfa2577c5930cbd 0x12cc5ce43e9811e 0x46c08c86ae95eb) (w 0x37606e86ae8233 0x1ce208dc13d0a21 0x1924335413d8c2e 0x2bee201866e95f3)) (q (w 0x2c2655782570b91 0x1c62587c6d71541 0x19e238cc68d16c6 0x2f7c3e885031396) (w 0x21aa4e5c7e31316 0xb52005c86d0016 0xe6440a4b138512 0x2c8e59186809637))) (q (q (w 0x45c24e88730679 0x228a439c5110a16 0x74a36ac0730daa 0x221259ac013001a) (w 0x2ce60098011001a 0x228c59dc11d1085 0x104448d4b4182e2 0x4ac59d4b45921a)) (q (w 0x2d1e34b8c849677 0x44009800d13e9 0x2d3634b89929697 0x2d46090812b1061) (w 0x2d4e29b853910c1 0x1ffa5aec11f1075 0x1cfa5b1c18f0326 0x2d9e0088013001a))))) (q (q (q (q (w 0x2c425b4c4b30a1d 0x4741ff4b738d1e 0xbd40c883a896f7 0x3ac07881d296ff) (w 0xc6c18780fe9703 0xa82187c00f0012 0xbdc5c64b83801e 0x96c12b80a4970b)) (q (w 0x2e2e291873684b7 0x1f625c6c36517d5 0x185c3df47d98906 0x149c29187389723) (w 0xac45c886369733 0x2e6e21885ce9723 0x2e2a5aac4eb16a9 0x7c0f94b8b8a4e))) (q (q (w 0xbe417886b0974b 0x2eae04380a285e3 0x7ca5d6c06d08e1 0x17825d9c6a90dc6) (w 0x1e5c2dd45e1888e 0x2ee628d854a976b 0x279a5dec42b0b79 0x9225dfc4e509d6)) (q (w 0x5aa5e0c4e509d6 0x10ac5cf4bc5885a 0x2f2609386a0978f 0x19aa546c1f51519) (w 0x2ed45b94bcb8636 0x4c43454bcf8ba6 0x14d40cc8a4c8263 0x2f4e0c2855297a3)))) (q (q (q (w 0x155a5eac4210b95 0x9c44554bd7830a 0x19ec2da85049157 0x1a3c2438bb897b3) (w 0x2ad609b8ab49773 0x98a5edc0e30d41 0x2f8e0f58bdd844e 0x2b400c83f70e5d)) (q (w 0x19e4222803f099a 0x5c40b785490a96 0x277c3e8815502a6 0x1c4c4ca86c90d6e) (w 0xd8408e852b0672 0x1c0a01fc6910a6a 0x1a4429a812b0a36 0x54e241813c815b))) (q (q (w 0x154a0aac06d17b9 0x18f458344458372 0x25e28e8096899b 0x1aa2389c4c30c75) (w 0xaf4340472f8dc6 0x189464c42bd8572 0x2f9e31e868097cb 0x32125f4c69515dd)) (q (w 0x48c5e44beb8a3a 0x2f6a5f8c6a91793 0x157c2bd4bdb81c2 0x1aa436f855c97e7) (w 0x2fde39d84a297eb 0x1c4e30787130c25 0x1ac436f87bf0aba 0x158c2044bf98d52)))))) (q (q (q (q (q (w 0x1574315860e8813 0x1682600c78303b6 0x9342ff85fd07f2 0x131c0fb4c03848e) (w 0x1d7c27a41f78d62 0x11ec22e4c0b8dba 0x1d2439c841d07a2 0x198c26386389823)) (q (w 0x1fbc4fd46398cbe 0x154a331c6990b26 0x6b42a947ef837e 0x23f43e688ee9827) (w 0x307617b8838982f 0x249237dc6fb0525 0x4ba60fc9510a36 0x1bea097c6a70d8e))) (q (q (w 0xeb2353c1cd016a 0x1bee17986c784da 0xaa41b6c6db06d9 0x19e628d86788db7) (w 0x4ba610c2ef0d51 0x19ba611c07500ee 0x1fea2d3c3cd0b4e 0x1f5a612c48708fe)) (q (w 0xabc40b47d78a36 0x2aec40d42af94f6 0x4459a4a7b94f6 0x2cd63258bca9577) (w 0x1fca5e5c5e317a9 0x172a5eac80905ee 0x134c06b4c278862 0x10444f140bd817a)))) (q (q (q (w 0x202c28d87fc81af 0x2a2e545887089a7 0x1ce2614c91d0ed9 0xc2a292c5290a4a) (w 0x9f45c945298e16 0x216417b8a4c985b 0x10ec2824a4d90de 0x14645ad8c851436)) (q (w 0x1960328160985f 0x22f2618cb8d1731 0x19c0ae4c338256 0x1961c08064986b) (w 0x1ad622a86b5005d 0x30e609d81371109 0x39a189c3130825 0xfe44ce40e78d86))) (q (q (w 0x1b0e03080a08827 0x2e4a35ac6b502c1 0x19043354c3b8512 0x174c489431b8636) (w 0x307660e884e8c83 0x30f646182f7122d 0x2ace25782f71565 0x30fe1c0837f12e9)) (q (w 0x311e34f81a31509 0x31264a5851b1241 0x17361e785cd1165 0x169a1b8c3711079) (w 0x282418645a78f32 0x282624e8512861b 0x21d2625c18d1079 0x105c28348758a3a))))) (q (q (q (q (w 0x21d441d44178252 0x2bbc473487591c6 0x65c3f44c4f91c2 0x26422a4c53831a) (w 0x228c4384099813a 0x6843f54c5591d2 0x63459e41a198a6 0x315e0c4884498a7)) (q (w 0x31660cc81931035 0x316e0cc81a9101d 0x31760c9818d1019 0x3174407819d1061) (w 0x206427788e6833b 0x65c0d3880e98bb 0x1fac0c987e6834f 0x10ac35141a7834e))) (q (q (w 0x1b063608a148d47 0x264a15dc4cb0575 0x31544934c5f88fe 0x23a4095892698ab) (w 0x255e217895698c3 0x1d9c6228bc513ed 0xf94082877b049e 0x133c5854bc58b12)) (q (w 0x742637c3e50ece 0x26a20e8c011001a 0x164c4cf437b86f6 0x193c2f48cb29353) (w 0xaea327c6810d06 0x26843e18483090a 0x164c4c58b4d162a 0x31d608f88da8577)))) (q (q (q (w 0x25bc4214c779076 0x174c5b24c7f967a 0x321e0e985ce9903 0x17b42f5844f04b5) (w 0x2f616380bc84b7 0x30fa048c0911551 0x14dc4e242c786f2 0x17b634e88aa8bd7)) (q (w 0x314a04bc531012d 0x14e420b48ab8a6a 0x1f6634787d8882f 0x27ea4e2c53316a9) (w 0x14c45dc49fb8d2a 0x1cd62b687349553 0x2baa519c1cb1465 0x15bc2f04aeb8396))) (q (q (w 0x2d560da85528bc3 0x1c0a5dcc8ff1851 0x1a7c5e845358a6a 0xfe0c6803e8e07) (w 0x2bc20ecc1d91805 0x1a443eb4af1839a 0x2f4629d8c2a8faf 0x271251cc69d1471)) (q (w 0x1a4433c46978d2e 0x271629b8a5e8cf3 0x2e1252fc6431761 0x1a3c3d34b858d32) (w 0x14c629887d68f4f 0x304229bc5370da9 0x94c55d45338a66 0x1b562e9892c84a7)))))))) (q (q (q (q (q (q (w 0x1f5e4cf89b9153d 0x2ac2147c007051d 0x21923ebc99f0fae 0x6860d087ff18ae) (w 0x922318c6310e71 0x2112558c57b0046 0xf3c5d44c03830e 0x12564f384949753)) (q (w 0x22e41dc82191789 0xd845934219820a 0x2f1663683cc964f 0x218a3cdc79b0799) (w 0x11c2608cb511676 0x74c5574c298ca6 0x3de07b8a109857 0x284662c8c5b10b9))) (q (q (w 0x30fe449890313cd 0x4a57bc07d15ed 0xdc032815f06fe 0x312c42e4013819e) (w 0x2e6e11c8b9a9897 0x20c2629c3950001 0x312e62581a30332 0x315e476819910c1)) (q (w 0x316e47a819910d1 0x23dc4778ab911d9 0x27cc0cc871e9573 0x324e01c80a09913) (w 0x4f264cc0450e85 0x2e4c24284bf054e 0x25c1d48b15185e 0x1474623812117d6)))) (q (q (q (w 0x2f7c4c5872106ae 0x2cc457413d8fc6 0x12ec1e485c297d7 0x7340e786128b87) (w 0x2b5e02e8ad6988f 0x1b1a2e1c5c309b9 0xe6400046c78606 0x327615f83829937)) (q (w 0x31e06380c90c45 0x1a0a650c1991301 0x2241e68341171e 0x218c29d890a9947) (w 0x107c5cf4b5396a6 0x22434485a8973f 0x32942448b9e994b 0xe5407e8089157e))) (q (q (w 0x21a429d8910957f 0x32961ca8a2c973f 0x207a55fc397157e 0x21a2653c80f0a76) (w 0x21c2654c91f0a72 0xba2655c9270a72 0xe5c55f8b5301fa 0x1c7c29d8884957f)) (q (w 0x21c429d8918910b 0x32c6218850a995f 0x32ce38f85391111 0x215e456853910ad) (w 0x22b64108539101d 0x22265ac39510ad 0x12a426e4cb78a9e 0x188a65dc14d1973))))) (q (q (q (q (w 0x144214ec29d096e 0x1e645864147828e 0x2b9e573850a997b 0x2242a7814d094e) (w 0x3de07b8abf110a 0x2afe490853910d5 0xa8a07bc0f71969 0x28bc28884a700a6)) (q (w 0x193a151c089085a 0x22742f781e704b2 0x32920f3cb25094e 0x142a07bc0f70546) (w 0x14ec48a42a3884e 0x2ccc523855b0bdf 0x174c2fd87a10f26 0x14ec489464f8d12))) (q (q (w 0x17bc436479390d6 0x1ebc24e857e8bdf 0x17ec20587a10a16 0x1a242c986270c9e) (w 0x193e2f787930ba6 0xd04523c4a7169d 0x11d43278a3f0de6 0x32bc5cf80890a9e)) (q (w 0x3de07b8cb48c9f 0x3296491853910d9 0x2243cc814d196d 0x32fe2718856996b) (w 0x3da24cc6f30931 0x109c0a340f7872e 0x122c0eb88b8828f 0x15c1cbc3e50df2)))) (q (q (q (w 0x12d45534cc188e2 0x216a553c147110a 0x2c92661c8d90a76 0x14ec3f542a38546) (w 0x32c45924cc58ff6 0x331e253814c9963 0x230a65fc42f197d 0x14ee07b88590a76)) (q (w 0x1f1e00780c10f8d 0x3326440838b1459 0x28b666183911459 0xf1c55383eb0ef5) (w 0x30266048b248ef7 0x1e4c23a83451991 0x30242538493198a 0x79a664c1850112))) (q (q (w 0x79e044889d171e 0xd4430887111559 0x19f434181170c4a 0xf342248b8f0a22) (w 0x1c46144808918c6 0x14441a881171559 0x332e1e384491946 0x2bec06c82ed1625)) (q (w 0x1ae466583cd139e 0x156c30987b70e12 0x32bc0f38711173e 0x17bc14485531992) (w 0x12742b487930a76 0x32dc0448c09094e 0xf8420185868e23 0x163a3bdc77b079a)))))) (q (q (q (q (q (w 0x33262ed83eb0056 0x193c3bd8499154e 0x129c24985690ce2 0x330c0448cb71812) (w 0xd0c288464f8e22 0x318c1e68449171e 0xd408843438112 0x71400680f10642)) (q (w 0x2ff41bc8377017a 0x2a9c6518ae90a22 0x124c1e38449171e 0xdd40448cb70aa6) (w 0x25ec1c38880806b 0x18942bf87b70e56 0x100c57d866705da 0xd0c5cf8035079a))) (q (q (w 0x32bc2a981e7030a 0x17bc3888cc30c9e 0x331424e85690f26 0x32dc60484a70926) (w 0x30444240358112 0x13744c3850f1962 0x89c2e540bd973a 0x2242248b8f10e6)) (q (w 0x79e0e088808223 0x22417d82f7194e 0x1e1c4e743438a76 0x44453c83cd0f6e) (w 0xd0c51686270512 0x154c29d85ef147e 0xd405e84a7093a 0x10621bac089196e)))) (q (q (q (w 0xa244408ca704e2 0x330c0de81b901b2 0x74c1a581490bb6 0x2c041a085cb00b2) (w 0x12643798449171e 0x129c2498cc506ea 0x154c0c280bd096a 0x32dc29d85ef0112)) (q (w 0x2fd21a5c671006a 0x15b42c9862b039e 0x1844309821104d6 0x294c3d885ff0bf6) (w 0x36458987050e02 0x2c641a185d1139e 0x11d43448a3f113a 0x124c66285530b5e))) (q (q (w 0x17bc29d82890112 0x2e3c547811084d7 0x189454141118112 0x36433382ed1626) (w 0xf344e7840315f6 0x17bc144826b0222 0x2f4253849d0a76 0xd465b834b195e)) (q (w 0xdcc3e94035945a 0x197c312868106a2 0x1eb43d2872b12f2 0x2b9c65b41118d12) (w 0x22465b8cc7006a 0x9c46214035806a 0x14e4462426b9102 0xd6a1a1c0f710b2))))) (q (q (q (q (w 0x1ebc4bc857b0f3a 0x17ec3d087a512ca 0x174c65485930ab6 0x15a465b84750432) (w 0xd0c5a98689157e 0xd46528a3b0c4e 0xdce4bd87f48697 0xdd646d853910b5)) (q (w 0x7044ac8a871101 0x9c1cb80ff0116 0xd0c07b80890d12 0x2d4c1f284e10df2) (w 0x16445b04377830a 0x122c4db858d115a 0xf941a186891966 0x1f0c65f8b530df2))) (q (q (w 0x156424e860d0f5e 0x329410c83e50ece 0xde601a8b531476 0xbec17b81e71159) (w 0x22020f3c3430112 0x3641c58b1306e6 0x172411b80891582 0x17ec2e888570b8e)) (q (w 0x1f24395870914a6 0x6140f3865f0f96 0x159c1a186890aa6 0x12441bc8ca90b26) (w 0x32ac313834b08ea 0x22465b8a3b194a 0x1faa1a5c03516a6 0x3fa1b9c7fd0a72)))) (q (q (q (w 0x1384335802b0212 0xf9463786f91172 0xdd21bccb5301ee 0x29d414488570722) (w 0x26ac2c8866f05da 0x137426c80d9079e 0x2ba42ad8625099e 0x15a42e983791952)) (q (w 0xd0c6528689157e 0x53423a86f31956 0x274a20ccb530112 0xecc4408c430f6a) (w 0x3fc0138ac90b8a 0xbb408485910b06 0xde4270866b0cce 0x1a241f28c6f0df2))) (w 0x3de5a9818501ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(3,14794586003383372562438),(5,1040418382992457758),(6,98967590600839),(8,98967590600843),(9,626446022704158281875865084041),(10,657604719695413264),(16,14352080331592878678034),(23,8043694749126906568850),(26,133055605096543),(31,2535548817783202240660741470543901),(50,9334831712004035788945),(53,435806883542358030672054009992),(63,139104932528309),(65,932325396946477086),(66,11806479192865622065184),(68,1835103),(70,1342130966025822218),(72,932341339932188702),(75,12765583798204147130397),(76,8707786551777073176713),(81,1058466322915647630),(86,309514329630138465305336471574),(87,1058470171944501387),(92,63145348290971402350547985950191345693),(94,8670956118424430035039),(95,936862535503962257),(99,133605830647955),(101,134704335896755),(104,1121524415823773900),(107,104576695564622343550132250),(110,1012654900665982928595003260938),(115,14462490561363849658374),(116,1139544312226742453),(118,16308682899),(119,15200693644017212915800),(123,41377130293831232222090646571918811216),(125,299616552193190518950048956448),(130,127558852821199),(136,913676220450328544474118422560),(138,6789217058629136621704),(140,123615100178952994481725446),(141,120410080764061),(151,1825580289944514897476308764278790),(152,4722789854223926640666),(154,316949223642192429954210660384),(156,707150362641645626),(158,174241189181094296528754438424840278114333),(159,8523413689381267292294),(161,21269554674675570541391111796107165713),(162,62478746394127924395127306217507848288),(163,120410282090635),(165,981886983952629915),(166,123709286916303),(169,16617317549041412627748213487919570978),(170,792729752825061391),(181,116009685147786),(190,11585118260682304167978),(191,4722789871818260496410),(192,9297978754050212732982),(193,1310815),(206,711654513232846881),(208,1008893188419747873),(211,711652313672720417),(227,80273610948643),(232,98967590600871),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,111234457636805684796825645),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(243,8043505582546910699577),(244,194621209362531),(248,1324087979945549830),(249,1324114368224616454),(251,2515308503280075520234416035397666),(253,1013423729169260689),(255,24181431293125247895814161),(256,819750800968704134),(257,1035927981128999046),(258,1035927981531652230),(266,1044962120431968425),(268,1117025763998843087),(270,212523165492200682788326650029407069528578917757329434),(278,1342104577746755594),(279,8560325134194445836313),(281,1044936279223894046),(282,38689869460746878073749542),(285,1053962173465305238),(286,837765199746654346),(287,130305752514731),(292,30226244894692669781499910),(295,136355079921832),(296,851282596369686674),(297,130304208887976),(301,9298226494914899878030),(309,475407664549164346975264702481),(327,1338782651207984607975840436797446),(328,139104530219221),(329,11289920815357093109778),(330,5829855740962542395422),(331,117112015798416),(333,128108541395150),(334,133605830877331),(336,837769598330101906),(337,1053962723422486667),(343,1116992773347090489),(346,126034796609696959604080660),(347,133605831123130),(349,174245177351909002993616636807084042108960),(350,16980025523),(353,1135044011537268948),(355,1139514620849135674),(365,9187577560622870356153),(366,1094503917571096746),(367,828762947891413043),(369,1878064824006098994),(370,1058472916629209118),(372,13892763783),(376,123617129618052973334986786),(387,164713282643592123120496281013406914592793),(388,2028399433919380983149711151349784),(390,2434136759790973803798492227059736),(391,9187311814154826997899),(392,16712007737),(393,6752269527285920612497),(394,309521583849251543470790049826),(396,123708950970513),(397,136905506594969),(398,37782769146048201573662752),(399,1058459725644046478),(403,1116998273120780440),(404,3449203),(416,9298280542513173004488),(417,119857371406390),(418,37782879826512643830841361),(419,123615100291544634567647238),(421,1135043461780848735),(422,1657393389597687888),(429,13651113095330943262770),(438,2515266397298923014271456770277404),(440,7084400972808057208860),(441,981871589849817104),(442,981886983952130106),(443,6490943067359082113587063863320671),(444,616567288099619757392005415007),(445,1139544861915488429),(457,1612398074918617126),(459,127007485673606),(461,11806479223652350337056),(474,9187577530932499062936),(476,15503843478),(481,13288783955),(482,127008761258150),(491,1468216364308684806),(492,1468229558448218118),(494,1040448076048335047),(495,114859759342597481028821024),(500,1040445326933483655),(511,86441664338046867269173273),(515,1008911880251637793),(516,9335174031210683621558),(518,127558852616358),(521,2434178864865653283477311055216692),(523,12765628834200420605963),(524,5111783787408431211022796765511775),(525,12175328513094859710474),(526,12175328519691929477130),(543,13208332681419164295238),(546,15100780697),(553,1139544310682984601),(564,122407096840658888262115334),(581,13288923274),(585,123709286916241),(586,284383374490713565741235274140450503101979439223078946),(589,1058459725644292241),(593,1522266157712302098),(594,1522279351851835410),(597,1666466560019677234),(599,819754099772031030),(600,1121530463137849543),(604,139103993176252),(612,12215115830),(614,139104933011625),(617,9298140877039728304144),(623,927841585306673206),(625,932356186829086859),(637,136904701190297),(650,11437499272096421175334),(658,123314123386407213708361757),(660,118479157797546218477649944),(664,563013731606028348),(665,4549806655356813774617112663118893514687528970),(666,316941969902744220258676195350),(667,38688983890906357032017937),(673,129206643695786),(674,13355924648406880313355),(682,235301998436383),(686,194620672491619),(687,194621209395299),(688,11806479192865622130736),(690,15705358563),(691,16242229475),(692,16242262243),(708,1117019716348870822),(709,130306826453197),(717,13208413748962376736809),(720,13282196222757367775272),(723,9335174024061777281193),(724,1013422079767593088),(729,12214255646),(734,14698496147),(737,73148498570856949995421830),(742,111229698818180833809653831),(748,114852675792886373519163437),(749,15503376519),(752,307042076882487431396084695084),(755,133605360902291),(757,12322906976431257542726),(758,1657381842779119633),(770,139104596959389),(779,15089887047994768236578),(780,6715317436811363737627),(791,1139539913509396685),(792,1010196855453372303454191026242),(793,15503843411),(795,13724918087124272185396),(796,7627107077052457967525339045756980),(797,13724936103172250435636),(800,1053955570891857998),(802,12953501750),(803,1581110),(808,13577366647034503503951),(809,113809252556943),(817,931042135182645055383241498685),(818,100059853537310),(820,4722888963654916227154),(822,136905574121529),(826,120410080518283),(828,14020088509750865256508),(831,129207784546474),(837,28992077918),(843,12987052816778052313120),(848,14351864145614343323654),(849,71032730817082911062605962),(850,14499438098204019736582),(851,282270278373146871828672757766),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,39216647955993635042601702099306913932),(859,3514655),(860,3547451),(861,12765561280205473407007),(863,193138594659002634868287946758),(864,76473745663672969002844328),(865,62870046285209169762017416),(867,96718788480624495413166097),(868,3514653),(869,3383583),(871,2547999),(873,9150593972441799458873),(874,1053965466496508000),(875,14499591230488700059682),(876,262473513392650549699564290058),(877,2515266397298923009767857142906908),(878,14499591248083033849922),(879,3187043),(880,120410416038027),(881,3186983),(884,3350823),(885,133055538389193),(886,500916249595990120877827675837286534676546),(889,1135044011537080521),(891,3186995),(893,96718788228417418722279441),(894,3187015),(895,3383607),(897,436884902009831455),(899,1292563883072208918),(900,3547447),(902,10551893412126692425745),(903,3416379),(905,921139219441970303187357696050),(906,129207784136843),(908,4612231017210527318076),(909,128108541386920),(910,3350845),(911,711649014735487006),(913,120410617798861),(914,3088705),(916,2892097),(917,3547457),(918,4722789852024635015190),(919,10884029392041627942946),(920,3219787),(921,14647165200672710262850),(922,297137347494716228791800496162),(923,14942313105852063088706),(924,15052993570294320398402),(925,3318099),(927,1035908187906162790),(929,262473514573395310948597170186),(930,1089951383434608754),(931,13960339591),(933,3383631),(935,109417084843002236905455690),(936,3514703),(938,3187027),(940,702641815480746012),(942,98416425255046),(945,139103992914077),(946,2842911),(947,15503868111),(950,2515266406971510306941989988876316),(952,1116972981198831736),(955,1711436585058926652),(958,1053922586415644778),(960,130306356682952),(964,1228871),(965,8966135548799832473746),(968,128108608643282),(970,3416427),(971,3481963),(972,139104932905173),(973,127007821807820),(975,133605831172274),(979,563008783602286640),(980,24181431293125797785845777),(981,1139547610359103688),(984,3416435),(985,8634058125027579117706),(989,8966135553747634798738),(990,114363102011527),(992,1090000867430719627),(994,299612622926008835875686055961),(995,70730241067229276640829587),(998,563003285842886688),(999,4612122917624390877215),(1002,837771247530205330),(1003,5111781311528204660937307819016248),(1004,1657393389329195085),(1005,1794195),(1006,8523413684433464967302),(1007,616564261504849560192244039702),(1008,15975456864322930016288),(1009,28723642462),(1010,123709018054801),(1015,15100747921),(1016,313091682872998208164800610350533086134406),(1033,127007821758663),(1050,37783396497499936804028481),(1066,8043465016613079097377),(1067,119858445664351),(1082,7018293135022669957784852675117087),(1084,819735405792378934),(1086,837749804301860922),(1088,12885680192),(1092,981864992377716826),(1094,6789122481387425939603),(1096,96718788228419618752167965),(1098,127558852665510),(1100,1585320401323024416),(1102,1139547061408858324),(1104,1134987379708313724),(1105,10551947470165694996494),(1106,15638012054),(1109,10551974491763392094230),(1111,34458075586179676921987090),(1112,1504255607157899278),(1113,1657384043480358991),(1114,56220437682920203387068467),(1116,127008761307302),(1193,16309248198),(1194,4612109392530448465962),(1195,1058459725174284427),(1197,1504255607157899334),(1198,196819561537571),(1199,113813011112078),(1200,1720391),(1201,2454431560583041301546289728946210),(1202,3383655),(1203,2629919),(1204,1117019166458323040),(1205,4722789856972772868128),(1206,10589007594799740878880),(1207,10551947470165694996502),(1208,5801383230797183359292692140400662),(1209,19949416044135956002979846),(1210,837768498281513018),(1211,810742502202261534),(1212,3449209),(1214,8264979067335235330075),(1215,1094503917638443206),(1216,864790096045736000),(1217,1094503917571063974),(1218,8486484160886587252763),(1219,129207314825421),(1220,1094503917638443174),(1221,27717009502),(1222,1139547610761756872),(1223,1139539913509036205),(1224,1134992874514653275),(1225,4722803383716452892704),(1226,3383611),(1227,120406859243667),(1228,124806650757288),(1229,3481959),(1230,297140974714950986839901093940),(1231,4722911475605470642232),(1232,544999333499224152),(1233,129207314825423),(1234,9298217483321558556876),(1235,9150566928848098377817),(1236,4722911475055714828344),(1238,116562259992721),(1239,3547423),(1240,6490910862178492698276088439570464),(1241,2515288693821595256373964144181282),(1242,12986944728738331566097),(1243,13288808583),(1244,4612231017210527285304),(1245,86441775180659589822799886),(1246,8264979100320718872634),(1247,2914918847612801204241),(1248,111225898316013242266624048),(1249,1020099165956288421698866642976),(1250,12765628834750780792858),(1251,11437526296992653131814),(1252,8486321992267675230262),(1253,4929066279031579845472555744329754),(1254,14020088512500382261301),(1256,14295441555),(1257,95667175825457),(1258,13873608934620693921833),(1259,2629947),(1260,725165861937872960),(1261,309517654397566396361548759069),(1262,1581086),(1263,3514721),(1264,3481935),(1265,12765709902292852490266),(1266,1053929182612791326),(1267,309517956149306867213540851746),(1268,1657384043413250121),(1269,3383643),(1270,2892123),(1271,2842939),(1272,2580767),(1273,864771402066083904),(1274,1008886590141939808),(1275,127007553347786),(1276,28186771550),(1277,1657391190574424112),(1278,120410416455834),(1279,16711614569),(1280,8634112159971199967296),(1281,2629943),(1282,94909679945351480543248443),(1283,3416445),(1284,120410080493651),(1285,14315123807345938333762),(1286,139104933011640),(1287,7416311777694326096017),(1288,864778000075071521),(1289,2580791),(1290,1139547611231699122),(1291,1094504467595583658),(1292,11585118263981107462170),(1293,3416411),(1294,114363102470286),(1295,139104933011688),(1296,16644571265),(1297,2744607),(1298,12064621012759039246370),(1299,16644833409),(1300,16712106041),(1301,62871780463815627174445190),(1303,120410617798795),(1304,1134992872366907451),(1305,30225285546889652440727562),(1306,8486340029205837258813),(1307,8929061886975671803965),(1308,517282369375258673271751436169384236122146),(1309,1117012564959494239),(1310,1612355193964904486),(1312,8080619762471717273746),(1313,1896078671618916402),(1314,8633787858466026315806),(1315,1035948325114331336),(1316,8634085096041432768608),(1317,139104932765865),(1318,5030488239637206808193806773780510),(1319,8486340030308973068315),(1320,4722789838828884639758),(1321,3481969),(1322,2028466290842674116885172300431366),(1323,16980582581),(1324,138554371612844),(1325,123159598211216),(1326,8043492043707663343646),(1327,1139544312092729548),(1328,1657393389329047629),(1329,120410684883144),(1330,3039543),(1331,4237315833064303522959802078134545244209348674),(1332,113812742193233),(1333,73148498570860252624437448),(1334,119860593279071),(1335,2028404384168011861222355525255174),(1336,563008784273490000),(1337,9298275992726473170974),(1339,936862532081139847),(1340,13651153631026661179442),(1341,1116998270905163831),(1342,4612109392530448449568),(1343,1139547610627539144),(1344,1058466322848465038),(1346,38689094508320405579890717),(1347,96718788480624496352821280),(1348,123709286514833),(1349,9298140884736309698590),(1350,1121523315976298665),(1352,15200693613226860347424),(1353,16980541501),(1354,16979501117),(1355,13208386729564038815782),(1356,7084261359569871495198),(1357,129207314800794),(1358,13651108582383788974135),(1359,1135043460975263849),(1360,1765440743427858438),(1361,1008919575893114961),(1362,16980082805),(1364,12987070831177366765585),(1365,16980476085),(1366,11585073225236054728730),(1367,1135036313881641130),(1368,59485062437019639940388342522091995207),(1369,74960116241692341310070841),(1370,8670956118424497135763),(1371,139104932765884),(1372,7018293144695921616952871096942618),(1373,98967590625448),(1374,12886204480),(1375,1053962170176192607),(1376,123708951322774),(1377,133605361270938),(1378,13355924648408021327914),(1379,3449191),(1380,127007486197902),(1381,114363102093451),(1382,116562125750471),(1383,7084252354570109820987),(1384,12885426206),(1385,136904768422005),(1386,14094131347),(1387,114363102224523),(1388,16710967353),(1389,15638208713),(1390,864790646137094288),(1391,1089984369185931345),(1392,123709286867094),(1393,10403102867),(1394,7748497287308752535616),(1395,120410617815247),(1396,136905574105288),(1397,30225396254380090508771338),(1398,1135036313881944266),(1399,13872528070710125191224),(1400,2028404386284037923462673126735878),(1401,16980475965),(1402,16309248135),(1403,1058460275534078091),(1404,139104932765880),(1405,136903225057464),(1406,316941969755170267668999782422),(1407,16309248150),(1408,129207314784410),(1409,133605764063437),(1410,1058466322915647686),(1411,16712106153),(1412,1135036313881682090),(1413,133055538430150),(1414,15101231311),(1415,247604330274300416515931127814),(1416,28455207006),(1417,11437499272096421175318),(1418,4722803383716721393696),(1419,15101173963),(1420,9335169527061300281544),(1421,10671554584),(1422,120410281820299),(1423,127007620407462),(1424,1292566082363932698),(1425,16980541613),(1426,1053962723422486732),(1427,11585118260681968443421),(1428,11806479192865420607517),(1429,123709354000541),(1430,7505387856700126030729720984199195),(1431,2596457946921700691196017059119164),(1432,1098995420422660244),(1433,1630371791766306890),(1434,139104932503705),(1435,11584848044704326213661),(1436,927840490828922958),(1437,981870484633411611),(1438,86441664356061815668711446),(1439,7785453852792479875210),(1440,708167594684214036332414230542),(1441,133605831123122),(1442,8265123242997524987979),(1443,4464548966684787605536),(1444,1139539913509298381),(1445,1008905284121591904),(1446,4464548966684519170080),(1447,126457931743432),(1448,711654509138894875),(1449,119860593147999),(1450,123705595469969),(1451,96718788498638895130804256),(1452,38689094625413994817773590),(1453,27918336094),(1454,6862891406993494630427),(1455,827042477460491789297842208840),(1457,1008885483583037465),(1458,4722929496601989464156),(1459,1035926881885814886),(1460,16309248154),(1461,15200693646216236204092),(1462,14094090311),(1463,4722789838828884672534),(1464,136904767873081),(1465,28455182430),(1466,1121529913314812104),(1467,1843281),(1468,8707921672962785788108),(1469,86441664356074460052430873),(1470,15101075609),(1471,96718788228420168440864793),(1472,94018513068170),(1473,837769598330101899),(1474,4464535439940503601184),(1475,13208990287230585815110),(1476,139104597057693),(1477,122408351372412926619615298),(1478,123617277192009961460531234),(1479,15906644173),(1480,2434178864865468816027776591470626),(1481,4722789854223926706202),(1482,4722789853673566847002),(1483,139104933011692),(1484,123315045737123898500644930),(1485,1058470171944280203),(1486,1720455),(1488,1630361895557636173),(1489,932356186828890247),(1490,1324114368224616471),(1491,8634058125577939419334),(1492,581655),(1493,8670956117324985655441),(1494,114363102445583),(1495,130307229122760),(1496,139104597393612),(1497,252569993078367505851036745734),(1498,1914089222441812010),(1499,1612355193965133894),(1500,539779337260333621221463228444),(1501,136904701657257),(1502,129207314800787),(1503,2535600814892773518725530872250402),(1504,299611716231621605807499042822),(1505,111228259737975697131274320),(1506,127007821758614),(1507,1058466322915647623),(1508,117570471193471488694116358),(1509,1139539912234213546),(1510,136904634335349),(1511,563008783870836778),(1512,4722722284834474115089),(1513,1843233),(1514,9150404794861318774800),(1515,15101198369),(1516,517286689427102108695301729244003095109658),(1517,117570471175457090184601610),(1518,792729752825872427),(1519,3514715),(1520,1098995421160906905),(1521,792729751214448679),(1522,1666466566462398514),(1523,139104933011644),(1524,1693419988130259000),(1525,34458075586179676921987095),(1526,133055538405577),(1527,1139544311555596466),(1528,16616688732437931716369072554770653190),(1529,108211921663782136115421222),(1531,1824007332746125330),(1532,4125806661722910743014263376384913609589063714),(1533,145657470096019569166547312004427082432546),(1535,16309248202),(1536,549957784193497929607120731413282958934050),(1537,8264843959342521901081),(1538,14698102867),(1539,14697521179),(1540,1053962723422511310),(1541,297135835857880420980431011864),(1542,14698496027),(1543,940873120095320660024565923891),(1544,981871590654828571),(1545,15100797085),(1546,139103993151661),(1547,76170370280882236046180384),(1548,1666466560019808338),(1549,8560329705972183711912),(1550,9150404801458388541468),(1551,9298276025712023183453),(1552,960671696029278924051612762146),(1553,14955417426364607916704153666395979791),(1554,113259362132049),(1555,1062978719373934731),(1556,936862535235289233),(1557,76170997623344365080494214),(1558,6604510890821396422682),(1559,38689205319406831163146266),(1560,20771215915288153484462613428554760226),(1561,6863008500583537827867),(1562,7563885732483294199953),(1563,1139547610627612876),(1564,8080601732130087682126),(1565,38689869402176441069002778),(1566,9150512902143969075257),(1567,579393721339288561628003860520),(1568,16711065657),(1569,38689463510759173253365792),(1570,133056410894537),(1571,203417369329699),(1572,9298212975316300472413),(1573,864778000343506977),(1574,12322848430735546228806),(1575,931005871429762087546587136056),(1576,1666456664415027250),(1577,1499230),(1578,708177872841491411418101317646),(1579,7600923336364719194145),(1580,864774697848676383),(1581,8486367051903113371681),(1582,9150422813660022513722),(1583,4722803383716452884512),(1584,9298140900131283918875),(1585,136904701657289),(1586,120410080534685),(1587,129207314391179),(1588,1801502528748806162),(1589,13289054361),(1590,15503794326),(1591,1103514965116666063),(1592,15503401095),(1593,1094504467595583690),(1594,8043618117555973234715),(1595,8043618171433854951451),(1596,15503450247),(1597,15101141191),(1598,15101075613),(1599,708167594684214036332414230550),(1600,4722929496601922355292),(1601,111838108835827811588194388),(1602,4722803383716721328160),(1603,8670987639219748421766),(1604,58034269170230913495998497),(1605,6775141880085588885621298107613254),(1606,62871706699349633019265160),(1607,11806479223652350386217),(1608,94904698711896048877920306),(1609,62871558931738411075223692),(1610,940873120095347681622732800057),(1611,679959),(1612,262473514573395310948597170191),(1613,1302622),(1614,7084401006901038776476),(1615,13651113095329265180691),(1616,58035080944080237218766879),(1618,1089990967195222111),(1620,1035947771666677855),(1622,14698127507),(1624,986403780941152395),(1626,1139547610359128159),(1627,1704031),(1628,16309198998),(1629,1094498418536603798),(1630,1139547610359275727),(1632,8523332624589384106118),(1635,1013430326843285711),(1636,15503999111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c26c846515d9 0x106407b856715d2 0x154c23a8491029a 0x2241a5854f0de6) (w 0x2eda1a5c03516a6 0x197c3e1896512c2 0x1a245d88625099e 0x12242a981e7029a)) (q (w 0x329455f855b0696 0x15a410c8ca90b26 0x2d4c0448cb71476 0xde465a43b3806a) (w 0x2d4c2b485530766 0xde601a80890696 0xe5c52984e31785 0x2b241bb80270e4e))) (q (q (w 0x1a042e885c10762 0xf9463784e10cfa 0x124423a86890432 0xd2c1bc8cb70aa6) (w 0xd451d8b530112 0x1894549833686ef 0x25e41ba865f0512 0x1eb43d281110d72)) (q (w 0x173c2e882270bf6 0xd0c65286890b8e 0x154c0f3818508ea 0xddc65485930ace) (w 0xd2c1bc8cb71476 0x1eb2088c0350112 0xec42fd88810fc2 0x19f434085d106a2)))) (q (q (q (w 0x61434484d9099e 0x32a42c9811108ca 0x11d451d81e706ee 0xd2c65b8553029a) (w 0x44601a8b530112 0x154c08880f71969 0xde465b84750922 0x22401a8b530696)) (q (w 0x32dc5738c08806b 0x53207bc0350966 0x2f2088c48914be 0x3dc01a84b31346) (w 0x28ec0f38552817b 0x534254876716ea 0xd45a98cb7091a 0xdca07bc0bd0112))) (q (q (w 0x2d4c0448cb70922 0x61413541e7817a 0x22434485530716 0x164c07b885703ce) (w 0x1d9c6548b751476 0x11d4246814d0952 0xd405e8b53196e 0xe6453640358112)) (q (w 0x3de2e98c3e817b 0xd426e81770a1d 0x79e0ef8c2a82ef 0x79a05ec0bd0069) (w 0x204c4a941e783ae 0x230c2f687f284d7 0xd2e1cc85a88687 0x268a1b9cc0514f1))))) (q (q (q (q (w 0xc7445e4375895a 0x113c2e3437791a6 0x14442538ae086f3 0x60c0bc817b02ee) (w 0x2f605e8089006a 0x122401a86890695 0x32dc04480bd091a 0x22653d88be806b)) (q (w 0x138205ec0351499 0x1fa2014c029004e 0x140a0bbc1950316 0x50a0bcc0350256) (w 0x1fd413880df05ea 0x6e40dd88d51032 0x50e01a8185037a 0x5ee4b7876502f1))) (q (q (w 0x69c4118b6310c9 0x69e62b890c8307 0x6f6496819911ed 0xd2e431819911dd) (w 0x210a0dec1bd10d5 0x21721d9c8630316 0x106641e881b030e 0x23ba24cc1911019)) (q (w 0xd458a453990aa 0xd461689ca8a77 0x16a601a8c9a8aff 0x17b601a838b0001) (w 0x314a2f7c03514f9 0x281c64a460d806a 0xd45ad8b150e06 0xd2e1a5891a8c9f)))) (q (q (q (w 0x15fe1b081210afd 0x1a2617c81ed05ad 0x186a379c0c30fa9 0x126237cc6670b02) (w 0x11fc48544998316 0x601a80008e0b 0x26da388c4111665 0x1cb445f43e387c6)) (q (w 0x2192393c0350112 0x312c47888450316 0x1e2c06186228ef7 0x1c1c0b7478789ba) (w 0x3ac0864707806a 0x11fc4304793819e 0x1e9617f86a88f3b 0xce23d7c63d05b5))) (q (q (w 0xabc1d647b596a2 0x203c0cd88308f6f 0x22ea20cc4190932 0x2db224cc8e90722) (w 0xe4400047c9893a 0xfac0fe858e8f97 0x1b5636a89328fa7 0x1f56347869d11f9)) (q (w 0x67e418819f0fd5 0x1f86498819910dd 0x204e463819910b1 0x21aa0bfc03502fd) (w 0x2664360485594ba 0x5de0bb819e8d83 0x99403681eb04c5 0x1c241d6817305ae)))))) (q (q (q (q (q (w 0x67e01a872b135e 0x5ca0b7c03502dd 0xd42a64173806a 0x152601a85488a9b) (w 0x5d20b8c03502e1 0xd44da4175806a 0x141601a850490af 0x1402281c0350a05)) (q (w 0xd42a54501806a 0x151e01a85468a97 0x270a283c0350a0d 0xd422f4873806a) (w 0x118601a846088bf 0x118a22ec03508b9 0xd45284463806a 0x221601a8b2e9103))) (q (q (w 0x2cf2456c0351371 0xd43e248bb806a 0x1cb601a872c8f8b 0x20d24a9c0351315) (w 0xd43454835806a 0x256601a89f88d17 0x1f8a4b0c03516b5 0xd458847e3806a)) (q (w 0x25e601a8c8a92cb 0x2e524bdc03516bd 0xd45b7498b806a 0x2e601a80b89357) (w 0x276a4dac0351899 0xd44c949b7806a 0x255601a89549327 0x8d24dcc03514e1)))) (q (q (q (w 0xd43344235806a 0x3ee01a80fa8cd3 0x32124e1c0351509 0xd44d049cb806a) (w 0xffe01a83fe9343 0x2d024e7c03516c9 0xd438c49db806a 0x27e601a8b928e33)) (q (w 0x2e12516c03516f5 0xd45a64a3b806a 0x293601a8b46947f 0x2f3a528c03516e5) (w 0xd45ec4a5d806a 0x1e9e01a87a694db 0x30ba4b5c03512d5 0xd40984a71806a))) (q (q (w 0x29d601a8c3a8263 0x1f5a15dc0350575 0xd44d447d7806a 0x29ee01a8c809353) (w 0x267a53ec03518fd 0xd455c499f806a 0x2a1601a8c5e9507 0x2d6209ac0350269)) (q (w 0xd409e4a8f806a 0x4f65ef87e2806b 0x23e4553c38b116d 0x2afe13180009573) (w 0x2bb63668a1b0a05 0x2c460b7896f16b9 0x27da58ac07302e5 0x122c45c4b2f883e))))) (q (q (q (q (w 0x2cf61f2842b0ad2 0x21b255fc265157d 0x10b459e4b418732 0x2d1e0148396967b) (w 0x5725a6cba908c1 0x325c2834b5380c2 0x21b41cc88b696b3 0x139c276873896b7)) (q (w 0x13b61e7846089cf 0x2d76451896716ad 0x2d7e4678395116d 0x19ac175838f0195) (w 0x11dc28c854a8197 0x16ae45285aa85d7 0x1aba5b0c11d02e1 0xe544674b6381b6))) (q (q (w 0x2db6109873496cb 0x2dbe55c819916b5 0x5d45b9c9af0d15 0x2dee095892282eb) (w 0x254c39587d11471 0x28e634983590d16 0x2d6a361c07d0d85 0x24bc5aa884d0316)) (q (w 0x2dbe55388f916de 0x2d6a5c2ca0712c1 0x23e45b78807032a 0x6445a04b6f954e) (w 0x2a9c47c8b6f1056 0x1dbc2964aa7916e 0x2dbe12386b09683 0xdc25c9c4810fed)))) (q (q (q (w 0x7fa1b8c12b023e 0x1d9428341ff8902 0x1d4c4d781708ecb 0x1a6c34e88f08ea7) (w 0x1a025cfcb0d172b 0x19ac08482e1076a 0x1e6432485530772 0x2e7c3ea8a21172a)) (q (w 0xed634e88f885c3 0x1a0415f869d1301 0x25cfc7d5182a 0x1a7446a4bc38116) (w 0x2f6634e883c979f 0x21725fac69d11dd 0x1a7440d4bfd8d3a 0x934122833a980b))) (q (q (w 0x22615780889813 0x23b25fec39917f9 0x154a615c2e10d3a 0x1fbc3fb4c2d8376) (w 0x19ac5838b9e985f 0x30ee30688be973f 0x30fe3b489af07fe 0x192447b840b173d)) (q (w 0x278424985eb08ba 0x5bc0ff86d10fee 0x137426c80d9079e 0x153c23a8a210faa) (w 0x47c5ca8553030a 0x27865cf8a208da3 0x260424984fb0389 0x30544f0864b0c92))))))) (q (q (q (q (q (q (w 0x154c2a78a210faa 0x42450649e1972a 0x7fc1e78b0b09c2 0x1f5424987f7038a) (w 0x153c51084f702ce 0x47c0a88b950aa6 0x141c20589e083ff 0x30fc27b82e11506)) (q (w 0xa5c3cc81bf180a 0x47c368849d03fe 0x59c17087d502a2 0x2e542a9854f1442) (w 0x1ebc111871a83ff 0x23dc5858a0d143e 0x26fc3d48411079e 0x11d451084f70faa))) (q (q (w 0xb8459581850a9e 0x7fc5ec81bb0fee 0x1a0a111cb950aa6 0xdc45f38bed175e) (w 0x7fc5ec8b2b0446 0x1f5433884f70a9e 0x7fe5ca8a2105c2 0x1cc58a8a2308bd)) (q (w 0x124c57087f701b2 0x6142a78475094e 0x1444205850f0aa6 0x88e0ff8bf5172a) (w 0x3f40e2813b13e5 0xa2425540fd81e6 0x46c0ab8bcf0d02 0x142c24e8b950aa6)))) (q (q (q (w 0xa245e7411b8faa 0x18941e681470c22 0x3c43358afb13e6 0x22fc08d81c50212) (w 0xf3c3d884e101fa 0x1fdc38687a90d9a 0x127425383b50926 0x288428585bd17fe)) (q (w 0x153c23a8bf502ce 0x2e540ff8553030a 0x137207ec223022e 0x3f402d850915ca) (w 0x2ff40ff8bf50446 0x199a07ec69d0002 0x288c386411b8536 0x1d4c22f414788be))) (q (q (w 0x143c205811703ff 0x325c30842238a16 0x4ac3b288a2852f 0x3f607e8c2a85c3) (w 0x1c821b8c9531521 0x21121dac3a912a6 0x3f447888dd1122 0x29f458888da8957)) (q (w 0x171c2248b788da3 0x183c19489588e37 0x1ea652989648ea7 0x17fa3d7cc3d11d9) (w 0x294c4e047d584e2 0x15fa4dfc96506e2 0xb8c4b0457f8a42 0x72c0e785be85c7))))) (q (q (q (q (w 0x27860c48bd09383 0x2592510c0cf02b9 0x254c5b54a238f2e 0xf7253ec5d30d1e) (w 0x26b42378471083e 0x2a46243854a87bb 0xb5c15480b10d55 0x1cac38483a905a6)) (q (w 0xdc4345826f04d2 0x1aae15486aa95cb 0x141a57dc47f0a99 0x192c3404b6b8c16) (w 0x18942e88662972b 0x2e7e3a887e28cc7 0x141a1a1c343117d 0x2e1433d4bcf8822))) (q (q (w 0x3f44d888ee970b 0x2f665db88f49363 0x10c00c822914dd 0x1adc4d581710676) (w 0x29be4b0870f0fc6 0x22c4020801d0d59 0x1cc0a34bed92b6 0x11f423c8738828f)) (q (w 0x1a4429589ca97eb 0x2e161ac8b848d23 0x1e924e7c627139d 0xeac1d4826704da) (w 0x2c545d4846284cf 0x2242231c6cb0e96 0x3f44b0418b8316 0xece1d988ee8f4b)))) (q (q (q (w 0x2352511ca230b7d 0x21725fec8e705ee 0x26c2602c0fd06e2 0x23c21d9c8db0766) (w 0xd6453e49b198b2 0x30f6144898a9857 0x2d5a61fc68f0fc5 0x240a501cb131406)) (q (w 0x312e1dd83bf0b72 0x2d7e4a081ef16bd 0x1c0c626c3530c2d 0x23e447282f71476) (w 0xe64436838b0722 0x24e448284830e72 0x13ac4678aa7112e 0x253a629c94d09ca))) (q (q (w 0x112c4a3889d1372 0x1d144e883cd063e 0x11bc2388ad707b6 0x14445bd898a98af) (w 0xf402e805915e2 0x315c4d689d10e8a 0x9a44158263044e 0x241462187c504ca)) (q (w 0x23940438aa71272 0xbdc1cc886d0722 0x7ac4a6859311f2 0xe2c07e857316be) (w 0x2d7e1ca88cf03da 0xbdc5538c530269 0xe545af88cf129a 0x2d7e1c588f901fa)))))) (q (q (q (q (q (w 0x11d407887c51055 0x2dee55387bd05d2 0x1c1c49181170dc1 0xd4c38146e1951e) (w 0xf43708bdb0d52 0x24144d689d10e8a 0x3f455388971272 0xe54467838b11f2)) (q (w 0xe64436839111ca 0x28f44cd89648dc3 0x1b84383c471079e 0x21c5af87c51056) (w 0xbdc621826f04d2 0x3f45538395119e 0xe2c47c894d0b26 0x1d16248854e8dc3))) (q (q (w 0x2d7c37084750e0d 0x24bc1c580fd010e 0x24bc5bd894d0e8a 0x233c4a682f70e8a) (w 0x1b861c588f9072a 0x1da409586330a0d 0x364215819f1246 0xee42b4840b0b8a)) (q (w 0x1b844a082191592 0x21c553894d05ee 0x233c1c588f901fa 0x21b41c888e5072a) (w 0x127428346338732 0x4ac36687671436 0x2cf406c892312de 0x2a9c56483b90816)))) (q (q (q (w 0x21b41c888e5010e 0x2b9c49146cd8732 0x2ba44a784cf0f9e 0x12444d6892f0f32) (w 0x1b865538475091e 0x1c1e4b7812b16b1 0xf343cc8c2b129d 0x248c051841f128e)) (q (w 0x2a9c57486250e0e 0x11c41ed846f0816 0x1a2c50d89af0e0f 0x18cc36686e112c2) (w 0xe2c47c80fd010e 0xe64436839111ca 0x2d6a366c0010c67 0x26bc2f688f90e0e))) (q (q (w 0x1a6c4b0868b1436 0xf94472854f125e 0x28ec5b246e188e2 0x17b447c8271116e) (w 0x1b3440386e1129a 0x132c31b46cd954e 0x1f441ac8b850cee 0x1f9449746e192a6)) (q (w 0x17fc23a847f15be 0xd4451b86830ba2 0x254c4b5894f0f42 0x239455389150bde) (w 0x233a383c39d01fa 0x22dc093839517b6 0x1aa4036888102e2 0x17f423a82130d9a))))) (q (q (q (q (w 0xd4c34185d10bfe 0x1e844d7835106aa 0x1a2c1b8896b129e 0x24e448285ef12a6) (w 0x16a44368aa7112e 0x1c1c1ce80fd11ca 0x2d545f6892e8d9b 0xbd4177882b03b6)) (q (w 0x1c1e44b8939120a 0xcbc3548bdb0e59 0x102c38383a906a6 0x49c0918511109a) (w 0x24e44828117023a 0x16a44368aa7112e 0x1f8c3a889530e42 0x76a383c39d01fa))) (q (q (w 0x1ab419c874586a6 0x384071807515e2 0x1ae44d789ab02e2 0x1da61ce80fd0d16) (w 0x1da409587071245 0x24e44828633122a 0x16a44368aa7112e 0x22dc4038395119e)) (q (w 0x1b34137827104d2 0x2fc40b8463391ca 0x38c17782f306aa 0x22041b8896b135e) (w 0x1b361ce80fd0d16 0x2f6c19c83530d51 0x2f24610470782da 0x2bc438389ab0e5a)))) (q (q (q (w 0xe7407e868b0d72 0x13742538bc48e0f 0x1f162538b248ed3 0xbcc03a80770e0d) (w 0xeac1d686cd06aa 0xe7407e89530e42 0xb4c19683a88d9b 0xe7407e8209041e)) (q (w 0x18ce3198ab88f9f 0x232057c42b015d 0x1124646408d8de2 0x201e06089968de3) (w 0x2a3a276c4ed09c1 0x6d4507482b81be 0x21b65958496909b 0x1c3244bcc5d15f5))) (q (q (w 0x1d4a467c27112da 0x6444d847538ab6 0x2844411886511cb 0x2456524892a920b) (w 0x21ac430865110e1 0xd6e1ad89209247 0x19ac497c4cf0975 0x250654588649273)) (q (w 0x101a4a3cc251545 0x15a24a6c185013e 0x25b645c8ac9085e 0x228a11bc2370b91) (w 0x102c599499796e6 0x283e0dd83189363 0xfc61f883f50bf5 0x2846239844908e1)))))))) (q (q (q (q (q (q (q (w 0x11c251bc11702b9 0x1d4c47c4a49810e 0x1d4e07e88f711ea 0x1f1247cc4a70a1d) (w 0x1fda3e2c4930922 0x5dc41e885d0312 0x186e31e861a82ef 0x2392551c5ed01f9)) (q (w 0xf2c52f48e58202 0x2a9e3498b5694bf 0x2bea548c69b1521 0x28bc1514ab98d36) (w 0x28be5178cb08547 0x2dd234cc6990d8d 0x3143e346c78792 0x2b7e3498b5c8f8f))) (q (q (w 0x280a36cc1cb0db1 0x1a3c53d4a038d26 0x1a7634e8c4294f7 0x4d2436c3c910d9) (w 0x3f439341358d3e 0x193e34f864e8e4f 0x118a3ebc6950fad 0x68c01a446380e6)) (q (w 0xe7407e83aa806b 0x26a634a89a88347 0x2e12346c68d139d 0x1a6c54249cf8d26) (w 0x21b61e5886c8d37 0xd23ebc6550fad 0x2a6442c40358d3e 0x446088854e8d3f)))) (q (q (q (w 0x11ba542c9ad0f79 0x17623c0c95f0f02 0x2cec63a45d986be 0x26de2e989b692bf) (w 0x246c5a2812b028d 0x4e441d414788ae 0x2a6627b852b0a22 0x1be20a3c1470ffd)) (q (w 0x300c41146f98c7e 0x12742814ae7833a 0x208406f88c48a07 0x52c027816495f7) (w 0xc14473404f829e 0x4ac46c414b9032 0x2f3a592c8611216 0x20ac46e4b3d8256))) (q (q (w 0x219448d88c71046 0x8f65c1823c96af 0x276e4ed8c7702e1 0xa7e25b829f0c45) (w 0x23725acc053029d 0x2194486892d028e 0x2d6e4a089ca828f 0x217446a896f11dd)) (q (w 0x2d763f1896b0d6e 0x2d7e0c281610ef5 0x5125b2c271137d 0x516513893112d2) (w 0x21ba3f0c7e111f5 0x2ff445e4a278d3e 0x21a4577886e96e7 0x2f9c12c8b9696eb))))) (q (q (q (q (w 0x2e0e17b8aa696f7 0x20ac40f4b85924a 0x218448588c311b2 0x2fc613887ea97db) (w 0x2d6c4324bfd90ba 0x1fdc29b88d496b7 0x14de07e88ef11da 0x2172601c27112d5)) (q (w 0x146c48c45378a6e 0x20ec1b488e89843 0x13c0af43699462 0x57e610890a809f) (w 0x94e2e382530b9d 0x13a42788301060d 0xd64144894e8603 0x2183c33b067a))) (q (q (w 0x11fc476433d931e 0x3040eb8622929f 0x10c426e850f0eba 0x28c65ff84b3173a) (w 0x15242a6847b1731 0xf7c12586a89843 0xeac1d4820f0cf6 0x310e12086d8984b)) (q (w 0x314e19c8337008e 0x1ed641883570f69 0x25da10ec3f70439 0x262bc27704f2) (w 0x16140654c598122 0x3cc18b84e109ba 0x317e3e5885a8197 0x23dc4668a871291)))) (q (q (q (w 0x23d457788fa950f 0x3f44a987c306e2 0x4f609e89c498df 0x4321a6c5d30699) (w 0x2160c1130582 0x2d4441d4c7580f6 0x47e59d88db023e 0x23b2576caed02dd)) (q (w 0x23ba5a8c84106ae 0x115263bc82105ea 0x6544674c7f80ae 0x22fc0ca87f2919f) (w 0x30ce61988c49903 0x321642789a11091 0x10444b287970b71 0x322e07e88ef11ee))) (q (q (w 0x27da3eac4810fa9 0x15e24fbc7471982 0xe2441e4ab19562 0x323617d83051072) (w 0x325648b869b1261 0x16e2646cc8d1019 0x15ea64dc43b0886 0x1b02651c2130416)) (q (w 0x2f9c50684cd057e 0x238c2ad88e08d83 0x27264e488cc994b 0x25bc653c39111a9) (w 0x239407e868b135e 0x206c45f80df0a7a 0x1c245898ca69953 0x16f43294ca781be)))))) (q (q (q (q (q (w 0x215c21580a30fee 0x1dfc2a68475129e 0x3f465488ef194e 0x22445f88fb09de) (w 0x440d853d11ca 0x3ac07889f28ca7 0x6142a9877a90af 0x329e043800091cb)) (q (w 0x2162360cb7b0d81 0x10bc2714b7b9902 0x45c54d88ee9903 0x32ae09585069953) (w 0x1d3e49689150e9d 0x253bc02714ed 0x13042524caf89c6 0x18c56b805e894b))) (q (q (w 0x17e03e8acb0846 0x17bc4e585f7139d 0x284e509833680c7 0x14c2565c1e515b9) (w 0x2b761da853b0cb2 0xed2658c2710d39 0x196c24a4cb386d2 0x1a3224ac2ff0606)) (q (w 0x254c3b985470be6 0xe1c1af883a996b 0x2e34156883d0d62 0x20cc42385f30cee) (w 0xab45b745f38426 0x30025b7c6770bfe 0x174c2ef8315054e 0x2e645c585f316de)))) (q (q (q (w 0x268432e82130b3a 0x189c41f8833108e 0x1f443e187a10a46 0x1a544ac832912a6) (w 0xe2417888388be7 0x2dbc41e85df196f 0x14fc5cc849513aa 0x1f0c3e885f309d6)) (q (w 0x20cc42389530f42 0x148c3138695107e 0xd7c65b883c8be7 0x20cc423883b06d2) (w 0x22b44274b6f8ce2 0xb5405984a2996f 0xe24154883914f2 0x2e34123883d0d62))) (q (q (w 0x320c2ae8a7d0f4e 0x1a2c4ac87090652 0x1f0c32f8aef0b3e 0x282c3c1875512a6) (w 0x13ac29f8b991716 0x148c29385f3196e 0x20fc41988471322 0x213c31386710d2a)) (q (w 0xaa460045f3908a 0x197c577859f062a 0x167e2ef86270d2a 0xab45b7832b06d5) (w 0x1cdc38e859f092a 0xca42ef85dd0e72 0x1c6434687a10fa2 0x20cc423895312b2))))) (q (q (q (q (w 0x189c53d8695107e 0x13ac4a987c306d7 0x2114427869509ca 0x32d4077459f8be6) (w 0x21142f9859f12a6 0x3be42786270d2a 0x127c42189870f35 0x1e142ae8669093a)) (q (w 0x177c18a86b1097a 0x211c38c868d055a 0x212c34a883f1066 0x1974109862714f6) (w 0x189c4d086950cc2 0x84c4a987c28427 0x213c3138695190a 0x20f40e083b68427))) (q (q (w 0x18041768265073e 0x16741fb880d0cbe 0xc561a8869509e2 0x20f41b48237106d) (w 0x19a42ac85530382 0xdac27484bf101a 0x1e843e185d1062a 0x84c4a987190d1a)) (q (w 0x19c434a8a7b1096 0x84e077884f0c4e 0x28ec41d838f1071 0x1fa441e82710bde) (w 0x154c0c281bf0382 0x21020e0c84f01de 0xb5c58a81eb112a 0x70c41887e901be)))) (q (q (q (w 0x21020d9c1850366 0x1ce4248843d12f6 0xe6c30b87e90e82 0x6cc41e87b716ca) (w 0x20fc41988470592 0x1f8c3a886b70e42 0x13c4274868b0e12 0x197c2c88aef1092)) (q (w 0x189c34a89530f86 0x153c23a8553030a 0x32344568213101a 0x6ce077884f0382) (w 0xe2441e838f1965 0x154c0c281b31072 0x19c434a81c1191a 0x1dea077c0ef109e))) (q (q (w 0x6ce0c281770632 0x29ba0e0c9b910e1 0x2c416688c91182 0x26ac13682a70396) (w 0x17bc1da813113f2 0x21ba0e1c69306b2 0x9c447b42138b52 0x28441e64237900a)) (q (w 0x19ac379862084db 0xc56254863f09ba 0x186c30e84b704a1 0x37c4b742518c7a) (w 0x3d40a081d68633 0x12cc57f850f01f2 0xd161a287e681f3 0x9b2128c25117cd))))))) (q (q (q (q (q (q (w 0x27b4280426d87ca 0x1d9c254826c86d7 0xede25884d8871f 0xc5625487910629) (w 0x12cc3dd80f91481 0xf3437c84d881f3 0x13642c0878687cb 0xfdc2c0829e87ef)) (q (w 0x2b1444943f789b2 0x2432258c1cb039e 0x1b8209ec92d027a 0x185c30384e98f7e) (w 0x174c0be85bb12aa 0x1a2c35c8a510f2e 0x13a2278c35914fa 0x5a416a44e98c2e))) (q (q (w 0xbbc13f8aa713f2 0xd6434587090e56 0x2c9c095852c82d3 0x1ce41448aad090a) (w 0x1ae430b84e90ede 0x273c22083590d16 0x104c2fe427f82d2 0x16ec4aa84f10c0e)) (q (w 0x29443cb8a5302fa 0x29f4265868b0d72 0x174c4e7844106b2 0x5f41fc8bfa82fb) (w 0x1e9c2fe82f30882 0x1cac5288a530ac2 0xd6453e84cb0d16 0x245a0bec5d3139e)))) (q (q (q (w 0x1d442db845d0432 0x2dc25143f98c06 0xfe43098b3309f2 0x1ce41fa85951286) (w 0x1e5c3f1893b120e 0x1a3c4b087b114a2 0x273c1ac8a7d0996 0x2de3ad88e70ba6)) (q (w 0xf045d0855b0e69 0x29443cb85f9016e 0x174c2748617139e 0x226c13488e70d1e) (w 0x21ba05bc93b04de 0x2dc4dc827f0732 0x180c1448aad0ad2 0x5f427884e90002))) (q (q (w 0x1ae449d89071136 0x29f4265868f0d16 0x25242e989cf06b2 0x5a410940b791ce) (w 0x2de473868f016e 0x5cc0b780711791 0x17dc5df80fa80e3 0xe4431940fb8bea)) (q (w 0x5f605786a282d3 0x4944d580b30a0d 0x26ca109c7e317be 0xcbc16a427f8886) (w 0x1a2c38480df1356 0x5a60b488b687eb 0x1eca1fcc47f0d21 0x139a209c47300ba))))) (q (q (q (q (w 0xac41da444396c6 0x13c630b8b8d14fa 0x10ac1f3808f08e5 0x13e60398ade811f) (w 0x1cb210ac21f0429 0x3f44d583b5065e 0xe54453421f873a 0x102c59643898712)) (q (w 0x143c24e8511073b 0x158630680888a5b 0x16760b484b31409 0x29f22cfcc2d0fcd) (w 0x2e7c2f545b78c4e 0xed454a8aee8be7 0x2032303c81b01fa 0x180230dcc2d023a))) (q (q (w 0x181a310c39f16ee 0x1882303c82d0ac2 0x29d2310c81b01fa 0x9c440b87e70c36) (w 0x164431083ab0c1a 0x203c40d82ed0cde 0x254c3d087211636 0x9c42cf43ab81fa)) (q (w 0x3f40c58371101a 0x186e58d880f1036 0x1c8430d83ab0ac1 0x5a45e980fd12a6) (w 0x9c40ca85ee8757 0x197c1d286008ac3 0xeae1d588188c37 0x206c20c81950b3d)))) (q (q (q (w 0x20822cfcb1b101e 0x13e420581171586 0x1f9c3908463119e 0x2c3424983a9103e) (w 0x199c337863f05da 0x167c58d880f01fa 0x206c40c83590756 0x9c43f344638a9e)) (q (w 0x164418a831d0926 0x20bc2a7847508c6 0x167c40c881b0d82 0x2241da43158756) (w 0x183418ec81b01fa 0x158c148446386b2 0x9c451d44f994be 0x205c27c84930fce))) (q (q (w 0x167c40d854f072a 0x13e618a882d0756 0x206c27c8463105d 0x205418a859f1032) (w 0x1f0c2cf8606862b 0xc72231c315104e 0x118c4178359072a 0x42cf88191036)) (q (w 0xc743638b0c863b 0xd1218ec3150756 0xd1641784750926 0x153a27cc0fd12a5) (w 0x206c36386c1068a 0xc542cf83ab1032 0x29f430b8630868b 0x29841ac839b08fa)))))) (q (q (q (q (q (w 0x164c41785ef069a 0x20441a2882d08c6 0x206440d8825103a 0x1c8418a88270b3e) (w 0x13e418e881f0f42 0x1d436c833a868b 0xe6c647870f04d2 0x1e942f7899706b2)) (q (w 0x20944168463105e 0x1c842cf881b01fa 0x4ac27c831d103e 0xd144148a311042) (w 0x206458d880f0756 0xd6446787e688c7 0x1b042a7882f0926 0x208409584630d8e))) (q (q (w 0x3f41a288291462 0x206458d880f1036 0xc7440f83150756 0x1c4207ec7cb09f2) (w 0x2d3458a43158ab6 0x17b407e431d80e6 0xeae4c18168868b 0x118e28b85191415)) (q (w 0xb8a27cc79f02d1 0x167e1448c3d180e 0x181e3f980731185 0x1ce4048073122d) (w 0x5a2310c0df0689 0x2bc419b46238c46 0x1ccc21f85f28c63 0x8b44b986ef07aa)))) (q (q (q (w 0x256456384111446 0x1114310422d9546 0x3b60768168887f 0x18ce42e8bf11809) (w 0x1f446074661944e 0x2a8c4a989f902fe 0x154423a89d48d1f 0x9e46508c568d23)) (q (w 0x1ea4300469384ee 0x6443f346959546 0x65440746a38fd6 0x28620d2c6a3034a) (w 0x2edc47046a38256 0xa241778c528d8f 0x6344db46e1841e 0x1bce50b81688ddf))) (q (q (w 0x5a214ac29510dd 0xa640b444b38966 0x187630e81688533 0x5a230fc61f02d1) (w 0x180c2b445638ac6 0x185630a81688ad3 0xe9a1d6caa30759 0x180c25d43a79546)) (q (w 0x1536551854c8977 0x5a22a4caa30a91 0x190c0b4463d8c7a 0x1976551865c8c87) (w 0x5a232fcaa30cbd 0x12b40b444a98952 0x12de25b8168895b 0x17ea2ffcaa30bfd))))) (q (q (q (q (w 0x2a8c33d45fb9546 0x17f655185fc8cf7 0x152a33bcaa30ced 0x2a8c2a3454b9546) (w 0x18fe31f81688a8f 0x18021d4caa30751 0x2a8c44046019546 0x1c4630187c08df3)) (q (w 0x159a38ecac302d1 0x180c16145678c06 0x1cd655188848587 0x1cb229dcaa30a75) (w 0x2e5c0b4472d9546 0x1e465518afc8e83 0x5a23cdca5f02d1 0x180c44e479f9606))) (q (q (w 0x1ea63018b0a8f4f 0x5a2148c29102d1 0x2a8c4a947b792fe 0x114e22981688f83) (w 0x2562345caa30d15 0x2a8c4b047eb9546 0x1f8e55187e2901b 0x262a40acaa312c9)) (q (w 0x2d0c0b448379546 0x220655189aa907f 0x5a205ccaa30171 0x180c622488598e6) (w 0x22765518a66912b 0x2c62375c6030dd5 0x179c0b448a78c06 0x1eee3dd81688bcf)))) (q (q (q (w 0xd02456caa31325 0x2a8c11a43418c06 0xb6e16d8168846b 0x5a2334caa30cd1) (w 0x2a8c4e148b7942a 0x255657a816892a7 0x14d24accaa31395 0xadc0b445359546)) (q (w 0x25865f78168856f 0x27e23c5c78b02d1 0x2a8c5bf49659546 0x260e5b4816892ff) (w 0x29b24c5caff02d1 0x2a8c4b549919546 0x264e5f3816892d7 0x5a24d5ca0d02d1))) (q (q (w 0x2a8c31c44098812 0x76655181d88c73 0x2f4216ec2dd02d1 0x2a8c05e49b39546) (w 0x26de5518a70817b 0x1bea098caa30261 0x2a8c62746fb9546 0x272e5518a749387)) (q (w 0x1f5a15dcaa30575 0x180c10c47d78c06 0x267e551899e8433 0x2a3a14ec29d02d1) (w 0x32ec0b449d59546 0x170e30185c293db 0x5a2063c0c702d1 0x2ffc0b447878f0e))))))))) (q (q (q (q (q (q (q (q (w 0x67e551819e93f3 0x5fa135c26b02d1 0x2a8c2bf417f9546 0x2a8c0a1457f82d2) (w 0xbae55182ea8287 0x29aa1b8caa306e1 0x287c0b44a058c06 0x62e551818a941b)) (q (w 0x29ba50acaa31879 0x2a8c4f04a179546 0x28665518ae493c3 0x2242415caa31055) (w 0x26240b448919546 0x225e55188969313 0x99a4dfcaa3137d 0x2a8c51142679546))) (q (q (w 0x5d65518174943f 0x24e2088c11102d1 0x180c3a949398c06 0xfc655183f08ea7) (w 0x25b2171caa305c5 0x2a8c467496d8c06 0x24be301892e919f 0x5a22eccaa30bb1)) (q (w 0x2a8c6014a239462 0xed655183b49463 0x2dd23eacaa30fa9 0x180c1834a5f9546) (w 0x180e5518996860f 0x5a24cbcaa316b9 0x2a8c61044cd899a 0x299e5518bec94c3)))) (q (q (q (w 0x2d5a535caa316b5 0xa7c0b44a6d9546 0x29be5518c24853f 0x5a2538caa3150d) (w 0x3e40b4425184a2 0x4f6551813c81f3 0x5a2031caa300c5 0x2a8c56e43e587ca)) (q (w 0xe3e1c7816894eb 0x5a2360c6c102d1 0x2a8c2744a879972 0xdd61ba816889d3) (w 0xfd21fbc3f702d1 0x2a8c10943f59546 0x13c655184f08427 0x186a2f9caa30be5))) (q (q (w 0x2a8c2cf461b9546 0x3a607481688b3f 0x1fda0b4c31b02d1 0x9040d1431b97aa) (w 0xb343548355066a 0x1ae439582f305de 0x2a3e2ad8ac4866b 0xcea54ac2f50769)) (q (w 0x48429083611322 0x9e413b80108243 0xcee157837084f3 0x148640a855b1769) (w 0x23824c8c49d1679 0x2a5a551c8e3046a 0x12140a94a978b26 0x22fc144875282a7))))) (q (q (q (q (w 0x237434d88d88ea7 0x2b16144872c9587 0x7e61f581f90b19 0x25aa322c645117d) (w 0xcc04f4add86a2 0x191640986448067 0x20e40cd81870cc9 0x13243f78644830f)) (q (w 0x19140c388168c8b 0x6a461688c6830f 0x191440b838d117e 0x154c4634187830e) (w 0x205c0c388590326 0x2dea0c3c1850c8a 0x61e26481870c8e 0xc920d4c2550709))) (q (q (w 0x45c4404325857e 0xe361ac83b4870b 0x132645e818711a6 0x61c322c27106e1) (w 0x22fc0448c2d0fe6 0x27fc300464798fa 0xcec1b887a105da 0x6e423a82710f82)) (q (w 0x154c2a787f3117e 0xcee0c38c2d18fa 0x1996365874b0639 0x191a1a1c5910685) (w 0xe4460d4647888a 0x1d2e28d89588d97 0x2822339c67312b1 0xed446a4813822e)))) (q (q (q (w 0x12ae36984aa902f 0xbdc32f87250751 0x27fe17689aa8e4b 0x2b7e16a8ba505a5) (w 0x22f4462860310b1 0x27d40c6875895cb 0x27d40cb8014831b 0x13e4061898a832f)) (q (w 0x3044c540c38f76 0x143c02d895510f2 0x21e23ddc4b313f2 0x231a577c1370276) (w 0x2bc60c388c30d36 0x203257ac3290fd5 0x280c4934afd9436 0x14e6477853918ee))) (q (q (w 0xea2501cc1f1261 0x1cac1d34aff85ee 0x2b3c47e43a78d16 0x281c4064acf86d2) (w 0x174c2904b038eee 0x2c5623a85fa9617 0x2562394c7290759 0x9c42ff4b1982a6)) (q (w 0x32244fa4b1b890e 0x2d36203807d1687 0x11b21b5c36b0a95 0x5da236c07d135a) (w 0x1d925abc18502ba 0x2c7c1c747658256 0x1d944b7438f92da 0x14c0268b568ecb)))))) (q (q (q (q (q (w 0x14402d815c92db 0x246c3b288dc96af 0x2d760dc8b5696b7 0x23525a9c1b516a5) (w 0x23ea1b4cacf06d2 0x102c1b54acf92e2 0xb453b847308ea 0x26b4614402d804e)) (q (w 0x12a426b80c506d7 0xe444ea887c94ef 0x2440458889032e 0x29dc00080c501b2) (w 0x1f2c43e4b6381e2 0x1c7c444819713aa 0x3c45b18473085e 0x29dc26b80c501b2))) (q (q (w 0x2d9628d802c96c7 0x18542e0c5c10cf9 0x18743128c6e8c2b 0x98c1328acb0542) (w 0xae40744b698112 0x9741128abb12c2 0x18544c78b69047e 0x3a6506838b064e)) (q (w 0x247446d80711415 0x146c29388ff110e 0x131426986b718c2 0x25643f18881115a) (w 0x29b40748a6b00e3 0x9453b818301b2 0x11d4239802b0756 0x28441e6840307de)))) (q (q (q (w 0x1d1c25484d7004e 0x2d8c07f80010722 0xb2074c0c50c1a 0xb643288631516) (w 0x183407f8a5b0e8d 0x135c07487a9018a 0x6de0db815c844b 0x6da11fcc810001)) (q (w 0x10bc2398053009a 0x1340cb871e809b 0x242026c4070342 0x11c4515806d0df2) (w 0x894078804d14b6 0x1ea426880c501b2 0x17ea026c4d701d2 0x164c3d0806d14d2))) (q (q (w 0x1dc43e086f90ba2 0x14e0eb87990b92 0x174420583510e69 0x21f42e485cf069e) (w 0x146c576817b022e 0x22245b380531142 0x77c0f0839713ea 0x1c7c0ee81d70eba)) (q (w 0x127406c80f11702 0x135c07487a9018a 0x1d945b2849880a7 0x1f2c5ad417b81b2) (w 0x5ee06c817b0343 0xe441c5853911b5 0x5ec462891b0002 0x3a424e80d9005a))))) (q (q (q (q (w 0x3fc01384730816 0x135c062860d00a6 0x1e642e088b8805b 0x246c4d388ac82f7) (w 0x4d4329885c836f 0xe441c58089159e 0x1dfc4d780d90002 0x2c4c42c42258a9a)) (q (w 0xe2c62e808913aa 0x1c2400080d90722 0x6de0db82250d16 0x5ec0db81a110c9) (w 0x11d4239840b005a 0x14c07f87bd004e 0x24bc306849d01b2 0x135c07487a9018a))) (q (q (w 0x1aa016c16b009a 0xdec34083af06fa 0x3fc4828025004e 0x2e246444025830a) (w 0x3c438f89f5031a 0x3c40f34025804a 0x24bc026802d004a 0x96062860d01d2)) (q (w 0x14e42d81931031 0x24144ee812b1395 0x218c0c9882080d7 0x1ac1a8804e82f7) (w 0x5ec0ce81850656 0x1ac1c3805280d7 0x314012890509a2 0x1ea4016860d030e)))) (q (q (q (w 0x141a029c0e909ae 0xd440958aad13de 0x2b9c3e5804f11ba 0x102c02988651236) (w 0x9407f802708e6 0x12740168185030e 0x1ea4268860d018a 0x1344ab84d701d2)) (q (w 0x75c2e7402589ae 0x10ac013823f03a6 0x135c06280251502 0x184c1c388b4804b) (w 0x1cfc0b9855b1912 0x1df438f887913ea 0x127406c806d004e 0xca4239802d818a))) (q (q (w 0x22e43f187eb0d6e 0x12cc2b4860d02d6 0x135c65784d7004a 0xaac05a828e809b) (w 0x19a43098b2d0082 0x272400b86f91102 0x230443c8187119a 0x1e543f5832910ee)) (q (w 0xe4446b4053901a 0x16fc2dc824512e6 0x1abc2928a9080d7 0x240c402892d025e) (w 0x734145828900d6 0x1dcc33486130ae2 0x1e543f583290f82 0xbb410f406b901a))))))) (q (q (q (q (q (q (w 0xe4433788f711c6 0x20a427789490716 0x32941178b1281d3 0x3a42ad88270722) (w 0x10403589150a9a 0x3c40c186f91102 0x1f043b980d9002e 0x15a445c868b0e12)) (q (w 0xe2c13d8262802f 0x5c0e981dd03be 0x11c423a840300a6 0x1adc194802d0002) (w 0x127406c87e30fd6 0x102c27b84d7018a 0x129c20f83cd07de 0x134216816b1172))) (q (q (w 0x12cc30680250ad2 0x129c26b80c506d6 0x27945d88870802f 0x1e5433485b90c4a) (w 0x21ac434880d148a 0x10b40b588b9002e 0x15a4026840b083e 0x5e012849d0966)) (q (w 0xb65458a7b10e1 0x31438f80270f65 0x136012801709ae 0x21bc52f89dd0d3d) (w 0x1f043e18565116e 0x289a029c86b005a 0xbb400089ab0716 0x14c035c27d05aa)))) (q (q (q (w 0x219443580d9005a 0x5c42c868b0e12 0x1872016c60d004a 0x14e42c80d900d6) (w 0x2a2c280840b08e5 0x1274016862500a6 0x1594431886509ae 0x1a2c38487e317be)) (q (w 0xb601280170c1a 0x2914309828918bd 0x12740268bc3005a 0x216443487eb0652) (w 0x9b2016c0250c1a 0x27dc0b58b47163e 0xccc010404d89ae 0xb6405a8463054e))) (q (q (w 0x1c24283850105ae 0x1f8c3458a1f17be 0xfbc20181050ab2 0x2b2413681eb0816) (w 0x217c433849d071e 0x3164254886310ca 0x31406c84a9009a 0x21ac3068859002e)) (q (w 0xb426b89f7004a 0x86453f81c08043 0x15a4375847510d6 0x15a42c385910796) (w 0xb44fb80210f52 0x8600b802509ae 0xb646287651179 0x249447782f7043d))))) (q (q (q (q (w 0x67c345404d8eca 0xb40268b7311aa 0x13608f8880805b 0xe44029c13f0409) (w 0xe2c3bd406b8056 0x2d4c029806b009a 0x296c03e847300b6 0x122c01580ff174e)) (q (w 0x314010860d01b2 0x13441e580250ad2 0xae00b84d70f52 0x1360c28b570ef5) (w 0x102c0268ae90059 0x22c27184130716 0x8424e80d90002 0x1344062892f0dd6))) (q (q (w 0x22e400b84d70f52 0x183401285690056 0x1fac1448a4280a7 0x1df439f887d0ab6) (w 0x10dc5d1887900b7 0xf2c062849d00a6 0x22e400b84d70f52 0x183401285690056)) (q (w 0x2eb437c402b8f96 0x1b04038405381b2 0xf345ad802d07de 0x104c508840b0716) (w 0x1be4036800109c6 0x12a423a89ad093a 0x5c06c87cb00a6 0x135c0158021004a)))) (q (q (q (w 0x17b420340538c1a 0xac25489ad00d7 0x324c1e6407180a6 0x1f4236842300a2) (w 0xac254807100d6 0x31400480ff09ae 0xae3068053030a 0x1460cb80f10305)) (q (w 0x14437c806d0f65 0x5c26b80c501b2 0x860158021004a 0x8400080870f65) (w 0x135c01280170056 0x27cc63e8758802f 0x5437c81950312 0x1b401380870122))) (q (q (w 0x5600b80c501b2 0x1ecc010ccc708e1 0x400b84d7002a 0x24c1c8887c802b) (w 0x155c0c281bf05c2 0x2c1423588890816 0x3fc03684d7093a 0x54013871f0c1a)) (q (w 0x173a012c0c5002e 0x74c0eb802508ce 0x9600a80c5004e 0x27cc5598185033d) (w 0x2ba42a9868b0002 0x7841cb887916fa 0x1c7c0e981dd03be 0x183406280d901fe)))))) (q (q (q (q (q (w 0x11c40a684cf091a 0x9e26b8025002e 0x2f4c3408351132d 0xe2c13182651612) (w 0x2c4a015c5670722 0xd4440b82891426 0x714044864702c6 0x1a42a9838b030a)) (q (w 0x2ba401582270462 0x133c268848d0922 0xae1c8814d0952 0x854191866b049d) (w 0x17141c582631596 0x53c015858d1172 0x28442398a810722 0x11c40a684cf0922))) (q (q (w 0x9401380f10002 0x31406c816b002a 0x5600b84d70c1a 0x25b40bb8b5d08e5) (w 0x19841c8802c804b 0x942a981090cd6 0x53426884cf16fa 0x11c4205805d0922)) (q (w 0x404584e30042 0x5c00a800901fe 0x127406c860d09ae 0x27a00ac5a9018a) (w 0x132c5c8401798ea 0x29f458183b512d6 0x21745fe81a28043 0x1d9c00a83b8804b)))) (q (q (q (w 0xae1cc885e804f 0xd6455386e10109 0xef41df8a9c805b 0xef41dd8caa80a3) (w 0x17625989a280a7 0x142034c0530055 0x22a2028c8d715ea 0x1fbc40e406b8722)) (q (w 0x6640c887f91202 0x2bf40294071832a 0x235c511805391fe 0x14a03ec8a90722) (w 0x159403588d70186 0x22a401582c900fa 0x14603580508057 0x2bcc57f402b8056))) (q (q (w 0x23ac1cc885f00e2 0x241a029c8a90716 0x312c2e880530e82 0x1a2c40a872b0f2e) (w 0x1a406188fe80a7 0x235c2b187e317be 0x22a401580510722 0x14c484402b8592)) (q (w 0x240c40a87971666 0xefc1dd80510056 0x158c1c880c28057 0xac1ca88c080a3) (w 0x2cfc287402b9152 0x7f40004053884a 0x2b6c1e640698756 0xe4412f82b70cfe))))) (q (q (q (q (w 0x158c3ee87b70756 0xf32034c60d00d2 0x1a42b1867f18f6 0x18fc16d866a80d7) (w 0x12a4035407180d6 0xb9c365878a80fb 0x78c26e85890b5a 0xf2433f86f30be2)) (q (w 0x1c42b1806b107e 0x11942a7407180fa 0x3c042c43300fb 0x1a433f82dd00e2) (w 0x2cac1c140718ac6 0x154c1d8833f08ca 0x190c34082bd0a9e 0x1ac41f80710bca))) (q (q (w 0x1a42b186f305ba 0x153c0a6871a80d7 0x1f45bc40718ac6 0x158c44280710796) (w 0xd2415b407180d2 0x1ae0358563107e 0x1ae0358baf00e1 0x1a603583e100d1)) (q (w 0x1ae03a812902e1 0x1c601580db01b9 0x1f60b789670751 0x246138819506e1) (w 0x24e2bc87c90c25 0x36e0b889670759 0x26942158379178d 0x3a623b854a81bb)))) (q (q (q (w 0x41628885bd0291 0x153a084c4a70925 0x424520412f8926 0xf32007c00f0a9e) (w 0x10ac38e41098522 0x536590816e827f 0x206c3fb818f10b9 0x1ca4548414f834a)) (q (w 0xe8c58c41638356 0xdb428e817b8056 0x202a0c1c26904de 0x66c4484189985a) (w 0x63e2b18cc8831b 0x20c8ca871789 0x158c0c8867f0472 0x8040f1823c8327))) (q (q (w 0x188c4c4829904be 0x12dc14f829d07ee 0x19fc0c7819303a6 0x19720c7c5630322) (w 0x6462cc857907e6 0x11ec0358bdb08c5 0x1f8c456853b0d6e 0xfcc2f941938056)) (q (w 0x656015853f08c6 0x65e16a86cf02dd 0x14020cdc8a50819 0x884087419d897e) (w 0x67e06781b90f26 0x13720d0c5a503f1 0x27c459b41a581d6 0xbd40c641ab9156)))))))) (q (q (q (q (q (q (q (w 0x6de07580ec831b 0x67c01d84050aad 0x1fbc310403b8f26 0x1e0158006833f) (w 0x1aba0e0c02b0d59 0xac37641c58056 0x786015876c83bb 0x1cda0f1c02b0e65)) (q (w 0xac50541f98056 0x806015873883fb 0x1a82102c02b0db9 0xac35242158056) (w 0x886015889c8433 0x279a112c02b1339 0xac234422f8056 0x8fe0158346847b))) (q (q (w 0x462122c02b12c5 0xac5c541198056 0x9b60158b98849f 0x14ca01fc02b007d) (w 0xac5ed427b8056 0xa660158bc8851f 0x149214ec02b0bc1 0xac353429f8056)) (q (w 0xaf60158c228573 0xd215dc02b0575 0xac27340358056 0xb860158a3885b7) (w 0x1c1a173c02b142d 0xac36643238056 0xcae0158c0a864f 0x1afa19fc02b17e9)))) (q (q (q (w 0xac18043478056 0x54e01581528603 0x298210ec02b0439 0xac24a43498056) (w 0x3ee01580fa869f 0x30c2116c02b0459 0xac318436b8056 0xdee015846286f3)) (q (w 0x257a015c02b0885 0x59c08f437d82a2 0xe1e08e8130823f 0x1e0455587f10d05) (w 0x4ec1c8850b094e 0x2b2430680590716 0xe3e0458009085a 0x23340c388c905cd))) (q (q (w 0x734142828d10b2 0x2a8c10389651396 0xf3c00481eb0406 0x23544e588be8013) (w 0x9941cbc96b040f 0x159c057800904c6 0xe3c1b4811709c6 0x1641c581b30722)) (q (w 0x22c2168ac90c1a 0x10b44fc813b0282 0xea41388bd48013 0x22e345872b12d6) (w 0x2621680090a21 0x20e446986ef118d 0x2522057c8cd117a 0x233447b88e31706))))) (q (q (q (q (w 0x2400041419296 0x245de8c868013 0x6ce2de800903ae 0x234a1c5c21503f9) (w 0x10542a2438f8c1a 0x33414182b48723 0x1b5c1a982ff0c6a 0x7c43728219040a)) (q (w 0xcdc0238338819b 0x2594166888083e3 0xad602186d88507 0x259450a860306aa) (w 0xcde17782f30512 0xe661af8c090cf5 0xeae50684cd0b55 0x6ca1d7c2150d51))) (q (q (w 0x1e2a1d8cbc70856 0x66442d43b98ac6 0x66447e43bb91aa 0xc5c08743bd90e2) (w 0xfde3068186877f 0x88a201c1370a25 0x8e4613422388fe 0xbb42c88232880b)) (q (w 0x1f041b8869510e6 0xab41fd8b6c8467 0x1dcc0d183ad1572 0x37c0cb440d8e42) (w 0x10c1a342fb85f6 0xbee14482fa8827 0x105655689d715fd 0x1a5c211c28f06f5)))) (q (q (q (w 0x24f435b89df00d6 0xe2a216c51b113e 0x10ec022849f09d6 0x1aec04b85490a96) (w 0x1adc5ef89df02e2 0x1b2410e40978a3a 0x14ec4ac870312d6 0x185c100421d8aaa)) (q (w 0x117c21e89588717 0x10be3f1875108ee 0x18042ff824d0819 0xbf415983a88867) (w 0x4ac46a44378c76 0x8541bd443b91de 0x117422f801d07e6 0x10f6035812509fa))) (q (q (w 0x1dc073c21901cd 0x110e03588a312de 0x7f2231c51b0d19 0x1ac147819309ca) (w 0x101a232c7e30d6e 0xb0213ac27704ea 0x2ad213bc0f10062 0x189433b4467896a)) (q (w 0x3be077885088d3 0x12cc4c580eb1481 0x9d613a800088d7 0x39600386c501c9) (w 0x11b60538451013d 0x24aa245c557080d 0xeec46e448d98b6 0x1064616814e8777)))))) (q (q (q (q (q (w 0x154c2034495920a 0x12662d485ed030a 0x10664828c2d0831 0x16a42f684990062) (w 0x86c13a800c8063 0xf3423682770226 0x43406a802907c6 0x1dec482803101e2)) (q (w 0x2f4c0c285ed080e 0x12d4201400d8b52 0xa433a8b428053 0xc62f6877b001a) (w 0x3c62f68cad0ef5 0x213ac3bd1265 0xe404f827784f2 0x109c06980d5079a))) (q (q (w 0x2d0c030804d00ae 0x2414006818501e2 0xc42f684070ef6 0x58406981a88063) (w 0xc202bc06116a6 0x11ba018c5a917a6 0xdc19240f1935a 0x272a086c10f021a)) (q (w 0x2dc4a843259822 0x272c1d08ac4816f 0x2cf44a085008743 0x17ac208874d1436) (w 0x114451084ba877b 0x32400944518796 0xdfc008446d8f26 0x113c24b437f8702)))) (q (q (q (w 0x133606a8b528933 0x15c02a81071299 0x1c4424b854316a6 0x18448281850e36) (w 0x2d0c1dc84070ef6 0x183424c80eb09ae 0xff400683ed0062 0x16a45e985ed120a)) (q (w 0x114406484ba80ab 0x13740c784970796 0x1dec482818500aa 0xc41fe800d07da) (w 0x1562d48bd30bda 0x1541dcc5f30379 0x69c018834b08ea 0xf3c2d485ed17a6))) (q (q (w 0x13ec4cc871a80ab 0x114659a84990ec6 0x1c6c2b1886d0f4d 0xf3c2f981bd08a2) (w 0xfb41a581a708ea 0x24143bd83fd001a 0xc42d48bd30bda 0x2f4c1fe80550932)) (q (w 0x114625484d880ab 0x138406c8a370741 0x126606a8451030a 0x2d6402c8abf074d) (w 0xe9e027815d06a2 0x34c0838277002d 0x1844828185074e 0xb5c0f584070ef6))))) (q (q (q (q (w 0x61c06c87e105ee 0x45200bc68b0e12 0x27613c809d061e 0x104410186f30379) (w 0x45c02c850704c6 0x41c24b815d089e 0x27404f80370072 0x69c482818500f6)) (q (w 0x1ee203877b00c2 0x1f8c5ef80170002 0x2d0c4828c6b0696 0x1ea424e84e1001a) (w 0x17b42d48bd309b2 0x1aa200bc03100aa 0x126400b409d84de 0x1dec0068b4300c2))) (q (q (w 0x31ac0c383bb080e 0x16a45e9890500aa 0x3ac27040178bda 0x2f4c4828055002e) (w 0x57200bc5ed0b52 0x6143c9809b15c6 0x81a02ac0cf01d6 0x154482409f8712)) (q (w 0x17b45e984070ef6 0x22141dc40558b52 0x1b6410582d8822b 0x1a2c2f982ad0e12) (w 0xa2450a8ac50486 0x3640798187040e 0x10ec47984bb09ba 0x17b42d4885d0062)))) (q (q (q (w 0xf34224844f022a 0x11d41e783fd07da 0x69c1a583bb120a 0x2d0c01e80170062) (w 0x342d48bd300aa 0x102c2e741158bda 0x141c00085630472 0xd2c3f18bdf1506)) (q (w 0x5c42e80310876 0x2f4c00680551686 0x136424e85ed0b52 0x15645ec4203822a) (w 0x116c03d85cf0fc2 0x141c00082390816 0x5d45ef8ac71506 0x127410187e30fd6))) (q (q (w 0xd2c27084d901b2 0x5c42e80310876 0x3402a8b43034e 0x2f4c482811518d6) (w 0x4543d485ed0b52 0xf2c24b40178062 0x5e5e980170792 0x13ac4dc87d90e85)) (q (w 0x82c18640558b26 0xa8439682d9054a 0x1f8431f861f04fa 0x278c2a3839900aa) (w 0x1c3c50387a10e12 0x1f043458bdf13be 0xf40c387e30f4a 0x36442b80f30a36))))))) (q (q (q (q (q (w 0x12a454389d104ea 0x1dec22b847508a6 0x12f4080834b0776 0x21fc478848d135a) (w 0x2174018843b11e6 0x16a42038905004e 0x1e4a02ac5ed002e 0xd4402781650136)) (q (w 0x10ec02a860d040e 0x354018818510ba 0x2414203877b135a 0x1562f685a9002e) (w 0x1a1c5f080150219 0xb842e8862504ea 0x150427585fb17d2 0x1f044cf87a10f86))) (q (q (w 0x1f843068a270b26 0x241406a8407030a 0x66442988670ef6 0x2f34298407b891a) (w 0x1ec3cc827506b2 0x1ee2f680270696 0x26e254863f0c3d 0x272c0c380f3077d)) (q (w 0xd64351827d0136 0x3540c2879904ea 0x1e94387812b0ef6 0x26e2f68905004e) (w 0x7ac27983f31479 0x89c30b82630ec2 0x2594098899f0556 0x21c13283a3074a)))) (q (q (q (w 0x25a400086010c36 0x1f0c563809b0fc2 0x4ac3e087eb0f42 0x1ec445892910ca) (w 0x12f4013848d00aa 0xd2c080848f135a 0x17b448284070776 0x5c23a85a90062)) (q (w 0x53c222817680ab 0x17b400b80550922 0x5426c40178b52 0x17b40c2848a802b) (w 0x1ee00b8bd680ab 0x2944e880670799 0x61456b825d1686 0x21c2f6877b001a))) (q (q (w 0x17c5a1409b80aa 0xadc3c383cd096e 0x17442e481bd0ab6 0x26c13182650bfa) (w 0x2edc0f58559072a 0x11c41e78593147a 0x1f043d0800d010e 0x5c02a87eb158e)) (q (w 0x16a403d848d0fc2 0x2d0a04dc0010bda 0x26c01c86c30f26 0x17b40c2807b0ef6) (w 0x16a400b8055001a 0x16a42f680550832 0x17b424a4055802e 0x20d4478409b8b52))))) (q (q (q (q (w 0x2232086c62708c6 0x17242148b431702 0x4342e885c716f2 0x6142c98be905da) (w 0x1dec2b3809b001a 0xc43e087c30696 0x1f843138055091a 0x9d42d485ed00f6)) (q (w 0x4362f6807b0b52 0x156c307828907ed 0x189c3d287b1037a 0x9d408685ed0fc2) (w 0x1ec2f683bb091a 0x1ac4100410d8b52 0x183c3158629022b 0x31ac0c382890b36))) (q (q (w 0x175c5db83cf07a2 0x164c4ae855b0baa 0x53e2b787eb158e 0x2e041f6846d09b5) (w 0x172421483c71686 0x340c285c716f2 0x5de2f684070ef6 0x156c208814f0b71)) (q (w 0x13cc102875e829f 0x11f44d4865f098e 0x24a447883a508f2 0x174445989fb0bf6) (w 0x164c0a781bd02ee 0x1f841a585670202 0x1e543e087c30f42 0x69c24687a50f62)))) (q (q (w 0x1ec2f683bb021a 0xc42d480550136 0x440328056821b 0x284160821b16b2) (w 0xfb420081130152 0xc400b818509c2 0x26c0db8b4300c2 0x434472800d00aa)) (w 0x1962f685a9080e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(3,1805962143481282566),(4,14698537099),(5,1040418382992457758),(6,1105953),(7,68010157864983578440507531),(8,98967590600843),(9,626446022704158281875865084041),(10,13893157015),(11,14027276321),(16,2535598340524221206903788415500320),(18,96721149830542548432846878),(19,1892559),(20,120410080518291),(21,16617317561419300461217300369379508230),(22,53175488817531951890484530488921219104),(23,8043694749126906568850),(24,1794081),(25,53198971783196262018416775),(26,30226724568579333198987293),(29,557121380504172481232619307142),(31,309515236545769524621889232925),(38,67707336141291159668482081),(39,539798683504857145659517730962),(40,8671010166566150332530),(41,71032472504116885889171594),(42,1117019165318135841),(43,41874576550435946602535983275750596747),(45,4746653355892999837050313785360439),(46,129207314800754),(47,936862535705043083),(49,4612122918173140279328),(50,9150621011632018604065),(52,1058472921126355058),(53,10551947481160811274251),(56,15089589791725851959306),(57,9150512881256066441231),(61,15101018145),(62,19647258430245742634549270),(63,139104932528309),(65,932325396946477086),(66,8302016730051875758218),(68,1116998272919207993),(69,9150404794861318799392),(70,1819512526527094794),(71,1058466322848276615),(72,35737886253073),(73,916183833466578105988018880562),(75,321026965525019457111936381779941646952060755439140870),(76,8707786551777073176713),(77,1245217),(78,117269494144196338226921506),(79,7084387457061372788762),(81,1058466322915647630),(86,309514329630138465305336471574),(87,5111746643765315411758913308508191),(91,76171477274726773383766071),(92,940939013525403965817992208413),(94,74960116142554318387806238),(95,936862535503962257),(97,1017933924792713330),(99,124255217016946),(101,1121524415823536281),(102,312047499297970129331924029042210458677167662586478598),(104,1121524415823773900),(107,104576695564622343550132250),(109,19647110820264355939172366),(110,9298217483321558556807),(114,10276976379467807206752262),(115,16321753051493542756696070),(116,12986944727638216384544),(118,10067533938),(119,1135043456009134108),(120,954876934013198478),(123,70726772624412777812230184),(124,8080511673881502826610),(125,20771641892936388287938569776889348128),(126,123707944271896),(130,8080583733674698309770),(132,1139534964230520946),(134,1117019163908268065),(136,1139539363686375538),(138,247613398103517349159771635746),(140,15089589791726120427526),(141,1121530463070601422),(143,981886983817388059),(144,940939013525403961419945697309),(151,15101231249),(152,32989308600346),(154,4464548963384440586272),(156,707150362641645626),(158,70730425516595134570651674),(159,1058466322848104562),(160,6490995069910369124448569723273248),(161,557129238669591904271804588063),(162,931005871429933259521228963936),(163,38884462676264130927647717288361721888),(165,9150422813657874776121),(166,18136064199188913963876374),(169,247617327407619541427951116322),(170,792729752825061391),(175,9298140911124588765262),(177,3579082717203257491473),(180,136901345615986),(181,116009685147786),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,17044175241230),(188,12765561280206010277919),(189,2028481148541181603076424155406370),(190,8670987648569691291822),(191,50583642456090),(192,9297978754050212732982),(193,168796671310351851357447636595587059949602),(195,12214255649),(196,1135030811692597264),(197,11806208973589243486237),(198,11806208973589176360985),(199,129208119640178),(200,113652235457531251960594505),(201,16617317566374689056132723329823137815),(202,960673812940915499691307376719),(203,16926990841650492131721238),(205,127007083249814),(206,12765561280206480253002),(207,1013389634442616855),(208,136904701190279),(209,1441187618913386528),(210,14094114963),(211,8265069192108837552161),(212,9298023808194401697969),(213,29318849468124207614500886),(217,1058466322848497798),(219,10268860530),(222,8634085138376321482785),(224,1823976541990764550),(225,3691708065215589379378009461702673),(226,1841990940500246534),(227,80273610948643),(232,98967590600871),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,13578425000093626638381),(237,14905419600110310195234),(238,61147003124510512802469198710606266440),(239,95117554827398),(240,307039356319764441765379637276),(241,1787984033285242952),(243,1135036308512653446),(244,194621209362531),(248,1414163272303001611),(249,1324114368224616454),(251,2515308503280075520234416035397666),(252,1824012830304206920),(253,1013423729169260689),(254,1747451636638908488),(255,24181431311140196295327758),(256,1837523629186318408),(258,1769969634775760968),(259,58035302350015978734583834),(265,409868250168680467),(266,1751918947952836614),(268,1769933346462318598),(270,16617317568843617110169848269150330906),(271,19647221536770239666315286),(272,63140865398124028221031242144504447048),(273,66196436693304502038814734),(274,36272091640008665385730100),(278,1193230081073897613502191620003070664092303370),(279,37782953631507184999530530),(281,47756148903451859592937502),(282,517972787932479526),(283,1053947875585507377),(285,1053962173465305238),(286,14942272545964605792262),(287,15089702383366206349318),(290,299613227610234533879222730786),(292,30226244894692669781499910),(295,14942425704640249831496),(296,9335174021861546049650),(297,1058470170803470504),(301,9298226494914899878030),(307,7870367244415686452791706793541649),(309,1040451924674576498),(310,15053106169082507141192),(314,9298167925029865488417),(315,98967925956747),(317,555396320233986056471815510634630555992074),(319,2515288693821595278891962281033762),(321,18136064266755552825303066),(327,14351814606019314769930),(328,139103389261938),(329,11289920815357093109778),(330,9150296712870456139806),(331,1666395641519423511),(332,14351832620417824284678),(333,128108541395150),(334,37480722275694266527842348),(335,15052993577442286829597),(337,128657559011467),(343,1116992773347090489),(346,32040223802813787805122575),(348,34456525915544701768908806),(349,307045703955139225257006268448),(350,1825612476385536330874805383479311),(353,1135044010866016371),(355,1139514620849135674),(365,15052993577442018426905),(366,1058472919582457970),(367,828762947891413043),(369,63779392602162),(370,1058472916629209118),(371,145657469609199642671983077534381105168402),(372,13892763783),(373,12986944727088460570656),(376,123617129618052973334986786),(381,299616248301339463385859964953),(384,299611715936415142285970522137),(387,777502511240898437642916806682),(388,2028399433919380983149711151349784),(392,16712007737),(393,6752269527285920612497),(394,109412398879115155631464527),(396,86441553675610017862246425),(397,9150449851753615007760),(398,100955857835763100998164497),(399,1058459725644046478),(401,1115125743146102711470055765401584230054576134),(402,65892287042749350055206967),(403,2028436574538595664740951072702495),(404,3449203),(405,36271464338120168576712728),(410,589433529093262897542433812401564720250903),(411,156547503083042128428006817740758154731546),(413,123707273224246),(414,139103993348269),(415,1837523629186359375),(416,9298280535914895179891),(417,111229772515131321293602870),(418,15100739608),(419,23575307942155871548686342),(420,1010265462141132823407404638240),(421,8265123235304366096417),(422,1657393389530579024),(423,4237642504136567911243672469065987764974460962),(429,916146359274931756155043266610),(436,1135012671697158205),(437,2535548817784198423395765091368994),(438,2515266397298923014271456770277404),(440,35737886392352),(441,111833718681880553656836146),(442,1058466323251191922),(443,5111627788824797183853636775968800),(444,52174227224088951577941800193437548550),(445,14315123814493904920648),(446,981886975428763675),(447,1139514620849135755),(450,85214298890262),(451,270248416054075421),(452,1499200),(453,247613398103517356307134160930),(454,562985691509096480),(455,16912449590),(456,13355924648407215857675),(457,1612398074918617126),(459,475425196851330895593882255386),(461,11806479223652350337056),(462,7505387883296789250697935456788507),(464,34759015656392787813941270),(468,1441187618913452064),(469,1139547610358661234),(470,1441187618644951072),(471,247603725516224686323537100806),(472,129207314809039),(473,792347518684199853932508037176),(474,35738154893344),(475,1121530463137849554),(477,8265006138415519318049),(478,343041848662144463806124594928179883851835),(481,13288783955),(482,127008761258150),(491,1468216364308684806),(492,1468229558448218118),(494,8523382166934332252302),(495,114859759342597481028821024),(497,13490135175),(498,9187518995683692052594),(500,1040445326933483655),(504,202317387866183),(506,18438295717155610491609113),(507,442401),(508,563003285037121565),(511,10551785325185745502233),(513,986403780672331923),(514,1062978719373975691),(515,1008911880251637793),(516,9335174026812368273522),(518,560805281235548938996540526222769631019040),(521,23575640055607891937320966),(522,299616248522722925113529073690),(523,12765628834200420605963),(525,12175328513094859710474),(526,12175328519691929477130),(529,16617317571327355649384538369299767306),(534,583966414772609378673503750622413647503383),(535,436892599731879950),(537,4594454426481904971312435668162447631014182944),(539,7545848691664692194682847879233561),(541,8043645209524696244251),(542,30512035821975053840924863109280808301809214152731),(543,1013396231512383511),(545,47521746744197034613650580761506676754),(546,15100780697),(552,14295810162),(553,1139527814250438770),(558,1504246261309063238),(559,1504246261309063182),(560,1504246261309030414),(562,1349331213576606419231832020547063060069867543),(563,1058466322848129171),(564,1711502556964683836),(565,8080511660687363350642),(582,8486511185786645037089),(585,123709286916241),(586,105563720712225),(589,1058459725644292241),(593,1522266157712302098),(594,1522279352455815186),(596,14295916658),(597,6490985159134950370192605347315744),(598,120410819158130),(599,819754099772031030),(600,1630431714076123171),(601,14698569842),(603,14161174642),(604,139103993176252),(605,981901281160478835),(612,9297996782740225589302),(614,7859020125214430339211),(617,9298140877039728304144),(623,927841585306673206),(628,20771621605574722358410737808524582946),(630,1504284744283185166),(632,8295815045245809864730139389345824),(636,124259512238194),(637,136904701190297),(641,1558361475721682970),(642,1558296054712582170),(643,1558295504352788506),(650,11437499272096421175334),(656,517973337956999210),(660,118479157797546218477649944),(662,7505387888133931411227947395670043),(666,29319845686869884500394006),(667,539804123892523433964757057568),(669,53332488683552),(677,1585320401323032608),(686,194620672491619),(687,194621209395299),(688,562985691508891665),(689,129208120270962),(690,15705358563),(691,15436898419),(692,15705333875),(703,563012631691485213),(709,130306826453197),(717,13208413748962376736809),(718,11585654277002850959419),(719,8080196385067437056042),(720,13282196222757367775272),(723,9335174024061777281193),(724,159),(729,12214255646),(731,563016481593188412),(734,14698496147),(737,69521278336081311319507059),(742,111229698818180833809653831),(748,14020088509751536082989),(749,15503376519),(755,120407060537458),(757,12322906976431257542726),(758,193),(759,562985691509030944),(761,481935193277063238),(765,202317388120144),(767,202317387923504),(768,202317119488048),(769,409860003831472142),(770,139104596959389),(771,7600878292668978028559),(774,183),(779,15089887047994768236578),(780,6715317436811363737627),(784,1013393482733314071),(791,1139539913509396685),(793,7084261372214187917342),(795,13724918087124272185396),(796,931043344219167655751412285492),(798,139104933027954),(799,136905641074802),(800,1053955570891857998),(802,35737886261265),(807,309521583406471128460841713695),(808,13577366647034503503951),(814,1693419988130267224),(815,1693419988130267192),(816,74960485185573316563566622),(817,931042139757982528364947710013),(818,15237370936287136309265),(820,63779392733266),(822,136905574121529),(825,4612212999513684181024),(827,1711436585663037500),(828,14020088509750865256508),(831,129207784546474),(836,11437526317883373985814),(837,432),(838,563016481593196636),(839,37783175028475312430604314),(840,113652604860811277862076457),(841,475423383278404302773246763041),(842,6979977264),(843,12987052816778052313120),(844,11806461178465904492561),(845,53332220174368),(846,3837283091039662768160),(847,7084369466306188484638),(849,94905288935630121780789279),(852,14315123789751604543522),(853,2312442301262406305528384630046738),(856,15089887040847405711394),(857,3449143),(858,39216647955993635042601702099306913932),(859,3514655),(860,3547451),(861,12765561280205473407007),(864,16980582514),(865,62871780292669494613074056),(867,108207347195519275251580986),(872,86446239720617418101612566),(873,9150593972441799458873),(874,1135035763991093344),(875,14499591230488700059682),(876,32040223802813787805122570),(877,2515266397298923009767857142906908),(879,3187043),(880,52174531574135881825911143057186021425),(881,3186983),(884,3350823),(885,119860660609139),(888,7564079388915934544008),(891,3186995),(892,17594266599438),(893,11806208971389213605905),(894,3187015),(895,3383607),(897,436884902009831455),(898,981897974974726225),(900,3547447),(902,10551893412126692425745),(903,3416379),(905,921139219441970303187357696050),(906,129207784136843),(908,563016481593065532),(911,711649014735487006),(913,120410617798861),(914,36574286156377732552253472),(915,74960485185570012660121622),(917,3547457),(918,30790016974870),(919,10884029392041627942946),(920,3219787),(925,3318099),(927,1035908187906162790),(930,1000285777286429109445917474850),(933,563003285842821152),(935,896344759403363218228358414410),(936,3514703),(937,579425458704555253046377447483),(938,3187027),(945,139103992914077),(948,127008291520662),(952,1116972981198831736),(955,1711436585058926652),(957,1008911880251736097),(958,1053922586415644778),(963,1017928976990388338),(964,1228871),(965,8338874179505261527154),(968,29319698112917294823981078),(970,3416427),(971,3481963),(972,139104932905173),(973,139103926132850),(974,927828391167139870),(975,123709756645490),(978,3408064),(979,1139547061006008435),(980,119860996128883),(981,1139547610359103688),(983,9150512907648506642489),(984,3416435),(985,8634058125027579117706),(986,777474102996887604790609461278),(989,120408737988662),(992,413),(994,8634089656822779183249),(995,8634062628077853401235),(997,187),(998,563003285842886688),(999,6491138615640113003696900110884896),(1001,127008761045127),(1002,1657384041802375185),(1003,9298194907592080949304),(1004,1657393389329195085),(1005,1794195),(1007,616564261504849560192244039702),(1008,9150593972440189042721),(1009,428),(1010,123709018054801),(1013,420),(1015,15100747921),(1027,14698078355),(1030,416),(1033,120410079911963),(1035,7084387426824400338976),(1045,3357573164031870754841),(1051,32438948806682),(1062,7416298266895443984529),(1066,8634058098081557733406),(1067,864775251229229120),(1081,124523823969265791388745760),(1082,7018293135022669957784852675117087),(1084,819735405792378934),(1086,837749804301860922),(1088,17594266632214),(1092,981864992377716826),(1096,11806208973589243494429),(1098,127008224387187),(1099,871584747920597216432744775712),(1100,1585320401323024416),(1104,1134987379708313724),(1106,15638012054),(1107,9335169523211465982067),(1109,10551974491763392094230),(1110,53332220182560),(1111,34458075586179676921987090),(1112,1504255607157899278),(1113,1657384043480358991),(1117,10551803340134145040406),(1127,2914878330609317658641),(1138,105563720744993),(1148,14698586266),(1154,1008911880251703329),(1162,8634112177563386011744),(1169,911200039874679658851469107230),(1175,1103501769634365555),(1180,9187460449436949430387),(1184,9298167939323516395550),(1187,123159127916625),(1191,927847082864812096),(1193,292766414593589277),(1194,14697947250),(1196,53332488618016),(1197,1504255607157899334),(1198,196819561537571),(1202,32989308665882),(1204,1117019166458323040),(1205,35738154827808),(1207,10551947470165694996502),(1208,5801383230797183359292692140400662),(1210,837768498281513018),(1211,810742502202261534),(1212,827043686533867342118183862342),(1213,100957333674368742474727496),(1214,8264979067335235330075),(1215,11806208974138932191257),(1216,864790096045736000),(1217,14698102898),(1218,8486484160886587252763),(1219,129207314825421),(1221,14698070130),(1222,1139547610761756872),(1223,1139539913509036205),(1224,104579868404599722252656671),(1225,139104932561010),(1226,3383611),(1228,124806650757288),(1229,3481959),(1232,66528238952536),(1234,9298217483321558556876),(1235,9150566928848098377817),(1236,66527366414392),(1237,139104932528242),(1238,116562259992721),(1239,3547423),(1240,1630414673927823458),(1241,355801964828901393),(1242,1504253408134668358),(1243,436899196801646618),(1244,68726658236496),(1245,86441775180659589822799886),(1246,8264979100320718872634),(1247,4464512930189375045664),(1248,199018785882147),(1249,113648177664765879021682744),(1250,12765628834750780792858),(1251,11437526296992653131814),(1252,8634112154473641828406),(1253,517946946456313882),(1254,14020088512500382261301),(1255,563009333223759931),(1256,14295441555),(1257,95667175825457),(1258,409860003831472150),(1260,725165861937872960),(1261,86446239720617418101612558),(1263,3514721),(1264,355801414938869777),(1265,12765709902292852490266),(1268,1657384043413250121),(1269,3383643),(1270,1013424829016227954),(1273,864771402066083904),(1274,1008886590141939808),(1277,1657391190574424112),(1278,120410416455834),(1279,139104931954745),(1280,8634112159971199967296),(1281,9298276029017134923869),(1282,69521278363136448215449715),(1283,3416445),(1284,120410080493651),(1287,123708950945937),(1290,517946396431958042),(1292,2312442302471332147667059121340448),(1294,114363102470286),(1295,58830449360938),(1297,15772377202),(1298,12064621012759039246370),(1299,9150449851754554531870),(1300,16712106041),(1302,10551803352778528759833),(1303,120410617774219),(1304,35738154696721),(1305,30225285546889652440727562),(1306,8486340029205837258813),(1309,544971292731113504),(1310,1612355193964904486),(1311,544988887132012576),(1314,8633787858466026315806),(1315,1035948325114331336),(1316,936862535235526801),(1317,139104932765865),(1318,544988887400448032),(1319,8486340030308973068315),(1320,3473533),(1321,3481969),(1322,2028466290842674116885172300431366),(1323,16980582581),(1324,138554371612844),(1326,68726658187306),(1329,120410684883144),(1330,3039543),(1331,539804123671144490682269941792),(1335,64475265903537215234865257122017591328),(1336,792356587177400500631468638240),(1337,9298275992726473170974),(1338,309521583406471142754828648480),(1340,13651153631026661179442),(1341,68727262240860),(1342,68727262240828),(1343,1139547610627539144),(1344,1058466322848465038),(1345,856725237389638869256136818714),(1346,116562125267079),(1347,14295416946),(1348,123709286514833),(1350,1121523315976298665),(1351,109412029908202684592807978),(1353,16980541501),(1354,292766964819165209),(1355,13208413755560050876454),(1356,542278794823679445675146977338),(1357,129207314800794),(1359,1135043460975263849),(1360,1765440743427858438),(1361,70730646787462470421659686),(1362,16980082805),(1363,11806479192865622130720),(1364,12987070831177366765585),(1365,16980476085),(1366,11585073225236054728730),(1367,1135036313881641130),(1368,7261360160768999016160686343028808),(1371,139104932765884),(1372,1585320401054588960),(1373,98967590625448),(1374,12886204480),(1376,123708951322774),(1377,8265069188805604884512),(1378,517946396499173398),(1379,3449191),(1382,116562125750471),(1384,12885426206),(1385,136904768422005),(1386,14094131347),(1388,16710967353),(1390,103908211294240),(1391,93702598165047054264844328),(1392,123709286867094),(1394,65893320177534707198853134),(1396,136905574105288),(1397,30225396254380090508771338),(1399,8080493645739030790198),(1400,1008919578443186230),(1402,371),(1403,1058460275534078091),(1404,139104932765880),(1405,8043600154838469697559),(1407,11806461178467179749408),(1408,129207314784410),(1409,68726658138172),(1410,1058466322915647686),(1411,16712106153),(1413,563013182521401386),(1414,15101231311),(1415,247604330274300416515931127814),(1416,86445058993852977741291542),(1417,11437499272096421175318),(1418,202324166148200),(1419,15101173963),(1421,1657384043010334737),(1422,120410281820299),(1423,127007620407462),(1425,16980541613),(1426,8043708259925788049435),(1427,11585118260681968443421),(1428,11806479192865420607517),(1430,7505387856700126030729720984199195),(1431,1040451924406165709),(1432,1098995420422660244),(1433,1630371791766306890),(1434,139104932503705),(1435,11584848044704326213661),(1436,927840490828922958),(1437,981870484633411611),(1438,104576031409769848825667615),(1440,123313975794438577060413468),(1441,67706930159792552986853409),(1442,8265123242997524987979),(1444,1139539913509298381),(1445,1008905284121591904),(1446,554659706595276793534137548833),(1447,126457931743432),(1448,7600923335263932358715),(1449,5792971277609987088523),(1450,123705595469969),(1451,914318695823736971),(1452,8043618172539877081231),(1455,67706930294907139951525921),(1456,10551803340134145040398),(1461,104576326593708772664172570),(1464,136904767873081),(1465,9150449853955188408377),(1467,1843281),(1473,96718677800160054364004384),(1474,6490985157319089344654892337651744),(1475,13208990287230585815110),(1478,123617277192009961460531234),(1479,15906644173),(1481,864770298728800320),(1482,139104932561077),(1485,1058470171944280203),(1486,1720455),(1488,1630361895557636173),(1492,581655),(1493,8670956117324985655441),(1496,139104597393612),(1497,252569993078367505851036745734),(1499,1612355193965133894),(1500,539779337260333621221463228444),(1501,136904701657257),(1502,129207314800787),(1504,299611716231621605807499042822),(1509,1139539912234213546),(1510,136904634335349),(1511,12765628834200420999194),(1513,1843233),(1516,108207347222540873015803968),(1518,792729752825872427),(1519,3514715),(1520,1098995421160906905),(1521,792729751214448679),(1522,1666466566462398514),(1524,1693419988130259000),(1525,34458075586179676921987095),(1529,108211921663782136115421222),(1531,1824007332746125330),(1532,4125806661722910743014263376384913609589063714),(1536,549957784193497929607120731413282958934050),(1542,14698496027),(1545,15100797085),(1546,139103993151661),(1547,76170370280882236046180384),(1548,1666466560019808338),(1550,9150404801458388541468),(1557,563013732276903995),(1558,15100780689),(1559,1013415479542808592),(1561,8043618185727237677083),(1562,7563885732483294199953),(1563,1139547610627612876),(1564,8080601732130087682126),(1565,12885426230),(1567,3506301),(1568,16711065657),(1569,32040223802816536584192010),(1571,203417369329699),(1572,9298212975316300472413),(1574,123616354697178089867583522),(1576,1666456664415027250),(1577,6368939089060312379133258705018920),(1578,708177872841491411418101317646),(1582,9150422813660022513722),(1584,9298140900131283918875),(1585,136904701657289),(1586,120410080534685),(1587,129207314391179),(1588,1801502528748806162),(1589,13289054361),(1590,15503794326),(1592,15503401095),(1596,15503450247),(1599,8707800064222940987531),(1601,111838108835827811588194388),(1605,70730204092622452745166912),(1606,702645112874147868),(1608,94904698711896048877920306),(1610,9150593980134220038176),(1611,679959),(1612,262473514573395310948597170191),(1613,1630361895557537869),(1614,7084401006901038776476),(1615,13651113095329265180691),(1617,1612345298024603689),(1618,8634112156672665083962),(1619,13892722831),(1620,8670902065325511540763),(1624,3837283091039662637073),(1630,1139547610359275727),(1636,15503999111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53e08382770151 0x17ea0bbc06101a6 0x5d42e8896908b2 0xf344a084550a36) (w 0x1274254850702fe 0x1e843f18bdf0696 0x2d3c2f682750f82 0x28401b803906fe)) (q (w 0x5945ab811716b2 0x19406c817702ba 0x101c0d38b4300c2 0x239400b800d030a) (w 0x6dc01885a90bda 0x154402a809b021a 0x19ba02ac017030a 0x2b1417689390536))) (q (q (w 0x170c06c80f3030e 0x21345024065801a 0x3ac06789d109ba 0x2414203877b00ca) (w 0x32461a40658bda 0x33c4e884dd079a 0xf3c5c3409b81d6 0x32626e84e1125e)) (q (w 0x13c162837f0351 0x32408581070cd6 0xdc2ad87eb158e 0x2bdc36180a5037a) (w 0x26c5a18b4d00c2 0x1dec00680650dd6 0xeec482848d080e 0x1542f681850aae)))) (q (q (q (w 0x19601885a9002e 0x95c06a80990799 0x15c0088165005e 0x29401b80390352) (w 0x2d0c5a680610d86 0x101c3bd8905030a 0x6a45ac80a4805f 0x266030804f16a6)) (q (w 0x15a064c18502ed 0x15e05480a116b2 0x32427083ed0802 0x2d0c01780610132) (w 0x1943608169036e 0x101c3bd8031001a 0x61400b8557120a 0xbe02a85ed0b52))) (q (q (w 0x26a02ac06100ad 0x33c0758185109a 0x15c01d840680af 0x16a400685ed030a) (w 0x16a42f688e501d6 0xc5c065866e8077 0x294349800080af 0x2d7c0b28b5901a6)) (q (w 0x23c421d820706a2 0xc400b818510ba 0x3401d8b4300c2 0x17b403d84070ef6) (w 0x35425d40658b52 0xd4406c816509ba 0x3260c289cb0742 0x12ec02a810709b9))))) (q (q (q (q (w 0x2d4c0b080d506fe 0x61c03280c9022e 0xc40c284fb00ae 0x2d0c03083bb002e) (w 0x101c3bd800d0076 0x16a401785ed00f6 0x72400f80e480ab 0x271c589812b025a)) (q (w 0x19414482f70192 0xf41dd8101030e 0x3401d8b4300c2 0x1a2c38484070ef6) (w 0x17b403d80310696 0xdfc04c40578b52 0x354087804f057e 0x3cc18984dd0976))) (q (q (w 0x1dec00b8031030a 0xec03d8b43080e 0x1962f6800d0b52 0x17b402a80570fc1) (w 0x156032807b0b52 0x115202bcb3108a1 0x43c02b83cd04b6 0xdfc00882c5057e)) (q (w 0xb7401b803904aa 0x2d6402c80a1014a 0x6140ae804d009e 0x1840178031002e) (w 0x1dec006803b1686 0x17b42d4807b080e 0x6140a7404d80aa 0xec5a18061002e)))) (q (q (q (w 0x1340698407001a 0x16a42f6807b0ef6 0x2a410d811280ab 0x31fc0524057806e) (w 0xdfc00881a904b2 0x13841f083cd00ae 0xbc00b818500aa 0x3401d8b4300c2)) (q (w 0x13406a80d3080e 0x16a42f6807b0ef6 0xf3412b86b4805f 0x29401b80390022) (w 0xbc5af8b590142 0x18402680d301aa 0x1ec3bd84071686 0xc400685ed030a))) (q (q (w 0x125401d80170b52 0x1f2c006c5ed0b52 0x11ec2638224802f 0x19e43478a7507be) (w 0xd6428d874b0f9a 0x1c844068a07136e 0x325c0bf402f8f82 0x70404640319102)) (q (w 0x272c021835d006f 0x47407180e1142a 0x119201dc8ab16c2 0x1f043b989d505d6) (w 0x10f42328880809b 0x293435b87510a32 0x1a6c23f87e309d6 0x5c49b88931226)))))) (q (q (q (q (q (w 0x12d407a84dc80ab 0x19603b823e80af 0x9aa03dc0d91315 0x252a046c3e50792) (w 0x26631286270d02 0x320c28a85770ab9 0x1e1414f851906da 0x76c358873b03f2)) (q (w 0xa0414b82d48143 0x197c108836b0142 0x1f0c49b88930132 0x1c2440687b10f82) (w 0x23dc27284eb0d16 0x2a612383510bda 0x256404c85f90cbd 0x29c41da83510152))) (q (q (w 0x1c8416485ed11ee 0x26632a87c10f86 0x2a600d801d0469 0x11e0238049143d) (w 0x68a064c3591529 0xdac54a40cb86aa 0x34e3aa81fc819f 0x7cc06ac1c10dcd)) (q (w 0x3ae4be891a81cb 0x2c4c07ac39f0dc1 0x1d40938174820f 0xbe40f986e50432) (w 0x1c241448b1305b2 0x289c09a410b8d16 0x19a2086c85d10de 0x1214456410f8c4a)))) (q (q (q (w 0x1f04390802c8227 0x82016c80d0e1e 0x53e496812d86b2 0x57644589291266) (w 0x18a01ac0351061 0x5a643881659282 0x21dc45e812d1199 0xc6a0bac8bf1192)) (q (w 0x5de0d183a904e2 0x14120c3c72f15bd 0x63a0ccc95908b2 0x1a5c23241a381b2) (w 0xbac46f88e7117a 0x6520d3c7e313be 0x23444a48193051e 0x1f8c35b806b1276))) (q (q (w 0x23344c884dc8353 0x146c21688d2836f 0x5c444081991406 0x238a0dec7e30d6e) (w 0x237206bc8dd01ae 0x84c10a41a7834e 0x232446681fd0822 0x80e3f186b700d6)) (q (w 0x1ca103c7ef0fe9 0x2ab2039c8d1033e 0x23ec468895106b2 0x86e4648c428423) (w 0x20e43f782af0315 0x1c63442258c0e 0x84c12ac4c10473 0x95e2088b3d138a))))) (q (q (q (q (w 0xc8a12cc4451041 0x38c1aa82090456 0x105451d8a150a2a 0x230c3d789d50c06) (w 0x236459289171226 0x59c476890f1106 0x246212dc68b0e12 0x236448b88c31706)) (q (w 0xd543a2425d91da 0x8540e082670d32 0x2fe20580be84cf 0x1cb43a582810305) (w 0x11fc51d81a7076a 0x22f45b988dd09ca 0x21ec56188d911ce 0xa3c354426b91be))) (q (q (w 0xd4c021826f04eb 0xc9c30189d506aa 0x23441448965106e 0x9de095893b1136) (w 0x13602684eb0325 0x26c25d84d1009d 0x13e0da84dd112a 0x15b432b8c9f14a9)) (q (w 0x256c623829d1166 0x13741e7849d0be6 0x1dc06c826909c2 0x26fc3a887a10f62) (w 0x27544ac84eb09ca 0x1f8c3e087a50c06 0x9dc338847f0d36 0x1f8c5ef81bc8327)))) (q (q (q (w 0x108a0c9c12b0326 0x9c406d816300de 0x13ac06c804f0ff6 0x65c40f835116a2) (w 0xa2417d8415026a 0x220c48b88c30f5e 0x4ac0b38193121e 0xc8a06dc60d04d6)) (q (w 0x28ec03a816384de 0x65c1aa80e30c06 0x24a44988289082a 0x243446386d31116) (w 0x1834135812b01b6 0x64e1a8804e81b7 0xed41d987fd01b2 0x1cac13889a70e5a))) (q (q (w 0x28ec34d828905ee 0x249448d88c50d16 0x183406d890b11b6 0x30b458840db82ce) (w 0x1adc3fa87ef0c42 0x22f45b987e30122 0x28ec1aa8162837b 0x181c04587ed1002)) (q (w 0x9ae19d822482c7 0x1dc0b187ef0c42 0x180c4ea872b00ea 0x4ac13b89b30d16) (w 0x9e606d860d037a 0xbec5a88445103d 0x9e448b88c3082a 0x36c30681bd0256))))))) (q (q (q (q (q (q (w 0x2bec3f787fc837b 0x231417b8b130122 0x249434587090c1a 0x36e06d81bd11b6) (w 0x6f6138848710e5 0x239c5b9813511b9 0x5c01380da84f3 0x206c3f788f081b7)) (q (w 0x26bc45f8319009a 0x1a2c4ea860d0a6e 0x23cc43f816711da 0x5c01388d511de) (w 0x275206dc0db11f6 0x1034300404d809a 0x3134100427d88fe 0x13941548182852f))) (q (q (w 0x69c51d83b50e5a 0x239c43d88df0d36 0x237423f874b117a 0x68c0d442a196e6) (w 0x2cf402a41a99136 0x1374258849d0406 0x13140d48697031e 0x4ac34d89b71132)) (q (w 0x275406c860300ee 0x1f8c5ef87c10ee6 0xd541a9809c80ab 0x231c1da8371051e) (w 0x15444589290da6 0x27543d280750f2a 0x36c30682a10c06 0x244c20b834680ab)))) (q (q (q (w 0x68c07088af17be 0x26dc3f180910032 0x220c487860313aa 0x4d427584e511b2) (w 0x245c48688c30f5e 0x18340b38055164a 0xf3c4da405581b6 0xd641ab84e11772)) (q (w 0x1d4427584e501b2 0x1a6c4ac821f076a 0x27617b88db0fc6 0x249448d88c50e0a) (w 0x15630680551216 0x3520c7cc2d0ff9 0x1aac3968adf01c6 0x1044134826f0426))) (q (q (w 0x2dcc4718a3b15fe 0x1cac46f88e7117a 0x1a2c4d7806b0e12 0x3563d287950962) (w 0x95c0d4c19f1199 0x26cc03b807302c6 0x354095860313aa 0x1a2c4d7806b0962)) (q (w 0x1e943ca87e317be 0x2440c783b280e7 0x59c49288c505ee 0x154306868b0e56) (w 0x2443f787fa81ab 0x35403987af14ce 0x59c02a80690c1a 0x15601380db0ae6))))) (q (q (q (q (w 0x2a0c4e2875b0949 0x68c07081a9038a 0x23c45ef807700ea 0x14dc3f1860313aa) (w 0x23b41c488bf009a 0x23cc43f80db02ce 0x23ec46a843b11de 0x15600b802700aa)) (q (w 0x152a039c79b1511 0xd2206ac4770a4e 0x35417e86b105b6 0xda4295871881b7) (w 0x234a0b1c8e91076 0xc720c7c5ef1476 0x1a2c3f189af0ea2 0x30045328ade8353))) (q (q (w 0x319c43c42038dce 0x95e2ed84dd096a 0x243c461802d1231 0x319c02985108543) (w 0x80c0598bf680a7 0x284154861105aa 0x9bc14e88b30cae 0x1e8438487b104d2)) (q (w 0x28ec1da84eb09ca 0x1f0434587a5149a 0x239c43d88df04f2 0x2dcc45e88dd08fe) (w 0x13dc2b986710c1a 0x28646c85af00aa 0x1c84136839b0c2d 0x1f0452684eb137e)))) (q (q (q (w 0x11fc05088e90d36 0x21ec46c88e711ba 0x1e8413e40a191be 0x2fe41a983b48407) (w 0x9bc35c87b101ea 0xc9c34587a504d2 0x24ec44d88d10512 0xaa606c85da84fb)) (q (w 0x1cf42cf88770dad 0x1d403b83d90db2 0xd4c0f0842f136a 0x196c32b83b50316) (w 0x9bc14e88b30ada 0x1c843d0875104d2 0x1f8c27584e5137e 0x11fc34d89590f82))) (q (q (w 0x13dc2b9860d04fa 0x19c405080550b5e 0x66c61c80528557 0x7ac06c88410bb6) (w 0x265428a8b13166e 0x320a0cdc2890dfe 0x2b7c38087b1154a 0x1b7c37187550aba)) (q (w 0x9bc1a883530d52 0x1c841d68aff04d2 0xa2409a84e50336 0x41ca88c30f5e) (w 0xaac4878883122e 0x1542d784f70ae6 0xb44a8419b8142 0x234a155c93b11a2)))))) (q (q (q (q (q (w 0x19644648877069e 0xd4c0c342ad85ee 0xed4144889f127a 0x9bc15684c9154e) (w 0x1e843e8870904d2 0x63c27584e50e42 0xaac34d87c10d16 0x2842d785730c1a)) (q (w 0xb446142b78336 0x243c48c8001072a 0x2842d7819b056e 0xd4c13781868337) (w 0x2bfc19382b786aa 0x183446386d30512 0x1f0434587210e12 0x222c4948931121a))) (q (q (w 0x2862b980a10336 0x2860508a2300a9 0x9bc03a80770645 0x66e19386f904d2) (w 0x32e39080cb0405 0x158c101c60d0185 0x41f481b2857f 0x2162c42b0583)) (q (w 0xb1405042d787d2 0x12d44f940a180aa 0x319c42b84dd0bb6 0xe2445f803b107a) (w 0x1f8c27786b71036 0x21fc2d780550d36 0x23b447888fb11aa 0x2841c4403b8142)))) (q (q (q (w 0x15401d85630186 0xda41da403b804e 0x9f433882aa8143 0x2c7a13ec91711ce) (w 0x2b84453843102d6 0x153c47c85110a1e 0x3c4d987f482d7 0x2b52007c11702ce)) (q (w 0x3c08281490a12 0x59c2a9814302d6 0x320c25e8492801f 0x1e143ad85510aba) (w 0xda430b87f50286 0x244313832906ca 0x23a43f583b506e2 0x236445e8b73001e))) (q (q (w 0xec27b88df10f6 0x16bc306827d00aa 0x1fbc157400f8ae6 0x20e41ab808b076a) (w 0xb763f787e88557 0xbec1ab83451366 0x3f2170c2ab082a 0xbe619d81b905f6)) (q (w 0xb844618b510829 0x5ac2a9811705f2 0x1b6403a8b6085c3 0x9a413782ff0d6e) (w 0x63c26487e30262 0xda408e84151192 0x12d40f342f981de 0x36427083eb09ba))))) (q (q (q (q (w 0xcec63382f7158a 0x15401d85af05f2 0xec00782e10542 0x16bc306827d00aa) (w 0xa2c15e400f8ae6 0x15400782be84fb 0x206a007c055058a 0xbec4d9828b985e)) (q (w 0x5ae47d816b022e 0x28bc09b87d313e5 0x20f42ac89870a1e 0x29e4593860f093a) (w 0x1ae40b588fd0c4e 0xec3f5868b0652 0x22fc14488fb00aa 0x42a01dc00f11aa))) (q (q (w 0xea085c12300ee 0x3c47680010712 0x30c00783888077 0xee02a803b0ac6) (w 0x242de82d713e5 0x154007803b0856 0x11fc526400f802e 0xee46c88e711ba)) (q (w 0x2ab4108871911a5 0xed435c8c1d023a 0x42c41c41378d16 0x1be4623884f1082) (w 0x36424e88ab1102 0x1f8c35b84e109b2 0x298a085c7eb0652 0x4ee09d850f163a)))) (q (q (q (w 0x23444278289166d 0x2bfc0c0416b91ce 0x1c841b48163026e 0x1a2c35c816b0f82) (w 0xf8409d8770826f 0x1f4c26e84e1096a 0x40b5819b01b2 0x226c48b88e711a2)) (q (w 0x1a2c35c85691276 0xa7c1b1861682c7 0x144403084348303 0x6d409c843902c2) (w 0x1f4c0c0883b03c2 0x1fd4137835106d6 0x28ec57f84c50002 0xec34b8897037a))) (q (q (w 0x236446e88bd1586 0x15a427b88df10f6 0x1863e087730e42 0x22cc152856d0715) (w 0x7d42e885e90022 0x98c62383cd0f4e 0x142c02c849d094e 0x102c03681050a22)) (q (w 0xf844ad8461136a 0x15cc0b3810b079e 0xca43f187510f42 0x2264262847f0fd6) (w 0x1a6c13287c10ee6 0x111c2e689b480b3 0x15b42b788b28217 0x1640a881e082c3)))))))) (q (q (q (q (q (q (q (w 0x226426284f70ce2 0x1e840b0869b0ee6 0x2a9c0f040598f82 0x16409b82ad02a2) (w 0x21cc000810b02c2 0x226434d847f098a 0x15a402a84f70d2e 0x1f443d087730e42)) (q (w 0x3c3f187510f82 0xeb414482b680b3 0x220c3d788c30e06 0x1f043908059121e) (w 0x1662b987eb0d66 0xa2409bc2b715fd 0x24a446386d31476 0x58c03080591116))) (q (q (w 0x1f043f587210d66 0x3c02a85730c1a 0x13941a44059802e 0x18606a86970402) (w 0x197c28a820d15bd 0x176403086e905e2 0xa3a0b1c2890c4e 0x7f45b088bb00ea)) (q (w 0x139408581f583c2 0x22fc0b1869b1132 0x13dc2b986970712 0x23cc43f856900aa) (w 0x23c447b88fb11aa 0x1f0c3d0877311da 0x1d4435b87c10fa2 0x1643f586b30fc6)))) (q (q (q (w 0x1660138017001e 0x4741ab82830315 0x260a0b1c7c10e42 0x1ec0cd418b822e) (w 0x24ec02c8055122e 0x239c0b387e11136 0x836013860d11a2 0xa8c0ea81d709f1)) (q (w 0x87a0eac4b30bce 0xa8617b821180f6 0x38c0b942a38f76 0x7560ea846a82e7) (w 0x59c13c895518ba 0x183402c800f00aa 0x83402c80550546 0x15641c8420d8c1a))) (q (q (w 0xd4c0ed80c30382 0x9bc07180e10f2a 0x66c3d283b504d2 0x243446386d3064e) (w 0x24b446e888b1252 0x1640078055041a 0x83601380170c1a 0x19444042a38712)) (q (w 0x3840e240658df2 0x7d20e2c06501c6 0x1a6c44c84e51742 0x15641c881c500c2) (w 0x23cc43f84f70186 0x1adc45f88f711aa 0x1a5c3d287950fc6 0x5c3e0877311da))))) (q (q (q (q (w 0x3c47d805500b2 0x9c10682a311e2 0x1fbc0b1860680b3 0x2dcc1578c1d16c2) (w 0x1643f183b50d6e 0x9f446c40618c1a 0x1cb437c888110f6 0x18840fac151158a)) (q (w 0x2e3c3e2420d8112 0x23643ea87f50a9e 0x1a0c2e887c10f42 0x164007806106a2) (w 0x67c3f4427d80aa 0x20cc423819b033f 0x2d441ab82ab0faa 0xd4434185d104fa))) (q (q (w 0x18343e087a100c2 0x6e4106406180b2 0x13dc2a980610676 0x186306805900aa) (w 0x5ac57f85b711a5 0x10fc0fa420d86d2 0x83419d80b705ee 0x1c8435c80610282)) (q (w 0x15427b87c10d16 0x1863068059001e 0x7d641c822516c1 0x244097c12f0fe9) (w 0x83602c860d16e6 0x3074048819f043d 0x1f0439081f502c6 0xc9a0cfc7e30d6e)))) (q (q (q (w 0x24ec44d808b073e 0x1ebc15782f70fde 0x8340cf833b0422 0x18430680590f36) (w 0xa4a045c00f00aa 0x1bdc56f81f30006 0xd9c13786a90dc6 0x28ec57f8a190736)) (q (w 0x239c45e8b7311d2 0x1842b988df10f6 0x1f0439087eb0d66 0xb9a001c08b0c1a) (w 0x21dc0cfc2a70162 0x58c59b88bb1192 0x25ac60e820f023a 0x1f8c35b8369076a))) (q (q (w 0x2da0f9c68b0d72 0xc0f9833b0542 0x22c3e087210282 0x164007805500c2) (w 0x188439340038c1a 0x206c0df87f680c3 0x22e08e8a2d0e1a 0x20f2030c061117d)) (q (w 0x154c0f9c08b0372 0x235402c828900c2 0x1f8c35b88bf11da 0xa2a030c0030c1a) (w 0x7d608e8a2d13c2 0x26ca039c1bb00e5 0x20f403987f70316 0x1ce45f88d503ea)))))) (q (q (q (q (q (w 0xda453e86250b39 0x26c20c5c8fd11aa 0x45c3c2851103d2 0x1ec0f4c88100ca) (w 0x1e54030807311fa 0x23b43f187a50d6e 0xc43f88d511ee 0x16400780550ae6)) (q (w 0x21c1ee40038c1a 0x18617b80b680ab 0x1645e980270005 0x236443a88dc8007) (w 0x4f448d405991b6 0x21e1ab838680e7 0x72c42188470099 0x2ab450a816316a2))) (q (q (w 0x47c02c84ab02d6 0x2f7c3e087210592 0x16634586b90fc6 0x166c39682410db5) (w 0x69c51d8aff151e 0x238c5b988e1194a 0x237c43d88d911ce 0x1f0439082c911b6)) (q (w 0x1e943ca87eb158e 0x16602c81510006 0x3a205bc25b1215 0x76c35881f9053e) (w 0x2f7400040e986c6 0x54650a806d027b 0x14b20b5c49d0739 0x18ac0c141f5822e)))) (q (q (q (w 0x28ec57f89c309ca 0x83645e8b7304f2 0x1f0439087c30c1a 0x21ec47388dd11b6) (w 0x846338800311be 0x772112c60d11a1 0x226434b84e508fe 0x232c46188c915e2)) (q (w 0x1dcc33882250c1a 0x96e00187c10f42 0x9de4928277122d 0x2c9414c81610d51) (w 0x55450a427d82ce 0x7c104827d02e2 0xd4c1aa81eb0392 0x2bfc4e38265043e))) (q (q (w 0x413b8a3b05ee 0x1c8412d82c90512 0x1f8c35b87c10f42 0x1b620aac7eb0d66) (w 0x28ec31582410f9e 0xe544638145142a 0x24c4486806b0002 0x55448d80eb1252)) (q (w 0x1adc3e087c30e42 0xc3f586b30fc6 0x10c1aa803682ab 0x234450a89cb01c2) (w 0x4ac30180190c1a 0x59c44d892512e2 0x2ac212dc7e30d6e 0x145c30586090322))))) (q (q (q (q (w 0x10c35d8507106e 0x2f7c3e087c3008a 0x9f63f58ac70fc6 0x84c35e87310835) (w 0x9f4145c34700f2 0x27544db81bd0032 0x231461985930c06 0x1f0446588c910ee)) (q (w 0x2474354427d8006 0x5c2149c12b0532 0x7c104829302a2 0xd4c1aa81eb0392) (w 0x2bfc4e38265043e 0x9f41448a3b05ee 0x1f04390825b0c1a 0x1fac35987e30d6e))) (q (q (w 0x9bc15a401f88ae 0x28ec50a862b04d2 0x180c30688c7028a 0x246c07589291262) (w 0x1f043e18155003e 0x7e10885af0006 0xa3c14c807502e1 0x38c1da83530d52)) (q (w 0x66c07a826904de 0x245c30688d1064e 0x1adc473889b1276 0x54634586b90fc6) (w 0x30341138a150449 0x239c0a8842b0b9e 0x7720a8c5af0ace 0x8463d084e509d6)))) (q (q (q (w 0x237c3e0803b0d36 0x16bc33888d908fe 0xc470801f02a2 0x1fd423a8baa84b7) (w 0x1f043d081bd0bf6 0x5f421585c70ba2 0x159c470859304b6 0x96e001801f02a2)) (q (w 0x9bc07183531765 0x66c57f89c704d2 0x223c46582891476 0x1f043908911126a) (w 0x77213ec7eb0d66 0x1a6c44c869709ca 0x77214fc16108fe 0x1394275817b02a6))) (q (q (w 0x28ec57f813506a6 0xa7c48788c30f5e 0x183413e859312ba 0x7c0a885af0ce2) (w 0x1f043d087730e42 0xc12d87eb158e 0xa8e08b8a9a8543 0xec2152c8cb142a)) (q (w 0x164c155c5fb08ea 0x1744113860d054a 0xa8421585c70b9e 0x159c12d87c10f42) (w 0x96e001801f02a2 0x185c2e8833f0bf5 0x18ac31483510d0a 0x51451d8aff0c4a))))))) (q (q (q (q (q (q (w 0x24340008395118e 0x24ac2c989291116 0x1e84390801f02a2 0xc12d87c10f86) (w 0x171c2e882aa828b 0x164c3d081450856 0x54412d892b0f82 0x7e00f80030ace)) (q (w 0x22f20a2c27711cd 0x16600f867100b2 0x804066828f00c9 0x15e45d083d503fa) (w 0x724134826f0722 0x26fc27285930ab6 0x1a6c44c827d152e 0x1640aa816108fe))) (q (q (w 0x183405b81450d2e 0x2b1c3e087a10ee6 0x7c3d287950fd6 0x83446d40598006) (w 0x1c8446f887b11ce 0xc8a05bc7c10f86 0x8a411583470df6 0x180c07180e1142a)) (q (w 0x25244b888d10256 0x59c49d889b124a 0x1f8c35b87c10e42 0x102c1098346828b) (w 0x115c3d98473007a 0x2a41e7815180da 0x23144e48ae5176e 0x59c46688cb10ee)))) (q (q (q (w 0x5140de87eb158e 0x115c3068671016e 0xc00f87c100b2 0x5c411583468153) (w 0x38404c8293142a 0x4d41a981c901c6 0x271c16a826904de 0xa2451d82f715fe)) (q (w 0x2dc0a281bd0152 0x19c402c84570c1a 0x1f8c35b87c10e42 0xc00f87eb0d66) (w 0x85424f81fc80b3 0x2cf41e88ba10426 0x24340398b450722 0x24b448d87e317be))) (q (q (w 0x242039c9291116 0x40a883950da6 0x2a5c1e7802300e6 0x24c44958bb70c06) (w 0x3ac49688dd1116 0x2b1c02c89151236 0x7c3d287950fd6 0x3a40f040598006)) (q (w 0x2bfc2cd84e504d2 0x2b0c34b8ba11476 0x329446c803b117a 0x21ec47388e311c2) (w 0x1f043b9872111be 0x1dba01dc7eb158e 0xe445d0852f038a 0x156c44c84c502c6))))) (q (q (q (q (w 0x252448b8c9511a2 0x1f043b9889b1286 0x9bc01180cc80e7 0x2edc1c88ba104d2) (w 0x1a5c23f88990d2a 0x230c46489c9152e 0x1e543e08773119a 0x1fac563859312ba)) (q (w 0x2642ad80928153 0xb5404cc13501b2 0x164c054828905ee 0x183401d807304fa) (w 0xca456386b30ce2 0x7c3d287950fd6 0xee02c84f70006 0x9a41598a2507ad))) (q (q (w 0x2bfc4e184eb0046 0x1b1c54b859b1476 0x329445e8b7304f2 0x21ec47388e311c2) (w 0x1f043e1872111be 0x2ec2039c7eb158e 0x189424e850b083e 0x156c144860f0c26)) (q (w 0xca44a1894911a2 0xbdc09b40a98fd6 0x223c46582891476 0x1acc3e08721126a) (w 0x2e8412440b78fd6 0x22b452684bd09d6 0x33622b8475135a 0x8c0668a490001)))) (q (q (q (w 0x272454b8bb7079e 0x1e5446688c90fe6 0x2dc3e081bd0f4a 0x33600187eb158e) (w 0xa2417b8099043d 0x2a405b8593019a 0xec22b860d00e6 0x7c3f58329158e)) (q (w 0x220201dc0590006 0x24ac0fa8bb71752 0x245449688dd1262 0xca43ca80590076) (w 0x7c3f587a5158e 0xe54468401f8006 0x1f3c13a403b805a 0xc1c1a983550086))) (q (q (w 0x18340c788d315fe 0x24f444f8c5513aa 0x1c840b3892718c2 0x1acc3f186b70f82) (w 0x16634586b90fd6 0x24233808f10f9 0x2661ca88c680e7 0x1394275834f0cbd)) (q (w 0x26843d087c30fa2 0x23842c986270f82 0x237c43d88e711d2 0x2404781e68153) (w 0x246402c8bbd02fa 0x1f043b987a1053e 0x16bc2b3894512a2 0xb411240598152)))))) (q (q (q (q (q (w 0xb446240cd9276 0x13ac1a740e9923a 0xbdc4d088c910ee 0x2dc3d087d10a46) (w 0xd643e0864f076a 0x164066860d0c4e 0x16bc00f80030152 0x4392809880b3)) (q (w 0x24cc313859306b2 0x16446e89311256 0xf0a02cc01f0006 0xbdc396861301b2) (w 0xf3c30688d30512 0x25444a5855b176e 0x1fac1948ac7128a 0x3364f4826c8133))) (q (q (w 0x1ddc09ac4f10ba6 0x24ec44d89431292 0x4de3e087d10f42 0x19dc2db889301f5) (w 0x83c09b86270736 0x2641ac85ef154e 0x2a43e087210fa2 0x26602c801f0006)) (q (w 0x83c5d084c10229 0x1c641cd81910bb2 0x1f445638795076a 0x17bc33487210f86) (w 0x1f043f587a506b2 0x24c449589330c4e 0x24b446e888b1252 0x7c02c8099122a)))) (q (q (q (w 0x143c492401f8006 0xa1417381170256 0x19a4307849d051a 0x1fac194889b1276) (w 0x8a412585ba80b3 0x17445bb85fe8133 0x2a61a8839f0d06 0x2a44b580f50449)) (q (w 0x1f043d088e71276 0x2a62d7868b0d72 0x22444048c2d109d 0x1c8447380a90122) (w 0x1140e040a98f82 0x22040b88a1f0032 0x1c4c146832f065a 0xd5435881db0f7e))) (q (q (w 0xca43f186b706a6 0x303449240458fd6 0xb9c59681790816 0x10dc14686090996) (w 0x1fbc3df882d0e26 0x9c415888090c2e 0x328c022896b00b2 0x1f04390889b1276)) (q (w 0xca456387e317be 0x11202cc55b0fd6 0x1641da837104de 0x1e5405489490ab6) (w 0x250c47389510f4a 0x7c001893b1136 0x2124222882680b3 0x3ee3108b128153))))) (q (q (q (q (w 0x27ec300824d04fd 0x164c17f8303073e 0x51655289c2826f 0x1f0c3d08351026e) (w 0x16443d88df0f82 0x5462d7800311c2 0x25ac0a58271040d 0x175c5874155876a)) (q (w 0xbfc181839f13f6 0x237c3e087a105ee 0x8c0a2815510f6 0x238c6528a970d8e) (w 0x23840aa835102a2 0x1f043e18059003e 0x51600187eb158e 0x20944088137104d))) (q (q (w 0x11144244151860a 0x20cc423813682f3 0x16bc0a88179088a 0x5e6616880282a3) (w 0x2fa20bec8490122 0x1f0c0be86810c4a 0x5f61ab83510f82 0x646222809105b9)) (q (w 0x1e841ab815102f9 0xad45b041518f82 0x5f63f186b7010e 0x32320e0c5d11629) (w 0x9a43f3817d185a 0xc1417f882504e2 0x9c416e41f58606 0x641468036840f)))) (q (q (q (w 0x2cdc0e582410086 0x1adc04388bb16c2 0x83634586b90fc6 0x7d41068445040d) (w 0x16bc0a883b512d6 0x51400f800300b2 0x7d60118aa082a3 0x2a5c112c6d7176e)) (q (w 0x212c41988470ab6 0xbdc3f58ac7146a 0xc1407e84450606 0x8a61aa835306ae) (w 0x156c36b81f50af1 0x211c2c9826f152e 0x7d651a884b1066 0x18942a781c10d0d))) (q (q (w 0x2440bc859317d2 0x1f0c3d080fb03ea 0x1fac56386b30f82 0xd541a9835706a2) (w 0x8a40c8822906e2 0x26411240fb86ae 0x2044413855b152e 0x24d204cc829104a)) (q (w 0x98c17381eb152e 0x89c036828d0002 0x2d8459b820d0396 0x1adc103811d010e) (w 0x1ae43f58ac70fc6 0xed418182ff0d16 0xcea0bcc96b04ca 0x2640bc81918c1a))))))))) (q (q (q (q (q (q (q (w 0x2bfc17f83050606 0x54407d83b512d6 0x1c8402c801f028a 0x1e543f58ac70f82) (w 0x62204cc0030f4a 0x1e841b481370122 0x227c49e89450f82 0x2bfc1c740fb8b5e)) (q (w 0x1c8402c801f01f6 0x3ee04c80030f82 0x24f417b8303161d 0xd541a98023113e) (w 0x17542fd413791d2 0xfcc10041459936 0x1f5c5f48617098e 0x1f0c1a9813706e2))) (q (q (w 0x227c49e88e90f82 0x252c2ad8bb7152e 0x4de3f58ac7128a 0xbfc1818269161d) (w 0x4dc1da896b15fe 0x2a5c5db8023028a 0x2a7c07d894b0ab6 0x2644a2893d113e)) (q (w 0x1c843d08ac70f2a 0xc3e087eb0f4a 0x16bc01d405980b2 0xee47380011276) (w 0x8042ca83f10af1 0x29f42788ba10c5a 0x25242e9855b1606 0x266c3cb820f0076)))) (q (q (q (w 0x29442f783b514a6 0x226c4a188e706b2 0x7ac16f403b9276 0xf3c24e8a3d14f2) (w 0x52c0798c6b09ba 0xca432f82ed16e6 0x1fac2c987c3158e 0x26631388e10f82)) (q (w 0x19c4106819101dd 0xec1ac83b505ee 0x1f4433b85d30bde 0x2641ac86270f82) (w 0x164001801f0076 0xee3068752803f 0x16608b85110875 0x2594058828505cd))) (q (q (w 0x5ac28740999102 0x3be08b843b00b2 0x1744079c68311f9 0xca407788d481f7) (w 0x3be3d287950fd6 0x2c14036860311dd 0x111c5e0413788e2 0x11d45268a3f0bf6)) (q (w 0x15ec1e78023026e 0x23ec2c988f317b2 0x2b1c3e087a111ea 0x8e47688f10fd6) (w 0x51608b8a9b0875 0x1bd435d851703c5 0x28c139840b11de 0x5140b8806d08de))))) (q (q (q (q (w 0x4dc1e78a3d0412 0x91c23a8483090e 0x23cc4f489fb0bf6 0x20da09bc59311aa) (w 0x89c477843b16d6 0x171c2e4840b0856 0x52e3f18bdf11aa 0x174409b8145013d)) (q (w 0xa7c47680230296 0x23ec46a856711e2 0x1f043d0877311ea 0x2b1c3f18bdf0d6e) (w 0x7c2d780030fd6 0xe5431088be813f 0x25400087f70fde 0x1f8c35b888102e2))) (q (q (w 0x1f945c988ec826f 0x47402c883d0856 0x17ec23a81370876 0x23ec2c988d513f6) (w 0xc3e087a111ea 0x1e9a02cc01f013e 0x10ec287867d099e 0x89c2e4409f822e)) (q (w 0x27c07d83510262 0x23542b380590ba2 0x166001801f11fa 0x27ec29082650279) (w 0x264651865e813f 0x3cc33e83510c4a 0x5c4036809f0ba2 0x23dc2bd81eb01de)))) (q (q (q (w 0x1adc56380591402 0x1fac2c987a10f86 0x21fc47e87c10fc6 0x23d447d88d511e6) (w 0xdca02cc003003e 0x45c3138677065e 0x15f41e78c6a813f 0x76c178820b117e)) (q (w 0x13bc127826d1036 0x91432f865d09d6 0x2734293852306be 0x23cc43f868d0cee) (w 0x1f443e1862711aa 0x3ce3f58ac70f82 0x177c10082f11875 0x3cc3ec84e509d6))) (q (q (w 0x164c3d088f310fe 0x26843e087c317d2 0x164313800311ea 0xc22079c01f11f6) (w 0xa2414289d90d22 0x12741808a791036 0x27c28785dd0bbe 0x45c21d811d107a)) (q (w 0x189c46a88f310fe 0x1f043e887c30f42 0x27e47887eb0652 0x20f407dc9d90aa5) (w 0x235447780b9026f 0x1ae45ef87c10fa2 0x2e63f188f10d16 0x4f6476870d185d)))))) (q (q (q (q (q (w 0x4f44d284890145 0x40c036881b0172 0x23c404f888102e2 0x159c4d08be901e6) (w 0x164313867111ea 0x1adc3e087c311f6 0xec001801f0fc6 0x235447d80590c4e)) (q (w 0x226200fc003003e 0x60a01dc47f087a 0x28ec57f89c30566 0x139430688bd16e6) (w 0x239c43d88df0576 0x1f0c39088db11c2 0x166001801f0f82 0xd4434186630d01))) (q (q (w 0x16446e8155013f 0x23843e087a10f86 0x166630800311ce 0x271a05cc60d1865) (w 0x38c14980f383da 0x87c1238353065e 0x221c51d82f715fe 0x1acc3e087210256)) (q (w 0x249448f80b90fd6 0x6ec54440b98256 0xc05c80588207 0x45c00f898280b3) (w 0xacc0fb405980b2 0x26a44e1826f04d2 0x22f45b98a3b102e 0x7c3e087c30c1a)))) (q (q (q (w 0x2384473887b11be 0x2b3427040b98006 0x5162438cb0827b 0x52e4d68a1d0799) (w 0x54635887bf0c71 0x1d413782690645 0xb340484155864e 0xc7c1138809106e)) (q (w 0x13841ed83cd1796 0xa3c19a416b81b2 0x2204345809100de 0x1dc4063801282f3) (w 0x52c078803d0de2 0x1b444d82e9068e 0x20240da891708a6 0x245c0b5856502f2))) (q (q (w 0x213c416845302aa 0x36407080e300da 0x220430181631056 0x2544492860d11a2) (w 0x7c001893b1136 0x200a009c0b900b2 0x31e49588270fde 0x23144668bcf1185)) (q (w 0xf6c54383cc82d7 0x1be03782668323 0x223c465804d123d 0x1e843b9829f02c2) (w 0x13ac14b41bb8f82 0x26dc1da837109ca 0x1ebc48788830576 0x6ee0dd89111216))))) (q (q (q (q (w 0x31a0e0c26b118d 0x1f0c3d0870d013e 0x220406f87e30d6e 0x78e3e0872115fe) (w 0x2bfc0f1809f1221 0x1f0c3d087210382 0x1f8c35b81710f82 0x2cf423f809c813f)) (q (w 0xc8a04ec7e317be 0x243c441826f082e 0x2bfc123809d1216 0x1e2c24e816b1476) (w 0x2f7c3e0872101da 0x1adc0b8801901b2 0x16bc2b288810fc6 0xc306809f0376))) (q (q (w 0x16405c8013003e 0xc7c543814a813b 0x3b606c8803013f 0x2edc2ac8b490211) (w 0xf3c1ed81bd01da 0x1fac56387c109c2 0x1f8c35b817100da 0x1ad2076c88101b2)) (q (w 0xd44225844d036a 0x26b40788849104e 0x200c0b180df15fe 0x1f0439081671196) (w 0xf420b88888213 0x1e0c35e855f00f2 0x7e4102849d096e 0xaec27284eb09ba)))) (q (q (q (w 0x10e40848bb70ad6 0x8ec27083cd079e 0x1f8c5ef845705d2 0x6403687eb158e) (w 0xa443e081bd01b2 0x4c00f80ed0aca 0x5c4440809d0172 0xc30687e30d6e)) (q (w 0x5e4063403d80b2 0x24d444788cb01be 0x1f8c35b81711102 0x231c4f6854e80f3) (w 0xd1c0218836818f 0x31c070817905a2 0xf3c51e8bb70ad6 0x6406c845709c2))) (q (q (w 0x1adc0b8859312ba 0x1fac56388810fc6 0x274306803d00f2 0x2e402c801f0006) (w 0x154c499403d8026 0x227c49e8919009a 0xe41e6404d924e 0x26b405280a700ce)) (q (w 0x202c54381b5009a 0x994428806f105e 0x63c0b180e101be 0x1c8406c860d11a6) (w 0x1f04440806d0032 0x24f444f89270c06 0x16400f8013007a 0x7c4c540138172))))))) (q (q (q (q (q (q (w 0x4c02c888101b2 0x1fcc1ba89ac8027 0xa0c1da40398146 0x2494095860d11a2) (w 0xf600988e706b2 0x1364f68ac108dd 0x28640ed81ef0479 0x238446d836704de)) (q (w 0xbdc57f88df10f6 0xe6c6198a3b1706 0xda202cc7c10e42 0x69c57f8621088a) (w 0x1c8443d88db117a 0x19e00986710f82 0x2e0c09883030435 0x19c1ac818f154e))) (q (q (w 0x1c841cd85af00ea 0x1640b888810f82 0x1f8c35b801f007a 0x4c33880030c1a) (w 0x27b43a588dc80cf 0xf34210846f08ea 0x13841ed88db150e 0x10c073406f81b2)) (q (w 0x4c418288770162 0xd645538b8312ca 0x64033825d00de 0x164440817100da) (w 0x1f043f187210d6e 0x4c33880030c1a 0x8e201ec03d003e 0x271410985070a3e)))) (q (q (q (w 0x645ef80750822 0x22043f186b702e2 0x1a2435582d480b3 0xae407986a880cf) (w 0x49403380e3051e 0x146c01840678252 0x6e44f68550813b 0x97440c809d11ba)) (q (w 0x220402c80d901be 0x2bfc1b4836700ce 0x236c45e8b730736 0x237c43d88e711c2) (w 0x1c840a087eb0d66 0x4c33880030f82 0x16600f860d007a 0x19e619812b1709))) (q (q (w 0x641a384431189 0xa0c0e680b10086 0x22044b2813102e2 0x22408080670386) (w 0x1adc02c8359154e 0x1f0439081410fc6 0x183401e80130ce2 0x15c42b786768027)) (q (w 0x1be405a82bc807b 0x260c00940598e5a 0x1ec4408117003e 0x1382009c013003e) (w 0x31840b780d90322 0x1f8c5ef819880cf 0xdea03dc8ed0c06 0x13ac2af80310dbe))))) (q (q (q (q (w 0x7c14f82bb0046 0x23d447d88d511e6 0x1dcc2d7843b11de 0x23c400187c10f42) (w 0x139464c40238026 0x1f344f1889909d6 0x23c44db80230a36 0x16bc21d88fb11e6)) (q (w 0x1dcc46a88ef0c06 0x4c3f18bdf0f82 0x7cc5438a888047 0x41ca88bf0c42) (w 0x3640b388ed0a6e 0x1adc46a88ef13aa 0x7c00980230fc6 0x3640368023009a))) (q (q (w 0x235400f89d50c06 0x5fa011c01311de 0x146c27584e517d6 0x275447988fd182e) (w 0xa3a026c8ef136e 0x7f445f849d082e 0x13ac272860d0f0e 0x26dc02686710576)) (q (w 0x23ec479887f003e 0x23dc2b2843b11ea 0x2f7c46a88ef13aa 0xc00980230fc6) (w 0x1d40598254809b 0x21fc4768a83138a 0x180c00c88f70876 0x2f7c46a88ef13aa)))) (q (q (q (w 0x30b43fb40898fc6 0x26e441e89fb012a 0x44447e81210ba6 0x13447880890b26) (w 0x1e843e88bdf0d72 0x180c3e087e30d16 0x7c477802311ee 0x4c47a88fb11aa)) (q (w 0x84452640138006 0x4a011c7c10d36 0x4a026c01f1446 0x1342b2801f0406) (w 0x11040ee40138006 0x5c009401f8782 0x1a041a883b48027 0x136009866b05da))) (q (q (w 0x16042e4833d1575 0x19241e687a90bc6 0x16942d1804d0c96 0xd4425c404d8026) (w 0xf3417683b50113 0x199c324866f112a 0x1e82026c013009a 0xd0c3f988c30cca)) (q (w 0x1ff42f987fa812b 0x1e843008271046e 0x1ea4051c3cf0f82 0x4c33586490b22) (w 0xe541918094814b 0x4ac0ff807500ee 0x1fec40087ed0822 0x9a411b87f50ffa)))))) (q (q (q (q (q (w 0x1a740a289d304de 0x2562c880a505da 0x8dc3fe85eb0ff5 0x1f8c1b880910ea2) (w 0x192417687a9079e 0x51c04a866f0cce 0x4c4a38167009a 0x24cc1ac88ce809b)) (q (w 0x237448680eb0ffe 0x57c18e84d2812b 0x1f8c4ac86b70ea2 0x1364a3804d012a) (w 0x3644208193103d 0x27540b1882b1396 0x11fc46c8b25012b 0x137a052c70502ce))) (q (q (w 0x29602680a50c1a 0x29e301801902a9 0x1834058c8c70336 0x222c494890d1236) (w 0x552052c0a511ba 0x2c448d40b580ee 0x23744458929121a 0x37c02788188163)) (q (w 0x10f40b782c701b2 0x256435b8751137a 0x236c45e8ac30fc6 0x2e60b388df10f6) (w 0x31e3b7842f0a5d 0x66c0e284c502da 0x221c48e88ad12b2 0xdf461981270256)))) (q (q (q (w 0x2aac1188aba81d7 0x2cf41318155119a 0x174424e8585188e 0x9942fd84dd09c2) (w 0xca4036807701b2 0x275434a87a117be 0x1f043f187eb0c06 0x1e82076c5a50b22)) (q (w 0x3b4079c1610f82 0x3640278afa81db 0x272c0cd884306a2 0x3b444388c502c6) (w 0x169405c80eb01e6 0x3b6306867102ce 0x2a341da80890ad1 0x24ba044c60d0172))) (q (q (w 0x36407384dd0156 0x127462381550056 0x5c426e807500ee 0x220435b832901b2) (w 0x3cc3f187eb115a 0xf3421c808901d6 0x19bc33382ed0c92 0x183444a867101da)) (q (w 0xae009804d014a 0x236459280951185 0x18340b3802b1216 0x18340588001009a) (w 0x13613783ac8057 0x236448c82890d45 0x1c14345847f0d72 0x1d2c474408989be))))) (q (q (q (q (w 0x29c440409591b6 0x249c44f88d318c2 0x13744f58502814b 0x2b42a580d90ee6) (w 0xa4a053c12b0a36 0x9bc13480e305de 0x272c193819b076a 0xd640538887118a)) (q (w 0x29604a80f3014a 0x29448580a71231 0x18340588089012a 0x11fc46c40898056) (w 0xfec1a68978814b 0x29e398820507e6 0x11fc48c815f00c5 0xbcc02640b9814a))) (q (q (w 0x76c0ec8a6e809b 0xf7c11e82150f1e 0x1dc0b940e7824a 0x35c0d1853480ef) (w 0x1ac026807701ce 0x26bc4f58a53140e 0x1dcc3bc87750e56 0x22f428d854b0efe)) (q (w 0x237c43d88e911b2 0xf3c1de406b8ae6 0x252c26e84e1093a 0x59c4ea80d90346) (w 0x1ac3a589190e96 0x1ae36080b90caa 0x236c48e88870335 0x68c09689208173)))) (q (q (q (w 0x221c00986550172 0x249c46d88c5123a 0x224360806b1216 0x53a035c60d0026) (w 0x246c49989d50346 0x1ac46e888b1252 0x4c32a80890d82 0x1162ad804480d7)) (q (w 0x29f4553859116e1 0x2f8a05cc3591372 0xc9c18382d304ca 0x227c0008289066e) (w 0x2744698919127a 0x1acc301812b00da 0x35e34586b90fd6 0xcac3cc83ef1409))) (q (q (w 0x220406c80df09ba 0xbac44c84c5012a 0x22f456180a50076 0x237c43d88db11b2) (w 0x1adc3e087730caa 0x2952073c7e30ea2 0x117462380ab07de 0xf3c24e84bb140a)) (q (w 0x3cc3cc84e109ba 0x1d440cc851708fe 0x1fac19487e317be 0x4c2d780d70256) (w 0x2754301801901b2 0x157 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,1117019714067316767),(3,1805962143481282566),(4,14698537099),(5,1040418382992457758),(6,1523745),(7,9150643533478849101855),(8,98967590600843),(9,136352328269855),(10,13893157015),(11,33),(15,7464233779847474707332665858228301),(16,2535598340524221206903788415500320),(17,2515318404382648894076136465227808),(18,96721149830542548432846878),(19,1892559),(20,120410080518291),(21,344404141326167569812631898524319268208671),(22,309519770349819128640803627040),(23,309514329630133965006055931930),(24,414381195644887066),(25,53198971783196262018416775),(26,3205006984895945534208767428935710),(27,32038157726939636452900870),(28,581898014790524409870815772688),(29,3925385819705525377156455075451391926396510235),(30,208915598712892),(31,309515236545769524621889232925),(34,11327975890574078750878162870874427112702353866783),(35,58830448975883),(38,1441187618577784864),(39,38385880409104717546043189541492367475),(40,8671010166566150332530),(41,8670956116225004118170),(42,8523382166934332498065),(43,14698143891),(44,122514779394514645811241173380281888104470),(45,4746653355892999837050313785360439),(46,129207314800754),(47,936862535705043083),(48,76171477274726769692713015),(49,4612122918173140279328),(50,123615579906890551083130902),(51,47525012556335289243958113809715167263),(52,1058472921126355058),(53,4685791281475193810644015610331167),(55,39050494454038896384899596524366069783),(56,15089589791725851959306),(57,71032472508611137990008890),(59,10551893424771143294983),(60,4665404849845334543729540785758234),(61,34231515354293661120805023704944992282),(62,19647258430245742634549270),(63,139104932528309),(65,932325396946477086),(66,8302016730051875758218),(67,292766414190927901),(68,38386002177844787696795803369838215199),(69,389320416189556337433442970694880738926621),(70,9187519000631897063538),(71,1058466322848276615),(72,35737886253073),(73,916183833466578105988018880562),(74,76170370253860637745037344),(75,321026965525019457111936381779941646952060755439140870),(76,19109822904841900322993826641530314778),(77,7379418291746131566737),(78,4612122917621169643546),(79,8670902042239458984050),(80,76169411023201239434723360),(81,4746623651378641684068551990313025),(82,927843784329928762),(83,534985032062155693550524029840168015487052),(84,1035951616198672408),(85,1440717934762004660741260824022017954196603921173355692063),(86,309514329630138465305336471574),(87,5111746643765315411758913308508191),(88,4543799555341645319420775858700319),(90,2028436574538595664733254357082127),(91,569507428660697427955360948256),(92,792356885387082334173909180448),(94,74960116142554318387806238),(95,936862533691777099),(97,1017933924792713330),(99,67793143044010040792688822061474480142),(100,4611978784842451255321),(101,68457675924644693035218498172202795040),(102,1010270297844447314020462764125),(103,170157800778040553344680790671031628202009),(104,1121524415823773900),(105,1526775254897754184),(106,12987070831176561827872),(109,3925101312742167678799194081404364583195639833),(110,9298217483321558556807),(114,30829084315358019092299782),(115,2776755874217435801866341686364140055573037087),(116,4422015941553539122365721855090720),(117,2431034426963279263726448010755176693791711259),(119,475425194379431181811578036251),(120,954876934013198478),(121,6778789967),(122,6368961373795884011951493940174897),(123,70726772624412777812230184),(124,8080511673881502826610),(125,1013396238089584704),(126,123707944271896),(129,123709286490257),(130,8080583733674698309770),(131,52178486666293329288804682820804288534),(133,911224822743391332763997691981),(134,614076294640216583453972627486),(135,134697892724818),(137,53332220125216),(138,247613398103517349159771635746),(140,15089589791726120427526),(141,1121530463070601422),(143,981886983817388059),(144,940939013525403961419945697309),(150,2535598340524221206903788348391456),(151,1013426476873629712),(152,32989308600346),(154,4103507275493608906704057511201968763124858912),(155,8301899608416835862556),(156,707150362641645626),(157,120409946300555),(158,116562125750422),(159,1058466322848104562),(161,557129238669591904271804588063),(165,954876934147416206),(166,18136064199188913963876374),(168,511805285337479959051515517612377982173218),(169,247617327407619541427951116322),(170,16616952418620175685494819693216784390),(174,5111746643762880135263422631075872),(176,202316918300751),(177,2398342472198974070813),(178,41875225666765682281068367620868407326),(180,5111721883150107574207346314051614),(184,1288047087694594062),(186,4746559272451342255168236735086624),(187,792356585627828941550120304672),(188,16616668450029234390092447658587332623),(189,2028481148541181603076424155406370),(190,17614299346060539164616153832834195485),(192,2028481148842970336122312218394653),(193,168796671310351851357447636595587059949602),(195,51509653890049997393332488773183012898),(196,1135030811692597264),(197,6369300603522197356158538094567488),(198,11806208973589176360985),(202,960673812940915499691307376719),(203,16926990841650492131721238),(205,2028436574538595664733254357082134),(206,12765561280206480253002),(207,1193225991038563485151610531389329626622017559),(208,136904701190279),(209,129208119345175),(210,14094114963),(212,360331403046674449),(213,29318849468124207614500886),(217,1058466322848497798),(219,7018293133813522750213142809591839),(226,1012658830597341971164761939978),(227,80273610948643),(232,98967590600871),(233,94018043199622),(234,70730240959116493882179698),(235,124804368777350),(237,14905419600110310195234),(239,95117554827398),(240,307039356319764441765379637276),(243,1135036308512653446),(244,4036732989058965424496084658378625555399696406),(248,1414163272303001611),(252,1824012830304206920),(253,1013423729169260689),(256,1837523629186318408),(262,284758247968199719800367472669),(268,1769933346462318598),(270,16617317568843617110169848269150330906),(271,19647221536770239666315286),(272,63140865398124028221031242144504447048),(273,66196436693304502038814734),(278,1193230081073897613502191620003070664092303370),(279,37782953631507184999530530),(281,47756148903451859592937502),(282,517972787932479526),(283,1053947875585507377),(287,15089702383366206349318),(295,14942425704640249831496),(296,9335174021861546049650),(297,1058470170803470504),(299,71032915284509902316421174),(300,1013429773462618136),(310,15053106169082507141192),(317,555396320233986056471815510634630555992074),(321,18136064266755552825303066),(325,144294845125146088174376983191501622296582),(327,14351814606019314769930),(330,9150296712870456139806),(332,14351832620417824284678),(333,128108541395150),(334,37480722275694266527842348),(337,129207314800667),(340,15503253527),(352,1058472920723611850),(353,1135044010866016371),(355,1139514620849135674),(365,15052993577442018426905),(369,63779392602162),(370,1058472916629209118),(372,13892763783),(392,16712007737),(394,109412398879115155631464527),(398,100955857835763100998164497),(402,65892287042749350055206967),(403,2028436574538595664740951072702495),(404,3449203),(405,36271464338120168576712728),(411,156547503083042128428006817740758154731546),(413,123707273224246),(414,139103993348269),(415,1837523629186359375),(416,9298280535914895179891),(418,15100739608),(419,23575307942155871548686342),(429,916146359274931756155043266610),(436,1135012671697158205),(437,2535548817784198423395765091368994),(440,35737886392352),(443,5111627788824797183853636775968800),(444,52174227224088951577941800193437548550),(450,85214298890262),(454,562985691509096480),(456,13355924648407215857675),(457,1612398074918617126),(459,475425196851330895593882255386),(469,1139547610358661234),(470,1441187618644951072),(471,247603725516224686323537100806),(474,35738154893344),(475,1121530463137849554),(477,8265006138415519318049),(482,127008761258150),(495,114859759342597481028821024),(497,13490135175),(506,18438295717155610491609113),(507,442401),(508,563003285037121565),(511,10551785325185745502233),(513,986403780672331923),(514,1062978719373975691),(516,9335174026812368273522),(521,23575640055607891937320966),(526,12175328519691929477130),(535,436892599731879950),(537,4594454426481904971312435668162447631014182944),(541,8043645209524696244251),(546,15100780697),(559,1504246261309063182),(563,1058466322848129171),(564,1711502556964683836),(589,1058459725644292241),(593,1522266157712302098),(598,120410819158130),(599,819754099772031030),(600,1630431714076123171),(601,14698569842),(604,139103993176252),(612,9297996782740225589302),(614,7859020125214430339211),(617,9298140877039728304144),(623,927841585306673206),(628,20771621605574722358410737808524582946),(630,1504284744283185166),(632,8295815045245809864730139389345824),(643,1558295504352788506),(650,11437499272096421175334),(660,118479157797546218477649944),(667,539804123892523433964757057568),(669,53332488683552),(686,194620672491619),(688,562985691508891665),(689,129208120270962),(690,15705358563),(691,15436898419),(692,15705333875),(703,563012631691485213),(709,130306826453197),(717,13208413748962376736809),(720,13282196222757367775272),(723,9335174024061777281193),(724,159),(729,12214255646),(734,14698496147),(758,193),(759,562985691509030944),(761,481935193277063238),(769,409860003831472142),(770,139104596959389),(774,183),(779,15089887047994768236578),(780,6715317436811363737627),(784,1013393482733314071),(791,1139539913509396685),(793,7084261372214187917342),(795,13724918087124272185396),(798,139104933027954),(799,136905641074802),(800,1053955570891857998),(802,35737886261265),(808,13577366647034503503951),(815,1693419988130267192),(816,74960485185573316563566622),(818,15237370936287136309265),(820,63779392733266),(822,136905574121529),(825,4612212999513684181024),(827,1711436585663037500),(831,129207784546474),(837,432),(843,12987052816778052313120),(845,53332220174368),(847,7084369466306188484638),(849,94905288935630121780789279),(852,14315123789751604543522),(856,15089887040847405711394),(857,3449143),(859,3514655),(860,3547451),(864,16980582514),(872,86446239720617418101612566),(874,1135035763991093344),(875,14499591230488700059682),(876,32040223802813787805122570),(885,119860660609139),(892,17594266599438),(894,3187015),(897,436884902009831455),(898,981897974974726225),(900,3547447),(903,3416379),(905,921139219441970303187357696050),(906,129207784136843),(911,711649014735487006),(913,120410617798861),(917,3547457),(918,30790016974870),(927,1035908187906162790),(933,563003285842821152),(935,896344759403363218228358414410),(936,3514703),(937,579425458704555253046377447483),(938,3187027),(945,139103992914077),(948,127008291520662),(955,1711436585058926652),(958,1053922586415644778),(964,1228871),(968,29319698112917294823981078),(970,3416427),(972,139104932905173),(973,139103926132850),(974,927828391167139870),(975,123709756645490),(978,3408064),(980,119860996128883),(981,1139547610359103688),(984,3416435),(986,777474102996887604790609461278),(989,120408737988662),(992,413),(995,8634062628077853401235),(997,187),(998,563003285842886688),(1001,127008761045127),(1005,1794195),(1007,616564261504849560192244039702),(1009,428),(1013,420),(1015,15100747921),(1027,14698078355),(1030,416),(1033,120410079911963),(1035,7084387426824400338976),(1045,3357573164031870754841),(1066,8634058098081557733406),(1084,819735405792378934),(1086,837749804301860922),(1088,17594266632214),(1096,11806208973589243494429),(1098,127008224387187),(1100,1585320401323024416),(1104,1134987379708313724),(1106,15638012054),(1110,53332220182560),(1112,1504255607157899278),(1113,1657384043480358991),(1148,14698586266),(1162,8634112177563386011744),(1169,911200039874679658851469107230),(1184,9298167939323516395550),(1191,927847082864812096),(1193,292766414593589277),(1194,14697947250),(1196,53332488618016),(1197,1504255607157899334),(1202,32989308665882),(1205,35738154827808),(1207,10551947470165694996502),(1210,837768498281513018),(1211,810742502202261534),(1212,827043686533867342118183862342),(1213,100957333674368742474727496),(1215,11806208974138932191257),(1216,864790096045736000),(1218,8486484160886587252763),(1221,14698070130),(1222,1139547610761756872),(1223,1139539913509036205),(1225,139104932561010),(1228,124806650757288),(1236,66527366414392),(1237,139104932528242),(1238,116562259992721),(1239,3547423),(1242,1504253408134668358),(1244,68726658236496),(1245,86441775180659589822799886),(1248,199018785882147),(1250,12765628834750780792858),(1252,8634112154473641828406),(1253,517946946456313882),(1255,563009333223759931),(1258,409860003831472150),(1261,86446239720617418101612558),(1263,3514721),(1268,1657384043413250121),(1273,864771402066083904),(1274,1008886590141939808),(1278,120410416455834),(1279,139104931954745),(1280,8634112159971199967296),(1283,3416445),(1284,120410080493651),(1287,123708950945937),(1290,517946396431958042),(1297,15772377202),(1299,9150449851754554531870),(1300,16712106041),(1303,120410617774219),(1304,35738154696721),(1305,30225285546889652440727562),(1309,544971292731113504),(1314,8633787858466026315806),(1315,1035948325114331336),(1317,139104932765865),(1319,8486340030308973068315),(1323,16980582581),(1324,138554371612844),(1326,68726658187306),(1337,9298275992726473170974),(1340,13651153631026661179442),(1341,68727262240860),(1343,1139547610627539144),(1344,1058466322848465038),(1346,116562125267079),(1350,1121523315976298665),(1351,109412029908202684592807978),(1353,16980541501),(1354,292766964819165209),(1356,542278794823679445675146977338),(1357,129207314800794),(1361,70730646787462470421659686),(1363,11806479192865622130720),(1364,12987070831177366765585),(1365,16980476085),(1366,11585073225236054728730),(1367,1135036313881641130),(1371,139104932765884),(1372,1585320401054588960),(1373,98967590625448),(1374,12886204480),(1377,8265069188805604884512),(1379,3449191),(1382,116562125750471),(1384,12885426206),(1385,136904768422005),(1388,16710967353),(1390,103908211294240),(1391,93702598165047054264844328),(1396,136905574105288),(1397,30225396254380090508771338),(1399,8080493645739030790198),(1400,1008919578443186230),(1402,371),(1404,139104932765880),(1407,11806461178467179749408),(1408,129207314784410),(1411,16712106153),(1413,563013182521401386),(1414,15101231311),(1416,86445058993852977741291542),(1417,11437499272096421175318),(1419,15101173963),(1421,1657384043010334737),(1423,127007620407462),(1425,16980541613),(1427,11585118260681968443421),(1428,11806479192865420607517),(1431,1040451924406165709),(1432,1098995420422660244),(1433,1630371791766306890),(1434,139104932503705),(1436,927840490828922958),(1437,981870484633411611),(1440,123313975794438577060413468),(1444,1139539913509298381),(1445,1008905284121591904),(1447,126457931743432),(1450,123705595469969),(1478,123617277192009961460531234),(1482,139104932561077),(1485,1058470171944280203),(1486,1720455),(1488,1630361895557636173),(1496,139104597393612),(1499,1612355193965133894),(1501,136904701657257),(1502,129207314800787),(1510,136904634335349),(1513,1843233),(1518,792729752825872427),(1519,3514715),(1520,1098995421160906905),(1522,1666466566462398514),(1529,108211921663782136115421222),(1545,15100797085),(1546,139103993151661),(1548,1666466560019808338),(1557,563013732276903995),(1558,15100780689),(1563,1139547610627612876),(1567,3506301),(1568,16711065657),(1571,203417369329699),(1572,9298212975316300472413),(1576,1666456664415027250),(1577,6368939089060312379133258705018920),(1578,708177872841491411418101317646),(1584,9298140900131283918875),(1585,136904701657289),(1586,120410080534685),(1587,129207314391179),(1590,15503794326),(1592,15503401095),(1596,15503450247),(1601,111838108835827811588194388),(1605,70730204092622452745166912),(1608,94904698711896048877920306),(1614,7084401006901038776476),(1617,1612345298024603689),(1618,8634112156672665083962),(1619,13892722831),(1620,8670902065325511540763),(1630,1139547610359275727),(1636,15503999111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c1aa8043075d 0x1345568a1501c2 0x2ac48788831186 0x2754301812b0032) (w 0x1a2c35c87c10e42 0x55407581708157 0x1c1448588c500ee 0x1adc0748887123a)) (q (w 0x39c05580d78fc6 0x16bc306806b0026 0x3a604e89188157 0x2943a586c111d1) (w 0x227c0aa40eb91b6 0xbc00c88d3127a 0x3a409589d50c06 0x3ac09586c1005f))) (q (q (w 0x3640aa84ec81d3 0x1f8c0cd80e30ea2 0x2474382890b118a 0x2ac07580e9110e) (w 0x552055c60d0026 0x2f7c0db84b101e6 0x275400c80d90fc6 0x11455640e98c06)) (q (w 0x220c4618913009a 0x2740748911121e 0x1f0439086550256 0x24a022c68b0d72) (w 0x2e8406c832b0b2a 0x66c06f855b098a 0x35c45689590512 0x2474382890b118a)))) (q (q (q (w 0x39c022891f110e 0x1e9456383290f2a 0x1ac00986550fd6 0xba022c0ab0c1a) (w 0x3ac095856504a2 0x4b41288926805f 0xbc443891d1242 0x2ac2b2804501d6)) (q (w 0x183403580130caa 0x2ce2017c60d0162 0x1165ca86830bd2 0x252a02cc0591101) (w 0x25aa035c937005a 0x2ae3e087a10866 0x3640f5849d0fbd 0xf84636858d09b2))) (q (q (w 0xb1c64e40b18b46 0x2adc2f2866b160e 0x35e1e6898d0c92 0x21f413080331575) (w 0x30540a4815b02ae 0x101455585cb0b7a 0x178c2128b010972 0x15642b480b101ae)) (q (w 0x35e31780d68067 0x144425a842710f9 0xbbc56f40e78a1e 0x86435486e50502) (w 0x220403a80e1051e 0x29fc073811702e2 0xcc3e98c6301ae 0x1dc055826504d2))))) (q (q (q (q (w 0x1adc3598001009a 0x1f8c3f587f50e42 0x22f405281a90f82 0x195446f887b11b2) (w 0x15cc0b3802f0c1a 0x199406540338026 0x56464e40ab84e2 0x129c26a85e50cd6)) (q (w 0x26343248ab711f2 0x18bc63180e7879a 0x1b5c16d852881d3 0x1f43c882850c2e) (w 0x1f6137811d0356 0x3b60eb81a11331 0x95c6338763100e 0x15a42d7820d1072))) (q (q (w 0x186404c410194ae 0x17a434183510702 0x318c46684af14fe 0x295c08080e9151a) (w 0x21dc065826f0002 0x15cc32a88c31192 0xeda080c0130f82 0x183c3098625093a)) (q (w 0x8fc0b841098ab2 0x1f8c35b807702aa 0x142518c468223 0x1dac3b781110eaa) (w 0x1a6c44c84c50a5e 0x318c53f843901e6 0x1f043b9867109ee 0xca4144810902c6)))) (q (q (q (w 0xe0402240058fd6 0x2a346318b3914fe 0x1143258604808b 0x3a400288410002) (w 0x4040b182890212 0x183401987eb0652 0x320a002c013005e 0x26d43ad88b30aea)) (q (w 0xd540f08617053a 0xed41b8889106a6 0x2c1c1f782ed0c4a 0x18bc25783cd0b4e) (w 0x19c427b85af131e 0x1d443d087210ace 0x232c3f583290fc6 0x295c3cc88771192))) (q (q (w 0xce3e087731132 0x116574849d1831 0x1c40324101969e 0x4041f782010656) (w 0x23344e48ba10722 0x226400084c50066 0x232445e887715e2 0x1f043b986551186)) (q (w 0x162019c7eb0652 0xdc440c818101be 0x169c1768321076a 0x263c31783ef12ea) (w 0x21ec46f84f701ae 0x1f043b9889914ae 0x4641ff40598026 0xfbc10081e10656)))))) (q (q (q (q (q (w 0x238c6528ba10202 0x226400084c500b2 0x21ec46c8ac300ee 0x19c427b865511be) (w 0x1f8c35b87c10ee6 0x1e5401987eb0652 0x183400285670f4a 0x15ea02cc013005e)) (q (w 0x73c447851515b2 0x1fac56386b30392 0x44426280c680cb 0x3cc34d889902aa) (w 0x1dc0b187c10ee6 0x13dc038c7e30d6e 0xfd440f40c78ce2 0x169c1768321076a))) (q (q (w 0x1d8c3178a571672 0x19f206bc1631082 0x189424e8bb10b16 0x156c080c60f0c26) (w 0x31c48880d71226 0xcc02c828900ca 0x1e943ca87eb0652 0x142b3860d005e)) (q (w 0x28bc0eb40058026 0x129c26e8b9d100e 0xcc06882c28067 0x2045ee814c8067) (w 0x4ec28881d7022e 0x364062807d1072 0x138426c826504d2 0x16442c1858106ee)))) (q (q (q (w 0xf2c21c84250586 0x232432a8033078e 0x22f4469835910ee 0x137c05587f30ad2) (w 0x15cc45e88c310ee 0x1f6c0f340598caa 0x133421a407d9736 0x137428687c701fe)) (q (w 0x19da040c3cd094e 0x1cac5038aa71882 0x164432887ad0f46 0x3162e983590586) (w 0x312063c4b510f1 0x2bc57780810796 0x318c3e9807d119a 0x2ac3f9800100b2))) (q (q (w 0x22f443b88d309be 0x1401786551186 0x59c009860d0ae6 0x4e4154888080b3) (w 0x20ec0588053022e 0x156427b88e907f2 0x19b410f40818ad2 0x137426c80d90b02)) (q (w 0x183c3098625093a 0x15643f583290512 0x2ac04088d88157 0x26e41fd85a08103) (w 0x29c3c6807d11c6 0x226400085230fa6 0x2b0c05280d5009a 0x13dc32a88df11d2))))) (q (q (q (q (w 0x1e843b987210ae6 0x2043f187510f82 0x164009802f000a 0x20644f807080fb) (w 0x13dc2d780f3005a 0x1c405c806a8157 0x1c623f87c10e42 0x73c4498a5d113d)) (q (w 0x2ac03880af8396 0x1402c84f700fa 0x2e2038c013005e 0x2a9c29182ef02a6) (w 0x246401680630bde 0x1c448788d91106 0x1402c87c10e42 0x45c02940598026))) (q (q (w 0x13d414283ef12ca 0x1d7c06d88cd0616 0x2e441c82690e16 0x35429180a7041e) (w 0xd641fc80630bde 0x234c57884c909be 0x230c46488bd10ee 0x1dcc39084f70caa)) (q (w 0x1f8c3a887c10f42 0x1314067832a80a7 0xfbc523834080e3 0x354026889900e2) (w 0x237c43d88e91586 0x1f043b987210caa 0x2e4016407d80a6 0x3cc04087c10e42)))) (q (q (q (w 0x14c27b807d08fe 0x20627880cc80fb 0x18c2f7804d0269 0x220c48c802d014f) (w 0x1f4488890f11b2 0x1f043d0872100a6 0x4c002805900a7 0x3e202cc60d005e)) (q (w 0x255428781390182 0x1f625984f71316 0x88c057816102a9 0x1f8c3d086b700ee) (w 0x158c36084b30f82 0x246409689128157 0x1f4055890f1106 0x1eec06186c10ac6))) (q (q (w 0x164306802f0caa 0x724072407d8026 0x1e7c04640ab8416 0x2ac16c408d8966) (w 0x6c1448b130246 0x1be444082d90082 0x2ae03689da8037 0xccc2058a090c25)) (q (w 0x232c4e48b0b1666 0x165c1d740b9822e 0x183c04980b30566 0xca456383390c26) (w 0x36434586b90fd6 0x183c26184a28167 0x149c06940c18c26 0xcc426187770946))))))) (q (q (q (q (q (q (w 0x156c585835b0c26 0x1fac19487d10512 0x27a4095891d0246 0x3163e087a10ba6) (w 0x8ac30785710165 0xa2450a855b0486 0x38c3f583291396 0x25c06040b39102)) (q (w 0x1ee43ab871306de 0x1c2b882b30e2e 0x72c115860f051e 0xa2450a855b0486) (w 0x1f8c3f583291396 0x1e44080e301c2 0x7e241801f12b1 0x72c0218243006d))) (q (q (w 0x644e58a1501c2 0x247c04e89448033 0x25e2758112806f 0x2a8a060c3510261) (w 0x1e8400f40cf8f12 0x124458401f8f82 0x1072024c07502e2 0x5b401d88b1085e)) (q (w 0x1d4402487c10ee6 0x4f201dc7e30d6e 0x1d61e683db002a 0x20e5408bbd0105) (w 0x236c3fa8aa911d1 0x296052809481a3 0x34e3ce894112b1 0x1c5206dc4b50349)))) (q (q (q (w 0x142c288849d18a2 0x39606d871f0862 0x93c0fc84bf0a75 0x29e4307855d0f06) (w 0x219c437869714e6 0x21c406a87eb0652 0x46a079c7e313be 0x183c3098625093a)) (q (w 0x216c4348289148a 0x25ea07cc7eb0652 0x218c42a81950dfa 0x3fe43387e30ea2) (w 0x1a6c14a895503a9 0x423a80be8227 0x1894522860e817f 0x1bac0138ae910d2))) (q (q (w 0x39208cc7eb0652 0x21bc011886918e2 0x1fac194886110ce 0x8e33885af0f3a) (w 0xa2458980d90125 0x2b1c3458709148a 0x15fa049c7eb0652 0x20c41b08863064a)) (q (w 0x48e12f800081cb 0x2092c49b0001 0x2e6c000412983f6 0x23e04780008263) (w 0x2028c0510001 0x1540004135880a 0x6039800080ab 0x7e413482b303b5))))) (q (q (q (q (w 0x13432f8aff003e 0x5c27284eb075a 0x1f044d487210f86 0x17b442e886710a6) (w 0xb2451386710b26 0x4c432886f10d2 0xed200fc5af0bda 0x7c4388359002e)) (q (w 0xb2442d885d144e 0x7e2d485ed0026 0x9bc134835302a1 0x1f0451d83b50f86) (w 0x30b4418407385ee 0xed409cc63306ae 0xb2409eca2710ba 0x17b4009885b003e))) (q (q (w 0x7e2d4801f17a6 0x159c5a4879900e9 0x25bc06c83aa80eb 0x235403a805d11de) (w 0x7c2f6868b135e 0x51600c81708283 0x2c4c0e287490076 0x23b4360869b0092)) (q (w 0x21fc46a85af0282 0x1c244d788f111e6 0x17b43f187510d16 0x169c4c0403b803e) (w 0x50619e8b4900fe 0x17b40a085671355 0x2f9414d4141803e 0xa240a3c66f0cd6)))) (q (q (q (w 0xec17681410d82 0x1e943d8885d11aa 0xee00b801f0bda 0x264a0a0c075003d) (w 0x5044ff83b506a2 0x23720a4c01f0076 0x5362f6885b000a 0x37c4fa83e31045)) (q (w 0x24a4073819b0fb6 0x14317813101ae 0x1942b385ed005e 0x2f945834065803e) (w 0x295c06c897709ba 0x21943ce8233020e 0x1c3c2d7806510ce 0x1c242f687a50f62))) (q (q (w 0x159c19e801f0d16 0xec0a4814d0512 0x16a400b801f0d82 0x19637587aa8077) (w 0x35e2b8856b0c1d 0x4bc083c4810639 0x199a097c8d910b6 0xb8c3128ae9114a)) (q (w 0x2c4c06c84dd093a 0x4bc144814705da 0x26bc01d85a90f32 0x1f8c3a8868b0e12) (w 0x50400f87eb0652 0x5262d4885a8283 0x1b0401d8bd30281 0x12f40a9403b803e)))))) (q (q (q (q (q (w 0x49465380950296 0x20ec1b287f50002 0x2ca438183710122 0x235447488df10f6) (w 0x5063e087210bda 0x236c24384830515 0x45c0208a9b012a 0xb3c0f786f91102)) (q (w 0x115c470887b0b5e 0xb8c2c88ad2829b 0x13741e7849d0afa 0x1c2416c80d909c2) (w 0x53e3f58ac70d16 0x52c3e684bd0655 0x236c2428483024a 0x45c54d809501a2))) (q (q (w 0xb3437c888100da 0xbb417a814d029e 0x195442d80590282 0x17b446a88dd11be) (w 0xec4748c3f13be 0x4962d488e1003e 0x189427083db15d1 0x36426e849d05c6)) (q (w 0x7c34587091626 0x19cc45941418512 0x15dc0a088ed129e 0x137424e82e30c26) (w 0xa2428a8b1301b2 0x1a2c38487c10f42 0x23f447a87eb0652 0x22020a5c03b0bda)))) (q (q (q (w 0x53a0a6c9d51952 0x7c144814d059e 0xbb42f6885d11ea 0x148c0e2827a829b) (w 0x35444c80490e96 0x5340a8c8ed129e 0x23c447e885d0296 0x16bc2f6887f11ea)) (q (w 0x26bc3e087730076 0x35c3f187510d16 0x49414487eb0652 0x1aa414c81448297) (w 0x87c123835301c6 0x1a2c4d7870306e2 0xa243f5832901ae 0x7bc14c8880828b))) (q (q (w 0xd540a786a9059e 0xbb417780f512d6 0x24cc4a2804d028a 0x52c0168871113e) (w 0x1c8435c832901ae 0x16bc3e0868b0fd6 0x494144803b003e 0x10ac06e81b2824b)) (q (w 0x5c2d4812481bb 0x23540a68140824b 0x41c3fb41418bda 0x52e4768107985a) (w 0x2174593883d0282 0x1adc46a8289024a 0xec47e8c3f0ea2 0x2f4c2f6868b0d72))))) (q (q (q (q (w 0x3f20a0c1250b52 0x2c4404881b905ea 0x137424880d90fea 0xd0426785530a9e) (w 0x1adc2f686eb15d2 0x53646d88e9187e 0x1fd440c82f50121 0x5320a7ca0f088a)) (q (w 0x504092856701ba 0x1fd20a6c03b003e 0x25ac40c8271037e 0x17b40a18369152a) (w 0x54e46c81438aa6 0x49401d885b029a 0x64440414d8282 0xb44388c5518c2))) (q (q (w 0x1fac4d7832901ae 0x37400cc2890d16 0x5042b3803b0b5e 0x9c40c44157829a) (w 0x24640b1832710a2 0x35c0168871113e 0xa240ab87eb0652 0x49401d85af029a)) (q (w 0x4920a0c5a90282 0x872092c14117a6 0xda441d81171532 0x21ec000813f011e) (w 0x17b446a88e911be 0x601d81250856 0x884117840b0339 0x121424183df08de)))) (q (q (q (w 0x1d2c3e6851b08ea 0x406888db194e 0x237c43d81250caa 0x23a461f89df17be) (w 0x1c8402687d10076 0x17b446a801f0f82 0x451180ea8003 0x49400f88dd10b6)) (q (w 0x23bc21d809c8003 0x2174478805d013b 0x26bc3a881510bda 0x1f0434587e30ee6) (w 0x23d447888fd10ba 0x16bc2f6887f11e6 0x228202ec1250076 0x21440048467011e))) (q (q (w 0xa0a047c87102c6 0xe4c04140eb8546 0xb2c0758869004a 0xf410782ef18a6) (w 0x23c1ac85ef154e 0x1c842d780dd0ab2 0x1a2c35c87c10fa2 0x202a041c7eb158e)) (q (w 0x22040bc80d9013e 0x24f462a8c6100da 0x49401d8871113e 0x15f2036c68b135e) (w 0xd1c2fa801d803a 0x1044c28a3109d2 0x1fac56386f90506 0x1f441ac803d0bde)))))))) (q (q (q (q (q (q (q (w 0x1f043908aa705de 0x1040b288648083 0x73416582cd050e 0xf410782ef18a6) (w 0x1b41ac85ef154e 0x16bc2f684570106 0x174092803b0caa 0x1f043e887210002)) (q (w 0x10600f868b0d72 0xd1c2fa801d1221 0x2b1c2b084e90336 0x1f4401e85ef0fd6) (w 0xa0c09386f905de 0xd643e08721154e 0xa1c16682cb039a 0x1a2c35c82ef18a6))) (q (q (w 0x1c8455385ef041e 0xd643e087d1007a 0xbc0698864803b 0x17b40208a230107) (w 0x402e81250076 0x1060928a228003 0x188422280ab00dd 0x1740a786d080bb)) (q (w 0x23a434589af024a 0x54c2f688d50076 0x17b446a885b0082 0x206a02ec0010076) (w 0x23bc415857f026e 0x1be29e85ed11fa 0xa0c09582591675 0x1b41ac80c9154e)))) (q (q (q (w 0x403787c10e42 0x552036c03b024a 0x24f462a891900ee 0x1bc036801d113e) (w 0x49401d86550b5e 0x7c34589af0002 0x203a00ec04100ba 0xd64064802516aa)) (q (w 0x7442e887101ca 0x1f04390805d0082 0x16a4000803b0bda 0x253c3a588ee8003) (w 0x5c000401d91fa 0x23f428d807a8003 0x23c442e88ef0876 0xb4476401f8bda))) (q (q (w 0x1fac19480d71232 0xfd44bf40258512 0x1c84438882f05ea 0x3c0a4403b8f82) (w 0x43443240418bda 0x1b6013800080bb 0x3644188023009d 0x3cc1a88357052a)) (q (w 0x2f402e86330e5a 0x1a7c432885d10c2 0x15cc2d782c910de 0xa242f68001001e) (w 0x403680410b52 0x217409c80bc8047 0xb24437869f10b6 0x16a400085ed001e))))) (q (q (q (q (w 0x7240c340238046 0x14541aa83530412 0x1a2c38483b506e2 0xa243f5832901ae) (w 0x8e00b80228083 0x17b400785a905c9 0x2007c0230002 0x8e00785ed01d2)) (q (w 0x65c06f8b351035 0xa2400780230876 0x1fa011c5ed11aa 0xcf44c0802305da) (w 0x400785ed1776 0x3c57a81088047 0x17b446a82890002 0x8e2f6885d0046))) (q (q (w 0x42f680270009 0x14020885a800b 0x13e00080230ae6 0xbb4002807f12ed) (w 0x45dd833d009e 0x39a002c023001e 0x400785ed0162 0xa460a80ec809f)) (q (w 0x109409a8aab020a 0x3c000804f0bc6 0x1be00280298ab2 0x42f680270111) (w 0xf343248b2280ef 0x292c1e6407b912a 0x8c037807680ff 0x23e17a80408113)))) (q (q (q (w 0x27e2b98b35101e 0x15cc2d283110081 0x26643b180348157 0x219c429809f0156) (w 0x1bc044885b10c6 0x3c0008023000a 0xcf452b8b4a800b 0xa4000800f1776)) (q (w 0x1dc4784023800a 0x1443280230bda 0x3a42ac804e800b 0x8e000800f0bda) (w 0x1201ac89500fd 0x3a2002c0170b52 0x2142c7404f8bda 0x295c00881d104a6))) (q (q (w 0x2eec55d40119776 0x442f1867f1556 0xf32008c33d009e 0x153c10b8649163e) (w 0x13e2d2866f160e 0x12e401481330705 0x17b44cc804f1602 0x40028a570022)) (q (w 0x10940114029801e 0x2662011c029182a 0x8c01a402994ae 0x14da01ac001001e) (w 0x19bc17685ed076a 0x169401180271826 0x12e41c18c2d06a2 0x44014803503ca)))))) (q (q (q (q (q (w 0x17b4000800f000a 0x8c03d8011802e 0x3052011c001001e 0x140088023162e) (w 0x79c05d8b30800b 0x4c40028cc90ed2 0xf343268001079a 0x48c55d858f078a)) (q (w 0x140078aaf1776 0x33240e940118002 0x19fc28885bd0e2a 0x460008011084a) (w 0xa2450a88130c25 0x216a011c7eb0652 0x17b446a88dd00b2 0x89c2e280228053))) (q (q (w 0xcc00840358ab2 0xce0078001000a 0x13e2f683bb0051 0x401984250581) (w 0xfe4632883a80df 0x237447488d90052 0x1bc00b8005006a 0xcc21280110b96)) (q (w 0x1be2d48028806b 0x1fac19486130512 0x162c00b8b2f093a 0x14000803514b2) (w 0x4601980110ab2 0x2372019c5a90775 0x744784035814a 0xd42d785ed0032)))) (q (q (q (w 0x4400cc5a9000a 0x24ca008c01700da 0xb407a889f0196 0x10435c832901ae) (w 0x1f0434587eb004a 0xfcc4bc401d8512 0x712012c7490402 0x1d4434589af0092)) (q (w 0x31e40ef402d8fc6 0x94016885d00ae 0x13143a8852718ce 0x1a6c3f18959107a) (w 0x23f4476894f07f2 0x16bc43f88f311e2 0x16bc00e403589ee 0x15cc32a806f006a))) (q (q (w 0x3c002801100da 0x1b400c85ed0002 0x17b40194011802e 0x2c9c083883c8033) (w 0x1f8c4d786b90ea2 0x23b442e82890d16 0x142f688d511fa 0x216a00ec06d0022)) (q (w 0xd12019c8d90286 0x154c0dc8573011e 0xca406b80f4806b 0x1fac020896b0d72) (w 0xd41b482890d16 0x15cc2d785ed0066 0x1b400880050002 0x42002c5a9003a))))) (q (q (q (q (w 0x2372002c00517a6 0x462f688d500fa 0x253c056805111dd 0x243200ec8f111fa) (w 0x1be44458929016a 0x440d185ed00fa 0x142d7800b00da 0x1b4008801d0002)) (q (w 0x10242d7800b0346 0xb240008005001e 0x1a2005c5a90bda 0x4007800b011a) (w 0x24a000c017000a 0x21a442d8a270b26 0xb242f6801310de 0x407c40058002))) (q (q (w 0xf9c00a400b800a 0x2b3426c400f85d2 0x21f2008c723186e 0x5600780090fb6) (w 0x424e84b500b5 0x71c053877c803b 0x27cc45089f50e7e 0xce3e087a10e42)) (q (w 0x2ccc41e840b0805 0x2b4447b8a01007e 0x208a01ac8f111fa 0x17bc4e788270102) (w 0x13401d85d30192 0x1f043d0872100d6 0x1fac194828901ae 0x2bc06d8035015e)))) (q (q (q (w 0x35c00e80110066 0x17b400780150512 0x20343ca87eb0652 0x5600480050002) (w 0x23dc50080ef000d 0x42f688f511e2 0x245408040078ce2 0x17b4005800700b2)) (q (w 0x13c14487eb0652 0x33444c401d8002 0x217447b85d3005a 0x23d447888fd11da) (w 0x1f043d0877310fe 0x103c2608b40806b 0x1d3c4e781110c26 0x1b54499890d122a))) (q (q (w 0xb2402981631116 0x35c27b880d0f2a 0x43f583290512 0x3542ca8070807f) (w 0x248c031869b009a 0x2194429886110e2 0x1dcc390803f10d2 0x1432a87c10f42)) (q (w 0xa2406b801d006a 0x402787eb0652 0x7401a806b0bda 0x54027828901ae) (w 0x43f583290bda 0x205c0c18370802b 0x19a41658281093e 0xf3c31282350c1e))))))) (q (q (q (q (q (q (w 0x1bac1e587a915d2 0x21ec3f5832900ca 0x238c65288e111be 0x236c2f688d50002) (w 0x2fc599401d8ce2 0x7447480d1012a 0x1dcc65288e311ba 0x440687950f82)) (q (w 0xcda00ec015000a 0x224c0a289210256 0x1fac194828901ae 0x156c5e6860e806b) (w 0xfe3f583290512 0x5e407080e30825 0x26144b789bb142a 0x1a2c4d7803f123e))) (q (q (w 0x1fac194828901ae 0x1f04390804d006a 0x13fc50a40518002 0x72c62389c1110e) (w 0x1c84026803500a2 0x1e543f583290f82 0x24b201ac001101a 0x1bac01a892b007e)) (q (w 0x464000800708ae 0x741448015000a 0x2cc47b40058002 0x17b443f88f50876) (w 0x31463040358002 0x14600080af0166 0xde0288985006d 0xdc49986a31235)))) (q (q (q (w 0x1a2c35c803500d6 0x7414480150002 0x5a442e4035800a 0x74002803510ca) (w 0x1a002c0150bda 0x13c2f6800b005e 0x1c041801e800f 0x17b400a8005009e)) (q (w 0x2dc4a14005802e 0x162d48004800f 0x27f424e810f1761 0xb44067400b8a1e) (w 0x56000888101b2 0x40400581170292 0x43f58329194a 0x4c3cc812e8017))) (q (q (w 0x1a2c4d785ed10b6 0x191200ec7e30ea2 0x6c440c87f505ea 0x154c005801d035e) (w 0x2e2f688d5000a 0x28ca00ec36515d5 0x205c4b582ef04d2 0x2c2c599804b003a)) (q (w 0x2354026800b11d2 0x237c4708ca511c6 0x1e543e087210bda 0x4a005c001101a) (w 0x42f6886b197a 0x293a00fc5a9000a 0xbd44138079088a 0x7c2ad804110d2))))) (q (q (q (q (w 0x1429e82c90b52 0xd600085ed1402 0x212c11b8b550c41 0x244c0b183270336) (w 0x6e4413403790d6 0x21a403c8a4f05ea 0xb2401b855b0082 0xca414480d70a7a)) (q (w 0x17b450081cf0fd6 0x634425404f8002 0xbd441340519052 0x6b4028855b0082) (w 0x280401a804f035e 0x1c842f685530202 0x43f583290f82 0xd60058289000a))) (q (q (w 0x111428686210709 0x184c205883d093a 0x23dc5008b33164e 0x1ae42f688fd15a2) (w 0x1e543f583290d16 0xa240028001101a 0x2a2027c0350016 0x10443482f502c6)) (q (w 0xec06480fc80a3 0xed4514817680a7 0x17b422287ef06d2 0x15e3e087210592) (w 0x16e2f6801314e5 0x18942f6805700a5 0x1fac194855b0c1e 0x1ac00280510512)))) (q (q (q (w 0x2c0008035009e 0xbb40a3400b8b52 0xb242ad8041000e 0x1e3f583290512) (w 0x183c31286eb15d1 0x540a7811e806b 0x1fac1948013006a 0x17b446a8001194a)) (q (w 0x56002800b0292 0x117c2fb8add0d0d 0x1284312822d0086 0x1d44309860f0986) (w 0x2a3c3f583290fc6 0x16e42ea85d70ba2 0x13e40687950822 0x141c22f84c1067d))) (q (q (w 0x1ac40238043138a 0x175c02782811466 0x236454784110b72 0x1f8c5ef8751002a) (w 0x237c43d880d0f2a 0x236c4718ca511c2 0x1f04390804d0016 0x562f688d50002)) (q (w 0x4a400e8a310fe9 0xc54205804b11b2 0x544748b0b1666 0x238c46a88db009a) (w 0x17b446f88e1194a 0x20343ca87c10e42 0x5600580050002 0x217450080350025)))))) (q (q (q (q (q (w 0x43f583290bda 0x218c50787b4803b 0xb242f680130cc2 0x10c375803e8087) (w 0x16a400e8051003e 0x2c002868b0d72 0x23ea00ec0150512 0x28043a980350c4e)) (q (w 0x7e3f5832911fa 0x156c307803500b5 0x1ac3f5832900a2 0x140058289003e) (w 0x400e85ed0592 0x45200ec5a9002a 0x2edc2cd862b07a2 0x1274261811b11f6))) (q (q (w 0x184c31285d70baa 0x23dc50087531916 0xb2443f88f511da 0xca414480d7158e) (w 0x224c01b401f8fd6 0x17b4009813c806b 0x1274312811b0592 0xd400386130c1e)) (q (w 0x1fac194828901ae 0x2c00a801d003e 0x16a42f68001000a 0x1c5e98004800f) (w 0x16c401188ee800b 0x256c2f9840b0b6a 0x1e841fd83f31166 0x1e3f187510f82)))) (q (q (q (w 0x1c100802d15a1 0x2ae444c84c50216 0x23c401388ed129e 0x1e843b988f310fe) (w 0x1e3f187510f82 0x2b44083808b1079 0x1d4434589af0aa6 0x1c01388ed0fc6)) (q (w 0x23dc46a80050ad2 0x1e00b80010bda 0x142f680030291 0x1401380288017) (w 0x29fa00ec5a9002b 0x16a4000812f0796 0x26bc2b48c63004e 0x43f187510d16))) (q (q (w 0x2e00e800b000a 0x17b400185a9144d 0xe2b980410592 0x36c09d81df1695) (w 0x58c411884514ae 0xbd42f6802b00b2 0x32c1cf8c90803b 0x189430787a11166)) (q (w 0x218443588650cd6 0xc442c8801d10a6 0x1f046318cc9004e 0x1fac194868b0d72) (w 0x10417b82ed0512 0x42b48bbb0ae6 0x14003800b0006 0x28c26c401d8b52))))) (q (q (q (q (w 0x1644171849d0a16 0x1fbc58b84750c4a 0xf342a7866b0cde 0xa242b48c6301fa) (w 0x42f68b0d15f2 0xc00e8af905ea 0x1c005804105da 0x62003c0050ae6)) (q (w 0x1a005c1850aa6 0xda42344007802e 0xbd440c84450cd6 0x23a42f688d505da) (w 0x28450787f48033 0x1f043e880190122 0x238c47485d311aa 0x54c00085ed0026))) (q (q (w 0x17b446a885b002a 0xfec1364015800e 0x2ae444c8049038a 0x23c401388ed1166) (w 0x26bc3e087a10ee6 0x21fc3f187510d16 0x74013814a803b 0x21742e98b27107a)) (q (w 0x142f688fd11ee 0x1a2c35c89af000e 0xa2406b87e30ea2 0x43f58329002a) (w 0x1c24144801a803b 0x30ac438401b8d16 0x127426e80d90036 0xa24335862505c6)))) (q (q (q (w 0x1ac001804105da 0x142b98015003a 0x5c2d48001000e 0x17b400981488007) (w 0x235451483b4800b 0x18f4549863d0bda 0x18da003c003000a 0x5653d853b098e)) (q (w 0x121445683fb1371 0x2e343df801506d6 0x1432a802106ca 0x235446f887b11ba) (w 0x6404840158bda 0x17b446a8c2d0fea 0x1f4447488e30ba6 0xda442d80010f82))) (q (q (w 0x237c43d86550042 0x1c840268015000a 0x23a42f688d50f82 0x1c001800111c6) (w 0x195401083691826 0x1c840268015000a 0x237c43d80030f82 0x1c47485ed11aa)) (q (w 0x16005800111c6 0x214c433859300e5 0x16a442e886910de 0x1433885ed0026) (w 0x4c56840078006 0x5c003400b8bda 0x5ec08980fe800f 0xd4c1b888610f3a))))))))) (q (q (q (q (q (q (w 0x219c04b802709ca 0x2f4513886f10a6 0x2174432886b00ba 0x17b400980050002) (w 0xc16480070ae6 0x1b02003c0170b52 0x21c2003c0070006 0x18455380158b52)) (q (w 0x143e0872115a2 0x17b40098001000e 0x30c04e4019802e 0x23f400182c90bda) (w 0x4003856511e2 0x17b4568401b8bda 0x80200dc0270036 0x354016852307f6))) (q (q (w 0x23b434d88990ca2 0x23cc43f80050036 0x1dcc47888fd11ee 0x400387c10f42) (w 0x5c2f68ad10bda 0x18fc2568be08037 0x26c019401d80aa 0x26b454281b500be)) (q (w 0xc41e383cb09a6 0x249c62a806702f2 0xb242f680c318c2 0x1a2c4d785650006) (w 0x58c428893d113e 0x1400d81670076 0xba00fc001000e 0xb242f6801f0186)))) (q (q (q (w 0x42b2801b0006 0x7bc1e9857c803f 0xde407b85f5127e 0x13a409685230db2) (w 0x1ae4057806304d2 0x17bc3f58ac70d16 0xbbc3e88359007a 0x1f043908aa705e6)) (q (w 0x2a9c14181270043 0x14001801f06b2 0x1c8400d80190caa 0x7e00080070f82) (w 0x7e00f80070029 0x1e1449f82cb17e5 0x185c09681f10bea 0x1ae4057802109d2))) (q (q (w 0x17bc3f58ac70d16 0xbbc3e88359007a 0x7c3e08721154e 0x1c00c86550036) (w 0x7e0008003000a 0x7c2f6802700f9 0x5600380150036 0x22b400e80250c81)) (q (w 0x31244258829100a 0x148c28d85270bee 0x13a430b812d0a56 0x195405780631462) (w 0xf43f187510bde 0xbbc1ac87c10fa2 0x1c00180c9076a 0xd6400f80190002))))) (q (q (q (q (w 0x57400d8005002a 0x400380050006 0x5c00d80190caa 0xc360800a800f) (w 0x62c09088ee8017 0x23dc0028003107a 0x1ae43e087d111fa 0x43f18bdf0d16)) (q (w 0x2c29e80fb0bda 0x30c4774015800e 0xc164885d1056 0x206c0008565000a) (w 0x17b400a8abd0bda 0x23b42568b0c802f 0x23bc08b81e90a1e 0x14310882b1102))) (q (q (w 0xc47e88f710fe 0x44068795000e 0x5456885ed1036 0x17b400580170ae6) (w 0x40c1ab88308017 0x4c2d48661017a 0x1c00580030f36 0x17b41648001000a)) (q (w 0x21c200ac0030d82 0x4c03085a9071a 0x5400580050bda 0x20cc09640178002) (w 0x1114428884b108e 0x1c002800302c6 0x5400b86550016 0x219c09640198002)))) (q (q (q (w 0x6e438886b10a6 0xf441488110259 0x6401d83590192 0x195400d87c10fa2) (w 0x140058015002e 0x2f4c2d480010006 0x183442c4001800e 0x16a42f680130002)) (q (w 0x231428d80628007 0x22fc45e88c711a6 0x302002c0010bda 0x3c454d8ab7022e) (w 0x89c58d87f3194e 0x10ac2e385cf0ba2 0x1d4002400781ba 0x231c3e087a1000e))) (q (q (w 0x42f688bf117a 0x1e30685670006 0x2400780c70021 0x2600180070002) (w 0x364375804509b9 0x22f400488c513aa 0xc3f583291392 0x260008859000e)) (q (w 0xd6405c8ca30131 0x2446980050992 0x21dc2f688bf10b2 0x232c4e488cd1192) (w 0xca45638001117a 0x1c40687950fd6 0x1b04003c60d0b52 0x158401c40098006)))))) (q (q (q (q (w 0x17b445f8007000a 0x244698859117a 0xc32a81750002 0x17b400488d3000e) (w 0x15843f940038002 0x244698003194e 0x17b445f88bd10b2 0x9c2d4860d0002)) (q (w 0x160ba88d28007 0xe00083f70005 0x90413782a702f9 0x21c4b58965076a) (w 0x16bc003c11d06ae 0x232445e85ed117e 0x4001833b1072 0x262004c0010b66))) (q (q (w 0x17b445f839704de 0x44648877117a 0x2c36080048017 0x2164009811d0caa) (w 0xc19d883906ae 0x233445e85ed117e 0x18342d480010012 0x231a001c00107ee)) (q (w 0x17b445f885900b2 0x1630680030002 0x22fc42c87bb005d 0x183400180010bda) (w 0x67a001c5a9000a 0x22044b283b504de 0x1c08e835712a6 0x232419d88591072)))) (q (w 0x17b445f88bd10ee 0x16a430680030002 0x7cb001a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3910,(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,(R u98 Z1829 98),(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨Z332,Z3988,Z332,Z332⟩,Z1239,(R u56 Z2021 56),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,Z1410,(R Z2297 u61 61),Z3574⟩,⟨(R u95 Z767 95),Z1546,Z2623,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),Z1881,(R Z2962 u123 123)⟩,⟨⟨Z401,Z4016,Z401,Z401⟩,Z1282,Z2083,Z3317⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,Z1440,Z2339,Z3614⟩,⟨Z792,Z1618,Z2671,Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3949,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2995⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1328 82),(R u34 Z2122 34),Z3390⟩,⟨⟨Z659,Z4155,Z659,Z659⟩,(R u95 Z1475 95),Z2448,Z3651⟩,⟨Z822,(R u34 Z1719 34),Z2732,Z3854⟩⟩,⟨⟨⟨Z275,Z3969,Z275,Z275⟩,(R u95 Z1169 95),(R Z1983 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z524,Z4059,Z524,Z524⟩,(R u95 Z1373 95),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3496⟩,⟨(R Z721 u110 110),Z1510,Z2513,Z3732⟩,⟨(R u82 Z903 82),(R u107 Z1780 107),Z2778,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R Z1850 u108 108),Z2922⟩,⟨⟨Z341,Z3998,Z341,Z341⟩,Z1248,Z2039,(R u63 Z3235 63)⟩,⟨⟨Z597,Z4101,Z597,Z597⟩,Z1415,Z2320,Z3579⟩,⟨Z779,(R u127 (R u95 Z1586 95) 127),(R (R Z2642 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3935,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z1888,Z2968⟩,⟨⟨Z405,(R Z4020 u23 23),Z405,Z405⟩,(R u18 Z1293 18),(R u107 Z2093 107),Z3323⟩,⟨⟨Z633,Z4133,Z633,Z633⟩,Z1445,Z2344,Z3618⟩,⟨Z796,(R Z1629 u31 31),(R (R Z2694 u114 114) u120 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3955,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),(R u98 Z1932 98),Z3003⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u34 Z2132 34),Z3456⟩,⟨⟨Z665,Z4160,Z665,Z665⟩,(R u95 Z1484 95),Z2458,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3975,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u56 Z1197 56),Z1997,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,(R u95 Z1384 95),Z2239,Z3506⟩,⟨Z725,Z1516,(R (R Z2539 u97 97) u114 114),Z3741⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1791,Z2799,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3920,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),Z1866,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z346,Z4006,Z346,Z346⟩,Z1259,Z2046,(R u63 Z3267 63)⟩,⟨⟨(R Z615 u108 108),Z4108,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1427,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3593⟩,⟨Z783,(R u127 (R u95 Z1594 95) 127),Z2647,Z3800⟩⟩,⟨⟨⟨Z172,Z3940,Z172,Z172⟩,Z1053,Z1898,Z2977⟩,⟨⟨(R u1 Z420 1),(R Z4026 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2100,Z3328⟩,⟨⟨Z645,Z4139,Z645,Z645⟩,Z1455,(R u63 Z2385 63),Z3633⟩,⟨Z812,(R u95 Z1635 95),Z2706,Z3835⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3960,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),(R u98 Z1944 98),(R Z3016 u114 114)⟩,⟨⟨Z492,Z4048,Z492,Z492⟩,Z1355,(R u98 Z2152 98),Z3464⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1500,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3686⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2753,Z3873⟩⟩,⟨⟨⟨Z305,Z3980,Z305,Z305⟩,(R u56 Z1202 56),(R (R Z2009 u111 111) u119 119),Z3177⟩,⟨⟨(R u107 Z547 107),Z4070,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1398,Z2243,Z3524⟩,⟨(R Z748 u31 31),Z1529,(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨(R Z938 u23 23),(R u34 Z1800 34),(R (R Z2805 u114 114) u120 120),(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z1874,Z2948⟩,⟨⟨Z391,Z4012,Z391,Z391⟩,Z1271,(R Z2060 u120 120),(R u63 Z3271 63)⟩,⟨⟨Z619,Z4113,Z619,Z619⟩,Z1433,Z2331,Z3601⟩,⟨Z787,(R u127 (R u95 Z1599 95) 127),Z2655,Z3810⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,Z1065,Z1905,Z2990⟩,⟨⟨(R u1 Z426 1),(R Z4032 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),Z2109,Z3339⟩,⟨⟨Z652,Z4147,Z652,Z652⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2398 63),Z3641⟩,⟨Z816,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3964,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),Z1962,Z3087⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,(R (R Z1367 u31 31) u59 59),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3489⟩,⟨Z703,Z1504,Z2488,Z3704⟩,⟨(R u18 Z890 18),(R Z1770 u43 43),Z2762,Z3880⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3984,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1214,(R u56 Z2014 56),(R Z3200 u61 61)⟩,⟨⟨(R u107 Z556 107),Z4076,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1403,Z2281,Z3559⟩,⟨(R u95 Z753 95),Z1536,(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨Z953,(R u34 Z1811 34),(R u56 Z2878 56),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3912,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u98 Z1837 98),Z2912⟩,⟨⟨Z333,Z3993,Z333,Z333⟩,Z1241,(R u56 Z2025 56),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z575,Z4093,Z575,Z575⟩,Z1412,(R Z2299 u61 61),Z3575⟩,⟨(R Z772 u111 111),Z1547,Z2624,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),Z1882,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z402,(R Z4017 u23 23),Z402,Z402⟩,Z1286,(R Z2086 u43 43),Z3318⟩,⟨⟨Z630,Z4130,Z630,Z630⟩,Z1441,Z2341,Z3615⟩,⟨Z793,Z1620,Z2681,Z3827⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3951,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z2997⟩,⟨⟨(R u65 Z446 65),Z4038,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1329 82),(R u34 Z2125 34),Z3424⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,(R u95 Z1476 95),Z2450,Z3661⟩,⟨Z823,(R u34 Z1720 34),Z2736,Z3858⟩⟩,⟨⟨⟨Z277,Z3971,Z277,Z277⟩,(R Z1178 u119 119),(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z529,Z4060,Z529,Z529⟩,Z1375,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3498⟩,⟨(R Z722 u110 110),Z1512,Z2525,Z3733⟩,⟨(R u82 Z906 82),(R u107 Z1781 107),Z2787,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),Z1852,Z2932⟩,⟨⟨Z342,Z3999,Z342,Z342⟩,Z1251,Z2041,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,Z1418,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3582⟩,⟨Z780,(R u127 (R u95 Z1588 95) 127),(R Z2644 u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z1892,Z2969⟩,⟨⟨Z406,(R Z4022 u23 23),Z406,Z406⟩,(R u18 Z1297 18),(R u107 Z2094 107),Z3324⟩,⟨⟨Z634,Z4135,Z634,Z634⟩,Z1447,Z2345,Z3619⟩,⟨Z797,(R Z1630 u31 31),(R (R Z2696 u114 114) u120 120),Z3831⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3956,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z3004⟩,⟨⟨(R u65 Z452 65),Z4044,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1343,(R u34 Z2134 34),Z3460⟩,⟨⟨Z667,Z4161,Z667,Z667⟩,(R u95 Z1487 95),Z2459,Z3680⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3976,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u56 Z1198 56),(R (R Z2005 u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u107 Z542 107),Z4065,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1391 u123 123),Z2240,Z3517⟩,⟨Z726,Z1521,(R u34 (R u18 Z2551 18) 34),Z3742⟩,⟨Z917,(R u107 Z1792 107),(R (R Z2800 u114 114) u120 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),Z1867,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z347,Z4007,Z347,Z347⟩,Z1260,Z2052,(R u63 Z3268 63)⟩,⟨⟨(R Z616 u108 108),Z4109,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1428,(R (R Z2327 u110 110) u125 125),Z3595⟩,⟨Z784,(R u127 (R u95 Z1595 95) 127),(R u56 Z2652 56),Z3801⟩⟩,⟨⟨⟨Z173,Z3941,Z173,Z173⟩,Z1058,(R Z1900 u97 97),Z2978⟩,⟨⟨(R u1 Z421 1),(R Z4028 u23 23),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R u107 Z2102 107),Z3333⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,Z1464,(R u63 Z2390 63),Z3635⟩,⟨Z813,(R u95 Z1638 95),Z2707,Z3837⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3961,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R Z3017 u114 114)⟩,⟨⟨Z497,Z4049,Z497,Z497⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2163 98),Z3465⟩,⟨Z694,Z1501,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3688⟩,⟨(R u82 (R u65 Z862 65) 82),Z1756,(R u56 Z2755 56),Z3874⟩⟩,⟨⟨⟨Z309,(R Z3981 u23 23),Z309,Z309⟩,(R Z1203 u23 23),(R (R Z2010 u111 111) u119 119),Z3194⟩,⟨⟨(R u107 Z548 107),Z4071,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1399,(R Z2245 u43 43),Z3525⟩,⟨(R Z749 u31 31),Z1530,Z2594,Z3758⟩,⟨(R Z940 u23 23),(R u34 Z1801 34),(R u56 Z2871 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3925,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),Z1875,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z392,Z4013,Z392,Z392⟩,Z1274,(R Z2063 u120 120),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z620,Z4124,Z620,Z620⟩,Z1436,Z2332,Z3602⟩,⟨Z789,(R u95 Z1600 95),Z2656,Z3813⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3945,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1069,(R u34 Z1906 34),Z2991⟩,⟨⟨(R u65 Z434 65),(R Z4033 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1322 82),(R Z2115 u97 97),Z3341⟩,⟨⟨Z653,Z4149,Z653,Z653⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3642⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3965,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),Z1971,Z3091⟩,⟨⟨Z513,Z4055,Z513,Z513⟩,(R u95 Z1368 95),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3491⟩,⟨Z705,Z1507,Z2499,Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1777 107),Z2763,Z3881⟩⟩,⟨⟨⟨Z329,Z3985,Z329,Z329⟩,(R Z1234 u120 120),Z2016,(R Z3201 u61 61)⟩,⟨⟨(R u107 Z557 107),Z4077,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1404,Z2283,Z3560⟩,⟨(R u95 Z756 95),Z1541,(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z961,(R u34 Z1813 34),(R u56 (R Z2880 u55 55) 56),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u98 Z1838 98),Z2920⟩,⟨⟨Z335,Z3994,Z335,Z335⟩,Z1242,(R u56 Z2028 56),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z592,Z4097,Z592,Z592⟩,Z1413,(R Z2300 u61 61),Z3577⟩,⟨Z777,Z1548,Z2630,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,Z1886,Z2965⟩,⟨⟨Z403,(R Z4018 u23 23),Z403,Z403⟩,Z1288,(R Z2088 u43 43),Z3319⟩,⟨⟨Z631,Z4131,Z631,Z631⟩,Z1442,Z2342,Z3616⟩,⟨Z794,Z1623,Z2682,Z3828⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3952,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u34 Z1918 34),Z2998⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1332 82),(R u34 Z2128 34),Z3427⟩,⟨⟨Z663,Z4157,Z663,Z663⟩,Z1478,Z2453,Z3663⟩,⟨Z824,(R u34 (R Z1729 u2 2) 34),Z2745,Z3860⟩⟩,⟨⟨⟨Z287,Z3972,Z287,Z287⟩,Z1182,Z1985,Z3112⟩,⟨⟨(R Z534 u43 43),Z4062,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u95 Z1379 95),Z2235,Z3500⟩,⟨(R Z723 u110 110),Z1513,(R (R Z2537 u97 97) u114 114),Z3735⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),Z2788,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),Z1854,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z344,Z4000,Z344,Z344⟩,Z1254,Z2042,(R u63 Z3265 63)⟩,⟨⟨(R Z613 u108 108),Z4105,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1420,(R (R Z2324 u110 110) u111 111),Z3589⟩,⟨Z781,(R u127 (R u95 Z1589 95) 127),(R (R Z2645 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1044 u23 23),Z1893,Z2971⟩,⟨⟨(R u1 Z408 1),(R Z4024 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1299 18),Z2096,Z3325⟩,⟨⟨Z637,Z4136,Z637,Z637⟩,Z1452,Z2351,Z3620⟩,⟨Z807,(R Z1631 u31 31),(R (R Z2699 u114 114) u120 120),Z3832⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3958,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),(R u98 Z1938 98),Z3007⟩,⟨⟨Z469,Z4045,Z469,Z469⟩,Z1344,(R u34 Z2137 34),Z3462⟩,⟨⟨Z668,Z4165,Z668,Z668⟩,Z1490,Z2460,Z3682⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2751 u125 125),Z3866⟩⟩,⟨⟨⟨Z300,Z3978,Z300,Z300⟩,Z1199,(R Z2006 u111 111),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z543,Z4067,Z543,Z543⟩,Z1394,Z2241,Z3519⟩,⟨Z735,Z1525,(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨Z926,(R Z1795 u97 97),(R (R Z2801 u114 114) u120 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3922 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z997 82),Z1868,Z2946⟩,⟨⟨Z363,Z4008,Z363,Z363⟩,Z1265,Z2055,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R Z617 u108 108),Z4111,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z785,(R u127 (R u95 Z1597 95) 127),(R u56 Z2653 56),Z3803⟩⟩,⟨⟨⟨Z175,Z3942,Z175,Z175⟩,Z1059,(R Z1901 u97 97),Z2981⟩,⟨⟨(R u1 Z423 1),(R Z4029 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1311,(R u107 Z2103 107),Z3335⟩,⟨⟨Z650,Z4141,Z650,Z650⟩,(R Z1468 u31 31),(R u63 Z2392 63),Z3637⟩,⟨Z814,Z1644,Z2710,Z3840⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3962,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),(R Z1955 u110 110),Z3071⟩,⟨⟨Z498,Z4050,Z498,Z498⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2166 u108 108) u110 110),Z3467⟩,⟨Z695,Z1502,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3697⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,(R u56 Z2756 56),Z3875⟩⟩,⟨⟨⟨Z315,(R Z3982 u23 23),Z315,Z315⟩,Z1210,Z2011,(R Z3198 u61 61)⟩,⟨⟨(R u107 Z551 107),Z4073,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1400,(R Z2247 u43 43),Z3547⟩,⟨(R Z750 u31 31),Z1533,Z2597,Z3759⟩,⟨Z950,(R u34 Z1802 34),(R u56 Z2872 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3926,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),Z1877,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z398,Z4014,Z398,Z398⟩,Z1277,Z2064,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z621,Z4125,Z621,Z621⟩,Z1438,Z2333,Z3604⟩,⟨Z790,Z1606,(R u56 Z2664 56),Z3816⟩⟩,⟨⟨⟨Z194,Z3946,Z194,Z194⟩,Z1070,(R u34 Z1910 34),Z2992⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),Z2117,Z3384⟩,⟨⟨Z654,Z4151,Z654,Z654⟩,(R (R Z1473 u31 31) u61 61),Z2435,Z3644⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3966,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1157 95),(R Z1979 u55 55),(R Z3092 u59 59)⟩,⟨⟨Z517,Z4056,Z517,Z517⟩,Z1370,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3493⟩,⟨(R Z719 u110 110),Z1508,Z2511,Z3725⟩,⟨(R u82 Z901 82),Z1778,(R u56 Z2767 56),Z3882⟩⟩,⟨⟨⟨Z330,Z3986,Z330,Z330⟩,Z1235,(R u56 Z2017 56),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R u107 Z558 107),Z4078,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1406,Z2285,Z3564⟩,⟨(R u95 Z758 95),Z1542,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z962,(R u98 Z1826 98),(R u56 (R Z2881 u55 55) 56),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3915,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u98 Z1841 98),Z2921⟩,⟨⟨Z336,Z3997,Z336,Z336⟩,Z1247,(R u56 Z2031 56),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,Z1414,(R Z2302 u61 61),Z3578⟩,⟨Z778,(R u127 (R u95 Z1583 95) 127),(R (R Z2641 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z1887,Z2966⟩,⟨⟨Z404,(R Z4019 u23 23),Z404,Z404⟩,(R u18 Z1290 18),(R u107 Z2091 107),Z3321⟩,⟨⟨Z632,Z4132,Z632,Z632⟩,Z1443,Z2343,Z3617⟩,⟨Z795,(R Z1628 u31 31),Z2693,Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3953,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u34 Z1922 34),Z3001⟩,⟨⟨(R u65 Z449 65),Z4041,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1334 82),(R u34 Z2131 34),Z3445⟩,⟨⟨Z664,Z4159,Z664,Z664⟩,Z1479,Z2456,Z3665⟩,⟨Z830,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z288,Z3973,Z288,Z288⟩,Z1196,Z1988,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z536 u43 43),Z4063,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1381,Z2236,Z3505⟩,⟨Z724,Z1515,(R (R Z2538 u97 97) u114 114),Z3739⟩,⟨(R u82 Z910 82),(R u107 Z1790 107),Z2789,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3919,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),Z1855,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z345,Z4005,Z345,Z345⟩,Z1256,Z2044,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R Z614 u108 108),Z4106,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1424,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3591⟩,⟨Z782,(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1046 u23 23),Z1894,Z2972⟩,⟨⟨(R u1 Z417 1),(R Z4025 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),Z2097,Z3327⟩,⟨⟨Z643,Z4138,Z643,Z643⟩,Z1453,Z2354,Z3632⟩,⟨Z810,(R u95 Z1634 95),Z2700,Z3833⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3959,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R Z3015 u114 114)⟩,⟨⟨Z486,Z4047,Z486,Z486⟩,Z1349,(R u98 Z2151 98),Z3463⟩,⟨⟨Z670,Z4166,Z670,Z670⟩,(R Z1498 u125 125),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3684⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R (R Z2752 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z302,Z3979,Z302,Z302⟩,(R u56 Z1200 56),(R (R Z2008 u111 111) u119 119),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u107 Z545 107),Z4069,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1395,Z2242,Z3521⟩,⟨(R Z747 u31 31),Z1526,(R u34 (R u18 Z2560 18) 34),Z3749⟩,⟨Z937,Z1799,(R (R Z2802 u114 114) u120 120),Z3899⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,(R u82 Z998 82),Z1872,Z2947⟩,⟨⟨Z380,Z4011,Z380,Z380⟩,Z1268,(R Z2058 u120 120),(R u63 Z3270 63)⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,Z1430,Z2330,Z3598⟩,⟨Z786,(R u127 (R u95 Z1598 95) 127),(R u56 Z2654 56),Z3806⟩⟩,⟨⟨⟨Z184,(R Z3943 u23 23),Z184,Z184⟩,Z1064,(R Z1903 u97 97),Z2989⟩,⟨⟨(R u1 Z424 1),(R Z4031 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u107 Z2106 107),Z3337⟩,⟨⟨Z651,Z4143,Z651,Z651⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3639⟩,⟨Z815,(R Z1658 u128 128),Z2719,Z3841⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3963 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z1958,Z3085⟩,⟨⟨(R Z510 u66 66),Z4051,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R u107 Z2211 107),Z3488⟩,⟨Z700,Z1503,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3703⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u43 43),(R u56 Z2757 56),Z3877⟩⟩,⟨⟨⟨Z318,Z3983,Z318,Z318⟩,Z1211,Z2013,(R Z3199 u61 61)⟩,⟨⟨(R u107 Z554 107),Z4074,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1401,Z2276,Z3553⟩,⟨Z751,Z1535,Z2598,Z3760⟩,⟨Z952,(R u34 Z1810 34),(R u56 Z2875 56),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3928,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),Z1880,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z400,Z4015,Z400,Z400⟩,Z1280,Z2070,(R u63 Z3274 63)⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1439,Z2335,Z3613⟩,⟨Z791,Z1617,(R u56 Z2665 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3947,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1074,(R u34 Z1911 34),Z2994⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),(R u34 Z2119 34),Z3385⟩,⟨⟨Z657,Z4153,Z657,Z657⟩,(R u95 Z1474 95),Z2446,Z3649⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨Z244,Z3967,Z244,Z244⟩,(R u95 Z1166 95),(R Z1982 u55 55),(R Z3093 u59 59)⟩,⟨⟨Z518,Z4057,Z518,Z518⟩,(R u95 Z1372 95),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3495⟩,⟨(R Z720 u110 110),Z1509,Z2512,Z3726⟩,⟨(R u82 Z902 82),Z1779,(R u56 Z2768 56),Z3883⟩⟩,⟨⟨⟨Z331,Z3987,Z331,Z331⟩,Z1236,(R u56 Z2019 56),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z559,Z4083,Z559,Z559⟩,Z1407,Z2294,Z3572⟩,⟨(R u95 Z762 95),Z1545,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z963,(R u98 Z1828 98),(R u56 (R Z2883 u55 55) 56),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
