import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2538730 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279043) (lf 90119) (lf 90119)) (lf 1433647) (lf 14564368595) (lf 3350935)) (node (lf 7674566190327676371080) (lf 1396146674501828630) (lf 14832853149) (lf 3441009)) (node (lf 33537051025429) (lf 614467) (lf 129758144315562) (lf 10469269532)) (node (lf 1876141) (lf 7315529805) (lf 3187075) (lf 1335416))) (node (node (node (lf 2885787659) (lf 126458199326806) (lf 2885787659) (lf 2885787659)) (lf 35737416622125) (lf 119311441649815) (lf 3293511)) (node (lf 10182981059645553156114) (lf 66524816023607) (lf 1053968771944571042) (lf 3539321)) (node (lf 1288047087694594070) (lf 98530627489893313900199942) (lf 7852679251) (lf 133051376877596)) (node (lf 1035923583082487970) (lf 1504246261309030414) (lf 3490065) (lf 102266795671606))) (node (node (node (lf 42333143965709) (lf 15704342624) (lf 42333143965709) (lf 42333143965709)) (lf 32439284441139) (lf 66526963769369) (lf 3473751)) (node (lf 12215107735) (lf 3959840795) (lf 1612345848116068390) (lf 9664225296)) (node (lf 53328528793617) (lf 5436416009) (lf 2007157) (lf 128653464518686)) (node (lf 12416524425) (lf 62128917192781) (lf 3522847) (lf 113262180548666))) (node (node (node (lf 96216999387275) (lf 133056342933606) (lf 96216999387275) (lf 96216999387275)) (lf 7852171315) (lf 120960977617098) (lf 3260771)) (node (lf 50029859659787) (lf 35738221977629) (lf 108807751456828358694338600) (lf 12214255640)) (node (lf 417827) (lf 99740291233316286277107722) (lf 876635) (lf 14362001443)) (node (lf 6862972516324592599178) (lf 133605092925651) (lf 3440943) (lf 827456)))) (node (node (node (node (lf 9518817198302440800262) (lf 13825212494) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899384334) (lf 14832836821) (lf 3473729)) (node (lf 1812111379) (lf 101717107957911) (lf 53332555800657) (lf 3539313)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 102265050841116)) (node (lf 30239724216359) (lf 100344827939109294114947084) (lf 3293443) (lf 11677491246))) (node (node (node (lf 2885902347) (lf 14362280022) (lf 2885902347) (lf 2885902347)) (lf 35737416622097) (lf 118761685827734) (lf 3342667)) (node (lf 47830433718291) (lf 66524816023593) (lf 827491) (lf 3244411)) (node (lf 87971601793174) (lf 127007486189767) (lf 7718330419) (lf 95668115193886)) (node (lf 3288670247) (lf 936862535504150670) (lf 3375385) (lf 117659958689846))) (node (node (node (lf 1171471) (lf 15435874405) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 14564360392) (lf 3539291)) (node (lf 48930482233367) (lf 103916399648923) (lf 127558852821190) (lf 9664462864)) (node (lf 35736342732817) (lf 14027399367) (lf 16443662549) (lf 11677319203)) (node (lf 32438747504683) (lf 114912858316945) (lf 3260709) (lf 12483076154))) (node (node (node (lf 113811198713999) (lf 15704457322) (lf 113811198713999) (lf 113811198713999)) (lf 4094074901) (lf 1810525) (lf 3424615)) (node (lf 102815008792731) (lf 103916399599773) (lf 1925227) (lf 13825064984)) (node (lf 1466531) (lf 129207314784459) (lf 2007277) (lf 786467)) (node (lf 4094009387) (lf 133055269994707) (lf 3162419) (lf 917568)))) (node (node (node (node (lf 1543626759) (lf 128656685744206) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 1761367) (lf 3178821)) (node (lf 5570224147) (lf 101167352135830) (lf 1585320401323032608) (lf 3309941)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 62129722695729) (lf 117658213859356)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 3449251) (lf 11677728814))) (node (node (node (lf 10403045515) (lf 126458467762266) (lf 10403045515) (lf 10403045515)) (lf 62126769446957) (lf 66526426882133) (lf 3457359)) (node (lf 47832447000599) (lf 12416630964) (lf 1876195) (lf 9663873040)) (node (lf 1318945) (lf 126457663258823) (lf 134706483716307) (lf 10603749406)) (node (lf 7046832169) (lf 1712209) (lf 3244315) (lf 15369420854))) (node (node (node (lf 25840603750411) (lf 917605) (lf 25840603750411) (lf 25840603750411)) (lf 133603213615283) (lf 51133398212635) (lf 3408225)) (node (lf 1269787) (lf 103366643826842) (lf 127008761233574) (lf 9664593936)) (node (lf 53328528744465) (lf 14564335817) (lf 1693419988130267224) (lf 12482723875)) (node (lf 129204361732267) (lf 50033618231379) (lf 3211559) (lf 12483166266))) (node (node (lf 113811198828687) (lf 12685058227) (lf 51133398229021) (lf 3211625)) (node (lf 120409073885339) (lf 12684992669) (lf 7181459531) (lf 827416)) (node (lf 10773348927599370633250) (lf 129206509461643) (lf 1941693) (lf 15436374118)) (node (lf 7315267629) (lf 6241820755) (lf 3359031) (lf 14362001475)))) (node (node (node (node (lf 4764917767) (lf 119861129461846) (lf 4764917767) (lf 4764917767)) (lf 96768768688270) (lf 1540279456911474710) (lf 3293509)) (node (lf 1220629) (lf 1515577) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 1657386792527724592) (lf 15369207836)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 3383707) (lf 128654538260526))) (node (node (node (lf 13624369291) (lf 14630715482) (lf 13624369291) (lf 13624369291)) (lf 97318524526737) (lf 66526426882121) (lf 3162451)) (node (lf 30238650327047) (lf 4094124083) (lf 1892455) (lf 95667175669776)) (node (lf 53328528793629) (lf 5973286983) (lf 134156727894226) (lf 10603986974)) (node (lf 11342766217) (lf 62127843434569) (lf 3408159) (lf 133053121708086))) (node (node (node (lf 43432789794823) (lf 983141) (lf 43432789794823) (lf 43432789794823)) (lf 1089973376486105250) (lf 12765561280206010400794) (lf 3514795)) (node (lf 50029859676187) (lf 1548349) (lf 66527500755017) (lf 10603446296)) (node (lf 10805821596) (lf 1663051) (lf 13872496542763149099064) (lf 548899)) (node (lf 102816082649227) (lf 50033618214931) (lf 3244331) (lf 13825065024))) (node (node (lf 44532435656719) (lf 16443187381) (lf 14832853205) (lf 3244397)) (node (lf 120409073868939) (lf 1441187618913452064) (lf 130307900137643) (lf 917528)) (node (lf 1417385) (lf 1053962173263995018) (lf 16443482301) (lf 1335408)) (node (lf 12684992683) (lf 5973385237) (lf 3522871) (lf 1876035))))) (node (node (node (node (node (lf 155655) (lf 983107) (lf 155655) (lf 155655)) (lf 26941189316623) (lf 14832804051) (lf 3375425)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 14832803997) (lf 3457393)) (node (lf 51129237069845) (lf 680003) (lf 129207784521898) (lf 10940022812)) (node (lf 1876149) (lf 5436448781) (lf 3195139) (lf 100067235512366))) (node (node (node (lf 1812062219) (lf 128657222615126) (lf 1812062219) (lf 1812062219)) (lf 62125695688749) (lf 118211661586583) (lf 3342663)) (node (lf 14228553877) (lf 66524279136281) (lf 1089997568963535010) (lf 3162491)) (node (lf 1288047087694594062) (lf 98531217785703672605851654) (lf 7852679219) (lf 10469965852)) (node (lf 1035927981128999074) (lf 1504245711217672206) (lf 3522833) (lf 12214337590))) (node (node (node (lf 9887797121271134789642) (lf 917600) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 63225610018867) (lf 103972048106303450790821912) (lf 3490135)) (node (lf 14362591383) (lf 3959775259) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 53330676293663) (lf 7047159881) (lf 66528306159701) (lf 10604118046)) (node (lf 15637881001) (lf 62128917192777) (lf 3178789) (lf 117660227125306))) (node (node (node (lf 113809185431691) (lf 15436021862) (lf 113809185431691) (lf 113809185431691)) (lf 4094107701) (lf 120960977617050) (lf 3309923)) (node (lf 50031738740763) (lf 35738221912093) (lf 108807751488355205353373736) (lf 12482723864)) (node (lf 811043) (lf 120410416455883) (lf 876603) (lf 14362632278)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 3457327) (lf 1876032)))) (node (node (node (node (lf 1335435) (lf 13825253454) (lf 1335435) (lf 1335435)) (lf 1360112928808026126) (lf 16443449557) (lf 3506497)) (node (lf 3422724115) (lf 101717107859607) (lf 53332287299617) (lf 3359091)) (node (lf 51131384569877) (lf 1679561) (lf 15906726093) (lf 10469507100)) (node (lf 56628003282983) (lf 14027432139) (lf 3318163) (lf 113261375242286))) (node (node (node (lf 10403029131) (lf 14630518874) (lf 10403029131) (lf 10403029131)) (lf 62126769446959) (lf 118211594469526) (lf 3391821)) (node (lf 17044108140551) (lf 66524816023577) (lf 860261) (lf 3342715)) (node (lf 87971601793166) (lf 127008023060679) (lf 7718199347) (lf 100066161770526)) (node (lf 3825541159) (lf 114363102478478) (lf 3424537) (lf 119858981978166))) (node (node (node (lf 25840603766799) (lf 15436914790) (lf 25840603766799) (lf 25840603766799)) (lf 92487031319405306755432466) (lf 1794139) (lf 3244381)) (node (lf 48932092846089) (lf 103916399583387) (lf 127558852821158) (lf 9664503824)) (node (lf 53328528777233) (lf 14564270279) (lf 16443662517) (lf 11678277678)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 3309861) (lf 15369453626))) (node (node (node (lf 96217938911371) (lf 16241279088) (lf 96217938911371) (lf 96217938911371)) (lf 7852236853) (lf 53332555817045) (lf 3457383)) (node (lf 120407194837147) (lf 12685107373) (lf 7315742819) (lf 14362001432)) (node (lf 1859747) (lf 120410282221707) (lf 2007261) (lf 1335392)) (node (lf 7315234859) (lf 133055538430163) (lf 3277107) (lf 16241279040)))) (node (node (node (node (lf 2617368583) (lf 13825343566) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 48934106587207) (lf 3195205)) (node (lf 3422773267) (lf 828762948696850582) (lf 1585320401054597152) (lf 3342709)) (node (lf 85837127663781805736280076) (lf 1876181) (lf 62129454063665) (lf 119857237147676)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 3482023) (lf 11677769774))) (node (node (node (lf 11476787339) (lf 128657491050586) (lf 11476787339) (lf 11476787339)) (lf 35737416572945) (lf 53332287348809) (lf 3490127)) (node (lf 30238650327059) (lf 12416630952) (lf 1908965) (lf 85771570872336)) (node (lf 18144022470681) (lf 126458200129735) (lf 134706483716275) (lf 113260301500446)) (node (lf 7046897705) (lf 53331750412365) (lf 3326235) (lf 126456051843126))) (node (node (node (lf 43432789794827) (lf 1876080) (lf 43432789794827) (lf 43432789794827)) (lf 133603213631667) (lf 6241869851) (lf 3440993)) (node (lf 17044376608787) (lf 103366643761306) (lf 1908841) (lf 133050571571216)) (node (lf 53330676293657) (lf 15638077641) (lf 1693419988130267192) (lf 12483584058)) (node (lf 102815948431499) (lf 63227757764691) (lf 3309863) (lf 133053390143546))) (node (node (lf 783713206245908618) (lf 12148170901) (lf 53332555767837) (lf 3228009)) (node (lf 102815008776331) (lf 851282596235411612) (lf 7181459499) (lf 1875992)) (node (lf 1384611) (lf 129207314768011) (lf 1810621) (lf 15704342563)) (node (lf 7315365933) (lf 7852433491) (lf 3424567) (lf 14630469699)))) (node (node (node (node (lf 4765048839) (lf 14362083414) (lf 4765048839) (lf 4765048839)) (lf 96768768655502) (lf 1540279456911376406) (lf 3342661)) (node (lf 29139004497941) (lf 35737953558581) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 1657386792259289136) (lf 126454307012636)) (node (lf 127005875314855) (lf 1695823) (lf 3227913) (lf 11677859886))) (node (node (node (lf 13624500363) (lf 827488) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 66526426882073) (lf 3342675)) (node (lf 47830836371463) (lf 4094124075) (lf 57731273252903) (lf 100065222246416)) (node (lf 35736342749209) (lf 7047028807) (lf 134156727894194) (lf 10604027934)) (node (lf 15637749927) (lf 62128917192783) (lf 3440927) (lf 12214796342))) (node (node (node (lf 43433863536647) (lf 1876088) (lf 43433863536647) (lf 43433863536647)) (lf 1482805) (lf 121510733439179) (lf 3539297)) (node (lf 32437673615379) (lf 35738222026805) (lf 66528037642313) (lf 286744)) (node (lf 10805805200) (lf 50033081294923) (lf 942187) (lf 1335363)) (node (lf 129205167055019) (lf 63227757748243) (lf 3309867) (lf 14362001472))) (node (node (lf 82209907429036952849072140) (lf 16443220149) (lf 121510733455517) (lf 3342701)) (node (lf 837756402579759242) (lf 1441187618913386528) (lf 129207851638955) (lf 16241279000)) (node (lf 1482921) (lf 1679437) (lf 15906611389) (lf 16241279011)) (node (lf 15906218155) (lf 7852499029) (lf 3211577) (lf 15435874371))))) (node (node (node (node (node (lf 548875) (lf 117661569302606) (lf 548875) (lf 548875)) (lf 1360113478899417126) (lf 16443416787) (lf 3408193)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 14832738461) (lf 3482023)) (node (lf 33537051025421) (lf 811075) (lf 1941613) (lf 95667980976156)) (node (lf 1026919682631073954) (lf 7315628109) (lf 3227907) (lf 102266258800686))) (node (node (node (lf 2885804043) (lf 14362214486) (lf 2885804043) (lf 2885804043)) (lf 35737416622121) (lf 118761685926086) (lf 3162443)) (node (lf 1237015) (lf 35737953542169) (lf 1089999767986790562) (lf 3187075)) (node (lf 1288047087694561294) (lf 98531217821732469624815622) (lf 64329148424243) (lf 10603487262)) (node (lf 1035927981531652258) (lf 114912858300615) (lf 3293461) (lf 12214362166))) (node (node (node (lf 86321394720907) (lf 16241279072) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 14564376788) (lf 3539287)) (node (lf 14362787991) (lf 11584825526706189451290) (lf 128108608643271) (lf 117657408552976)) (node (lf 35736342732825) (lf 5973286921) (lf 66528306159669) (lf 133051511095326)) (node (lf 15637749897) (lf 62128917192721) (lf 3195173) (lf 119859250413626))) (node (node (node (lf 96217938927759) (lf 15704391786) (lf 96217938927759) (lf 96217938927759)) (lf 3825639445) (lf 120960977551514) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 11658617006051033448476) (lf 128108608430249) (lf 524312)) (node (lf 1368227) (lf 129206509478091) (lf 745531) (lf 14630469667)) (node (lf 8633913990596238000266) (lf 133605361377491) (lf 3506479) (lf 15435874368)))) (node (node (node (node (lf 1327242) (lf 15369617486) (lf 1327242) (lf 1327242)) (lf 97318524510351) (lf 16443482325) (lf 3522881)) (node (lf 1812127763) (lf 100617327796375) (lf 1585320401323098192) (lf 3178869)) (node (lf 51131384569869) (lf 1745097) (lf 15906726061) (lf 10469531676)) (node (lf 56628540203047) (lf 14832738507) (lf 3326211) (lf 117659421818926))) (node (node (node (lf 11476770955) (lf 14630559834) (lf 11476770955) (lf 11476770955)) (lf 62125695688721) (lf 1777753) (lf 3359055)) (node (lf 30238650343447) (lf 94298575369917379513745432) (lf 893029) (lf 3416479)) (node (lf 87971601760398) (lf 127008023109831) (lf 63228563054643) (lf 102265185058846)) (node (lf 3825606697) (lf 114363102445710) (lf 3490073) (lf 12214599734))) (node (node (node (lf 43432789811215) (lf 15704342629) (lf 43432789811215) (lf 43432789811215)) (lf 102816619602099) (lf 6241869907) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 53330676293661) (lf 15638012103) (lf 1103514964915290292) (lf 12214255651)) (node (lf 102816082665643) (lf 114912656949392) (lf 3326245) (lf 126456320278586))) (node (node (node (lf 113810124955787) (lf 983152) (lf 113810124955787) (lf 113810124955787)) (lf 7852171285) (lf 53332555817037) (lf 3506535)) (node (lf 102814874558603) (lf 12685107357) (lf 7315742795) (lf 14630469656)) (node (lf 434217) (lf 129207314800843) (lf 2007229) (lf 1876003)) (node (lf 4094042157) (lf 1744981) (lf 3309875) (lf 983104)))) (node (node (node (node (lf 4764852231) (lf 133054732320846) (lf 4764852231) (lf 4764852231)) (lf 96768768688294) (lf 1540279456911474758) (lf 3227973)) (node (lf 5570256915) (lf 101167352037526) (lf 1859683) (lf 3252619)) (node (lf 103914386186389) (lf 125358554317000) (lf 1657386792527921232) (lf 10469769244)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 3514795) (lf 15369355310))) (node (node (node (lf 13624270987) (lf 14630649946) (lf 13624270987) (lf 13624270987)) (lf 62126769446953) (lf 66526963769431) (lf 3539279)) (node (lf 47830836371475) (lf 12416614568) (lf 1941733) (lf 86871082516496)) (node (lf 18144022470673) (lf 1646665) (lf 134706483585203) (lf 117658348077086)) (node (lf 11879653543) (lf 62127843434573) (lf 3391773) (lf 128655075131446))) (node (node (node (lf 43433863536651) (lf 16241279077) (lf 43433863536651) (lf 43433863536651)) (lf 837769598330101922) (lf 6107586587) (lf 3473761)) (node (lf 17044376608779) (lf 846779546229620890) (lf 66528037642343) (lf 9664659472)) (node (lf 53330676293649) (lf 15638143177) (lf 1693419988130136120) (lf 524323)) (node (lf 129205167038635) (lf 47834460741651) (lf 3326247) (lf 12483231802))) (node (node (lf 927828394321764490) (lf 16443154611) (lf 53332555702301) (lf 3342697)) (node (lf 120407194820747) (lf 35738222010417) (lf 130307900334283) (lf 15435874328)) (node (lf 1417379) (lf 981897982156300426) (lf 16443613405) (lf 15704809578)) (node (lf 7315234829) (lf 6241853525) (lf 3473719) (lf 786499)))) (node (node (node (node (lf 9740205152083657170950) (lf 14362124374) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96218677297294) (lf 1540278906820018198) (lf 3162439)) (node (lf 46731190542357) (lf 35737953558569) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 1302559) (lf 56630687948871) (lf 1990771) (lf 128653330300956)) (node (lf 127005875364007) (lf 1504246261309063238) (lf 3244301) (lf 133052584837166))) (node (node (node (lf 1155085) (lf 1876064) (lf 1155085) (lf 1155085)) (lf 97318323159184) (lf 66526963769429) (lf 3359063)) (node (lf 47832447049751) (lf 4094124059) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 53328528793625) (lf 5973352521) (lf 134156727763122) (lf 15369224222)) (node (lf 12416589993) (lf 53331750412305) (lf 3473695) (lf 12482773050))) (node (node (node (lf 43433863667727) (lf 128658296356966) (lf 43433863667727) (lf 43433863667727)) (lf 3825639475) (lf 121510733439131) (lf 3162467)) (node (lf 50029859659795) (lf 35738222026797) (lf 66528037642281) (lf 1335320)) (node (lf 319523) (lf 43435877294091) (lf 942171) (lf 13825064995)) (node (lf 129204361715851) (lf 102158438020455122562727954) (lf 3326251) (lf 14630469696))) (node (node (lf 82209907429036952849072136) (lf 1499191) (lf 14832853197) (lf 3285391)) (node (lf 981871590655615114) (lf 1441187618644951072) (lf 129758144512202) (lf 983064)) (node (lf 1876137) (lf 6241755211) (lf 134156258083004) (lf 16241680498)) (node (lf 12685025453) (lf 6241820693) (lf 3359035) (lf 15704342595))))) (node (node (node (node (node (lf 548883) (lf 119860592590926) (lf 548883) (lf 548883)) (lf 1360113478899417102) (lf 14295916693) (lf 3440961)) (node (lf 1543675923) (lf 101717107957927) (lf 995415378645057692) (lf 3506545)) (node (lf 51129237069837) (lf 696397) (lf 62129722712141) (lf 100066027552796)) (node (lf 1368103) (lf 6241755149) (lf 3285391) (lf 11677466670))) (node (node (node (lf 5033287691) (lf 133055269191766) (lf 5033287691) (lf 5033287691)) (lf 62125695688745) (lf 118761685926038) (lf 3293515)) (node (lf 17044108140563) (lf 66524816023605) (lf 1876069) (lf 3219847)) (node (lf 1288046537603203086) (lf 118211393167559) (lf 7718330451) (lf 10940039198)) (node (lf 1384489) (lf 114363102478534) (lf 3326229) (lf 113261912113206))) (node (node (node (lf 918828891648401546) (lf 983136) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 14564376776) (lf 3211609)) (node (lf 31338296188951) (lf 103916399648939) (lf 127008828350631) (lf 119856431841296)) (node (lf 53328528777241) (lf 7047028745) (lf 13724904574675183108148) (lf 10604183582)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 3227941) (lf 12483035194))) (node (node (node (lf 113810124972175) (lf 133056611369066) (lf 113810124972175) (lf 113810124972175)) (lf 7852204085) (lf 120410617757850) (lf 3359079)) (node (lf 87421711769739) (lf 12685107381) (lf 128108407095464) (lf 548888)) (node (lf 1400995) (lf 113813212455051) (lf 1702423338423107642) (lf 14631067738)) (node (lf 1417261) (lf 119861130461395) (lf 3522863) (lf 15704342592)))) (node (node (node (node (lf 1006706695) (lf 126457662455886) (lf 1006706695) (lf 1006706695)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3547567)) (node (lf 3422740499) (lf 101167352135846) (lf 1585320401323098144) (lf 3277173)) (node (lf 85835946946058649289785356) (lf 1876169) (lf 1067481769849749676) (lf 113260167282716)) (node (lf 56628003266567) (lf 15906480331) (lf 3350935) (lf 119858445107246))) (node (node (node (lf 13624254603) (lf 15369715802) (lf 13624254603) (lf 13624254603)) (lf 35737416605713) (lf 53332287348821) (lf 3440975)) (node (lf 47830836387863) (lf 94300641405253634983526424) (lf 958565) (lf 3383707)) (node (lf 87421510402190) (lf 117661570236615) (lf 13651113095330339110962) (lf 10603724830)) (node (lf 3288670217) (lf 113813011087502) (lf 3522841) (lf 12214640694))) (node (node (node (lf 43433863553039) (lf 15705350250) (lf 43433863553039) (lf 43433863553039)) (lf 133602945179827) (lf 6241869899) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 103366643826858) (lf 127558852591782) (lf 128652524994576)) (node (lf 35736342700049) (lf 13490512009) (lf 66527500640313) (lf 12215148598)) (node (lf 96218878664843) (lf 1728595) (lf 3162407) (lf 128655343566906))) (node (node (node (lf 113811198697611) (lf 16241328242) (lf 113811198697611) (lf 113811198697611)) (lf 12416622771) (lf 53332555816989) (lf 3539303)) (node (lf 120407060603019) (lf 12685058205) (lf 7315742763) (lf 786456)) (node (lf 434221) (lf 120410416439435) (lf 1941725) (lf 1876131)) (node (lf 3288702989) (lf 5973385299) (lf 3326259) (lf 13825065027)))) (node (node (node (node (lf 2617434119) (lf 13825409102) (lf 2617434119) (lf 2617434119)) (lf 792729753094504590) (lf 12617969311018801217558) (lf 3260741)) (node (lf 5570453523) (lf 100617260679318) (lf 63229100089443) (lf 3375481)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1657386792527921200) (lf 10469810204)) (node (lf 100617059377319) (lf 15906611405) (lf 3547567) (lf 126455514972206))) (node (node (node (lf 11476885643) (lf 133055537627226) (lf 11476885643) (lf 11476885643)) (lf 62126769446929) (lf 53332287348761) (lf 3211601)) (node (lf 47832446984211) (lf 1531963) (lf 2007269) (lf 10939924496)) (node (lf 35736342749213) (lf 5436416071) (lf 133605898215603) (lf 119857371365406)) (node (lf 12416524455) (lf 53331750412361) (lf 3359007) (lf 12214730806))) (node (node (node (lf 25840603750407) (lf 16242221170) (lf 25840603750407) (lf 25840603750407)) (lf 1089971177462849698) (lf 6107521051) (lf 3490145)) (node (lf 32437673631771) (lf 102816283967642) (lf 62129454243913) (lf 10469212184)) (node (lf 88521357631633) (lf 15638012041) (lf 1693419987324829752) (lf 1335360)) (node (lf 129204227498123) (lf 63228026216531) (lf 3162411) (lf 548928))) (node (node (lf 927837190414786698) (lf 12685090997) (lf 12839352759550854397980) (lf 3178861)) (node (lf 120409073901723) (lf 1441187618913452080) (lf 130307900334251) (lf 15704342552)) (node (lf 1482915) (lf 1053955576194228362) (lf 16443613373) (lf 917539)) (node (lf 11879686315) (lf 7852466261) (lf 3506487) (lf 827459)))) (node (node (node (node (lf 1138699) (lf 15369683030) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 119311441748167) (lf 3211591)) (node (lf 10182981059645284720658) (lf 35737953558553) (lf 133606435250403) (lf 3506553)) (node (lf 17044242358287) (lf 47834057990151) (lf 7852679267) (lf 10469900316)) (node (lf 819750800968704162) (lf 1504246261309063182) (lf 3457297) (lf 11677925422))) (node (node (node (lf 42333143932939) (lf 15435874400) (lf 42333143932939) (lf 42333143932939)) (lf 1466419) (lf 66526963769417) (lf 3424599)) (node (lf 118209782210711) (lf 3959840811) (lf 1612345848116297766) (lf 9664200720)) (node (lf 35736342749201) (lf 7047094345) (lf 133605831098546) (lf 126454441230366)) (node (lf 15637815465) (lf 62127843434513) (lf 3490079) (lf 12482797626))) (node (node (node (lf 87420906365067) (lf 15435956326) (lf 87420906365067) (lf 87420906365067)) (lf 4094074931) (lf 120410684874907) (lf 3228003)) (node (lf 32437673615371) (lf 35738222026781) (lf 108807456308923179341512744) (lf 11677319192)) (node (lf 352291) (lf 50033081278475) (lf 942139) (lf 13825761358)) (node (lf 129205167022219) (lf 120410953392339) (lf 3359023) (lf 786496))) (node (node (lf 6493974569610265067656) (lf 1396146674501828646) (lf 121510733389981) (lf 3375473)) (node (lf 1286173) (lf 581699) (lf 129758144512170) (lf 86871887822876)) (node (lf 1482925) (lf 6241787981) (lf 3162371) (lf 983075)) (node (lf 15906250925) (lf 7852433429) (lf 3277117) (lf 917571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1422438c3e50849 0x8dc3c34873895a 0x8ac35f4875845a 0x142243bc8750d72) (w 0x21e628a851b03e2 0x21e243dc3bb0739 0x12f243cc515095a 0x1be243ec2ff060a)) (q (w 0x58c25f487f8556 0xd4418a488182ba 0xebc1a483aa9107 0x221e18b84bc910b) (w 0x81a444c8770a35 0x1cfc3cb86cd0096 0x16642ef8667097a 0x222e43b851b0cfe))) (q (q (w 0x180c446c6af0ccd 0x16da448c4c3111f 0x225630188938d5e 0x1a6c2f048978242) (w 0x46c1e4815a9133 0x30405183ab0256 0x340198037005a 0x20fc26a88469137)) (q (w 0x227e22086f4913b 0x1abc30148a189aa 0x48444a82fa9147 0x50c07182df114b) (w 0x20e43a387d50e46 0x229e43b889d1142 0x21b442184410df1 0x46c1e488a69153)))) (q (q (q (w 0xdc0ef802d0756 0x2fc051800d0066 0x2941b285011136 0x38c09040a39152) (w 0x20e43a387d50286 0x1ce0198072914f 0x1cc1d583b11115 0x226a445c8a9038e)) (q (w 0xcc006489b817e 0x222c1e483ab1157 0x226c27e84950146 0xeaa051c3650a02) (w 0x165c306488b8792 0x16ea456c2fd0c1b 0x20fa457c6690d36 0x182a44fc863113e))) (q (q (w 0x22c62df82fd0b2a 0x118405181dd0019 0x140427e8531084e 0xcb4193831506ca) (w 0x15ac2b484b7062e 0x10b42a585490ada 0x22ce06882d08147 0x16642db8121114e)) (q (w 0xa7c11b82fd0c06 0x1d1c37e86d50286 0x1a6c34c48b58f76 0x154c45cc607116f) (w 0x1a6434d86809177 0x22fe1b8800c917b 0x28c212853109fa 0x1f1a051c569085a))))) (q (q (q (q (w 0xd4422448c181c6 0xe9c29884251187 0x23162a4856909fa 0x2312463c49f0991) (w 0x1abc2ef48c5917e 0x232e44986969193 0x194a466c555024a 0x234634c88cf8d36)) (q (w 0x23562aa88d38926 0x1edc3a182a10286 0x50c24948d790da 0x135411b851a91b3) (w 0x1a0446c873f0d6a 0xaac2ac48db8ca6 0x156639f86d909aa 0x1f3246ec4d50aa1))) (q (q (w 0xb4446e883101c6 0x16642db812101a2 0x15640a188d90c9e 0x22d446d85910d32) (w 0x224c327455991ae 0x236446bc125116b 0x236e37a873f02a6 0x237e41c85650fa9)) (q (w 0xa842aa48e191ba 0x1a5c470886d0f6e 0x50c09285b70b32 0x238e2b2872c91c3) (w 0x238647088e58e6e 0x2332473c6af0d2d 0x1bd439f81530556 0x1562466c8e110c6)))) (q (q (q (w 0x1241d583b10792 0x109c052889b119a 0x193a2acc4610892 0x22d446c48cd8d5e) (w 0x229e3a388a711c3 0x12f4474c88d0d2d 0x17f2475c4d511ba 0xf1436645fd8d5e)) (q (w 0xf1435a48ed90be 0x15042ac48ef8e86 0x15a4280832d0ada 0xc9c18a83650ad6) (w 0x164c3354559896e 0x23ce0ef800c91e3 0xc541b285010ab2 0x15662b484b7064e))) (q (q (w 0x68247ac1b70521 0xa440db818503a2 0x238409048f7852e 0x1f443a1815301c6) (w 0x1b32470c8350df2 0x1e5c39f88db0096 0xf2445388e111d6 0xcc0ee83ab0762)) (q (w 0x23dc052889b001a 0x15b42a0855911e6 0x1254280832d062e 0x15ac230856909fa) (w 0x12dc193831506ca 0x211c475883e8ab3 0x14c429985591086 0xc541b284fd092a)))))) (q (q (q (q (q (w 0x231418b832d064e 0x15a42a084b70146 0x13fa051c54b0a92 0x1f0a2acc16702d6) (w 0x156445f489b8aca 0x177a453c56909fa 0x239c2f848a39146 0x236e22086ea918b)) (q (w 0x22ac1d748e191ba 0xb3c44d48ab89f6 0x199c25e83171156 0x156447086970b32) (w 0x118244dc4d5092a 0x226c40c48ab86da 0x14c429988211156 0x206c41288a7093e))) (q (q (w 0x15ac2a080a31052 0x28e2b485590ada 0xd4c44dc1bb09cd 0xcb426884c9074e) (w 0x238601b800c914f 0x15943e782cf05a2 0x23ce05187750ada 0x1094461c8c3074d)) (q (w 0x237422086f691ef 0x1d040a1848e91f3 0xc24033843d08d6 0xf141e183ab0d9e) (w 0x184433b88790762 0x12f424e865d0b02 0x164433386530d02 0x23e434b86990b32)))) (q (q (q (w 0xc5c193831506f6 0x1504479853511ee 0x1ff43b985490a3a 0x21a426a8841109a) (w 0x12dc41188a710ba 0x118243cc0a310ca 0x21e441988a787ca 0x21e605188230ad6)) (q (w 0x220a479c0350019 0x23e61d688f78716 0x1f3a479c42511e6 0xd9c00648fb8aca) (w 0x23cc193831506cf 0x208c3ba8549096e 0xd9a47ec8790146 0x1abc33f43678eea))) (q (q (w 0xe416888fa91ff 0x14d4419836706f2 0x15b443c88fd07ca 0x230a1b3c0a31046) (w 0x14c4196842511e6 0x1dd441183670942 0x28e2a484b70146 0x61c0ce82090f31)) (q (w 0xa8426987b5099e 0x23742aa855110ba 0x16642c885df0d32 0x8dc249864f0ca6) (w 0xf2c18a436782aa 0xd9c36785df8792 0xebc1d380490762 0x5c21b3c541096e))))) (q (q (q (q (w 0x66c2e5818503ce 0x1ed430c82950b16 0xa8415384db0612 0x29442e81b30532) (w 0x23742aa855107a2 0x18f434c84150836 0x193c32985990b22 0xf2436781550926)) (q (w 0xec41a4831506f6 0x1dd43b98541096e 0xc5c21a884d0ffa 0xca41cc83148b17) (w 0x237403d885d007a 0x16442c986990b3e 0x8dc24986530caa 0xf62a084b702aa))) (q (q (w 0x18f409184550829 0x193c2cc83998b6e 0x19c3a0814311b2 0xc5c21a803d0d9e) (w 0xaac37b403d8092 0xe642cc860305fa 0x1e643a0822b0286 0xf14367806900ce)) (q (w 0x162c1d58049007a 0x11844198367062e 0x152c2a4856b0ad2 0x2104434843510ca) (w 0xb4c47d403d8146 0xdbc01c803b1066 0x1dd42b6803d001a 0x16643278492807b)))) (q (q (q (w 0xeac31e81430762 0x3d401884150e82 0xdbc1b38465062e 0xf41e783e7001a) (w 0x21944348841086a 0x10442a4856b0eea 0x2214199403d8146 0xcc24f8367875e)) (q (w 0x341b8850109fa 0x165c2e043998822 0x167e1b683e68b17 0x171c2dbc6950cf1) (w 0x185233cc1710a12 0x16de18485090b6e 0x1a1c2d0c6590b41 0x230e0ed821c90f3))) (q (q (w 0x13f2479c18d0409 0xdb447dc4610a62 0x19fa47ec56b0ad2 0x10ec37749019192) (w 0x241606882d29207 0x28a483c253059d 0xf42b485590732 0x28e11582fc807b)) (q (w 0xe6641a846f0e3d 0x15662f186850b79 0x1c7a484c317075d 0x15943e8490b85be) (w 0xc5c1d6490d906a 0x24462b28830921f 0x20aa489c5651069 0x15943de49158aca))))))) (q (q (q (q (q (q (w 0x24660a886e4922f 0xdc43abc7570019 0xf43f3856909fa 0xf140a884929237) (w 0x13ec1678916923b 0x13ec2ef83a689f7 0x1cbc038821a89f7 0x146c0a0821f10ea)) (q (w 0x13ec35f83c50926 0x194c34084bf030e 0xc5c2cc85910cce 0x237447586970d32) (w 0x135424a8541096e 0x21d622086e489f7 0x127c29987e509f6 0x1fb447e87dd1236))) (q (q (w 0xf43ef87e70fd2 0x1f1201ec5490ada 0xeba27dc5610ac6 0xc423248eb91f2) (w 0xa3a47cc36f075e 0x23f60cd84cf0386 0x1b22444c4d51111 0x146a48bc143027e)) (q (w 0xbf4249854f8a9e 0x246e301864f0cfe 0x20c248fc1690019 0x17a2490c819065a) (w 0x2fc09745e98d4a 0x2496150827e9247 0x249e11384dd0a2d 0x24a61a483510851)))) (q (q (q (w 0x1454495c8ff0ccd 0x24be45e8516925b 0x24c610c80350a01 0x492499c5590245) (w 0x23da49ac13d015a 0x67426548f78802 0x24e644a8124926f 0xbb4168493b85f6)) (q (w 0x24fe3b1800c927b 0x1e0c3a7806b0019 0x250e32c86569283 0x251e24889458c16) (w 0x18ca318c6850c61 0x25262f286338cb2 0x12422c8c5910be5 0x3bc006494b916a))) (q (q (w 0x324a6c7530f8a 0x3c407687678ece 0x251c17d494d929a 0x1dae3b5800c928f) (w 0x186a3a9c7530019 0x253e2e683090b1e 0x11924a8c32d074d 0x201a4a9c47d06c6)) (q (w 0x178a4aac76700da 0x182410485e38b26 0x1dbe3b7800c92af 0x15524acc6af0be1) (w 0x2564301495b9172 0x17da4afc28312bb 0x16fc14189618b2a 0x259634d863e92c7))))) (q (q (q (q (w 0x25a620d89678b76 0x1a5c4b5c6af0c79 0x25be2c885ba92db 0x25862df89610509) (w 0x324b8c5e10411 0x165c2f3474f8e9e 0x179e4b2862e8b2f 0x1f6c3d482a11051)) (q (w 0x25d60ce829692e7 0x1eea4bbc47d0629 0x25e63d687a9086a 0x16fa4bdc96b0c9d) (w 0xa8442345958b2a 0x17122dfc7ad0fbe 0x25f60b885fb0d4e 0x172412585870bd5))) (q (q (w 0x207c3b181848b0f 0x25fe30883088ec7 0x163e0b8858f0b99 0x99618482650c36) (w 0xa1c00680310439 0xa1e0e682d3059e 0x4aa2e6c36f08c9 0x3e4169498180d6)) (q (w 0x261625b853a9307 0xdc16749878962 0x251417d498985a2 0x263607b812e9317) (w 0x263e3c881d90ed5 0xa5a4c8c06d0ead 0x1d9a4c9c16502d2 0x8524cac0f701e6)))) (q (q (q (w 0x1ac097499783b6 0x1f624cdc0f31333 0x76c28049919322 0x267e038812e933b) (w 0xbea4d0c49f09fd 0x1abc31649a392ae 0xe844d3c64f134b 0x26ae31885bc9353)) (q (w 0x17ca4d6c8f10c81 0x25a409245f39132 0x1f3c2b288329133 0x1a6c31749af89f6) (w 0x26ce1b784609363 0x8724dac19d099d 0xb7c38d49b7833a 0xb7c3e949b98f9a))) (q (q (w 0x76410e49bb8e42 0x26fe26a84c0937b 0xaba4e0c8b10249 0x1d2c00642af92fa) (w 0x264e4c9800c92fb 0x14e23afc75f0019 0x8624e1c4b1096e 0x271e03789c583b2)) (q (w 0x272610485590249 0x1a0a0d0c1650341 0x140425249cb8b26 0x10d43cf49cd8072) (w 0x22f42ab49cf8f1a 0x5ec15849d18a2a 0x8a417e42b18566 0xe2e1c583788567)))))) (q (q (q (q (q (w 0x274e016803300fd 0xdda345c6af0d15 0x27562318467071a 0x275e3d5818d1061) (w 0xb3a4ecc3df0629 0x1a5c2ab49db847e 0x277e1d883ac93bb 0x2786137827705a1)) (q (w 0x82a4f1c1530dd5 0x1a942bf49e58be6 0x5c400485c313cf 0x27ae269855293d3) (w 0x15524f6c5430aa9 0x180c17d49ef8882 0x81c45182fa93e3 0x16042bf800893e7))) (q (q (w 0x16642f882808aff 0xa0c46285568b03 0x7960fb81e48b33 0xbe2462c2ab0dd5) (w 0xa8437e49f585b2 0x1e1a4fcc29f13ef 0x118a4fdc7830542 0xec16b49fd81ee)) (q (w 0x280615186d893ff 0x13f2501c2a30aa9 0xa8c4f74a0586da 0x281e052812e93df) (w 0x128a504c18d0985 0x140a251c16b0962 0xeba505c0370072 0xd42814a0d86da)))) (q (q (q (w 0x25744924a0f8066 0xbf2509c2fd1423 0x8b428d4a158542 0x13542ab4a17878a) (w 0x23fe47f862c9433 0x8622c9c5930c11 0x164c3414a1b83b6 0x25da50ec2fd0b27)) (q (w 0x287e230897788f2 0xbe4510c95d0501 0x7e40fe82189447 0x289e0da8218944b) (w 0x81a514c2190f21 0x1a9431c49019202 0x189635286248c73 0x119a515c07112f9))) (q (q (w 0x134c2ab4a2d86da 0x28c64fa82d0945f 0x28ce3cd82290da1 0x28ca51ac2010456) (w 0x25ac33f4a3390ee 0x28e615187ec946f 0x10ac213834b0661 0x28f61f284669477)) (q (w 0x68251fc69b0cd1 0xcb41d748f591ea 0x290e01883aa9483 0x109c522c4090629) (w 0x109a523c3931252 0x239c3164a498696 0x292e1c6846291cf 0x81247bc8f70851))))) (q (q (q (q (w 0x5e415a45f38be6 0x293e21d8554949b 0x154a528c9590cfd 0x77410e4a538a82) (w 0x2406480851894ab 0xa5a52bc1b70341 0x1b740064a5991ea 0x296e340851a8dbb)) (q (w 0xc2400489e70c21 0x5ce0b9800c93cf 0x14ea52ec05f0255 0x94c14b4a5f892a) (w 0x298e12982d694c3 0x1bd24a7c94f02e1 0x12c42504a65831a 0x262e4c5848e8943))) (q (q (w 0x1a1a533c3c50925 0xda42324a698cb2 0x103429c4a6b88fa 0x29be1b683a694db) (w 0x10aa538c437091d 0x161c0b84a499492 0x29ce13085230b0f 0x159443583e51069)) (q (w 0x259c20c4a758abe 0x22d42474a778242 0x11a453dc12114f3 0xf9451e846101a2) (w 0x292e525846694fb 0x14fa53fc0af0241 0xd242674a8184a6 0xe41bb4a8386a6)))) (q (q (q (w 0x492542c46308c2 0x1532543c28112de 0xbe22a6c2750a6a 0x3dc168495b92b6) (w 0x106c4bd84929513 0xf641e889e69517 0xb4c01d8376951b 0x73c0c24a8f88ce)) (q (w 0x124a548c199001a 0x2a560918a93916a 0x135422088d30aad 0x2a5e196842a91a7) (w 0x87254cc03d0a79 0xe45214a27944e 0x2a6412987849487 0x13f254dc5610aca))) (q (q (w 0x2a7e1b28a9d8a16 0x2224534ca690cad 0x1ae41e2815514ce 0xd8c4454aa18f0e) (w 0x2a8e129853a9117 0x14f2552c0eb0255 0x269c1ce4aa7847e 0x15045534aa98926)) (q (w 0xb4a553c5550502 0x25bc1404aab85b2 0x2abe05886de955b 0x18fe31f88cf091d) (w 0x18f409084550831 0x193c30786af0b82 0x170605e84558cb6 0x1064467c9670249)))))))) (q (q (q (q (q (q (q (w 0x2a4e54981209563 0x482559c3bb0a29 0x1c124b4c0bd12d2 0x4f40a3872901ce) (w 0x2ade0ef8a62956b 0x68255cc3b70925 0x4e43824abb836a 0x198c24e84bc957b)) (q (w 0x2b062b28784957f 0x2b0e23782ed0e09 0x1b7a562c5c1091d 0x29a428a4ac78882) (w 0x186e30d83089593 0x106c063c0c70dbd 0x54c36f4acb891e 0x2af40904acd8f0e))) (q (q (w 0x14e255ec0d101e2 0x2b4624f8acf8a92 0x14f4569c2531581 0x23a42ab4ad58a92) (w 0x1e5c3cd84d5097a 0x17c646685f095af 0xa8c215831715ad 0x2b6603683ae919b)) (q (w 0x2334210800d0182 0x1e0c3a5842d0dbe 0x10862a48539092a 0x109418b89fb15ad) (w 0x14e424a8421158e 0x1e3c56a879f0a92 0x233649684bc8843 0x124a210c4210f21)))) (q (q (q (w 0x18c35c81410b82 0x17061d88729123e 0x1e0c2e080670799 0x14f456989cf0f1a) (w 0xe9c1d785490622 0x1e3c21087910666 0x13541dd89d08623 0x14143c182a30f36)) (q (w 0x14f43cf8ad30dbe 0x1094216840b0f22 0x4c409444218f2e 0x13541dd88cc8b83) (w 0x190e32c8642919b 0x14e424a88cd0f35 0x24b6282831d0a92 0x1e324e8c1df123d))) (q (q (w 0x10843c8879f125a 0x1e3c188878b0662 0x11e423043118f2e 0x22fc19843118622) (w 0x13d45674421884a 0x22f428a43118622 0x1e5c3cd84d511ba 0x22f6098812a89eb)) (q (w 0x13d22fcc60f0bf1 0x123227ac79b0776 0x2412496c51514d2 0x23fc28a490585b2) (w 0xc42569c3bb10f6 0xcc4212431195a2 0x1ae4033872895a3 0x2b6e19983a695ab))))) (q (q (q (q (w 0x50424888b50245 0x1ca435c80e3078a 0x124006806d00c6 0x2b763c2874b0756) (w 0xc4456fc50b0629 0xeec28c43118f2a 0xcc4e881e095c3 0x2b9651b841495c7)) (q (w 0x2b9e1dd831d0a2a 0x155c20c80c70925 0x1a1434e86410caa 0x2b6c1d885150d06) (w 0x1e344e78ae70f16 0x1354285831507c2 0x14143ca879b0f3e 0x1e443cb8311079e))) (q (q (w 0x2b9c45f878a818f 0x1e6c3cf89cf09aa 0x1e341e785050e96 0x1e541c7831507c2) (w 0x1e4406387970622 0x2ba605e8120818f 0x1842575c2ab0dbd 0x1846184865d0d4a)) (q (w 0x151c30c864d0d21 0x135425e4aed8612 0x2bc60de829495df 0x2bce32989650831) (w 0xc2257ac19b0995 0x274412a46158c2a 0x1e5456f4af78336 0x341b8832e95f3)))) (q (q (q (w 0x7ec27385030992 0x93c0cf4afb82f2 0x2bf627381850996 0x5ec24f8af70995) (w 0xec4327848c95ef 0x274431e8add0d5e 0x6ec2688317082a 0x1e543a58afd15ee)) (q (w 0x2b7624f85030f36 0x134c57fc32f0991 0x2c063c583bb125a 0x141458088bf15b9) (w 0x273c3c6879b079e 0xf8457d84050a76 0x31c24f831115f2 0x124a56ec74b0f2a))) (q (q (w 0xec408b864f0262 0xeac01b802d0d5e 0x1054571800d0c7a 0x2bdc0dd84d1062e) (w 0x2bf445f849f0a06 0x190420a4117893e 0x134434183170d0a 0x134c27381bb0a2a)) (q (w 0x45c3c583bb15fe 0x2bec56e846f0e0a 0x100c3c689cf0a76 0x2be41f08407080a) (w 0xf3c28287950e96 0x1e6c063849f0622 0x132444d84d0822f 0xe5c4708464880f)))))) (q (q (q (q (q (w 0xf8c18a838f0a06 0x1d2c08b878f093e 0x31e3ca80c70622 0x1e4208bc27b05a1) (w 0x2abc20c40c7818e 0x2afa13dc6af0c7a 0x2a342c484d70c9a 0xd7c1ec80110012)) (q (w 0x21ec1d084150836 0x1abc336862d0c7a 0x123432b864f0cb2 0xc22188c3bb063a) (w 0x125429c435f8c32 0x274454c44d78a82 0x18662808ac109d2 0x1e5418a80c706ca))) (q (q (w 0x1234227887a8c5b 0x1abc34d864f0c5e 0x18f61dd86670cd2 0x142434d81f114b5) (w 0x154427a86770d32 0x14e432e85410d4a 0x1d243c48495093a 0x1354274851d0f26)) (q (w 0x13d63cd83bb0f2e 0x1e5c26a863d0979 0x112456845098f36 0xda450f462d8c5a) (w 0x2b6c1e48aa08caf 0x14221e4c79706ca 0xf243c5831d09ea 0x1e6c1bd8797139e)))) (q (q (q (w 0x195c3c6878f0f3e 0x1e3c31687910f2a 0xf263ca83150cae 0x154227ac1f10b6d) (w 0x27ec17c462d91a2 0x50c0aa8ad48caf 0x1a0e4d384908cef 0x26a42494699873e)) (q (w 0x22fe07c84669137 0x2372470c0bd0501 0x1e1a473c87b11ce 0x190456546578cae) (w 0x19ac35786850c9e 0x135456b84bd0cce 0x2b12333c7970f36 0xc74284466b8286))) (q (q (w 0x2a6c3c145098f2e 0x19ae3c387910cd6 0xec4155815311a5 0x19c18b83ad0dbe) (w 0x1e3433587290cce 0x1e6c3c88aa10f0e 0x2b0c56046678f2e 0x1e2c33384690afa)) (q (w 0x12543c889cf0a12 0x1e343cf80c70a72 0x13f401d83748a13 0x2bac3c3466789fe) (w 0xf242a485088cd7 0x1e5c577879a8a13 0x2b4421086188d0b 0x108628480c70e96))))) (q (q (q (q (w 0x14262ab88b905f1 0x1b7c16c82ab02a6 0x108421684090afa 0x1e6c3c8878709aa) (w 0x1e7c1e480c70a92 0x53455444218f2e 0x45418e83bb0e0a 0x15f43c383590f16)) (q (w 0x103c23084631156 0x1e5c063879b08f2 0x1e3c3c68791139e 0xf242a483c90842) (w 0x21ec4d88668822b 0xc74207c79b0d0a 0x12543c883590f16 0x102429c84611156))) (q (q (w 0x1e5c3c681150816 0x10843c7879f0792 0x11841b9800c822b 0x4543a58ad10812) (w 0x4561e484210f1e 0xf2408a84791155 0x21ea08ac4210f1e 0xcb421243c9863a)) (q (w 0x13f401d897c8843 0x31c08a89a1093e 0x18664b68414822b 0xe82334c2ab12b5) (w 0xa7c17e46af862e 0x12860b584a08e97 0x67a12cc16904b1 0x5940d2419f82ca)))) (q (q (q (w 0x12960b584a4834b 0x78212bc16904ad 0x59c0f141e182ce 0x68e0b281a283c7) (w 0x143a0b4c16904a9 0x12cc2734255896a 0x143e0368a2a89cf 0x15320f2c16703c9)) (q (w 0x12ac26f454d896e 0x151e257854689bf 0xd82192c2ff0649 0x57c0e543618602) (w 0x138625584e08397 0x92a271c4ab09c5 0x5740c8424b82c2 0xf7618183dc8323))) (q (q (w 0x64a0cac15d0329 0xbfc191419382ba 0xc8617f83208647 0x126224dc1630935) (w 0x58c24e449982c6 0x12760358a5482c7 0x29ca3c0c7810019 0x59c54849a9895e)) (q (w 0x27360b589cc9363 0x22143c175050d 0x163400445898b12 0x160e2c180088b1b) (w 0x5c2004c5850011 0x17140b845858b86 0x17162e381708b87 0x5c22e3c5c902e1))))))) (q (q (q (q (q (q (w 0x184c18441718b96 0xc2630b83088b93 0x159a1c4c62b0711 0x1aac2b345cb8d52) (w 0x159e35185668c27 0xe222dac6ad0b69 0x1a6c2d543898d5a 0x16b632c85ac8b57)) (q (w 0x16ba2d1c60f0b45 0x1a9432e45af8c1e 0x185e352861c8c1f 0x175a2e7c6a50b9d) (w 0x1a942b345d78d4a 0x160e35385828acf 0x17222e1c6a70b85 0x1a5432f45c98d4e))) (q (q (w 0x166e34a859a8c3b 0x22315c6950ce5 0x1a542e240098d2a 0x185634a86148b8b) (w 0x171a32cc67d0cc1 0x19f418445c78cfa 0x169632685a48613 0x189a310c64d0c41)) (q (w 0x19342c446278c9a 0xd7e326835e8b13 0x16ca2d3c6010b4d 0x18042ea45b38c02) (w 0x177630085dc8bab 0x16322f7c6010bdd 0x594006458d8c02 0x5de0bb800c82cb)))) (q (q (q (w 0x320b5c16b0019 0x5d4006416782ce 0x18063ad800c82eb 0x32326c7270019) (w 0x1df4006465d8ee2 0x19863bc800c8cbf 0x32339c7030019 0x1adc006467d8eea)) (q (w 0x2e0058184801b 0x12620c2c3050935 0xc140b14499860a 0x616254818482c7) (w 0x58a24cc4a90931 0x12c425241638952 0x1296202854c8937 0x2732254c1611351))) (q (q (w 0x10c41af454d806e 0x186446e46958872 0x1a6e073897c8c33 0xbe2351c00b123d) (w 0xdc0f146a585be 0xb4401b80fc8d4f 0xb440fc81e28d53 0x164c28c46ab85ae)) (q (w 0x17b235bc2fb0d5b 0xdac23245ed8b12 0x15544b684188e07 0x1d6e06c8ae88e4f) (w 0x14fa3b8c40314d9 0x48a202c53b080a 0x1de61d187759356 0xde23bec1230e51))))) (q (q (q (q (w 0x25b61d683a7006a 0x101a4d4c0e905a1 0x272c28c49cd862e 0x15843cc4a2b877e) (w 0x296e01981e294ab 0x29b617e88b90aad 0x133a539c00b12f9 0x2a462698a8d830e)) (q (w 0x1dd41cf4a99862e 0x297e11f8a5e8eeb 0x1c9a54dc55d0f1d 0x2fc39447278162) (w 0x2abe57582fc9543 0x10a255fc4070f2d 0xa8c3934ac1814a 0x170c33884de8e4f))) (q (q (w 0x19c601a897c89bf 0x2afa487c049121d 0x2afe3ca8317063a 0x1184231803912f9) (w 0x25f2565c3df158b 0x2940944ad59486 0x2b6e07a897c95af 0x119256ec0d108c5)) (q (w 0xd642304ae381a2 0x164c28d4af7879e 0x21dc5574af985fa 0x29ce3ca8a72955f) (w 0x25f257dc14d1315 0x31c4d08afd83be 0x2c0e4bd84149603 0x21ec582c0150649)))) (q (q (q (w 0x132a583c3bb073e 0x2c2e2698b09830e 0x120e24184850629 0xbe2586c60d0c69) (w 0xfac2124b0f82a6 0x2c46563879e87d7 0x2c161cf8b050739 0x21ea589c49f09f9)) (q (w 0x199c1ac830b139a 0x2c561cd849f09fa 0x2c5e2ab82670a8d 0x2c662a483e10a71) (w 0x14ea58bcb170aa1 0xdf41ce4b1b8a96 0x442c64b1d86fe 0x461d0839d004e))) (q (q (w 0x105420d809107b9 0xf74008863a963f 0x24620a841b0122 0x1192590c38f06ed) (w 0x2c960778b2386e6 0x1e5418a83e30229 0x18543258476964f 0xe74013836088ef)) (q (w 0xd2c22440278742 0x146c1c284f48c2b 0x2b1227ac4d50a2a 0x163c33a464b87ca) (w 0xcc04086b88ceb 0x25f41de8131005a 0xd3c1a4848d091e 0x140c4b280c70ca6)))))) (q (q (q (q (q (w 0xf3c22d84151626 0x123a040c317093e 0x28f2562c2f9128a 0x2a344924b2981de) (w 0x15542ab852309a6 0x4a2546c78313f6 0x294098872901ee 0x250c20c849311b2)) (q (w 0x2cae34b869f12d6 0x1e1a596c0f91645 0xfc1c44a8d951a 0xb942bf847506ba) (w 0x17fc1af831f0152 0x171c0b884150832 0x144429084db0b0a 0x27b413581ed046a))) (q (q (w 0xbe417e85550aae 0x194c306896b116e 0x124c32d864f0ca2 0x1e1c36f81530556) (w 0x1e243c9879b0776 0x273c3c6879f0e92 0x18a201fc79d0abe 0xd641cf40118022)) (q (w 0x3dc09784650092 0x2a605280bd0e52 0x118c07b8abd0e51 0x25ac0548419079e) (w 0x196c327858b134a 0xc5c26988c68153 0x25ac4e584150a2a 0x25f218fc64f0caa)))) (q (q (q (w 0x1446230838986e6 0x18a64be8adb1645 0xc7c28283891625 0x1e34314872911b2) (w 0x14441e7879b139e 0x2cb44be43898f0e 0x1e6c1dd83888a23 0xd342654389807e)) (q (w 0x15ac29c462989a2 0xeec4964651893e 0x231c28284d30f36 0x194422d80811626) (w 0x273c3c6838908d2 0x3e44be4081807e 0x158c3c284630713 0x119255ec0810f32))) (q (q (w 0x94c4be80f913fe 0x17c1bd837693ff 0x4ac35c847708ca 0x5340aa83fb01ee) (w 0x123426d87290262 0x155c2aa88d90926 0x27fc3c189fb0152 0x1e6c3c383bb1656)) (q (w 0x1e7c1cd87890f26 0x1e1422589cf0f1a 0xf3c04087990ac6 0x2ba2054c03f157a) (w 0x3dc394813914f2 0x94c3c18a8f01a2 0xe6c2b585730a7a 0x1e1401f89cf0f1a))))) (q (q (q (q (w 0x1c1423e84690ac6 0x2043cc80a90902 0x14f42bc82d086ef 0x94c2b982d094f3) (w 0x2af6579848e951f 0xeec246827b0c9d 0x117454787830f36 0x2a42348377079e)) (q (w 0x2043cc85630f0a 0x20601f89cf0f1a 0x1e6c20784d711cd 0xc743cb846106b2) (w 0x273c01f80810f2e 0x2372054c79f0f1a 0x22dc048841507e6 0x193c32989a512d6))) (q (q (w 0x9ee18e83bb091a 0x2bea1bbc0f105a1 0x9ec3cd44d785be 0x1e5c05488e788d2) (w 0x112c01f851d0102 0x1d243cf878d139e 0xf243cd40a98f12 0x9a547c46506b2)) (q (w 0x58c58e86630c4e 0x1e6c34283bb04f6 0x147422587490f12 0x105432088f10c62) (w 0x9ee3cb831d079e 0xe243208631151d 0x105413d85630f0a 0x1e7c3cb831d079e)))) (q (q (q (w 0x2044e780a9007e 0x2043cb88e70f1a 0x1e24225803f0a3a 0x273c3c6879f0e92) (w 0x14e42b48666807f 0x20608a830b093e 0xf4424688d1162d 0x1232054c55d089a)) (q (w 0x1414329857d1586 0x186457389650a82 0x183c34680a9082a 0x135431e84bd02c6) (w 0xeec0408797063a 0x15943c2839b0f36 0x15843cc855d0f3a 0x113c24640818f1e))) (q (q (w 0x25943188653073a 0xf9a054c4150c82 0x1e7424f8abf061a 0x2a42b087990aba) (w 0x2041e7879b0776 0x273c01f878f0f3e 0xc743cb41158f1a 0x1e6c1dd80a9022a)) (q (w 0x1e343cf8081079e 0x20601f878f139e 0x127c58a85750a71 0xc441ad83c8822b) (w 0x193c4d281150f2e 0x1e543cd83bb091a 0x1e343a487890f26 0x1e642ae879d139e))))))))) (q (q (q (q (q (q (q (q (w 0x11a401f878f0ac2 0xe3433341158102 0xc7a13dc49f1626 0xc743cb827b0a0a) (w 0x1e6c1dd848d0152 0x1e341cd8115079e 0x1e642ae879d139e 0x11a401f878f0ac2)) (q (w 0x294215403f8102 0x14443c24081862e 0x1e742ad87990abe 0x45613882568153) (w 0xc7e16b831185a6 0x2a601f864b0151 0x1a4c4398307162d 0x6b4133858f0cf6))) (q (q (w 0x146c46e855703e2 0x195432989cb116e 0x7c626a848d125a 0x7c21c4c94b0241) (w 0x1e5c3cd83bb158e 0x1e743cc83e50ca2 0x1d243c9855f0ac6 0x148c14043d188d2)) (q (w 0x2a4c5508a8c8a23 0x33446981010f2e 0x29433586df05f2 0xeec566842b0f0e) (w 0x147c46e45758f36 0xc5c19586850f2e 0x17e444688b70aea 0x193c329860d0b5e)))) (q (q (q (w 0x1e6c1dd848d0cb6 0x2bf42804575958e 0x1e742ad87990ade 0x1204382857508b6) (w 0x11a43ca879d12ee 0xfc05483d10f0a 0xa8c14045758f3e 0x186611f82530f06)) (q (w 0x1864313c56b0a79 0x123436f865b0bf2 0x1094215842d014a 0x103a30cc3bb08d2) (w 0x7c449684ed09d6 0x13541dd87490f26 0xcac563879b0f2e 0x1e6c4bb8619062e))) (q (q (w 0x1e142ba851d07ca 0x1e54054846907a2 0x2c5a054c03f0f3e 0xd7c3408691116e) (w 0x7c4236846b09ea 0x103e56383d189aa 0x113c18d8acd1551 0x1e243c981f107a2)) (q (w 0xeec2b0855d0e92 0x1e6c5808797158e 0x1e742b087990f3e 0x1e3c2b287850aba) (w 0x94429d41f18152 0x143453983d18a96 0xcac463866709ca 0x1e5a272c30b093e))))) (q (q (q (q (w 0x7c419a84e5081e 0x1e243c9879b0776 0xfc3cf839b0e92 0x15743ce85650f0a) (w 0x2a43c785610f32 0x2a607682d2807f 0xc5c26441f183be 0xcac1f5440f89a6)) (q (w 0xfa454243eb861a 0x15d6129828e89cb 0x1c1201fc03f0f21 0x11ec18a461981d6) (w 0x54435c447b88fe 0x4ac4be86df00be 0x25fa23fc1310e52 0x146231ec0270c4a))) (q (q (w 0x67c265464b91fe 0xa5413782588ca3 0xa6417e467b852e 0x10a402486ae8d0b) (w 0x15ec1694749825e 0x239e56e8ae890e7 0x220e20483931105 0x64a47fc3691539)) (q (w 0x95c1674a738ba2 0x4f40578a8a951b 0x2a765348490951f 0x1182550c0ad0241) (w 0xc5255fc397071e 0x11a45714ac38726 0x2b7612982d0958f 0x4aa308c61102c5)))) (q (q (q (w 0x50c382872901e2 0x14e2571c131029a 0x183c2c24af387ce 0x186423f4afb82c6) (w 0x186609e81470e52 0x25f257ec32d0991 0x11fe09e847f156a 0x1df255ac4011155)) (q (w 0xc52580c0490a1e 0x2b6c3be4b1586ca 0x10541e7846701a2 0xe9c1d583170092) (w 0x2b6e0fd81e08efb 0x1ca58ec06312f9 0x186436f40738a1e 0x254433883ac8c33))) (q (q (w 0x1a6c0954671865a 0x5340a187050e52 0x2b8a34dc1310cee 0x34458046778cee) (w 0x11ee23d846495c7 0x106420a80190645 0x140c01983aa9657 0x102455a4b2f86e2)) (q (w 0x2cc6252857c956b 0x25f254dca9b0f39 0x2b8c2324b33965e 0x1cc2804b3586da) (w 0x2cd44bb856f0796 0x2b34248865b0b16 0x25441d88a410f2a 0x1e4401f878b06da)))))) (q (q (q (q (q (w 0x2b3454e40739536 0x1e5c3cd84d50a2a 0x13f459983b10a0a 0x2a6c1b680730946) (w 0xfc3c5879f0f22 0xdb456a846480e7 0xe9c1948977153b 0x1e542ae878f06da)) (q (w 0x2cd601f878b0f3a 0x34420a8b011211 0xdb44558465079e 0x25dc1e58aae9213) (w 0x1e543c3869b1212 0x1e3c32d858b0c1a 0x1234327896b0aba 0x1e6c01f878b0762))) (q (q (w 0x1a6e3c6879d166a 0xdb427e856f1539 0x1e6c26a892c955f 0x13f42828aaf0762) (w 0x128c2ae878f06da 0x1cc4e7869b0f2e 0x1e743c8803f0f16 0xdbc4be40738f3e)) (q (w 0x2346468848e8d37 0x1e62496c5c90c3d 0x1e740398aaf8ab6 0x2cd6186848680e7) (w 0x2cde11882350b1d 0x492292c5250501 0xe345224b39817a 0x1ca423f8a7c9677)))) (q (q (q (w 0x25f405f86df06de 0x11fe052803f0f16 0x231c20383531665 0x1b7e1968795093e) (w 0x2a9a53ecacd091d 0x194c2fc88b713f6 0x123a553c7830cb6 0x29423f8aa70c32)) (q (w 0x15843c783e5152e 0x1e7c3c886df0f32 0x11fe01f878b00e6 0xf3c18689cd0829) (w 0x25ac01e853915e6 0xfc3c587950c9e 0x127c274844b0f1a 0x12341d88b328c33))) (q (q (w 0xfc3c5849f0c32 0xd4c1d3461994aa 0x23fc5938329118e 0x1df24e6c49f06da) (w 0x25ac32d858b0d36 0x158c3c287870cee 0x1e2c4e687990c9e 0x2a442ab477d807e)) (q (w 0x94c3c189fb124a 0x1552548c787047e 0x4143824aa795d6 0x21dc240807b1316) (w 0x2c7458084650d72 0x19dc1d7804915c6 0x27ec17e41058f0e 0x1a6c082467790ee))))) (q (q (q (q (w 0x168c2c5877d0762 0x1e642b187850cb6 0x41601f878b139a 0xf3c4fdc9b312f9) (w 0xc5c194841512ee 0x1e54327896b020a 0xeaa082c03f0f16 0xf1435c8b1d0d36)) (q (w 0x1e3c082848d0762 0x1e2c23f878d0c32 0x1cc3cd8791007e 0x22dc335855680e7) (w 0x135453e81058ca6 0x1e7c039879b0f2e 0xdc41d540738f22 0x12fc00d832088ff))) (q (q (w 0x1e4458880728c33 0x19ae456865a80e7 0x22b61d780390255 0x5a253ec32712d9) (w 0x150429e4ae384e2 0x195e16c865695d7 0x124a580c35f0d21 0x2cce28a8b2794d2)) (q (w 0x277a59ec4350925 0x25ac48449df862e 0x124c32d864f0b16 0x11a454e83b10f22) (w 0x242601f878b00e6 0x1226244843f09e9 0x2cfe2648355080d 0x25f2316c62d0925)))) (q (q (q (w 0x11945a0c3af0062 0xcb4039846906da 0x254a5a1c03f0f16 0x2b2c18a83631682) (w 0x126c57e867106a6 0x11a43ca832d1686 0xfc3c58a9b00e6 0x1e444e789088ce3)) (q (w 0x2abc338878d1536 0x141456446718f3a 0xdb41d884fd0926 0x1e6c26a8aaf153a) (w 0x1e4401f878b0f3e 0x128c54d807308d2 0x19c63ce86710f2e 0x12f2484c3950629))) (q (q (w 0x2c443c846198c32 0x223430c46718ce2 0x10d424481630cfe 0x2952244c4d5087e) (w 0xfc3c586710dbe 0xdc458946198f1e 0x2bcc186897d018e 0x2954274849f007a)) (q (w 0x19c401f878b0c32 0x58c44340c78f1e 0x223458e8561075a 0x183c3488b170d2e) (w 0xf0c35c897f06be 0x4142498a670762 0xfc3c587890f26 0x11ac23686710a3a))))))) (q (q (q (q (q (q (w 0x13543c880730f1e 0x1e7c3cd80c70f2e 0x185c2b08488820b 0x11b421f897f0c1e) (w 0x31c3cb810508d6 0x1e4c3c7879f0f36 0x1cc3c8803f0f12 0x27ea063c6710a3a)) (q (w 0x19c4039846907ca 0x41601f878b018e 0x1ae2244cad512a5 0xeb43be8a67163a) (w 0x1e5424483150652 0x19c4082878d0f22 0x122601f878b018e 0x11a424483e313f5))) (q (q (w 0x31c338879b00e6 0x195a307c03f0f16 0x1e141ca857d13fe 0xe564e687990ac6) (w 0x118429e83a51521 0x27fc1e58676874b 0xe541d283e3062a 0x17e445b85630f0a)) (q (w 0x124c32d86530c1a 0x1e443ca860f0762 0x1e7c3cc807308d2 0x19c44e6879b0f0e) (w 0xe5601f878b018e 0x124c32988b7154d 0x15042a484890762 0x1e7c3c3879b072a)))) (q (q (q (w 0x1e444e786710f22 0x29a428d4395820a 0x12261e28a67074b 0x2212307c6b910ee) (w 0x2c7444583150d36 0x183c4fd879507c6 0x1e443cf879b09aa 0x31c338807308d2)) (q (w 0xe543cb803f0f16 0xfe3c88105139e 0xfa039c3d70831 0x146a01fc791159a) (w 0x247c16840c789aa 0xe561938870820b 0x11a307c0ad150d 0x13ac0b140478722))) (q (q (w 0x54c37043918a3e 0x195e1dd87b68c33 0x19c63d085650f55 0x1ee233bc0f301ea) (w 0x10642ad87a907ca 0x195c249864f12d6 0x4bc3da87a7014a 0xf3c01a837306de)) (q (w 0x19dc234846308ca 0x1ae62b982d28d37 0x28f423186df8076 0x1b7c233477d87ca) (w 0x1ea420c83cf08c6 0x158c3dc87a10efa 0x77c16946df8ab6 0x157c3d085730efb))))) (q (q (q (q (w 0x10643d483e50f72 0xdcc2338465079e 0x4bc05286df0f6a 0x123c327896b0cee) (w 0xb4c3d046df8d36 0x81c17d82bb05b2 0x250401986bb0452 0x165c36f804900be)) (q (w 0x1a6c247865b0c1a 0x1c1a34dc74f0cee 0x86236fc46f05da 0x87c11587831282) (w 0xb6436f898a8f0b 0x1e840ef878505a6 0x1edc2b085650f6a 0x1d3c33b869b0f56))) (q (q (w 0x1a6e0ee85008cef 0x1b7e155866b0925 0x9923c2c4410dc1 0x6b40f7838307f2) (w 0x1b820d6c1130222 0x1eea0f7c7bb0876 0x1e1433b42658556 0x1e8c3d686190f76)) (q (w 0x19de0ed82d68c33 0x140a3c2c1470dc1 0x195c3d3478b893e 0x1e5650c87b28f27) (w 0x1eaa3cbc1df05ad 0x2b123ccc7b50ac2 0x81a443c4410556 0x37c2c649419146)))) (q (q (q (w 0x8942c240db81b6 0x1a410c40df8442 0x374070858892fb 0x273e23784d6939b) (w 0xa9616d82a505f1 0x27ee110822502e1 0xb4c4ffc27105ad 0x1ec4005874e94ab)) (q (w 0x2a6e07882d29523 0x100620584010a71 0x2a2a205c2ed05a5 0x2bc370411f823e) (w 0x2a9e0ed82d2953b 0x1002557c4a30a05 0x1bc1d74401893e 0x289c0d1821c958b))) (q (q (w 0x1caa565c1dd1593 0x25ec46c4acd8c32 0x86c0f2821c95ab 0x2266057889883cb) (w 0x2772579c1990995 0xe3c1ba49dd92d6 0xe7a588c50309fe 0xc3422349a7934e)) (q (w 0x2c0458b4445888a 0x2c06034821a888f 0x29b611584d514d9 0x13542ab88e90981) (w 0x23a6031874e8983 0x48a58bc1990429 0x1a442a34b4181b2 0x52c37f4b4384c2)))))) (q (q (q (q (q (w 0x2d1e4bb8462968b 0x2d2618a840908c5 0x16625a5c92b097d 0x132426884d3030e) (w 0xd2c5258b48969b 0xb5a5a4c42b084e 0xbf25a7c21d051a 0x100c561495f92be)) (q (w 0x2b0e1a4846708ca 0x14fc29c827502d1 0xe2e1c583ac96a3 0x2d4e10e803703c9) (w 0x14fa47bc8f70759 0x9d429f4b5587ca 0x27a213ac3e50a72 0x5a429f4b5783d2))) (q (q (w 0xc7a13ac3e504ea 0x67414a4b5983b2 0x59c0b2821c96b7 0x257e14f895e96bb) (w 0x67a456c06d1159 0x67e26484d10376 0x1bba5afc1530dd9 0x8ac4214b61828a)) (q (w 0x140c56d84fc96c7 0x2d961aa84ce95b7 0xeaa5b3c32d09a1 0xc52561c3af1586) (w 0xcb40cf4b698656 0x2db61b6850296d7 0x9641484b6f8cfa 0x19ec0d0817b036e)))) (q (q (q (w 0x63c0c589e88cf7 0xbfc496832096e3 0x2dce115895e925b 0x212a5bac24704fd) (w 0x2dde25884b315fa 0x2a5a3a5c22b0e95 0x23de1968a4111ee 0x133a451c8a30409)) (q (w 0x256413f4b79865a 0xcac2144b7b8c06 0x2dfe16c89f296fb 0x24a6185892914f9) (w 0x29f6075848108c9 0x22fc1f4840308c9 0xa3a5c1c36f1703 0x100c1f44b85923e))) (q (q (w 0x2e1e0c6883e87d3 0x2e2618a83e3168d 0x256a5c5c049025d 0xe3c2814b8d8a82) (w 0x17435a4b8f89fe 0x12c361404f809e 0xe825c8c04f0e66 0xefc28d4b93863a)) (q (w 0x2cce1dd8b32972b 0x124a5c3cb870f59 0x10624d3c3bb134e 0x50435f4b97817a) (w 0x1c7a5ccc7df0e5e 0x2e6e3e8874301ae 0x2a1a5cec0ad1381 0xeec1cf4b9f817a))))) (q (q (q (q (w 0x2e8e11587d89743 0x2e963ec805d0e5d 0xd64282864b10f5 0x192e1dd850309fe) (w 0x223420a85270979 0x197a293c31d12d6 0x1d4a5d3c8570016 0xb5a5d4c7cb0016)) (q (w 0xc40b24bab81ee 0xb4a5d6c219042a 0x2eb41694baf81e6 0xa1e0fe82869763) (w 0x2ece39e800b0c99 0x1d5a5dac1d90ead 0x1d5a5dbc7e30016 0x23442aa4bb980d6))) (q (q (w 0x2ef607987569777 0x13425dfc629065d 0xc743ed4bc1893e 0x127c2654bc38fca) (w 0x2f1e13b82ce978b 0x2f260de81b70429 0x2a325e5c88d097d 0x143427f4bcd85d6)) (q (w 0xb4a5e8c1d1179f 0x2f1a5e9c1cd144a 0x6dc1094bc784de 0xf144094bd5837a) (w 0x110436b4bd7877a 0x11043764bd98e46 0x11bc3844bdb9072 0x26941cf4bdd8f8e)))) (q (q (q (w 0x194035800c97bf 0x2f860ec8166801b 0x264a5f1c0bf1325 0xb4a5f2c0bf00be) (w 0xcc1694be781ee 0x2fae079812b17d3 0x1e9a5f6c25705ad 0x18fc0394bef863a)) (q (w 0x18fe5f5810480e7 0x132a5f5c2e7059d 0x247c16b4bf189a6 0x2c460ed8b1097e7) (w 0x2bfa5fac1db0a05 0x26725fbc30f0966 0x3042134bf98a0a 0x2ff65bd82f697f7))) (q (q (w 0x2ffe27f803b09f9 0x1242600c4410db1 0x135428b4c038776 0xe72603c22b180b) (w 0x2a6a2f3c4150bce 0x157439b4a9b85da 0x54c36c4c098e8a 0x1bfc0a386d89817)) (q (w 0xd541a588c6981b 0xd942858b12981f 0x140c4e888e29823 0xf8c39b864d06e2) (w 0x86a471c49f080a 0x27460cc84cb037e 0x304418a88e3159d 0x238e24f873d0652)))))))) (q (q (q (q (q (q (q (w 0x1932567c03b0c99 0x304e1f38c1186e6 0xcac60985690a71 0x127c56784ff061a) (w 0xc5458c832e9827 0x1cf45678b8f1826 0x2c62567c8e3093e 0x2c4c39e8adf093e)) (q (w 0xed42234c13959e 0x272c34b85150772 0x10ec20a864112d6 0x1d0c29c83cf0db2) (w 0x134c56f83ed0a92 0x1cf4609873515fe 0x127c28e873b0e62 0x1d1c4718733062e))) (q (q (w 0x2b7e5678b130a0a 0x8145c8821f0105 0xefc3a14aff8416 0x20c35a804f0742) (w 0x2e461278b1a809f 0x13c0da8bb30ca2 0x1ca457f85e50c66 0xc5c50781dd005a)) (q (w 0x71c58981fb0e66 0xd341a48acf0a06 0x18a40c388e3069e 0x1c9a016c49f15be) (w 0xb4326404f8876 0x67c5c88bb2805b 0x13440dd81dd03ae 0x193401688c7093e)))) (q (q (q (w 0x30442b2873683af 0x152c29d82510e5a 0x13440dd850d1766 0x13fc281802d118e) (w 0xeaa016c49f03ae 0x10ec37141d786da 0x139a393c7d5069f 0x10ec3c0435386a6)) (q (w 0x10d448147298dba 0x1bf421b884691c7 0x236c40d490391c6 0x2b3e07a816491b7) (w 0x2b7e48188db1051 0x2bfe37484371009 0x3046212834d15a1 0xa3a609c0330429))) (q (q (w 0x774498425984b2 0x304e609821a9263 0x1b62016c02d0e89 0x6ec10d4c158162) (w 0x3cc4c94c17837e 0x221260cc0bf1246 0x2a821bcc30b06f2 0x1ac4e24aa18266)) (q (w 0x307618e8a8a9837 0xb4c60fc1d9123d 0x55439c4c2185a2 0x1e9a48bc9170d6a) (w 0x2a743d44c2380ba 0xb7c0a68946953b 0xbe0178046928f 0x24fa023c0691639))))) (q (q (q (q (w 0x245c5cc4b1d817e 0x236e47188da922f 0x1532471c5231685 0x10dc547454d8962) (w 0x2d0e0ae8b70951f 0x952443c153110d 0x1245034b7183f6 0x2e6619788c6940f)) (q (w 0x642612c36d1585 0x73c0ba4c278036 0xcca0e7c24f176e 0x51c385433386f2) (w 0x30a601b8bac86f3 0x30ae265862909cd 0x1c0a60ec3bb1839 0x128a381cb8912ee))) (q (q (w 0x17440c84c2d8a6e 0x138633a84e0985f 0x2e1233ac317099d 0xefc4044c3182ca) (w 0x13544344c338d92 0x2c3c04c3590ba 0x2efc2684c3790b6 0x30e61b88366977f)) (q (w 0x30ee24d853708cd 0x155a61ec1db1761 0xc403a4c3f91a2 0x310e21d86d89883) (w 0x5aa43cc87900f9 0x1a8a622c4b10016 0x2c0b24c47849a 0x17fe2e385fe9893)))) (q (q (q (w 0x312e169803901f9 0x14e2626c4d50aa5 0x34c2c64c4f87ca 0x3c42324c5181aa) (w 0x31561b988be98a7 0x311a62bc9b70945 0x2cdc30d4c598476 0x10ac1a58a4498b7)) (q (w 0xc44db4a45884e 0x317e18e841c98bb 0xb3c16b80311449 0x318650788c2944b) (w 0x30aa617c5c3185d 0x6741474c63837e 0xcc01d83aa98cb 0xa540cd8c4698cf))) (q (q (w 0x66c5df4c698522 0x31b618e873298d7 0x1662048c31d0121 0x1666151843b0162) (w 0xa02637c0bf16b5 0x2f246224247848e 0x70c5c24c71978e 0xb42639c19b0996)) (q (w 0x45c5514c7585ce 0xdc01d8a3c822f 0x213c005867c98ef 0x2034005875e98f3) (w 0x203c0c687a698f7 0x31fe06b871298fb 0x32062ad848f1089 0x1f3a63fc0e318fd)))))) (q (q (q (q (q (w 0x1baa641c55f0ab6 0x1daa642c0bd015a 0x51c3584c878016 0x321454e4c898296) (w 0x321605686f4953b 0x11042464c8b831a 0x321e41e8c86991b 0x323e425800b0cb9)) (q (w 0x25261038949073d 0x32463dd818d10c5 0x21c25a4c3e51691 0x21c21a6c34d06aa) (w 0x30421a4c34906a2 0x14f4262891f06de 0x2cec206877110e2 0x292c51e834d062a))) (q (q (w 0x235a1a6c3e508c6 0xe8a262cc0300ba 0x2f4141477180ba 0x8140128b569677) (w 0xdcc3b54c118412 0x21042b4856b11f6 0x21142b2882b0ac6 0x247c29e48fb8abe)) (q (w 0x21142b2882b07ca 0x118247dc8fb0abe 0x31dc1b985010ade 0x211447d8c9387ca) (w 0x21042b2882b0abe 0xdc28048fb8ac6 0xdcc23084670ade 0x158c420876b192b)))) (q (q (q (w 0x119264bc5651056 0xcc01885010ade 0x4a439c4c9986e6 0x10740988137014a) (w 0x19b4306864305f6 0xfc25e822b0cde 0x1c540ee849505be 0x1174240850109fa)) (q (w 0x210c44e87df0ade 0xc741b98c97079e 0x20ac64c8c391012 0x12e42b188410aca) (w 0x190e47d881b0ed6 0xbec603821f1451 0x19bc446860d0cfe 0x141409b82df097a))) (q (q (w 0x140439c8715092a 0xdc07a80ef0a06 0x202418e864308ca 0x1dac1b98c991872) (w 0x210c44e88fb1036 0x211c41588410fbe 0x190e25c85650ac6 0x77c2818c2d05ad)) (q (w 0x9fa47dc8bf01f2 0x263c0c6822b0be6 0x1eb42df823f038e 0x1f7c421853b05a6) (w 0x21142b585731546 0x23ec42084a10ab6 0x1f1c25c80f908ca 0x287460345f38c86))))) (q (q (q (q (w 0x289c3c8498f8456 0x321c39c8137131e 0x3cc01887150b7e 0xb4c0f8890704a2) (w 0x14142b8850d059e 0x77c3ef88430a02 0x15744238841108a 0x1f1c2f9882b0ac2)) (q (w 0x6d464345f38c86 0x9c410c821d17a6 0x2ff24c7c2d705a6 0x1f7c3d685bf031a) (w 0x156c5ff8840943b 0x2872514c8450946 0x28a412988430456 0x263c3c885710fbe))) (q (q (w 0xb4c16b82d9047e 0x17cc01c80350076 0x1dac32187c70972 0x154c28f84be8be7) (w 0x12fc2a08a5e8c87 0x164451f8553124a 0x7545e74791916e 0x263e11582fa83ab)) (q (w 0xbe250ec13b0ddd 0xa12514c29f0276 0x1744044245848a 0x2f3e02e89c894bf) (w 0x2702616ca1d0fbd 0x1a4a64bc2290096 0x21dc3f44c9b8bde 0x94c29e4c9d946a)))) (q (q (q (w 0x2a8c27b8906993f 0xa7c510874a89ef 0x29360bf8a4c9443 0x1b7a650cb071009) (w 0x1bac40d882915be 0x209460387da8dbf 0x32961b688049947 0xa0a587c2ab161d)) (q (w 0x180c1258959011e 0x1baa5fec2f717fa 0x22e417b4ca7961e 0x32a646288b98aae) (w 0x146c28f83c10c21 0x182445b89cb0aa6 0x10fc21e82f70c0e 0x14e41f6859e8c23))) (q (q (w 0x209c223880509fa 0xf0c1e083bb0a0a 0x146c28b85410a3e 0x182445b89cb11ba) (w 0x125440e87f10c0e 0x20a441284d51046 0x2b7c65443ed9036 0x111e414882509aa)) (q (w 0x2bea2cfc1db1535 0x316257dc55f05ba 0x13fc5d882cf0a1a 0xa9c57d87c303b6) (w 0xbf436282a912e6 0x2b7c1f689e30912 0x207440d844705b2 0x208c24a8761103e))))))) (q (q (q (q (q (q (w 0x111e414882509aa 0x22e257dc0e90c7d 0x157440c46118c22 0x13f4331836d02c6) (w 0xeec282835f100a 0x1fc428d8c070782 0x13544118495103a 0xfb44e5843f087a)) (q (w 0x24bc2a943ed8c12 0x20941f688289173 0x278c17e43ed9036 0x111c3c6881b07da) (w 0x12421f6c829118a 0x186c223c3c109ea 0xd7a497c43d087e 0x147c0b18663088e))) (q (q (w 0x155c2a9843d087e 0x182c45b89cb1286 0x135417c86070c12 0x13fc2b88bb0888f) (w 0xb6c2234c5983b6 0x58c332858f054e 0x278c62c87c30abe 0x8c411a878d1036)) (q (w 0x1fc41f6821f0456 0x20a424a8761103a 0xfb63ed88251046 0x155a223c9c7127d) (w 0x122c2ab49c795be 0x2cdc3494ca985fa 0x10f413585471957 0x32b617c85570aa6)))) (q (q (q (w 0x53439a8afb0e21 0xbf416c81310286 0x26240b24caf85ee 0x15d455182530ada) (w 0x32ba658c29912e6 0x20122c9c5170b26 0x32b2659cab3088e 0x1a24340860d116e)) (q (w 0x1e344f18cb39966 0x32c42c9821f0456 0x1f6c2b184eb0f86 0x1d8440e84d51036) (w 0x125c4138829092a 0xf9a1f6c82507da 0x72a24bc2d101ee 0x8ec3b14025804a))) (q (q (w 0xdcc2814cb58472 0x8140128208996f 0x2ae621f8ab8804b 0x31ca65cc50517fd) (w 0x31ce0ce8c2b1826 0x32ee0ce8c13127d 0x31cc49b819d18c5 0x31ce46282fc98c7)) (q (w 0x81410380130329 0x30ac0df8cba997b 0x208424a8937033a 0x79c3b1493787da) (w 0x8fc1208b1b0b1e 0x132c0c38199124a 0x184441384d309ba 0x1d8440e87f10abe))))) (q (q (q (q (w 0x20a44128821092a 0xfb424c86650f52 0x25cc17e860312b2 0x79e40d89e3126e) (w 0x61c21e8b750a8d 0x137461585570aa6 0xb7416d858f034e 0x181c4ac88b703ce)) (q (w 0x1d8440e82fd0c06 0x20a44128821092a 0x25cc3d4881b13c6 0x19643478665126e) (w 0x64a0f3c3ed0932 0x24941408659802e 0x90417c860312b2 0x79c11a8b3705b6))) (q (q (w 0x207424c86650baa 0x20a441283ed0ec2 0x1ea440d89e30402 0x1f0c2b1893712e6) (w 0x140c3258ca483cf 0x61c18b8205038e 0x208424a84cb0992 0x906412881b07da)) (q (w 0xaa465e81c90b1d 0x134c30882a70542 0x23242b288190482 0x206c3b0881d0fe2) (w 0x1e3411587c31052 0x1754411882503ce 0x192e1f684990cca 0x206c3258603194d)))) (q (q (q (w 0x32a428d464b9052 0x232445b86030cfe 0x61c15d82050bc2 0x69c15484dd1856) (w 0x192c16e82db0b1e 0x1d8440e84990cca 0x206c1f68821092a 0x1e3411587c31052)) (q (w 0x1f0c2b1882503ce 0xb4c01c893e83cf 0x76c28184ff0ae2 0x15a427b464b892a) (w 0x2ff427f87a90ae2 0x15740b781c7104e 0x61c40c8025040a 0x184426984cb0482))) (q (q (w 0x208424a881d0fe2 0x177415b88291036 0xfb424c86650bde 0x208c325878d1192) (w 0x30aa120c82503ce 0x942c78187034e 0x27ac26544f78bba 0x9427b818704d6)) (q (w 0x2c2c10240258bba 0x940f981e90b26 0xbf430388b70482 0x208424a8761103a) (w 0x206c4f182b71052 0x1e341f684990cca 0x20940f388230c96 0x9641488c51192)))))) (q (q (q (q (q (w 0x180c120c8c5195d 0x79c41480250933 0x31643c640259036 0x208c012821f0456) (w 0x960f38825092a 0x1d8c49f823f1449 0x6644d8892509ef 0xf4426984cb030e)) (q (w 0x180c413859312b2 0x25cc17e855b09d6 0x125440f8c630f52 0x278c41483ed1042) (w 0x2094012881b03ce 0x61c5f885928bbb 0x13cc41382051962 0x1254464855b09d6))) (q (q (w 0x79c40d83ed1042 0x17743c68825004a 0x206c0f388290932 0x26c44be88048933) (w 0x134c26d84cb160e 0xfb44108495103e 0x32cc41488251036 0x6141e886630c42)) (q (w 0x156c27584f1104e 0x20a43b0881d134a 0x87c012881b13c6 0x318c4b982370d8a) (w 0x209424c822b0f1a 0x12541f6882103ce 0x134c4d884ca830b 0x156c4138cad07a2)))) (q (q (q (w 0x1a5c65382d91762 0x318c4b981850c06 0x126410f822b0f1a 0x20740f389e3004a) (w 0x208424a8761103e 0x20a4412881b07da 0x132c60b8c2a804b 0x79e54e8734830b)) (q (w 0x134c48f8cb90a2d 0x30ac0e184cb051e 0x943ed43ed8996 0x12660ec8a24804b) (w 0x11da275cc131709 0x124c16f8385087a 0x250c18d82fb1806 0x1a24343887b0c1a))) (q (q (w 0xeec48d851b134a 0x159440c836d100a 0x13f40ed83590f86 0x20743f8850509fe) (w 0x13c640d89e309aa 0x145c344860d18e5 0x278c41484d509e2 0x13ce63188211036)) (q (w 0x2a8c65785411175 0x156c3e188271962 0x206c27988230ac6 0x20a4631882109aa) (w 0x103c28d44f38fb6 0xdb440283bb10f6 0x13c42b288211032 0x13f40ed83590f86))))) (w 0x180c4d2850509fe 0x278c17e86091396 0x207c8231036 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073931),(6,96217938911248),(8,6775144348107096136484854834585618),(18,14362107990),(19,827043686533867342118183862342),(22,1058472916629209118),(23,111611974123661),(30,134706483552362),(31,1425454),(35,113809185431598),(39,4464634531228745654297),(57,284755528881373903497283764246),(64,118211593429015),(72,3813882065134531181969828853543102339344777250),(81,11806425149669892284448),(84,846779545692643467),(99,13577348635934461657136),(109,123615100291544634567647238),(111,117269494144196338226946082),(130,103366643630218),(138,133053592027315),(139,73450582312183786861117594),(143,1967611635298214628990811881299983),(177,194621209395299),(178,1368202),(179,1400970),(180,102266796671155),(181,1859722),(184,14905419600110310195234),(185,1384586),(186,1417354),(187,1482890),(194,1040455770481934478),(200,10846928735012546469894),(201,10847144907794660253702),(202,10847144912192706764806),(207,1040455772025569454),(208,126455515512999),(209,126456052383911),(210,126456052433063),(214,212523165492200682788326650029407069528578917757329434),(229,10994736881380184383498),(231,73448995856160252103032896),(234,129207784399021),(235,1058466322915647630),(240,837765199746654346),(241,1053937981860438154),(242,8633913992245169733770),(243,963870386419318807),(247,100061531529270),(248,1058449279075721355),(288,792346309573620031050656260144),(290,11437247068317056942099),(291,11437499272096421175318),(293,11289920815357093109778),(298,130307833036972),(299,133053122248883),(300,8929061902373466046630),(306,819690870134980633),(314,8966135553749580988598),(317,73450951463264434129682638),(323,6899915550115629490349),(338,11806208973589042167833),(343,2434136757675242939008448914014232),(344,1515702),(345,11806208971939372072977),(388,14794739153262386675778),(392,8929066404873313271962),(399,1089973926376063130),(400,12027664488512367419398),(401,12027736546106405347334),(402,12027736550504451858438),(409,579425459663930110100766834826),(420,1094495120404390089),(422,8966167083895043580058),(423,837736057117794362),(425,15638077608),(431,14942313105852063088706),(432,12175328519691929477130),(435,1035945575932575886),(443,986391685037965469),(444,702614872478982169),(452,29319845686869884500394006),(453,70730204160228680669446282),(456,194621410746467),(458,8966104026902922125513),(460,981870488190722141),(466,1589832797848731696),(484,100949475365906288218857546),(488,133605830910133),(494,12470512453668838203410),(500,133055739773139),(501,8929264583050610270409),(502,911194901829355917975822934064),(512,1094503917571219669),(514,133605831123122),(515,1040456873416392902),(517,102815746990234),(519,307650820095136913755216479924662256992304),(528,1040450275608510671),(546,1777878),(547,7896138811486703575126),(554,106691061284777037918363670),(571,247616118703174372530829410332),(573,8412701696994047139994),(575,1058460275534053515),(577,125359158263965),(580,34155991763778151360233489),(587,64685353719232801715667103),(588,842270998598623371),(589,16242262243),(590,1058442130840871051),(592,15705358563),(593,16242229475),(594,16443400371),(596,4316799350066922192914),(608,36574175471422335722389542),(610,279803768724178316658479456278),(619,29319845722916825340444701),(623,2271889873848535090615370251567138),(624,2434149150677748454006948261855266),(625,13282196226605859799080),(626,599233709292125307270466224332),(627,15638003880),(629,828762948562706598),(633,68312204838945042719227952),(634,500915750973232424705161973518060919259202),(635,529894860737825831510734454835),(637,14631256171),(644,36573843362462369485094944),(647,113810124955694),(648,11437508310082001494038),(658,93696068076206599713513494),(659,124825834094778407486939215),(675,1675403390463148084),(678,1090000867430719627),(679,111225640025567413313937456),(684,2482463),(691,1751962934324183098),(698,1094477526137757862),(703,14351864145614343323654),(704,1860017436120989718),(705,14499438098204019736582),(706,14315123789751604543522),(707,2312442300355490579888528234397714),(708,14942159955973048975366),(709,3547423),(710,15089733908562725388294),(711,15089887040847405711394),(712,3449143),(713,35560641977649476175531317892213047344),(714,3514655),(715,3547439),(716,4464580488031405129753),(717,3252489),(719,1058466321506099357),(720,3514641),(721,3547409),(722,3318037),(723,3350805),(725,3449113),(726,3514649),(727,3547417),(729,3350811),(730,3416349),(731,269902968788159846498022473772),(735,12214599737),(736,87421510402081),(737,14499591230488700059682),(738,14647165183078376472610),(739,14794739135668052885538),(740,14499591248083033849922),(741,1783488131715776570),(742,990912328437547147),(743,3186983),(746,3350823),(747,3186987),(751,1026937277300465809),(753,3481903),(755,26599578134329822517215302),(756,3186995),(758,11326598117525976858630),(760,2892087),(761,843872),(764,3547447),(766,3383611),(767,11695686131284848214050),(768,1130563),(774,3547457),(775,16926990841650492131713038),(777,1837531327244222522),(778,14564360391),(779,3187015),(780,12215115830),(781,15052993570294320398402),(782,3252579),(784,3318087),(786,3187019),(787,133605495554226),(788,127008761258150),(789,3252585),(790,36574286156395326617550880),(792,3481935),(793,3514703),(796,3187027),(798,454634856505781752285016908601761049657410),(799,846779545021571226),(801,931039112868091513011654033446),(806,10604331038),(808,8560329705972183711912),(811,819708463931842614),(812,10847144907794660253719),(814,15436169318),(815,16241475698),(816,1130608),(819,8707921672962785788108),(820,36574286084320138514137113),(821,1589806406348177440),(824,119859251167286),(825,10470113308),(826,127558852329543),(827,1058448728716075162),(828,269902968788123804504984715298),(829,8929260061856581927062),(830,15704604778),(833,1508759207657734176),(834,1441253589946597408),(837,3383667),(842,122408203798455938494070850),(844,29319845686895725909377038),(845,1062978718233125003),(849,1026919683100868776),(850,11806208973589243494429),(851,1053937981860438171),(852,65893393987040003142959260),(853,8633918497494601515146),(854,1445717610041311280),(855,1504311682318065678),(859,34156139261156903793066016),(860,121508585619610),(878,1130520),(879,7895593817100469534752),(897,8966144560947828834443),(915,102260554784826),(916,9261752407),(932,827009236169709322316370542671),(933,96718234826095207838384153),(935,12214943798),(937,12483379258),(939,1130560),(941,86441553801710807428620317),(943,13825556558),(945,963869287847886934),(947,14630862938),(949,1130592),(951,1876106),(952,12322780866295170981919),(954,24181431311140196295327758),(956,23879015370781403396653070),(958,1058449279075696779),(960,1130616),(962,819708462119526429),(965,1094503917571096746),(968,8539496118570289373311757392994342),(969,927841585306673206),(970,931000429492393648415188647990),(971,1058448728715903115),(972,128657491673142),(1080,1094495120471548102),(1081,1067474620272427162),(1082,66526963769408),(1083,95667176218673),(1084,111526358554691710335696904),(1085,12322934001327489499206),(1086,196819561537603),(1087,66527970205753),(1088,196819561537571),(1089,125359158403281),(1090,113813011112078),(1091,4464548965583463874585),(1092,111227595520068409375907920),(1093,986402131606118542),(1094,3383655),(1095,2941249),(1096,1445712111812001830),(1097,3383583),(1098,2629919),(1099,1445673074652561430),(1100,26599578080260235488075790),(1101,29319698112943135964528654),(1102,126451421356128),(1103,15435874393),(1104,8486047271590759768153),(1105,1445681871819456550),(1106,19647258394216945615585302),(1107,1094495670428688586),(1108,917593),(1109,1058466873409683663),(1110,932353985255563403),(1111,2941215),(1112,1292568830941724704),(1113,103366643826715),(1114,2892063),(1115,3449209),(1116,36574286196933771651383344),(1118,87421510336545),(1119,986403780672577675),(1120,837722313356206107),(1121,1058448728514674830),(1122,963836846482661433),(1123,1094503917638443206),(1124,3383599),(1125,3088671),(1126,299615645646426784365235789894),(1127,1544752266454679566),(1128,1697910392007360544),(1129,299615645461932312132019552281),(1130,36574286124865180886564896),(1131,1589788262728384526),(1132,12986944725439260139551),(1133,14362288217),(1134,13872496542763753201752),(1135,14631256184),(1136,11437373169657520209951),(1137,222109201236019),(1138,119859250970654),(1139,708168201471936029885886365727),(1140,932345188155777078),(1141,8412692695292820635790),(1142,1035907085978312785),(1143,711647912471961630),(1144,3481959),(1145,11142297321521979711530),(1146,8486326530506415726742),(1147,8523422700980246069390),(1148,990912328437907595),(1149,8671005662967865237643),(1150,1040440377856114857),(1151,129207784661197),(1152,34156139261147557071765518),(1153,729175),(1154,102815746203675),(1155,1094478076094898346),(1156,1067478470241165512),(1157,702623118883528763),(1158,14631256176),(1159,114363101405199),(1160,126458467762235),(1161,14630649915),(1162,14630518843),(1163,10604380193),(1164,53330609184785),(1165,1020099166546597742856454406176),(1166,12987016787981636935697),(1167,1466506),(1168,8043712770668483002454),(1169,968374535870169230),(1170,11437526296992653131814),(1171,13577348635934796931113),(1172,8634058129426230091926),(1173,3023207),(1174,247614002861602096447494873094),(1175,4549852974632841008196334088126635859291684896),(1176,1062978716488294539),(1177,1364608281359892494),(1178,10551974489564368805902),(1180,1445673074652528654),(1181,19647258394216945615552526),(1182,102816283861146),(1183,14362427478),(1184,1445681871819456526),(1185,3514721),(1186,2892097),(1187,29319845686888028321480733),(1188,24181431311148993462222862),(1189,1292586425543950368),(1190,86322065391674),(1191,2028448957264014187371642338213922),(1192,1040449725382910154),(1193,120410416455834),(1194,981872139538481230),(1195,1445681871819423758),(1196,3383607),(1197,36574286084320138514333728),(1198,2629943),(1199,19647073926779507122053142),(1200,1292563332980850710),(1201,1292563883072208918),(1202,3449175),(1203,2810143),(1204,26599578080272879938953242),(1205,3383639),(1206,8634058125577939419334),(1207,2547999),(1208,1891538234929102862),(1209,117659958689849),(1210,1040432131183337622),(1211,125359158419656),(1212,117659958714422),(1213,2892119),(1215,14315123807345938333762),(1216,788217906391629963),(1217,986391685037899915),(1218,133606032556210),(1219,16309330098),(1220,103366643826827),(1221,29319845722916825407553568),(1222,986391133402873998),(1223,11806425149670160719904),(1224,87420771614784),(1225,12282151050),(1226,102815008776282),(1227,1058448728581857446),(1228,788217356300238987),(1229,842269348257251467),(1230,1062978718233223343),(1231,932341340804694166),(1232,1094504467595583658),(1233,19647258394225192422604814),(1234,3383631),(1235,34155733468823776722681870),(1236,846779546229530781),(1237,2744607),(1238,2941271),(1239,15705260218),(1240,8523422681736645271719),(1241,990912328639307915),(1242,1044962120432017583),(1243,1040432130981970062),(1244,8486340029205837258813),(1245,8929061886975671803965),(1246,842269348726947979),(1247,13208413754460270542886),(1248,19647110820264355939139598),(1249,16309330130),(1250,842269899086741643),(1251,1693471115756503096),(1252,14508844000472858901004302),(1253,3481969),(1254,122407096840658888262115334),(1255,29319808829428677921341469),(1256,1040455770481959054),(1257,6494024117452704669832),(1258,8634062630277010899082),(1259,8486484158686758821927),(1260,8412701704141611303112),(1261,103366643761203),(1262,1544801199621603384),(1263,113808983597127),(1264,102816753819802),(1265,963823652343128097),(1266,1400645325454360590),(1267,2028448957264014187361744988487686),(1268,2028404384168011861222355525255174),(1270,13872496542212319518776),(1271,13872496542762679066649),(1272,1855518784631472160),(1273,19647258394225192691040270),(1274,1441255788969918496),(1275,35737953558552),(1276,4362543159),(1277,122105197422654854925770786),(1278,990912328639144095),(1279,851283146058317978),(1280,711635265403674654),(1281,13872496542762075086873),(1282,1062978719844098255),(1283,87421509361679),(1284,13208332681418425950255),(1285,129207784136843),(1286,1058466322848465038),(1287,129207784038539),(1288,11843354666614263267366),(1289,299601136617913825975664427040),(1290,11806461178466844147744),(1291,13577312602189237444625),(1292,13872496541113814548536),(1293,1058448728581857422),(1294,52780920479775),(1295,1026941125658230984),(1296,279794095952431733781381193750),(1297,19647258430258388293386262),(1299,96218677321870),(1300,11806208974138932191257),(1301,15680241428789941633041),(1302,1058466323049865370),(1303,1693481561116835896),(1304,96720965453179301778620448),(1305,95667175825457),(1306,79169199677487),(1307,3023191),(1308,35188197744665),(1309,1035946125889749142),(1310,1094495120404332698),(1311,3449191),(1312,1040449725315760270),(1313,114363102093451),(1314,8412710711340798935190),(1315,8412710711340798976150),(1316,118211594494102),(1317,120410617782426),(1318,1515693),(1319,13872496542762007986201),(1320,3023159),(1321,1693488158186733624),(1322,102816485294234),(1323,126456253759655),(1324,1035928531555958934),(1325,1053937981860438159),(1326,720663361889640587),(1327,927794302950825999),(1328,1094477526070509718),(1329,1094477526070542490),(1330,1035858154019414040),(1331,12987016787981636993041),(1332,3023201),(1333,129207314784410),(1334,299615645461891771489036132384),(1335,1058466322915647686),(1336,12986944727638752886809),(1337,14462706746241732370438),(1338,118211660873787),(1339,26599578134303431016529942),(1340,8966113030801762697370),(1341,29319845722898681519357974),(1342,120410080534685),(1343,10551929440923711389721),(1344,1094498968359362743),(1345,127007620407462),(1346,8634067138824709456076),(1347,16926990841650492131688462),(1348,986391685037965471),(1349,29319698144468883111936022),(1350,8929070911221921120426),(1351,3579060207452397232153),(1352,819754099772031030),(1353,29319698112917294823981078),(1354,29319698112917294823981070),(1355,1040449725517127830),(1356,127000640020519),(1357,120409073991837),(1358,117659958239255),(1359,129207784562893),(1360,10551785325185745502233),(1361,1099011914909311159),(1362,986376289995956366),(1363,1058449279075868826),(1364,29319698112943136233275424),(1365,102815746965565),(1366,1292563883072307222),(1367,1090000317876617386),(1368,26599578134303431016497166),(1369,13577312604388730871887),(1370,1058466323519676623),(1371,8966176068551893532811),(1372,12987052816778052313120),(1373,126455716888743),(1374,29319845722928921511723030),(1375,130306826453197),(1376,118761685827607),(1377,8412701699742960402574),(1378,932356186829086859),(1379,120410079993883),(1380,1035927981598785678),(1381,8671005642625087815819),(1382,12214255646),(1383,120407731724443),(1384,8486475169637500305608),(1385,34156139369260888311283782),(1386,12654903332112488210463),(1387,87971601793047),(1388,932356186828955787),(1389,8670987639222433071242),(1390,1094478076094898330),(1391,1753177),(1392,13577312604388260962352),(1393,103916332564659),(1394,1661876646850478150),(1395,2292179711696996176202508521848911),(1396,10551929453568162258970),(1397,133604757094517),(1398,289712427268365160154757873716),(1399,13208413754460270772294),(1400,824256049930616982),(1401,1044962122311000233),(1402,1044962122311065769),(1403,120960976576587),(1404,34155991687204313848217632),(1405,846779545021571229),(1406,1044962122311327951),(1407,963883576465236046),(1408,932341891634348177),(1409,1589819052812550214),(1410,827042477460455760500823244872),(1412,127558852821031),(1414,2744641),(1415,11806461196059701379097),(1416,71032730812578761746538634),(1417,1094504467595583690),(1418,8670996651920655474888),(1419,1040428282691272873),(1420,133605831139541),(1421,133605830860978),(1422,824246153117778006),(1423,846853145309220565352855535686),(1424,1067481768373346442),(1425,1058466873409224843),(1426,1058466873409249419),(1427,1661881594719895584),(1428,8966104026352293486731),(1429,846849518089030855946956030024),(1430,1058466873409495179),(1431,1058470171206344843),(1432,1062970472500002995),(1433,34156139369260888915304480),(1434,995415378108162204),(1435,123616834470152191827386402),(1436,10551929453568162258958),(1437,11437373169657520111647),(1438,12987052816778589241376),(1439,1040456873416532166),(1440,10551947455322220896270),(1441,2089335797133173826439968242941962),(1442,5829873742162616893457),(1443,1026941125658214554),(1444,8966144560948835467414),(1445,1661885444017373222),(1446,571996609764109550677930729494),(1447,56524034363538295227605134),(1448,1094498968359354550),(1449,8633913992245169840270),(1450,1094498968963571890),(1451,16616688737389691836617105506075492358),(1452,8929066404873044705419),(1453,1040432681274695830),(1454,11745214602),(1455,981838051121045537),(1456,52780920479773),(1457,52780920610863),(1458,1040450824424702118),(1459,1040455773166624934),(1460,8523422700980582056135),(1461,8523413693780991590574),(1462,1058470171944542378),(1463,8338914723445974581354),(1464,130307833036971),(1465,279794095952418218034696757270),(1467,125908511481958),(1468,1044962121573064870),(1469,1445686270402904102),(1470,1040450275608436886),(1471,57124143269719434202447886),(1472,73148092724470733335642251),(1473,73148092724473482114711691),(1474,101167352037514),(1475,1035927976296177703),(1476,8966144560948097646746),(1477,87421510402063),(1478,74051170959814380025741344),(1479,129207784546474),(1480,133605830877365),(1481,12322888959833724805134),(1482,13577312602188029493265),(1483,12617969311018801094687),(1484,73450914556265487358607560),(1485,837756402579406875),(1486,160949132097932079029763121166),(1487,26296202859679909463449614),(1488,12322934001327489499150),(1489,927803650880184367),(1490,927828388952268815),(1491,1089970077414260850),(1492,837768498281513018),(1493,986391134678106271),(1494,96768768688283),(1495,846779545692659851),(1496,846779546095444138),(1497,810742502202261534),(1498,102816082649152),(1499,98967590600768),(1500,96217938911296),(1501,36574286124867380446691360),(1502,102815008776256),(1503,1040455773099507878),(1504,1094503917571063974),(1505,1035945567341568064),(1506,1094503917638443174),(1507,102816753819818),(1508,101716571013289),(1509,1860043827621675046),(1510,8929066404873380405418),(1511,23878056036510077672480790),(1512,129207784300717),(1513,842269349196808334),(1514,833262149740863630),(1515,113256207884305),(1516,85768417255452),(1517,119853277724761),(1518,837755298839748666),(1519,1860030631871332366),(1520,12550791339),(1521,118209782210698),(1522,968374535870095503),(1523,986391685037899935),(1524,846779544618786955),(1525,102816485359786),(1526,8929066404873380380826),(1527,7600878270131204579382),(1529,102815746965642),(1530,1058470170803527855),(1531,1040457423172321486),(1532,1058456975657263213),(1533,972895731106365598),(1535,129758144512139),(1536,711635268088307742),(1537,12987016787981905813536),(1538,13577348635934797389872),(1539,111225640025577860217970735),(1540,133055537987614),(1541,711622071800832030),(1542,711654509541335070),(1543,1094503917571219657),(1544,3367548648892260790728930442054176270729756678),(1545,96768768655499),(1546,711616573571579927),(1548,968376736504078478),(1549,842269899086880907),(1550,279805582297415733729370046486),(1551,102816351117483),(1552,103366643802266),(1553,7600878243190485016591),(1554,8670996655768945770638),(1555,10847005300604660940839),(1556,96768768565387),(1557,127008760987814),(1558,6442721311),(1559,2028374673607142817089751238328326),(1560,12349530250),(1561,927820695659610193),(1562,1053968764226060393),(1563,98967590600824),(1564,8671005660219421343883),(1565,8634098664021563957402),(1566,1058449279075877039),(1567,36573843403009611417452576),(1568,927828395059970191),(1569,711635267551420446),(1570,124806650757288),(1571,8412557571359201657000),(1572,1026919682631073959),(1573,65893947393870761792094364),(1574,13872496542763753201720),(1575,1099011914909573335),(1576,123615100178952994481725446),(1577,990912328102273181),(1578,1058466323049701515),(1579,8929246549407895470222),(1581,18777373889419200718953653516160606242),(1582,8523220017004298854539),(1583,12618036865013211848726),(1584,8670987630975357599883),(1585,127008761110703),(1586,1040432681274720431),(1587,114363102224523),(1588,69823878640316744065187990),(1589,8523413693231168676009),(1590,7600770183740147687454),(1591,8523364137141049614495),(1592,8375664084311025746090),(1593,96721961320616719938879520),(1594,102816485359770),(1595,1094495120404078731),(1596,1053941280395296874),(1597,927840490828922958),(1598,8486430115490425069607),(1599,981870484633411611),(1600,12987597757831394820128),(1601,15704998003),(1602,1035883993079472151),(1603,98967590600800),(1604,79171347030045),(1605,8485749997727039873047),(1606,12987052816778924785689),(1607,1035926881885814886),(1608,1035927977906790439),(1609,1094503916765896843),(1610,129207314825355),(1611,19647110815760756311769105),(1612,129207314276491),(1613,3055923),(1614,95667175694383),(1615,1099011913835569335),(1616,55501881419451628801568643782382534728),(1617,111229071156004367213707311),(1619,96721961320622768662257724),(1621,112736502093620529255030818),(1622,34348856761223592858333197618753032431353007980576),(1623,792346309573511938610876055600),(1624,8966135550998922051641),(1626,7896017208799139078230),(1627,1058470171944239243),(1630,747804643539490373091471999016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538730,get4 s2538730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc2ae8405104d 0x75c13f83151032 0x2a7c03481870652 0x201436284cb0992) (w 0xec41dd83c51042 0x145c28c84d309aa 0x256440f8823081e 0xbf430489cb0c06)) (q (w 0x111a207c81b13c6 0xf1440286c5196a 0x13dc13f44478776 0x132c0c381991362) (w 0x146c26984d51042 0x1f0c41383d1088e 0x272c20785630ab6 0xbf4301860912b2))) (q (q (w 0x20a44b9881b13c6 0x1f6c40f84f30f52 0x146c25d8820881f 0x61c1dd887b07da) (w 0xd641b68205100a 0x232427f84fd038e 0x66c3b14447934a 0x14ec410824f07da)) (q (w 0x141428685691946 0x157c40c8827088e 0x13c6414881b0aca 0x2a8c540854907cd) (w 0x20642ae882709e7 0x13c43e1881b088e 0x1240eb44478f1a 0x61c40c820909ef)))) (q (q (q (w 0x209c1f688050aba 0x2a8c41083b10776 0x14142b48ca30a32 0x272c27887c3088e) (w 0x1e344f182fb0c12 0xfb646488291036 0x61c0c68c2b1041 0x71c0f0820502f2)) (q (w 0x7863c684ff17fe 0x208426584d3138d 0x71c1028187031a 0x1776464882909fe) (w 0xeec4028b2f127d 0x177428285190762 0x181c30488b71396 0x1ea44b982f70bbb))) (q (q (w 0x1e3440d87db07da 0x48439a43ed881e 0x183446280a28bdf 0x278c41484f10d12) (w 0x183412044f19036 0x20a440d84470d12 0x2064596893e8483 0x15a455188270aba)) (q (w 0x13c43e182410ade 0x18a418a42418f1a 0x6341f18821088f 0x209c4928539030e) (w 0xae428585691032 0x1f0c0f085650abe 0x786414878d103e 0x25cc0f085dd195d))))) (q (q (q (q (w 0x25641f682410f52 0x103c3c687db1192 0x159440c41e19036 0xfb64f18c728483) (w 0x78430188291036 0x29820f0c8230fb6 0x8140908187014a 0x125c06881c70e6a)) (q (w 0xf8c2b682d1059e 0x20645518a8104a6 0x156c2b087c3104e 0x125e46488930ac6) (w 0x13c62c285cf1979 0x206c3c689e3092d 0x222c1f18314892f 0xf1440285390d8a))) (q (q (w 0x154c28d887b0a82 0x18a426884d3062e 0x81c0c380490996 0x207c27684ef040a) (w 0x158440c855b104e 0x24fc52187028bbb 0xeec26488050652 0x164c28c84d30762)) (q (w 0x20a43c6881f0bba 0x156c41385611032 0x18244e58607116e 0x206c2b187c3195e) (w 0x13540c684be8b27 0x25cc2c985dd9042 0x269444684970f52 0x1e343ed80251192)))) (q (q (q (w 0x125e0f08829081e 0x1f0c658855b104d 0x206c4f180a30ac6 0x1e340f084970c06) (w 0x5aa0f0c7db081e 0x125e461840f80de 0xec41dd8a6f1009 0xaa416e8c2e8b27)) (q (w 0x183417e82fb054e 0x6c2c9851b0d12 0x135457784bf062e 0x2064413849f1042) (w 0x1d8440e85650abe 0xb3a308c9e3004a 0x15c428681bf188e 0xd6418b899d136a))) (q (q (w 0x20141dd8ba10742 0x26dc24b82150092 0x76c40d881f033a 0x61c6388574892f) (w 0x135448384bf05d6 0x76c24b88210946 0x206c41486110f86 0x22344d2802504fa)) (q (w 0x1b1224bc78d1046 0xec41e283ad00d2 0x1b1403481d68c23 0xec41dd83c5100a) (w 0x146c26a88208c97 0x2064413864b093e 0x3282331c5650abe 0x267430b835906da)))))) (q (q (q (q (q (w 0x11cc26d850512fe 0x146c28c849108ea 0x20642cf864b0e22 0x209c251855d0972) (w 0x198c3e1881d0fe2 0x24b2331c81b1052 0x10fc1e0888b8776 0x155c28d801b07ee)) (q (w 0x135457784bf0aa6 0x250c331849f1042 0x182430588b71396 0x25cc4f182fd0c0e) (w 0x1e3424b881b1052 0x7843ed8025103a 0x125e411888d134a 0x1b140eb806302d5))) (q (q (w 0xec41dd83c5100a 0x177624f85dc8cc7 0x1b7a45dc1df1305 0x209c2ae88190cc6) (w 0x231640d89e31046 0x159440c85930dbd 0x164e18b881b13c6 0x15d414c8adf14d9)) (q (w 0x12fc0c385930f86 0x127c41084d515de 0x223401289e3118a 0x164e414881b1046) (w 0x12442348b2d02d5 0x198c4f188191046 0x2064657860b1286 0x209c2af855d0f86)))) (q (q (q (w 0x25cc2ee881b1046 0x125c41485930f52 0x22340f087db004a 0x7640b544979046) (w 0x6742ba8a4d18e2 0x164e0f084a10936 0x177640d89e30dbd 0x131c10480490759)) (q (w 0x3dc2f74663830e 0x18c44245ef81a2 0x1aac4a98b8906de 0x198c53080a50bde) (w 0xeec1e288050d8a 0x164c3c685dd0762 0x2324449881f04a6 0x78427484a10936))) (q (q (w 0x1f0c4f185611032 0x206c3ed84970ac6 0x103c4de816a8b27 0x131c47c816a881f) (w 0x185c5828805081e 0x136c21e846912fe 0x124c248850709da 0x20743f885190a36)) (q (w 0x1f0c27484a10972 0x17762b088190ac6 0x201430884c7081d 0x13a425085dd0776) (w 0x158c3e188291036 0x5ac07c8702881f 0x133c58288050652 0x8144bf81870c2e))))) (q (q (q (q (w 0x13bc26984db087a 0x146c249850709da 0x207c40e87f10a32 0x13a425084b90936) (w 0x158c3e188291036 0x103c3c685611032 0xdbc0318ac2881f 0x2014362816b01f2)) (q (w 0x250c20783bb078a 0xbf4304860b1396 0x20644f1859312e6 0x206c2b185610f86) (w 0x269446487db103e 0x1f6a0f0c1e1092e 0x206c0f0860307da 0x19409541e19052))) (q (q (w 0x2bbc61384be87db 0x2c04402440f89aa 0x2bbc25f831b030e 0x64a18dc4d5004a) (w 0x16da24bc5850b9e 0x77410c4507870a 0x24fc2dbca0f0b27 0x1f6c115878d1046)) (q (w 0x141a2eec1e1043e 0x175449745ef887a 0x272c4a1840f0aae 0x1824305888d116e) (w 0x175626a86030c0e 0x161444685cf081d 0xbe465682db0d2e 0x8d411582310baa)))) (q (q (q (w 0x24bc24945d589aa 0x19b444689430cfe 0x2cdc2c285cf081e 0x8ac11885d5054e) (w 0x17bc248440f846a 0x250c18d85570a2a 0x182c44688b71396 0x1fc430186070c12)) (q (w 0x209a2eac4d5103a 0x184624f85ef8abe 0x1754120c64b0481 0x8dc3628231043e) (w 0x8ac3c689e31052 0x184441087db03c2 0x192e411881b0bba 0x124c00d83bb0641))) (q (q (w 0x24bc57784bf0636 0x22344e589430c46 0x1a5c34e869f166e 0x192c17c8cad05b6) (w 0x943b0881d0fe2 0x278c11b86c5043e 0x1f6c0f0822b0f1a 0x20842af882909aa)) (q (w 0x208c40d85dd0c22 0xa84120840e8037 0x1844410855f0036 0x1d8440e87f10bba) (w 0x278c4148823004a 0x784115878d1036 0x1754653401b8fb6 0x65c1dd882112e6))))))) (q (q (q (q (q (q (w 0x1a43b188050332 0x86416c82eb05ce 0x1f0c0ed8bb1042a 0x20a440d89e30036) (w 0x8ac3c68231043e 0x1f6c0f082370d8a 0x271200dc5631046 0x1f0c49f802580c2)) (q (w 0x8ac3c6821f0036 0x1f6c0f082370d8a 0x78603782188037 0x188c192424183ba) (w 0xc861ac8ba08637 0x2972207c37311f5 0xdbc0b245d581ce 0x6e00d88248bbb))) (q (q (w 0x14021b2c3650a01 0x10141f3461186d2 0x61c142464b8a7e 0x224c3278c028cc7) (w 0x1b160c382128d3b 0x316a36fc0b90afd 0x173c2c247618782 0x1ea62b188228f1b)) (q (w 0x138a40dc3bb11a5 0x138e25f84c30676 0x123236fc0b30dbd 0x1a3c2a3448d887e) (w 0x15c0288588903b 0x7260e48204903f 0x111e24f8549088d 0x2efa462c559040d)))) (q (q (q (w 0xdc56148f9893e 0x110a47dc503141e 0x1402221c5c90c8e 0x13aa323c1f703fe) (w 0x70c57a44eb833a 0x24be24f8b90925b 0x151a223c50b088d 0x24de2a9855707ee)) (q (w 0x24fe1388277051d 0xa524b9c19704b1 0x191a4bec187014a 0xa843834983806a) (w 0x17b62f6824a9363 0x124a4dac2291429 0x76405448d791ae 0x242d880e48153))) (q (q (w 0x4942ac820a8b63 0x3942d9863a8ab3 0x1072072c09507ba 0xfa2d9c2ff0606) (w 0x61c10189c58436 0x17b24e3c21f0092 0xbf22f6c1610126 0x27ae14e89e38466)) (q (w 0x289605e8aad15d1 0x29da172c5ff05c9 0x1bc51345ff889a 0x2ab6025893a953f) (w 0x230a57ac31d1411 0x8a45564b01830e 0x1b0c1dd86d0955b 0x36453d4b0797ae))))) (q (q (q (q (w 0x2c2e2f8828094f7 0x2dd614f80b11445 0x2f5e0e682390431 0x1b825f8cc230e55) (w 0x1b92132c9f904ca 0x19d251cc9f91472 0x1d942d84675830e 0x104454e8c1497fb)) (q (w 0x305e02e8124982b 0xd92611c00b02cd 0x2c07e43658a16 0x15742b08866984f) (w 0x2c5658a84fc985f 0x5c25e5cbcb0c9d 0xbec15482a705c6 0x17b262cc22b0146))) (q (q (w 0x11bc53d4c5b84c2 0x31ce4e1885694f7 0x2052650c5611081 0x2042651c8110ab6) (w 0x2c82652c8070ac2 0x21aa27cc03b09f2 0x8ac5704b218ab6 0x329e1b9850095c3)) (q (w 0x21a2654c55b109d 0x2aca656c86f0ab6 0x2e92534cc0314d2 0xe946014caf8456) (w 0x11a408d43a58776 0x32ce01880fc9963 0x32d638f80d91069 0x300c65cc9450145)))) (q (q (q (w 0x1a8c61182d69977 0x27ee1af89fa997b 0x32fe23a84730c35 0x33063f985610ff9) (w 0xbe430d82e10b1d 0x33162c68cbe9987 0xaba663c0970951 0x82417082e30356)) (q (w 0x179430582fb05fa 0x9660cd8258855f 0x1542664c3b111b1 0x16722a8c4af0956) (w 0xa6414a459b8b36 0x167610482fd030e 0x332e40c80bd0f55 0x16122ffc4530bfd))) (q (q (w 0x17fc2474ccd85c6 0x156c41b445588aa 0x31d22ffcc2f1066 0x1d7a667c00b188e) (w 0x38c3d04cd181f2 0x335612f85ec99a7 0x1d124f2c9e50509 0xedc2464cd78ab6)) (q (w 0x26944b58090891b 0xa8421a85568123 0x21942b0883499b3 0x26c64d8872299b7) (w 0x33763d382a1102d 0x337e54882a1186d 0x2ea2670c00b0ce5 0x1982177c2f105de)))))) (q (q (q (q (q (w 0x53438742f18016 0x21443ff894e99c7 0x6e40d0494f8eee 0xc542858b148343) (w 0xf4e1e989e6962b 0x1ef2672c46f0e15 0x7dc6114ce78abe 0x1ccc5c9873e99d3)) (q (w 0x2ea42b18c7899d7 0x1f4c2b1886699db 0x156c4114cef9906 0x158c4084cf1904e) (w 0x31344344cf38f82 0x1f5267ac85d10ca 0x33de3e687d1189a 0x33e6237894b1681))) (q (q (w 0x33ee3ea856310d1 0x33f63a085630e59 0x33fe09c81410d65 0x340643485611071) (w 0x2174681c5611061 0x48c67587349a0b 0x196c327858b134a 0x1e842b187b499d7)) (q (w 0x33fc5a286b49a0f 0x1f0402e872c968b 0x34262af874499ff 0x24060e385051201) (w 0x1fa209ac1350e29 0x1f4a685c6f902a6 0x1b92686c55d0aca 0x20da687c143027a)))) (q (q (q (w 0x343668687c50abe 0x1b8a605c1431815 0x1bea688c6ed0aca 0x1152689c6ed0aba) (w 0x1d9a22ac0af086e 0x4e436b4d158016 0xbc2606cc0d027a 0xc7442f42f190a6)) (q (w 0x1ba422088169a2f 0x335e66b87409a33 0x1f5268ac82f1a29 0x158423b4d1b8882) (w 0x347e58384929a3b 0x322436b81510d65 0x348626a87e49913 0x22a268dcd1b0dc5))) (q (q (w 0x123c2488d190776 0x349607482d29a47 0x1f4256dc36d15b5 0x2262693c8650ac6) (w 0x2172694c05d063a 0x348a695c7cd0ac6 0x3442348121116a 0x10aa45ac46708c2)) (q (w 0x2cfc2144d2d898e 0x2a5c1968b770a6e 0x1744d34d2f8972 0xfac2ee8950934f) (w 0x2bf459f840706a6 0x30ac25c832d16ee 0x9660bd825886a7 0x1741f5c3bb11ad))))) (q (q (q (q (w 0x132625984c8880f 0x177632783bd17bd 0x140a46bc32d0851 0x1ea43e14b7783be) (w 0x1c6c53d88308f53 0x1f042b2880697bf 0x34ce53a87d09a63 0x185621386150855)) (q (w 0x1f12475c32d11d5 0x149c3274bdd97ba 0x1f12293c3bb0926 0x135450b4d3581b2) (w 0x34de1168488942f 0x21ac69cc55d1069 0x66c0df84ca9a77 0x34fe0b385029a7b))) (q (q (w 0x3382499c933040d 0xdbc6184ce18e32 0x350e2b28bda9a83 0x4b26a2c06d08fd) (w 0x2d22096cbe5017e 0x270e1f280f51386 0xd3264ec2011939 0x9f460a434d8966)) (q (w 0xbbe17682ee982b 0x45a2eac1570ba9 0x12ac2704117849a 0x141e256850689c3) (w 0x2ff2223c4b7088d 0x4fc5564bfd8fe6 0x325e09f8c96955b 0x29ea6a3c49f0a71)))) (q (q (q (w 0x4e467c4a7b8272 0x33e601a8b808273 0x1af411684d50911 0x8b63e887cd0faa) (w 0x20fa244cd4108c9 0x31b439f4d498be6 0x352e2af86bc98db 0x1b8a6a6c8ab1029)) (q (w 0x354637d8d4f8abe 0x354e37b85630dc5 0x355635e85650d8d 0x1f0a6abc5d50ed5) (w 0x6d46244d598e4e 0x35761df8b929ab7 0x1bda2d9c5b30fe1 0x265a6afc8230876))) (q (q (w 0x6746154997832e 0xd3e1a787c29ac3 0x2d1436481350e71 0x1f5461f87c6826b) (w 0x2b0618b8ac08f87 0x2d1622083c50d61 0xd4a4b9c17b12e5 0x6ee57e8b670376)) (q (w 0x1f32099c1330df9 0x10d464343539222 0x1cb2488c763186e 0x157c5d34afd9a12) (w 0x157c4224ba99752 0x1245064c3f8f8e 0x34262af87d0990f 0x10d44214d6390d6)))))))) (q (q (q (q (q (q (q (w 0x1f526b2c86d104a 0x35a64378d678abe 0x35a421a85ef069d 0x30743e045ef987e) (w 0x30744204d6b8f8e 0x30766b585631022 0x356467d85631abd 0x35b62b188409ad7)) (q (w 0x26240b34d6f8f8e 0x299e0a08a669ae3 0x308a6b9c31715dd 0xdcc45a4d75839a) (w 0xdcc51e48b587ca 0x24c628289309aef 0x29b22c9c0610b25 0x35ee36e8d798556))) (q (q (w 0x35f632e87570cc2 0x35fe6878c0b0e5d 0x82a0a8c1510d7d 0x155a657c205195e) (w 0x183445b80a31a42 0x3606249865b0ca6 0x360e5dc81550019 0x2ef46c2c1530db9)) (q (w 0x360c0958d8781e6 0x1b8a6c1cd7f0262 0x29826c4c7bd02a6 0x30e247ac25311ea) (w 0x17543304d8b80c6 0x192c2bc84649b1b 0x128401d8aa30c97 0x363e55b82d105ae)))) (q (q (q (w 0x364616982eb199d 0xb5a039c46f00e5 0x2a43ab4bb5976a 0x2f542ba4d9385da) (w 0x3e40188c27032e 0x241c16b82e705d6 0x1f9a5eac25303b2 0x2e041b98d958ab6)) (q (w 0x1f6c3f580730fba 0x363e1298d8e9b2f 0x1d5c2ea870b1b2e 0x36660528bbd017e) (w 0xea26cdc1df1b29 0x119421189770796 0x2cb21e5c36f08ce 0x156c26287e708d2))) (q (q (w 0x1316397803f0fb2 0x13141e5c0630795 0x1f72262c0a50fc6 0x1afc2628d9d8aba) (w 0x131601f84d51a6e 0x1f9c63b85610fb9 0x1fac1298ab705ae 0x29ec3ee44c5898a)) (q (w 0x131407680f90e16 0x1b9422087570186 0x1afc6cc872f014a 0x11043f284d51a6e) (w 0x1402262c03f0dca 0x2cb41b9887390e6 0x156c3ee87e71b36 0x1d5c47a87eb0aba))))) (q (q (q (q (w 0x3e46ce4d99898a 0x23d43f587571b32 0xbb431f44c5898a 0x51c6bf870b177a) (w 0x131637284c50262 0x74e6c881d3199d 0x29b469b82ab0d61 0xaac6c04ccf89aa)) (q (w 0x364666786f511da 0x1cc3748b830dd9 0x1b5c37586fb0a4e 0x149e26a8a6d0556) (w 0xeec5c0836f101d 0xaac0398d811062 0x1bd443088210e36 0x36442ea8d8f0a4e))) (q (q (w 0x3642039c0a5017e 0xfc039812f00be 0xaac64b4073898a 0x333c37a86cd0e7e) (w 0x1b3644981248a4f 0x8ac1dd805d1236 0x94c49e86d68dd7 0xf2c3768d1314f6)) (q (w 0x1bcc36c86eb0dd2 0x2e0e0528a6d0556 0xbb402280991961 0x250c5ef80cd091e) (w 0x181c30583cb0b56 0xaac37580a3101e 0x2e0c42586f50e7e 0x11605280c30a4e)))) (q (q (q (w 0x1bda04cc5050af9 0x2cb437b4b838ab6 0x8ac4c5855b08d2 0xb4c0ef8b829963) (w 0x1bec6898cb105b2 0x21725c1ca6d0556 0xeec407855b165e 0x21841558d810762)) (q (w 0x23d42518b830dea 0x131401f8073008a 0x1bb2022c03f1afa 0x1ce36c86d714f6) (w 0xaac5368bdf0e7d 0x1574430407380e6 0x344c1558a6d1062 0x3e403980a511ea))) (q (q (w 0x35f401f80f301da 0x116262803f008a 0x344c55b85610ded 0x1b32039c44117b6) (w 0x2d14358891b0096 0x1ca366c4410456 0x1bac68c86f30796 0x2b7c05f86d90d9a)) (q (w 0x27c2039c0a50882 0x344c483889305b2 0x34407c80370242 0x29405f86d900e6) (w 0x1ce56f84410456 0x17c019840b02b5 0xc52205c12f0252 0x246a4f8c32712a6)))))) (q (q (q (q (q (w 0xeec02e83a1134a 0x344c1ef89f11a32 0x1bcc115840b0db2 0x10a418b84270882) (w 0x344a205c42d15be 0x1cc47a840b01f2 0xfc02284410dba 0xbb457d4045898a)) (q (w 0x54c6bf86d700e7 0x13140228131029a 0x102e0e38b7e808b 0xd7a262c2d705a2) (w 0x237462c848f07f6 0xf0c45b86030c9e 0x2a4c2dd88930782 0x15744034b458242))) (q (q (w 0x32a442b4b7f902a 0x3cc07686fe9707 0x3166074867297bf 0xdcc654c55b10c9) (w 0x21ac2ae88351702 0x7c466d4cb19b1e 0x20d453d871f05da 0x9b408582e49b33)) (q (w 0x15540668b0f091e 0x22dc2d586030c9e 0x27042dd88930442 0xf2c409805d024a) (w 0x1d0c64b86d11b32 0xfc0528cb1017e 0x69c4288777056e 0x32c6155885303a6)))) (q (q (q (w 0x21926ccc1df1951 0x221c2ad8469165a 0x34e46cc82d305b2 0x1be465888f510d6) (w 0x32c602287e91152 0x1982451c8a305f5 0x29ea658c0451962 0x34ec47a80a51152)) (q (w 0x3e43a1871f106a 0x32c433080f301da 0x1160228d0b008a 0x1f641dd8bc31515) (w 0x17c2b187e71872 0x1ef426a8d370d7e 0x6c052803f0fca 0xaac6884a7b817e))) (q (q (w 0x273c38d4cb194da 0x8ac65887cd1062 0x34e615586fa939f 0x2c8a69dc55f10c1) (w 0x1b5c26b8d5308d2 0x8ac53682ab0dc6 0x11a45918d2a9b33 0x36643e6871b09ae)) (q (w 0x8ac6c885d5139e 0xfc05f8adf14f6 0x2e941f549cf808a 0x15943ee83cb0fb2) (w 0x13542208d370d7e 0x1f943de86e50e5e 0x346a1f5c0a50fc6 0x29ee1a98cb11a86))))) (q (q (q (q (w 0x1b641e586eb0dd1 0x149c53682ab0de6 0xf2c68c4cb1814a 0x1bcc36c86cd0dd6) (w 0x203a366c0a50882 0x212c39f83cb0dd6 0x29ec36685271962 0xfc4e780c307d6)) (q (w 0x1aca1e5c0a5008a 0x1194234848109ae 0xfae35e86c306de 0x11941e784691579) (w 0x15943ee452788ce 0x110468846cd8f7a 0x32e2425cccf0dd7 0x1bd424989cf8556))) (q (q (w 0xfc366884b113e 0x1f944dc82fa9097 0x195430689cb1112 0x119423484910cb6) (w 0x21dc583884b14fa 0x4bc02f806d006a 0x29ee53d803e9097 0x11fa55ecb270a35)) (q (w 0xeec698847f80c6 0x35544d78abd0762 0x2c9e26a822b1a6e 0xec41e2847f1aa9) (w 0x29ec3664cb1935e 0x35c6754a7b808a 0x1f64247870b0776 0x362c2348481174a)))) (q (q (q (w 0x1fac1b98b4908ca 0x1afc2b1855f0fce 0x32e639787e31a6e 0x2d24667c55f0fd5) (w 0x135465c84350036 0x32e63f187e50f7a 0x28f42478b030035 0x33bc1e78469062e)) (q (w 0x11fc23384650752 0x1c3a1d4c36f00c6 0x1194234848109ae 0x1f042b1881106e6) (w 0xec41dd83eb0752 0x13541158d37157a 0x109c1f2867a8753 0x10b421a801b07d7))) (q (q (w 0x262a1d4c03f0752 0x19ee23484811372 0xd641b789a7101d 0x2c0e115867b08ca) (w 0x6c21383e51a75 0x1cfc581842d086a 0x29ec65c83a90f9a 0x11401f83cb1096)) (q (w 0x35fc52e86b08753 0x1b921e5c15502a6 0x4c452e815182a2 0xea409883cb1afe) (w 0x1d9a1e5c7570753 0xfa425c7530aca 0x110436e4a7b9af6 0xea453dc65d14f6))))))) (q (q (q (q (q (q (w 0xea41e58d850796 0xeec23f87d88753 0x29c15643cb8762 0x170c091881f0bf6) (w 0x89c111858b02e2 0x2af4549865b04ce 0xf2c249862d1b02 0x1f843eb8d370d7e)) (q (w 0x21d43f284d50eaa 0x1f743f380f50e5e 0xfc13e85650ac6 0x88e3ab87bd01a2) (w 0x39c38581470dc9 0x1d5c1118d7f028f 0xd4c3758b268447 0x1b645a286d6844f))) (q (q (w 0xaac37886db0dce 0x1b3a133c0a514da 0x8b4361856303ae 0x2aec0d08082845b) (w 0x118429b82928107 0x204440a84690a06 0x1c3c2b1855f09ae 0x8b404183ab0f82)) (q (w 0xa641d883bb04ce 0x13545368d37157a 0xac01c822b01a2 0x89c07780f5006e) (w 0xfc02282230062 0x17440740838752 0xf944498c390246 0xbec23088610c06)))) (q (q (q (w 0x1cfc4dc867b0abe 0x34404187cd1a56 0x3bc07a80390456 0x1141118031044e) (w 0x287a041c3a9007e 0x354c45a83e5072a 0x29437986d91aa2 0x110400d83eb045b)) (q (w 0x3d4041842d086a 0x88c01f8039044e 0x264a041c0450752 0x157c32f4227963a) (w 0x20c53d42678ea6 0x20e02283a90446 0x1bfa149c0e70dad 0xa4e14988e501de))) (q (q (w 0x193442580eb0ce5 0x5340a181530526 0x1141d482230106 0x362c18e88128107) (w 0x135c4b58a35082a 0x1204247871f0c9e 0x6c6b283cf08d2 0xdcc51e846708ca)) (q (w 0x157c41a886510d6 0x1fa401f85650ac6 0x20c42f80450fa2 0x17461c88128447) (w 0x224c230812314ea 0xbec4c5860308d2 0x158c4328565106a 0xd246998a1e8527))))) (q (q (q (q (w 0x20d442981d71872 0x21ac2b188650aca 0x27ea156c7d10abe 0x236424783b308e6) (w 0x21443ff87770526 0x48c449864f05be 0x34cc51d429380ba 0x10b46b2822d0753)) (q (w 0x2c3c55c82a70526 0x224c301864f05f2 0xab4409805d0246 0x3bc3a1871f05be) (w 0xc42b2883501ea 0xfc11180d10072 0x11404187d10fd2 0x1d0a022c0830cc2))) (q (q (w 0x50c38f86d11b1a 0x1fa4022814d02aa 0x365c38540458106 0x149a041cd8f1b26) (w 0x1f743f3822386e6 0x20c3de85650ac6 0x4bc05289230fb6 0x7645a7408380d6)) (q (w 0xaac40d8d30845b 0x26bc1a98d111872 0xdbc60e8d2a8527 0x6c149852706e6) (w 0x29456f8083045a 0x114035812f1246 0x65c6308d948107 0x94c2518bb70fd6)))) (q (q (q (w 0x74a116c1d905ae 0x318427f8197096a 0x184358429383b2 0xbec10f82370426) (w 0x76416982d9161e 0x119401a821c8427 0x250c60184690767 0x2a7c65182130c16)) (q (w 0x2e0c2ff81d3032e 0x94c251822d0526 0xb4c16b82e705d6 0x15bc280421383b2) (w 0x8b61b9846503ba 0x15942b187dd0fce 0x32c469843cb8f7a 0x87c49843eb8776))) (q (q (w 0x19544e5851b0a2a 0xd4c26a83eb0926 0xdbc60e43eb935e 0x33f226bc52706e6) (w 0xe4460245fb845a 0x19940c88231097e 0xaa415385850ba2 0x155c2bf85830b1a)) (q (w 0x21f4440855111ba 0x194c44689cb116e 0x64626a864f0caa 0x11941b9836f19e5) (w 0x124c24783bb08d2 0x2ec05a81908723 0x135e1c8801f09ae 0x160e6a88c931aa5)))))) (q (q (q (q (q (w 0x155c15584d70036 0x22dc100827d09aa 0x34aa1c8c3910ca6 0xfac2fd8391045a) (w 0x77465b43918796 0x6c2c18d108797 0x84c1c884350882 0x203a041c0450106)) (q (w 0x84e1d883bb1486 0x17fa1c8c3e10a79 0x3b407c8bd5155e 0x135e01b803901e6) (w 0xf3c21a8ae70fb1 0x324c64a87db06ce 0x1f9c3f585010a0a 0x15942b1855f0fba))) (q (q (w 0xe43f184d70f7a 0x160e26a80370062 0x20bc2818aa3185d 0x3e426b84b1096e) (w 0xfaa26bc0370072 0x8e468f43eb8dd6 0x2ec05a8ced0322 0x33f46778c1d1722)) (q (w 0x646100827d0942 0x141424a8b4b0a2d 0x65c0c885010a06 0x8741b3821f030e) (w 0x64626a801b175a 0xec44df888d1235 0xe41d78a43062e 0xa3451d45fb8062)))) (q (q (q (w 0x128467783e516aa 0x140c64984a28c5b 0x87c0c385fb0c5a 0xc401c8bad043a) (w 0x135c2c183eb006e 0x6422fdc083008a 0x3d42fd801b086a 0xe400f858307d6)) (q (w 0x20c26b80370062 0x87c35b4191808a 0x3bc5d685051372 0x34ac1a982130a02) (w 0xdc26b81910fca 0x20e02280830072 0x13fa0c8c16705ad 0x247c0b3853b0ad2))) (q (q (w 0x158c2af867d0cbe 0xad2109c16b0ea6 0xfae618817302ee 0x15a63f3855b0fd5) (w 0x160e37b855b0df5 0x1f022fdc62708c5 0x33943ee462d8abe 0x20e04183ea8cf7)) (q (w 0x1bae3ec81430e65 0x1d5a379c48108c5 0x54c36b48759b0a 0x51c073887d829a) (w 0x84e4c08212828f 0x360c109814710e9 0x50c36641478262 0x20c0a38d7e8427))))) (q (q (q (q (w 0xa4c6544083808a 0xb5c12984a310d6 0x8b4432414783b2 0x1f442b28563106a) (w 0x20c0228661028e 0x8b626b8660828f 0xb7c17d831d1121 0x87c4098187092a)) (q (w 0x874281871f104a 0x3bc6498bad055a 0x217c01c8031006e 0x157c4358565106a) (w 0x19843e8856310ca 0x1fa40228147045a 0x1160418d0b0106 0x248a041c2730235))) (q (q (w 0x363c437411b80d6 0x51e2b2855d0faa 0x2e042ad837310d1 0x51c41c8d8f10de) (w 0x21dc1e28946845b 0x30e46c5806f0daa 0x164c3cf42938fda 0x87c11b822b0daa)) (q (w 0xa4c40b83bb128e 0x119423484810e46 0x8b43ea8cfb06e6 0x1e043f681471072) (w 0x21ba0a3c04510da 0x15942ae87d5156e 0x21a2116c8391a02 0x28f4437855b081e)))) (q (q (q (w 0x77c656429386de 0xab616882d304a6 0x21a41f2855b10dd 0x1e7a26bcb2d08c6) (w 0x8dc11586d5004a 0x196c30682fb043e 0xb6426b84691806 0x8b41498817055a)) (q (w 0x33ec6bb8d688527 0x51c3c0822d0526 0x51e02287ed10da 0x2eb2116c5710a01) (w 0x3cc3c04293843e 0xdc11682ce855b 0x21bc1298d010072 0x51c3c088390aba))) (q (q (w 0x3e43c044d7808a 0x135e0a3804509ae 0x1745c98633055d 0x223c17d42af8456) (w 0x12540c3821f0986 0x1e7c281821d0432 0xeec18e8a8f055e 0x9f44148c39102e)) (q (w 0xabe43188590efe 0x29140eb80a51169 0x287c230830b0692 0x1c8c16f82af07ca) (w 0xdc07a80ef0e8e 0x21b442d80390062 0x159441c87810fda 0x135c3ea8cfb1ad2))))))))) (q (q (q (q (q (q (q (q (w 0x1e020a3c045028e 0x1c8c36a87470baa 0x51c0a681550286 0x2fca022c0450fda) (w 0xaa44f1414783b6 0x41401d8b80855f 0xdcc5c0434997ce 0x1e7e48f86aa89af)) (q (w 0x1f6243acb0f0df5 0x156c42e48779786 0xc41b3488190c2 0x3d4113488f8072) (w 0x158c3a942278822 0x54c35848918cfa 0x84c47246b182aa 0x1cf40a187e28427))) (q (q (w 0x2f9c0198922916b 0xf6c1e943498692 0x8740de8d7487a7 0x3dc49143db8436) (w 0x24c60388b5c91bb 0xe424c0c1d905ad 0x3e45c043918a92 0x26e61b584609327)) (q (w 0x11922e6c0f50b99 0x11921b5c36b01f2 0x255a4dfc36f1486 0x2cfa4f1c0a30456) (w 0x5ac5b344c98992 0x26e454249fb82ca 0x29d611585169373 0x96253dc37308c1)))) (q (q (q (w 0xdbc4c94259925a 0x79e60a81e6951f 0x18fa557c18d1249 0x2f8416b4ae781ee) (w 0x2c3e21d86e89607 0x2abe3db8aaf10bd 0x30aa58ec0c5025d 0x5ac0b28b2782e6)) (q (w 0x2c8e07a8b22967f 0x21c23cdcaaf0f35 0x3cc3304b4596d2 0x2d3e0ec8ac89697) (w 0x2e0625884b509f9 0x2e4e37181450e11 0x1aca5e1ca390f45 0x1d025f9c13f026e))) (q (q (w 0x202260ec7370ac2 0x50c3f346eb8dd6 0x50c3ee4c2f9082 0x30bc3a04c618e6e) (w 0x1cdc09b87129953 0x2d7e5af87dc995b 0x32c63f381530ded 0x1ba265bc2a31699)) (q (w 0x2b444b4cb98556 0x17742484a299452 0x1bbc0a786c88bbb 0x4f469146b18d62) (w 0x1b2640487330dd2 0x339640383bb1069 0x1f64399813f0d85 0x5f425986508d87))))) (q (q (q (q (w 0x32c44204ceb8962 0x1c5409b87389963 0x1ce2606cc0d0fbe 0x28766bf87df143a) (w 0x48268fc2b7135d 0x15bc13d4d3392c6 0xe5c58c84869a6f 0x2cd269dc27b093e)) (q (w 0x234c3764b358616 0xa8441a83bb1a87 0x159469886711072 0x34dc02283530d9a) (w 0x347e48a8d1f056e 0x354639983bb0e85 0x1c4a6aac2a70b09 0xbda6b4c7dd029a))) (q (q (w 0x15945af4d758456 0x1f7a68fcd1f122a 0x67a0a8c6b102a2 0x1f626bbc49f0656) (w 0x15844274ce399c6 0x242e48587e89af7 0x24ca6c0c26505f9 0xdc0b34d83838e)) (q (w 0x1f1a6c2c90715ba 0x175436e4d899b12 0x247c0b382ce9b17 0x3b43af4d8d8152) (w 0x364611583a49b1f 0xbe410f82d91761 0xe5c1c6899c9b27 0x100c2048ad0872f)))) (q (q (q (w 0x1e4615087908813 0x1036201840d193d 0x2b4642f818d0f6d 0x36560a9829f1975) (w 0x330a6cbc1dd02d5 0x8d421e843f0c1a 0xe943e1865b0462 0xdec3e884d51806)) (q (w 0x1f243e0875108d2 0x1c240a687d50f7e 0x347c69d87cd0f8e 0x1f0c20484868f87) (w 0xa844d78b351a76 0x347c3ea87a10f7a 0x33dc13582e48f87 0x8d430688b705f2))) (q (q (w 0xe9432d86530462 0x36243e884d51806 0x1d442348d370f9a 0x1f1c4d787c90f82) (w 0x1f543d087bd0542 0xe963e180ff1a3e 0x305a3e1cd7b105d 0x15843f3496392c6)) (q (w 0x33de2d586069987 0x15844328cbb1081 0x306c33e4d7b8542 0x196c30682fd043e) (w 0x158443288411806 0xa842348d7b007e 0x36660a688409af7 0x35ee6bd85610e3a)))))) (q (q (q (q (q (w 0x8dc60d800d16b9 0x1e3c30682fd043e 0x5342488cbb0cb6 0x1c4c41a882b0776) (w 0x11a468082a11af6 0x35ee66187dc9837 0x306e1d28ca51836 0x8c411a82e10b09)) (q (w 0x183436f82fd05f2 0xe2409c865b00a6 0x219406c83bb1806 0x1dcc426871d0e82) (w 0x34041508ca10ac2 0x33066608c0d1986 0x87c16c8be11761 0x196c30682fd05f2))) (q (q (w 0xa8465d8c030f1e 0x20e43ee88351056 0x306c6528cc1181a 0x1e3e3cc83a508d2) (w 0x154047843d13cd 0xa0c26c848f00b6 0x1e444a18209124a 0x181c30588c912b2)) (q (w 0xa840c682fd0c06 0x1c740a687e689b3 0x330646986f69837 0x31f405187910c0d) (w 0x366e40784d50f4e 0x1ad26cfc4d50f21 0x204a6d0c6ff0292 0x366e40b8cdd1b36)))) (q (q (q (w 0x1234170843d129d 0x181c32982f9091e 0xcc61988428891b 0xcc421684a90aa9) (w 0x2abc14180a5011e 0x88424688b70b22 0xa840c684d9044a 0x1ffc38f885f1086)) (q (w 0x11a443688510eee 0x1e42198cd9b06f6 0x20fc44e8607031a 0xdee1508cbb0146) (w 0xdec4238a391975 0x2cd468f84690662 0x13546c843319b36 0x1eec3d687b30f6e))) (q (q (w 0xbf2198cd9b0662 0x338c404437b9b26 0x1c7c0a68842891b 0x253e5b0871489b3) (w 0x1b5a198c4690661 0x18644a78d95029a 0xcc4606848d09b2 0x121c1cb803f08d2)) (q (w 0x1e3c69d8b350812 0x323436e4331874a 0xeec25f866d1286 0x1f7c3f4818d09aa) (w 0x1f643f287ed0f46 0xfc0ef84950662 0xe341cb850109fa 0x11a42b78409090e))))) (q (q (q (q (w 0x2cd43c78d3b074a 0x1026650882a8663 0x12361508cbb19b5 0x20c23c7ccc110b9) (w 0xeec3c785611a86 0x28e4680840919b6 0x35fc204478f994a 0x211c0a18746929f)) (q (w 0x1eb40a1872a955f 0x1746cf8970966b 0x210c39c818d0456 0x12346524971907e) (w 0x363401f84091a02 0x15bc13d82ed08d2 0xcc41d2827b0f32 0x12363cc878f0ade))) (q (q (w 0x7c41ba81670a01 0xe941768485091a 0x253a246c56f0662 0x4c457d856f04f6) (w 0xcc424683a505da 0x10240a18c1c84f7 0xfc6bf89708f1f 0x1e3c0f88375133a)) (q (w 0x1bac5578b3504f6 0x15bc246813115f6 0xcc41d282ed090a 0x330c6c68d7684f7) (w 0xdd44ce448d8fba 0xbb424280a90ade 0x1bae24a8bca8153 0x1fa43338c0309aa)))) (q (q (q (w 0x2a401f818d0ade 0x11a424687e51986 0x1f741d282ed090a 0x1f7c3d187ed0fb2) (w 0xcc413d87e30906 0x4c457d8d7e8153 0xbb413d87df0152 0x1bb2054c331074a)) (q (w 0x1b2213dc6f70ac2 0x205c40986e9139e 0xdc48343318fb2 0x5ac55143a595ba) (w 0x15cc2b589890907 0x121605489af04a6 0x2a43e38d370089 0x263a246cd1f090a))) (q (q (w 0x2fc47a4667912a 0x1e3e16c893a8d93 0x1ce41d2822b00ba 0x1141f587df1086) (w 0xfc19888f5014a 0xe5c3648c0d0d92 0x10342348d3b090e 0xcc6054848d090a)) (q (w 0x123419882ed1b09 0x2fcc6d040a98152 0x87c02486c48663 0x17e417e81250506) (w 0xfa206c60d0b16 0x79c39544858432 0x259c20e41e7953a 0x1cfc5cf87b2890f))))))) (q (q (q (q (q (q (w 0x309c65e448d9042 0x1b2602681248d8b 0x146c28c81f309c1 0x259e56083a0929f) (w 0x25c602682371275 0x124a4e7c46b0a0d 0x13ac01f4aaf928a 0x263c17c8299043e)) (q (w 0x22540914ac185f6 0x12441c28518966b 0x2d861e0864f0cfe 0x1bea03fc15900fd) (w 0x2fce4378bcb8882 0x1f2613c05d0741 0x26ac5d0407d878a 0x328606b8122991b))) (q (q (w 0x13c2462c8c50249 0x54c37d4cbd85c6 0x330e0d582049983 0xff61fe808913cd) (w 0x338e0518cf70199 0xa400b81ab16ad 0x48c1048207011a 0x98c2c58597024a)) (q (w 0x13860d984e096af 0xbea661ccc309e1 0x2d5e30682fd16ae 0x29c06680890241) (w 0x18342cb859c99ef 0x347e2698cd88b3b 0x1e5a660ccc10fd5 0x3304422479781e6)))) (q (q (q (w 0x34de0ed8a269983 0xeec5574d3b807e 0x350e2c58124955f 0x343407682ed0ef9) (w 0x290c32f477d964a 0x250c24983b11aef 0x1bec15580a30c16 0x35fe0338cc1025e)) (q (w 0xfec13683c115d9 0x1554249848f09b6 0x182c45b89430aae 0xaac0518ce30c0e) (w 0x35fc05286fb04db 0x1e74660880110aa 0x183469c80a28783 0x20541dd84930cb6))) (q (q (w 0x1e744378cc10782 0x21121e0c86f1796 0xeec44d4d398776 0x2b8416c80989137) (w 0x195430689cb05f6 0xeec11584930cb6 0x151c64d824a8133 0x35fe115886a9937)) (q (w 0x36462dd85911675 0x364e1a8834b14dd 0x2faa5c2c1971709 0x2fae42b8ba7188e) (w 0x1fb26cac0f708c9 0x10626cdc6e50876 0x1a5c1e78d9f92d6 0x368e037891e9b43))))) (q (q (q (q (w 0xeba6d2c0af0dc9 0x260c10e438b8716 0x7641468c47042a 0x369e24987de9307) (w 0x2a6d4c1db1591 0x36ae0ec8bd3144e 0x49a2eec3bd0bb9 0x2d726d2cda5090e)) (q (w 0x2c43d14dad8016 0x9945e14daf8dca 0x2fb601d8bec9787 0x1f7a6d8c0f303a5) (w 0x1242644cc890d62 0x4ec4af4db388d2 0x4ec5144db5815a 0x36de4ae8b3a9453))) (q (q (w 0x2be265cccb90fb1 0x76c1bd4db98456 0x36f666e87d89b77 0x19e26dfc6231655) (w 0x98c17181ab0082 0xbec104807b0a32 0x165c2d1867f0146 0x52431a89a50c1a)) (q (w 0x37066dd803e8083 0x124a458c8b10245 0x193c2ab82fd0a26 0x16ec44988b70c06) (w 0x371652d8b1c9b87 0x2f5c1bd80491271 0x1744a04939839a 0x133a4a0c22b0146)))) (q (q (q (w 0x6fc02486af8d5e 0x2f5e0cc8b17043a 0x36d26e3c1a30429 0xf142484dc98456) (w 0x373612f85869b97 0x26726e7c3bb0925 0x372a6e8c50b06d2 0x6c426f4dd39286)) (q (w 0x49405c8c5089bf 0x1a9c1674dd58246 0x11741f346a785a2 0x12409143e78806) (w 0x375e57787e48807 0x1eea6cecd9d0fd5 0x14842a347958f2a 0xfce349841507e6))) (q (q (w 0xed61dc83b50c35 0xc1c1ea8011004d 0x26944b58091082a 0x124c32785650ac6) (w 0x9a44f44011863a 0x3340d7800f03da 0x49406782fd19ee 0x8bc1198d54804f)) (q (w 0x210a048c2fb05f2 0x8be0ce81af808a 0xa52134c0ed0cc1 0x7f41784307845e) (w 0x8bc13b82151792 0x3082183c30703b2 0x764183821d0062 0xbe2117c661045e)))))) (q (q (q (q (q (w 0x2d2c4c04027804e 0x6f460943078cc2 0xee40b38bc88773 0xf56178822f0516) (w 0x304c10e80610479 0x35560bd81d91697 0xf546aa8167178d 0xbe21eac22f0516)) (q (w 0x29341ea4d55912e 0x1fa409b88a487ab 0x1d0c16c8bad043e 0xb5c134871f01a2) (w 0xc1e11780a5060e 0x1fa43a1813f1275 0x18410f806b0da2 0x87410a891f0092))) (q (q (w 0x29416c8307051a 0xc448f4307845e 0xb4c452c28d043a 0x8be1178307059e) (w 0xc1e0ec81650ae9 0x76c43283d51642 0x32b43ee422f845e 0x1f5415087bc87ab)) (q (w 0x20d407187d09643 0x21bc15080a2995b 0x1f7a6ecc7b90fd6 0x77c1884ddb9a1e) (w 0x8ac10243118f2e 0xd461a883cc9bbb 0xf3668681d719dd 0x106c20e83ef07b9)))) (q (q (q (w 0xbec15d88f287bb 0x209a1f7c60d0b2e 0x215c05280bd11ee 0xdc40ee85029bbf) (w 0x15044f786fa9bc3 0x24cc15e89f29bc7 0x2cd659a82fa9bcb 0x1746f282bb0586)) (q (w 0x23ea6f4c22b1bcf 0xaec33348fb86da 0x37ae1158de50246 0x37b61d08339197d) (w 0xec629c48118a5 0xbb40f882d30bfe 0x120459241f181da 0x7c60f88d0d19de))) (q (q (w 0x22126f7c55f0ea5 0x3a40824df186da 0x37d61338df385da 0x37de5d3855d1a29) (w 0x37e6248844f073d 0x196a4a4c1c71291 0x1741158c0316ae 0x48c22b8ba09bf7)) (q (w 0x196c327858b134a 0x1742ae886b1806 0xa7c5ce445796fe 0x14641ac8bf8973b) (w 0x128c2b884fe97f3 0xbb417586c5162e 0x17fc0ed8857187a 0x2a326fec11d1a1a))))) (q (q (q (q (w 0x1c8417681f1170a 0x21ac36983c50272 0x20dc5d38bc90476 0x34342ff81db108a) (w 0xb3c2a6891e9bff 0xbac5e881ff05a6 0x17fc0ed8dfd1bfe 0xa844584dfd9a1a)) (q (w 0x21bc3dc80d1043e 0xb9c5f582d3187a 0x76c6fe817b02fe 0x21140a18d0d0bfe) (w 0x284e1508a129bfb 0xb3c43787b9047e 0x50c0bf82e717d6 0x86410f8d37108a))) (q (q (w 0x124461818703b6 0x37fe68685ff1bfa 0x36b45e88c571799 0x37f40248d371bfe) (w 0x34342ff81db10ae 0x2f346d883ea98af 0x36c60ed885702f2 0x17fc69b806b02e5)) (q (w 0x36c46fb4dfd9a1a 0x197a6d8c5ff1a1a 0x36c417382d301e6 0x76c62b87451bfa) (w 0x182a62bc5ff1a1a 0x28c23786d31ba6 0xa843908cc10782 0x2fac16987b901d2)))) (q (q (q (w 0x315c01f8845106e 0x21ac173817f02f6 0x32f25f5cd0d10de 0xbec4da82af142e) (w 0x196c32a860d1396 0x37d4390846f1b96 0x5541e2891b1192 0x1d1442a877b0da6)) (q (w 0x71c0ef83c1136b 0x96c435886f17d6 0x211441b85ff1a1a 0x1d1462b803f1afe) (w 0x315c1e0884497d7 0x14644e784908783 0x182c26d89cb1286 0xa9c0518af90c12))) (q (q (w 0x26d40aa83c502de 0x13a443783c10da6 0x35fc42288371002 0x71c3a28c57007e) (w 0x21ac2ff8d0d03be 0xf141e086d2936b 0xb4c0798c308783 0xbf416c8299151a)) (q (w 0x35fc32d860d05f6 0x34343a28c57007e 0x21124e7cbeb136a 0xf0643587450782) (w 0x12425f5c2ed1a49 0x11bc0a689cf0782 0x1d144da8beb0e42 0xf0642288371a1a)))))))) (q (q (q (q (q (q (w 0x1404282851910d5 0xb642ff8d0d1896 0x195430689cb05f6 0x4746bf84910cb6) (w 0x315c01f846f01fe 0x21141e08143106e 0xfe404389e6936b 0x44402880570706)) (q (w 0x16d45a081210226 0x180c302833d1126 0x11bc0a182fb1316 0x35dc169408781b2) (w 0x26d41d8808705b2 0x1dec686846f08ae 0x35fc41b88551002 0xf040a18c57007e))) (q (q (w 0x7c432f4087908a 0x59a043c0870e42 0x3434043811183be 0x1c4a043cd9d0bfe) (w 0x4fc0a4873717d6 0x2c5c2518b108227 0x76c11d806900c2 0x2fe41cf41499a6e)) (q (w 0xbac6fb41f1877e 0x20d21c1cd0d05ce 0x36740a486c7046e 0x157410f8c3d0706) (w 0xf0668685ff010e 0x272c30189a503e1 0x1bc3b341f18c12 0x34342ff8d3716fe)))) (q (q (q (w 0xf040f880870aba 0x5243638d370092 0x157441a8d0d0bfe 0x2f245c241f1810e) (w 0x2a9c0188a8d03b6 0x53c0f882fb05b2 0x5ec69b81490d8e 0x17fc0ed80870aba)) (q (w 0x5261e08d131a1a 0x21c2ae80310ecd 0x17fc0a48383154e 0x128c5e841f19a1a) (w 0xbf21fccc47033a 0x2fac3018713028a 0x36d413f873712b2 0x61c1fc87ab053e))) (q (q (w 0xb3c11f81f11186 0x157441781490706 0x34342ff81db010e 0x5266ce83c11a26) (w 0x14620f8c13b0c1d 0x16741df85050d12 0xd42e086c70a02 0x25544ca81df00be)) (q (w 0xfc2ff822b07d6 0x34346ce80490292 0x157441a80870aba 0xe0e1588289010e) (w 0x6540e581eb180d 0xa42c485d30bb6 0x224c4648123040e 0x180c34480ab014e))))) (q (q (q (q (w 0x28c4f1859d1382 0x69c41c88350456 0xa643b287f309d2 0x344c15a813b04fa) (w 0x21c2ae82b70bfe 0x36740248149007e 0xac41448d0d04de 0x268a014c3831812)) (q (w 0x20d4115893b12fa 0x1d9c01882d305b2 0x1246048d130276 0xfc6ce80290222) (w 0x17fc043855d0292 0x28ac30440299a1a 0x8a428282fb106a 0x1b1c28082d90226))) (q (q (w 0x265402f803505a6 0x17fc686876712aa 0x52401f80870aba 0x343408880291b3a) (w 0x4ec68940298bfe 0x2ae14f81f0814f 0x36740248c091a26 0x157401487ab047e)) (q (w 0x2c45104113810e 0xac64ca82d283e3 0xa46868113022a 0x17fa014c0870aba) (w 0xa668680290222 0x29e60480a71b39 0x131416780d11b05 0xa40248d0d0227)))) (q (q (q (w 0xfc6ce822b1812 0x13121c1c0a70292 0x180c449812301a2 0x29c1c182d9131e) (w 0x52401f8d0d0456 0x30240148d9d0092 0x29e043855d106a 0x34416c86670245)) (q (w 0x44e11584c50226 0x26a21c1cb5f1055 0x265426243c185da 0x29c1c188350456) (w 0x34340248d9d0052 0x52401f80870aba 0x29e11588348053 0x21c2ae89951a19))) (q (q (w 0x34342ff87970322 0x293c29084188323 0x206441c82ab0876 0x4bc05281151246) (w 0x180c4b582c90052 0xe0c17d8607116e 0x64405382d91a26 0x21c2ae8149007e)) (q (w 0x2eba053cd0d1b3a 0x14ac027411583be 0x15743b341918a46 0x17fc0538115010e) (w 0xa7c14140a79a1a 0x12c4ab82b28707 0x135441a42b38452 0x10d4291855487f3)))))) (q (q (q (q (q (w 0xeb45bf445791c2 0x20ac01483b10776 0x253a014c0870aba 0x1a2428d43198632) (w 0x8ac02e83bb16ae 0x250c0818a708b83 0x14402b808917fa 0x270467181210c16)) (q (w 0x4ec1558dc305fa 0x344c05784370456 0x52401f8d0d056e 0x20d46ce80a71812) (w 0x21c2ae88391056 0xa44908b7e8113 0x182c4a188d90776 0xaac2208d7905fa))) (q (q (w 0x20d411588391812 0x31840a4803f1b3a 0x21c2ae80a71056 0x2b1a014cd130112) (w 0x2e84601812306b2 0x246c31a865b1126 0x8ac02e83bb0b3a 0x87c11589c4810f)) (q (w 0x17e434b84568113 0x2eea053c64512d6 0xf3c290846308d2 0x2ba406880a7172e) (w 0x190a053c4351b86 0x2ce2081c66f0d42 0x25c20a4c0bd090e 0x4ec6ed4457827e)))) (q (q (q (w 0x1d0c115872e8a43 0x190e5d188128bb7 0x199e60b89ab0ee1 0x20f23b3c05d0e7d) (w 0x30cc4214837916a 0xbb460648b5960e 0x122607c84889243 0x1f1a4a7c1db09fd)) (q (w 0x4843a14915922a 0x2556306858b0146 0x13824abc3bf0741 0x27846114971867e) (w 0x2c420d497d836e 0x223a4dac4371353 0xb5a447c037136e 0x1a9a4e7cc671486))) (q (q (w 0x152c2b68a4d07b6 0xad21edc2530a76 0x6dc3af83a504ee 0xbac1738c7a8a97) (w 0x27860cd8165074a 0x263c17d8293007d 0x4dc09088930c06 0x363c079870f0e66)) (q (w 0x94c16b875f01a2 0x1b0a149c0a50fb2 0x4c401989d30256 0x8ac45181670d87) (w 0xc1c01f81a11576 0xb6414981c70596 0xa440c387d91026 0x6864f082530a96))))) (q (q (q (q (w 0x6842a5c9890ebd 0x10ec4ad41a184a6 0x31dc4e6880693c3 0x1fbc39980c30242) (w 0x106a4e6c0a50eba 0x273405f88050876 0x25ac0ca83170ba6 0x4c25c88fd1126)) (q (w 0x228c250860313e6 0xfc1ed898f0456 0xee40ef80330d86 0x70437488170ebe) (w 0x7e463d81a7037a 0x9dc14981c70596 0x15d4052854b05b2 0x204c3ec81a114c2))) (q (q (w 0x686129827d101a 0x18343278ac11b4d 0xf3c20b864512d6 0xb64481856d193e) (w 0xf6c2508a410036 0x24fc05282b502fa 0x336c149c575074a 0xee445e80c28773)) (q (w 0x2b0c1ed84a11482 0xebc18b82b502fa 0xb2c0ef80330076 0x15d412989cf0762) (w 0xe221dcc3a5127e 0x1f7438587df08de 0x140414943db8e5e 0xe411585190a0a)))) (q (q (q (w 0xf6c4aa8689062e 0x29406880ed01f2 0xc410e803f01e6 0x15d414c825305ae) (w 0xbe444b87428527 0xebc60683db0526 0x3cc07c80390062 0xee416b80d101da)) (q (w 0xe9416c85750532 0x29412989cf0762 0x263c1cc84908527 0x87c614803f16c6) (w 0x193c30183b105f6 0x1ce423784908733 0xfa1dcc60b1286 0xbec4c7821f1852))) (q (q (w 0x1d0c5ef87370772 0x30341cc88930242 0x3441d883a505b2 0xe6607c80f301da) (w 0x3e41cc8c0d07b5 0xec406880ed01e6 0xe660528253139e 0xd9c25084231501)) (q (w 0x12dc62443b9875e 0x66c263853b022e 0xcc01d83af0772 0xe645318ab703f2) (w 0xa4e1d282530526 0x25f41cccc451309 0x6dc1298a6303f2 0x3b984ee)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073931),(6,96217938911248),(8,1271282688770091462077457424766480533688680471),(13,1753174),(18,842269899086766219),(19,239478555724302879372056982676053456799775627191435274),(20,1982682),(22,1058472916629209118),(23,111611974123661),(30,134706483552362),(31,1425454),(32,3735528645998027023593271840337698645522653198),(34,15436537953),(35,113809185431598),(39,4464634531228745654297),(57,102815075917981),(62,673473537104535523494402834440),(63,53198565936812241898799240),(64,118211593429015),(65,66497856869826268782346380),(67,298117762555806730137499884599027830095903),(68,747675611052908593),(72,7870367244415686452791706793541649),(76,4949452671064026619587861047271456),(81,11806425149669892284448),(83,298107460328935249034975572776425537929247),(84,1094496220117393614),(85,2398324455051618361358),(99,13577348635934461657136),(109,123615100291544634567647238),(111,117269494144196338226946082),(114,282277532887434866873424109578),(129,130568453148416927244681254),(130,103366643630218),(136,15772115115),(137,463043376060961994285355622414),(138,1058449279075737739),(139,8966135536155247419546),(141,7932924206644854997131),(143,1967611635298214628990811881299983),(150,968374535937319057),(153,65972912513053),(154,86871888756769),(156,3579078221848289452046),(163,1058448728514576522),(164,26297162157928485549760526),(168,1179681),(177,194621209395299),(178,1368202),(179,1400970),(180,102266796671155),(181,1859722),(184,14905419600110310195234),(185,1384586),(186,1417354),(187,1482890),(194,1040455770481934478),(200,4464630027627306311705),(201,10847144907794660253702),(202,10847144912192706764806),(207,1040455772025569454),(208,1094487971699548238),(209,126456052383911),(210,126456052433063),(214,212523165492200682788326650029407069528578917757329434),(215,15436537968),(221,1089998118585032911),(228,11142099159290017587238),(229,10994736881380184383498),(231,73448995856160252103032896),(233,8412557571358463312011),(234,129207784399021),(235,1058466322915647630),(240,932341891634380939),(241,1053937981860438154),(242,8633913992245169733770),(243,117659959279639),(247,100061531529270),(248,279800745413397015364444094489),(265,981886983952146465),(273,4766908521144122233101272555454486),(275,986406528176349339),(278,129206173802666),(279,102816619552880),(288,1058459723698135179),(290,11437247068317056942099),(291,11437499272096421175318),(293,11289920815357093109778),(298,130307833036972),(299,133053122248883),(300,8929264587446643253417),(306,12214345785),(307,16241868938),(308,102814874558576),(310,1349350272047792569611518550783156927389179926),(314,8966135553749580988598),(317,15705260056),(323,6899915550115629490349),(329,8966049967762327134347),(338,11806208973589042167833),(342,102815008776312),(343,11806461178465904492561),(344,846779545692659802),(345,19647110815764054913835025),(370,247606446115881701997610811420),(375,103915124400186),(376,98967590600816),(387,8965959894120512479403),(388,14794739153262386675778),(392,73148682898672905106964619),(396,33615875857147258226051416261281351975910085296162),(397,15053002578592818323462),(399,1089973926376063130),(400,12323339334091253866510),(401,12027736546106405347334),(402,12027736550504451858438),(408,711654512695713825),(409,579425459663930110100766834826),(420,599229174639565999459586490507),(422,1094502817254269082),(423,963872582959571002),(424,119311039037584),(425,126458468450406),(431,14942313105852063088706),(432,12175328519691929477130),(434,129206509478058),(435,1035945575932575886),(437,990912328303599755),(443,986391685037965469),(444,702614872478982169),(445,96720965439677298989531168),(449,11437274089914821189654),(452,29319845686869884500394006),(453,8634058125027579117706),(456,133605092925618),(458,8966104026902922125513),(459,1058467422225785007),(460,8966149043105503215784),(466,1094478076094898315),(468,8486470661088459538544),(473,66499000540932293811978379),(474,123314603015258981840576578),(476,73449217253123432000053402),(480,102816283877533),(484,100949475365906288218857546),(485,1058470171944280203),(486,1089985472926007438),(488,133605830910133),(489,19109680895795185690677187267669344262),(490,981871590655082529),(494,846853145309220564801958363154),(499,121510397894811),(500,133055739773139),(501,1499274),(502,788217906391629969),(503,1072087206259336866963938205728),(505,123323051700608133906350132),(508,981851246267523162),(510,16617236399593237087901235419493253126),(512,1094503917571219669),(513,1288108110657085466),(514,133605831123122),(515,279803768576604364068803043350),(516,15705260128),(517,57128054056024804384047118),(518,8782716688776668839248514517295126),(519,1058472370967634059),(528,1040450275608510671),(545,2434136767347830231678982132613144),(546,1777878),(547,9039999101135031689382),(554,3579078225696647274521),(555,34155069282443883503075345),(571,247616118703174372530829410332),(573,8412701696994047139994),(575,1058460275534078091),(577,1099011912292032650),(578,96768432914478),(579,1292580927314640918),(580,66499000685056828944867467),(582,4665484102188652763256395961466894),(587,2069053383298060412922936460328966),(588,842270998598623371),(589,16242262243),(590,1058442130840871051),(592,15705358563),(593,16242229475),(594,16443400371),(596,4316799350066922192914),(608,36574175471422335722389542),(610,463043377573595008880301309966),(612,127008761389254),(619,73148683042805687247913099),(620,85769423691809),(623,2271889873848535090615370587144226),(624,297137347494716231541116469282),(625,891425031574052344718489354278),(626,599233709292125307270466224332),(627,15638003880),(629,1040432681274704047),(632,411078048925814595148352666896638757109794),(633,8966135553199758074039),(634,500915750973232424705161973518060919259202),(635,1058466322915647503),(636,130305953980587),(637,14631256171),(643,32947139713123221101887532),(644,36573843362462369485094944),(647,113810124955694),(648,11437508310082001494038),(656,2214846489),(658,93696068076206599713513494),(659,542278793642921171429886263318),(675,1675403390463148084),(678,1090000867430719627),(679,111225640025567413313937456),(680,206716307021912),(684,14206428078128464511811598),(691,1751962934324183098),(692,16242262080),(698,1094477526137757862),(703,14351864145614343323654),(704,1860017436120989718),(705,16242262040),(706,14315123789751604543522),(707,2312442300355490579888528234397714),(708,14942159955973048975366),(709,3547423),(710,15089733908562725388294),(711,15089887040847405711394),(712,3449143),(713,1058442681200550027),(714,3514655),(715,3547439),(716,4464580488031405129753),(717,2203913),(718,1072111387911702669827462397966),(719,1058466321506099357),(720,3514641),(721,3547409),(722,3318037),(723,3350805),(725,3449113),(726,3514649),(727,3547417),(728,1825580289944514897476308764278790),(729,188030850195478),(730,3416349),(731,1058470169058599051),(735,12214599737),(736,153824911840690534003301678585470880317471),(737,14499591230488700059682),(738,14647165183078376472610),(739,14794739135668052885538),(740,14499591248083033849922),(741,1783488131715776570),(742,990912328437588107),(743,3186983),(746,87421711687819),(747,3186987),(749,86864707313694),(750,29319845682389374684241934),(751,1026937277300465809),(753,3481903),(755,26599578134329822517215302),(756,3186995),(758,282270278373146871828672757766),(759,133055269781593),(760,2892087),(761,843872),(764,3547447),(765,1094495120068591770),(766,3383611),(767,16242262234),(768,1130563),(774,3547457),(775,16926990841650492131713038),(776,1062978719374221482),(777,1837531327244222522),(778,118211728785558),(779,3187015),(780,12215115830),(781,15052993570294320398402),(782,3252579),(784,3318087),(786,3187019),(787,133605495554226),(788,127008761258150),(789,3252585),(790,113262180851790),(792,3481935),(793,3514703),(796,3187027),(798,454634856505781752285016908601761049657410),(799,846779545021571226),(801,113254932553775),(803,129206173704365),(805,606664069832270126123268325530),(806,10604331038),(808,8560329705972183711912),(811,819708463931842614),(812,10847144907794660253719),(814,15436169318),(815,16241475698),(816,1130608),(817,1396207697397170198),(819,23879015370789649801011222),(820,36574286084320138514137113),(821,1589806406348177440),(824,119859251167286),(825,10470113308),(826,127558851551271),(827,1058448728716075162),(828,269902968788123804504984715298),(829,981870487184056384),(830,15704604778),(833,1508759207657734176),(834,1441253589946597408),(837,3383667),(842,122408203798455938494070850),(844,29319845686895725909377038),(845,1062978718233125003),(846,10588940058399664103456),(849,1026919683100868776),(850,11806208973589243494429),(851,8633923006042299809964),(852,65893393987040003142959260),(853,8633918497494601515146),(854,1445717610041311280),(855,100953866267494516076961806),(856,9664208929),(859,34156139261156903793066016),(860,121508585619610),(866,564566551271195428713596698780),(868,10551893412126692392977),(870,14631256128),(878,1130520),(879,117570471175457090184601610),(885,1589895470011703334),(889,120410617389210),(897,8966144560947828834443),(915,102260554784826),(916,9261752407),(932,827009236169709322316370542671),(933,96718234826095207838384153),(935,12214943798),(937,12483379258),(939,1130560),(941,86441553801710807428620317),(943,13825556558),(944,153824247165813226898073070772647151149090),(945,963869287847886934),(947,8486213898727913283599),(949,1130592),(951,1876106),(952,12322780866295170981919),(954,24181431311140196295327758),(956,23879015370781403396653070),(958,1090000317205160075),(960,1130616),(962,819708462119526429),(965,1094503917571096746),(966,10884029392041627942946),(967,57124143269711187126960142),(968,1042418959786412277015595376678),(969,927841585306673206),(970,113647513365766309310562358),(971,1058448728715944075),(972,128657491673142),(973,767592344306962147308412084274),(975,1053945128820097162),(980,128657223270486),(993,15705350362),(1037,299615645461932311582263738393),(1038,1801504180029521972),(1039,122406174417886809864421391),(1051,15369224225),(1061,14631256202),(1080,1094495120471548102),(1081,8670965121224363294874),(1082,96722994338300242984181820),(1083,1035945575864393792),(1084,111526358554691710335696904),(1085,12322934001327489499206),(1086,85768417058849),(1087,66527970205753),(1088,133056612319334),(1089,125359158403281),(1090,113813011112078),(1091,4464548965583463874585),(1092,111227595520068409375907920),(1093,18777373921608664497711995048570707974),(1094,3383655),(1095,64685169125684126080417931),(1096,15704998026),(1097,3383583),(1098,2629919),(1100,26599578080260235488075790),(1101,34155733468823776454246414),(1102,126451421356128),(1103,15435874393),(1104,8486047271590759768153),(1105,19647258394225192691089440),(1106,6752314571529672417431),(1107,1094495670428688586),(1108,917593),(1109,1058466873409683663),(1110,932353985255563403),(1111,2941215),(1112,19647110820264355939172366),(1113,103366643826715),(1114,13825605713),(1115,3449209),(1116,36574286196933771651383344),(1117,1058466321573306507),(1119,986403780672577675),(1120,837722313356206107),(1121,1058448728514674830),(1122,14508844018487257410486286),(1123,1094503917638443206),(1124,3383599),(1125,3088671),(1126,299615645646426784365235789894),(1127,1544752266454679566),(1128,1697910392007360544),(1129,299615645461932312132019552281),(1130,36574286124865180886564896),(1131,1040450275608486038),(1132,12986944725439260139551),(1133,14362288217),(1134,8080642281021287686286),(1135,14631256184),(1136,11437373169657520209951),(1137,222109201236019),(1138,119859250970654),(1139,708168201471936029885886365727),(1140,932345188155777078),(1141,69823878775441777262977166),(1142,1035907085978312785),(1143,711647912471961630),(1144,3481959),(1145,11142297321521979711530),(1146,8966153550553756844182),(1147,8523422700980246069390),(1148,8966176092743230144678),(1149,8670996659618042208395),(1151,129207784661197),(1152,71635164107590728847581198),(1153,729175),(1154,102815746203675),(1155,1094478076094898346),(1156,1067478470241165512),(1157,85769423659067),(1158,14631256176),(1159,114363101405199),(1160,963869287847886937),(1161,14630649915),(1162,14631256160),(1163,10604380193),(1164,53330609184785),(1165,1020099166546597742856454406176),(1166,12987016787981636935697),(1167,1466506),(1168,103916399476769),(1169,968374535870169230),(1170,11437526296992653131814),(1171,13577348635934796931113),(1172,8634058129426230091926),(1173,3023207),(1174,1040455771153162409),(1175,1094503917570941109),(1176,113811198828682),(1177,14508844018487257410519054),(1178,10551974489564368805902),(1179,113652751966364216383176756),(1180,3793243927188003799253202512371734),(1181,19647258394216945615552526),(1182,102816283861146),(1184,279798327561762288056119066655),(1185,3514721),(1186,2892097),(1187,29319845686888028321480733),(1188,51684530623402246461054990),(1189,1292586425543950368),(1190,86322065391674),(1191,1062978719843836079),(1192,1040449725382910154),(1193,120410416455834),(1195,12322933991431280402446),(1196,3383607),(1197,36574286084320138514333728),(1198,2629943),(1199,19647073926779507122053142),(1200,1292563332980850710),(1201,195611453197918226425913270294),(1202,3449175),(1203,100953275899579284265820174),(1204,26599578080272879938953242),(1205,3383639),(1206,8634058125577939419334),(1207,2547999),(1208,297137347494756763937762803746),(1209,8929061902373466005673),(1210,1040432131183337622),(1211,125359158419656),(1212,117659958714422),(1213,2892119),(1215,14315123807345938333762),(1216,842270998598467723),(1217,4766930814040091064588401508540555),(1219,16309330098),(1220,103366643826827),(1221,29319845722916825407553568),(1222,986391133402873998),(1223,11806425149670160719904),(1224,87420771614784),(1225,8929210537655118815371),(1226,102815008776282),(1227,8670811988390934077609),(1228,788217356300238987),(1229,842269348257251467),(1230,1062978718233223343),(1231,932341340804694166),(1232,1094504467595583658),(1233,19647258394225192422604814),(1234,3383631),(1235,279803768576604378913216659487),(1236,12617969311017995788313),(1237,2744607),(1238,2941271),(1239,15705260218),(1240,819740898450939932),(1241,990912328639307915),(1242,12618009843414642122777),(1243,1040432130981970062),(1244,8634067138824709456011),(1245,8929061886975671803965),(1246,842269348726947979),(1247,990912328505090187),(1248,19647110820264355939139598),(1249,8966104026349407748235),(1250,96768164479022),(1251,3288653839),(1252,14508844000472858901004302),(1253,3481969),(1256,1040455770481959054),(1257,6494024117452704669832),(1258,8634062630277010899082),(1259,8486484158686758821927),(1260,8412701704141611303112),(1261,103366643761203),(1262,1544801199621603384),(1263,113808983597127),(1264,299616551565857086562002796569),(1265,34154552733070276633559054),(1266,16624574905800796888285198),(1268,2028404384168011861222355525255174),(1269,11806208971389213605905),(1270,13872496542212319518776),(1271,13872496542762679066649),(1272,68916852360328629752225946),(1273,19647258394225192691040270),(1274,1441255788969918496),(1275,35737953558552),(1276,4362543159),(1277,127008023109770),(1278,990912328639144095),(1279,851283146058317978),(1280,711635265403674654),(1281,13872496542762075086873),(1282,1062978719844098255),(1283,87421509361679),(1284,13208332681418425950255),(1285,129207784136843),(1286,1058466322848465038),(1287,129207784038539),(1288,11843354666614263267366),(1289,36572404367797585294180384),(1290,11806461178466844147744),(1291,111225640025575111036100625),(1292,13872496541113814548536),(1293,1058448728581857422),(1294,1294369),(1295,1026941125658230984),(1296,279794095952431733781381193750),(1297,19647258430258388293386262),(1298,26296202859679909463449626),(1299,96218677321870),(1300,2398346975798534291481),(1302,1058466323049865370),(1303,1693481561116835896),(1304,96720965453179301778620448),(1305,95667175825457),(1306,79169199677487),(1307,3023191),(1308,466999),(1309,1035946125889749142),(1310,1094495120404332698),(1311,3449191),(1312,1040449725315760270),(1313,114363102093451),(1314,8412710711340798935190),(1315,8412710711340798976150),(1316,118211594494102),(1317,120410617782426),(1319,13872496542762007986201),(1320,3023159),(1321,1693488158186733624),(1322,102816485294234),(1323,126456253759655),(1324,1035928531555958934),(1325,1053937981860438159),(1326,720663361889640587),(1327,927794302950825999),(1328,1094477526070509718),(1329,1094477526070542490),(1330,1035858154019414040),(1331,12987016787981636984849),(1332,34156139369260889183739936),(1333,129207314784410),(1334,299615645461891771489036132384),(1335,1058466322915647686),(1337,14462706746241732370438),(1338,13577312604388730609711),(1339,26599578134303431016529942),(1340,8966113030801762697370),(1341,1058466873409683595),(1342,120410080534685),(1343,10551929440923711389721),(1345,127007620407462),(1346,8634067138824709456076),(1347,16926990841650492131688462),(1348,986391685037965471),(1349,29319698144468883111936022),(1350,8929070911221921120426),(1351,8929210537655454359691),(1352,819754099772031030),(1353,29319698112917294823981078),(1354,29319698112917294823981070),(1355,1040449725517127830),(1356,127000640020519),(1357,120409073991837),(1358,117659958239255),(1359,932341341543014539),(1360,10551785325185745502233),(1361,1099011914909311159),(1362,986376289995956366),(1363,1058449279075868826),(1364,29319698112943136233275424),(1365,102815746965565),(1366,2398346971400487747601),(1367,11843318655411645177888),(1368,26599578134303431016497166),(1369,13577312604388730871887),(1370,1058466323519676623),(1372,12987052816778052313120),(1374,34155991763778153507848224),(1375,130306826453197),(1376,96722588789153246367678496),(1377,8412701699742960402574),(1378,932356186829086859),(1380,1035927981598785678),(1381,8671005642625087815819),(1382,12214255646),(1383,120407731724443),(1384,1035927977369919527),(1385,34156139369260888311283782),(1386,12654903332112488210463),(1387,87971601793047),(1388,932356186828955787),(1389,71032730817082911062605962),(1390,1094478076094898330),(1391,1753177),(1392,111225344855148633803726895),(1393,103916332564659),(1394,1661876646850478150),(1395,986391685037818015),(1396,10551929453568162258970),(1397,133604757094517),(1398,289712427268365160154757873716),(1399,13208413754460270772294),(1400,824256049930616982),(1401,1044962122311000233),(1402,108202661326189092844003375),(1403,120960976576587),(1404,34155991687204313848217632),(1405,846779545021571229),(1406,133053390503966),(1407,963883576465236046),(1408,1058448728514478119),(1409,102816284008602),(1410,827042477460455760500823244872),(1412,127558852821031),(1413,1589801458478759958),(1414,2744641),(1415,927808049665204302),(1416,71032730812578761746538634),(1417,1094504467595583690),(1418,8670996659617572446408),(1419,1040428282691272873),(1420,133605831139541),(1421,133605830860978),(1422,963870386486984846),(1423,846853145309220565352855535686),(1424,102258474164279),(1425,1058466873409265803),(1426,1058466873409249419),(1427,127008760971402),(1428,8966104026352293486731),(1429,846849518089030855946956030024),(1430,1058466873409495179),(1431,1058470171206344843),(1432,1062970472500002995),(1433,34156139369260888915304480),(1434,19647258394216945615585294),(1435,123616834470152191827386402),(1436,10551929453568162258958),(1437,11437373169657520111647),(1438,12987052816778589241376),(1439,1892490),(1440,10551947455322220896270),(1441,2089335797133173826439968242941962),(1442,601708682971479263127449272524),(1443,1026941125658214554),(1444,8966144560948835467414),(1445,6457135138404014801035),(1446,571996609764109550677930729494),(1447,8486344547104015368331),(1448,1094498968359354550),(1449,8633913992245169840270),(1450,1094498968963571890),(1451,71946493676246668789299004826024402958),(1452,8929066404873044705419),(1453,1040432681274695830),(1454,11745214602),(1456,15200626076826045120544),(1458,1040450824424702118),(1459,1040455773166624934),(1460,8523422700980582056135),(1461,8523413693780991590574),(1462,1058470171944542378),(1463,8338914723445974581354),(1464,130307833036971),(1465,279794095952418218034696757270),(1466,26296534923593984359268377),(1467,1058470170803527819),(1468,1044962121573064870),(1469,1445686270402904102),(1470,1040450275608436886),(1472,15772459210),(1473,16242262245),(1475,1035927976296177703),(1476,8966144560948097646746),(1477,87421510402063),(1478,74051170959814380025741344),(1479,129207784546474),(1480,133605830877365),(1481,837755296960430113),(1482,13577312602188029493265),(1483,12617969311018801094687),(1484,73450914556265487358607560),(1485,837756402579406875),(1486,19647073926776208520060942),(1487,26296202859679909463449614),(1488,12322934001327489499150),(1490,927828388952268815),(1491,1089970077414260850),(1492,1089973376486047912),(1493,986391134678106271),(1494,96768768688283),(1496,846779546095444138),(1497,810742502202261534),(1498,842270998598467648),(1499,98967590600768),(1500,96217938911296),(1501,36574286124867380446691360),(1502,102815008776256),(1503,1040455773099507878),(1504,1094503917571063974),(1505,1491001),(1506,1094503917638443174),(1507,102816753819818),(1508,101716571013289),(1509,1089937637928345689),(1510,8929066404873380405418),(1511,23878056036510077672480790),(1512,129207784300717),(1513,842269349196808334),(1514,601707774764319385980985639051),(1515,100953829121806994521063503),(1516,85768417255452),(1517,119853277724761),(1518,981886983817895994),(1520,12550791339),(1521,118209782210698),(1522,968374535870095503),(1523,986391685037899935),(1524,846779544618786955),(1525,102815747006621),(1526,73147502307052189104947339),(1527,7600878270131204579382),(1528,7600878300365559554063),(1529,133048558166105),(1530,1058470170803527855),(1531,1040457423172321486),(1533,972895731106365598),(1535,129758144512139),(1536,711635268088307742),(1537,12987016787981905813536),(1538,13577348635934797389872),(1539,111225640025577860217970735),(1541,86867928686625),(1542,10604478497),(1543,1094503917571219657),(1544,3367548648892260790728930442054176270729756678),(1545,96768768655499),(1546,86867257516055),(1547,10551893420373096783894),(1548,968376736504078478),(1549,1053928081825996833),(1550,128657491476510),(1551,102816351117483),(1552,103366643802266),(1553,1026919682631098536),(1554,8670996655768945770638),(1555,12322785372643577421855),(1556,96768768565387),(1557,127008760987814),(1558,6442721311),(1559,128649974259743),(1560,12349530250),(1562,1053968764226060393),(1563,98967590600824),(1564,8671005660219421343883),(1565,8634098664021563957402),(1566,1058449279075877039),(1567,16241868896),(1568,927828395059970191),(1569,711635267551420446),(1570,124806650757288),(1571,8412557571359201657000),(1572,1026919682631073959),(1574,13872496542763753201720),(1575,1099011914909573335),(1576,123615100178952994481725446),(1577,120410080764061),(1578,1058466323049701515),(1580,842260551895695388),(1581,289712426013869455805281026054),(1582,8523220017004298854539),(1583,12618036865013211848726),(1584,981871586695659553),(1585,127008761110703),(1586,1040432681274720431),(1588,69823878640316744065187990),(1589,8523413693231168676009),(1590,8486430102296889712670),(1591,8523364137141049614495),(1592,8375664084311025746090),(1593,15369650290),(1594,102816485359770),(1595,1094495120404078731),(1596,1053941280395296874),(1597,927840490828922958),(1598,8486430115490425069607),(1599,981870484633411611),(1600,12987597757831394820128),(1601,15704998003),(1602,1035883993079472151),(1603,1058466322848464911),(1604,10470162465),(1605,8485749997727039873047),(1606,10588940058398791647246),(1607,1035926881885814886),(1608,1035927977906790439),(1609,1094503916765896843),(1610,129207314825355),(1611,2398328957001978265617),(1612,129207314276491),(1613,35365286459710967164330002),(1614,9664077871),(1615,1099011913835569335),(1616,10551803340134145040398),(1617,133056612122702),(1618,128657491869774),(1619,1062978719373934731),(1620,128653464518689),(1621,112736502093620529255030818),(1622,981886980864598043),(1623,91281500151093737711550502),(1624,15704342561),(1625,981871590655615119),(1626,981870488190181403),(1627,571996609764109550677863374870),(1628,113257818472505),(1629,279803768724178326555694850080),(1631,123314123386407213708361757),(1632,16241279009),(1633,411078048925822023393198867443441444667426),(1634,16617317571321613030285861654378921990),(1635,4316911943906366947368),(1636,12987449133545864831007),(1637,8043744286519219970071),(1638,960671696029296936800586317853),(1639,16240869435),(1640,986401580642426958),(1641,6863008500583537827867),(1642,282270278483854357868694290438),(1643,133056611729438),(1644,113643491624268673533354039),(1645,15705260144),(1646,927841584031473721),(1647,6715425585332478287929),(1648,810742502202245148),(1650,981897974974726225),(1651,12483190848),(1652,1026919682966642856),(1653,127008962429102),(1654,1053944579467083944),(1655,16242262202),(1656,133056612188246),(1657,128656686399566),(1658,13873005512194010202168),(1659,708186330525489717430808944659),(1660,73148092724462484783751307),(1661,15704998008),(1662,128655343992862),(1663,7600896314764337471503),(1664,15705260152),(1665,126458467803238),(1666,128658297274470),(1667,128655344189494),(1668,12483190896),(1669,7516987425),(1671,6509830175),(1672,14631256088),(1674,981883686357368922),(1675,1035889492785487943),(1676,113256207949902),(1677,102261091672122),(1678,264949394984034486422730194972),(1679,113647623771502378138214455),(1680,1035894442332856384),(1681,1585380325042389024),(1683,15704998000),(1684,255042247670909137507758366745),(1685,128658297012326),(1686,8523418197380820164758),(1687,8966158069548157657238),(1688,119860593377358),(1689,16926990787607296603275286),(1690,8043618117555973234715),(1691,1058448728514699406),(1692,1089933789570408527),(1693,1058448728111824942),(1694,1040455771018895529),(1695,129207784521866),(1696,986402131472220343),(1697,1950076232918024206),(1698,1058460275534192779),(1699,1099011915513651410),(1700,1884256),(1701,102264246001680),(1702,73148683047312037197529166),(1703,12483190808),(1704,927828391167139870),(1705,15704997912),(1706,19647258430245742634549270),(1707,87421711687776),(1708,117660227149882),(1709,1026919682966651047),(1710,100949475365900790123339790),(1711,1053959968669909081),(1712,1040455771018879144),(1713,16241868912),(1714,14362214489),(1715,12483231859),(1716,981870487184031777),(1717,128657223270489),(1718,15704260667),(1719,15704997984),(1720,103366643826859),(1721,13208765039629923311714),(1722,11806425149670160793647),(1724,299615645461891771488432029721),(1725,15705260096),(1726,8486123837181330317344),(1728,1441251940679155744),(1730,133603280773303),(1731,842260551895359521),(1732,12482723873),(1733,87421711687704),(1734,103366643802269),(1736,10588822942266880737311),(1737,1058466323519627465),(1738,990912328102273183),(1739,129207851409579),(1740,1053900591283314717),(1741,5973401664),(1742,16242131008),(1743,1860035030454779926),(1744,1697973063901700118),(1745,113811467395215),(1746,26297162157933433284935694),(1748,8671005645374336917646),(1749,68915671611061580860604555),(1750,8412526041763293757582),(1751,100061397123095),(1753,1585388571379499040),(1754,2398324453952576544793),(1755,11843201539279130247199),(1756,34155991687204313848209440),(1757,96722736381154319414001696),(1758,113261912113209),(1759,1010262438977979510750339252296),(1760,96722736381093845670412320),(1761,710614156725252678529719926816),(1762,579420622632305915048553078938),(1763,8486322025807343861928),(1764,34154552728566677006180377),(1765,12987016787981905428497),(1766,2312442301262406305528384630046738),(1767,12987016787981637378080),(1768,1058466322714157231),(1770,8296213649545309759541139105619982),(1771,108207346902780901425987648),(1772,96722994613019821327376416),(1774,11142342363015744405542),(1775,599232802117798418224710410263),(1776,1058470171138973835),(1777,113648067038308898031018039),(1778,160950038534037874867708354574),(1779,23878683279857277890461727),(1780,34155069282443334821085215),(1781,279794096099992167325771186190),(1782,555396320112276741453518686258121924648974),(1783,12483379315),(1784,1058466322848489614),(1785,102815008792714),(1788,871610736541923756916582121486),(1789,153824247165833033334017361607349995044895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c1edc56d0a75 0x311424c8a56882f 0xc41d78417098e 0x6dc13b83b90072) (w 0xe9414982970522 0x59414b429384a6 0x1b0e0b389068a97 0x105a402cd0f1859)) (q (w 0xa4e14986c302d6 0xee456e41a18342 0xee61298291052e 0x2f3220bc0f71605) (w 0x10d442246c382fe 0x197a44bc4691902 0x15dc16748bd81f2 0x56e53e815a8aef))) (q (q (w 0x81247ec05d0225 0x272c0c3851909de 0x124c26986550996 0x3cc3a4493f957a) (w 0x23245e5893e92ab 0x3304433849b1236 0x17ca49fc86b0456 0x2a3c0dd8881008a)) (q (w 0x17ce2ff8cef0936 0x21ac02283bb127d 0x197c2f98ca310de 0x2dec05145f3908a) (w 0x6346158880927f 0x95c509817b030e 0x22024bec49b047e 0x13bc479498591e6)))) (q (q (q (w 0x2a3a277c22b180e 0xdac4ec49cd8376 0xdae1958977168e 0x225c185830d09c9) (w 0x2e0c1b58cf1065e 0x33bc45e8cc110ce 0x126c4e6819f0bfe 0x250c10085ff19de)) (q (w 0x272c27788810c16 0x376430188c90c12 0x17cc3dc886f1982 0x1fac32f886710d6) (w 0x22f42b98c20865f 0x7640e981970766 0x17fc45e8b8316b2 0x197c677832f007e))) (q (q (w 0x139621a848e865f 0x2b02277c05d16ad 0x10d40228865155e 0x21a416c8cf11082) (w 0xbb438e8d991946 0x33bc2b4832f0ab6 0x134c2e08cd68be7 0x66c43284cf017e)) (q (w 0x2e0c022836b18d2 0x31e43fe8773109a 0x1c746cc82e705d6 0x3e4197855b05da) (w 0x210467785690bfe 0xcbc2ad8ca30be6 0x15cc244436b807e 0x5cc2ff8cef06d6))))) (q (q (q (q (w 0x156c17382eb18f2 0x17ca1b5ccef065e 0x122667785ff151e 0xc3618683df168d) (w 0x170623488871081 0xc5c26680451081 0x30646518cd70ee2 0x11941ac803506de)) (q (w 0x70c01f849b0912 0xbe430189a5036e 0xa64176871d028a 0x31e41b585830b82) (w 0x15a443482e705d6 0x3e4197855b05b2 0x31e40b985ff19de 0x156c67782e705d6))) (q (q (w 0x3e41d9436b865e 0xb642e0867d03b2 0x31e40cb88690ad2 0x17fc67782e705d6) (w 0x1bdc197855b06d6 0x21021b5c32f0ab6 0x2b4511852313de 0x21a412b841719ae)) (q (w 0x181c45b82e70bfe 0xdac3da829f05f2 0x156c176871d028a 0x33bc2b482d9065e) (w 0x156c22088408767 0xcbc2ad8869065e 0x6342658880882f 0x148c2698925030e)))) (q (q (q (w 0x105c434895b0aae 0x256445b83b3007e 0x51417c86030c0e 0x15a416c849b053e) (w 0x1ed467782ed0e3a 0xdae197855b06d6 0x3dc6ca8bed0f3d 0x156c1b586f68767)) (q (w 0x6ec4c2436b865e 0x6c30188111192 0x30bc05380a31282 0xecc15081c719ae) (w 0x17fc24d87b5151a 0x2104434836b19de 0x21942b4803f0456 0x112053c32f0ab6))) (q (q (w 0x156c420849b0376 0x29460b41bb865e 0x224c48d4087810e 0x21e11583bb010e) (w 0x20440dd8a8f0cf9 0x33bc2ff8c2f010e 0x21942b4884110d2 0x15f2043c32f0ab6)) (q (w 0xec25281e303f6 0x2f9c4fe8d9505a2 0x29c0438cd701ee 0xdac67785ff007e) (w 0x15f41c78254814f 0x118c23281cd094a 0x1120ddc2d305a2 0x3e433e41fb98c6)))))) (q (q (q (q (q (w 0x33bc2ff80a70376 0x29e197855b06d6 0x31e20ddcdc30241 0x2a340ec81cd02e6) (w 0xdac197855b19de 0x156c420849b03f6 0xd2408241fb865e 0x33bc0438cd701ee)) (q (w 0x7ec01f85ff06d6 0x61c3148880810f 0x180c464820511e6 0x2a3415081c70146) (w 0xfc11580870f6a 0x120438e814d03f6 0x17fc24d80a712ee 0x15a41b58cef1706))) (q (q (w 0x156c420886910ca 0x2b9c66b4087865e 0x33bc2ff81310286 0x156c420856906d6) (w 0x25f435340a7865e 0xdac67782010456 0x1ed40bf886910ca 0x222a082c32f0ab6)) (q (w 0x155c1c084bd067a 0x147c2a18af919b2 0x220467a84d5180a 0xa040c380171856) (w 0x2194426849b1426 0x22dc301888d12b2 0xbf430489cb0c0e 0xcbc2ad88690542)))) (q (q (q (w 0x9564c4817683f7 0xdac67781fb047e 0x156c3da817b1082 0x5da0fdc569065e) (w 0x7ec10f8bb103b2 0x41401f8cef06d6 0x29e2b48087014e 0x21c053824d04a9)) (q (w 0xbe2043c36b19de 0x120a053c0cd0216 0x241c353830704f2 0xb9c0bf8087074a) (w 0x208c6af8418820b 0x1d0406c812082ef 0x5dc63b8c191066 0xbe4301889312d6))) (q (q (w 0x1bdc176871d028a 0x66c43485750532 0x2940fc8c7905b2 0x1f9c04382cb0772) (w 0x12841ed4177879e 0x4140bb808703f7 0xb2c35581f914b6 0x5dc2b68c9e82ef)) (q (w 0x3cc33e4177810e 0x180c44981210e82 0x29840a280a505f2 0x34414c81b70dee) (w 0x7ea12ac08714c6 0x1c7412a85750336 0xbac17687e718f2 0xb64082808702ee))))) (q (q (q (q (w 0x3cc0768bd4820b 0x414427867d010e 0x5dc5f08a6282ef 0x21c6c28087020a) (w 0x4dc02e8558820b 0xb2c25881d282ef 0x66c0b280871b0a 0x45c25b8c2283a7)) (q (w 0x15d40cd81d30a76 0x21c6c281f90596 0x3614491864a822f 0x5dc0d041d38a76) (w 0x119438987dd0e6e 0x14ec0e982ed0af2 0xec01f81170942 0x71c16581d90066))) (q (q (w 0x2940c381050ac2 0x15d414881651b0a 0x1fc3634117810e 0xfc0da81b9155a) (w 0xbac5ea800b0fba 0xac39b882f05ce 0x26544a680f90062 0xb640b2811714c6)) (q (w 0x15d414880a51b0a 0x4142b082b7010e 0x1f741ea8d548057 0x45e16c807f8e6e) (w 0x19cc3ab81371aa9 0x253408b80f90c9a 0x34416c82b7132a 0x1584043890714c6)))) (q (q (q (w 0x2940158299020a 0x1b1a0bbcbe1022f 0x325c0de81c113a6 0x31dc39b8d150fba) (w 0x5dc01f86ab0186 0xa64082856102b2 0xb2c0158277014a 0x3614176811703f2)) (q (w 0xe6461140c3810e 0x5de325853a82b3 0x1f7441c814513c1 0x27f4389881904f6) (w 0x21c2a085310af2 0x180a0e0c2ed05b2 0x51417c843b1b3e 0x206413d87dd1072))) (q (q (w 0x106400d41d38e26 0x1f7a0fcc60312d6 0x7e417c87db0a4e 0x74c095813115be) (w 0x5dc0e08c9f079e 0x2fc0b380330076 0x4142b082ed0186 0xb2c16c80a50532)) (q (w 0xac04381171b0a 0xee407c81648187 0x45e04380c314c2 0x241c5e382eb1a29) (w 0x78c0bf82b482ef 0x29840db8177006e 0x21c06183b90056 0x70608b81050ac2))))))) (q (q (q (q (q (q (w 0x6740ac84a11635 0x30c53081b7039a 0x5dc0e0802b010e 0x30c53081b7022e) (w 0x21c08285610056 0x1ef42b187e68057 0x14fc6d08a4e8187 0x54c13641058a82)) (q (w 0x1efc3e487d10f8e 0x2104658826c822f 0x158c42687fd10ca 0x14740ce803f022e) (w 0x30c05f8d6b014a 0xa3c67d82911aa6 0x14ea0acc02b010e 0x5642508105820a))) (q (q (w 0x354c67d8d6b0556 0xa4405280bf0036 0x56601580870186 0x12409889e310c9) (w 0x45c09781290ac6 0x12840ce803f159e 0xa2c0db82b51636 0x26bc061851d030e)) (q (w 0x56414c802b010e 0x151c65584de822f 0xa9416e817787fe 0x32c417c82fd019a) (w 0x21c28e87cf0ee6 0x5da0e0c3350186 0xbf406681ed04d6 0x297435e417785f2)))) (q (q (q (w 0x1d440bb8131029e 0x15442ab81c10ac6 0x18342d786970aaa 0x21c28e864512d6) (w 0xcd44d780f50186 0x10641e785fa829f 0x5ac07a8703029e 0x6c0ac82990962)) (q (w 0x26bc08b8297017e 0x128425c802b010e 0xa5c05f801b020a 0x56414c8087022e) (w 0xd402f815a820b 0x5ac567812f0252 0xa5c0db82b51636 0x564043802b135e))) (q (q (w 0x2fc6b58104822f 0x4160158117014a 0x6c21a8d6d1ab1 0xf9469684a0822f) (w 0x4146a9414f96aa 0x4160158cfb0056 0x4043a887bf0b61 0xaf40118159801e)) (q (w 0x49467b80cf019a 0x18342c585af05f2 0x4ec53b84190c8a 0x1d442d8415b815e) (w 0xaf4011800f0202 0x49467b80cf019a 0x1a842c585af0242 0x150467d855512b6))))) (q (q (q (q (w 0x56c1e783030a7a 0x26bc2258087015e 0xac0828cfd0276 0x7c15e815882ef) (w 0x48409280cf019a 0x33dc14b80a502d6 0x256c350858b0b5e 0xad467d81b70aaa)) (q (w 0xf9429e854104f2 0x4ec0bb801b16aa 0x26bc22580870186 0xac6a9810519fa) (w 0x25dc4dc41598532 0x12840b5832d0656 0x2d541f288710962 0xac4d780870383))) (q (q (w 0x5642168d6b039b 0xaac0bb41598056 0x33ec6a987a91ad6 0x349a0bbc02b0186) (w 0x87c275803f0146 0x1554350860d05fa 0x128429e842d0a82 0x5dc5aa83e5039a)) (q (w 0x33ec061813b0556 0x41467e89af010e 0xae0ac802b1aa6 0x4162a483e30a79) (w 0x56635e85630d9d 0x34419484030759 0x354a0bbc463150a 0x7366b780c302a6)))) (q (q (q (w 0x74e38485630e39 0x59a0f1c2ed06ed 0x3dc16b812b0066 0x73409881e3181a) (w 0x35a42b08c1a8257 0x31842b08ca883f3 0x73420481f90782 0x3cc62c412b8256)) (q (w 0x9564d989b8839b 0x2e7213bc0f709ad 0x4fc15942798276 0xa5e189830c8517) (w 0x2292152c4ab09bd 0xc444742b3859a 0xb2e09e8454856b 0x36aa183c0f30691))) (q (q (w 0xc0c1e9430d81e6 0x29e0a280a68627 0x9b2197c1431bf5 0x3e467c426d8882) (w 0xc36035830c8693 0x8a602582291669 0xdae20c8cc70aa9 0xdde168857908c5)) (q (w 0x23842aa801318b5 0xfa1c7c0231676 0xec355439980ba 0x22c64d43ad85ae) (w 0x334140826107fe 0x10ec05882a31406 0x1a5c32285f90b5e 0x15844ca43b392d6)))))) (q (q (q (q (q (w 0x2c0c07983d38cfa 0x18343a58cda87ab 0x14f42a085550d42 0xecc20c8d7b079e) (w 0x1474680843b0546 0xfc15b812b010e 0xac3cc80b107aa 0xbac6e243db84f6)) (q (w 0xf6c07b8a8905ae 0xf56208802b07aa 0x118c05380eb03a5 0xf3c234860d0b5e) (w 0x293c0278bbb0d42 0x13e14f80b1135e 0x17e417c82b90501 0x106432283b30c1a))) (q (q (w 0x13c2a0853d079e 0xa7c67d8d6b1ade 0x21c28e8d530162 0xf5468384110256) (w 0x158c3e4404f8056 0x158c3df40a7909a 0x2bb2201c7fd07b7 0x124c19b837f07f6)) (q (w 0x250c20a8555091e 0x181c305896b116e 0x354a19bc4350c06 0x13c06144178162) (w 0x10ec0ad404f87aa 0x112c1e78d5302b7 0xa840278cfd135e 0xf56061802b1a0e)))) (q (q (q (w 0x27a222ac4111ad5 0x8c00a815d04be 0x106c0f681a9012a 0x2ce41418281172e) (w 0x17e44b582fd15d2 0x1a8434b860d0b16 0x150422a895b0aaa 0x21c15083d50a7a)) (q (w 0x30c20180a70256 0x341c0278cfd017a 0x311204accfb0056 0x26021eac2eb05ce) (w 0xcc16a445581f2 0xdbc2328ac30af2 0xdbc3c0448381f2 0x216c60b88171586))) (q (q (w 0xfc22a87808913 0x162c59c80490912 0x2e5c53b864501a2 0x1d1c3dd8d01017a) (w 0x254027812b0056 0x28c2244c903079e 0x191453b860d01a2 0x1e9a252cb97017a)) (q (w 0x12f625287b711fa 0x2e945cb80bd119d 0x59225ec4bd0f46 0x14fc25084cf04aa) (w 0x15ac1a58355010e 0x9540b543559a02 0x135e6468124899b 0x21c29f84cd1a01))))) (q (q (q (q (w 0x21c244853d0ad6 0x1f7c47e87388913 0x137e20884351aca 0xeec54980d11769) (w 0x1caa28fc4350fd2 0xac5e145599402 0x1a842c58c168ad3 0x10d428f8555007e)) (q (w 0x147e3d187df017a 0xbe41a1825f0549 0x22dc30185530aaa 0x224c0ae82210456) (w 0x258c4e08b9f0b76 0x15ae05e805d182e 0x15ac01f845502d5 0x195c46a45838972))) (q (q (w 0x147c2c189790f5a 0x354446a451f8822 0x15a428f8739086a 0x12842a0812b0056) (w 0x12241cd853d0a7e 0x147e043804f012a 0x13922c1c2210549 0x2f462f45b1928a)) (q (w 0x17ce1c78b388b83 0x10742e9831d0325 0x25ac2c4816d1676 0x58404985ed12b2) (w 0xb6417c8a230c06 0x8c02c80d105a2 0xadc60b8b3915d2 0x11543a74093817a)))) (q (q (q (w 0xac25e8589807e 0xe6c04a804f0256 0xac0f7851f079e 0xfc22a876a83df) (w 0x13c095843509be 0x1f5a22ac489012a 0x1a5c59c838f094a 0x19144b5858b0bf2)) (q (w 0x2f422a8b9714ee 0x4ac043851d03de 0xf3c2448095056e 0x373c39c41ef8a3e) (w 0x25ac327874308ab 0x310c1e78c150832 0x4ac01581ef0e56 0x2f0c28f8489009e))) (q (q (w 0x9543ab41ef8056 0x1fa226fc3cf097b 0x2e5c4b5864f14ce 0x1afc01587a309be) (w 0x147e24487df086a 0x25ac5cb83cf0c4d 0x147c23484e50c9e 0x4ac04387df086a)) (q (w 0x147e01587a30912 0x25ac59c890f0835 0x10d432d864f0b16 0x11e43ef84e50bbe) (w 0x1f8c244812b08d2 0x1f6401587a3017a 0x137c28fc51f03de 0x11941b7875689bf)))))))) (q (q (q (q (q (q (q (w 0x2f40958a7701a2 0x1f6428f802b0f46 0x1f7a26fc4df03de 0x137e24484df086a) (w 0x10d4232836f0ed5 0x12ec191451f8912 0xc8c04b841c8647 0x147c07c876a8647)) (q (w 0x1ba404a8489086a 0x147e0f784890876 0x204c1e78dc311cd 0x1e9c66e8809094a) (w 0x122404a812b0056 0x174e28f84df03de 0x3442aa88cb15d1 0xf3c29e84630a82))) (q (q (w 0x2540958087094a 0x129628f84df0912 0x235418a83b102ed 0x14fc2a083630942) (w 0x261c2e9853d08c2 0x1edc6e18087020a 0x122428f802b094a 0x1d3a082c12b09be)) (q (w 0x26fc3a741778906 0x136c6df43638762 0xbf42ab82e1166e 0x18344b588b705f2) (w 0x236432d864f0ca6 0x14ec25084b906c6 0x1c1c08283cf02ee 0x12943a687af0f6e)))) (q (q (q (w 0x7bc244812b0056 0x261c2e9851f09be 0x41604a81e3010e 0x5de16c89890e9d) (w 0x1edc0bb898f0b11 0x254095865b0c1a 0x5de01584890542 0xa840bb83630925)) (q (w 0x1224095802b020a 0x4162e9851f09be 0x137c24482a10949 0x41601581050f5a) (w 0x15fc04882e11999 0x2ec05a80d5055e 0x23a409281230d76 0x1d343d288850092))) (q (q (w 0x116c31340918f5e 0x196c306858b0122 0x1eb4383897709ca 0xac04387b10f4e) (w 0x137c0f784890256 0x246082848108d2 0x1fd42c585f90be5 0x2e5c53b85270c8a)) (q (w 0x14f41e783e708b6 0x21c28e85550a82 0x25415b84110256 0x24415080bd020a) (w 0x335205dc48909be 0x16cc20d8023002a 0xbe459c8ae911c2 0x18342c585f912d6))))) (q (q (q (q (w 0x147405d86a10d2e 0xadc208812b010e 0x24415080bd012a 0x17b205dc48909be) (w 0x238417080230026 0xbe459c8ae91676 0x5de306858b0bf2 0x344442845b14f1)) (q (w 0x21c59c8ae90092 0x25dc04880950256 0x122405d8435107a 0xc1914363820a) (w 0x1a4c2f489370496 0x5c42c785850c42 0xbf40d4825f05c6 0x180c59d88e105f2))) (q (q (w 0x2f42dd88930b22 0x1a841b183238542 0x1da438a81770c8a 0x10d421c883b0fea) (w 0x4ac043851d0176 0x12040f78095056e 0x137c04882a1020a 0x5dc32d40bb8912)) (q (w 0x1fbc404870f09ca 0x120404882a10176 0x147426f810508d2 0x25415b812b010e) (w 0xbe2048c1ef0912 0xb8413084bb1422 0xf3c58f85471656 0x14f430b86390d22)))) (q (q (q (w 0x15044bf835f08ee 0x15541bf83fb067e 0x1a8427284930aae 0x21c28e86450cb6) (w 0x1cac0f7844b0256 0x156439d87310e5e 0x10d4015804f0122 0x27ac1e340bb8912)) (q (w 0x172459b858f0c6e 0x416239837f197e 0x124c08283c30e85 0x1cec398872509ca) (w 0x12a44924105886a 0x106459580b70976 0x188c1f983cf0676 0x6c42a0858f0a7a))) (q (q (w 0x25ac45b85570aaa 0xb84082864f0ca6 0x1cac04a82b7010e 0x10d40f7873b0e4a) (w 0xbe417e81ed0bf2 0x156439780bb0c1a 0xac02784890122 0x78c37f87390256)) (q (w 0x24604a804f0122 0xb8c05dc1a906d5 0xc8c17c82fd0872 0x224c32286a10c06) (w 0x1d6c0bb8a251a66 0x41605e82a101b2 0x97c0f681a905c9 0x224c30182f905fa)))))) (q (q (q (q (q (w 0x2f45128d3315d2 0x1c740f7c2ed1166 0x21c28e810504bf 0xa8404a82b70256) (w 0x12246bd802b0f32 0x1dcc0278091183a 0x4162b087fd109a 0x25415b812b04bd)) (q (w 0x30742448d7b0542 0xac0488799009e 0x97e2b0884d0ee6 0x11c41ad83d908b1) (w 0xdac2f586950496 0xb8c0d485c702e2 0x180c17c82fd05c2 0x224c32286490d42))) (q (q (w 0x1d6c0bb8a251a66 0x1ff4082825f01b2 0x14742b08773109a 0x25415b812b010e) (w 0x2f42448d7b0542 0x2443cc804f183a 0x15ac0c940d98056 0xc04b841d063a)) (q (w 0x174421885470496 0x170c1b586930bd6 0xbf40d4858f0b8e 0xb8417188930c06) (w 0x1fc5128d3315d2 0x3fc4168765017a 0x1fcc0bb86a10c8a 0x271c59d41058542)))) (q (q (q (w 0x12a452786ec82e3 0xa843f981770d42 0x97e043851d056e 0x288c02c82e113d1) (w 0x2f4150825f150e 0x97e41687f30eca 0xfc49c8c750d89 0x69c11982250d8e)) (q (w 0x35ec15080950256 0x13c60e80bd0912 0x364417802b0f32 0x16459c41a78122) (w 0x288c30185ed1126 0x2f40b782e305f2 0x104c1ee423381aa 0x256431d838f0126))) (q (q (w 0x1643018c511126 0x191405e89c105fa 0xadc15081770d42 0x69c12f409381a6) (w 0x34c06a82330126 0x147407f810501a2 0x25415b812b010e 0x35ec01587990542)) (q (w 0x1d940278c1d0912 0x24e04880d90fe6 0x24c082c1ef0e25 0xa8404a82b70256) (w 0x13c60e84891af6 0x20b43b2802b0f32 0x412049c09101b2 0xa8404a82b70256))))) (q (q (q (q (w 0x13c60e84891af6 0x20b43b2802b0f32 0x1022082c09101b2 0x180c4ac838f086a) (w 0x1a8416882d905f2 0x3643f9810502ee 0xac3cc84890542 0x13c0488c1d1af6)) (q (w 0x14740958095056e 0xdaa0f7c0d1010e 0x180c21c82f905c6 0x2e7c4498323034e) (w 0x3440f78b391382 0x24c4168765017a 0x5dc350864501fe 0xa8406c87f3020a))) (q (q (w 0x35ec01587990912 0xadc0278091183a 0x21c28e812b012a 0x10e405d82fc834f) (w 0xb8c44983230c06 0x1fc5128d3315d2 0x5dc32286a1034e 0x20b4049810501fe)) (q (w 0x2f406c87650fe6 0x1e646bd82a1183a 0x25415b84890122 0x21c28e802b009e) (w 0x123c204404f8256 0x1a4c1f2854707f6 0x6c42a0858f0a7a 0x193c34b85570aaa)))) (q (q (q (w 0x21c027801b0a3a 0xb3a03fc12b05fa 0x2d544d780918d52 0x80c0c984b90942) (w 0x170c2c385d104fe 0x21c027801b0a3a 0x21745aa8d028127 0x13c00d80870942)) (q (w 0x336c0a7821a812b 0x24c11a8225007e 0x29405980b90092 0x224c4ac81210246) (w 0xb84171821f00fe 0x4ac17c82fd05b2 0x3fc043804f0036 0x1fcc662407f823a))) (q (q (w 0x10242478ab908de 0x128447b8ca500a6 0x150429e853b07ca 0x29405980b90092) (w 0x250c09081230aaa 0x181c3058893116e 0x261c095807f0c06 0x1fe043804f0036)) (q (w 0x2d24049c0f902d5 0x2d5405dc121014a 0x1584350882d0b16 0x1fc42687c90aa2) (w 0x13c00d89870256 0xf94575407f810e 0xadc16f89af12b6 0x21c027801b0256))))))) (q (q (q (q (q (q (w 0x1a842c580ba81b3 0x2d5429e85410aaa 0x1fc3d0879907ca 0x6c4c3812b01b2) (w 0x1fe043802b009e 0x21c02781c10035 0x28c0018192820b 0x170c15285870ba2)) (q (w 0xd0c0d882e105c6 0xa0417c82fd0956 0x22dc2c886030aa6 0x48469985bb1126) (w 0x2d7426389bc8007 0x2744362414f8852 0x53c58d8b5d0932 0x23dc652805d007e))) (q (q (w 0x48409180a50092 0x26bc08e89870256 0x13c00d8087020a 0x28c539827e829f) (w 0x6c415285870b86 0x2cc05c84ab0686 0xb8417e80030aa6 0x92a001c2f905c6)) (q (w 0x6a469989250166 0x1a3434785e90b8e 0xc25783f70a8e 0xbe417e82e105c6) (w 0x224c45b85910c06 0x147425c814f0b76 0x1e6407f812b010e 0x4144d782b70056)))) (q (q (q (w 0x336a001c07f085a 0x2420a7c55309aa 0x26bc08e80ff05b2 0x181c45b814e8123) (w 0x254095809105f2 0x21c250853b0a82 0xc03f842d020a 0x2d240498b548007)) (q (w 0x158c05287650ea2 0x1d343b98d330ac2 0x261c095800302ba 0x21c015804f0036) (w 0x2d2407c864c8007 0x22c06686d880ff 0xa0c14081a90b0e 0x1c942fc85af085a))) (q (q (w 0x29403f40918e76 0x1474544872b0122 0x2464e1816a80ff 0x6a4066808b0b0d) (w 0x29414182811aa6 0x29c67e87510122 0x17e417e807f1a0e 0xb84171860d0b5e)) (q (w 0x15544ad86a105b2 0x14f4216854101b2 0x14741f28b55020a 0x13c00d89870256) (w 0x15a400180870056 0x2464c4816a80ff 0x26ba049c53d0ada 0x110404c40918122))))) (q (q (q (q (w 0x296c1d78ca504f6 0xc3416b83ad007e 0x102466d816b01e6 0x4ac4c380930a62) (w 0x255204ac087135e 0x107c652816b0776 0x269404a8423065a 0xb9c2b982f90c06)) (q (w 0x24c04882d905d6 0x4ac2508cdb0812 0x13c00d8569010e 0x35c41674091935e) (w 0x21c29d89af0ada 0xc03f8c1d0122 0x158438940038ad2 0x26bc1e0807f8e3a))) (q (q (w 0x25637981d28127 0xb640b58a8901ea 0x14f4216854112b6 0x24c1f28b55020a) (w 0x21c027801b0256 0x120426640938ad2 0x6c5aa83e503a6 0x1bfa04cc087009e)) (q (w 0x162c04c81e30176 0x10b42a085550d42 0xf945aa81050a7a 0x13c00d89870256) (w 0xc0498569010e 0x11040dd8cda8133 0x4ac204827b015a 0x307401587990ad2)))) (q (q (q (w 0xe00180990126 0x3e43ab40939af6 0x266001809305a2 0x14f404c85790979) (w 0x21c027801b07ca 0xc06180030126 0xe441aa84488007 0x6c1f2853d020a)) (q (w 0x3404049c087009e 0x24241d540038006 0x22cc0014099910a 0x24460e40a7935e) (w 0x336c680853b11fa 0x35ec043812b0ada 0xfc65289af014e 0x24452081fa8123))) (q (q (w 0x13c00d8a5b0076 0x26bc05382eb010e 0x26bc00180d105ae 0x26bc00180d10d56) (w 0x373c6f68c028123 0x250c30189a50776 0x2c0c04840a78c16 0x24600180d1135e)) (q (w 0x3343ef810105f1 0x1c54377860d0b5e 0x4ac2aa8bbb0d42 0x29421686f30126) (w 0x261c23184691692 0x1504082800301a2 0x6c04883e50a7a 0x354a05dc087009e)))))) (q (q (q (q (q (w 0x2ec1bb8d070546 0x2441f280930a7a 0x13c00d800301a2 0x26ba001c0870056) (w 0x34d2015c02b04a6 0x283c69b409198fe 0x2b437440939622 0x1bb405687aa8177)) (q (w 0x1b8c15587d481b3 0x4161768d8c8203 0x4ae57981bf162d 0x1ccc40380e30f81) (w 0x53e0e88dc681c7 0x17b20c9c1b515e1 0x15643a341a784ba 0x6ee59087a08363))) (q (q (w 0x1edc3f482a110d9 0x74615588d28383 0x1fb4372881b0fd1 0x7be3ef87d90fca) (w 0x65c4cb81bd0ae9 0x7ee0568962832f 0x35e2101ca5f0e71 0x204c37488171a32)) (q (w 0x2b43724233901e 0x1d0c02e88128497 0xc8e151881a84bf 0x341219dc31d0829) (w 0xd560c3818d16ce 0x7e41adc2a11445 0x8fc16c82ed1af6 0xa400182530f32)))) (q (q (q (w 0x2bec60e435f935e 0x309c09881f906c7 0x19fc30689a505fa 0x15f42828ae10d12) (w 0xeec6bd822b135e 0x309c3a4873686d7 0x180c65d89a508de 0xbb417b81f900fe)) (q (w 0xc5c1b582d90592 0xa8421384290a6a 0xa400182530f32 0x35ec1158d01135e) (w 0xb2666d84090776 0x4c40fc814306c5 0xa044ac891b06c7 0xeec16480a506be))) (q (q (w 0x1e641508409047e 0x26bc014800304a6 0x336c6bd822b1a02 0x35ec1b189ae8593) (w 0x128429b842086bf 0x7e4176835e86c7 0xd8c1aa41f9935e 0x8fc164893f194a)) (q (w 0x1e646bd82a119b6 0x10240fc8d0104a6 0xb2601489af0006 0x307c1afcda30439) (w 0x1ab21b5c9af0006 0x29a1bbc2fd0a0a 0x224c25587f31baa 0x1243018af90272))))) (q (q (q (q (w 0x8741bd8c1d043e 0x7641868c1300fe 0x32941dd891f020a 0x1f0c0c3815d06d6) (w 0x1e646bd82a119b6 0x10240fc8d0104a6 0xa44d7800304a2 0xdea053c2c9007e)) (q (w 0x24944ac8603183e 0x7e4164803f014e 0x8fc6bd8d010542 0xa400182530f32) (w 0x1242053c409135e 0x2941d882850be2 0xc54193892912da 0x1f0c1298799047e))) (q (q (w 0x2a41b18b1908d2 0xc20481f9014e 0x9ea09cc029135e 0x1240368c1d0156) (w 0x4e41c9838d0756 0x1e6411f8d7b123e 0x2a44d7800304a6 0xfa09cc0a70052)) (q (w 0x4e40c3835506d6 0x1e6405380a906c6 0x26bc014800304a6 0x180c0528580814f) (w 0x128429b80a3152e 0x336c68083550542 0x1e6411f836b007e 0x7e46bd818704a6)))) (q (q (q (w 0xa44d780030812 0x5c26a84968273 0x155c0d4823104d6 0x28c17e82f90502) (w 0x18342fc88b7095e 0xa8432d865311aa 0x336c68083bb1b9e 0x35ec0fc8139194a)) (q (w 0xc1298799047e 0x10b420489af0052 0x155a00bc15d014e 0x250c34b84930a26) (w 0x284c15085f712b2 0x7e466d8d01124a 0x29c21680171af6 0x8fc12987990812))) (q (q (w 0x5e00189af0052 0x29e23283e908cd 0x1d5a09cc0450fbd 0x345c40941a981ea) (w 0x1ecc05e873e83f3 0x1e842af87b88593 0x5f40c08ba8864f 0x1df413343558306)) (q (w 0x99e04380290902 0x1f2a1b1cccf0f79 0x1f621b5c82f0aca 0x2ca21c6c7e90776) (w 0xeec3e8438f86e6 0xeb609e8d288727 0xdcc48f816b0a7d 0x18f21e0c8a707ca))))))))) (q (q (q (q (q (q (q (q (w 0xdf61ce837d0602 0xb2219bc33705f1 0x106420a8b9717de 0x205a164c41518da) (w 0x14641dd880f180a 0x373c4bd833a878f 0xf760ee8b4a87b3 0x2bba005c00b1095)) (q (w 0x1d1a1f3cc051256 0x2fc1f4c6d90556 0x6b21f9c2990522 0x94401441ad867a) (w 0xfde4bc8794867b 0x1f9c3da8a1510d1 0x1f9406387ec8827 0x32cc16940c78fd2))) (q (q (w 0x10c611f8002883f 0x10e62678317184d 0x146222cccd30f55 0x6b4247445b8456) (w 0x193c17d82f90922 0x16e444985b50c06 0x28f405441ad85be 0x37c0e485848153)) (q (w 0x91206fc29b053a 0x94400140b7816e 0x21e428d41c9810e 0x1ea122c343068a) (w 0x16844a18dcb020e 0x5343724107878a 0x1c521a2c6d70dde 0x289439c4145828a)))) (q (q (q (w 0x364c18a44718f5a 0x2c043de4483956a 0x24d414182470092 0x91e056858b0bf2) (w 0x24740eb80470d7d 0x124c1d887e9071a 0x15743ee82470cb6 0x1e8c3f684410402)) (q (w 0x11e37285211786 0x148c0eb80490c1d 0x27bc1c6855d0fba 0x75e1d885210d42) (w 0x144123c34107f9 0x33c06682830026 0x16bc2fc89350242 0x123c1bf81d70b16))) (q (q (w 0x1d543eb87e10926 0x75e05685210882 0x27bc4f6881f11c5 0x22dc49a8cf70502) (w 0x194c2c585af0bf2 0x11c01f81d70cb6 0x1d543eb8521015a 0x1e8c3f686e50882)) (q (w 0x15cc18340479786 0xd405f83b91b2a 0xee46ce41d79246 0x75e3ab81d7017e) (w 0xa02183c05f0ead 0x6a405443b99786 0x134410880768153 0x21dc3c5849f0066))))) (q (q (q (q (w 0x1de1cd83170152 0xf3c3ed8ad70839 0x32240758467147a 0x259432784910262) (w 0x1dc1d0862f134a 0x1afc1de84690092 0x24642ee40778fbe 0x12435f807706b2)) (q (w 0x119418387df08d2 0x6a43ab8991006a 0x19544e580c680ef 0x11942348491193a) (w 0x1f7c53783b106da 0x31e01887568153 0x28740a442118de6 0x1143d143078092))) (q (q (w 0x1cbc43b83070913 0xc1e3ef84b90822 0x2a418b81490911 0x18c0378917007e) (w 0xf3c3ab87df060e 0x1cbc02480c70422 0x1052108c4b900ee 0x32842dd89651b36)) (q (w 0x5243d181a10f7a 0x4d401f80a9062e 0x1241cd806300de 0x1c2c25c80770e5e) (w 0xd423383cf0422 0x1cbc06b8da48153 0x30340a443078e16 0xc1c3de8a630f46)))) (q (q (q (w 0x119c1e780a910ee 0x1cbc0248033006a 0x84425c841100ee 0x1d5a019c0c70eae) (w 0xcc3f2849f141e 0x28f401a87568067 0xce01987db018e 0x140a03bc0631939)) (q (w 0x10a054c4fd1202 0x84086801d0b36 0x1ec12280cb070e 0xac200ec1e900fa) (w 0xaec17286bd08de 0x1b2c3608b570d6a 0x98c16c81e9003a 0xbf417d84930922))) (q (q (w 0x250c2d1860d02be 0x8240c5818f0d0e 0x1ac402486890b2e 0xcb41b88ac4803b) (w 0x303c18a402193f6 0x10d420a40438802 0x1b44025874280f7 0x218c59e883e80fb)) (q (w 0xac01440c79042 0x32e6bc86ee8057 0x12dc2588aa30051 0x1f243df8b56821b) (w 0x262c10382bd02be 0x196c2c581230b2e 0xaec114418b891e 0xb0c6f5418f8586)))))) (q (q (q (q (q (w 0x1ce43e38de50423 0x8446b242299086 0x2222108c18b1ab2 0x1cfc4778743003a) (w 0x8a40e382110e8e 0x7601f80491466 0x13943ea8de50e8d 0x84610385e51286)) (q (w 0x1b543ea818f0e8d 0x62c15d872c831f 0x8440c784351316 0x5f40c08cec8317) (w 0x916513803e831f 0x19a2158c22b1579 0x15cc596430791b6 0x59c0b58502870f))) (q (q (w 0xa41b683870803 0x10021c3c293010e 0xa4c043802906da 0xa404383871176) (w 0x3e435c42938526 0x24521c3cb2d03be 0x158c5b74489808a 0x125e425816b0ea6)) (q (w 0x125a24cc2930911 0x29a252c29302ce 0x37c46c9803111ae 0x17bc57244a986de) (w 0x6c18b803f08b6 0x28344db85051ac6 0xc42a683b111ee 0xf3c23289bf006e)))) (q (q (q (w 0x128c2548a1f12ee 0x21c1aa836311f6 0x12a6252836f0526 0x562257c78b1871) (w 0xec42ef8a950096 0x4dc4df8d6f022e 0x30c67d8cfd03a6 0xdc018803f095e)) (q (w 0xad41f180d101de 0x1734453846108ca 0x6a025c36f0526 0x34bc01f8a330316) (w 0x2b14024806300da 0x5340228329110a 0x25dc24081d31ade 0xdbc14980030186))) (q (q (w 0x1294254804b08d2 0x8a400e821082b3 0x11a424080770662 0xfc03680630092) (w 0x2d2400ec01b00de 0x23ec24f80310066 0x30e422e8a4680ef 0x127c03b8c250756)) (q (w 0xa4c025815911f6 0x1de25484a506de 0x60425a84fd19d9 0x1dc0c184b102fa) (w 0x1de252829306de 0x25ac20a843b1a21 0x14e400d867f079e 0xc5c2a48b190a32))))) (q (q (q (q (w 0x2cbc1d780990762 0xfc282890d0456 0x237c6f08a0f09fa 0xa4149836b0d9a) (w 0x129403b802b06e2 0x56424f848882b3 0xa4c03b802b0052 0x5661b8869a80ef)) (q (w 0x145c0c5ca370839 0xfc29c822b079e 0xc5c22384d30036 0x2f045e28b6709d6) (w 0x2c0cd892d1a7a 0x1dc052849f125e 0x1414014836b0d9a 0xa4c015890d0a1a))) (q (q (w 0x212a005c2930912 0x2c24c8b1306e2 0x2e14980290056 0x364c01983950039) (w 0x23ec24f89771be2 0xa4c025836d1702 0x1294005836d1702 0xdb464c8a40803b)) (q (w 0xf3c0c5845a8337 0xfc18b8a1f1ac6 0x28346f883b10a0a 0xc4521854d056a) (w 0x128c0cd801b014e 0x129447d801d06c6 0x294149836d1702 0xe9a00ec00b00ee)))) (q (q (q (w 0x35bc02283291506 0xa34149804b12ee 0x2c03b82891a82 0x224400e80870006) (w 0x21c001824f031e 0x2d3a005c293003a 0x61c044401d80de 0x87c11584848097)) (q (w 0x62e43e871480ef 0x7640e68a550619 0x262407c833c8337 0x1fa0e6c2e705a6) (w 0x8740da8ce10c8e 0xe407c80311852 0xd469b421183b2 0x284a114c1d90a02))) (q (q (w 0x1dc144c21d030e 0x119412980350e0e 0x8fc391807f010e 0x338411481d905ae) (w 0xb4c17585710ae6 0x66c60681cd0422 0x356a0e6c71903b2 0x140410e82190a1a)) (q (w 0x74c38983731932 0x73438487190aca 0x8a60ee81d28423 0x8a2108c1cd0422) (w 0x1140d14229839a 0xf741b9878b0527 0x15940e987210e26 0x5ec0bf82290abe))))))) (q (q (q (q (q (q (w 0x1c540e687090422 0x1c6c18e83e6839b 0x140c3c58505092a 0x324c1b987110a02) (w 0x157c2b287210e26 0x846391870903a6 0x1e2c2b8803905a5 0x2f6424942299342)) (q (w 0x21f44c7860b1286 0x1c541dd81cd007e 0x10f468e8506839b 0x2b8424981f3070a) (w 0x182430589cb1286 0x32ec6dc82fd09b6 0x1c3438b887d0456 0x1c544d881cd0e46))) (q (q (w 0xb9415d84f08663 0xbf457082a703e6 0x196c32a860d1396 0x2f641588dcf09ba) (w 0x12e40c5891b1192 0xcc413e8715008a 0x73439187010e2e 0xeec38a418b8456)) (q (w 0xc4144418b8316 0x26241698c0d047e 0x1c8c38c81d90336 0x74c0ee82108337) (w 0x1c1c16c819b0423 0x66e0e6818b0e0a 0x1acc012859303a5 0x1c140cd821f046e)))) (q (q (q (w 0x3174610419b8316 0x304c10f821103b2 0xb6438a8045033a 0x66c0c58705039a) (w 0xdc403f418b8e16 0x63449f419b86de 0x262401f8c0d047e 0x15c438d801d022a)) (q (w 0x1c240ef85010452 0x1c4c03f80290aca 0x2c38589b10e0e 0x1fe0c5870f0336) (w 0x140403b8c0d06ed 0xeac01b80f50762 0x26c438c8c991586 0x1c3c0cd800b0e16))) (q (q (w 0x2fa203bc07f0316 0x3e42328ac30ae6 0x66c03f807703a6 0x1c7c0c5870f0e32) (w 0xc5c024814880ef 0x62e11b8af880ff 0x66e26581c31855 0x139a03bc0770ce5)) (q (w 0xa4a0e2c357038a 0x5c459c41cd8372 0x18342c585f905fa 0xbf4025892482e3) (w 0x5c43228b968097 0x84655780a282e3 0xa260cf842316a1 0x308418681d913fd))))) (q (q (q (q (w 0xcc605686fc8527 0x12c4475806d02d5 0x292c07a816a867b 0x2b8c041435787ca) (w 0x127448f408382d2 0x83c35743778cee 0x1664423420f8092 0x2b6a1d5c7ad0dde)) (q (w 0x26fc32f43dd91f6 0x373c23483b1102a 0x250c24783e78926 0x54c3ce80a30c16) (w 0x21ac22087eb0556 0x2b460b44478df6 0xa4223886e88b7 0x10d420d4447908a))) (q (q (w 0x11a434c4485863a 0x1226233846306b2 0xd643278db308c1 0x34409187751126) (w 0x99c4dd44618912 0x126648d886e8913 0x1612252caa70fa5 0xb8c45b893709ba)) (q (w 0x1c84303868d05c2 0x76c54d8dbb0ace 0x1fac1558489056e 0x21bc37d80290896) (w 0x13a422388550ef6 0x19e2254ccc110d6 0xa8c14143818702 0x10ee21d89a8895f)))) (q (q (q (w 0x12403881230e89 0x377c09044bb888e 0x2fcc24944bd8976 0x205425d83cc898f) (w 0x6b44a383b10776 0x11a424088450e42 0xadc42a88010ef6 0x6b601487eb10d6)) (q (w 0x27a1e6c0690799 0x7d42d3810f0116 0x373c2838cbf0882 0x182c2da89431572) (w 0x1adc16284730c0a 0x1c844dd894705f6 0x200448d85fd04ce 0x96c3f5886b10aa))) (q (q (w 0x211415b886f09d2 0xf3440a8d39013f 0x43e15b886b088e 0xf7c1508337104d) (w 0x1ee42548845079e 0x205400585df1156 0x6b408783b1013e 0x2154400802910de)) (q (w 0x21c12d87eb10ae 0x27e10f823d174e 0x140401483730cbd 0x27c0fb81ff010e) (w 0x15f445b8de2813f 0xbcc3dc86070a0a 0x99c4b982fb0d6e 0x5e40bd84470952)))))) (q (q (q (q (q (w 0x21ac43787eb108a 0x87c4358845078a 0x111c11d86d3037a 0x27c10f81ad056e) (w 0xaf4252409f810e 0xb640688447010e 0x39601180e4821f 0x111c11c823b174d)) (q (w 0x7d61378974835b 0xc94582800106c1 0x25fc31e86170c4a 0x2ae421e847509ea) (w 0x272c4a184930922 0x180c304860b134a 0x90432f426f8776 0x9bc40a8447010e))) (q (q (w 0x99c390886f10ea 0x330442a88010912 0xa4225808709d2 0x95a120c4110fd6) (w 0x67420742c58016 0x19dc13882570cbe 0x30f40ed8bad042a 0x111c04380290482)) (q (w 0xf64430424190d6 0x1ee400584eb102a 0x215440083370542 0x3532179ccc1088e) (w 0x33042728dcf08d2 0x21d2192c029010e 0xf3c192865b0c1a 0x21bc244886b05e6)))) (q (q (q (w 0xf3c4a1832485e7 0xa6417c83370c16 0x330442a880105e6 0x1392179c86f0912) (w 0xbe4305894307ce 0x17bc43582f3054e 0xa4660848910de 0xbce12088270fd6)) (q (w 0xbcc50d83490cbd 0x111c04380290482 0xbce1dd886a8483 0x6b612082e70359) (w 0x5ee0fe817b0479 0x14144d283211339 0x1fac02486b70932 0x111c0bd8ba71a6e))) (q (q (w 0xb6410f80871982 0x90417981ad03fa 0x9c4162417b90d6 0x5ec40a88bd0cee) (w 0x5ee22380870052 0x111c0bd88bd154d 0x1faa0bdc029010e 0x87c66081ad85f6)) (q (w 0x250c26342718482 0x330408782710c16 0x9bc435410f85e6 0x182c4a18493086a) (w 0x13a466088551002 0x1c84014844b010e 0xbcc0bd886f04ce 0x9c415d809e85e7))))) (q (q (q (q (w 0x1f4c1208cc1021e 0x6b2087c2f302f6 0x128c25e88930c06 0x27c0e382bb0a06) (w 0x90410f8cc101ae 0x5ec13387210fa6 0x1ee4014808706da 0x27e08788150016)) (q (w 0x1c461280f50cbd 0x43c40a809f0e8a 0x111c42b80870052 0x106c4ef8492813f) (w 0x16ec44989650c9e 0x27e04f8844821f 0x2efa0bdc1fd18e1 0x2ef40eb407180e2))) (q (q (w 0x31940bd82ce835b 0x311a0bdc19d042a 0x8543f181bd050e 0x2f5a0ebc1db033a) (w 0x4d41df86c91356 0x1844c182ed0d7e 0x2941598c31154e 0x1f6439781d716b6)) (q (w 0x230c3f1835f1772 0x4d60ed87e9033a 0x19dc0bd8a0b0ead 0x8f209ac1db026a) (w 0x2f240ce82150c8e 0x26dc01a806118ca 0x2e54269820e83af 0x75e0eb8756841f)))) (q (q (q (w 0x75e0eb81dd0ead 0x13ac10a81c3039d 0x7fc4d041c3833a 0x70c0df8ce9176e) (w 0x6743f18bc5049e 0x1e1c09a836303ae 0x1d5a0e1c087026b 0x1e1c0ce81cf9826)) (q (w 0x7f448380c283af 0x4d410681bd047a 0x75e0eb87870386 0x75c0ffc5750185) (w 0x70c09a8787033a 0x8f40de81fe83af 0x26dc0fb81c3026a 0x1e1c0ce81d70436))) (q (q (w 0x2edc127800283af 0x4d43c382390476 0x6740e781d70386 0xdc400b41358f0e) (w 0x2f0404f41c386de 0x11ac236897e839f 0x302c6c5834483af 0x27a0fbc6b10dde)) (q (w 0x1343d341ff96aa 0x504423420d8d76 0xeaa0a0c7470daa 0x2e1c41f884309aa) (w 0x2c43db423d908e 0x14fc04f42418df2 0xf3c24a852d049f 0x13fc1ac894884e3)))))))) (q (q (q (q (w 0x1346ae42f389fa 0x1e0401c8ac48643 0x4cc3914325865a 0x25c17185868267) (w 0xbec14e829b07ae 0x180c3f68285083a 0x16ec449859112ca 0xc5c05e8ae91a66)) (q (w 0x8741d787bb030e 0x20a409988390e46 0x3b40378039056a 0x1e04192874701f2) (w 0x3443bf8859055a 0x25e5d6821f056e 0x128c2ad8bf510d1 0xe400e81a1013e))) (q (q (w 0x25e04b87810736 0x5d2099ca9f0f01 0xb4c61b81fd03c2 0x25e04b813314aa) (w 0x64c5ad8287186d 0x272c318820e8267 0x4cc05281250b7a 0x124126886d077e)) (q (w 0x18436a813f043e 0x80409a806b0e8e 0x267451e8d008267 0x1adc05e85051052) (w 0x21b409f83bf08ae 0xd410f86d50fda 0x205c10e821500c2 0x1d1c16982d9012e)))) (q (q (w 0x1eec42d8a55061a 0x24c680417594c6 0x25c0528a3b0a6e 0x64e4b086c88127) (w 0x2f44148a3d0125 0x8fc40b813f0326 0x2954186874705ae 0xd40c387bb10b6)) (w 0x6d401286d50432 0x25c0ba8a630346 0x9616b891f0fda 0x938052)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(4,14647012050793696149510),(5,1695927),(6,96217938911248),(8,1271282688770091462077457424766480533688680471),(11,15705260247),(13,1753174),(14,8486434621845811880075),(16,1058472920455176367),(18,73450729886131977752625272),(19,239478555724302879372056982676053456799775627191435274),(20,1982682),(21,15705260215),(22,1058472916629209118),(23,111611974123661),(25,1094503916765306944),(30,134706483552362),(31,1425454),(32,3735528645998027023593271840337698645522653198),(33,8966176092744169758924),(34,15436537953),(35,8670789433004099371039),(37,53175407729985312266331972087153311776),(39,15704932439),(56,69823804974932690222702735),(57,102815075917981),(59,1277980),(61,12618117935304398225478),(62,711647913478316047),(63,60149335686491133622616095),(64,118211593429015),(65,66497783087353573571510412),(67,1982698),(68,747675611052908593),(72,8043618171432042995739),(73,69521278250526663905591416),(74,8634062630275668721692),(75,932347938948333688),(76,8744783628215493673102),(79,1982578),(81,11806425149669892284448),(83,1089991520709853338),(84,581900130225930512271197724686),(85,2398324455051618361358),(91,11437373171306787553299),(93,927784407883046935),(97,15704997952),(99,12987543773460409483296),(101,299615645461927812931042795552),(108,981884780364947479),(109,123615100291544634567647238),(111,64473683330876377718920003313610309666),(113,8043708259925788049435),(114,282277532887434866873424109583),(128,102258943934521),(129,130568453148416927244681254),(130,12550791325),(131,8701433523733667265032464413892622),(134,125908712644791),(135,710640149700285549333606301718),(136,15772115115),(137,463043376060961994285355622414),(138,1058449279075737739),(139,1053959973032108121),(141,7932924206644854997131),(143,1967611635298214628990811881299983),(149,1040455770481967273),(150,968374535937319057),(153,38385251642025489032279252922614612047),(154,127005874454574),(156,15436537920),(160,86871083253793),(162,702614322790277145),(163,1058448728514576522),(164,26297162157928485549760526),(167,71032878224385271357874344),(168,1179681),(172,1062978718568669323),(173,3772827794972758805009603550765081),(177,194621209395299),(178,1368202),(179,1400970),(180,102266796671155),(181,1859722),(184,217903744076362339420958097439),(185,1384586),(187,589388002770738417019819339684221330645021),(189,69823841746828046554751146),(194,1040455770481934478),(197,34155991687204313848086545),(199,128658229903540),(200,4464630027627306311705),(202,10847144912192706764806),(203,8966176068551893704873),(205,127008761127078),(207,1040455772025569454),(208,133603213631566),(210,126456052433063),(211,282270278373169389826809610246),(212,120407194820672),(214,968376736504078400),(215,15436537968),(216,100066161795102),(221,102266795671609),(224,12214730809),(225,118211393183883),(226,1908873),(228,15705006261),(229,10994736881380184383498),(230,126455045496929),(231,1058472919313989746),(232,299615645461932312132623532057),(233,128655343976476),(234,129207784399021),(235,117269494288334069109948482),(241,120409074057373),(242,8633913992245169733770),(243,117659959279639),(247,1035941168288301088),(248,279800745413397015364444094489),(250,8523229028602338467990),(251,4362346520),(252,1035941171509780551),(253,195611453197918226425913270297),(255,1017933926738837618),(257,927828391099752463),(262,7600878292668978028559),(264,279803768576604373966018437152),(265,981886983952146465),(273,4766908521144122233101272555454486),(275,986406528176349339),(276,8966176092741417910411),(278,129206173802666),(279,102816619552880),(281,69520835123291595051753504),(286,1035927976296505391),(288,100063075033111),(290,93469830922286),(291,136128400686889749762659555718424179056646),(293,35188063330327),(295,124258908258418),(298,1053963273782313099),(299,133053122248883),(300,8929264587446643253417),(303,927828392173494287),(306,12214345785),(307,16241868957),(308,102814874558576),(310,164715609380834053906844411840907626881046),(311,3579434319807250371930050466904268140743753757),(312,97863179329587),(314,8966135553749580988598),(315,73148683042805687247954059),(316,2398324453952106733582),(317,15705260056),(324,601708682897674255939212263575),(325,2398328957002448101393),(329,8412557566959812821131),(331,120410953392282),(338,277330306866150144393750085666),(342,102815008776312),(343,11806461178465904492561),(344,279805884528870633537433624608),(345,6899906540717217112215),(354,133054799970483),(356,846820507706706249576388157522),(357,436899197472727065),(370,247606446115881701997610811420),(375,103915124400186),(376,98967590600816),(377,584378731272890501937238499342),(387,64681995983901793487945753),(388,14794739153262386675778),(390,8412557569709665673355),(392,73148682898672905106964619),(393,2332724718724998253256490438705158),(396,33615875857147258226051416261281351975910085296162),(397,15053002578592818323462),(399,1089973926376063130),(400,100949475365900790123454481),(401,299615645461932311582196629529),(403,133053390700598),(407,18777373921610477701906416211834716191),(408,65974388908055),(409,579425459663930110100766834826),(411,1349350269887736204471605127866178319371632672),(413,12618036865563303231567),(414,69823841881953629843873951),(422,1094502817254269082),(423,963872582959571002),(424,119311039037584),(425,126458468450406),(426,16242221242),(427,8966140057349208514719),(429,36572404390318332344270870),(431,932343540901822630),(434,129206509478058),(435,1035945575932575886),(437,15369715898),(443,8670811983992216346778),(444,702614872478982169),(445,96720965439677298989531168),(446,55497419007054343473973257905663180870),(448,269902968788146322503121567778),(449,11437274089914821189654),(451,129207314636939),(452,29319845686869884500394006),(453,8634058125027579117706),(454,113256207884352),(455,8966176086146227085451),(456,133605092925618),(457,837722862441324602),(458,8966104026902922125513),(459,1058467422225785007),(460,95662813470735),(466,1094478076094898315),(468,8486470661088459538544),(470,255044967790932804961032200217),(473,849263441162063704976221536281),(474,123314603015258981840576578),(476,1396215943734378518),(480,1094503916833038551),(483,111229661834623443360555056),(484,100949475365906288218857546),(485,1058470171944280203),(488,133605830910133),(489,1053945127813472394),(490,124807254859944),(492,279805582297415733729571758112),(493,12483125315),(494,71032804635591001771557038),(500,86865781137438),(501,1499274),(502,788217906391629969),(503,1072087206259336866963938205728),(505,7932924208287813410846),(507,113647513509919432215298102),(508,981851246267523162),(510,16617236399593237087901235419493253126),(512,15772237962),(513,15704997955),(514,133605831123122),(515,279803768576604364068803043350),(516,15705260128),(517,57128054056024804384047118),(518,8782716688776668839248514517295126),(521,11806970149549589790752),(523,1053944573225000983),(527,65893393987035604224016527),(528,1040450275608510671),(536,1916979),(540,827014072463315075702471385119),(541,12618117929805699014681),(545,2434136767347830231678982132613144),(546,1777878),(554,106391301806169801298804766),(555,34155069282443883503075345),(556,8043618185727237677083),(557,86441110935733452277014553),(560,542281209391555010140188172302),(568,450657930411919904025178538010),(571,247616118703174372530829410332),(573,8412701696994047139994),(575,1058460275534078091),(577,8670996655769617293516),(578,103367622153040725921095702),(579,1292580927314640918),(582,4665484102188652763256395961466894),(587,113811937116298),(589,16242262243),(590,1058442130840871051),(592,15705358563),(593,16242229475),(599,11437526291493953937430),(608,36574175471422335722389542),(610,463043377573595008880301309966),(612,127008761389254),(619,279803768244540444497489870862),(620,85769423691809),(624,297137347494716231541116469282),(625,891425031574052344718489354278),(626,12987052816778924843040),(631,71946493708433412669367604883407241247),(633,8966135553199758074039),(634,500915750973232424705161973518060919259202),(635,1058466322915647503),(636,130305953980587),(637,14631256171),(643,32947139713123221101887532),(644,36573843362462369485094944),(647,113810124955694),(648,11437508310082001494038),(658,93696068076206599713513494),(659,542278793642921171429886263318),(677,100617260548234),(679,111225640025567413313937456),(699,1103512213384478890),(703,14351864145614343323654),(705,2271889873847502041422045460684834),(706,14315123789751604543522),(707,2312442300355490579888528234397714),(709,3547423),(710,15089733908562725388294),(712,3449143),(713,1058442681200550027),(714,3514655),(715,3547439),(716,4464580488031405129753),(718,1072111387911702669827462397966),(719,1058466321506099357),(722,3318037),(725,3449113),(726,3514649),(727,3547417),(728,11843354684208932642848),(729,188030850195478),(731,1058470169058599051),(735,12214599737),(736,103366957998188231465033759),(738,14647165183078376472610),(740,14499591248083033849922),(741,1783488131715776570),(743,3186983),(746,87421711687819),(747,3186987),(749,86864707313694),(751,1026937277300465809),(753,3481903),(755,26599578134329822517215302),(758,282270278373146871828672757766),(759,133055269781593),(764,3547447),(768,1130563),(774,3547457),(775,16926990841650492131713038),(776,1062978719374221482),(777,1837531327244222522),(778,118211728785558),(780,12215115830),(781,15052993570294320398402),(782,3252579),(788,127008761258150),(789,3252585),(790,113262180851790),(792,3481935),(793,3514703),(799,846779545021571226),(801,113254932553775),(806,10604331038),(808,8560329705972183711912),(812,10847144907794660253719),(814,15436169318),(816,1130608),(817,1396207697397170198),(819,23879015370789649801011222),(821,1589806406348177440),(824,119859251167286),(826,127558851551271),(827,1058448728716075162),(829,981870487184056384),(833,1508759207657734176),(834,1441253589946597408),(837,3383667),(846,10588940058399664103456),(849,1026919683100868776),(850,11806208973589243494429),(865,1089973926376087722),(868,10551893412126692392977),(870,14631256128),(878,1130520),(879,117570471175457090184601610),(885,1589895470011703334),(889,120410617389210),(915,102260554784826),(916,9261752407),(933,96718234826095207838384153),(935,12214943798),(937,12483379258),(939,1130560),(943,13825556558),(944,153824247165813226898073070772647151149090),(945,963869287847886934),(947,8486213898727913283599),(949,1130592),(951,1876106),(952,12322780866295170981919),(954,24181431311140196295327758),(956,23879015370781403396653070),(960,1130616),(962,819708462119526429),(965,1094503917571096746),(966,10884029392041627942946),(967,57124143269711187126960142),(968,1042418959786412277015595376678),(969,927841585306673206),(970,113647513365766309310562358),(971,1058448728715944075),(972,128657491673142),(973,767592344306962147308412084274),(975,1053945128820097162),(993,15705350362),(1026,270367),(1038,1801504180029521972),(1051,15369224225),(1061,14631256202),(1080,1094495120471548102),(1081,8670965121224363294874),(1083,1035945575864393792),(1085,12322934001327489499206),(1087,66527970205753),(1089,125359158403281),(1090,113813011112078),(1094,3383655),(1097,3383583),(1098,2629919),(1100,26599578080260235488075790),(1101,34155733468823776454246414),(1102,126451421356128),(1103,15435874393),(1104,8486047271590759768153),(1105,19647258394225192691089440),(1107,1094495670428688586),(1108,917593),(1109,1058466873409683663),(1110,932353985255563403),(1111,2941215),(1112,19647110820264355939172366),(1114,13825605713),(1115,3449209),(1116,36574286196933771651383344),(1119,986403780672577675),(1120,837722313356206107),(1121,1058448728514674830),(1122,14508844018487257410486286),(1123,1094503917638443206),(1124,3383599),(1126,299615645646426784365235789894),(1128,1697910392007360544),(1129,299615645461932312132019552281),(1130,36574286124865180886564896),(1131,1040450275608486038),(1134,8080642281021287686286),(1135,14631256184),(1136,11437373169657520209951),(1137,222109201236019),(1138,119859250970654),(1142,1035907085978312785),(1144,3481959),(1145,11142297321521979711530),(1146,8966153550553756844182),(1148,8966176092743230144678),(1149,8670996659618042208395),(1150,463043376061025054576750100511),(1151,129207784661197),(1153,729175),(1154,102815746203675),(1155,1094478076094898346),(1157,85769423659067),(1158,14631256176),(1160,963869287847886937),(1161,14630649915),(1162,14631256160),(1163,10604380193),(1165,1020099166546597742856454406176),(1167,1466506),(1168,103916399476769),(1169,968374535870169230),(1170,11437526296992653131814),(1171,13577348635934796931113),(1175,1094503917570941109),(1176,113811198828682),(1177,14508844018487257410519054),(1178,10551974489564368805902),(1181,19647258394216945615552526),(1182,102816283861146),(1183,279794095989347741577211330592),(1184,279798327561762288056119066655),(1185,3514721),(1189,1292586425543950368),(1191,1062978719843836079),(1192,1040449725382910154),(1193,120410416455834),(1195,12322933991431280402446),(1196,3383607),(1197,36574286084320138514333728),(1198,2629943),(1199,19647073926779507122053142),(1200,1292563332980850710),(1201,195611453197918226425913270294),(1202,3449175),(1203,100953275899579284265820174),(1204,26599578080272879938953242),(1205,3383639),(1207,2547999),(1208,297137347494756763937762803746),(1211,125359158419656),(1212,117659958714422),(1215,14315123807345938333762),(1219,16309330098),(1220,103366643826827),(1222,986391133402873998),(1223,11806425149670160719904),(1225,8929210537655118815371),(1226,102815008776282),(1228,788217356300238987),(1229,842269348257251467),(1230,1062978718233223343),(1231,932341340804694166),(1232,1094504467595583658),(1233,19647258394225192422604814),(1234,3383631),(1235,279803768576604378913216659487),(1238,2941271),(1239,15705260218),(1240,819740898450939932),(1242,12618009843414642122777),(1243,1040432130981970062),(1248,19647110820264355939139598),(1250,96768164479022),(1252,14508844000472858901004302),(1253,3481969),(1258,8634062630277010899082),(1259,8486484158686758821927),(1261,103366643761203),(1262,1544801199621603384),(1265,34154552733070276633559054),(1266,16624574905800796888285198),(1270,13872496542212319518776),(1271,13872496542762679066649),(1272,68916852360328629752225946),(1273,19647258394225192691040270),(1274,1441255788969918496),(1275,35737953558552),(1276,4362543159),(1277,127008023109770),(1281,13872496542762075086873),(1282,1062978719844098255),(1283,87421509361679),(1284,13208332681418425950255),(1285,129207784136843),(1289,36572404367797585294180384),(1291,111225640025575111036100625),(1292,13872496541113814548536),(1293,1058448728581857422),(1294,1294369),(1295,1026941125658230984),(1296,279794095952431733781381193750),(1297,19647258430258388293386262),(1298,26296202859679909463449626),(1300,2398346975798534291481),(1302,1058466323049865370),(1303,1693481561116835896),(1306,79169199677487),(1308,466999),(1309,1035946125889749142),(1310,1094495120404332698),(1311,3449191),(1312,1040449725315760270),(1313,114363102093451),(1314,8412710711340798935190),(1315,8412710711340798976150),(1316,118211594494102),(1320,3023159),(1321,1693488158186733624),(1322,102816485294234),(1324,1035928531555958934),(1328,1094477526070509718),(1329,1094477526070542490),(1330,1035858154019414040),(1332,34156139369260889183739936),(1333,129207314784410),(1334,299615645461891771489036132384),(1335,1058466322915647686),(1338,13577312604388730609711),(1339,26599578134303431016529942),(1341,1058466873409683595),(1342,120410080534685),(1343,10551929440923711389721),(1346,8634067138824709456076),(1347,16926990841650492131688462),(1349,29319698144468883111936022),(1352,819754099772031030),(1353,29319698112917294823981078),(1354,29319698112917294823981070),(1356,127000640020519),(1357,120409073991837),(1358,117659958239255),(1360,10551785325185745502233),(1361,1099011914909311159),(1362,986376289995956366),(1363,1058449279075868826),(1364,29319698112943136233275424),(1365,102815746965565),(1368,26599578134303431016497166),(1369,13577312604388730871887),(1375,130306826453197),(1376,96722588789153246367678496),(1377,8412701699742960402574),(1380,1035927981598785678),(1381,8671005642625087815819),(1382,12214255646),(1384,1035927977369919527),(1385,34156139369260888311283782),(1386,12654903332112488210463),(1388,932356186828955787),(1391,1753177),(1392,111225344855148633803726895),(1395,986391685037818015),(1396,10551929453568162258970),(1398,289712427268365160154757873716),(1399,13208413754460270772294),(1402,108202661326189092844003375),(1403,120960976576587),(1404,34155991687204313848217632),(1406,133053390503966),(1407,963883576465236046),(1410,827042477460455760500823244872),(1412,127558852821031),(1413,1589801458478759958),(1414,2744641),(1415,927808049665204302),(1416,71032730812578761746538634),(1417,1094504467595583690),(1418,8670996659617572446408),(1419,1040428282691272873),(1420,133605831139541),(1421,133605830860978),(1422,963870386486984846),(1425,1058466873409265803),(1426,1058466873409249419),(1427,127008760971402),(1430,1058466873409495179),(1432,1062970472500002995),(1433,34156139369260888915304480),(1435,123616834470152191827386402),(1436,10551929453568162258958),(1437,11437373169657520111647),(1438,12987052816778589241376),(1439,1892490),(1440,10551947455322220896270),(1441,2089335797133173826439968242941962),(1442,601708682971479263127449272524),(1444,8966144560948835467414),(1446,571996609764109550677930729494),(1448,1094498968359354550),(1449,8633913992245169840270),(1451,71946493676246668789299004826024402958),(1452,8929066404873044705419),(1453,1040432681274695830),(1454,11745214602),(1456,15200626076826045120544),(1458,1040450824424702118),(1460,8523422700980582056135),(1461,8523413693780991590574),(1462,1058470171944542378),(1464,130307833036971),(1465,279794095952418218034696757270),(1466,26296534923593984359268377),(1467,1058470170803527819),(1468,1044962121573064870),(1470,1040450275608436886),(1475,1035927976296177703),(1476,8966144560948097646746),(1477,87421510402063),(1478,74051170959814380025741344),(1479,129207784546474),(1480,133605830877365),(1481,837755296960430113),(1483,12617969311018801094687),(1484,73450914556265487358607560),(1485,837756402579406875),(1487,26296202859679909463449614),(1488,12322934001327489499150),(1490,927828388952268815),(1493,986391134678106271),(1494,96768768688283),(1497,810742502202261534),(1499,98967590600768),(1501,36574286124867380446691360),(1502,102815008776256),(1503,1040455773099507878),(1505,1491001),(1506,1094503917638443174),(1511,23878056036510077672480790),(1512,129207784300717),(1513,842269349196808334),(1514,601707774764319385980985639051),(1517,119853277724761),(1518,981886983817895994),(1520,12550791339),(1521,118209782210698),(1522,968374535870095503),(1523,986391685037899935),(1525,102815747006621),(1528,7600878300365559554063),(1530,1058470170803527855),(1531,1040457423172321486),(1533,972895731106365598),(1535,129758144512139),(1536,711635268088307742),(1537,12987016787981905813536),(1538,13577348635934797389872),(1542,10604478497),(1544,3367548648892260790728930442054176270729756678),(1547,10551893420373096783894),(1550,128657491476510),(1552,103366643802266),(1554,8670996655768945770638),(1555,12322785372643577421855),(1557,127008760987814),(1560,12349530250),(1562,1053968764226060393),(1563,98967590600824),(1564,8671005660219421343883),(1565,8634098664021563957402),(1566,1058449279075877039),(1567,16241868896),(1568,927828395059970191),(1571,8412557571359201657000),(1572,1026919682631073959),(1574,13872496542763753201720),(1575,1099011914909573335),(1576,123615100178952994481725446),(1577,120410080764061),(1578,1058466323049701515),(1585,127008761110703),(1589,8523413693231168676009),(1590,8486430102296889712670),(1591,8523364137141049614495),(1592,8375664084311025746090),(1593,15369650290),(1595,1094495120404078731),(1597,927840490828922958),(1598,8486430115490425069607),(1601,15704998003),(1602,1035883993079472151),(1603,1058466322848464911),(1605,8485749997727039873047),(1607,1035926881885814886),(1608,1035927977906790439),(1610,129207314825355),(1614,9664077871),(1618,128657491869774),(1619,1062978719373934731),(1620,128653464518689),(1622,981886980864598043),(1623,91281500151093737711550502),(1624,15704342561),(1626,981870488190181403),(1627,571996609764109550677863374870),(1628,113257818472505),(1629,279803768724178326555694850080),(1631,123314123386407213708361757),(1633,411078048925822023393198867443441444667426),(1636,12987449133545864831007),(1637,8043744286519219970071),(1640,986401580642426958),(1644,113643491624268673533354039),(1645,15705260144),(1646,927841584031473721),(1647,6715425585332478287929),(1650,981897974974726225),(1651,12483190848),(1652,1026919682966642856),(1653,127008962429102),(1657,128656686399566),(1661,15704998008),(1662,128655343992862),(1663,7600896314764337471503),(1664,15705260152),(1666,128658297274470),(1667,128655344189494),(1668,12483190896),(1669,7516987425),(1672,14631256088),(1677,102261091672122),(1679,113647623771502378138214455),(1680,1035894442332856384),(1681,1585380325042389024),(1683,15704998000),(1685,128658297012326),(1687,8966158069548157657238),(1688,119860593377358),(1689,16926990787607296603275286),(1691,1058448728514699406),(1693,1058448728111824942),(1695,129207784521866),(1697,1950076232918024206),(1698,1058460275534192779),(1699,1099011915513651410),(1700,1884256),(1701,102264246001680),(1703,12483190808),(1704,927828391167139870),(1705,15704997912),(1706,19647258430245742634549270),(1707,87421711687776),(1708,117660227149882),(1712,1040455771018879144),(1714,14362214489),(1715,12483231859),(1719,15704997984),(1721,13208765039629923311714),(1722,11806425149670160793647),(1725,15705260096),(1726,8486123837181330317344),(1728,1441251940679155744),(1730,133603280773303),(1731,842260551895359521),(1732,12482723873),(1736,10588822942266880737311),(1737,1058466323519627465),(1738,990912328102273183),(1739,129207851409579),(1748,8671005645374336917646),(1750,8412526041763293757582),(1751,100061397123095),(1754,2398324453952576544793),(1755,11843201539279130247199),(1756,34155991687204313848209440),(1757,96722736381154319414001696),(1758,113261912113209),(1760,96722736381093845670412320),(1761,710614156725252678529719926816),(1764,34154552728566677006180377),(1765,12987016787981905428497),(1766,2312442301262406305528384630046738),(1767,12987016787981637378080),(1768,1058466322714157231),(1770,8296213649545309759541139105619982),(1771,108207346902780901425987648),(1774,11142342363015744405542),(1779,23878683279857277890461727),(1780,34155069282443334821085215),(1783,12483379315),(1784,1058466322848489614),(1785,102815008792714),(1788,871610736541923756916582121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0404983cb010d 0x30da012c0250946 0x24e52a82d305d6 0x295469b8bd3186d) (w 0x76c049413f83b6 0x4fc1bb80748127 0x9458b823b0332 0x5d60ed80970126)) (q (w 0x2f140ba813316b1 0x24c58b8199037e 0x205c01282d7027e 0x1e02049c1db012e) (w 0x1e02049c0930062 0x1843c0409780d6 0x1d401a88be8267 0x4cc049808707ca))) (q (q (w 0x24c0434075812e 0xc8418c8956827f 0x21b41df823708ae 0xa7414d89cb0c62) (w 0x2f459c8b9f0b7a 0xc11f82530f76 0x20a409f88170efe 0x1b540a087ed00ea)) (q (w 0x1d1c04980490266 0x24c6804075812e 0x1bc3c0407580ea 0x22bc261407580ea) (w 0x4ce0fb86e4812f 0x57c0b0815d13c9 0x50661a8864827f 0x27a0b0cdd70fd1)))) (q (q (q (w 0x30043a341759342 0x68e1f2809e8327 0x27a0f0c251013d 0x127c04f41f78a76) (w 0x83e28e849a83fb 0x27a10cc533013d 0x147412b424d8a6e 0xf601e809e84a3)) (q (w 0x27a12bc3e1013d 0x14d404f428787c6 0x94e129809e856b 0x128a18cca3d013d) (w 0x298404f43218a3a 0xd1658c809e864b 0x27a1a4c8c7013d 0x2c4c04f4361880a))) (q (q (w 0xdde438809e86c7 0x27a1cac395013d 0x2e2404f427584ea 0xefe28e8b588757) (w 0x27a1e6cb99013d 0x2a8c04f43d7989e 0xf8e483809e87c3 0x27a1f2cb1b013d)) (q (w 0x31dc04f43e796a2 0xd361a6809e880b 0x27a207cb49013d 0x24bc04f43d187a2) (w 0x115e5c8809e888f 0x27a244c78b013d 0x351c04f44999a5e 0x127e28e8c3e8937))))) (q (q (q (q (w 0x2bf21c8c391013d 0x2f5404f44a38a3a 0x96628e8258894b 0x264a254c51d0bdd) (w 0x229c04f44bb8a3a 0xe961d2809e897b 0x27a263cb45013d 0x147413b44cb8f22)) (q (w 0x1336531809e84ef 0xc42268cbc5013d 0x68404f43118a3a 0x13766c2809e8343) (w 0xa218fc51d063d 0x147404340298a3a 0x137e4c3809e810f 0x29a273c51d0d85))) (q (q (w 0xf0404f40a78a3a 0xc9e28e83268783 0x27a133c51d04cd 0x23d404f438f871e) (w 0xd5628e835489d7 0x27a0cbc197013d 0x10c04f42298452 0xce019809e8087)) (q (w 0x27a144c289013d 0x13cc04f435786ae 0xb1628e82c489e3 0x237a04fc8f9013d) (w 0x23ca279c6710542 0x242c3e841eb83d6 0x24c458883d28a3b 0xf4e079816b01ee)))) (q (q (q (w 0x275228fc167063d 0x51c00b80870346 0xa4a290c3d31262 0x46c1df81a318e6) (w 0x2b22149c3d30a42 0xefc14980170452 0x148408d806b03b2 0x1ac565411b87a6)) (q (w 0x20ac21a88388527 0x49e4b0812687a7 0x148628c89710a2d 0x2aa2296c3c30ec1) (w 0x32ec6e045318776 0x1edc3d387a31786 0x21c30689771b26 0x11a4247865b0052))) (q (q (w 0x1e143d887ad085a 0x1e9a299c7070f5a 0x1edc3d6848304de 0x15742ad8dd11b76) (w 0x1e943d78029010e 0x4dc3dd84110f62 0x994383811b0e56 0x8ac6c045358f46)) (q (w 0x196c30687b70f46 0x14d401f842d091e 0x21c596874e8a6b 0x1c1c29a846f0f56) (w 0x1eb438387850a66 0x136c2834533864e 0xbec28d851905c6 0x1116299844489b7)))))) (q (q (q (q (q (w 0x1e8a299c13d1599 0x14cc3d645358456 0x2e4c3de45338dc2 0x14e60a981328a6f) (w 0xa0c04782610b0d 0x196413f408f84fe 0x2da40cf453b8502 0xd2e1a58b648a7b)) (q (w 0x1d5a29fc4810051 0x54c0a245478baa 0x5141bc87de828b 0xde629f81458266) (w 0x12f423180390e9d 0x1ec44bb853f8346 0x291430c80c08a93 0x68c29f85490616))) (q (q (w 0x152654e853f8f62 0x153604384830051 0x7cc0d9826305c9 0x2b84051898f0562) (w 0x272c32d860d0776 0x1e0c3d18dcf0caa 0x15343d3859f0f6e 0xc9c2af80870052)) (q (w 0x14cc3a687af085a 0x1eb422280ff0f62 0x3c41b4847a8367 0x1ec419380870052) (w 0x6ce0d9830b088a 0xb4408c827304a1 0x3ce07983be8233 0x2022139c16b177d)))) (q (q (q (w 0x1a145ad42e595fe 0x12746388c308617 0x674631820f03b6 0x230c287827286d3) (w 0x9cc1078b2684e7 0x1c6038818484e7 0xfc1b480f304e5 0xfc1b480f302ca)) (q (w 0x61615082f881e7 0x612139c0f50ea5 0x4341b543698b62 0x12d42588a04821b) (w 0x63418e84c0877f 0x323c42d891119be 0xf843b183cd0f62 0x12cc25b830f07ae))) (q (q (w 0x6040c1817d176e 0x12d4258894f007e 0x1dba222c3bf101a 0x18d4613427784ee) (w 0x129c41b8bb309de 0x5f45db87f90eda 0xc7413b81810306 0x12c44a7803f191e)) (q (w 0x1d8c1df880d096a 0x2fdc0be81830302 0x12c44a7803f0456 0x60c0be8bb7096a) (w 0xefc40683bb0302 0x9de4298445107a 0x12402e88dd0e79 0x253c01f822b05e6))))) (q (q (q (q (w 0x5f45db84b50962 0x20341dd81810306 0x40a179c83d077e 0x71c26a88f30b2e) (w 0x63427f885b19be 0xbcc3d88ceb191e 0xfc115844504ee 0x2edc25a84b1129e)) (q (w 0x214c0c0818302fa 0xd6453e87188207 0xf642f3814d106e 0xf341dd8c8f063a) (w 0xf3c0b4800b101a 0x137c63987631222 0x12c4081835507ae 0x2edc25984b7061e))) (q (q (w 0x20f40c0818302fa 0x18fc41b410390a6 0x284c16382cd0262 0x8ac0c6885b09fe) (w 0x33ac11f803f191e 0x43426f894f0f62 0x12c4081802906d6 0x60c0be8bb7096a)) (q (w 0x267a081c8530302 0x1cf4406803f01ee 0x238419d80a5031a 0x17e44b5828104fe) (w 0x13542ab86a10d2e 0x2edc42d8cdf1222 0x5f40c181810ec6 0x8fc4298c8f0f62)))) (q (q (q (w 0x6043e183d70006 0xf8463983cf02fa 0x63c25884b7010e 0x23a086c1830206) (w 0x5bc0b689591612 0x6144ad83370c06 0xb641778719029a 0x1fe43b684b3094e)) (q (w 0x1d8c4278563107a 0x4343d88c73079e 0xf845db8cdf10b6 0xf5c0c18911031e) (w 0x40c3e184b7010e 0x23e0be81810962 0x15f422e8c210ca1 0x31cc1f0810d011e))) (q (q (w 0x40c3e18087031e 0x12dc0be84b10306 0x1062047c4b50966 0x2b5420c410393ba) (w 0x5b600580c0821b 0x22b2023c0470e5d 0x2c062416f8846 0xfc0c68b7282fb)) (q (w 0x1b74498874f0cba 0x294330875713f6 0x5f40e1816d0016 0x2c21180c482fb) (w 0x247c28180028303 0x60e0be816702d6 0x5b40be818115b1 0x361c16b417d8306))))))) (q (q (q (q (q (q (w 0x247c0be84970ed6 0x3120c0c16d02ce 0x5f4098800b02de 0xc520b6c16d0302) (w 0x23c523416f811e 0x606047897682fb 0x2b0a0c1c08f1105 0x23c351418f811e)) (q (w 0x9de04783aa8387 0x311a177c08f143d 0x23c20742f3811e 0xc5604789f0861f) (w 0x36b219bc08f098d 0x23c186433b811e 0xd560478ce8861b 0x23ea1b5c08f0bbd))) (q (q (w 0x23c58a43ab811e 0xf360478c48877f 0x309204cc08f0131 0x23c02143e1811e) (w 0xf7604783dc8087 0x1292207c08f0905 0x23c29e4445811e 0x117605884ae811f)) (q (w 0xdfc0668247019d 0x1fc405e85b2848f 0x120e21b86e688f7 0x5b6210816d11ad) (w 0x5ba210c07b0fe1 0x2941c444978c52 0x134c529417d82fa 0x129e14f86e6894b)))) (q (q (q (w 0x1cc4257c1430fe9 0xbdc09882d915ce 0x1ffc3eb822b0146 0x1fbc24c84208963) (w 0xc0c18082ff10f6 0x2943fa88030ffe 0x25644d2896b0502 0x180c2584421847e)) (q (w 0x200c3eb82a10842 0x200a24cc003010e 0x130c33785f9124a 0xbfc24c87fb031a) (w 0xc11f87d7060a 0x12662b087f309d2 0x12c618282ff1411 0x1fba259c9db1249))) (q (q (w 0xf843f744b582da 0x2694103887b0092 0x4c417e86031192 0x2f9c57380f7038e) (w 0x12de115830105fe 0x5b44a8842d1991 0x12c43f787fb06da 0x22344a1877108f6)) (q (w 0x180c30589a512d6 0x12dc39884af05fa 0xc0417f80290fea 0x200c15087ff0456) (w 0x1dc425a847a896f 0x25ac4d2830105fe 0x12d644684b10ff6 0x1cc45d5879702cd))))) (q (q (q (q (w 0x155411f842d096a 0xa8418183050a5e 0xb143f744c18d16 0x12409883a3098a) (w 0xbfc07b812f0252 0x2de2162c0290602 0x12d43f7842d145e 0xb14398877108f6)) (q (w 0x24941408187014a 0x12c43fd84c10a46 0x26944b5888d116e 0xa4301860712b2) (w 0x12dc16c82e705ee 0xc0417f88030542 0x1ff43eb87ff0456 0x12ca162c7890932))) (q (q (w 0x35d447982d9038e 0x19bc30685970bf2 0xc1417f818d15de 0x12d615087ff0456) (w 0x1614269826b1171 0x1fdc0c3818909a2 0x2120c4c7ff0eb2 0x134432881b50372)) (q (w 0xec403c84d30d82 0x1244e585190a2e 0x9f425982090bea 0x4c40fe87ff0456) (w 0x12d43fd81750a0a 0x249c6e641b58f12 0x23242c8867f04fe 0x175c0c481b50bc2)))) (q (q (q (w 0x7a40ba81cb0a0a 0x143ac87f7038e 0x1ffc11582b7000e 0x1ff425a87fb0542) (w 0x1b9a002c2d90f12 0x15042aa80078192 0xa0c13f823f03ee 0x3262c888b703fa)) (q (w 0x146c2ab848b0fe9 0x3240c384d109a6 0x178446488b70cfe 0x1c14041898ffe) (w 0x155c2a081f7047e 0x7f445b85910aa6 0x1e404286c0800f 0x1c340851b0762))) (q (q (w 0x30ac26981c5037e 0x81c0c3804909a2 0x8ac0028189040a 0x1fec0fe82a10ffe) (w 0x1ff43c48803096a 0x134c00340058262 0x181c064818709a2 0x1ffc115800505ee)) (q (w 0x200c25a87fb0542 0x7da002c7fd0f12 0x200c2a985410842 0x15dc0fb400783fa) (w 0x9fc0e3823f02ea 0x134c26881871bba 0x23244ac88b7000e 0x1417e86030c0e)))))) (q (q (q (q (q (w 0xa8425a87fb03fa 0x1ffc3eb822b1006 0xb143c484990ffa 0x1e21d86e6800b) (w 0x1fd203cc5650fe5 0x19b431980c990f6 0x7f43fd84b10313 0xc0417f807904ea)) (q (w 0x1efc3ff878904fa 0x157c00283db0ffa 0x1efa0dac0050f7e 0x6fe00281b98abe) (w 0x1e3f882ff000d 0x1c32086310191 0xc0417f81b51006 0x7f41ee40c98ffe))) (q (q (w 0x15943fd87f3036b 0xf6c0df84b10ffa 0x1fbc00287bf0f12 0x71632088f10192) (w 0x1ee18182ff00f5 0xbba102c1fd16d5 0x19c0d1836d1be2 0x285c2b286c10fe6)) (q (w 0x1fec258888d0cfe 0x200c03d87f1040a 0xf6c0df81c50ffa 0x1efc3ff878904fa) (w 0x1fd406487ef000a 0xbbc6c9839480cf 0x1fcc03dc1a306da 0x7143fe847b0aca)))) (q (q (q (w 0x19c39883db037e 0x143df80c90fde 0xdb41ca82ee800b 0x19e3df80790346) (w 0x19c03cc01d0c01 0x1e2033c00504fa 0x100c03cc00504fa 0x1802033c0670193)) (q (w 0x103c0d18abf02b2 0x1e43df85650fe6 0x19e00280670192 0x200c57789ad000d) (w 0x1fec3ff830505fe 0xdb45fa400780ce 0x6e400280870052 0x2bba003c0070642))) (q (q (w 0xc0417f88030312 0x1fbc3ff87fb060a 0x5343414007800e 0x1fd4386887b0776) (w 0xc0417f84690902 0x1914253840c80cf 0x1cc423d80bd095e 0x8043f880f30fae)) (q (w 0x1413e84e7000e 0x21ec5868dba80f3 0x12bc40187f50542 0x1e408d87310fae) (w 0x76c3ff830105fe 0x142af87bf010e 0x8425d860080f3 0x1efc03c87ef06da))))) (q (q (q (q (w 0x142af80870052 0xf346154021800e 0x76c1e881d50256 0xf2c300407983fa) (w 0x1efc2b287f30193 0x56600281fd00f2 0x3e40c4c36f031d 0x21ea037c91f00de)) (q (w 0x1fd4150837b161a 0x2f8418687d7181a 0xc0417f891f020a 0x1fbc40180050ffe) (w 0x15843f9800500de 0x1ff420180030392 0x16003802102b2 0x1e0fe807904e9))) (q (q (w 0x179a010c0f90805 0xc0417f83bb0906 0x5663f8806f8606 0x1bc0c7c00b0fdd) (w 0x1fc43fa80050f4a 0x954300406f8ffe 0x68c3ff87d700ce 0xdcc244406780de)) (q (w 0x1fec0338601080a 0x18bc51f880315de 0xc1418082ff10f6 0x19e03787ff0fea) (w 0x5f623483b102f9 0x50c0be8a430c01 0x28b406882270e62 0x143d287d71156)))) (q (q (q (w 0x1fbc03781a30fea 0x8418c417d80ce 0x1fbc0be860106de 0x1e22010c06f00ce) (w 0xbb449084450cce 0x2fc26e86010e62 0x143d2830105fe 0x5643fa4067814a)) (q (w 0x1e92033c7ff00ce 0x19e03380050342 0x6dc1ea83a502d5 0x1be19282530522) (w 0x18041e682eb0749 0xa440db806f08ae 0x1e94033832504a6 0x15943df4067800a))) (q (q (w 0x8601087f300ce 0x2aa2033c0e70c01 0xbfc40183bd0882 0x1b0409886e70602) (w 0x2fc033812902ae 0x1e940c780050f4a 0x2c3d24067800a 0x124552406f800a)) (q (w 0x18c40ab83a30052 0x10541de86410d82 0xc0c18082ff0bce 0x1fbc01080670fe2) (w 0x19c3f8848300de 0x1be0ab83ec80cf 0x1ffa033c0670fe9 0xbfc00587ef0a62)))))))) (q (q (q (q (q (q (q (w 0x1e943eb814d0602 0x1b02073c483000a 0x28d443d83bb0082 0x1e243ff804917ca) (w 0x1efc07b811b1246 0x157c2ad80290fde 0x1fdc18082ff0016 0x1e9401087d70eb2)) (q (w 0x1c3407387f1000a 0x1e22020c7f500ce 0xa43f786670192 0xbfc052800b010e) (w 0x10439881430602 0x1fd400287a50fae 0x200a033c0210642 0x253c28287ff119a))) (q (q (w 0x1fbc043830505fe 0x1efc00287a50016 0x1ffa064c0210abe 0x18d4073c59d0456) (w 0x3243c4805d0ee2 0xc0417f800b0fde 0x1f5c02087310286 0xc843fa80050f4a)) (q (w 0x19e03380210ff6 0x3260b6818312a1 0xc0417f887b0ffd 0x1de448282fa8253) (w 0x18d4024821f0c1a 0x76c09488c3042a 0x50c18082ff033a 0x1fd43eb80410e62)))) (q (q (q (w 0x19c043800b0fde 0x1e94010855f0f7e 0x2940734021800a 0x1dc4333805d0c6a) (w 0x2c3f780210f12 0x1fd402087310286 0x1e943eb830105fe 0xf2c0b24005800a)) (q (w 0xf2c66881468043 0x14c07081228083 0x39e11787d080cf 0xa5417d82b31555) (w 0x224c14c8603051e 0x12410f81231162 0x4d40ed88c3042a 0x1daa094c19d0402))) (q (q (w 0x18c402080e71742 0x1241ac81230b7a 0x157c01088c317ea 0xa404383cb0016) (w 0x84022849e8043 0x22418540218642 0x196c02480a50c1a 0x4d46e78a951526)) (q (w 0x1061dd819d0402 0x18b4073849f1a36 0x157c04380210252 0x11cc26d40218016) (w 0x1c2419783bb0456 0x156c133849f1a12 0x157c3e487511ace 0x224c4e58603000a))))) (q (q (q (q (w 0x18b467f81230b7a 0x2c2af811d19ce 0x154a010c021007e 0x22645b85910a22) (w 0x39e09d829f12c5 0x2eec24785231615 0x5361918d4e8253 0xa44c682731715)) (q (w 0x11920acc0490abe 0x290419040fb81f6 0xfc67f836d07ba 0x1242af80870052) (w 0x19345ae839882fb 0x31f20c1c0490ebe 0xdb40c1418f8ece 0x10040ac80870052))) (q (q (w 0x230c1cc4183810e 0x12432681650ebe 0x21c014840106da 0x2fc4ca851e836f) (w 0x37bc0c1855d036e 0xa428586108307 0x34c69941b7810e 0x85c36f857f030e)) (q (w 0xb8410f82350b0a 0x9bc0c282fd03da 0x18b409b8059093e 0x342467381bb064e) (w 0xf2c19089b71482 0x1574396817d03ba 0x7c02484110ab6 0x21c014818306e6)))) (q (q (q (w 0x1c243e487511ace 0x4de002855f04ce 0xa8c24f8d1b0251 0x353c2348379064e) (w 0x5645918923014a 0xa46b3813701ea 0x60c024855f010e 0x3e44398b2c8253)) (q (w 0x60c1b9812903be 0xcea094c0870052 0x76c69b8bd314aa 0x5661b68318826f) (w 0x53a096c1570259 0x8c0d3414f82f2 0x2ba459c82851676 0x5e6002858b0bf2))) (q (q (w 0x5560aa866b1b95 0x14236846b15d9 0x134425281f682fb 0x8fc0c3800303fa) (w 0x164445b82810506 0x247c01c82ee8307 0xc0d1830f1492 0x10c5be41a7802e)) (q (w 0xec0b341b982de 0x6e42858363171e 0x69e0d381fd068a 0x1402d80550afd) (w 0x16e229848e80ab 0x2ba402480d1026d 0x25bc09041b99672 0x50c0b841bf8502)))))) (q (q (q (q (q (w 0x14745cd8d5482e3 0x2434436838f0556 0x4ee3f487430276 0x71601483871a11) (w 0x4ec0ef8229035d 0x198405f80a5038a 0x94c693413b8df2 0x29620d7c0870006)) (q (w 0x4ec0d38253045e 0x2c0d383a9035e 0x247a0eac1af0276 0x152c0ea81af038a) (w 0x6bc09d81d5038a 0x12246d481a48277 0xc407c80390052 0x4ec0b281df05ae))) (q (q (w 0xb542bd8500834b 0x77c07c8b2d06e6 0x11fa0e2c0290cc2 0x28a437c41d586d6) (w 0xb5416c82ed196a 0x7b63f487970e86 0x58c27182e10309 0x176430e862b0b8a)) (q (w 0x82c11282210396 0x28fc2f186030412 0x2d042dd85bd1126 0x97c0ea807c842f) (w 0xfc42f8ad1042e 0x1c7c60688c30912 0x7b413480310072 0x7c3cb87430fd2)))) (q (q (q (w 0x68c33088350222 0x1edc428877704ae 0x1f615b84e90276 0x85c36881d504bd) (w 0x230c01f8ad10516 0x9a4018871f181a 0xe440f681c10fd2 0x77c62a8743106a)) (q (w 0x21443bb801f0f2e 0xadc274813b0f6e 0x7f4330885f00fa 0x6940e2807d049e) (w 0x1be405680e6803f 0x1094031835080fb 0x9fa073c3af074e 0x130c33785f90382))) (q (q (w 0xfc56880e7062e 0xd9400e8495049a 0xdc42448b7710be 0xa400f823f123e) (w 0x336c088813b0f6e 0x45426c89f481cf 0xd14047411597d6 0x1e40ba81fd0a16)) (q (w 0x97c05586f8811f 0x256430181150e86 0x1edc43681c10f36 0x4ec047803f0fd2) (w 0x2ae00f891f047e 0x41401a822d083d 0x23c055811b1b52 0x444073801f123e))))) (q (q (q (q (w 0x7e09d8cdb0052 0x1982047c32d0991 0x1fc53740ab81f2 0x63422e407f87c2) (w 0x98419f817c81cf 0x193c2aa8557091e 0x6fc2dd8893116e 0x2432082c1211526)) (q (w 0x14004401f803e 0x446002858c8013 0x11da08ac00509e9 0x14184417d800a) (w 0x716002897e834b 0x17220eac0050c35 0x142bf41ed800a 0x36e00280da842f))) (q (q (w 0x3142112c0051685 0x14608422d800a 0x93e00286de845f 0x32fa12bc0050a0d) (w 0x142f64269800a 0xa3e0028b568517 0x9b214ac00507f9 0x146ea426d800a)) (q (w 0x9e00280268567 0x110a162c005065d 0x141da42d5800a 0x46002801085ff) (w 0x14b20bbc00502ed 0x141374301800a 0x75e00281d684df 0xc3a002c005048d)))) (q (q (q (w 0x42c24742478156 0x224c2d5864f019a 0x2b45148aa10b76 0x288a085c143053e) (w 0x342c11f82d9053e 0x1fa45d58be70df2 0x1edc12380a51086 0x2ac3308405099a)) (q (w 0x198420284cd0182 0x2ae00f80ab048e 0x8a2048c0ff0121 0x52c08340ff83be) (w 0x52e21b83ac820f 0x2ba2079c11b01e5 0x245a114c0bd090e 0x18e0c4806d00c6))) (q (q (w 0x32419083ab010d 0x91e1b7831908ca 0x240c2938ab10e71 0x6c031804903ce) (w 0x91c0c4806d0016 0x18e1b78467079e 0x1fc59c83b11295 0x26423c84bc80ff)) (q (w 0xeac2808c390642 0x18c018803706de 0xd9c64182748313 0x3e4018800b06de) (w 0x6260c484a100c6 0x3032123c2490509 0x3be03180f501de 0x18c07c80f50945))))))) (q (q (q (q (q (q (w 0xc0c2448cfc8607 0x62407a80f9006e 0x35ba181c36f00c6 0x341c67d8969086a) (w 0x3e401b80d10912 0xc5c0058a410036 0xc41b78189075e 0xde18180ef00c6)) (q (w 0x34411483cf05dd 0x3bc1d78317110a 0xdbc520801b0606 0xc9c0c480630062) (w 0x2c03180f9006e 0xc40b58d3f0063 0x18e0d18462806f 0x27b412482170389))) (q (q (w 0x14942aa40ef8502 0x11b414a41898542 0x123c2498341001e 0x16b44a180cf019a) (w 0xa040df80230bee 0x716056813d0c1e 0x124c00780e10009 0x33c0908935091e)) (q (w 0x4f42d685951286 0x16944714005815a 0x33404583ff0142 0xa2a007c261027a) (w 0x4c236833f01de 0x24d4247849301c2 0x16bc449865b0242 0xa0c130800f0b52)))) (q (q (q (w 0x1a7c2fb89ef0aae 0x4f405681c5000a 0x85c2c240058882 0x4e1b68036801f) (w 0x1cb201bc1fd07cd 0x1182045c7bd0286 0x29414240a18776 0xc7421b889881c3)) (q (w 0x15bc0ee8ca681df 0xd0c270413d9646 0xbec17e8dcf04c6 0x2d6a0a1c6030c9e) (w 0x61c13f41c583ea 0x7d6052878e83bb 0x5419c821703ad 0x374228839d073e))) (q (q (w 0xcac0b7401580ce 0x22e04587c680cf 0x86c10e81bd06a9 0x6f6109891481bb) (w 0x5446ab81530a8d 0x2874099c1450266 0x75e2ea8df282a7 0x5ac13382751095)) (q (w 0x4b60eb812d0baa 0x69a08ac1151805 0x69440e41d7814a 0x27404d834706fe) (w 0x124c2478a030aae 0x250c34b80cd019e 0xa042fb89590b5a 0xa8c0018087047e))))) (q (q (q (q (w 0x2f4c01f409b8882 0xa1411f8270813b 0xfa066c18d15ea 0x11c3ef40cf982e) (w 0x69616e82fa808f 0x392109c0111515 0x29fc09282bd0212 0x2eec35083f10b16)) (q (w 0x126c2a08555060e 0x2bc155815b079e 0x3960c18652815f 0x6e20adc1b9007d) (w 0x86e01f8dbb112a 0x33a09bc137007d 0x62420c40cf8372 0x62645b859112ca))) (q (q (w 0x9a03cc079007d 0x9e2d685950c06 0x20aa0dccbf5007d 0x9646b042499182) (w 0x57c0ae820a84b3 0x37606e8b5a84c3 0x15220a7c239029d 0x139440b4271817a)) (q (w 0x364459c42959806 0x6740e280dc85df 0x71621e81d481bb 0x6a17dc0050dc5) (w 0xc0e05280bd034e 0x5aa182cd97136d 0x186631830500c2 0xc1611b83c51235)))) (q (q (q (w 0xc1e216816d1ab1 0x50e1dd81430a35 0x318a184c0dd007d 0x113c3ba430b83fa) (w 0xfc67f82c508a6 0x1f1c1dd89af0616 0x159408e87c90ea2 0xcb6185803e864b)) (q (w 0xcb2192c3251a61 0x1f144d7832f9bd2 0x373a192c325100e 0x18bc0908c03002a) (w 0xc0c0c185bb0ca6 0x1e840dd87c70776 0xa43e487510faa 0xa448683250aca))) (q (q (w 0xaf409040159a62 0x60c30385bb030a 0x20e43d582a10606 0xa419280150f8a) (w 0x23c0b64015921a 0xc960058014811f 0x60c082865300b5 0x6ec3e383070606)) (q (w 0x543e487d50f42 0x16e2b28029064a 0x48430382bd0309 0xf4c082cdc30306) (w 0xc0c415808f0036 0xa8441a87c503fa 0x16c3d589af1072 0x1b340148015064a)))))) (q (q (q (q (q (w 0x5408e81bc802b 0x16e21d86e4802b 0x6417182e1001d 0x1b244ab8ac1055e) (w 0x41c44989a50c16 0x3540268237060a 0x18401f400f81a6 0x3c35e8109058a)) (q (w 0x1f4401082670e12 0x3e3e487510faa 0x182c13789431679 0x1c240078ac10043) (w 0x1f24274844b04ce 0x1f043e383bb0faa 0xeec010400f8fa2 0x196c02c8d428043))) (q (q (w 0x34c601824f042e 0x9a2026c10901aa 0x1861c48a93087e 0x2a541ae843f0389) (w 0x18412780530eea 0x8d459b8585009a 0x61417e82e305c2 0x6ec13387090042)) (q (w 0x54225800f0f42 0x1f543a887c909d2 0x1f443e087c70776 0x13633f8142801f) (w 0x3a029c259007d 0x18d45d0400f8abe 0x8ac054828f06b2 0x1f2408e8cff00c3)))) (q (q (q (w 0x2cf2047c3bb0ea2 0x2a600d830301ca 0xc2c00387a10376 0x1f441dd808f007e) (w 0x7f400a87d50f8e 0xaf4574408f801e 0x41e30385bb030a 0x182084c2a10306)) (q (w 0x21643bf886d0776 0xd1419b406180ba 0x18a459281648287 0x3445cd82770902) (w 0xa920b2c1fd11fe 0x180c2ab82f905b6 0x16ec44983b7116e 0x21fc0b28123152a))) (q (q (w 0x37a46f387770442 0x10c0a1801b086a 0x7f425c811d11fe 0xc2c01f805d002a) (w 0x7f4185803f00c2 0x132021c08f001e 0x1e02026c603034a 0x7f4030803f0796)) (q (w 0xdc1e7817080c3 0x6c21a87b70382 0x50e00a81fd04ea 0x183437981850e0d) (w 0xf3c06880d7057a 0x373c0868a930cb6 0x18421a81430776 0x540fe82750036))))) (q (q (q (q (w 0x10c13a801b04e2 0x23c00781fd002a 0x18619788428087 0xc0c0c181070035) (w 0x1843d685bf04ea 0x540478043108e 0xd32021c00f03fa 0xa3448f84d11416)) (q (w 0x1860fe81a703fe 0x6c21a80af0dd1 0x205c00a844b00c2 0x23e00780431012) (w 0xc0c00d84350209 0x23c3d38dbd04ea 0x1f0440b88091026 0x5400781fd0086))) (q (q (w 0x10e1d884f6801f 0x622047c00b001d 0x13943298327017a 0x11a4064801b086a) (w 0x99c07d40af86da 0xc41b6811d015e 0x3c0478d67093e 0x59c244408f802a)) (q (w 0x3c1b68031011e 0x23e673800f802a 0x165c0e78187195d 0x2a5432d83170586) (w 0x6c21a8b3d1136 0x47409a8061174a 0xe343f687bd002a 0x3c3ec87e90fbe)))) (q (q (q (w 0x198c0e74061811e 0x196c18b82c10bf2 0x10d459e8a8b1526 0x1e8c13a83030036) (w 0xe3404781fd00c2 0x1f7c3f687bd002a 0xc43ab4061801e 0x540078061011f)) (q (w 0x1861438036801f 0x2be0c281830c0d 0x3e08e8a1d001d 0x326272829510d9) (w 0xee4db803b03c9 0x41625584ad1565 0x33ea083c00f010d 0x10140f24135801e))) (q (q (w 0x33fc01f819d136e 0x4740d184610092 0xec23341438f82 0x12406883cf033a) (w 0x494549810d007e 0x1182086c3bb080e 0x3740248bbf049a 0x8ac14740dd833a)) (q (w 0x29406e803f00ba 0xc32d858b021a 0x50c00d8d59167a 0x1f043e387d10776) (w 0x41c00787c90ea2 0xcda06ec135002a 0x11f40c084790696 0x4360d1816b04aa))))))))) (q (q (q (q (q (q (q (q (w 0x10406880d70129 0x33cc00181af049a 0x318c086801b086a 0x37a40d74041833a) (w 0x54020803f19e6 0x37409a8107001e 0x47450e800f1ade 0x25605c81248083)) (q (w 0x6a06ec0bd0211 0x2940c14109861e 0x4366e781a70ca6 0x2a40dd87a11a36) (w 0x1e840dd87d10776 0x10409a81070f82 0x6fc15e80ae8153 0xc0d3823f014a))) (q (q (w 0x341a0a1c53f0542 0x2a40a1801b01ba 0x10409a8107002a 0x1060078d6f001e) (w 0x22e04585631951 0x106007811d0082 0x2a60ae8ddd0eed 0x9d20a1c00b0081)) (q (w 0x341a0aec03102d6 0x33620b2c143001e 0x2cf44ac85130d2e 0x181c32988e105fa) (w 0x1f440018183047e 0x59405e82a101ba 0x104007815d0036 0x5408381350286)))) (q (q (q (w 0x3c045800f1ade 0x3c0614015823a 0x7443714015802a 0x1f34020c7c10776) (w 0x22e00a8d670fa2 0x1a435e823702a9 0x6ec23484790132 0x13f4133800b01f6)) (q (w 0x22c1ee803106da 0xa408e83210fa2 0x21c24f855f002a 0x146c0f9838080d3) (w 0xa9c15482f5180a 0x1b6c37a808b89aa 0x26615586f90de2 0x102034c06919cd))) (q (q (w 0xd4c46f80418016 0x1e840dd82fa81bb 0x1d443e4809101ba 0x5446f87c5195a) (w 0x74468840918f8e 0x237c005824919ca 0x159441a801506a6 0x58c6b9842881bb)) (q (w 0x36c2ab8665085a 0x29405c888d116e 0x61451186030c0e 0x135406e845909e6) (w 0x237c27d8069106a 0xaf4160801506a6 0x288a05cc5650eca 0x36e22c8ccb09e6))))) (q (q (q (q (w 0x9241e98ce50425 0x36c00580e3063a 0xaf43b280b90036 0xd4c04885650582) (w 0x2460348015023a 0x1f44004805909ad 0x13a40ac85cb0f82 0x34c02282750942)) (q (w 0xd643e3870901aa 0xc3c18c86f3014a 0x1d44068844b0346 0xeec08f889a8013) (w 0x1f443e380b9886a 0x1f3400587c1063a 0x2443ea80090036 0x1c22069c01500d2))) (q (q (w 0x1a841e781770de6 0x2f421a8cd90206 0x6ec3e884d50f8e 0x2400d80d30f42) (w 0x1a400a87d50f9a 0x3522004c0d10122 0x36e00a80d3808a 0x288c05280bd0211)) (q (w 0x1bf206ec9b10e0e 0x2cf2071c7bb16ea 0x183432781850f26 0x10d4164864512d6) (w 0x504150850881f7 0x10d407d836d0f6a 0x9c41ad87ac8207 0xf3c00d80e30206)))) (q (q (q (w 0x1204379846500c6 0xb0415e80db01ba 0x244004856301ae 0x1a400a811d01a2) (w 0x352402087cc8013 0x452020c7d50fa2 0x10f421f89cb1286 0x61428486090c16)) (q (w 0x12031c3bb09aa 0x1f243718d1b0216 0x62a002c7d50ea2 0x143e24091878a) (w 0x1040dd87c70f42 0x6fa002c0150012 0x364020cd550572 0x34c2b2867109e6))) (q (q (w 0x160048015000a 0x36659984ed0a61 0xf0206ec1a31475 0x482071cc0308d2) (w 0x38c32d858b0662 0x1f42081c86d108e 0x29402087c701c6 0xa841cd864f01ba)) (q (w 0x29451d40dd8a7e 0x40c06e88930242 0x3761cd81a30a7e 0x1f543dd8a390081) (w 0x217a083c00901b6 0x42621a84851b9e 0x259432781071a92 0x9c409085bb1126)))))) (q (q (q (q (q (w 0x2400a80dd0036 0x376034800501b6 0x102083c013102d 0x1ec15087c10176) (w 0x9c402040bb8a7e 0x1a43d387c11b7a 0x41c05d801b0026 0x1406d800901ba)) (q (w 0x289400d404180d2 0x9d405dc23f0542 0x128467d80031a0e 0x2400280db0082) (w 0x1b34002c069002a 0x6c43b80b88013 0x68c37940418fb2 0x34406b870b0082))) (q (q (w 0xc5c0b040418f7a 0x29413a842b092a 0x162c446812101a6 0x68c071865b0c9e) (w 0x1fa403480090082 0x143f680150fb2 0x10d40088a928173 0x4405c801a8023)) (q (w 0x1f643f4838d0082 0x1fb43de875500d2 0x1f7c00480150fca 0x24002808f000a) (w 0x1640280050186 0x262cb8261051d 0x1f02008c23505f9 0xa7400840158726)))) (q (q (q (w 0x10602c80948023 0x196c2c589670249 0x19a02cc64f134a 0x19e213842907be) (w 0x205a034c03102d5 0x11a403f408f961e 0x974145407f879e 0x63402b82850506)) (q (w 0x17e409081250046 0xa8c2ab40238b16 0xc74082837c812b 0x10cc21783bb1806) (w 0x3d41b980a68173 0x38c375827481af 0x38c05c801a81b7 0x19142fc80e68173))) (q (q (w 0x2a142348d2281bb 0x39e13a81a306ae 0x1f52082c31d0425 0xfa04ac6e3012a) (w 0x85401f410783b6 0x45610e803e8217 0xfa08ec1d9007d 0x1ac01f411f833a)) (q (w 0x196032803e80d7 0xfa090c199007d 0x8e401f41358476 0x55624e803e8287) (w 0xfa0acc2010ca1 0x2d7401f415d933a 0x596100819e82c3 0xfa0b8cb17007d))))) (q (q (q (q (w 0x230c01f41779622 0x36006803e8317 0xfa0cccc6f007d 0x318c01f419d975a) (w 0x6962db803e833f 0xfa0d7c20107b9 0x8043cf41bd9332 0x7162c9803e837f)) (q (w 0xfa0e7c99b007d 0xcec01f41d1872e 0x76e553803e83b3 0xfa0f2c677007d) (w 0xc3401f41f397a2 0x8564a7803e8427 0xfa10bcc3d007d 0xd7c01f421d9436))) (q (q (w 0x8d610084ea8443 0xfa095c12b007d 0x8045b54197832e 0x8ee10082888473) (w 0xfa0a3c147007d 0x5ec01f401d803a 0x96012803e82f7 0xfa03ac075007d)) (q (w 0x1c401f40938126 0x926610803e80e3 0xfa127c293007d 0x46c01f42599262) (w 0x3ce079803e8237 0x81212ecb53007d 0x1c01f42058402 0x9be6d4803e800f)))) (q (q (q (w 0xfa037c06f007d 0x8040da413d827a 0xee01d803e836b 0x30e201fc14f007d) (w 0x2a6422e406d80da 0x1b8c39380950876 0x4c472414f8faa 0x54c6e74201800a)) (q (w 0x13542ab869f1286 0xb7c24086fe84e3 0x54c39a80630782 0x1ccc4728271086a) (w 0x13a43a184a30402 0x1d1c39c873b0e5a 0x140d8872f0e7e 0x4c014420184fa))) (q (q (w 0x99c29b814c84ef 0x1f1c3e687d10f82 0x5366b382770abe 0x2f7468d88d10129) (w 0x21204ac7c7025a 0xec44e28157039a 0x123c59e821f17ba 0x1a7c306894305fa)) (q (w 0x6c1a78cd90d42 0x24435e8013012a 0x9f40dd87bd0f8e 0x143c3e687d509aa) (w 0x181a042cd890402 0x6ec3de80a30996 0x6343ea84d504fa 0x1f440428153012b))))))) (q (q (q (q (q (q (w 0x1b32042c14d0f9a 0x93c12c412d8026 0x966100827d039b 0xd4c143c4d50995) (w 0x1ee13e807b13ae 0x4c21a8a6d06a5 0x28c303807b0036 0xc4330407b8542)) (q (w 0x5342b2807b121a 0x1ee12c812d010a 0x278c57c80431229 0x210c5c3889d0456) (w 0x4b4150827d00f6 0x183417b404384b2 0x1c5425f82df0cde 0xdb40d78a7d092a))) (q (q (w 0x2e1c44e822b122a 0x10c29c883f1086 0x80413e82a104b2 0x268a021c12d010a) (w 0x130c16f8317190e 0x19bc53e84950e46 0x237c1f7836d035e 0x324429c886d0456)) (q (w 0x10c423886304b2 0x80413e8085025a 0x1f6419186e48087 0x1ee3f287df0fd2) (w 0x1354048800d02c1 0x93c03d865d0542 0x3524100804304fa 0x80413e824f0cc2)))) (q (q (q (w 0x93c3c0400d82a6 0x36006827d0402 0x1f6c03dc4350209 0x13540c686cd01b6) (w 0x1f7c3f4838d0fb2 0x9f43de87550fca 0x23cc15f893e810b 0x2324115818d012a)) (q (w 0x31a06dc0a30c06 0x203c1a983bb01c6 0x28c305894301b6 0x38e0068043029a) (w 0xc6448583690035 0x2c8c1b984690902 0x1f44486866101ea 0x214150820101c6))) (q (q (w 0x38e0068043029a 0x38c41f80db1085 0x10c0a680850542 0x373a042c153001a) (w 0x18d432d86890172 0x13a446f856507de 0x8ac43188170faa 0x211c29c87ed10da)) (q (w 0x10c00680850fda 0x204504400d829a 0x6344ac888d0506 0x16e43b805a8087) (w 0x157c040c2671725 0x1194024807e810b 0x1fe1b683e1145a 0x238205ccae901a2))))) (q (q (q (q (w 0xf82071c2f912ba 0x1cb4287802904e6 0x3d6006855f001e 0x352c03281c502c1) (w 0x8417e821f046e 0x1cb4133855d0e12 0x1ef40dd87d10f82 0x13a43e487c70faa)) (q (w 0x4f459f412d801e 0x9f42af812c827b 0xa207ac00d01ea 0x2043de412d827a) (w 0x1f02040c55f01ea 0x13a43e380210026 0x157438487d50f92 0x1f44051802904ce))) (q (q (w 0x20413e87bd0376 0x20667380850abe 0x346c3718423196d 0x9f40d380a5006e) (w 0x1f54006808103fa 0xa0c5288516810b 0x87c28284d31152 0x2ffc1a48b4d030e)) (q (w 0x2f0c2118155034a 0x69c0528037167e 0x20401681fd04fa 0x6f201bc00d001e) (w 0xf9448f8a0b018a 0x7cc0388121079a 0xdc46f407183fa 0x3c0168071000e)))) (q (q (q (w 0x1e040827d001a 0xec40ac8d4502e5 0x336424987c109a6 0x356445b89430422) (w 0x214303860b0036 0x6ec3e887c70146 0x9f4007802d0f7a 0x3404081fd000e)) (q (w 0x7f411d81a6801f 0x7f40d786cc806f 0x18a411f81dc80e3 0x15042fc816f03ee) (w 0x235432d806111fe 0x1f641c68dcf0d9a 0x10d40fe87e900e2 0x1c01b801b0fbe))) (q (q (w 0x2f0c13e800d0102 0xafc451407184fa 0x216115893f0572 0x15541bf83fb02f9) (w 0x1a5c24984e50d4a 0x17dc4ac89430c06 0xae45c681f681eb 0x359407a8925047e)) (q (w 0x61c04288511086 0x23fc0b783350c52 0x6c0fe844b00c2 0x340408007006e) (w 0x1c4150800f04fa 0x22dc68f84d081eb 0x28c0428607030e 0xa8407a890d122a)))))) (q (q (q (q (q (w 0x1c01b801b00e2 0x3c13e800d0102 0x23fc0c38496801f 0x9f446f808500c2) (w 0x2040fe886d0faa 0x1c63f68007001a 0x37c05b80550411 0x18a44648959030e)) (q (w 0x23fc6de816f009a 0x1c446f81b500c2 0x216443688470456 0x3c3ea87ed0efe) (w 0x7f401b801b0972 0x9f40068081000e 0x61c26984d0800f 0x1e0a98006801b))) (q (q (w 0x2a2007c5050a41 0x8ac209403782be 0x1c641404d90ca 0x18342fc804a80ab) (w 0x1af466c80650d42 0x135413a80910036 0x1ef402a8d2b0942 0x1f3c27d8cfb0fa2)) (q (w 0x6ec0038003047e 0x12e002872d04fa 0x25ac45b814f0035 0x180c30381a712b2) (w 0x1ef405782f9014a 0x9f40dd800719f6 0xc432980e680c3 0x69c052891f0306)))) (q (q (q (w 0x33ec001805504fa 0xc448f4065800e 0x14ec118878c80e3 0x18342fc801105fa) (w 0x373c46a865b04d6 0x356403887c1002a 0x12c25c806100ca 0x8fc00281bb0e5a)) (q (w 0x1f1c0018cfb09f6 0x1f3c3e4875104fa 0x1543e887bd000e 0x60c20b801a8097) (w 0x1f3427d860700ca 0x6ec04a872d0146 0x1f3c13e80050faa 0x1ef43e8804b000e))) (q (q (w 0x5b2025c0550f8e 0x36240254061867a 0x74c075806e8097 0x45c367850905be) (w 0x32c413a80db0122 0x34ac67e82a10282 0x35bc6938563135e 0x9f425080c319f6)) (q (w 0x1402a804b000e 0x5a40bf802e8103 0x3ac53e806f0106 0x2dd46a9402f8902) (w 0x158c017871d05be 0x6c001823f0096 0x30c15089af00ca 0x60a017c27d000e))))) (q (q (q (q (w 0xbc0268607082e 0xa8465880650036 0x35bc2b189af19fa 0x1404080c319f6) (w 0x154025800704fa 0xbe00284a2800f 0x1caa025c00b0c31 0x12c00280070016)) (q (w 0x1c30c404b800e 0x156199838a809b 0xc9a029c20f00a5 0x2b7c0654065800e) (w 0x7da037c843107e 0x3512040c16b123e 0xb402240838762 0x1c002872b0e72))) (q (q (w 0x19d41d0402f805e 0x1467e40858412 0x4b40294005805e 0xbe0028065008a) (w 0x127a026c04d0009 0x153c6e7402f805e 0x8432d86890146 0x1f2400a87090b3a)) (q (w 0x15742ad862d0252 0x8ac6b3855f04ce 0x2fc025802f19ce 0x18b200ac04d000a) (w 0x40410840538096 0xbc029855f0952 0x127c6848ce7002a 0x66c035816a802b)))) (q (q (q (w 0x11408f81990612 0xbe002804d017e 0x6a029c0450099 0x29448189af0a4e) (w 0x1ac184803b04ba 0xbc00d819f02d6 0x1341968005023e 0x19c2017c01500a6)) (q (w 0x11401dc0070a7e 0x1ec3f6404d802a 0x1d543ec838d0fca 0xac2029c04b0f7a) (w 0x1f541a787cd09aa 0xac426a877e80cb 0x1ae1dd8adf020a 0x18344e58099131d))) (q (q (w 0x158c32d86550422 0x1ac43180c7086a 0x14c11983bb00ca 0x6c025802f002a) (w 0x89c187404d809a 0xec05f81a680a7 0xee0268015000a 0x4ba029c0bf00a5)) (q (w 0x6a411140658352 0xcc03280a507d6 0x1fb421a80c30d9a 0x1e8c01d801b002a) (w 0x3772032c005000e 0x13444c781870576 0x134c68388c90c1a 0x373c158891b0cb6)))))))) (q (q (q (q (q (q (w 0x1e9c3c989790f76 0x12c00a80070f42 0x194115803b009a 0x2c8c59f406b805e) (w 0x2460258cf280f7 0x14340ba8bff02cd 0x7f40258c6b18f6 0x24600a8091088e)) (q (w 0xfac03d856f17fd 0xaec661407b83fa 0x263c01b826305ba 0x196c255860d0b2e) (w 0x8446e782b10202 0x1ac04883bb1206 0x6c02684b9000e 0xbc032822b0076))) (q (q (w 0x1c02287b6805f 0x14c4894037805e 0xee3e880070f6e 0x1984178850d17fd) (w 0x12c0fe8c6b08ae 0xec69380070f6e 0xbc0028015006e 0x35ba01bcd49005f)) (q (w 0x1ec48a403b805e 0xdc01d80070f5a 0x560028015005e 0x17541f5402f82a2) (w 0x542998005028a 0x1daa002c02f000e 0xadc0024007808a 0x162c09482b2802b)))) (q (q (q (w 0x10fc344887704d2 0x2ccc5598ad314d2 0x34843ec87e10eaa 0x1f7c3d18c0d0e16) (w 0xdb43f4872f0fda 0x140c2828a9b06b2 0x140838321042a 0x14019826e805f)) (q (w 0xc02017c139005e 0xf1c28a85450a86 0x182445b89cb189a 0x20246e084d50c0e) (w 0x204c40b875d1016 0xc8410a850519ba 0x4a45d04037800a 0x19fc18e89a50036))) (q (q (w 0xee26a8ab315a6 0x6c10f81291161 0xc7c10d80d1033a 0x41c3db87430382) (w 0x150c17f404b800a 0x22dc159839f189a 0x181c0948893134a 0x86c6e0801b0c06)) (q (w 0x20ec3b487150b7e 0x303401d87ad0e72 0x162c0ad403b800a 0x146409486891052) (w 0x117c1dd821f0142 0x943a38847033a 0x12c01b803b0f76 0x1414281835906da))))) (q (q (q (q (w 0xc8454d8c0d042a 0xde002802f020e 0xa84010c0211b81 0x203c41f803b8e36) (w 0xdc3d988631092 0x2a6c1b68c0d0096 0x13a422583210a06 0xde002802f020e)) (q (w 0x741b6816b0371 0x124137404b800a 0x370430188930566 0x1e9c399875d0e1e) (w 0x12e002804b1b7a 0xc7421683770035 0x13544668b33062e 0x70410d8824809b))) (q (q (w 0x143db80ab0e86 0xa84010807680a7 0x14274844b0a7e 0x10d418e8aa88043) (w 0x5741ac80210036 0x1341dd8505095a 0x25c0ad4021800a 0x40c0c3801b063a)) (q (w 0x1d1c04980d1022a 0x2a6c01087bb004a 0x860028053020e 0x1ecc43188490075) (w 0x12c0298d490042 0x184c606861d02c6 0x13a42258a9b0b96 0x1401b802f020e)))) (q (q (q (w 0x2cc2010c0d3002a 0x78c24086f309f2 0x1407882ed18a6 0xde0f08004805f) (w 0x1201dc2e70009 0x41c002404b83be 0x19607c8004809b 0x12035c0f10009)) (q (w 0xb34002407b81ee 0x24e07680048123 0x1204ac0e90009 0xb4c0024097859e) (w 0x2de16880048133 0x12061c2ed0009 0x540e540c785ae 0x36e12980048197))) (q (q (w 0x1206fc11d0009 0xbac00240e7858e 0x3ae174800481d3 0x12076c9890009) (w 0x57400240f1965a 0x3de5f3800481eb 0x1207ccbbd0009 0x62c002410182ee)) (q (w 0x27604e80048207 0x12082ca9b0009 0xf8c002410785e6 0x45e0df8004822b) (w 0x1208ec1cf0009 0x744002412d855a 0x4f65bb8004825f 0x120a0c4cd0009)))))) (q (q (q (q (q (w 0x1e5c002414d83b6 0x5560f28004829f 0x120acc2130009 0x854002415b9b2a) (w 0x58610b800482bb 0x120b1cd3b0009 0x68400241698622 0x5be0f1800482db)) (q (w 0x120b9c3d50009 0xc7c0024175843a 0x44e089800482ef 0x120bec0150765) (w 0x724002418b91fa 0x66e11a80048333 0x120cbc1970009 0x51c00240ff81fe))) (q (q (w 0x7600e8004828f 0x120cec4f10009 0x5ec00241a1835a 0x96012800482f7) (w 0x120d2ca550009 0x1cc002407580ea 0x6a65d5800480e7 0x1208cc1190009)) (q (w 0x46c00241ad8492 0x3ce07980048237 0x1203cc0790009 0x314c00241af84de) (w 0x4de09b8004836b 0x120bcc01502f1 0x137400240ab8156 0x6ee49e80048373)))) (q (q (q (w 0x8a002c0cf0009 0x9140ec4015802a 0x21a011c1a5013a 0xad42be409d8042) (w 0x12044a986f316e2 0x33e03580c302de 0xa0b7c0df02cd 0x6960188021123e)) (q (w 0x19412a85790359 0x12840d183d7123e 0x2760108003013a 0xc741e48af70451) (w 0xa54084846910c6 0x36f44b286310c9e 0x16ec2de88930382 0x42605e8ae9144a))) (q (q (w 0x25e426a831d01b1 0x1eec3d987a70f6a 0x9c206cc01b0f6e 0x1cfc3a381b1086a) (w 0x2aa20d6c7430e66 0xd643ec838d10ee 0x10d416c852706b6 0x2f406880250132)) (q (w 0x8fc06c81ad0212 0x26206cc01b0006 0xd6c23882d901a2 0x211c3ef85bf017a) (w 0x8fc06c87ad0e72 0x8404e801b0006 0x41204ec1a502de 0x287404e40d9819e))))) (q (q (q (w 0x21c06d8002813b 0x86010809d0213 0x1d1c43185c1102d 0x6c1648979086a) (w 0x6960108028813b 0x15c407a8035123d 0x6a09bc137035b 0x307400b82a101c6)) (q (w 0x1fa2071c7991af6 0x4dc071405380a6 0x31c11f82d9004a 0x26401080c3181a) (w 0x244001402582de 0x6ba071c025009a 0x3f209bc1230092 0x7448f80970186))) (w 0x38e010802501c6 0x7eca0b0201 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1917106),(2,708172730073229160141054795798),(3,15436537994),(4,1072086299564922611997035716622),(5,1695927),(6,1058472913676345383),(7,61149295034321960945753504327458455586),(8,11806425149669825126432),(9,15772377295),(10,1072090532207275337998464704534),(11,15705260247),(13,1753174),(14,1035941725963640878),(15,14631493744),(16,126458535329838),(17,93468824289326),(18,1035927980457803822),(19,4784070647042639330752900292227786498428289034),(20,1785971),(21,15705260215),(22,1058472916629209118),(23,120410349068445),(24,14698537099),(25,1058466318552809536),(27,12148170866),(29,1548469),(30,134704066871402),(31,8671005642624953622574),(32,10551893424771143294983),(33,1022603459960624828984276213807),(34,15436537953),(35,1058445978594336832),(37,15771984011),(38,15771983918),(39,15704932439),(41,71031107228833715094667296),(42,70730646931632093517693066),(44,874050957662197947152369704974),(45,846820508001962220805765464119),(48,8523418197380954710175),(49,1349348909755311244205035061926935494247505952),(50,14698111115),(51,8523382169133892862102),(52,15235506383),(53,14698127515),(54,8671005660219421483147),(55,69521130379293061066121248),(56,14698537139),(57,10738720925),(58,9597550638),(59,1277980),(60,129208119345198),(61,14698143899),(62,33852837827537478504202271),(63,4766908537162942745316768503562271),(64,16375693426),(65,1058459722556989521),(66,6775072593529606585026371066912782),(67,1917043),(68,127243907144476693860114454),(69,61146942257474661218891827075759939618),(71,113255671062606),(72,12013887643),(73,10537361547),(74,10671595675),(75,12617924778),(76,12617859226),(77,4746383458970722347661785047441430),(78,846820508001962254345635110994),(79,8671010163818981802098),(80,542281209981927381692559122446),(81,11806425149669892284448),(83,986405979695562867),(84,1360122824748253219),(85,14429339760),(87,4685536234389827135951622015025174),(91,12617924762),(92,5801351044659167882822575827714079),(93,529892440708975342364601344026),(97,1548445),(99,11946770586),(100,12987435622747251335200),(101,1342130966025822218),(102,7261870192064704909931283600498710),(103,8634062628625394671730),(105,1884343),(107,8670956120620299018355),(108,1053962723220758642),(109,12282388594),(110,103669853607938883508887577),(111,11476754478),(112,1396198901304148006),(113,1035941725963796526),(114,106696226521751309313826838),(115,12685041835),(116,1548461),(117,12684992669),(118,12617924747),(119,255044967754003262176997089294),(120,129207382007947),(121,1040426082593824814),(122,129758144315438),(123,120409141100703),(124,10671579200),(125,313094008879944621460635212745380939137056),(126,8670987648019868114990),(127,129208119550066),(129,129203757498414),(130,14698234013),(131,100617327837352),(132,1917111),(133,96768433111086),(134,314456632491787706380785083905768782487584),(135,710640149700285549333606301718),(136,1841990940500246534),(137,53801368229771473083162638),(138,103366375325810),(139,128653196345391),(140,66497856874319423049252979),(141,14429708334),(142,87421241876526),(143,127005875298350),(144,127004935774254),(147,16624574865262352122691598),(148,14429347855),(149,1040455770146414638),(150,10671579256),(151,129207449002030),(153,1302561),(154,97318121644078),(155,708172735349461831035803394074),(156,15436537920),(157,14429905008),(158,129207784521867),(159,247723820377620494),(160,100616723710066),(161,97318390079534),(162,1277985),(163,129202952159278),(164,26297162157928485549760526),(165,31133418915283602346598425),(166,129205233991726),(167,129204562944139),(168,1179681),(169,33),(170,129204562903086),(172,98966717947950),(173,120960977551519),(174,129758144512046),(176,129205234171950),(177,129203958825006),(178,1040455772025569327),(179,1400970),(180,8670789457197181001843),(181,1859722),(182,12281856078),(184,1040428282355720238),(185,15235260584),(186,129204428587054),(187,100066967896179),(188,8782565635006296249892509514383366),(189,8523418179786486661166),(190,103669853657478479409840153),(192,14832853192),(193,127247965455200005283831830),(194,11806461178467179749408),(196,1042382087327481035551121268758),(197,53801368292831764477640735),(199,569514684466311547505743290383),(200,4464630027627306311705),(201,86867928883230),(202,10847144912192706764806),(203,1058446529088340014),(204,1917109),(205,1035928529676419119),(206,1017933376915955826),(207,127008761110574),(208,118209782210624),(209,120410953375858),(210,126454441336878),(211,127008022642802),(212,120408470012063),(214,1058449828294549550),(216,100066161795102),(217,119309226369078),(218,14698496157),(219,13758709875),(220,12617965682),(221,11946664090),(224,12214730809),(225,98968060395688),(230,8671005656369453064238),(234,1837523629186318408),(235,127008022347799),(243,117659959279639),(245,91277921235013572783104045),(246,1769969634775760968),(247,1035941168288301088),(248,279800745413397015364444094489),(250,57127316186261854995341326),(252,1035941171509780551),(253,195611453197918226425913270297),(254,129208120270962),(255,1017933926738837618),(257,927828391099752463),(258,71032915266509249379713071),(262,7600878292668978028559),(263,15705333875),(264,279803768576604373966018437152),(268,134705409581170),(272,932343540566245422),(274,255045873156951779398740230154),(278,15089589791726120427526),(279,411077715827796721407849408258558233034758),(281,69520835123291595051753504),(284,8523413693780991590447),(286,1035927976296505391),(288,100063075033111),(291,11437499269896189689875),(293,35188063330327),(294,124808731189362),(295,8671005642624014049326),(296,100067639189619),(299,4021867640762111950892),(303,927828392173494287),(304,166029410197518),(306,12214345785),(310,20106885910746344471045829746059583510),(315,15772278899),(316,2398324453952106733582),(317,15705260056),(323,1042382087290700146190479450150),(331,120410953392282),(357,436899197472727065),(362,297135835857889432578000748568),(370,117661569327182),(375,26296202859673312393682958),(391,986406526230118514),(393,2332724718724998253256490438705158),(394,8080642294766793973914),(397,15053002578592818323462),(400,15436898419),(418,124259244089458),(432,124259109585010),(437,116562259992721),(444,14832001057),(449,11437274089914821189654),(454,113256207884352),(469,1058470171944542347),(476,1396215943734378518),(479,1058470171474780360),(483,111229661834623443360555056),(492,279805582297415733729571758112),(496,1058466322848104590),(500,86865781137438),(501,1499274),(505,7932924208287813410846),(507,113647513509919432215298102),(508,981851246267523162),(514,986406527370879090),(515,279803768576604364068803043350),(516,15705260128),(517,57128054056024804384047118),(536,1916979),(540,827014072463315075702471385119),(541,12618117929805699014681),(554,106391301806169801298804766),(557,86441110935733452277014553),(582,4665484102188652763256395961466894),(592,15705358563),(613,1042382087290659613793833115686),(647,113810124955694),(666,819717258212679727),(668,6510092321),(671,986406528108871734),(705,2271889873847502041422045460684834),(706,14315123789751604543522),(709,3547423),(712,3449143),(715,3547439),(716,4464580488031405129753),(743,3186983),(747,3186987),(749,86864707313694),(753,3481903),(764,3547447),(774,3547457),(778,118211728785558),(780,12215115830),(792,3481935),(801,113254932553775),(806,10604331038),(816,1130608),(829,981870487184056384),(846,10588940058399664103456),(889,120410617389210),(916,9261752407),(933,96718234826095207838384153),(954,24181431311140196295327758),(960,1130616),(969,927841585306673206),(970,113647513365766309310562358),(972,128657491673142),(1083,1035945575864393792),(1094,3383655),(1097,3383583),(1101,34155733468823776454246414),(1102,126451421356128),(1103,15435874393),(1104,8486047271590759768153),(1109,1058466873409683663),(1112,19647110820264355939172366),(1114,13825605713),(1115,3449209),(1122,14508844018487257410486286),(1124,3383599),(1129,299615645461932312132019552281),(1142,1035907085978312785),(1145,11142297321521979711530),(1163,10604380193),(1167,1466506),(1177,14508844018487257410519054),(1181,19647258394216945615552526),(1183,279794095989347741577211330592),(1184,279798327561762288056119066655),(1185,3514721),(1196,3383607),(1199,19647073926779507122053142),(1201,195611453197918226425913270294),(1202,3449175),(1205,3383639),(1212,117659958714422),(1223,11806425149670160719904),(1233,19647258394225192422604814),(1234,3383631),(1235,279803768576604378913216659487),(1242,12618009843414642122777),(1248,19647110820264355939139598),(1252,14508844000472858901004302),(1253,3481969),(1265,34154552733070276633559054),(1273,19647258394225192691040270),(1275,35737953558552),(1276,4362543159),(1283,87421509361679),(1284,13208332681418425950255),(1292,13872496541113814548536),(1294,1294369),(1296,279794095952431733781381193750),(1297,19647258430258388293386262),(1308,466999),(1311,3449191),(1330,1035858154019414040),(1333,129207314784410),(1334,299615645461891771489036132384),(1335,1058466322915647686),(1338,13577312604388730609711),(1339,26599578134303431016529942),(1341,1058466873409683595),(1347,16926990841650492131688462),(1352,819754099772031030),(1354,29319698112917294823981070),(1358,117659958239255),(1384,1035927977369919527),(1391,1753177),(1392,111225344855148633803726895),(1396,10551929453568162258970),(1404,34155991687204313848217632),(1410,827042477460455760500823244872),(1422,963870386486984846),(1436,10551929453568162258958),(1437,11437373169657520111647),(1438,12987052816778589241376),(1439,1892490),(1456,15200626076826045120544),(1462,1058470171944542378),(1475,1035927976296177703),(1483,12617969311018801094687),(1487,26296202859679909463449614),(1490,927828388952268815),(1505,1491001),(1511,23878056036510077672480790),(1517,119853277724761),(1521,118209782210698),(1528,7600878300365559554063),(1533,972895731106365598),(1537,12987016787981905813536),(1542,10604478497),(1547,10551893420373096783894),(1550,128657491476510),(1565,8634098664021563957402),(1568,927828395059970191),(1590,8486430102296889712670),(1598,8486430115490425069607),(1602,1035883993079472151),(1605,8485749997727039873047),(1608,1035927977906790439),(1610,129207314825355),(1614,9664077871),(1618,128657491869774),(1627,571996609764109550677863374870),(1628,113257818472505),(1629,279803768724178326555694850080),(1645,15705260144),(1646,927841584031473721),(1664,15705260152),(1666,128658297274470),(1681,1585380325042389024),(1689,16926990787607296603275286),(1700,1884256),(1704,927828391167139870),(1725,15705260096),(1726,8486123837181330317344),(1728,1441251940679155744),(1751,100061397123095),(1754,2398324453952576544793),(1755,11843201539279130247199),(1756,34155991687204313848209440),(1758,113261912113209),(1764,34154552728566677006180377),(1767,12987016787981637378080),(1774,11142342363015744405542),(1788,871610736541923756916582121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2538730 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x61433d8c030fb1 0xdd2061c2d90186 0x3d42be8039025e 0x87c10c83c70a0a) (w 0x193c0618161012e 0x16f444989cb0c06 0x3f402680d1026e 0x2a4401b80968073)) (q (w 0x8340b1803f02e6 0x1a7201fc04d0092 0xfc3ba8123089e 0xe43c987ab0f4e) (w 0x58201cc0fd01a2 0x18c57c82d9043e 0x35440d8872f09aa 0x1cac39d87330e7e))) (q (q (w 0xe602984e90072 0x2f41a1846b05a9 0xa1425f84910926 0x164451f864f047e) (w 0x224c6da809716c2 0x61c0b9821f0b76 0x58c0ba81370776 0x1fb440b88390206)) (q (w 0x1d1c03a88630f76 0x344029803910b2 0x8407e8495009a 0xe60d280e3004a) (w 0x1e6460e80170175 0xfe68080031af6 0x9406880210072 0x3f2012cd49143a)))) (q (q (q (w 0x65c08a839b02e6 0x1340d2816d0282 0x8401580250042 0x15c40a64021804a) (w 0xc84043807b02ba 0x51a012c0290042 0x31408e402b849e 0x1ec0158003123e)) (q (w 0x8201cc0210236 0x5ac07e4053839a 0x84127802b00a6 0x143c02a402b8072) (w 0xe4015801d0236 0x5f421d401d8042 0x340418e827b00a7 0x6c3cc8ca51a0a))) (q (q (w 0x7401c80250236 0x8409980210056 0x1046de401d81a6 0x2f42fc8b3b02f2) (w 0x9609a89168043 0x1fb2015c3f70f6d 0x554001403980b6 0x4d40a181068083)) (q (w 0x16e03d802880ab 0x21b2031c1bb1819 0x1d63db87e9030a 0x2f459e82a101c9) (w 0x30746808d7b0f32 0x2ee00d88b50812 0x30e02080df123d 0x940b840c582ee))))) (q (q (q (q (w 0x30c0748098804b 0x4d400b80ba81a7 0xd461d81210442 0x8c0b882190102) (w 0x34c0e1812b00f2 0x740628041006e 0x940e140238186 0x2640118c0d01d6)) (q (w 0x10406180c5006e 0x36dc17c4023803a 0x19459f801c804b 0xde0148023006b) (w 0x10600e8093167d 0x8c0688035007d 0xd600e803700f2 0x8c01a80411819))) (q (q (w 0x5ec0d680988047 0x67c1078103009a 0x310400e8023023e 0x42c0bd80550442) (w 0x47c107804d0206 0xd600e8023033e 0x67c01a81fd0211 0x2cfa011c01d0046)) (q (w 0xd6011801d02b2 0x5fc07980790331 0x76011801d006a 0x205a011c22b13e5) (w 0x141018ba501f6 0x263c39780bd1672 0x274322860d0b16 0xf643d340058036)))) (q (q (q (w 0x6c00287b312f2 0x4a40118046800b 0x118c1b683cf000a 0x15c42b98d4909fa) (w 0x18c0e382d90642 0x82a002c01d01ce 0x94464801b0252 0x1d43f481c10c06)) (q (w 0x143a187b715a2 0x7416c80e700c6 0x94405b4005838e 0x5243d14005800a) (w 0x6c5d288770e5e 0x21c00280288047 0x81c479818e800b 0x1b92012c22b1bba))) (q (q (w 0x743d1818d03f6 0xa8453289e2806b 0xde00e822b04f2 0x204a01fcdc90dd1) (w 0x944063404180fa 0x1d2c36c4005800a 0x14a44468a08808f 0x634051893f0c06)) (q (w 0x90c14d827e809b 0x1d3404587ba80ab 0x2cc12340638f5e 0x218c01b87e480eb) (w 0xf84407407990be 0x1e400e804900ba 0x27dc17e40798e7e 0x232405686030dca)))))) (q (q (q (q (q (w 0x740c682091392 0x204c01f87d88117 0x22c024805d07c2 0x740c680870052) (w 0x180c023872e807f 0x740c682091192 0x6c402640478e86 0xf8400d8c6d0e5e)) (q (w 0x1d0c02380490252 0x21c03c801d007e 0xc5400d403f8052 0x1f7c03f836b14de) (w 0x11e1b6846508f2 0x1f6401aca390069 0x11e00e8c9d008e 0x1045b683ab02cd))) (q (q (w 0x1e40c680470456 0xc840148087003a 0x7401f85db007e 0x3541718224807f) (w 0x27cc4628707011a 0xdb40e381b51266 0x1eb2020c7af16da 0x1eec26a851b0f26)) (q (w 0x18c4f140478f6e 0x1a2402380411346 0x1edc3d7825b0012 0x1241f08bf08013) (w 0x243d14041803a 0x156c0438029003a 0x1cac3db80410a6a 0xa4043803f0f66)))) (q (q (q (w 0xfe00e80050642 0xec1bc81191819 0x1601f8131000a 0x2db201dc0cd0839) (w 0xa4190806502ce 0xb8c00784fe807f 0x8ac0e380370536 0x1c6c01280a3131e)) (q (w 0x272c00e885f0fca 0x224c30185bd0bc6 0x107411581f8801f 0x49c104852b0046) (w 0x7409f800f031a 0xc84014803f00d6 0x178c2dd8965017a 0x34400d8ae90b7a))) (q (q (w 0x1d41174023800a 0x263c115801100aa 0x2e9463e880b0eba 0x8c02e805704be) (w 0x224c2c885e30c06 0x6c57485bb0b7a 0x1401f80d1003a 0x7403e87e88023)) (q (w 0x8c11580348047 0x3c0c682090c86 0x48c2de85e304c2 0x34400e80110252) (w 0x14014803f00d6 0x194326400f8642 0x16002800f0052 0xc8400482510225))))) (q (q (q (q (w 0x8ac01487b309d2 0x2fc2004c01d0f6e 0xa43d180090026 0x1600e80050e56) (w 0x260af80a90ea9 0x1152002c005010d 0x29ec326400f885a 0x133c19584230302)) (q (w 0x19c052808909a6 0x250c3038029001e 0x7439780a30c16 0x79c0c88a20801f) (w 0x3c39a80118db2 0x232410381c7036e 0x28c4f18603030e 0x1d0c11581b10e8e))) (q (q (w 0x7400280870e5e 0x2694042400f8e66 0x36e430184d31192 0x3a011c22b0146) (w 0x3e04380290026 0x1cd439780110e8d 0x3c00e87430252 0x460258500801f)) (q (w 0xeec377402586e6 0x7405686f90046 0x15541a18582806b 0x148c12188b70112) (w 0x270454385bb0456 0x12e401a8125027e 0x9e437e4035803a 0x7401a886d0456)))) (q (q (q (w 0x6dc048818a806b 0xd201bc02914d6 0x9e4374403593f2 0x3c00e80350c86) (w 0x144c21c4035800a 0x258c044818709a6 0x1fb43f4801d1472 0x4942de86310b76)) (q (w 0x10b40608066807f 0xa454385230aaa 0x6dc09285bb116e 0x3c00e88c5038e) (w 0x92c01f8a39000a 0xd43f687d9001e 0x644372403f800a 0xe3459e4041973e))) (q (q (w 0x6c51c8040808f 0x3c01a87ed007e 0x2f40478188806b 0x4a417e801b0c0e) (w 0x2e9432188171b7a 0x74007803500ba 0x3c13b8086801f 0x29413289c0801f)) (q (w 0xa4115803700ce 0x40654035803a 0x16142e785d7032a 0x23140d582a703d2) (w 0x2a745e789c11276 0x12e43db822b006a 0x1ebc3a681b309d2 0x743d387bb0f46))))))) (q (q (q (q (q (q (w 0x21c395801d17e2 0x21c13b800f000a 0x300c23480f08003 0x161dd8059167e) (w 0x112411683350635 0x165c0da800900ee 0x2a5432d801906b2 0x101c6e7889b134e)) (q (w 0x2841ef8005085a 0x6c25c801d0776 0x3c42b78024800b 0x1f6400287de8013) (w 0x4ec094891f0226 0x16004801d0036 0x2a541ac80d1014d 0x2b7c1dd805d134e))) (q (q (w 0x44a007c411003a 0x743ec8019923e 0xbe0178104804b 0x8b408880b514ed) (w 0x11cc1e181d50626 0x10d40648b3d08ea 0x183465c80a2806b 0x14402b80350cb6)) (q (w 0x1d743ec8817004a 0x1dc00e800f1016 0x643ef400f805e 0x2400e800f0406) (w 0x243308001000a 0x247c1f940058052 0xa409480090046 0x1ccc00e87391aa2)))) (q (q (q (w 0x143a180010e5e 0x10d41f48210801f 0x1d0c39987390e8e 0x1400787350e5e) (w 0x240034005803a 0x1600080050052 0x21a003c06f108d 0x29d44284005800a)) (q (w 0x4f2007c4ab095a 0x2c002401986e2 0x5da000ca1d0002 0x55c039400582ce) (w 0x8e02f8b1c8017 0x960d4840b016d 0x21a01ac1330001 0x16c000800502d2))) (q (q (w 0x35c1f540058002 0x40d08029010e 0x247c0124005800a 0x400e81290012) (w 0x59c0d44025810e 0x35c01fc91f006f 0x960438001004a 0x9411580090cc1)) (q (w 0xa4002801d010e 0x601a800100b6 0x1663e83830dd1 0x1b82004c31d0075) (w 0x2a1c24687ad0296 0xa6060830e804b 0x3040d340358002 0x2f6c02e8df88077))))) (q (q (q (q (w 0x8cc1dd82110326 0x182c4d289431a92 0xec0f780a30c06 0x28745e1801d006a) (w 0x22c201ac0010156 0x8cc108819300ba 0xec0f7822b1a92 0x2ac50e8bc3003a)) (q (w 0xd601a80d10002 0x162c0108bf10249 0x61c18b841b0c8a 0x7f4016809f02ca) (w 0x8600d8001003a 0x97c3db8ad105dd 0x8f411982110e86 0x8450e8bc303de))) (q (q (w 0xd400d81e715be 0x1e02010ca1d003a 0x12016c7291afa 0x27044ac8bf100ba) (w 0xee051822b0c06 0x4020c0ff167d 0x1ce40c982108093 0x71c06881408097)) (q (w 0x12c02e89411162 0x74115800102da 0x6e402e81f48097 0x8ac02583e90336) (w 0x12e000816d003a 0x1be441280ef10bd 0x2ac3a1825f1086 0x7450e81390096)))) (q (q (q (w 0x84024800102da 0x21b40c187b68043 0x305c4e085bb0456 0x12e000801d00ba) (w 0x7414f80090de9 0x2651f89650b22 0x1eb4370814b0f65 0x7460b85bb0012)) (q (w 0x1f9406e80388013 0x8fc1dc40398dca 0x164405680210006 0x1e8c397845b0b76) (w 0x287400e86e50fb2 0x40eb804a809b 0x10c451040559786 0x2b402cc81300af))) (q (q (w 0x7402a86e90f4e 0x12e5e1804a80ab 0x12c37480590f4d 0x74010805503ce) (w 0x278a025c04d143a 0x12c055803b1916 0x2f0c00e805d0002 0x5a01dca1d009a)) (q (w 0x84000803b0a7e 0x34401480168077 0x31f466e80ad1a66 0x401d86e90f4e) (w 0x13450e801d0042 0x8fc01240298096 0x7402e8009009e 0x9a004c1e70036)))))) (q (q (q (q (q (w 0xbbc2fb895900a2 0x31f466e82e5000a 0x202c3ae86e90f4e 0xa400d81e70012) (w 0x2874010801d0096 0x15c3a14005809a 0x1b64395803503ce 0x8450e804d000a)) (q (w 0x160108109003a 0x7fc187823f01c1 0x1040f7400980f6 0x7ba010c00102a6) (w 0x54c3ec80ab021a 0x1b943ef87ed0882 0x963d180011786 0x54404a8023022d))) (q (q (w 0x155a011c01d028a 0x17e434b8283001a 0xc5c4da864512d6 0x3621b81fd196e) (w 0x1fb43ef80e5008d 0x1fb401c800d0046 0x9400d8daf1786 0x7400280010fbe)) (q (w 0xda006c7a30dca 0x82012c00101b6 0x1405f82910532 0x86000800d01b6) (w 0x94010816b0339 0x3406d8005029e 0x3600681090002 0x860d18c95007d)))) (q (q (q (w 0x228412b81eb0f75 0x2be444f83f50686 0x348c1dd8211078e 0x272c30188c90456) (w 0x28c30589430c12 0x211c44e84ca804b 0x743d68b87107e 0x9411940278002)) (q (w 0x181c2748049004e 0x405581530146 0xa65e1800d003a 0x1be40fc805310d9) (w 0x411980250f6e 0x8f429c801d047a 0x13a4006801d0092 0x96014801b1786))) (q (q (w 0x1eb4014c0b100ad 0x56c00b40358dde 0x7b430f8b0506b2 0x11a41c283f50686) (w 0x32ec5708dcf15f2 0x269411584110776 0x3c30589430c06 0x54c05186091396)) (q (w 0xde0eb8056801f 0x54c00086ef0f5a 0xdc3d34039803a 0x12e401c800f0dd2) (w 0x9400e800d000a 0x405581531786 0x240c6800e806f 0x9c00b82330c32))))) (q (q (q (q (w 0x181c4ac80370942 0x54c05580a30c06 0x7400680050002 0x1e9a004cbc3004a) (w 0xd410886e90052 0xbc04d871e801f 0x90466d886d10a2 0x3c3db88430df2)) (q (w 0x2400d802315be 0x1400e80251786 0xb6407b4009801a 0x247c0528a23080a) (w 0xc00b81a7047e 0x7c2007c1530002 0x13c66d827b047e 0x36c0a78be28047))) (q (q (w 0x11400340258002 0x1400e8049004a 0x240848009001a 0x2862002c0050266) (w 0x1a845e187ed0882 0x1f943ef80ad002a 0x81439786e50f46 0x74000839b02da)) (q (w 0x3b40b34007800a 0xdc40084009812e 0xf400485710102 0x1cfa004c00109d2) (w 0x1e540218281190a 0x12541268bfb085a 0x411f8959003a 0x4600c891e801b)))) (q (q (q (w 0x181c45b8009001a 0x1c1158d810c06 0x2f0c00e82050156 0x4002839b02da) (w 0xcc08780b8800f 0x1f7c16584370fba 0x6c39786e50f46 0x141cd816d03ce)) (q (w 0xca40b240098002 0x740fe8361077e 0x36000839b02da 0x11340c688ab1061) (w 0x123c1e7828308d2 0x22dc4a184190056 0x181c305895912d6 0x166200cc01b0c06))) (q (q (w 0x2b44165801307f2 0x1edc37c886d10be 0x8f400c80a30e86 0x4e56f81e70036) (w 0x40fe80110019 0x245e18012801b 0x41cd816d003a 0x1e0038005001a)) (q (w 0x7411c8069002d 0x4002839b02da 0x1a842ab4009800e 0x2b400a84d50882) (w 0x1e8c3ef87e50fda 0x2f0c00e872f0dca 0x4002839b02da 0x185405282808023)))))))) (q (q (q (q (w 0x8fc29f81a312b2 0x28c00180170c06 0x5b45e1801d0022 0xd1400080050736) (w 0x1c05580090942 0x1ac37940098002 0x26c5cb870b079e 0x1fb416587dd02fa)) (q (w 0x1f8437287a30fbe 0x461cd816d0e5e 0x4e018891f009d 0x1edc3d6826d0f75) (w 0x400e87af0dc2 0x540098022802b 0x79c00d8adf0022 0x5b40048007003a))) (q (q (w 0x287400080050736 0x3e414b8016800f 0x5b400e823900c2 0x3400080070736) (w 0x3643854009800a 0x6c6d7809b1af6 0x186400687df0012 0x141cd816d000e)) (q (w 0x1fb437287e10002 0x1c7c06780f68013 0x2bc04d82d90046 0x15c436884310a2) (w 0x3c00d801d0162 0x18645e1800d0012 0x141cd816d000e 0xc408b40098002)))) (q (q (q (w 0x2413d800f80f6 0x14003800d003a 0x36007801c8013 0x110446980831af9) (w 0x1c00e87e90fbe 0x41cd816d1786 0x243f287ed0dca 0x1c40014011800a)) (q (w 0xe00880051af6 0x4b44f18a0712bd 0x1c6a008c22b1922 0x23b4418846f0016) (w 0x11042498a6d091e 0x28c30589430022 0x634143400b803a 0x181c00586fd0dea))) (q (q (w 0x8400f80a31a92 0x2f0c0048007003a 0xc000839b02da 0xb400e400b800a) (w 0x24003806d0012 0x1864002800b0036 0x141cd816d000e 0x3c00b40098002)) (q (w 0x34011400b803a 0x1c00e800b0036 0x18640048003000a 0x141cd816d000e) (w 0x1530002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h61 h67 h73 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538730 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4097,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1129,(R u98 Z2145 98),Z3613⟩,⟨Z401,(R (R Z1364 u31 31) u59 59),(R u126 Z2365 126),Z3828⟩,⟨Z677,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z3941⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),Z3318,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4118,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1184,Z2205,Z3649⟩,⟨(R Z484 u2 2),Z1401,(R Z2537 u97 97),Z3864⟩,⟨(R (R Z747 u31 31) u47 47),Z1768,(R u61 Z2918 61),Z3958⟩,⟨(R Z966 u67 67),(R (R Z1983 u47 47) u55 55),Z3397,Z4034⟩⟩,⟨⟨⟨Z262,(R Z4136 u112 112),Z262,Z262⟩,Z1236,Z2242,Z3721⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R u61 Z1466 61),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨Z786,(R u34 Z1812 34),Z2965,Z3976⟩,⟨(R u82 Z1010 82),Z2025,Z3467,Z4053⟩⟩,⟨⟨⟨Z329,Z4155,Z329,Z329⟩,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3771⟩,⟨Z633,Z1512,Z2671,(R Z3923 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,(R u63 (R u61 Z3138 61) 63),Z3995⟩,⟨Z1070,Z2093,Z3539,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4105 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3617⟩,⟨(R u1 Z411 1),Z1370,Z2446,Z3832⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),(R Z2778 u62 62),Z3945⟩,⟨Z922,Z1929,Z3325,Z4020⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4122 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1190,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨Z516,Z1412,(R u34 (R u18 Z2551 18) 34),Z3869⟩,⟨(R (R Z773 u95 95) u111 111),Z1778,(R u61 Z2930 61),Z3963⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3432,Z4039⟩⟩,⟨⟨⟨Z300,Z4141,Z300,Z300⟩,Z1251,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3741⟩,⟨Z572,Z1479,(R (R Z2641 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨Z791,(R u98 Z1826 98),(R u126 Z2997 126),Z3981⟩,⟨Z1025,Z2041,Z3493,Z4057⟩⟩,⟨⟨⟨Z336,(R Z4160 u124 124),Z336,Z336⟩,(R u18 Z1305 18),Z2329,Z3787⟩,⟨Z647,Z1534,Z2700,(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,(R u128 (R u126 Z3214 126) 128),(R Z3999 u112 112)⟩,⟨(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3553,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4109,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1167,Z2170,Z3632⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3848⟩,⟨Z694,(R u98 Z1739 98),Z2872,Z3950⟩,⟨Z938,(R u98 Z1938 98),Z3333,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4127,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1197,Z2226,Z3684⟩,⟨Z522,(R (R (R Z1443 u76 76) u96 96) u124 124),(R u98 (R u82 Z2577 82) 98),(R Z3895 u76 76)⟩,⟨Z777,(R (R Z1795 u67 67) u97 97),Z2946,Z3967⟩,⟨(R u18 Z983 18),Z2011,Z3445,Z4043⟩⟩,⟨⟨⟨Z314,(R Z4145 u120 120),Z314,Z314⟩,Z1268,Z2285,Z3759⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),(R Z3914 u120 120)⟩,⟨Z795,(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z3985⟩,⟨Z1053,Z2065,Z3500,(R Z4061 u120 120)⟩⟩,⟨⟨Z346,(R u82 Z1319 82),Z2338,Z3794⟩,⟨Z654,(R u126 Z1546 126),(R u61 Z2717 61),(R Z3932 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1894,(R u128 (R u126 Z3218 126) 128),Z4006⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3572,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨Z459,Z1394,Z2511,Z3860⟩,⟨Z720,Z1751,(R (R Z2883 u55 55) u64 64),Z3954⟩,⟨Z950,Z1955,Z3341,Z4029⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4131 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1211,Z2231,Z3697⟩,⟨Z529,(R u61 Z1454 61),Z2594,Z3900⟩,⟨Z781,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R Z3972 u112 112)⟩,⟨(R u82 Z999 82),Z2017,Z3462,Z4047⟩⟩,⟨⟨⟨Z318,(R Z4149 u124 124),Z318,Z318⟩,(R Z1286 u73 73),(R Z2298 u47 47),Z3763⟩,⟨Z622,Z1500,Z2655,(R Z3919 u76 76)⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),Z1852,(R Z3097 u64 64),Z3989⟩,⟨Z1063,Z2077,Z3521,(R Z4067 u96 96)⟩⟩,⟨⟨Z362,(R u82 Z1329 82),(R u126 Z2361 126),Z3813⟩,⟨Z664,(R (R Z1629 u31 31) u64 64),Z2736,(R (R Z3936 u76 76) u120 120)⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R u126 Z3222 126),(R Z4010 u120 120)⟩,⟨(R u82 Z1107 82),(R u34 Z2132 34),Z3579,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4099 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1135,(R u98 Z2148 98),Z3614⟩,⟨Z402,(R (R Z1366 u31 31) u59 59),(R u126 Z2374 126),Z3829⟩,⟨Z678,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),Z3942⟩,⟨(R u82 Z914 82),(R u34 Z1918 34),Z3319,Z4017⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4119,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1186,Z2211,Z3651⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1404,(R Z2538 u97 97),Z3865⟩,⟨(R (R Z748 u31 31) u47 47),Z1769,(R u61 Z2919 61),(R Z3959 u124 124)⟩,⟨(R Z967 u67 67),(R (R Z1984 u47 47) u55 55),Z3399,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4137 u112 112) u120 120),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1239,Z2247,Z3722⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R u61 Z1467 61),(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨Z787,(R u34 Z1813 34),Z2968,(R Z3977 u120 120)⟩,⟨(R u82 Z1011 82),Z2028,Z3488,Z4054⟩⟩,⟨⟨⟨Z330,(R Z4156 u124 124),Z330,Z330⟩,(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨Z634,Z1514,Z2673,(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,(R u63 (R u61 Z3139 61) 63),Z3996⟩,⟨Z1072,Z2096,Z3540,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4106,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3618⟩,⟨(R u1 Z414 1),Z1375,Z2453,Z3833⟩,⟨Z690,(R u98 Z1735 98),(R u126 Z2787 126),(R Z3946 u96 96)⟩,⟨Z924,(R u98 Z1932 98),Z3326,Z4022⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4124 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1191,(R (R Z2222 u111 111) u123 123),Z3672⟩,⟨Z517,Z1413,(R u34 (R u18 Z2557 18) 34),Z3872⟩,⟨(R (R Z774 u95 95) u111 111),Z1780,(R u61 Z2931 61),Z3964⟩,⟨(R u18 Z972 18),(R (R Z2008 u111 111) u119 119),Z3434,Z4040⟩⟩,⟨⟨⟨Z308,Z4142,Z308,Z308⟩,Z1260,Z2276,Z3745⟩,⟨Z585,Z1481,(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨Z792,(R u98 Z1827 98),(R u126 Z2998 126),Z3982⟩,⟨Z1048,Z2044,Z3495,Z4058⟩⟩,⟨⟨⟨Z340,(R Z4162 u120 120),Z340,Z340⟩,(R u18 Z1306 18),Z2330,Z3789⟩,⟨Z648,(R u126 Z1535 126),(R u61 Z2705 61),(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,(R u128 (R u126 Z3215 126) 128),(R Z4000 u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2115 u73 73) u97 97),Z3559,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4110 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),Z2172,Z3633⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),(R (R Z2460 u47 47) u64 64),Z3849⟩,⟨Z695,(R u98 Z1742 98),Z2878,Z3951⟩,⟨Z940,(R u98 Z1942 98),Z3335,Z4026⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4128,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1199,Z2228,Z3686⟩,⟨Z524,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z778,(R (R Z1796 u67 67) u97 97),Z2947,Z3969⟩,⟨(R u18 Z985 18),Z2013,Z3449,Z4044⟩⟩,⟨⟨⟨Z315,(R Z4146 u120 120),Z315,Z315⟩,Z1274,(R u61 Z2286 61),Z3760⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),Z2647,Z3915⟩,⟨Z796,(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z3986⟩,⟨Z1057,Z2067,Z3505,Z4062⟩⟩,⟨⟨(R Z347 u67 67),(R u82 Z1322 82),Z2342,Z3795⟩,⟨Z658,(R Z1547 u96 96),(R u61 Z2718 61),(R Z3933 u76 76)⟩,⟨(R u82 Z901 82),Z1898,(R u128 (R u126 Z3219 126) 128),Z4007⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3575,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4115 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨Z471,Z1395,Z2512,Z3861⟩,⟨Z722,Z1752,(R (R Z2884 u55 55) u64 64),Z3955⟩,⟨Z952,Z1958,Z3353,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4133 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,Z2233,Z3706⟩,⟨Z530,(R u61 Z1456 61),Z2604,Z3901⟩,⟨Z783,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z3973⟩,⟨(R u82 Z1000 82),Z2019,Z3463,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z319,(R Z4150 u124 124),Z319,Z319⟩,Z1288,Z2307,Z3764⟩,⟨Z630,Z1501,Z2664,(R Z3920 u76 76)⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1854,(R u63 (R u61 Z3135 61) 63),Z3991⟩,⟨Z1064,Z2080,Z3524,(R Z4068 u96 96)⟩⟩,⟨⟨Z377,(R u82 Z1332 82),Z2362,Z3817⟩,⟨(R Z665 u73 73),(R (R Z1630 u31 31) u64 64),Z2745,(R Z3937 u76 76)⟩,⟨(R u82 Z907 82),Z1905,(R u126 Z3223 126),Z4011⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3582,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4103,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3615⟩,⟨Z404,(R (R Z1367 u31 31) u59 59),(R u126 Z2375 126),Z3830⟩,⟨Z679,(R u34 (R u1 Z1669 1) 34),Z2753,Z3943⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),Z3321,Z4018⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4120 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1187,(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z512,Z1406,(R Z2539 u97 97),Z3866⟩,⟨(R (R Z749 u31 31) u47 47),Z1770,Z2922,Z3961⟩,⟨(R Z969 u67 67),Z1985,Z3418,Z4036⟩⟩,⟨⟨⟨Z275,(R Z4138 u112 112),Z275,Z275⟩,Z1247,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3724⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R Z1468 u31 31),Z2623,Z3907⟩,⟨Z789,(R u34 Z1814 34),Z2969,Z3978⟩,⟨(R u82 Z1012 82),Z2031,Z3489,Z4055⟩⟩,⟨⟨⟨Z334,(R Z4158 u120 120),Z334,Z334⟩,(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨Z643,(R Z1525 u62 62),Z2683,(R (R Z3925 u76 76) u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,(R u63 (R u61 Z3140 61) 63),Z3997⟩,⟨Z1074,Z2102,Z3542,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4107,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,Z1158,(R u98 Z2160 98),Z3619⟩,⟨(R u1 Z417 1),Z1381,(R (R Z2456 u47 47) u64 64),Z3842⟩,⟨Z691,(R u98 Z1736 98),(R u126 Z2788 126),Z3947⟩,⟨Z935,(R u98 Z1936 98),Z3327,Z4023⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4125,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1192,Z2223,Z3680⟩,⟨Z518,Z1415,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R (R Z775 u95 95) u111 111),Z1789,Z2932,Z3965⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3437,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z309,Z4143,Z309,Z309⟩,Z1262,(R u61 Z2282 61),Z3756⟩,⟨Z588,Z1490,(R Z2644 u123 123),Z3912⟩,⟨Z793,(R u98 Z1828 98),(R Z3015 u124 124),Z3983⟩,⟨Z1051,(R (R Z2063 u112 112) u120 120),Z3496,Z4059⟩⟩,⟨⟨⟨Z341,(R (R Z4163 u120 120) u124 124),Z341,Z341⟩,(R u18 Z1308 18),Z2331,Z3791⟩,⟨Z652,(R u126 Z1536 126),(R u61 Z2708 61),(R Z3930 u76 76)⟩,⟨(R u18 Z891 18),Z1892,(R u128 (R u126 Z3216 126) 128),Z4002⟩,⟨(R u18 Z1087 18),Z2117,Z3560,(R (R Z4077 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4111,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3635⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),Z2488,Z3854⟩,⟨Z703,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2880 u55 55) u64 64),(R Z3952 u112 112)⟩,⟨Z941,(R u98 Z1943 98),Z3337,Z4027⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4129 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1200,Z2229,Z3688⟩,⟨Z525,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z779,Z1799,Z2948,Z3970⟩,⟨(R u82 Z997 82),Z2014,Z3452,Z4045⟩⟩,⟨⟨⟨Z316,Z4147,Z316,Z316⟩,(R Z1282 u73 73),(R u61 Z2295 61),Z3761⟩,⟨Z620,(R Z1498 u125 125),Z2652,(R Z3916 u124 124)⟩,⟨Z797,(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),(R Z3987 u96 96)⟩,⟨Z1058,Z2068,Z3506,(R Z4063 u124 124)⟩⟩,⟨⟨(R Z348 u67 67),(R u82 Z1323 82),Z2344,Z3800⟩,⟨Z659,Z1617,Z2732,(R Z3934 u76 76)⟩,⟨(R u82 Z902 82),(R Z1900 u97 97),(R u126 Z3220 126),Z4008⟩,⟨(R u18 Z1095 18),(R u34 Z2128 34),Z3577,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4116,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3642⟩,⟨Z472,Z1399,Z2513,Z3862⟩,⟨Z724,Z1763,Z2912,Z3956⟩,⟨Z961,(R (R Z1979 u47 47) u55 55),Z3375,Z4031⟩⟩,⟨⟨⟨Z247,(R Z4134 u112 112),Z247,Z247⟩,(R (R Z1234 u96 96) u120 120),Z2235,Z3716⟩,⟨Z531,(R u61 Z1457 61),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z784,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),Z3974⟩,⟨(R u82 Z1007 82),Z2020,Z3464,(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z320,Z4153,Z320,Z320⟩,(R u18 Z1290 18),Z2309,Z3765⟩,⟨Z631,Z1502,Z2665,(R Z3921 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1856,(R u63 (R u61 Z3136 61) 63),Z3993⟩,⟨Z1065,Z2089,Z3525,(R Z4069 u96 96)⟩⟩,⟨⟨Z378,Z1341,(R u126 Z2363 126),Z3823⟩,⟨(R Z666 u73 73),(R (R Z1631 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),(R (R Z3938 u76 76) u124 124)⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),(R u126 (R Z3228 u125 125) 126),Z4012⟩,⟨(R u82 Z1113 82),(R u34 Z2135 34),Z3589,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4104,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3616⟩,⟨(R u1 Z408 1),Z1369,(R Z2377 u112 112),Z3831⟩,⟨Z680,(R u34 Z1723 34),Z2756,Z3944⟩,⟨Z917,(R u34 Z1923 34),Z3324,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4121,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1189,(R (R Z2219 u111 111) u123 123),Z3668⟩,⟨Z513,Z1407,Z2541,Z3868⟩,⟨(R (R Z750 u31 31) u47 47),Z1777,(R u61 Z2929 61),Z3962⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z3420,Z4038⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4139 u112 112) u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3726⟩,⟨Z571,Z1478,Z2636,Z3908⟩,⟨Z790,(R u34 Z1815 34),(R Z2990 u62 62),(R Z3979 u124 124)⟩,⟨Z1023,Z2034,Z3491,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z335,Z4159,Z335,Z335⟩,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3784⟩,⟨Z646,(R u126 Z1533 126),(R (R Z2699 u120 120) u124 124),(R Z3926 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,(R (R u61 Z3149 61) u62 62),Z3998⟩,⟨Z1076,(R (R Z2112 u73 73) u97 97),Z3543,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4108,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1161,Z2166,Z3620⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3847⟩,⟨Z692,(R u98 Z1737 98),(R Z2802 u120 120),Z3949⟩,⟨Z936,(R u98 Z1937 98),Z3328,Z4024⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1196,Z2224,Z3683⟩,⟨Z519,Z1418,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),(R Z2936 u59 59),(R Z3966 u96 96)⟩,⟨(R u18 Z982 18),(R (R Z2010 u111 111) u119 119),Z3439,Z4042⟩⟩,⟨⟨⟨Z310,Z4144,Z310,Z310⟩,Z1265,(R u61 Z2284 61),Z3758⟩,⟨Z590,(R (R Z1495 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3913⟩,⟨Z794,(R u98 Z1829 98),Z3091,Z3984⟩,⟨Z1052,Z2064,Z3498,Z4060⟩⟩,⟨⟨⟨Z342,(R Z4165 u124 124),Z342,Z342⟩,(R u82 Z1316 82),Z2333,Z3792⟩,⟨Z653,(R u126 Z1545 126),(R u61 Z2709 61),(R (R Z3931 u76 76) u112 112)⟩,⟨(R u18 Z894 18),Z1893,(R u128 (R u126 Z3217 126) 128),Z4004⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),Z3561,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4112 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1178 u119 119),(R Z2192 u47 47),Z3637⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2499,Z3858⟩,⟨Z719,Z1746,(R (R Z2881 u55 55) u64 64),Z3953⟩,⟨Z948,(R u98 Z1948 98),Z3339,Z4028⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1202,Z2230,Z3690⟩,⟨Z528,Z1447,(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨Z780,(R u34 Z1800 34),Z2958,Z3971⟩,⟨(R u82 Z998 82),Z2016,Z3460,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z317,Z4148,Z317,Z317⟩,(R Z1285 u73 73),(R u61 Z2296 61),Z3762⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2653,(R Z3918 u76 76)⟩,⟨Z805,(R u98 Z1841 98),(R (R Z3096 u59 59) u64 64),(R Z3988 u96 96)⟩,⟨Z1059,Z2076,Z3517,(R Z4065 u96 96)⟩⟩,⟨⟨(R Z349 u67 67),(R u82 Z1325 82),(R Z2354 u62 62),Z3810⟩,⟨Z660,(R (R Z1628 u31 31) u64 64),Z2733,(R Z3935 u76 76)⟩,⟨(R u82 Z903 82),(R Z1901 u97 97),(R u126 Z3221 126),(R Z4009 u120 120)⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3578,Z4087⟩⟩⟩,⟨⟨⟨⟨Z194,Z4117,Z194,Z194⟩,Z1182,Z2198,Z3644⟩,⟨(R Z483 u2 2),Z1400,Z2525,Z3863⟩,⟨Z735,Z1764,(R u61 Z2917 61),(R Z3957 u120 120)⟩,⟨(R Z964 u67 67),(R (R Z1982 u47 47) u55 55),Z3395,(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z256,(R Z4135 u112 112),Z256,Z256⟩,Z1235,Z2240,Z3719⟩,⟨Z557,(R u61 Z1465 61),(R (R Z2616 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨Z785,(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z3975⟩,⟨(R u82 Z1009 82),Z2021,Z3465,Z4051⟩⟩,⟨⟨⟨Z328,(R Z4154 u120 120),Z328,Z328⟩,(R u18 Z1293 18),Z2320,Z3769⟩,⟨Z632,Z1503,Z2670,(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,(R u63 (R u61 Z3137 61) 63),Z3994⟩,⟨Z1069,Z2091,Z3536,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z400,(R (R Z1363 u31 31) u59 59),Z2364,Z3826⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z3940⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),Z3317,(R Z4013 u124 124)⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3602,(R Z4095 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
