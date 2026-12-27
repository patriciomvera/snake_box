import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131957099724906) (lf 141838208024582) (lf 141838208024582)) (lf 63225878470707) (lf 14430150809) (lf 3260675)) (node (lf 14161207443) (lf 12550824091) (lf 6510338139) (lf 3244363)) (node (lf 120409073868939) (lf 7047028807) (lf 59930564976683) (lf 3252619)) (node (lf 127005875298439) (lf 62127843434573) (lf 2007157) (lf 117658348077086))) (node (node (lf 11208417415) (lf 4094074931) (lf 1117010369560772760) (lf 3473695)) (node (lf 47830836371475) (lf 139100906021045) (lf 15101305041) (lf 3490135)) (node (lf 18144022454287) (lf 120410416455883) (lf 62129722712109) (lf 3441023)) (node (lf 7181017131) (lf 1728595) (lf 139104933028021) (lf 131953610063926))) (node (node (lf 13624270987) (lf 170427993702422) (lf 1810525) (lf 3457327)) (node (lf 118209782145159) (lf 175930450772000) (lf 1612345848116297798) (lf 3309923)) (node (lf 18144022470681) (lf 6241755211) (lf 1080994218401956012) (lf 1982578)) (node (lf 11879686315) (lf 120410953375891) (lf 68727329366109) (lf 126457662455886))) (node (node (lf 113810124955787) (lf 833265998702641304) (lf 121510733455517) (lf 3277117)) (node (lf 50031738707987) (lf 12027736546106405347334) (lf 66528037642281) (lf 3178861)) (node (lf 123156108132504) (lf 1695823) (lf 1990771) (lf 138548666662936)) (node (lf 1450033) (lf 16443482325) (lf 1056863) (lf 128657491050586)))) (node (node (node (node (lf 9799024774) (lf 136355548954736) (lf 9799024774) (lf 9799024774)) (lf 11289920813158069854226) (lf 16711868617) (lf 3350935)) (node (lf 86321931657363) (lf 4094124085) (lf 6376087639) (lf 3457359)) (node (lf 1286173) (lf 15638012103) (lf 1630361895557480490) (lf 3449251)) (node (lf 3288670247) (lf 123709085573325) (lf 68727329415221) (lf 128653464518686))) (node (node (lf 1138699) (lf 12416622771) (lf 12765570287955625001034) (lf 3244321)) (node (lf 47832447049751) (lf 139100905971869) (lf 123709823778976) (lf 3473755)) (node (lf 10551960966121102983182) (lf 120410282221707) (lf 68727060930605) (lf 1245208)) (node (lf 10994736881380184383498) (lf 63228026216531) (lf 1135041812513849524) (lf 117660227125306))) (node (node (lf 7453250302387237781643) (lf 12416639143) (lf 53332555816989) (lf 3309875)) (node (lf 1261025489527685128) (lf 1679561) (lf 128108608643271) (lf 3457383)) (node (lf 53328528793625) (lf 7315628109) (lf 62129722695729) (lf 86871619387416)) (node (lf 11879686285) (lf 1089988771796639890) (lf 14020102025498824769596) (lf 136353267253326))) (node (node (lf 1204243) (lf 33539064422427) (lf 139103322218709) (lf 3440961)) (node (lf 87421711769739) (lf 113812943986823) (lf 132506789404873) (lf 3375473)) (node (lf 1482925) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 113260167282716)) (node (lf 925745) (lf 47834326425623) (lf 8658067553) (lf 138553095848026)))) (node (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 133602810945683) (lf 15101239449) (lf 3547567)) (node (lf 1237015) (lf 68723570860085) (lf 6376054815) (lf 3342673)) (node (lf 103914386186389) (lf 1663051) (lf 129758144512202) (lf 3375485)) (node (lf 11879653543) (lf 132506252353743) (lf 13724936103172250435636) (lf 138549069316126))) (node (node (lf 2885902347) (lf 12416622741) (lf 121510733439179) (lf 3260709)) (node (lf 87421443301511) (lf 1532087) (lf 194621209362531) (lf 3318163)) (node (lf 88521357615247) (lf 129206509461643) (lf 132507057873101) (lf 1523770)) (node (lf 102266125508746) (lf 12470512453668838203410) (lf 1693423836756607080) (lf 128655343566906))) (node (node (lf 2080497675) (lf 12282290327) (lf 68725987057693) (lf 3473719)) (node (lf 32437673631771) (lf 1630279) (lf 127558852591782) (lf 3211625)) (node (lf 6509830173) (lf 13758980237) (lf 13577380161132188794928) (lf 117657945423896)) (node (lf 3288686631) (lf 7852433491) (lf 139104664395965) (lf 126458199326806))) (node (node (lf 5570224147) (lf 1414163272302936090) (lf 139103322218653) (lf 3547567)) (node (lf 120407060603027) (lf 127008023109831) (lf 136905372803273) (lf 3506545)) (node (lf 6912548903) (lf 113813078204559) (lf 134706483716275) (lf 126454307012636)) (node (lf 16107577516) (lf 12617996332616565440534) (lf 1056889) (lf 133055940280416)))) (node (node (node (lf 13355786375) (lf 837769598330101906) (lf 16711950489) (lf 3244315)) (node (lf 30238650343447) (lf 8389107757) (lf 12987084341976450695248) (lf 3359063)) (node (lf 8117414157133615939724) (lf 50033081278475) (lf 129207784521898) (lf 3539325)) (node (lf 15637815465) (lf 1080978823360118984) (lf 139104664576213) (lf 119858981978166))) (node (node (lf 11476770955) (lf 16443154581) (lf 990912328639266970) (lf 3309867)) (node (lf 118208171532435) (lf 4094042145) (lf 16242229475) (lf 3490145)) (node (lf 10671579287) (lf 1053955576194228362) (lf 130307900154029) (lf 1835104)) (node (lf 7315234859) (lf 133605361361107) (lf 16712114361) (lf 138550948364346))) (node (node (lf 43432789794823) (lf 136901614297257) (lf 123709890977997) (lf 3391803)) (node (lf 50029859659795) (lf 47834057990151) (lf 62129454243881) (lf 3441003)) (node (lf 123705863954589) (lf 15906611405) (lf 132506990739632) (lf 128653061865496)) (node (lf 166029477363750) (lf 16443416787) (lf 139104597278908) (lf 136353804124246))) (node (node (lf 10403094675) (lf 12685107355) (lf 8265136760400524181660) (lf 3342661)) (node (lf 120407194820755) (lf 963883583378350214) (lf 1080992019110232232) (lf 3424627)) (node (lf 6912532487) (lf 114363102445710) (lf 134156727894194) (lf 138548935098396)) (node (lf 63225610018867) (lf 118211661586583) (lf 3162371) (lf 131956831289446))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 63225610002451) (lf 15101255881) (lf 3285391)) (node (lf 12013756563) (lf 12550758555) (lf 6510338135) (lf 3293515)) (node (lf 6862900449933387776138) (lf 7047094345) (lf 1630362445917470794) (lf 3375481)) (node (lf 100066833784966) (lf 53331750412361) (lf 68727597867123) (lf 119857371365406))) (node (node (lf 13355901063) (lf 7852171315) (lf 1117015867118911640) (lf 3490079)) (node (lf 47832446984211) (lf 103916399599773) (lf 15101304993) (lf 3539287)) (node (lf 18144022421519) (lf 129206509478091) (lf 68726792478797) (lf 3473791)) (node (lf 3959775243) (lf 50033618231379) (lf 139104664330421) (lf 136351656640566))) (node (node (lf 11476885643) (lf 170427993604118) (lf 53332555817045) (lf 3506479)) (node (lf 6715326495144419672198) (lf 630857) (lf 1612345848116297766) (lf 3342691)) (node (lf 2214846493) (lf 7315497035) (lf 1135037413930401964) (lf 2031736)) (node (lf 12684992683) (lf 133605092909203) (lf 68727329235005) (lf 128656685744206))) (node (node (lf 113810124955783) (lf 1531963) (lf 139103053766861) (lf 3350935)) (node (lf 85231410240267290920763402) (lf 12027736550504451858438) (lf 13282160193960348811304) (lf 3244397)) (node (lf 160532187676712) (lf 44535523106831) (lf 64329148424243) (lf 86871887822876)) (node (lf 401453) (lf 14832803989) (lf 25636634718) (lf 131956025983066)))) (node (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 11289920815357093109778) (lf 14430052505) (lf 3449251)) (node (lf 99516339658901) (lf 4094124077) (lf 6376087631) (lf 3490127)) (node (lf 33537319477275) (lf 1712329) (lf 130307900334283) (lf 3506553)) (node (lf 7046766631) (lf 132505178595533) (lf 68727597867093) (lf 131951999451166))) (node (node (lf 1812062219) (lf 12685058227) (lf 12765570287955625000986) (lf 3178789)) (node (lf 47832446984199) (lf 139100905906333) (lf 1859683) (lf 3490139)) (node (lf 10551960966121102950414) (lf 129206375243915) (lf 13429788191944845393964) (lf 1277980)) (node (lf 129205167038635) (lf 50033618214931) (lf 1135043461982617780) (lf 119859250413626))) (node (node (lf 94568470126730) (lf 12282388647) (lf 68725718605853) (lf 3359031)) (node (lf 12416393365) (lf 1745097) (lf 127008828350631) (lf 3506535)) (node (lf 6509830175) (lf 14027432139) (lf 62129454063665) (lf 100065759117336)) (node (lf 15906250925) (lf 1089990970819895442) (lf 14020102025498287898684) (lf 138552290541646))) (node (node (lf 1812111379) (lf 32439015923739) (lf 123709890928797) (lf 3473729)) (node (lf 102815008792731) (lf 127008023060679) (lf 132506789404841) (lf 3408241)) (node (lf 12081004712) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 117658213859356)) (node (lf 7583703085) (lf 1540282755446358086) (lf 1056893) (lf 126458870415456)))) (node (node (node (lf 2617434119) (lf 133603213631667) (lf 16711852185) (lf 3383707)) (node (lf 17044108140563) (lf 68723570860061) (lf 6375989279) (lf 3162451)) (node (lf 6936696433977169445004) (lf 50033081294923) (lf 129758144512170) (lf 3391869)) (node (lf 12416524455) (lf 132506252353741) (lf 139104933028083) (lf 102266795671606))) (node (node (lf 5033385995) (lf 16443187381) (lf 121510733439131) (lf 3309861)) (node (lf 118208171548823) (lf 1532063) (lf 194621209395299) (lf 3375457)) (node (lf 10805829787) (lf 129207314768011) (lf 132507057873069) (lf 1687630)) (node (lf 128654404575370) (lf 120410953392339) (lf 206716776947828) (lf 131953878499386))) (node (node (lf 43432789794827) (lf 828762948696850582) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 50029859676187) (lf 47834058006599) (lf 127008761233574) (lf 3342697)) (node (lf 6509830169) (lf 14832771277) (lf 13577380161131920359472) (lf 119856968712216)) (node (lf 3288686607) (lf 7852499029) (lf 139104127525053) (lf 128657222615126))) (node (node (lf 3422773267) (lf 1414162721943142426) (lf 139103053717661) (lf 3178821)) (node (lf 102814874558603) (lf 118211393151111) (lf 136905372803241) (lf 3539313)) (node (lf 56628540153895) (lf 114363102478534) (lf 134706483585203) (lf 128653330300956)) (node (lf 16107577512) (lf 14430134471) (lf 8657969249) (lf 136354475212896)))) (node (node (node (lf 10134610055) (lf 1089971177462849682) (lf 16711753881) (lf 3359007)) (node (lf 47830836387863) (lf 8389107741) (lf 12987084341976450695200) (lf 3408215)) (node (lf 8117414155484147122316) (lf 12175256455500821782538) (lf 1941613) (lf 3359103)) (node (lf 15637881001) (lf 1080987069898670284) (lf 139104664576181) (lf 123157516910646))) (node (node (lf 13624254603) (lf 1499191) (lf 120960977617050) (lf 3359023)) (node (lf 118209782145171) (lf 175930450870320) (lf 16242262243) (lf 3514795)) (node (lf 10671579279) (lf 1053962173263995018) (lf 139104396091597) (lf 1884262)) (node (lf 4094042157) (lf 120410819158163) (lf 16712016057) (lf 117661569302606))) (node (node (lf 5301723143) (lf 136901614297241) (lf 139103322218715) (lf 3473723)) (node (lf 32437673615371) (lf 56630151012359) (lf 66527500755017) (lf 3457387)) (node (lf 123705863954585) (lf 14832738445) (lf 132506990543024) (lf 131951596797976)) (node (lf 166029477363726) (lf 14295916693) (lf 139104060407996) (lf 138552827412566))) (node (node (lf 12013707411) (lf 103916399648939) (lf 9298167940976811344028) (lf 3162439)) (node (lf 120407194820747) (lf 1035941177416278150) (lf 1117020816129196200) (lf 3277173)) (node (lf 10847144912192706764806) (lf 113813011087502) (lf 134156727763122) (lf 100066161770526)) (node (lf 63225878454323) (lf 118211594469526) (lf 3187075) (lf 133056342933606))))) (node (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 63225878437907) (lf 16711950551) (lf 3293443)) (node (lf 14161240211) (lf 846779546229620890) (lf 6510338127) (lf 3342667)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 1630362445917470762) (lf 3408249)) (node (lf 126455112851590) (lf 62128917192783) (lf 66528306159701) (lf 123155906297886))) (node (node (lf 13356032135) (lf 4094074901) (lf 1794139) (lf 3522847)) (node (lf 30238650327047) (lf 139100906021037) (lf 123709890896033) (lf 3359067)) (node (lf 17044242358287) (lf 113813212455051) (lf 68726792478765) (lf 3506559)) (node (lf 7181131819) (lf 63227757764691) (lf 1135043461982863540) (lf 138550679928886))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 53332555817037) (lf 3522863)) (node (lf 7895918115861830975622) (lf 696393) (lf 1612345848116068390) (lf 3359079)) (node (lf 53328528793629) (lf 6241787981) (lf 1135039063399170220) (lf 2064508)) (node (lf 15906218155) (lf 133605361344659) (lf 14020102025498824900700) (lf 131955220676686))) (node (node (lf 86871016292486) (lf 33539064487979) (lf 121510733389981) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 118211393167559) (lf 13282196226605859799080) (lf 3342701)) (node (lf 1417385) (lf 43435743043599) (lf 63228563054643) (lf 100066027552796)) (node (lf 401449) (lf 1761367) (lf 8658067577) (lf 133055537627226)))) (node (node (node (node (lf 1006706695) (lf 136355683172466) (lf 1006706695) (lf 1006706695)) (lf 133602945179827) (lf 16711868569) (lf 3482023)) (node (lf 117108525703317) (lf 4094124061) (lf 6376087583) (lf 3539279)) (node (lf 51129505521691) (lf 15638077641) (lf 130307900137643) (lf 3187075)) (node (lf 3288670217) (lf 123709085573321) (lf 68727597867061) (lf 133051511095326))) (node (node (lf 2885804043) (lf 16443154611) (lf 12765570287955624935450) (lf 3195173)) (node (lf 87421443301523) (lf 851282596235411612) (lf 63229100089443) (lf 3178845)) (node (lf 10551960965571011592206) (lf 129207314800843) (lf 13429788193594314162220) (lf 1294366)) (node (lf 129204227498123) (lf 63227757748243) (lf 2039929) (lf 123157785346106))) (node (node (lf 112161729912970) (lf 12282388631) (lf 68725987057749) (lf 3408183)) (node (lf 6789122479188201341064) (lf 1745101) (lf 127558852821190) (lf 3539303)) (node (lf 2214830105) (lf 14832738507) (lf 13577380161132188991568) (lf 102264782405656)) (node (lf 15906349229) (lf 1744981) (lf 139104664527069) (lf 119861129461846))) (node (node (lf 1812127763) (lf 1414163272303001642) (lf 139103322218701) (lf 3506497)) (node (lf 120407194837147) (lf 118210990497927) (lf 136904835915977) (lf 3457393)) (node (lf 1368103) (lf 12322848423038629232654) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 7583703081) (lf 1540282755446358038) (lf 8658034801) (lf 128657893703776)))) (node (node (node (lf 4764917767) (lf 133602945163411) (lf 16711950537) (lf 3211535)) (node (lf 47830433718291) (lf 4094074909) (lf 1843297) (lf 3293523)) (node (lf 8117288054694580748428) (lf 58829174317131) (lf 129758144315562) (lf 3416479)) (node (lf 15637749927) (lf 132506252353737) (lf 136905641320661) (lf 113261912113206))) (node (node (lf 5033517067) (lf 12685058197) (lf 120410684874907) (lf 3326245)) (node (lf 100615582834823) (lf 1499295) (lf 133606435250403) (lf 3408225)) (node (lf 10805829783) (lf 1053962173398221003) (lf 139104127639757) (lf 1753174)) (node (lf 3288703019) (lf 133605092925651) (lf 206716776947816) (lf 133053390143546))) (node (node (lf 5301723147) (lf 136901614297269) (lf 105181121531399715324264476) (lf 3522871)) (node (lf 50031738724379) (lf 56630687899719) (lf 1908841) (lf 3359083)) (node (lf 10625756950164884652056) (lf 15906513101) (lf 132507057856721) (lf 123155503644696)) (node (lf 3288653839) (lf 1745107) (lf 139104597410012) (lf 131955757547606))) (node (node (lf 5570256915) (lf 12685107379) (lf 139103053652125) (lf 3227973)) (node (lf 120407060603019) (lf 127007486173319) (lf 132506789159081) (lf 3359091)) (node (lf 3691307015) (lf 936862535504150670) (lf 133605898215603) (lf 131951865233436)) (node (lf 1466419) (lf 14430134423) (lf 1056881) (lf 138553498501216)))) (node (node (node (lf 11208351879) (lf 1089973376486105234) (lf 1117015867253227720) (lf 3408159)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 106390194929471084095471648) (lf 3424599)) (node (lf 8117414157133615890572) (lf 12175328513094859710474) (lf 68727060930667) (lf 3383707)) (node (lf 1400875) (lf 1080987069898670280) (lf 134706483601589) (lf 126456051843126))) (node (node (lf 10403045515) (lf 30239992635415) (lf 120960977551514) (lf 3408175)) (node (lf 100615985488007) (lf 175930450870304) (lf 1892455) (lf 3539297)) (node (lf 720663361889681550) (lf 1679437) (lf 139104396091565) (lf 1917034)) (node (lf 7315267629) (lf 133604958691475) (lf 136905574121656) (lf 119860592590926))) (node (node (lf 5301854223) (lf 136901614280857) (lf 123709890977949) (lf 3506491)) (node (lf 50029859659787) (lf 56630687883271) (lf 66527500754985) (lf 3506539)) (node (lf 123705863938201) (lf 15906480269) (lf 132506722107568) (lf 133051108442136)) (node (lf 166029477330958) (lf 1810645) (lf 1139544861982818492) (lf 123159932829786))) (node (node (lf 10403111059) (lf 103916399648923) (lf 9298167940976811278492) (lf 3211591)) (node (lf 120409073901723) (lf 1035945575462789254) (lf 1117024664621220008) (lf 3309941)) (node (lf 127005875314855) (lf 1712209) (lf 1099011914909499570) (lf 102265185058846)) (node (lf 63225475784723) (lf 15101255893) (lf 3195139) (lf 136354877866086))))) (node (node (node (node (node (lf 1204363) (lf 133057014022256) (lf 1204363) (lf 1204363)) (lf 11289668611578937106450) (lf 15101255833) (lf 3326211)) (node (lf 14161436819) (lf 1548349) (lf 6510338079) (lf 3359055)) (node (lf 8043618172539877081226) (lf 1646791) (lf 1630362445917274154) (lf 3424633)) (node (lf 1384489) (lf 12396716465226540220488) (lf 66528306159669) (lf 126454441230366))) (node (node (lf 92919001325703) (lf 7852236853) (lf 51133398278171) (lf 3178785)) (node (lf 47830836371463) (lf 139100906021021) (lf 15101206689) (lf 3391835)) (node (lf 10551960966121102983190) (lf 129207314784459) (lf 68727060930637) (lf 3539327)) (node (lf 7181000715) (lf 63227623530515) (lf 1117027414004367540) (lf 113262180548666))) (node (node (lf 13624500363) (lf 12416639155) (lf 68725987057755) (lf 3277107)) (node (lf 1261025489527685140) (lf 178126521466952) (lf 1612345298024710182) (lf 3424615)) (node (lf 2214846489) (lf 7315529805) (lf 1974385) (lf 85772107743256)) (node (lf 12685025453) (lf 981902380739747986) (lf 14020102025498824900668) (lf 133054732320846))) (node (node (lf 113259295359110) (lf 33539064487963) (lf 139103053766813) (lf 3408193)) (node (lf 87421711769747) (lf 127007486189767) (lf 136905372803303) (lf 3285391)) (node (lf 1482921) (lf 12322848423588720623686) (lf 1666395641519816786) (lf 102265050841116)) (node (lf 7583703081) (lf 52232641470487) (lf 8658067569) (lf 136354072559706)))) (node (node (node (node (lf 1543626759) (lf 138554706460786) (lf 1543626759) (lf 1543626759)) (lf 133603213615283) (lf 16711950549) (lf 3514795)) (node (lf 954862087250813074) (lf 8389107771) (lf 6376054863) (lf 3178833)) (node (lf 103914654638235) (lf 1908937) (lf 129207851638955) (lf 3219847)) (node (lf 7046832169) (lf 132505178595529) (lf 13724936101522781667380) (lf 136350046027806))) (node (node (lf 5033287691) (lf 12685090997) (lf 12765570287405265141786) (lf 3227941)) (node (lf 118207768879251) (lf 1135011022429913260) (lf 194620672491619) (lf 3244381)) (node (lf 88521357615255) (lf 120410416439435) (lf 139104396091627) (lf 1490998)) (node (lf 129205167022219) (lf 12470512451469814947858) (lf 1693423836756607080) (lf 126456320278586))) (node (node (lf 1171471) (lf 100617327796375) (lf 68725987057741) (lf 3424567)) (node (lf 1269787) (lf 14228750536) (lf 127558852821158) (lf 3178857)) (node (lf 53328528777241) (lf 15906480331) (lf 13577380161132188991536) (lf 113259898847256)) (node (lf 15906218125) (lf 6241820755) (lf 139104664527037) (lf 123159664394326))) (node (node (lf 3422740499) (lf 1414163272303001626) (lf 123709890863261) (lf 3522881)) (node (lf 102814874558611) (lf 127007083520135) (lf 136904835915945) (lf 3482023)) (node (lf 3691323431) (lf 114912858300615) (lf 134706483716307) (lf 123155772080156)) (node (lf 11879678120) (lf 1540282755446259734) (lf 8658034785) (lf 131956428636256)))) (node (node (node (lf 4765048839) (lf 133603213598867) (lf 15101141145) (lf 3490073)) (node (lf 17044108140551) (lf 8389107765) (lf 53332555735073) (lf 3342675)) (node (lf 8117414157133615939732) (lf 58829979639883) (lf 1062978719843958954) (lf 3506557)) (node (lf 12416589993) (lf 1008921229322191048) (lf 136905641320629) (lf 117659958689846))) (node (node (lf 9597722763) (lf 16443220149) (lf 120960977617098) (lf 3211559)) (node (lf 118207768879239) (lf 12483739806) (lf 15705358563) (lf 3440993)) (node (lf 10805829775) (lf 981897982156300426) (lf 139104127639725) (lf 1785946)) (node (lf 4094009387) (lf 118211795902611) (lf 16712114409) (lf 136351925076026))) (node (node (lf 2080497671) (lf 101717107875993) (lf 123709890978005) (lf 3359035)) (node (lf 32437673615379) (lf 56630687948871) (lf 66528037642343) (lf 3391851)) (node (lf 88521357631641) (lf 14027432077) (lf 132506990739664) (lf 126454038577176)) (node (lf 2886000655) (lf 14832804051) (lf 139104597409980) (lf 133055269191766))) (node (node (lf 5570453523) (lf 12685107371) (lf 9298167940976811344076) (lf 3293509)) (node (lf 120409073885339) (lf 127008023044231) (lf 136904835670185) (lf 3391859)) (node (lf 6912663591) (lf 114363102478478) (lf 134156727894226) (lf 136349911810076)) (node (lf 32439284441139) (lf 14430036119) (lf 1056865) (lf 128658296356966)))) (node (node (node (lf 13355835527) (lf 1482805) (lf 1008923978503880856) (lf 3440927)) (node (lf 30238650327059) (lf 103916399665309) (lf 12987084341976450596896) (lf 3473751)) (node (lf 1302559) (lf 12175328519691929477130) (lf 62129722712141) (lf 3408255)) (node (lf 3959791659) (lf 1080987069898653896) (lf 139104933028053) (lf 128655075131446))) (node (node (lf 11476787339) (lf 170427993702438) (lf 120410617757850) (lf 3440943)) (node (lf 118208171532423) (lf 1441222253529661472) (lf 57731273252903) (lf 3162467)) (node (lf 1318945) (lf 5436448843) (lf 139104127393965) (lf 1966192)) (node (lf 7315365933) (lf 133605361377491) (lf 2072701) (lf 123159127523406))) (node (node (lf 9961593097067773902854) (lf 136901614182553) (lf 139103053766869) (lf 3522875)) (node (lf 50031738740763) (lf 12027664488512367419398) (lf 66528037642313) (lf 3539307)) (node (lf 88521290514584) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 136349643374616)) (node (lf 166029074677774) (lf 2007253) (lf 1139544861982818492) (lf 126458467762266))) (node (node (lf 12013723795) (lf 12550824107) (lf 9298154428528259072156) (lf 3342663)) (node (lf 120409073868947) (lf 5436416071) (lf 1925227) (lf 3342709)) (node (lf 127004935774343) (lf 53331750412365) (lf 133605831098546) (lf 113260301500446)) (node (lf 32439284424723) (lf 16711868629) (lf 3227907) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdda409c30b059d 0x1b1240ac37b060a 0x205e33286c58e3a 0x18fa30dc71d0c35) (w 0x135c3f9463f8e12 0x1c7433248198fd6 0x207606f81269037 0x19b2337c6110cdd)) (q (w 0x207e31182c10c1e 0x19a4410c7090e0d 0x209625a84cc9047 0x18ea413c40b059d) (w 0x1c2435b48298e3a 0x127a383c7071057 0x16ba416c14b090e 0x186c359482f89ae))) (q (q (w 0x178a419c12b1063 0x1c0a41ac6130e36 0x1c7435948378e3a 0x20ee38e871a9073) (w 0x127c41ec5e30d66 0x195e38e8656907f 0x131c420c60d0d91 0x20ee41d87029087)) (q (w 0x18ea422c82f0bc6 0x20dc325463b9036 0x211e1968436906f 0x204a424c19509f9) (w 0x212e1bc88138696 0x213638d871d0dd1 0x1892192c325059d 0x1c04371484f8c22)))) (q (q (q (w 0x14ae163852b0cea 0x1ba2428c17703b1 0x7a416048539052 0x215e39285e290ab) (w 0x18942f186110e4d 0x190437786208c4b 0x52c054881c90b3 0x37c094485b8906)) (q (w 0x212e425837a90bb 0x1ce242fc1a503b5 0x85c00448618296 0x219614782ba90c7) (w 0x1562433c2330b55 0x153a434c55d06aa 0x4a20f3c1e709c2 0x8a410c486b90b2))) (q (q (w 0x70c0e285d690db 0x21c632b866490df 0x204a439c52f0aad 0x10ec254887587aa) (w 0x164c2bd4877887a 0x1c4c38a86b490f3 0x95e12b80cc90f7 0x19b443ec6bb0d71)) (q (w 0x1a22440c49d10ff 0x17dc3c246898dde 0x22162fb87549107 0x190c345c6bb0d15) (w 0x182e305864e8c87 0x199a443c8310939 0x1e0a444c7130e2a 0x3d4004488b8912))))) (q (q (q (q (w 0x3cc004488d81e2 0x1c7435240ef81de 0x1972447c6b301e7 0x1c5432c48918c1e) (w 0x1aaa449c61d0cb3 0x17dc3d648919122 0x225e2f587f4912b 0x1c4244cc5f70fb9)) (q (w 0x182433c489b81e6 0xb3a44ec635058e 0xbc41b9489f871a 0x228e22c889e9143) (w 0x12a2390c7210bc5 0x1044167846d0712 0x11a416748a5882e 0xc8421e48a788da))) (q (q (w 0x100441348a988c6 0x22ae3068640904f 0x1f3a456c0610011 0x1c42457c485091e) (w 0xe2416748b19052 0x1e4424887da9167 0x1dfc24887ba916b 0x124c2478780916f)) (q (w 0x3ec00448b7916e 0x1c7432548b981f2 0x22ee41b82428c97 0x199245ec8230b65) (w 0x230612188bf8c96 0x194a461c1f504dd 0x194e31182430c1e 0x187c462c7090d39)))) (q (q (q (w 0x1a62464c3ef118f 0x182c30f46998e3a 0x154c30886f29197 0x19043778722919b) (w 0x233e0ee86418bc6 0xb3a468c6110c89 0x1a6435948d388c6 0x235e38a871291ab)) (q (w 0x5aa311c60f0c45 0x1ae424e48d9832a 0x180c323460f8c1e 0xb1a301c6310416) (w 0x182431a48db8ce6 0xcbc21e460982c6 0x77441486b28c6b 0x237e43f82be91bb))) (q (q (w 0x23863d684830f51 0x22471c0830011 0x164c2bc48e5865e 0x23a625a851291cf) (w 0x1acc343c71d0d0d 0x23b61ca88a691d7 0x1a6c477c7150d4d 0x23ce2f8878e91e3)) (q (w 0x202a47ac5f10fb1 0x188247bc7cb0722 0x17943f948f98d12 0x17cc3f948fb8bd2) (w 0x17c43f948fd8bda 0x18fc32748ff8bee 0xdcc02080648c7f 0xd34167464f86f2)))))) (q (q (q (q (q (w 0x4aa480c4a906e6 0xe2448049039192 0x222e44587809203 0x222c248848d0f99) (w 0x241619784369117 0x241e147828d0ef1 0x178c15f881b0e35 0x1ebc14687709213)) (q (w 0x1e3c24687e69217 0x1e3c24987c8921b 0x1e3c24887d8921f 0x207e40f812a9223) (w 0x1e34489c4ad0f11 0x77442c812a922b 0x6440ca855c922f 0x156418684fa9233))) (q (q (w 0x3443b8491b8ab6 0x1c9248ec7af0f0e 0x189409547258d76 0x1fbc2f788088c4b) (w 0xc3c2ae48fd91fa 0xd2c1cf491f8616 0x24861bc837b0616 0x12ea491c60d0dd9)) (q (w 0x1f72492c0450a2a 0x249e3b787f50896 0x24a60e181cd0a29 0x1b52495c3550a89) (w 0xbd41bc492d8e3a 0xa4c0d28270925f 0x1be638486f89263 0x150a38ec71d0de9)))) (q (q (q (w 0x24ce2ae855906aa 0x1b5249ac4fb0ab9 0x65c0f746d59036 0x24de24087369037) (w 0xaf249cc0630011 0x121c396493b9112 0x24fe4968710927b 0x1ce24a0c3b3059d)) (q (w 0x18c456493d927a 0x250e38185b4915b 0x1c124a2c37d06f1 0x251e2d885c511ae) (w 0x9ba4a4c1c102d5 0x17e24a5c2bd10e2 0x4315894d8e1a 0x6840d3894f82c6))) (q (q (w 0x254e2c1878e92a3 0x1c0a37bc7150ded 0x1c0c2d949558e3a 0x178437ac6f50c26) (w 0x90441b85b292af 0x17844ab856b07ce 0x20de0d281de87cf 0xafa4a9c9530f21)) (q (w 0x24abc1db0c76 0xbf22fcc5fb0bf2 0x235c37545fb860a 0x256601183788dd7) (w 0x17ee1bd85fb06ed 0x9c231ec7150c79 0xa3c15e887190e2 0x6943db495b8bc2))))) (q (q (q (q (w 0x1fc424287c692bb 0x1e6c242879492bf 0x258e07e843a92c3 0x197a4b2c38f059d) (w 0x5dc26346118c22 0x259e24287328cbf 0x14624b4c60d0ca1 0xdea4b5c043008a)) (q (w 0x10428c496d865a 0x160c1f3496f807e 0x1efc24187ba92e3 0x25ce26b85b48f77) (w 0x19aa4bac52f0a25 0x24dc39c460d8c1a 0x1784146894a92ef 0x183630686ec9297))) (q (q (w 0x1bb62c082870bb1 0x252a4bcc52f0ba9 0x10c0d8497b8402 0x234e22f88d292fb) (w 0x121439c497f886e 0x22bc3dd49818e66 0x3fc1e0843e8f77 0x260e1ef85a6915f)) (q (w 0x261615e88bf0481 0x196c4c3c6ef0db5 0x176c11b85d49313 0x8fc4b486c89317) (w 0x8dc2d346c9898e 0x9ba4b4c5db0baa 0x694283498d8402 0x141c4c48270931f)))) (q (q (q (w 0x264e38a86d69323 0xde24cac22b0431 0x18441364997871e 0x266e27485569333) (w 0x1b5a429c85303b5 0x5dc11f463d8c7a 0x26761f085da8daf 0x267e3f584850f81)) (q (w 0x1a4e339870d0d25 0x10fa451c4571145 0x122439b49a1865a 0x26960f4873e9347) (w 0x172a4b9c5e112e5 0x16ac2bc49a78a3a 0xb941fe82ce9353 0xc1c17d49ab87f6))) (q (q (w 0xefc21f42fb87f6 0x26be28e8550935b 0xdea363c7090d8d 0x1164167470985e2) (w 0x22ee45d85b09363 0x26ce010802507f5 0xc2c4dac3dd059d 0xb941b949b786a6)) (q (w 0x156c0cc84fa9373 0xf7c16744fb8aae 0xff420182ce9377 0x26fe17983fa937b) (w 0x7624e0c1590951 0xb3a31fc2430c7e 0xc1c16749c3882a 0x271e1eb82ce938b))))))) (q (q (q (q (q (q (w 0x7c24d8c4571361 0x15020f8c1f302ca 0x27262ec81f3839a 0xe3445949cb8baa) (w 0x273e4298550939b 0x14740ed88b10b95 0xdca458c5e1034a 0x233432249d18722)) (q (w 0x1ccc24587368c8b 0x184c38885ca919b 0x44a686728c27 0x7fc4a74673858e) (w 0x8dc2d5494d83ee 0x27561ca82ce93a7 0x1cca4ebc4ab0af1 0x22740b149d9891e))) (q (q (w 0x27664ec8734913b 0x17524edc30b0951 0x112c2e549dd87be 0xbe24efc5e10a3a) (w 0x237c24d49e1860e 0x11ec166847c93c7 0x4f4022837a88f7 0x1aec378447d80c2)) (q (w 0x27961f085768de3 0xdca4f3c3b90876 0x116c2ec49e9865a 0x27b618383fa93d7) (w 0x22301c60302c5 0x10ea4f7c0bb0182 0x49a4f8c43f069a 0x18724f9c4910136)))) (q (q (q (w 0x101440449f58e2a 0x27de2fb85f10fde 0x20ee2f1883b0b65 0x20f424d49f98b06) (w 0x27ee477871e907b 0x111c4fec5e30852 0x19ca4ffc4810bd2 0x1342189c3130632)) (q (w 0xce2500c30d060a 0x280e21d8437008a 0x281612088cb0255 0xaf2503c1cd02d5) (w 0x150a45ec5f1117a 0x184c3524a0986b2 0x147428146138852 0x282e273855c8d4b))) (q (q (w 0x23561f788d5093d 0x19ca353c9f50d4d 0xb3a1d1c3ab0746 0x15724fac4170822) (w 0xb042da81e109aa 0x270e20789c2941b 0x10b24eac39313a9 0x2822507c31701a6)) (q (w 0x28262ae85570396 0x284635586bb10ad 0x10a436d86ef0d51 0x127a36dc3170a12) (w 0x34409346ef9062 0x285617883fa9427 0x285e1bc801d0c9d 0x2866022803d06ed))))) (q (q (q (q (w 0xc7430386630d09 0x14d4288431d8002 0x1ae250dc3230d0b 0x84c2bc46b98de2) (w 0x16040fa857a8427 0x232e46582408de3 0x1a7634e882b0935 0x49a377c6ef024d)) (q (w 0x2326054882b9192 0x28760be84eb099d 0x1a8250fc383093d 0xfbc392c5e30e4a) (w 0x288e38f85e29443 0x20f2512c1c50361 0x111c41e4a2788a2 0x1c4c38a871e9453))) (q (q (w 0x1c562e287138bc6 0x172a33cc679058d 0x71428c471f9112 0x20e424c4a2b8a8a) (w 0x1aec350471b8e36 0x20e60548a208d43 0x864510c0070361 0x28be3088726945b)) (q (w 0x1952518c5e304e6 0x90439386558ce2 0x28ce04e86718bc6 0xdca51ac1531079) (w 0xdea51bc377003e 0x28e64df82f30036 0xbf251dc391146d 0x154251ec373146e)))) (q (q (q (w 0x2a40934a3f870a 0x213642685e29483 0xfb2521c25902d5 0x133a35bc6b7118a) (w 0x15e2522c4ef02fa 0xb1a523c597041a 0x9417c46758cea 0x292e2668a49899e)) (q (w 0x134a526c2f509a5 0x862424c4cd1092 0x741bc4a4f84f6 0x294e2c985d494a3) (w 0x28f252ac0df04e5 0xb3c4e68a578646 0xc9c22c843694b3 0x165c106857a94b7))) (q (q (w 0x297e12d841e94bb 0xb1a530c0df0859 0xc9c21b46778cee 0x2996255857694c7) (w 0x15dc2bf822d0b55 0x299e38385ae8b57 0x1304263818b09c9 0x29a60e081b08317)) (q (w 0x5aa38dc71b0bc5 0x1a4c1634a6b89e6 0x1a4e35d86aa858f 0x178a355c101087d) (w 0xc19b4a2f945e 0x29be054824094db 0xcda538c45f0ba9 0x29ce2898511008e)))))) (q (q (q (q (q (w 0x1752517ca2f04dd 0x29de2cc8a7588d2 0x27ee2f189fb0855 0x211a53cc3dd0951) (w 0x229c2ea4a7b88ae 0x9ec0e181b094fb 0x29fe03f800884f7 0x27da540c4e70aad)) (q (w 0x17b441749f78bea 0x20b62fb882c9507 0x79a40ec48d1039 0x120c46a4a858bda) (w 0x278e2fb89e291ab 0x1bba514c4811451 0xb2448046ef890e 0x181630280009203))) (q (q (w 0x2303c6070001 0x17fc00045fd8bfa 0x630080008bff 0x58a300c62b02c5) (w 0x18bc0b1462b8c5a 0x18be31881628c5b 0x178a0b1c63302c5 0x1c8c2f146318e4e)) (q (w 0x185e35d86168bc7 0x19ea319c70d0d7d 0x1c3c2fe467b8e1a 0x18ae387862a8bfb) (w 0x18b22ffc7010bfd 0x1c0433a462d8e02 0x637380008ceb 0x1a0a317c6e70c5d)))) (q (q (q (w 0x1ac434a46838d62 0x181635886048d2b 0x181a33bc6b10ced 0x17ac43246078cc6) (w 0x1ac62488a408cc7 0x28a235dc0431249 0x124441c46bf8bd2 0x72c0b289348dcf)) (q (w 0x1c3627d87018a86 0x156a387c28d0579 0x20d4332472386b2 0x20e642685508e4f) (w 0x10f2426c6050c91 0xc8451e48658652 0x24d632a8240924b 0x2792514c53b09f5))) (q (q (w 0xf642bf49e587ae 0x23e40944a418af2 0x10419d48f986da 0x2a261bc8373150f) (w 0x155c2ae81cb0a85 0x27264e48a749517 0x4ac05380a10c0d 0x2a3614c860894eb)) (q (w 0x2a3e16c82d30ce5 0x2a46147860d057d 0xafa532c3a114c9 0x2041e34a938e3e) (w 0x2a5e04383c6952b 0x1b0a54cc4ab0afd 0x1c9c1604a9b8c0e 0xb0441185b4953b))))) (q (q (q (q (w 0x155c0f084d5153f 0xe842bd4aa18ab6 0x2a62552c1f51547 0x275a54cc1f50742) (w 0x139c50449d783ea 0x146c0f08a92954f 0x2a4e27385570aba 0x7ba41cc51d1071)) (q (w 0x156c2ed84eb038e 0x10da554c53b0aae 0xf0c1fd4aab8696 0x2abe17b83fa955b) (w 0x2ac642b8623024d 0x184a559c7110b91 0xaf2309c51d062e 0xbf41bc4ab58e4e))) (q (q (w 0xcec55bc0410006 0x2aee2b185c89573 0x144255ec1c50a89 0x2741f64abf9456) (w 0xb6416983129583 0xc4e2978a7285b3 0x1b4631586d109c5 0xfac28189870d3d)) (q (w 0xea418b82d7095a 0x286451b80088d3f 0x149c44e4ac3886a 0x8bc0b545298a52) (w 0x2b162cf89ca913b 0x10f2563c0cf0875 0x2b2e1888ac9819e 0x2afa566c59f0ba9)))) (q (q (q (w 0x33c3584abf865a 0x2b462738a4a959f 0x1836160860d0aa5 0x23a569c2370bb5) (w 0x1e608e811900f2 0x144256ac01f07f5 0x6e42964ad7869a 0x5444f141b98a06)) (q (w 0xebe16383ae95b3 0x12624fec31713f9 0xe1438d4adb90fa 0x2b761a983968e37) (w 0xb3a56fc6070cfd 0x1b92570c47308ea 0xf744ee4ae38c12 0x1332572c96913bb))) (q (q (w 0x1332573c2eb09d2 0xc142ab4ae985d6 0xc342ac4aeb8612 0x12d42d54aed8ab6) (w 0x2bc625a851095df 0x1342579c3b50aed 0x16645794af582fa 0x2bde2cd857895e7)) (q (w 0x2be61a2834106cd 0xd9c017800f0c0d 0x1c41d8436786d6 0x1a5a57dc3eb07de) (w 0xfbc03883b106ce 0x1abc229436787d6 0xc9c28843b18cea 0x30455744538a62)))))))) (q (q (q (q (q (q (q (w 0x1abe57382ce8d2f 0x126a557c6090da5 0x2bfe2e48afd90f6 0x1342580c87f0935) (w 0xbac27489ed04a2 0x2c0e4f285aa84a3 0x10f2582c0290bf1 0x8b40b54b078666)) (q (w 0x134c18484ce9613 0x2c3613c85da9617 0x2b6235bc6b70935 0xd345394ad9851a) (w 0x49a587c4b515e2 0xc3c4394b11910e 0x7d41204b138616 0x2c5e33282c0962b))) (q (q (w 0x2c6621e80850791 0xb3422c832714b6 0x2c764ea84a89637 0x242258fc30f1515) (w 0xb5c1f54b21851e 0x14a40f682ba9647 0x172c2e4858d0b16 0xe04293854c8a53)) (q (w 0x149e1fe8b1c8703 0x153616484e91515 0x10f2592c3110879 0xf2400380850672) (w 0xa940b54b279406 0x20ec37682bc9653 0x2ca61508b288ddb 0x2cae2328461059d)))) (q (q (q (w 0x144428c83591579 0x1af433782bc957b 0x2a4e549837d093a 0x172a307c60f10ad) (w 0x1144149849d10f6 0x2cb6012818290f7 0x1332597c53b0ba9 0xb3a596c4cf165a)) (q (w 0x2841f84b31864e 0x14c42884b33875a 0x10241ff82ce966b 0x146429c897c966f) (w 0x13b426645398a22 0x2ba62768ae892fb 0x2ce626683071495 0x2cee20d8413059d))) (q (q (w 0x155a377c09b0ddd 0x2c6421b4b3d8a62 0x14dc49485da9633 0x2d0614782bc967f) (w 0xafa078c0f10875 0x9542de4b43851e 0xc9c3424b458b42 0x14dc15285da8d0b)) (q (w 0x1c8437c8566968f 0x2d2e26a84c49693 0x14dc5a6c2ab0bb5 0x2d460e081ee969f) (w 0x145a548ca910aa5 0x27544394b538622 0x2c8e1d48b2296ab 0x2c8a59ec9d51679))))) (q (q (q (q (w 0x24ec2e447258e4a 0x2d5e4698a529277 0x1532549c28f1525 0x7342ec4b598616) (w 0xd641a7843696b7 0x2d7e2318a5296bb 0x2d861df8b5d166d 0x15ea5b1c353059d)) (q (w 0x2d7a5b2c597041e 0x5aa5afcb3716c2 0x14f42eb4b618a7e 0xb3c29d8a5296cf) (w 0x2dae1dc88d316d3 0x2a5e2bb8a970af1 0x2db642383d51631 0xb3a5b7c0870011))) (q (q (w 0xbc42664b718a62 0xdcc1838a3c96e7 0x2dde1ea884696eb 0xb3a5bcc3211631) (w 0xb0c1704b7b8646 0x1b4303831d0cfe 0x10a421580150066 0x1642036c3ed07d6)) (q (w 0xb0e2b3856d0446 0x211a5bec59f059d 0xb3a5bfc3e107b2 0xb345bc4ac5958a) (w 0x234c56682ce9703 0x2e0e595843c959b 0x2e162c481f90ad1 0xfb41f5801505c1)))) (q (q (q (w 0xb3c29a8968970f 0x1b61d4806c9713 0x14645c5c03f06ed 0x277420e4b8d8662) (w 0x2dda5c7c52f1626 0xb9c1b94b7787ba 0x2cd61918b349723 0x211c21e80851585)) (q (w 0x160c2e44ac3865a 0x1c1e383849a9727 0x18225cac2cb08f1 0x130a5cbc1eb03da) (w 0x4aa0b9c4dd02e6 0xc441bb4b998152 0x2e7616884c09737 0x26d25cfc01d0305))) (q (q (w 0xc241b94ba1869a 0x2e9619883769747 0x10fa5d3c5950aed 0x155a07fc3c501fe) (w 0x139c4508ba9869e 0xc8c1b94bab8716 0x25961c58964975b 0xe3c5d7c4f11515)) (q (w 0xe3c4dc4bb1859e 0x295e1648a569767 0xb3a5dac3b90aed 0x2ede2978b1313ba) (w 0xde25dcc1970ab9 0x2a1e17888a1150e 0x107616482cd0839 0x2a2240ec0a91039)))))) (q (q (q (q (q (w 0x1c025ddc2c905ca 0x2ea45454701869e 0x1c0638084fa9753 0x1b24e3c34d138d) (w 0x126c359869901e6 0x81e323820680db 0x2a2a323c6b9093d 0xb4419084c109aa)) (q (w 0x10ea260c37906ee 0x6045264bbd8776 0x3c61e280f0949b 0x2efe0c082f509a1) (w 0x21225e0c3d50795 0x127a5e1c4cd061e 0x14ec4b44a6794ce 0xb9c4be4bc5859a))) (q (q (w 0x2f1e0c8818292fb 0x7ca5e4c355059d 0x7ce2ec85d506aa 0x2f2e27782590b79) (w 0x127c2da854b0581 0x20d443e88210cca 0x154a2a5c8570e42 0xea41f64bcd8d72)) (q (w 0x2f461d483ea979f 0x9c25e9c5831179 0x116458c48919122 0x2e225eac9c3080a) (w 0x2c4c5444b89914e 0x175a5ebc2c9060e 0x26dc2ea4bd986b2 0x2f7620a88a697b7)))) (q (q (q (w 0x18441384bdf8952 0xb3c1ac855697c3 0x2f961c489c297c7 0x155a5f3c6050df9) (w 0x2fa629d85d50b6e 0x1325f5c3df0b51 0x354215404d86a2 0x2fbe25a884897db)) (q (w 0x2fc614d845113c5 0xf041fd8371087d 0x111c4408b4286e3 0x2fce25a85189103) (w 0xdea393c7270cc5 0x2fd64df82f3086a 0x26fc17983d51095 0x35c06d860697ef))) (q (q (w 0x2fee14b82bc97f3 0x2ff60f181e50c01 0x2ffe14788711685 0x300606c80dd0c09) (w 0x300e237846b059d 0xaf2602c44915b1 0x7940b14c078512 0x745e34c0983c6)) (q (w 0x302e4fa815e978f 0x30361ef83d50aed 0x8ac2ec4c0f896a 0x2db61968b6c9823) (w 0x304e21e8085086d 0x270a481c09b1205 0x2a5260ac40f167a 0x23c41f54a9587aa))))) (q (q (q (q (w 0x17dc42b48f1885e 0x7a426b8a9e982f 0x2bc425a8a2a953f 0x306618782ce9457) (w 0x306e25a8c0f1672 0x307610785970af1 0x156a532ca650d49 0x12340944c1f838e)) (q (w 0xb9c1674c2181a6 0x3096469843a9847 0x1c02613c16d09a5 0xf421c4c29963e) (w 0xcbc1b9837b136e 0x12e0e4804a9857 0x1a02616c38f06e5 0x19140ee46818c5a))) (q (q (w 0x26bc0d288528c8b 0x30be1a5839690a7 0x30c616783dd0875 0x2612438c871057d) (w 0x30ce14689858bc2 0x10fc21e83d716c5 0x15dc116821896c7 0x7140b54c358afe)) (q (w 0x21d643a8378986f 0x178414688c10579 0x30e61df857e9183 0xefc2bb822d0afd) (w 0x30ec10c857e9877 0x27c46184c3b877e 0x134c0ca81829863 0x2a6c2594c3d899a)))) (q (q (q (w 0x2a6e0a987528967 0x142261fc3d5137d 0x8044c24c418956 0x30240d186049887) (w 0x184415d8271188b 0x1b340ff81f70cde 0x5dc2f084c70d92 0x146451285108d93)) (q (w 0x18f631e8506944b 0x1342623c8ad1301 0x27b46184c49861e 0x311e623893c9897) (w 0x120c62380b90e69 0x134a626c93d0e72 0x2d8c1b94c4f85e2 0x1cd2628c2c90642))) (q (q (w 0x25dc62380f906e2 0x24f44c087390906 0x1b244cf4371989a 0xfec25582d105ee) (w 0x25ec4af83bf1876 0x54414689610016 0x245fa87a70ed2 0xacc15a8739090a)) (q (w 0x4f407d80ed019e 0x1b2649e837112ee 0xde41bd834b1675 0x5bc16884c692bf) (w 0x58c1bd84ab0fa2 0x18141968519096a 0x6940cf81a30fa6 0x195c3628271033a))))))) (q (q (q (q (q (q (w 0x1f5c0fb81ff0cca 0xa344bd894b057a 0x23843b5800b02a2 0x1b243dd80090f2e) (w 0xacc06780ed01f6 0x24f42f0813d056a 0xdc439c848312ee 0x134c4968c408d8b)) (q (w 0x5dc15e87d10cca 0x23840d288c1051a 0x53c49e85e10566 0xdec19687d30622) (w 0x1ce424187bb12ee 0x5dc31f46c986e2 0x28041c787d1134a 0x1f5c1438c428c7f))) (q (q (w 0x10ec1ed83b9022e 0x69431f8b2b059e 0x238419681530fa6 0xacc1bc837b18a2) (w 0x1d44364876b01da 0x24f405880210046 0x1eec048837112ee 0x2d8a058c7390906)) (q (w 0x45e1bd8377060a 0x1e5a1edc32f01f6 0xf6c00480bd0162 0x120c4bb893d0f76) (w 0x2c636283710e72 0x259c05f83db0011 0x2c44bb873906e2 0x2802058c6c5127a)))) (q (q (q (w 0x19541bc824302da 0x142416786df05ce 0x15ec25584b707c2 0x119c3ed40bd8afe) (w 0x30cc4c2876b051e 0x69405e87d70402 0x54c188832d0fa6 0x1d4421f843b13e2)) (q (w 0x20447087bb0f2e 0x24405c80ad00fe 0x3e415a813d0566 0x25dc49e83710162) (w 0x30f2056c7390906 0x22e449b40b185e2 0x253a05ec739127a 0x11e20b8c17902e2))) (q (q (w 0xdc62ec85d706b2 0x16f21edc4ad0acd 0x24da31fc21d045a 0x24f409780bd17ea) (w 0x145205ec739015a 0x45a097c3110a36 0x2fdc00486c5865e 0x15aa364cc4b0782)) (q (w 0xfe41bd47bb8dee 0x1f6e05e832f087e 0x25da460c8d103b1 0x2e405f80090fb6) (w 0x80411f47db927a 0x17f430a805e91c3 0x1f6c364897680bf 0x21d450a40bd817a))))) (q (q (q (q (w 0x76230ac2f10e12 0x192c11f463b8c76 0x2f44c046c98cca 0x7400f84d2817b) (w 0x21d626a854e8fb7 0xb3a49bc3d5059d 0x241c398494b9152 0x24f409b80bc92c3)) (q (w 0x2b62418735015a 0x1aac1e483d70879 0x2b60568738817b 0x25c249ec37d1735) (w 0xf5c1e449678402 0x25de0bb87ea92e3 0x30924c0c2e9132d 0xde24c2c2cf0772))) (q (q (w 0x265e1c78a8b0612 0x16f24cfc4e7099d 0xa441364bf587be 0x18c4974c4783ee) (w 0x31461738c48989b 0x2dc2629c2e7114d 0x2f942544b71923e 0x8046194c55815a)) (q (w 0xbf618382fc9867 0x155a109c5930425 0x2cdc54b4c5789e2 0x9d428c85d90862) (w 0x164c2bb857904fe 0x21b460c85bc98b3 0x15dc0438c591833 0x145a62cc5930af2)))) (q (q (q (w 0x175c1a6822b149e 0x316228bc5350baa 0x15dc0438517181a 0x151228bc5930af2) (w 0x9840b281970aba 0xb3c409830f0b7a 0x307428985191676 0x21c28b8c1904fe)) (q (w 0x98660685790aee 0x293e289834f0a31 0x2e3461e83f305f1 0x14c427c81b10006) (w 0x5a40b382c906aa 0x21c527827f0432 0x144419581b09833 0x21b40b485bd1832))) (q (q (w 0x984527827f0432 0x9862bc8577010e 0x3066399805d0e59 0x31660568405116d) (w 0x1e6a62dc05d0c49 0x116421e497792ee 0x3443b44c5d864e 0x1dd262fc7a70efe)) (q (w 0x31863d9878b01a2 0x207a631c4510935 0x14cc2894c658132 0x31a60548a0498cf) (w 0xda2635c5f51015 0xb5c1b64c6d870a 0x153a637c7c50ff2 0x26643184c7183d2)))))) (q (q (q (q (q (w 0x18e2639c28f1333 0xf5c1e54c758c0a 0x1c1c2d944338866 0x31de58582f88e0f) (w 0x133a63cc4b509a5 0xb442694c7b896a 0x31fe1eb83c698fb 0x17524cec99d0b4d)) (q (w 0x14dc2894b5b96b6 0x16964ce85a49903 0x267622384490ef1 0x1562641c9d50ab9) (w 0x1b0c2584c858a5e 0xbea644c609190f 0xedc1674c8b8786 0x15ae38e856a876f))) (q (q (w 0x26743b684510fd1 0x1d142c18740933b 0x323e60685aa991b 0x2f3a648c5930bad) (w 0x12b43ce469d8d3a 0x32561ac85409927 0x11fa551c5811545 0x249a64bc2c90596)) (q (w 0x325c4ed4927933a 0x326628e8788933b 0x32562eb8c950bb1 0xd4c45388d308f1) (w 0x10f21f0c3e115c2 0x175a64dc33301ea 0xb241ce4c9d8556 0xb341cb439b8736)))) (q (q (q (w 0x327e1c2849c873b 0x7a4650c4d70a9d 0x133418289189947 0x12e2182c4f5099e) (w 0x27542a64ca58ae2 0x19ec3004ca78596 0x14bc56989789953 0x175c1f085da95a7)) (q (w 0x32ae273855887c3 0x28d2656c0450205 0x12540568a358bee 0x32c60cb855e995f) (w 0x1752659c52f0bad 0xc5c2164cb58b42 0x32e607b843a996f 0x175265dc2a90bb1))) (q (q (w 0xc3c27e4cbd88c6 0x14120cdc5bb0336 0x111c3c14cbf834a 0xc3c18388249983) (w 0x59427e8b2c9987 0xbe400283c6998b 0x332632181dc998f 0x332e29884e9059d)) (q (w 0x163a666c2b10361 0x13b41674ccf8dfe 0x334e196837699a3 0x204266acc130011) (w 0x23ee47d87f50bde 0x2a7244bc5f7112d 0x178a66bc1530bee 0x2fb2421c4ad1086))))) (q (q (q (q (w 0x27d266cc3a10d26 0xe4460c4cdb8592 0x16f41ef8b7099bb 0xb244cb4b719266) (w 0x24ce2798932932f 0x337e15882b50ef9 0x176a670c8610e59 0x11bc2544ce38a6a)) (q (w 0x1e841c2879499cb 0x33a622e887699cf 0x1e52675c3fd1399 0x168c1674ced80ba) (w 0x17641aa89ba8b47 0x26ee18589b707c2 0x107a677c4031361 0x2a52678c2c9059a))) (q (q (w 0x2142194a9587ea 0xee01d804c8867 0x2d0a026c59914e1 0x12345304a718bd6) (w 0x26be2f389ae94c3 0x2e4a5a1c38f18ad 0x179c4d34b938bca 0x2f3e2448bce934f)) (q (w 0x2172507c48b141d 0x122c591485d891a 0x2cce2488b329647 0x2fea5ebc30b17ad) (w 0x12445cc4cf38bca 0x305e2438c169733 0x328a64fc5f3193d 0xb344804ca38bda)))) (q (q (q (w 0x1c9624587249203 0x2fc2619c14d1865 0x5944994bf182a2 0x21162f688449267) (w 0x1b6a4fcc5e513f1 0xb2449246db8916 0x1c6e2f9871a924b 0x2a4249dc5eb1275)) (q (w 0x12044404a918bce 0x23c624488f09103 0x31c25fdc5eb17f5 0x12444814c718be6) (w 0x299e2f78a669207 0x2f5253ac49114e9 0x17c45504bd5881e 0x28362f88a0c9543))) (q (q (w 0xe02036c48100d9 0x120c56043818bce 0x12262448bd08907 0x327a560c48518d9) (w 0x12046024bd1890a 0x2ffe2f58bfe980b 0x1c6a636c5f510a9 0x122c4fe471b890a)) (q (w 0x21ee2f4887a93fb 0x2c82440c5f71101 0x17ac6394b218bd6 0x1a7e247869e98e7) (w 0x214a54fc5f5153d 0x17dc54948538bce 0x26a652089a89527 0x24ea56ac01b15a9))))))))) (q (q (q (q (q (q (q (q (w 0x2c6c4e14c9f8536 0x33de220843a99eb 0x292641284b51491 0x45a67cc4ad0985) (w 0xb5c2624cfb865a 0x33f61a58336898b 0x13f2521c2551485 0x204267fc4cf1616)) (q (w 0x2b0a680c7ff09ae 0x11c0d84d0386fa 0x29a2682c5130a22 0x29a64748af1008e) (w 0x151211bc2370b79 0x2032683c513149e 0x200a3fdc7fb09ae 0x1762684c7f709ae))) (q (q (w 0x31dc2694d0b855a 0xc19885fa89a7 0x343618b850898ef 0x343e2ab835d1515) (w 0x169629e85a516cd 0x19825b3c46f1379 0xc844e146618c5e 0x344e2c187a29a23)) (q (w 0xc3627c830d1745 0x10f25d1c4a716e9 0xccc3554d1581ee 0x269c37589ae9a2f) (w 0xfec18389b48dd7 0x346617b84d0936b 0x2e4a67bc3a119ed 0x172268dc5e50e26)))) (q (q (q (w 0x1c44551c42b1546 0x347642b88350d26 0xd9a68fc2d70efd 0x20d4559436785ae) (w 0x348610082409567 0x348e02180471359 0x34963e081770f29 0x1cea693c1a50e61)) (q (w 0x34ae3978d2982ee 0x2174696c0d10ed9 0x18f442f4d2f8252 0x139c596463d834a) (w 0x34ce2c985bc9a63 0x264269ac1a50e79 0xc5c3ee4991834a 0x37c6964d378f7e))) (q (q (w 0x2a404c87509a5b 0x34ee0a787289a73 0x1d8a69ec5ef107d 0x1dfa69fc0d501be) (w 0x1ea26a0c48b091a 0x1ea63a6877d0136 0x34e43a5809b0f2d 0x350e4778a0e9a73)) (q (w 0x21726a2c1490e71 0x18c26a3c1db10b2 0x5dc3fe48c19182 0xefc6254d498f46) (w 0x26b41878ba09a97 0x20ca6a6c3bf0876 0x23e2419cbd100ba 0x2a412148f98926))))) (q (q (q (q (w 0x130c2c089d69a9f 0x182c36385b1047e 0x83c57b49d79042 0x32060d58c809aa3) (w 0x9126a9c1e9057d 0xd742a241ff83fe 0x355e02e87be9aab 0x217c3cf81770fed)) (q (w 0x198c4024d5983ba 0x198c63582ba9ab7 0x198c2f5871e9abb 0x17d42f888088e3f) (w 0x358623789f49abf 0xdaa6b1c3df0841 0x22442164d6585ae 0x359e22686769123))) (q (q (w 0xeba546c2971519 0x113433c4d698b16 0x113c6b34d6b889e 0x160c2c68c88889f) (w 0x359e0278cd29913 0x14aa5cdc04f1735 0x261c282452b8692 0x35be0c88b2c9adb)) (q (w 0x14226b8c32d146d 0x195c49682711596 0x35ce06d85f89597 0x18c26bac4e70b79) (w 0x52c55a4be197c2 0xc8c28a4d77890e 0xc9c28a4d798a62 0xcb44454d7b8a62)))) (q (q (q (w 0x29041e348b7916e 0x14042164d7d8afe 0x23bc55145018b96 0xe244924aa391ae) (w 0xb3422c8b789aff 0x360605285f896f3 0x234a6c1c38913e9 0x106c5704d8595da)) (q (w 0x36261aa89f49b0f 0x16426c5c9bb0951 0x13c4641459187a2 0x363e2078b1c9b1b) (w 0x26326c8c5930bb1 0x2a026c9c6650cae 0x12ac65f4d9586fa 0x131c18084e49b2f))) (q (q (w 0xd6416744c78986 0x8fa6ccc55b123e 0x5bc4a74d9b82de 0x27c052894e9b3b) (w 0x35ce06b8d729b3f 0x27c6c04da18c02 0x368e22c89c29b03 0x270a4ccc1a51331)) (q (w 0xb3a6d2c4a908de 0x167c4b24da78a76 0x15a42c8856c9b53 0x18cc37f84af0b23) (w 0x145a6d5c6010c12 0x148465f4dad896a 0x2806500899a9b5f 0x58c25785870ad1)))))) (q (q (q (q (q (w 0x14430245878d82 0x21c10c4db180ae 0x36d62cc85d89b67 0x1e026dbc52f0ab5) (w 0xf746cc47819a72 0x36e66d881629b33 0x116c2548d8915c9 0x36ee29a89c29b13)) (q (w 0x36f622380df1545 0x45a269c4b509a5 0x25be28c896f0086 0x36f606f88c31b79) (w 0x14525dac5951769 0x9b26dfc1c10396 0x2bb41f04dc1834a 0x83457b4dc38ab6))) (q (q (w 0x14b26e2c4b515ef 0xd0c2964ae395c6 0xd0c372852c9b8f 0x288c4c985089b93) (w 0x1b4c2634dcb895a 0x37360f48b20898f 0x30226e7c05d10b9 0x13d41674dd19b62)) (q (w 0x263e18b898e89eb 0x19bc6e9c8211419 0x141a6eac6df0db2 0x368c2544b9b9736) (w 0x56407688769baf 0x2dc65b885589bb3 0x392105c84d0415 0x3022072c5ff0c32)))) (q (q (q (w 0x1cc105484d8c0a 0x376e054872e8417 0x1ac26eec4470e6d 0xa72465c0a91196) (w 0xe408d429d8cc2 0x377e22385c88cc3 0x197a6f0c4b5149d 0x71c6554de385ae)) (q (w 0x1ac43974de5839a 0x37a61c2873e9bcf 0x83c3a04deb8e66 0xf74187841e841f) (w 0x111c5594ded8b7a 0x33b6676877a9567 0xf9469c809d0e91 0x37c602e812a9bdf))) (q (q (w 0x7a44844df38136 0x37de2c98a969beb 0xc726fcc0a90f41 0x17dc39c4dfb8682) (w 0x233e0bb88ce9bfb 0xfb26ffc4491079 0x20f455886a1084e 0xb5c421442790ae)) (q (w 0x7a451f4e0182ee 0x28fc35c8bd0947f 0xe145e68bd08d73 0x37766ee8744979b) (w 0x202a660ccc10f21 0x2152701c7750536 0x1f3a42acbd110fe 0x37c55847cf8bee))))) (q (q (q (q (w 0x5dc6648d649c0b 0x359614787449993 0x1da2703c1f5145d 0x2172704c7bd01aa) (w 0x2c845f0862303a6 0x382e06f828f10ae 0x197415f81d304e1 0x2a43cc4e0d8cda)) (q (w 0x22fc6a747cd8f9a 0x52c2fb82c11c1f 0x23bc19f842c9c23 0x384e2228a230c1e) (w 0x38563bb829b1021 0x41e0018005020d 0x1cc270bcbff1015 0x22c0664e1981be))) (q (q (w 0x3364ae88028117 0x8fa4aec4eb0ab9 0x1cc270dc29d0442 0x36045fe4dcf9b9e) (w 0x17c40f48a9c9c3b 0x382e2f58e0a9c3f 0x31f26fac5f51be9 0x8045174c7d8956)) (q (w 0x17fc30c80e29c43 0x17fe0a8872a81c7 0x131230cc3830931 0x17dc2da44c582ee) (w 0x1f0c28e87c49c47 0x97c27785bc9c4b 0x38a6046811c9c4f 0x15b2715c1510ed1)))) (q (q (q (w 0x5aa716c2010752 0xe943394e2f843e 0x29560d28a549c63 0x2522719c53b1501) (w 0x5dc67c4e358332 0x38e605586049c6f 0x1fdc400882f1005 0x11244438c209c77)) (q (w 0x221e69a87308893 0x33fa610c1450e55 0x3444984e3d8306 0x1edc40887770f1e) (w 0x3086610872c9263 0x38fe3d981a51001 0x1cf43a288530e7d 0x51450948538e62))) (q (q (w 0x3906068872a9427 0x273e0ce851b139d 0x1d6a721c711134d 0x54c3a44e4582a6) (w 0x26c2134e478296 0x392616b87f8884f 0x2bc269dcd3b0e55 0x1dda725cbf3038a)) (q (w 0x11443e54e4d88a2 0x39344084e4f8ed2 0x394626887ae9c9b 0x394e3e58e250b95) (w 0x44c08c83e3011d 0x303427b841e87c7 0x317c55844f79a66 0x14bc6824c5f98b6))))))) (q (q (q (q (q (q (w 0x395e1c2883e9cab 0x1fa2265c4cb07f5 0x1cda72cc7b901be 0x396e0938e199c32) (w 0x10e2498c9311005 0x27e44034e5d81ea 0xbc45e14e5f9016 0x1ee40d288049cc3)) (q (w 0x399650b8c509cc7 0x146272fce5f1011 0x20d44a14e67835e 0x212a734c4d71287) (w 0xf645014e6b85e2 0x17642ed85a70a7e 0x39b650b8c4e8b4f 0x8e01183f713c1))) (q (q (w 0xfde3b380d30f55 0x19224f0c0250309 0x1c52737c2091b62 0x66426747158a3a) (w 0x21ac0ed4e7182fa 0xc9c55e8b1890d7 0x269c3f14e73859a 0x73e0e78d549ceb)) (q (w 0x284a6aac23b1bdd 0x121450f4a13890e 0x32862f68ca0943f 0x272230cc5ef0c31) (w 0x5a42d249c988d2 0x31a62488c688b4b 0x37ca6c6c2cb1b19 0x12444644def891e)))) (q (q (q (w 0x121e2438b109193 0x35da419c4851065 0x17a45594b118bee 0x21562fb88549567) (w 0x1a7262dc49318b5 0x123c700469d8902 0x112624084489aef 0x12626f9c5e91079)) (q (w 0x334c2604e018bde 0x36f62408dbc8983 0x37fa294c5f50a51 0x12d42bb4dff8902) (w 0x287e2f78a1e9cef 0x377a242c4850c31 0x122c65b46198bd2 0x27262cc89c88917))) (q (q (w 0x2f3238fc28f0e3d 0x17d451f4bcd8be6 0x2a762f88a9c947f 0x2aca41cc5e71071) (w 0x17d435c44818902 0x5160a284488d73 0x36f2224c4531ce5 0x123c1b34ab38bd2)) (q (w 0xe76165839c86cf 0x2b5265bcc8d0b65 0x32843f14dbd9782 0x1d0a6efc7430fbe) (w 0x16cc3a14e738b5e 0x3543b94e798b02 0x39f628e87ec9cf7 0x1d0a68fcd1f0f0d))))) (q (q (q (q (w 0x27e46804ca19942 0x204c58c4e7f9286 0x5043954e818952 0x104458e41418e52) (w 0x341e0e68d069d07 0x3a163b880d50fbd 0x1d12743c45b0951 0x41034e898a3a)) (q (w 0x250c73f87fa8003 0x1fee6108738840f 0x1ce2103c2071cbd 0x2a945f64c219bba) (w 0x2a9632b80f304de 0xefc72fca5b1379 0x3a2e1df84369cff 0x1cf2746c0d104dd))) (q (q (w 0xe447364e8f895a 0x329c1674e6d85e2 0x3a4e0a0872c9d23 0x1e0a56fcadf05bd) (w 0x122a69fcd3f1a5a 0x54c3a64e9581aa 0x3a661968c129d2f 0x3a6e1968abd1825)) (q (w 0x2e0a74ece690e75 0x3a7439f4e9f81ea 0x252e172894a9d3b 0x1ada31dc63b057d) (w 0x10fc21e83a10882 0x191e32385528d6f 0x3a8624a82b519c1 0x15ea751c32d1449)))) (q (q (q (w 0x52c3bf4ea5876a 0x3aa6233843a9d4f 0x1d0a755c14b0f0d 0xf142bf4e9d9d3a) (w 0xcb42fd4ead842a 0x82614482089d5f 0x1c825c5c0471715 0xdf441a86651ba6)) (q (w 0xbea6e9ce9d1a7a 0x28a41674e9d9782 0x2eee4b28bbb1453 0x39544ba81c30b49) (w 0xb241a784fa9d63 0x28a2759ca8906e6 0x1bb275ac2cd0716 0x3952376c8350cca))) (q (q (w 0x2bfa75bc9750386 0x174c6c24eb98b06 0x3aee48c81849b0b 0x29c2608c22d1821) (w 0x25941b94ebd83c2 0x3aee75d82529d7f 0x3b06022803d0bf5 0x3b0e04180850afd)) (q (w 0x1dfa762c1530e51 0x374a763c7890916 0x279423b4dd39d42 0x38c61d68e309d43) (w 0x342a764c4910e69 0x3b243964d0b96b6 0x1cd2765c2b51d93 0x12443e94ecd9346)))))) (q (q (q (q (q (w 0x124c3de47d38f12 0x12e26a0cd410f06 0xcb44b68a2505ea 0xc8451b4ecf8006) (w 0x3b4e4de80ac9da3 0x2b476983891da1 0x124c3e04ed19d96 0x124c3994ed58f0e)) (q (w 0x3b467688ed78e5a 0x3b663c584930f89 0x46a768c2b51da1 0x208465b4edb81ee) (w 0x26942f082c10cd2 0x14546df81b0996f 0x123439b4edd8ab6 0x3b467688edf8e5a))) (q (q (w 0x3b863f4848d0f21 0x1461f83cb137d 0x36f60028dbc8797 0x29f2768c2b51da1) (w 0x94a771c2c90a6a 0x313c2ba84d10336 0x22c648388b09dcb 0xf44e682fd06e9)) (q (w 0x2b4482843d0772 0x22c445a4ee7865e 0x110422d845d009e 0x2b41978ee70bf6) (w 0x337c3c5800903d2 0x3b443e987350922 0x22458c4b71d5a 0xad44584ee79da2)))) (q (q (q (w 0xad403248b193b2 0x3ba64588ed11d5e 0x2694248871f19bd 0x116c28d88b50e6a) (w 0xfc21e85150882 0xcb477480611d82 0x22c476880ad1d5e 0x1024167403f93b2)) (q (w 0x116c22c84570b56 0x3b4405688e5086e 0xbea458c3bf1d5a 0x3b442bf88b1049a) (w 0x124c3e5424d877e 0x397c25b48b18f22 0x2b401f83bf049a 0x22d62cc8ea4807f))) (q (q (w 0x16aa472c04106f1 0x397e20283fd152a 0x3b7a752c4050b55 0x12343d5403f807e) (w 0x27341da89aa9d5f 0xf0c2bf43b58712 0xad401f4ee9842a 0x1f442488786807f)) (q (w 0x1c08080bc9dd7 0x100c1db89aa817b 0x116476943b78642 0xf0417d83b71826) (w 0x3b440568ee70176 0xdda1dbcedf1d92 0x10f41d9803d139a 0x2b422d832f120a))))) (q (q (q (q (w 0x26f45ae8ae49357 0x3b4e056845b07ea 0x15040b481cd0b4d 0x116c50183b312d2) (w 0x316476945a7815a 0xfc76483b71356 0x12a409f8a9e9da7 0x243c2d3896906aa)) (q (w 0x3b6476a80ad08b6 0x3b4476982fb0766 0x3b2401f83b71356 0xedc76489ab18b2) (w 0x2b44e68a188b4f 0x3b24482843d0766 0xb3a4b4c3b7065e 0x3b2405689cd1372))) (q (q (w 0x115c22c83b7065e 0x10da4b4c0ad12d2 0xfd44de83298652 0x124c3e34c59815a) (w 0x1e2424987c29da7 0x3b4e769878c8927 0x31661db8c591d91 0x160c1ed89551505)) (q (w 0xe840568405121e 0x3b247688c5905f6 0x3b4c2d388b11db2 0x25a476a8493007e) (w 0x169e67780ac85f7 0x2afa17dcec905f6 0x2b44d58b8d0712 0xedc76b803f0972)))) (q (q (q (w 0xfe76f8ec905f6 0xbee3f2848d0f19 0x27aa1dbc28f0e61 0x2b940b481cd1306) (w 0x2db42a0448d88b6 0x2de422d8ae5091a 0x3e45de448d815a 0x1e3607d86348a83)) (q (w 0x1f96166834f1631 0x25563ec848f0f91 0x2dd201fc2b5007d 0xe447688009065e) (w 0x26ae445803f015a 0x337c48a8dd5197d 0x12a409f87350922 0x2b41c8888b08b6))) (q (q (w 0x3ab4572851b0fa6 0x270c5db8911096e 0xe444928eeb08b6 0x26ac445803f015a) (w 0x2e8c45b8c288923 0x2b41c889251386 0x22dc58f47d39116 0x24942548b751362)) (q (w 0x1f4c44580ad0722 0x28a2248c03f0922 0xe4420283fd0806 0x124401f87d3815a) (w 0xac47578cde9117 0x3a945e982fa916f 0x3acc25483f3027e 0x13ec2988359096e)))))))) (q (q (q (q (q (q (q (w 0xff420189bd121a 0x3b840568391080a 0x13ec1ac870c85f7 0xbea386ceb305ca) (w 0x222c77088b7051e 0xbee248803f12d2 0xcb4380830f1751 0xad417d449196ea)) (q (w 0x2192445c9d905f7 0xa6c45e486581f6 0xe8437a83da916f 0x3b4c2c185e116ba) (w 0x14c425b8493049a 0x26f451484fb1162 0x101448783fd0806 0x350476a80ad007e))) (q (q (w 0x93615a82fb1116 0x9341c989bd1115 0x10f201fc0ad007e 0x93666a832f1432) (w 0x2ab217dc0611749 0xf6e25d800913de 0xf6c42482b51cd9 0x101420189bd175a)) (q (w 0x228417883790082 0x3b2c01f8ed1015a 0xca4501403f9dae 0xfe15a803e8653) (w 0x10144de835515c9 0x124e1d989cc87b7 0x2b401f8ceb1dad 0x15aa01fc2b51d92)))) (q (q (q (w 0x16cc52d87030742 0x15ae05685e1137a 0x26f237acaab1405 0x273405648498642) (w 0x2124056488b87fa 0x10dc1f983729163 0x222c7648ed71162 0x2f2445ced7015a)) (q (w 0x222c76440bd865e 0xd3c5e3855a9117 0x22846278e6b150e 0x243619189bc9163) (w 0x3982445c88b1dbd 0x2a82458c4bb1162 0x35543c0490f827e 0xe244e489cc8f03))) (q (q (w 0xd3c48749118722 0xfcc752490f9142 0x243c25b87d31d66 0x12a44de83fd080a) (w 0x33bc445490f815a 0x1ca2445cec9015a 0x2d64248491593ea 0x2742248c30713d2)) (q (w 0x12dc18485ab0862 0x116422d8ca71516 0xd34543496988ae 0x1c3638689ab9142) (w 0xd341ac88a109f5 0x222e4458ede93d7 0x26f24a3c5e1128d 0x4cc44549eb93d6))))) (q (q (q (q (w 0xd3c55087429507 0x12a409f8a83087a 0x1caa555c0ad137a 0x4fc6468745116e) (w 0x1d0c056888b02b2 0x1d0c09f8cb6916f 0x4cc1a7843c955b 0x26f44458aad15ca)) (q (w 0x2b42548aab015a 0xefc5418c309557 0x233405684a91556 0xa6c15987b89557) (w 0x22f2483c88b120e 0x39fc5c448bd991a 0x169c4664aad87fa 0xa6c45e45a79556))) (q (q (w 0xee450148bd827e 0x169c4ec4aab859a 0x1cd424787ca8b4f 0x2db6694823e963f) (w 0x38ec2e2851d1c05 0x222c0ac85e10b92 0x2db43974ba3815a 0x2e8c2c0857903ea)) (q (w 0x19a432588d71042 0x269416086650cce 0xd3438688a1096e 0x4fc22085a70bc2) (w 0x12dc6064b6d807e 0x5645b68a8708fe 0x2db62d3888b015a 0xdd25d1c14d0e55)))) (q (q (q (w 0xf0c1f9847d1272 0x228425b8e5f0b56 0x4f223ec88b015a 0xd344de493980c2) (w 0x2b45b68a7908fa 0x2b445387450b4e 0x243e2d3890f08fb 0xff444581371cd5)) (q (w 0x1b5c3fc4b6d815a 0xa6c4ef4ba58f42 0x2a7c3ef87f70ee2 0x16042bc81f5174a) (w 0x192c46b88210b66 0xb0433286670cd2 0x243c5b684b7134a 0x56409f85a70bc2))) (q (q (w 0x2b423e888b0952 0x243e3a18745007e 0xf0c1f988ad06e9 0x222c53e8577069e) (w 0x12a45b684b7137a 0x19a44108e79015a 0x2db43e989a50582 0x11f4254813f121e)) (q (w 0x11f62d380ad0bc2 0x1dc428e84d7128d 0x24ec14d8e030ee6 0x11f445b48ad991a) (w 0x11045d188ac916f 0x53454f48ad8e52 0x22b43bc880b0ffe 0x22c43868c030e52)))))) (q (q (q (q (q (w 0x22dc53c84a9080e 0x11f42d3803f015a 0x25cc39d470d8e86 0x269416086691042) (w 0x1f4c39f87430bc2 0x12a41fe813f1162 0x169c01f80ad114e 0xb0223ec70d08fa)) (q (w 0x76c41486651746 0xd644d28515033a 0x12a4672872913d6 0x26f41bb804f026e) (w 0x2b420385e1121a 0x1caa386c88b0b4e 0x1f4e6468745193e 0xdd223ec70d08f9))) (q (q (w 0x10dc21e83f30262 0x21244d884a91116 0xdd623e85a7015a 0xc19d447d9d9a) (w 0x1c36541843a8b4f 0x56c1ba842107aa 0x11f44d8888b0952 0x4c41bb4375815a)) (q (w 0x2223ec88b087a 0x30d2424c4b7189a 0xfc1dc89e701fa 0x100c05648ad9116) (w 0x268c39a88b186ea 0x24363e98742916f 0x1da2487c0fb160d 0x27623b5c76b091e)))) (q (q (q (w 0x123c3e349479162 0xa6c4d347c78fae 0xc1c09b884a8faf 0x222c4a383750596) (w 0xb9c6268c3c92e7 0x251c1ba888b007e 0x31440b681dc93bf 0xb043328829009e)) (q (w 0x269422e87291746 0x3e41e2843b12d2 0x277c1b9832f1092 0xb9c1bc80ad13d2) (w 0x22dc2f0894706ea 0x105c05649699116 0x12424b4c96906ea 0xb2c0568b1d08b6))) (q (q (w 0x22c44a388b706ea 0x12dc2d5449192e6 0xc1c5ba89e90862 0x22c44a383750596) (w 0x2b24b4c8b712d2 0x25a24efc9730952 0x22dc05689df08b6 0x25a45d187d292d3)) (q (w 0x22dc056845d0882 0x30cc15987b68fa7 0x1e8c4068777013a 0x222c01f87d30fb2) (w 0x2b422e89691162 0x2b42548729116e 0x123445b47d392e6 0x25a424888b1128e))))) (q (q (q (q (w 0x123420b87d2891b 0x27621bac0ad06ea 0x222c09981351a96 0x123c3ca4135919a) (w 0x1d42246c03f0f2e 0x222a248c74f091e 0x128c05647518566 0x268c20287348947)) (q (w 0x11f23cbc375015a 0x4d43cb84a31a22 0x2ce209ac375015a 0x30cc3d3447d89ce) (w 0x123439a848f013a 0x12443e382b30fa7 0x5641ba84050ed6 0x4d4056888b02b6))) (q (q (w 0x1ecc3eb87b89163 0x24ca3ebc7670f62 0x34c427384cf0322 0x22c46888b18916f) (w 0xdd4251840f080a 0x375c3cb8135015a 0x4d63cb80ad06ea 0x24321bac4070159)) (q (w 0x33ac09a44a39746 0x22c64668797815a 0x243605689110269 0x22c64d188b10e69) (w 0x1bd2499c4050159 0x129439f89d50766 0x251e05688b1026a 0xc2c1df89b10de9)))) (q (q (q (w 0x25a64588135015a 0x2b41ca89b10a4d 0x251c458873f026a 0x56445e872a872b) (w 0x22f63a180ad1116 0x1c1446b83b70b8d 0x14742f085830b66 0x1ca22f0c743076f)) (q (w 0xd4c22e88270946 0x22c409a80ad0882 0xedc39e44a392d2 0xce61a58338876f) (w 0x1c1645888770159 0x1c1407e83b70e85 0x22c444584a30e82 0x1d141ca8969117a))) (q (q (w 0x1bd41df83da872b 0x4d4056839508b6 0x26c21cac7971162 0x2b409a83b78616) (w 0x1cc41478c428947 0x2b420283948e0b 0x227c45ec9d9072b 0xd4c05688b108ae)) (q (w 0x259c3d3489f826a 0x142425588ac928f 0x694138865b130e 0x3b43d987750526) (w 0x10ec18880cf01fa 0x150440083b9086e 0xe34167836111ee 0x222c458889f0712))))))) (q (q (q (q (q (q (w 0x4d405688bd0722 0x259c15987b28a83 0x222c47b8541100e 0x20241ca87d506c2) (w 0x22f41c8803f0f42 0x1eca2a0c0ad026a 0xf9c612820101fa 0x272c403858107b2)) (q (w 0x1e841678541121a 0x222c01f87d51012 0xe2444f83951162 0x2b445e838d0722) (w 0x259c3d843e7826a 0x1cd41f387410bc2 0x6944ad4541872a 0x3b43948ba30e62))) (q (q (w 0x222c1dc843b019e 0x2b41c68389059e 0x22c445e873d026a 0x360c09a465b913e) (w 0x196e45e865b015a 0x15043a085e10f3d 0x1d0c32d83e7007e 0xf9e44582b30e8a)) (q (w 0xf9c4e583df1399 0x227c45e83890722 0x1c121f3c135015a 0xe5439a8729013a) (w 0xfc3a0872f027e 0x1de404e8c328a83 0x1e943b087b9101e 0x1cd444581590a82)))) (q (q (q (w 0x2aaa1cac03f072a 0xee438645419362 0x2b445884a5139a 0x228c62a44a5826a) (w 0x22c409a84a50bc3 0x2b2252c0ad07ce 0xe5645e84a5072a 0x2b41f385e11161)) (q (w 0x22f41ca84a5826a 0x129625288bc872b 0x4d21cac7510729 0x294a2f0c0ad094e) (w 0x10d44e18bd506aa 0x4d437a85e110ee 0x2b41ca845b07ce 0xe34562465b9162))) (q (q (w 0xf9c09a83890722 0x196c45880ad08b6 0x56c2524395872a 0xe5644580ad072a) (w 0xf9e3b587d30f8d 0x251a251c4a31199 0x1cd44aa87c7091e 0x26f2246c48d163e)) (q (w 0x2b4745848f864e 0x128c46689d9072a 0x1ed44838bd2894b 0x196e4ad87b70ece) (w 0x1de43dc897b101d 0x2e8c0ce865b0f4a 0x26f440983550a2a 0x21dc06780ed07fa))))) (q (q (q (q (w 0x4d444580ad0bc2 0x123425188cd072a 0xe52246c03f094a 0x8043af85830ad6) (w 0x1d343ae803f0e96 0x129424684910ec2 0x24cc67a403f919a 0xfc25280ad072a)) (q (w 0xfe44582b3119a 0xee453d448d8f2e 0x268c1968a2b14b2 0xe241ca848d0e6a) (w 0x2b401f838d0722 0x123439a44a3826a 0xbd44b6448d9346 0x1e34609800900c6))) (q (q (w 0xcb455f84b91362 0xe5444584a3091a 0xfc1c683910712 0xdd401fc135015a) (w 0x2b401f8d8313b2 0xd54288403f826a 0x2b41ed8134891b 0x2b401f845b007e)) (q (w 0x116c6ec888a8947 0x12422b5c0ad007e 0x222c15984a307ce 0xf9e25288cd0ad6) (w 0x56c1ba8cf51b11 0x222c46684a507ce 0xfe1ca803f015a 0xfc4588b771399)))) (q (q (q (w 0xfe0568135072a 0x1d9a056cba30e51 0x202a09ac74d029a 0x1fa21bac5ed0bca) (w 0xe5640287cb0916 0xaf219ac34d0669 0x1a4c33283950bd6 0xe56138865d0cae)) (q (w 0x20221f3ce750fc1 0x1caa248c5e50bce 0x27f43c444a38286 0x1e12252c7830efe) (w 0x15ae72387551a8a 0x1e7c3fb805d119d 0x1efa2f0c03f0f12 0x52c3f6465b9d4e))) (q (q (w 0x298444d89a68deb 0x1fb469b8785051e 0x1e0a382c7ef0fba 0x1bd43c4470d8296) (w 0x3cc46b85008e97 0xe545a086650cce 0xa3c2f58c031c12 0x1f0c3e587bd0806)) (q (w 0xe5601f84410f7e 0x300c3a7814d0ed1 0x14063df84070806 0xfc06a82931121) (w 0xfc4a187768ea3 0x1d4618b87508ebb 0x2d023b5c1530eb1 0x126c35e878d8cde)))))) (q (q (q (q (q (w 0xa3c1f34797807e 0x1c5e56d871687cf 0xfc3f183e7070a 0x1ed601f883c87cf) (w 0x1e2c1c28717134d 0x1d2c01f828f0296 0x126a38bc4950f6a 0x381c68e474b91d6)) (q (w 0x279423f47c7807e 0x1f4e58784b506b2 0x2d423eac1a50ea1 0x1604552488b89e6) (w 0xa4c5a0893b0cca 0x18c244dc03f0bd6 0xfc2f5878d8f1a 0x22b606f872c913f))) (q (q (w 0x11da458c8c31545 0x10a245ec2c90596 0x6946e085091532 0x24b40798657062e) (w 0x3b1439c48c3807e 0x23de75e855a919b 0x77a353c6a70915 0x190601f81770c82)) (q (w 0xebe2428523075d 0x3a82291c70d0fb9 0x1c3658784b506b2 0x199433386571161) (w 0x1c8e1a987228caf 0x3842c583af0b95 0x1f1c24088d710fa 0x15845118857094a)))) (q (q (q (w 0x2c0a070c03f0f12 0xd6427d43af8956 0x22c623b848186a6 0x241e1a68dbf0e45) (w 0x1f1a486c28f1ca5 0xfc30947c7851e 0x200c24285288c27 0x195a294c7ed1002)) (q (w 0x38fc3a84657807e 0x1d4613188010eea 0x24ce4d388c30e21 0x20ca49dc6591565) (w 0x1e2a419c1490132 0xdd440849479932 0xe56280839492ab 0x1d7433180d50cad))) (q (q (w 0x366426a81e1051e 0x1f4c2f584411412 0x195c28e8e7a8a03 0xa3c0f48d5d0e3e) (w 0x128422085010ea2 0x1f4c1ca84050bd6 0x53444f4395892a 0x101c1ca87530eda)) (q (w 0x101427d439596ce 0x35444d44958806 0x14063ad8775029a 0x17ac01f81e90e4d) (w 0x125420385010caf 0x1db40a6878c892b 0x11fc1ac84950ea6 0x101c25083dd0882))))) (q (q (q (q (w 0x2d9c01f83950bd6 0x155c26a8942872b 0x140601f87c9092b 0x110428087131219) (w 0xf7423b835906a6 0xfc1ca870d112e 0x13c42f8d5a8a03 0x55e0ab80b3027a)) (q (w 0x1e3c3c2828f01c1 0x234406780df02ae 0xf9431887c70cde 0x11ec220803f112e) (w 0x140445e84230e1a 0x11dc1a98d9903c2 0x1422070c3dd072a 0x6940f288091912))) (q (q (w 0x55c28e8525062e 0x33c2e485cb0a52 0x235c43e866f11a2 0x18c43e3828f1326) (w 0x12f444b8a2310ae 0x1c5c3824157807e 0x110428080e102ae 0x108c386889708f6)) (q (w 0x3861ca88bd07ba 0x55e01f84950fcd 0x2bf2070c0e10e6d 0x1efc3a7890d02a6) (w 0x1fba24ac03f112e 0x24cc3f645019cfa 0x390c72245258fde 0x2202294c7971186)))) (q (q (q (w 0x1d641c281e902a6 0xa3c29285291002 0x14941f387dc8a4b 0x3842068aa7092a) (w 0x11dc1a984410e1a 0x3861ca889707ba 0xfc3f58e690fdd 0x12560d8851487cf)) (q (w 0x225c1f3871b0e7d 0x202438d87f287cf 0x110427d83e70a4b 0x22f41ac83530e66) (w 0x3841ca83dd08ee 0x103446686be81c3 0xf9e1ca80e10e72 0x3664294c1e90fc5))) (q (q (w 0x54c14789e303c2 0x11041f387530fba 0xe541ee847706a6 0x38601f80e1081a) (w 0xe563de83850fc5 0x1c6c3ad81490f15 0x1a921f3c03f107a 0x3843a24705862e)) (q (w 0x27f45f6877281c3 0xfc51188ef007e 0x1c5e2f887c88e27 0x20d238fc5f10fcd) (w 0x20f43ee4727807e 0x28d43a74751807e 0x1dae3b587ec8f1b 0x22423cbce950edd)))))))))) (q (q (q (q (q (q (w 0x34dc0d280d5051a 0x1f1e01f87ed0ede 0x49a440ca9b0ea1 0x2bb244dc03f0ca6) (w 0x2bcc23c490d8a5e 0x24ce58784b506b2 0x1e2a4adc2c91729 0x2fb24b3c77f070a)) (q (w 0x25a601f876f1422 0x1db24b9c4710e71 0x7a415d497b82a2 0x272e58982ce9347) (w 0x229a4ecc3e109f5 0x160473949df8806 0x155c26a84c90aee 0xfec4db83dd1452))) (q (q (w 0x1c0c71587130742 0xd6447f8835107a 0x2cc22087c708f2 0x277c1ee895b0846) (w 0x20f43fd803f01c2 0x3844ef87c711fe 0x1202211c03f0882 0x55a389c95b1266)) (q (w 0x11e41ac87130846 0xf744db89df11fe 0x694620415781c2 0x264c1d085810aee) (w 0x1efc51189fd1076 0x1fcc01f87ed1a6e 0x55c23888ff0882 0x32bc3a7442381c2)))) (q (q (q (w 0x209c466883c8f8f 0x11d401f844111fe 0x55c070842308e2 0x1f7441388808847) (w 0x11d447f8bb70846 0x384220815708e2 0x1fb43cb87be82af 0x110451189df11de)) (q (w 0x1dd2211c0e1007e 0x20f4715871b02a2 0x7a46024797807e 0x108a440c7731002) (w 0x55c6af84410f2e 0x21143788a2e8847 0x1fac06a828d0742 0x1fcc3b787ef12d2))) (q (q (w 0x24cc3cb803f1abe 0x55c6af84410846 0x2b62211c0e113be 0x1f743b687e303d2) (w 0x38422089df0846 0x25cc211c03f02ae 0x1c6c3c646f181c2 0xfc41e88271c8a)) (q (w 0x55c6af84410f1b 0x1bc4070842308ea 0x3540d2889082af 0x10143f6876f1a6e) (w 0x71c6cc4423807e 0x12dc473822b055a 0x164c1b882631502 0x11e41ac835301c2))))) (q (q (q (q (w 0x1bc60ab840507ba 0x18444618e0904e1 0x1e5e0d286bd0d66 0x126471583851c89) (w 0x211601f85f70936 0x1bc442287971101 0xdc41438423081a 0x55c202859307ba)) (q (w 0x2a92211c44101c2 0x1c8c23c46f181aa 0x1db40a789e303c2 0xdc414387dd0882) (w 0x1014070859307ba 0xfc0ab840d0ea6 0x1104294c9e30a52 0x164c1ee8371050e))) (q (q (w 0x1d4c3b6814f01c2 0x101421187dd081a 0x384570803f02ae 0x1972211c1570812) (w 0x8ac138857b19b2 0x1454494816b033a 0xa1c2c9887309e6 0xaf232ec03f01aa)) (q (w 0x2a94332865d13ee 0x1d543b780d5029a 0xa1c2068593080a 0x24a40f7465d807e) (w 0x1e5e4398db709e6 0x278a378c03f0de1 0x1d1c3ba81e902a6 0x1e5c42286b30de2)))) (q (q (q (w 0xa1c20685930cba 0xa1c294465d807e 0x10343a9876d029e 0xd641a6865d0fba) (w 0xf741b8847906a6 0x110407084230b26 0x2b8401f8157080a 0x38607081570812)) (q (w 0x20420a7c03f1211 0x2a720abc5eb0be2 0x108e01f872303c2 0x1ddc4018a0f0f1d) (w 0x199454e80f30f92 0x14a601f84410582 0x385232ecd431445 0x1c8c0f0814f153a))) (q (q (w 0x1cc2378c03f02ae 0x4d421147478566 0x5343a441358f6e 0x1bc426a81410eba) (w 0x4d40ab82b31412 0xf74250840708fe 0x1c1209ac47b01c2 0xe8449685ab0956)) (q (w 0xa6c3eb86130e22 0x1ec43dc87670f66 0x2ad20a0c1570f4e 0x7a4294414d807e) (w 0x55c159814d1c06 0x380c70f8e1488ff 0x11fc0a04529807e 0x2b409a844101c2)))))) (q (q (q (q (q (w 0x264c2c08a64826b 0xc5c511871513fa 0x11ec20381348283 0x26f209ac47b07fa) (w 0x384398447f8902 0x19bc29482bc8903 0x11fc01f81570c62 0x325c23d81350fa6)) (q (w 0xacc2038e92826b 0x1cdc23d8481026a 0x50601f8140826b 0x1d1223fc49112a9) (w 0x17ac3f444918bd6 0x11ec20281348a53 0x11ac2378e90826b 0x1bc6070874688f7))) (q (q (w 0x1ce238ac7c70f7d 0x1cf23a3c7450d7e 0x1d2601f81290d4e 0x1d1e09a847b0e8d) (w 0x1a9e01f86a70251 0x2a9a1ebc3d71369 0x2fec426475d936e 0x199403a80a501ba)) (q (w 0x20d44fe8c5b0d4e 0x1e143cd805d153a 0xfc3df87ed0fe6 0x1d42353c03f107a) (w 0x11043a3852908f6 0xcf46b44529826a 0x121403a88271076 0x27f447786b30916)))) (q (q (q (w 0x1e243c78a23106a 0x391c1f2814b0f22 0xacc6704485807e 0x38423d87310e8f) (w 0x1ec223dc1350a52 0x1fb2294c7a713fa 0x27f437a475193fa 0x1e5e5b381348deb)) (q (w 0x1a9e0ab86a70f95 0x55c35387b50ea1 0xacc25b85ab0742 0x1bd425247c78562) (w 0x1e5c3e382b30cb6 0x55c2d583a10a52 0x12dc4f280e10882 0x27545d744a588f6))) (q (q (w 0x1efa237c46f1806 0x1bd601f8897107a 0x15fc30581f50dad 0x1e6c3a883a10e42) (w 0x1d4601f84b70fd6 0xfc44b86f5107a 0x4d4252846f0882 0x338423d84b713ca)) (q (w 0x279409a84a508de 0xac4378847b096e 0x3222237c7370902 0x1c4438285c503ce) (w 0x1aa40798923130e 0xc5c30984290532 0x38020f3c03f0a3a 0xfc1c286dd10fa))))) (q (q (q (q (w 0x11ec1d7870488f7 0x79c1d08b670f5a 0x1ec43dc87b30f6e 0x55c25e84410f4e) (w 0xebe32d86a683cf 0x1fd43f681410fdd 0x11ec242883c88f7 0x158422082b3075e)) (q (w 0x11bc0f38b6702ae 0xac401f80e1026a 0x38409a846f03ce 0x79e1c2880082af) (w 0x1ba45e882b9135d 0xe1436e892d10fa 0x1c1449f89a6875f 0x11ee3fa87ed0fde))) (q (q (w 0x1baa242c7490e59 0x1c140f48385075e 0x1ec43dc87b30f5a 0x2c0463643af8f4e) (w 0x1efc3e2874f02a6 0x1b546364153807e 0x1fd43f687ef0e0a 0xdac18b81e6894b)) (q (w 0x1ae20f3c03f06da 0x1743c8878b128e 0x126c359868703ce 0xfec09f82d1094a) (w 0x225c0a980c307c6 0x190c0ed40c3807e 0x338460c84a503ce 0x60c26882d1134a)))) (q (w 0x16dc0ce81b302ca 0x1c10b857b050a 0x54c15980ef0186 0x101444b84410562) (w 0xd6c2068b650956 0xc3966e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(17,13826056343),(29,13624508557),(31,95),(37,97317249196170),(38,1139544312226996437),(47,2877827193384122531846),(54,21269980672137193424543189719942021152),(60,544757697290793403921059741836),(69,55617266144289887205113992),(86,10470228001),(88,8523413693780991590534),(94,8929210537655454359691),(97,12656163645954363689419104262273584619536253253979610167689307),(102,1117021362931564587),(112,8966113035201688485947),(113,17530531315172179787726854),(114,27202970889757340920266758),(120,1094495670428213395),(121,3383643),(127,1094495119531794579),(131,981886983952621703),(139,986402131404865678),(151,129204025663563),(154,76171292748756839694975132),(160,601677549331117465749892587599),(162,38689205305889981880049678),(166,8590426144),(167,70372771102752),(169,72543814246047867074216014),(171,41875712506516145387268508157503717467),(177,222104838832168),(184,3800263490556664102922),(185,13208413748962376736809),(197,891425031574052344718489616454),(205,16108036281),(220,7383693401798483610300883088785451),(231,138554573168781),(243,827016490425324027076103684110),(248,1966257),(249,9335151511563212128465),(255,11437247068317056942099),(259,623996742129952887596410413150),(260,92487031332919954129707026),(261,34456525915544701768908806),(263,102816485367922),(265,9335174031210079281335),(283,1121523863249158325),(294,8117553795113699328134),(296,8892371093253520957623),(299,55314591967526261657600136),(304,9187577560622870315190),(317,103915862712458),(334,37478951172067865624117276),(353,921139219441970303187357958226),(355,186372858675272),(364,27506272508047443628711954),(381,1058460275534192779),(382,126458200121478),(386,1085494518957547689),(390,8855486620551492485288),(393,76473450479738995181469900),(398,32039412254177976394006534),(402,954876934080757899),(404,8634067138824709456011),(410,1053963823470985419),(412,1053957225595887754),(435,6937411062853300212681509058510927),(440,76473561110659443088392348),(442,138554572284025),(448,13577366650333038239821),(458,8855419053355559501905),(461,131956429430990),(462,123159598211278),(465,27506272503542194532073478),(471,41875550224953372229724339406983880762),(472,37480131907821365445066780),(474,8966131047950527881366),(475,123709890978001),(485,8929206034605582499975),(491,995413729444724886),(493,9335142496116680614097),(496,1139540462124204220),(497,465519862336850895076083253388),(499,72541379032622561315487823),(507,8043618171433854951451),(526,136354475983053),(529,1085489019989467168),(531,316941969976580766386052390937),(537,133055739748507),(548,76171255918323485374070989),(551,1824026575072108616),(553,1085496717980950733),(567,623995230935757854622996947150),(573,41875550224953368244822292220655296572),(574,9187564043226314358990),(575,138555110064257),(576,8966113035201688486074),(577,12618009843415447429145),(578,579403694350043527066696237070),(579,316941969902744220258676195350),(580,1540294300586926150),(581,12765628834750780792858),(582,1058470171273437386),(583,1058469622188794059),(584,2064513),(585,8302021239699354034383),(586,8707921659766498492554),(593,10469253151),(594,5111761502069502959573033651134496),(601,4206335084793312657414),(608,7261726632732959085979889155498082),(610,13208337187767973437495),(611,1010267275345448851108805279782),(613,8523418197380820164758),(617,73450914551752541345202310),(634,1085495617529675945),(635,5132066197314019215469570044534936),(637,9150670557827942711496),(640,8855491120847081283680),(651,9335174031210683580598),(657,1008926173902356513),(658,9150666047623862648911),(659,1085491220020125856),(660,579418204928033428811186585658),(661,37480722275694266527842348),(668,8670987640872774353051),(672,73450877631245545411035336),(677,4722911480553474342944),(678,9298244509318174605513),(693,123155906756641),(707,8195009592078595304595239553302568),(712,921139219441970303187357696050),(721,1139545409590984885),(722,9335169527061702738093),(723,1053962173263995015),(725,9298276039463033012434),(752,579425458335512291777595433008),(753,28455207006),(764,213856219643910),(765,8486466158039661658246),(766,216055242899462),(767,10469777441),(768,213308745809960),(769,34456525915544702910005266),(770,222652312666118),(771,224851335921670),(772,224853617901608),(773,3449143),(774,4722875446807511826464),(775,4722803383716721328160),(776,3547451),(778,1040449725315334286),(779,3514649),(780,14020088509750865256508),(781,3383583),(785,3514655),(786,4722789838828884639758),(789,216057524879400),(790,218256548134952),(791,220455571390504),(792,28992077918),(793,3187043),(794,990912328437547147),(797,4722636725238385393696),(798,3984978645767281836046),(799,75264561540079722029277330),(800,576517380843585550),(802,38689795660247136882442254),(803,316946806048821131826218532896),(805,3383607),(807,936862535235387526),(809,157783609884694),(810,3547447),(811,8389533755),(812,3416379),(813,1008919576832491553),(814,316944992291134308760793899037),(815,1612345298024710199),(816,66497856824778177679360139),(817,175930249535536),(823,3547457),(824,576512433041326102),(825,3099395317538511470598),(826,218258695880776),(827,222656742391880),(828,224306009833544),(829,3187015),(832,181972664418344),(833,3318091),(834,1139539913509396685),(835,3383631),(836,3481935),(837,3514703),(841,3514715),(842,3318099),(843,1040449725516931207),(844,3383639),(846,316947410253454002461937500182),(847,34760602292582301121044559),(848,3514711),(850,13356005721448725102666),(853,986403780672577675),(855,8892371099301170544844),(856,10551929453568162258970),(859,4442347877523953975022446889402390),(860,4169450602750603288608),(861,1090000867430719627),(863,68725987041312),(866,986402128183541899),(867,3449191),(868,176475307655206),(872,33853797224871843798024232),(875,170431214968882),(877,32342381650910976496230442),(883,576508585757302815),(885,37783101309053563100954672),(886,9335043363591919747104),(887,316941969718276779521580679193),(888,8966113035201688486047),(891,3416435),(892,3449203),(896,623996742093032377856596467912),(898,109412398870107956041179215),(899,38690090862204860700000288),(900,1040449725315760270),(902,623995230714383416589069009102),(903,1441222253462421533),(905,2821381868102298412940850185595832734234288284),(906,1008919576429953102),(907,136353267327054),(909,62128917282895),(910,3383667),(911,136354072633434),(912,28186771550),(913,132505983885488),(914,4722884453457749270607),(915,3383424),(931,15033917473),(933,12359895043470325940256),(936,40380047025334198762697045165510189135),(942,9298280541963685781725),(949,1053965468308422689),(960,7896026205551489114135),(966,72543482204683127604650076),(971,76171292766772887673299150),(980,7896044219949998620695),(986,70375254491168),(989,1878064824006098994),(998,8043744286519219970071),(999,123159664664662),(1002,37782879880570134352846877),(1005,127008760782983),(1010,8929291605748087439565),(1021,123155906789409),(1033,14228791499),(1034,113813011112078),(1035,2941249),(1036,9150621011627119288416),(1037,12416589996),(1038,86441553801713007995387935),(1039,38689094431744367366684686),(1040,3449209),(1041,3088705),(1042,1094503917638443206),(1043,14430077081),(1044,3383599),(1045,28412966809682179250143254),(1046,193520556703775),(1047,13872528070710125273191),(1048,2892063),(1049,34155733486838173957087257),(1050,27717009502),(1051,1360145915297710094),(1052,4612194984015461744688),(1053,70376865300574),(1054,576514084926357536),(1055,576514084926259232),(1056,3481959),(1057,38689869460746878073749542),(1059,1058466873409683663),(1060,70730536206127803474788490),(1061,116562125701262),(1063,3547423),(1064,1360143716006101034),(1065,76171182126821591346446350),(1066,508960090381475872),(1067,28723642462),(1068,2482463),(1069,86441775180671684450902047),(1070,10551947470165694996494),(1071,1360145915297792014),(1072,15032655903),(1073,1094477525801844870),(1074,990912328303370379),(1075,1135043461982617785),(1076,132506722082992),(1077,28411527837543640338743310),(1078,837771247731761298),(1079,139104596893867),(1080,38687840102695747849551898),(1081,1139543212648366288),(1082,13577853047339735679024),(1083,1013430877135569050),(1084,1139547611231568050),(1085,309517654397566396361548759069),(1086,3514721),(1087,2892097),(1089,123155906568222),(1090,123155503915032),(1091,15704997931),(1092,3121473),(1093,1121528814004215979),(1094,120407060603014),(1095,2892123),(1097,2580767),(1098,123157785616442),(1099,16913268865),(1100,123159933100122),(1101,2029313002488157388822),(1102,103916265373864),(1103,8389091360),(1104,1040449725382910154),(1105,1013431426891784399),(1106,1139534414675706009),(1107,139103322218696),(1108,1139531116141191322),(1109,3481903),(1110,86867525984283),(1111,986406529451647123),(1112,5111781311225973638434198656811208),(1113,1013426478418354376),(1114,1139544310817661106),(1115,76171514199766513923932342),(1116,120407194820742),(1117,38690090862208706373009430),(1118,1135030266232520905),(1119,2629943),(1120,576512432571498534),(1122,3449175),(1123,2810143),(1124,3210048751038095417370),(1125,3209981194294905790490),(1126,15033630753),(1127,4722830405312002261006),(1128,3547439),(1129,139103053766856),(1130,38689205287875585987837974),(1131,3416445),(1132,128105185640615),(1133,213310893555784),(1134,194067023839246),(1135,1589841041232887840),(1136,1396179110363324454),(1137,98416693690502),(1138,936862535571259531),(1139,1139547611231699122),(1140,1094504467595583658),(1141,2892111),(1142,1139543211977187537),(1143,3416411),(1144,3357699279667662995482),(1145,136350046101534),(1146,136353804197974),(1147,96722957962777731638190112),(1148,23879015370781403396653070),(1149,138555109933185),(1150,136355549806721),(1151,16644833409),(1152,1013423729370775712),(1153,3210048738393644539918),(1154,990912328639307915),(1155,1085496717645291693),(1157,1035930179346415677),(1158,1139543212648112304),(1159,1058466873409265803),(1160,9335147004664445804751),(1161,8633787858466026315806),(1162,15101165592),(1163,28411527819529241829228558),(1164,132505111175335),(1165,9150670557827942449320),(1166,8486340030308973068315),(1167,16174882992),(1168,1080987069764386958),(1169,3481969),(1170,8486488679886492393677),(1171,1135030266030686301),(1172,129206173802669),(1173,1135039063399211180),(1174,3383659),(1175,1040445877024571527),(1176,777502516148493539412584661112),(1177,42041764574133294031844151901581590684),(1178,238047958810646),(1179,14161641672),(1180,7637672709877644050571),(1181,1032515439619671655611281924127),(1182,113808983597131),(1184,986406530055766216),(1185,70376865202270),(1186,113812742193233),(1187,8855491084563197567006),(1188,98967926169768),(1189,76472638732920062094139546),(1190,17833685210871661313736710),(1191,1918659564040838266886),(1192,3947837442596651810822),(1193,9298275992726473170974),(1195,4722636725238385344526),(1196,936862532081139847),(1198,1085494517749383337),(1199,1121510119957536910),(1200,138550948626493),(1201,990912328639144095),(1202,132505379938511),(1203,8855364983771751915550),(1205,129207784136843),(1206,1058466322848465038),(1207,8670987648569691422859),(1208,1089992620221554834),(1210,1139543212648317098),(1211,1035951071812124711),(1212,1139544862318485724),(1213,981870487184031777),(1214,1121523315976560841),(1215,1139531116342493384),(1216,1085481323139809415),(1217,136355885498548),(1218,9335146996416699236506),(1219,3481963),(1220,2974011),(1221,139104060407989),(1222,11585073225236054728730),(1223,13355929156955451023419),(1224,3984978645767349035034),(1225,3416427),(1226,851282596369686674),(1227,9298244509316563935374),(1228,4722848419710847377458),(1229,1085497268072218825),(1230,9298172442926029996188),(1231,1121528813870399654),(1232,1058466323049865370),(1233,175930451304508),(1234,1966129),(1235,14020088508102268911676),(1236,9298276039463032750258),(1237,70730683838633239379574991),(1238,1094495120404332698),(1239,13577366650333239574576),(1240,123709890977992),(1241,118211594215559),(1242,995413729243398294),(1243,1810641),(1244,968388282987135177),(1245,16980254908),(1246,15101255884),(1247,968389382498336903),(1248,1013430876397363357),(1249,16711950540),(1250,14228750535),(1251,121510196502728),(1252,76473524289237686672859340),(1253,1139543212648202444),(1254,123709286916303),(1255,71635164175162867347488782),(1256,1085491219147604166),(1257,1135043461982617789),(1258,132506252378321),(1259,1042418960044743255793500348454),(1260,76473708761183123242811580),(1261,123709823721632),(1262,16980476117),(1263,139103322218711),(1264,126457193234599),(1265,3579091739246187642912),(1266,133605831188693),(1267,1094498968963555482),(1268,1058466322915647686),(1270,118211594494102),(1271,118209782145162),(1272,120410617782426),(1273,10551929440923711389721),(1274,15101165721),(1276,68727597850718),(1277,4722789871818260496410),(1278,4722848418613416312911),(1279,563003285842837578),(1280,1085497268072161446),(1281,8634067138824709456076),(1282,28411786127989469291397134),(1283,130304812941480),(1285,1121528813870252208),(1286,13873392827815452155936),(1287,104576031414278396255133725),(1289,10551974491763392094230),(1290,1040449725517127830),(1291,936862535235461278),(1292,114363102093451),(1293,1139539913509298381),(1294,1085494518957400233),(1295,12987052816778052313120),(1296,102266125508755),(1297,27918336094),(1298,1058470170803519626),(1299,4722929486155688968221),(1300,76473708761179823500034248),(1301,76171292834334579537576138),(1302,6863008549520195027115),(1303,4722789854223926706202),(1304,4722789853673566847002),(1305,4722789869067065245721),(1307,114363102478471),(1308,968389382498762887),(1309,1085491219147604103),(1310,8486466158589753508040),(1311,1657386792527863887),(1312,133605831123122),(1313,136901614297260),(1314,1121523315976364201),(1315,1121529913046130869),(1316,73450914556265487358607560),(1317,8560329705974331457736),(1318,1040455772629557383),(1319,129207784546474),(1320,936862535235461255),(1321,1139547611231781084),(1322,11585037213481465954335),(1323,8671005660219488985293),(1324,71032878418060948539039944),(1325,1058469622188753101),(1326,1121529911972389045),(1327,75263897376242569917702327),(1328,12765561280205473407007),(1329,1058466873409683661),(1331,36574286156395327020204064),(1332,8966180598543021457585),(1333,1121528814004240556),(1334,981897982156300423),(1335,1396163716932059167),(1336,1441220604195110944),(1337,8707921672962785788108),(1338,123623216985036756824997898),(1339,1139544312227045589),(1340,123709354016928),(1341,8670983144970466771151),(1342,1139544861982859464),(1343,98416425255046),(1344,1121528814205984976),(1346,1657391190910009385),(1347,70730683825120790760251596),(1348,8634058125577939419334),(1349,9298244509318241714380),(1350,224858516987944),(1351,26297235985448724523532298),(1352,37783101295536165739692064),(1353,5050916748228279694519476251222048),(1354,14631461015),(1355,9003105606939157643476),(1358,66526762106912),(1359,66528037625888),(1360,1085497266528002080),(1363,76171514199766513923891408),(1364,9335137995815588069581),(1365,8966171583096624423118),(1366,76473708734155477426561224),(1367,198465338834984),(1368,4722789838828884672534),(1371,69521130771167260804972683),(1372,4746653365566915466453483746058440),(1373,940873120095320660024565923891),(1374,9298240006267967611082),(1375,76171182131347190535807180),(1376,12322934001327489499150),(1377,1058466873409667279),(1378,76473745650166570851860680),(1379,120960977616923),(1380,120960977551387),(1381,1022604971449958754996294475818),(1382,9335174027361318961352),(1383,10552235715936553009183),(1384,75264524642109967228846280),(1385,1139543212648267957),(1386,118211594018951),(1387,1062978719844114637),(1390,1008927826593300680),(1391,25994783138088232987738118),(1392,139103053611165),(1393,37480832969660159670714408),(1394,1139547061408858332),(1395,1085494518957662409),(1396,1121523315976626377),(1397,132506990485703),(1398,132506990485680),(1399,76171477315286115515269330),(1400,1094504467595583690),(1401,1139544311555875029),(1402,1044962120432017577),(1403,1139544311555612853),(1404,12322848430735546228806),(1405,846853145309238580850876645446),(1407,316950433269001833483577294880),(1408,11843386209406458495008),(1410,213864339881990),(1412,134702188298408),(1413,127008761258150),(1414,1139540462862295195),(1415,73450951463264434129682638),(1416,6510051359),(1417,139104396075209),(1418,170436315242518),(1419,226507985649696),(1420,8929215044004330766538),(1421,8929282601297611768013),(1422,1085491220020101280),(1424,563001634427633696),(1425,12618090917005437362255),(1426,120960977158219),(1427,599233709292125307270466224332),(1428,139100906021032),(1429,121510733349021),(1430,1044962122311057576),(1431,1139544862318362829),(1432,1058466323184050376),(1433,12618090908207934595091),(1434,1085496717980852429),(1435,16711868620),(1436,1044962122311319758),(1437,16711778457),(1438,8892389116998885998797),(1439,1139539913106604205),(1440,1441222257891827744),(1441,1121528814205788361),(1442,1139547610493149365),(1443,1139539913106481325),(1444,4722888963654916227154),(1445,1612416766616059942),(1446,1139540462862180509),(1447,1139539913106366621),(1448,11879669928),(1449,1062978719843696715),(1450,9335137998015416770772),(1451,9335174031210750632136),(1452,1135039612953878729),(1453,139104597278893),(1454,130306826453197),(1455,1139547611231641815),(1456,1139541011611418792),(1457,986403230916870298),(1458,1121529911972421813),(1460,76473745663681218024734920),(1461,76473745663681217957617864),(1463,116010490347654),(1464,76171514199765411257778348),(1465,1044962122311327951),(1466,1035945575999725770),(1467,129207314849999),(1468,8929237562002467578061),(1469,1058462474557808840),(1470,1139547611365736648),(1471,1103511116020621519),(1472,8929215044004330725581),(1473,986399382491603098),(1474,13651153627726985224245),(1475,846849518089057877544720253000),(1476,76473708765686172778922184),(1477,114363102224523),(1478,1058470171206344843),(1479,9335169526511544565974),(1480,1040445877025063113),(1481,14020088512500852293692),(1483,224857711607857),(1484,10551929453568162258958),(1485,109415461452963107158966287),(1486,1612398074985767010),(1487,100066833784975),(1488,14832722120),(1491,1121529913046376658),(1492,9298244509318241714379),(1493,9187564043225576104141),(1494,1058460275534569670),(1496,76171514199766512648708300),(1497,1085485721589465289),(1498,1121529913046425813),(1499,139104396075212),(1500,1085495067505270953),(1501,5132063720829772909830683879964879),(1503,1044962121035997319),(1504,133055538421906),(1505,1117024664487215302),(1506,9335169527061703000269),(1508,130306356682952),(1509,1121530463137489065),(1510,34155991763780352463994912),(1511,1540294300586926102),(1512,12987016787981905813536),(1513,563016481592803360),(1515,1139543211507310793),(1516,1139544860976062652),(1517,139104597410001),(1518,139104932864221),(1519,1139547610023592096),(1520,4722789854223926640666),(1521,8892375600151817486536),(1522,136904298864847),(1523,205060126621702),(1524,9335174030110165172429),(1525,138554908754100),(1527,74962367014719950362837190),(1528,563003286043885597),(1529,1094503917571096746),(1530,136904768659640),(1531,968387729405624455),(1532,1842004685268148230),(1534,26038665265),(1535,4611951757196500664346),(1536,1824007878944710662),(1537,123709890822301),(1539,1441222253462593568),(1540,27112407089),(1541,1013422077150216348),(1542,16309305557),(1543,133606435250389),(1544,139102986346675),(1545,120960977551507),(1546,1121528814138884321),(1547,28723388447),(1548,13825720335),(1549,8966176092743230144716),(1550,1121529913046163637),(1551,1085497266528559277),(1552,138553499271261),(1553,1040448076048335047),(1554,1139531116342476954),(1555,127008761233447),(1557,986403781008212107),(1558,1085481323207401670),(1559,1008921229322182856),(1562,8966135548799832473746),(1563,130304208887976),(1564,1094498968963571890),(1565,73450582456316567458594962),(1566,1040455772025569414),(1567,968391031765778567),(1570,2176950014819271065606),(1571,11585118260682304167978),(1572,127007083511974),(1573,986406529988247702),(1574,1040445877024710791),(1575,1040455773166624934),(1577,9335092956520846581959),(1579,1121528814205796553),(1581,576504185160458262),(1582,1058469622188712090),(1583,4178636939805184104236677517795350),(1584,8855274911783164182555),(1585,106390195055573523063111709),(1586,316941061843176332644212482062),(1587,1085496717980573866),(1588,3209981194294905790478),(1589,138554572284028),(1590,21475762208),(1591,6774919088359350094984720541106190),(1592,1657386792527921249),(1593,563001634427650090),(1594,164378196393990),(1595,8671005660219421343883),(1596,1094503917571063974),(1597,1094503917638443174),(1598,127004733890631),(1599,995415378779332754),(1600,1139539913509134509),(1601,1085495068646342832),(1602,1139543212648366256),(1603,224308023312483),(1605,73450730012249808406995078),(1607,1135043461848514770),(1608,1139547611231781052),(1609,8486321992267675230262),(1610,9335151511563211866284),(1613,1058466873409249419),(1614,1139544861982433437),(1616,13577920593087473442864),(1617,1657391190910009447),(1618,134705611301043),(1619,9298244509318174744777),(1620,179773641162792),(1621,1121528814205984944),(1622,7490215850328657715346),(1624,8892393620597372297385),(1625,1139544862318485692),(1626,1139547610761887925),(1628,990912328639144093),(1629,1139544860908757149),(1630,1139544861982810317),(1631,1630362445917470779),(1632,9298140884736309698590),(1633,133606435250377),(1634,74962256293718161576345773),(1635,65894353330339971014918343),(1636,255044061059643080644877484046),(1637,8892398125847945208020),(1638,100616858067082),(1639,15053101674829869383732),(1640,1121524415823773900),(1641,1058466322915647630),(1643,53332622573593),(1645,15101141145),(1646,1085491219281461263),(1647,12281397278),(1648,15033679905),(1649,1139539913106628796),(1650,1013424279126278301),(1651,8855364996965891448886),(1652,1013430323420307610),(1654,927841589400092687),(1655,123709890978007),(1656,123159665287320),(1657,1441220608355901472),(1659,120406858768467),(1660,13208386729564038815782),(1661,1058466322848104590),(1662,981899631557959818),(1663,9150666051479267508390),(1664,9298276032309361516649),(1665,1058466873409658961),(1666,1062978719843827884),(1667,76171182140359338062487722),(1668,9150639029324163661929),(1669,9335151500564874297500),(1670,13355924648408021327914),(1671,9298244509318241714317),(1673,9150404784419448447030),(1674,990912328102273181),(1675,1058466323049701515),(1676,1044962121572728967),(1677,4612231017210527318076),(1679,8486430102296889712670),(1680,1396179110363324438),(1681,1094495120404078731),(1682,1035941176207327271),(1683,12483125291),(1684,15435489319),(1685,15436529703),(1686,981870484633411611),(1687,708167594684214036332414230542),(1688,9187564043226314096808),(1689,1139547611231748280),(1690,15703957547),(1692,963870386016215063),(1693,85772108308513),(1694,544988887534665760),(1695,981871590654828571),(1699,27505239328229385457360910),(1700,1117019163639873575),(1701,1094495120403939478),(1702,1094502817254269082),(1703,1396163716931960863),(1704,1139544311555645621),(1705,1441222257086529568),(1707,1008919572671356943),(1708,91282533493058972573630478),(1711,16644964481),(1712,123709890470041),(1713,1117027412125221016),(1714,16911933499),(1715,1058466322915647503),(1717,1837537373954220104),(1718,1914089222441812010),(1719,8560329705972183736487),(1720,1058466322915647623),(1721,1751932692720738310),(1722,1121530463808970936),(1723,38689869460746877604061239),(1724,1085496716705767594),(1725,1085496717511073962),(1726,8966135553199758000274),(1727,8486515704233438339277),(1728,1751930493697449994),(1729,123709085573273),(1730,9335137990317962666160),(1731,1139547609754738841),(1733,1139534415548350624),(1734,1121528813467541680),(1735,1121528813467697312),(1736,1139547611231649980),(1737,11843327642267988451354),(1738,1121528814205984849),(1739,1630427866926506043),(1740,132505983910064),(1741,170427993702441),(1742,16624648679264642234662918),(1743,16624648679265192862998538),(1744,17833574498879822037737478),(1745,136904298963163),(1746,1121520016233332893),(1747,1139543212782420168),(1748,9335174032310597722319),(1749,61479310120983581885907971940762877992),(1750,9335174031210683621558),(1751,13355951674954057474093),(1752,222653185146895),(1753,950361788171845811),(1754,1139544311153205436),(1755,1139543212648169648),(1756,1918659564041710747663),(1757,1139547610829119713),(1758,1089990971020664967),(1759,129206173704365),(1760,1414189110893436978),(1761,1139543212715114672),(1762,9335147005214604058805),(1763,13429788193594314154028),(1764,15053101672080754696236),(1765,38689869460746878073782314),(1766,563012082136997920),(1767,10552375329725635362847),(1768,234214120738668559),(1769,74961887142610023899471966),(1773,100061396852759),(1774,138553095626845),(1775,911198831170329092483483123760),(1776,1094503917571121322),(1777,13208332681419566997559),(1778,1121528813870096557),(1779,10552357313124948500506),(1780,131947905556559),(1781,131955220553809),(1782,75264635291046463315312792),(1783,10551929466762301792281),(1784,10551960991959693385750),(1785,563003286044246048),(1786,62128715694112),(1787,76473745663672971553325268),(1788,8855256872091256086551),(1789,32039965665507386935296006),(1790,1835137),(1791,576514084724539421),(1794,38689094625413994817773590),(1797,4612109406824099479583),(1798,129359785335496606721720335),(1799,1445703312833036319),(1800,3579060193707025547295),(1801,38689205319406831163146266),(1803,623994319481344947579693301786),(1804,119859249930267),(1805,6287854004700019424889639549583388),(1806,2029376062228789387274),(1807,66528037552160),(1808,38689869402176441069002778),(1809,206716307046497),(1810,8855491110951476633678),(1811,1121530463137374361),(1812,66498779238544706291048588),(1814,111829881506892948957519927),(1815,11544100917),(1816,34759827421229969580310534),(1817,9335174030110903369933),(1818,128105185681579),(1819,13208386729564038815799),(1820,14942254543110431457290),(1822,74962256293718160368271494),(1823,1080992565912535083),(1824,85765866643483),(1826,1080947480969617441),(1827,86871619936289),(1828,8855473044873370263623),(1829,1094503917571096749),(1830,9298275991627162722397),(1831,9298086840441269624910),(1832,8560181065193173598266),(1834,9335137998015013798060),(1835,4722875442960160907296),(1836,9298140900131283918875),(1837,86446239720583333241151510),(1838,8117553796212875042955),(1840,9150666051479267893455),(1841,1135035761441079339),(1842,8523332624589249888414),(1843,1058470170803527819),(1844,576527280341049438),(1845,1040449725651345550),(1846,72846304045480686862852254),(1847,34456378341592112360996879),(1848,1040455771018895529),(1851,1099011915513651410),(1855,1094503917168582871),(1856,73148314112430563275735200),(1857,1085491220019675289),(1858,8486484144393913065499),(1859,1139534415481405600),(1860,138546049294443),(1861,1094495670428688586),(1862,11584825526706189361181),(1863,128650578813027),(1865,86871888822305),(1867,837753100084658209),(1868,1058466873409659027),(1869,76171182131347190535807123),(1870,599232500292500697545736077446),(1871,986399382491603083),(1873,8670987648569691291786),(1876,1139531116342124698),(1877,1035914782559707169),(1878,1094498968963309715),(1880,76473708765689471985008826),(1882,76473708761179823164465352),(1883,9335137998015013822650),(1884,2596457950851484390714305753350176),(1885,596756619844855431290793672838),(1886,1441249195926708256),(1887,1085484072322023622),(1888,8486466158036507517062),(1889,133605830647955),(1891,856725236946700783730016108570),(1895,73148683042801838890008711),(1901,66499000599488434212601996),(1902,72846488553444473883279498),(1905,1139544861915750605),(1906,40380168722264981738463213210089865366),(1908,1094498968694874259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c6708c190909 0x1c143c540ef8882 0x24b46f887910f12 0x126c35e86b3109e) (w 0x3bc1f1813f094a 0xfec04880bf02a6 0xd6c061800505ee 0x225c5b2840d166e)) (q (w 0x55c20284ab075e 0x1104070846f026a 0x20cc3ac40c3807e 0x1e24077c79f1002) (w 0x126a0d9c6db0fda 0x121601f87ed0ed6 0x126a252c5010fe9 0xc5c28184a51c8e))) (q (q (w 0x3cc4c386b3090a 0x33c075842b0d52 0x6ca242c03f112e 0x121414282b3033a) (w 0x15d4158840d02a6 0xebc44b80c30742 0x4d40ab84050956 0x30e22080e108de)) (q (w 0x3be24580ef1d8d 0x1f140f48deb0dd5 0x6ce3df87cb0f86 0x1342242cd531015) (w 0x15ec2de83f30326 0x19bc2428aff0b02 0x9d4723849b0d7a 0x103427782870566)))) (q (q (q (w 0x10340a9847b007e 0xa7c0b58287112e 0x12ac1d780c30546 0x3842378135080a) (w 0x3a5a061c1570882 0x1eb428e86b9081a 0x1e9c3d887b90f66 0xa8e0f48bcc853f)) (q (w 0xebe01f88df0939 0x319223dca4502d5 0x1e143aa81e900ba 0x121601f879b0fde) (w 0x1e2c3ad80991be1 0x79a245c03f0f42 0x4fc02784850e96 0x9fc43183e30092))) (q (q (w 0xfcc2bf82170502 0x54c1598c3d05a2 0x103460e88970562 0x51c2424049807e) (w 0x3ba0f3c7850eaa 0x79c723849b111e 0xfc0a980cf01d6 0xf8c159816081d7)) (q (w 0x12400282b101d6 0xd6c20288970882 0x122a024c40d183a 0x1af4337884f1aa6) (w 0xacc0f38e470936 0xfc0d9840d112e 0xa7c02482870562 0x101406189e508ee))))) (q (q (q (q (w 0x4d4070844102ae 0x12639b846f066a 0x14a2061c0990e51 0x1f02075c47f0882) (w 0x1f2471287c51946 0x7a440040ef8f96 0x1ba407789fd0bc2 0x11fc22082b1106a)) (q (w 0x16ac1d080eb0566 0x11bc02484b713ca 0x1e62075c03f01c2 0xac402e81e9119e) (w 0x1f8c23f82b30f06 0x1ef43d5803f0fbe 0x12423780e101d6 0x11042f3814081d7))) (q (q (w 0x1ee43d987a70f62 0x4d620280ea81df 0x196a0a0c5eb18d5 0x5043df883d0566) (w 0x10341f34153807e 0x54c0a087510566 0x38407580ef0882 0xac42378049026a)) (q (w 0x3ae070846f01de 0xacc467805d0f05 0x7a401f82b10f32 0x1f7c07087ab0f7a) (w 0x3ac3f187e90bce 0x2f42024c46f0092 0xfc70f40eb8296 0x22f41ee88b081df)))) (q (q (q (w 0x4d602487970e1a 0x1fac3fc8eab0a95 0xfc11f86d71a92 0x1e6c075877a8283) (w 0x82a075c7950f42 0x10ac00480330016 0x15ec1d083c30852 0xfc2b085810446)) (q (w 0x55e29287c882a7 0x55c41d81530281 0x3ac28a81af04fe 0x288c47782b30882) (w 0x1c84305885710fa 0xd641a6803f11f6 0x120407083dd08ee 0x1e5c09a80490e1a))) (q (q (w 0x1014075c4810562 0x155c4458514826b 0xd341ac83530e46 0x7a4460414188ee) (w 0x54e01f87c51a4a 0x55e3fc81770f41 0x54c20683e703cd 0x11041598515033a)) (q (w 0xd640758141112e 0xf7423b8481069a 0x50602481350e1a 0x29740018a951d75) (w 0x290c0b581b1041a 0x155c28a8dbf09e6 0xd4c1ac834d0e46 0x1c3407583dd08ee)))))) (q (q (q (q (q (w 0x1260248141026a 0x1e9c3d984410e35 0x4d407087ad0092 0x12639b81410562) (w 0x37c2075c03f0e41 0x12209ac03f0ca6 0x17c43a1414193be 0x19540488b1482a7)) (q (w 0xe8431889b50afe 0x6ce01f844113fa 0x1ddc401865d0f1d 0x1ed43df41e7807e) (w 0x1fec22088ff04ff 0xa7e0a084810566 0x79c21183dd08f1 0x1fec47f82b30882))) (q (q (w 0xa7c0a084810566 0x19743c241e78e6e 0xa7e01f876f0fda 0xe144b38a0f0ee9) (w 0xfc511860f11de 0x7b414a8600866b 0x360416082bd03d6 0x51435e80530cde)) (q (w 0x34c1c28bd1090e 0xcd43b987891002 0x1cdc47f87fb053e 0x79c37887fb04fe) (w 0x1cbc0a088ff0882 0xfc58082c0828b 0x9fe66182ce83cf 0x12d44998af308da)))) (q (q (q (w 0x275c33442958092 0x135c3ca8d2518da 0xa7e3e487c50f82 0x11043f789a503cd) (w 0x5dc4eb41e791fe 0x31b43f588190cd2 0x79c3a1833590aa 0x79e47f829f0882)) (q (w 0x1e743d084d70545 0x79c3d182a38f36 0xf7423c8713053e 0x51414a80490882) (w 0x1fba0a2c14111fe 0x1ce20f3c77502a2 0x5040a282958bfe 0x51620587148283))) (q (q (w 0x1bc3c180e31d8d 0x90c016805d00b6 0x3cc0ec81dd047e 0xb0433288290c96) (w 0x3cc0f0891e81e7 0xbac27484d102da 0x51447f80e10566 0x387c3f740f38882)) (q (w 0x3cc3c6803f0fe6 0x23fc23a81090882 0x1240a08ae108e2 0xaf2079c72f0902) (w 0x78c33286551c36 0x2a7441a863103ca 0x51601f87c91a4a 0x11d439e81b30e6d))))) (q (q (q (q (w 0x12dc024847111fe 0x4242df80e1028a 0x3cc0a0847111fe 0x20f43cd40e18092) (w 0x11c447f844101c2 0x38601f80490282 0x4d404c840b0eb5 0xcd43fc878b02ee)) (q (w 0x17446e40f38882 0x35243c781e917a2 0xa8a084c8090fe6 0xa7c159810901e6) (w 0x110407089cb1986 0x11c447f847308ea 0x1240a0848115c2 0x3ce238874681c3))) (q (q (w 0x4263f9814b0f1d 0x50407080f30901 0xfc4fd40e18092 0x50629789d881e7) (w 0x17dc69d8deb075d 0x34ca0a2c739134a 0x5140b584f31962 0x174c15082a506a6)) (q (w 0xf741b88479050e 0x10142c984810882 0x384206804901c2 0x51423a8b36828b) (w 0x1204158804901c2 0x386251872c8093 0x49a0a2c03f0e0d 0xfc0954127807e)))) (q (q (q (w 0x6ce01f83ea8257 0x126a14fc03f093d 0xfc09442a3807e 0x4b601f812c8253) (w 0x10aa19ac03f0859 0xfc214435b807e 0xebe01f849c86e3 0xfba1f1c03f0931)) (q (w 0xfc1f843e7807e 0xfb601f83ec87d7 0xda21f7c03f085d 0xfc1b54369807e) (w 0xdb601f836c86d7 0x245a1f8c03f0c49 0xfc40f4423807e 0x10ae01f8a048853))) (q (q (w 0x27e2216c03f13c5 0xfc338442f807e 0x11e601f8a3288df 0x18c223fc03f1075) (w 0xfc5114481807e 0x121e01f8856890b 0x28c2245c03f0bc5 0xfc57d4499807e)) (q (w 0x127601f8ab08937 0x2a4a24fc03f15f1 0xfc43d44a5807e 0x149601f8b868a03) (w 0x2c82294c03f18dd 0xfc41f4575807e 0x178601f8c728ba7 0x210a2f1c03f17e1))))))) (q (q (q (q (q (q (w 0xfc5a445ff807e 0x189601f8a668c27 0x183a318c03f19ad 0xfc697460f807e) (w 0x194e01f8d1a8c87 0x2a7232ec03f145d 0xfc69e4671807e 0x1aa601f89988d4f)) (q (w 0x373235cc03f1071 0xfc6e546d5807e 0x1b7601f8df28db7 0x233a375c03f1181) (w 0xfc66446f1807e 0x1c1601f8e128deb 0x382a383c03f17c1 0xfc213470d807e))) (q (q (w 0x1c4e01f8df4884f 0x39a238ac03f1c41 0xfc4354721807e 0x81e01f82068e8f) (w 0x318a3a4c03f1cb5 0xfc4a1474b807e 0x1dae01f8c5e8ea3 0x191a3b9c03f144d)) (q (w 0xfc75c4647807e 0x1e3601f8dd28f07 0x152a3cbc03f1cad 0xfc415454b807e) (w 0x1f4e01f8e048f8f 0x1ada3ebc03f1be1 0xfc37646b7807e 0x35d429e8bea807f)))) (q (q (q (w 0xd3c55c46ed9956 0x207e1c8855b147a 0x12423e3c09b0f8d 0xf9a414c41516d2) (w 0x1e043bd482b8d42 0xacc0af47819a72 0x20d6123886c9067 0x20e62998dbf0ab5)) (q (w 0x20a63a0840f1051 0x1e7241dc8c707d5 0x1f463e8878718d2 0x20f63b882930f5d) (w 0x20a64148bdd0921 0x15561c9855514e5 0x38ca41fc3211141 0x21164e188438726))) (q (q (w 0xeba426c66514e1 0x4a242ac37f088a 0x1c062485781a2 0x1acc14f486b8006) (w 0x1f5c1c2886d8c36 0xf3c03a867290f7 0x220629e8c1e8ce7 0x282a445c8eb075d)) (q (w 0x32aa447ca810396 0x19bc16045338a66 0x31c03581269123 0xa2415d406b8126) (w 0x67c0d1860502c6 0x7740ed816f02ea 0xf8a44bc66f11a2 0x22c62f7848710fa))))) (q (q (q (q (w 0x4b445ec84f0901 0x230e2388d8a9183 0x1212467c3550a29 0x59c27e48dd91ae) (w 0x23ee0d2849891bf 0xe1414f88eb06d5 0xa6e14d8d5291d7 0x25f40c98bf5059d)) (q (w 0x353a484c4ef099e 0x27a248bc61f0c16 0x10f2499c30b060e 0x23bc1f740fd81fa) (w 0x250e1c8888e927f 0x28a24aac3a901e5 0xb341c98b3d09d6 0x13d45aa495b8592))) (q (q (w 0x25a61d483ee89eb 0x30524b9c22f0bb1 0xd3419b499989ce 0x1a3442781289397) (w 0x17dc2fa87ee93af 0x278e2028dfc93b3 0x28a44538aa9059d 0x357c1c883fd0806)) (q (w 0x278e24889e311fe 0x20324f5c5f10f6d 0x17dc3f5480d8be2 0x27e62fa880693ef) (w 0x295a4fdcc531511 0x2d0c4b282cf1502 0x28162fb87ec93fb 0x2272504c4f31771)))) (q (q (q (w 0x1fc244ec4911102 0x8043d947f18bee 0x28462fa873e941f 0x4aa511c8930d61) (w 0x1e0667088830f02 0x289e6af841513b1 0xb2c425813702bd 0x116c18584a9060e)) (q (w 0x200a517c4170922 0xa9c76d4a318be2 0x14047863d13d6 0x12440f7806502ce) (w 0x2704518804f03c2 0x105422d8417145e 0x146c165884b123e 0xcbc188830713d2))) (q (q (w 0xc3c2ab853d0076 0xee51384910616 0xacc158884f0f01 0x18f428188950dbe) (w 0x1fc44be89f7095a 0x7844f18d910976 0xc3c2ab851b123e 0x289c425804f0922)) (q (w 0x27a450283110596 0x23fc20d83070616 0x206c2de463d8076 0xec47f863d0b9a) (w 0x124418585570a7a 0x17361878a27123e 0x18f647f8a091139 0x23fc2e685cf0b7a)))))) (q (q (q (q (q (w 0x289c18785570076 0x3afc5eb830b0922 0x12441658307144e 0x17364c888948077) (w 0x277428d831104f2 0x309406785d9050e 0xf7c24888d307aa 0xc84167840f140a)) (q (w 0x57a2e7c32d0076 0x27d41bc810f0262 0x173c47f83910952 0x309446983df0bb2) (w 0xec19082cf07aa 0x4cc0af41318922 0x23fc25489f5021e 0x4ce24883df0bb2))) (q (q (w 0x173650289630b99 0x338444187c71109 0x103c59d87cf0b9a 0x4c4168836f0266) (w 0x146c6128287019e 0xf7c4ee83d50bb2 0xec4f188d3059e 0xcb419083110922)) (q (w 0x357c4e189d88263 0x15e2098c3210262 0x219442482ad1822 0x43c29f815f01fa) (w 0x2d5c2c98d911dc6 0x273458c82cf0952 0x116c207843d1826 0x278c6af89d90832)))) (q (q (q (w 0x3f609884910076 0x304c1ea8b6b0791 0xec4f188d312fe 0x43e07e81310922) (w 0xe4422d8a3b0499 0x4c407e810f11fe 0x17c43af40fd8922 0x23cc4fa87351206)) (q (w 0x13c4f180611552 0x124445384a9027e 0x43e47f83910076 0x1d7c48181370f1d) (w 0x17c409f804f0822 0x574025855a8263 0xb3c210853b06be 0x4c43ec404b914e))) (q (q (w 0x28f4087804b0be2 0xddc4e882d113c6 0xec24888a70952 0xb3a025c8ff0722) (w 0xe442078a3d1086 0x32fc4c48dc0821f 0x7d413a84ab112a 0x15ec2bb82870a36)) (q (w 0x28142488d9114a6 0x4ce12a8d308263 0x5ac29e8de50bbd 0x4c425d89090266) (w 0xe2c5db89b71aea 0x25941ea83df0922 0x4ce00a8be68263 0x37f2126c8c707d9))))) (q (q (q (q (w 0x12444f1803b021e 0x2762025ca110096 0x2edc1678d5f081e 0x12c01d84910646) (w 0x43c75a8ab8821f 0x124447f8d5f0722 0x12c07e803b13c6 0xf265d08be886df)) (q (w 0xdbc4e184910076 0x22cc2fa873f0096 0x14fe1b7803b081e 0x122416180950265) (w 0xea446286f9179e 0x140c28d89dc812b 0x1fc425680950db2 0xcec3aa80290aee))) (q (q (w 0xf341ef83d50826 0x12442df88130716 0x27641b785f10622 0x3f444c89e30f9e) (w 0x1fb425b804b13ee 0x25629f85f7021e 0x25455b8be90675 0x14fc4ec8ba1021e)) (q (w 0xec4f1849106de 0x176204ac04b01fa 0xb3c1ef8d750c7a 0x4c45408ba10a76) (w 0xec24888ff13b2 0x1dda098c0950096 0x37c47981590be2 0xa9c419413381aa)))) (q (q (q (w 0xdbe24885d90587 0x27ac1d4813311e1 0x264229fc36f0e6a 0x28c42e6c9eb0266) (w 0x17641438a770a36 0xde4168853f101a 0x357c1c88a790082 0x3f438f82cd0676)) (q (w 0x12c1888411021e 0x1244098840f13c6 0x176413a83df07ba 0xb4429f880d0af6) (w 0x1041c8837914f2 0x43c19d8d5f0e3e 0xf741ea840f0822 0x278c24882cd07be))) (q (q (w 0x4c4025831101fa 0x357c55484908677 0x10841c889f51742 0x12c01d89e31abe) (w 0x14fe19d8131012a 0x1dd22e7c5f50f65 0x354478463d8bea 0x17d43f146d98752)) (q (w 0x27042fa878a8eeb 0x1b64478863d01be 0xec459463d8752 0x173a19dc33b0262) (w 0xb4416187350c7a 0x12ec4fc85b7099a 0x1dd452985d50bb6 0x43c4e18843069e)))))))) (q (q (q (q (q (q (q (w 0x106419d8ba10952 0xc4404a81310a7e 0x278c01d80fd0096 0x169c5ba403b8922) (w 0x12e5448b3705fa 0x2566fe89c31461 0x37f401d89c30e2d 0x17c44e187fc81fb)) (q (w 0x103c0a9410f9bfa 0x27546fe41319bfa 0x4cc13741318262 0x1b7c13a861113d6) (w 0x29e460684ab0a06 0x280c38f83170262 0x146c04a80fd0076 0xf742ec828714ee))) (q (q (w 0x2edc1ef857b03ea 0x37f42078491059a 0x2743d142c387aa 0x27aa19dc5f10ebe) (w 0x23bc1f7813306de 0x29e420883df0d36 0x25407e83170262 0x23d416187410752)) (q (w 0x2edc501871f07fa 0xec1ee82cd07aa 0x4ce6fe840f0922 0x146c14382b10b99) (w 0x29e41ef8ae50bb2 0xcec04a83170262 0x3f40998411179e 0xb0c3a083fd11ea)))) (q (q (q (w 0xf545db8a030e3e 0x103c248803b07ba 0x2ce204ac2cd1bfa 0x3f616789bd061e) (w 0xdc2099c45b164d 0x146c4778ae50882 0x2c8c34f83a90d36 0x23d4099871f062e)) (q (w 0x37f424889bd021e 0x43e518803b0e2e 0x3f2099c46d1789 0x4cc5db810f0976) (w 0x1d0404a803b0922 0x37f44e1803b9bfa 0x11b40988be8812b 0x37f401d8491012a))) (q (q (w 0x158441481528077 0xee5088dfd0076 0xda204ac0670279 0x13c42ae40fd93ae) (w 0xc4406788f8821f 0x2d32098c437184a 0x1c9c58b41338a7a 0xb0e42f873c82a7)) (q (w 0x35643d786f10f25 0xdbe1a68a368677 0x17621adc3a906b5 0xea41f5437191a6) (w 0x1eb4387876e8923 0x14bc1f0453f8076 0x14441a58a728abb 0x241c0e185da8b4f))))) (q (q (q (q (w 0xeba2e6c53d12ea 0x248c24545cf8882 0x1a6e04d83ec8c7b 0x27ca2f3c5e70f95) (w 0x1a841f5469f828e 0x4b41f4836c8db3 0x1eec24243e98d16 0x1c5e02e812c8dbf)) (q (w 0xfbc096836507d5 0x336c6018e8286cb 0x9c05a82568e3f 0x95e22382a2804f) (w 0x8da044c0890229 0x261c245422f845e 0x1dd60ad88a4846f 0xb341658b771589))) (q (q (w 0x21c10d445f88be 0x1e060378602810f 0xa7a3ddc2210c05 0x168464a47c7870a) (w 0x63c36847cf82d2 0x1c7e0ae871e8da3 0x172a3ecc31707dd 0xd341b947f191ba)) (q (w 0x204e44381de901b 0x2832414c9b706e5 0x1b42419c6650e06 0x114430748438376) (w 0x366425444518bd2 0xb5c41584869093 0x6ec112894e9057 0x1ac063818d001a)))) (q (q (q (w 0x3609580c90582 0x6ca035c28f0fe1 0x100c55640c78746 0x10dc656843a8193) (w 0x6ee0a1870e831b 0x1212006c00d0579 0x8dc28442258076 0x1db45308766846f)) (q (w 0x37c3d943a38ec6 0x80424c476d8fc6 0x7660f481d88fe3 0x219669088bf1681) (w 0x144a441c53113f9 0x2ff20e1c5db0386 0x4a40098d73180e 0x69442f83f103be))) (q (q (w 0x213c46887270cca 0x1802442c03b0902 0x4946c0826f0512 0x1204308894d08de) (w 0x14c02c88878076 0x225601d815280b3 0x25944698b7f12f1 0xcb44b74899871e)) (q (w 0x22ce04c87d2913b 0x22fe6db819910e5 0x12a2463c32d1029 0x2e2246ec47102ba) (w 0x2712208c411082e 0xdb2478c5bd0b3e 0x20ec5cc48f380ba 0x26dc6cc483b8152)))))) (q (q (q (q (q (w 0x23e66f5873891eb 0x72e0e58c5703e1 0x7c615f88890c31 0x23143da8cf707d9) (w 0x7a44d7461981d6 0x1e444a3854e9113 0xb5c24848ff8f16 0x233e1a588ce8923)) (q (w 0x312481c1e90f15 0x121a062cb371676 0x7a440549078076 0x258e66087849213) (w 0x1efc3de81e903e1 0x1e420f8c7c50f96 0x25be3dc877910ae 0x1dba42ec8bd10b9))) (q (q (w 0x1fb43fa87bf0faa 0x1f5649387ad0fba 0x22f612a85971ae9 0xf7c48f89d5083d) (w 0x3b024c4cd751416 0xd2c1bc49918006 0x179c3e249af86f6 0x6144f08a508bcf)) (q (w 0xe8c14987e8830b 0x1964477826f066a 0xa4e69686430c3a 0x3a1c2548bd7114d) (w 0x118c5c043a38722 0x247e48f82ce938b 0xdc2364c6c918d9 0x30921b8c2cb0b3e)))) (q (q (q (w 0x3a024e8c2cb0766 0x275e74383df07b6 0x30e41df84cb096d 0x16641dc857a8997) (w 0x277675487fa93b3 0x15da4f0c2cd1679 0x6ac63349e38b26 0x272616689c88357)) (q (w 0x2f123a5c5e90e95 0x17ac5a049eb88c6 0x27e62fa8d5293ef 0x95a4fec4711381) (w 0x17cc3e342578bd2 0x1e362f7878c8f8f 0xca23f2c3590fc9 0xb244134329920a))) (q (q (w 0xa6e2fa829a920b 0x191a224c6850891 0x17bc0a246478be6 0x21962f58864828b) (w 0x193a208c4190821 0x5242134a058006 0x109e2f487728293 0x18322f2c5e50f05)) (q (w 0x17cc43d45e98bea 0x183629d85da8beb 0x28522a5c5f70a95 0x17dc3da47739dca) (w 0x81e1ba82068bef 0xfa0f8c5e703e1 0xec15f403f8be2 0x179e2d6878c86eb))))) (q (q (q (q (w 0x1bb22f6c5ed0e41 0x17cc47545f182d2 0x1ae2f5806a8ddb 0x3222f5c5f30f2d) (w 0xe442aa40c9880a 0x17ce17887728aab 0x81a1edc4a107b5 0x2c1430042078b5a)) (q (w 0x17641ac8c908c03 0x1dce0f186d08e43 0x302a170c4bf05c1 0x26dc45044bf8642) (w 0x1e3617b8bc28f07 0xec23cbc3290011 0x174421d4315862a 0xd3c2ed427984f2))) (q (q (w 0x20545e483768ba3 0xf545db8a0290f7 0x23ae7438b1d0726 0x1d22504c5d30f59) (w 0x183a3a4c9070c46 0x3a5c3d64a1192c6 0x28be2a28a72944f 0x169c2ad8e350aad)) (q (w 0x1f62518ca4f0a62 0xfdc09447d981be 0x85c2bf43f78c86 0x281c52942178786) (w 0x4643fd46439b22 0x20642d84a07827e 0x16c647e87ef0fe6 0x20be3c3882f0f1d)))) (q (q (q (w 0x4a247eca310625 0x26943a34a338c46 0x7345294a359832 0x21b40944a3d9b22) (w 0x2846508878490db 0x1f2a528cd570f09 0x1743e24a61888e 0x166c65d4a658f16)) (q (w 0x20ce419880a94cf 0x6ca530ca610f79 0x25c421f4a7985ae 0x30dc28c4971887a) (w 0xcbc74f4a838a22 0x2a5672487c49527 0x2a663ce80a90f0d 0x2a6e1ee89b717c5))) (q (q (w 0x98254ec3850f65 0x2cda551c597148e 0x2a8c5414aa5864e 0x304449b857a955b) (w 0x53a49bc16b0b36 0xe0c6b54ab1934a 0x2eca559c2a3053e 0x2396172896511ca)) (q (w 0x1836570860d059d 0x2a6a55ac0f719d1 0x11a46684ab789ce 0x32443a04ab988da) (w 0x2b6e29e899a95b3 0xfa2572c28d0ed1 0x376c24e43e98c46 0x2bee0d2870695f3))))))) (q (q (q (q (q (q (w 0x13d257eca951191 0x24fa27ac52f14ee 0xc5c112890707d2 0x7a42a843e980ba) (w 0x27864f089bc927f 0x25ca57fc1470e51 0x1acc15142338466 0x26b402449738c36)) (q (w 0x35414687069603 0x2c0e0028c8a81ab 0x2c160d180550c81 0x140a0ffc0a303fd) (w 0x1cf219fc33f068e 0x1cc425a8347910a 0x221615a872d0562 0x1cb415883470e61))) (q (q (w 0x14dc0e14347856a 0x133c37988748387 0x26940be851b1122 0x39540b58d050e7e) (w 0x1baa379c2b10076 0x2bb458589a502da 0xd344f2819d059e 0x14dc0e188e914d2)) (q (w 0xec1a386f31c96 0xd1e4428af70562 0x1bce027884b1831 0x1cb467081471229) (w 0x69414789569097 0xc9c1a3873d0e8a 0xac4398803b087a 0x6946f0873c868f)))) (q (q (q (w 0x21d61588731033a 0x1d1c39b80cf068d 0xac439888751a8e 0x282a1a3c2b50e5a) (w 0x220a3a3ccab06aa 0x25940874875859a 0x2ddc4b2410f859e 0x221625a8ec29107)) (q (w 0x12248ac4731b69 0x176c231834d1142 0x2a1c02449e58a76 0x26cc128818294d3) (w 0x166c2ec8a69077e 0x2b6c268891902d6 0xb3c5db82eb09d2 0x28c2128c9bb13ca))) (q (q (w 0x198c51349b388a6 0x198a4f2c03b0582 0xab2518c7270cca 0x2bdc51e8d910426) (w 0x1ec425687ae8427 0x2a1e649879e94d3 0xb3a56dc1a510a1 0x3afa499cb771266)) (q (w 0x2c1e41384010646 0xdb24e0cc031381 0x18e40d4436d8d16 0x2b561df8ad48c73) (w 0xc4e2978ad70625 0x267c65581911a61 0x2c5626b8e3695af 0x164c59d89c31bd9))))) (q (q (q (q (w 0x14444e78518962f 0x2c7e38f8728939f 0x303c13f4147828e 0x2c862ae887284ff) (w 0xe5c6178353086d 0x22c2591c30b077e 0x13545ce4b3d888e 0xea406f83ee9683)) (q (w 0x154e31e85529687 0xd0c0df86810635 0xc6e0f08152837f 0x369231ec953105d) (w 0x26940a9468197ca 0x30445ec8b3a905f 0x1c824a9c22d0456 0x26dc1b747218b26))) (q (q (w 0xd541a78a3686df 0x2cec2c9836f0baa 0x254e0028953043a 0x1bcc67089a5068d) (w 0x2a5c25b84c91aea 0xb3412d82b50b7a 0x1fd21a3c3230642 0x1262379c7ad0aea)) (q (w 0x398c3f4879101be 0x1afc3dc4b498aea 0x2d245aac7ab169b 0x26946708b498de6) (w 0xd3c1a385b70aae 0xec51b83210646 0xac44a981f5056a 0xd1e05a825b04a6)))) (q (q (q (w 0xac4670803b1691 0x1266731849896cb 0x12645ff8a911c7d 0x15cc2de8a0909aa) (w 0x2d945b18437019e 0xac44a981f50076 0x33841be80b504a6 0x12664d2825b056a)) (q (w 0x6c42de81650619 0x289428a8af1194a 0xd2c4b283550932 0x94c1588003068e) (w 0xb34164825b016a 0xd1e1918a24861b 0x156c50381e11691 0xe2c51b834f06a2))) (q (q (w 0xec25d8a4d09f2 0x126615881070592 0x126419188cf146d 0x8b411581b10b7a) (w 0x8745c0816702d2 0xc15a8005061a 0x2d4129895303ea 0x2d659d82b104b6)) (q (w 0x2d605a836f1675 0x2d4012801d12bd 0x1fbc36a87f4816b 0x20ba186c7ad045b) (w 0x26c66f44998076 0x1d6a27cc2d107ce 0x15ce3c5876d0d3e 0x27ca417cd7313e5)))))) (q (q (q (q (q (w 0x78c4a9cc071b42 0x53c3ad878b03ca 0x257e240866f0e26 0x1d6c3d989530f15) (w 0x28262738bbe92a7 0x1e443b0882f17f9 0x32417c9f70512 0x1ea43be83f100a2)) (q (w 0x36240866f0e9a 0x14f42dc88f50bbd 0x254c0b5800d105e 0xa1c0f081e503c6) (w 0x9640a6815318da 0x2d439a800b04aa 0x19bc48386230c2e 0x36158803b0902))) (q (q (w 0xde212ac6a107d9 0x305c1be86a109f2 0x4ac027803b0ba6 0x1d343d687a90efa) (w 0x13e605a82b10e6a 0x1d6a2dcca090e7d 0x185e3c587ef0dde 0xbd44d789c31241)) (q (w 0x1b543a246ef9412 0x38fc70b482f8e62 0x10ec067882f0f66 0x270c20983dd0ad6) (w 0xac416783b908be 0x17a430b4413934a 0xe2406780b50ad6 0xc8451b843d06fa)))) (q (q (q (w 0x269439a841306de 0x13b401d86ef15aa 0x60463c84d51412 0x104e5df82b505ea) (w 0xec22fc5530e7d 0x26944f4837d09aa 0x12ec5df82f51412 0xf2a209ca4d0826)) (q (w 0x60400189ef0be6 0xb341cf8a888bd3 0x13b417a80b5083e 0x282420985e9177e) (w 0x24b4352873c873f 0x255c2dc86651cc6 0x28f408d8287057e 0x8340b5808f134a))) (q (q (w 0x12ac277803b04a6 0x104c1588107149a 0x57c09f836f081e 0x28240cd82b51202) (w 0x24bc0278419000a 0x2f9451b83510622 0x60463c839f1386 0x24bc00d8bbf05ea)) (q (w 0x60463c839f17ca 0xad42b5415f85ea 0x13544d2845e8337 0xdf45048bbf0076) (w 0xe7e0f48152857f 0x17a415a80b50ad6 0x117e01d8a090826 0x15cc1d4809b0499))))) (q (q (q (q (w 0x201c3f1878b0eb6 0x57c15a80b508be 0x104c2f482b10e6a 0x2eb44e1424d9412) (w 0x57c25d82bf049a 0x27ca0afc2f5149a 0x9363b087911cb2 0x207c15fc40f14b1)) (q (w 0x29c44af81e11b1a 0x241c311800b051e 0x104e01d84810cde 0xe4420a83c91385) (w 0x2e842e843c99476 0xa1c51b84151386 0x9341e4895f17ca 0x2c48386230826))) (q (q (w 0x106439a815f0076 0x1ea43a4877c849b 0x3a4a126c419049a 0x1064126813f0d02) (w 0x270a126c405056a 0x9340af83c99afe 0x18fa126c4050562 0x7bc40d825309ee)) (q (w 0x26040e58a170036 0xb3c08782e909e2 0x2d415880051762 0xcb425b8925049a) (w 0x29aa087c15f146e 0x340c685bd0552 0x234c2cf888107aa 0x66c158800506e2)))) (q (q (q (w 0x43c165824d016a 0x398c36d88048397 0x2562174c7ff101e 0x23dc27c401b8036) (w 0x5a4311866f0a86 0xba410e84870902 0x66c15880050076 0xcb41888925016a)) (q (w 0x72c126815f146e 0x6c25b8253176a 0x2ea42798185021e 0x57c51b832d0396) (w 0x93405a819b001a 0x26c3e9400d856a 0x6e3f487910ec2 0x107c1668bb70095))) (q (q (w 0x5243d5410f97ae 0xec3a687ad0efa 0xa3c0a64185849a 0xad408781850036) (w 0x1cd405a819b001a 0x9340af803b0562 0x1cc4149872c801b 0x94c08a81f5124e)) (q (w 0x291c2dd8107011e 0x12dc2ab8a530562 0xd3c1a8819b1782 0x5841888321175a) (w 0x271c0278063003a 0x28dc59b840d0812 0xbcc4df8c3f17ee 0x57c002800d0182))))))))) (q (q (q (q (q (q (q (q (w 0xe2c59b400d849a 0x174c39c401b801a 0xdf400d80b50336 0x1264126803b001a) (w 0x66c20680b4801b 0x1252006c24d001a 0x7a4323401b9252 0x2d606089be811f)) (q (w 0x41e1988b8b0a29 0x206040807d1341 0x43e168804f1075 0x2a3433c858b08fd) (w 0x137c39386650576 0x57e39386e90a9e 0x12a20c2cd070a25 0xfe461a419b9b06))) (q (q (w 0x1d1c59b41cb987a 0x9366b784ce843b 0x2c45cf802117ed 0x26bc1674293989e) (w 0x26ac6618ba085d3 0x26dc02482f106e6 0x104e41c81b085e7 0x107e1c58d790646)) (q (w 0x278c2bc83c31329 0x27dc3a2445f8b26 0x117e22f8d9089e7 0xfea174c2f105d1) (w 0x15dc2bd84c900fe 0x301c6d044f78b6e 0x150e1be8d7089f3 0x15ae66d89b11d05)))) (q (q (q (w 0x3a8a2b9cda31b1d 0x261c5cd459f913a 0x176a2dcc48b07e2 0x19e22ddc2a50a7a) (w 0x1ed42e984430706 0x17a6243887d10aa 0xfba0a9c1e502a5 0x1a4c06c849d00e2)) (q (w 0x222c1b445f3890e 0x10fc21d83110882 0x1acc2e784368c2f 0x4a407e861b0622) (w 0x82a07ec617019e 0xe1422845cf84ce 0x18fe0378c748c2f 0xd92323c90d0ab9))) (q (q (w 0x1b421b2c3ab0142 0x191c6db43ab8606 0x30b2377c2870c8f 0x644268474985ce) (w 0xe245d641998332 0x99c2374389937a 0x1ea601d849d029a 0xaba096c0df0259)) (q (w 0xe9c2b647b59bca 0x1b8c2fc867503fa 0x15242968ae30dc2 0xbc00881bd031e) (w 0x33e40ef86eb0602 0x122c420848111a2 0x8dc1a184850dee 0x42c5c94011895a))))) (q (q (q (q (w 0xb2c472410b821a 0x6f61db8048821b 0x306a0fec51b1b2d 0x1d021a1c4b508a6) (w 0xae437543a798f2 0x111446d43b78e0e 0x1c843a044458886 0x145e28b8740890b)) (q (w 0x80447081d104d9 0x19d661c87408a5b 0x1efa371c93b0e81 0x1e82390c77f10da) (w 0xa7a403c75b013a 0x116c4fd45ef8bde 0x11ac4ea8da4901f 0x206e4ef852688d7))) (q (q (w 0x207e22d83a311d5 0x20e610181f912a1 0x222e02783791831 0x10ea472c0d31135) (w 0xe4442448eb88b6 0x24061c8837691ef 0x1d022bfc57f0e81 0x253413645418a82)) (q (w 0x12ac2b2857e921b 0x2c3c3a045658742 0x249618384d09243 0x4b243cc8790e81) (w 0x124529412d80ba 0x24962768924925b 0x1d02243ca33090d 0x11b4407492f9606)))) (q (q (q (w 0x3cc3888aba901f 0x24ee01d87270cba 0x254e01d84df0ea1 0x2e5c15dc03b0575) (w 0x17424349578cf2 0x1c343d344878076 0x256624387cb0f7a 0x154a4afc03b1345)) (q (w 0x2bfc39645538076 0x265668488009303 0xec1d485830c25 0x37418c83ee9347) (w 0xd9606c83649357 0x39da16cc2d906d1 0x39722cecaef0b3a 0x1d024d7c32f1656))) (q (q (w 0x12d455148e991d2 0xefe1df8740938f 0x1d02106c20d0e81 0x165c3a042118422) (w 0x166e2cd87408b2f 0x1d022bcc5790e81 0x15ec3a045778aee 0x15f62be87408af7)) (q (w 0x16a225ac4b50e81 0x218c3a045a98ac2 0x12ee2b084ba90c7 0x1d022b8c5710e81) (w 0xec160456f8ade 0x86e2b0821a8583 0xa8a14fc03b053d 0x164c3a042a38076)))))) (q (q (q (q (q (w 0x16662cc87408b27 0x16d22d9c03b0b65 0xec2d745b58076 0xee61dc87408b5f) (w 0x1d021dec3bd0e81 0xf0c3a043c5878a 0x154601d85508787 0x172a2e2c03b0b89)) (q (w 0xec2a745cb8076 0x171e01d85c68a9f 0xf8a1d7c03b075d 0xec2e443e38076) (w 0x16562ca87408b93 0xaf210ac2150e81 0xec1f842bd8076 0x10a601d842887e3))) (q (q (w 0x1d0235dc5610d75 0x158425c49ad935a 0x260e2b089828973 0x1d0246ac03b11a9) (w 0x16ac3a049df93ce 0x11be01d846e8b57 0x11e24f3ca530e81 0x29743a044798076)) (q (w 0x27ee53b874093e7 0x1d02373c03b0dcd 0x2bbc3a049c99392 0x285e57987409413) (w 0x1c9a412c8250e81 0xec23f47278076 0x120601d848088ff 0x122a075c03b01d5)))) (q (q (q (w 0x29043a0448b8076 0x13602687409467 0x1d0224ec03b0939 0x15845934a3b95e2) (w 0x294e5af87409483 0x1d0252cc5611631 0x3fc3a04a5d952e 0x29ae2b08b1a81ff)) (q (w 0x2f12392c03b0e49 0x2fbc3a04a778ac2 0x2a5e60687409523 0x301a551cc0f0e81) (w 0x3c43a04abb8076 0x1b601d806c81e3 0x1d02571cc3b0e81 0xec2e9426184c2))) (q (q (w 0x28ae51587408ba7 0x1d024c2c9850e81 0x15842194aef9836 0x17fe01d85fe8867) (w 0x1d02309c03b0c25 0x26a43a048e791ce 0x292652487409353 0x1692307c03b0c1d)) (q (w 0x34cc3a045a58ac2 0x2bce61a874095e3 0x1d0257fcd230e81 0xec32e4b0396ae) (w 0x2c3e6a687408cbb 0x1d0258ccd4b0e81 0xec3544b1b9aa2 0x53e01d814e8d53))))) (q (q (q (q (w 0x1d02593cd910e81 0x2bdc3a04b499b8a 0x291e523874095ef 0x1d025abcd7d0e81) (w 0x15845bc4b5f9b5a 0x2d965f9874096c7 0x1baa36dc03b0db5 0xec70646eb8076)) (q (w 0x1bc601d86f096cf 0x1c125b5c03b18b5 0xec38347058076 0x1a7601d869c8e0f) (w 0x5225b6c03b1aed 0xec38a41498076 0x81e2b082068e2b 0x1d025bcce770e81))) (q (q (w 0xec3a84b7f9cfe 0x1dae01d876a8ea3 0x1d02224c5610891 0x3ab43a04b819dd2) (w 0x22d645a8740970f 0x3ac231dc03b0c75 0xec3e94b898ac2 0x1ade01d86b68fa7)) (q (w 0x27aa3f2c5610fc9 0x15846de49eb8ac2 0xf2e2b083ca9717 0x3a721dac3b50e81) (w 0x15847674b938ac2 0xf6e2b083da972b 0x1d0205ec5610179 0x1243a04b979d86)))) (q (q (q (w 0x190601d86408093 0x1d02555caab0e81 0xec0794b9b9d16 0x191601d864481e7) (w 0x21522f8c5610be1 0xec44848558076 0x255601d89549123 0xcea44bc03b112d)) (q (w 0x37dc3a0433b8076 0x278e4f18740973b 0x6ea5b4cb690e81 0xec3f841bb8076) (w 0x22ce01d88b28fe3 0x1d02387c03b0e1d 0xec4154b9f98f6 0x22ee01d88ba9057))) (q (q (w 0x37fa11bc03b046d 0xec30c4ba38076 0x230601d88c08c33 0x23fa45ec8bd0e81) (w 0x15844e248ff8076 0x2e962b08bc0938b 0x1d024ebc56113ad 0x158420844cb8996)) (q (w 0x1b7e01d86de8823 0x1d024ecc9d90e81 0x15844b84ba7974e 0x21b601d886c92e3) (w 0x2be251eca3d0e81 0x13d43a04af98076 0x2c06580874089eb 0x1d02533ca670e81))))))) (q (q (q (q (q (q (w 0xec55846438c86 0x35601d80d49563 0x23ea0a6c03b0299 0xec42e48fb8076) (w 0x2ace01d8ab290bb 0x1d02508c03b1421 0x24dc3a04217842e 0x25ce01d8972926f)) (q (w 0x2c12556caad0e81 0xbcc3a04b058076 0x946128874085e7 0x1d0218dc03b0635) (w 0x24543a0445f88be 0x54e01d8152922b 0x1d025d7ccc30e81 0xec57d4b17962e))) (q (q (w 0x2216442874095f7 0xe7a13fc27f0e81 0xec2f4439f8076 0x72e0e587408bd3) (w 0x273a31ec03b0c79 0x2c8c3a049cf8076 0x24fe01d893e9647 0x13e20afc03b02bd)) (q (w 0x158404344f98076 0x15866478740810f 0x28c2488c9110e81 0x84c3a04a318076) (w 0x13de27b87408427 0x1d022dcc03b0b71 0xec07e4ad595aa 0x17ce01d85f281fb)))) (q (q (q (w 0x1d02438c03b10e1 0xec00844d389a6 0x6f60de87408023 0xeda1a1c3430e81) (w 0xec39043b78076 0x1c8649687408077 0x1d022cec59d0e81 0x160c2d74741938e)) (q (w 0x271e6ee85f6925b 0x168a330c0430cc1 0x168e2ed85d90a76 0x2ed624584ad1ad9) (w 0x33e25dcc8d70b95 0x13c4a24bbd89ae 0x1eb42f587a6928b 0x8042374bc18f66))) (q (q (w 0x2f1e10088fa978b 0x15ec5e4c58108fd 0x2f46236841c979b 0xb34193846314b1) (w 0x10dc1ea8a5897ab 0x5640768ce897b3 0x2f3c46280ea97c3 0x2f96041857a97c7)) (q (w 0x2e6a5f3c1c7055d 0xd542ed4beb864e 0x237615388dd17db 0x183a5f7c3271a29) (w 0x71c6c245c18b82 0x14f45f8ca3d15b2 0x1ce414a814497e7 0x71c2eb85810e86))))) (q (q (q (q (w 0x119c220853d15da 0xaf20a2c8d308b6 0xa1c0a64aed8cde 0x22044ea829517eb) (w 0x5142ed8133009a 0x13629e8bf10a7a 0x1ce4307837d18ad 0x14f4220845b11a6)) (q (w 0x516233845b052a 0x15640a285b716b5 0x14f40a285db038e 0x54440f87ac828b) (w 0x22063b3814d027e 0x1954337852d0575 0x169414384810c22 0xa1c440804d028a))) (q (q (w 0x5142d282ab054a 0x71c2d2404d809a 0x2f44167830f0abe 0x2d6c29e89b707ba) (w 0xa520a2c1691306 0x13c37842a58556 0x14f45e485d687bb 0x11b4167455f8e86)) (q (w 0x27ec4ea855a9103 0xaac0e382950a7a 0xa920a2c1450abe 0x155a0e3c13f1036) (w 0x16644b284fb061e 0x176c2eb804905e6 0x5140e3853d0b4a 0x5443d6404d809a)))) (q (q (q (w 0x23b45ef41458ece 0x4ca0e3c13f1b1e 0x13414a88cd1b0e 0x34c2026c04d038e) (w 0x183c39c41c782ca 0x1edc56d87fc854b 0x353c470877c861f 0x5341438dc28abf)) (q (w 0x136026853d0636 0x16962d788230579 0x1c8c40dc1e1029d 0x23b635983ae9047) (w 0x34e0a180d3090d 0x14b2183c3071891 0x11c44664b5b8572 0x105c4404bc9815a))) (q (q (w 0x105e14a84691792 0x11a63f581510ee1 0x153a440c8eb13b9 0x27e40f4866b1246) (w 0x2e5c03f8b188cd7 0x2c0a03fcae30cea 0x184a4eec52f1626 0x14921d2c3a507a6)) (q (w 0xc0c1d84ae38752 0x176c3e78b60972f 0x2f4663e856c96c3 0x201a513ca271781) (w 0x2fc623788cd073e 0x241a241c3a90905 0x19bc15d46d98db2 0x112c1ad4bfb8902)))))) (q (q (q (q (q (w 0x25542e186de86b7 0x112e10083a90e2a 0x1b7e15e887f0545 0x3afa5ffc4410bbd) (w 0x1542086c10d064a 0xe7c3d9432586fa 0x3ac46283ec980b 0xfd41d080910e6a)) (q (w 0x301e22e819a87eb 0x183a605c3a10db1 0x10c463f4c0d9bba 0x303e1be85d28863) (w 0x1cb260acd2b0dd5 0x26ca460cc191182 0x300c58e49b3966a 0x90a601c2cd0592))) (q (q (w 0xb641b54c17813a 0x306e1f982fc85b3 0x1bba5d5cbab166d 0xb04377c2bd03c2) (w 0x12d459a827e983b 0x2dde5bb8ebe983f 0x309625a845304fd 0x2dde19682f116ed)) (q (w 0x167a614c6c701d5 0x25ac21e4c2d896a 0x307c1a14c318666 0x25d44a48db68687) (w 0x252625a8a1d1692 0x2cda5a4c1691999 0x3a32619c593165e 0x1c7c1cc4c35851a)))) (q (q (q (w 0x276c45288dd0952 0x2d442ad48a588e2 0x293c1c98ccb11bb 0x2a8c5d782cf1522) (w 0xe9c25a8825032a 0x30de2db82608727 0xe4e41284b50726 0x2e9a61cc3a70302)) (q (w 0x293c13f43bd877a 0xb245154c3b896a 0x2bdc5198ccb09fa 0x28ec541820d148e) (w 0x65425a8c3b008e 0x2bde1c983a7104a 0x15e25e1c4b51785 0x30fe25a824b0b6e))) (q (q (w 0x92c4a48b491351 0x12d461f8bc30aaa 0x2bdc1c98825074e 0x28cc10a80088497) (w 0x273415a864e8aab 0x92c5b28a4f066e 0x30e41c98af70aaa 0xcc4524424b896a)) (q (w 0x33fc27e80250012 0x9625a854502ca 0x331a1c9c53504fd 0x29cc16484fd87e6) (w 0x12d4125839313f6 0x2bde1738b7a8aab 0x15542ed827b0afd 0x28ec0238af71242))))) (q (q (q (q (w 0x92c25a839313f6 0x16dc524427b9876 0x13f42bb8a09080a 0xe4e13d824b096a) (w 0x12d457b8a730592 0x12d454b8a3b0496 0x59c1068b2c8aab 0x5f410c4577896a)) (q (w 0x12d45cf85771506 0xe4e55183928aef 0x2cb45ab82b11441 0x320c52e81911612) (w 0x2c2c18482eb1456 0x9ec12584b50592 0x30ec2aa81c50a1a 0x20ec39741c59546))) (q (q (w 0x4dc09f827b8e5a 0xb441a382b10952 0xb3c1aa8b8d06b2 0x13c25a82f10e6a) (w 0x92c0e2839310f6 0x2a8c61d85550a1a 0xe84431857e826f 0xbd45c68137068e)) (q (w 0x714167839306aa 0x12d412585551546 0x14c06e8128826f 0x7160248c3281bb) (w 0x92e1ef84730bb9 0x2afc196848d1ae1 0x78c0f286088727 0xf061e08c4a87bf)))) (q (q (q (w 0x40e21e8c130205 0x26d21ebc3d708ed 0x19546a744739282 0x123654b8b9c88ef) (w 0x14361cf8bf10f41 0xb4417886e70e69 0x177625a89a88aab 0x1b9e25a868504fd)) (q (w 0x237241dc7510fe5 0x293c54885310b4e 0x5fc1df8c37096a 0x20941d383fb0302) (w 0x2ebc551827f1cd6 0x5fe25a82f70fb6 0x341416485cd1989 0x1c8400482171702))) (q (q (w 0x14d451d83230656 0x5fc25a86e704fe 0xf0c54b8a088647 0x237c2bb432b896a) (w 0x59c71e45778432 0xb241a785771352 0x5fc19584b504fe 0x14c4004834f1cce)) (q (w 0x5fc195827f096a 0x30644e7876c8aef 0x281c47c89a5146a 0x1cb425a8137055e) (w 0xfde42c83f68b4f 0x25840f8805d03be 0x274c11c8a070cc2 0x33fc2bc816d0b02)))))))) (q (q (q (q (q (q (q (w 0x1cb42d38167041a 0x2c042988577056a 0x28ec1aa8b8d0072 0x10c02381ad035e) (w 0xb340bf832b0012 0x12d413f8a4f033a 0x291c0b54039826e 0x2bca021c4b5148a)) (q (w 0x6bc0218c3d07e6 0x293c0bf8007035a 0xc8c01c84b504fe 0x60c0b28a2c8087) (w 0x13dc2bf8b9f0422 0x241e182171702 0x293c0bf80390086 0xe619184b504fe))) (q (q (w 0x2bfc58c88e30ce9 0x5fc13f8a4f0072 0xe7c3e24039896a 0x16c02a85f88087) (w 0x121c0188d8080b7 0x60c159878a8307 0x16c0ef82650f66 0x19c4037822117fa)) (q (w 0x55c4048243047e 0x182c021839f0f42 0x53424588ab01d6 0x6b64d286708307) (w 0x7c639a80910c29 0x8362f481530c11 0x120444a81d508ed 0x16ba108c0a907e2)))) (q (q (q (w 0xc2c1cb423989b6 0xc4e1898ad28647 0xcae2ce859b16f1 0xe0c06e8d810889) (w 0x241c2e985f70c46 0xc4e18988fc872f 0x338223bc2f7074d 0x8423b44db880e)) (q (w 0x1d44404402182fe 0xd4c669417f880a 0x24bc25b8933108e 0x214041807d0cea) (w 0x21636984e280fb 0x43e67d810f13d1 0x22ac41b8dd10dd5 0x224c61a44778916))) (q (q (w 0x2d6c44b44f79426 0x15de09f813d009e 0x8322cdc0b90071 0x5dc60b420d9576) (w 0x66e6b0819a8b3b 0x66a2d3c28f1015 0x11b4254419b82ba 0x6e468645af937a)) (q (w 0x195412141b9862e 0x1e840ab85cd8902 0x198630d81288bd3 0x1daa235c46b1b1d) (w 0xb440d9476b823e 0x1cd41d0832f06f6 0xefc07588c5007a 0x3ac46281b28edb))))) (q (q (q (q (w 0xb441d089ad0e6a 0xcbc21f83b91d7e 0x211e13481da8fb7 0x2344094885986ea) (w 0x241c24086230cde 0x38422e8ce09127 0x23743ed849891bb 0x1f6e15a832f087a)) (q (w 0xdda46ec2e71409 0xf43b6818d136e 0xac415a87db01ea 0x26ba3b6c32f000e) (w 0x5c00987351816 0x18146278b0b0e56 0x1cb4604816d01a2 0x13c030885f106e))) (q (q (w 0x45c24088d10052 0x2bec0fd8205019e 0x1d1439e828f0d52 0x1cc4197876d0976) (w 0x4341ea8c2a802f 0x2f400b402985e2 0x25c200bc76d0052 0xcbc00383e51322)) (q (w 0x51c070410d8eda 0x208c239411799c2 0x244549843d12c2 0x188c39681170256) (w 0x13c01e8061120e 0x5c08687351766 0xa7c29f412b865e 0x241c240887d0cde)))) (q (q (q (w 0x25941d989af052a 0x2ecc480837706fa 0xcbc00b810d0e6a 0x1caa00bc2b10256) (w 0x1ce43a287310a02 0x384480837d0a36 0x3d401e8a190d76 0x12e401480bd12e2)) (q (w 0x1c00b889d056a 0x5e558876d065e 0x258400b82b501c1 0xa60688706802f) (w 0xb9405ec30b06e5 0x1c4b8832f1526 0x43607a876d065e 0x5a095c04f1025))) (q (q (w 0x2f200bc2b1021a 0x10f44e888d31296 0x1db4197800712e2 0xc2c1bc410d802e) (w 0x2ac20a3c8d305ca 0x25941f082e5850e 0x38450c881510f6 0xcbc0a384370766)) (q (w 0xf407a8017056a 0xcbc3b68bd9021a 0x51c40a88d2828f 0x5c197810d007a) (w 0x1e4414d8762802f 0x51e00182fc821b 0x1fec549830b1409 0x51e0a386c500c2)))))) (q (q (q (q (q (w 0x1b140308c071301 0x1840708147027e 0x228c46e41478d8a 0x184197843d1362) (w 0xb9c05e429b8d8a 0x51c14d87fb1526 0x2f63628061065e 0x51e362806119c1)) (q (w 0x117422c89f51d25 0x10e424984a88537 0x4fc05e81470536 0x2f63628061065e) (w 0x1cb439a8ddb07e1 0x18405e804f002e 0x26c445189b90d8a 0xa920a3c32f0c6a))) (q (q (w 0x10f4220837306fa 0x306c05e8147065e 0xcbc001843d0f06 0x2344695812a828f) (w 0x268421c87830902 0x5c19781470d56 0xb4413d412b8d8a 0x1b14030804f1052)) (q (w 0x4ac00b8735017a 0xcbc21f843d0742 0x2f605483f080c3 0x2e641be861b11d9) (w 0x26dc5cd410f821e 0x22746698c770972 0x4ae030803d065e 0x1e143b184510f21)))) (q (q (q (w 0x34ac2ff873a828f 0x17ec168807f0e7a 0x5c197800306f6 0x12dc0308101007a) (w 0x2f1c39841018256 0x912095c72f0e7a 0x3d4070427b8406 0x1cb214dc06101f6)) (q (w 0x2be2152c06101f6 0x4043848735019e 0x5c030803d065e 0x2200bc2a50536) (w 0xf9a01ec0171d32 0x146c2a8406186c6 0xe0c11388428203 0x11fc3a88b11112a))) (q (q (w 0x10ea14dc14b0ba6 0x30a467c42a5877e 0x14c4083841e865f 0x158c12a41078716) (w 0x27423f846f120e 0x16cc2b1824084ab 0xd8e4db8bac8483 0x1cda0adc15b0ad5)) (q (w 0x13cc39843738e1a 0x9b4018826e87c3 0xdd66c98374883f 0x1df221cc4b515e5) (w 0x52c3c844518296 0x124e223869c88e7 0x2ed2280c38501f9 0xdb448340118022))))) (q (q (q (q (w 0x283c3d0436d85ae 0x139c2f88b708a7f 0xaa457085a28aa3 0x15ae220803e8ac7) (w 0xdfc1b483410c1d 0x25321bfc9070d16 0x9bc383819f0346 0x1cc40d1c4810c22)) (q (w 0x17c625a8b2c8b47 0x1baa31ac0910485 0x10bc3a2469d92ee 0x1b165958bea8d57) (w 0x19e0338ad50091 0xf8a383c3c317c9 0x32a417147099bba 0x2fec1808227036e))) (q (q (w 0x76c0b7875108fe 0x1a2c468836b03ba 0x2c37889070902 0xae42d142e3809e) (w 0x14c419d45a383ca 0xdf447c84d10aae 0x168c3a882e309aa 0x7c00e804f0016)) (q (w 0x1cbc399848111a2 0x135472842e38e86 0x76c5fd875104d2 0x7c00e804f0de2) (w 0x21a200fc48111a2 0x7844d2875109aa 0x1d0c1f282e3003e 0xacc41384070e5e)))) (q (q (q (w 0x7e031840d056a 0x2fea134cba507f5 0x29dc2ec89a5050e 0x10bc2c0874515c2) (w 0x1034413874308fe 0x862171c295120a 0x1d0a045c8350116 0x10341f2c58108fe)) (q (w 0x308407945578af6 0x13f42ab40f38e6e 0x1409f80190116 0x664828401052a) (w 0x2cbc045c5ed0e7d 0x160416780f30e76 0x1baa079c74308fe 0x1cf40b685a31a4e))) (q (q (w 0x1354079803909a2 0x124397800b0ea2 0x10343a183fb0742 0x3b417184010032) (w 0x33c15982b5052a 0x7c5fb8905027a 0x66203813f017e 0x12a43a183db0d55)) (q (w 0x4f421988cd080a 0x1d443a1401f827e 0x2334268840509aa 0xfec00c801f003a) (w 0x1cc200fc0bf05ee 0x15bc53e8bfb1aca 0x33944d2878d06aa 0x101420189bd0a4e))))))) (q (q (q (q (q (q (w 0xacc0028105027e 0x4ec5fb80490006 0x7c17b83fb077e 0x3ce00c88cd017e) (w 0x26941be855302fd 0x134429384a909aa 0x740318067119a 0x4fc00f80f3027a)) (q (w 0xbdc00c80bf0006 0x26f422c8b8a803b 0x67446784a8803f 0x7c29389a503b6) (w 0x13c09f848111a2 0xcea00fc8cd137a 0x2694159804f056a 0x234420189b10a4e))) (q (q (w 0x233409f801f0902 0x7e5c5801d0032 0x33c15982b50255 0x4fc05f801f027a) (w 0x33f417689c080cf 0x1400180ed04d2 0x6446680ad017e 0x19c5128bf7027a)) (q (w 0xacc00e84b90006 0xe09f80bf003e 0xaec11f82650e61 0x34ac0ee401f83ae) (w 0x19943978c15003e 0x120432a88d10e4e 0x2694159801d056a 0x2fc1da81bd0a4e)))) (q (q (q (w 0x4fc00c88cd0006 0x12a41b78048803f 0x644668003137a 0x16aa033c13f003e) (w 0x2dfc20283fd096e 0x7c2d78067077e 0x6400e8003119a 0x3aac3f54003827e)) (q (w 0x7622887ac8033 0xc4c0800309b5 0x7e26d89808007 0x22033c4730fe9) (w 0x3e41e040bf8006 0xc45c40b98172 0x2e605c80be81e7 0x3cc67484070159))) (q (q (w 0x2e400f40bf827e 0x1042058b828173 0x233409f80b3027a 0xa5400f80bf0172) (w 0x7c45c801f017e 0x39c04440b98006 0x195430885768113 0xb3a079c481017f)) (q (w 0x3a449c410593da 0x12ec1b188268257 0x285405882f10786 0xc11d86f10e76) (w 0x1c8c48f413b919a 0x13c09d81e1134a 0x24073813d0802 0x4fc09582b50e5e))))) (q (q (q (q (w 0x4ee46680b30006 0xc09f80e70129 0x233405980030012 0x39e2178742812b) (w 0xdac1ac88f91502 0x2b84345874507ae 0xb44175890715ba 0x4f40278b9304d2)) (q (w 0x1ccc04a800701d2 0xc09f813b0092 0x2fea09dc8cd0166 0x734157853b134a) (w 0x45408c8235050e 0x2334059813d006e 0x25407480b90276 0x2cba0bfc295027e))) (q (q (w 0xd7c1cd8c3307ca 0x4f401b804102fe 0x2334059813f01d2 0x2e414a813b012a) (w 0x1034384883a837b 0x135446687270d66 0x46411a8be70ab2 0xd7c1cd837d022a)) (q (w 0x4f401b804102fe 0x2334059813f01d2 0x2e414a813b012a 0x6f42068982839b) (w 0xd7c1cd81cd165e 0x46411a804102fe 0x2cc09e8037022a 0x3a405c813b119a)))) (q (q (q (w 0x209c14a813f012a 0x156c4d24037919a 0xf741bb404183c2 0xd5c450873b0082) (w 0x24044835106ba 0x4ac15a872f104e 0x2334059813b006e 0x2e4001813f052a)) (q (w 0xa3c46187448007 0x199415d8731050e 0x2b460189a50e4e 0x26f4001813f080e) (w 0x34fc38a40038006 0xc2038980806f 0x382001c00319c2 0x24ba020c9810336))) (q (q (w 0x86c1424089815e 0xc159801e812b 0x1c9c332820c8007 0x2be29a89e6803f) (w 0x1bac42c802b02e1 0x120446887270cca 0x2e605b89be8167 0x1bf42c7822308dd)) (q (w 0x36424e40e98cee 0xc4019823681b3 0x46602d8bfc822b 0x1592095c82b0fbd) (w 0x5dc6f1824503ea 0x5c65e787e68277 0x2a820bfc56b0bed 0xa3c5e941bd86fa)))))) (q (q (q (q (q (w 0x836233876e839b 0x5aa10dc4b50625 0x1a84030423594ce 0x1862e9890707e2) (w 0x9a668f896711a9 0x182c462824107d9 0xee45d342419042 0x1eac24987b8855f)) (q (w 0x2b8c33d84448577 0x174c350848905fe 0x282a171c9070bee 0x17da175c37d03c2) (w 0xb1c24d42ed8882 0x1a2424f844d0706 0x122c2fb85d3118a 0xaec3d642c781d6))) (q (q (w 0x4a4019836c8577 0xe0c53c8e3100a6 0x213c4628689093e 0x122c2fb85d3014e) (w 0xb5c415848101d6 0x8041d487aa85ef 0xd46067886c8677 0x5c6462824102e1)) (q (w 0xbde2f582f70ff1 0xd663e085eb0ff1 0x1fa43d2881d0f71 0x42e085835a86bb) (w 0x2c0a17cc2c905f1 0xd6e20d8b3b0a6a 0x173a1afc9171731 0xa242d243638442)))) (q (q (q (w 0x19e45fe84e30b0a 0x4c30385f90da6 0x54479436b83ca 0x161c3418605063e) (w 0x373a18fc1df04d6 0x45a1b7c9070c46 0xdbe1b78383823e 0x26321cdc0df090d)) (q (w 0xed63d18811051e 0x21721b7c36f0e6d 0xf0608f87a71832 0x25a21e1c7270cc9) (w 0x1cd44aa80a11bf6 0x13c02880570c2a 0x1f4c42e86930122 0x13fc39880df120e))) (q (q (w 0x22521e0c36f0782 0x7ec1ebcdb11812 0x21743088a55040a 0xdbc3d387c30902) (w 0x1cd41718738840b 0x2174048804f0c2a 0xdbc39884bd0fa6 0x2402171c3c1040a)) (q (w 0x23bc02789690622 0x39b439a822510ba 0x814171873101be 0x81608f83c10976) (w 0x1f2a171c87d16cd 0x10bc3dc43c193ee 0xdbc39943db8f6e 0xf76386874486df))))) (w 0x8d21f2cb070ec1 0xa1c17142358266 0xdf44dd803b053e 0x3b8f7e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,1761313),(6,136903090692231),(8,37480943641132247355310118),(11,14698537099),(12,1035951070201561121),(13,8707921659766699933834),(14,1008908581716049953),(15,3579078221300412809248),(16,1058472920454586482),(17,13826056343),(18,23021416407076794149391889443272594995096633622642),(19,6752269527285920596103),(20,270248416054075421),(27,65892287042749350055206967),(28,1058472920454709362),(29,5132004290035447312656178134384666),(30,1058466873409659014),(31,139102985855008),(32,123708950954017),(33,131955220398112),(36,995415378846400626),(37,75264266383184937218597068),(38,139104395567159),(44,23878461900911795373334543),(45,213860313350159),(47,2877827193384122531846),(48,3579060206900091281430),(51,1135030262003892257),(53,68726725247035),(54,2332739578539458082276755456507936),(60,544757697290793403921059741836),(62,69521315270104604231188594),(63,8338914727845095194738),(64,1058466322848080019),(66,15053047625036465766440),(67,950359589014364275),(68,8486470661086244921458),(69,16107118695),(71,508963939007725600),(74,465521978768795551508016021619),(86,10470228001),(87,9335174026811630264434),(88,8523413693780991590534),(89,2089234281818564469141735863443474),(90,968389382498607239),(92,968389382498361479),(94,391843406298734606),(95,8782677069862844640828310251905042),(97,83566574952471),(98,9187397369902893514886),(99,846778493143672122828983975942),(100,1139539913442287831),(102,1117021362931564587),(105,50033080918045),(106,50031738830877),(108,409845160357314579),(110,10551947481160811274251),(112,10604478497),(113,17530531315172179787726854),(114,27202970889757340920266758),(115,16644022387),(116,307044495029234029039093997590),(117,420),(119,8121098272),(120,990912325082046578),(121,393711481671347259150445060114),(126,542281209391555010140188172302),(127,986399381619105906),(128,1657454962584191024),(129,66499000662538279307149450),(130,968390482211733654),(131,1085496716705767610),(132,1117015863494377505),(133,7708172341678216737237175869120541),(134,96723363439837994205577246),(135,2620635682577669083426277507141292302430101518),(138,58830448975883),(139,132501754617887),(140,355812961153073167),(147,1288047087694594070),(148,1288047087694594062),(149,8486484108109022879766),(150,10551947481162623213590),(151,129204025663563),(152,42041298039091981039655947453574930446),(153,1139543211641249949),(154,2914833282518483197974),(155,1058472921126355058),(157,886458763679773548575596142614),(160,76473708761182573486997692),(162,1008908581581832225),(163,76170591488721168286089246),(164,436899197472727065),(166,491552),(167,4026925088),(169,335904),(171,1080990366620844071),(173,1085491219952558233),(175,37783396483989136042491944),(177,222104838832168),(184,127248593081348227099713558),(185,13208413748962376736809),(191,139096341880864),(193,9150666050928169631776),(194,9298240006267967348906),(197,891425031574052344718489616454),(198,66499000698567076326113426),(204,127006882013353),(205,123708950945945),(209,2213875031462415384582),(213,1085496717980688557),(214,16107118624),(217,188022327492678),(220,7383693401798483610300884095459404),(221,175925820121117),(222,1085497260689203232),(223,269898132273184108093777444874),(225,1139539913509404845),(226,76473745654661374050680946),(227,9187564043226314096813),(229,4685796232327918672635962653196402),(230,563016481592795168),(231,138554573168781),(236,166033839439910),(243,1080987066341130273),(248,1040445322906222615),(249,9335151511563212128465),(254,1630433372470599739),(255,11437373171306787553299),(258,596756922445254186232298340383),(259,1135039062928728179),(260,92487031332919954129707026),(261,34456525915544701768908806),(262,9335061429124296605724),(263,102816485367922),(264,47832447057951),(265,76473745587108477003858034),(266,100617327632498),(267,1017931725836279922),(269,76473450479741743960539250),(270,1121528813870309552),(274,416),(278,9298240000211928178720),(279,136904768463029),(281,139102986379445),(282,9335137989764784038002),(283,58830449360938),(284,1693419988130259017),(288,15532703508846111809558),(293,1139540462392541341),(294,1044962122311057585),(296,76473450461718548955234418),(298,544998782669348889),(299,1585335794821455904),(304,9187577556224219463794),(308,4868347819559981494851483379941398),(316,9335156003616356540603),(317,11437499269896189689875),(319,129208120082546),(329,8523413693780991590568),(330,15033663521),(333,4464616525077580210207),(334,37478951172067865624117276),(337,193520556802080),(338,990912328974418034),(343,1121520566727778418),(349,5111721883151140672952361902407702),(350,21475328032),(351,75264303276676933331050696),(352,21475229728),(353,1360215734286155790),(355,309519467786277807756434522144),(364,826971452515142071626267508750),(368,98531328466168114862940166),(370,16107675680),(372,8523364152535823220878),(373,1121528813869211697),(374,14831853600),(377,1040453024588947570),(379,594280736334798407080234713119),(380,963883583713894534),(381,1058460275534192779),(382,126458200121478),(386,1085494518957547689),(387,15503794342),(390,9298240000217968279584),(391,747790745615525802462866235440),(393,9335137998015014060238),(394,2515283738132060302267488045432860),(397,1450016),(398,32039412254177976394006534),(399,83687098738811363015664052199228405635179052947464694629189609573472654180362),(401,123159329751244),(402,1657439569421631536),(404,1053963273782313099),(405,9150643533480057020530),(407,517972787999858726),(410,1558296054712582170),(412,1053957225595887754),(413,65893319875754501448589363),(415,1630361895557537869),(417,8892389116448727548018),(419,8670987641972487307402),(424,5718927555996428787726),(428,8855473096551423549472),(429,9335174026811562729586),(430,5801393134317497750423480742182943),(431,3209981187697836023822),(433,4206132396422405898246),(434,856757880895007686586643243027),(435,6937411062853300212681509058510927),(436,1504246261309063182),(437,11053888577627318408914105236836758158944948600842),(438,463918595677175822),(439,1085487370789666847),(440,1139547609620979900),(441,981853442203189279),(442,34758831188952051725107226),(447,436892599731879950),(448,13577366650333038239821),(449,16173506591),(452,1058469621920293062),(457,76171182131347190535807111),(458,8855419053355559501905),(459,29319808788890781904789527),(461,409871000759697439),(462,123159598211278),(463,925728),(465,1139543211977072800),(466,517967839459205205),(467,1058472919313989746),(469,33853797224876791600390188),(471,1585320401323032608),(472,37480131907821365445066780),(474,777502516148259315945191202842),(475,265735470309449754),(476,120410819158130),(478,1121520566324584562),(479,120410953375858),(480,11807051227535143034912),(481,321),(482,120410684416114),(484,9187514500331408638159),(485,8043748803866770071667),(491,234204774889832463),(493,1135043458022400058),(494,1134957137836113951),(495,27447951409),(496,175938773401632),(497,193520556802128),(498,623994626251401542333050617880),(499,188022327394326),(500,3948013107173992423450),(501,1540278906820018198),(502,188022327492630),(503,1558295504352788506),(504,17594266599438),(506,1728663),(507,91584174453979592094113806),(520,1139539913441747059),(521,72846451538355836916424842),(523,139103053250593),(526,136354475983053),(527,1414163272303001611),(529,1771058585456223633422),(531,68725986557981),(532,216190376380383246),(533,2029367045683685801998),(534,436899745416740896),(535,8389599347),(536,995413179554685074),(540,71032915243979706371031154),(548,8670987648570161209459),(549,37783175023969513712836634),(551,1824026575072108616),(553,1085496717980950733),(559,626472923849592661209804882034),(564,1035951070067343393),(565,1121528813467205789),(567,3691397142),(571,32340942624702301068320786),(572,47832447205401),(573,9187519004478375624876),(574,9187564043226314358990),(575,991348),(576,432),(577,103367400765086945107173401),(578,1139547608681250930),(579,43432857034778),(580,1540294300586926150),(581,424),(582,9335174021863693795442),(583,1058469622188794059),(584,103367400792108542871592982),(586,8707921659766498492554),(588,1966112),(589,103375628089504463476916294),(590,17594266632214),(593,10469253151),(594,616566985867709923647262515232),(601,4206335084793312657414),(602,129208120270962),(604,15436898419),(605,15705333875),(607,68010157959583909962563740),(608,7261726632732959085979889155498082),(610,13208337187767973437495),(611,1010267275345448851108805279782),(613,70730241089731879131857010),(617,71032915262005098922950770),(633,175938772361248),(634,76473450479738444485828722),(635,3578934090167539179542),(636,792299458421976331781568421894),(637,9150670557827942711496),(640,542281209981927381692559122446),(646,72543814137961473265516576),(651,9335174026812032729202),(657,1008926173902356513),(658,103375185313601849316196424),(659,1085491220020125856),(660,827016490278240978391219650574),(661,37480722275694266527842348),(662,94912114339021036592750641),(665,9187564045425672847533),(668,8670987640872774353051),(671,8855274924974552252467),(672,70730462468694406227099762),(673,1058466322847948881),(677,66528037576736),(678,9298244509318174605513),(679,1657386792527921200),(680,76171514199764861501964403),(682,1040445326731173919),(686,9335137998013873062076),(687,93698613920561149874987046),(688,1135043460707532914),(689,1139543210299138205),(695,134705409843314),(696,134705409581170),(697,1121528813467689120),(698,68723436552224),(699,589421237993840665280265473181736889491474),(700,134155586650226),(701,134154512908402),(702,1099002567986659442),(703,124258908258418),(707,8195009592078595304595239553302568),(712,921139219441970303187357696050),(713,139104933027954),(714,136905641074802),(715,136905640812658),(716,139104664330354),(717,8671010164365583343730),(718,1396172515172605977),(719,1058470171944542394),(723,1135039055009390651),(724,1135041810500321395),(728,113648177709826071799431264),(729,25233924212),(730,25233924200),(732,515045622238861879591110434838),(733,1139543211641364653),(736,4612212999513684181024),(738,1711436585663037532),(739,1711436585663037500),(740,1711436585662906428),(741,1711436585126035516),(742,3691298838),(744,1139531665762771132),(745,6510215200),(750,76171477279255116050219122),(752,68723436568618),(753,68725986689053),(754,37783396492990289057120288),(755,126456119107681),(756,1080990366620844054),(757,62128917176352),(758,8121098343),(759,1585333595798110240),(760,8671014676762847412338),(761,409868250168680467),(762,4169401053255070638102),(763,6510313504),(764,213856219643910),(765,8486466158039661658246),(766,216055242899462),(767,517972787932479526),(768,5128429063863818928134),(769,34456525915544702910005266),(770,222652312666118),(771,224851335921670),(772,224853617901608),(773,3449143),(774,9335137985368885264541),(775,53332488618016),(776,3547451),(777,63779392733266),(778,1040449725315334286),(779,4612194978516896579613),(780,8080367511959551344662),(781,3383583),(785,3514655),(786,4464634540575601328160),(789,216057524879400),(790,218256548134952),(791,220455571390504),(792,6509953049),(793,3187043),(794,170434436194342),(796,14905446625006609326090),(797,270242368740180000),(798,931007081019862663705517760542),(799,1346604327673872390),(800,56628540162062),(801,9335174018562608398450),(802,4169432579003291844622),(803,1139543212648005808),(805,3383607),(807,936862535235387526),(809,563016481593065532),(810,3547447),(811,8389533755),(812,3416379),(813,1008919576832491553),(814,32989308665882),(815,1612345298024710199),(816,1860004240370647054),(817,175930249535536),(821,508966138500579360),(823,3547457),(824,8120565792),(825,28110587807869520008265734),(826,1017933926738837618),(828,224306009833544),(832,1121520016166224029),(834,1139539913509396685),(835,3383631),(836,3481935),(837,3514703),(841,3514715),(842,3318099),(843,1040449725516931207),(844,3383639),(845,1540278906819698713),(846,8486511180284925706282),(847,1288077324264357913),(848,3514711),(850,13356005721448725102666),(851,66526963695648),(852,58827899101234),(855,8892371099301170544844),(856,10551929453568162258970),(859,66196141802114400741752854),(860,563012083009585200),(861,1062974317032202355),(863,68725987041312),(866,71032472544650382047158386),(867,3449191),(868,508936997818384416),(872,33853797224871843798065196),(874,68727060520992),(875,170431214968882),(876,47834259308566),(877,517972787932512298),(878,68725987049504),(879,53332488454176),(881,1032479775902164654429017956383),(883,1139539913844940914),(885,3221569574),(886,4169401053257620783118),(887,11807055750386759901216),(888,56628540211214),(889,9298167921727169232928),(890,31133049948876931300982798),(891,3416435),(892,3449203),(896,623996742093032377856596467912),(898,436899196801646618),(899,1098996516981465202),(902,562999985160060959),(903,175925820129309),(905,7583793184),(906,517946946456313882),(907,1288072926217846806),(909,62128917282895),(910,3383667),(911,132506251927705),(912,76473745632143375913828466),(914,517970588104056911),(915,413),(928,1121525515335147634),(931,1121528813870227632),(932,1085494517682487497),(933,1585335794820972573),(936,991336),(942,9298280541963685781725),(949,7600896313663080882198),(953,4132543606551738744881),(954,1139534414675697817),(960,34456525915544702910005271),(971,8634067138824708964486),(980,265742616732360726),(986,76171514199764861837590708),(989,34456636623030742931537938),(995,1585329197751590944),(998,8043744286519219970071),(999,9335174029561348718773),(1000,569517102317950776764293971982),(1001,409860003831472150),(1002,623992510225402357358705999968),(1003,1288072926284996630),(1004,104576031409769848825667615),(1010,1067473522573025395),(1016,517946396431958042),(1021,123155906789409),(1027,8855256894083166822423),(1030,995409880751382726),(1031,76473192207307015183794383),(1035,2941249),(1036,9150621011627119288416),(1037,11878760480),(1039,1139543211977171104),(1040,3449209),(1042,1058473471284658290),(1043,14430077081),(1046,193520556703775),(1047,138550948274208),(1048,2892063),(1049,124528657516136854943825952),(1051,1360145915297710094),(1052,34760565164878382554742790),(1054,8486340029207381065789),(1055,8523382168583667310797),(1056,3481959),(1058,1139547611097522401),(1059,11142108172536653242382),(1060,1085491219214500000),(1061,13691502625),(1062,1855551769913196576),(1063,3547423),(1064,1360143716006101034),(1065,76171182126821591346446350),(1066,12986944727088460570656),(1067,10551803340134145040398),(1068,96725207668329622987300878),(1069,86441775180671684450902047),(1070,409860003831472142),(1071,1360145915297792014),(1072,15032655903),(1073,842271545871089778),(1074,4612203964823819780118),(1075,1135043461982617785),(1077,963857191877664907),(1078,3579028655864109285390),(1079,139104596893867),(1080,2213875027614258954266),(1081,1139543212648366288),(1082,9187564045424532250829),(1083,1013430877135569050),(1084,1139547609016713330),(1085,1067469673812541582),(1086,3514721),(1087,2892097),(1088,9335038905074752634913),(1089,1085496717511106767),(1090,1058472916428152946),(1091,146093548989188213104221175814),(1092,1657393389933256784),(1093,114362498138127),(1094,120407060603014),(1095,1121528813870252205),(1096,29058531360),(1097,265738768441663502),(1098,393248),(1099,15975146110450277695502),(1100,9335137998014544224463),(1101,2029313002488157388822),(1103,8389091360),(1105,1013431426891784399),(1106,9335065914028267380889),(1107,139103322218696),(1108,1139531116141191322),(1109,3481903),(1110,86867525984283),(1111,986406529451647123),(1112,66526963794000),(1113,3357573164031870754841),(1114,1139528917520367730),(1115,76171514199766513923932342),(1117,4464634540572782411798),(1118,9187564043223428407410),(1119,1139543212648169641),(1120,113260301074454),(1122,3449175),(1123,1058466322848489614),(1124,3210048751038095417370),(1125,3209981194294905790490),(1126,15033630753),(1128,3547439),(1129,139103053766856),(1130,3579060207452397240342),(1131,3416445),(1132,128105185640615),(1133,213310893555784),(1136,1396179110363324454),(1138,27505091709235301881978902),(1139,1139547610090455154),(1140,1062978720179241074),(1141,1139534415481421978),(1144,9335174025161289031864),(1145,1504245711217672223),(1146,16175046832),(1147,1085491219147391136),(1148,131956429406289),(1149,58827831918618),(1151,911200040096166688525549699102),(1152,1085491219147604110),(1153,131951998935070),(1155,428),(1156,138554572242993),(1157,1035930179346415677),(1158,6368825186185023938097789209231366),(1159,1058466873409265803),(1160,9335106467318923386994),(1161,8633787858466026315806),(1162,1139527816330846322),(1164,132505111175335),(1165,9150670557827942449320),(1166,8486340030308973068315),(1167,132505379897520),(1169,3481969),(1170,136904701452454),(1171,1135030266030686301),(1172,129206173802669),(1173,1135039063399211180),(1174,1693422187489157224),(1175,8486470661086043594866),(1176,777502516148493539412584661112),(1177,129207314800844),(1178,238047958810646),(1179,76472675576862014193336434),(1181,37783175028475312430604314),(1182,113808983597131),(1183,202317723697232),(1185,9187564043226247192749),(1186,113812741693455),(1187,8855491084563197567006),(1188,76473450479741743289262194),(1190,17833685210871661313736710),(1191,1918659564040838266886),(1192,3947837442596651810822),(1193,8121098313),(1194,517964540790104090),(1195,96718234911675147308466228),(1196,76170370343981555338436634),(1197,76473708761182573151494313),(1198,1085494517749383337),(1199,21475762236),(1200,138550948626493),(1201,9298167939323516395550),(1202,132505379938511),(1203,8855364983771751915550),(1204,12765664862997775466522),(1205,129207784136843),(1206,1058466322848465038),(1207,708177871660773688811612012558),(1208,8080637785666051260531),(1209,157786428899360),(1210,1139543212648317098),(1211,1035951071812124711),(1212,1139544862318485724),(1213,981870487184031777),(1214,1121523315976560841),(1215,1139531116342493384),(1216,10604445729),(1218,9335038901779036323954),(1219,3481963),(1220,75264524642103368145567896),(1221,139104060407989),(1222,11585073225236054728730),(1223,13355929156955451023419),(1225,3416427),(1226,9150666053128802877545),(1227,9298244509316563935374),(1228,1121528814138876129),(1229,1085497268072218825),(1230,9298172442926029996188),(1231,1121528813870399654),(1232,1058466323049865370),(1233,4612231017210795745367),(1234,1966129),(1235,14020088508102268911676),(1237,12765556771658379026443),(1240,123709890977992),(1241,1085496717980836020),(1243,1810641),(1246,15101255884),(1249,16711950540),(1250,9335038907277064642675),(1251,138553095626784),(1252,9335133493865563725938),(1253,995415378242396298),(1254,123709286916303),(1255,71032730740470033236230158),(1256,1139531116678127770),(1258,132506252378321),(1259,76473598008652290116026483),(1260,1139531116543623282),(1261,123709823721632),(1262,9335174030111171895410),(1263,1017933926604423282),(1264,1085496718383653079),(1265,1139547610090717298),(1266,11806925115755426979888),(1267,1139547610761887858),(1268,1058466322915647686),(1269,9335169526510470668403),(1270,118211594494102),(1271,118209782145162),(1272,120410617782426),(1273,1121511768218574962),(1274,15101165721),(1275,175930249535520),(1276,175929444237344),(1277,1139540463198052466),(1278,1139534414742806685),(1279,563003285842837578),(1280,1085497268072161446),(1281,8634067138824709456076),(1283,67707963312575267686416417),(1284,76171477279255118197964914),(1285,1121528813870252208),(1286,13873392827815452155936),(1288,76170591758938245439946782),(1290,1040449725517127830),(1291,1139534964968824946),(1293,1139539913509298381),(1294,1085494518957400233),(1295,12987052816778052313120),(1297,11621840609843316252698),(1298,1058470170803519626),(1299,8855446074959296921658),(1300,76473708761179823500034248),(1303,623994324019996184319509495980),(1304,8389091376),(1305,124259109585010),(1307,114363102478471),(1308,968389382498762887),(1310,1139547609687761010),(1311,1657386792527863887),(1312,579422437386274564424498511987),(1313,136901614297260),(1314,1121523315976364201),(1315,1121520564311597170),(1317,8560329705974331457736),(1318,1040455772629557383),(1319,129207784546474),(1320,1008919576832638991),(1321,1139547609620996210),(1323,8671005660219488985293),(1324,8117553798412569755763),(1325,1058469622188753101),(1327,75263897376242569917702327),(1328,9298140911124588765262),(1329,1058466873409683661),(1330,1080977170870697999),(1331,1139531664151781490),(1332,8634112156672665083962),(1333,8670983144970533838963),(1334,981897982156300423),(1335,1396163716932059167),(1336,1441220604195110944),(1337,8707921672962785788108),(1338,123623216985036756824997898),(1340,1540287703248683087),(1341,8670983144970466771151),(1342,1139544861982859464),(1343,98416425255046),(1344,1121528814205984976),(1345,1058470170803470504),(1346,1657391190910009385),(1347,8634112154473641828406),(1348,8634058125577939419334),(1349,9298244509318241714380),(1350,224858516987944),(1351,26297235985448724523532298),(1352,74962256311735308865028210),(1354,8855473096552094556231),(1355,15168348274),(1356,8486322015906839584791),(1357,132506722214088),(1358,8855274878243026100282),(1359,66528037625888),(1362,1121525514530119883),(1363,76171514199766513923891408),(1364,9335137995815588069581),(1365,8634067138824910782578),(1366,9187537018878160076914),(1367,198465338834984),(1368,16106618912),(1369,15054128499941815476256),(1370,1013430325232271517),(1371,1121528813870358728),(1372,9335174025712856998109),(1373,175925820301344),(1374,9298240006267967611082),(1376,12322934001327489499150),(1377,1058466873409667279),(1378,76473745650166570851860680),(1379,120960977616923),(1380,120960977551387),(1381,1022604971449958754996294475818),(1382,9335174027361318961352),(1383,10552235715936553009183),(1384,75264524642109967228846280),(1385,1139543212648267957),(1387,9187564045975429071030),(1388,1139547610761625714),(1389,11142315362309506523184),(1391,25994783138088232987738118),(1392,139103053611165),(1394,927827290380279867),(1395,1085494518957662409),(1396,1121523315976626377),(1397,132506990485703),(1398,29058629664),(1399,8671010163818982113394),(1400,1139547610493157490),(1402,1044962120432017577),(1404,819702963084976154),(1405,58827899101210),(1406,4868347819558284349343113641451546),(1410,463914196288331787),(1413,127008761258150),(1414,1139540462862295195),(1415,1049459124130234482),(1417,139104396075209),(1418,108203325485551235583762487),(1419,76473745564587181741637746),(1420,986406526230118514),(1421,1139534963089514610),(1422,1085491220020101280),(1423,132506251927576),(1424,9335137998015416565948),(1425,8265127751551800688754),(1426,120960977158219),(1427,1139547609687883890),(1428,139100906021032),(1429,121510733349021),(1430,1044962122311057576),(1431,1139544862318362829),(1432,1058466323184050376),(1433,12618090908207934595091),(1434,1085496717980852429),(1435,16711868620),(1436,1044962122311319758),(1437,16711778457),(1438,563016480385097808),(1439,1139539913106604205),(1440,1612416773058781282),(1441,104576326557677776622018591),(1442,1139547610493149365),(1443,1139539913106481325),(1445,1612416766616059942),(1446,9297996736012726255648),(1447,1139539913106366621),(1448,11879669928),(1449,1062978719843696715),(1450,9298140900129472200736),(1451,8338910223695174844530),(1452,1135039612953878729),(1454,130306826453197),(1455,9335174026812368273522),(1456,626472924366164548418509701288),(1457,8302021239149329752179),(1458,1058472919582457970),(1460,76473745654662473360932978),(1461,43432857034774),(1462,4243233078744013463607),(1463,116010490347654),(1465,1044962122311327951),(1466,1035945575999725770),(1467,8892389116448727556303),(1468,1099007517198532722),(1470,1139547611365736648),(1471,1058469622188793970),(1473,986399382491603098),(1474,13651153627726985224245),(1475,1017933924591100018),(1476,76473708761182573218447475),(1479,9335169526511544565974),(1480,1040445877025063113),(1482,71032472508611135775236211),(1483,307040867477038960052183597084),(1484,10551929453568162258958),(1485,990912328974811250),(1487,1058473471284396146),(1488,14832722120),(1489,53332421115933),(1492,9298244509318241714379),(1493,1121528813870309583),(1494,1058460275534569670),(1496,76171514199766512648708300),(1498,517973337956999210),(1499,139104396075212),(1500,1878069771338743868),(1501,5132063720829772909830683879964879),(1502,108203325485551235583762470),(1503,1044962121035997319),(1504,8855446074959296151584),(1506,63225878470678),(1507,517972784979566618),(1508,139103053217825),(1509,1121530463137489065),(1510,115460667285618),(1512,111834161457776018038775858),(1514,9335110967620351402099),(1515,1139543211507310793),(1516,990912328907702387),(1517,139104597410001),(1518,139104932864221),(1519,1139547610023592096),(1520,123709756268701),(1521,63228026216470),(1524,9335174030110165172429),(1526,1139531666031222972),(1527,8670960626971792859293),(1529,9335174030110097776754),(1530,1548320),(1532,1842004685268148230),(1533,491568),(1534,26038665265),(1535,1139544861982556253),(1536,1824007878944710662),(1538,131953878056992),(1540,27112407089),(1542,1135026959375007776),(1543,14026547232),(1544,139102986346675),(1545,120960977551507),(1546,126456051400746),(1548,13825720335),(1549,126457998794886),(1550,1441290985154633760),(1551,1085496718316396658),(1553,1040448076048335047),(1554,1085496718316494962),(1555,127008761233447),(1558,8671010166567828144242),(1559,1008921229322182856),(1560,1058470172011749515),(1566,1040455772025569414),(1570,2176950014819271065606),(1571,11585118260682304167978),(1574,1040445877024710791),(1575,1040455773166624934),(1582,1058469622188712090),(1584,8855274911783164182555),(1590,21475762208),(1592,1657386792527921249),(1600,1139539913509134509),(1601,1085495068646342832),(1602,1139543212648366256),(1603,224308023312483),(1613,1058466873409249419),(1614,1139544861982433437),(1616,13577920593087473442864),(1619,9298244509318174744777),(1621,1121528814205984944),(1625,1139544862318485692),(1626,1139547610761887925),(1628,990912328639144093),(1629,1139544860908757149),(1630,1139544861982810317),(1631,1630362445917470779),(1637,8892398125847945208020),(1639,15053101674829869383732),(1646,1085491219281461263),(1648,15033679905),(1649,1139539913106628796),(1651,8855364996965891448886),(1652,1013430323420307610),(1654,927841589400092687),(1655,123709890978007),(1656,123159665287320),(1657,1441220608355901472),(1661,1058466322848104590),(1663,9150666051479267508390),(1664,9298276032309361516649),(1665,1058466873409658961),(1666,1062978719843827884),(1669,9335151500564874297500),(1671,9298244509318241714317),(1673,9150404784419448447030),(1675,1058466323049701515),(1676,1044962121572728967),(1679,8486430102296889712670),(1680,1396179110363324438),(1682,1035941176207327271),(1684,15435489319),(1685,15436529703),(1688,9187564043226314096808),(1690,15703957547),(1700,1117019163639873575),(1703,1396163716931960863),(1713,1117027412125221016),(1715,1058466322915647503),(1717,1837537373954220104),(1720,1058466322915647623),(1721,1751932692720738310),(1722,1121530463808970936),(1724,1085496716705767594),(1725,1085496717511073962),(1727,8486515704233438339277),(1728,1751930493697449994),(1731,1139547609754738841),(1735,1121528813467697312),(1738,1121528814205984849),(1741,170427993702441),(1742,16624648679264642234662918),(1743,16624648679265192862998538),(1746,1121520016233332893),(1747,1139543212782420168),(1748,9335174032310597722319),(1749,61479310120983581885907971940762877992),(1751,13355951674954057474093),(1752,222653185146895),(1753,950361788171845811),(1756,1918659564041710747663),(1757,1139547610829119713),(1759,129206173704365),(1760,1414189110893436978),(1761,1139543212715114672),(1763,13429788193594314154028),(1764,15053101672080754696236),(1773,100061396852759),(1775,911198831170329092483483123760),(1777,13208332681419566997559),(1778,1121528813870096557),(1779,10552357313124948500506),(1780,131947905556559),(1783,10551929466762301792281),(1788,8855256872091256086551),(1799,1445703312833036319),(1800,3579060193707025547295),(1804,119859249930267),(1806,2029376062228789387274),(1809,206716307046497),(1811,1121530463137374361),(1812,66498779238544706291048588),(1814,111829881506892948957519927),(1815,11544100917),(1817,9335174030110903369933),(1819,13208386729564038815799),(1820,14942254543110431457290),(1824,85765866643483),(1826,1080947480969617441),(1830,9298275991627162722397),(1831,9298086840441269624910),(1834,9335137998015013798060),(1836,9298140900131283918875),(1840,9150666051479267893455),(1841,1135035761441079339),(1842,8523332624589249888414),(1843,1058470170803527819),(1847,34456378341592112360996879),(1848,1040455771018895529),(1858,8486484144393913065499),(1859,1139534415481405600),(1860,138546049294443),(1863,128650578813027),(1869,76171182131347190535807123),(1871,986399382491603083),(1876,1139531116342124698),(1883,9335137998015013822650),(1886,1441249195926708256),(1902,72846488553444473883279498),(1905,1139544861915750605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157214fc4eb15e9 0x2f5c57042e39d6e 0x12d41c782e28807 0x203454442e39292) (w 0x1dbc1468afa8837 0x2b8406f85f70fda 0x203c20d82e70867 0x2aa454444458882)) (q (w 0x114601f8776889b 0xa3406a81d3029d 0xb8c222885d08a2 0x356102836f0e62) (w 0x24541438d3510e1 0x257455481e1059e 0x3542b1813302d6 0x37c222844d05ce))) (q (q (w 0x8141b782e30e62 0x10ce220843281ab 0x17641438afb0e79 0xe3c4b285990866) (w 0x1cc406f80d50722 0x356102836f05c6 0x354102c11f056d 0xb8e12b87ac81ab)) (q (w 0x35606a83dd0e61 0x1cd439780a90fa5 0x45c06a873686df 0xe1435340d5823e) (w 0x10ce06a849887bb 0x11163db854b0f59 0x2f121c4c2f10711 0xe9422a444d8152)))) (q (q (q (w 0x1ab436184af1346 0x4b405385f90c0e 0x1d0c1b287d91356 0x120442784bd0e66) (w 0x1a4c1f783410d42 0x1cd44aa83a9120e 0x50c0a580df0006 0x4b639b84330e62)) (q (w 0x217c0ed80350639 0x2f8c09180a70142 0x1a4c1f7834103d2 0x1204483895511a2) (w 0xd8400187350752 0x4b439f873101be 0xd639b80d50866 0x29b2091c4450f65))) (q (q (w 0x6742698b65149e 0x23440ee81db02da 0x1fbc0f4805d0902 0x47c09b84b50cb6) (w 0x1cca096c14b0006 0x37c096873d07d2 0xc39a80d50e62 0xd639b8433006a)) (q (w 0x10206ac8610865 0xd421980d5023e 0x47c60c8856806b 0xc7a06ac481109e) (w 0x1a2c06d80d706d6 0x120446883f1120e 0xdfc24381e303ca 0x1ce43998743143e))))) (q (q (q (q (w 0x1bdc3988c191126 0x47c39382250d66 0xd427f8425097a 0x5aa18ec547025b) (w 0xf74096431f8ac6 0x4b618e80430e86 0xd0640486d51021 0x4b41b2c39f0fdd)) (q (w 0x1a34560412d863a 0x7a44e788910622 0xdae6128034863b 0xe1418e437f825a) (w 0xa6a18ec05d1012 0x12d425e831d0bd6 0x16214dc37f025a 0x22541f881eb03da))) (q (q (w 0xa6c1bf836480b3 0x2e7c4b58b0e8537 0x8433a824f14fe 0x1a9a127c4b50072) (w 0xdac3df87c911f2 0x3b72096c12d0536 0x5c196852f1132 0x2efc26a86248537)) (q (w 0xc76561803d06fa 0x110459589610bc9 0x1d1218ec583063a 0x1d2414d831d0536) (w 0xd43a18739065a 0xdf41a8431d825a 0xe7c4044351809e 0x2e521bfc31d06d7)))) (q (q (q (w 0xdf46b3435186a2 0x1cfc0f486a71126 0x4b418e837f180a 0xc7618e8365006a) (w 0x33c44c8a230769 0x1ddc5958b831586 0x80439a80a909ee 0x1edc3d187f316ee)) (q (w 0xd41968749063a 0x187c567437f825a 0x1cd405482410d6e 0x906196879316ee) (w 0xe9644c88d31585 0x2e0c10080cf1195 0x1b7c14789610f4a 0xf41a8843c876b))) (q (q (w 0x1cd41da84411586 0xc741208b77074a 0x4b401a832d0e92 0x2a4432424186fe) (w 0x2ddc1d287350fea 0x1d2412087ad0f36 0xc7401a812d065a 0x2b0c1be86a68483)) (q (w 0x3bc3f7431d85da 0x4b4120836b063a 0xd40968c2d006a 0x35ec35d8412825b) (w 0x10f466589d508a6 0x33bc4f083fd137a 0x199402e86608483 0x2044067828f13f2)))))) (q (q (q (q (q (w 0x202467780c9087a 0x1f243db848f0482 0x1ee2120c035025a 0x117422d89610ca6) (w 0x33c243431d8882 0xc763d3831d087a 0x1f2a1a8ccef0069 0x33c06481cd090e)) (q (w 0x90418e8351087a 0x4b42478035025a 0x206c64140c9806a 0x117422d84e912c2) (w 0x1cca0e6c9b108ae 0xf5448f4241890e 0x224c06781e10876 0x734399805d090e))) (q (q (w 0xd40648a6b0e62 0x73660280c9825a 0x32402e89a51125 0xd0a064c733039a) (w 0x73601a80c9049e 0x115c55e84311411 0x594682431d896a 0xe9c5858cff004a)) (q (w 0x289400483270302 0x9625a8b87049e 0x734373831d1862 0xd4096824f170e) (w 0x10e2064c0c9096a 0x12d44ef83b9110a 0x47c06482b6839b 0x26c44518b908193)))) (q (q (q (w 0xe245b18932849f 0xe3417a83911522 0xcb41278ac3007a 0xf601a812d0192) (w 0x47c42540c990c2 0xd401e800314d6 0x1b9c012412d8192 0xb446138d4e804b)) (q (w 0x12d407586d90c16 0xc39a8ddb0e5e 0xe0c01284390742 0x38422e80f11936) (w 0xd408f803d0192 0x1744b74025825a 0x184449886530f96 0x47c48384810c46))) (q (q (w 0x78c300403d92c2 0x53c0c0800903ca 0x24405080a704a6 0x87c1198c11050e) (w 0x1cd468585d90ed6 0xd41d983bb07b2 0x3243578a408193 0x12ec01a89eb1406)) (q (w 0x2b9c52040c9804a 0x27ac099831f0596 0x4c1f8412d8976 0x4ce4b0814c8027) (w 0x2852119c4410545 0x93e00b83bf13de 0x8d400482f5053d 0x19940dd423581e2))))) (q (q (q (q (w 0x3c43cb429f8e4e 0xa943598232863f 0x37a407e42338e4e 0x1b443a8435180ba) (w 0xe2658c873486ff 0x18621c6c4ab0af1 0x2e5a1d9c49d019e 0x1d440dd89f707a6)) (q (w 0x17dc332834508fe 0x1cc421287270ba6 0x6ee3a18739006a 0x6ea1dac0a90765) (w 0x2daa0ddc11f19c2 0x15d46048605012e 0x4b43af88111576 0x35c3bb845d0e3e))) (q (q (w 0x1f2424380d101b6 0x287439386650f6e 0x4b406443bb8976 0x28740dd803508b6) (w 0xf2064c0250976 0x940dd844108ba 0x129c506403d806a 0x1c9c38186650a4e)) (q (w 0x292c26a8750825b 0x324653803d025a 0x940dd84bb0776 0x116c01f403d806a) (w 0xd40dd803d06d6 0x4b636a87ca8193 0xeee08f8a6500ba 0x4a442c89f71211)))) (q (q (q (w 0xf460280c90776 0x1204332862311a2 0x94a01ec727120e 0x85438384cb10ce) (w 0xca418f818d13de 0x1a5c6778aab054a 0xfc3a140c9877e 0xc7e01a81bb08b6)) (q (w 0x108438f80d50e55 0x32465385410e62 0xa3c57640c9823e 0xeec449890901ab) (w 0xc7c24080c9180a 0xd401e81bb004a 0x275c0f98e86807b 0xce2064c45b103e))) (q (q (w 0x12a46748bd901ea 0xd408f80e108ba 0xc09f81bb004a 0x9c0b541f3807a) (w 0x242ed82ab0222 0xb3c21080f506aa 0x3a1c4ed8a6719d2 0x11740788003027e)) (q (w 0x3064429402781c2 0x1cfc25481e906fa 0x2aac0138383027e 0xf40f980e108ba) (w 0x9408f80350376 0x13544968832804f 0xf638185471516 0x5c19080651201))))))) (q (q (q (q (q (q (w 0x1c9c01e874281e3 0x293418f839101e2 0x6ec01380250976 0x20ba01ec11f006a) (w 0xf601e873f063e 0xdf449f8e890e79 0x128c22e80f18952 0x4fc06483830e7e)) (q (w 0x9401e87270dd2 0x40a01ec0350376 0x116c00b80c9897e 0x116c00b8235103e) (w 0x9c01e811f0376 0x1a7c39440f5806a 0x10841dc843b019e 0x241c31181330e3e))) (q (q (w 0x329c4d8824f0e6a 0xd401e802501ea 0x399207ac0270376 0x3240cd842105ce) (w 0x116c4888e871392 0x93c00b81bb004a 0xd401e8027023e 0x35440540c981ea)) (q (w 0x199463684810f66 0x32407a81038e4e 0x3d64888e868193 0x3d439386e901e1) (w 0xe0c39f845d027e 0x9c01e80c90946 0xadc0dd8025006a 0x12e45c44027823e)))) (q (q (q (w 0xa340144035804e 0xf6046811a8053 0x60a046c4870085 0xe7c3d040c98476) (w 0x3d617b873481e3 0xdb2088c4b90b3d 0xe8418886d9024a 0x1dbc2338ea9087a)) (q (w 0x46e16b80cf01a2 0x1eaa099c0ef0ff1 0x1afc408419b8d7e 0x7ce4fb87e88377) (w 0x2211ac2010dad 0x93e74d8393002e 0x9942828dc7046d 0x182437286ff0b22))) (q (q (w 0x3ac37c82890516 0x63c0c4832e8557 0x12b40a688950556 0xd601a87448313) (w 0x182465f8dc9046d 0x1cf439d84ad034a 0xa24145889503ca 0x8944c980350a8e)) (q (w 0x12640a68731004e 0x19944fb8730806b 0xd601a82378e4e 0xde2155c95b09e9) (w 0xa2c05942f792ca 0x4943e840b38512 0x119c3d48267054a 0x47c3ce891d057a))))) (q (q (q (q (w 0x99e3938665019e 0xc7e03f8c1d096d 0x29e40d982d5070d 0x35cc1d0868f0653) (w 0x11041a280a70876 0x1cd42e982a30c32 0x33c2f38267063e 0x1a8439386b30cca)) (q (w 0x1dba133c547120e 0x83218fc8eb1d52 0x2c7c39c420d88b6 0xefc39a869b0e56) (w 0x9c133831f0742 0x1a8406880cf006a 0x1a441944267920e 0x49421d8a750742))) (q (q (w 0xa8c30c8441068a 0x33c11987350ba6 0x1a8431187270d66 0xca63ff8547120e) (w 0xa941d0869b0e69 0x1c7c22e87610876 0x99c3bc83290fea 0x241c35080db01a2)) (q (w 0x386406787310e86 0x11fa133c027006a 0x6cc17f83b107a6 0x11041a2843b0742) (w 0x8cc39a85d30546 0x1c9c35980d1084a 0x1cc43a189070d42 0x8ce01a8e19019e)))) (q (q (q (w 0x1c4c0f481a50165 0x46c3df832d0fda 0x10f406b87ef0fd6 0x2ce06780d1041a) (w 0x2cc674815d0e51 0x1cd434d80271c82 0xc7c1d08035077e 0x241c35080cf01a2)) (q (w 0x99c70c87310466 0x49446a40b38e8a 0xe2208dc3850dda 0x2eea0aec0910152) (w 0x221a106c4b7142e 0x225402981ed03d6 0x7ae0838bb680a7 0xc244454233841a))) (q (q (w 0xe444fd88731452 0x99e2f3852f0e72 0x1c7c0d280290e55 0xa639c873d0e52) (w 0x26c09482670bce 0x1cd4483849d0c46 0x99e08f82410466 0x1cd217fc049007d)) (q (w 0xd413382ff15f2 0x379c39a42ff804e 0x188c17f82330613 0xd40138267120e) (w 0x47c6368a648467 0x1262133c7270cca 0x2cc39887430466 0x2d400442338e8a)))))) (q (q (q (q (q (w 0x14bc58984fa816b 0x5c1df80b485ff 0x1924104431f970e 0x8266d888fb15f6) (w 0x188c094817f1006 0x1cd424e80a1120e 0x8ec14d84b7063e 0x1cd424e809b0052)) (q (w 0x90414d84b7063e 0x11405a808c8053 0x2c644f6807d12fe 0x13c24e8091077e) (w 0x11648386230252 0x6ca046c0290119 0x25b44bf82d10742 0x241c350832d118e))) (q (q (w 0x200205ac735009e 0x23405a839f0412 0x4a402287350142 0xa4483849d0c46) (w 0x9c39887450476 0xa611980b3006a 0x412022c5ed0f65 0x634193850b0496)) (q (w 0x12dc469897f050e 0x2c644f6807d057a 0x47c18483bf00fe 0x1c9c33280350466) (w 0x188c094804f0122 0x9c014849d120e 0x1b14413407d8166 0xefc03f89ed096e)))) (q (q (q (w 0x2643bc87350ec2 0x1ee43d2829f0152 0xa424e809100fa 0x8cc0598035004e) (w 0xd659182fe8053 0xa8c2f784411a05 0xa611b802880fb 0xe444cb87011201)) (q (w 0x199467983d6811b 0x25cc09440b38e4e 0x6363718666816b 0x49e09380cf0d6d) (w 0x172a013c0270e75 0x22a097c335025e 0xa401387430706 0x3b8c2b78684804f))) (q (q (w 0x14c459b402994b6 0x2c82104ca810117 0x7840a782870616 0x1bca119c873190a) (w 0xb3c3a381e10ba6 0x9061be830b073a 0x8cc120831b1415 0x772125c02709ce)) (q (w 0x58460c807907ee 0x32d40b58de5081a 0xd4c1ab81e10322 0xb343a38e330a76) (w 0x267c0b6811f166e 0x24640f7429b804e 0x90414fc88f1416 0x12ec4cf847d0536))))) (q (q (q (q (w 0x1f52120c0270496 0x92e4938961085a 0x12d414dc9b304fd 0x2a6c49b43098e82) (w 0x38cc14f8197060e 0x139c578888f1416 0x2f6c1858da6832f 0x65e2c98197073a)) (q (w 0x199c49389611771 0x16f411889e5023a 0x92a117c597045e 0x58411787b500f2) (w 0x282c0f08d0f154e 0x2a2c1668a810a36 0x1e627381970612 0x5862cb825d0b79))) (q (q (w 0x8be2b88253056d 0x6446ba802315a2 0x5840b5825f0332 0x282c3a28079081a) (w 0x139c08f888f0a9a 0x8e01381970612 0xdf439c81971819 0x8e01382410046)) (q (w 0x23e403cc5d30e71 0xb02011c02302c3 0x2a743d3419183da 0x17e416d88f2832f) (w 0x215406e81b90dc2 0x1acc311868b1326 0x241c18b82250be6 0x1e9c53487b10e4e)))) (q (q (q (w 0x264c0c440dd8f5e 0x16b43e087c3044a 0x37406f8487004e 0x12e42a385bf0626) (w 0xa3c223893a81bb 0x3745a680df0e8a 0x25e425b848c81bb 0x164c0e285f70882)) (q (w 0x1ad412b41b98e8a 0x1cc40dc828f0dc6 0x1cdc013802301ba 0x22e045855a81bb) (w 0x301205dc0bb125d 0xa2c6dc41b98736 0x27e455d809302a6 0x2174332840d0e9e))) (q (q (w 0x6e43e287270fa6 0x65c2e94093980a 0x374049802682a7 0xd6416a84888127) (w 0x3c05086070cf2 0x21743828443005e 0x37c2fb8b430fa6 0x241c350869302a6)) (q (w 0x37401180930e6a 0x2861cf87e28127 0x2cda049c0dd0126 0x6345384197815e) (w 0x7a40cb87cb051e 0x636024839b0f8a 0x7b635f85eb1015 0x2bc0a48b3b0e9d)))))))) (q (q (q (q (q (q (q (w 0x17dc220839b0f96 0x1cc40c687350d7e 0x52604980dd004e 0xa3c4d380d50e31) (w 0x1f0c3e287cb14c2 0x19ac26a8af0831b 0x190c28d828704b2 0x1f140c68721164e)) (q (w 0x12dc52380490372 0x7b43e5418d980a 0x12dc0c686bf091a 0x37401380230292) (w 0x37639c87370126 0x7ca0a4c0df12b1 0x5240c6c7270cca 0x52625c831316aa))) (q (q (w 0x6e60a485eb0e7d 0xa24145802d129d 0x6444c687f1013e 0x3c0dc87c50f2a) (w 0x19943e9885d01be 0x52424086110e4e 0x6e61ca85d28323 0x8c0a48bc10322)) (q (w 0x7144e3414981ba 0x7b629789e68323 0x1afc2fb87a50882 0x1f3409541f390b6) (w 0x241c31181f30257 0x1f2a0c8c1910e6a 0x103439a41f38d7e 0x1f4c45980a90e9e)))) (q (q (q (w 0x1cc40c887bd0f2a 0x52401380dd0046 0x1e94029880a8323 0x1f4c42e86bf001e) (w 0x1240cb805383e6 0x6440dc815306de 0x52606e80270292 0xf9a0c8c1c51699)) (q (w 0x64439a82d70152 0x1e9c3c989070d42 0xe5c3e541918f5e 0x117c3e986bf0f4a) (w 0x6460c884b70092 0x241c311848d06b9 0x6440dcc7350d7e 0x7140c64191896e))) (q (q (w 0x6340958734831b 0x4ae0c887ab0f7a 0x12dc024845f00a5 0x12dc0dc812b02a6) (w 0x1f3422f87e880a7 0x183c02c889f0882 0xe543de87990fc6 0x24c095815300a6)) (q (w 0x8c0138149096e 0x2ada011c73901ba 0x2a9421e40538812 0x60468c405980a6) (w 0x234c1f981308127 0x2ea206ecae905a2 0x4ae07e843706fa 0x37402984e707e6))))) (q (q (q (q (w 0x14e27384bb099a 0x164c5f98bcb02d5 0x1af441640dd917a 0x4c41be82088263) (w 0x33c02e8129109e 0x174029413180b2 0x12ec23e40538262 0x290a098c4e70466)) (q (w 0x224c0f085510a66 0x4c423e84bb00ba 0x9c398802300a6 0xd2c564803a80a7) (w 0x102459b88d31c66 0x164049888c8077 0x78410e405989ce 0x5b40d2863b0293))) (q (q (w 0x16425d87c3133e 0x1f2c14784a51c9e 0x19941e0403b8076 0x14c01d87270262) (w 0x1cc40138023023e 0x16dc29a8cbc8077 0x318405a4053966e 0x16608f844108ce)) (q (w 0x2162098cabd0879 0x1c9c332805d134a 0xec398848111a2 0x2fe45594181890e) (w 0x1864058061014e 0x290c29a88f115e9 0x10f459f86bb02d6 0x304a0c6cb450666)))) (q (q (q (w 0x29145414191954a 0x6440048333031a 0x14e0298093168a 0x14c049c40911a5) (w 0x1c4a029c7c5025a 0x234c5628b61050e 0x2ba425d8a450f8a 0x1f14029812d0976)) (q (w 0x2d3c285847a80a7 0x29642d087e51482 0x119c1b885d90bb6 0xa1c1478ae50f96) (w 0x14c393866513f2 0x9c01d81810f8a 0x3f201dc7310046 0x2cdc02e8b5d1b2a))) (q (q (w 0x1742804053877e 0xefc0298350825b 0xc9c13f4053804e 0x12d45228a471506) (w 0x33c412d8d748303 0x2aac52582cf0ade 0x37402e875d0256 0x3745ac818109ce)) (q (w 0x14c01384990302 0x2232029c0230076 0x4ae1df82a50d2e 0x1d1c56581e11099) (w 0xa3c56882cf0956 0x393c555812b16b2 0x1f2c25281a50882 0x4ae0c087c301ba)))))) (q (q (q (q (q (w 0x11042338ae50859 0x2d1426a866a8303 0x279c0b582870a36 0x7a40c08a3d164e) (w 0x1f2a0c0c5931796 0x4ac3e28181113e 0x9c398803b00a6 0x704323403b8046)) (q (w 0x14e75b89751caa 0x2d608f891d0169 0x13e2049c093004d 0x10f418888f3002a) (w 0x33c0f281e30257 0x2dac44986650d16 0x24c3938907090e 0x20da049c05d0e62))) (q (q (w 0xc441b687f702f6 0x17f431b82ed087a 0x36c06b80a703ca 0x2dac44988d1019e) (w 0x24c39a8481090e 0x12e411d805d00a6 0x2cac39540938e62 0x3440f281e30256)) (q (w 0x224c332868b019e 0x1c9c483848716d6 0x1cc4013840900ba 0x2acc3ff40d18046) (w 0x4ae592836c81af 0x35e2fb80d70882 0x121c06780db14ea 0x241c359862300ba)))) (q (q (q (w 0x24c06887350e4e 0x24e01d80230e62 0x2d622084670169 0x78c3ad809709f1) (w 0x2dac44981e903ca 0x1994206805d090e 0x24c60280270e4e 0x1ccc01d809301ea)) (q (w 0xc4402c843c8127 0x4a429480cf00c2 0x188c39386b30bd6 0x31202cc9070d16) (w 0x47c58c89f10182 0x3af43a24061877e 0x398a045c37d0116 0x7d41378273051e))) (q (q (w 0x294c04584b70afe 0x19643328351077e 0x33c094861d0c36 0xefc05d80fd00c2) (w 0x2bc2030c73100ba 0xaa4278864304b2 0x12dc555821316d2 0x164c4ee80b50bb2)) (q (w 0x22c176812a8117 0x29c5fc80d700b2 0x121c5b586b3019e 0x1cc403087350e4e) (w 0x24c01d802700ba 0x81439c87330046 0x1f2c36a87c48047 0xfc44a285d28077))))) (q (q (q (q (w 0x20c409340598aaa 0x22e1ff82e880c3 0x186196806100f9 0xb3c27483050be1) (w 0x107413f407d88a6 0x2ddc43a89328127 0x29e2338416812f 0x2d63dc810b0e55)) (q (w 0xe6205dc2550e99 0x211a060c4a913b6 0x286c13f40c58242 0x73422982ce81a3) (w 0x1afc3f140d7896a 0x1f7c35f87fe81b7 0x3f6206875a81eb 0x42e0fd82910d51))) (q (q (w 0x1bc1108e6f0251 0x23ec57d849d0c46 0x29842fb4121920e 0xe84220810e824f) (w 0xcb44d0804f087a 0x27c56f410f99f6 0x20e2095c0a9014a 0x182c1f8824500ae)) (q (w 0x5dc121417b81d6 0x6d430286388303 0x49432086f10062 0x6020c6c09f014a) (w 0x142c2be41818caa 0x1eac24887a68323 0x35fc49941b58f5e 0x1cbc05488c08373)))) (q (q (q (w 0x17a0e0c0030e6a 0x2d543d641c5801e 0x7ee1d489fe83e7 0x8163d582e30f71) (w 0x20fc19083531735 0x14bc57589e88413 0x4ba109c899074a 0x20f47428271033a)) (q (w 0x25c2097c7df0f5e 0x87600380fb0666 0x12cc055813b0db1 0xb5c6f18b0503fe) (w 0x120432a84ff02ee 0xb1a118c0eb0d8e 0x102404542338d7e 0x9066b880088117))) (q (q (w 0x92e4738db313c5 0x94e3b084830fd1 0x197a0dccb7f0371 0x13143994255952a) (w 0x1d0c07586c709ae 0x2ac25942578e7e 0x97628d8b5284b7 0x2ee39a80bb0f6d)) (q (w 0x96a12fc0030e69 0x12d212dcde3160a 0xcda137c4ab1c5a 0x9c65128c3d05f2) (w 0x29e2139c0270e59 0xf8c12f8367079e 0x1a1c34c887d0f8e 0x135c2da87030e16))))))) (q (q (q (q (q (q (w 0x4cc32a86d684ff 0x48e09182010902 0x377a022c0450f5d 0x146428d831112d2) (w 0x26340ce82b90a26 0x28c2bb80cf0fe2 0x1a4c32a86110122 0x241c240846f0dd2)) (q (w 0x80412f84b90e4e 0x44409180450267 0xb40e2411184e6 0x1bc4428824503fe) (w 0xe7c12f81e902ee 0x80424088d10caa 0x4443db88090ffa 0x3ca088c02706c2))) (q (q (w 0x28c0bb846901da 0x11bc04880c904be 0x8042408655047e 0x3cc099816081e7) (w 0x1d0c0888273008a 0x1492022c4b91712 0x1bec33e858f07a2 0xa2c144862f0c56)) (q (w 0x17b426f84e112be 0x1a84332873f01e7 0x241c393875108fe 0x16fc088c25f06c2) (w 0x1fac2f687ee8247 0x11409181ac8267 0x324091c7430e62 0x1c6c1e9852a8193)))) (q (q (q (w 0x257c079828b147e 0x7fc12d416189be 0x1fe40ab87c50bd2 0x1ba432a86c702c2) (w 0x1d4423f86a10cca 0x241c393848101d6 0x16fc0b0c23b0e62 0x11409180c904be)) (q (w 0x1163a1813309fe 0x3072064c1bd0bdd 0x4ce02281238786 0x7842ed8287029d) (w 0x1cd464280350092 0x1b1c2618de309aa 0x6f63e4852f01d6 0x21cc220837d1161))) (q (q (w 0x1d442c084d512f2 0xc5c741c588fe 0x532022c0450266 0x1cc407781338b4e) (w 0x2694331425b808a 0x1c9c33282070222 0x44612d80450e62 0x58c0ff8b051c71)) (q (w 0x1fe40ab87c50bd2 0x16344af81e303ca 0x11fc0b0828f0cc6 0x97c27f823b040e) (w 0x1994398804504b6 0x44424086550e4e 0x162c2c6895682c3 0x16c44a98381051e))))) (q (q (q (q (w 0x1fbc3df88190fea 0x1994374870302c2 0x44402287310e4e 0x8dc3a241118e86) (w 0x1902103c04502c3 0x33c135813d009e 0xedc13281a2846f 0x90c04880ab046e)) (q (w 0x1d4432a84dd047e 0x1ee43ff81770902 0x2fea12dc25f027e 0x1bc301829903c6) (w 0x13742c6823f0486 0x1d44217847f0caa 0x9ae3d781770902 0x2ac0d1c2370345))) (q (q (w 0x5dc11f82430122 0x2fec0f284810caa 0x1a5459e849a8523 0x1b4460483010606) (w 0x162c2c681e30522 0x10bc23f8bfb0d42 0x9ac14789070ea2 0x4fc2a3804504b6)) (q (w 0x9cc088820704be 0x96e14782908223 0x4443d687eb0fea 0x9cc103813f04be) (w 0x68a022c743008a 0x8fc04880ab03ca 0x120432a824317f6 0x38438f89808223)))) (q (q (q (w 0x1cac238803e8347 0x1cc402282078e1e 0x19941f087270cca 0x17b43ad42998e4e) (w 0x19542ce82570eea 0x9cc14c825f0902 0x2c7212bc73b008a 0x2c4c25c88a713f6)) (q (w 0x11412b852f00a6 0x642022c299027e 0x176468584370456 0xb3c6b183d513f6) (w 0x2f844ed802913ea 0x9ac3dc402988b6 0xedc13282908323 0x90c0488191046e))) (q (q (w 0x5dc2408655047e 0xa6412f813f04e6 0x1163a1873b008a 0x6460cb8a530091) (w 0x2be52b8353015d 0x1fe20cbc23b056d 0x5dc2af425584aa 0x6a200cc25f0032)) (q (w 0xb400781b70c7e 0x2144470823f0486 0x36aa007c1770de2 0xa2c470828902de) (w 0x257c00787af0402 0x16fc27f81a983d2 0x195446887270cca 0x16b407586f90902)))))) (q (q (q (q (q (w 0x23320dbc73f008a 0x6dc05782579676 0x2be24c8003008a 0x3e0f4800f12bd) (w 0xb408f81ff00bd 0x214432d87a705ba 0x5dc6f1865f0de2 0x1b1c240865511a2)) (q (w 0x279a016c25f01d6 0x28fc466851b1b0e 0xb43f584690f82 0x12ac39386e903d2) (w 0x954022823b0a2e 0x2bc0db85170956 0x3ac363849904be 0x2602016c0450476))) (q (q (w 0x3b8c4e140af8832 0x11401681b70b26 0x6de1478ab0805b 0x3014016839f0265) (w 0x1ac0ce825c8267 0x1e144b185e113fe 0x148c1d4844b01be 0x37e100806704be)) (q (w 0x73c0358441140d 0x33c28981850a36 0xa3c2f08715033a 0xb400e820100ce) (w 0x202a033c1330972 0x234439386650352 0x3ac37c84810caa 0x24405185768353)))) (q (q (q (w 0x7fe308865504be 0xa3c38a80cf08de 0x19c39882010352 0x16b427f81330902) (w 0x1e42033c02d008a 0x270a12ac25f089a 0x1cda12ec00314d6 0x9541478715115a)) (q (w 0xb412ac73104ba 0x1a02033c04500ce 0x19c099415982b2 0x1ebc00787b280cf) (w 0x195446887270cca 0x34a4122425d8902 0xa3c38a80cf03fe 0x19c12e82010352))) (q (q (w 0x13fc24086550266 0x19e01680450b5a 0x6a640585eb0f95 0x36a12ec39f1015) (w 0x4ca06dc25d0daa 0x4fc148425d99c2 0xa6639d826584be 0x8c43e542a5851e)) (q (w 0xa943a242c78ffe 0x974099802d0e62 0xf244ce82be84bb 0x4fc016804102b2) (w 0x11412e81330006 0x1cc415282c682b3 0xb40ac80af057f 0x974099825f00ce))))) (q (q (q (q (w 0x33c087402d808a 0x286c5db40678d62 0x56611a87fe8267 0x1c9c332873113ee) (w 0x56211ac4810caa 0x1d1212ec4810caa 0x27dc0168107176e 0xb6e39386650e62)) (q (w 0x1cd43a6809d0575 0x1a8c04e89348577 0x72129c2530ec2 0x1eaa171c4b901be) (w 0x7ee3d687b903f6 0xb416d810704ad 0x41c4e142db808a 0x41e022802d05b6))) (q (q (w 0x1d8204ec09d10c9 0x8d216dc5750c62 0x8d601684b900a6 0x6624086550031) (w 0x125c0eb83691a49 0x146c0ff806b048a 0x67438a8513019e 0xc440ac85e1051e)) (q (w 0x80400c821d144a 0x120432a823b0e62 0x14c00189070d16 0x8d401681070972) (w 0x28c07189548033 0x6d422383190156 0x1e9c3d587b903f6 0x33c0ff8d2080d7)))) (q (q (q (w 0x1ac12e828f0e2a 0x5440a5801905c6 0x241c35084810caa 0x12e4029823504be) (w 0x238200cc02d020e 0x8ec00c87ad12ee 0x27c200cc4810caa 0xb441fd8b370272)) (q (w 0x1fc1df84ab0cbe 0x8ec15b80eb0d8e 0x1ebc44f87fe80d7 0x6443a2406b80d6) (w 0x1fc35f873680ff 0x41c00c819100d6 0x8ca035c739008a 0x1ebc3d387b905ae))) (q (q (w 0x27dc163407f8f5a 0x41c393866500fe 0x1ae03587350032 0xa1c0a781e111e9) (w 0x1ac29789e715b2 0x1ae00c8045005a 0x1fe3d78de30f4d 0x2b6425582870532)) (q (w 0x3ac363852f00a6 0x8ec022802d056e 0x41c00c806b04be 0xadc035825f057e) (w 0x66083823b0032 0x1cea035cbdd03d9 0x101439a87330462 0x41c02282350e62))))))))) (q (q (q (q (q (q (q (q (w 0x1c943d540e38032 0x91209cc7af0f4e 0xdc74281ff02ee 0x33c10084810caa) (w 0x974147846b0e2a 0x41c25c83130272 0x38c09f857304be 0xde022802d0032)) (q (w 0x12ac2e4858104c1 0x258412f807f0f72 0x1c446c7844100d6 0x11ac07586c70e4e) (w 0xb4071813f0476 0x11408380370032 0xb1c132812e80ff 0x1c44308869300fe))) (q (q (w 0x11043938481120e 0x11ac6c7896101c2 0x97c2b9803700d6 0x41c00c80e3027e) (w 0x32200cc045005a 0x1e42016cc1d10fe 0x32201bc1c5085e 0xac3f8404590fa)) (q (w 0x225c0b181d70c0a 0xa2c14488e11b36 0x2fec32a80ab0146 0x804240846f04be) (w 0x1e2c3be839f03d2 0x1fe0d6836a80d7 0x38e048804f0279 0x1fc415c81d7112d)))) (q (q (q (w 0x23842bb80cf0cba 0x195430880910146 0x80412f848108de 0x1ac097c731020f) (w 0x1ae03f8019004a 0x1954308852d0cc5 0x13ca09cc28f0cde 0x1cc43938665183a)) (q (w 0x3b45c1414f80d6 0x18e0318b9482a3 0x1edc3d681c507b5 0x2ac0ba824482b3) (w 0x1d0c6cd85868323 0x107c0cf81910c0a 0x1604659828704da 0x1be42b68569075a))) (q (q (w 0x120407586550c22 0x80412f84bd09fe 0x1e120cfc0530956 0x1e3a01bc107006e) (w 0x940ac8037020e 0xde0a7806b0032 0x1c4434980b50f55 0x241c0ad871f0822)) (q (w 0xc03580bb0e4e 0x943be87b704be 0xde01b814f0032 0x53c035819f0031) (w 0x4e43c8406b806e 0x1ac05ac481020e 0xdc0a78019004a 0x313417d8b6e806f))))) (q (q (q (q (w 0x16041be8b790af2 0x17ac2d985ef0f4e 0x19a4336882110fa 0x1cb43d987ad18da) (w 0xdc25a8053004a 0x166c0e5406b8032 0x2ee25a80210072 0x5340f1828906fd)) (q (w 0x1d4209cc39f0ce2 0x4e43f785d30606 0x14c25e8139873e 0x1ac00c8037096a) (w 0x12d4029836a80d7 0x14e0358019006e 0x14c035c6e7026d 0x54a029c0370032))) (q (q (w 0x7ca0a7c30d0272 0x12f40a7859f0272 0x14c00c8037096a 0x4e41a087b68273) (w 0x8642ee413980a6 0x13a41e28b2d02ce 0x12d40e680d71412 0x174c1d58e2281af)) (q (w 0x81414782890fea 0x1acc381814d03c6 0x151c25e87270ce2 0x6401b813901ae) (w 0x1fca0a7c0530476 0x53c0a9c7e70376 0xdc029813901ae 0x2bba09cc23b0032)))) (q (q (q (w 0x243c512814f864e 0x35c50483c5063a 0x4e409b8c2d039a 0x9439680530176) (w 0xdc11d8019096a 0x14c001809280a7 0x4da049c0370032 0x9439680930052)) (q (w 0xc09f80370032 0x10d443b402980a6 0xf1418e890f144a 0x4dc0e680d71412) (w 0x4fc00180290126 0xdc39684b500a6 0x9600c823b004a 0x92014ca1b166d))) (q (q (w 0x11d465d4037966e 0x2cec29a85d680a7 0x6a049c5a10552 0x118c19385db121e) (w 0x13bc59c401b8a6a 0x2f04100850c8177 0x8ec39a8b3b1266 0x940cb801b006e)) (q (w 0x35e63687b2806f 0x70a09cc535166d 0x34142888a73069a 0x153a014c0290272) (w 0x201c5f1413983d2 0x135409c87e31676 0x1c9c374823b165a 0x13340c988f08273)))))) (q (q (q (q (q (w 0x4e20acc4ef099e 0x341429a81590a36 0x1cd400c80250273 0x13b45be886e82b7) (w 0x2a0c5968513069a 0x5a40b285370386 0x8ec014815b02cf 0xa601b80250032)) (q (w 0x2cdc29a82ed0ba9 0x2b84156415b8b42 0x15a42c085d50bae 0xb2429a80d70402) (w 0x199437c815b166e 0x12ac012872701d6 0x175c5d0892882b7 0x8042b485810baa))) (q (q (w 0x14dc59b80d70592 0x3ac0ad86650df2 0x56e25580250e4e 0x1cd406b826f0141) (w 0xdc014801902b6 0x3ac37c87270cca 0xdf403c402986ca 0x9401484e710e6)) (q (w 0x24c0b540298032 0x146c63881e71c8a 0x234c56686e90386 0x2cb426a84ed0e4e) (w 0xde001844902b2 0x9400c813904bd 0x9411d803702ce 0x9201bc0290032)))) (q (q (q (w 0xa40018bd504ae 0x514137897a80f3 0x95a049c25f0032 0x184a029c5a100a6) (w 0x3ac37c85690676 0x5ac29b8c9c8143 0x233405085811c4e 0x1be403c809300a6)) (q (w 0x9401b84ab01d6 0xde014825f0032 0x14e001844904ad 0x14444c580471395) (w 0x95c29a8a4f1436 0x2ec50d8158808f 0x2f241a68b3a8127 0x24c541816b0386))) (q (q (w 0x640128053008e 0x892023c0290006 0x14e3ee826f0dee 0xdc3d6804700f2) (w 0xde014825f0032 0x12ac59d801b0141 0x23342c08da908fa 0x14bc4398bdb19c2)) (q (w 0xc12f803709ce 0x6e00c80250052 0xa64e185351a09 0x5940e18ab91659) (w 0x36ec4c540298052 0x65c07682ac806f 0xdc4e18c5d19c6 0xde012801b08b6))))) (q (q (q (q (w 0xdc59f83271385 0xde012801b08b6 0x11e01289c30035 0x1e601284050035) (w 0xdc25580a10e69 0x11b429a85d50b02 0x640128029008e 0x6e03c801b0476)) (q (w 0x6c014c5451a09 0x25c59b847c806f 0xde00c8025006e 0x114c19385390261) (w 0x10fa01bc01b006e 0x1fc42b680cf0742 0x11e07586f90402 0x11a03cc0230ef9))) (q (q (w 0x24e255819d0a1e 0x28600b832d0929 0x16245388c450bc1 0xc3401d87c71016) (w 0x64439386b30cca 0xeb42b484810caa 0x3ac37c82010ada 0x9459d8a268077)) (q (w 0x35c083803a81af 0x151425582b70142 0x6c01b8b370e6a 0x2a0201dc23b004a) (w 0xa7c49240d78646 0x142c5ec8a9b136e 0x2cdc04b84e701ae 0x6401280370076)))) (q (q (q (w 0x185c0a887668077 0x1eb43dc87a700f2 0x51400d80930f66 0x6740d880471d3e) (w 0xdc25585150142 0x11e01d83270592 0x14fc1008a3f0f4d 0x3ac37486f90ada)) (q (w 0x20fc1d0830d0e4e 0x1f944958b5d0006 0x6411d80470a36 0xec01b84ab0036) (w 0x29641f98198806f 0x1d1c55b8b5114c6 0xb3419380371af6 0x64012803b0592))) (q (q (w 0xee12987f4806f 0x97c06f826f0a45 0x1b2023c0eb0df2 0x6c081406d888e) (w 0x64023801c80f3 0x2d439840478036 0x1e40238093823e 0x28601b80478036)) (q (w 0x6c06bcb3b0575 0x2845d58875006e 0x129206fc019004a 0x1b43aa411f888e) (w 0x2cec01d809d0ea6 0x21d406f87350402 0x12f427f83611756 0x9405080370036))))))) (q (q (q (q (q (q (w 0x78c00f406d8032 0x9bc23e401f85b6 0x1be400f840d0e6a 0x1fd43e587e901d6) (w 0x6c01280190f72 0x7e03680a1006e 0x1b63c2870d0fb9 0x7c44f819b0f59)) (q (w 0x21d412b401f806e 0x52c05a40df8006 0x11f439880530273 0x7c001825f01be) (w 0x9400c80370142 0x25c06b401f8036 0x1e45d588750036 0xea01bc019004a))) (q (q (w 0x249a01dc2011676 0x129408f8753007a 0xf471687dc807b 0xdd433280cf0e3a) (w 0xec147809d14e2 0x1cd455b84ab006e 0x25940e381e10392 0x37945d588750616)) (q (w 0x1e404b888f0a66 0x6c00c80250476 0x6dc0d44037803e 0x6c01b803b8e62) (w 0xde00d8731045a 0x9401b831b0a65 0x2fa01bc01f0032 0x1204034808101f2)))) (q (q (q (w 0x5c67080630012 0x1fba01ec0370e62 0x1cc409c87f50cae 0x36fa029c0370036) (w 0x223c299830b185e 0x64012803d00a6 0x38a414a403d803e 0x25940e48ab7119a)) (q (w 0x223c2998de50616 0x7c00c8025008e 0xf601e8037027e 0x4742d480cb1ae9) (w 0x2adc4668295073a 0x14cc6f2830b0392 0x4fc01e8053111e 0x9400f8169006e))) (q (q (w 0x1e200fc01b0032 0x9400f80191332 0x9412a801e806f 0x6c049801b006e) (w 0x2d7c5aa401b806e 0x8ec00c80250036 0x2d7c127830d01b6 0x8ec00c8025096a)) (q (w 0xec186401f8036 0x9400d8b5f003e 0x2ab200fc23b0032 0x101412780bb029e) (w 0x12d45af801f026e 0x6c11d8019004a 0xef41a382ce803f 0xb340144037800e))))) (q (q (q (q (w 0x2d5c10c83c702d2 0x93c4be80370872 0x4c201bc4b516be 0xa201dc33301f6) (w 0xb3c27685f102ca 0x73401d8a25064e 0x28ba014c4b516be 0xf1c10c82cd02d2)) (q (w 0xee25a843916ae 0xec002800704e1 0xa415b4007896a 0x7c0018037000e) (w 0x8ec00c802516be 0x1d0414d40078036 0x9400d84b5000e 0x31b440040078032))) (q (q (w 0x6e0d688088033 0xa2414580a31b39 0x1aa40158bc503b2 0x1cf416181a5178e) (w 0x1954100819111a2 0x7a412f80070902 0x3140ff878a803f 0x1aa45e280cf0572)) (q (w 0x80400f8801178e 0x1c24088d10e62 0x8ac3e7401f8932 0x1c11d88e70496) (w 0x1d444014025803e 0x7a41874029932a 0x120446880ef0052 0x42200dc01b000e)))) (q (q (q (w 0xa63c587870bda 0x28fc38d851b17fd 0x257c2c080f3050e 0x1a741878e2308fe) (w 0x16fc00f823b03d2 0x1c9c38186e90cca 0x241c350848111a2 0x1cf439881a504be)) (q (w 0x2b6a015c0070036 0x1fe401bc2910572 0x97c39e80290056 0x1204468801b027e) (w 0x6e00380270e62 0x18cc31684b11b5d 0x141a014c6270c52 0xae0d2898f062a))) (q (q (w 0x236c42f80a300b5 0xac28f854901d2 0x1d4423f84df07a6 0x8944c9848111a2) (w 0xbc06381be8057 0x142426f82e10a3e 0x19fc25885b5197e 0x1a8438186090d86)) (q (w 0x217c1128993120e 0x7640ba816f03d2 0xa2424088d1034a 0x1c9c332895f0516) (w 0xae015871a805f 0xa44a6847902a9 0xa2c01780550056 0x5bc0ba828d0512)))))) (q (q (q (q (q (w 0x7a40ec895f10be 0x199412f84bd0b7e 0x264c24088d10e4e 0x1d0c39e81a5044a) (w 0x7c00d80270e62 0x6ca00dc0070932 0x2f3436883a105a6 0x78c6e081f503ee)) (q (w 0x18443a8825f0572 0x6c39f40298902 0x146c5fa8ad88037 0x264c1cf8801197e) (w 0x12ac00f8731044a 0xae003801b004a 0x4f402789a50585 0x4fc11d83f5056e))) (q (q (w 0x21e457d80cf11a2 0x2b641438dc103ea 0x8944c98cbf0a36 0x184439e80250956) (w 0x1cc4003802b0902 0x6e3a2801f0036 0x202c012c9a51461 0xbe0ba82428057)) (q (w 0x6e39880250035 0x105445382e5164d 0x40c03f801b003e 0x27f45f680c0804b) (w 0xa1c146872b08e2 0x27f4056403b92be 0x1cb401d87751222 0x7c09f8731004e)))) (q (q (q (w 0x9400d87270cca 0x146c53e403b800e 0x2f7c1be893f082a 0x4fc00f803b0b26) (w 0x9400d87270dd2 0x2ac017401b8e7e 0x965188744803f 0xac00d873103d2)) (q (w 0x133a00dc7310036 0x119c201402b83fa 0xee69588e0805f 0xf63a1817f0e71) (w 0x180c4a881e30dd5 0x90c111806f0156 0x5dc23f84dd047e 0x1c0c3d687af1c46))) (q (q (w 0x11e24086550e4e 0x1cea029c2910e75 0x234414c82b915b6 0x9cc09780470902) (w 0x1c01e873d04be 0xae456d890a808f 0x32fc0fa838c80b7 0x1754143851b0d52)) (q (w 0x16042d940638bb2 0x6ca017c02f00c6 0x2f3436883a10602 0x1e639387031c46) (w 0x7dc03c80290f7d 0x2fec35481e303ea 0x2802014c73d04be 0x18340b684e90056))))) (q (q (q (q (w 0xa1c15c89150dd6 0x1c0c2a3802f0052 0x12f411289930e4e 0x41c14a873d034a) (w 0x1a8413980470e62 0x1c01e801b120e 0x8ec01d40298e86 0x1cc2015c4810caa)) (q (w 0xa43938665040e 0xa1c029402f8e86 0x11c423f85810bb2 0x5dc31a82368077) (w 0x16c3548afb1d0a 0x9cc398803b0e7a 0xbc09f881f04be 0xa4240865511a2))) (q (q (w 0x266a01dc01b000e 0x32fc45384a10a36 0x2ce4255873d00c6 0x1d4423f84d50b02) (w 0x264c01d81070746 0xc09f8007044a 0x9cc014802f0e62 0x2c5a001c7430036)) (q (w 0x8ac6088485166e 0xa6473824b0452 0x2142017caaf09c9 0x262201dc1a103c6) (w 0x14ec0c98b3b166e 0x133c56b8d31049a 0xbac44a403d89ce 0xac39840478ba6)))) (q (q (q (w 0x1c11d84b70052 0x11c39c40298006 0xae001801b0052 0x6c01588450051) (w 0x4bc396402b8006 0x97c240865514de 0x11e39882010056 0x14e1648a9b165d)) (q (w 0x164c02989c304ad 0xac01484e7008e 0x1e02001c01b0006 0x8fc121829703ca) (w 0x1c9c33282bd112a 0x2ea2014c4810caa 0xbdc1bb82d11696 0xc3a2402b92ca))) (q (q (w 0x1c9c33289f7008f 0x1afc3f040538e62 0xdc3ff405b8fda 0xa9401bc25f027e) (w 0x234439e873119c2 0x14c00380030902 0x14c0d1801a80c7 0x9ac3db407980c6)) (q (w 0x2012040c0030f72 0xa3c088409384b6 0x4fc0bb8093006e 0x1204468873b04be) (w 0x14c00380030102 0x994742403780f2 0x2584398873d15f6 0xc00d846b0ae6)))))))) (q (q (q (q (q (w 0x18c01b8079000e 0x1baa01bc053027e 0x18e0b78751031e 0x1b4434a83010935) (w 0x21203cc1e31812 0x38c0ee4081951a 0xc0c040816f0486 0x1e45fd85c31162)) (q (w 0x1954468842501da 0x388c48386a10902 0x1c0c2d9858b0b1a 0x2a3c02f40798e4e) (w 0x2ac051833f018e 0x90c0ee81a70956 0x61c0b78063165a 0xc0c3b98bfb0102))) (q (q (w 0x162c03c87ab167a 0xf6c2d984d50b1a 0x743d681451c46 0x12f42a3823b0f72) (w 0x1c9c3818027006e 0x1a84240865511a2 0x6c1128993120e 0x1cf412f813f0006)) (q (w 0x333a00ec053000e 0x78c3b98609058a 0x17e3548bfb03ee 0x1bfc27182c50b1d) (w 0xa2c14486090da6 0x388c2d9806300be 0x69439387030fea 0x45400f890c80bf)))) (q (q (q (w 0x2bec30486c30962 0x311c00fc1e303ca 0x2d402f8a31051e 0x12f42a3801d034a) (w 0x184432a8027006e 0x97c001801b0902 0x7602980070e7a 0xa3c6238107003d)) (q (w 0x20443c780cd1462 0x12f439e801d0f6e 0x184432a8027006e 0x97c00380030902) (w 0x46416c401d80a6 0x1aa439b8c4700e6 0xf342a081a515f6 0xdf44ea873d0e66))) (q (q (w 0x198c0f0884911ee 0x1cc405a8047051e 0x18443938665004e 0x4fc483868b0902) (w 0x74653805304be 0x6c0038003006e 0x7e6078a0a803b 0x146c65581e10049)) (q (w 0x8944c98731197e 0x8ec45b84ab0e7a 0xdc00380030036 0x1e3978003803a) (w 0x6e00382b504e5 0x126200ec2b5000d 0x9624c804119c2 0x2410a83c510f1))))) (q (q (q (q (w 0x106a013c00d002e 0x2bc451e84c9136e 0x21e44f9824702d6 0x164c5e5802713c6) (w 0x940998744806f 0x167c39883730972 0x26c1d940478972 0x2cdc59d87350eb2)) (q (w 0x17dc1be844117d2 0x1d5a029c7ed0ba6 0xecc188809b0db6 0x2cdc59d873516ea) (w 0x174c220837d17d2 0x17e00d80250bee 0x17c031c1890fd5 0x8944c98053034a))) (q (q (w 0x16fc02385470b5a 0x14e398801b004a 0x12a02fc0470e79 0x174c220837d17d2) (w 0x18c00d80250bee 0x16b4112899300be 0x942df80470a8e 0x12e02987310036)) (q (w 0xe2c0328b370bf5 0x1b6c39d4053801a 0x14e0d280530622 0x13c2ad81e11125) (w 0x12b45da84c10a36 0x17e0d280eb0d8e 0x2bec6d880131ae5 0xa3c604847717fa)))) (q (q (w 0x17c3ff810b0aea 0x694029800900d2 0x1c00687310e7a 0x12c023801b004a) (w 0x16c4024013802e 0x16b40c487fe80a7 0x7cc02983730036 0x942a382251326)) (w 0x4e02580470026 0x267c266824911e1 0x139c10989c50976 0x479756))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,1523767),(3,1523894),(6,136903090692231),(7,792375328036014906303717367863),(8,37480943641132247355310118),(9,569520125554963148602962346015),(11,14698537099),(12,1441283837858234400),(13,2031802),(14,1523871),(15,9187564043222957957152),(16,1058472920454586482),(17,1008919578711162911),(18,16107823262),(19,9335174018014664646770),(20,37783137981844985397690400),(21,7261726632733512506316498951528486),(22,76473450484247536100712480),(23,36271907132028932963270696),(26,42041866001037801908814889798954762354),(27,626472924144790103237689008242),(28,1058472920454709362),(29,1360145918250639405),(30,9335174030110903517366),(31,139102985855008),(32,123708950954017),(33,131955220398112),(34,15828391912503484620832),(35,626472924403044525217425055859),(36,995415378846400626),(38,139104395567159),(44,69823103471670753166090262),(48,4766908537161725260207902129643542),(51,5801351044659167882822575827714079),(53,1139539913844990066),(54,67707889390472838192259104),(62,596758131850869347945742254194),(63,16644964384),(67,950359589014364275),(68,8486470661086244921458),(69,1121523315238363278),(70,623996742093032377857737351310),(71,508963939007725600),(74,465521978768795551508016021619),(83,139103053766689),(87,136904298446881),(88,8523413693780991590534),(89,4612230971576566300687),(92,968389382498361479),(93,9187519004480456212649),(94,391843406298734606),(97,83566574952471),(100,12987593325152213671968),(104,9335110974218226491506),(105,50033080918045),(106,238052656504864),(108,409845160357314579),(110,76473745654668521144508530),(112,10604478497),(114,27202970889757340920266758),(115,16644022387),(117,420),(120,131953609588768),(122,9298194960917522554912),(126,1121528263039909912),(127,986399381619105906),(128,1657454962584191024),(130,968390482211733654),(134,96723363439837994205577246),(135,4766908537162942745316768503562271),(138,58830448975883),(139,132501754617887),(141,279803768539710888565767659547),(144,34458333727990772299718682),(145,139104396075040),(147,9298140911124588642336),(148,1288047087694594062),(149,23576710133417695275835402),(150,66196436765371994835517471),(152,76171182131347190535766170),(154,2914833282518483197974),(155,1058472921126355058),(157,886458763679773548575596142614),(160,76473708761182573486997692),(163,76170591488721168286089246),(164,1121528813870309425),(166,491552),(169,9298276029017134923808),(171,1080990366620844071),(174,8080367521303252688919),(175,37783396483989136042491944),(176,16912957472),(177,222104838832168),(184,127248593081348227099713558),(185,13208413748962376736809),(189,2332742040212665789989130447609878),(191,139096341880864),(192,238051180077078),(193,9150666050928169631776),(194,9298240006267967348906),(197,891425031574052344718489616454),(198,32040334510305874335195159),(213,1085496717980688557),(217,188022327492678),(220,8671005666267541135474),(222,189339732056234169475359094951470650252171716617093152),(224,7600878300364150136858),(231,138554573168781),(236,166033839439910),(245,1139543212648161466),(248,1040445322906222615),(260,8523382168583600185458),(261,34456525915544701768908806),(262,5132063720829772909830683879923826),(263,102816485367922),(264,47832447057951),(265,1139543212648259791),(266,100617327632498),(267,1017931725836279922),(269,76473450479741743960539250),(274,416),(279,606659232653117013927694352498),(284,1693419988130259017),(288,8670956117324985417866),(295,9298240006267967594703),(296,76473450461718548955234418),(303,704545),(307,1080977162414317583),(308,4868347819559981494851483379941398),(313,16644522142),(316,9335156003616356540603),(317,11437499269896189689875),(319,299615948062349128209399414863),(329,8523413693780991590568),(334,37478951172067865624117276),(337,193520556802080),(341,76473708761182573151199346),(343,1121520566727778418),(350,21475328032),(352,21475229728),(377,1040453024588947570),(379,1085484072321990798),(382,126458200121478),(383,9335169526511544615120),(388,1121528814138876018),(393,9335137998015014060238),(402,1657439569421631536),(405,9150643533480057020530),(415,1630361895557537869),(417,8892389116448727548018),(429,9335174026811562729586),(431,3209981187697836023822),(433,4206132396422405898246),(459,29319808788890781904789527),(467,1058472919313989746),(471,1585320401323032608),(473,8080110801279542091798),(474,8080110801281085603871),(476,120410819158130),(479,120410953375858),(482,120410684416114),(485,8043748803866770071667),(495,27447951409),(498,623994626251401542333050617880),(499,188022327394326),(501,1540278906820018198),(502,188022327492630),(504,17594266599438),(525,8634071641874446803142),(529,1771058585456223633422),(531,68725986557981),(532,216190376380383246),(533,2029367045683685801998),(535,8389599347),(551,1824026575072108616),(553,1085496717980950733),(567,3691397142),(576,432),(579,43432857034778),(581,424),(588,1966112),(590,17594266632214),(601,4206335084793312657414),(602,129208120270962),(604,15436898419),(605,15705333875),(611,1010267275345448851108805279782),(657,1008926173902356513),(673,1058466322847948881),(688,1135043460707532914),(698,68723436552224),(701,134154512908402),(703,124258908258418),(707,8195009592078595304595239553302568),(714,136905641074802),(729,25233924212),(732,515045622238861879591110434838),(733,1139543211641364653),(736,4612212999513684181024),(738,1711436585663037532),(739,1711436585663037500),(742,3691298838),(744,1139531665762771132),(753,68725986689053),(760,8671014676762847412338),(762,4169401053255070638102),(767,517972787932479526),(770,222652312666118),(771,224851335921670),(773,3449143),(777,63779392733266),(778,1040449725315334286),(781,3383583),(785,3514655),(798,931007081019862663705517760542),(800,56628540162062),(802,4169432579003291844622),(805,3383607),(807,936862535235387526),(809,563016481593065532),(810,3547447),(813,1008919576832491553),(815,1612345298024710199),(823,3547457),(824,8120565792),(825,28110587807869520008265734),(826,1017933926738837618),(834,1139539913509396685),(836,3481935),(848,3514711),(850,13356005721448725102666),(856,10551929453568162258970),(859,66196141802114400741752854),(860,563012083009585200),(863,68725987041312),(867,3449191),(868,508936997818384416),(878,68725987049504),(887,11807055750386759901216),(888,56628540211214),(890,31133049948876931300982798),(892,3449203),(907,1288072926217846806),(911,132506251927705),(915,413),(933,1585335794820972573),(989,34456636623030742931537938),(999,9335174029561348718773),(1003,1288072926284996630),(1021,123155906789409),(1035,2941249),(1036,9150621011627119288416),(1042,1058473471284658290),(1043,14430077081),(1056,3481959),(1063,3547423),(1064,1360143716006101034),(1073,842271545871089778),(1077,963857191877664907),(1078,3579028655864109285390),(1082,9187564045424532250829),(1083,1013430877135569050),(1085,1067469673812541582),(1086,3514721),(1088,9335038905074752634913),(1089,1085496717511106767),(1092,1657393389933256784),(1095,1121528813870252205),(1096,29058531360),(1098,393248),(1101,2029313002488157388822),(1106,9335065914028267380889),(1108,1139531116141191322),(1109,3481903),(1111,986406529451647123),(1114,1139528917520367730),(1115,76171514199766513923932342),(1117,4464634540572782411798),(1118,9187564043223428407410),(1119,1139543212648169641),(1122,3449175),(1124,3210048751038095417370),(1128,3547439),(1129,139103053766856),(1131,3416445),(1132,128105185640615),(1138,27505091709235301881978902),(1140,1062978720179241074),(1145,1504245711217672223),(1148,131956429406289),(1151,911200040096166688525549699102),(1153,131951998935070),(1155,428),(1156,138554572242993),(1161,8633787858466026315806),(1165,9150670557827942449320),(1169,3481969),(1174,1693422187489157224),(1182,113808983597131),(1185,9187564043226247192749),(1187,8855491084563197567006),(1191,1918659564040838266886),(1192,3947837442596651810822),(1202,132505379938511),(1203,8855364983771751915550),(1210,1139543212648317098),(1211,1035951071812124711),(1215,1139531116342493384),(1216,10604445729),(1218,9335038901779036323954),(1219,3481963),(1225,3416427),(1226,9150666053128802877545),(1228,1121528814138876129),(1234,1966129),(1240,123709890977992),(1241,1085496717980836020),(1243,1810641),(1249,16711950540),(1251,138553095626784),(1254,123709286916303),(1256,1139531116678127770),(1260,1139531116543623282),(1263,1017933926604423282),(1265,1139547610090717298),(1267,1139547610761887858),(1270,118211594494102),(1272,120410617782426),(1274,15101165721),(1284,76171477279255118197964914),(1285,1121528813870252208),(1288,76170591758938245439946782),(1290,1040449725517127830),(1291,1139534964968824946),(1294,1085494518957400233),(1305,124259109585010),(1307,114363102478471),(1308,968389382498762887),(1314,1121523315976364201),(1320,1008919576832638991),(1327,75263897376242569917702327),(1328,9298140911124588765262),(1329,1058466873409683661),(1335,1396163716932059167),(1341,8670983144970466771151),(1344,1121528814205984976),(1346,1657391190910009385),(1347,8634112154473641828406),(1350,224858516987944),(1355,15168348274),(1356,8486322015906839584791),(1357,132506722214088),(1359,66528037625888),(1366,9187537018878160076914),(1369,15054128499941815476256),(1370,1013430325232271517),(1379,120960977616923),(1385,1139543212648267957),(1388,1139547610761625714),(1400,1139547610493157490),(1406,4868347819558284349343113641451546),(1413,127008761258150),(1414,1139540462862295195),(1417,139104396075209),(1418,108203325485551235583762487),(1420,986406526230118514),(1421,1139534963089514610),(1428,139100906021032),(1432,1058466323184050376),(1433,12618090908207934595091),(1434,1085496717980852429),(1435,16711868620),(1437,16711778457),(1440,1612416773058781282),(1442,1139547610493149365),(1443,1139539913106481325),(1451,8338910223695174844530),(1454,130306826453197),(1455,9335174026812368273522),(1457,8302021239149329752179),(1460,76473745654662473360932978),(1461,43432857034774),(1462,4243233078744013463607),(1465,1044962122311327951),(1467,8892389116448727556303),(1468,1099007517198532722),(1471,1058469622188793970),(1474,13651153627726985224245),(1484,10551929453568162258958),(1487,1058473471284396146),(1489,53332421115933),(1492,9298244509318241714379),(1493,1121528813870309583),(1494,1058460275534569670),(1496,76171514199766512648708300),(1499,139104396075212),(1502,108203325485551235583762470),(1509,1121530463137489065),(1512,111834161457776018038775858),(1515,1139543211507310793),(1521,63228026216470),(1527,8670960626971792859293),(1533,491568),(1534,26038665265),(1536,1824007878944710662),(1540,27112407089),(1546,126456051400746),(1548,13825720335),(1549,126457998794886),(1550,1441290985154633760),(1551,1085496718316396658),(1553,1040448076048335047),(1559,1008921229322182856),(1566,1040455772025569414),(1575,1040455773166624934),(1590,21475762208),(1600,1139539913509134509),(1603,224308023312483),(1616,13577920593087473442864),(1619,9298244509318174744777),(1628,990912328639144093),(1646,1085491219281461263),(1648,15033679905),(1651,8855364996965891448886),(1654,927841589400092687),(1657,1441220608355901472),(1664,9298276032309361516649),(1673,9150404784419448447030),(1675,1058466323049701515),(1679,8486430102296889712670),(1682,1035941176207327271),(1685,15436529703),(1700,1117019163639873575),(1703,1396163716931960863),(1717,1837537373954220104),(1724,1085496716705767594),(1725,1085496717511073962),(1728,1751930493697449994),(1743,16624648679265192862998538),(1746,1121520016233332893),(1748,9335174032310597722319),(1752,222653185146895),(1761,1139543212715114672),(1778,1121528813870096557),(1783,10551929466762301792281),(1788,8855256872091256086551),(1799,1445703312833036319),(1800,3579060193707025547295),(1806,2029376062228789387274),(1815,11544100917),(1819,13208386729564038815799),(1830,9298275991627162722397),(1836,9298140900131283918875),(1840,9150666051479267893455),(1843,1058470170803527819),(1848,1040455771018895529),(1863,128650578813027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x177a025c875176d 0x14f44478de51b52 0x12c25d8a4502d6 0x2d140238bd71536) (w 0x4c0b08bab09ce 0x4e00d8007004a 0x106a023c1eb0049 0x2a5c60d8b6912ca)) (q (w 0x2f5c02384b713c6 0x6c003800d004e 0x120406a8745004a 0x2a02013c0130e62) (w 0x16545d8896516ba 0x37410a83c50af6 0x11e00680170012 0x2bc45eb83d514bd))) (q (q (w 0x11c5d584e7006e 0x39640908804806f 0x78400f40038006 0x1cc4001857500da) (w 0x307c0038047006e 0x4c00d8025004e 0x4e5d483768007 0x7ba001c0030e59)) (q (w 0x266450584bb1ce2 0xbf4327401f9286 0x940018391080a 0x9e00d8007001a) (w 0xe4400d8007003e 0x8ba00fc0250006 0x5f45e5806510d6 0x21ec0b58a1d04b2)))) (q (q (q (w 0x22f420c89c3069e 0x2eac4a18a81081e 0x1c006801f004e 0x9400183910036) (w 0xc0208ce10007 0x37bc3944003803a 0x360578ce0800f 0x1ec089401b8036)) (q (w 0xc011401f8106 0x9613984050047 0x1ccc4838623000d 0x106401287350006) (w 0x6c396802304e6 0x109c3e54003803a 0x156a003c7bf0ed2 0x1afc3d2401b8a62))) (q (q (w 0x8e1318002803b 0x200c40289951259 0xa012c7270e06 0xa840014027841e) (w 0x11e0d78002806f 0xa025c8630005 0x9f4001405381ee 0x17e142800280b7)) (q (w 0xa031c2a70005 0xacc00140658562 0x1b6140800280d3 0xa039c2830005) (w 0x9dc001407984ea 0x20607f800280f7 0xa041cb470005 0x32e40014085961a))))) (q (q (q (q (w 0x25e68b80028127 0xa7204dcb1b0005 0x8c072409d8046 0x2b659480028143) (w 0xa05ac0230415 0x9e400140bf9cce 0x31664080028183 0xa063c1ab0005)) (q (w 0x85c00140cb956a 0x60118000819b 0xa06ac5bb0005 0x229400140d797de) (w 0x376457800281b7 0x632001c0950005 0x8c3dd40958046 0x8e011802881bf))) (q (q (w 0x1bc0388a870ad9 0xefc2b04029813e 0x234c2e8897e80df 0x9fa038c9ed020a) (w 0x1dfc3c3878f12ce 0x344c2b340e38f16 0x1dda072ca870f4a 0x62a074c0631746)) (q (w 0x3b66c0812b0d9e 0x12b40098b4106f1 0x3be0bf87c88027 0xaf2079ca6f0f35) (w 0x340471b40f79c1e 0x3e63d287ff100a 0x3ee3c581571a9d 0x3fe0ce89a51829)))) (q (q (q (w 0x2561f880950251 0x182c397800f0e75 0x122c07586651156 0x21dc3fd400f8e4e) (w 0x29c043805f00c6 0x5c2031c13f1102 0x1e3a043c25f0152 0x3c0438787162a)) (q (w 0x3ac420860b01f6 0x97c39780630916 0x17a031c0ff0932 0x6140e78003003e) (w 0x12e40a1872b0a26 0x328439d4003827e 0x1c9c374851d03d2 0x18f4001802501f2))) (q (q (w 0x126412f872f01f6 0x3ac38188410c16 0x3fc03187270916 0x7e0fc823e8007) (w 0x1cbc12f8d2b1a9d 0x1262012c0eb0c16 0x36c2001c003001a 0x36604823f0406)) (q (w 0x214202fc0110bfd 0x122c4558641001a 0x36075860b003e 0xa405281e512a1) (w 0x188c1f886f1012a 0x182c00f86f9120e 0x74c44a406381d6 0x36006806380c6)))))) (q (q (q (q (q (w 0x1cf2043c9b3176d 0x5dc031817700be 0x1cb439785bf0e76 0x17e00184b9010e) (w 0x7c12180511c39 0x188c4088671012a 0x5dc075860b120e 0x241c311809480c7)) (q (w 0x90c04f80b2810f 0x182c0bb84ff010e 0x3604121409581d6 0x182c00f867117fa) (w 0x18a053c05101d6 0x1d0c27f805f012a 0x1ff421787fe812b 0x16ca04ac05f012a))) (q (q (w 0x25439640f98e06 0x367c0bd40958e5e 0x5cc00881a70342 0x210440284ad0bfe) (w 0x182c0bb801f0916 0x5cc0b1401181d6 0x69c0d084ad0c0a 0x19040438029014a)) (q (w 0x1be4245884107e2 0x3ac3058177003e 0x69c30384c681ff 0x190401480a5031e) (w 0x3ac37c83f10de2 0x122c42081770986 0x1be401480b28207 0x4412180ff01d6)))) (q (q (q (w 0x1d0c0bb80eb0c16 0xa62c180f88023 0x1c9c00887fd0ffe 0xd2433940118e5a) (w 0x411086530b8e 0x542ff40f980ee 0x4a408a80f902f2 0x1c44483862307e2)) (q (w 0x8e407586f90ad2 0x194a00ac7270e06 0x181c3cd82211ad6 0x144676808d0002) (w 0x1dc00a804f00ae 0x344c3cf85690472 0x3943d28a870f46 0x1be4008879d0ef6))) (q (q (w 0x25439380eb0e06 0x1cd2000c05f0006 0x914008c0a9166e 0x56075860b02ee) (w 0x130c1808d4f05bd 0x90a03bc1770cbe 0x5dc075860b0022 0xc00089b30e76)) (q (w 0x40a046c72d0972 0x1da04ac087095a 0x80c303867f1d1e 0x210401582cd002a) (w 0x5dc075860b0916 0x14402e8057009e 0xc040768242802b 0x1f0c2568e370bfe))))) (q (q (q (q (w 0x25402e8051002a 0x21042d6854702ee 0x1cec075860b0916 0x63c0d0802e802b) (w 0x184a017c6f10c82 0x11842e0843b0742 0x28443c281470a06 0xdec1be8cdd0622)) (q (w 0x261c420802b0026 0x244c3c887890916 0xbc60c804f0f0e 0x197c1688301170a) (w 0x1e4448981771c6e 0x1be400a87870f12 0x23424580eb1082 0x42d6805f0a8e))) (q (q (w 0xc08b872f0006 0x22ac0ed40018e5a 0x27c13d40038916 0x7940f1894f0027) (w 0x21c02b8051112a 0x5dc27f8001043e 0x1cb439d80eb0c16 0x3439640158e5e)) (q (w 0x54006c73b02ee 0x45c39640158e5e 0x3c39f402b802a 0x52017c4ff0056) (w 0x24f43bf4025804a 0x1e445b686a51112 0x1cfc01287891226 0x122c4c387270dd2)))) (q (q (q (w 0x1bc4027825f0056 0x54397802f0e76 0x1cbc6a7825e804b 0x9448180eb0c16) (w 0x54397873b02ee 0x4c30240258056 0x13640b182dd0f1e 0xec2ff81a7177a)) (q (w 0x3ec00781d91c6e 0xdc39d87cf02ee 0x22ac420860b004a 0xac017848b01d6) (w 0x87c00a825f0e5e 0x2cc3a140018002 0x2cd40088063001f 0x127404f84ff010e))) (q (q (w 0x2cc20687c88023 0x1cd400887cb0e9e 0x12740548099013e 0x33c243873b010e) (w 0x1cb425c84ff0002 0x4e09d83ea8023 0x4624c80110e5d 0x126425c807312e9)) (q (w 0x1cbc00680010022 0x185463687c4801b 0x127435880910e6a 0x1c9c332805d009e) (w 0x3982008c481109e 0xc942dc40158116 0x11ba012c7270dd2 0x15c028894f03f2))))))) (q (q (q (q (q (q (w 0xfb2015c16f024a 0x94290802b00ea 0x1a842e681d503ae 0x1cd439f8125120e) (w 0x4402784bb002a 0x19941338019001a 0x1ac40f840118e4e 0x56240884f093a)) (q (w 0x1f2405381d50ce1 0x754121401980ba 0x5409282c1004b 0x1954008803d0032) (w 0x3439384810cca 0x253a008c04f0976 0x146c28380331c5e 0xaf427582871b86))) (q (q (w 0x1340b681d1099e 0x660f281e303c2 0x640ef801f12a1 0x12ec24c889503ca) (w 0x264c32a87270cca 0x2344052809f044a 0xfc4240884f0252 0x1cb400680110e7a)) (q (w 0x1bbc21440118e5e 0x126409180108033 0x7e05e87348023 0x120444a86550049) (w 0x30242578b848057 0x2022017cc010d82 0x225448481e90052 0x52444a40338e4e)))) (q (q (q (w 0x8f42b64037803e 0x12ac0ce83a103be 0x23442298d7b13e2 0xf607586f90902) (w 0x209c3b0842f0ebd 0x7e42c3403d807a 0x34c60082bd013a 0x1f9a02fc7e91022)) (q (w 0x1f2a014c029005e 0x79401e802900be 0x4a444a80cf03c6 0x294311866f0df2) (w 0x120439380eb0132 0x13fc25e83f1120e 0x440068037003e 0x7e60c872d0932))) (q (q (w 0x26444a81e901f9 0x241c3118b990e6a 0x440198c1907e2 0x22dc07387448053) (w 0x4400680290976 0x1d7a00fc72d003e 0x2eb430988270b06 0xf5405889650956)) (q (w 0x28541e583e50742 0x1cd45bb82f11756 0xfc404880990152 0x34008801f0932) (w 0x54092802a8053 0xa4027800d003e 0x242a183ae802b 0xa600b80611c9a))))) (q (q (q (q (w 0x313c5b981950525 0x2a402c87f48057 0x80c059402f8e6a 0x19543a183b301e6) (w 0x1cd405483f10902 0xac01784bb0056 0x2322017c4bb116e 0xb3c16883d5158e)) (q (w 0x329c5b183791362 0xfc4027802f0722 0x12ec01587350152 0x1cdc06c800e805f) (w 0x22dc1f8802f0e8a 0x1cd405480110932 0x7c00a84bb0056 0xf7a006c72d001a))) (q (q (w 0x1204337889519e6 0x194006872e801f 0x4619880be801b 0x80c1d68bd11665) (w 0xc40b681750142 0x294438b800303ba 0x1a8431180a90cb6 0x1be424088d1120e)) (q (w 0x148a001c25f01d6 0x97c05480af17c6 0x1cfc0f48002802b 0x32c0a1814b0e5e) (w 0x50c09f84250e56 0x540064003801a 0x2a4075800302e2 0x45c006825f0e5e)))) (q (q (q (w 0x7040064003801a 0x1940018001019e 0xe670800c8003 0xc00680410001) (w 0x4a000c0690e5a 0xcb406e400385ae 0x2c4c6178514801b 0x176c0b5807b117e)) (q (w 0xd40248ad301aa 0x62009c0010a5e 0x1f5c02e861b0cca 0x66000806a802b) (w 0x17c455684ed1661 0x2dac021401f8176 0x1cc6bd402f8e5a 0xc61df8b19020a))) (q (q (w 0x8e44a81e30045 0xce00084b501a1 0x2cdc56c807b1af1 0x22d201ac0010a5e) (w 0xe3c4b2814100f2 0xcc000803505fe 0x1e14016878e806b 0x604240402d8a5e)) (q (w 0x261403689d8806f 0x22a201ec001059e 0x234c01e853b010a 0x10e25a824e8083) (w 0x902024c3bf1471 0x5c19688830102 0x1441b140598002 0xfc424e846f00ae)))))) (q (q (q (q (q (w 0x15e0618001029a 0x17e24081810e75 0x1cb403280570e5d 0x30f45198c2280af) (w 0x18e00080650096 0x20941d3802711b1 0x18c00282f516ae 0x340248008800b)) (q (w 0x360008017065a 0x15a00ec01d0f31 0x1faa013c0691302 0x1263c387c1025a) (w 0x12045b581810f81 0x3524030897680af 0x186c359802880c3 0x1034013402980a6))) (q (q (w 0xd0c021801e80c7 0x1945af82af00c6 0x12a00fc001096a 0xefc33a8021012e) (w 0x28ca035c001096a 0x21b203ac9df00da 0x33b43ca8ce70236 0xbc054879b0f42)) (q (w 0x5ac0ca882505a2 0x1a1404d803d1616 0x12d43968033018a 0xf603587350002) (w 0x1e943d081e90bc5 0xbc05487650f36 0x4396803d0086 0x1f203bc06b0e6a)))) (q (q (q (w 0x1ee00084b500ea 0x23e421186451bf1 0x5b426a8c19134a 0xb3c1778b0b104a) (w 0x4c419983270012 0x10c5048053078a 0x1d403d803d00ee 0x12d400f806b0e6a)) (q (w 0x7e00080650e5a 0xf6013800106b5 0x1e2c08688170cbd 0x1d60548a991a3e) (w 0x29443f781e90845 0x349203bc78512ee 0x1f6708842900ba 0x7a43b485e30f95))) (q (q (w 0x15437a40858bea 0x1dfc4b384b303d2 0x2ac03a87850f16 0x40548a990146) (w 0x9a40428afc80ab 0x2cec19386b7019e 0x13fc013805500ee 0x7c01e80630e6a)) (q (w 0x2a409a405581e2 0x1d63c587c502ae 0x2cec042c46501ad 0x1560138055010f) (w 0x188428a89230201 0xcb4087806700e6 0x1cd44d287390e5a 0x2451b837d00c6))))) (q (q (q (q (w 0xcb40008081002e 0x156397873f00aa 0xc3ff874b0ee1 0x182c46286c70d66) (w 0x2a43eb861f0c36 0x18c39a80590e66 0x1ce04380268007 0x60416b86a307cd)) (q (w 0x1cc00187eb0f7e 0x18c39a80590152 0x19402a803d0e5a 0xe032872f003e) (w 0x43409482a314a1 0x1b2c337884f10fa 0xfec168865f0d9a 0x1bc00484ab016e))) (q (q (w 0x27c44bf8441019e 0x102c193808514c6 0x22404b8049104e 0x9c00083bf0e7e) (w 0x1f201ec01f0006 0x1cd4054807703d2 0x12407187848093 0x401e873500ea)) (q (w 0x1cbc001801f084a 0x43c067889a807b 0x14405a40498152 0x226c45d800b044e) (w 0x2407b835f0d92 0x1243f987ef1032 0x20400b80a900c2 0x3439a8001065a)))) (q (q (q (w 0x1e2c54f878e8017 0xdf451b40498f0e 0x1e7400484d7011e 0x2c3cd87a30f42) (w 0xcb400b80810092 0xc00f8001007a 0x2dc20080308017 0xefc04480970012)) (q (w 0x15a018c0270002 0x2c01887350152 0x8c3c84031803e 0xc43c3802d02ee) (w 0x7c001800b0002 0xa4033401f8e5e 0x41968081021e 0x1cd410987390152))) (q (q (w 0x2c00f872d001a 0xe032872f0006 0xda005c01d0f35 0x84439a400d8152) (w 0x1faa00ec01d003f 0x1cd400e879b001a 0x8e054802e803b 0x1743258d250485)) (q (w 0x7a463684290cca 0x2b44db88be8053 0x14bc0008ad913ce 0x4019821a805f) (w 0x1ff46a481bc8063 0xc4c25580010f46 0x1efa019c031005e 0x307400a866d008a)))))))) (q (q (q (q (q (q (w 0xcc397852f0152 0xbc01880130e6a 0x353c06489768027 0x1994336864b10fa) (w 0x1d0c397852f183a 0xc400980350e6a 0xb424c802f0006 0xc22009c499005e)) (q (w 0x2a402f40158002 0x126400a80630e6a 0x171200ac72d0e5e 0x23cc3df87cb14c2) (w 0x1944326868911ae 0x13ac5cf816d048a 0x16040b581f50a36 0xcac2bf88e90622))) (q (q (w 0xfe402380bf16f2 0x24461e800905a2 0x31c01c8021019a 0x1efa004c001096a) (w 0x1cd40548b6b024e 0x4c24c80030012 0x4c001800b002a 0x2cd400880048013)) (q (w 0x12d406380090056 0x1624c80030002 0x1ffc3e0800f1565 0x37c11f40098fd6) (w 0x794004800b82ee 0x21f4305809f03c6 0x3ac02b8671029a 0x260008153120e)))) (q (q (q (w 0x241c007887d1565 0x1e6c3d187950f4a 0x1400980030012 0xe2c00d4009802a) (w 0x54c33881e1104e 0x4c24c8003004e 0x1faa004c009002a 0x2400e400f81ea)) (q (w 0x1cb40098003000a 0x1064013400380ca 0x246a004c003000b 0x429782ab03de) (w 0xa403a40118032 0x40dc40138152 0x4c39740158032 0x20c00c8011002a))) (q (q (w 0x45bf845b0e6a 0x1cba008c0090006 0x1cd403d80430046 0x46008800100d6) (w 0x9a009c3b914f5 0x5dc1af4015880e 0x663978c190e76 0x20400989cd0481)) (q (w 0x1cd400c832d002e 0xc0008011002a 0x34ac472872a8023 0x5400140138e6e) (w 0x26004807e8033 0x2a4004871f0025 0x4dc01380190e6a 0x1cbc00180010022))))) (q (q (q (q (w 0x3384001c0650e5a 0x2404289f48013 0x4600180e1004e 0x3400081370e75) (w 0x2412f872f0022 0xe396800300ca 0x1cb43978063003d 0x1e44e882508013)) (q (w 0x942006c00100da 0x344ec857b0182 0x1efa006c001077e 0xb9c17b401181de) (w 0x13c00880410596 0x1cd40548b6b07e2 0x3624c8009001a 0xfc43e480250ce1))) (q (q (w 0x46075860b16d6 0x5fc3f380e904a1 0x4e00080270802 0x24009803f0fe5) (w 0x424c800d05e6 0x1a006c72f003e 0x5740678053090e 0x3400480010022)) (q (w 0x1c1048826800f 0x1cbc00f80270002 0x1c4e38738800f 0x16c0384007801a) (w 0x10aa006c09102ba 0x433a81f51832 0xefc0068003096e 0x12dc0008675142e)))) (q (q (q (w 0x12a006c0070006 0x19d400680170172 0x12dc0138001077e 0x1ce2006c003000e) (w 0x1cbc0068735076a 0x6cc16a844e801b 0x24c44883a11812 0x1994220876519e6)) (q (w 0x120436e84270d42 0x1e943ce89070e4e 0x1cd4108879b0f46 0x12dc000800d00de) (w 0x3600480070006 0x5fc3f383970f91 0xaf40c380de8023 0x25dc0b5803b047e))) (q (q (w 0x13400887ed0fd6 0x199402b8183013e 0x22ac075860b0e4e 0x12dc000809b0916) (w 0x4410684988023 0x1c001801f0002 0x46397800d0012 0x2a009c02507e1)) (q (w 0x27c007860b0002 0xaf40f181e50026 0x1c9c33281530ce2 0x3400880eb0c16) (w 0x1cb43978009000e 0x321c19f400780ca 0x1a004c15f151a 0x7c00a800799c2)))))) (q (q (w 0x1a005c72d0e5e 0xcf44fa4005800a 0x353c28e816f02be 0x269439e87430e8a) (w 0x14075860b0e7e 0x38438f813f01b6 0x1cbc0018007004e 0x2fea002c00b04be)) (q (w 0x1e3c26b8a850012 0x1ba41be88ff1b4a 0x89439386b91326 0x1e443c5894703d2) (w 0x1c7c06d80050f12 0x4005813f01c2 0x1940038003004e 0xd2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h23 h28 h32 h55 h59 h61 h72 h95 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4158,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1248,(R u108 Z2253 108),Z3323⟩,⟨(R u65 Z447 65),(R u95 Z1485 95),(R u63 Z2385 63),Z3665⟩,⟨Z664,(R u34 Z1802 34),Z2710,Z3854⟩,⟨Z963,Z2014,Z2965,Z3970⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1293 18),(R u108 Z2273 108),Z3464⟩,⟨Z525,Z1533,(R u108 Z2472 108),Z3722⟩,⟨Z726,Z1880,Z2757,Z3883⟩,⟨(R u23 Z1027 23),Z2064,Z3004,Z4046⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2329,Z3540⟩,⟨Z558,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨Z778,(R u34 Z1910 34),(R Z2802 u114 114),(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z1103 82),Z2103,Z3194,Z4108⟩⟩,⟨⟨Z341,(R Z1441 u96 96),Z2362,Z3602⟩,⟨Z637,(R Z1769 u33 33),Z2665,Z3810⟩,⟨(R (R Z828 u72 72) u96 96),Z1958,Z2912,Z3939⟩,⟨Z1182,(R u98 Z2160 98),(R u63 Z3235 63),Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4163,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1259 u17 17),(R u108 Z2257 108),Z3328⟩,⟨Z486,(R u32 Z1501 32),(R u63 Z2394 63),Z3684⟩,⟨Z671,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u18 Z971 18),Z2039,Z2972,Z3976⟩⟩,⟨⟨Z194,(R u82 Z1316 82),(R Z2297 u61 61),Z3471⟩,⟨Z531,Z1545,(R (R Z2485 u111 111) u128 128),Z3738⟩,⟨(R Z748 u31 31),Z1887,Z2768,(R (R Z3895 u8 8) u72 72)⟩,⟨(R Z1048 u17 17),Z2076,(R Z3016 u114 114),Z4054⟩⟩,⟨⟨Z244,(R u95 Z1372 95),Z2333,Z3560⟩,⟨(R (R Z590 u28 28) u44 44),(R u98 Z1735 98),Z2623,Z3789⟩,⟨Z784,(R u34 Z1922 34),Z2872,Z3919⟩,⟨(R u82 Z1114 82),(R Z2114 u97 97),(R Z3200 u61 61),Z4112⟩⟩,⟨⟨Z406,Z1455,Z2367,Z3616⟩,⟨Z646,Z1779,Z2679,Z3826⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),Z3949⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2185,(R u63 Z3267 63),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1271,(R u108 Z2262 108),Z3339⟩,⟨Z512,Z1507,(R u63 Z2401 63),Z3696⟩,⟨Z703,Z1852,(R (R Z2747 u119 119) u125 125),Z3873⟩,⟨(R u82 Z997 82),Z2045,(R Z2991 u50 50),Z3980⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1328 82),Z2307,Z3493⟩,⟨Z543,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3756⟩,⟨Z752,Z1894,Z2782,(R (R Z3902 u8 8) u72 72)⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z2089 u33 33),(R (R Z3093 u28 28) u59 59),Z4060⟩⟩,⟨⟨(R u23 Z314 23),(R u95 Z1384 95),Z2345,Z3577⟩,⟨Z621,Z1746,(R (R Z2645 u119 119) u123 123),Z3794⟩,⟨(R u32 Z793 32),(R u98 Z1938 98),(R Z2883 u55 55),Z3929⟩,⟨(R u23 Z1130 23),(R u34 Z2125 34),Z3222,Z4118⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),Z2371,Z3620⟩,⟨Z651,Z1789,Z2690,Z3831⟩,⟨(R u23 Z924 23),Z1997,Z2947,Z3955⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z2196 u59 59),(R u63 (R u32 Z3271 32) 63),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1282 u81 81),(R u108 Z2268 108),Z3445⟩,⟨Z518,(R u32 Z1515 32),(R Z2456 u44 44),Z3716⟩,⟨Z721,Z1867,(R (R Z2752 u119 119) u125 125),Z3879⟩,⟨(R u82 Z1009 82),(R Z2060 u72 72),Z2997,Z4040⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1334 82),(R Z2324 u111 111),Z3524⟩,⟨Z551,(R u32 Z1620 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u95 Z762 95),(R Z1901 u97 97),Z2789,(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z1083 18),Z2096,(R u108 Z3113 108),Z4064⟩⟩,⟨⟨Z318,Z1429,Z2357,Z3591⟩,⟨Z631,Z1764,Z2654,Z3805⟩,⟨Z807,(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z3935⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z437 65),(R u95 Z1476 95),Z2377,Z3641⟩,⟨Z657,(R Z1794 u97 97),(R Z2696 u114 114),Z3837⟩,⟨(R u23 Z936 23),(R (R Z2009 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z1239,Z2211,Z3317,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1251,(R u108 Z2254 108),Z3324⟩,⟨(R u65 Z449 65),(R u95 Z1487 95),(R u63 Z2388 63),Z3668⟩,⟨Z665,(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R (R Z964 u81 81) u87 87),Z2016,Z2966,Z3971⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1297 18),(R u108 Z2275 108),Z3465⟩,⟨Z528,Z1534,(R u108 Z2474 108),Z3724⟩,⟨Z729,Z1881,Z2761,Z3884⟩,⟨(R u23 Z1037 23),Z2065,Z3010,Z4048⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2330,Z3542⟩,⟨Z559,(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u32 Z780 32),(R u34 Z1911 34),(R Z2804 u114 114),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z1107 82),Z2106,Z3196,Z4109⟩⟩,⟨⟨Z344,Z1447,Z2363,Z3613⟩,⟨Z639,(R Z1770 u33 33),(R Z2670 u50 50),Z3813⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1965,Z2922,Z3940⟩,⟨(R u32 (R u23 Z1184 23) 32),(R u98 Z2161 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4129⟩⟩⟩,⟨⟨⟨⟨Z88,Z4164,Z88,Z88⟩,(R Z1260 u17 17),(R u108 Z2258 108),Z3333⟩,⟨Z497,(R u32 Z1502 32),(R u63 Z2396 63),Z3686⟩,⟨Z674,(R u108 (R u98 Z1836 98) 108),Z2732,Z3863⟩,⟨(R u18 Z974 18),Z2040,Z2977,Z3977⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),(R Z2299 u61 61),Z3488⟩,⟨Z532,Z1546,Z2488,Z3739⟩,⟨(R Z749 u31 31),Z1888,(R Z2778 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨Z1058,Z2077,(R Z3017 u114 114),Z4055⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u95 Z1378 95),Z2339,Z3572⟩,⟨(R u108 Z607 108),(R u98 Z1736 98),Z2636,Z3791⟩,⟨(R u32 Z787 32),(R u98 Z1932 98),Z2878,Z3923⟩,⟨(R u82 Z1115 82),(R Z2115 u97 97),(R Z3201 u61 61),Z4113⟩⟩,⟨⟨(R u1 Z411 1),Z1464,Z2368,Z3617⟩,⟨Z647,Z1780,Z2680,Z3827⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),Z3950⟩,⟨(R u32 Z1197 32),(R (R Z2191 u44 44) u59 59),(R u63 (R u32 Z3268 32) 63),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1274,(R u108 Z2265 108),Z3341⟩,⟨Z513,Z1510,(R u63 Z2402 63),Z3697⟩,⟨Z718,Z1854,(R (R Z2748 u119 119) u125 125),Z3874⟩,⟨(R u82 Z998 82),Z2051,Z2992,Z4034⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1329 82),Z2309,Z3495⟩,⟨Z545,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3758⟩,⟨(R u95 Z753 95),Z1898,Z2783,(R (R Z3906 u8 8) u72 72)⟩,⟨(R (R Z1072 u81 81) u87 87),Z2091,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4061⟩⟩,⟨⟨Z315,(R Z1391 u123 123),Z2354,Z3578⟩,⟨Z622,Z1751,(R (R Z2646 u119 119) u123 123),Z3800⟩,⟨(R u32 Z796 32),(R u98 Z1942 98),(R Z2884 u55 55),Z3930⟩,⟨(R u23 Z1132 23),(R u34 Z2134 34),Z3223,Z4119⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),Z2374,Z3632⟩,⟨Z652,Z1790,Z2691,Z3832⟩,⟨Z926,(R (R Z2005 u111 111) u119 119),Z2948,Z3956⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R u108 Z2198 108),(R u63 Z3272 63),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1285 u81 81),(R u108 Z2269 108),Z3460⟩,⟨Z519,(R u32 Z1516 32),(R Z2458 u44 44),Z3718⟩,⟨Z722,(R Z1874 u33 33),Z2753,Z3880⟩,⟨(R u82 Z1011 82),(R Z2061 u72 72),Z2998,Z4041⟩⟩,⟨⟨(R u65 Z227 65),Z1341,(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨Z554,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩,⟨(R u95 Z764 95),(R Z1903 u97 97),Z2793,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z1087 18),Z2097,(R u108 Z3117 108),Z4103⟩⟩,⟨⟨(R u23 Z319 23),Z1430,Z2358,Z3594⟩,⟨Z632,Z1765,Z2655,Z3806⟩,⟨Z810,(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),Z3936⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),Z4123⟩⟩,⟨⟨(R u65 Z440 65),Z1478,Z2378,Z3642⟩,⟨Z659,(R Z1795 u97 97),(R Z2697 u114 114),Z3847⟩,⟨(R Z941 u17 17),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3964⟩,⟨Z1242,(R (R Z2222 u111 111) u123 123),Z3318,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1254,(R u108 Z2255 108),Z3325⟩,⟨(R u65 Z450 65),(R Z1498 u125 125),(R u63 Z2390 63),Z3670⟩,⟨Z669,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨(R (R Z966 u81 81) u87 87),Z2019,Z2968,Z3972⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1305 18),Z2276,Z3467⟩,⟨Z529,Z1535,Z2476,Z3733⟩,⟨Z735,Z1882,Z2762,Z3885⟩,⟨(R u23 Z1038 23),Z2067,(R Z3013 u114 114),Z4049⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),Z2331,Z3543⟩,⟨Z560,(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨Z781,(R u34 Z1916 34),(R Z2805 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u82 Z1109 82),Z2109,(R Z3198 u61 61),Z4110⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z1452,Z2364,Z3614⟩,⟨Z643,Z1777,(R Z2673 u50 50),Z3817⟩,⟨(R u82 Z906 82),Z1971,Z2932,Z3944⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2170,(R u63 Z3265 63),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4165,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1265,(R u108 Z2259 108),Z3335⟩,⟨Z498,(R u32 Z1503 32),(R u63 Z2398 63),Z3688⟩,⟨Z675,(R u98 Z1837 98),Z2736,Z3866⟩,⟨(R u18 Z982 18),Z2042,Z2978,Z3978⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1323 82),(R Z2300 u61 61),Z3489⟩,⟨Z539,(R Z1547 u96 96),Z2499,Z3742⟩,⟨(R Z750 u31 31),Z1892,(R Z2779 u50 50),(R (R Z3897 u8 8) u72 72)⟩,⟨Z1059,Z2080,Z3071,Z4056⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u95 Z1379 95),Z2341,Z3574⟩,⟨Z612,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3792⟩,⟨(R u32 Z789 32),(R u98 Z1936 98),(R Z2880 u55 55),Z3924⟩,⟨(R u82 Z1120 82),Z2117,Z3220,Z4114⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),Z2369,Z3618⟩,⟨Z648,Z1781,Z2681,Z3829⟩,⟨Z917,(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨(R u32 Z1200 32),(R (R Z2193 u44 44) u59 59),(R u63 Z3269 63),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1277,(R u108 Z2266 108),Z3384⟩,⟨Z516,(R u32 Z1512 32),Z2435,Z3704⟩,⟨Z719,Z1855,(R (R Z2750 u119 119) u125 125),Z3875⟩,⟨(R u82 Z1000 82),Z2054,Z2994,Z4038⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1331 82),Z2320,Z3496⟩,⟨Z546,(R u127 (R u95 Z1598 95) 127),Z2525,Z3759⟩,⟨(R u95 Z756 95),(R Z1899 u97 97),Z2787,(R (R Z3907 u8 8) u72 72)⟩,⟨(R u18 Z1077 18),Z2093,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4062⟩⟩,⟨⟨(R u23 Z316 23),Z1424,Z2355,Z3579⟩,⟨Z628,Z1754,Z2647,Z3801⟩,⟨(R Z799 u8 8),(R u98 Z1943 98),Z2897,Z3931⟩,⟨(R u23 Z1135 23),(R u108 (R u98 Z2145 98) 108),(R (R Z3224 u125 125) u128 128),Z4120⟩⟩,⟨⟨(R u1 Z424 1),(R u95 Z1474 95),Z2375,Z3635⟩,⟨Z653,Z1791,Z2692,Z3833⟩,⟨(R u23 Z934 23),(R Z2006 u111 111),Z2958,Z3957⟩,⟨Z1235,(R u108 Z2200 108),(R u63 (R u32 Z3273 32) 63),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1286 u81 81),(R u108 Z2270 108),Z3462⟩,⟨Z522,Z1525,Z2459,Z3719⟩,⟨Z723,(R Z1875 u33 33),Z2755,Z3881⟩,⟨Z1023,(R Z2062 u72 72),Z3001,Z4044⟩⟩,⟨⟨(R u65 Z231 65),Z1355,(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨Z555,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2594,Z3764⟩,⟨(R Z772 u111 111),Z1905,Z2794,(R (R Z3913 u8 8) u72 72)⟩,⟨(R u18 Z1089 18),Z2100,(R (R Z3119 u123 123) u128 128),Z4104⟩⟩,⟨⟨(R u23 Z320 23),Z1436,Z2359,Z3595⟩,⟨Z633,Z1766,Z2656,Z3808⟩,⟨Z816,(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),Z3937⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),(R Z3228 u125 125),Z4124⟩⟩,⟨⟨(R u65 Z443 65),Z1479,Z2379,Z3644⟩,⟨Z660,(R Z1796 u97 97),(R Z2699 u114 114),Z3848⟩,⟨Z952,Z2011,(R Z2963 u125 125),Z3965⟩,⟨Z1245,(R u108 Z2250 108),Z3319,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1256 u17 17),(R u108 Z2256 108),Z3327⟩,⟨(R u65 Z452 65),Z1500,(R u63 Z2392 63),Z3680⟩,⟨Z670,(R u108 (R u98 Z1827 98) 108),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨Z970,(R Z2034 u8 8),Z2969,Z3975⟩⟩,⟨⟨Z175,(R u18 Z1306 18),Z2283,Z3469⟩,⟨Z530,Z1536,(R u108 Z2479 108),Z3735⟩,⟨(R Z747 u31 31),Z1886,Z2767,Z3886⟩,⟨(R u23 Z1039 23),Z2074,(R Z3015 u114 114),Z4053⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1368 95),Z2332,Z3559⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u32 Z783 32),(R u34 Z1917 34),Z2859,Z3918⟩,⟨(R u82 Z1113 82),(R Z2112 u97 97),(R Z3199 u61 61),Z4111⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z1453,Z2365,Z3615⟩,⟨Z645,Z1778,Z2678,Z3823⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61),Z3945⟩,⟨(R u23 Z1189 23),Z2183,(R u63 Z3266 63),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1268,(R u108 Z2261 108),Z3337⟩,⟨(R Z509 u66 66),(R u32 Z1504 32),(R u63 Z2399 63),Z3689⟩,⟨Z700,(R u108 (R u98 Z1839 98) 108),Z2745,Z3868⟩,⟨(R u18 Z983 18),Z2043,(R Z2990 u50 50),Z3979⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),(R Z2302 u61 61),Z3491⟩,⟨Z542,(R Z1548 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3745⟩,⟨Z751,Z1893,Z2781,(R (R Z3901 u8 8) u72 72)⟩,⟨Z1069,(R Z2088 u33 33),(R (R Z3092 u44 44) u59 59),Z4059⟩⟩,⟨⟨Z300,Z1381,Z2343,Z3575⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2642 u119 119) u123 123),Z3793⟩,⟨Z790,(R u98 Z1937 98),(R Z2881 u55 55),Z3928⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),Z3221,Z4115⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),Z2370,Z3619⟩,⟨Z650,Z1782,Z2682,Z3830⟩,⟨(R u23 Z922 23),Z1985,Z2946,Z3952⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z2195 u44 44) u59 59),(R u63 Z3270 63),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1280,(R u108 Z2267 108),Z3437⟩,⟨Z517,(R u32 Z1513 32),Z2450,Z3706⟩,⟨Z720,Z1866,(R Z2751 u125 125),Z3878⟩,⟨(R u82 Z1007 82),(R Z2059 u72 72),Z2995,Z4039⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3500⟩,⟨Z547,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩,⟨(R u95 Z758 95),(R Z1900 u97 97),Z2788,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u18 Z1081 18),Z2094,(R u108 Z3111 108),Z4063⟩⟩,⟨⟨(R u23 Z317 23),Z1428,Z2356,Z3589⟩,⟨Z630,Z1763,Z2652,Z3803⟩,⟨Z804,(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),Z3934⟩,⟨(R u23 Z1141 23),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),Z4121⟩⟩,⟨⟨(R u1 Z426 1),(R u95 Z1475 95),Z2376,Z3639⟩,⟨Z654,Z1792,Z2693,Z3835⟩,⟨(R u23 Z935 23),(R (R Z2008 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨Z1236,(R u108 Z2205 108),(R u63 (R u32 Z3274 32) 63),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1288,(R u108 Z2271 108),Z3463⟩,⟨Z524,Z1532,(R Z2460 u44 44),Z3721⟩,⟨Z724,(R Z1877 u33 33),Z2756,Z3882⟩,⟨(R u23 Z1025 23),(R Z2063 u72 72),Z3003,Z4045⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨Z556,(R u32 (R Z1630 u31 31) 32),Z2604,Z3765⟩,⟨Z777,(R u34 Z1906 34),Z2799,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u18 Z1094 18),Z2102,Z3177,Z4105⟩⟩,⟨⟨(R Z322 u8 8),Z1440,Z2361,Z3596⟩,⟨Z634,(R Z1768 u33 33),Z2664,Z3809⟩,⟨(R (R Z824 u72 72) u96 96),Z1955,(R Z2911 u128 128),Z3938⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),(R Z3229 u128 128),Z4127⟩⟩,⟨⟨(R u65 Z446 65),(R u95 Z1484 95),Z2380,Z3651⟩,⟨Z663,(R u34 Z1800 34),Z2700,Z3849⟩,⟨Z953,Z2013,(R (R Z2964 u123 123) u125 125),Z3969⟩,⟨Z1247,(R u108 Z2252 108),Z3321,Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
