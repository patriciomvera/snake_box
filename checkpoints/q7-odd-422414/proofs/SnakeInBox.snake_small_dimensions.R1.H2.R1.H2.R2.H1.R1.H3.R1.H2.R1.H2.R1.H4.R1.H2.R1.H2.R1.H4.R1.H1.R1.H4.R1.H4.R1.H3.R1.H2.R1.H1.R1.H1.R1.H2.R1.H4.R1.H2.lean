import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2082559 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737953443865) (lf 991319) (lf 9518817198302440800262)) (node (lf 3422773267) (lf 116561924391106) (lf 9664462864) (lf 3422773267)) (node (lf 35736342749201) (lf 1777753) (lf 16643981347) (lf 35736342749201)) (node (lf 1433647) (lf 136905372803303) (lf 16241279043) (lf 1433647))) (node (node (lf 13356032135) (lf 103916399648939) (lf 136905574121656) (lf 13356032135)) (node (lf 100615582834835) (lf 15638143177) (lf 10201251864) (lf 100615582834835)) (node (lf 105563922071704) (lf 119311240331416) (lf 102266795671606) (lf 105563922071704)) (node (lf 35737416572945) (lf 1941613) (lf 827478) (lf 35737416572945))) (node (node (lf 13624500363) (lf 106115557187741) (lf 3326211) (lf 13624500363)) (node (lf 7969822190145161576584) (lf 43985767317574) (lf 10469810204) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 14832803997) (lf 12482887738) (lf 127005875298439)) (node (lf 92487031301390908245950482) (lf 508966138500743216) (lf 16241279077) (lf 92487031301390908245950482))) (node (node (lf 96216999387271) (lf 106115490054320) (lf 3342701) (lf 96216999387271)) (node (lf 121506840682637) (lf 132505178546321) (lf 786462) (lf 121506840682637)) (node (lf 102816082649227) (lf 128658297348290) (lf 131954281152576) (lf 102816082649227)) (node (lf 3691405351) (lf 134156727763122) (lf 138554706460786) (lf 3691405351)))) (node (node (node (lf 1204363) (lf 106115288719513) (lf 942135) (lf 1204363)) (node (lf 12013723795) (lf 56630151012359) (lf 131951059927056) (lf 12013723795)) (node (lf 53328528777241) (lf 66526963769431) (lf 105564793733166) (lf 53328528777241)) (node (lf 25841342136334) (lf 131957033582792) (lf 16912449603) (lf 25841342136334))) (node (node (lf 110511187435657) (lf 103366643761306) (lf 68727262249052) (lf 110511187435657)) (node (lf 1253401) (lf 15772246155) (lf 133051108442136) (lf 1253401)) (node (lf 352291) (lf 14832787611) (lf 12214452278) (lf 352291)) (node (lf 11879702673) (lf 132507057873101) (lf 16241279062) (lf 11879702673))) (node (node (lf 10537246859) (lf 139100906021021) (lf 3195173) (lf 10537246859)) (node (lf 32437673615379) (lf 1712209) (lf 133051376877596) (lf 32437673615379)) (node (lf 3825606697) (lf 139103053717661) (lf 126456320278586) (lf 3825606697)) (node (lf 133603213598867) (lf 132506990739664) (lf 131956831289446) (lf 133603213598867))) (node (node (lf 95667109314694) (lf 581699) (lf 83572547584016) (lf 95667109314694)) (node (lf 8117414157133615939732) (lf 16309182611) (lf 16107044894) (lf 8117414157133615939732)) (node (lf 1053944579064422538) (lf 893029) (lf 639043) (lf 1053944579064422538)) (node (lf 100617327796375) (lf 68727597867061) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2617368583) (lf 105565532897432) (lf 2039929) (lf 2617368583)) (node (lf 46731190542357) (lf 5973352521) (lf 85772107743256) (lf 46731190542357)) (node (lf 53328528744465) (lf 66526963769429) (lf 11677646894) (lf 53328528744465)) (node (lf 96768768688270) (lf 59380809351210) (lf 827470) (lf 96768768688270))) (node (node (lf 2885902347) (lf 35738222026781) (lf 139104664395965) (lf 2885902347)) (node (lf 119307817394327) (lf 7315529805) (lf 95667980976156) (lf 119307817394327)) (node (lf 30239724216359) (lf 120960373571738) (lf 128655075131446) (lf 30239724216359)) (node (lf 12953460881) (lf 15906726093) (lf 15435874400) (lf 12953460881))) (node (node (lf 918820095555379338) (lf 16980091037) (lf 3162411) (lf 918820095555379338)) (node (lf 102814874558603) (lf 44535523123217) (lf 11677319198) (lf 102814874558603)) (node (lf 58827831894059) (lf 53332555735073) (lf 136351925076026) (lf 58827831894059)) (node (lf 133053390676114) (lf 1085497268139327664) (lf 131957099724906) (lf 133053390676114))) (node (node (lf 2951695242168969052168) (lf 1728707) (lf 95667175669776) (lf 2951695242168969052168)) (node (lf 1318945) (lf 14564368595) (lf 12482723875) (lf 1318945)) (node (lf 1941675) (lf 128108608413863) (lf 786499) (lf 1941675)) (node (lf 100617260679318) (lf 139104664576213) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11208351879) (lf 32989308665898) (lf 136905641238745) (lf 11208351879)) (node (lf 116558702747794) (lf 15638012103) (lf 102264782405656) (lf 116558702747794)) (node (lf 106113677893785) (lf 66526963769369) (lf 131953073193006) (lf 106113677893785)) (node (lf 35737416622121) (lf 129758144512202) (lf 16241279054) (lf 35737416622121))) (node (node (lf 11476787339) (lf 35738221977629) (lf 139104060407996) (lf 11476787339)) (node (lf 119307280490633) (lf 14832771277) (lf 13087506460) (lf 119307280490633)) (node (lf 88859811120682653817520134) (lf 68725987057741) (lf 138550679928886) (lf 88859811120682653817520134)) (node (lf 1466419) (lf 16980484301) (lf 16643981408) (lf 1466419))) (node (node (lf 43432789811215) (lf 35738154827808) (lf 3293509) (lf 43432789811215)) (node (lf 12550627467) (lf 53331750395921) (lf 548894) (lf 12550627467)) (node (lf 15772016811) (lf 53332220182560) (lf 12885606464) (lf 15772016811)) (node (lf 7852204085) (lf 134706483585203) (lf 133057014022256) (lf 7852204085))) (node (node (lf 7674566190327676371080) (lf 1745091) (lf 9664225296) (lf 7674566190327676371080)) (node (lf 53328528793629) (lf 14564368533) (lf 786467) (lf 53328528793629)) (node (lf 1548429) (lf 127008761233574) (lf 15436636262) (lf 1548429)) (node (lf 35737953558553) (lf 138554908754132) (lf 35737953558553) (lf 35737953558553))))) (node (node (node (node (lf 1138823) (lf 66524816023593) (lf 991287) (lf 1138823)) (node (lf 10403094675) (lf 1630279) (lf 9664503824) (lf 10403094675)) (node (lf 53328528793617) (lf 53332287348821) (lf 16912449571) (lf 53328528793617)) (node (lf 26391433527334) (lf 132506789404873) (lf 16241942642) (lf 26391433527334))) (node (node (lf 13745036271623) (lf 103916399648923) (lf 136905573990584) (lf 13745036271623)) (node (lf 100615582834823) (lf 15638012041) (lf 10201333784) (lf 100615582834823)) (node (lf 105563922071696) (lf 1810643) (lf 105565330604086) (lf 105563922071696)) (node (lf 62126769446953) (lf 68727060930667) (lf 15435874390) (lf 62126769446953))) (node (node (lf 7453250302387237781643) (lf 139101174472891) (lf 3350935) (lf 7453250302387237781643)) (node (lf 7969822190145161560200) (lf 43985767317518) (lf 126454307012636) (lf 7969822190145161560200)) (node (lf 100067236438150) (lf 16980353229) (lf 12482953274) (lf 100067236438150)) (node (lf 102816619585683) (lf 62129655382064) (lf 16643981413) (lf 102816619585683))) (node (node (lf 79174434898054) (lf 106115490054304) (lf 3309941) (lf 79174434898054)) (node (lf 121508719763613) (lf 131955422757064) (lf 827422) (lf 121508719763613)) (node (lf 129205167055019) (lf 133056343859394) (lf 133053792796736) (lf 129205167055019)) (node (lf 252231819058266134) (lf 133605831098546) (lf 138555109113976) (lf 252231819058266134)))) (node (node (node (lf 1597579) (lf 136902151184567) (lf 843863) (lf 1597579)) (node (lf 12013756563) (lf 127007083520135) (lf 133050571571216) (lf 12013756563)) (node (lf 35736342732817) (lf 53332287348761) (lf 11677491246) (lf 35736342732817)) (node (lf 97318524510351) (lf 136355080093896) (lf 16913031292) (lf 97318524510351))) (node (node (lf 109960827576454) (lf 102816283967642) (lf 68727262249020) (lf 109960827576454)) (node (lf 88520954929301) (lf 1053954476615417994) (lf 136349643374616) (lf 88520954929301)) (node (lf 417827) (lf 1728715) (lf 12214517814) (lf 417827)) (node (lf 16174686383) (lf 16175177963) (lf 16643981398) (lf 16174686383))) (node (node (lf 13758472331) (lf 12953559197) (lf 3309861) (lf 13758472331)) (node (lf 32437673615371) (lf 53331750412365) (lf 136349911810076) (lf 32437673615371)) (node (lf 3825541129) (lf 139103053652125) (lf 128655343566906) (lf 3825541129)) (node (lf 102266796662930) (lf 132506990739632) (lf 133056342933606) (lf 102266796662930))) (node (node (lf 44533509398541) (lf 614467) (lf 85771570872336) (lf 44533509398541)) (node (lf 8117414157133615939724) (lf 1089987672217763986) (lf 16241279006) (lf 8117414157133615939724)) (node (lf 1450155) (lf 958565) (lf 1597518) (lf 1450155)) (node (lf 101167352135846) (lf 112434528969722038816768052) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 9597689991) (lf 136351858475160) (lf 8120901689) (lf 9597689991)) (node (lf 86321931657363) (lf 5973286921) (lf 10200793112) (lf 86321931657363)) (node (lf 53330676293657) (lf 53332287332377) (lf 11677728814) (lf 53330676293657)) (node (lf 96768768655502) (lf 58830449360938) (lf 15435874382) (lf 96768768655502))) (node (node (lf 9597722763) (lf 68723839311931) (lf 139104597410012) (lf 9597722763)) (node (lf 101715631349909) (lf 6241755149) (lf 100066027552796) (lf 101715631349909)) (node (lf 56628003282983) (lf 1810525) (lf 131953610063926) (lf 56628003282983)) (node (lf 16174817457) (lf 139104396091597) (lf 15704342624) (lf 16174817457))) (node (node (lf 1171471) (lf 1581121) (lf 3162419) (lf 1171471)) (node (lf 10537361547) (lf 62128917192783) (lf 12214255646) (lf 10537361547)) (node (lf 10994736874783047434250) (lf 53332488683600) (lf 138550948364346) (lf 10994736874783047434250)) (node (lf 3825639475) (lf 1990771) (lf 133056611369066) (lf 3825639475))) (node (node (lf 114908697059465) (lf 1859779) (lf 100065222246416) (lf 114908697059465)) (node (lf 18144022470681) (lf 16443416787) (lf 1597475) (lf 18144022470681)) (node (lf 1548465) (lf 127558852821190) (lf 1597536) (lf 1548465)) (node (lf 1515577) (lf 139104933028053) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13355835527) (lf 32989308665882) (lf 136905641238713) (lf 13355835527)) (node (lf 30238650343447) (lf 14564335817) (lf 105563317338136) (lf 30238650343447)) (node (lf 106113677893777) (lf 136903762026649) (lf 133052584837166) (lf 106113677893777)) (node (lf 35737416622097) (lf 129758144512170) (lf 16643981390) (lf 35737416622097))) (node (node (lf 13624270987) (lf 68723839311925) (lf 1139544861982818492) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 15906513101) (lf 10469621788) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 53332555702301) (lf 105565599039546) (lf 100617059360903)) (node (lf 32439284441139) (lf 1974385) (lf 16912449632) (lf 32439284441139))) (node (node (lf 43433863553039) (lf 35737886392352) (lf 3342661) (lf 43433863553039)) (node (lf 2213753419977885646860) (lf 53331750363153) (lf 1597470) (lf 2213753419977885646860)) (node (lf 12550758539) (lf 1859683) (lf 12885688384) (lf 12550758539)) (node (lf 1499191) (lf 133605898215603) (lf 136355548954736) (lf 1499191))) (node (node (lf 7674638247921714299016) (lf 1679561) (lf 13087408144) (lf 7674638247921714299016)) (node (lf 18144022437905) (lf 16443482325) (lf 15435874339) (lf 18144022437905)) (node (lf 1941693) (lf 1908841) (lf 15705071722) (lf 1941693)) (node (lf 66524816023607) (lf 138555110105300) (lf 66524816023607) (lf 66524816023607))))) (node (node (node (node (lf 1204359) (lf 66524816023577) (lf 942183) (lf 1204359)) (node (lf 12013707411) (lf 56630151028807) (lf 126453501706256) (lf 12013707411)) (node (lf 53330676293663) (lf 48934106603545) (lf 100067235512366) (lf 53330676293663)) (node (lf 26391433527310) (lf 136904835915977) (lf 16643981379) (lf 26391433527310))) (node (node (lf 22541666230281) (lf 103366643826858) (lf 136904768684216) (lf 22541666230281)) (node (lf 83573018345606) (lf 1663051) (lf 126454038577176) (lf 83573018345606)) (node (lf 105563922038928) (lf 1810635) (lf 12214362166) (lf 105563922038928)) (node (lf 62126769446929) (lf 13429788193594314358860) (lf 15704342614) (lf 62126769446929))) (node (node (lf 1207006483456303114) (lf 12685107357) (lf 3326221) (lf 1207006483456303114)) (node (lf 1269787) (lf 43985767284750) (lf 128653330300956) (lf 1269787)) (node (lf 126455515504774) (lf 14832738461) (lf 12483035194) (lf 126455515504774)) (node (lf 133603213631667) (lf 62129386946608) (lf 16912449637) (lf 133603213631667))) (node (node (lf 95667176464522) (lf 106115489988768) (lf 3187075) (lf 95667176464522)) (node (lf 6936696433977169445004) (lf 114912656949392) (lf 15435874334) (lf 6936696433977169445004)) (node (lf 129204361715851) (lf 133056612294850) (lf 136352327729216) (lf 129204361715851)) (node (lf 101717107957927) (lf 2007157) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 843831) (lf 1597587)) (node (lf 14161240211) (lf 109964519030918) (lf 136349106503696) (lf 14161240211)) (node (lf 53328528777233) (lf 48934106505241) (lf 13087653934) (lf 53328528777233)) (node (lf 97318524477583) (lf 136355549880520) (lf 704590) (lf 97318524477583))) (node (node (lf 109961364447366) (lf 1548349) (lf 68727262117948) (lf 109961364447366)) (node (lf 119307280507029) (lf 1679437) (lf 138548666662936) (lf 119307280507029)) (node (lf 1315106070263562274) (lf 1728667) (lf 12214599734) (lf 1315106070263562274)) (node (lf 106114751783057) (lf 139104127639757) (lf 16912449622) (lf 106114751783057))) (node (node (lf 10537279629) (lf 16980123837) (lf 3326245) (lf 10537279629)) (node (lf 102814874558611) (lf 44535523155985) (lf 138548935098396) (lf 102814874558611)) (node (lf 1400875) (lf 1135028616360984732) (lf 131953878499386) (lf 1400875)) (node (lf 133053390700723) (lf 132506990543024) (lf 136354877866086) (lf 133053390700723))) (node (node (lf 2951623176328392572936) (lf 1630403) (lf 9663922192) (lf 2951623176328392572936)) (node (lf 8117414155484147122316) (lf 1744981) (lf 16643981342) (lf 8117414155484147122316)) (node (lf 1548459) (lf 1892455) (lf 704579) (lf 1548459)) (node (lf 101167352135830) (lf 139104933028083) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 11208302727) (lf 136352328261784) (lf 66528305946681) (lf 11208302727)) (node (lf 117108525703317) (lf 14027399367) (lf 95667712540696) (lf 117108525703317)) (node (lf 53330676293649) (lf 66526963769417) (lf 126455514972206) (lf 53330676293649)) (node (lf 96218677297294) (lf 130307900334283) (lf 15704342606) (lf 96218677297294))) (node (node (lf 10403029131) (lf 68723570860085) (lf 139104597409980) (lf 10403029131)) (node (lf 119307817394325) (lf 14027432139) (lf 102265050841116) (lf 119307817394325)) (node (lf 30239724199943) (lf 68725987057749) (lf 133053121708086) (lf 30239724199943)) (node (lf 16174686353) (lf 16980517101) (lf 16107044960) (lf 16174686353))) (node (node (lf 43431850270727) (lf 35738154893360) (lf 3211577) (lf 43431850270727)) (node (lf 12550643867) (lf 53331750412305) (lf 12482723870) (lf 12550643867)) (node (lf 12550791339) (lf 53332488683552) (lf 13087801408) (lf 12550791339)) (node (lf 7852171315) (lf 134706483716307) (lf 136355146301546) (lf 7852171315))) (node (node (lf 114909770817677) (lf 11953940565911115726914) (lf 102264245534736) (lf 114909770817677)) (node (lf 18144022470673) (lf 14832836821) (lf 639011) (lf 18144022470673)) (node (lf 1450125) (lf 127558852821158) (lf 1597541) (lf 1450125)) (node (lf 35737953558581) (lf 138555110105330) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 11208417415) (lf 32989308600346) (lf 136905641107641) (lf 11208417415)) (node (lf 47830836387863) (lf 15638077641) (lf 13087473688) (lf 47830836387863)) (node (lf 106113677861009) (lf 136903761928345) (lf 136351119769646) (lf 106113677861009)) (node (lf 62126769446959) (lf 129758144315562) (lf 16912449614) (lf 62126769446959))) (node (node (lf 11476885643) (lf 68723839311901) (lf 3162371) (lf 11476885643)) (node (lf 7969822190145161576596) (lf 15906611405) (lf 10469687324) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 68725987057693) (lf 12482797626) (lf 127005875364007)) (node (lf 32439284424723) (lf 62129655578704) (lf 15435874405) (lf 32439284424723))) (node (node (lf 43433863667727) (lf 106115557171377) (lf 3318163) (lf 43433863667727)) (node (lf 3394471143134332141588) (lf 62128917192721) (lf 639006) (lf 3394471143134332141588)) (node (lf 15772115115) (lf 63229100089443) (lf 126456722931776) (lf 15772115115)) (node (lf 3825655859) (lf 134156727894226) (lf 138554572243056) (lf 3825655859))) (node (node (lf 7674638256168252850316) (lf 1745097) (lf 9664315408) (lf 7674638256168252850316)) (node (lf 35736342749209) (lf 16443416725) (lf 16107044899) (lf 35736342749209)) (node (lf 1941645) (lf 66528037642343) (lf 16107044931) (lf 1941645)) (node (lf 35737953542169) (lf 991347) (lf 35737953542169) (lf 35737953542169))))) (node (node (node (node (lf 1597575) (lf 94300641405253634983526424) (lf 942167) (lf 1597575)) (node (lf 10403111059) (lf 56630687948871) (lf 128652524994576) (lf 10403111059)) (node (lf 35736342732825) (lf 53332287348809) (lf 102266258800686) (lf 35736342732825)) (node (lf 26391433494542) (lf 136905372803273) (lf 16644595832) (lf 26391433494542))) (node (node (lf 84122371432583) (lf 103366643826842) (lf 2072701) (lf 84122371432583)) (node (lf 100065692762246) (lf 15772262603) (lf 131951596797976) (lf 100065692762246)) (node (lf 319523) (lf 1810587) (lf 13087719478) (lf 319523)) (node (lf 12953460911) (lf 139104396091627) (lf 16107044950) (lf 12953460911))) (node (node (lf 9731940491) (lf 16980091067) (lf 3178789) (lf 9731940491)) (node (lf 32437673631771) (lf 43435675926542) (lf 131951865233436) (lf 32437673631771)) (node (lf 3825541159) (lf 16980353181) (lf 12483076154) (lf 3825541159)) (node (lf 133602945163411) (lf 132507057856721) (lf 128658296356966) (lf 133602945163411))) (node (node (lf 95667176464518) (lf 106115221553312) (lf 3219847) (lf 95667176464518)) (node (lf 8117288054694580748428) (lf 16309199059) (lf 15704342558) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 860261) (lf 138551351017536) (lf 129205167022219)) (node (lf 101717107957911) (lf 68727597867123) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 106662426919046) (lf 136902151184537) (lf 712759) (lf 106662426919046)) (node (lf 14161436819) (lf 5973286983) (lf 138548129792016) (lf 14161436819)) (node (lf 53330676293661) (lf 66526426882073) (lf 11677581358) (lf 53330676293661)) (node (lf 96768768688294) (lf 1925227) (lf 786510) (lf 96768768688294))) (node (node (lf 5033271307) (lf 35738222026805) (lf 68726725247036) (lf 5033271307)) (node (lf 88520954929289) (lf 7315497035) (lf 10469228572) (lf 88520954929289)) (node (lf 1368103) (lf 1663131) (lf 126456051843126) (lf 1368103)) (node (lf 132503030849681) (lf 16980484331) (lf 827488) (lf 132503030849681))) (node (node (lf 13758603405) (lf 139101174472861) (lf 3162407) (lf 13758603405)) (node (lf 10537361555) (lf 53331750412361) (lf 286750) (lf 10537361555)) (node (lf 32438747488267) (lf 53332555800657) (lf 133053390143546) (lf 32438747488267)) (node (lf 133053122240658) (lf 132506722107568) (lf 138553901154406) (lf 133053122240658))) (node (node (lf 2951695242168969052172) (lf 1663171) (lf 9663963152) (lf 2951695242168969052172)) (node (lf 8117414157133615890572) (lf 7852433429) (lf 16912449566) (lf 8117414157133615890572)) (node (lf 1400973) (lf 128108608643239) (lf 1597526) (lf 1400973)) (node (lf 101167352037526) (lf 136905641320661) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 544999333566283832) (lf 10134610055)) (node (lf 116558434312338) (lf 14564270279) (lf 100065759117336) (lf 116558434312338)) (node (lf 88521223381137) (lf 53332287234073) (lf 128654538260526) (lf 88521223381137)) (node (lf 1450033) (lf 130307900137643) (lf 16107044942) (lf 1450033))) (node (node (lf 10403045515) (lf 68723570860061) (lf 139104597278908) (lf 10403045515)) (node (lf 101715094446217) (lf 15906480331) (lf 105563585773596) (lf 101715094446217)) (node (lf 56628540203047) (lf 53332555767837) (lf 136351656640566) (lf 56628540203047)) (node (lf 132504104607889) (lf 16175177933) (lf 16241279072) (lf 132504104607889))) (node (node (lf 25840603766799) (lf 35738154893344) (lf 3350935) (lf 25840603766799)) (node (lf 12550627475) (lf 62127843434513) (lf 12885426206) (lf 12550627475)) (node (lf 11745452171) (lf 53332488618016) (lf 12885540928) (lf 11745452171)) (node (lf 4094107701) (lf 134706483716275) (lf 138554169589866) (lf 4094107701))) (node (node (lf 6493974569610265067656) (lf 1679555) (lf 105562780467216) (lf 6493974569610265067656)) (node (lf 35736342749213) (lf 16443449557) (lf 704547) (lf 35736342749213)) (node (lf 1941681) (lf 127558852591782) (lf 15435874371) (lf 1941681)) (node (lf 35737953558569) (lf 136355885498580) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 13355901063) (lf 32438948806682) (lf 136905574121688) (lf 13355901063)) (node (lf 47832447049751) (lf 14027399305) (lf 10201186328) (lf 47832447049751)) (node (lf 88521156264080) (lf 136354006204616) (lf 138550143057966) (lf 88521156264080)) (node (lf 62125695688721) (lf 129207784521898) (lf 786518) (lf 62125695688721))) (node (node (lf 13624369291) (lf 12953559227) (lf 3187075) (lf 13624369291)) (node (lf 7969822186296669536392) (lf 8707854109071898132620) (lf 10469769244) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 16980353237) (lf 13087752250) (lf 127005338427527)) (node (lf 63225878470707) (lf 62129655578672) (lf 16107044965) (lf 63225878470707))) (node (node (lf 96216999387275) (lf 106115288670369) (lf 3309929) (lf 96216999387275)) (node (lf 121506840682651) (lf 132505178579089) (lf 704542) (lf 121506840682651)) (node (lf 15771984011) (lf 133606435250403) (lf 128655746220096) (lf 15771984011)) (node (lf 3825655847) (lf 134156727894194) (lf 136355683172466) (lf 3825655847))) (node (node (lf 7674638256168252833928) (lf 1745101) (lf 9664380944) (lf 7674638256168252833928)) (node (lf 53328528793625) (lf 5973401671) (lf 16241279011) (lf 53328528793625)) (node (lf 1062952877965000844) (lf 108807456308923179341512744) (lf 16107724912) (lf 1062952877965000844)) (node (lf 66524816023605) (lf 991335) (lf 66524816023605) (lf 66524816023605))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1796240819f0a25 0x179e0cf81a50a11 0x179c238819d08ed 0xb0616982c08bcf) (w 0x96a2f4c29b0501 0xdf42dc45eb8336 0xd7c1b945ed8b62 0x17c608283588bdf)) (q (w 0x17ce13782730731 0x7ba2fac2bf0501 0xd622fbc0a30276 0x71411245f98592) (w 0x17f60ce825a8bf7 0x17fe1ff84010b45 0x17fc2e6840b0b55 0x147420085108c03))) (q (q (w 0x100420785368c07 0x16ac201852a8a6f 0x5440c246058a6e 0x41408084808c0f) (w 0x182e18483588c13 0x18362a185450aa2 0x114a307c1c9001d 0x4b40e0844708ca)) (q (w 0x64401d839c8383 0x114e0ac81ab0756 0x18460b681710869 0x414309c23304ad) (w 0x185e1d383c88c2b 0x3a30cc3ed07c1 0x34c007461b8ade 0x162c007461d819e)))) (q (q (q (w 0x18862aa800e8c3f 0x3a311c573001d 0x110c22d46258a7e 0x992313c44d04ea) (w 0x18a6126843902ee 0x178a315c13d031d 0x148a316c5ad0802 0x137a317c559081e)) (q (w 0x3a318c4d3081e 0x55c0c846338a4e 0x18d60d3826482af 0x7ec2d54637849a) (w 0x14e20fdc5590a56 0x4f40f84639881e 0x18f61a182808c77 0x4b422a84670891))) (q (q (w 0x167c20085b88893 0x119e10681ec88ab 0x18fe2a184010aa1 0x190626f840109d9) (w 0x110e09684430899 0x108a226c0370329 0x364114464387da 0x9840b582248c8b)) (q (w 0xf41124647847e 0x100c2dc4649844e 0x101c2b1464b8a5a 0xfb41ef464d8ab2) (w 0x19461e284a68c9f 0x1772329c35f0735 0x107a32ac5cf0702 0xe042d1465787da))))) (q (q (q (q (w 0xecc1e646598b4e 0x9340d982648cb7 0x197e09e83768cbb 0x1332330c13d0329) (w 0x130a266c2330462 0x153a331c5490462 0x147a332c4c90462 0xde2333c4b1047a)) (q (w 0x81a334c26d04e6 0x11262e182078892 0x11360b0844d0451 0x3a335c50d001d) (w 0xd14073466d8ad6 0xf2c14e838a8cdf 0x10142d4438b879a 0x70c0f646718816))) (q (q (w 0xa841e746738142 0xc2428e46758536 0x5ec1ce46778a22 0x8f412b467982da) (w 0x8dc0a8821c8cf7 0x19fe1d183908cfb 0xcf4340c23d0859 0xb241e685d88d07)) (q (w 0x1a1e0a681888d0b 0x1a26113816d0455 0x422384650879 0x66c0c2468b825a) (w 0x10fc21e80008d1b 0x10fe1d1842e887b 0x862347c3e50855 0x65c12c4691837e)))) (q (q (q (w 0x1a5611682568d27 0x147234bc19704b5 0x10a234cc55102a2 0xfc1cf469b867a) (w 0xe84215403f807a 0xf3414e82e48d3b 0xec1cf469f8796 0x8c412b46a18072)) (q (w 0x1a961d384328d47 0x64231ec33f0c79 0xbaa353c16d02e6 0xe8421c42eb85e6) (w 0x1aae1c183c88d53 0x10e2356c22d04b1 0x90c21b46af85f6 0x14640cd84888d63))) (q (q (w 0x1ad60c0819d0d67 0xf0a359c5e70d65 0xfe420f46b78746 0x1aee1be83be8d73) (w 0xef235ec389083d 0x6f434546bf8746 0x84c13141bd8376 0x1b060e281f08d17)) (q (w 0x8aa361c19f030d 0x8fc11446c5838a 0x189e313812c8d8f 0xd62364c3ed0865) (w 0x8c412c46cb85ba 0x1b3e18583548d9b 0x10dc368c17b0865 0x1b5619983548da7)))))) (q (q (q (q (q (w 0x86a36bc1c507c5 0xa541bb46d98466 0xb4c16146db853a 0x1b7e1c083ce8dbb) (w 0xa02370c11904c5 0x19d41e586e3876e 0x1b9e16a83588dcb 0x1ba61f783ab0719)) (q (w 0xe7a375c2d30779 0x1bbe1af86ed8552 0x1baa35ec3ab0d79 0x57c377437d86fa) (w 0x1bc616783588ddf 0x1af635e82f50661 0x144c33b86d50661 0xd0407c84b08de7))) (q (q (w 0x1bcc289833109a2 0x145420585108de7 0x1af2377c6ef0deb 0xf741f0835f0116) (w 0x1434377800f07de 0x1bde19e83548d7b 0x187425884d101f2 0x147c289850d0cee)) (q (w 0x1bcc04583e107e2 0x1af428686ef001e 0x71c20185048cef 0xf8c1f7851d001e) (w 0x19dc286839507ba 0x90437043958dde 0x116e22d82748483 0xdcc28ec02106e9)))) (q (q (q (w 0x1bd41af83dd0dd2 0x44c12b4395872a 0x1af628382330cef 0xd52374c2c906ad) (w 0x83421146ef8226 0x1be616983c28de7 0xef21a9c30106a5 0xc041aa46fb86f6)) (q (w 0x7b400e81448dfb 0xec414046ff83d6 0xa021cac50d072a 0xe5428683b105ce) (w 0x142435e8494872b 0x7cc105820d038a 0xdd4010828c8763 0xe341b946bd86e6))) (q (q (w 0x1c0e1c0841e8e03 0xd621a9c2d306a5 0x1c1e28487058226 0x191a384c63d0d91) (w 0xe24212470b8416 0x108410683208e1b 0x9d622c82748e1f 0xb0a22cc3fb07b9)) (q (w 0x164162471180b2 0x14240db84708e27 0xf32238c1050206 0xcfc21947158dd2) (w 0x1c6619983568e2f 0x180a38dc2a70501 0x1bd41af83dd07de 0xd7c1cc850d0e36))))) (q (q (q (q (w 0xf2238ec6f5072a 0x81412b471f8702 0x7b400e81ea8e43 0xd8e13983628e47) (w 0xa32392c0850131 0x9bc155428d84da 0x1ace12986b28557 0x54a175c27105d5)) (q (w 0xd9c1bf41298252 0xd9e1b583ea82a7 0x4e21b4c3690749 0x4ac0e04127824e) (w 0x4e628084488257 0x4b2000c4410001 0x112c09641c1888e 0xdfe232844e825b))) (q (q (w 0x9d21d2c46508a1 0x115c222427588ba 0x622b800087d7 0x3a1b0c27306c1) (w 0x13cc007444184e6 0x111e2ba800e888b 0x3a224c4db001d 0x160c007444b8af2)) (q (w 0x11462bf800e889f 0x3a22bc4b9001d 0x15ec007445d8b0e 0x11ee23d800e88cb) (w 0x72a25cc1030dcd 0x8cc12c44f38282 0xf7c17983e28aeb 0xf240bb83ce85e7)))) (q (q (q (w 0x1c9e0bd84368aff 0x992394c3ef0e05 0xb5c388472b8496 0x1cb61fd83e08e23) (w 0x962397c14103dd 0x4bc1bb4731847a 0x1a4c1e7473386f6 0xa9416147358702)) (q (w 0x1ce612184388e6f 0x15602a82890589 0xef2144c3ab0799 0x254074473b8742) (w 0x1cfe1d083988e7b 0x3a3a0c171073d 0x7cc12d47438032 0x1d1e1d1842a8e8b))) (q (q (w 0x1d26133817304c5 0x10ca3a5c1f30cf5 0x20c04b474d87e6 0xdd2041c0ef01d6) (w 0xa023a7c37b025e 0x11821a4c3490696 0xe0c1b947518886 0xa6414a83c88ea7)) (q (w 0xf3414e83ca8eab 0x1d661af83988eaf 0x1c723adc2b70555 0x1d76286828105ce) (w 0xea61d482a70731 0x95a3aec2a70eb9 0x1d043ac475f820a 0xdd23b1c35f0ec3))))))) (q (q (q (q (q (q (w 0xd6214cc3790532 0x91c21c476585a6 0x1da60f982568ecf 0x10b23b5c0d5044d) (w 0x5741cf4415882a 0x8fc0ae82288edb 0x1dc61c1857e8edf 0xa023b9c1c503d5)) (q (w 0x99a3bac3450682 0x1d041cc41b7836e 0x1cd637487348e83 0x9823bbc2d306ad) (w 0x840a147798416 0xd623bdc37506e6 0xc04211477d8602 0x1e061c382808eff))) (q (q (w 0x1af23c1c3010be1 0xa023c2c373052e 0x14423c3c31d0636 0x99a3c4c51b080e) (w 0xae42f4478b841e 0xe1c35c45e985ea 0xfe4211478d84fa 0x1e4610784248f1f)) (q (w 0x1d9a3c9c3810f09 0x22c0e74767875e 0x1e5e11287958452 0x1ae613e829d0d71) (w 0x1b7a39fc2a50e7d 0x94421c47998592 0x1afe16986be8f37 0x10e23cec3810a32)))) (q (q (q (w 0x1d6428a479f8772 0xa0415385110816 0xa8438e839505e2 0xd7c3c243958a1a) (w 0x1e241ca86f50a1a 0x1bd616483cc872b 0x14541c2875d0ec5 0xe7a38ec5110816)) (q (w 0xba4195866b02be 0x1d7621281e507c6 0x1d723b1c2e907c5 0x14541af83750282) (w 0x1444207840b0a0a 0x1e2430183950e3a 0x1c761198734872b 0x83428486ef0929))) (q (q (w 0x1dc2377c4210416 0xb242bf475d8536 0x1e761bd879c8aff 0x199c28381c50ed5) (w 0x44c39a822d0466 0x83410584950a12 0x141e28f87890c06 0x1344372847106a9)) (q (w 0x1464283842107de 0x14143c4850d06a6 0x145428f879d081e 0x145c18085110816) (w 0xd4e3018513072a 0x146436482d30e75 0xdec15083810c7a 0xd4c1f686ef0a1a))))) (q (q (q (q (w 0x103c20585050a2a 0x1e2428986030a22 0xb4c37d43538602 0xe5428b83a30a26) (w 0x10841d883e088e3 0x1cba1d8c6030f12 0xaac19845078146 0x29413d8009019e)) (q (w 0x34c073427b8642 0x2c4140866b009e 0x9ec18e80a1015a 0xf5c0f681eb0282) (w 0xec41f7841d0f0a 0x145420785050a1a 0xcf425885110816 0x1e241ca83530666))) (q (q (w 0xaae23885130c06 0x83410587070929 0x144420785050602 0x199e28982d30c06) (w 0x199c21083d50f09 0x102c28a850d0556 0x11c430187890a22 0x5cc0ba80ee8557)) (q (w 0x9ec37280ad0162 0xf5c0f681eb0282 0x14141d883ef083a 0x14641c08785081e) (w 0x144420585150556 0xd4c199833d0962 0x180c3c48513072a 0x1c3a056c51f0a1a)))) (q (q (q (w 0x1d7405682f107aa 0xaac28c83810f0a 0x103c20585050a2a 0x1e24286851f0a22) (w 0x1c9c36440ad8c06 0x2b413dc3ed01df 0x1e2430183530666 0x14241858704815b)) (q (w 0xaae106820b092a 0xd4e28a879d0c05 0x180a1d8c1c5044d 0xb4c21282ab8556) (w 0x102c207850506a6 0x145c28f86030a22 0x10942bf82aa883b 0x14141a9841d0a32))) (q (q (w 0x147c288840f0816 0x3ba155c5170c06 0x102c28a83850c7a 0xaac1f6841f0a22) (w 0x1e242868395015a 0x10d2056c5130c06 0xecc36440ef876a 0xaae173863d0502)) (q (w 0x5121a9c23f04c1 0xebc21a43958702 0x11c60da83cc883b 0x1256212820d0ef5) (w 0x12c631e874d0501 0x10b2282c10d06ad 0x74c09543e787ce 0x143610582628257)))))) (q (q (q (q (q (w 0x144e13a846306cd 0xf7228ac3ef07b9 0xe0424a451785ce 0x147e0a083768a33) (w 0x143a2bfc1b903d5 0x6cc1e640ad815a 0x17a420f4603876a 0x10641e446678866)) (q (w 0x9821e4c3b30866 0xbdc1fc466b832e 0x99a37dc4210ddf 0x3c41aa470582e6) (w 0x1c061af87008e0f 0xd62387c1610451 0x12ca393c2c505fe 0xc2c1ac472f8dee))) (q (q (w 0x1d361af839e8e77 0x105a3aec1a504b1 0x1a4c0c8415382a6 0x1dae0ce8258882f) (w 0x606480cb0001 0x1e260ff823b04ad 0x1e7611781fd04ad 0x4b232dc2df0cb5)) (q (w 0x35411447a18332 0xbdc17883dc8f47 0x1e9e03081928f4b 0x6423d4c1af0321) (w 0x5ac0ca47ab8356 0x6c439547ad8326 0x7260e482268f5f 0x1ec6114808b0449)))) (q (q (q (w 0x12ba086c10d095d 0x5441c847b3846e 0x1ede09781868f6b 0x3a3dcc2b505c9) (w 0x72c1f147bb8112 0x1efe0d285748f7b 0x150a3e0c13d03dd 0x1f0e1168233044e)) (q (w 0xde23e2c1710795 0x42c36641438286 0x1f1e15083768217 0x60a3e4c3470979) (w 0xdec1df47cb833e 0x107a3e7c4250f9b 0xd4a3e8c3e50602 0x54410c47d38366))) (q (q (w 0x6400d83788fab 0x1f6636684bc8faf 0x15fa3edc12f0305 0xc8c21b457f825e) (w 0x72c195839f0442 0xfb41ef83dd011e 0xe6c15b839e8fbb 0x16c02e846c856f)) (q (w 0x137402b847c873f 0xb4c23e439f873e 0x1f8616b83c48fbf 0x12fa3f1c2a10711) (w 0x40c23b47e5847a 0x1db23f3c55b09ae 0xf7404781cb0656 0x31c25d476d87be))))) (q (q (q (q (w 0x131a3f4c54109ba 0x1fae2a684e9018e 0x1fb62ce86f70975 0x8a23f7c3ab0735) (w 0x135a3f8c39b02f6 0x11223f9c55700ba 0x63c00c80370f62 0x1fd60aa82290322)) (q (w 0x6440c780370e85 0x1ec611487b10e87 0xbec1fb47f782aa 0x1fee21c87f9886a) (w 0x7c23fec1ab0e85 0xfea3ffc13b0146 0x1d0a400c3df05e6 0xb541ab480381ae))) (q (q (w 0x201e14c828c900b 0x91c1d787f90ecd 0x202616a860a8ff3 0xe6a357c6af07ed) (w 0x1abc1fa480b875e 0xb5416e859687eb 0x1b2c3ef83588d5f 0x203616b82c48fbf)) (q (w 0x8a2407c3a70795 0xfb421a481182b6 0x205619e84ae9027 0x205e3eb813f0325) (w 0x190420386c909d5 0x740c9481989be 0x20763dd881b802e 0x10e240fc1ef03d6)))) (q (q (q (w 0x5b40b888218c7a 0x5ec0bb87f49047 0x20960ac87ee8feb 0x209e21087e30845) (w 0xfe417b827d0e19 0x9fc172470d904e 0x208e411818e9053 0x20ae0b88177031d)) (q (w 0x1904207820d09a5 0x204c276482d89be 0x20be20283ff09d6 0x1e8a35dc19d0d75) (w 0x90c13047a38492 0x4bc1cf81869063 0x5cc1c383d09067 0x13941ff882f09da))) (q (q (w 0x199a1e8c3b50d56 0x101427684eb07da 0x1342333c4db07fe 0x1d5c0cb81ab1066) (w 0xb8433384e506ee 0xed41e8829d052a 0x199e1c083ca87a3 0x136c41084311031)) (q (w 0x10c431e84328863 0xf461e883b509b6 0x10c61ac830909bd 0x1392219c2e10501) (w 0x137c320840b0702 0x1ece07687b29033 0x20be17482a90891 0x1d82419c1710eb1)))))))) (q (q (q (q (q (q (q (w 0x1d861af828b105e 0xa0438d8833056d 0xfbc1af84db0ec2 0x71c22447618c82) (w 0x20be1ba877b0042 0x1400f81ef0395 0x20bc1b8841b051a 0xa0415b815d02b2)) (q (w 0xf8c32083ef09b6 0xccc3d9437186be 0x5f40bd84290856 0x20bc0ac839b0742) (w 0x22c04284d506be 0xe1414584490c1e 0xf943b083e306e2 0x13bc320835f09b6))) (q (q (w 0xf7419587408517 0x194a145c28b06be 0xdc61f683af0c22 0xdc4145815f0dd9) (w 0x1122145c35f0c82 0x10a6047837189e6 0xbcc1fd83850e35 0x57c26d842907be)) (q (w 0x109c0ae81710eb2 0xa2c2f7835f06f2 0x140e381428853 0x1d8c1b8c37906e2) (w 0xd7c0ae815f02b2 0x1f2c23644f38516 0xa8c22487d700f6 0x13a41c684f3053a)))) (q (q (q (w 0x10a427783ed07a2 0x13441b883df07c6 0x5ac0b7815902ba 0xde4097814d02be) (w 0x57e14585ef06be 0x72a214c35f1016 0x1b0a279c13d0fea 0x1a8403d846d073e)) (q (w 0xa2c1bc812f06e2 0xefa1b8c4d106be 0x1f5c03d846d033e 0x13441b881c50286) (w 0xa8c1fd83df09e6 0xdec1c6827d053a 0xe8414585ef06f2 0x10a40be817709d2))) (q (q (w 0xdc61af815f0736 0xe1414083ef0a2d 0xa2c2f784db06e2 0x1fbc1af815f056e) (w 0x1fba1b8c35f02be 0x1c02214c35f02be 0xa02279c27d07de 0xebc2798459070a)) (q (w 0x17bc26d808f07ba 0x57c15b839b0516 0xdc6214837106be 0xa041c283af07f5) (w 0xadc1b883df05e6 0xa2c2f7815f0736 0x13b20afc4db06be 0xa2e1808309084a))))) (q (q (q (q (w 0x10ea179c20b06a5 0xe321b8c34904a2 0x82c21243fb853a 0xc2418784a28853) (w 0x12ac18585b8861f 0xc64250430f861e 0x23c0e843198b3e 0xc642d5443b87b2)) (q (w 0xc2c2c6430f861e 0xa8c03d4319893e 0x12a418585b689e7 0x1a8612682608a2f) (w 0xe40c746c3834e 0x7ac04481d08e03 0x92c13141d183de 0x1c040c947598412))) (q (q (w 0xc04212830e8e03 0x8a40b087ba8ec3 0x45427047b3844e 0xf0a304c60908da) (w 0x86a354c3330d52 0x1fbe11b87cb818e 0x1fd6118810f04b1 0xd92405c27f0641)) (q (w 0x18243f3436584e6 0x1c5e1f887168fcf 0xaaa1b5c36b0a25 0x43c37b42ab84e2) (w 0x19400180668a27 0x19e089872080cb 0x17bc1af851d0519 0x17be15d82e48a3b)))) (q (q (q (w 0x123a390c21304c1 0x12ea417c59d05aa 0x63a419c46b05aa 0x202c172483582e2) (w 0x20de09e838a9017 0x209a41cc01703dd 0x19fc2b34827827a 0x1f7c35784889077)) (q (w 0x209c0f747df86b2 0xdd414c838c907b 0xe360b586528533 0x1082048c0910c4d) (w 0xb5c2c7483f8702 0x201c1bc48418902 0x210e154839c900f 0x63a422c347086d))) (q (q (w 0x18f421b484782b2 0x212e00686249093 0xc82179c1b305e5 0xed421c484d8cea) (w 0xed41fa80ee909f 0x214e0b8822490a3 0xefa3e6c7cd0841 0x69c1a948558746)) (q (w 0x216619e877690af 0x8a242dc23f04c5 0x4643ac485d848a 0x217e068885c8eb3) (w 0x740f6486182c2 0x1f8200ec1c50ee6 0x8b4112477386f6 0x219605180be90c7)))))) (q (q (q (q (q (w 0x47a433c3270451 0x6441c48698362 0xa7414d84249073 0xfe60e283f890d7) (w 0x21b611580370d4d 0x63a437c13b0329 0x21b411248718356 0x21ce0b9870090db)) (q (w 0x10a243ac13d03d5 0x1bf421244298df6 0x108437784248df7 0xacc0a5862690ef) (w 0x1bc038825b06ae 0xb5425c83070606 0xc0c313487980b2 0xd5c159814b0526))) (q (q (w 0x1bc038825b0be2 0xf3c1d982e480df 0x1d402840718796 0xf3421c817f01c2) (w 0x9dc3a083b502d2 0x2082028c00b04de 0xd8c02882810766 0x47a028c3ed07e6)) (q (w 0x1dea03ac1ef0146 0x6cc13040e18702 0x15c0c3414b849a 0xa4e1f6842082d3) (w 0x3ba159c2df0501 0x6cc0a583cb0836 0x1282313c3b5049a 0x14aa04dc09f0136)))) (q (q (q (w 0x26e04d8497013a 0x27607d80ff0901 0x60a04fc05d058d 0x3f412b40fb829a) (w 0x102c2cf42c783f2 0x86c018812890f7 0x1740c340318432 0x102420785a88253)) (q (w 0xd541f2877e90fb 0x1f2c26f487f885a 0xe4019817e9103 0x1ad42f385608067) (w 0x1ad61d187b48bcf 0x63a441c1ad04c9 0x221e112888583ca 0x9cc138827908b1))) (q (q (w 0x222e0e283e09113 0xb12446c1b104c9 0x10242954287850e 0x223e09e882a8813) (w 0xd62448c33301d5 0x15c26f4893861e 0x225e33d84bc912b 0x110a44cc33504e9)) (q (w 0x7641b5489b8476 0xcd422d41d9866a 0xc5437843358672 0x1bc619c8898862b) (w 0x186a44cc1fb04ad 0x44093489d81b2 0x60a008c183030a 0x21b2093c3bf0e9e))))) (q (q (q (q (w 0xdfc008474f82c2 0xb4c2c640118382 0x21f41af85a286ff 0x28c05e486d881a) (w 0x227e0b28190817b 0x1b72450c7d7100d 0xf1239fc6eb0e7e 0xcf425e48a386f6)) (q (w 0xcd420a8354914b 0x1e2412b83150886 0x1e2619e843e882b 0x15d221ec0cb0879) (w 0x1a442d448a7832e 0x22a61bf83588d23 0x156408282331131 0x22b60ac85a49157))) (q (q (w 0x22be29582c70941 0x169c458c1710ccd 0x19fc459c5a70356 0x137c2cf814d1156) (w 0xf7c1c7836106b6 0x22ca1c7c543115a 0x181420685a30e8e 0x8cc295838f07ca)) (q (w 0x1a442a188ad0ab2 0x1564119852b029a 0x1d7c2cf438f8a86 0x1a4611984df07bf) (w 0x1a721efc23307bd 0x21b43b6839b07ca 0x16942ac82330a56 0x1d1e43e852a8d3b)))) (q (q (q (w 0x10342d1469d8d3a 0x1e0c38148ab8a56 0x10ac23f83e505aa 0x1c7c1e783a1035e) (w 0x6ac33341af8702 0x1c0c1f2842b0742 0x6bc16485f10602 0xdec3e885f0835f)) (q (w 0xe8c35f82d30856 0x1efa0d7c1af0b4e 0xedc38f47d18202 0x109418087870bf2) (w 0x22b6082856f0702 0x10841bd86eb0b19 0x22b42d383a30d1e 0x12840f982330b3e))) (q (q (w 0x22ac34881fb03f2 0x1a7426f85590a56 0x1caa1c7c543071e 0x46c395468f8232) (w 0x1a7602c847f0d23 0x4022802300d9 0xa3c19c833507d6 0xb54162835706b2)) (q (w 0x92c132811b08fe 0x69c34784a10d3a 0x15b406380cb097a 0xe3c2a184f70b42) (w 0xce41b5842a8047 0xc5c18983570742 0x18c25c82d50066 0x1284132811b08fe))))))) (q (q (q (q (q (q (w 0x137c2b6868f0496 0xdaa019c58d07a6 0x10b4158829105de 0xd54217835701ba) (w 0x4fc01984bd067a 0x5342d18191031e 0x874201840d0376 0x163401181a70436)) (q (w 0x137c295856d0b3e 0x8e2a1838f07a6 0x94036802f0089 0xcd419c812d07d6) (w 0xc5c1ab82c30de2 0x128423f84b905aa 0x1a74132868f0236 0x15b42cf858d034e))) (q (q (w 0x12f41c784f70b42 0x150c11b8235045a 0x1a3a011c4df0046 0x8c3a34025834e) (w 0x12f401284a08047 0x167c017c0f901fe 0x8e011838f09be 0x964019c1050b3d)) (q (w 0xdca022c233032e 0x1e1c14a841f07ae 0x199c1c082bb05ca 0x1d742d3406d8dbe) (w 0x181420685a300da 0x14ac23f82330ade 0x32e11988ae80db 0xa0206ec8a70a85)))) (q (q (q (w 0xb7c17087870e52 0x6bc01841bb8dbe 0x7041d282330302 0x15d40d1825703ea) (w 0x168c2c681bb0b4e 0x16840368605081a 0x6e4295856f09ee 0x37401184df0466)) (q (w 0xcc2cf85590a86 0x150c06584df0ab2 0x14ac43e84df0ab2 0x1b604781ca8063) (w 0x31415283330662 0xb5410d82c306ae 0x137c017858d00b2 0x150c01181b90062))) (q (q (w 0x32e0d68690811f 0x18c3d6812f03c5 0x7cc0e580050012 0x23c11681a704c2) (w 0x26c29580cb08fe 0x6e43f784bd004a 0x137c01885430046 0x1d5c1a440238b3e)) (q (w 0x1ab2018c3b50872 0xaf43c3408f832e 0xfb42118813086e 0x23c12d81f303f6) (w 0x8c2d6856f032e 0x9442d6408f8ab2 0xfb4302409b8046 0xd1c01185ad086e))))) (q (q (q (q (w 0x26e04d80230b5a 0x32e151829f079d 0x16b206ec31108b5 0x1d7a0d1c0230da2) (w 0x16b40d7c3ed03f6 0x150c25e82310046 0xd5a0f1c59f0ab2 0x1dfc1aa41f586fe)) (q (w 0x68c19981f4851f 0x18f20d1c59f03c6 0x6bc21b41e38eae 0xf820d7c5590b3e) (w 0x8c40d782918646 0x22620d7c559097a 0x12f411881af07da 0xae41e641af8ab2))) (q (q (w 0xd843c383a70d4a 0xfb432783810846 0x15bc0f981fb0526 0x8c401185ad04ae) (w 0xac62ac8543097a 0x26c15881a30b4d 0x26c0d7808f09be 0x137c01185ad0a86)) (q (w 0x26e34a8558811f 0x14ac1f684030b55 0x8c2d6809b108a 0x14ac2ac84a103f2) (w 0x8c4163409b811e 0x23c250809b097a 0x137c2ac852b0a86 0x26e18086ca811f)))) (q (q (q (w 0x94421b41a388fe 0x7e61288030835f 0x1d1a158c3a70ccd 0x6fc44042c7811e) (w 0x1564118852b0b52 0xc4644c855885df 0x1d1c18883ed035d 0xc420d7c0230b5a)) (q (w 0x6bc25e82ef04f6 0x6be2a180230b5a 0x22c042817d01d9 0x10e41eb843b0f7a) (w 0x8c425e81cd086e 0x150c16381af045a 0x6be2ac80230b5a 0x6e40df808f0b51))) (q (q (w 0x12f2047c52b0a86 0x73626f83470f96 0x15640e682310f91 0x16b42a1808f035e) (w 0x156426f80330046 0x23e1f684368067 0xcc011824d0b59 0x6bc0478746835f)) (q (w 0x6be01185ad0c0a 0x169c2cf802f03e9 0xccc01986050c4e 0x8c2d681af09be) (w 0xbe0ce85748047 0x16b2019c1e10431 0x8cc3b441af914e 0x109417b86e4839b)))))) (q (q (q (q (q (w 0x15bc2d38659107e 0xe843da42c78b46 0xce019818885df 0xcc188c05d0b19) (w 0x14ac2a180230a22 0x87c064843c8067 0x4d40f081310382 0x13dc2d0856d0312)) (q (w 0xc4411a852b0a22 0x16b401185110066 0xe143bd40338a86 0x1db41f782b70502) (w 0x1694206886d0b46 0x15bc019814d02a2 0x8c288852b0a86 0x137c295860510fa))) (q (q (w 0x32635b85a48067 0x53c09a81310379 0x7ec3af84de8263 0x14aa09ac5590b3e) (w 0x41426f414f881a 0xbc41d98280837b 0x169c38186670cea 0xf8412a8197033a)) (q (w 0xfb42b781b903ba 0x14ac43687dc8383 0x7743ea85a483bb 0xcc2d1852b0382) (w 0x21f42a180230a22 0xd7c3ee41c18a56 0x53c0e0813483bb 0xd1c04741358ab2)))) (q (q (q (w 0x12f4116887d0383 0x156409a86050462 0x4d6019852b0a86 0xaca0f0c6db0d55) (w 0x1b742c642358e2e 0xbbc4094255854a 0xf72159c35b049a 0x1694159864f00da)) (q (w 0x14442a181dd07da 0x181409a80330046 0x14ac43e814f0b46 0x1b61d383cc8047) (w 0x4d62d683df0a85 0x8cc20a414f89be 0x15b426f81050b1a 0x16b42cf84f70b42))) (q (q (w 0x16ac0a782030a86 0xe740298254829f 0xe7212ac1590322 0xa0415382b382b2) (w 0x108c21283ef078e 0xb243be886b0ade 0x65c09a81f30512 0x167c08285ad0aea)) (q (w 0x1b8a177c14f0a86 0x1b8a178c42307de 0xf3c1c382f10f4a 0x1b62178c56f079a) (w 0xcd4221800103a6 0x16402a82c5050a 0xfbc14082df08fe 0xd5c1ac83010846))))) (q (q (q (q (w 0x15bc27b85a10ada 0xbc443582c90292 0xeec163836d06c2 0x16342ba819705de) (w 0x150c2cf81050b5a 0x60a7813503e6 0x1561f787a50845 0xdec1de83a104a9)) (q (w 0x7cc1ac8301084a 0x53c2ba8197026a 0xb4c2a181050b5a 0x16342cf80010b4e) (w 0xdec3be84248293 0x5242d283a3077a 0x7cc00085a705a6 0x53c2d6858d026a))) (q (q (w 0x62cf84df020a 0x150c2d6804509bd 0x5ac0bb839c808b 0x5263be8422826b) (w 0xf341e783b70f01 0x95416f843284ab 0xdb41b08055050b 0x1dac2d34055858e)) (q (w 0x150c0e685ac85df 0xc462cf810505e3 0xb7c14083ef0291 0x21ac12c819b08fe) (w 0x15bc14482c90622 0x137c08280010a22 0x167c2d68233029e 0x1520a4c0450a86)))) (q (q (q (w 0x1a3430a847f03e6 0xeec0a485a502a2 0x14442c6805d0ade 0x16b40a784df0002) (w 0xbbc02285430b3e 0x137c08280010a22 0x150c2d682330b3e 0x864040812a8003)) (q (w 0x6bc2a14045843a 0x20633882c680ab 0x19c42d1813d03a1 0x8c288800105e2) (w 0x7ac380881c8257 0x15620a4c13d0f82 0xbc4040405580aa 0x1564000814f00aa))) (q (q (w 0x150c2d682330ed6 0x15640de85590256 0x20dc41140018b3e 0x15bc1da81ab0eae) (w 0x1c0440f40558046 0x15602a85a68103 0x2082095c1f30d2d 0x154000414f8eae)) (q (w 0xdc435184bc80ab 0xed41e587570836 0x150c2b781f30356 0xd8c1d484b0835f) (w 0xb241ac83010c86 0x6ac0a4806d0eae 0x6bc011856f074e 0xbbe0d585a68513))))))))) (q (q (q (q (q (q (q (q (w 0x190c1ee86750555 0xd8433882ab87da 0x15bc01181490b46 0x169c0d7828905de) (w 0x42ac859f00aa 0x6be1fe85a880ab 0x4ac300813d108d 0x28430d42898046)) (q (w 0x10d41eb81f10ffe 0xa641b2821502da 0x4f4380818f106a 0xa24300812b0046) (w 0x1541dd80010ab2 0x104c36541f18a22 0x65c0d4847f04b6 0x8c2d5856f0292))) (q (q (w 0x167c2ac81f10c02 0x1b220f8c51100aa 0xebc0ac839d064a 0x4f434b818e8513) (w 0x5641cd828906c6 0xbbe01181f3075e 0x19c432187e30525 0xd22178c5a30776)) (q (w 0x190c149808f0542 0xc4e17782f08623 0xc4c09e828903a1 0x2212144c02305de) (w 0x19c41f6864f0c22 0xd840f980230d2e 0xd9445042ef8b46 0x63c41a816d1026)))) (q (q (q (w 0xbbc09e86970326 0x68a177c02303e6 0x5240e886430352 0xa2417782f1027a) (w 0x15bc288805503e2 0x42ac859f0046 0x68e356855880ab 0x7c621c87f50f91)) (q (w 0x15642cf85430346 0xe2c0cb8001074e 0x1f620d1c001074e 0x2082144c56f0692) (w 0x194c177c75702da 0x6bc1d3856f071a 0x68e00085ab0346 0x1564178c19d0d59))) (q (q (w 0x7c42cf431380aa 0x7c41d086ba83e3 0x168c2a1819d0626 0x156400085a70b56) (w 0x3ea0f8c1a300aa 0xebc14c8653025e 0x6bc2d3819d06be 0x42ac81a303e2)) (q (w 0xda207dc5ab00aa 0xabc1b441a38ea2 0x6120f8c7b50726 0xc40da847f112a) (w 0x9641168231097a 0xc62a181510ade 0xc4e1c182e1079d 0x15bc1da82350799))))) (q (q (q (q (w 0x66c23f81af0626 0x16942d58031032e 0x54400840318c02 0x44101825a8023) (w 0xdb43b5822f033a 0x8c0ed85ab0b4e 0xc42d084f70a86 0x156407d85a50c02)) (q (w 0x204a008c0550002 0x168c33883a70d5a 0x11fc16f84b08063 0x65c0cd806d0eae) (w 0xc62b783a70062 0x68a07dc3ed01dd 0xe4c0c182af0266 0x3ec2d4835d0f6a))) (q (q (w 0x168412c822d045e 0x5441dd842709ee 0x1da415541338a86 0x60e09981970ce2) (w 0x11842d4835d03e1 0x8b4117844301f6 0x54409981990306 0x168c01885a506c2)) (q (w 0x109c2a184f70b42 0x1c6421c40318776 0x203c164817301f7 0xc41c083a70c2e) (w 0x65c1da86668267 0x1d5435e418384b2 0x7041b28373076a 0x60c1168231097a)))) (q (q (q (w 0x15bc01883810266 0x169a018c59f0a86 0x1564008803105e2 0x19c2099c00100aa) (w 0x60e2d183af1026 0xe1437d819d0e89 0xebc21c83330512 0x167c2a181330306)) (q (w 0x4401885a7033a 0x4ce02a85590002 0x8c425e81c10ce1 0x169c0ce85a304b2) (w 0x6743ed83748307 0x7420d1c0310b4e 0xe141b8841b0fb6 0x674011856f0346))) (q (q (w 0x68e0e080310b4e 0xd940d183a1024d 0x1dac11884bd0382 0x16940a882f10306) (w 0xc42d3819d0266 0x15642a180550022 0x1cf414040118002 0xe1418e84248063)) (q (w 0x6f40084055841a 0x1d8a008c5590b3e 0x16c0c24127838e 0x60e3d780108267) (w 0xd5418488050b35 0x100420385de8347 0x7c6373859a8383 0x7c211ac0590b35)))))) (q (q (q (q (q (w 0x4ec04041f18802 0x5ac42e4289800e 0x218422e42ab81aa 0xbfc16242898512) (w 0x15c2cd82d5055f 0xc242768289015a 0x19cc0f882ab0513 0x7c607881230a6e)) (q (w 0x12241e6817110b9 0x11f41ac82c905a6 0x3c409182ab01aa 0x7c60f8848d0612) (w 0x2172155c4010919 0x5bc07642f181aa 0x35418bc24510ba 0x7c60f880b30246))) (q (q (w 0x1bda19cc05f0c65 0x159c2b284b70612 0x6460d4819086bb 0x115c1b4c16100be) (w 0xdae2fb86730a26 0xc241b583690c3d 0x105a1b5c5f70ce6 0x117411e816100be)) (q (w 0x17dc1b585e30996 0x4bc343436b8ce6 0x8a21bac1eb0456 0xe0e0bd837f82e2) (w 0x7141ba805d0b35 0x13b41b580ad0382 0xdae07881170802 0x741c6c0d9001d)))) (q (q (q (w 0x1a4c03d438f8b0e 0x11741648037006a 0x3c405780a306ae 0x50420285cc806b) (w 0x7bc06c85df08ba 0x8f41b5838f006a 0x10042f184cb067a 0x14dc1ae8673022e)) (q (w 0x7c408b803581e2 0x178c33d84ca815f 0x7cc200856506bb 0x7c408b80af06d7) (w 0x91411340af81e2 0x28c06c862283e3 0x2be0578454871f 0xe9623982d50a51))) (q (q (w 0x1c9a1d9c19b04b1 0xe9429483bd80b2 0x134c1d2c40f08e6 0x45c07883c7881e) (w 0x172c283844e87bf 0xc5a1f5c40b080e 0x2d61068423016a 0x2d41fc8095062d)) (q (w 0x2bc06a81f1016b 0xd7c15b41f187be 0x1cd43bb8532856f 0x14a4297833d047a) (w 0xf7e207840b0966 0x104e20784070a69 0xf7a20ac23d10fd 0xf7e05781f101e2))))) (q (q (q (q (w 0x1ddc18086550849 0xf7c31c441786aa 0x10ce33d84b287bf 0x105221dc40f09a5) (w 0x10f62598415867a 0x5cc3334461881e 0x741f544b182f6 0x21fa30ac67308ae)) (q (w 0x185411e833d041a 0x1856078820d01b2 0x176230bc1c50d11 0x2192343c5cb0e6a) (w 0x9e417e800f004e 0x834339842307f2 0x1a3e20384c885fb 0x1ddc3434691847a))) (q (q (w 0x3c420584070b32 0x1a5e19e868e8d0f 0x185430b86910d0e 0x1a1e0da82848c2b) (w 0x7bc21081410712 0x28c18e831b0dde 0x36430f82fd000e 0x1a461068673038a)) (q (w 0x7b405180d90c3d 0x1a4430a820d0ce6 0x1782348c6150246 0x1a4430b869d880e) (w 0x2bc0f883df0c2a 0xc5a1efc62f03e3 0x2ac051862101a2 0x2ae106867303da)))) (q (q (q (w 0x48c05580d50169 0x2ae0f883df015e 0x21fa05ac1c50c99 0x28c310803d10c6) (w 0x3c405a81ed0d12 0x12dc19e820d0ce6 0xf7c0558567022e 0x14b201ec0af03e2)) (q (w 0x2d601e80ab881e 0x7c60e284070b6d 0x7c40f6838f0d11 0x2bc01e820d0ce6) (w 0x3c41d2403d816a 0x1232057c43b023a 0x2d60d183550612 0x68e26588330c15))) (q (q (w 0xcf42f1882f0c15 0x14ca0d1c0b50346 0x122218bc52f0702 0xe3e357847d05a6) (w 0xf7e1a9816b0d8d 0x3c41ab82f3071d 0x71434b4615823a 0x71434e81190c2a)) (q (w 0xf405782090c8e 0x47408c80f10346 0x1a460558615807a 0x1a4410481f10c8d) (w 0x1a3201ec03d0c2a 0x5340aa80ad00ae 0x185420784728c2b 0x38c06f82290c5e))))))) (q (q (q (q (q (q (w 0x148a071c03d0246 0x45c078840f087a 0x10ec29b863901c6 0x191e19386888c2b) (w 0x18e420784330a45 0x7cc07880e3022e 0x38e30a882d0c2a 0xa3a219c2fb07f1)) (q (w 0x10cc19980f1041a 0x1232071c03d01c6 0x5ac1aa83090512 0x45c19980b48513) (w 0x2d607180f1007a 0x38c05a80350245 0x38c05a80f106d6 0xf7a01ac03d0c8e))) (q (q (w 0xd40578209064e 0x7c42964035807a 0xf43238035081e 0xfbc17c8422806b) (w 0x3b40428097039e 0x102c297403d82de 0xa841904085881e 0x25e211842105ea)) (q (w 0x13ca057c1550321 0x103c24b40b590d6 0xf419986cf01c7 0x14ca01ec0d50452) (w 0x3c401e41918eca 0xd41088245006a 0xf601a81210a6e 0xfe2147c3810849)))) (q (q (q (w 0xe0441f842505ee 0xdae0fe87a085eb 0x176417a812b0dbd 0x7141ac82c905a6) (w 0x172c32680f10b32 0x145c20581c5080e 0xd401e81c5080e 0xf601e81c50382)) (q (w 0x10e2095c6e900f5 0x34440842f582e2 0x1086106867307d6 0xed41e64433838a) (w 0x148e123885289e7 0x1e8c1a3824905e9 0x1f32297c12305eb 0x1b4a30ac3ed0742))) (q (q (w 0x191e123817110ce 0x191a30ac19d0c29 0x5c43ca469187da 0x1a4601a8691048e) (w 0xf7434bc2730f0d 0x1a9612388128d3b 0x5ac0b780290255 0x10e411483330c7a)) (q (w 0x2406b8069048e 0x1a940e78005001a 0xd429780f10d22 0x4ac29180348257) (w 0x10e419382268a5f 0xfb414886c88d23 0x14bc12386908523 0x4ae05580350256))))) (q (q (q (q (w 0xd5a1bfc24706fd 0x66c099452f871e 0x5ac0a74133829a 0x53e123837f0452) (w 0xc9c355c247109d 0x17ac240414f829e 0x1aee16985328d5f 0x1a42365c2c90be1)) (q (w 0x4ac29b46d18a46 0x1041cb875a8257 0x23c21c82eb0662 0xd1c12480d5086e) (w 0x17ec1f540418f46 0x19cc1bf817101b2 0x1eea124c247041a 0xa405f80a302b6))) (q (q (w 0x2fe10687870502 0x26405f800b07d5 0xc9c1a182fb0452 0x10e421a88130d22) (w 0x26610686730082 0x158205fc249048e 0x2fc09142498dd6 0x4ac10686730082)) (q (w 0xdfc3fd40bf806a 0x91c175c227038a 0x9c41c807a85f7 0x9f413c82e3001e) (w 0xee40bb85fb07ee 0x19cc0b886ab02fa 0xc9c06c8439086e 0x100422e407b85d6)))) (q (q (q (w 0x5f606c82230e46 0x112a1bfc05d06e9 0x7021cbc44f080a 0xc9c21c81710bf6) (w 0x2fc12382eb85d6 0x48a05fc0350256 0xcf443f412b81aa 0x16b420a84bc87ef)) (q (w 0x4ac08b859f0ab2 0x11fa095c0bf01e2 0x8a40a685590d1a 0x2b405f8245073e) (w 0x1ba220ac1230256 0x11c42d3444f81e2 0x113e0788777089e 0x11c60ce82850b4d))) (q (q (w 0x16b425e833d089d 0x45c1c1859f0b1a 0x4ae05f812b082a 0x1c22d82ed04a9) (w 0xb2416782cb1136 0x11bc241848f08f6 0xd5c0cb819908f2 0xbb612d85eb04ae)) (q (w 0x14bc176880508ed 0x33605680d1019a 0x1d5c1e682b905c9 0x5ac0b780ed0a5e) (w 0x91406683830452 0x5bc19980ec819b 0x3542c68229019a 0x1abc2ad40cd848a)))))) (q (q (q (q (q (w 0x2b405f80f1019a 0x48c09580b303e6 0x156444b85ac8167 0x131c11e85dc819b) (w 0x45c07880cc81db 0x2fc09581f30166 0x11fc0fd85ea8257 0x225a15cc0f10ab2)) (q (w 0x45c2ac85ad03f6 0x2fc078812b0572 0x15bc0a7412b815a 0xb4c354877683f7) (w 0x169c0ce86ad033a 0x15642c681fb83f6 0xbb62cf80f10573 0xed40da81e30d55))) (q (q (w 0x37616580dc83c7 0x116a20ac1e30b4d 0xd52227c33b066e 0x4aa06ec35701ba) (w 0x4ae05f80ad05da 0x83433980410245 0x2272059c12b0166 0x19c430b82ed803a)) (q (w 0x1dac3988197058e 0x19cc07885ad047a 0x45c25e8559041a 0x15642c681fb015a) (w 0x2fc05680f10b3e 0x8a2059c0b30256 0x3c406a86ad0266 0x1564091819b0b1a)))) (q (q (q (w 0x4ce05f80ad08fe 0x7cc33982ed06fd 0xf9c2d481c50cf6 0x16ac2d6823d067a) (w 0xc5406e41fb815a 0x8e412d82030886 0x67420a40dd84b2 0x15b407880dd05db)) (q (w 0x12f42b784f70b42 0x113a1f3c0ad022e 0x96c1018443062a 0x9d220ac2590472) (w 0xcec11c87a1062a 0xbb420a4337866e 0x12f426f81fb07ce 0x16342d58133022e))) (q (q (w 0x13dc2b7859f0ab2 0x4ac078856d0b42 0x2ce05980bf015a 0xeca05fc22d0ed1) (w 0x12042a2812b8466 0x8f439a41338b76 0x154c25a854d0a92 0x11f4095859c85db)) (q (w 0xe94099412b8a82 0xe9405541338022 0x4421d801101e2 0x103c290433b8166) (w 0x12cc3a5843c87cf 0x171a21ec40f0a72 0x15ec2e885d30376 0x190c16f869688b7))))) (q (q (q (q (w 0x17242e5806d0fba 0x77415885d888df 0x13a20eec45b08de 0x8c412c819d07a2) (w 0x5440ee42b1895e 0x7cc10e840b080e 0x96412b8197033a 0x134c2598231018e)) (q (w 0x3c421e83e7081e 0xcec0558117015a 0x420eec0b30022 0x18bc0ee80b30a6e) (w 0xecc11d806e83bb 0x101c2a786430aa6 0xb5402d84d50f06 0x3c423a819b0a82))) (q (q (w 0x7741068011015a 0x2cc2a3853d09e2 0x8e40a382068477 0xcee12c825b030e) (w 0xcf411e876b05d9 0x1532176c4b50aa6 0xfb441f833b033a 0x101c2a4854f05da)) (q (w 0x13542a0805d0816 0x151c11d8117096a 0x2b407880a909e2 0x10440ed80b30022) (w 0x14211dc1dd041a 0x108c1c3838104a2 0x20fa028c20d084a 0x21e424742ed87da)))) (q (q (q (w 0x16242e285030b3a 0x3c412c8233045e 0x11be2f7866687a3 0x102c24280550dbe) (w 0xf440cb86b30336 0x11e6266825887a3 0xcf4205871d0b25 0x134e2ce84bb0b2e)) (q (w 0x140e26383f70bb9 0x15ea20bc87f082d 0xe040dd81510a3a 0x130c264804500aa) (w 0x116a022c1db0982 0x17840a880550a3a 0xcf410e85cf0caa 0x95c20b8045018e))) (q (q (w 0x101c28184cd041a 0x6640cb84cd0816 0x83423c819d09a6 0x3c41e88117082f) (w 0x170443c43d1815a 0x166424584ff0b02 0x101c116822f011e 0x1064369447984b2)) (q (w 0x1acc028831d00e2 0x48c1a38479032e 0x77411d83d101e2 0x1a72028c0b30022) (w 0x190c1f683230686 0x101c1168665011e 0x193a038c20d04b2 0x17242ec85d106be)))))))) (q (q (q (q (q (q (q (w 0x102c20381510372 0x1fac118821d0436 0xbb43324419898e 0xe5440742ed8cc6) (w 0x6e422d81eb0e46 0x31c10e821b02a2 0x1161068257008a 0x1064205840705da)) (q (w 0x6740cc820d015a 0x45c176c071032e 0x2b407883d100a2 0x8ec0ee80b30022) (w 0x26e04d864280a3 0x26e04d840709d5 0xf46078857509dd 0xf461e8819b08d9))) (q (q (w 0x13a4205871d09c9 0x12bc277833d0ed6 0x3c41e88117099a 0x13a4128884e87a3) (w 0x48c23683470136 0x14410683d101e2 0x2b400881dd0476 0x45c158409b8166)) (q (w 0x8ec02883d10136 0x2cc00880ad01e2 0x95c0e9820680a3 0x45c25f80c70436) (w 0x9640cd81990902 0x76c07880a90466 0x16da04dc4f90b5e 0x964203822d0622)))) (q (q (q (w 0x3c424081230336 0x101c022423b8ae6 0x6740cc85b50816 0x12fc1188259032e) (w 0x26c2dd823b022e 0x104400880ad01e2 0x1442a281dd041a 0x11602884e10166)) (q (w 0x14623a82d50be1 0x26e221844f06a9 0x96412d82390406 0xc2419b83548407) (w 0x95c0ff809a8477 0x80c0cc823b0137 0xc540288117096a 0x14f42a385410612))) (q (q (w 0x44078855109e2 0x123443c859a80a3 0x8bc2c285c30a02 0x8ee07882590802) (w 0x4411d819b0555 0x2cc056804500a2 0x8c420084ca8477 0x86a19bc2590563)) (q (w 0x31c12b813903a6 0xc5404d41d38996 0xac420081d28137 0x8ec08b83370332) (w 0x2b407880a900a2 0x7740ed80b30022 0x1460228455008a 0x3c4276880908d9))))) (q (q (q (q (w 0x44022805109ba 0x1b3425741d38166 0x135407881d3022e 0x26a0e9c0b300a2) (w 0x136427182310612 0x45c25784ed099e 0x74c0cd819908da 0x2b407884dd09aa)) (q (w 0x14402280b30022 0x1092022c05109c2 0x7ac39180b1072a 0x159a028c20d03da) (w 0xb54393409b8fde 0x156c078847703a7 0x6e4321809a8477 0x4bc0f781eb0162))) (q (q (w 0x83420381870ac6 0xb4c0dd85608137 0x102c32687270aba 0x12dc04d81970aaa) (w 0x155c3f9823b022e 0x77400880ad01e2 0x2cc022853b0ab6 0x77618484b88137)) (q (w 0x4404d84010ac9 0x11426b80b3008a 0x1b43ab87b8808b 0x7ba036c3a7073a) (w 0x7cc0f7409b8f6e 0x61c12d812f0167 0x41412c423b8146 0xe9218ac19b0563)))) (q (q (q (w 0x8b42104337820a 0x8341ba8315038a 0xdd605680d50b1a 0xdd41d2c4010b35) (w 0x16341cf847d066e 0xc0c1aa4375815a 0xb6416d844f04ea 0x7dc0378443025a)) (q (w 0x66c1d985eb0472 0xe7c23e84bb0a52 0x16342b484f50b22 0x1be1ba80ad020a) (w 0xc242f882db0405 0x2a4208833a83ef 0x66c2c884f503b6 0x166a101c105015a))) (q (q (w 0x12ec0cd820303ee 0x13d42c8839f08fa 0xdd4037858d0ad2 0xdca037c105015a) (w 0x10920fbc27304da 0xc041a782039146 0x3c01380768473 0x8a40e4815b02d6)) (q (w 0x14a20e4c245009a 0xf462c68375881e 0x3aa20cc2471021 0x17f40764421809a) (w 0x5741cd40ed84ae 0xbe4392444f8706 0x1c8c17cc0c10176 0x1da22dc0270146)))))) (q (q (q (q (q (w 0x20e442e804d02d6 0x56c42e4479804e 0x35423c866d0983 0x1b5407544cf8ce6) (w 0x2174184816d02de 0x1634267820d0b36 0x8341d244cf81aa 0x35c33644d388b6)) (q (w 0x101c2cc44e381b2 0x138c2c68689038a 0xf442c684cf09a6 0x1be022810500de) (w 0xf46319840f0c35 0x914114816f01c9 0x1dd43ab852e899f 0x5bc0b580eb0666))) (q (q (w 0x35412283830452 0x138e082800709a7 0x4141e8800d09a5 0x11406a84e30982) (w 0x1dd4435807e87a3 0x13411480eb02d6 0x3540038027048a 0x140e207863289c7)) (q (w 0x147626784c10126 0x3a29ec0d509c6 0x138c26784c10126 0x138e29e80d50ade) (w 0x674142840f0a65 0x8a412d809502d6 0x1c0828245099e 0x5ac238451d8a3a)))) (q (q (q (w 0x133c114825b012a 0x7cc28e856f048a 0x354056810509c6 0xd8436d807e88e3) (w 0x116414080270032 0xd14444860f0392 0x73c0ae816b0646 0x8a407580950126)) (q (w 0x13426784c1044e 0x11c417a80d5048a 0xc20e4c04507a2 0xf3c17082df0eea) (w 0x41412d819d0b4e 0xdfa018c56f01aa 0x2b406a820d0866 0x15bc26941cf848a))) (q (q (w 0x73e08281cf05c3 0xbf403480b900ed 0x13426784c102d6 0x73c106847910ba) (w 0x834339837f0082 0xa22020c0d5015a 0x414022816f1122 0x35411381c30452)) (q (w 0x122c1fe848c8173 0x2e40f9825b0336 0x4140568227038a 0x414170824501aa) (w 0x1bc02281c90082 0x73e0e281c08173 0x73c113428986fe 0x6ba0e7c24501aa))))) (q (q (q (q (w 0x1dd2170c37f038a 0x2dc03f8031053a 0x134267816b01d6 0xb840f9885d048a) (w 0x2e40e7856f0b56 0x11406a81c90082 0x1182018c06f015a 0xb4c18b4041820a)) (q (w 0x1c9c20585390526 0x10405bc40f0826 0x1bc056805d020a 0x1e6429940418062) (w 0x67420780850e4e 0x1040f9825b032e 0x1bc056805d020a 0xcf40f9887e8083))) (q (q (w 0xae42d680cd047a 0x2b40828041097a 0xcea020c6050062 0x11ec22284470336) (w 0x5417c40b988ae 0x56051872303de 0x33608280d90171 0x11ec0e4c23d0629)) (q (w 0x33440841cf88ae 0x2b402e81db0822 0x73e0e7861e853b 0xae63ab87b90799) (w 0x5cc0bc86b30086 0x8b411082b102f6 0xdfc03281cf053a 0x1740ed8411019a)))) (q (q (q (w 0x10641f54065815a 0xdfc0e280650ce6 0x2b402e80a9019a 0x19cc20881db00de) (w 0xc4020820d002a 0x1b5c1f54065808a 0x19cc19680d90882 0x9dc1a68330819b)) (q (w 0x73e138827904de 0x5cc39384070d09 0x8a4116876b02f6 0x19cc0e7800f02b6) (w 0x54066837f038a 0x73e082820d00ba 0x73c12383830131 0x83400a8065019a))) (q (q (w 0xc403780ad008a 0x5406640658082 0x7cc200835c8133 0x11ea04cc1050132) (w 0x117403d83090972 0x35c06c801502fa 0x95c11682ea80f7 0x11404c807b03e6)) (q (w 0xa24056407b820a 0xc4020806500f6 0x8f43af409980de 0x7cc20084cb0bc6) (w 0xbec01880650132 0xc4037806500f6 0x65c16340658082 0x8f4158876b0ce2))))))) (q (q (q (q (q (w 0x71420c81050b5a 0x5430d80d906fe 0x1ee25e820d0ce6 0x266082841501b9) (w 0x11fa066c3010181 0x6740cd85a703c6 0x1ec2d581fb0132 0x168427b856f097a)) (q (w 0xc402080650ada 0x414056804500de 0x41409580ac8063 0xc41ba80108083) (w 0x1e400b80a680cb 0x944210406f8182 0x30415f878680f7 0x1e403f801702ee))) (q (q (w 0xb243934099804e 0x174082809901bb 0x65c06e807e8257 0x9c09581f304b6) (w 0x13402e8105001e 0x4ae003850281bb 0x5f620786bb0e4d 0x1e1c14083870849)) (q (w 0xc9c02280dc839f 0x34c067812b065e 0x4403281050266 0x17c206ec0ad0062) (w 0x1dc1648017019a 0x17d2066c02700fe 0x1fc03e80290076 0x10c03980c08257)))) (q (q (q (w 0xb8c2f882b50602 0x3c09582c910d6 0x5b404a80cd014e 0x3ac073817b02e6) (w 0x21ac0374073809a 0xd143ba87870052 0x5cc04a828480df 0x1bc07580e700e6)) (q (w 0x2d4212406f809a 0x39c3c381730eea 0x24c034866f01ca 0x13403780050012) (w 0x41434a80ea80df 0x5f2039c1f3009a 0x1cc1a08687020a 0x1be056805d00de))) (q (q (w 0x343de8143072d 0x1c138826d0016 0x374037407384e6 0x2b408280450266) (w 0xc4008806500e6 0x72c30c841280cb 0xcdc03d80cf065a 0x440228065068e)) (q (w 0xac06140658062 0x1e1c0e7827d012a 0x1bc04a80bc80df 0x1be1068787039e) (w 0x26406082c90ef9 0xcbc33680a3004e 0x83406980cf064e 0x165a039c04d0ad6))))) (q (q (q (q (w 0x414056807b805e 0x25407340998a82 0x73c04c40a78682 0x26205ac56b041a) (w 0xd140758173050a 0x13403980a7016a 0x1674020856b020a 0x1060328031008a)) (q (w 0xa8c37f81e90181 0x108c1f9828100aa 0x1ce1068787084a 0x266128834b0f3d) (w 0x264039831103a1 0x15ac039c20d04a2 0x19401880450082 0x33c11d800e8083))) (q (q (w 0x30205ac10501a6 0xa0400782a30146 0x3a407580950092 0x14bc19980e90126) (w 0x179c158822d016a 0x4143c3806f084a 0x126056805d041a 0x141c037c40b0909)) (q (w 0x33c05a800f0336 0x25602e820d01a6 0xc54359866700dd 0x8b40bd81730562) (w 0x13c07540bd815a 0x2b40248095068a 0x8cc18a4049817a 0x3423d86250c3e)))) (q (q (q (w 0x2b402480070016 0x9c41c80768093 0x33c05a800f032e 0x1742013c04d01a6) (w 0xccc3bb854d0c0e 0x1a401d839d01d6 0x5dc0b581731072 0x21ac03f8079032e)) (q (w 0x4140e782810052 0x134056805d041a 0x141c095800e809f 0x102c39385c90592) (w 0x5ec0b9876b050a 0xd1404980eb045a 0x9c053804f0cde 0x2b402e820d020a))) (w 0x27809a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138551351525462),(8,12886425686),(10,6789226065828324253831),(14,1094477526137757831),(17,12483739734),(18,106114617417881),(19,186341643521613207503723153367930765238425909851594783),(23,4612194960923368480800),(24,58035339207496222070284319),(25,138550948839510),(26,1135009921240342615),(30,76169411027717489888600151),(31,129207784136843),(32,5050795412878417641568015269503007),(34,105564794527897),(36,1544941846653649877766354661745418983726498595466511917087),(40,75264524425910794151272601),(42,1121523314298642585),(50,5050795415296896488140965853798431),(51,544988885588344857),(54,9335137998011658223760),(55,126453501583376),(56,42041886147258282473000542267639201824),(57,5132066182503202000994889324798105),(58,55617339958289979032076423),(61,72540161214212686892884000),(64,7158165463547868733606),(65,66498742345056558871937164),(66,15436529751),(71,1139547611231649980),(72,16616891588724640790009755555990806549),(75,1121530462466408600),(76,16980222109),(77,6789226060323517489166),(78,79167052046361),(79,355825057190502431),(83,7859033637662647066764),(85,12214599767),(86,1425454),(87,102816082436238),(89,100616455241785),(91,5050775608254422977396933778472974),(92,1739656874316573661560438980214646506822762510),(95,103916264497184),(100,8633639238577670455344),(101,132504641470601),(112,9187564043226314096814),(113,100065759387672),(118,76171181775474298347446304),(119,139104597450940),(125,9335115454169695780896),(133,292766414593564689),(134,702614870398582801),(147,133605830877331),(148,355810761995763743),(149,321263112443635872365823558064445695557771),(150,1819509228529057826),(152,2028404386284037923464322595741730),(154,15772238001),(156,74957828291419568188227608),(164,8523269561548874842287),(165,139104395731128),(167,139104395739323),(169,7301967073867089713559838392778792),(171,96768768458891),(175,133606435250206),(180,216198623187427345),(193,837757502158413910),(200,72542264228618128427761696),(209,76171476923422911161360416),(215,16241336406),(219,1085473625417711761),(221,616567590700032047328494035089),(222,53332085841953),(224,16644980823),(228,37782510824067277745528849),(230,833234654902837280),(232,1089973376754573478),(233,3579060206900091166734),(236,20771621613004175872298087096181604409),(238,4464548962835624091665),(240,1085497268072161446),(248,842273747645497431),(250,508960090381533216),(251,15571148995),(252,1139543209896444061),(257,9187451427389522444336),(259,297135834677153679077911314456),(282,1116958680366063631),(284,75262421181789881689120816),(288,869297544769020057),(292,72542633213047995821056064),(298,9187564032779745771696),(314,14942313105852063088706),(317,139104933011676),(322,9187564032778806100113),(323,463918595744325646),(325,8560117965864955469854),(326,13423403142),(327,1121528813870317752),(328,1139547611231781042),(329,1139547611231748280),(332,1117024664487215270),(341,136349106233360),(343,400868200961138702),(344,436884902009765919),(345,129758144315567),(347,1094503917571121322),(348,1085497266192908432),(352,508960089509019718),(374,189339822786745221658904485527591262515150946725789727),(375,9335137998562622046379),(376,12550750365),(377,1121528811319943351),(391,16644243545),(393,1085494517279621265),(394,3578961117263935299601),(396,83569393999950),(410,123315045737123898500644930),(412,55012581810496695578968118),(413,163352152790488110181276490240222942134286),(420,1139532215182966941),(425,106115422945456),(432,15705358563),(433,16242229475),(434,16242262243),(435,13724918087124272185396),(436,102816082436235),(437,1000285777286411089550051131417),(440,9335151509361906958493),(442,12214526030),(446,4464621031976145264719),(447,463045192032744552133374107679),(449,15906332826),(453,1117025214578606256),(454,873801142450143366),(455,131951059804241),(458,9187564044322335940742),(459,1089997563459879046),(463,9664061455),(466,16643711054),(468,132506923581645),(472,1094478076094898330),(473,292766964282294289),(478,29319661219454985995280401),(483,819734303528902688),(484,76473745654662473696542925),(495,106115422945434),(499,102266795909178),(501,73146801312747044432068695),(506,1117027414004564156),(507,75262421235833075002507293),(508,9298262511619103187123),(509,136355549880529),(516,12214755414),(521,16241836119),(523,23021427479851553659901619716677726191965897490463),(524,139100771532939),(526,139104597401788),(532,76171514204269011489194167),(536,544988886594748446),(541,12214525982),(542,623997042147420126919583604768),(543,563012083009683516),(544,124804368777350),(545,1842027226665910306),(548,80273610948638),(549,1035908187906162790),(550,846779546028261515),(551,129207784399002),(552,1080944184179867760),(553,132506923163787),(554,2031712),(557,55617339931265632287465607),(558,1116972981198831736),(562,1053922586415644778),(563,1121496924475826326),(567,75264524642100620440240272),(572,3793266213131579301841984828874887),(586,75264192600716640590872729),(600,136905372786877),(604,436897547668414481),(608,102814874550411),(614,1134992872366907451),(633,139104395854000),(642,436899746758762513),(643,1040432681274515591),(646,1121502422705299616),(649,563003285641371677),(650,1121529913046376658),(651,1089954680358510679),(652,75264524642109967362801817),(655,1044962120432017543),(657,139104127246514),(663,1080943081916432416),(667,16644489303),(703,101167351095335),(754,783705507583754289),(756,121510599205058),(757,292764765259038737),(758,1117019159009239136),(760,436897547735801887),(761,15839617219),(763,828762948495417479),(764,114905475383328),(765,1094478076094898346),(766,508942495779250208),(767,1884281),(768,2031846),(769,139104395854017),(770,2031798),(771,481917598943272974),(772,9664208929),(773,544988887064903712),(774,1116994967538450464),(775,8965991420966902775942),(776,16980541611),(777,562985691509096480),(778,626472924476858503862264799279),(779,133603213631642),(780,1139547611231568050),(781,80273610948694),(782,106663165255814),(783,1134987379708313724),(784,864771402066083904),(785,80273610948704),(786,837749804301860922),(787,139104932995265),(788,139102986444960),(789,1040432131049119914),(790,16913465468),(791,12886392896),(792,1490974),(793,819735405792378934),(794,106115489980576),(795,139101174358176),(796,138550679928919),(797,1040432131183337622),(798,139103053611202),(799,16644522042),(800,2031646),(801,1139547611231617208),(802,103366643761291),(803,139104597418171),(804,103366643826827),(805,16644489312),(806,16241918016),(807,1139547611231699122),(808,8855121759703918837784),(809,1094504467595583658),(810,9298280537558256320614),(811,1139547611231748312),(812,1121524407836917846),(813,1139543210634641553),(814,139104395731104),(815,1044962120432017583),(816,1040432130981970062),(819,1121528814205984944),(820,15503745190),(821,106115490054193),(824,1982567),(825,842274297670213779),(826,132505715417264),(827,436884902009831449),(828,15772238013),(830,4612167936026263920666),(831,563012083009732650),(832,563013731270271005),(833,563013731605815325),(835,1121528812595069073),(836,12550815898),(837,9150454358654328242328),(839,133051376656412),(841,97311141625888),(842,103908211359776),(844,9150422825756194070571),(845,563013732344274973),(847,1085497266260017296),(848,139101174431920),(849,292766415130460189),(850,1139547611231781051),(851,12685009038),(856,1139544860908855483),(857,1080959577744744497),(858,4612194984015730008111),(859,563012083009585200),(860,9298280542512233455817),(862,1044962122311205058),(863,4612194984016132972623),(864,1094477526070509718),(865,139101174431919),(866,1094477526070542490),(867,106115422830746),(868,1139547611231781084),(869,941305654340493343),(871,436899747228549145),(872,139100838912178),(873,16980541660),(875,1094498968359362743),(876,562985691509047322),(877,127007620407462),(879,1121528813870252208),(880,869298094524833945),(882,8892375597952794116272),(883,436897547668422673),(886,129207784259723),(887,138554908754137),(888,122408351372412926619615298),(889,1121530462130856089),(890,132506990280785),(891,563003285641101341),(892,508966138030972976),(894,119303521927200),(895,1035929081647349934),(896,96768768655499),(897,1121530463808970968),(898,106115557163168),(899,88517196349528),(900,9335174031210750476482),(901,1121502422638190770),(902,9298280542513844240568),(903,846779546028163211),(904,508950193568473105),(905,360331405596811281),(906,8892393589803596873760),(907,139104530301141),(908,121502545084448),(909,1058462474289348802),(911,1121528814205984976),(912,9150454358654328373400),(913,101167352135815),(914,116560246309013),(915,3579060207453001220110),(916,9187573055923462799573),(918,9298276039462093471922),(919,55011880739619910470516768),(921,127006881423399),(922,616566985867583820107105140768),(923,111605799575566),(924,1139540462862344379),(925,436896997979717657),(927,71032730339644719739035662),(928,15772434634),(929,7158129430352400441490),(930,101709188038688),(932,12953518240),(934,1094503917571096746),(935,102816284008587),(937,1085494518957547718),(938,132506990485703),(939,132506990485680),(940,106115154288793),(944,127555698098265),(946,508960090113040416),(947,139103993299131),(949,508942496047685664),(950,1099011915513610422),(951,129205569806490),(952,132506654998729),(953,1049400840886288401),(954,121509458231453),(955,508960090381475872),(956,1121502422705299632),(957,1044962122311057582),(958,119303521828896),(962,1044962122311344322),(963,1121515617918664857),(964,4612194984015662907421),(965,1121502421899804825),(966,9298280542513911234761),(967,9298280542512233480376),(968,1121523865061171353),(969,9187564043226314383554),(971,1089974476467519658),(973,139104060407965),(974,292766414929133593),(979,792729752825897095),(980,1085463728873414798),(981,132502896590990),(982,11745411214),(983,106113610784913),(984,7158183480145401471146),(985,58639839069350577686372486),(987,91812442529806),(988,114912589840528),(989,873796744135131270),(990,8966135548799832473746),(991,4612194960923368357905),(992,1040432681274695830),(993,6567734513308464062525),(994,132506721845419),(995,1040450824424702118),(999,9187451427389522673712),(1000,4612194960923368349713),(1001,132504104689848),(1002,481918149437308975),(1003,127008760782983),(1007,1080943081916399648),(1008,508963937799503889),(1010,702630267789516861),(1011,12886081569),(1012,102265051004955),(1014,9297861628023703978016),(1015,562982392370028573),(1016,1058470169796755610),(1017,105557411618831),(1019,873801694353686703),(1020,1139547061408850107),(1022,8892204438074390962322),(1023,824256600088977543),(1024,1135043461848514738),(1025,7158178970498392998043),(1026,436899746691678225),(1027,127008760971398),(1029,977396031527518352),(1030,508950193299922958),(1033,1139547611231781052),(1034,702630267856855070),(1035,1040455770549117063),(1036,16175144990),(1037,96768768532615),(1042,132506923581615),(1043,75264635363083714307678375),(1044,117112015749264),(1045,15906234534),(1046,12416393246),(1047,1134986279256858705),(1048,1139516821147680944),(1049,702640713217220636),(1050,130303940485286),(1053,76169410694411530816454698),(1054,75264635363083714307678358),(1055,1121530463808970936),(1056,79172421288017),(1057,129758144053387),(1059,129204428857510),(1060,1139544859566686396),(1061,878304191180750906),(1062,1085486821436424344),(1064,1139547061408899260),(1066,563012083009781808),(1067,106115422945455),(1068,4612194978516896579613),(1069,106115422945440),(1071,102815746990219),(1076,869292045667369112),(1077,136903225057464),(1078,129207850680375),(1079,824254950485901447),(1080,132502896591014),(1081,103915594236043),(1082,1040432681274720431),(1083,1135044011537268920),(1085,843872),(1086,1982519),(1089,869298093920878737),(1091,56826413437437686773571754),(1092,138555110088899),(1093,1099011913835569335),(1094,106115489857681),(1095,130307631538351),(1097,1116976276981809184),(1101,123617277192009961460531234),(1103,1058442681200525451),(1104,127008760971407),(1106,702630267856855126),(1108,508960090113097760),(1109,15436529750),(1112,1121528813869990059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082559,get4 s2082559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2422881970dbd 0x1c9c01782b10896 0x189430f82330816 0x414003800b001a) (w 0x122027c0ad00ba 0x193a013c04f004e 0x31410f83eb0372 0x1894232833102a2)) (q (w 0x2c006826f0e82 0x1cc139800704e2 0x8340208027068e 0x44056804500ca) (w 0x41421e40278062 0x7cc05b40418022 0x103c259823104ae 0x109c1ba805d07ce))) (q (q (w 0x4408280ad0082 0x12d2020c0270062 0x1262a984750392 0xc5423583f7091d) (w 0x4140568049099a 0x41420b85408093 0xe541f781d080cb 0xa1418d84250846)) (q (w 0x15340cb8079841a 0x12d411e876b0562 0x13c05681050aa6 0x2b40248065082e) (w 0x742024c20d020a 0x1d5c3338709028a 0x2e2027c20d076a 0x1acc027800b001a)))) (q (q (q (w 0x2a41cf8071032e 0x76c2088105015a 0x13c005884a80cb 0xcec0cb819d0a9a) (w 0x151c2a084b500ba 0x104408280a909e2 0x19417680ad03b6 0x10410680150092)) (q (w 0x4140568045004e 0x175200ac0310022 0x8bc09c40278d32 0x4a412c825b028e) (w 0x166c0ed80a9020a 0xed42f14041815a 0x6742ed82330093 0x10ac0ec8256809f))) (q (q (w 0x1242038105085e 0xb3c1e683a1009e 0x176c39382c90596 0x1740208197033a) (w 0x18fc08285850b36 0x543028401015a 0x4a200ac0310022 0x188a018c25b03be)) (q (w 0x16dc28381c50c92 0x19cc20584070b62 0x8b4207852d041a 0x542dc859f002a) (w 0x126055859e8083 0x7c41bf404f802a 0x8342cf80d500cb 0x192038c0ad0b1e))))) (q (q (q (q (w 0x1c422d862301b2 0x19cc2cf83b30902 0x13c056858f041a 0x10400a85b9008a) (w 0x11e426086228083 0x13c106867301aa 0x10407b8609097e 0x10600a80450b72)) (q (w 0x13e3248723001d 0x542cf84010081 0x19606c84188083 0x66c2da81bb0901) (w 0x1c62b98197033a 0x8cc25f80730b75 0x16dc03882590462 0x115420584070b62))) (q (q (w 0x1042a280ab0ae6 0x11405680150b3e 0x8342838078812b 0x8642bf81888153) (w 0x19e4053871a816b 0xb2409540b7809a 0x16d42d986230d6e 0x5ec03c80b70126)) (q (w 0x3ac05380e702e6 0x1c43ba861d009a 0x16dc2dd80550a0e 0x101c10680730b62) (w 0x182425f84550816 0x114055809501ee 0x1042cf8573015a 0xfe42114015802a)))) (q (q (q (w 0x1163c285188083 0x13aa038c0150c61 0x136c203804f038a 0x1904106867309be) (w 0x7040d785aa809f 0x135400a804e80e7 0x16b2027c01500e2 0x21445540718c72)) (q (w 0xd5418087ce80f3 0x1cd4274819d0746 0x9142578815021e 0x1394275815f09ce) (w 0x1904416840b080e 0x25611684df09de 0x19c42d184070b95 0x2de34784bc814f))) (q (q (w 0x54123809509a1 0x13e00a84d5009e 0x1d0204ac16d0735 0x11b205cc27304de) (w 0x190427284e90152 0x6740cd84db0c62 0x102c00a84d1032e 0x2a602782170022)) (q (w 0x20fc27486150e11 0x15441684db07da 0xd6205ec6310c82 0x1c7c16482df0fce) (w 0xf943c3842b0742 0x206441f828b084a 0x1394416864109b6 0xd4435b40c18816)))))) (q (q (q (q (q (w 0x304274843f005e 0x139c05e84ef0466 0x2a427284eb02be 0x1344008840b080e) (w 0x13e0278217002a 0x1382022c3810089 0x3ba00ac015009e 0x11da027c3ed0962)) (q (w 0xb2416a83cd036a 0x2f600a862e8153 0x30615283330661 0x1562061c7850929) (w 0x33600a855d0816 0xe6404a83250871 0x39607c84b681bb 0x13c1bd83a10491))) (q (q (w 0x15542ad82930e12 0x1b940cb8128809f 0x10941bb83ef025e 0x15542848381107e) (w 0x155c05e820d019a 0x1afa074c01509ae 0x155c2aa80c306f6 0x3640ad822a8253)) (q (w 0x14ec0e286730c42 0x1584094835b0d6a 0x1934027856701d2 0x154284855b051a) (w 0x2f4066820d0a0e 0x13e00a855f0aae 0x30c2b0837b0e7d 0xd7c2ab8555008a)))) (q (q (q (w 0x14242ad87f30c9a 0x1160668015009e 0x13e2b284010ab1 0x2a200ac015008a) (w 0x1161698561076a 0x10c205ec24d10a1 0x30e23684ed05aa 0x14d2066c4130811)) (q (w 0x98a066c0cd10fa 0x189c30240e9849a 0x1df43214129802a 0x4741c78605041e) (w 0x83c074412b81e2 0x54094812b0c0a 0x40c2354129819a 0xc9c39c412b81f2))) (q (q (w 0x20c4099c3df02ee 0x50e3a480148273 0x1e2a0afc1a30045 0x54107826302e6) (w 0x1504303859482fb 0x5f60be86048313 0x66e2a681510ba1 0x121c24786b70911)) (q (w 0x4741e38022835f 0x540be81bb81e2 0x1814107835282fb 0x5f40e4c0150366) (w 0x1814107885a839f 0x16920e8c17d002a 0x1c42d384bd0f12 0x18141078261045a))))) (q (q (q (q (w 0x1c406485a683b3 0xd41c781d9032e 0x73c0e88119023a 0x32600a812902fa) (w 0x122094c40f0b3d 0xd42cf40498192 0x3a610480e88193 0x139c24381dd0b49)) (q (w 0x1a820bec5950baa 0x6cc00a80490412 0x93400a41cf802a 0x7660bb80fa83a3) (w 0x76e05686070c19 0xe3c0e881d904c1 0x3a4078811d039e 0x3a602480150412))) (q (q (w 0x5f20dbc11d036d 0x5f62eb84c507ee 0x73e2a087270a85 0xb240e8c0ad0faa) (w 0x1440dc817b079a 0x984116817d073e 0x6dc13380f10232 0x2b400a80490412)) (q (w 0xdbc400405181d2 0x6e40e841d983d6 0xf341e582c903b2 0x3c4300807302f6) (w 0x3a40be8051045a 0x984116811901e2 0x8240db8267073e 0x14605680150092)))) (q (q (q (w 0x436095810d08d9 0x5f2061c0c309b9 0x152c2eb84c5046e 0x540d980508257) (w 0x82408e874880a3 0x1d220bec0150092 0x54405a41d18232 0xe7c1c781cf016b)) (q (w 0x6243f0854c82a3 0x76c3c8837b0c0e 0x65c0d782630162 0xe7c0a8822d04c2) (w 0x8243ac810d0256 0x5f41c780150092 0x26c05680e900a2 0x5441168261032e))) (q (q (w 0x1d641cf810d0256 0x2b4074805102fa 0x14600a80490412 0x1240d9820906a5) (w 0x216a04dc051002a 0x1632058c209023a 0x4ae2d684bd10b2 0x1420a8c0350b4e)) (q (w 0x98a0bec015047e 0x2c4086817d02a2 0x144120809b01d2 0x14600a80490412) (w 0x2d4116866b0c0d 0x16e240805b0137 0x2d2058c0c904cd 0x98408e822d073e))))))) (q (q (q (q (q (q (w 0x15140d8820904ce 0x8242a2805b0b66 0x1242c785b3002a 0x2c202dc051015a) (w 0x1d22058c0151062 0xd205ac0150412 0x2c42cf80b50266 0x124104805100b6)) (q (w 0x5b41304049802a 0x19e2028c1b300da 0x98402dc3ab0572 0x540dd81428163) (w 0x61c0cb80b0816b 0x8dc10e821b0262 0x13e42d780510b76 0x12fc2a2852d0ae2))) (q (q (w 0xddc1bd83c080a3 0xa0c1ce85b10742 0xa940a6812f026e 0x1c440c281870e26) (w 0x1442da85e51082 0x12fc24084e1018e 0x2d42c7852d0a8a 0x50c08c811d073e)) (q (w 0x14600a80ad0092 0x47412f82ef00d9 0x1b605c83a70cba 0xca058c05d0585) (w 0x144036820f0a6e 0xb8a019c0150092 0x1f403b82b50052 0xcac13e872c8053)))) (q (q (q (w 0xad41bb82e306c6 0x6c0e5807f07f6 0x1a400280190026 0x19e404a80290076) (w 0x994126817b02f2 0x83c0198049023a 0xf12009c01500a2 0x16d42f288410bda)) (q (w 0xccc1fa835f0a5e 0xebc06e8439086a 0x124126826501e2 0x54028820f0066) (w 0x434061401b8026 0x14a4201859a8053 0x192c1c780290162 0x92c33c82a50053))) (q (q (w 0x57c3254069815a 0x1a413280f10232 0xcc02480130036 0x4e00a8051041e) (w 0x97c192832f01d5 0x14409a817504ba 0xa40248013002a 0x4c0d88135054a)) (q (w 0x124028820f0066 0x724009c015015a 0x1dbc19781348037 0x124014c23f04c2) (w 0x168a019c013002a 0x16342d5859f06fa 0x9941d080350b4e 0x1d9c09a874d073a))))) (q (q (q (q (w 0x5743cb8327065e 0xcc107823f0ede 0x6c00980150092 0x12f442c85ac8027) (w 0x5cc02d401b8b4e 0x1240098209036e 0x3d425f4033802a 0x1c8c050800e806b)) (q (w 0x1d43dd405183da 0x86c2a0405b83de 0x1fa2034c39f0586 0x1440dc80690586) (w 0x19e442182a504de 0x8b41c7817b02da 0x4741cf81190066 0x824056817304ce))) (q (q (w 0x1a600a80490026 0xf140c387330b61 0x2104389840b0506 0x16d4240859f0bca) (w 0xcc034858f09c2 0x5cc133811d073e 0x2b400a80130412 0x1443db805a8067)) (q (w 0x5dc09a884304de 0x4740cb839f02d6 0xcc13186e104c2 0x4c1048049015a) (w 0x8240248029002a 0x2232009c0150026 0x3fc24d4015847e 0x44c2494029820a)))) (q (q (q (w 0x25c0474033820a 0x46c446404987da 0x82c02484ea80b7 0x12626f8641080e) (w 0x40c07f81b108d1 0x126126804880d3 0x1b607f80f90921 0x1b42498109095d)) (q (w 0x1d63b283a480db 0x934131886904c1 0x165a03fc1810026 0x10042ed407580ea) (w 0x1d603a87650163 0x17439382c90c05 0x4c1878075074a 0x1d603f820b0302))) (q (q (w 0xb4c21c83b50b4d 0x16341aa83590666 0x82c187824d00ea 0x1240c0801300fe) (w 0x4c03681810026 0x46c31440498302 0x604009830f0fbe 0x93c1a38439076a)) (q (w 0xed40d9869e80eb 0x1fe127809900b6 0x1d6024820b00e9 0x3ea05ac0df0871) (w 0x93c03f8177071e 0x93c13082630236 0x99203ac04900ea 0x4c03a80f100d2)))))) (q (q (q (q (q (w 0x1fe024824f0302 0x44413281b108d9 0x124c03a80c381e2 0x4c024824f00fe) (w 0xc2c2ac40498302 0x126c022835900eb 0x155c0c080130052 0x11fa022c04909ae)) (q (w 0x1262c686e700b6 0xb54200805b0919 0x82c024835900b7 0x1261058049074a) (w 0xd5403fc8a50b59 0x18b419e84ca8193 0x167206fc40101bb 0xd52074c4bb067a))) (q (q (w 0xc3c02480c901be 0x12610581810026 0x99403480c30925 0x604009804901e2) (w 0x163416a847e8093 0x1a402d83a480d3 0xc3c1ac82630236 0x98c07881810026)) (q (w 0x8e40d985a680b7 0x65c034835906ae 0xd640d9838e80d3 0xdec1c786508187) (w 0x30c18587610366 0x1a40cb81810026 0x98c078811b00b6 0x131a02dc04904c2)))) (q (q (q (w 0x1d94034c5dd067a 0x1dda061c35501d2 0x13bc26e84e9102a 0x98402d88688193) (w 0x604009804904c6 0x12b418585ac8093 0x37e18c87ec80b7 0x30e1ac86f50185)) (q (w 0x3d62488859094d 0x16c07a830b0035 0xb1417f807e8037 0x6c1e682c906ae) (w 0x60400980df00ba 0x205438a401b8186 0x92c00d84ef0192 0x6e024817b02e6))) (q (q (w 0x4c00d824b00d9 0x124a00dc0490302 0x11a2024c1030222 0x126024846d01fe) (w 0x1292061c3a50b19 0x2c42d340c98616 0x37e0bb86de8163 0x2a42b2855d0592)) (q (w 0x1584200840b0e4e 0x42ab87f30eca 0x60400984d70052 0x604009849b00ea) (w 0x1562000c0450036 0x135c014849b0d9e 0x3aa03ac1810026 0x89c114803d02de))))) (q (q (q (q (w 0x12dc12280d50ab2 0x1d42b38333067a 0x600080450036 0x60a00dc0170d81) (w 0x46c3d7403d8236 0xff41ff85ca808b 0x2a620285de80eb 0x3d62cc82d50915)) (q (w 0x1d603a80a90b99 0xe2413e82a10f1d 0x1662054c20b0852 0x107207dc593080a) (w 0x94c0004109849a 0x20bc19e88328223 0x129c18585a68263 0x172420585a68267))) (q (q (w 0x130c20584bc826f 0x124418584bc8287 0xb20afc33d02a3 0xb603b807d053e) (w 0x130203bc40f10d9 0xf4008407d81a2 0x2f631380bc807b 0x1ae2068c1010bd5)) (q (w 0x9f441441018536 0x5e6155847e82df 0x3a0bec27107b9 0x19a40a441838386) (w 0x32c0154189827a 0x120401a84e08057 0x92c31a4035821a 0x6be07984be8197)))) (q (q (q (w 0x6de12581a704c1 0x5220ddc20904cd 0x17c44f41c9834e 0xa401984d68397) (w 0x7660c18226839f 0x135a059c0b30bf9 0x59437640e581ca 0x43c08284ae83b7)) (q (w 0x41427240e581ca 0x414224410f8aba 0x17c3d441dd8c42 0x76638781d883bf) (w 0x14820cac1550329 0x176a0f1c4730f7e 0x7b624685510f7e 0x9cc138800d0f79))) (q (q (w 0x7ee02c846a83e3 0x13a423687bf09ad 0x86e02c848e8433 0x124251809d09c1) (w 0x155c08a847c8093 0x3cc26b409d8b1e 0x1242079c4b70936 0x1034294411581fa)) (q (w 0x3dc08a421d8b26 0x12fc07b84e0822b 0x122072c0e50ab6 0x12ba07bc0f11106) (w 0x3cc08a8493020e 0x45609f87a681e7 0x87e2dc810509d9 0x1132110c01710dd)))))))) (q (q (q (q (q (q (q (w 0x9cc0be422790e6 0x8ae14182c482fb 0x65c117c1490159 0x67c117423983e6) (w 0x8e412b422f832e 0x81a11cc2590ed6 0x96412d814703ae 0xd920a3c19d030e)) (q (w 0x4540c7880702b2 0x21f429a813d0352 0x61e3b2859882b3 0xb742c1822f0405) (w 0x14d4106828f0bb2 0x29c24585b710fa 0x201c0b2836483af 0x1f040f580a30f76))) (q (q (w 0x174056813d0cc2 0x21f429a85830b32 0x7442644203814e 0x16dc08280f90ac6) (w 0x74643e8535041a 0x4443c581a70159 0x6a40a44207823a 0x21f429a820d0b06)) (q (w 0x8bc0a3851a845f 0xa3c2ec84ff0b82 0x81c2b181d1041a 0x51e43e85350b6e) (w 0x75c0a380530405 0xc2c20084eb0602 0x145c10680a70b6e 0x51e0e0887d0a6a)))) (q (q (q (w 0x160c0e441c18b52 0x82c2db8111015a 0x29c43e85350ac6 0x52405341c980e6) (w 0x7462c1887d0a6a 0x1eec0ebc16b0441 0x160c053813d03d6 0x7460e8887d0a6a)) (q (w 0x198402f80f50be1 0x4f4403836502ca 0x14d42d480a7028e 0x16dc0e484eb10fa) (w 0x29a07ac1d10006 0x21f429a80f50f82 0x51e0ac80a681eb 0x6940c788b10bb1))) (q (q (w 0x51c12d848b032e 0x12a408981f3014e 0x21f429a80f5041a 0x29a07ac1c90b6e) (w 0x21f429a80f5027a 0x41427540f580e6 0x51e1ac85b68227 0x54a0acc19709e5)) (q (w 0x110c22f81ff07d2 0x5642f083350de2 0x170403a85df06da 0xeec2db84ff0b02) (w 0x72407a851b0332 0x54c36f80a682a7 0xb3c164819706aa 0x54e2db81470b32))))) (q (q (q (q (w 0x226c10080130951 0xcd412d825902cb 0x16042e083b50bc2 0xb3c07a81c909fe) (w 0x54c2db81470b32 0x13fc2e0816483a3 0x72412d825901ea 0x8b421c85e1066a)) (q (w 0x16dc2c085c104b2 0xb3c0e883330392 0x54c2db81470b32 0x51e0e085b706aa) (w 0x1c7a0a9c3f30e05 0x61c2db40df81be 0x44c0e081470bb2 0x1d3a089c5b70392))) (q (q (w 0x156a0a3c22703ca 0x4c19040018002 0x6ac3e287aa82cb 0x7061c081f6830f) (w 0x7261c081f70d79 0x2740d585eb0a1d 0xed4343866708fa 0xe040fb81530aae)) (q (w 0x12fa04ec28f03e6 0x54e2ad85450d46 0x12ec083869501dd 0x7cc1068371093e) (w 0x15ac20f8423070e 0x6ac3fb40ef876a 0x3bc1f680fa820f 0x27410e809d0aae)))) (q (q (q (w 0x1af414a8372813b 0x3ee0df852881df 0x167a0dfc40b0b25 0x167a0dec559037a) (w 0xf426f84bd01f2 0x560de80f1002a 0x11fc2cf810309bd 0x17f42d34015802a)) (q (w 0x103c298403d8a22 0x1a942d641038b4a 0x16320dec3a10746 0x137c29580150062) (w 0x16941af844e8063 0x167c00a81f483a3 0x964116810683eb 0xb240d586de83ff))) (q (q (w 0x7d42d3801506ae 0xc4056860500f2 0x15bc0ff41f58b3e 0x8c01880ad002a) (w 0x1adc06a81d08063 0xe84364807100fe 0x163416983330786 0x21f403c80230c0a)) (q (w 0x7d401885a70a56 0x6f41df40318b3e 0x1ec20e8c37b0cb2 0x7d60aa823f034e) (w 0x6f437c41ff8ade 0x542fc80de8407 0x169a103c60500f2 0x16342cf82070406)))))) (q (q (q (q (q (w 0x8c295887d0c0a 0x6f41c842038602 0x5c40b586670b4e 0xd6c1eb8225029a) (w 0x8fc101841f0ef6 0x21f4018855903fe 0x8c03c86050a56 0x21f4206860503a2)) (q (w 0xa020e8c0230a56 0x1dec1c2815d056e 0xc42ac81ff0ade 0xd7c3b683ef0046) (w 0x21f40e885a500f2 0x1a22018c6050a56 0x17c30d860f01ae 0x69423f8115015e))) (q (q (w 0x156401881970ade 0x1e4295887d03fe 0x12c408341d18046 0x7442d341078ade) (w 0x8c3028079020e 0x15bc424812a820f 0x1e41c2841b002a 0x65c1a98045047e)) (q (w 0x11fc011859f0c0a 0xc40ce8559033e 0x22a20e8c107015a 0xf9434d41ff802a) (w 0x6f432b841f00e2 0x7443bd80770206 0x18142cf81ff0602 0x6742ac8045097a)))) (q (q (q (w 0x2b4018819f08fe 0x8c295887d020e 0x81c2cf407780f2 0x8941eb87030602) (w 0x38433384b102e2 0x181403c80770b4e 0x65c011852b10fa 0x25a011c1070062)) (q (w 0xdda018c6430f0e 0x204c3cb40778456 0xa3a070c16b02ee 0x156a081c83f0dde) (w 0x1c1428641078052 0x8fc443419f8416 0x6f642b81a702aa 0x5c0a481730f65))) (q (q (w 0x10200bc0370016 0x21dc1c4827d0542 0x21c40f38041838a 0x5840f481e7002e) (w 0x7143348396802f 0x7460e1800f03d2 0x7fe0e180130149 0x47a101c16b0325)) (q (w 0x20c43a48177016a 0x29a05ac24707be 0x7a40e282a106ee 0x29a103c1d1003e) (w 0x7141038425070a 0x6c4133420783ce 0x138407e8106843b 0x87407ec1cf0946))))) (q (q (q (q (w 0x29a083c0f10092 0x6c405a41cf838a 0x18f43b340b59062 0x886203859e843b) (w 0x4ac32c422b8b6e 0xbc41158113080e 0xddc1b2815d043a 0x41c0e7836d06f2)) (q (w 0x7a40f381c5040e 0x74400f80a3000e 0x41e18584688147 0x28a095c4070225) (w 0x58443841cf80ca 0x81e3c380a483a3 0x70c103827f02c9 0x7a40e8800b0006))) (q (q (w 0x7140e78877070e 0x130a0b2c0a303ce 0x15742e785b10d06 0x108c1f282f30ce2) (w 0x40c0ad816510be 0x28c0f381c5039e 0x73e09985b482cb 0x2c00180d903b1)) (q (w 0x1020ecc0ad0146 0x5940f380170cc2 0x106200bc0a302c2 0x5c05181d90446) (w 0xc0ff4017815a 0x5e00b81810146 0x156a020c15b02fd 0x21042da40a38fca)))) (q (q (q (w 0x67442a4165871e 0x5fe2d685a70b4a 0xfe0b3803f0fe1 0xb600180470059) (w 0x11e0f781030289 0x1f407982570001 0x82c056820d03e6 0x71400b8003008e)) (q (w 0xe401b8229045a 0xe612d8000806f 0x40e0ad81730c89 0x12c02182230081) (w 0xb417287b9076e 0xdc08081030242 0x834105807d02b6 0x71400b8003008e))) (q (q (w 0xf3406c8382805b 0xdc0cb8038806f 0x2b403e80f3005a 0x11c0f9820d0416) (w 0xb60e28003002e 0x1c9421180bb0641 0x5c091816f07f2 0xe0c0158387079a)) (q (w 0x1f4c3fe81ab10ee 0x77c0e8807d03ca 0x70c0e2802d02c2 0x1c32015c00b0006) (w 0x7141138147027a 0x4ac1bd817e805b 0x21dc056812b0ab2 0x4c4344037838a))))))) (q (q (q (q (q (q (w 0xfc01b819f06a6 0x7940a2887706de 0xb403e8003038a 0x3b432640038056) (w 0x83410580ad01e6 0x1f400181ef03e6 0x5c0e2802b005a 0xae1b788768007)) (q (w 0x2b40a081110c45 0xbcc054800303de 0x70c0e2820b002e 0xff42db402d837a) (w 0xb405681110b72 0x1d2016c1bd038a 0x82c3fc83650532 0x2d40e280bd03ca))) (q (q (w 0x1c2c01681bd0026 0xb40888454805b 0xd52016c1bd015a 0x1b0c104830f01ee) (w 0xf7201bc4390666 0x93401b40398646 0xdc44785fe806f 0x166c1698892806f)) (q (w 0x18dc07883b50bb6 0xde01b86c30412 0xc3c19987070c6d 0x82412680370872) (w 0xc3c37b40378d86 0x6ea01fc4ed01f2 0x12340d6803f023a 0x13b419e80f9100a)))) (q (q (q (w 0xc3c373403f8b36 0x3c408d8119091a 0x166c01f84cb0196 0x43201fc0370bc6) (w 0x3c41048267035a 0x1c1c132404180da 0x8240c7830f02da 0x22242ff8149027a)) (q (w 0x10e0d383fd01ea 0x10607880cb0081 0x10e01b8043007d 0x163432084b902f1) (w 0xc3c200807f008a 0x4f433480810412 0xdc02185ff034e 0xb4c2ee4037807e))) (q (q (w 0xfe21683570b3a 0x102c0a1833d0b9d 0x209c1f2803f00fe 0xabc074403f827a) (w 0xb241ac835700fe 0x10e029817b079a 0x11e0e782d30631 0x8b40db8043007d)) (q (w 0x1a9c10586c30082 0x69c3bc816d031e 0x21ec2d84037806e 0x15cc0d3820b0292) (w 0xdc22a403f806e 0x1cdc09a4037807e 0x47c420824b0ef2 0x1742da820b0e92))))) (q (q (q (q (w 0x4c27080ad0b1e 0x1fbc2dd403f806e 0x11413084bf049a 0x82c270803f0362) (w 0x1f542d9802d0a8a 0xb401b80ad0a8a 0xfc04d85b28083 0x6c424084e100ae)) (q (w 0x82c056822d0ef2 0xfe01b802d0a8a 0x10e24085e502d1 0x16cc04a86530055) (w 0x5ec06385bb0cfa 0x98425f824d02da 0x2b402181b1008a 0x1bfc2da802d0a8a))) (q (q (w 0x6e40f5812f006e 0x1384105803f0082 0x6e43f784e08057 0x92c25884bf0dfe) (w 0x6cc0a582610b76 0xdc01685450056 0xdc05681110416 0xdc056811108aa)) (q (w 0x20fc18d82108057 0xb634383ef0e52 0x4f440387d70f59 0xa3c17b884c806f) (w 0x5c0f7403f907e 0x8400f86c08083 0x6600c801a803f 0x3c22082710dad)))) (q (q (q (w 0x8602081ea8037 0xf82020c3850c79 0x4a021c3f105ce 0xfb41ee404b90ea) (w 0x1d6313809c80af 0x38203ec1f701dd 0x704016409582e6 0x26e0e08792805b)) (q (w 0xa0421b82bd1025 0x2761f68385048e 0x13ba054c247086d 0x102c26f40b58436) (w 0x6bc25140bb89ca 0x184c2a040bd80da 0x91c291843881c3 0x14004806281db))) (q (q (w 0x126009804881df 0x176a079c21f0ac9 0x166c2dc80f58eca 0x114065804881ef) (w 0x6a40e5404981e2 0x4401580228197 0xebc33c88128023 0x23404586188203)) (q (w 0xd641678334811b 0x84008410386aa 0x141a086c12b00e6 0xf4c3c64111841a) (w 0x199c15d86de8233 0x156c08585448237 0x21c31d4121897e 0xfb40184123838e)))))) (q (q (q (q (q (w 0x4be20780228063 0x187c228802f0c41 0x32606485b0805f 0x14e029818d00ed) (w 0x1de06f838100f9 0xb5c3f0837b00a5 0x1f60d4806280a7 0x11dc2ab819700a5)) (q (w 0x5ac2b086610352 0x14e01585090356 0xac284813d108e 0x3c0508214826b) (w 0xac32641458056 0x13e015804e828f 0x11ba0a4c1ab0311 0x13c06f81ab0db6))) (q (q (w 0x13e0158509027a 0x5b433f84350acd 0x18ec1ad883507ae 0x534310881b102e) (w 0x142409e818f0e02 0x15840a381350abe 0x1dcc2b0414b8056 0xa0c406415b88ee)) (q (w 0x14240cb815b0cbe 0x11dc2ab804f0ac2 0x13c077814b0056 0x13c1018660809f) (w 0x13e0158509027a 0xac26b80590aad 0x13e015804f08ee 0x199c409883b0ac1)))) (q (q (q (w 0x157c0a2817102da 0x18ec09a814d0312 0x18840e3880706b6 0x15540c78701028e) (w 0x13c0298115027a 0x128a027c02b0a12 0x8d424640338066 0xca41ec86b080a7)) (q (w 0xac2078526826b 0x51e015802303ea 0x1c82066c02b0199 0xac308816b07da) (w 0x254345414b8486 0x256121802b04ca 0x107a0adc1470025 0xccc19f809d0dfa))) (q (q (w 0xfb4084836102fa 0x84c047813500ae 0x25407881390d8e 0x3340ad814b044a) (w 0x8c055802b0486 0xf8c08940578056 0x25630c8112811f 0x1cc091801908b9)) (q (w 0x181406c86010cc2 0x18143628072813b 0xac302409d813a 0xec405f8188819b) (w 0x180409585370316 0x35c2d580f3013a 0x3a05fc0cd0aca 0x27429b81610032))))) (q (q (q (q (w 0x2fc2d580730b0e 0x4027855c8033 0x2762ac862f0816 0x1fdc01880130421) (w 0x2a421a81770772 0xc602b8273048e 0x126a054c1a70f15 0x4c07e40338066)) (q (w 0x3ce024806c817f 0x3f205fc013017e 0x3c4054410981e6 0x41421d80148153) (w 0x2fc08480a9013a 0x6240d487e681e3 0x414078820d0176 0x42405f80a9013a))) (q (q (w 0x2fe0d6878a8153 0x20e0ba81730105 0x44a078c1ab108d 0xd7c089410587c2) (w 0x48e30781128213 0x44a095c3d306c9 0xf6c089413587ae 0x52e1ea81128273)) (q (w 0x44a0adc3ed0225 0xba4089416185ce 0x5a60e2811282cf 0x44a0b6c3ef0225) (w 0xf4c3264173838e 0x5de1e9836282eb 0x44a0bdc7170225 0x17ec089401d803a)))) (q (q (q (w 0x62e445811282ff 0x44a0c6c7090225 0xa44089419d8c86 0x1ce1e98072833f) (w 0x2da053c3d3014d 0x9ec08940b787a6 0x49e0938112834f 0x44a0d6c1f10225)) (q (w 0x195c089417d82fa 0x6c61d88112835f 0x44a016c02d0225 0xf4c43b40398072) (w 0x6e00d81128367 0x44a0dbc6170225 0x7c08940438086 0x6ee28a8112803f))) (q (q (w 0x44a086c3d30219 0x404089408d811a 0xc601881128203 0x1d4a089c2d30789) (w 0x7742b941bd8eaa 0x6ba0e2c0070016 0xa5c3e341c7870a 0x7461a380bc8397)) (q (w 0xd1c036c06d09c1 0x6f414041d183a2 0x4241d483a702f6 0x33c069863282f7) (w 0x6f604b86d281a7 0x16ec247882f0a09 0x7763b284a683b3 0xc7c0e0811b0501))))))))) (q (q (q (q (q (q (q (w 0x1244419873a8237 0x6000804e83bf 0x2282083c1070901 0x63c0c981630256) (w 0xb2436f816482c7 0x1b7c0b7811a831f 0x1d942d3411b8cea 0x79e16a873a8327)) (q (w 0x11e16480df008d 0x4620dac1b5007d 0x15b204dc1c90136 0x27c2854119881e) (w 0x9ac13482c0813f 0x7262be85710ad2 0x27a0f4c3ab0565 0x27e2b4826b04d2))) (q (q (w 0x15dc0d588b10c55 0x7242b6809f0816 0x27e08c852509b2 0x161208cc4010ad9) (w 0x14ca04fc119013e 0xd6416482d301be 0x14a410784970616 0x103c29b80850a5a)) (q (w 0x712042c02b0022 0x1f442a24119801a 0x138424085bb0b6a 0xab414041c58ab6) (w 0x32606485a28393 0x5cc140816d0209 0x3c1c5875702ee 0xa9c195813d0276)))) (q (q (q (w 0x7a441280f10356 0x3c61d585f308a6 0x83404081970215 0x16c4296813d009e) (w 0x4c0c0840b081e 0x12fc2a280110ae6 0x12e2027c4550902 0x123402982d5055e)) (q (w 0x1004027801109da 0x3a2029c0c30022 0xd641ab830100ea 0x1bcc07d83668187) (w 0x10b43f783e503aa 0x9d40ec8463046e 0xc04181834f00ea 0xb6c16c85910822))) (q (q (w 0x1e1a07dc09f08fa 0x167419980750792 0xb2407d86f706aa 0x1d62b584bb0186) (w 0x3a4061c407034d 0x1d40b283570666 0xd400884dd0a82 0x205203ac053009e)) (q (w 0x2d605a833d03f6 0xccc06182ff058a 0xd40b2835906ae 0x2d4098872681d3) (w 0x1d401a83330186 0x2d6008804f00a6 0xd9a061c1ab09e5 0x1fbc21681d5080e))))) (q (q (q (q (w 0x118c06181d9046e 0x11d4236848304ea 0xb2441982d50596 0xd541ab83070606) (w 0xd400880e9016a 0x14c208804f0026 0x124a027c09f00ea 0x14e27084dd03ce)) (q (w 0x16d203ac02b0155 0x65c0d281f3007e 0x1d42ad812102a6 0x164143873b0b62) (w 0x24406d40b58022 0x42c3ce806b0342 0x156a035c09f0462 0x1514063806b00ea))) (q (q (w 0xb4416684f90b5e 0x1d600880b505aa 0x16403a81d30945 0x4401a804f00a6) (w 0x1ac313855680a7 0x1bdc16c82db0b3a 0x15043f4873b071e 0xc6424f859109ea)) (q (w 0xd400880530b1e 0x77c25f4053809e 0x13c01a801100a6 0x14c39d845480a7) (w 0x155a02cc011006a 0x15043f4806b0cba 0xb6416d859109ea 0x115416a81a31066)))) (q (q (q (w 0xd4008805902ca 0x1660278053023e 0x16425186e7093d 0x13c01a8053061e) (w 0x8c4349818e80a7 0x189c2058477090a 0x5941aa813102f2 0x41c23a846b06b2)) (q (w 0xd402780530902 0x47405f40358022 0x2c4203808c80a7 0x4cc1aa80690b4e) (w 0x13a406784c701f2 0x1a620385a680b3 0x2c4299846700b1 0x22c2d385b5081e))) (q (q (w 0x1f43154059810e 0x5340cd80ad0cc2 0x169a035c009000a 0x3042164075881e) (w 0x1774119806b0726 0x4241f2815b0ba2 0x158408280b106b6 0x1640158173024e)) (q (w 0x1ae0b3854d026e 0x1a403580750a65 0x1d6091868880d7 0x24006800500d2) (w 0x20f2002c06b00b2 0x9d2004c013041a 0x27c3784059813e 0x1ae04f810280d3)))))) (q (q (q (q (q (w 0x203ec22d0361 0x2f403640018056 0x21e07f873a80db 0x18bc03881e30a65) (w 0x8a045c023081e 0x102c008408d880e 0x5ac0c44091842e 0x27e009820d0cc2)) (q (w 0x1d3a048c0910b9d 0x17dc339800f0006 0x195205ac013041a 0x65c32f837b0226) (w 0xdb402a8189051a 0x17dc05a85530122 0x16ec2ce858b041a 0x102c2e740918026))) (q (q (w 0xb242ee80df0b5a 0x12b402d80870eca 0x1c401580910052 0x16ec2ce84ef0b5a) (w 0x543a240298c5a 0x58c0cb8407021a 0x96c04e40158282 0x24608785b080e3)) (q (w 0x128c02d840702b5 0x73a05ac4a1061e 0x18f424f83870eee 0xccc20f849d03a2) (w 0x128c02d80b50da6 0x5fa05ac301061e 0x91c21a803102e2 0xc0c140318072)))) (q (q (q (w 0x2f607980328007 0x128a05fc4070941 0x73414740bd817a 0x8e40e740c18602) (w 0x127420580c90182 0x8cc18780bd0942 0x126405a802b0936 0xd5a060c4a101c6)) (q (w 0x11c34480d502be 0x128c250840b0192 0x5a418780bd016a 0x128407180c1017e) (w 0x50405980ac816b 0xac2ac80a7002a 0x15bc0a781cf002e 0x1b440e180650c36))) (q (q (w 0x4402d830f048e 0x5e05a830b0046 0xc34480d70719 0x29c02383568007) (w 0x22c40e74047861e 0x1fc178816b0bfa 0x2b401081f3008e 0x156405380150282)) (q (w 0x5c21380030056 0xc2c01180110ade 0x5e110830f016a 0x3f4010c04900d9) (w 0xc200bc017008f 0x44018c1a702b6 0x1fc1f286808093 0xcb406a818b02a2))))) (q (q (q (q (w 0x1564344804900b6 0x8c008802b02d2 0x5c05a830f0616 0x5b40e480588093) (w 0x1094211812d070a 0x1660f9820103fa 0x1060d38041035d 0x16402086130051)) (q (w 0xac2ad840b0192 0x13e400b830f0602 0xc1418685730b5e 0x1242a2859f016a) (w 0x16602481290a5a 0x3540f980a304ad 0xc2ad8689003a 0xa42b9802b02d2))) (q (q (w 0x167c01880ab00b7 0xc3c00b80590092 0x10042554017808e 0x5ec07a40318942) (w 0x11e300859b0b0e 0x173401582150291 0x562024c5ab0816 0x17404381850592)) (q (w 0x11c02480ad004e 0x16ac00b84ed0b36 0x9e039801701ee 0x6643ce844300d5) (w 0x3d2023c23304b2 0xa402380ad0092 0x170c00b8551004e 0x166c01585650a02)))) (q (q (q (w 0x6409e8194804f 0x9641b586768033 0xd5419980ec8093 0x1f4024405982d2) (w 0xd5406e806901aa 0x640568087059e 0x164014840b0b9a 0x15942cd84ed004e)) (q (w 0x5c2d585c30a02 0x21d200cc02b00e6 0xa02013c02b042a 0x11fc0cb865b0626) (w 0x15642b780d100e2 0x9c05685fd0162 0x137c01585590086 0x19a013c01102d2))) (q (q (w 0x144c25e80d50f86 0x81400b80270052 0x5a400c802b0ab2 0x100430080730022) (w 0xac07e84550032 0x4200cc0310c0a 0x5c0c9856f029e 0x9e203859f0b1a)) (q (w 0xc605383810365 0x144c0ae82f1016d 0x101c2cf8011002e 0x5c01881928087) (w 0xf2018c4070032 0xc09580150136 0xa401881f30086 0x642c6859f004e))))))) (q (q (q (q (q (q (w 0x15bc0088023014e 0x144c25e4003880e 0xe0018174802b 0x640ad8647033d) (w 0x9e011801102d2 0xa434480d50029 0x5a400b859f004e 0xc2ac80230022)) (q (w 0x9e11c85b4802b 0x7941b081cb0081 0x25c01c80950202 0x69c19183250c7a) (w 0xc600c815b02fa 0x4940b785e90105 0x37c01f828f006a 0x11a01cc019036a))) (q (q (w 0x1d942a684fd0b7e 0x2240eb80a4807b 0xfe3e0818910ea 0x2b401e807b0a81) (w 0xfe00b8039007e 0x1eb402f80610881 0x2b4002813d006e 0x3841c7803d05a6)) (q (w 0x7cc39d82c901be 0x5400c8017007e 0xdc01780ac800b 0x2c006853f0382) (w 0x640028273000e 0x73401c40058052 0x15cc2a28233004e 0x6ea002c029000a)))) (q (q (q (w 0x1cec164825502c2 0xc07881ab06c2 0x11c05680190af2 0x16f42c984fb0a92) (w 0x1e00b85b1002a 0x164c0038765026d 0x27400b80050b62 0x5420580310052)) (q (w 0x147c0a140058006 0x7400f86f70836 0x364047818b0882 0x1a2406b832d01aa) (w 0xa4002816900b6 0xc00c80170062 0xa3c435880a8007 0x64400c80df036a))) (q (q (w 0x1e429685290422 0x5400b840f0006 0xac046400381fa 0x2140de40058006) (w 0xc00c815b00ae 0xac00b872e800f 0x79c23980450006 0xac011840f0a52)) (q (w 0x1400380290006 0xc01580230156 0x140108002800b 0x5c36580de8007) (w 0xc249849b0946 0x128c00b81dd0032 0x16001849f0066 0x1284002840b0949))))) (q (q (q (q (w 0xac07140058006 0xe00184a1000a 0x4c106813d0219 0x29c04680730006) (w 0x1e20585b0800b 0x71a005c88f0f35 0x69c04c83490f0e 0x42006c0050006)) (q (w 0x5cc31d40158a6e 0x20408a800f028a 0x4f433481a90e02 0x4c00a8017800a) (w 0x62200ac003009e 0x140164019841a 0xc00981a90032 0x69c1a18786803b))) (q (q (w 0x7e00280030082 0x14a425988590a65 0x7400f8029081e 0x6a400a8019035a) (w 0xc02780110026 0x115400ac00501ca 0x7c00c80aa803f 0x4c02780150352)) (q (w 0x154200ac0110006 0xcc4062860b0db2 0x18c3ff81b90272 0xd1416487b90052) (w 0xf340f081f90e02 0x4400281ab0d3e 0x19a444780370002 0xc009813d0f5a)))) (q (q (q (w 0x4c1a3800a8033 0x182c0f6400b8006 0x640b2800b0052 0x4c00080170fce) (w 0x600a80110006 0x1dd41ab82c90ee1 0x429b400b8666 0xcc2000c4550022)) (q (w 0x3c09c861d0076 0x12c334877502e6 0x4f402a8037013e 0x4c002820d0222) (w 0x2c19840178006 0x4fc0a580630076 0x3bc41587030e86 0x61c1e5811b1162))) (q (q (w 0x4c03b83810356 0x22c00280a90006 0x5c0d6800d0152 0x2e0008015000a) (w 0x39c35380930671 0x34c169871901d6 0x4c20785290a66 0x740268003022e)) (q (w 0x2a400581a9022a 0x5c00180130022 0x5c0558001002a 0x600a80110002) (w 0xeb40c6400b8c02 0x6740be831d0f0e 0x36002800302b6 0x1bc00ac2d50779)))))) (q (q (q (q (w 0x400881bf002f 0x3c0b980508033 0xc2fb80050196 0x76001820d0026) (w 0x3c004813503b5 0x14233817301e2 0x4c10685f70172 0x86426a40098006)) (q (w 0x7c00c81c4803f 0x28400782a903d2 0xa400e87e70012 0x4c10685f7001a) (w 0x1e405c800b0006 0x6a40ab40098002 0x164c225801700be 0xd8409380110816))) (q (q (w 0x17dc00280010012 0xc009800b041a 0x4400380010176 0x1e00080790002) (w 0x4003840b0121 0x1400d40018022 0x1c06b81b6800f 0x140b4874f0ffe)) (q (w 0x11ca003c0030026 0x1c011840f002a 0x200c03a40098002 0xda405781a900c2) (w 0xc009800502aa 0x8c2078527000b 0x260008009000e 0x242948007025d)))) (q (q (w 0x1c3188001000e 0x1c01180ab0002 0x46400240078002 0x600080070fce) (w 0x9401a4005819a 0xc009800500a6 0x51c00040058002 0x280030026)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h59 h64 h86 h95 h109 h111 h123 h125 h128 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082559 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1411,(R u63 (R u59 Z3024 59) 63),(R (R u1 Z18 1) u2 2)⟩,⟨(R u1 Z423 1),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3909 u112 112),(R u1 Z423 1)⟩,⟨Z785,Z2223,Z4013,Z785⟩,⟨Z1129,Z2678,Z4097,Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1478,(R (R Z3119 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z541,(R u98 Z1839 98),(R Z3929 u107 107),Z541⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z2271 u107 107) u112 112),Z4034,(R (R Z826 u79 79) u112 112)⟩,⟨Z1199,Z2753,(R Z4116 u107 107),Z1199⟩⟩,⟨⟨(R u65 Z239 65),Z1529,Z3327,(R u65 Z239 65)⟩,⟨Z616,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3953,Z616⟩,⟨Z963,(R u109 Z2362 109),(R Z4053 u103 103),Z963⟩,⟨Z1259,(R (R Z2882 u55 55) u184 184),Z4147,Z1259⟩⟩,⟨⟨Z332,(R (R Z1654 u95 95) u128 128),Z3817,Z332⟩,⟨Z712,Z2056,(R (R Z3972 u79 79) u112 112),Z712⟩,⟨Z1063,(R (R Z2537 u81 81) u114 114),Z4075,Z1063⟩,⟨(R u59 Z1356 59),(R (R Z2961 u123 123) u125 125),Z4166,(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1426,(R u63 (R u59 Z3031 59) 63),(R u65 Z28 65)⟩,⟨(R u65 Z446 65),Z1765,Z3914,(R u65 Z446 65)⟩,⟨Z790,Z2229,Z4019,Z790⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2696 u84 84) u114 114),Z4101,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z185,(R (R Z1497 u95 95) u125 125),(R (R (R Z3198 u61 61) u64 64) u190 190),Z185⟩,⟨Z565,(R u109 Z1898 109),Z3937,Z565⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2309 109),(R Z4038 u103 103),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u86 Z1211 86),Z2782,(R Z4121 u107 107),(R u86 Z1211 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1536,Z3489,(R u86 Z281 86)⟩,⟨Z630,Z2011,Z3958,Z630⟩,⟨(R u18 Z981 18),Z2374,Z4059,(R u18 Z981 18)⟩,⟨Z1280,(R (R Z2906 u119 119) u128 128),Z4154,Z1280⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u34 (R u1 Z1663 1) 34),Z3895,(R (R Z352 u79 79) u103 103)⟩,⟨Z720,(R u109 Z2109 109),(R Z3977 u79 79),Z720⟩,⟨(R Z1075 u81 81),(R u34 (R u18 Z2560 18) 34),(R Z4079 u103 103),(R Z1075 u81 81)⟩,⟨Z1381,Z2978,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1441 u84 84) u90 90),Z3071,(R u1 Z100 1)⟩,⟨Z472,(R u34 Z1810 34),Z3918,Z472⟩,⟨Z795,Z2235,(R Z4023 u107 107),Z795⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4106 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),Z1503,Z3222,(R u1 Z211 1)⟩,⟨Z598,(R u34 Z1917 34),Z3943,Z598⟩,⟨Z922,(R (R u109 Z2327 109) u125 125),Z4045,Z922⟩,⟨(R u86 Z1222 86),(R u86 Z2789 86),(R Z4135 u112 112),(R u86 Z1222 86)⟩⟩,⟨⟨(R Z295 u66 66),(R u86 Z1546 86),Z3517,(R Z295 u66 66)⟩,⟨Z652,Z2018,(R Z3963 u79 79),Z652⟩,⟨Z1038,Z2450,Z4063,Z1038⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2911 u128 128),Z4158,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R Z378 u136 136),(R u98 (R u65 Z1694 65) 98),Z3900,(R Z378 u136 136)⟩,⟨Z777,(R u98 Z2145 98),Z3985,Z777⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2630,(R Z4085 u112 112),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2997,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z3111,(R u65 Z126 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1828 98),Z3924,(R (R Z510 u66 66) u90 90)⟩,⟨Z815,Z2242,Z4030,Z815⟩,⟨Z1187,(R (R Z2747 u119 119) u125 125),(R Z4111 u103 103),Z1187⟩⟩,⟨⟨(R u65 Z232 65),Z1512,(R (R Z3227 u125 125) u128 128),(R u65 Z232 65)⟩,⟨Z606,(R u98 Z1942 98),Z3948,Z606⟩,⟨Z941,Z2343,Z4049,Z941⟩,⟨Z1235,(R u86 Z2799 86),(R Z4139 u112 112),Z1235⟩⟩,⟨⟨Z309,(R (R (R Z1630 u31 31) u64 64) u160 160),Z3639,Z309⟩,⟨(R u109 Z664 109),Z2026,(R Z3967 u79 79),(R u109 Z664 109)⟩,⟨(R u86 Z1053 86),(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4068 u107 107),(R u86 Z1053 86)⟩,⟨(R u18 Z1303 18),Z2948,Z4162,(R u18 Z1303 18)⟩⟩,⟨⟨Z401,(R u98 Z1732 98),Z3904,Z401⟩,⟨Z781,(R u98 Z2158 98),(R Z3999 u112 112),Z781⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2646 u119 119) u123 123),Z4092,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1400,(R (R Z3016 u90 90) u114 114),Z1400,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1412,(R u63 (R u59 Z3025 59) 63),(R u65 Z24 65)⟩,⟨(R u65 Z437 65),Z1746,Z3910,(R u65 Z437 65)⟩,⟨Z786,Z2224,Z4015,Z786⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2679,Z4098,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z146,Z1479,(R (R Z3120 u123 123) u128 128),Z146⟩,⟨Z546,(R u98 Z1841 98),(R Z3931 u112 112),Z546⟩,⟨(R (R Z827 u79 79) u112 112),(R u111 (R u109 Z2303 109) 111),Z4035,(R (R Z827 u79 79) u112 112)⟩,⟨Z1200,Z2755,(R Z4118 u107 107),Z1200⟩⟩,⟨⟨Z244,Z1530,Z3328,Z244⟩,⟨Z617,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3955,Z617⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2363 109),(R Z4054 u107 107),(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4149,Z1273⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1655 u95 95) u128 128),Z3848,(R (R Z348 u79 79) u103 103)⟩,⟨Z713,(R (R Z2058 u103 103) u112 112),(R Z3973 u79 79),Z713⟩,⟨Z1064,(R (R Z2538 u81 81) u114 114),Z4076,Z1064⟩,⟨(R (R Z1362 u31 31) u155 155),(R (R Z2964 u123 123) u125 125),Z4167,(R (R Z1362 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1427,(R u63 (R u59 Z3035 59) 63),(R u65 Z30 65)⟩,⟨(R u65 Z449 65),Z1782,Z3915,(R u65 Z449 65)⟩,⟨Z791,Z2230,Z4020,Z791⟩,⟨Z1158,(R (R Z2697 u84 84) u114 114),Z4102,Z1158⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1499 u95 95) u125 125),(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R Z190 u66 66) u84 84)⟩,⟨Z592,(R Z1901 u103 103),Z3938,Z592⟩,⟨(R u18 (R u1 Z838 1) 18),(R u111 (R u109 Z2313 109) 111),(R Z4039 u107 107),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u86 Z1212 86),(R u86 Z2783 86),(R Z4122 u107 107),(R u86 Z1212 86)⟩⟩,⟨⟨(R u86 Z283 86),(R u86 Z1540 86),Z3495,(R u86 Z283 86)⟩,⟨Z632,Z2013,Z3959,Z632⟩,⟨(R u18 Z984 18),Z2375,Z4060,(R u18 Z984 18)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2907 u119 119) u128 128),Z4155,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z369,(R u34 (R u1 Z1666 1) 34),Z3896,Z369⟩,⟨Z721,(R Z2114 u107 107),(R Z3978 u79 79),Z721⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u34 (R u18 Z2561 18) 34),(R Z4080 u103 103),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2989,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1444 u84 84) u90 90),(R u59 Z3081 59),(R u65 Z115 65)⟩,⟨Z486,(R u34 Z1814 34),(R Z3919 u79 79),Z486⟩,⟨Z796,Z2236,(R Z4025 u112 112),Z796⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4108 u103 103),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1504,(R (R Z3224 u125 125) u128 128),(R u65 Z221 65)⟩,⟨Z603,(R u34 Z1923 34),Z3944,Z603⟩,⟨Z924,Z2329,Z4046,Z924⟩,⟨(R u86 Z1223 86),Z2793,(R Z4136 u112 112),(R u86 Z1223 86)⟩⟩,⟨⟨Z300,Z1606,Z3553,Z300⟩,⟨(R u109 Z653 109),Z2019,(R Z3964 u79 79),(R u109 Z653 109)⟩,⟨(R Z1046 u22 22),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4064,(R Z1046 u22 22)⟩,⟨(R u18 Z1290 18),Z2912,Z4159,(R u18 Z1290 18)⟩⟩,⟨⟨Z386,(R u98 (R u65 Z1695 65) 98),Z3901,Z386⟩,⟨Z778,(R u98 Z2151 98),Z3990,Z778⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2641 u119 119) u123 123),(R Z4086 u112 112),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1394,Z3003,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z3112,(R u65 Z127 65)⟩,⟨Z518,(R u98 Z1836 98),Z3925,Z518⟩,⟨Z817,Z2265,Z4031,Z817⟩,⟨Z1190,(R (R Z2748 u119 119) u125 125),(R Z4112 u103 103),Z1190⟩⟩,⟨⟨(R u65 Z233 65),Z1513,(R Z3229 u128 128),(R u65 Z233 65)⟩,⟨Z612,(R u98 Z1943 98),(R Z3949 u103 103),Z612⟩,⟨Z960,Z2344,Z4050,Z960⟩,⟨Z1236,Z2859,(R Z4140 u112 112),Z1236⟩⟩,⟨⟨Z310,(R (R (R Z1631 u31 31) u64 64) u160 160),Z3641,Z310⟩,⟨(R Z692 u142 142),Z2029,(R Z3968 u79 79),(R Z692 u142 142)⟩,⟨(R u86 Z1057 86),Z2488,(R Z4070 u112 112),(R u86 Z1057 86)⟩,⟨Z1341,Z2958,Z4163,Z1341⟩⟩,⟨⟨Z402,(R u98 Z1735 98),Z3905,Z402⟩,⟨Z782,(R u98 Z2160 98),Z4005,Z782⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2647,Z4094,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1401,(R (R Z3017 u90 90) u114 114),Z1401,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1413,(R u63 (R u59 Z3029 59) 63),(R u65 Z25 65)⟩,⟨(R u65 Z440 65),Z1752,Z3912,(R u65 Z440 65)⟩,⟨Z787,Z2227,Z4017,Z787⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2681,Z4099,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z158,(R (R Z1495 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),Z158⟩,⟨(R (R Z560 u79 79) u107 107),Z1852,Z3934,(R (R Z560 u79 79) u107 107)⟩,⟨(R (R Z828 u79 79) u112 112),(R u111 (R u109 Z2304 109) 111),Z4036,(R (R Z828 u79 79) u112 112)⟩,⟨Z1202,(R Z2779 u22 22),(R Z4119 u107 107),Z1202⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u86 Z1534 86),Z3380,(R (R Z272 u2 2) u22 22)⟩,⟨Z618,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3956,Z618⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2364 109),(R Z4056 u112 112),(R (R Z966 u81 81) u84 84)⟩,⟨Z1274,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4151,Z1274⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1656 u95 95) u128 128),Z3866,(R (R Z350 u79 79) u103 103)⟩,⟨Z718,(R (R Z2059 u103 103) u112 112),(R Z3975 u79 79),Z718⟩,⟨Z1065,(R (R Z2539 u81 81) u114 114),Z4077,Z1065⟩,⟨Z1369,Z2965,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R u63 (R u59 Z3036 59) 63),(R u65 Z32 65)⟩,⟨(R u65 Z450 65),(R (R Z1794 u103 103) u107 107),Z3916,(R u65 Z450 65)⟩,⟨Z792,Z2232,Z4021,Z792⟩,⟨Z1161,(R (R Z2699 u84 84) u114 114),(R (R Z4103 u103 103) u107 107),Z1161⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1500,(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z191 u66 66) u84 84)⟩,⟨Z595,Z1905,Z3939,Z595⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u111 (R u109 Z2315 109) 111),(R Z4041 u112 112),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1216,Z2787,(R Z4123 u107 107),Z1216⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1541 86),Z3496,(R u86 Z287 86)⟩,⟨Z650,Z2015,Z3960,Z650⟩,⟨Z1023,(R Z2381 u112 112),Z4061,Z1023⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2909 u119 119) u128 128),Z4156,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R Z375 u136 136),(R u98 (R u65 Z1689 65) 98),(R Z3897 u79 79),(R Z375 u136 136)⟩,⟨Z722,Z2117,(R Z3979 u79 79),Z722⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2594,(R Z4081 u107 107),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2992,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1446 u84 84) u90 90),Z3087,(R u65 Z117 65)⟩,⟨Z498,(R u98 Z1826 98),Z3922,Z498⟩,⟨Z797,Z2240,Z4028,Z797⟩,⟨(R (R Z1181 u95 95) u119 119),Z2732,(R Z4109 u103 103),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1507,(R (R Z3225 u125 125) u128 128),(R u65 Z225 65)⟩,⟨Z604,(R u98 Z1932 98),Z3945,Z604⟩,⟨Z934,Z2341,Z4047,Z934⟩,⟨(R u86 Z1224 86),(R u86 Z2794 86),(R Z4137 u112 112),(R u86 Z1224 86)⟩⟩,⟨⟨Z307,(R (R (R Z1628 u31 31) u64 64) u160 160),Z3582,Z307⟩,⟨(R u109 Z654 109),Z2020,(R Z3965 u79 79),(R u109 Z654 109)⟩,⟨(R u86 Z1051 86),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4066,(R u86 Z1051 86)⟩,⟨(R u18 Z1297 18),Z2946,Z4160,(R u18 Z1297 18)⟩⟩,⟨⟨Z394,(R u34 (R Z1729 u2 2) 34),Z3902,Z394⟩,⟨Z779,(R u98 Z2154 98),(R Z3993 u103 103),Z779⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2642 u119 119) u123 123),Z4089,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1395,(R (R Z3013 u90 90) u114 114),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1471 u31 31) u61 61) u157 157),Z3113,(R u65 Z128 65)⟩,⟨Z519,(R u98 Z1837 98),Z3927,Z519⟩,⟨Z820,Z2269,Z4032,Z820⟩,⟨Z1191,(R (R Z2750 u119 119) u125 125),(R Z4113 u103 103),Z1191⟩⟩,⟨⟨(R u65 Z237 65),Z1516,Z3317,(R u65 Z237 65)⟩,⟨Z614,(R u98 Z1948 98),(R Z3950 u107 107),Z614⟩,⟨Z961,Z2345,Z4051,Z961⟩,⟨Z1247,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4141,Z1247⟩⟩,⟨⟨Z320,Z1643,Z3756,Z320⟩,⟨(R Z694 u142 142),Z2031,(R (R Z3969 u79 79) u103 103),(R Z694 u142 142)⟩,⟨(R u86 Z1058 86),Z2499,Z4073,(R u86 Z1058 86)⟩,⟨(R u59 Z1345 59),(R (R Z2959 u123 123) u125 125),Z4164,(R u59 Z1345 59)⟩⟩,⟨⟨Z403,(R u98 Z1736 98),(R Z3906 u103 103),Z403⟩,⟨Z783,(R u98 Z2163 98),Z4009,Z783⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2652,Z4095,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1406,(R u63 (R u59 Z3019 59) 63),Z1406,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1418,(R u63 (R u59 Z3030 59) 63),(R u65 Z27 65)⟩,⟨(R u65 Z443 65),Z1763,Z3913,(R u65 Z443 65)⟩,⟨Z789,Z2228,Z4018,Z789⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2690,Z4100,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z172,(R (R Z1496 u95 95) u125 125),Z3177,Z172⟩,⟨(R (R Z564 u79 79) u107 107),(R u109 Z1886 109),Z3936,(R (R Z564 u79 79) u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u111 (R u109 Z2306 109) 111),Z4037,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1210 86),Z2781,(R Z4120 u107 107),(R u86 Z1210 86)⟩⟩,⟨⟨(R u86 Z276 86),(R u86 Z1535 86),Z3488,(R u86 Z276 86)⟩,⟨Z621,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3957,Z621⟩,⟨(R u18 Z972 18),(R u109 Z2365 109),Z4057,(R u18 Z972 18)⟩,⟨Z1277,Z2897,Z4153,Z1277⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1657 u95 95) u128 128),Z3868,(R (R Z351 u79 79) u103 103)⟩,⟨Z719,(R u109 Z2096 109),(R Z3976 u79 79),Z719⟩,⟨Z1069,(R u34 (R u18 Z2557 18) 34),Z4078,Z1069⟩,⟨Z1370,Z2966,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1439,(R u63 (R u59 Z3037 59) 63),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u65 Z452 65),(R u34 Z1801 34),Z3917,(R u65 Z452 65)⟩,⟨Z793,Z2233,(R Z4022 u103 103),Z793⟩,⟨(R (R Z1177 u95 95) u119 119),Z2700,(R (R Z4105 u103 103) u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z201 1),Z1501,(R (R (R Z3201 u61 61) u64 64) u190 190),(R u1 Z201 1)⟩,⟨Z596,(R u34 Z1911 34),(R Z3940 u79 79),Z596⟩,⟨Z917,(R u111 (R u109 Z2317 109) 111),Z4044,Z917⟩,⟨Z1218,(R u86 Z2788 86),(R Z4133 u112 112),Z1218⟩⟩,⟨⟨(R u86 Z293 86),Z1542,Z3498,(R u86 Z293 86)⟩,⟨(R u109 Z651 109),Z2016,(R Z3961 u79 79),(R u109 Z651 109)⟩,⟨Z1037,Z2446,Z4062,Z1037⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2910 u119 119) u128 128),Z4157,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R Z377 u136 136),(R u98 (R u65 Z1692 65) 98),Z3898,(R Z377 u136 136)⟩,⟨Z723,(R u34 Z2137 34),(R Z3980 u79 79),Z723⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2624,(R Z4082 u107 107),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2994,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,(R (R Z3097 u64 64) u188 188),(R u65 Z125 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1827 98),Z3923,(R (R Z509 u66 66) u90 90)⟩,⟨Z814,Z2241,Z4029,Z814⟩,⟨Z1182,Z2736,(R Z4110 u103 103),Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1510,(R (R Z3226 u125 125) u128 128),(R u65 Z231 65)⟩,⟨Z605,(R u98 Z1937 98),Z3946,Z605⟩,⟨Z935,Z2342,Z4048,Z935⟩,⟨Z1228,(R u86 Z2795 86),(R Z4138 u112 112),Z1228⟩⟩,⟨⟨Z308,(R (R (R Z1629 u31 31) u64 64) u160 160),Z3613,Z308⟩,⟨(R u109 Z663 109),Z2021,(R Z3966 u79 79),(R u109 Z663 109)⟩,⟨(R u86 Z1052 86),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4067 u103 103),(R u86 Z1052 86)⟩,⟨(R u18 Z1299 18),Z2947,Z4161,(R u18 Z1299 18)⟩⟩,⟨⟨Z400,(R u98 Z1731 98),Z3903,Z400⟩,⟨Z780,(R u98 Z2157 98),(R Z3995 u107 107),Z780⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2645 u119 119) u123 123),Z4091,(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1399,(R (R Z3015 u90 90) u114 114),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z3118 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z531,(R u98 Z1838 98),(R Z3928 u103 103),Z531⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2270 u107 107) u112 112),Z4033,(R (R Z825 u79 79) u112 112)⟩,⟨Z1192,(R (R Z2752 u119 119) u125 125),(R (R Z4115 u107 107) u112 112),Z1192⟩⟩,⟨⟨(R u65 Z238 65),(R u86 Z1528 86),Z3318,(R u65 Z238 65)⟩,⟨Z615,Z1955,(R Z3952 u112 112),Z615⟩,⟨Z962,(R u109 Z2361 109),Z4052,Z962⟩,⟨Z1248,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4145,Z1248⟩⟩,⟨⟨Z329,Z1649,Z3799,Z329⟩,⟨Z701,Z2053,(R (R Z3970 u79 79) u107 107),Z701⟩,⟨(R u86 Z1059 86),Z2525,Z4074,(R u86 Z1059 86)⟩,⟨(R u59 Z1350 59),(R (R Z2960 u123 123) u125 125),Z4165,(R u59 Z1350 59)⟩⟩,⟨⟨Z405,(R u98 Z1739 98),(R Z3907 u107 107),Z405⟩,⟨Z784,(R u59 Z2178 59),Z4011,Z784⟩,⟨(R u86 Z1126 86),Z2670,Z4096,(R u86 Z1126 86)⟩,⟨Z1407,(R u63 (R u59 Z3023 59) 63),Z1407,Z1407⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
