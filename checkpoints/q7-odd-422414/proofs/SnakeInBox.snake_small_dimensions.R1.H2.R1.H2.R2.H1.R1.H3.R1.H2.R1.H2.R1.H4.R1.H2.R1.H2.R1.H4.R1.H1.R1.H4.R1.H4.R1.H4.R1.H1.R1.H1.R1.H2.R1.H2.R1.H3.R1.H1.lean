import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 983107) (lf 90119) (lf 90119)) (lf 8633859947400709554314) (lf 14832804051) (lf 3408193)) (node (lf 7674638256168252833928) (lf 1482805) (lf 14832853197) (lf 3359091)) (node (lf 120407060603019) (lf 1548349) (lf 129758144512170) (lf 10469769244)) (node (lf 1368227) (lf 8560262142083443769480) (lf 134156258083004) (lf 11677769774))) (node (node (node (lf 9740205152083657170950) (lf 14630649946) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8707709976289488486540) (lf 118761685926086) (lf 3162443)) (node (lf 1237015) (lf 1499191) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 8117288054694580748428) (lf 1441187618913452064) (lf 1990771) (lf 117658348077086)) (node (lf 1876149) (lf 7315497035) (lf 3490065) (lf 126456051843126))) (node (node (node (lf 11476885643) (lf 16241279077) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 103972048106303450790821912) (lf 3539291)) (node (lf 118209782210711) (lf 35737953558569) (lf 1612345848116297798) (lf 128652524994576)) (node (lf 1318945) (lf 1679561) (lf 1099011914909499570) (lf 524323)) (node (lf 1035927981531652258) (lf 6510223433) (lf 3195173) (lf 133053390143546))) (node (node (lf 2080497671) (lf 97318457376912) (lf 120410684874907) (lf 3457383)) (node (lf 1269787) (lf 4094124083) (lf 66528037642281) (lf 126454038577176)) (node (lf 35736342700049) (lf 5436416071) (lf 942171) (lf 15704342563)) (node (lf 15637749897) (lf 120410953392339) (lf 3506479) (lf 14630469699)))) (node (node (node (node (lf 9518817198302440800262) (lf 14362124374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 16443449557) (lf 3522881)) (node (lf 3422740499) (lf 4094107701) (lf 14832738461) (lf 3342709)) (node (lf 120409073901723) (lf 35738221977629) (lf 1941613) (lf 128653330300956)) (node (lf 434211) (lf 7181393995) (lf 3227907) (lf 11677859886))) (node (node (node (lf 1138699) (lf 1876064) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 118211594469526) (lf 3359055)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 8929278099347788546210) (lf 86871082516496)) (node (lf 1302559) (lf 581699) (lf 7718330451) (lf 15369224222)) (node (lf 30239724199943) (lf 6241755149) (lf 3375385) (lf 12214796342))) (node (node (node (lf 42333143965709) (lf 128658296356966) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 119311240331416) (lf 3440993)) (node (lf 117659959279767) (lf 66524279136281) (lf 128108608643271) (lf 85772107743256)) (node (lf 53328528793629) (lf 1026937276964864194) (lf 66528306159669) (lf 1335363)) (node (lf 2751782921) (lf 7583965201) (lf 3326245) (lf 14362001472))) (node (node (lf 96216999387275) (lf 63225610018867) (lf 990912328639266970) (lf 3228009)) (node (lf 50029859676187) (lf 3959840795) (lf 128108608430249) (lf 10201530392)) (node (lf 88521357631641) (lf 7047094345) (lf 745531) (lf 16241279011)) (node (lf 90068884532266470469812234) (lf 981902380739748034) (lf 3309875) (lf 827459)))) (node (node (node (node (lf 1006706695) (lf 14362214486) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 48934106587207) (lf 3227973)) (node (lf 5570453523) (lf 12416622771) (lf 1585320401323098192) (lf 3449251)) (node (lf 1286173) (lf 12685107381) (lf 15906726061) (lf 10603487262)) (node (lf 1384611) (lf 120410282221707) (lf 3350935) (lf 12214337590))) (node (node (node (lf 2885902347) (lf 16241279072) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 53332287348809) (lf 3539279)) (node (lf 47832446984211) (lf 100617327796375) (lf 893029) (lf 102264245534736)) (node (lf 1288047087694561294) (lf 1630403) (lf 13651113095330339110962) (lf 133051511095326)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 3244315) (lf 117660227125306))) (node (node (node (lf 1171471) (lf 15704391786) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 51133398212635) (lf 3539297)) (node (lf 84628054252200188107210760) (lf 66524816023577) (lf 127558852821158) (lf 100065759117336)) (node (lf 35736342749201) (lf 56630687899719) (lf 16443662517) (lf 14630469667)) (node (lf 11879653543) (lf 14027423888) (lf 3326247) (lf 1876032))) (node (node (lf 95667176464522) (lf 92487031319405306755432466) (lf 53332555817037) (lf 3342701)) (node (lf 32437673615371) (lf 103916399648923) (lf 7315742795) (lf 95667980976156)) (node (lf 88521290514584) (lf 7047028745) (lf 2007229) (lf 100067235512366)) (node (lf 102815948431499) (lf 6241820755) (lf 3473719) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 14630559834) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 1540279456911376406) (lf 3162439)) (node (lf 10182981059645553156114) (lf 12685090997) (lf 1859683) (lf 3187075)) (node (lf 51131384569877) (lf 12685058205) (lf 1657386792527921232) (lf 102265185058846)) (node (lf 1482921) (lf 1053954476615417994) (lf 3547567) (lf 119858981978166))) (node (node (node (lf 13624254603) (lf 15704342629) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 66526426882073) (lf 3473751)) (node (lf 47832446984199) (lf 100617260679318) (lf 1941733) (lf 117657408552976)) (node (lf 87971601793174) (lf 696397) (lf 133605898215603) (lf 12214255651)) (node (lf 127005875364007) (lf 183623408467982) (lf 3473695) (lf 15369453626))) (node (node (node (lf 25840603750411) (lf 983152) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 6107521051) (lf 3309923)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 1908841) (lf 13087473688)) (node (lf 53328528777241) (lf 127008023060679) (lf 1693419988130267192) (lf 1876003)) (node (lf 12416589993) (lf 47834460741651) (lf 3326251) (lf 16241279040))) (node (node (lf 6493974569610265067656) (lf 133603213631667) (lf 53332555702301) (lf 3457393)) (node (lf 87421711769739) (lf 103366643826842) (lf 7181262891) (lf 10469531676)) (node (lf 319523) (lf 13490512009) (lf 16443613405) (lf 13087653934)) (node (lf 129205167055019) (lf 7852499029) (lf 3359035) (lf 917571))))) (node (node (node (node (node (lf 155655) (lf 1597560) (lf 155655) (lf 155655)) (lf 8633913990596238000266) (lf 16443416787) (lf 3440961)) (node (lf 1812111379) (lf 3825639475) (lf 121510733389981) (lf 3178869)) (node (lf 120409073885339) (lf 35738222026805) (lf 1062978719843958954) (lf 10469810204)) (node (lf 1400995) (lf 1663051) (lf 3162371) (lf 15369355310))) (node (node (node (lf 92919001391241) (lf 133055537627226) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 118761685926038) (lf 3244363)) (node (lf 17044108140563) (lf 1396146674501828646) (lf 133606435250403) (lf 3383707)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 7852679267) (lf 119857371365406)) (node (lf 1026919682631073954) (lf 6241787981) (lf 3522833) (lf 128655075131446))) (node (node (node (lf 13624369291) (lf 16242221170) (lf 13624369291) (lf 13624369291)) (lf 35737416622125) (lf 119311441764505) (lf 3244381)) (node (lf 100066162573463) (lf 35737953558553) (lf 1612345848116297766) (lf 9664593936)) (node (lf 18144022470681) (lf 1745097) (lf 133605831098546) (lf 1335360)) (node (lf 1384489) (lf 7583965257) (lf 3227941) (lf 12483231802))) (node (node (lf 3154239495) (lf 97318323159184) (lf 120960977617098) (lf 3506535)) (node (lf 17044376608787) (lf 4094124075) (lf 108807456308923179341512744) (lf 128653061865496)) (node (lf 53328528744465) (lf 5973286983) (lf 942139) (lf 15704809578)) (node (lf 1400875) (lf 133605092925651) (lf 3522863) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 15369683030) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 16443482325) (lf 3547567)) (node (lf 5570224147) (lf 7852204085) (lf 995415378645057692) (lf 3252619)) (node (lf 120409073868939) (lf 35738221912093) (lf 62129722712141) (lf 10469900316)) (node (lf 434217) (lf 6107521035) (lf 3285391) (lf 133052584837166))) (node (node (node (lf 1812062219) (lf 15435874400) (lf 1812062219) (lf 1812062219)) (lf 1360113478899384334) (lf 1777753) (lf 3440975)) (node (lf 47832447000599) (lf 101717107957927) (lf 1876069) (lf 10939924496)) (node (lf 17044242358287) (lf 614467) (lf 7718330419) (lf 126454441230366)) (node (lf 56628540203047) (lf 14832738507) (lf 3424537) (lf 12482773050))) (node (node (node (lf 86321394720907) (lf 15435956326) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 1794139) (lf 3473761)) (node (lf 1253401) (lf 35737953542169) (lf 128108608643239) (lf 86871619387416)) (node (lf 18144022437905) (lf 1630279) (lf 66528305913909) (lf 1597603)) (node (lf 3825606697) (lf 62128917192781) (lf 3162407) (lf 14630469696))) (node (node (lf 96217938927759) (lf 32439284424723) (lf 120410617757850) (lf 3342697)) (node (lf 50031738724379) (lf 3959775259) (lf 128108407095464) (lf 86871887822876)) (node (lf 88521357631633) (lf 5436416009) (lf 1702423338423107642) (lf 16241680498)) (node (lf 102816082665643) (lf 1089988771796639938) (lf 3326259) (lf 1876035)))) (node (node (node (node (lf 2617319431) (lf 133055269191766) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 48934106488855) (lf 3260741)) (node (lf 29139004497941) (lf 12685058227) (lf 1585320401323098144) (lf 3473785)) (node (lf 33537051025429) (lf 103916399599773) (lf 15906480301) (lf 10940039198)) (node (lf 1417379) (lf 129206375243915) (lf 3449251) (lf 12214362166))) (node (node (node (lf 9597722763) (lf 983136) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 66526963769431) (lf 3342675)) (node (lf 30238650327047) (lf 101167352135846) (lf 958565) (lf 9664200720)) (node (lf 1288046537603203086) (lf 1663171) (lf 134706483716307) (lf 10604183582)) (node (lf 100617059377319) (lf 183623811153990) (lf 3391773) (lf 119859250413626))) (node (node (node (lf 25840603766799) (lf 133056611369066) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 6241869851) (lf 3162467)) (node (lf 119307280507029) (lf 94298575369917379513745432) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 53328528793617) (lf 6912925767) (lf 1103514964915290292) (lf 14631067738)) (node (lf 12416524455) (lf 14027391120) (lf 3162411) (lf 15435874368))) (node (node (lf 44532435656719) (lf 102816619602099) (lf 53332555816989) (lf 3285391)) (node (lf 50029859659787) (lf 103916399583387) (lf 7315742763) (lf 100066027552796)) (node (lf 88521290514576) (lf 14027399367) (lf 1941725) (lf 102266258800686)) (node (lf 129205167038635) (lf 7852433491) (lf 3506487) (lf 15436636262)))) (node (node (node (node (lf 2617434119) (lf 15369715802) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1540278906820018198) (lf 3211591)) (node (lf 99516339658901) (lf 12416622741) (lf 63229100089443) (lf 3219847)) (node (lf 85835946946058649289785356) (lf 12684992669) (lf 1657386792527921200) (lf 10603724830)) (node (lf 1876137) (lf 1679437) (lf 3383707) (lf 12214599734))) (node (node (node (lf 10403045515) (lf 15705350250) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 66526963769429) (lf 3490135)) (node (lf 100615985504407) (lf 1515577) (lf 2007269) (lf 119856431841296)) (node (lf 87971601793166) (lf 11953940565911115726914) (lf 134156727894226) (lf 12215148598)) (node (lf 819750800968704162) (lf 1712209) (lf 3490079) (lf 126456320278586))) (node (node (node (lf 2080497675) (lf 16241328242) (lf 2080497675) (lf 2080497675)) (lf 97318524493969) (lf 12765561280206010400794) (lf 3342691)) (node (lf 7969822186296669536392) (lf 101717040857256) (lf 66528037642343) (lf 117657945423896)) (node (lf 35736342732817) (lf 117661167575234) (lf 1693419988130136120) (lf 1335397)) (node (lf 11879653513) (lf 63228026216531) (lf 3359023) (lf 983104))) (node (node (lf 7674566190327676371080) (lf 837769598330101922) (lf 12839352759550854397980) (lf 3482023)) (node (lf 102815008792731) (lf 103366643761306) (lf 130307900334283) (lf 13087506460)) (node (lf 352291) (lf 14564335817) (lf 16443613373) (lf 117659421818926)) (node (lf 129204361715851) (lf 6241820693) (lf 3277117) (lf 1597552))))) (node (node (node (node (node (lf 548875) (lf 119861129461846) (lf 548875) (lf 548875)) (lf 8633913991695749628042) (lf 14295916693) (lf 3473729)) (node (lf 3422724115) (lf 4094074931) (lf 14832853149) (lf 3277173)) (node (lf 102815008776331) (lf 35738222026797) (lf 129758144315562) (lf 15369207836)) (node (lf 1466531) (lf 6107537483) (lf 3187075) (lf 126455514972206))) (node (node (node (lf 110511187435657) (lf 14630715482) (lf 110511187435657) (lf 110511187435657)) (lf 26941189316623) (lf 972895731106496662) (lf 3293515)) (node (lf 17044108140551) (lf 1396146674501828630) (lf 8634112179769926238370) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 1441187618644951072) (lf 7852679251) (lf 10603986974)) (node (lf 1368103) (lf 7315529805) (lf 3293461) (lf 12214730806))) (node (node (node (lf 13624500363) (lf 983141) (lf 13624500363) (lf 13624500363)) (lf 62125695688749) (lf 119311441666201) (lf 3318163)) (node (lf 117658348617879) (lf 66524816023607) (lf 1612345848116068390) (lf 133050571571216)) (node (lf 18144022470673) (lf 1876169) (lf 2007157) (lf 548899)) (node (lf 3288670247) (lf 7584096337) (lf 3260709) (lf 548928))) (node (node (lf 3154370575) (lf 1466419) (lf 120960977617050) (lf 3539303)) (node (lf 17044376608779) (lf 4094124059) (lf 108807751456828358694338600) (lf 10201464856)) (node (lf 53330676293657) (lf 7047028807) (lf 876635) (lf 917539)) (node (lf 32438747504683) (lf 133605361361107) (lf 3162419) (lf 786499)))) (node (node (node (node (lf 1597579) (lf 126458199326806) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 9003002018649834406036) (lf 3178821)) (node (lf 3422773267) (lf 7852236853) (lf 53332555800609) (lf 3375481)) (node (lf 837756402579759242) (lf 11658617006051033448476) (lf 13429720636300764741676) (lf 133051376877596)) (node (lf 434221) (lf 99740291233316286277107722) (lf 3293443) (lf 11677925422))) (node (node (node (lf 2885804043) (lf 15704342624) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 53332287348821) (lf 3457359)) (node (lf 30238650327059) (lf 101717107957911) (lf 827491) (lf 95667175669776)) (node (lf 1288047087694594070) (lf 680003) (lf 7718199347) (lf 128653464518686)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 3490073) (lf 12482797626))) (node (node (node (lf 95118293082253) (lf 133056342933606) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 6241869907) (lf 3490145)) (node (lf 48930482233367) (lf 66524816023605) (lf 127008828350631) (lf 10939990040)) (node (lf 35736342749209) (lf 5839069255) (lf 13724904574675183108148) (lf 14362001443)) (node (lf 7046832169) (lf 62128917192777) (lf 3211559) (lf 786496))) (node (node (lf 96217938911371) (lf 63225878470707) (lf 1810525) (lf 3244397)) (node (lf 32437673615379) (lf 11584825526706189451290) (lf 1925227) (lf 10469269532)) (node (lf 88521357598865) (lf 7047159881) (lf 2007277) (lf 983075)) (node (lf 96218878664843) (lf 1089990970819895490) (lf 3359031) (lf 1597541)))) (node (node (node (node (lf 1543626759) (lf 14362280022) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 1540279456911474758) (lf 3293509)) (node (lf 46731190542357) (lf 12148170901) (lf 1585320401323032608) (lf 3506553)) (node (lf 51129237069837) (lf 12685107373) (lf 1067481769849749676) (lf 95668115193886)) (node (lf 1482915) (lf 129207314768011) (lf 3482023) (lf 13087719478))) (node (node (node (lf 10403029131) (lf 15435874405) (lf 10403029131) (lf 10403029131)) (lf 792729753094504590) (lf 53332287348761) (lf 3359063)) (node (lf 47830836371463) (lf 101167352135830) (lf 1876195) (lf 9664225296)) (node (lf 720663361889681550) (lf 1728707) (lf 134706483716275) (lf 11677319203)) (node (lf 127005338443943) (lf 183623811153934) (lf 3359007) (lf 12483035194))) (node (node (node (lf 2080514063) (lf 15704457322) (lf 2080514063) (lf 2080514063)) (lf 62126769446953) (lf 6107586635) (lf 3228003)) (node (lf 101715631349897) (lf 94300641405253634983526424) (lf 127558852591782) (lf 10201071640)) (node (lf 53330676293663) (lf 6912794631) (lf 66527500640313) (lf 786467)) (node (lf 11342766217) (lf 1728595) (lf 3244331) (lf 15704342592))) (node (node (lf 82209907429036952849072140) (lf 133602945179827) (lf 51133398229021) (lf 3375473)) (node (lf 50031738740763) (lf 102816351084699) (lf 7181459531) (lf 102265050841116)) (node (lf 88521156264080) (lf 14564270279) (lf 1941693) (lf 11677466670)) (node (lf 129204227498123) (lf 6241853525) (lf 3522871) (lf 15704342595)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 119311441748119) (lf 3293511)) (node (lf 117108525703317) (lf 16443187381) (lf 106993846205060452603936802) (lf 3244411)) (node (lf 103914386186389) (lf 851282596235411612) (lf 1657386792527724592) (lf 10603749406)) (node (lf 1482925) (lf 5436448843) (lf 3326217) (lf 12214640694))) (node (node (node (lf 11476787339) (lf 917605) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 66526963769417) (lf 3539287)) (node (lf 118208171548823) (lf 35737953558581) (lf 1892455) (lf 9664462864)) (node (lf 87971601760398) (lf 1646787) (lf 134156727894194) (lf 12482723875)) (node (lf 1035923583082487970) (lf 6510223437) (lf 3522847) (lf 128655343566906))) (node (node (lf 3154239499) (lf 97318457409704) (lf 121510733439179) (lf 3359079)) (node (lf 7969822190145161576584) (lf 101716906541208) (lf 62129454243913) (lf 119856968712216)) (node (lf 53328528777233) (lf 126457260597442) (lf 1693419987324829752) (lf 1876131)) (node (lf 15637815465) (lf 50033618214931) (lf 3440943) (lf 14362001475))) (node (node (lf 7674638247921714299016) (lf 1089971177462849698) (lf 14832853205) (lf 3506545)) (node (lf 120407194837147) (lf 846779546229620890) (lf 130307900137643) (lf 117658213859356)) (node (lf 417827) (lf 15638143177) (lf 16443482301) (lf 119858445107246)) (node (lf 129205167022219) (lf 7852433429) (lf 3350935) (lf 16241279043))))) (node (node (node (node (node (lf 548883) (lf 14362083414) (lf 548883) (lf 548883)) (lf 1417261) (lf 14832836821) (lf 3506497)) (node (lf 1812127763) (lf 7852171315) (lf 14832803997) (lf 3309941)) (node (lf 120407194820747) (lf 35738222026781) (lf 129207784521898) (lf 126454307012636)) (node (lf 1859747) (lf 5167996939) (lf 3195139) (lf 128654538260526))) (node (node (node (lf 110512261243017) (lf 827488) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417126) (lf 118761685827734) (lf 3342667)) (node (lf 30238650343447) (lf 1396146674501730326) (lf 8929260084949279064226) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 1597507) (lf 7852679219) (lf 10604027934)) (node (lf 30239724216359) (lf 7315628109) (lf 3326229) (lf 133053121708086))) (node (node (node (lf 24740957888523) (lf 1876088) (lf 24740957888523) (lf 24740957888523)) (lf 35737416622121) (lf 119311374647496) (lf 3375457)) (node (lf 117659959230615) (lf 66524279136297) (lf 1612345298024710182) (lf 9664659472)) (node (lf 35736342749213) (lf 1745101) (lf 66528306159701) (lf 1597475)) (node (lf 3825541159) (lf 6510223377) (lf 3309861) (lf 1597504))) (node (node (lf 87420906365067) (lf 32439284441139) (lf 120960977551514) (lf 3211625)) (node (lf 32437673631771) (lf 3959840811) (lf 108807751488355205353373736) (lf 133051108442136)) (node (lf 53330676293649) (lf 4899528713) (lf 876603) (lf 1335408)) (node (lf 58827831894059) (lf 133605361377491) (lf 3277107) (lf 1597536)))) (node (node (node (node (lf 13020446858) (lf 128657222615126) (lf 13020446858) (lf 13020446858)) (lf 7315267629) (lf 1761367) (lf 3195205)) (node (lf 5570256915) (lf 7852171285) (lf 53332287299617) (lf 3424633)) (node (lf 981871590655615114) (lf 103916399665309) (lf 15906726093) (lf 10469965852)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 3326211) (lf 102266795671606))) (node (node (node (lf 5033287691) (lf 917600) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 66526426882133) (lf 3490127)) (node (lf 47830836371475) (lf 101717107859607) (lf 860261) (lf 100065222246416)) (node (lf 1288047087694594062) (lf 811075) (lf 63228563054643) (lf 10604118046)) (node (lf 88859811084653856798556166) (lf 13758980237) (lf 3522841) (lf 13087752250))) (node (node (node (lf 918828891648401546) (lf 15436021862) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688721) (lf 6241869899) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 66524816023593) (lf 127558852821190) (lf 95667712540696)) (node (lf 53328528793625) (lf 6912811079) (lf 16443662549) (lf 14362632278)) (node (lf 7046897705) (lf 62128917192721) (lf 3309863) (lf 827456))) (node (node (lf 86871083442314) (lf 63225610002451) (lf 53332555817045) (lf 3309933)) (node (lf 50029859659795) (lf 103916399648939) (lf 7315742819) (lf 10940022812)) (node (lf 88521223381137) (lf 5973286921) (lf 2007261) (lf 1335416)) (node (lf 129204361732267) (lf 5973385299) (lf 3424567) (lf 1876163)))) (node (node (node (node (lf 2617368583) (lf 14630518874) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 1540279456911474710) (lf 3342661)) (node (lf 10182981059645284720658) (lf 16443154611) (lf 1585320401054597152) (lf 3539321)) (node (lf 51131384569883) (lf 12685107357) (lf 62129454063665) (lf 100066161770526)) (node (lf 1417385) (lf 981896882577490058) (lf 3514795) (lf 117659958689846))) (node (node (node (lf 11476770955) (lf 15436914790) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 66526426882121) (lf 3424599)) (node (lf 47832447049751) (lf 101167352037526) (lf 1908965) (lf 13087408144)) (node (lf 720663361889681550) (lf 1859779) (lf 134706483585203) (lf 11678277678)) (node (lf 127005875314855) (lf 183623811121166) (lf 3440927) (lf 12483076154))) (node (node (node (lf 3154255887) (lf 16241279088) (lf 3154255887) (lf 3154255887)) (lf 62126769446929) (lf 6107586587) (lf 3260771)) (node (lf 119309428072601) (lf 101717107974297) (lf 127008761233574) (lf 10201096216)) (node (lf 35736342732825) (lf 98531217821732469624815622) (lf 1693419988130267224) (lf 1335392)) (node (lf 15637749927) (lf 50033618231379) (lf 3309867) (lf 917568))) (node (node (lf 82209907429036952849072136) (lf 133603213615283) (lf 53332555767837) (lf 3441009)) (node (lf 85232590957988797898440714) (lf 103366643826858) (lf 7181459499) (lf 10469507100)) (node (lf 1335331) (lf 15638012103) (lf 1810621) (lf 11677491246)) (node (lf 102816082649227) (lf 7852466261) (lf 3211577) (lf 15705071722)))) (node (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 118211661586583) (lf 3342663)) (node (lf 116560313417877) (lf 16443220149) (lf 106994141352965631956762658) (lf 3342715)) (node (lf 121506572181645) (lf 1441187618913452080) (lf 1657386792259289136) (lf 13087522846)) (node (lf 1876141) (lf 6241755211) (lf 3457297) (lf 15369420854))) (node (node (node (lf 13624270987) (lf 1876080) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 66526963769369) (lf 3211609)) (node (lf 118209782161559) (lf 66524279136309) (lf 57731273252903) (lf 126453501706256)) (node (lf 87421510402190) (lf 1745091) (lf 134156727763122) (lf 12483584058)) (node (lf 1035927981128999074) (lf 7583965261) (lf 3178789) (lf 12483166266))) (node (node (lf 25840603750407) (lf 97318457409680) (lf 121510733439131) (lf 3424615)) (node (lf 7969822190145161560200) (lf 1531963) (lf 66528037642313) (lf 10201333784)) (node (lf 53330676293661) (lf 1646665) (lf 942187) (lf 15436374118)) (node (lf 15637881001) (lf 102158438020455122562727954) (lf 3457327) (lf 14362894422))) (node (node (lf 7674638256168252850312) (lf 1089973376486105250) (lf 121510733455517) (lf 3539313)) (node (lf 102814874558603) (lf 102816283967642) (lf 129758144512202) (lf 119857237147676)) (node (lf 811043) (lf 15638012041) (lf 15906611389) (lf 11677728814)) (node (lf 6862972516324592599178) (lf 14564368595) (lf 3375425) (lf 16241942642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x143242ec3e70841 0x95c3ba485f8962 0x9343594861849e 0xeca431c8610d5a) (w 0xcbc2604865878a 0x5fc26148678652 0x218c28f486982f2 0x21b6351865c90d7)) (q (w 0x21c6263886f8bfe 0x17fc2dac6a30b69 0x177243ac12d10e7 0x21e632f88778d22) (w 0x21ee41584db1065 0x136c43ec43f0dc1 0x220635185fe90ff 0x2164417843f0dc9))) (q (q (w 0x18262cc86089107 0x1a442db4885864a 0x21f441548878cbe 0x165c303487d909e) (w 0xbe2444c5bb064a 0x1a44347488b81c2 0x1564447c603111b 0x1a3c34886769123)) (q (w 0x225607a87b49127 0xd2244bc4a3099d 0x1a8c2ed4899888a 0x227634886489137) (w 0x227e24b868f8d1e 0x55424b48a18ab6 0x229626d85569147 0x4c4453c5b50c8d)))) (q (q (q (w 0x22ae351868c9153 0x1a32456c6a30c8d 0x1a8c2fc48af90da 0x212c1e786be8bf3) (w 0x22ce2ca86609163 0x17b2440c8810bb5 0x75c27548b59156 0x22e63518674916f)) (q (w 0x19b22dec5990b79 0x14342e1866d8d16 0x143433686109177 0x193c2d0450d8676) (w 0x19b60fc823e8b43 0x13fa45ec1ab044d 0x19d245fc4630a66 0x9e417b48c19136))) (q (q (w 0x231612683249187 0x231e2ef867b0b71 0x13fa464c3070e15 0x1eca465c333066e) (w 0x119a466c5650ace 0x136c43548cf8076 0x5540a886bc90d7 0x125c2aa851e91a3)) (q (w 0x191c33a83250aab 0x61400748d38bfe 0x179634c85e491ab 0xa8a46bc0c1027d) (w 0x138428d48d9858a 0xdec21348db8492 0x22e432e48dd86e6 0x2386449851a91bf))))) (q (q (q (q (w 0x238e11d803f0a09 0x222a472c8c7025d 0x16e4190812f0602 0x177c2cd85950bfe) (w 0x29c098459b8bb6 0x6e426845db829e 0x23a6439813091cf 0x2f43cb48eb8646)) (q (w 0x3a476c1390176 0x3a477c7df0e9e 0x1dc43ca873b00da 0x23ce327864c91e3) (w 0x23de24a88f58c0e 0x18ba316c67b0c59 0x23e62f0862f8c9e 0x125247dc5930bdd))) (q (q (w 0x40400748fd914e 0x23fe3d7873f0f66 0x1d4e3f18753001d 0x23fe47f810301fe) (w 0x3a47bc8f70645 0x3a3a1c7c70e86 0x3a3abc7570fce 0x3e439fc7af0e7e)) (q (w 0x240e2c886169203 0x2262482c5c90676 0x16542ef48998886 0x241e302822b0bbf) (w 0x3a484c00d0219 0xcd4231475d8eba 0x1a8c2f6490b8666 0x243e05e88ee921b)))) (q (q (q (w 0x17fa488c88f0ab5 0x24561538913921a 0xa9c48bc5970be5 0x1a4431b49198b76) (w 0x106448ec5b71237 0x24863518634923f 0x23ec2db49238d1a 0x147c2cc867e924b)) (q (w 0x16ec48b82a8924f 0x24ae2ee822a9253 0x1cee3ca873b001d 0x18aa2ccc5990bc5) (w 0xb1440a492d9236 0xae2497c7c90f2e 0x12041a449318372 0x1e5c21987a89267))) (q (q (w 0x248432349358f36 0x165e2cb85ba926f 0x1e6c3e682c51065 0x17dc34d85c08b77) (w 0x162c2f34939831e 0x68a2c5c5c504e2 0xcea3a7c80b0e9e 0x16442e4493b8c1a)) (q (w 0xec11f4591831e 0xbec17b82ab001e 0x1b409d45c983d6 0x24fe08582fa927b) (w 0x12d44a0c4bb0a79 0xbe402082f69287 0x8ac44d8646928b 0x252647a8322928f)))))) (q (q (q (q (q (w 0x1d5a4a5c109027d 0xae24a6c77f03ee 0x1d4a4a7c181030a 0x8da4a8c109020a) (w 0x1b409f495383f2 0x10a24abc10512ab 0x14124acc331066a 0x22ec0c7495b83f2)) (q (w 0x257625185009177 0x18a24afc9070645 0x258e32389618d46 0x197c2624965876e) (w 0x25a631685b892cf 0x18e22c9c59312cd 0x21dc2f749679166 0x21de48f81308bdf))) (q (q (w 0x23343de8569103d 0x25b6348862a92d7 0x8fa4b7c1b909a9 0xc1c38349718372) (w 0xc1c3e049738f76 0x7dc11f49758e1a 0xcc419b84d692ef 0x25ee26d84c492f3)) (q (w 0xb524bec8890261 0x1de400742d59272 0x253c00749398e6e 0xa5404f494f92b2) (w 0x12d425d853a813f 0x26060fb823a92ff 0x260e11588c70261 0x19e20dec1810379)))) (q (q (q (w 0x141425449858b2a 0x1e324c3c00d0086 0x15724c4c77b0866 0xc92449c5191126) (w 0x1a8c340498b8496 0x26360b481388d03 0x67416d498f817a 0x6ac40e4991832e)) (q (w 0xf841a449938f32 0x265e13282f6932b 0x1a342ae499983c6 0xa4414c82f89337) (w 0x267e2f7822c933b 0x16fc4d0c6990b05 0x15624d1c18f0012 0x151c2ad49a589b2))) (q (q (w 0x26a621f855a934f 0x26ae42a82c50fa9 0x26b611488810645 0x160e2c285830011) (w 0x161615388b50ab9 0xc82101c2150405 0xb1437449af8602 0xb143ba49b18586)) (q (w 0x42423249b38ee2 0x26de02282fe936b 0x26a24dcc2c90ab5 0x6ac26349a98592) (w 0x61c25a84a69377 0x26f62ca85f0894f 0x26fe02080430a0d 0x270601e803f0a0d))))) (q (q (q (q (w 0x147c45cc8b90c51 0x19e42ca86049387 0x1c6a4e2c3250b2b 0xb1440149c7858a) (w 0x11f449949c98f8e 0x154a4e5c4631267 0x244c15249cd8812 0x8ea4e8c321139f)) (q (w 0x8ea4e9c2170436 0x26f433049d583a2 0x26f611d877e8cc3 0x11aa460c8c10451) (w 0x18824ebc333066a 0x200c00746218d32 0x276e4d782f893b3 0x27763c4824b0d85))) (q (q (w 0x27724efc223049a 0x248433a49dd90c6 0x278e16487da93c3 0x197a4f2c3e708d5) (w 0x101c1a449e78d22 0x27ae1ba842293d3 0x1192455c8ab0c51 0x17bc11349ed8756)) (q (w 0x142428287d48bdf 0x27c621c855a93df 0x97e130819704bd 0xa9a130c90d0ce9) (w 0x15624f9c4c50cc2 0x7ec11f49f58a8a 0x27e61ca846a93ef 0x178a460c8c10a39)))) (q (q (q (w 0x74c0de45e3924e 0x27ee15c8927856a 0x1b3636c86cd001d 0x18324fec6770a3d) (w 0x268619d80091342 0x4ea0c8c191001d 0x126429e49ff80ce 0x280e13c82b89403)) (q (w 0x63a502c27905fd 0x12d42524905920a 0x281e1ba835a894b 0x125a4a4c9490925) (w 0x193c33e4a09879e 0x28361f384229417 0x283e240838f08cd 0x1df2508c40b0a75))) (q (q (w 0x157c2b0878713f2 0x284e1a9878493f3 0xc924f5c9eb0851 0x285e1528a159226) (w 0x149c2c5c58b031d 0xf9c4104a19850e 0x286e2b1856910ae 0x2876096891d082d)) (q (w 0x4b450fc8a70925 0x27b64f6846a9443 0xe62511c2790a85 0x289623284630086) (w 0x289e15289250261 0x28a614b85370aa5 0xbe2488c9110641 0x258c2484a2b8212))))))) (q (q (q (q (q (q (w 0x125a516c3c5076a 0x28c620c8a2f926e 0x28ce1ee83d71341 0x6d400781ed0345) (w 0x28de4538496946b 0x39c0964a39825e 0x10fc44f855c9477 0x275411f489f89b6)) (q (w 0x28f628784fe93ab 0x193251fc16d0279 0x9e429e4a0b9416 0x290e1e2851c9483) (w 0x1252522c0fd0275 0x29263238a47878a 0x4d6033816d0269 0x292e24b89630765))) (q (q (w 0xbea48bc9170c75 0x24941524a4d8602 0x18dc44e8492949f 0x227648e81308c6f) (w 0x146251bca370259 0x247c0964a51878a 0x7f4502491f816e 0x29561e0849694a7)) (q (w 0x130252bc1490de1 0x1dca52cc6590942 0xc5c3784a5b8ad2 0xb6415b4a5d88e6) (w 0x185e30b833a94bf 0x3840818a570259 0x29862a7853a94af 0x22b42f64a638946)))) (q (q (q (w 0x136c1e288928bdb 0x14243b882c90f12 0x9e452d48938d9e 0x1dfc29f878d1126) (w 0x108421584090886 0x50409c44438f0a 0x146446f84c09127 0x18ea456c4db078a)) (q (w 0x22b43c4463b8c9e 0xd4c2a7853b0932 0x1dfc3c6877b0a12 0x1df43bc835d0886) (w 0xd7421044438f0a 0x110c23e846294b7 0x110c27d8a608887 0x17d630585f48887))) (q (q (w 0x298628c8a0b0921 0x22e428c4a65878a 0x110a533c3c510ca 0x143c1a4444394c6) (w 0x1e0c3bc844314c7 0x14644f084148887 0x26244f0c3c506a6 0x143c1a483e30ef6)) (q (w 0x1e0c3c4878d09b6 0x110c1ea85090ef2 0x4b2534c77f0f0a 0x1a643064a6b816e) (w 0x1a1a306c33b0ca6 0xcec2a686150c8a 0x29be26d84c094db 0x105a538c1d9056d))))) (q (q (q (q (w 0x1342539c6491236 0x184419d4a75836e 0x1de43c18a628c23 0x29e61ad84ce94ef) (w 0xd2c33d86390829 0x75c28c84d70cf2 0xf1453c84d909d6 0x29dc1f1877b1312)) (q (w 0xf5428487790f06 0x1e2453484a30886 0x133c45b84d68887 0xa7e14f82f88cf3) (w 0x2962221c4430efd 0x28cc2c684dd0c8a 0xe2c1ee80150012 0x21941db84150832))) (q (q (w 0x1a8c33186290c6a 0x124432686470c9e 0x124226ec3c506a6 0x112231ac419126e) (w 0x19362108429017e 0x118a30ac6150675 0x126429d48b7871e 0x240c2e84a598a8a)) (q (w 0x113c43249038676 0x1a44323862b0922 0xf1432e865f0d46 0x27f610789fc8cbb) (w 0x1e1426d865d0981 0x228c3ba4a698f12 0x7f42824a778c8e 0xe4c2b4877314f7)))) (q (q (q (w 0xd242218737001e 0x272a53ec7830ef2 0x29f43be4a7f871e 0x1e0c3bc834914fe) (w 0x29fe107850c94fb 0x146428f843d0876 0x1e043bb867514ee 0x1a3c2ab4a7789b6)) (q (w 0x2a0e4b184949503 0x2a1e02a8a85876a 0x125a544c44f0769 0x18a4432496592ca) (w 0x42c23546298d46 0x2a2e05b82a48d47 0x22ae43288ab1149 0x29a2546c77914b5))) (q (q (w 0x1dfc4c4878506a6 0x1dec3c6853b0932 0x13fc022839694d3 0x153c5344a8f8a02) (w 0x29bc3c44a6994fa 0x2a345344a918f0a 0x15744478320951b 0xc0416881651527)) (q (w 0x101c44c85810d9e 0x1dd426d8a8d0856 0x29a42a787890efe 0xd1c22187790f06) (w 0x29a63c2878d14fa 0xf14378815f1495 0x1dd41c1811d06a6 0x103423184650b02)))))) (q (q (q (q (q (w 0x1e14221878908fa 0x1df43bd877f1312 0x29f42a78a7d14d2 0x10364b6865e823b) (w 0x197e3c48a9110ca 0x12643bf838306a6 0x1024203853b08c6 0x29f43c2877b023a)) (q (w 0x476534877d0f1a 0x101c2318395001d 0x1df408e873714b6 0x4763bc8a7d14d2) (w 0x24e239bc35310c9 0x257425184ff008a 0x105208ec443023a 0xd2c1db496d9246))) (q (q (w 0x29f6161832494d3 0xe5a546c539151d 0x2a5628282ff0086 0x1292253c337094d) (w 0x61413f44a5830e 0x6ee0c081ba84ff 0xfa20e0c1810381 0x12ec2a943e9866a)) (q (w 0x12a60c384a88aa7 0x9f21adc33106b5 0xcd41f6427d830a 0x7fe0c181fe87db) (w 0xe5a100c1830401 0xcd41f543978666 0x6fe0c081be87d7 0x9ea1aec33106b9)))) (q (q (q (w 0x60c1024185830a 0x9ee25c8514840b 0x13aa1ccc3330731 0x12ec4e644eb896e) (w 0x80e0c182028a2b 0x28a24e6c331140d 0x12bc2714a078976 0x1536259854c89c7)) (q (w 0xe321abc32906ad 0x5ec0f4438d8656 0x139625784e483d3 0x9c2273c4af09cd) (w 0x5e40d6427182fa 0xf7e19683de835b 0x6ba0d8c1790361 0x5fc24f41af82f2))) (q (q (w 0x12760bf849c893f 0x27da0bfc17f0941 0x1dbc4ec44a180da 0x27662598a188edf) (w 0x261a4fbc1831469 0xcb45194987830e 0x17260c985c89433 0x222c6c58d0011)) (q (w 0x161c004458f8b1e 0x262c480088b0f 0x63a2c4c5bf031d 0x170c0c745bf8b82) (w 0x170e2e2818e8b83 0xcea0c7c5c7031d 0x184c19d45c58c1e 0x171e34e856a8677))))) (q (q (q (q (w 0x16ca2b5c69f0ad5 0x1a442d545b38d42 0x167e33d859e8b57 0x168a2d6c64f0b59) (w 0x182c2d745a38c16 0x182e34c86528b5f 0x172a307c6990c31 0x1a642e945cb8d32)) (q (w 0x161e34d85868ba7 0x17122dfc69b0b7d 0x1a2c32a45c58d36 0x186634586688c27) (w 0x1702004c68b0011 0x1a2c30845c18d16 0x193e33986568c23 0xcea2e1c6730b85))) (q (q (w 0x19142d2433b8ce6 0x1876322861c8b4b 0x1632312c6450c49 0x191430a458d8c8a) (w 0x16762fe859c8c2b 0x17422d3c5fd0b4d 0x17f42ec45d18bfa 0x17ae2fe85ea8bb3)) (q (w 0x3a2c7c5fd0b1d 0x65400741818302 0x61e0c3800e832b 0x3a0bbc177001d) (w 0x64c00741838306 0x17f63a4800e8327 0x3a322c75b001d 0x1d7c00746538e26)))) (q (q (q (w 0x195e3b5800e8cab 0x3a334c767001d 0x1d8c00746738dde 0x3e355800e8cf7) (w 0x68a005c00b0345 0xcbc24f41a38e96 0x1276197849c893f 0x127a0bfc32f02fd)) (q (w 0x12b424e449f895a 0x5fe256817e893b 0x1292345c7ef0eb9 0x12d425444a5866e) (w 0x1a462018a068953 0x5da0c3c337030d 0xc9c2fe41778e8e 0x19163f686448bfb))) (q (q (w 0x194a0d1c7ef0345 0x1fcc32a46538e3e 0x195e3ff86568cab 0x19ca334c7fb0cd1) (w 0x1fdc33d46738df6 0x3e35b800e8cf7 0x261a34cc17d13b1 0x10bc30a469b8082)) (q (w 0x25b4452469d886e 0x1a8600588d48d3f 0x802355c3070641 0x10408746b78082) (w 0x85c10046ef85f2 0xc8a389c2ff05f2 0x165428e47478c12 0x17a23a5c3230e93)))))))) (q (q (q (q (q (q (q (w 0x69415b45e98b1a 0x1d761c884668eb7 0x28423afc0e914d5 0x100c2a147638802) (w 0x25a409747678a7a 0xbe23f6c3b90ed7 0xd2c33c496d81f6 0xf244c2851c930f)) (q (w 0x281e2c7865a93b3 0x1572508c03d0401 0x24e2514c325111e 0xf5429f4a338016) (w 0x13640d284d4946b 0x27643024a978696 0x1dae3b583b493b3 0x1472500c2651401))) (q (q (w 0x22e41d94a9989e2 0x142427f4a9b8a32 0x2a7e0968714953b 0x109a550c6790f09) (w 0x199c2714aa38142 0x4242334aa58b7e 0xd2c1a98aa0954f 0x10c49c4aa18f06)) (q (w 0x4e2554c46308ca 0x41c49c4aab8142 0x2abe0708466955b 0xe0c2314ab18706) (w 0x165428f4ab387aa 0x1e0c5194ab5864a 0x2ade0af89489467 0x257455cc1fd1271)))) (q (q (q (w 0x641ab4abb8886 0xf141da8865157b 0x13640d284d0957f 0x138e0e784e29583) (w 0x2b0e24384890691 0x2af2562c6090c61 0x17141da83b30c36 0x2b260b28320958f)) (q (w 0x2af61da8abd0765 0x2192565c4a309fd 0x2a3c1c18341130e 0x15324c3c4a309fe) (w 0x14ea566c55d0516 0x155a567c54f07c6 0x154429e4acd959a 0xe8c1cf83b295a3))) (q (q (w 0xbc00a858e95a7 0x18cc56ac3b70766 0x105420c808b07be 0x2b5e1d683988117) (w 0x40456cc39508cd 0x155c271855a95b7 0x2b760af877489c7 0x11ee308864308f5)) (q (w 0x118c308c3951271 0xecc017838c8c87 0x2f454f4adf876e 0xe9c53f4a9f8142) (w 0x29fe26d85190a3e 0x19aa554c3e71551 0x1ec356466b8b22 0xf1c0a08037007a))))) (q (q (q (q (w 0xdcc24884931272 0x246c221864906f2 0x117420a8acb0a0e 0x2b861a584a307aa) (w 0x2b8e19088f50925 0xd6444b837d0841 0xa42c14ae5823a 0x2ba61ac893295cf)) (q (w 0x2832575c10113c9 0x42c4fc4aed817e 0x27e649c85630ee6 0x50438a81090271) (w 0x105c24b88a30142 0x1a3434a892111e6 0x2bc60858ad895df 0x2bc4579c5730a09))) (q (q (w 0x2bde0fe8af5872a 0x1dcc2af87871272 0x189a57cc78b0ac6 0xa5c2a94afb95aa) (w 0x2bfe04f80da95fb 0x119c02883830769 0x2dc38a8109027e 0x295c38a4b018142)) (q (w 0x105c1ea84650212 0x16f44b089211602 0x225a52bc6510c8e 0x105428c834b09b2) (w 0x191c3258921130a 0x24e45568ad89603 0x14243088aca955b 0x2ab438a88a31602)))) (q (q (q (w 0xf543c489890ef6 0x24e2308c7750c86 0xf14308464395e2 0x1342308caf90f12) (w 0x14ea556c4d706ee 0x2c162518b038ade 0x142426c8a650f11 0x11745708acb112e)) (q (w 0x1dec308846d160a 0x24e2308caf91312 0x1dcc2328a658216 0x2b8630887870ace) (w 0x24e408589b708cd 0xe6c1cc49b784f2 0x1ab423d846700ce 0x59c1fc81090276))) (q (q (w 0x137c38a814102be 0x156c45184970922 0x1dc44d98a570aba 0x1dd41e28aef136e) (w 0x1e343bb87810f12 0x1dcc22589890ef6 0xf5430887870ace 0x29aa4dbcaf915c2)) (q (w 0x42438a8149143e 0x1141cc4a1f81c2 0x1dc450f846b05f6 0x15bc2bb853f04f2) (w 0x1dcc57c89890ef6 0x1bc4240846d0ace 0x18443c389b7090a 0x295e2bb82f8943f)))))) (q (q (q (q (q (w 0x29cc2494ae184f2 0x26cc4ee832494e7 0x4e40a0816d0eea 0x2ac05b86cf0e2a) (w 0x182449084170142 0xf1424886510c8e 0x117c57087710f12 0x26dc2368a1f07aa)) (q (w 0x18443c385670ee6 0x2be44c4877b0f1a 0x197c52c88aa8c23 0x1e1423183830f12) (w 0x2be4308878506a6 0x22ae3c6877b1312 0x22c20a83f31149 0x19244b08921111a))) (q (q (w 0xd4c1e284910c8e 0x26de08182f89367 0x1e2250fc307156d 0x22ac52cc46d1366) (w 0x2be429086110f0a 0x1e343bd89890896 0x1e22455c7770e6a 0x2ade23383830e6e)) (q (w 0x2b4c32c862515bd 0x2a441e289b302fe 0x112c39a87770f12 0x18e4459862d0a42) (w 0x1e141a983d5082a 0x18e43168ab68c4b 0x18942b3877314ca 0x1e141a983d5082a)))) (q (q (q (w 0x26244558af90f1a 0x1e1452c877b0c22 0x112c57c85210c22 0x1dec3c687350eee) (w 0x15b454746119312 0xd043bc84a30a76 0x1a3c5664625823a 0x158422683d70922)) (q (w 0x160452e849087af 0x246c2a285090c92 0xf5c20a869f13c2 0x13040bf860b0d06) (w 0x1e141a984db0cba 0x1dcc3c483c50c4a 0x1e1c2b0878b0ad2 0x12421ebc77d0aca))) (q (q (w 0x18b432483b3089e 0x189620a86391236 0x128c550834307d1 0x15943c385610f16) (w 0xf543c483c50c4a 0x18443be878d07ae 0x1894509877b1312 0xf5c1ea8789078a)) (q (w 0x1df44c4877b0f1a 0x15e429d43d78c22 0x1cda32ec4a3130e 0x19743c284dd070a) (w 0xf14248864712c2 0x1e043c187790f12 0x26243bd87350eee 0x15943c385610f16))))) (q (q (q (q (w 0xf5c23686110efa 0x2b2c1d58a8e89bb 0x1424580465d8946 0x18941a987850cba) (w 0xf543c483c50922 0x26243bd877909ba 0x15943c385610f16 0xf5c23686110efa)) (q (w 0x158c321877287af 0x13763c5855f0f0e 0xbec308c29304f9 0x1372321c2ff0c4b) (w 0x2b3226ec3d71552 0x19c4344885f0672 0x83c0e5828b0b22 0x223428f88a50aba))) (q (q (w 0x29843258649130a 0x4b20e5c4db0922 0x39c0a4820f91fa 0x1b3c05080bd0e2a) (w 0x72c215843f0846 0x1e143788789078a 0x1e1c1f38b05090a 0x1e042b185670f16)) (q (w 0xa92338c46d0e6a 0x2ae4282469f8a4e 0x1e2c2af87870ae6 0x1dcc3c589f908ba) (w 0x1e341eb84dd0ce2 0x1dc416482a49157 0x14fa4c3c26504f2 0x19442fa89870ade)))) (q (q (q (w 0x111405084910d9e 0x11b421084290856 0x13bc32f4987878a 0x1e040e58a6109e2) (w 0x1e1426d83c50e6a 0x13bc3c349898f12 0xe0c1ca865f1536 0x136c49c810b13ca)) (q (w 0x261c1a583590f0a 0xf9c3c483c51266 0x137433887731156 0xf5c3c687830ef2) (w 0x1a1c4468acc89bb 0x11bc53f86150cee 0x19c626d81cb08e2 0x2a6c0bf83850c19))) (q (q (w 0x22ae1e284db115a 0x141424c83830cbd 0x7f44558509151e 0x10ec21089390696) (w 0x1e241e286710856 0x2b941a0835f0f0a 0x1ddc3c08779023a 0x1e2c3c3877d0e6a)) (q (w 0x24e41c98a7a8cbf 0x217c4f389fc8727 0xe4c1a449879522 0xf8c3c187790886) (w 0x1e1c3c683d70cbe 0x1dcc2b0878b0aca 0xe4e26e877d0ad2 0x110e2a882770a79))))))) (q (q (q (q (q (q (w 0x2a3c27485111466 0x1de42518359112e 0x123454f49b38682 0xc5c092448d88a6) (w 0x1bc435680ff0096 0x12540a08add02a6 0x19f42de88f3091a 0x1dcc28485190cfe)) (q (w 0x123605e87150ad2 0x1234356ca8d1529 0x1de4213893903fa 0x15943c385690ee6) (w 0x10ac3be85610f16 0x1ab2246c43f0d9e 0x22ac49c850903fa 0x19c421d848d0696))) (q (q (w 0xd7c4d9878509b6 0x1e241e283930682 0x1ddc3c087790cbe 0x1dcc1eb878d0e6a) (w 0x1e1c2b0878b0ad2 0xe4e26e877d0aca 0x3a40a485b5153d 0x1b3c05e871514ee)) (q (w 0x10ac21f86f1084e 0xd240e5839b0912 0x47455d83e30f0a 0x1cd43c087830ef2) (w 0x11b43c587870f1a 0x3fc17d41cb8f12 0x24e432fc1fd091b 0xd041a1848b062e)))) (q (q (q (w 0x1e1c3be81cb0ce3 0x19bc0bf89868397 0xe6c45586150cb2 0xd2426d843d0876) (w 0x2aec1f187851312 0x1e043c18779023a 0x15a43b9878d0eee 0x15843c585650f0e)) (q (w 0x197a08ec789078a 0x19c408e43e3862e 0x1e241e281cb0696 0x15943c385690ee6) (w 0xf5c26e877d0ac2 0x133a08ec39308da 0x28920e5c4d90696 0x9e4159439387d6))) (q (q (w 0x47608e877e87af 0x11fe241847f0691 0x120e56f86211275 0x4ea26ec8b90a39) (w 0x6ec268467180a2 0xadc148827e8d5b 0xaec19246cf8572 0x109c0288a688e6b)) (q (w 0x15fc17d4773827e 0x1e0e1c78a3c8f03 0xbda3c2c5cd035d 0x2a4518478784fa) (w 0x136426748ab829e 0x24e61c18a9c9173 0x3724c3c34b10c9 0x11b455749898046))))) (q (q (q (q (w 0x27e613c82f89367 0x1622306c60d02fd 0x7fa4fec17f0c16 0x11fc2334a138432) (w 0x28f634885809467 0x124a52cc9210829 0xd0c245468f8d1e 0x94412a859094bb)) (q (w 0x29de05b813094cb 0x29ee20b84570259 0x294a546c3ab13d1 0x22143284a8f8216) (w 0xd041a38446910b 0x2a461498184888f 0x1a1a54ac5450a7d 0x282c24b4a9b8c2a))) (q (q (w 0x125a54fc519153b 0x2a0424b4aa18866 0x2aa6505851e9503 0x105a557c3cf1412) (w 0x235417c43db87b6 0x2ae60538a26956f 0x147a55dc0bb0279 0x2b764c28ad3878a)) (q (w 0x19e2027c3af009d 0x13bc0bf4ae18946 0x3e439d4ae58a46 0xf143d24aef8276) (w 0x1e3c2b4879895f3 0x2c1608281071603 0x157c3cb83e70f4d 0x125c3238921082e)))) (q (q (q (w 0x4fc3d180a115f2 0x119c1ea803f072a 0x2c1e582846d08ca 0x114584c57705f5) (w 0xf9c4f284651617 0x1194585846a961b 0x2c343cb841707aa 0x157c2b387a70f1e)) (q (w 0x15dc0fe82fa9617 0xf9c3d385630f1e 0x119c1ea84170f2e 0x2c2c3d1839508d6) (w 0x2484582813f0142 0x2c2e58384930c8e 0xb8c18082fb0f1d 0x1abc12582290646))) (q (q (w 0x14403388f1007a 0x194430485991616 0x1cec5828b070926 0x11cc18b86f2960f) (w 0x1dc4478823a9617 0x1e8a586c241049a 0x2c2c4a44b0f8aca 0x7f458682fb0602)) (q (w 0x15942b487a30f1e 0x2c1458387990f4a 0x221424b4b078e76 0x2be424b4b0b85a2) (w 0x2c16582873a961b 0x2bbc588c0670e75 0x55435786f30e2e 0x2bbe0a0816702be)))))) (q (q (q (q (q (w 0x2bbc2078935160d 0x2c5612787a49627 0x2c4e3c88b130f35 0x1b4258bc2d10f51) (w 0x10fc3b98b19817a 0x234c58389610856 0x1e5c57787a90f4a 0xf1c58a803b1626)) (q (w 0x1cec03386af0f36 0x7e417f4aef8f22 0x23c657788f09627 0x1ea449a843f1631) (w 0x2c56251850695df 0x2c1a58cc1fd05fd 0x4ec0a0813f15de 0x1e6c3c888f1160a))) (q (q (w 0x10fc1688ae291e3 0x2c16440822895df 0x2c1e07680f10b1d 0x2c6e12182470b11) (w 0xc8258ec473143d 0x63a165c3030596 0x11aa58fc243048e 0xa4c17f4b218212)) (q (w 0x1cea592c2fb1647 0xbea593c79f0016 0xffc29d4b298206 0xc5c17d43ff8812) (w 0x4ae0958a309657 0x141a596c1f905f5 0x128c1ff4b2f894e 0x24de49b88a287ff)))) (q (q (q (w 0x80e11e8203047d 0x134243bc0a910ed 0x23c438b4b31836a 0x2cd623684929667) (w 0xe5a4cdc9211335 0x2cde2838501075a 0x2b324b1c9630769 0x136c5144a9b9536)) (q (w 0x22bc2624a29849a 0x6d411b48af8aba 0x2ce6074812e959b 0x1a1e14386870a99) (w 0xefc1d983a10a31 0x21b433a86630c5e 0x2cee49984648743 0x161259ec8df0985))) (q (q (w 0x133c26b84d9034a 0x178e2f1822a967f 0x61248ac9150649 0x2d062a1853b052e) (w 0x2d0e11f80410405 0x10a4211837506b9 0x2d1e1f38542968b 0xf9c29d82970a85)) (q (w 0x2d2610489a2852f 0xf9c14b81850a85 0x2d2e0fb8642852f 0x8fa5a6c1b9056d) (w 0x24525a7c1830302 0x75c0dd49158586 0x1b725a8c4cf09ae 0x41c3ab4b5382ca))))) (q (q (q (q (w 0x141c50984fe96ab 0x2d5e1be84d49427 0xad25acc3590691 0x6f40cc81d304fe) (w 0x93c3584b5b8d9e 0x2d7e2e9858896bb 0x29f2136c26d0545 0x22041134a7d849a)) (q (w 0x17fc48682a29103 0xf4584846696c3 0xd642134b09807e 0x3f4242846696c7) (w 0xfac200846696cb 0x23541594b678d46 0x2dae20083ea96d3 0x2cea5b6c1ab1055))) (q (q (w 0x4fa5b7c34907ca 0x15144884b7180a2 0x14041d6850696e7 0x15c03286a896eb) (w 0x2de61a983b696ef 0x2a7a5bdc3c90a3d 0x2db43cd4a9f878a 0x2df61e486bc96db)) (q (w 0x258e1e28963092d 0x1aca5bfc0b7082d 0x2e063e6871b02a6 0x1efc39780e70e15) (w 0x2e16053897c9707 0x50404088d11701 0x2e2605b8a26970f 0x18aa5c5c3c50769)))) (q (q (q (w 0xd4c39b85938b26 0x2e3e032871a971b 0xe0c28484dd10c9 0x13761e285070a02) (w 0x21b420a85290981 0x195a294c3531242 0x1cfa5c8c8430016 0xbfa5c9c7b90016)) (q (w 0xec0374b958212 0x8dc01d8180972f 0x41417d4b998476 0x2e765cc82fa9737) (w 0x1caa5cfc21b0b91 0x10041f64ba186a6 0x2c3294ba388be 0xc542e44ba58e52))) (q (q (w 0x2e9e0fb87428b93 0x2ea63e8800b0e85 0x1d0a5d5c06d0329 0x1a3c2ad4bad80da) (w 0x2ec60828742975f 0x74c14882ab05b5 0xb6e556835a8557 0x1f225d9c4a309ad)) (q (w 0x13425dac7d306a6 0xa6417b4bb78946 0x7640e982369773 0x2ef643684c29777) (w 0xfa25dfc3150f0d 0x27b41cc4bc18802 0xd4c52c439988d6 0x2f1628885009787))))))))) (q (q (q (q (q (q (q (q (w 0x274c17d4bc783de 0xa445dc4bc983d6 0x7640e982349773 0x1ed40828756846b) (w 0x2f3602081829797 0x125a5e7c0bb12b2 0x10fc3644bd1878a 0x10fc36e4bd38e1e)) (q (w 0x25841da4bd5904a 0x1ac036800e97af 0x2f6e4eb818297b3 0x253a5eec1f70212) (w 0xbea5efc0c100ce 0xf417d4be18212 0xbfa5f1c1050276 0xd4c5184be584fa))) (q (q (w 0xf6e31b83da97cf 0x279231bcbe3156d 0xc4417b4be9807e 0x2fb626c84d097d7) (w 0x141a59bc1f9166d 0x117c5e04bef83f2 0x2fc60fb81829783 0x1a40c04bf38e3e)) (q (w 0x1c7c5f9823b046e 0x2fd65b0831e97e7 0x2fde280804509fd 0x4e1b780130041) (w 0x861e8834107a5 0x9341b7c4db0a35 0x105449683b287a3 0x24b618b8b2887a7)))) (q (q (q (w 0x2ca639885610e45 0x1192086c0430219 0xdd444b4bf98206 0x1143294bfb86fa) (w 0x2ffe1ca865297fb 0x23e41154c0187d2 0x30042b6853a9807 0x2ff4280834306b2)) (q (w 0x2b3c1ad4c018946 0x2ff45ba8c010692 0x2ff625187290e3e 0x1c7c53184a3159d) (w 0xd6c5fe8acb0e52 0x2ddc120807c94c7 0x1cba600c22d044e 0x1aa45bb83b70792))) (q (q (w 0x9d45684b7780fa 0x7445d286ad180b 0x30042f0862f16ee 0x27040fd80370e2a) (w 0x78c56582190696 0xddc1b98bfd0a0e 0x298c55681a506f2 0xe5a1bcc6530946)) (q (w 0x30145d24715868e 0x75c0fd81f516a2 0xde444b84a309ae 0x88c5a841f58ca6) (w 0x2dde2b4872294c7 0x14f413b871917fe 0x75c2888ba50aa2 0x141c1bc889709ae))))) (q (q (q (q (w 0x7d625181f50a02 0xde63e184390da5 0x2ff621984390dbd 0x2ff437484351065) (w 0x201c21f86da97fb 0x300621f86ca97ff 0x21b4603c3530989 0x302e08381809813)) (q (w 0x2ffe5fe8bff1029 0x296a606c94f11dd 0x8da607c42106ee 0x9fc1594c11807a) (w 0x238e0fd88e284ff 0x1cc2608cc110479 0x75c11e41f583ea 0x41460641d783ba))) (q (q (w 0x2602609c0c111ae 0x7dc46a4c1580da 0x306617c82fb182f 0x4ec09c8067121d) (w 0x1aa40b38724921f 0x19409848d191a2 0x3076032812e9837 0x23de183815f11ed)) (q (w 0x602254c3370951 0xe40274c1f866a 0x308606088ee809f 0x2a32468c8d11701) (w 0x7240094a8d8666 0x72629386868027 0x2892343c4b50d35 0x10d4455469b9216)))) (q (q (q (w 0x28960948b869157 0xe5a1c9c90b0725 0x2e0627f8501008a 0x2bba350c1a30d41) (w 0x11b42324aef82ca 0x308e1ad8896970f 0x1d0a612c01f0359 0x7b40c94c27801a)) (q (w 0x7b661382751752 0x136c2ae8c090d19 0x309e0ac86f69813 0x13aa614c0411731) (w 0x2e2a615c4d1155a 0xf145f34c2d8706 0x21b41a9897a985f 0x2dbc499875c9863))) (q (q (w 0x14e4253475d801a 0x30d605d81389867 0x140427f804503fd 0x30e62e681ac986f) (w 0x1352272c66b09c9 0xd4450c466b8696 0x28660c08b6886a3 0x30ee42684db10b5)) (q (w 0x30f642484db10a9 0x1dba010c0210701 0x135a61fc8470016 0x14e423542db85b6) (w 0x1a3c2ae4c418952 0x310e20184228d1f 0x61a622c0bf0569 0x1a82623c4b50016)))))) (q (q (q (q (q (w 0x170c2fd4c4984e6 0x312e26d85588bf7 0x14ea626c1f91739 0x38c2c74c4f87ce) (w 0x40c2334c5181ca 0x31561ca86a298a7 0x312262bc971094d 0xdd44f44c5984b6)) (q (w 0x27a6211842912b2 0x2f4262dc03b12e1 0xec4e94c5d91e6 0x19b262fc2f705fe) (w 0x16fc61c4c619382 0x318e0ee8c2a9873 0x2e1a632c1b90565 0x6dc6244b8787aa))) (q (q (w 0xb6a633c2b5056e 0xd4c0454c69836e 0x10e405585848117 0x3045a64c6b8592) (w 0x2ee45dd8c4698db 0x25e40ef8b6898df 0xbe2638c1b709a2 0xa7c5204c738622)) (q (w 0x10402289e4853f 0x20ec005867a98eb 0x21e643c822a98ef 0x20c263cc0e70dfd) (w 0x31e263dc55f0926 0x157c3de4c7981ea 0x29c36d4c7d8ac6 0x6ac4f94c7f816e)))) (q (q (q (w 0x3206050842293e7 0x19cc3ab84730ea5 0x321600587569907 0x3ae07580f50dd5) (w 0x31fc36880a90f2d 0x6ac05386e098ff 0x32164148c84990f 0x322641b800b0ca9)) (q (w 0x23e611488f90769 0x322e3d481ab109d 0xf9c4f689e908c9 0xfc41d189a0991b) (w 0x125c00f8361011e 0x10cc20c84170926 0x1eb43db873d0f62 0xddc1be885c991f))) (q (q (w 0xdcc1bd885c86fb 0x21742648c0e86e7 0xdf41a48a8d0ec6 0x11944f689d713ca) (w 0x194454437b87ce 0x1941dc437d948e 0x1d8e05b82a68993 0x1d5a546c1a516d1)) (q (w 0x20b42b48817072a 0x15b42b788bf0ace 0x15a440b8567105a 0x235245fc5631062) (w 0x205c1f3853f0fce 0x22fc2b188310ad2 0x14142b98462917f 0x303e1f38c75072a))))) (q (q (q (q (w 0x205c2b18831117e 0x22fe2b3882d0ad2 0x11ac2b980410a09 0x1d5c648c39508c6) (w 0x159c4168569102e 0x14142b984669927 0x32561ca803d0076 0x51c05081390e49)) (q (w 0x18ec191841b0282 0x93433286630c12 0x1264183811d0982 0x141427f870103f6) (w 0x1f342b9845f090a 0x324c1ea882f10f6 0x15a440b8353072a 0x1d5c25e8567105a))) (q (q (w 0x26f222fc8bf100e 0x19d419183d10482 0x1304332886d0c12 0x12642848147060e) (w 0x141c28287250e02 0x119c02081070202 0xe5464a835308be 0x21ec45f88070eae)) (q (w 0x205c41687cd105e 0x12f42b485671066 0x141c61982fe88bf 0x22fe351810b03fa) (w 0x6ac12685ef0545 0x16ec13281e3129a 0x20bc29e82fb0f36 0x15bc2bb8a410f9a)))) (q (q (q (w 0x20b4252855f1062 0x12f40858467117e 0xf422f7c45f0f6a 0x1dfa4a6c24d138a) (w 0x1c940a3894d13aa 0xec38085bb190a 0x197c4618277020a 0x15d428882f705f6)) (q (w 0x1f3441785050a12 0x20cc416883103fa 0x17bc40b85650ac2 0x32122f7c45f0f6a) (w 0x8ec11f8bc903a2 0x26f617f82fb0526 0x1e6c2dd81ab17e9 0x2fdc41649c58f9a))) (q (q (w 0x2fd641884a70abe 0x9e4417824d1389 0x1dfc2ba87cd17ea 0xbfc1808265137a) (w 0x10c01f804505f6 0x117c3da84bd0bde 0x156429184c288bf 0x1dfe44689e70bdf)) (q (w 0x236426185451401 0x223447d89e70ab2 0x27160f98bc4937b 0x130a22fc45f0ead) (w 0x19439246618cc2 0x17fc2da8c1c9403 0x2fd61268322978b 0xc82619c38f0a09))))))) (q (q (q (q (q (q (w 0xaa2649c2c3029a 0x1944c1426b84d6 0x17ae2f58688992f 0x32664ef88630fad) (w 0x14fa12ec1d904b9 0x273c53e4c9b84f2 0x2ffc58549cf8586 0x2c2e36d8807102a)) (q (w 0x327640883d10f91 0x303264fc4db14a1 0x328605d813d00ce 0xc7a564c2d11591) (w 0x1832447c55d111e 0x156428f85230796 0x180c302888d130a 0x183621e843b063e))) (q (q (w 0x7e40bf85630f61 0x142430a85010cb2 0x261428f851b0796 0x126440487dd0c0a) (w 0x3e44774ca3901e 0x1c8437e88ed194b 0x5040aa815f11db 0xb146518ca78646)) (q (w 0x10ec21e8bff0c1a 0x136c40388090fba 0x1812654c811102a 0x204456ec4db15ba) (w 0x329c655c807102a 0x329e16282d10db6 0x204426d8ca9111e 0x4ea654c807102a)))) (q (q (q (w 0x1ae437e806b194a 0x5540b3815f0e42 0x7e44964ca58282 0x158c18289fc995b) (w 0xbec02188ee93fb 0x1ec40fc8507195f 0xc9416782cd13fa 0x10ec21e8ca3194a)) (q (w 0x203c24c874d1012 0x136c6548301100e 0x3162651c811102a 0x14045ce82f70a22) (w 0xb344fe87b103f2 0xc9435c82cf125e 0x328c6558ca5155e 0x20244038ca90602))) (q (q (w 0x12643ef874d1016 0x205440884db101e 0x1c8465086b898b3 0x18da650c15502ce) (w 0x18344474ca381f6 0x223e0a08ca08c1b 0x1f744038ca70c19 0x205440884db1012)) (q (w 0x238647085589943 0xb40448015140d 0x8ac46c82a702fe 0x16642fa877f044e) (w 0x2b4c0d5867f0cee 0x59436d888f0f2e 0x1f744038cab064a 0x205440884db0e9a))))) (q (q (q (q (w 0x23ba00acc590ef6 0x2bc4477408997ee 0x29044098561100a 0x1ec404485730ada) (w 0x24bc16689fd0eff 0x20246508015059e 0x203c40a84990e9a 0xf2c53f8494802b)) (q (w 0x10ec21e861713fb 0x19644fe8614940f 0x10ec21e852302fe 0x2614479855d0ab2) (w 0x180c3028607111a 0x2e724fec4db0642 0x2b4e0fc85010aea 0x1644166830313f9))) (q (q (w 0x1ec42b1817f0cb6 0x1dec4038ca515a6 0x904126825104aa 0x1d3440487dd002a) (w 0x203c40a84990fbe 0x157200ac7c91022 0x1a224fec325091e 0x32862a68c5994ca)) (q (w 0x15742ac843b051a 0x328c37e4ca78642 0x5040aa815f0e42 0x1f7c18f83250602) (w 0x15c44a28c1e9953 0xf5c52082791446 0x32a2655c2bb125e 0x329a658c51b0b2a)))) (q (q (q (w 0x19fc33b8609111a 0x1dec6528cb394a2 0x1ec46558cb1049a 0x201c3e4856709de) (w 0x12643a6880909b6 0x5424d8813102a 0x1bf407d890e802b 0x5540af87210937)) (q (w 0x2b2419086db0282 0x5600a8810921f 0x32d617c810907d1 0x1372016c02d03d1) (w 0x1b6a26ec22703c6 0x141a447c165111e 0xb41154cb7872a 0x10f452a402d844e))) (q (q (w 0x32e62848bf694ab 0x1b6c390849b0d71 0x5940aa816702be 0x3044638449b8282) (w 0x23ba638c1b91856 0x318a65dc1b91822 0x318e63888e70372 0x89c11480170361)) (q (w 0x30ac0ee8cba98e3 0x203424c88e70372 0x81c3a74cbb802a 0x9941338ad10b22) (w 0x13440d281b511b2 0x183440984d909c2 0x1d3440487dd0ac6 0x2054408880d0932)))))) (q (q (q (q (q (w 0x5424e865b0f2e 0x24bc19285ff121a 0x81e4038ca51976 0x69421d826d0a99) (w 0x1384615855d0ab2 0xc1418185910386 0x180c486888d040e 0x1d3440483250bfe)) (q (w 0x2054408880d0932 0x24bc3cb8807194a 0x193c342865b1976 0x6ba103c015093a) (w 0x2364152826d8036 0x99c19085ff121a 0x81c12a8a650606 0x202424e865b0ba2))) (q (q (w 0x205440880150e9a 0x1e5c4038ca50446 0x1ec42b38cbb125e 0x6941a584dc840f) (w 0x203424c84d1099e 0x99e4088807002a 0x164226ec20b10bd 0xb141678c7103ca)) (q (w 0x99c26c860d059a 0x1d3440487dd1136 0x9343d88815100e 0x203c40882070ef6) (w 0x5424e865b0ba2 0x23b647686da8c9f 0x5040aa815f058a 0x17fc191831f1592)))) (q (q (q (w 0x93440a88070c9e 0x193e40882070ef6 0x17fc33a89fd0a3d 0x89c2ee889b111a) (w 0x138461581a505c6 0xc0c2c881c3059e 0x127432d864f060a 0x203424c874d1012)) (q (w 0x1ec440a8807002a 0x2044103877b049a 0x32ba103c7b10ace 0x7e428385010aea) (w 0x1364133464f8932 0x201c40487dd0c1a 0x193c3bd889b102a 0x99e4088207101e))) (q (q (w 0x16440d281c31855 0x1342306c5d9005a 0x18340d2828d134a 0x89a2ecc5d9005a) (w 0x8441048cb11582 0x180c44682670bb2 0x12643a68809064a 0x126c16f8815101a)) (q (w 0x5424e865b100e 0x81c407864f0ef6 0x2352133c89b1022 0x15d428382f7072a) (w 0x158404481e3100a 0xb14167881318e2 0x1f7c44d82671956 0x196c2e888150932))))) (q (q (q (q (w 0x193c3bd8015093a 0x234a133c207101e 0x2044133849d878a 0x201c103849b102a) (w 0x934569877a84cf 0x1f7c40782670482 0x99e10388110932 0x1d3c477826518bd)) (q (w 0x6d44fb88d90bb3 0x110c26c84d1034a 0x17fc4098cb1121a 0x24bc192855f09de) (w 0x1f7c4058c630f2e 0x205400a880d0932 0x99c40382070936 0x2fb4658460d9022))) (q (q (w 0x204c1138cab034a 0x226c2af84ef09ee 0x201c00a880d0932 0x1dec4088267040e) (w 0x126c40a849d0c1a 0x13de4088807040e 0x201c00a84df157d 0x187465988151022)) (q (w 0x13bc27a849f0cb2 0x1d3440489610abe 0x99c403849b102a 0x9343bd8c63125e) (w 0x2034103881109ee 0x134224fc499002a 0x329c22184d913ee 0xc045ce855f1026)))) (q (q (q (w 0x127c2ff868d121e 0x1dec35c8c63125e 0x13dc120824d04ae 0x2024103849b04ce) (w 0x12643ef874d1016 0x20444038015101a 0x5944764015902a 0x81e0a0815502be)) (q (w 0x99e16382bf0b21 0x136446a8cb90a35 0x1c8224fc4d10566 0x77c24f44ef80ca) (w 0x1f2224fc4d11856 0x7dc62f4015802a 0x13de6088b6889eb 0x6e461581dd03be))) (q (q (w 0x10ec23d460d91ce 0x291c24b8307074e 0x1824479834f0646 0x258433f867d10ca) (w 0x15a41e288d30a3e 0x13fc0fc83830f62 0x20243ee85090a02 0x18764038ca509b6)) (q (w 0xa46308305191d 0x1c8447785bf025a 0x6b405080bb0b9a 0x7c0d282b70db6) (w 0xa2415d82d1059e 0xc8c1928a6f0986 0x16f4490886d11e6 0x19fc33a867d0c12)))))))) (q (q (q (q (q (q (q (w 0x1d34404861d0a36 0x136c1508223002a 0x20344038ca5102a 0x2242327c7df0c1a) (w 0x32ac5208ca90a8a 0x159c2af87b11026 0x136c403864f101e 0x1f7c40a860d101a)) (q (w 0x72c28f464f8f92 0x187440683c510ca 0x258428484ff0706 0xc9430289850bfe) (w 0x290c4078807194a 0x32941928605130a 0x176415141cb900e 0x13440d281b513ee))) (q (q (w 0x147c26c84db101a 0x1ec44098443078a 0x26140e585670abe 0xc942ff8605121a) (w 0x20544978807194a 0x1f7c405864f0f2e 0x12fc40641cb8f92 0xf14432849f0a3e)) (q (w 0x78c1c18227034a 0x226c3ef850109fe 0x6dc3a745d992c2 0x14f44068275093e) (w 0x1424288856d193a 0x1f7c2b188130bb2 0x201a24fc815100e 0x290a2ecc77b0bb2)))) (q (q (q (w 0x26142ec861d8a12 0xa8410383230c0a 0x30ac40645d9900e 0x89c0cb81a50356) (w 0x14045fb81e303fe 0x261c26b41ff8ef6 0x6940d5880d0c9f 0x13fc0f18383044e)) (q (w 0x258444d88070a02 0x187630289850c3a 0x17643cb892f063e 0x72c3bd88070f92) (w 0x2ec09687208bb3 0xb4415b86db0142 0x69430488c50576 0xb8c24f82270cfe))) (q (q (w 0x226c2da881505ca 0x127e40382a1040e 0x1dfa32cca43100d 0xd2224fc77b093e) (w 0xf94406877f955a 0x236429d81a50356 0x143c2b688051026 0x7fc2b4856305c2)) (q (w 0x1dec3ef880b0f62 0x187465441ff902a 0x127c3cb892f03fe 0x1f2444d890d0bb2) (w 0x7fe40381cb0ef6 0x22224fc2070939 0x7fc33a86590a12 0x2845014089901e))))) (q (q (q (q (w 0x89c09681a503ff 0x32d407081e30e42 0xf942b882f905ee 0x20145208a2304f2) (w 0x157c2b287b11026 0x176644d85b50ace 0x18762c485cb18e1 0x1dec15082070bb1)) (q (w 0x69432745d9900e 0x290c27884f3044e 0x32a430289850ef6 0x193e40385670f62) (w 0x203426d81ab0985 0x1e5c497864f0cb3 0x226c4b0886d0bb2 0x72c3bd87c9002a))) (q (q (w 0x201a0e5c089102a 0x1ec224fc815093e 0xb1465485d98ace 0x2240e585ff093e) (w 0x2263e48807102a 0xb3416783051871 0x19fc30483250646 0x130c00f83c50a3e)) (q (w 0x128c40684db14de 0x1d3440485631026 0x7e3bd8ca5002a 0x14440ee8c4905ed) (w 0xd2c4ad896f0aea 0xf145c583b70706 0x6e44b8823700a2 0x72e0fc88071016)))) (q (q (q (w 0xc540d28c6f07ad 0x129c26d88c30986 0x1ec40fc81cb101a 0xa844038815003e) (w 0x203c4368961002a 0x136c406401f8ef6 0x72e1e284a30a3e 0x2afa24fc5631026)) (q (w 0x24ec4ad860f0706 0x11e423b84df0a12 0x1bf428f851d092a 0x12f44028cad078a) (w 0x1f7440984a70ac2 0x205424f87b11012 0x261447981cb100e 0x329419286050c0e))) (q (q (w 0x7c4038815125e 0x258404487c90ef6 0x128c32c401f901e 0x19bc26e8c708397) (w 0xe9c30b86150ba2 0x125427084df0876 0x23cc28f851d092e 0x127e3028607130a)) (q (w 0xc040c381fd127d 0x20141e2849f0646 0x158c2b084bd0f62 0x20243ee8813094e) (w 0xa841038815101e 0x2ec277449f900e 0xb8c15d8229056e 0x19fc3048323064a)))))) (q (q (q (q (q (w 0x81c1e28b0b0a3e 0x251226ec8070542 0xb640c3800b062a 0xaec5148bff05ae) (w 0x13743d8827907ae 0x203426d84c3034a 0xa84103849f0946 0x21b444d80151016)) (q (w 0x81e40a8807101e 0x89c00b83570905 0x217c108820b135a 0x185449d866f0c1e) (w 0x125426f843b074e 0x1f7428f851d092e 0x12f44b0889b1012 0x261447983c50936))) (q (q (w 0x1ec465486050c0e 0x204c25385630ac2 0x24bc0e58815100e 0x7c40a82070f2e) (w 0x21b404487c9002a 0x17243a7401f901e 0x72e3ef82d705b2 0xf5c0e583c51615)) (q (w 0x22425284a90372 0x72e40387c90936 0x137c21d890318e1 0x125c28584f309c2) (w 0x2614479851d0a3e 0x61a103c6050c0e 0xc8c180849f928a 0x12f440487dd040e)))) (q (q (q (w 0x201c24d8815094a 0x159c3d882790542 0x1dec1e284ed0952 0x224276889b0396) (w 0x1f2400f85670f62 0x10ec56341cb900e 0x125c28584f109be 0x20243ee851d0a3e)) (q (w 0xf1427684a5097a 0x26144798815100e 0x24bc19286050c0e 0x159c3d8849b0396) (w 0x7c4b087c9100e 0xc1445d401f8112 0xb34167888f0646 0x146c1e589fd125e))) (q (q (w 0x128c40684db0a3e 0x1d3440485631026 0x19d42ff80890f92 0x2054403801f0d1a) (w 0x126c24e41cb901e 0x201c40a81cb0f62 0x17640e5c01f0f92 0xc0413c849e840f)) (q (w 0x126c6548323125e 0x17fc3e48807040e 0x72c27684a9003e 0x1ac09d401f8112) (w 0x29bc61284c28113 0xd3c53741cb89b6 0x172c0d74207802a 0xe9c286434f8b12))))) (q (q (q (q (w 0x12760fd823a8937 0x203c47784dd9382 0x9043e4824d0ef6 0x10ec24d44ef803e) (w 0x15742e88a068a17 0x22344c288f30396 0x180c302860710da 0x72a286c4db0bfe)) (q (w 0x1a342c4886d0b96 0x14341908ca70606 0x136c12a824d04a2 0x19d450384968a1b) (w 0x72c331886d11e6 0xb3453285890b96 0x95412682510a1a 0x146428584948397))) (q (q (w 0x261447982070aba 0x1814303886d111a 0x20243ee85ff0c06 0x158c409420789b6) (w 0x81a286c4a30a17 0x329440a8251078a 0x1f2400f824d0ef6 0x201c277850d101a)) (q (w 0x281c5e845c9901e 0x1a54532898511e6 0xc8465383030d26 0x1d3440487dd0b92) (w 0x7c126877b194a 0x158c40a84db0f92 0x201c277850d101a 0xf140e545c9901e)))) (q (q (q (w 0x20342b185c9058a 0x20243ee84ef0a1a 0x205440780150e9a 0x9343bd8807194a) (w 0x243a00ac7c9003e 0xf14406892f040e 0xc443a781b50366 0x2e7411b8301062a)) (q (w 0x329400a87b103f2 0x9043ef8815100e 0x1ae4126877b04a2 0x203c3e4801f04ae) (w 0x1a44c040158ace 0x543d888ef0397 0x1ae4126877b0482 0x563e4801f04ae))) (q (q (w 0x22fa00fc61f06ad 0x3e44ff4207872a 0x5600a881089df 0xfa2078c0f10b05) (w 0xaa2286c5430ece 0x16d452445c9834a 0x176605985828ba3 0x162230fc3c51145)) (q (w 0x159c40745cb8b96 0x19661e2889e8c9f 0x130c263836509cd 0x3b607680f086cb) (w 0x2362078c0ad0bb1 0x139e0d583d104c2 0x16322ecc6850a99 0x89a337c05f00b2))))))) (q (q (q (q (q (q (w 0x153c3bf41e583ca 0x31fc39046938946 0x1d3646382288d73 0x11023b3c4a305b5) (w 0x1412220c5c50c7e 0x13da31fc215043a 0x77c53a44f78372 0x1dfe2518c048ef7)) (q (w 0x1532349c50f0d25 0x1e5e2ac855d07ee 0x9fa404c509153d 0x28415b480b8366) (w 0xfc31f485f834a 0x22fe16286f2911f 0x1d1a2f4c5e904e1 0x125c17d86510602))) (q (q (w 0x22a645484968e8f 0x2162246c1f70919 0x16c407b48ed948e 0x231c11640f78012) (w 0xcb420d45b18262 0x8f408e48c78652 0x1440d282251207 0x2342f4490f8482)) (q (w 0x94c19245e982fa 0x2dc5278a6a925f 0xc362fd830c927f 0x23aa2fdc44d1439) (w 0xd4c4dd496f80a6 0x36e01180da9303 0xd3421883c11461 0x25be125896e930f)))) (q (q (q (w 0x26961e383c50d85 0xa924fbc0e91441 0x2ac4e845ed8bda 0x96411d49fd8586) (w 0x1941164a0783d6 0x292603287169443 0x293e4d88b170da1 0x278e4d889e30da9)) (q (w 0x1b2a335c1a50cd5 0x29d62078c7f0156 0x2afe0d1800b0305 0x214a560c00b021d) (w 0x195a563c5610aca 0x2b4e2b08ac70cbe 0x63a585cbbd0c8d 0xc8c16782cd0616))) (q (q (w 0x17a258bc24d118a 0x11cc4fb4bbd850e 0x2fb64bf884293ef 0x1b12612c5651059) (w 0x15c4d64c3980ae 0xb143574c5f8496 0xc841258c638d8e 0x13f456b4c718646)) (q (w 0x157c42b44fd808a 0x323e1268a4295af 0x1f5a64ec3950a09 0x15c3594ca5878a) (w 0x32a62af883a994f 0x32ae42d855f10a9 0x32be6478a0b148d 0x282e5238a0b14a1))))) (q (q (q (q (w 0x291a658c24d171d 0x43a554c3c51552 0x23d44624cb38076 0xbfa65dca47196b) (w 0x2c7a65ec6a1157e 0x18c45444b1f8c2a 0x20842b08856997f 0x11e423b86169983)) (q (w 0x1f842b287f49987 0x185c1848590998b 0x163c6614cc78642 0x131643c84c49993) (w 0x21e60d58c0316f1 0xb5234cc0910d31 0x8ac184830b038e 0x17843038323064a))) (q (q (w 0x9fe0db827e85ab 0x300e25984af0aad 0x694665c2bb056d 0x1e62666c22b064a) (w 0x133a667c805016e 0x17ea267c3370662 0x248453d45fb88a6 0x29ee32886470b7a)) (q (w 0x17ee53d85fb0925 0x2b1c40f855f1045 0x3346026812494f7 0x334e40285611025) (w 0x33560058c4918e5 0x334266bc0f50f1d 0xc64091431b8636 0x75415b409b8136)))) (q (q (q (w 0x17ee0aa85fa8633 0x2cd24c4c2d91311 0x3fc3ab4b3591e6 0x267e4cf82a899a3) (w 0xb6a03dc04b00f5 0x291c3d24cd9834a 0x33762af873099b7 0x1a9a66fc4f90769)) (q (w 0x2362670c15f02ce 0x248404549999332 0x6ac6034ce392c2 0xb14219855c980f) (w 0x21442b2882099cb 0x182e3058b1a99cf 0xc3e189830f1749 0x30fa45fc8bf0e1d))) (q (q (w 0x19ca674cb27058a 0x3e409a4ceb8016 0x33be005866899db 0x1d9441e87f91209) (w 0xc6618c80dc920b 0xaa2678c1d501b9 0xd4420c4cf384ca 0x52437b4351882e)) (q (w 0x33de23986f699eb 0x1d0a67cc5630f55 0x85455f4cfb81fe 0x33fe5bc872a99fb) (w 0x34065c9856718ed 0x31f43e0856710a5 0x204c2af880e9a07 0x214462588549a0b)))))) (q (q (q (q (q (w 0x312c3e14d079092 0x2ce2684c7bb0f7e 0x215247ec47311fa 0x1c62685c7c30ace) (w 0x2092686c72d0ace 0x2072687c8550aca 0x344e4248d118aca 0x16644b08cdf0451)) (q (w 0x1c8266fc6510c8e 0x16f44b0812f19fe 0x143267fc6510c8e 0x159c3d14d158d42) (w 0x79c4284d178f1e 0x2bfc6224d198f7e 0x19438c4aff817e 0x2d765ae87be9a37))) (q (q (w 0x23f268ec5630e61 0x2ddc38c4d1f878a 0x78c28488c096ef 0x1b940b287d69183) (w 0x15842b487c09a43 0x5540a786d49a47 0x1ecc2b188229a4b 0x5943654d279a46)) (q (w 0x15a43694d2982aa 0x17ec4104d2b8dba 0x158437345fb9022 0x311c68a4d2d8dba) (w 0x34be00587529a2b 0x212a677c83f19dd 0x19468f4d3186a6 0x337666e872c9a3f)))) (q (q (q (w 0x1f0a697c81b1a5d 0x159423d4d33887e 0x34de4d284969a6b 0x1b4a69cc4db0fa5) (w 0xf144414d339a66 0x1aea69dc493092a 0x93c1154d3d80ae 0x34fe41086bb1a7a)) (q (w 0x1efa6a0c0fb05f5 0x21da6a1c8510ace 0x21226a2c06506a6 0xd4c6a3c7bb0ace) (w 0x4b44538d3a9a93 0x11ac23180e108da 0x34bc2b48b92914f 0x353626684289a97))) (q (q (w 0x258a6a7c3c510ad 0x66413f496380ca 0x22a61e288a884ff 0xf1c5eb4d5180ca) (w 0x7f42834bd78c8e 0x193e32787b09aa7 0x355600581a30301 0x355e38389f71039)) (q (w 0x21644128d1f0e1d 0x286e50d87be9a3f 0x145628a8c430aa5 0x191a621c3c50e5d) (w 0x14a61e284970a52 0x147a6acc0e90f65 0x356e26d83cf049e 0x2aba6aec4170029))))) (q (q (q (q (w 0x15844104aaf849e 0x6dc0ee84d09abf 0x239647282289ac3 0x4ea675c70519d5) (w 0x32326b1c067020e 0x25fe1f3810712fe 0xdea64cc2231931 0xa8453a437b896e)) (q (w 0x304e2078c1294eb 0xa7a277c16b09dd 0x12bc272429f84e6 0x126e258849a89cb) (w 0x348a349c4bb0d25 0x5444b74ad395a6 0x28ce4eb8a3292df 0x14ea54dcc031535))) (q (q (w 0x5244fb4d238946 0x23f60a488fc93ef 0x2d9a6b2c3c70769 0x11cc3534d67807e) (w 0x86455f4d698d76 0x35b626d8aae9ad7 0x1ac222fc45f1055 0x158c3694d6f8ac6)) (q (w 0x1b4a6b9c6e71ae3 0x1aea6bac6e30ace 0x14ea6bbc6b10ad2 0x93c3604d79866a) (w 0x1d5a0f3c1e71a32 0xde43d84d7b89de 0x35fe0e88d549afb 0x1f726c0c3c916f1)))) (q (q (q (w 0x10e437148c7918e 0x6cc4a94d83901e 0x36160dc8c2a92a7 0x1ec63d884330f69) (w 0x361e0dc897909ed 0x1a3e3e1868f0f69 0xcfe198833f0c99 0x1c02326c34b1545)) (q (w 0x6644054aa397a6 0x36261f384629017 0x362e3dd85691039 0x1d3c61f84331909) (w 0x347668e8718990b 0x2e4e5c985631721 0x36363da85631061 0x20ba6c7c5630f7d))) (q (q (w 0x364642c88110866 0x216c6c9c5630f85 0x10cc28587b09b2b 0x1ed2285cd8d1b2a) (w 0x30bc4164d97985e 0x1f0a617cd970ace 0x159c6c14d978f62 0x20b26becd7d1a16)) (q (w 0x366e3da8d998ace 0x1ed26cec34b14dd 0xcd419f4d9f8ace 0xe54453433f867a) (w 0xe544f248a787ce 0x238e28488e29b43 0x31d411d8b9917d1 0x3696034849c9b47)))))))))) (q (q (q (w 0x1b346d3c2d11451 0x36a632a87430cd2 0x36ae6928d290e35 0x1aca6d6c1d50379) (w 0x32c4116416382c6 0x34e42ae4cb1844e 0x1924304888d118a 0x2f626d7c4970ca2)) (q (w 0x1b326d8cbad02ce 0x4145d88db382ca 0x36ac0a08db10276 0x1eac0b286d29b6b) (w 0x9e44938a029b6f 0x36e61688658924f 0x4f262ecc5d0c0d 0x36ee0a080bb1b62))) (q (q (w 0x36f61808c5d0645 0x1c2c39780fb1869 0x30326dfc15f02aa 0x1ac51f4dc1817e) (w 0x371627786689b87 0x371e286857d08cd 0xbfc25280451482 0x33526e4ca5305f2)) (w 0x6e5c2fb062a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073931),(7,9664806928),(9,1188999232510689289),(10,1753174),(15,15053002578592818323462),(16,8560262138234951303304),(22,747805852612901954708832616486),(39,111611974123661),(61,62870046285209169762017416),(68,788217906391629969),(69,465561775529117575924051373723523234676770),(77,8117382631936224346265),(79,116560246309013),(109,65288783422201560281809041),(117,711654509138894875),(118,117570471193471488694116358),(120,117570471175457090184601610),(123,1825580289944514897476308764278790),(134,914332989542072475),(142,1425454),(149,1967611635298214628990811881299983),(154,5866758253904959512715),(177,648571676950536217),(187,1130531),(191,194621209395299),(192,13020487818),(193,13020520586),(194,102266796671155),(195,1859722),(199,14905419600110310195234),(200,13020504202),(201,13020536970),(202,13020602506),(209,107214464712872),(214,10846928735012546469894),(215,10847144907794660253702),(216,10847144912192706764806),(221,100067236446375),(222,126455515512999),(223,126456052383911),(224,126456052433063),(228,222109201236019),(229,842269899086766219),(235,128104850071694),(242,11142099159290017587238),(243,70729023284802011896602667),(244,10994736881380184383498),(246,73448995856160252103032896),(250,1058472916629209118),(255,1094477526070509591),(256,1053937981860438154),(257,8633913992245169733770),(258,1053944579064422538),(259,1058472370967634059),(263,29319845686869884500394006),(282,833262149740863630),(302,101716705263788),(303,11879694480),(304,3023159),(307,123617129618052973334986786),(309,11437247068317056942099),(310,10847144907794660253719),(312,11289920815357093109778),(317,130307833036972),(318,133053122248883),(319,8929264565456276480169),(331,8966135553749580988598),(335,8966135536155247419546),(341,12416606375),(357,11806208973589042167833),(362,4772522824638343840398824986836989585221943310),(365,127008761364646),(390,247606446115881701997610811420),(391,6973711525362110013470),(396,65288783485260751829147798),(397,8117346603139205382289),(413,14794739153262386675778),(415,14430003383),(423,2069053383298060412922936460328966),(424,465523393786755840861655188370248951742470),(427,12027736550504451858438),(429,14362935495),(430,15436677319),(434,891425031574052344718489354278),(439,13577348635934797389872),(441,1094495120404390089),(444,837753099548024890),(445,1094502817254269082),(446,34155733486820580227538966),(454,12175328519691929477130),(457,73148646153823890047664332),(459,119860459298954),(460,1053962723422060682),(464,1616854395612930118),(488,111225640025577860217970735),(489,3247018815225808371782),(491,1094477526137757862),(493,284755528881373903497283764246),(495,12470512453668838203410),(497,129205166907531),(500,119861130461395),(501,133055269994707),(502,133055538430163),(511,1094503917571219669),(518,2941263),(544,2434136767347830231678982132613144),(545,133605830910133),(547,14564376781),(559,1884256),(573,247616118703174372530829410332),(575,8412710713539151020189),(577,55497419007053436558229601451265015874),(582,846779546028187787),(589,32947139713123221101887532),(590,1058442681200525451),(591,124807187751090),(592,1058442130840871051),(594,15705358563),(595,16242229475),(596,16242262243),(610,31435871654537908059422734),(612,1504242962169978911),(615,15571148995),(622,1058470169058599051),(625,931039717331005828323848421448),(626,297137347494716228791800496162),(627,299615645646426766220475121711),(629,15638003880),(631,87421711687819),(634,842270998598623371),(635,8523269561548874842287),(638,15906463915),(645,133055269781593),(646,1094498968896454834),(650,1103514964042612886),(660,284760365027428267926410158112),(678,1675403390463148084),(681,134706416484532),(682,7464798280505647068122456495882272),(693,1837531327244222522),(705,14351864145614343323654),(706,36573843362457421347078166),(707,14499438098204019736582),(708,14315123789751604543522),(709,2312442300355490579888528234397714),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,1508763056686546982),(714,3023169),(715,3514655),(716,3547439),(717,750248187656341085507639566350),(718,3350793),(719,3481873),(720,3514641),(721,3547409),(722,3318037),(723,3350805),(725,3449113),(726,3514649),(727,3547417),(728,14206428078128464511811598),(729,3416349),(730,3383583),(733,12214599737),(734,3547423),(735,14499591230488700059682),(736,14647165183078376472610),(737,14794739135668052885538),(738,14499591248083033849922),(739,1783488131715776570),(740,1396207697397170198),(741,10884029392041627942946),(744,1292595221972615200),(745,3186987),(748,1801504180029521972),(749,10551974489564368805902),(751,3481903),(753,34155991687194967395319822),(754,3186995),(756,282270278373146871828672757766),(757,3055923),(758,1589801458478759958),(759,931039112868091513011654033446),(762,3547447),(764,3383611),(765,539806538792282752574533394454),(766,1130563),(772,3547457),(773,107295856132375647535620130),(774,1040455771757142191),(775,3187015),(776,133053592027315),(777,3252579),(778,14942313105852063088706),(779,15052993570294320398402),(780,3252585),(782,411078048925814595148352666896638757109794),(783,12987016787981637263391),(784,3187019),(786,8929066404873313271962),(788,1860048775021150278),(790,3481935),(791,3514703),(794,29319845722928921377816598),(795,7158183480144327598234),(797,3514711),(799,129206173704365),(801,1089973926376063130),(802,1130597),(806,118761684787223),(807,128657223270486),(809,10604331038),(810,15436169318),(811,16241475698),(812,36574175471427282584993817),(814,73450951463264434129682626),(815,1058449279075721355),(816,1400676665629884454),(820,1130608),(821,127558851551271),(822,1058448728514674830),(823,122406174417886809864421391),(824,87971601793039),(825,10470113308),(828,1040456873416392902),(829,15704604778),(832,3383667),(835,1090000867430719627),(837,1876106),(839,56218887949227136333053984),(840,16443400371),(841,74055672636498179599646886),(844,4316911943906366947368),(845,1053963273782313164),(846,122408203798455938494070850),(847,11437508310082001494038),(848,1026919683100868776),(849,986403780672577675),(853,11806208973589243494429),(854,8560329705972183711912),(859,1053937981860438171),(860,7896026205551489368087),(870,10201677848),(871,1089973376687325334),(887,65893393987040003142959260),(905,8633918497494601515146),(906,119861063278730),(922,1441253589946597408),(923,12322934004627232448586),(925,12214943798),(927,12483379258),(929,1130560),(931,3793231542043442518445876608106528),(932,1445717610041311280),(933,34156139261156903793066016),(934,1292559484488859662),(935,963869287847886934),(937,14630862938),(939,1130592),(941,101167351906343),(942,8966144560947828834443),(943,86441553801710807428620317),(945,11437373169657520111647),(947,1094503917571195046),(949,2951812335760220307470),(951,1130616),(953,100953275899622720009322576),(957,1040455771153162409),(959,1094503917570941109),(960,1067474620272427162),(961,129207784661197),(962,14462706746241732370438),(963,8929070911221921120426),(971,113652751966364216383176756),(984,963872582959571002),(1014,2730433392477196206094),(1028,8744265654877335257120),(1029,8929061902373466005673),(1070,1094495120471548102),(1071,101167350997015),(1072,95665095319569),(1073,95667176218673),(1074,1504264404458881094),(1075,196819561537603),(1076,196819561537571),(1077,111227595520068409375907920),(1078,3383655),(1079,2941249),(1080,1445712111812001830),(1081,2629919),(1082,1445673074652561430),(1083,26599578080260235488075790),(1084,31133049948863736691679246),(1085,126451421356128),(1086,126454038577241),(1087,69518842983037269615321177),(1088,1445681871819456550),(1089,10201464921),(1090,1589806406348177440),(1091,2941215),(1092,1292568830941724704),(1093,103366643826715),(1094,3449209),(1095,1058443230822129803),(1096,1445722008624889912),(1097,87421510402081),(1098,837722313356206107),(1099,1094503917638443206),(1100,8412692696941886718105),(1101,3383599),(1102,1544752266454679566),(1103,299615645461932312132019552281),(1104,36574286124865180886564896),(1105,12986944725439260139551),(1106,13872496542763753201752),(1107,40380067280506400360239865868394422294),(1108,34155733468797935313666062),(1109,3579060207452397232153),(1110,36574175493948582075834438),(1111,36573843430029008950460454),(1112,1035907085978312785),(1113,3481959),(1114,3088695),(1115,1058466873409683661),(1116,127008761233513),(1117,269902968788123804504984715298),(1118,11142297321521979711530),(1119,819740898450939932),(1120,71635164107590728847581198),(1121,1094478076094898346),(1122,11806425149669892284448),(1123,188030850195478),(1124,702623118883528763),(1125,15839617219),(1126,14631256171),(1127,990912328101912715),(1128,10604380193),(1129,1020099166546597742856454406176),(1130,13020586122),(1131,968374535870169230),(1132,11437526296992653131814),(1133,13577348635934796931113),(1134,118211527385238),(1135,3023207),(1136,36574286196933771651383344),(1137,1058442681200500845),(1138,14508844018487257410519054),(1139,1044962122311065775),(1140,1445673074652528654),(1141,19647258394216945615552526),(1142,1585333046042394656),(1143,14362427478),(1144,12215115830),(1145,3514721),(1146,2892097),(1147,29319845686888028321480733),(1148,2951812344557387202574),(1149,3449143),(1150,3579078221848289452046),(1151,86322065391674),(1152,837756952402681914),(1153,96768164479022),(1154,33853022344527157685223464),(1155,1445681871819423758),(1156,878304192523108507),(1157,14765744323),(1158,3383607),(1159,3288653839),(1160,36574286084320138514333728),(1161,2629943),(1162,19647073926779507122053142),(1163,2810167),(1164,1292563883072208918),(1165,3449175),(1166,2810143),(1167,26599578080272879938953242),(1168,3383639),(1169,3088727),(1170,2547999),(1171,8966153550553756844182),(1172,1292563332980850710),(1173,1891538234929102862),(1174,120409073991837),(1175,11806208971938969419793),(1176,1040432131183337622),(1177,1026942225773822146),(1178,117659958714422),(1179,12654903332112488210463),(1180,129207783759947),(1181,14315123807345938333762),(1182,788217906391629963),(1183,26296202859679909463449626),(1184,133606032556210),(1185,16309330098),(1186,103366643826827),(1187,1589797059895279630),(1188,29319845722916825407553568),(1189,986391133402873998),(1190,299615645646426766220542205984),(1191,118209782136970),(1192,102815008776282),(1193,8670811988390934077609),(1194,788217356300238987),(1195,842269348257251467),(1196,14430003350),(1197,1062978718233223343),(1198,1094504467595583658),(1199,19647258394225192422604814),(1200,3383631),(1201,34155733468821026131673119),(1202,3579064711052024610830),(1203,2941271),(1204,2744607),(1205,15705260218),(1206,846779546229530781),(1207,2398346971400487747601),(1208,1040432130981970062),(1209,8486340029205837258813),(1210,8929061886975671803965),(1211,842269348726947979),(1212,15503745190),(1213,13208413754460270542886),(1214,19647110820264355939139598),(1215,8966104026349407748235),(1216,13208332681419566800943),(1217,14508844000472858901004302),(1218,3481969),(1219,436896997509955606),(1220,65288746528717261354746001),(1221,11806208971939372072977),(1222,716158662750707862),(1223,968361341596418201),(1224,12416630957),(1225,8486484158686758821927),(1226,68916852360328079795093698),(1227,103366643761203),(1228,767579650770084912868771586086),(1229,1544801199621603384),(1230,102816753819802),(1231,16624574905800796888285198),(1232,2028448957264014187361744988487686),(1233,2028404384168011861222355525255174),(1234,9664471121),(1235,13872496542212319518776),(1236,13872496542762679066649),(1237,128649974456375),(1238,19647258394225192691040270),(1239,1441255788969918496),(1240,83567246254135),(1241,120410079993883),(1242,990912328639144095),(1243,986391685037965469),(1244,13872496542762075086873),(1245,13208332681418425950255),(1246,8539496118570289373311757392994342),(1247,129207784136843),(1248,129207784038539),(1249,1508768004556062768),(1250,129207784399021),(1251,711635265403674654),(1252,13086695479),(1253,8412701701392228221122),(1254,14564376775),(1255,279794095952431733781381193750),(1256,19647258430258388293386262),(1257,103915594293390),(1258,96218677321870),(1259,14698438810),(1260,1445717610041049105),(1261,96720965453179301778620448),(1262,95667175825457),(1263,79169199677487),(1264,279807093713012228540345278546),(1265,10201014327),(1266,1094495120404332698),(1267,3449191),(1268,8412710711340798935190),(1269,118211594494102),(1270,120410617782426),(1271,909820590532935744),(1272,13872496542762007986201),(1273,31435871654542306642878486),(1274,1693488158186733624),(1275,3579078226246335963158),(1276,1094478076094898330),(1277,1035928531555958934),(1278,26296534923593984359268377),(1279,720663361889640587),(1280,86867861430287),(1281,1094477526070509718),(1282,1094477526070542490),(1283,842269349196734606),(1284,12987016787981636993041),(1285,4169450606599229636640),(1286,1094495120471548054),(1287,129207314784410),(1288,1053937981860438159),(1289,8670987639222433071242),(1290,1400655221998616608),(1291,19647110851799450076315670),(1292,106664977424522),(1293,118211661480048),(1294,26599578134303431016529942),(1295,29319845722916825340444701),(1296,1360112928808026143),(1297,1094498968359362743),(1298,7674638245172531699743),(1299,16926990841650492131688462),(1300,299615645461891771489036132384),(1301,986391685037965471),(1302,4169401060405654667278),(1303,1544788004408262688),(1304,29319698144468883111936022),(1305,8412701696994047139994),(1306,134156727500883),(1307,29319698112917294823981078),(1308,29319698112917294823981070),(1309,10551803340134145040406),(1310,1062970472500002995),(1311,716156463458951310),(1312,1099011914909311159),(1313,1657386792527863856),(1314,986376289995956366),(1315,1585329197751697440),(1316,819741997224288271),(1317,3579064711052293357600),(1318,102815746965565),(1319,100065759207481),(1320,1657386792527921249),(1321,8966176068551893532811),(1322,1585333595798052896),(1323,121508585685146),(1324,1860035030454779974),(1325,8486475169637500256450),(1326,995415378108162204),(1327,824251651682672790),(1328,34156139369260889183813712),(1329,1040455772025569327),(1330,123616834470152191827386402),(1331,4169450606599229489222),(1332,183631797157902),(1333,10551929453568162258970),(1334,289712427268365160154757873716),(1335,13208413754460270772294),(1336,824256049930616982),(1337,29319845722928921511723030),(1338,711652309847171095),(1339,10551929453568162258958),(1340,8560329705974331408578),(1341,16242262234),(1342,96718234826095207838384153),(1343,500915750973232424705161973518060919259202),(1344,36574286156395326617550880),(1345,1508759207657734176),(1346,3579082725450802528270),(1347,29319845686892974311727121),(1348,1504253408939999246),(1349,11437373169657520209951),(1350,873799495061684263),(1351,8966176086144348250251),(1352,103916332564659),(1353,36573843362462369485094944),(1354,133604757094517),(1355,127000640020519),(1356,13577312603837364265008),(1357,7626485626920758319577906935300162),(1358,1661881594719895584),(1359,4169450606599229603872),(1360,12987052816778589241376),(1361,85772108242972),(1362,2271889873848535090615370251567138),(1363,990912328102273183),(1364,4169432588352093552672),(1365,87971601793047),(1366,127008761258150),(1367,34155991763778151293124625),(1368,120960976511003),(1369,120960976576587),(1370,34155991687204313848217632),(1371,873801694353506442),(1372,16926990841650492131713038),(1373,824246703410585742),(1374,100957333674372041076719688),(1375,1026919682631098536),(1376,564566551012904980684949651611),(1377,1026942224498704541),(1378,2744641),(1379,16242262107),(1380,11806461196059701379097),(1381,1094504467595583690),(1382,1040428282691272873),(1383,133605831139541),(1384,133605830860978),(1385,133053524713563),(1386,1012735900393173226457181380626),(1387,16241262699),(1388,1058466873409224843),(1389,1058466873409249419),(1390,11843354693005763944496),(1391,100957481266341228285886534),(1392,8966176092744169619654),(1393,29319845722916825407619104),(1394,194621410746467),(1395,14352192925980401221638),(1396,69823878793458374996975810),(1397,8966104026352293486731),(1398,8966104026902921928857),(1399,4464548965583463874585),(1400,1058466873409495179),(1401,129207448977578),(1402,1058466321506058379),(1403,129207314636939),(1404,100062068351030),(1405,827043987806001474250431717394),(1406,134706416484531),(1407,534855084556336815274632355976),(1408,119859251167286),(1409,133605831188690),(1410,1445681871819456526),(1411,123615100291544634567647238),(1412,986391133067272331),(1413,1589827849979445286),(1414,12987327536355925737504),(1415,128655075008566),(1416,819742553087795254),(1417,1058448728716075162),(1418,1094503917571096746),(1419,67132504457827065467285634022837059613),(1420,1058448728715903115),(1421,117269494144196338226946082),(1422,29319808829428677921341469),(1423,16617053857906804223007045228454862882),(1424,986403780672577695),(1425,851283146058317978),(1426,102816485294234),(1427,819754099772031030),(1428,133055537987614),(1429,102815746990234),(1430,1058449279075868826),(1431,1090000317876617386),(1432,1044962122311000233),(1433,12214255646),(1434,1932165742687092768),(1435,8670987648018593210506),(1436,10551947455322220896270),(1437,8412701701392093954202),(1438,1661885444017373222),(1439,571996609764109550677930729494),(1440,1094498968359354550),(1441,8633913992245169840270),(1442,126458267320470),(1443,1094498968963571890),(1444,16616688737389691836617105506075492358),(1445,8929066404873044705419),(1446,1040432681274695830),(1447,106664373108874),(1448,1040455772025569454),(1449,8043465016613079097377),(1450,120407194820704),(1451,1040450824424702118),(1452,69823878766432928203858114),(1453,8929260061856581927062),(1454,837748699420827695),(1455,11031603344631304355874),(1456,1445686270402904102),(1457,1040450275608436886),(1458,120410080534685),(1459,73148092724470733335642251),(1460,873799495061913738),(1461,133055739773139),(1462,1035927976296177703),(1463,73450656243286815922471066),(1464,87421510402063),(1465,74051170959814380025741344),(1466,129207784546474),(1467,119859250970654),(1468,1504258906229702670),(1469,1657386792259026961),(1470,79172421288017),(1471,12617969311018801094687),(1472,1062978719844090060),(1473,837756402579406875),(1474,160949132097932079029763121166),(1475,120406858768467),(1476,26296202859679909463449614),(1477,1504264404458881038),(1478,34155991790804699544371238),(1479,86865713946639),(1480,1089970077414260850),(1481,1089973376486047912),(1482,986391134678106271),(1483,86871821648015),(1484,873795096478564507),(1485,846779545692659851),(1486,7158183480145401471146),(1487,58639802166859630602739885),(1488,1035914781552861214),(1489,133055739748507),(1490,810742502202261534),(1491,102816082649152),(1492,98967590600768),(1493,873797845257543823),(1494,96217938911296),(1495,36574286124867380446691360),(1496,102815008776256),(1497,1094503917571063974),(1498,126458199072832),(1499,1094503917638443174),(1500,102816753819818),(1501,101716571013289),(1502,289712426013869455805281026054),(1503,8929066404873380405418),(1504,121510397894811),(1505,1860043276859138130),(1506,1445681321056919578),(1507,129207784300717),(1508,842269349196808334),(1509,87421577068602),(1510,13020520603),(1511,7932924204445831749785),(1512,1585329197751664672),(1513,702645111263797276),(1514,981868288160776281),(1515,1589823999741927438),(1516,96217938911248),(1517,120408000118922),(1518,986391134476787871),(1519,968374535870095503),(1520,986391685037899935),(1521,846779545021571211),(1522,8929066404873380380826),(1523,31133418919791602235080726),(1524,8966104026349072146571),(1525,102816485359786),(1526,15369650290),(1527,1058470170803527855),(1528,106665178685611),(1529,6899875013319661330462),(1530,11806425149670160719904),(1531,129758144512139),(1532,990912328639144093),(1533,1094503917571219657),(1534,10201276503),(1535,14362542169),(1536,5829855740962542395422),(1537,206716307021912),(1538,133605830877365),(1539,13208337187767973240879),(1540,36574175471422336863240230),(1541,986394982230515867),(1542,100615381401686),(1543,1094503916765896843),(1544,96768768655499),(1545,968376736504078478),(1546,842269899086880907),(1547,873801144060993707),(1548,873801694353678490),(1549,1288055334098952214),(1550,1288055334098952218),(1551,14161338506),(1552,824246153117778006),(1553,8966176093294126874824),(1554,15704260699),(1555,702614872478982169),(1556,873795096478441611),(1557,127008760987814),(1558,1504313883556061198),(1559,579412157605598128713742155798),(1560,15237555602568321359910),(1561,1062978719374221482),(1562,824246703410593945),(1563,8707921672960638042284),(1564,1089950282311655439),(1565,1089997561312190569),(1566,1053968764226060393),(1567,98967590600824),(1568,8634098664021563957402),(1569,86867928817694),(1570,968375087236792473),(1571,124806650757288),(1572,8412557571359201657000),(1573,13872496542763753201720),(1574,8670843516337842946223),(1575,1099011914909573335),(1576,123615100178952994481725446),(1577,990912328102273181),(1578,1058466323049701515),(1579,8929246549407895470222),(1580,112736502093620529255030818),(1581,8523220017004298854539),(1582,1445717609303179296),(1583,2398346971401226027025),(1584,8670987630975357599883),(1585,819734301381173264),(1586,1040432681274720431),(1587,69823878640316744065187990),(1588,1040455773099319465),(1589,4464580488031405129753),(1590,8523364137141049614495),(1591,8375664084311025746090),(1592,96720780832567248749453344),(1593,102816485359770),(1594,1094495120404078731),(1595,1053941280395296874),(1596,981870484633411611),(1597,12987597757831394820128),(1598,15704998003),(1599,963870386016215063),(1600,118761685925911),(1601,119857237540957),(1602,963869287847886937),(1603,69518842685763405895426071),(1604,1035926881885814886),(1605,1035927977906790439),(1606,8966144560948835467414),(1607,13577312604388260847663),(1608,129207314825355),(1609,11806208974138932191257),(1610,129207314276491),(1611,1771099121151472033814),(1612,9664077871),(1613,1099011913835569335),(1614,1062978719373934731),(1615,13577348635934797389921),(1616,2373324208112046637570627813646370),(1617,7158183480144327598237),(1618,6510223424),(1619,79169132552207),(1620,15705350259),(1621,16242262136),(1622,1058466321506099357),(1623,34156139337732941200875552),(1624,11142545051387255144486),(1625,981871590655615119),(1626,13023910258534722691104),(1627,1058470171944239243),(1628,129207784005741),(1629,34155733486830477442932768),(1630,8412557569709464420506),(1631,1945606172422307854),(1632,16242131056),(1633,123314123386407213708361757),(1634,15705260099),(1635,29231147898225489307122973059942490050185186770973),(1636,16617317571321613030285861654378921990),(1637,100616455241785),(1638,6491118844266153468700924303376398),(1639,8043744286519219970071),(1640,102814874558560),(1641,133055538446422),(1642,68915671624570731414896779),(1643,6863008500583537827867),(1644,127008761364519),(1645,12987327536356194172960),(1646,133056611729438),(1647,13023883245182758805518),(1648,702640713217089569),(1649,68623707732133950399835851584589807650),(1650,113643491624268673533354039),(1651,15705260144),(1652,6715425585332478287929),(1653,810742502202245148),(1654,5866771764703841624203),(1655,98967590600816),(1656,65288783422209257534333078),(1657,1396214294466838550),(1658,702614872478982175),(1659,702614874425614400),(1660,12483190848),(1661,102814874558528),(1662,1026919682966642856),(1663,874055188866024391527752744974),(1664,1053944579467083944),(1665,16242262202),(1666,133056612188246),(1667,13873005512194010202168),(1668,13872987473606244515896),(1669,15704998008),(1670,128655343992862),(1671,15705260152),(1672,126458467803238),(1673,128658297274470),(1674,73450656238788712510881960),(1675,128655344189494),(1676,1053944574902657067),(1677,837756396002205711),(1678,133053390503966),(1679,65892213093633572154376223),(1680,83570400698401),(1681,1099011915513651410),(1682,83569393541151),(1683,16242131130),(1684,711652310518341665),(1685,119859250921496),(1686,133055537938456),(1687,981883686357368922),(1688,126451354099783),(1689,837753100084912186),(1690,264949394984034486422730194972),(1691,1585346240181895200),(1692,1035894442332856384),(1693,1585350638228439072),(1694,981863889644150799),(1695,11142815284410213326886),(1696,846779545692659869),(1697,15704998000),(1698,31133086873872682381991961),(1699,128658297012326),(1700,1053968769124851783),(1701,981886985429156008),(1702,8523418197380820164758),(1703,133048558166097),(1704,34155733468806181718056982),(1705,1058470170803527819),(1706,1026919682631073959),(1707,4665493997848883160966842890313750),(1708,8043618117555973234715),(1709,111225640025575111036100625),(1710,1540348726211133462),(1711,14630674544),(1712,1040455771018895529),(1713,986376289995858059),(1714,1504255606821888014),(1715,73148092724462484783751307),(1716,8043483056850581823504),(1717,1067478468093370536),(1718,299615645461932316529462083601),(1719,102264246001680),(1720,102264782872600),(1721,133053390454808),(1722,128655343943704),(1723,119859250855952),(1724,134156727894211),(1725,87421711687776),(1726,1053959973032362073),(1727,1026919682966651047),(1728,12322934004626560786446),(1729,8634040080387332194393),(1730,1040455771018879144),(1731,1040432681274704047),(1732,1094495670428688586),(1733,126458468450406),(1734,16241868896),(1735,12483190896),(1736,14362214489),(1737,12483231859),(1738,16241868920),(1739,117660227149882),(1740,15704260667),(1741,15704997984),(1742,13208765039629923311714),(1743,12483125344),(1744,8966176086146227060875),(1745,73450324183873591472152715),(1746,1058442681200550027),(1747,299615645461891771488432029721),(1748,69518843059602860185870368),(1749,86871619936289),(1750,126455515504777),(1751,4665253824485124728358718654504992),(1752,788217355561607201),(1753,684623016172724257),(1754,842269347787055137),(1755,837753100084658209),(1756,36574175471427283188973593),(1757,6752296548333928587297),(1758,57125914377849433592561696),(1759,463044888952626808006220718113),(1760,968374535467384918),(1761,788217356233130129),(1762,87421711687792),(1763,606664069832270126123268325530),(1764,601708380223371392073786933387),(1765,68915671624569631903269003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa1edc47307b5 0x12343a14ba7974e 0x36ec6da4dcd862e 0x6cc11a83d69b9f) (w 0xc54085803b1582 0x7dc46182ff0622 0x157c3ea423584f2 0x1f2c5b383951ba3)) (q (w 0xf6e3e487d907b6 0xf6c6e4c2791b91 0x3043a184ef0dee 0x37426e9c0a11762) (w 0x11b45784dd583fa 0x4742af837d0faa 0x1f2a6ebc0a10e36 0x375e6eb8dd98ac2))) (q (q (w 0x1f5463a85650f95 0x1f6413c8a5305fe 0x27dc3e54dd79bae 0x376e07f810b0dee) (w 0x10fc3a180c51bae 0x374c38d80a10daa 0x1f4c26d8aaf0d66 0x374e08e86d5087e)) (q (w 0x2bc41ca87810a09 0x157c3e587d51baa 0x1d0c49387d90ac2 0x42c6ec47819ba6) (w 0x1f643a187811baf 0x18da3c0cdd3124e 0x36ac37b8bb1062e 0x1b543c0814102b2)))) (q (q (q (w 0x1dcc3e447818f8e 0x19d4215843312c2 0x1acc1e78d5b155e 0x2ec405d8c3502da) (w 0x37426e9c7d309b6 0x1bdc18b8ddd8cbe 0x376c6e487d907b6 0x376e05080bf0e86)) (q (w 0x2a7c2af838313dd 0x136c3a18dd512c6 0x376c49387d90fa6 0x27be08e8dd30e36) (w 0x12541d4811508f5 0x23cc09780750ac2 0x19fc33e85bd0b46 0x1acc02983cf1ab6))) (q (q (w 0x1f3c3e2811d10c6 0x356e6ec87d88753 0x335206dc2d901b5 0x2bfa0f8cdcb03e2) (w 0xb64011898902de 0xea46ad83e103e2 0x1d0c49387d91bae 0x10f43e480bf0846)) (q (w 0x27bc21584330876 0x1f4408e8dd30e36 0x37743ec43a98fa6 0xc5c17c827911aa) (w 0x30d438d81490dee 0x1bda4c4c1410f8e 0x2ec438d814919f6 0x1e041d4898913df))))) (q (q (q (q (w 0x2abc16886a48753 0x36ba3c0c4db1452 0x1e0437088b105a2 0x1b6c29486e69163) (w 0x1b6e26d8a2905a2 0x1b8416883c51b5d 0x3046e486db1313 0x4fc03388b08db7)) (q (w 0x1b6e1d4811d0db6 0x19446985b50261 0x1b2c557c24d078a 0x28451482d119ab) (w 0x372e557872a99f7 0x374e0508cfb99f6 0x1b8a6eac5090b01 0x25242af846d15e2))) (q (q (w 0x157c3714dd7849a 0x375c18082fb03fa 0x28a416886e71a5a 0x1b6c6e989271312) (w 0x4746d483a9023a 0x1b244fb86dc8db7 0x355c39549898d96 0x26264c482d11452)) (q (w 0x355e40e85611099 0x249c69682d11452 0x3fc08589890142 0x1b6c6d4811d020a) (w 0x335236dc3a9023a 0x28421f8bff0182 0xf459581749313 0x2cae09f813900ce)))) (q (q (q (w 0x36a61db896111a5 0x1b2c6e9c3c500ca 0xd2c21f824d1656 0x2cae2158bff084e) (w 0x249c595810b1a59 0x1b6c21f86cd1312 0x328a36dc3a9023a 0x1b2436c8989862e)) (q (w 0x5040af81651b56 0x1d1a36cc3a90db6 0x26b236dc03d134a 0xbe43a3c1e30602) (w 0x35b40074b2b85fe 0x4fc0b686db0caa 0x47412680bb186a 0x35b65578b288db7))) (q (q (w 0x1b6436d80bf1b92 0x375e08e83a90142 0xf146ecc3531495 0x2d9c1c183951a0a) (w 0x2fc6e48dd71bb7 0x4740508dcb0db2 0x372e1d486d90db6 0x375e17d81fd14f5)) (q (w 0x18144c28cb907a1 0x375c180832314f6 0x129c08e8d57049a 0x119c59a85e09973) (w 0x2cd60f18045044e 0x119c57f83911131 0x25245a2846d07c2 0x2cd417d892d0602)))))) (q (q (q (q (q (w 0x6940de8dad0336 0x28a415d8ddb056e 0x32e4006811d049a 0xea436c8dcb124e) (w 0x1d6e3ad8b349bb7 0x157c2368af11091 0x1d6c17d83011292 0x20dc42681f105b2)) (q (w 0x372c4938cb91bb6 0x1b6408e83a9049a 0x9e42b087fe8eb7 0xc5c17d82f90306) (w 0xbfa41bc9f70ce6 0x2cd64eb818311aa 0x28432988370ea6 0x195c2b08752906f))) (q (q (w 0x20de41b89271973 0x20dc4eb8dbd156d 0xea412686db0eb6 0x230a36dc6d9023a) (w 0x9340508d6d1b7a 0x29ec40485048eb7 0x104021810b09b6 0x1043ad89271aae)) (q (w 0xea408e81050216 0x9e4286475b8db6 0x1d4c18b8ad31013 0x2fc05d8187021e) (w 0x25442b08656906f 0x43c56988fe9adb 0x2b4e41b892705be 0x35b45698317021d)))) (q (q (q (w 0x1852087c837124e 0x229458b849307f2 0xf3444685ff0c8e 0x28dc2db85b50796) (w 0x14a432b4837825a 0x20dc0508927181a 0x17f4329867309b6 0x40c32a864502ee)) (q (w 0x3843ad810f0212 0x1b6408e83a90db6 0x5de05f8014821f 0xc041918add1aad) (w 0x9340bb89271bae 0x10cc36c811d0752 0x2abc3904177821e 0x28405f80bb0a53))) (q (q (w 0x1b6e584813e8c8b 0x210a3adcccb1189 0x9c57f48379952 0x20dc0f8893305b2) (w 0x1a8c23383e1090a 0x3402281fd16ce 0x2d9c1ca8d04804f 0xc6406d817295a7)) (q (w 0x327441b40db85b2 0x27c06d81f10972 0x24b4569842307c2 0x249c36d802705fe) (w 0xea408e81770c8a 0x43c219842b0db2 0x27e05f88ee804f 0x1b640138173981a))))) (q (q (q (q (w 0x14a2013c10f0866 0x25320bbc0a1017e 0x36c28481bd1996 0x2e8c34884050b02) (w 0x27ec21182f107da 0x5dc4938d5719a6 0x47408280ff0216 0x10ac219802702e6)) (q (w 0x9e36c83a9021e 0x2adc0fe827919b9 0x1c7c18b82fb05f2 0x50436c8c350dd6) (w 0xea4013815502be 0x41407f86ea81b7 0x5ce05d8652821f 0x194c0bbc0fb0ce5))) (q (q (w 0x57c0aa80db021e 0x2142013c3a9004e 0x2d9c1ca80db8abe 0x215c2b08821021f) (w 0x46418641bd9b92 0x33c5648493051e 0x16ac2ff86470ab6 0x16dc2da8243111a)) (q (w 0x1cbc032813112fa 0x47405081bd0182 0x70c41e876505be 0x466168883f03e2) (w 0x21420dec1fd01b5 0x2bbc2af846d15e2 0x357c0de82fb0602 0x1b9408c892710ae)))) (q (q (q (w 0x46601387d71106 0x1cbc42b810f0bf5 0x2fc05d8d911b92 0x215a18cc7d70142) (w 0x283c06d410f821e 0x2d141f08aff1132 0x215c00681bd125a 0x249c08782b71b5a)) (q (w 0x330441f81f105b2 0x9c08c8319124e 0x4664408322821f 0x43e013810f0cd1) (w 0x27dc44180bf1b21 0x208466089270142 0x3fc085872f0e16 0x9c0878669020a))) (q (q (w 0x5046df8d20821f 0x9e01387d7021e 0xf14087cbb51461 0x6f606080150142) (w 0xc6651482d11a55 0x1eec40e8b1d0e0d 0x213218cc24d0632 0x11b456c43a98ac6)) (q (w 0x1b4c3648a1f1aea 0xfb61268a2905a2 0x287c2368ad91a8d 0xc641f687bb0e0e) (w 0x6f412688b109de 0x9c08e80c117fe 0x10fc5c788a8837b 0xc6605086d50e36))))))) (q (q (q (q (q (q (w 0x33ec050843f19a9 0x28408e81bd0632 0x287407386f6837b 0x11ac23383d5090a) (w 0x1f2c2b387d5072a 0x10cc3d5871b0ad2 0xfb65578b768633 0x119c1ea846d14e5)) (q (w 0x10cc617452988d6 0xfb429483951a8e 0x2fc00a84330632 0x47405081bd0176) (w 0x15a43e541bd804e 0x34aa1f6c7ab0633 0x32d22fdc781087e 0x21f4370849705a2))) (q (q (w 0x18243ad45fb8bf6 0x191608e886b0cfe 0x2074383847311ed 0x17ec0b486450f76) (w 0x234c44d822b034a 0x218c028811d07da 0x1f4c4b983228bf7 0x192c304898510d6)) (q (w 0x119c23684950ca2 0x218c4d285fb16ca 0x4e409f8067007e 0x191654e851e8bf7) (w 0x1b6626d824d078a 0x109c1a58dd316ed 0x1b642158433002a 0xfb46c586db849a)))) (q (q (q (w 0x9c0de85fb023a 0xf140738cfe8eb7 0x12145c784930dee 0xe54646846708da) (w 0x159c2b187d50fb2 0x1f623c0c71b0fa2 0x54646886b8ac6 0x1f443d587810866)) (q (w 0x119c2368aa88f03 0x108c1f38d03072a 0x1b642158433002a 0x220608e824d09b6) (w 0x11b424289731291 0x119c1c189629153 0xea2454c24d1152 0x10cc00a842307ce))) (q (q (w 0x1eec39588a90856 0x17ec3ad87811102 0x6f6013811d037a 0xea661a89ff0d49) (w 0x59c0aa816516ee 0x1b522fdc14107da 0x30d44ff816382c6 0x159c3ea475b8282)) (q (w 0x121423383950f03 0x1d6c38d81490dee 0x34323adc5fb0f56 0x1bac2428467072a) (w 0x59c0aa81650752 0x5042fd875b02be 0x1d0c0dec027037a 0x1cfc2b487528753))))) (q (q (q (q (w 0x1d6e36c811c8bf7 0x65404f8c8d1725 0x1b3434581910326 0x10fc00a833f0bf6) (w 0x9c32a875b0866 0x4e23adc3a9037a 0x5ce366865302e6 0x1d6c0a0815502ca)) (q (w 0xb4a0dec1bd0752 0x4bc33785f70146 0x9142de818f0b7e 0x28dc328828b0492) (w 0x125c5408daf0c8a 0x1d043e787c5078a 0x1b52124c7d309b6 0x10cc21f801515da))) (q (q (w 0x41c38d82490856 0x15a42b187cb0fb2 0x1eac070811d0542 0x10cc21180148493) (w 0x9243a1428b8856 0x2ec0ac86d48493 0x50407c813d0dee 0x40418c41598076)) (q (w 0x56438d81490dee 0x1c6a124c2490f56 0x9243a142d399ea 0x269402b8da88493) (w 0x4f41a5816d1aee 0x34ac05f86db084e 0x10ac219843f002a 0xc661268d8b0db2)))) (q (q (q (w 0x47401386d90491 0x2f1419143a9837a 0xea439589730bef 0x404083824d01c2) (w 0x9c124803b0632 0x35d21d4c1bd023a 0x2fc3658d73114e 0xf9c5ad46db8142)) (q (w 0x10fc00a86db0846 0x41c1d4842b0866 0x92408e803b0632 0x195218cc027037a) (w 0x253a1d4c11d0db2 0x27c366475b9842 0x1cfc2b18656813f 0x27c14583e71103))) (q (q (w 0xea4219843f002a 0x6f412483190bf6 0x2ec364409f804e 0x404375431981f2) (w 0xec18c813c8753 0xc641d48b768633 0x17ec07e86728633 0x5540b283190ca6)) (q (w 0x92404f814102be 0x191a04fc027037a 0x11b424981bd9786 0x119c00a8d9107aa) (w 0x215c1ca89e508d6 0x159c2b1882110a2 0x212c01387bf0ad2 0x11dc58f4249813e)))))) (q (q (q (q (q (w 0x17dc4518493077a 0xc1c41e87f90eca 0x19409785b50c8e 0x17de50d8b448753) (w 0xb341d48d910db6 0x191c1908ac914aa 0x19409785b50bfe 0x404397870b060e)) (q (w 0x3842b48821020e 0x1efc3eb811d0492 0x1192013c027013e 0xea629f82498ade) (w 0x9e04f80270cd1 0x1c2c3618dc50e5d 0x9c0af816702aa 0x1bda013c09f0fae))) (q (q (w 0x27e6e48dcd07b6 0x1f541edc3950a51 0x1eac2b485670f96 0x28446b87c9013e) (w 0x8fa04fc06d027e 0x1b6e0fb82ff0562 0x22a66c58db91a55 0x14a41ca8c2f1a8d)) (q (w 0x27c36d80151152 0x235c05080bb17fe 0x27e013806d027e 0x1f640d98c611ba1) (w 0xbfc13c84a71752 0x11cc52346db83ee 0x6cc25c81f09153 0x22c60fb8c610a02)))) (q (q (q (w 0xc0419182411821 0x8fa4a6c1f705f6 0x11b44fbc467007e 0x253430388f3148e) (w 0x20dc53d81f10366 0x9e425386db1162 0xbec17f8311062a 0x31643cb46db83ee)) (q (w 0x15641908325051a 0x1b3c15b85210576 0x25ec53781a5095a 0x2bca256c4db10d2) (w 0x1e5e1ca846703f6 0x15a42b387cb0faa 0x904471494d8f56 0x2614471c51f0a32))) (q (q (w 0x136c1e284970c96 0x30ba50dc96b1b16 0x3432539c529072a 0x2b941b74a9d8f2e) (w 0x196c0d682510986 0xb3c16685890b9a 0x15742c185870b1e 0x219c4348c03114a)) (q (w 0x19244368985111a 0x6b626d86470c96 0xa453980b5015e 0x303c6ba458797a2) (w 0x283c44c48679ae6 0xf9c2918d031086 0x69421384290986 0x2fc25682b70696))))) (q (q (q (q (w 0xb442c3801510ce 0x136c452855d0576 0x182400682230542 0x2234323886d0ca2) (w 0x351a2c3cbd10c92 0x286c54e85870f2e 0x22342564587929a 0x19d433b860910da)) (q (w 0x109c1a588e30cfe 0xf1469584db017e 0x32da256c96b1b16 0x129c681886983f6) (w 0x219c05f828b07ce 0x10cc21f8015095a 0x1b6c4a685870856 0x29ea04fc027013e))) (q (q (w 0x3fc0858235165e 0xa2e0208043020a 0x1f241ea843313c1 0x14142848c0f1922) (w 0x158c3e587d50fb2 0xa2c3d585690ace 0x136c02080430fa2 0x141c5208ac68b0f)) (q (w 0xa2c25a84bb1036 0xa2e02080430216 0x10cc21f84ad0029 0x34da256ca1b0856) (w 0x2bc68081ad04b2 0x340c6178c05016a 0x88c15084a51a1a 0x126459e851a835b)))) (q (q (q (w 0x6b428285070a12 0x8fc12081a50366 0x6b626d80151732 0xf9c5a382b11689) (w 0x129a36dc4a51a06 0x8fc36d8507181e 0x12b4020803b0086 0x27c013828b0b0e)) (q (w 0x5421981ac8db7 0x161c25681070db6 0xec0218029001a 0x9c04f828b0082) (w 0x25cc120874a835b 0x14140808b990a12 0x1f4c6a38d8b078a 0x10c020828b035a))) (q (q (w 0x27e013800d013e 0x195a0d6cdc10d99 0x61c3a985611012 0x14022c3cb35095b) (w 0x23540c1853d0ada 0x158c4eb867b0cae 0x61c39f85fb0ace 0x65406582dc8adb)) (q (w 0xcfc0d68a190322 0x15b42c381ad881e 0x1f542af87d8867f 0x1b8c2af86e68b0f) (w 0x2a7c49c8a4a8db7 0xcfa433c3c506a6 0x33dc3e548e3813e 0x6040ff8a1c9273)))))))) (q (q (q (q (q (q (q (w 0x61c511833507aa 0x219e433867a83ff 0x194c0ff86570abe 0x23bc25684330212) (w 0x7fe26d818701c2 0x10cc39f856710cd 0x136c0d688ef03fe 0x27c47181870caa)) (q (w 0x57c0aa86ea813f 0x5540b941ff85a6 0x7fc18b8dcd091a 0x5046da8dbb0196) (w 0xb4e242846482e7 0x12b63e981550e55 0x36d46dd80ff03fd 0x57c0b286c890cf))) (q (q (w 0x5666dd815901f2 0x27bc471c1550ca5 0x238e471874292e7 0x36ca2b6c93d0ad9) (w 0x15b40ac87431b76 0x2dda0acc1411b9e 0x5cc4a68155153a 0x5541f64173867e)) (q (w 0x219c0808319067f 0x5cc47181110282 0x5646d581ff0196 0x20820acc027013e) (w 0xc663df81738ad2 0x129c42b88b101b5 0x36e0fb82ff04f2 0x159c410879710a1)))) (q (q (q (w 0x19a406d87bf0ad2 0x19a206dc159004e 0xd4c438456d8516 0x69424c83070646) (w 0x141c38588110482 0x4046078b99047e 0x34021803b0082 0x215c2b488211096)) (q (w 0x1efc2b388510ac6 0x9c06d856d0cd2 0x1cba06dc1590fae 0x36c69081551b76) (w 0x9e01381590fae 0x235a06dc295024d 0x372442d412780da 0x5662b485610f86))) (q (q (w 0x2d9c2af839510a9 0x5644128dc910b6 0x1b1c6d2878c852b 0x23dc1208257049a) (w 0x11b4242870f078a 0x1f0c685839508ce 0x1f6c0ac8825052a 0x56601388590ede)) (q (w 0x15843e18a5310b5 0xa564128d0f0ad2 0xbec13c81fd1955 0x157c42d456d85f2) (w 0x2bc4232885507ce 0x1b1c0e5878c8f2f 0xc8c1208257049a 0x11b452386510c12))))) (q (q (q (q (w 0xa542b683010f2e 0x342c6d08d948adb 0x5643b782950ada 0x56601387db10b2) (w 0x1e3214ac1050edd 0x1dbc14580ff1a3e 0x9c0ac82950e66 0xa2c085876e8517)) (q (w 0xb52145c159004e 0x9340328b790c5e 0x131c437832285ab 0x8ec24c81a50482) (w 0xb543c68507047e 0x20541e283531156 0x213c422876d0542 0x28405f88a685ab))) (q (q (w 0x272c231834113d2 0x1c3c18382d507ce 0x10408381010e66 0x200c42380430076) (w 0x20943b787db10b2 0x1f0c6858d950ad2 0x56601381590516 0x1b1c39984ef0edd)) (q (w 0x57c0b381550e1e 0x9e01387db02b2 0x1f20acc1691869 0xb3c49740238046) (w 0xa2e1d5839680fb 0x2f8455b804516cd 0xe545b342cf93ae 0x15b646a871285ab)))) (q (q (q (w 0x1e36426855f1091 0x1d6e20781070eb5 0x1e5e33d85670e7d 0x1a92433c40714b5) (w 0x5da437c16702ca 0x21c64f7810502be 0x229e0ff80ff12e5 0x19ca19fc33f16ed)) (q (w 0x21ac3d548ab82be 0x1bdc0ae86b290d7 0x5543e848b199c2 0xf446b492f8e52) (w 0x235a167c2cf17c2 0x7dc17f493d8212 0x25ce0858b66929b 0x10824f0c39108c5))) (q (q (w 0xb724f7c3350662 0x235450c82b90176 0x286e0ca81910302 0x294e1c8810b08cd) (w 0x296e462824d120d 0x286c19e83310cf1 0x1a6a539c1870d16 0x93428d49e193c2)) (q (w 0x2abe1ca8462953b 0x1dec13f4ac78d36 0x1ae653a86b884ff 0x18da3bdc1ab11b1) (w 0x2f7417f4a758212 0x1e943bd884a9593 0x2b4e063813e8ef7 0x2b760c081911855)))))) (q (q (q (q (q (w 0x1e2256cc10715b1 0x27bc5ac477b8ef6 0x414334478990ba 0x16562ca831e95cb) (w 0x2bb619b83351681 0x1e42579c9c10275 0x51c3534aff93c6 0x15943964b0982a2)) (q (w 0xd742134b1d8e46 0x1f52597c0c1163f 0x1f2a59ac82d02aa 0x59c3e54b3d82aa) (w 0x59c3604b5b8d76 0x2cf659e872296cf 0x1bfa5d1cb350e59 0x1c6a5e2c723028e))) (q (q (w 0x50e37b86d50286 0x1f2a5eec14d0d91 0x5943714b5396a6 0x33b439f4c218faa) (w 0x36dc0b380bd0d62 0xb2459f4c2f8f56 0x324c053887498c3 0x2d9e5b3882c9927)) (q (w 0x15c5ebcbd70929 0x58435e4c9d878e 0x1d5a437c86f0dbe 0x2cf440b4ca982ca) (w 0x2f760a38bdc9957 0x32d603584ef169d 0x2082007c057001d 0x12dc3564cb7878a)))) (q (q (q (w 0x20b2660c4b50336 0x51c3924c219842 0x7fe0ff87cd0e02 0x4b2665c2df12d5) (w 0x15cc32e4cd39232 0xec4567848a99ab 0x205a670c65d0946 0xd0452e4ced8ad2)) (q (w 0x23cc523882094bb 0xc1c16283210c0e 0x20943e586ff0f32 0x29742368b2f0ad2) (w 0x33d66768ccb19c2 0xf1410780a1163d 0x15a43918c791042 0x11b46708a5d19ea))) (q (q (w 0x14f258fcced1996 0x68425a84bb030a 0x202597cb2f1586 0x37408f899104ba) (w 0x47465a8d76823f 0x136c5548cbb04ae 0x2c0441282c51042 0x9c6c583ed0ad2)) (q (w 0x332c16f846d19aa 0x162212ecb1f19da 0xb940768321059a 0xd5421380a1041e) (w 0x2e0424c8a6f0696 0x95412885190a12 0x2aa4304886d130a 0x136c32886470c96))))) (q (q (q (q (w 0x1c8c41083c5148e 0x1d4441287cb103a 0x11b42b487e11032 0x2c7c12e8cd50912) (w 0x1bfa076cccb19da 0x15a412ec7cb02be 0x2cba1aacced01da 0x2b0c25c892f0cba)) (q (w 0x2c7e126831e8a33 0x9c46e811f01b1 0x2cf405e8025196a 0x33542b48b5316b6) (w 0xb7c67683550a32 0x3b607681411996 0x47e43781630f99 0x1f5a0b1c5651075))) (q (q (w 0x2d3404f43559192 0xaec1628799017e 0x194408e86090642 0xc1c50f8493049a) (w 0x205c37f882102be 0x11242b488250f96 0x101c215846d14ba 0x2fec4b5440781da)) (q (w 0x1b74168889f103a 0x2b0c44c83c516a6 0x20943e588171042 0x101c24485691036) (w 0xc92076c0ed05be 0xcd45814407949e 0x3b60768519866e 0x2f7436581570dd5)))) (q (q (q (w 0x78c47241438286 0x23761e38a869193 0x136025804d0401 0x287e4618bcd13f1) (w 0x1ed40aa8c2f0e31 0x3ec4c74a878f56 0x1b3627786cc9587 0x123446a818305ed)) (q (w 0x23760a988dc9607 0x2e72433c40110cd 0x2cbe19082410602 0xec61d883ab12b5) (w 0x326a4dec2c51379 0x1e92200c4010816 0x61a205c84b0356 0x18246634b5b83f6))) (q (q (w 0x94412a843b087a 0x291c554868f0ca2 0x11b41cd87bf09b6 0x1f0c3d687b70e7a) (w 0x1eec3da86f502be 0x122a1cdc0ed19c2 0x2974670839b10ce 0x1e3c3d582c512d6)) (q (w 0xc321cdc0ed0f86 0xc84347cd09051a 0x94412a8609111a 0x291c55486510c92) (w 0x1eec54387bf09b6 0x1edc39e846d19aa 0x1eac16287b512d6 0x44407687c30f1e))))))) (q (q (q (q (q (q (w 0x58c40d439b8736 0x246648c8c1a82c7 0x180a543c5650fa9 0x32ec41645ab8b56) (w 0x2f36162856510a2 0xc941208c150cf5 0x20b452386510c12 0x2f3408e856510a2)) (q (w 0x20b25e6c2c508da 0x30be3848bdd82be 0x2d3a5e6cbcd0aca 0x90412b8c1517b2) (w 0x19443be8609064a 0xf140af84951976 0x2f3437f8821102e 0x2f362368d0f058a))) (q (q (w 0x2f3460aca870f95 0xc242c44bcd8736 0xc94190825104aa 0x194402d860901e2) (w 0xf14523820f11fa 0x1c24396885101d2 0x30942b287611072 0x7fc5438d0f058a)) (q (w 0x2fc45ce4a87998a 0xc9419082410602 0x291c3be86510c12 0x208440b82c51976) (w 0x2a1c0ff88250f96 0x1df61cd846d179a 0x1df4543cb0f0f31 0x1c240af87d48efb)))) (q (q (q (w 0x2f3626d89bc961f 0x32641e480570bc5 0x1aa265ac7d70d66 0x26f2662c6eb02b6) (w 0x20ac43d86030356 0x331e1628cbb118a 0xc9251fc0bd147d 0x57c4174b2f965e)) (q (w 0x136c5544ccb8e16 0x33de0fe818299eb 0x219c24583ab0a0a 0x1df42b98ce114ba) (w 0x309440b43ab8736 0xb1465d8ce68efb 0x1b8a433c77d1a1e 0x1b7252ec849113e))) (q (q (w 0x29742b2881d113e 0x343c3be8ce7078a 0x331c673489f93c6 0x1944a349e388da) (w 0x322c399824d148e 0x2c7252ec8591066 0x1cca612c77d02aa 0x1c5a663c83302aa)) (q (w 0x24aa67dc79b02aa 0x6ac1268065179a 0x24ae415882f0e4a 0x11b458188670239) (w 0x2a1c2b9865d062e 0x15cc1d5839b0cba 0x4744f18a5c90cf 0x219c44f8ac31606))))) (q (q (q (q (w 0x11b41cd83ab062e 0x60c2824867950e 0x1224433865f072e 0x15cc1d5839b062e) (w 0x15cc32e8c2490cf 0xe6c18b81411946 0x24aa32ec3ab10ce 0xe5c4ad811d11c6)) (q (w 0x33ec32e8c250cbe 0x219c0a08ca3198e 0xe6c18b84890ae6 0x126458544898756) (w 0x159432f87d48cbb 0xc5c24487cb0e86 0x1b721cdc3ab0736 0x230a1d5c6e30aca))) (q (q (w 0x2902244c9f90082 0x15bc4a286dd830e 0xe6c4b582790aee 0x1ed466a802690cf) (w 0x3b607688670736 0x249a44fc87317e9 0xc04475492b8182 0x1224126806513c7)) (q (w 0x6b43e6882f0e4a 0x47449380a1004e 0xec449581ff1256 0x219c2008ce10916) (w 0x287a0d6c39b01da 0xe6c07681ad062e 0x2c2466240ed8a32 0xe6e11d811c835b)))) (q (q (q (w 0x1c5a200c3371af1 0x106a245cc7f0d72 0x2e243d04519923a 0x275a35cc80d0e56) (w 0x2b0465e48679212 0x24ae02a81309213 0x147c28e821109c9 0x297632683b6943f)) (q (w 0x482560cdc30239 0x95c47541218096 0xec32b4b0980aa 0x472585c13d0272) (w 0xc8415d824109ee 0x4ba27bc32317ea 0xe9c28e4bcd90e6 0xf2c3238675092a))) (q (q (w 0x31fe03283b6984b 0x4ba65ec9691715 0x1d340984cc581ce 0x16c603285b08e9b) (w 0x268266ac1c7044d 0x33a1fdc3fb0106 0x2d222d5c8c50b56 0x21c018801b038e)) (q (w 0x4c4097822b0452 0x268614485bd0b32 0x21c00d80310b1d 0x306c097822b0452) (w 0x21e03285b51136 0x1872272c1cf09c9 0x26841914b4999aa 0x4b24d0c609064a)))))) (q (q (q (q (q (w 0x20e05180cf0106 0x333630485991999 0x339266ac0670cad 0xe545b24ce189b2) (w 0x1b14277865699ff 0x57c0b387310e1a 0x4f2684c7d902aa 0x41458c4cd599aa)) (q (w 0x342668488309633 0x160268fc64717a1 0x7e44ea4afd95fa 0x4c26abc11d1a6f) (w 0x31744624d5f8b7a 0x2b6c1f18d269adb 0xa3c1e58a6c87c7 0x125c24984df07f2))) (q (q (w 0x2234479855d0ab6 0x23142d586030c0e 0x2ec66a428f85a2 0xb443d386e702da) (w 0x194430488c5058a 0x216c68483c5092e 0x5b458545ab8f16 0x10fc40986e7017a)) (q (w 0x16ae42d85ab0866 0x208a585c3c51061 0x2394070845908ce 0x13c4429850503c6) (w 0x335628483831a12 0x13e422c82eb0ad5 0x16f40438229025e 0x147433f86750b32)))) (q (q (q (w 0x34243b487fd19aa 0xf144b24087876a 0x323c1808dd489f3 0x192c30489850646) (w 0xf1412684970ca2 0x15342f582708ad7 0x259612688568bd7 0x33562db88fb0ec5)) (q (w 0x2faa5b4c1b316d1 0x2fae4218b911892 0xf546b9c921082d 0x223c11f4d798d1a) (w 0x7dc1588c49046e 0x36560eb8b30911f 0x7dc5e489d50015 0x2f5e1e38bd69b43))) (q (q (w 0x4ca6d4c1b909ad 0x245c20c4dad8a32 0x36ce115811c9b5f 0x1e426dac00b169d) (w 0x2bfa6dcc6d50156 0x239c08e4aff949e 0x2f960228be491cf 0x2cec1c180e10ed5)) (q (w 0x133c53c4dbb88c6 0x29e608281f0899f 0x24526dec46d0929 0x324a48ac0a7029a) (w 0x93455a4c93829a 0x37060fc8b2e9b7f 0x22ea6e2c0430515 0xa2418581c70092))))) (q (q (q (q (w 0xc8c11580750a3a 0x16642d18675118a 0x56c31889610c12 0x168e444812e8093) (w 0x306a444c0651341 0x2b4a45dc5ff0b6a 0x1444744dc99422 0x23a60f58a07165e)) (q (w 0x93446280651609 0x29a653484d4940f 0x2b3411f81dd00a2 0x6fc11b4b05836a) (w 0x37361e784949b97 0x22a630388f31151 0x256a6e7c2850b15 0x37326e8c50f071e))) (q (q (w 0x7345524dd391e6 0x4c40598c50954b 0x16746614dd5825e 0xbe435b82f68b3b) (w 0x8b40f38b5c8d6f 0x29bc3e941e78456 0xf0c1df861696bb 0xf0e1f3827c877f)) (q (w 0x6fa6ebc8d51625 0x2b7a4eac23f13aa 0x105419c83d915f6 0x159c4b0892119c6) (w 0xd4c24b86470ad2 0x118c086846487b3 0x2bee5a68026821b 0x6e4671c027105d)))) (q (q (q (w 0x377607f86689bb7 0x33ba6efcddb056d 0xa6411b8bbb0436 0x377c0fb8ddb1bc3) (w 0x8fc01d8c189bbf 0x376c0fb8ddf0ff6 0x2b944a64ddb8cd2 0x7646084ddf8cd2)) (q (w 0x1fec0c18bba9bc7 0x33bc6ed82af1bc6 0x8fc03482629bc7 0x6640fb8de59822) (w 0x379c0c18bb89bcf 0x376c15787fb1bc6 0x379e43a83209bc7 0x378c0f58de105ed))) (q (q (w 0x37866ed82af055a 0x1f5c0a388750645 0xc043fd8b990482 0x377438580e10e5e) (w 0x376c0508ddf05fe 0x1cbc0a888ea90eb 0x90403686c30fae 0x8dc46a805100d2)) (q (w 0xc0443a82b1047e 0x21d66ed80a10ff6 0xac411f803b11a9 0x21d417b82fb1bbf) (w 0x288a43acddb0ff6 0xf5c0dc8c1f094a 0x2b5c6edc1f703f2 0x21d40fc88511bc2))))))))) (q (q (q (q (q (q (q (q (w 0x2b5e5e287ca90eb 0x37863e182c50f55 0x3d641080f50f7d 0x1f6442d82c51189) (w 0x34943e64de38f4e 0x2c640fe86249a4b 0x37a612682268c4b 0x106420d83ef07bd)) (q (w 0xc8c17188bc9bd7 0x26b26f6c6090b32 0xc8a6f7c8e505ca 0x37bc17182eb179a) (w 0x37c61268def80ca 0x37ce1db83631985 0x314a517ca2f082d 0x29ec0228c53890a))) (q (q (w 0x3fc18b865f05f6 0x340c2428ada8cbf 0x1cfa32fc65f1a4e 0x15846974df58ac6) (w 0x2a2424a4df79722 0x23e60f188f89513 0x93452389a10ca1 0x11645c54df980ca)) (q (w 0x191c2de8961025e 0x158442b8a470ca2 0xb0c5c24dfb80ca 0x26843188086970b) (w 0x21043fe876900ca 0x353c47e40879a12 0x1ffc62683170e1a 0x349c53d88311046)))) (q (q (q (w 0x197c5b487869bfb 0xf3c47e870d062e 0x2eec12d88570d8a 0x20c441187ff1722) (w 0x197e6938a7b03f2 0xbdc57e86870e29 0x2f1c10e863f05f6 0x7e46fe865f062a)) (q (w 0x168a32fcd2714f6 0x1e9c0708241058a 0x2fac17d8c4d10b6 0x197c0cc819d0622) (w 0x349c53d81f90ffe 0x236232fc83102aa 0x99438ac2c5142a 0x2fac17b885b0f4e))) (q (q (w 0x20c40aa819d0622 0x7e411d82411a6e 0x197c028866d034a 0x2efa50acd2714f6) (w 0x28546da8bc718ae 0x210c32f80511a6e 0x349c53d81f90ffe 0x129c53c8a728cbf)) (q (w 0x210c0cb8bc7177e 0x1b40c8484383f2 0x349c53d87ff1a6e 0x349c4218df6942b) (w 0x41432b484394f6 0x2854421831105f6 0x349c0fc865f0e62 0x374c303465f94f6))))) (q (q (q (q (w 0x16ac46284730d8a 0x3ec162870d1a12 0x208c5f582fb0f4e 0x66432f811d1062) (w 0x216c42b8311033a 0x30e411448439a4e 0x59c1e788d31136 0x78c2d58a158d8a)) (q (w 0x20c442b885b1086 0x1cc432f811d12ca 0x197c2d588309087 0x2594418885b142a) (w 0x78c398865f023a 0x1ffc50c4a1590ae 0xaec3c382fb020a 0x182419183250602))) (q (q (w 0x197c08e89650ca2 0x210c50a8d270e62 0x29e658588569087 0x125257ec3171a81) (w 0x11cc0af884314f2 0x1cc450a8afd0e1a 0x210e41888231a4e 0x378c11382bb1519)) (q (w 0x1ffc3048599064a 0x4744b28086942b 0x29e442b88430cbe 0x2b34253465f9ab6) (w 0xc542bf8b910a02 0x1ffc0fc8c4d0622 0x4744b28d5a9087 0x29ec69382411086)))) (q (q (q (w 0x285432849658cbe 0x20c442b8a79092a 0x210c08e896508da 0x349c0fe81e30cbe) (w 0x1412421cd5b14f6 0x15dc2b982fb1b8a 0x210c6938a7b0cbe 0x25966fd8b289087)) (q (w 0x14044ad86870515 0x2592145cb2d03f2 0xa2c08e825f0b56 0x15dc2b988571ab6) (w 0x208c53d8d271086 0x342432f846d1062 0x1c8c57e86fe84bf 0x222145c15102b6))) (q (q (w 0x1aec65585ab92a2 0x7e412f85610516 0x356c0a08d2714f6 0x2b342538b368cbf) (w 0x34dc0fc825b00d2 0x208e01d87528d0f 0xe0c4ad8575165a 0xf1446989611716)) (q (w 0x349c53d865f1ab6 0x158441288171042 0x37da421c05104be 0x25966938311062a) (w 0x1c543cc8ddf15f5 0x2cb417b82650556 0x34dc33681a512ca 0x356c0fc87e31086)))))) (q (q (q (q (q (w 0x205c6938a7b0cbe 0xaae12f8561104a 0x313435d868712c9 0x2084155824104ae) (w 0x15843f18d271ab6 0x2ae2155ca7b04be 0xa4413e465f829a 0x142433f851c8d0f)) (q (w 0x1aec2828ccd0792 0x7f4033803f1126 0x29ec1268a1b12a2 0x144155811d0fc6) (w 0x97c2b08d271ab6 0xab412f85611042 0x82c1e848438d0e 0x173c2eb81b103d2))) (q (q (w 0x4bc11480310b1a 0x29405185b51136 0x33344be85ff0cfe 0x208412688c514b6) (w 0x1f8427681c3104a 0x53415082bb0ea2 0xb7c53d8d2d05ba 0xaac08e825f0ac2)) (q (w 0x349c1488d5b00a2 0x210c5948687055a 0x2cf45e688c48147 0xbec41080e1102e) (w 0xb644b28df703e6 0x1a1c4218b290146 0x29ec69382bb0522 0xaac08e825f0ac2)))) (q (q (q (w 0x257a051cd5b00a2 0x208412688eb10be 0xbec1808317178a 0x47412f85611046) (w 0x349c6ad80510556 0x33da051cb290146 0x158405180a58fc6 0x28e6938a7b04be)) (q (w 0x142419189d91041 0x1414180828b0496 0x19c01f82fb0d76 0x29ec693875312a2) (w 0xaac08e825f0ac2 0x349c05280a31ab6 0x28e12f856114f6 0x197a052ccb305f5))) (q (q (w 0x208c17d41b18586 0x97c2b08d270c22 0x1f8c0c140a38146 0x7f412f81f38ac2) (w 0x28e69380a314f6 0xa2e12f85611955 0x2cac17b80e11191 0x28c0288d27055b)) (q (w 0x4746ad824d1652 0x2caa32fc28b0556 0x17fc2da812f01c2 0xa2c32f830117ea) (w 0xaac08e8d27049a 0x2ca40518d5b00a2 0xa2e12f85611042 0x384180889f025d))))) (q (q (q (q (w 0xab61268b2b055a 0x125c1b3859d0025 0x8ac1db8077092a 0x226c4b0859f11e6) (w 0xf1c2ff86050c0e 0x28c58c8cb88027 0x1de6938a7b0516 0x25b2051cb53102d)) (q (w 0x1474410428b862e 0xed41c185050a12 0xd9e12f856114f6 0x20822cec3c5102d) (w 0x15842ce459f849a 0x15844a8459d84be 0xbfa32fcd2704be 0x29ec58c865f03e6))) (q (q (w 0x105a0f9cd2704be 0xb4421c89f10a4a 0x184446b8805104a 0xbc403b813f0142) (w 0x180c44685ff1242 0xc0469680a30646 0xaac08e81f30b3e 0x349c6ad825f0ac2)) (q (w 0x4fc05d86248147 0x7cc17880a30ea6 0x1dc12f856114f6 0x7f45cd40779a4e) (w 0x29ec03b87530147 0x1de12f85611a4e 0x2684318867f06cd 0x1f8440c8065078a)))) (q (q (q (w 0x47412f85610ea2 0x356c03b8b290556 0xd9e60d811c83e7 0x32ac03b8b290556) (w 0x1dc15385f30b2e 0xb14155811d0356 0x97c2b087991ab6 0x14c483898a8b3f)) (q (w 0x136c41046118496 0x20842158a288c4b 0x2846678cab084e 0x47441282c50b3e) (w 0x356c03b8b290556 0x167e12f85610f32 0x82c26a81a51bd1 0xfd421e849b09b2))) (q (q (w 0x1254451851d0a3e 0x226c4c288f30b3a 0x23142ff86050c0e 0x205c4128b3d058a) (w 0x97c2b087e109da 0x93453d80771652 0x1676155811d1ab6 0x47232fc34d143d)) (q (w 0x2ca4155868780ca 0x16743cc482380ee 0x97c2b0859f103a 0x167612f85611042) (w 0x17fc4b083c518fd 0x209459e82c5064a 0x1e6403b8b29102e 0x2084126859d0696))))))) (q (q (q (q (q (q (w 0x4746ad825f0ac2 0x19fc28f459d8556 0x1941e289a10b3f 0x194430f481d849a) (w 0x1d443f088191342 0x356c410824d1652 0x1dc59e82ab023a 0x158440b88250866)) (q (w 0xaac08e806504be 0x187a421c0771652 0x10fc192860711e6 0x9344128b2905a2) (w 0xaac08e8d5b1042 0x158403b8817167a 0xbbc2c0461f84be 0x37e40f9850908da))) (q (q (w 0x9cc33f8515191e 0x2fc41182ad1342 0x210c402861f1a5a 0x208440b824d167a) (w 0x1dc5948d5b0b3a 0x1f843a882ab023a 0x349c12f85611032 0x7ce1c189b280ef)) (q (w 0x16d45c58a47025e 0x333446986310ca2 0x97e1268065078a 0x27a155caf11819) (w 0x24cc44c842706b2 0x27e05f89590902 0x1dc00a80bf04bd 0x35ac5ce8d028b3b)))) (q (q (q (w 0x274c2c08511043a 0xb6416b85151b6a 0x145605f895915f6 0x158c3d58af10e85) (w 0x187e03b85870fb2 0x167466e82ab1a39 0x27c28a811d0c3e 0x27e00a80bf00ee)) (q (w 0x97c155c1f90239 0x1f4439485011726 0x66c0cf84b9106e 0x145603b81a1096a) (w 0x5405f8c951819 0x187e30680268b3b 0x12a42c3825f023a 0x5405f89590b3a))) (q (q (w 0x167466e482380ee 0x145404f80771046 0x240a04fc015017e 0x17ba28ac241049a) (w 0x29da2cec6650d2e 0x2c222f7c0b70a32 0x2c8403b482382a2 0x1c940a68d249087)) (q (w 0x132242fcdab0dbe 0x482449cc1b12d2 0x5040ff88d101fe 0x227e032872a8243) (w 0x20ba464c92f1051 0x2932481c9a516fa 0x7e4280490781c2 0x2314096872e925f))))) (q (q (q (q (w 0xeda4b2c6090b7a 0xda4272496d8792 0x154357498b8a36 0x74c4ce8abe934b) (w 0x26ce0558418933b 0x25024e9c4391221 0x85c4ce8941988e 0xa640e98279140a)) (q (w 0x61c19a8a22933b 0x285646189d98306 0xad415c899d13f1 0x4b438d499d84f2) (w 0x1b8a4b2c5bd12ca 0x51c0ab872d186a 0x224446249f98282 0x287e0848ac89123))) (q (q (w 0x307253cc19d177d 0x20c2546c11d01c2 0x2b262368c7b0866 0x229257dc10b0cad) (w 0x19415648a58866 0x147427982269613 0x192c2688985034a 0x2ca6322849709b2)) (q (w 0x253c04f81050ee5 0x10cc3738015017e 0x2584594842b087e 0x214c25488d31136) (w 0x340c42b824d1a12 0x216c42b8027078a 0x2d84462409f9062 0x6ac615878c9653)))) (q (q (q (w 0x9f438a8199034a 0x22f2595c4a904ca 0xf4612683d109e6 0x24cc59d8a531329) (w 0xd0c1c9499586b2 0x34141ad8ac90682 0x214c3ff8837132a 0x29ec6818afb1a12)) (q (w 0x23cc11184a916a2 0x26141e8878d0c0e 0x378c2ff889b0c0a 0x27c3d3885b1a12) (w 0x1f6432b885310ae 0x1ffc2bb8c18813f 0x7c40d989f715f6 0x2bec41b8b4b03ee))) (q (q (w 0x340c04f811d14f6 0x10cc249409f8cae 0x214462e84f68687 0x34144168433004e) (w 0x27e442a83010fee 0x27c2af83170e12 0x340c2c38a7b0216 0x136440e8cdc8727)) (q (w 0x6dc42884d50182 0x20dc013899518ce 0x1fdc3fa87611072 0x27e4188831518ee) (w 0x27c2af83170e12 0x340c2c38a7b0216 0x27c2af8393105a 0x31dc3fb8191023a)))))) (q (q (q (q (q (w 0x27c2af8311062a 0x2bbc41643d19a06 0x9c416481d88da 0x3374264834b09a6) (w 0x119c1c1803f1826 0x77c08e84a90726 0xc842ff896103a6 0xaec18b870902ae)) (q (w 0xf4416c86db103a 0x2154188831518ee 0x27c2af83010b0e 0x64453d8d030216) (w 0xc4418a8c770fee 0xf4604f855f1a06 0x19ec0fb810b13ed 0x21542c38301103a))) (q (q (w 0xc4418a8c770366 0x157c1e88a7b1a06 0x2fc52f46db813e 0xf440d986db0dc6) (w 0x27c2af831518ee 0x6421e8cd030622 0x31dc1e887f70726 0xc4404f855f062a)) (q (w 0x26a441643939a06 0x337405389d10a4e 0x29ec42a827d143e 0xc84301888d0622) (w 0x55c1c987a30586 0x27c2af83170e12 0xf4668185870602 0x27c2af843f1059)))) (q (q (q (w 0x1b6e04f855f10aa 0x6ac40ec4d10f19 0x149c26c88d9034a 0x1b6c42a89110aba) (w 0x243444683d1023a 0x55c19085ff0c06 0x161c18084a90586 0x1e8c68183170e12)) (q (w 0xf4604f855f0726 0x4245538be50ad9 0x6ac26c881c8db7 0x223446c855d034a) (w 0x149c2ff8603121a 0x12a40a389110642 0xb1418b87090602 0x27c2af83930f46))) (q (q (w 0x2b8a40ecd030b0e 0xc04236882d02be 0x340c18b87090b0e 0x3372429c09f0abe) (w 0x29ec08e881d0db6 0xb1442983110fee 0x27c2af83930f46 0x20b240ecd030b0e)) (q (w 0x370c02886c11aca 0x27444b080a1027e 0x244419085270bfe 0x20741e886e30602) (w 0x29ec55383830212 0xe4c3d182c510a6 0x340c2c3809f0abe 0x25c023811a903b))))) (q (q (q (q (w 0x169c2c88c510b1e 0x228c24983691986 0x2cc056855d105a 0x27442d9888d11e6) (w 0x1804301860719ba 0x207429385490a8e 0xb145ee89110642 0x1fd43b0883910aa)) (q (w 0xc5c38485870602 0xc4418a8c770386 0xf441c987a31a06 0x1252023c09f0abe) (w 0x37546618617077a 0x17fc30385b511e6 0xb1421e843b0642 0x1d8441c882d10aa))) (q (q (w 0x1c242c383010fea 0x11c1c987a3062e 0xf46681809f0abe 0x149c260864d13a1) (w 0x1e3468384db0a46 0x180c436888d1662 0x10cc19080150bfe 0x75c4288855058a)) (q (w 0x31dc2c383010952 0xe4c3d18311062a 0x11c215809f0abe 0x20b41e880511a06) (w 0x642023c09f0abe 0x11c66e81091696 0xc5463b87f714f6 0x27c2af83930622)))) (q (q (q (w 0x30bc54680479a06 0x157c68183170b0e 0x28460d41d7813e 0x119c5f2871287a3) (w 0x17fc2da81d704fa 0x214436d8bf519ba 0x30bc023811d0aee 0xc4418b85870726)) (q (w 0x1fdc6818a7b0602 0x281a023c09f0abe 0xb140f18cdd166a 0x29ec3d187870db6) (w 0x215402387f71a06 0x157c4288587023a 0xf4412f41d7813e 0x97c2da88d284bf))) (q (q (w 0x2cd412fc24d078a 0x161c416885514f6 0xe4e04f855f10a2 0x1a4410082190b01) (w 0x26d455382f9008a 0xe4c66e810917c2 0x340c53d811d03ae 0xeb413d41d7808e)) (q (w 0x119c0f586910b02 0x80617d82f908ca 0x75c100810b0cf5 0x157c0238d0314f6) (w 0x1fdc0c841d7813e 0x7ac63b809f0abe 0x157c681878703ee 0x12a430f8047013e)))))))) (q (q (q (q (q (q (w 0x27c2af882d0fee 0x4241678ab68403 0x1fdc681839319ba 0x29ec023809f0abe) (w 0x1e3210cc201023a 0x89c45e81a5155a 0x78c46285ff1136 0x8643d18787058a)) (q (w 0x57c100811d049a 0x75c49984850e12 0x340c41b8a7b0952 0x21442c380470fee) (w 0x27c2af882d10aa 0x55453a8cdc83af 0x1fdc6818a7b0282 0x157c4168587008e))) (q (q (w 0x2cac35b4201813e 0x11c6818223049a 0x1e8c0ce885510a2 0x2ad210cc09f0abe) (w 0x30ac3c684db078a 0x21442548715034a 0x27c2af8855058a 0xe4e4a2819484f7)) (q (w 0x1fdc681827b04ca 0x1e8c0cc882d008e 0x9ee2c3809f0abe 0x9045ce81f70329) (w 0x157c3fb804704f6 0x86408e8d03013e 0x8062c381d70402 0x75c10082730725)))) (q (q (q (w 0x27c2af87f71a06 0xa7436e4047808e 0x122446186b71bb6 0x27e188819d008e) (w 0x75e4078d83082d 0x207c39680e90259 0x24840eb8c751826 0x55c19085ff0b6a)) (q (w 0xb6437183170e12 0x6dc42a83d70576 0x28410b8c770602 0x1f5402382f3133a) (w 0x15c429e41d787aa 0x75c0238201894a 0x1c4c10b8a11013e 0x15c464d41d785e6))) (q (q (w 0x19ea0ebc04703ae 0x16d4096872d020a 0x55c05083210bfe 0xb640e986e31406) (w 0x11c50280e10576 0xf5c0db82008433 0x1f5463b87090432 0x11c0eb8315062e)) (q (w 0x8d204fc301013e 0x19ec023810501fe 0x28120ebc09f1076 0x11c04f81d717e2) (w 0x122450a409f8fee 0x27e023809f03af 0x80651080650b35 0x86660f81871445))))) (q (q (q (q (w 0x51c2d8427b808e 0xbcc25a81f08727 0x6dc13d804703ae 0xa7c25d8abe83e3) (w 0xf5c0db81f10a7a 0x11c0eb821705e6 0x75c46b8dc683e3 0xe4c391429f8a7a)) (q (w 0x15f423386ff0f96 0x129429e829f062e 0xf4022811d03e2 0x15940f182f303ee) (w 0x75c05081a5013e 0x11c1eb82b504f6 0x1e405f817083e3 0x25bc25286bb0a1a))) (q (q (w 0x4740e881d5036e 0xc5411a800b0f96 0xd4391881b0622 0x254447f810b0076) (w 0xc0413d81f1140a 0xf5c15a80a103ae 0x27c2b282df008e 0x1f2c56b8de6806b)) (q (w 0x5c618080798e46 0x19cc3a181471bcd 0x23fc0b8810b0ca6 0x38418082df12a2) (w 0x159402388c3140a 0x28401a82bb013e 0x7c60fb89d882e3 0x1c8c3e588bb0641)))) (q (q (q (w 0x47438980c518ea 0xd415d809f0aca 0x75c17983010142 0x50c0f88171008e) (w 0x11c0eb831702e2 0x7c64a08abe818b 0x274a13dcdc70a79 0xeac3e5882502ae)) (q (w 0x15f44da86ff100a 0xc0402385450a66 0x35cc2ff429f862e 0x20940ab83210872) (w 0x1bfc40283ab0f96 0x17fc4908d5c8727 0x1f2429487cc875b 0x5045ff83ad0642))) (q (q (w 0x326c1ea83930276 0xf4022827b053e 0xc5c06280c113b2 0x28415d809f0aca) (w 0x7c416c82f30602 0x5c40eb8299042e 0xb72062c035008e 0x42c10c41718886)) (q (w 0x11c0628a03133a 0x2ee418a8d2e842f 0x80408e42199186 0x78c39181a50576) (w 0xd450181d30432 0x15943e58047018a 0x2b42100c217013e 0x7ac0dc81f1094a)))))) (q (q (w 0x11c0628a0303a6 0x55440b41eb806a 0x7ac39187cb0402 0x280c0e982170432) (w 0x27c2b28035018a 0x2f3c0b841eb808e 0x41410c81870a1a 0x26740e981eb0212)) (q (w 0x159401a80c51406 0x1eaa01ac047013e 0x35e44f8409f8f02 0xa3a062c5450a86) (w 0x1edc3df87b502ca 0x1718f5a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073931),(7,79174098608143),(9,436939176443989452683625968299425346494478),(10,1753174),(15,15053002578592818323462),(16,8560262138234951303304),(17,62870636635067122243977356),(19,15436537953),(22,747805852612901954708832616486),(26,128655411306674),(35,1982698),(36,3735528645998027023593271840337698645522653198),(38,8633859946850014077069),(39,111611974123661),(59,1982682),(60,539789615454090085661369647126),(61,62870046285209169762017416),(62,11806461178465904492561),(65,708186330525489717430808944659),(67,4908887852159544993417487802818591),(68,788217906391629969),(69,465561775529117575924051373723523234676770),(77,8117382631936224346265),(79,15704997952),(81,1058449279075737739),(82,65893393987035604224016527),(98,40712536556049435384065276093260832790),(109,66497856869826268782346380),(117,711654509138894875),(118,133605495619799),(120,117570471175457090184601610),(122,981886980864598043),(123,1825580289944514897476308764278790),(134,8117553796211801309340),(135,4665484076496396484734407330234390),(140,19647258394225192691089440),(142,1425454),(143,10201727009),(144,8117409652433872838689),(147,7932924206644854997131),(149,1967611635298214628990811881299983),(154,5866758253904959512715),(161,86871888822305),(172,824246153520562329),(177,15705350362),(184,3772827802226350539620483458080790),(185,14630649915),(187,842260551895695388),(191,194621209395299),(192,13020487818),(193,13020520586),(194,102266796671155),(195,1859722),(199,14905419600110310195234),(200,13020504202),(201,13020536970),(202,13020602506),(209,107214464712872),(214,711654512695713825),(215,10847144907794660253702),(216,2398324455051618361358),(221,100067236446375),(222,1589827299216908370),(223,126456052383911),(224,126456052433063),(228,222109201236019),(229,842269899086766219),(235,133603280773303),(242,11142099159290017587238),(243,91282533294879697443012622),(244,10994736881380184383498),(246,73448995856160252103032896),(249,120402764980251),(250,1058472916629209118),(255,10604478497),(257,8633913992245169733770),(258,1053944579064422538),(259,1058472370967634059),(263,29319845686869884500394006),(282,601707774764319385980985639051),(292,134704872964250),(302,981870487184031777),(303,4442300825828269716413153141850143),(304,3023159),(307,123617129618052973334986786),(309,11437247068317056942099),(310,10847144907794660253719),(312,11289920815357093109778),(318,133053122248883),(319,8929264587446643253417),(325,102816283877533),(327,1349350272047792569611518550783156927389179926),(330,102815008776312),(331,8966135553749580988598),(341,129205167022126),(342,463043376060961994285355622414),(357,11806208973589042167833),(359,599229174639565999459586490507),(361,120410617389210),(362,73148683042805687247913099),(365,127008761364646),(390,247606446115881701997610811420),(391,6973711525362110013470),(396,14631256176),(397,8117346603139205382289),(413,14794739153262386675778),(415,981886983952146465),(417,12987052816778924843040),(423,2069053383298060412922936460328966),(424,465523393786755840861655188370248951742470),(426,85769423659067),(427,12027736550504451858438),(429,14362935495),(430,15436677319),(434,891425031574052344718489354278),(435,1288125153087315990),(439,13577348635934797389872),(441,1094495120404390089),(444,837753099548024890),(445,1094502817254269082),(446,34155733486820580227538966),(454,12175328519691929477130),(459,119860459298954),(460,1053962723422060682),(461,96768432914478),(464,1616854395612930118),(468,1094495120068591770),(469,128657491427352),(472,1058467422225785007),(479,15053052125886106181698),(481,8080642294215360282803),(489,3247018815225808371782),(491,1094477526137757862),(492,155185875094005305429377068496044394020887),(493,4766908521144122233101272555454486),(495,12470512453668838203410),(497,1090000317205160075),(500,119861130461395),(501,133055269994707),(502,14631256128),(509,16617236399593237087901235419493253126),(511,1094503917571219669),(512,16376553667),(515,11806735945873540644896),(517,1035927977369919527),(518,2941263),(544,2434136767347830231678982132613144),(545,133605830910133),(547,14564376781),(559,1884256),(573,247616118703174372530829410332),(575,8412710713539151020189),(577,55497419007053436558229601451265015874),(580,1094478076094898315),(581,963870386419859479),(582,846779546028187787),(589,32947139713123221101887532),(590,1058442681200525451),(591,124807187751090),(592,1058442130840871051),(594,15705358563),(595,16242229475),(596,16242262243),(598,1035914782559707169),(610,31435871654537908059422734),(612,1504242962169978911),(615,1044962122311319752),(622,1058470169058599051),(625,931039717331005828323848421448),(626,297137347494716231541116469282),(627,299615645646426766220475121711),(629,15638003880),(631,87421711687819),(634,842270998598623371),(635,792351447766887042228163149856),(636,4169401058205423108110),(638,15906463915),(645,133055269781593),(650,747675611052908593),(652,1292580927314640918),(660,542278793642921171429886263318),(678,1675403390463148084),(681,134706416484532),(682,7464798280505647068122456495882272),(693,604181234260745436960469147680),(694,8633950027639795433610),(705,14351864145614343323654),(706,36573843362457421347078166),(708,14315123789751604543522),(709,2312442300355490579888528234397714),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,1508763056686546982),(714,1661864000654606384),(715,3514655),(716,3547439),(718,130568453148416927244681254),(719,1945617168411000880),(720,3514641),(721,19647110820264355939172366),(722,3318037),(723,3350805),(725,6899870501473763860570),(726,3514649),(727,3547417),(729,3416349),(730,3383583),(733,12214599737),(734,3547423),(735,14499591230488700059682),(736,14647165183078376472610),(737,14794739135668052885538),(738,14499591248083033849922),(739,1783488131715776570),(740,1396207697397170198),(741,10884029392041627942946),(744,1292595221972615200),(745,3186987),(748,1801504180029521972),(749,10551974489564368805902),(751,3481903),(753,34155991687194967395319822),(754,3186995),(756,282270278373146871828672757766),(757,35365286459710967164330002),(758,1589801458478759958),(759,26297162157928485549760526),(762,3547447),(763,1035946124278677616),(764,3383611),(765,14631256202),(766,1130563),(772,3547457),(773,107295856132375647535620130),(774,1040455771757142191),(775,3187015),(776,19647110815764054913835025),(777,3252579),(778,14942313105852063088706),(779,15052993570294320398402),(780,3252585),(782,411078048925814595148352666896638757109794),(784,3187019),(786,981851246267523162),(788,1860048775021150278),(790,3481935),(791,3514703),(794,29319845722928921377816598),(795,7158183480144327598234),(797,3514711),(799,129206173704365),(801,1089973926376063130),(802,34155991763778153507848224),(807,128657223270486),(809,10604331038),(810,15436169318),(811,16241475698),(812,36574175471427282584993817),(814,1589895470011703334),(815,4103500470843171170172291728889250162424479778),(816,1400676665629884454),(820,1130608),(821,127558851551271),(822,1058448728514674830),(823,122406174417886809864421391),(824,87971601793039),(825,10470113308),(828,1040456873416392902),(829,15704604778),(832,3383667),(835,11677196303),(837,1876106),(839,511822898926746058105587992600947309428764),(841,74055672636498179599646886),(844,4316911943906366947368),(845,1053963273782313164),(846,122408203798455938494070850),(847,11437508310082001494038),(848,1026919683100868776),(849,986403780672577675),(853,11806208973589243494429),(854,8560329705972183711912),(860,4665484102188652763256395961466894),(870,716158662616424472),(871,1089973376687325334),(876,299615645461932316530670166048),(887,65893393987040003142959260),(905,8633918497494601515146),(906,36572404367797585294180384),(922,1441253589946597408),(923,12322934004627232448586),(925,12214943798),(927,12483379258),(929,1130560),(931,57128054056024804384047118),(932,1445717610041311280),(933,34156139261156903793066016),(934,14508844018487257410486286),(935,963869287847886934),(937,14630862938),(939,1130592),(941,986406528176349339),(942,8966144560947828834443),(943,86441553801710807428620317),(945,11437373169657520111647),(947,1094503917571195046),(949,2951812335760220307470),(951,1130616),(953,100953275899622720009322576),(957,767592344306962147308412084274),(958,15705260128),(959,1094503917570941109),(961,129207784661197),(962,14462706746241732370438),(964,601708682971479263127449272524),(971,15704998026),(984,963872582959571002),(1014,2730433392477196206094),(1028,8966135553199758074039),(1029,8929061902373466005673),(1041,4169256927621567135761),(1057,1089986572102099103),(1070,1094495120471548102),(1071,10604445729),(1072,95665095319569),(1073,95667176218673),(1074,1504264404458881094),(1075,986395533261389980),(1076,1058470171944280203),(1077,16241868864),(1078,3383655),(1079,83572547919905),(1080,842260551895359521),(1081,2629919),(1082,102816619552880),(1083,26599578080260235488075790),(1084,31133049948863736691679246),(1085,126451421356128),(1086,126454038577241),(1087,69518842983037269615321177),(1088,16241868938),(1089,10201464921),(1090,1589806406348177440),(1091,2941215),(1092,8782530966338704686193726175051807),(1093,103366643826715),(1094,3449209),(1095,4766930814040091064588401508540555),(1096,299616552525263421529146122272),(1097,2730433400723600564246),(1098,837722313356206107),(1099,1094503917638443206),(1100,8412692696941886718105),(1101,3383599),(1102,1544752266454679566),(1103,1035914782559297551),(1104,36574286124865180886564896),(1106,113643491678320666228826199),(1107,842260002139545633),(1108,11843318655411846119453),(1109,702637414682206241),(1110,36574175493948582075834438),(1111,36573843430029008950460454),(1112,85771571437601),(1113,3481959),(1114,3088695),(1115,1058466873409683661),(1116,127008761233513),(1118,11142297321521979711530),(1119,819740898450939932),(1120,71635164107590728847581198),(1121,1094478076094898346),(1122,11806425149669892284448),(1123,188030850195478),(1124,15369224225),(1125,15839617219),(1126,14631256171),(1127,990912328101912715),(1128,10604380193),(1129,1020099166546597742856454406176),(1130,13020586122),(1131,968374535870169230),(1132,11437526296992653131814),(1133,13577348635934796931113),(1134,436899746356125713),(1135,3023207),(1136,36574286196933771651383344),(1137,86870680412193),(1138,14508844018487257410519054),(1139,1044962122311065646),(1140,32237572141711397921716574414310727702),(1141,19647258394216945615552526),(1142,1585333046042394656),(1143,14362427478),(1144,12215115830),(1145,3514721),(1146,2892097),(1147,29319845686888028321480733),(1148,6309146801864008130574),(1149,3449143),(1150,3579078221848289452046),(1151,86322065391674),(1152,837756952402681914),(1153,1179729),(1154,33853022344527157685223464),(1155,102815746203675),(1156,564566551271195428713596698780),(1157,14765744323),(1158,3383607),(1159,3288653839),(1160,36574286084320138514333728),(1161,2629943),(1162,2398324453952576544793),(1163,2810167),(1164,16926990828142991851642902),(1165,3449175),(1166,2810143),(1167,26599578080272879938953242),(1168,3383639),(1169,3088727),(1170,2547999),(1171,8966153550553756844182),(1172,1292563332980850710),(1173,1288047087694561297),(1174,120409073991837),(1175,1062978719843836079),(1176,1040432131183337622),(1177,1026942225773822146),(1178,117659958714422),(1179,12654903332112488210463),(1180,981870487184056384),(1181,14315123807345938333762),(1182,8080642281021287686286),(1183,26296202859679909463449626),(1185,16309330098),(1186,103366643826827),(1187,1589797059895279630),(1188,29319845722916825407553568),(1189,986391133402873998),(1190,842270998598467723),(1191,118209782136970),(1192,102815008776282),(1193,8670811988390934077609),(1194,788217356300238987),(1195,842269348257251467),(1196,14430003350),(1197,1062978718233223343),(1198,1094504467595583658),(1199,19647258394225192422604814),(1200,3383631),(1201,34155733468821026131673119),(1202,130872049396638320183951382),(1203,2941271),(1204,2744607),(1205,15705260218),(1206,1504264402646474766),(1208,1040432130981970062),(1209,8929210537655118815371),(1210,8929061886975671803965),(1211,842269348726947979),(1212,15503745190),(1213,13208413754460270542886),(1214,19647110820264355939139598),(1215,8966104026349407748235),(1216,13208332681419566800943),(1217,14508844000472858901004302),(1218,3481969),(1219,436896997509955606),(1220,873801142785794205),(1221,500915584819737903047902408737638804979746),(1222,716158662750707862),(1223,968361341596418201),(1224,12416630957),(1225,8486484158686758821927),(1227,103366643761203),(1228,767579650770084912868771586086),(1229,1544801199621603384),(1230,1094477526070411414),(1231,16624574905800796888285198),(1232,71946493676246668789299004826024402958),(1233,2028404384168011861222355525255174),(1234,819734300642762767),(1235,13872496542212319518776),(1236,13872496542762679066649),(1237,128649974456375),(1238,19647258394225192691040270),(1239,1441255788969918496),(1240,83567246254135),(1241,12617969311017995788313),(1242,990912328639144095),(1243,986391685037965469),(1244,13872496542762075086873),(1245,13208332681418425950255),(1246,1042418959786412277015595376678),(1247,129207784136843),(1248,129207784038539),(1249,1508768004556062768),(1250,129207784399021),(1251,711635265403674654),(1252,13086695479),(1253,8412701701392228221122),(1254,14564376775),(1255,279794095952431733781381193750),(1256,19647258430258388293386262),(1258,1035927981598785678),(1259,14698438810),(1260,1094477526070550666),(1261,96720965453179301778620448),(1262,95667175825457),(1263,79169199677487),(1264,1053963273782313099),(1265,57124143269711187126960142),(1266,1094495120404332698),(1267,3449191),(1268,8412710711340798935190),(1269,118211594494102),(1270,120410617782426),(1271,14497276099),(1273,31435871654542306642878486),(1274,1693488158186733624),(1277,1035928531555958934),(1278,26296534923593984359268377),(1279,720663361889640587),(1280,86867861430287),(1281,1094477526070509718),(1282,1094477526070542490),(1283,34154552733070276901994527),(1284,12987016787981636993041),(1285,4169450606599229636640),(1286,1094495120471548054),(1287,129207314784410),(1288,1053937981860438159),(1289,8670987639222433071242),(1291,19647110851799450076315670),(1292,106664977424522),(1293,106664910119050),(1294,26599578134303431016529942),(1297,1094498968359362743),(1298,7674638245172531699743),(1299,16926990841650492131688462),(1300,299615645461891771489036132384),(1301,986391685037965471),(1302,4169401060405654667278),(1303,29319698144469983294652438),(1304,29319698144468883111936022),(1305,8412701696994047139994),(1306,134156727500883),(1307,29319698112917294823981078),(1308,29319698112917294823981070),(1309,10551803340134145040406),(1310,1062970472500002995),(1311,968361341327909006),(1312,1099011914909311159),(1313,1657386792527863856),(1314,986376289995956366),(1315,1585329197751697440),(1316,819741997224288271),(1317,3579064711052293357600),(1318,102815746965565),(1319,100065759207481),(1320,1657386792527921249),(1321,990912328303599755),(1322,1585333595798052896),(1323,121508585685146),(1324,1860035030454779974),(1325,34154552733070276633559054),(1326,12323397936960361390094),(1328,34156139369260889183813712),(1329,1040455772025569327),(1330,123616834470152191827386402),(1331,4169450606599229489222),(1332,12323470003356264169486),(1333,10551929453568162258970),(1334,289712427268365160154757873716),(1335,13208413754460270772294),(1336,824256049930616982),(1337,127005875232906),(1338,8080547705979137163423),(1339,10551929453568162258958),(1340,1089973926376087722),(1342,96718234826095207838384153),(1343,500915750973232424705161973518060919259202),(1344,36574286156395326617550880),(1345,1508759207657734176),(1346,3579082725450802528270),(1347,128657491673142),(1348,106397794988027802357596174),(1349,11437373169657520209951),(1351,8966176086144348250251),(1352,103916332564659),(1353,36573843362462369485094944),(1354,133604757094517),(1355,127000640020519),(1356,13577312603837364265008),(1357,7626485626920758319577906935300162),(1358,13577312604388730609711),(1359,4169450606599229603872),(1360,12987052816778589241376),(1361,85772108242972),(1362,2271889873848535090615370587144226),(1363,990912328102273183),(1364,4169432588352093552672),(1365,87971601793047),(1366,127008761258150),(1367,1058466873409683595),(1368,120960976511003),(1369,120960976576587),(1370,34155991687204313848217632),(1372,16926990841650492131713038),(1373,824246703410585742),(1374,100957333674372041076719688),(1376,716156463458951214),(1377,968376734893449369),(1378,2744641),(1379,990912328639283339),(1381,1094504467595583690),(1382,1040428282691272873),(1383,133605831139541),(1384,133605830860978),(1385,7896026206101379940494),(1386,1012735900393173226457181380626),(1388,1058466873409265803),(1389,1058466873409249419),(1390,127008761200778),(1391,100957481266341228285886534),(1392,8966176092744169619654),(1394,102815008776304),(1395,14352192925980401221638),(1396,69823878793458374996975810),(1397,8966104026352293486731),(1398,133603750527158),(1400,1058466873409495179),(1401,8670987616130876784779),(1402,1058466321506058379),(1403,129207314636939),(1404,100062068351030),(1405,1089991518897528946),(1406,102815747006621),(1407,12215058489),(1408,119859251167286),(1409,873801694353678493),(1410,12323465468970580385872),(1411,123615100291544634567647238),(1412,56523849616816649693036575),(1413,133048558297169),(1414,12987327536355925737504),(1415,1053928081825996833),(1416,819742553087795254),(1417,1058448728716075162),(1418,1094503917571096746),(1419,67132504457827065467285634022837059613),(1420,1058448728715944075),(1421,117269494144196338226946082),(1422,128657491476510),(1423,11806425149670160793647),(1424,986403780672577695),(1425,851283146058317978),(1426,102816485294234),(1427,819754099772031030),(1428,279794095989347741577211330592),(1430,1058449279075868826),(1431,792340264944765192415425789984),(1432,1044962122311000233),(1433,12214255646),(1434,128649974259743),(1435,8670987648018593210506),(1436,10551947455322220896270),(1437,8412701701392093954202),(1438,981871586695659553),(1439,571996609764109550677930729494),(1440,1094498968359354550),(1441,8633913992245169840270),(1442,126458267320470),(1443,1094498968963571890),(1444,411078048925822023393198867443441444667426),(1445,8929066404873044705419),(1446,1040432681274695830),(1447,106664373108874),(1448,1040455772025569454),(1450,120407194820704),(1451,1040450824424702118),(1452,69823878766432928203858114),(1453,129207851409579),(1454,108207346902780901425987648),(1455,11031603344631304355874),(1457,1040450275608436886),(1458,120410080534685),(1459,1053921484755968033),(1461,133055739773139),(1462,1035927976296177703),(1463,73450656243286815922471066),(1464,87421510402063),(1465,74051170959814380025741344),(1466,129207784546474),(1467,119859250970654),(1468,1504258906229702670),(1469,1657386792259026961),(1470,79172421288017),(1471,12617969311018801094687),(1472,1062978719844090060),(1473,837756402579406875),(1474,19647073926776208520060942),(1475,120406858768467),(1476,26296202859679909463449614),(1477,1504264404458881038),(1478,34155991790804699544371238),(1479,86865713946639),(1480,1089970077414260850),(1481,1089973376486047912),(1482,986391134678106271),(1483,86871821648015),(1484,873795096478564507),(1487,58639802166859630602739885),(1488,1035914781552861214),(1489,128653464518689),(1490,810742502202261534),(1491,842270998598467648),(1492,98967590600768),(1493,873797845257543823),(1494,96217938911296),(1495,36574286124867380446691360),(1496,102815008776256),(1497,1094503917571063974),(1498,126458199072832),(1499,1094503917638443174),(1501,101716571013289),(1502,289712426013869455805281026054),(1504,121510397894811),(1505,1860043276859138130),(1507,129207784300717),(1508,842269349196808334),(1509,87421577068602),(1512,1585329197751664672),(1513,702645111263797276),(1514,981868288160776281),(1515,3579082722149448949774),(1516,96217938911248),(1517,120408000118922),(1519,968374535870095503),(1520,986391685037899935),(1521,846779545021571211),(1523,31133418919791602235080726),(1524,8966104026349072146571),(1526,15369650290),(1527,1058470170803527855),(1528,106665178685611),(1529,6899875013319661330462),(1530,11806425149670160719904),(1531,129758144512139),(1532,990912328639144093),(1533,1094503917571219657),(1534,10201276503),(1535,14362542169),(1536,5829855740962542395422),(1537,206716307021912),(1538,133605830877365),(1539,13208337187767973240879),(1540,36574175471422336863240230),(1541,986394982230515867),(1543,1094503916765896843),(1544,96768768655499),(1546,15705260096),(1547,873801144060993707),(1548,873801694353678490),(1549,1288055334098952214),(1551,14161338506),(1552,128653061865505),(1553,8966176093294126874824),(1554,15200626076826045120544),(1555,702614872478982169),(1556,873795096478441611),(1557,127008760987814),(1558,1504313883556061198),(1560,15237555602568321359910),(1561,1062978719374221482),(1562,824246703410593945),(1563,8707921672960638042284),(1564,1089950282311655439),(1565,1089997561312190569),(1566,1053968764226060393),(1567,98967590600824),(1568,8634098664021563957402),(1569,86867928817694),(1570,968375087236792473),(1571,124806650757288),(1572,8412557571359201657000),(1573,13872496542763753201720),(1574,8670843516337842946223),(1575,1099011914909573335),(1576,123615100178952994481725446),(1577,120410080764061),(1578,1058466323049701515),(1580,112736502093620529255030818),(1581,8523220017004298854539),(1582,1445717609303179296),(1583,2398346971401226027025),(1584,571996609764109550677863374870),(1585,819734301381173264),(1586,1040432681274720431),(1588,1040455773099319465),(1589,4464580488031405129753),(1590,8523364137141049614495),(1591,8375664084311025746090),(1592,96720780832567248749453344),(1593,102816485359770),(1594,1094495120404078731),(1596,981870484633411611),(1598,15704998003),(1599,1504246260704862239),(1600,118761685925911),(1601,119857237540957),(1602,963869287847886937),(1603,69518842685763405895426071),(1604,1035926881885814886),(1605,1035927977906790439),(1606,8966144560948835467414),(1607,13577312604388260847663),(1608,129207314825355),(1609,2398346975798534291481),(1610,129207314276491),(1611,1771099121151472033814),(1612,9664077871),(1614,3579082722150455705617),(1615,13577348635934797389921),(1616,2373324208112046637570627813646370),(1617,7158183480144327598237),(1618,6510223424),(1619,79169132552207),(1620,75870664663065),(1621,119857371365409),(1622,1058466321506099357),(1623,34156139337732941200875552),(1624,11142545051387255144486),(1626,648575525241348134),(1627,119853277724753),(1629,34155733486830477442932768),(1630,1292595221972467726),(1631,1945606172422307854),(1632,127008962429102),(1633,123314123386407213708361757),(1634,10551803340134145040398),(1635,86869472190497),(1636,16617317571321613030285861654378921990),(1637,85769423691809),(1638,1072111387911702669827462397966),(1640,102814874558560),(1641,16926990787607296603275286),(1642,10588822942266880737311),(1643,6863008500583537827867),(1644,127008761364519),(1645,12987327536356194172960),(1647,13023883245182758805518),(1648,113647623771502378138214455),(1649,15436537968),(1650,113643491624268673533354039),(1651,15705260144),(1652,6715425585332478287929),(1653,810742502202245148),(1654,14630518843),(1655,98967590600816),(1656,65288783422209257534333078),(1657,1396214294466838550),(1658,36574175471427285001044000),(1660,12483190848),(1661,819741997962543137),(1662,1026919682966642856),(1663,1058466319626903691),(1664,1053944579467083944),(1668,16241279009),(1669,15704998008),(1670,128655343992862),(1671,15705260152),(1672,126458467803238),(1673,128658297274470),(1674,73450656238788712510881960),(1675,128655344189494),(1676,1053944574902657067),(1677,837756396002205711),(1678,133053390503966),(1679,1855545175393894432),(1680,83570400698401),(1681,1099011915513651410),(1684,711652310518341665),(1685,119859250921496),(1688,126451354099783),(1689,837753100084912186),(1690,264949394984034486422730194972),(1691,1058448728514699406),(1692,1035894442332856384),(1693,1585350638228439072),(1694,981863889644150799),(1695,11142815284410213326886),(1697,15704998000),(1698,31133086873872682381991961),(1699,128658297012326),(1700,1053968769124851783),(1701,981886985429156008),(1702,8523418197380820164758),(1703,133048558166097),(1704,34155733468806181718056982),(1705,1058470170803527819),(1706,1026919682631073959),(1707,1058448728111824942),(1708,8043618117555973234715),(1709,16242131008),(1711,1950076232918024206),(1712,1040455771018895529),(1713,986376289995858059),(1715,73148092724462484783751307),(1716,8043483056850581823504),(1718,34155733468816078933450784),(1719,102264246001680),(1720,102264782872600),(1722,128655343943704),(1723,119859250855952),(1725,87421711687776),(1726,1053959973032362073),(1727,1026919682966651047),(1728,12322934004626560786446),(1730,1040455771018879144),(1731,1040432681274704047),(1732,1094495670428688586),(1733,126458468450406),(1734,16241868896),(1735,12483190896),(1736,14362214489),(1737,12483231859),(1738,1040455770481959054),(1739,117660227149882),(1740,15704260667),(1741,15704997984),(1742,13208765039629923311714),(1743,12483125344),(1744,68915671611061580860604555),(1745,73450324183873591472152715),(1746,1058442681200550027),(1747,299615645461891771488432029721),(1748,1040455772025577647),(1750,26297162157915291007500302),(1751,1400667868462891030),(1752,788217355561607201),(1753,1360182748199043086),(1754,68915929865478614002499726),(1755,837753100084658209),(1756,819738700904136727),(1757,37887460552264118937349469844904599566),(1758,1585388571379499040),(1759,34155991687204313848209440),(1760,792352656692724705340707766304),(1761,788217356233130129),(1764,4746613740603850056077746822660248),(1765,8486322025807343861928),(1766,12987016787981905428497),(1767,2312442301262406305528384630046738),(1768,1058466322714157231),(1770,8296213649545309759541139105619982),(1771,8670843515787281645706),(1772,31133418919791602235424800),(1774,102814874558576),(1775,58639654565881044645666967),(1776,102258474164279),(1777,96722994613019821327376416),(1778,6457135138404014801035),(1779,19647258430245742634549270),(1780,11142342363015744405542),(1781,846853145309220564801958363154),(1782,1072087206259336866963938205728),(1783,2398342468351690014751),(1784,4169256927072885145631),(1785,67797402357455656915712730255245680654),(1786,12483379315),(1788,18777373921610477222286556799281922079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21444168c21051d 0x5c42b388390fea 0x28429081b9023a 0x35d404f80c11afa) (w 0xacc68582b50176 0x14f20f5c035008e 0x7ac25280c5818a 0x35d46858d7d05a2)) (q (w 0x28406080bb002a 0xd4023809f056a 0x50452d885083d7 0x4fc09c856700a2) (w 0x6e408e8c0b02e2 0x15445688401094a 0x69415781d305ba 0x11c4b5809f0a42))) (q (q (w 0x32c0f582bb006a 0x153462c8aa482e3 0xb2c18281f187fa 0x30841908325019e) (w 0x11c29087bd0ec2 0x8061af80cb013e 0x33c106828d03e1 0x1ac20f8c321064a)) (q (w 0x7c40a0816113fe 0x157410085670e7a 0x16bc346855b1806 0x148431e89210c12) (w 0x25ac083809f008e 0xf541d441f186be 0x41c3ae81f1082e 0x7ac15d84b5030e)))) (q (q (q (w 0x5c415c80c1002a 0x12f401a804712d6 0x30400a80c5094a 0xaec02381710572) (w 0x2d940ba40c583d6 0x4fc09c803f00ce 0x2b4420081871816 0xae40e982dd0aa2)) (q (w 0x7ac023803512d6 0x3046be80c482e3 0xd406581710142 0x10cc6cc8d96818b) (w 0x25fc4a74171802a 0x2ec4b5804702e2 0xf9c6a684a482eb 0x302c12441f1968e))) (q (q (w 0x11c29f8543066e 0x79a100c03512d6 0x41c09a811d16e2 0x14f425281870372) (w 0x1664346855b0a8a 0x7ac15d863d1242 0x2ec15c8175034a 0xd44b580c51aea)) (q (w 0x132c01041e7808e 0x842b7853c8043 0xfc06a80d708ce 0x4fc09c81350eba) (w 0x2ec15c8c0b1436 0x79c20a834b1a92 0x54100833507aa 0x34040cf817503e2))))) (q (q (q (q (w 0xb6405d82d70572 0x11c4b580c51aea 0xd468581eb006a 0x1cf43d680f68043) (w 0xac062c0110226 0x20c06880cf05ca 0x16f42d783210262 0x287420b863d0c12)) (q (w 0x3da06ac0a9029a 0xac00881130e7a 0x20c06880cf05ca 0x16f42d7812d0262) (w 0x342c2ad89110d2e 0xf54196853f0a8a 0x112c02380a901aa 0x84686814d12d6))) (q (q (w 0xb9406240a9806a 0x4c406880cf0052 0xae40508187025a 0x1a5c2de85af0106) (w 0x342c0e9855b1222 0x14fc2a2829d05ba 0x2a400a8b4707ce 0x112c023809f029a)) (q (w 0x35d40108d0d12d6 0x2782041c2bb006a 0x12940c383591266 0xf9c42e89ef096a) (w 0x25ac02380c5968e 0x10ac6be80d5806a 0x2a2041c0350106 0x35d43278d7d05a2)))) (q (q (q (w 0x2a601a809f1a16 0x361c08e88c51a85 0x1a5c30483250482 0x14fc21585450ab6) (w 0x2d1c1f380d5094a 0x27c0a682d10152 0x34344b580471a16 0x20c01a8d750042)) (q (w 0x153c1f2853e8107 0x8ac1268d188153 0xb4c0ff4135845a 0x4cc09883d501c2) (w 0x178448d8597082e 0x5c403281350bba 0x31140d280a10c9e 0x8468682b3056a))) (q (q (w 0x25ac041809f1a16 0x1294632811d006a 0x2cd40aa8d9e826b 0x159c3604175813e) (w 0x3540b841e78d62 0x35601a8d0b0856 0x9404080d70701 0x24c415c89dd0996)) (q (w 0x105410f80a10696 0x14cc3278581082e 0xd2434d83d507ce 0x11b425284b5066e) (w 0xeec4888301175e 0x1a344908d9b1142 0x1a5c30483250482 0x34040ba80d50ab6)))))) (q (q (q (q (q (w 0xaec04f82d905ae 0x25ac68580470152 0x846868083026a 0x24c41024081806a) (w 0xebc09682210142 0x2cec4e580e10722 0xd0428985810a66 0x16f419282410102)) (q (w 0x11b434b83010c12 0xcdc5d7855b1222 0x366c0ba84a5096a 0x27c16c82d71a02) (w 0x342c02381350576 0x25ac0108d0d0106 0x472040c0d5006a 0x366c0ba893104be))) (q (q (w 0x846868d0b013e 0xd44b584a51a86 0x105c4908d1e8107 0x366c0ba80830142) (w 0xf5406a80211a1a 0x151429f83e70c9e 0x11c4b58d430102 0x30c43464081806a)) (q (w 0xaec0d284db0ab2 0xad415c8d431a8e 0x14f42a28d0b1262 0x25ac0408b470c9e) (w 0x124a041c035008e 0x191c09783b903e6 0x18e449085bd0c5a 0x366c0b884150c7a)))) (q (q (q (w 0xf546858d4706a6 0x2045a3864f0a86 0x3434032804712d6 0x20c08e80350042) (w 0x4bc55883b88153 0x18f431c85bd0c5a 0x22e42ab40d5882a 0x258c6a140d78d1a)) (q (w 0x4bc07084670706 0x3541a580d70b6a 0x5c42b7806512d6 0x14f42a28d0b1b36) (w 0x2d1c327854307aa 0x3434023896b0102 0x20c08e80350042 0x239a041c0a10152))) (q (q (w 0x35c60d835b06ee 0x105c31e89210b7a 0x342c6cd8171004e 0x5c451740a98c9e) (w 0x2a206ac64f1b36 0x2d1c0108d0d0106 0x14f42a2803512d6 0x11c040854307aa)) (q (w 0xd40108d0d02ea 0x79c6b187968043 0x27c0ba81671a1a 0xd60a08d9b12d6) (w 0x20637a85670e11 0x60a041c317136d 0xbfc4eb813b007a 0x50404181ff0212))))) (q (q (q (q (w 0x1c6c0a286b28153 0xd206bc1ad0dee 0x159458740a98152 0x15945d1413584ba) (w 0x1df409a828b167a 0x19ea01ac0a9006a 0x4140bb40a99ac6 0x5d60068c28828b)) (q (w 0x16aa0bbc10905a9 0x5345c241ad82da 0x7ce0a8861083d7 0x2a920d1c1a31b69) (w 0xbd46ef4201895e 0x8660068da2842f 0x368210fc105059d 0x5546fc4221820a))) (q (q (w 0x4e02b80128493 0x8ea12ec9331b75 0x42c6b3425f83f2 0x886036822084f7) (w 0x156a009c15d0025 0x2ef2147c4170d32 0x1d8c545855b002e 0xcd42a042998056)) (q (w 0x24442a28183030e 0xeac6878439182a 0x7dc1808035008e 0xbe40108aff05fe) (w 0xa7617f81f717b6 0xa1c1fe80850bd5 0xb244dc80cf054a 0x17d42d784390156)))) (q (q (q (w 0xa7e490868d0c7a 0xabe33d856512a1 0x159433d42cb820a 0xa76165829c859f) (w 0x1a5c3048a7d19cd 0xf5429f85450ab6 0xb2414f8417182a 0x11c2908d0f0872)) (q (w 0xa7408e82df006a 0xeac0108a870156 0xbfc18a8dc885ab 0xa7416a81091456) (w 0x119a14ec40f0042 0x28ac38980450aee 0xbfc5f8810905fe 0x1d4a16ac10913ae))) (q (q (w 0xb3e16a81f7059e 0xb3e16782cb05fd 0x24842a28a35082d 0xb1421985ff1222) (w 0x5b43be8d0f18e2 0x305409f813b0142 0xc0418a82f31422 0xb545438035008e)) (q (w 0xa74167811d0042 0xa7416582f8853b 0xb2e2b28848853b 0x339c68784330ad5) (w 0xd43be85710aee 0xb5460a82cf023a 0x263214ec29d05ee 0x370c35842cf81fa))))))) (q (q (q (q (q (q (w 0x1eb430a42d5823a 0xe8c1fc8369031e 0x5e40e282e1050a 0x124c601855b0aba) (w 0x191c34682a7054a 0x105c31e89210bea 0x834219840f01aa 0xb5e573858881ab)) (q (w 0x19ea16cc73d0e7e 0xb642b3876105ae 0x79e56081e685af 0x4da16cc253048e) (w 0x4040b48b65007e 0xc0c184873f0102 0x159c3db410192d6 0x35419242dd9072))) (q (q (w 0x105c31e86090642 0x1eb206ac433058a 0xd6e3fa82f38ace 0xd841d183f914d9) (w 0x10542ad8493092e 0x181c490888d11e6 0xdde21985ff0c06 0xc9410682d905ad)) (q (w 0x11c29083770642 0x61a16bc35b05ba 0x185c269858f0052 0xd8426c83a31a8e) (w 0x125c0d284bf0696 0xa8c20a855d0926 0x2434490888d11e6 0x180c303854b050e)))) (q (q (q (w 0x40419089110bfe 0x2e46ba82d70312 0x35405080ab0162 0xb141ad82dd07aa) (w 0xc1c39f41018866 0x278423280fd0102 0x15144888baf08da 0x11c21981010a7e)) (q (w 0x342c162896b006a 0x366c010829d1a2e 0x40614e809f053a 0x1fda0c4c433175d) (w 0x366a14ec7e30aca 0x2dc01a83d501aa 0x8468b81011a1a 0x103c0b840d5813e))) (q (q (w 0x5e414289a285af 0x714047802b0032 0xa945bf8419041a 0xc945358a77054e) (w 0x18242de85f51242 0x24442ad86970d1a 0x35429f854505ae 0xb7401a8047058a)) (q (w 0x343405b809f06b6 0x342c0108d170202 0xc541888c46811f 0xb5e085894c81ab) (w 0x2164584811d0ede 0x404399808f006a 0x276a16ccd0f0fb6 0x18f450e860901c2))))) (q (q (q (q (w 0x1e921c0cb7f016e 0x22721c8c3811612 0x1e445c78b7f016e 0xd0434d43918722) (w 0xea6687856f0727 0x4c21d6c9e1030d 0x2c2439243af997a 0x103c2198d910f9a)) (q (w 0x19457c825c87a3 0x8439d425d823a 0xb1412e808f05ae 0x150c2dd8337006a) (w 0x84023853f0976 0x3845d3425d85b2 0x10cc3eb83c5146e 0x4746a887d6897f))) (q (q (w 0x9743c880b7097e 0x23c2dd8433006a 0x1c5a12ec2d90042 0xb5c0c344c1938e) (w 0x8412e84c08997 0x306a12ec2d90202 0x156c08e86970b7a 0x1f3405b8433097e)) (q (w 0xa1410044bf8f22 0x15642ad832106da 0x90c126888d0bfe 0x2e242db85b502f2) (w 0x19460d891912fa 0x132c08e450d816e 0x144e25e850d0997 0x24d43cd8af91141)))) (q (q (q (w 0x12fe20784bf0a26 0x1c942198c431141 0xd4010825d097e 0x14fc2a184a50a8a) (w 0x11c080808f05b2 0x90c100425d8726 0x14fc2b7825c8727 0x23d41a1425d808e)) (q (w 0x2f0452b808e897f 0x6ba289c25d081e 0x1d8c20d85cf06a6 0x2434490858d0316) (w 0x17fc0be808d0bd2 0xbe4180832113a2 0x29ac015806101c2 0x2dc16f8c1b14ee))) (q (q (w 0x47416b873a811b 0xd401083910317 0x9741ea808f0202 0xe462078021126a) (w 0xf4408e82d70ead 0x23c08080350866 0xe043e242d785b2 0x17d43468a770532)) (q (w 0x287431e89210b7a 0xe4405b82d716fe 0xb7c01a80470a42 0x9741ea82d9011e) (w 0xe065e8872485af 0x151429e856b0995 0x1cbc39283c51142 0x10cc39243918e36)))))) (q (q (q (q (q (w 0x40401a82d70722 0x144c02382d9011e 0x1e94584818a85af 0xd404781010982) (w 0x8416c82d7058a 0xe465e887d68317 0x10cc5bf89210c8e 0x13040c587910f9a)) (q (w 0x8412e83d505ae 0x62e16c8101006a 0xc2401580170bd1 0x29dc53587631516) (w 0x18242de85f50642 0x8340e2830c84bb 0xc84142c325050a 0x334c53585b50bfe))) (q (q (w 0x222a16bc0b7127e 0x1c2416bc2d7062e 0xb1404782df006a 0x40458e82d9182a) (w 0x1d84010818b150e 0x116a1e8c5651072 0x9c423a838507ba 0x63c14785e70d3a)) (q (w 0xc2418581c50b86 0x1a5c2ff8321064a 0x334c2da863d0c82 0x3a43af825d127e) (w 0x1d8441c87f507a2 0xd402385210aca 0x3054162808f05be 0x40458e80b705b2)))) (q (q (q (w 0xe16010818b150e 0x106c1a9850d035d 0x153413880030122 0x1a242f385cd085e) (w 0x16442e185bf051e 0x16d42ff8325038a 0x334c53583090616 0x1d4405b8079127e)) (q (w 0x1a5c31e81111032 0x1e616287e104ba 0x1df2048c90f0ec5 0x18f405b828f0866) (w 0xb143f0825d0d2e 0xa3e023852105be 0x274403083091345 0x2dc162828f144e))) (q (q (w 0xa3e40c87e10ea2 0x4744748c731211 0x70c12982470d76 0x3054162808f006a) (w 0x40458e80b705b2 0x1f8c40d8021150e 0x29da129c18b070a 0x17fc2f485b500c2)) (q (w 0x634185832113a2 0x37aa0c6c0e5016e 0x18cc14c808d0822 0x17fc62885b5121a) (w 0x2dc4be832500c2 0xb1412e86970c7a 0xa3a046c0e305be 0x3940c6808d04a6))))) (q (q (q (q (w 0x44403c80e101c6 0xb7c01a80470a42 0x8454382c5011e 0x40458e82d9182a) (w 0x62c1c287e10ea2 0x1e416b86fe80f3 0xb1404782df006a 0x40458e82d9182a)) (q (w 0x20643a88021150e 0x1df203cc18b070a 0xf9c2a683f90926 0x15142c8853f0d12) (w 0x1a342ae855b039a 0x1e400a85210c8e 0x23601a8325008e 0x25ac047c6ef05ed))) (q (q (w 0x6bc25e84a5168e 0x162c2e682a3044a 0x1e400a85210b7e 0x2d1c6884101808e) (w 0x5402384a51092 0x7c411e418b80f2 0x954123811d19ce 0x2b405980510202)) (q (w 0x2434096812f0142 0xc2c120808d0b6a 0xc8419283010612 0x11c03c8015006a) (w 0x3322046c1290222 0x124c52a84730fc2 0x14fc1f3805b0efa 0x156c05680b30a8a)))) (q (q (q (w 0x2234479812d025e 0x17fc30186070b6a 0x1e400a8035011a 0x42c0c3408d808e) (w 0x4b40508c8d0203 0x20642de8b47031b 0x1edc60185650d2e 0x250c01a808d1072)) (q (w 0x2360238079002a 0x25ac48883e71529 0x5401a82df060e 0x6320f8c04700f2) (w 0x15142ad86970b7a 0x2a1c1f38b470a7e 0xd40f8808d0f1e 0x8403c80151286))) (q (q (w 0x31400a408d808e 0x6ba062c04700f2 0x162c2e688c50006 0xc2418585bf0402) (w 0xc94257836d039a 0x17fc2ac82a50642 0x16dc2da888d11f6 0x3204112c12d19a6)) (q (w 0x150c2a284a5097a 0x5401a85210a7e 0x84543804700f2 0x10ac062896b05be) (w 0x13344bb4253811a 0x97619a8427169e 0x2d3c27a8d951211 0x19408e825d15a2)))))))) (q (q (q (q (q (q (q (w 0x4b409780a100a2 0x25ac0948943006a 0x540238335018a 0x1e14151425d80f2) (w 0x8042c585bf118a 0x2cc257836d039a 0xc941128559015a 0x736190830b0612)) (q (w 0x334c46c80ad04e1 0x1a142f285c3038a 0x12cc1fb854d0d06 0xc94184830b039a) (w 0x223447d85ff0642 0x12f412e85b70b6a 0x44401a80470a42 0x25ac16f8021150e))) (q (q (w 0x94c046842b018a 0x444180808e839b 0x339a047c96b0252 0x180c446855909b6) (w 0x62c01a808f0642 0x11c252853d0a8a 0x734046842b018a 0x32340808b46811b)) (q (w 0x159c05087510e7a 0x1ce43b08cd30aca 0x250c01a808d02f2 0x11c0108079002a) (w 0x24cc5298186811b 0x2d1c06284451132 0xb1468b8795150e 0x1e400a894315fe)))) (q (q (q (w 0x194a047c0470042 0x6ba080cc8d0216 0x16fc00185cd12ca 0xa9c15281c50b16) (w 0xe39387110bea 0x1c5c00180a10201 0xe25e85211456 0x162a080c97f030d)) (q (w 0x35d40e280cf010a 0x28405e82a7054a 0xb74686873d0202 0x17d419280031a2e) (w 0xc2418586090b5e 0x156c48886970602 0x1294215854503e2 0xf9c5a380c50a7e))) (q (q (w 0x544a180350a42 0x234023802100f2 0x15c424f4003811e 0x127c4b5418b8a7e) (w 0xeac21f856a835f 0x474508813f017a 0x61c082822105fe 0x62c299877d19ce)) (q (w 0x544b580351286 0xc442bb804700f2 0x62e4b581af062a 0x15c417b89450305) (w 0x150c19a853d12d6 0xc58e818b008e 0x1bfa001c08f011a 0xa2c046c7090aca))))) (q (q (q (q (w 0xb4c04041af92d6 0x61c5158107039b 0x10ac2a289110602 0xf9c5a380c50a7e) (w 0x1e400a8035035e 0xeb20d7c08f008e 0x2d1c1f38081090a 0x7c60238079002a)) (q (w 0x7c4041818d0dd5 0x15142ad86970b7a 0x2d1c062853f0856 0x544a1803507ce) (w 0x6bc047804700f2 0x14c472418d8006 0x251433d40538496 0x2342b2896b062e))) (q (q (w 0xa920f8c18d0006 0x16d447d85ff050a 0x324c0968cd30b6e 0x14c35d4225814e) (w 0xdc076812502de 0x47417e81e30ea6 0x8941d58b0311fe 0x7c43a888190fc6)) (q (w 0x2c7416f808d062e 0x6bc0c6896b150e 0x5401a808f0006 0xe023802100f2) (w 0x42c3a14037982a 0x15c4001803705f2 0x1e400a83e70a7e 0xc04f8037008e)))) (q (q (q (w 0x24cc4f0876e8007 0xcdc29f89430752 0x1e400a83e7168e 0xc6878037808e) (w 0x14e4b5888b0007 0x14f4584818b1639 0xd42b88ce71a1e 0x25ac0298c15008e)) (q (w 0x37cc523418b823a 0x17fc4b083c517a2 0x14f20c6c60711e6 0x10ac4888545030e) (w 0xbfc0fb8d0f011e 0x11c0c5800301c2 0x25ac0298c150602 0x27bc0c14053806a))) (q (q (w 0x62c17f81f700a6 0x38403c801512d6 0x44c19040538006 0x18242d780cf0f9a) (w 0x2ebc34b87010dbe 0xb4c01b80350ab6 0x11b464680a10856 0x250c4eb889908ca)) (q (w 0x31400180e113da 0x14c1f3853f0a8a 0x2bfc0238079002a 0x3144f689d71132) (w 0xc070805307ce 0x8403c80151286 0x9e44b54003808e 0x31e46ac40218042)))))) (q (q (q (q (q (w 0xd4c2c98b78806b 0x14e6db87b4806f 0x23e59b89c11a6d 0x31636982d10f85) (w 0x2b32089c3171605 0x372a0c5cb3103ba 0x74453841af83de 0x7c614185e883df)) (q (w 0x8960a0812503fd 0x1cca129ccc70fb5 0x37843c7425d8982 0x1f5c162885884e3) (w 0x19643eb42858f4a 0x1f343e987db0daa 0xed45c58b7c8517 0x254c0ec83d6851f))) (q (q (w 0x19439741b38366 0xb5e16486588533 0x274216cc3530829 0xb2c4c942dd8142) (w 0xb144e842cb8356 0xc5c60a8135070b 0x9e454382650602 0xea64b580770006)) (q (w 0x4d41d5cca31639 0x25841928c7f0282 0x323c33f86750c12 0xa744b585810a12) (w 0xeb61e28c15049a 0x11cc63f87730e45 0x2342ff8cbb12c2 0xbc418b831f026a)))) (q (q (q (w 0x14dc1a583ad0602 0x2a1c1628423084e 0x25ac03b800304f2 0xf1460a824d1a1e) (w 0xeaa178cce70efa 0xeae0a0813502aa 0xea4152890d11a6 0xa741e282f10142)) (q (w 0x2a1c162877d04ca 0x25ac03b800304f2 0x339c60a824d1a1e 0xa741d5896a85e3) (w 0x25ac09a8317182a 0x1f846ea818c826b 0x2ad447e85b5095e 0x2c7412080510bfe))) (q (q (w 0x3044046823f165e 0x235408981f70442 0xa740d28179078a 0x30541628ce702c6) (w 0x4d46878279150e 0x25ac00182770efa 0x636178811d00ee 0x24342ff8c17165d)) (q (w 0xbc408e818d11b2 0x305468782c5026a 0x9e45438265053a 0x1df44b580770006) (w 0xd3a0c6c07701da 0x944146801b09b6 0xc84152855d038a 0x223425988c5064a))))) (q (q (q (q (w 0x192445086090bea 0xf145e882c50ca2 0x305409a8ce71a1e 0xc13c8a8704ca) (w 0x10ac3be896b00ee 0x2a1a00dc179031a 0x1dc00182790596 0x145c2ae41c592d6)) (q (w 0x2434479868d092e 0x236438a82c50be6 0x305409a8ce71a1e 0x1df40c6842b0036) (w 0x1dc1328279150e 0x11aa00dc00312d6 0x1f320c6c46716d6 0x10344bd42cb804e))) (q (q (w 0x41c3a142f1876e 0x1e8405b872a869f 0x1e3c2b187a68753 0x66c0cf8b928757) (w 0xf8c44043ad8342 0xf460238077090a 0xf8e3d785630ffd 0x103640d85690f71)) (q (w 0x1c043e6815b0d79 0xe54575415b9162 0x116e02883b88823 0x351223ac3c50f7d) (w 0x61c2a1449f829e 0x36241f3839511aa 0xe7c19584828967 0x33b402944c18766)))) (q (q (q (w 0x132e1f68d2b02ca 0x212a1bbc3770641 0xd4c1d444cd90f2 0x2f421d4c417082a) (w 0x15a441241bd837a 0x7ec6f244f58f86 0x144e4de86768a1b 0x145e1b788df14dd)) (q (w 0x148e36582d10e65 0x14ce12c825b1749 0x14cc6868da50ca5 0x50e18b81428a6f) (w 0x66429b853317e5 0x14de13b80768a67 0x7fc187848d0ca5 0x270c5bc430f8a66))) (q (q (w 0x2dc4f9448d89b6 0x93c43c453386a6 0x71438a453f80ae 0x37414d80d8838b) (w 0xa6e0a3832481b3 0x1ecc07480eb0de9 0x99400140e998f2 0x150666b879881d7)) (q (w 0x15261a58ae11769 0x4ca2a5c5950a39 0x16f448d841b08ae 0x14722a6c6310c56) (w 0x57c419454f849a 0x15ae4f280ec8aa3 0x15be19b83330a0d 0x161e6e0857183f2))))))) (q (q (q (q (q (q (w 0xb0458d81e50b11 0x2c413541e5857a 0x11c13b800284d7 0x164e1b6849a8b1b) (w 0x23cc6e6811500e9 0x1b5203ac3cf0b42 0x45636486df02be 0x1c920abc1570e01)) (q (w 0xfea2cac79b127e 0x15dc10f459b86d6 0xfc060899d154e 0x26746ad421f91ae) (w 0x87e3a1821f0182 0x5744308cdf0929 0x19c3a145a18446 0x1f5c2d086b30b57))) (q (q (w 0x2d94652846d0dee 0xe0c02887cd154e 0x13b404f83890f96 0x191c1a187da8713) (w 0xe422d0ca770b6a 0xfc46743918866 0x16822d8cc150e86 0x32722d0c71b03fe)) (q (w 0x474359815b0712 0x12142d08bad00ce 0x1f242d8846d0f9a 0x305413c89e50f22) (w 0x1443ea8003013e 0x15aa1c4c03b007e 0x8cc03845a1869e 0x2c54251803d09ae)))) (q (q (q (w 0x1c61a585a1176a 0xf543e48aab0835 0x56c07e846b13ca 0x246c32384950282) (w 0x1c41db862b12c2 0x1acc1e3846d00a2 0x12140ad40718f9a 0x1acc038838317ae)) (q (w 0x16ac3e6846d00a2 0x8ce5f4874280e3 0x1d0c01f807108cd 0x11646d64071869e) (w 0x16861208a2489af 0xb4c2d5c03b0e85 0xeec2d0822a8b63 0x18b408e8b790356))) (q (q (w 0x18e403480250b32 0x106c468885f0c7a 0xcc02880b70bde 0xcc01387908067) (w 0x12f4207871b176a 0x1d0c01f8a330f9a 0x1f442d585b107aa 0xe745bc403380e2)) (q (w 0x1fb42dc838d0c5a 0x189c0ff80e7198a 0x36b405780b50b1e 0x112c3a087c501ce) (w 0x1eaa05ac6f70e36 0xf545da80b5040e 0x144014803f08d6 0x12f4207807109da))))) (q (q (q (q (w 0xce2d587430066 0x1f4c25189c10e85 0x16ac11940338066 0x141a019c0330f92) (w 0xd22038c4ff1182 0x20aa05ac3ff17f6 0x8ce406884f1542 0x1b7a010c02100ed)) (q (w 0x67c680439d9b4e 0x93432243ff8336 0x168667687b48b1f 0x7fc0b28c350229) (w 0x1b408e45ab8282 0x170e2b486fe8b63 0x1736120824d0735 0x7dc0a28b250441))) (q (q (w 0x25140858536828b 0x23229bc31105f6 0x8fc0e88ceb0c7e 0x10c085803b02ea) (w 0xfc69b45cf83ee 0x1c522f2c1f70a0a 0x17342f3c23f034a 0x119c13c803f0de6)) (q (w 0x994387808d008e 0x33ac2f281f705fe 0xbec18a85750aee 0x5140ff85370b9e) (w 0x35fa29bc70503ee 0x141411f823b0a22 0x20437f8395192a 0x14dc37a87050ad2)))) (q (q (q (w 0x173e0fd80808b9b 0x173a2e6c5370b9a 0x9c0df45cf8a6e 0x1bfc2868395162a) (w 0x158c2b480810e1a 0x17340cc819d0b9e 0x143638085370dea 0x126438383530a2d)) (q (w 0x14142838b150a12 0x1bfc60783950dfa 0x2042b185690e1a 0x144a28bc70f0dea) (w 0x1bcc03b851f0356 0x1c1c013820709b6 0xbea289c24d0e1e 0x257458a85750086))) (q (q (w 0x14dc57a80768a6f 0x1c1a289c7010a26 0x14e445e8de919b2 0x13cc4f0889b07ce) (w 0xc7c2a585770bfe 0x42c37988bf05f6 0xc046804704f2 0xf1428b85130e12)) (q (w 0x143408e824d0e02 0x1b240338aba811b 0x5040ff816502b6 0x27fc0b68bd28a27) (w 0x1a9c47986eb092e 0x26b462f860700ca 0x78c12685ab17ea 0x143408e808d0082)))))) (q (q (q (q (q (w 0x125a2a5c701078a 0x4ec0a0816d1546 0x19402b86eb0d4e 0x181c44d88f30452) (w 0x152c45f831f0bfe 0x2340f1803d0082 0xf14286811d049a 0x34d424d40418e02)) (q (w 0x125c10883a70876 0x181c4c288f3191e 0x36fc19284df0c0a 0x1bd2046c24d1976) (w 0x358c5f186ff0ad2 0x2340a081ff02b6 0xc0438786f90e06 0x23638088bf0082))) (q (q (w 0x1a9a286c5130e01 0x15c3758abb02da 0xd2c1db8c7f00a2 0x2f4c00a80bf084e) (w 0x144e387842b0866 0x84418682e30c39 0x26141928c8f059a 0x1384328864b0c12)) (q (w 0x2584289858f17a2 0x12f428688d31136 0x2341508701004e 0x10438786ed0e06) (w 0xf14380408d849a 0xec2f3408d811a 0x251417d81ff04ca 0x1c3c38281f7028a)))) (q (q (q (w 0x2040fd8516828b 0x1bcc180814509c3 0x516020808d0de2 0x1a9c0e58da50101) (w 0x1bc40a2824104ae 0x316c60c4145811a 0x304412084e103ee 0x1bec38080270372)) (q (w 0x23437880410602 0x10638586f7028a 0x30aa046c2571569 0x19ca0a2c4d103be) (w 0x78427540418082 0x24453b41e186fe 0x18242de85f5064a 0x24431e8b7e8123))) (q (q (w 0x40408482968123 0x15f417d437f991a 0xf9c2328b41189e 0x3e4033813689a3) (w 0x2d4420f8b40826f 0x8840fb8b2289c3 0x41c0c3450d9832 0x36a289c3e713da)) (q (w 0x4da06dc1851522 0x6e416d413782d6 0x2c4c25088d48a2f 0x1441188a688a97) (w 0x1b7c63588328463 0xc5c46145778f36 0x93c4a38dcc8b57 0x5946b6878a8b9b))))) (q (q (q (q (w 0x215c21f87d905a2 0x29c60d45cf8dce 0x20c42e7885a8bcb 0x92423680868b9f) (w 0x21043fe8769078a 0x1e2c3ec824d1062 0xd4c2198418810f 0xe0c2368a848bcf)) (q (w 0x118a2f5c46b08ca 0x16d41c186471b7a 0x17ac070812f0ed6 0x21e043885688c7) (w 0x173c0b68d630cad 0x11ea2f5c0870e62 0xe9c1fa836d0026 0x1d2c6e6851f1412))) (q (q (w 0x26144798857079e 0x92c19186050c0e 0x1dc22585eb0d8a 0x32c3c588410ffa) (w 0x1f6468488310b9e 0xfd410885928c23 0x3734504854f0a3e 0xf3c12586510cfe)) (q (w 0x164e1e889748a9f 0x378c05d8c391999 0x21c3988d090b9e 0x1e2c3ec86c50496) (w 0x13b442b854f0c12 0x184468488310ffa 0x1e2c3ec85eb0d8a 0x216a043c077008e)))) (q (q (q (w 0x2cb43e0424b91a6 0x173e57d8b2c8a9f 0x1f6418080770b26 0xb2415345eb810e) (w 0x10e621c89b28c23 0x20c438683c511ed 0x1f6442b846d090a 0x21404b461d80ee)) (q (w 0x10fc10985a70236 0x29545e8849b1986 0x180430385b311e6 0xc8c3a582ed08ee) (w 0xf44386897511ee 0x21043fe88d30bf2 0x13b414087d910ae 0x2c2c41882df10b6))) (q (q (w 0x9045c8804710ae 0x1dc1ca8656812f 0x85410e80470a0a 0x60c5824097812e) (w 0xd1c2018c3b158e 0x16041628553156a 0x1d2c18e87a70a12 0x1ffc2f583d11016)) (q (w 0x1dc0cb8199010e 0x1f6441888d312c2 0x20c41e7885710b6 0x1b140ec824110ae) (w 0x187416f808704b6 0x25e02380970482 0x21c02382e50a9d 0x2e4208dc30101c2))))))))) (q (q (q (q (q (q (q (q (w 0x84e043825904b6 0x216a140c2911261 0x9a148c6e7087e 0x6e401342ed9b0e) (w 0x2af4000838c863b 0x120c307862106ae 0x10ec23c8a7f1276 0x23cc24b849514aa)) (q (w 0x18143038961130a 0x1e9a000c3c50bfe 0x1aac15d82c505da 0x216c0008d09010e) (w 0x1ff43e083d10e1a 0x11c2768d091082 0x103c3ec80770896 0x195c0dc820685db))) (q (q (w 0x8dc589829304fa 0xbb462681f91732 0x21c02380770ffe 0x6f4426420790ae) (w 0xddc16287a71b0e 0x342404388410ffa 0xbb66848bd08527 0x5d604381750cad)) (q (w 0x8f4162831d0f4d 0x28b430480510d56 0xbb423683830ca2 0xa4c1ea846508d6) (w 0x5d404380771a12 0xf4438685930f82 0x23cc176417590b6 0x5d415d83210c0e)))) (q (q (q (w 0xc820bac5931a12 0x215c0ba82cd18ba 0x34242c9885b0a16 0x5d610388130fb2) (w 0x5d412f827b0cad 0x21c0238077040e 0x5d4188821282eb 0x86c0cc8262840f)) (q (w 0x2584616895a8427 0x1443a5824b0a12 0x84c5c88d370fb2 0x9040238d09010e) (w 0x353c103821b0602 0x21c2e7885702ea 0x1f62043c077008e 0x90468482078646))) (q (q (w 0x2f43b9421382ea 0x125c215850b0522 0x17fc303896111e6 0x3424070811b0426) (w 0x215a08dcd4f010e 0x23cc24b84330002 0x342442087fd0c0e 0x1dc225804709da)) (q (w 0x21c42d83d10e1a 0xb8c04b424b9a9e 0x5d4684811b0426 0x46e12580870f82) (w 0x39c04b82e3040d 0x3424125811b0e62 0x1c343e081750482 0x1352043c08707a2))))) (q (q (q (q (w 0x20c204bc1dd03a2 0x86c6374087810e 0x5d65d8821e8237 0x8dc632811b05ed) (w 0x2e7c624411b8372 0x1f1c11b87d103b2 0x2c12103c1f90372 0x35c1e4892b12d2)) (q (w 0x1a444783170d66 0x28410b8a19165a 0x2eb438d8207169a 0x6e433687d10f8e) (w 0x1d0a06bc1f90fae 0x35c589811b137e 0x18fc13140d783f2 0x31945dd81b9046e))) (q (q (w 0x81e4b8803f00d2 0x84e5bd84d90461 0x1d0a103c2070e85 0x7b2103c20703f6) (w 0x6e46c3823703be 0x2ea410e895c83db 0x9d40f681dd19fa 0x81c0dc87d1176e)) (q (w 0x35e3ba80d710d6 0x30443a141ed808e 0x8763ba81b9040f 0x98c10d88c3013d) (w 0x7b406b822f03b2 0x27a10dc21d0eea 0x6e410d821d87ae 0x86e0f680d70eea)))) (q (q (q (w 0x35c13181d90439 0x8f44b8821503da 0x8563ba81b90436 0x96c5d482750005) (w 0x7b406b877504b2 0x1dd40dc8207042a 0xbfc47d8cf281af 0x21a0f6c22b0bba)) (q (w 0x11c449d42079766 0x31c09b421588de 0x34a436681148437 0x21a08ac86f0dbe) (w 0x54c419421d968e 0x14fa0a9c7330d8e 0x1af4417882b1206 0x136c2bb421f8f36))) (q (q (w 0x20cc5b6882b105e 0x1b9405587a4845f 0x28246b484928463 0x177448d83508497) (w 0x1b0c02b84cc84eb 0xcac264427b8f4a 0xa4e31682918652 0x14bc176c543010d)) (q (w 0x23e218ec3d50932 0xd1e27f85010706 0x14fa1abc0551b01 0x2e7c61f43778792) (w 0x7be40181ef169a 0x16e44c2862d0425 0xf240f780a10262 0x904028827310b2)))))) (q (q (q (q (q (w 0x1ccc03486c702a2 0x7be11180d700da 0x20544ad89e51a1d 0x208c3a580b70a12) (w 0x1f6c42c81510792 0x1a401f82410d8e 0xbec180823f046e 0x211c59282210e66)) (q (w 0x343a109ca050f52 0x2845a28539011e 0x9ce494892a811f 0x2dc40a89e5011d) (w 0xbfc132815104e6 0x211c59282210e66 0x8ec01f81a50f52 0x6fc0e881cb0d8e))) (q (q (w 0x23e3ed8213140a 0x23520e5c315187d 0x23e40182ff011e 0x21a4023421380ee) (w 0x23c253876f0426 0x2c940e582fa811f 0x34dc5e48c3e8397 0x72a109c1f9164a)) (q (w 0x152c03741cb83f2 0x96c0da82131006 0x7e40e5808f159a 0x9cc0f78b4a84e7) (w 0x2b340da81dd176e 0x23c17f82130396 0xec3b741cb83f2 0x1b43b741cb8396)))) (q (q (q (w 0x84e034876e83df 0xf9c037803f0d45 0x7bc10981cb008e 0x9ce0e5804680df) (w 0x208c1ab865f12d9 0x18b442c83c904ae 0x16e416082bd130a 0x1ea405b8a771712)) (q (w 0x1db4001826504f2 0x1f6c037881504e6 0x14410986c702a6 0x1be0f787330396) (w 0x1be03781cb1a1d 0x78427581df01bd 0x77e44384c682a7 0x1a9208ac1150da9))) (q (q (w 0x1b2a0f7c6a9029a 0x5460f7816102a2 0x5ec0be8179133d 0x5f661e885082c3) (w 0x21a0f7cb5d0fad 0x19438f421392ba 0xd5e600873284e7 0x21a1f3c3e7010d)) (q (w 0x14f4043427784ee 0x120e29d80868807 0x12a2251c4a3010d 0x14d404344a98a42) (w 0x13ae29c8086899b 0x21a13ec52104f9 0x14841f543e587ca 0x9e613c808687d7))))) (q (q (q (q (w 0x129a297c9e5010d 0x288c04344a78a42 0x14e650180868a6b 0x21a29dcacf010d) (w 0x2b2c043453d912e 0x150e42e80868a7f 0x1b3a14bc297010d 0x2dbc043454b8a42)) (q (w 0x154e2908b4a8a9f 0x21a2bbcc23010d 0x1d740434593989e 0x16ce52080868b4f) (w 0x21a2e7c8c3010d 0x2b4404343d787ae 0x17e65a080868bd7 0x21a300cc75010d))) (q (q (w 0xdec043460f941a 0xdce1b9808686f7 0x21a30ecc8d010d 0x1dfc04344438886) (w 0x188660280868c3f 0x21a31fcb15010d 0x348c04346418d26 0x193e4bf80868c9b)) (q (w 0x347232bc5211b19 0x8d404346598a42 0x86610c8086846b 0x142a13fc52104fd) (w 0x14844b9450b8a42 0x3b607680868cbf 0x21a341cd89010d 0x1e2404344898912)))) (q (q (q (w 0x1a264de80868d0b 0x5da348caed010d 0x281404341778a42 0x1a5e68a80868d27) (w 0x21a200c401010d 0x14844214699976e 0x1a8e4ec80868d3b 0x21a352c99d010d)) (q (w 0x148432141d783ae 0x1de29080768c87 0x21a023c521008d 0x250c04341018202) (w 0x1ade2908a788d53 0x21a0c6c5210319 0x15ac04344b38966 0xeae29083aa8ad7))) (q (q (w 0x21a1e8c52107a1 0x249c04344118822 0xeb629083ac8d77 0x21a1f1c52107c5) (w 0x6cc04345218a92 0x14de29b80868367 0x21a2a4c5ab010d 0x2d4043437f86fe)) (q (w 0xce0198086816b 0x21a1c4c389010d 0x2a3c04344e189c2 0x144e28980868b57) (w 0x21a362c809010d 0x1d9c04344d189a2 0x1b264318db2810f 0x13d2366cc630d65))))))) (q (q (q (q (q (q (w 0x22f2367cb01058a 0xd543df46db8416 0x42459b82ae8dbb 0xe62371c105030e) (w 0x15c46eb439987ce 0x6c02383988dcf 0x1432373c6e30dce 0x154c00683e717da)) (q (w 0x143637186e7024e 0x143400d853713a9 0x49c03681f70aa6 0x2a093c6e30dce) (w 0x2752286c25b04b2 0x2092371c06d03f6 0x4ca373c8170866 0x262c28e46ed9252))) (q (q (w 0x1bc61e28a4a8ddf 0x226403b8dd1008d 0x1e6a37ec7950f3e 0x157c6e087a50002) (w 0x1e4c3ce80470ac2 0x51c3d4840f0f2a 0x293c37981270e2e 0x30ca37ec7910dfa)) (q (w 0x22640f186ff8a1e 0xc2418584071692 0x1e445fa824d118a 0x11c30485990f4a) (w 0x1e74249865100ee 0x10ac3ca879f0e72 0x12f437e811d0de6 0x137c1e68644880f)))) (q (q (q (w 0x18540008b168e07 0x1e943c8824d0e06 0x1e4c39c879d0abe 0x11dc3d4840f0856) (w 0x1bcc203847308f2 0x1e42203c6fd023a 0x1e6c379840702be 0x57c36c87a4880f)) (q (w 0x101c3d0879b0f22 0x10ac37e811d0f52 0x2c32203c3ab0de6 0x137c24d44798856) (w 0xc8c28f851d0616 0x13e41a68cc289bf 0x8ec16680510b22 0x94408e8dc103f2))) (q (q (w 0x137c120824d04aa 0x1e743d487a5078a 0x10ac3ca87930e72 0xd363c88477002a) (w 0x2b340288b790f41 0x93408e81f90476 0xd34023423b8482 0x158c2af89850f1e)) (q (w 0x11e4328864b0c12 0x1cea1a6c6f3080e 0x57438b86af1ac6 0x1e641a681410292) (w 0x23521a6c6f308e6 0xc0417b8b2d0216 0x7e421587951292 0x31341888b2688f3))))) (q (q (q (q (w 0x1adc23c82410476 0xf14124811d03f2 0x1e4c39c879d0f4a 0x124c32389610f2a) (w 0x540af80470756 0xd343c8842b080e 0x1e6c03b8b330de6 0x23c467d87908477)) (q (w 0x1f6c2a8870e8623 0x16840b38d76869b 0x57c3da440787da 0x124223cc7ab0dea) (w 0x9b415145518796 0x238c3f3426d854a 0x5243394591801a 0x2d645a841498eae))) (q (q (w 0xdd45ab4615801a 0x19ce242807686eb 0x55a36cc4ef0e85 0x309c3e6415782ca) (w 0x19cc0abc11502ae 0x6ec5d5849c8ce7 0x1c7a0ddc1950332 0x1c1a24ec00d0292)) (q (w 0x1bf641587d302be 0x5d4349865f00ed 0x18fc1c4465f9762 0x2ec401e803f0c86) (w 0x1d0c01f803d0cbe 0x13ac03883888e07 0x28417f8643168a 0xddc0d587c903da)))) (q (q (q (w 0x197c3c887030fa6 0xf43598c990792 0x1d0c5d88067007e 0xf60288bad0eea) (w 0x7b614b810b0e75 0x7b439d860109a1 0x1194021873a83db 0x24cc1bbc3e70d06)) (q (w 0x30a1c4c7950f3e 0xd044f4844511e2 0x1e7c1f383770712 0x191c66d879a8713) (w 0x1c5c3798a3b0b6a 0x315408384110f1e 0xddc23683110e76 0xf9c1c4860f0142))) (q (q (w 0xe540c381ec8793 0x12921e4c3c90a5e 0xe242a181ed15d2 0xf243ca83770f3e) (w 0x191c49a8a5883db 0xce41cf83df148e 0xbc3138633071a 0x1ce443283b715aa)) (q (w 0x5422583110f26 0xce61e284ed03da 0x2584323893517a1 0xce60f683110672) (w 0x1e9216cc3f105b1 0x7b400a80af0672 0x2a442c040af8f36 0x14fc326840308ba)))))) (q (q (q (q (q (w 0x2a7c54085090a8a 0x1e943d4879b078a 0x136425184130622 0x541a987a10a7a) (w 0x2be057834b03da 0x8440e782890619 0x323c4628bf50b1e 0x26143288609078a)) (q (w 0x1e44108cbd10c96 0x1dc65687a50ee2 0x10ac1d58563008e 0x44418887390f3a) (w 0x1d5a11dc79b0476 0x133a036c06d1b62 0x154a186c345096e 0x22ac3a14339820a))) (q (q (w 0xe260c382da86ef 0x2d321c6c4b50619 0x31bc50c439f8e6a 0x183425481f90942) (w 0xe221e4c1b912f2 0xe2608e83c90672 0x11c1efc5710301 0x4741e483390712)) (q (w 0xe2616283208673 0x4721e4c1070e7d 0x12fc1c443f1824e 0x12ec03b85b28827) (w 0x7a2222c40d096a 0x6ac604445d8416 0x211c6428ce9097f 0x1d3c2bb879f1912)))) (q (q (q (w 0x12ec1a285930b66 0x6840cd8ba9096e 0x12d4497811d033e 0x5dc34544cf8972) (w 0x22243188c7e82ef 0x1d6425588c9174a 0x6840cd8ba90fd6 0x32241a98177033e)) (q (w 0x12e425a892f023a 0x66c0d0819f0e9e 0x24bc08e824d061a 0x66c5d484b9096a) (w 0x20a41e2819f0342 0x1ca20bbc83f099e 0xd1c0288065127a 0x12d4497811d049a))) (q (q (w 0x6840cd8ba90972 0xc3641483c5033e 0x136c45e85990b39 0x14044238ce903c6) (w 0x1e7c6608c890356 0x9342678177061a 0x12e425a892f023a 0x67c0d0819b1752)) (q (w 0x2d943824177907e 0xf4c0af88c90706 0xf146448353037a 0x1d3c64283d50aee) (w 0x5dc1d6859317da 0x12dc25d8345096a 0x67c0d0819b1752 0x23220bbc83f1052))))) (q (q (q (q (w 0xbbc17a81410c6e 0x6ac42385010e2a 0x99408e8c89049a 0x1aa4497879f1982) (w 0x5dc03b840d088a 0x2ea43f784b9096a 0x20fc0cf81a10336 0x15745e1868c82ef)) (q (w 0x211c6748c8509b6 0x6840cf874f1752 0x164c41f8c890336 0xf540cd819f02c6) (w 0x12ec02385b317da 0x6840bb83ff096a 0x58c0238593071a 0x58e25d84b502ee))) (q (q (w 0x1f5a0bbc8e30ead 0x19d428f419b82aa 0x68649b8416833f 0xd2c20f841b0029) (w 0x18ec177c3d50142 0xd160b18348861b 0x24ca1a3c1631131 0x58c33c434982c6)) (q (w 0x2e0b1800a871b 0x1a821d6c16308fd 0x58c2a743ff82c6 0x11160b189ca881b) (w 0x169a23fc1631891 0x58c30e44ab82c6 0x12de0b18684896b 0x1a5a0d1c1630345)))) (q (q (q (w 0x58c11044b982c6 0x12ee0b18cfc8443 0x1482267c1631aa9 0x58c1bf44d182c6) (w 0x2d60b180b486ff 0x143211ac1630469 0x58c30a450d82c6 0x1486055861082c7)) (q (w 0xe8c067859b01a1 0x1f7405b88c68a9f 0x15de55683448aa7 0x27d22cdc5690fc1) (w 0x5543f2459d89b2 0xc0453a871d0b4f 0xc9c462831f0282 0x16ce3fc87c5049a))) (q (q (w 0x1fe4195832910c9 0x185631485fe8c23 0x18764b086110fc9 0xb1430e85ff0b65) (w 0x15943f088010f8a 0xcbc19489ba8b67 0x18a64cb88d88c4f 0xca4319c8650fc9)) (q (w 0xa4c30246378656 0x1fe412685a7064a 0x50430a83248527 0xc9c195832914ea) (w 0x2584264463b849a 0x1c742d383250bfe 0xca403b87e50c76 0xb143fc824d0656)))))))) (q (q (q (q (q (q (w 0x2584148463b9002 0x2e5458c81828523 0x14c413282910e3a 0x1a04196832f064e) (w 0x42422d813e8523 0x116e03b832b0652 0x28422d82930e39 0x25841488527054a)) (q (w 0xc7c03b85ff121a 0x2004162863b0602 0x1fd43e287f9049a 0x2662148c7770b66) (w 0x17d458f88bd0602 0x29bc33286090b32 0x93419783290356 0x2382149c2c50ff2))) (q (q (w 0x1a642c484d9051a 0x1d143f481a5034e 0x75403f41a78ff2 0x1ad434c86ad03a2) (w 0x146c1dd807309b2 0x17c402889850a3a 0x93415086290456 0x14240a084a30ff2)) (q (w 0x1ddc14987f10426 0xa8c46d8dce88b7 0x177444d88fb0cea 0x14242e981a708b6) (w 0x78c104821303d2 0x1c00287450fd2 0xb143fc824d05be 0x1ddc3fa82930fe2)))) (q (q (q (w 0x74c67840058602 0x33434c86ad0dae 0x15642ad84d90856 0x28413284030a8a) (w 0x128c15082a70546 0x1e47d888d0282 0x147c2ae848f0fc9 0x1c0d2869909b2)) (q (w 0x177444d888d0cea 0x33436b41a78ff2 0xbbc13280dd054a 0x1514215864d0806) (w 0x23ec48d85590aba 0x3360a084a3111a 0xeec039807f0d69 0x77406686770a3e))) (q (q (w 0x30ac0a284d903c2 0x69402882070d32 0x140d382270452 0x128c16287f9049a) (w 0x1ddc40082930fe2 0x332002c1410fea 0x1a640a284d903c2 0x180c00381a5040e)) (q (w 0x1fe41268005063e 0xa4c3f884a3058a 0x163fa87771002 0x14192861d0bfd) (w 0x1f141268801058a 0xa443bb85b30ff2 0x198c3178632800b 0x128c3f88627000f))))) (q (q (q (q (w 0xcac194859b052e 0x1eb43fc87770542 0x158c00282f30fea 0x1f92002c0050f5a) (w 0xcb419484150866 0x18b431940738fba 0x2004039807f8c72 0x1fe41958329000a)) (q (w 0x20040038a6e800b 0x1fc4197832b0652 0x57c54140078ff2 0x1f9437c8865078a) (w 0xcac194846d090a 0x1c7403f8552819b 0x1fe419583290672 0xa8435b80070446))) (q (q (w 0x2b142c3407f800a 0x20043f282c510ca 0x49c38e87c50b4e 0x1fe4195832900fe) (w 0x158c3d6804703f2 0x133c615407f800a 0x7e422189c50316 0x18b431b41a78946)) (q (w 0x1f8414b80730c72 0x69c3d685691002 0x143fc82a10946 0xb1430a8b2e80e7) (w 0x8843e281ff0fca 0xca446a811317e2 0x143fc83270656 0xd6c001858d1002)))) (q (q (q (w 0x16003807f00e6 0x1ce25181a7052d 0xf4c03fc4331001 0xcb41958329078a) (w 0x1fe40eec7e50fba 0x3344f085fc844f 0x89c1f387f90f8a 0x18041ca863e819b)) (q (w 0x29bc3f880cd0bfa 0x219431589e71002 0x1f94197832b0652 0x1dda066c2270ff2) (w 0xc5c0a182351126 0x3040eb85fd0e3a 0x1e4c1958329017e 0x1fe40ee80a1000a))) (q (q (w 0x35424481868287 0x14e413c82b503a6 0x133c18a848883bb 0x74c0ee86210bfa) (w 0x50c29c8279056a 0x1eb20a1c0050f26 0x3343f081430ad2 0x3e607c85fc819b)) (q (w 0x20041e3843f1495 0x263c36b832b0652 0x4e40b586b50282 0x143c980c101f2) (w 0x1dc0288a4481f3 0x1ad4316816b0772 0xf4c20a83c70c72 0x1f74196832b0652)))))) (w 0xa1c0cd01f2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436942665992095992667242488635774046830621),(1,1917106),(2,548919),(3,1884227),(4,14647012050793696149510),(5,98967590600843),(7,79174098608143),(9,6510901100098929594213157218484241),(10,1753174),(13,15705260247),(15,15053002578592818323462),(16,15705260215),(17,62870636635067122243977356),(19,15436537953),(22,747805852612901954708832616486),(25,1058466318552809536),(26,8043618171432042995739),(27,3837386685927330725902),(30,842260551090184256),(32,1277980),(35,1917043),(36,3735528645998027023593271840337698645522653198),(38,8633859946850014077069),(39,111611974123661),(41,102264782405665),(54,96217938911265),(55,102816082419832),(56,581900130225930512271197724686),(57,71032915284528045936205938),(58,8701433523733667265032464413892622),(59,1785971),(60,15704932439),(61,62870046285209169762017416),(62,11806461178465904492561),(63,53332287348803),(64,128655343976476),(65,120409074057373),(67,1058472920387731570),(68,788217906391629969),(69,465561775529117575924051373723523234676770),(70,34155991687204313848086545),(71,8486344543255389225080),(72,217903744076362339420958097439),(75,127006882013353),(77,8117382631936224346265),(79,15704997952),(81,1058449279075737739),(82,65893393987035604224016527),(84,8634062602786066014314),(87,581898014015761143377825095703),(90,8671010165468115255410),(98,837753097937174585),(102,933955),(106,124807254859944),(107,127005874454574),(108,7969808679346279465096),(109,66497783087353573571510412),(116,8043618172539943247899),(117,1916979),(118,121510666362994),(120,117570471175457090184601610),(122,981886980864598043),(123,1825580289944514897476308764278790),(124,968361341595951171),(128,8375808215990702096498),(134,8117553796211801309340),(135,4665484076496396484734407330234390),(137,106665178685597),(138,10200817688),(140,19647258394225192691089440),(141,69823841746828046554751146),(142,1425454),(143,10201727009),(144,8117409652433872838689),(147,118210050777247),(149,1967611635298214628990811881299983),(154,128657490976801),(155,716158662482206859),(161,716158658924970051),(162,127008761127078),(164,85771168260127),(168,711652313672458273),(169,8597155625830064529556),(171,10470228001),(172,824246153520562329),(173,10470162465),(176,247723820377620494),(177,571996610391708740530277302411),(184,1053959973032108121),(185,14630649915),(186,968376736504078400),(187,10604331041),(190,128658296356969),(191,194621209395299),(192,13020487818),(193,13020520586),(194,102266796671155),(195,1859722),(196,36574286124867380379582496),(197,1040455770481967273),(198,986405979695562867),(199,14905419600110310195234),(200,13020504202),(201,13020536970),(202,13020602506),(205,61579160985631),(207,1855545175863590960),(208,240186967199498103152007438358),(209,810744151738220686),(211,1058472918575865970),(214,6899870500923605393498),(215,71032878224385271357874344),(216,2398324455051618361358),(217,8670811988390866919538),(221,71031550058814713116287135),(222,34155954870290006558785568),(223,126456052383911),(224,126456052433063),(226,38884584370696058699427461822308278304),(228,222109201236019),(229,1058448728514486392),(230,8634062630275668721692),(235,103366643867762),(239,1292589724481404966),(240,1908873),(242,64473683330876377718920003313610309666),(243,70729023352407690131652624),(244,10994736881380184383498),(245,2398324453952106733582),(246,986406528108871734),(247,13208904651217364893760),(248,282270278373169389826809610246),(249,2398328957002448101393),(250,1058472916629209118),(255,10604478497),(256,277330306866150144393750085666),(257,8633913992245169733770),(258,1053944579064422538),(259,1058472919313989746),(263,29319845686869884500394006),(264,18777373921609268259541928825296519196),(265,1062978720179241074),(266,117269494288334069109948482),(267,58639802157850232190361751),(268,8080642274973436698738),(269,64684246680384153739993227),(270,1017933926738837618),(271,8486322008209855537199),(272,842272098110136459),(274,8117414156033902870561),(279,8486322012607902048303),(280,819738702582046743),(281,12987543773460409483296),(285,119309226369078),(292,2292159902540341457798651953037343),(293,871575679870109442291643645984),(297,10604183585),(302,100066161795102),(303,1058448728581857422),(304,3023159),(307,123617129618052973334986786),(309,11437373171306787553299),(310,767611684168065468537604784168),(312,102266795671609),(313,107212987293711),(314,412439344547089440561368749610893110755334),(315,102816485367922),(316,102816619585650),(317,569507429509234136301787545647),(318,100067639189619),(319,8523413677836462268531),(320,8523229028602338467990),(322,12214730809),(325,1035911481474351136),(327,1504281447962853390),(330,102815008776312),(331,8338914727845095194738),(332,86868935172111),(333,11806208971939439173661),(334,15705260227),(335,849263441162063704976221536281),(341,129205167022126),(342,463043376060961994285355622414),(343,1053945127813472394),(357,15436537920),(359,986375740105891990),(361,120410617389210),(362,56220917365828906513711120),(363,36574175471427282517884953),(364,12618036868312149450837),(365,127008761364646),(366,45639348037428601246072864),(374,124258908258418),(375,188030649950359),(376,36574175471417937675730958),(390,235859405758615),(391,6899870500373311791134),(392,12214255649),(396,14631256176),(397,8117346603139205382289),(398,97863179329587),(412,69823362131476081516896302),(413,14794739153262386675778),(415,981886983952146465),(417,12987052816778924843040),(418,116561924391106),(419,977399330331181209),(420,121510733349058),(422,10469965857),(423,120407194820672),(424,465523393786755840861655188370248951742470),(426,85769423659067),(427,711652310518538270),(430,15436677319),(434,891425031574052344718489354278),(435,1288125153087315990),(439,13577348635934797389872),(441,986406529921523826),(442,127008157278374),(443,85771168784417),(444,837753099548024890),(445,1049459124130234482),(446,34155733486820580227538966),(447,8080642278270897930354),(448,12987219458760961687582),(450,36572404390318332344270870),(452,11806461178467179749408),(454,127008761249990),(456,12987052816778589110304),(457,2271889873847502041422045460684834),(459,119860459298954),(460,8634062633022300176498),(461,96768432914478),(462,3083225875400515832252913238269984),(463,792351447361022664150499065888),(464,1616854395612930118),(468,103371643899066700337438802),(469,102266796138550),(470,995415927595483293),(471,34155733405747540530479118),(472,1058467422225785007),(479,15053052125886106181698),(481,8080642294215360282803),(484,986390583647100986),(488,12483534963),(489,3247018815225808371782),(491,842274297670320242),(492,155185875094005305429377068496044394020887),(493,4766908521144122233101272555454486),(495,1058448728514683018),(497,13087752307),(498,120410819158130),(499,120410953375858),(500,119861130461395),(501,117661972979827),(502,14631256128),(504,118210050646062),(509,16617236399593237087901235419493253126),(511,98968060395688),(512,16376160370),(513,134155586650226),(515,119859250855969),(517,1035927977369919527),(518,8080592748572950347890),(520,8670956121169920614514),(521,299610809352780439751368302624),(540,12618117929805699014681),(544,2434136767347830231678982132613144),(545,124257364779122),(546,986403780672684226),(547,14564376781),(558,10994750418568285085706),(559,1884256),(561,66196436693305051794628622),(570,102261091606586),(572,102265050841121),(573,247616118703174372530829410332),(575,842273747646120104),(577,134155586912370),(581,963870386419859479),(582,36574175471421786637598734),(589,32947139713123221101887532),(590,107212988186657),(591,31133418919791600020480025),(592,1058442130840871051),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(597,986398279892820082),(598,1035914782559707169),(601,8670960626972464005234),(602,986406526230118514),(603,69823546729544850863652978),(604,8043744285425212391538),(605,98967926169768),(607,299615645461891783583664103471),(608,6774587281134563412350251209130054),(610,31435871654537908059422734),(612,1504242962169978911),(613,119859250921505),(614,134705409581170),(615,98967590600871),(616,8670933594922560315456),(619,225331384312119664761597247502),(622,1058470169058599051),(623,33618105942557975103727775345154343363488505921565),(624,571996610391591634844800704626),(625,931039717331005828323848421448),(626,297137347494716231541116469282),(627,299615645646426766220475121711),(629,124808731189362),(631,87421711687819),(634,14631256184),(635,792351447766887042228163149856),(636,4169401058205423108110),(638,15906463915),(645,117660227362905),(646,810745251450986635),(649,8375808215993789177970),(650,747675611052908593),(651,1040455773099319471),(652,1292580927314640918),(656,11437526309087280939033),(657,711652308370792478),(660,542278793642921171429886263318),(663,986406529451376754),(665,31435871731103500308176927),(666,1017928977057505394),(667,8671010148973158686834),(669,124259244089458),(670,1058473471284658290),(671,1062978720179503218),(672,8043618185727237677083),(673,986407080079966322),(676,842273747042017394),(677,837770147146154099),(678,101250895091998261088796686),(679,209530010150096005081521412084636491548285924710367238),(680,12987016787981905887309),(682,7464798280505647068122456495882272),(693,995413728706117746),(694,8633950027639795433610),(695,15772180650),(696,129205704024239),(699,8523413692131522920614),(705,14351864145614343323654),(706,36573843362457421347078166),(707,96722736381154319414001696),(708,14315123789751604543522),(709,2312442300355490579888528234397714),(710,15705006261),(711,279805884528870633537433624608),(712,13087522849),(713,1099002568590942322),(714,450657930411919904025178538010),(715,3514655),(716,3547439),(718,1693488165703065656),(719,1945617168411000880),(720,14631256160),(721,19647110820264355939172366),(722,3318037),(725,8670956105778502656114),(726,3514649),(727,3547417),(728,87420772114478),(730,3383583),(733,12214599737),(734,3547423),(735,14499591230488700059682),(736,14647165183078376472610),(737,119857236893724),(738,14499591248083033849922),(739,1783488131715776570),(740,1396207697397170198),(741,10884029392041627942946),(742,279803768724034196522601160718),(743,846779546565165170),(744,1292595221972615200),(745,3186987),(748,1801504180029521972),(749,10551974489564368805902),(751,3481903),(753,34155991687194967395319822),(754,10551785333982039891993),(755,12618117938603604238358),(756,282270278373146871828672757766),(757,124256962101362),(758,1589801458478759958),(759,26297162157928485549760526),(762,3547447),(763,1035946124278677616),(764,1017928976990388338),(765,14631256202),(768,986406527370879090),(772,3547457),(773,107295856132375647535620130),(774,1040455771757142191),(775,986407080079573106),(776,22415155267),(777,3252579),(779,15052993570294320398402),(780,3252585),(783,1058472918307479666),(784,124257096343666),(786,981851246267523162),(790,3481935),(791,3514703),(794,29319845722928921377816598),(799,1058472919582457970),(800,74055451266559894323773554),(801,842273197286178931),(802,34155991763778153507848224),(807,8080642265625910141042),(809,10604331038),(810,15436169318),(811,12483190880),(812,102265185525790),(814,1589895470011703334),(816,1400676665629884454),(820,1130608),(821,127558851551271),(822,1058448728514674830),(823,122406174417886809864421391),(824,87971601793039),(825,121506236358689),(829,15704604778),(835,11677196303),(836,1042382087290659613793833115686),(839,511822898926746058105587992600947309428764),(840,107214867447922),(841,842273747041992818),(844,1058473471284396146),(845,1053963273782313164),(846,945866984972869747),(847,11437508310082001494038),(849,842273747108970610),(850,842273745968218226),(853,11806208973589243494429),(854,8560329705972183711912),(859,842273197487636595),(860,4665484102188652763256395961466894),(861,8486344547653704138866),(866,8338910223695779127410),(868,11142617126028152455182),(870,100065222270992),(871,981886985562497081),(876,87421711687744),(877,91277921235013572783104045),(878,102265051283517),(881,8671005642625087955083),(883,119852807954519),(886,16624574865262352122691598),(887,61146921975065661993044060364001869858),(888,4169401058205691854880),(894,126454307012641),(895,129207314784426),(923,12322934004627232448586),(925,12214943798),(927,12483379258),(929,1130560),(931,57128054056024804384047118),(932,1445717610041311280),(934,14508844018487257410486286),(939,1130592),(941,986406528176349339),(945,11437373169657520111647),(949,2951812335760220307470),(951,1130616),(957,767592344306962147308412084274),(958,15705260128),(961,129207784661197),(971,15704998026),(984,963872582959571002),(1014,2730433392477196206094),(1071,10604445729),(1074,1504264404458881094),(1075,986395533261389980),(1076,1058470171944280203),(1078,3383655),(1080,842260551895359521),(1081,2629919),(1082,102816619552880),(1083,26599578080260235488075790),(1084,31133049948863736691679246),(1085,126451421356128),(1086,126454038577241),(1087,69518842983037269615321177),(1089,10201464921),(1090,1589806406348177440),(1091,2941215),(1092,8782530966338704686193726175051807),(1094,3449209),(1096,299616552525263421529146122272),(1097,2730433400723600564246),(1098,837722313356206107),(1101,3383599),(1103,1035914782559297551),(1104,36574286124865180886564896),(1106,113643491678320666228826199),(1107,842260002139545633),(1108,11843318655411846119453),(1110,36574175493948582075834438),(1111,36573843430029008950460454),(1113,3481959),(1114,3088695),(1115,1058466873409683661),(1118,11142297321521979711530),(1119,819740898450939932),(1122,11806425149669892284448),(1125,15839617219),(1126,14631256171),(1128,10604380193),(1129,1020099166546597742856454406176),(1130,13020586122),(1131,968374535870169230),(1132,11437526296992653131814),(1134,436899746356125713),(1137,86870680412193),(1141,19647258394216945615552526),(1142,1585333046042394656),(1143,14362427478),(1144,12215115830),(1145,3514721),(1149,3449143),(1150,3579078221848289452046),(1152,837756952402681914),(1153,1179729),(1154,33853022344527157685223464),(1155,102815746203675),(1157,14765744323),(1158,3383607),(1161,2629943),(1162,2398324453952576544793),(1163,2810167),(1164,16926990828142991851642902),(1165,3449175),(1166,2810143),(1167,26599578080272879938953242),(1168,3383639),(1169,3088727),(1170,2547999),(1172,1292563332980850710),(1173,1288047087694561297),(1174,120409073991837),(1175,1062978719843836079),(1178,117659958714422),(1180,981870487184056384),(1181,14315123807345938333762),(1183,26296202859679909463449626),(1189,986391133402873998),(1191,118209782136970),(1192,102815008776282),(1194,788217356300238987),(1195,842269348257251467),(1196,14430003350),(1197,1062978718233223343),(1199,19647258394225192422604814),(1200,3383631),(1201,34155733468821026131673119),(1203,2941271),(1205,15705260218),(1206,1504264402646474766),(1208,1040432130981970062),(1212,15503745190),(1213,13208413754460270542886),(1214,19647110820264355939139598),(1216,13208332681419566800943),(1217,14508844000472858901004302),(1218,3481969),(1219,436896997509955606),(1220,873801142785794205),(1224,12416630957),(1225,8486484158686758821927),(1229,1544801199621603384),(1232,71946493676246668789299004826024402958),(1234,819734300642762767),(1235,13872496542212319518776),(1236,13872496542762679066649),(1237,128649974456375),(1239,1441255788969918496),(1240,83567246254135),(1242,990912328639144095),(1244,13872496542762075086873),(1245,13208332681418425950255),(1247,129207784136843),(1248,129207784038539),(1250,129207784399021),(1252,13086695479),(1254,14564376775),(1255,279794095952431733781381193750),(1256,19647258430258388293386262),(1259,14698438810),(1262,95667175825457),(1263,79169199677487),(1264,1053963273782313099),(1265,57124143269711187126960142),(1267,3449191),(1269,118211594494102),(1270,120410617782426),(1271,14497276099),(1273,31435871654542306642878486),(1277,1035928531555958934),(1278,26296534923593984359268377),(1279,720663361889640587),(1280,86867861430287),(1283,34154552733070276901994527),(1284,12987016787981636993041),(1285,4169450606599229636640),(1287,129207314784410),(1289,8670987639222433071242),(1291,19647110851799450076315670),(1292,106664977424522),(1293,106664910119050),(1299,16926990841650492131688462),(1300,299615645461891771489036132384),(1304,29319698144468883111936022),(1307,29319698112917294823981078),(1308,29319698112917294823981070),(1310,1062970472500002995),(1311,968361341327909006),(1313,1657386792527863856),(1315,1585329197751697440),(1316,819741997224288271),(1317,3579064711052293357600),(1318,102815746965565),(1320,1657386792527921249),(1321,990912328303599755),(1325,34154552733070276633559054),(1326,12323397936960361390094),(1328,34156139369260889183813712),(1329,1040455772025569327),(1330,123616834470152191827386402),(1331,4169450606599229489222),(1333,10551929453568162258970),(1334,289712427268365160154757873716),(1337,127005875232906),(1338,8080547705979137163423),(1339,10551929453568162258958),(1343,500915750973232424705161973518060919259202),(1344,36574286156395326617550880),(1347,128657491673142),(1348,106397794988027802357596174),(1349,11437373169657520209951),(1353,36573843362462369485094944),(1355,127000640020519),(1356,13577312603837364265008),(1357,7626485626920758319577906935300162),(1358,13577312604388730609711),(1359,4169450606599229603872),(1360,12987052816778589241376),(1363,990912328102273183),(1364,4169432588352093552672),(1366,127008761258150),(1367,1058466873409683595),(1369,120960976576587),(1370,34155991687204313848217632),(1372,16926990841650492131713038),(1373,824246703410585742),(1374,100957333674372041076719688),(1377,968376734893449369),(1382,1040428282691272873),(1385,7896026206101379940494),(1388,1058466873409265803),(1389,1058466873409249419),(1390,127008761200778),(1391,100957481266341228285886534),(1394,102815008776304),(1400,1058466873409495179),(1401,8670987616130876784779),(1403,129207314636939),(1404,100062068351030),(1406,102815747006621),(1407,12215058489),(1408,119859251167286),(1411,123615100291544634567647238),(1412,56523849616816649693036575),(1416,819742553087795254),(1417,1058448728716075162),(1420,1058448728715944075),(1422,128657491476510),(1424,986403780672577695),(1426,102816485294234),(1427,819754099772031030),(1428,279794095989347741577211330592),(1430,1058449279075868826),(1435,8670987648018593210506),(1436,10551947455322220896270),(1439,571996609764109550677930729494),(1441,8633913992245169840270),(1442,126458267320470),(1444,411078048925822023393198867443441444667426),(1446,1040432681274695830),(1447,106664373108874),(1448,1040455772025569454),(1450,120407194820704),(1453,129207851409579),(1455,11031603344631304355874),(1457,1040450275608436886),(1458,120410080534685),(1459,1053921484755968033),(1462,1035927976296177703),(1464,87421510402063),(1465,74051170959814380025741344),(1466,129207784546474),(1467,119859250970654),(1471,12617969311018801094687),(1472,1062978719844090060),(1473,837756402579406875),(1475,120406858768467),(1476,26296202859679909463449614),(1477,1504264404458881038),(1478,34155991790804699544371238),(1479,86865713946639),(1482,986391134678106271),(1483,86871821648015),(1484,873795096478564507),(1488,1035914781552861214),(1489,128653464518689),(1492,98967590600768),(1495,36574286124867380446691360),(1496,102815008776256),(1498,126458199072832),(1501,101716571013289),(1507,129207784300717),(1508,842269349196808334),(1509,87421577068602),(1512,1585329197751664672),(1514,981868288160776281),(1516,96217938911248),(1519,968374535870095503),(1520,986391685037899935),(1523,31133418919791602235080726),(1527,1058470170803527855),(1530,11806425149670160719904),(1531,129758144512139),(1532,990912328639144093),(1534,10201276503),(1535,14362542169),(1539,13208337187767973240879),(1546,15705260096),(1548,873801694353678490),(1549,1288055334098952214),(1551,14161338506),(1554,15200626076826045120544),(1557,127008760987814),(1562,824246703410593945),(1563,8707921672960638042284),(1568,8634098664021563957402),(1569,86867928817694),(1573,13872496542763753201720),(1574,8670843516337842946223),(1576,123615100178952994481725446),(1577,120410080764061),(1578,1058466323049701515),(1584,571996609764109550677863374870),(1588,1040455773099319465),(1590,8523364137141049614495),(1598,15704998003),(1601,119857237540957),(1603,69518842685763405895426071),(1605,1035927977906790439),(1607,13577312604388260847663),(1608,129207314825355),(1611,1771099121151472033814),(1612,9664077871),(1615,13577348635934797389921),(1616,2373324208112046637570627813646370),(1618,6510223424),(1619,79169132552207),(1620,75870664663065),(1621,119857371365409),(1623,34156139337732941200875552),(1624,11142545051387255144486),(1626,648575525241348134),(1627,119853277724753),(1629,34155733486830477442932768),(1631,1945606172422307854),(1633,123314123386407213708361757),(1637,85769423691809),(1638,1072111387911702669827462397966),(1640,102814874558560),(1641,16926990787607296603275286),(1642,10588822942266880737311),(1647,13023883245182758805518),(1648,113647623771502378138214455),(1649,15436537968),(1650,113643491624268673533354039),(1651,15705260144),(1655,98967590600816),(1658,36574175471427285001044000),(1660,12483190848),(1663,1058466319626903691),(1669,15704998008),(1670,128655343992862),(1671,15705260152),(1673,128658297274470),(1675,128655344189494),(1677,837756396002205711),(1680,83570400698401),(1688,126451354099783),(1689,837753100084912186),(1691,1058448728514699406),(1692,1035894442332856384),(1693,1585350638228439072),(1694,981863889644150799),(1695,11142815284410213326886),(1697,15704998000),(1699,128658297012326),(1701,981886985429156008),(1704,34155733468806181718056982),(1705,1058470170803527819),(1707,1058448728111824942),(1711,1950076232918024206),(1712,1040455771018895529),(1718,34155733468816078933450784),(1719,102264246001680),(1720,102264782872600),(1722,128655343943704),(1723,119859250855952),(1725,87421711687776),(1730,1040455771018879144),(1731,1040432681274704047),(1733,126458468450406),(1735,12483190896),(1736,14362214489),(1737,12483231859),(1739,117660227149882),(1741,15704997984),(1742,13208765039629923311714),(1746,1058442681200550027),(1748,1040455772025577647),(1751,1400667868462891030),(1756,819738700904136727),(1759,34155991687204313848209440),(1766,12987016787981905428497),(1770,8296213649545309759541139105619982),(1771,8670843515787281645706),(1772,31133418919791602235424800),(1774,102814874558576),(1779,19647258430245742634549270),(1780,11142342363015744405542),(1782,1072087206259336866963938205728),(1783,2398342468351690014751),(1784,4169256927072885145631),(1786,12483379315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c05d82cf00ed 0x143c98143086a 0x3e606680f90fba 0x1f920a1c16b0111) (w 0x1bc43fc40f981f2 0x1f140af832b0652 0x12435a407f80fe 0x2f7c4ef8865078a)) (q (w 0x235c3bb87f900a2 0x1dc3d68109024e 0xcac19485630abe 0x3343e287450fd2) (w 0x1fc3ee80050f26 0x1263f280f90df2 0x1fe666824d0ff1 0x18243f689070645))) (q (q (w 0x8dc31880510482 0x6e40fc86110cda 0x1c740aa832b0652 0x11c3f287c50092) (w 0x3342b187ad000e 0x1fa003c0050f26 0x224c03286310142 0x55400387770992)) (q (w 0xca43f280490e3a 0x143c987c50656 0x1e43483de800b 0x136c0de85251501) (w 0x14d45a84049878a 0xcd4198829d0ae2 0x3cc097407f866e 0x121c2c040cd80b6)))) (q (q (q (w 0x21d43df40f98812 0xc8c10b8a4c83bb 0xaec2ff82b3056e 0x90409785a30b6a) (w 0x7e4336823700a2 0x6e44bc822301ae 0x7745c58756842f 0xe0c09785b90c5a)) (q (w 0x1c3368bef00a2 0x1dc02388690ac6 0x89e0138656800f 0xe7a003c4a7000e) (w 0x14405086090a2a 0x2f4451c8a370ca2 0xf140dc822301ae 0x34cc05f854a846b))) (q (q (w 0x77432b82350a16 0x11c00381b9042e 0x11dc26f40078ac6 0x1bd412483c5049a) (w 0x157c1e886571b1e 0x158c3db873d1b26 0x16d44c285ff000a 0x33e468d812f0b72)) (q (w 0x1c08e85630252 0x23ec34f8558800f 0xb0c48c41dd911a 0x149c2f64217829a) (w 0x2dc2148cbaf0926 0x158c03b894b0792 0x346c08e429380a2 0x19432942b38ac6))))) (q (q (q (q (w 0x19b469b81be856f 0xb3e2b88b4e837f 0x37d416782b70239 0xade02880470526) (w 0x194c0c0866d0d0d 0x1de2167c04700a2 0xb3c38f857100ca 0x60c32142cf808e)) (q (w 0xb3c060895113ae 0x37d415b856100ee 0x11c37f8076856f 0x6940718cd2859f) (w 0x162411c80f10b06 0x834184824104aa 0x195c0008389064a 0x9c41d5814700c2))) (q (q (w 0x129c4b88d8f19f2 0x1c6415981fb10d2 0x144207855f0ac2 0x11c03b82b70052) (w 0x1bd43db873d1b26 0x7ee002856307a2 0xb2432b8d330521 0x35c423686730756)) (q (w 0x2f456c88d70142 0x364c0fd81070526 0x1442b1804700ee 0x32bc14c41fb856e) (w 0x7fc08e8b8f1402 0x14242bf8be1165a 0x2bc4629850508da 0xe540fd81fd0216)))) (q (q (q (w 0x7ee0238077056e 0x34dc5e48b250345 0x7f433441f983f2 0x6be0cb81ae841b) (w 0xaa43b1802b03e1 0x16f42fa8a6b14ee 0x52c38d41f1800a 0x52e0a886d50d66)) (q (w 0x5460b388851b99 0x14238846f14d9 0xee422a84d68473 0x100a148c0650a9a) (w 0xc25186990b3a 0xa941538265034a 0x1112149c8fb111a 0x12d44f588d50086))) (q (q (w 0x256400d800307ce 0xd1405a8b628567 0x1140c142b792b2 0xadc2878b750a7e) (w 0xacc25189590a76 0x18c02e85828567 0xc5417d42b7800a 0x14407081f885e7)) (q (w 0x4b218fca7714d6 0x242193c2a5124a 0x2e0c6f3409182aa 0x216420882d10dba) (w 0x1f5c397814d0632 0x1dc57b8d8e829b 0x7f429b8ce28653 0x3040508329029a)))))) (q (q (q (q (q (w 0x2fe05f86e50cd2 0x11c00182791a85 0x9e443a89fa829b 0x17dc0a680bf0566) (w 0xcae0a680bf0566 0x53419487fb11a9 0x60415c432d8656 0x2fc1958329065a)) (q (w 0x60205fc7fb029a 0x6fc0e042b98ff6 0x42c02180770c7e 0xae40fe82ff0076) (w 0x15fc28241c1817e 0x42c578839505fa 0xae603b866903fa 0x5fc1b283090711))) (q (q (w 0x175430986190b82 0x8b4123824303d2 0x279c2ef85ff0456 0x2ce42db85b90b6a) (w 0x212c17ec40b0532 0x7fc336863f023a 0x377401d80430e16 0x2c6439787d705fe)) (q (w 0x19a4410820d0052 0x1e9441e876507ce 0xca616f84ed017e 0x7fc33682fd0239) (w 0x1f5c6ee803b0e16 0x3154397882105fe 0x1d940148b1903fa 0x13b405f87a5107a)))) (q (q (q (w 0x19a4425832905be 0xae419482ed0946 0x29c10b403b8382 0x44c0ff85868383) (w 0x13243974217824e 0x354c2bd83830146 0x131c24c84831702 0x17fc10b811d0816)) (q (w 0x17c4486862d1166 0x1e945a280a1054a 0x1fec46a8265017e 0x212c67380770076) (w 0x4fc14c42178fae 0x1dec2f8862d0772 0x354c0df8383023a 0x13ac20f89c1137e))) (q (q (w 0x2fc3eb8285042e 0xec3fd88d504ca 0x21641a0834b19ce 0x26ba10bc07706ba) (w 0xae657e80a31996 0x128c287853b02c5 0x8a0b1c1a70426 0x1b0c12086e50776)) (q (w 0x7cc11581b1076a 0x17fc15c872f0532 0x17c448685df0c5a 0xa141c180390ef6) (w 0x27046a9800b10b2 0x102c3eb87a5138a 0x2e05f8163023a 0x30c51380d30241))))) (q (q (q (q (w 0x1f5c15c872f0532 0x284154890d0bfe 0xa140b1840b0f4a 0x2c2758b450842) (w 0x58c13b8265023a 0x2fc01d87fb11aa 0x2942ba85048017 0x49c0df8113007e)) (q (w 0x58c10b80ed0016 0x83401d87fb11aa 0x2e05f8ce700ee 0x19a2011c28d0401) (w 0x55441740398216 0x6ac290403b8e5e 0x124c1438238814b 0xd8444686470ab6))) (q (q (w 0x28dc49f85b70b6a 0x55405b8a6b123e 0x1e9441e87d7050a 0x2c18c40d390b2) (w 0x2600280088017 0x11ea089c00514fd 0x1419d4121800a 0x6c6002893a82c7)) (q (w 0x17120f9c0050c2d 0x142c1420d800a 0x8e60028b06842f 0x314215cc0051535) (w 0x1404542fd800a 0xca6002866e8117 0x126a078c00501e1 0x14661432b800a)))) (q (q (q (w 0x3de00280f6865b 0x2682197c0050bd1 0x141fd433b800a 0xd6e0028dd48683) (w 0x1102124c0050491 0x141df435d800a 0xe7e00283d886cb 0x4a1dcc0051111)) (q (w 0x140004013800a 0x85600282148003 0x12d2002c0050a9d 0xb0c4e843bb8072) (w 0x1b9469082650602 0x1f5c05e8b9517c2 0x1e941dd80a1105e 0xe433486010d26))) (q (q (w 0x2c942868218877f 0x10841a58893023a 0x30c46e83470d86 0x1a4c1df872f0076) (w 0x284300838308da 0x19a4235846513da 0x1fec41780390776 0x2e00583e70fae)) (q (w 0x3a201ac1110069 0x21c445340398252 0x3a60fe85368077 0x127a03ac15d00e9) (w 0x49c19c4111886a 0x2dc28c8a6a824f 0x8661f3846482bb 0x9bc0d8c2170361))))))) (q (q (q (q (q (q (w 0x124a137c2a5134e 0x24844798417170e 0xd0219cc5ff0c0e 0x125c1b5801108e2) (w 0x23cc06880cf0926 0xc9c01585f30b5a 0x29c0a78ab9054a 0x4407980048683)) (q (w 0x4b42ed8493092e 0x16b42cb88f301a2 0x722002c0a7029e 0x2141fe80990b4a) (w 0x46143814f019e 0x11c41b4826f065d 0x124c24b80f3002e 0x16d4328812d0bb6))) (q (q (w 0xa1c00885a90b5e 0x17cc4d4855d054e 0x29c1a080050d2a 0x1622002c43f029e) (w 0xcc41c64011842e 0x128c2fc4017867a 0x2660cd872e810b 0x3ce3d581550e31)) (q (w 0x155a0a7ca130409 0x28421582a9116a 0xe320cdc95913de 0x60c19e8331030e) (w 0x8161e284628393 0x284154426f80ca 0xcd434e8272850f 0x1f1a19ec11d0666)))) (q (q (q (w 0x226c33a8757191e 0x4740d5833d045a 0x61c33484ff0a12 0x78c39d80470666) (w 0xccc0a781c90caa 0x21da19ec1870306 0x1d5a1a0c353086a 0x72419e8369804e)) (q (w 0xa7417a89d6867b 0x60c199814f0006 0x327c334436b830e 0xe3644d86751006) (w 0xe343348de90f8d 0xdac27f85090eae 0x1a8c39d81ab03c6 0x61c0c18333029e))) (q (q (w 0x4740e48655067a 0x17ec2b8829c829f 0xe3606480dc86d7 0x29820c4c9c90311) (w 0xf1426d88ef0866 0x14242bc86690b26 0xf8c3cb88cb1006 0x1d5c485846d030e)) (q (w 0x60c19983351642 0x219a0e4c1c90caa 0x7241ddc90b090a 0x12740c443bf8306) (w 0x11b424288ef0a8a 0x1d5c234856b0906 0x1a8c17a873b1006 0x15c433d855f0006))))) (q (q (q (q (w 0xcd40c381c9077e 0x6260a781830666 0x53e0c1814f06d6 0x2f44144836d09c9) (w 0x17fc3238323064a 0xa061408b4c8393 0x278a151c1a50545 0x361c08e43bf8142)) (q (w 0xd8c10b8214878f 0x11441d983b50032 0xd1200cc0cd01de 0x27fc3ab40cd813a) (w 0x235210ac2df1796 0xd24086436393ae 0xece1f3854306b2 0x34fa1ecc3590689))) (q (q (w 0x59c41543df9326 0x20aa1f1c7d30d7e 0x3cc3da43fb895a 0x8fc0ec84ba81e7) (w 0xcfc2d041d9847a 0x3f41bb8b54847b 0x25644f58344867f 0x1bd40a3871886ef)) (q (w 0xff604c882e828f 0xf44204c4850431 0x217c265815701fa 0x12d4327833e882b) (w 0x4dc2e18478867f 0x16840af84070bf6 0x105405e833f07da 0xf442b18478826f)))) (q (q (q (w 0x51c67c4137826e 0x5da0a3c3d10ac6 0x8f42b38ba30822 0x4dc0a381ff01e6) (w 0xdcc01f807a826f 0x14bc1d68177004a 0x217c0a081030432 0x4dc2c888d103fe)) (q (w 0x12c0768124804b 0xc5c09b814101fe 0x7fc0bb88d1004a 0xbec09b4025826e) (w 0x7fc18b81368097 0x4dc0ff80ff0096 0x12c0fe80468097 0x960bb8025026e))) (q (q (w 0x2f410a803b0271 0x940a0815702b6 0x59436c404b826e 0x2b0c08a811f1af6) (w 0x9609b80250096 0x2d9a025c3631729 0x1f5409a8ba30152 0x44c523407b8282)) (q (w 0x44e05082b28153 0xdc41d181630bb1 0x26e42ae80950126 0x33c06884970926) (w 0x24342d688f30d1a 0x11c13282a50be6 0x24e21f82c90006 0xc7204acbc90239)))))) (q (q (q (q (q (w 0x6ac4c082a904ca 0x3461828322819f 0x1922092c39f1461 0xc7c08e41378526) (w 0x57e0fc811c828f 0x4720b1c31f06cd 0x161c08e4177834e 0x7e644a8816834f)) (q (w 0x361211ec8730b0d 0x8f418f427f84fe 0x7dc085808e847b 0x5e4116431d8ede) (w 0x7645a6431f82f6 0x6be12c81ae83b3 0x29da057c0b7015d 0xa040ec433f99aa))) (q (q (w 0x10ec0f941d98372 0x2dc159801483e7 0x2d6c4b842818142 0xd8c034818686c7) (w 0x1a60dc89790c1a 0x234a1b1c0f10b11 0x147a1b3c257079e 0x4720e4c3c50392)) (q (w 0x128c306437183b2 0xeb6227876a86e7 0x47468d824908a6 0x1ed41e2896b06e6) (w 0x4a43d787b70e7a 0xdcc08e44118ad2 0x1f8c3d9896b1be2 0x645e844118822)))) (q (q (q (w 0x1924315812d148e 0xf1414082930b6e 0x1f0c3c782710f6a 0x15a403b87b70e7a) (w 0x6603b83190822 0x16dc1c482e50259 0xb1414082930c06 0x643d988250f32)) (q (w 0x6618c80770822 0x10460dc897906e5 0x3ca00cc01907d9 0x32ac2b480190252) (w 0x54a00cc0190252 0x128c34c8aad019a 0x144410940cd816a 0x6dc6f484cf03c6))) (q (q (w 0x1b520a9c61f034a 0xc2400841b78872 0x13dc03e801d0616 0x2584303892b12da) (w 0x95c1b380750b6a 0x4607180e500aa 0x45c12480690239 0xf4437a80110d62)) (q (w 0x1cf43e187bf000e 0x2a82003c7af0f6e 0x6303800111e6 0xf4437a800709ee) (w 0x1edc3d784ed0896 0x1efc3da83c50f86 0x61e28000800f 0x85c32880611abd))))) (q (q (q (q (w 0x3940718a4701e2 0x10f41964011822e 0x7ca02ac20f146e 0x1dac51c8387087a) (w 0x4402a80f100b6 0xc2412a8a650b12 0x461c483250616 0x9c41e886f50002)) (q (w 0x6422580070f1e 0x1f0c39e87b709da 0x1e3df87b5078a 0x47202ac6750391) (w 0x158c003406984fe 0xe0c3188b8a800f 0x1c612680710676 0x1cf43db81291a36))) (q (q (w 0x4dc5504075878a 0x9c403ec0150502 0x4741b980730f1e 0x1ed43df83c500ea) (w 0x128c00c87af0f86 0xfe41a14075800e 0xb9453540f189c6 0x45e30185b70712)) (q (w 0x1c20e4c2c50526 0x21143b68859078a 0x14ec25b407180ca 0x60656d818083e7) (w 0x2e0c242816f019a 0x128c3c181290776 0x191c0788904819b 0x16d41e083bd111a)))) (q (q (q (w 0x3340978a390b6e 0xb3437285bf0cce 0x10cc03284bd05a2 0xeec05a81f3002a) (w 0x1d9425187830252 0x3361218247107a 0x103424281811559 0x1e0c1dd80e11706)) (q (w 0xc0c10040f18946 0x22342ff855d0642 0x28e42db85b50782 0x90c06680f1025e) (w 0x37c46f7876513ba 0x2d40f980150866 0x12f409483bb0f06 0x47403280190946))) (q (q (w 0x104408e80710822 0x33603a80070946 0x3462ff80d100a9 0x1c408e88690edd) (w 0xf5404840718946 0x10cc3d28285010a 0x642518297002a 0xb4c1c486f28123)) (q (w 0x38407382e50c12 0x68451b865107aa 0x10cc04883c517a2 0x128c14b801500e2) (w 0xa5c00a80af0032 0x1c2518019019a 0x37c408e407180ea 0x52048c82f0822)))))))) (q (q (q (q (q (q (q (w 0xa5c1408293022e 0x20cc048879b0b76 0x128c00c807500e2 0x26fc1bd4007800e) (w 0x87415888d50d32 0x33e2038c4a30566 0x6946584075800e 0xd2c1758599040e)) (q (w 0x2a8427c8a390ca2 0x1c45c780150866 0x1f1c00c812901ae 0x1f3465287db0f56) (w 0x1c603a80070fae 0xba42fa85c9040d 0x28c451b86510696 0xa0400a84331542))) (q (q (w 0x128c0388791052e 0x1eac00c8ca500ea 0x1e00387cd0fb6 0x180a038c3e50109) (w 0x7fa03ac3890526 0x2b6c3ab4091890a 0x4a40ff80190122 0x238a048c00702aa)) (q (w 0x64066c48515b6 0x1c3e6812903fe 0x36a408e40078122 0x35e1a188ec8123) (w 0x1164b880450405 0x3c625784b114a1 0x342a08bc007008d 0x18041014181800e)))) (q (q (q (w 0x346c08e81b912e2 0x4a41f3846300a2 0x6e4022846a83e7 0x47402880e107aa) (w 0x35440988a370342 0x13ac23141a1878a 0x6e40ec805105b6 0x194126833a83b3)) (q (w 0x68405081d9023a 0x2a8400186510b7a 0xf140f980151b2e 0x1edc39e87b50f7e) (w 0x60400c8117000e 0x11f41ba84b68343 0x61c4f084810692 0x39c0e641d987ce))) (q (q (w 0x534275823501c2 0x76400a84330006 0x4a41dd81b90c1a 0x23540c3821c839b) (w 0x7661f3848513c2 0x73408e8df10299 0x60408b80070032 0x5360038d9b0342)) (q (w 0x68607985671745 0x5360038129029a 0x7220e6c0b30261 0x12d400a41c9816e) (w 0x10ac0ec83b283e7 0x1924050829283b3 0x764100cbd10566 0x1f4138878f0d22))))) (q (q (q (q (w 0x1e3c13887bf078a 0x45c00380190252 0x1d203ec14d0302 0x994050832705ca) (w 0x7b416280030566 0x540e48d1683b3 0x45c00c807d03b2 0x366c003814d0302)) (q (w 0x1c09481a1000e 0x5e46f487648033 0x1c00c809e80fb 0x1e3c13880108033) (w 0xf4437a8001044e 0x364c22584ed078a 0x1efc39e87b700ee 0x95c0a840118032))) (q (q (w 0x195c2b18010822f 0xe22008ccf9008e 0x944304888d0d1e 0x291c55486510c92) (w 0x352c0e1873d0f6e 0x5bc076809b0636 0x1408b86d31aee 0x44013878f04e2)) (q (w 0x1cf43db803501c2 0x1ecc22980f509b6 0x646c584f50072 0x546cb81bc800b) (w 0x3d400c8d8b000a 0x163da87b308ae 0xd600c802703f1 0x10ac0bf8d9d084d)))) (q (q (q (w 0x223411c855d0cb6 0x180c05080b310da 0x1b3c1c489d10bfe 0x208426d80350a82) (w 0x362c27a88cd0022 0x1d4417282e90032 0x32dc09240358ad2 0x541a981f90dce)) (q (w 0x142b48751006a 0x1600880191b16 0x1efc0048061075d 0xa5c25284ed0b8e) (w 0x1bd407280e3004e 0xb4c05083830f6a 0x112c1f384b50a5e 0xd0a01ac73d01c2))) (q (q (w 0x4ac27c40398c8e 0x1ed4059c433078a 0x543dd83530f7e 0x4400287c3006a) (w 0x9c22f40358032 0x7ca072c01901c7 0x1bcc4e880a1016e 0x18b439b40ed917e)) (q (w 0x106c31c883301eb 0x21643d480b706a6 0x2a8208bc383109e 0x191c1c4812b95f2) (w 0xea431e89210c12 0x5408b845f0866 0xb4c233821907aa 0xb9407280ed090a)))))) (q (q (q (q (q (w 0x1401a80e705d2 0x4400c812901c2 0x346c1d68248800b 0xf1439e87b70252) (w 0x3b66d2873e806b 0x10f44c288f30151 0x2a4c30286070876 0x2a61e284db0712)) (q (w 0x90412b80ed1aed 0xf1401a8ab5023a 0x1efc26d896b0f66 0xd622f87bb0f86) (w 0xd2076c3cf0119 0x6400280e304e2 0xc0c6508318806b 0x15741c4855907ee))) (q (q (w 0x16d444685ff0c4a 0x13d409785a30b6e 0x45e2b488190ea2 0xc1412a8363064d) (w 0x2a455a82e10606 0x15a440c8751196e 0x16c18c845f09b6 0x1b3c08b84f5119a)) (q (w 0x646c580e31602 0xd60088005006a 0x16e6f382e1064d 0xe3c27d80f906ed) (w 0xd242228301021a 0x183c4f58389094a 0xeec1f381ed052e 0x2a7c27886f081f3)))) (q (q (q (w 0x45e1c78444821b 0x536523846d0965 0x27ac3748117068d 0x4b405080a70c1e) (w 0x20cc0a686510b7a 0x1efa08bc3e710b2 0x28402d87b5029a 0xeec2ff864701f2)) (q (w 0x16e0f682c50252 0x16d409680a11689 0xf9c0f6811700b6 0x130202dc1290776) (w 0x20cc06b8987078a 0xd4c0ae891f07de 0x211442788590f52 0x39401a844b0032))) (q (q (w 0x16d432385b90c5a 0x212a06bc005025a 0x3e621985e717a2 0x246c32380d708be) (w 0x2bc09685b70b6a 0x1400c805b002a 0x13b4008803501ca 0xb1449f801480b7)) (q (w 0x345c14b80af84ca 0x16c2528d0b0006 0x64002803501ca 0xd61f680058022) (w 0x102400a8bb50165 0x1eac07080e70dee 0x12641a581ee80b7 0x38c05082970852))))) (q (q (q (q (w 0x191c2de886d025a 0x1f1c1f3814d0ca2 0x1f5c008803500b6 0x2ce00287db0032) (w 0x35e219839f146d 0x16c06b80b30029 0x1d0400887d7194a 0x643e987db0f56)) (q (w 0x27c00287cd006a 0x6422f4005800a 0xfb4008c00502aa 0x121456d87428033) (w 0x4409481ff013e 0xcea002c019000a 0xc92008c599063e 0x73200cc2c104aa))) (q (q (w 0x2974098403580c2 0x191c4b086510b7a 0x109c1f083d880b7 0x2ce1a380618846) (w 0x5a05ac4470169 0x1ec4164017866e 0xa9c141832e80f7 0xac0d5805f0552)) (q (w 0x17d409681310057 0x266c21c40d78b7a 0x39e164855c81cb 0x291c1a980f10981) (w 0x4a6218842d078a 0x632096c9bf15e5 0xa5a0a8c107072a 0x520b7c14d0cba)))) (q (q (q (w 0x2920c0c14d0252 0x34ea052c63d0bea 0x144c05e869b08da 0x40614b83e70202) (w 0x686006814f0add 0x15c12781ab0455 0x6f638586a70e0e 0x1f0a092c3530249)) (q (w 0x100a073c6d301ce 0x61c56e41c3830a 0x73611b811c8393 0x4720ecc23f0239) (w 0x6e408e41ef83ee 0x1ae035811c8373 0x4720dac1b50239 0x96408e41f384b6))) (q (q (w 0x7e6250811c83ef 0x472101c2230d59 0x2d3c08e420792b6 0x866566811c842f) (w 0x472113cb990239 0x2cdc08e42359776 0x8e6336811c846f 0x47211fcbd90239)) (q (w 0x31b408e42479832 0x956306811c849f 0x30da12cc4dd0239 0x361408e425b8446) (w 0xa0e4aa811c84ff 0x472158c2230ad9 0x255c08e42c99b4a 0xb961d8811c85a3))))))) (q (q (q (q (q (q (w 0x472026c2230099 0x68c08e40898112 0xba6589811c8347 0x472175cbc70239) (w 0x6b408e42218442 0xc0e497811c835b 0x472184cc4d0239 0xc3c08e425f84be)) (q (w 0xc6e11186ba861f 0x4720c5c18b0239 0x88c27041b38366 0xcbe28b811c864f) (w 0x4721b1cdd70239 0x23c08e411b8236 0x1be037811c811f 0x4720e5c1cb0239))) (q (q (w 0x88c36443678ae2 0xdd6371811c86e7 0x472093c1270239 0x2d0c08e406d80da) (w 0x1ce039811c86ef 0x4720dfc1bf0239 0x88c19e41438286 0xc7618e811c8447)) (q (w 0x47211ec23d0239 0x11408e433d86d6 0x6be0d7811c808b 0x5208ec4110239) (w 0x31c09c436b804a 0x14821bdc0250282 0xde40738439152e 0x22a073c7c30da6)))) (q (q (q (w 0x2f44248836b05b2 0x1a544b0892111e6 0x22e26d855d0d1a 0x12cc18384850dd5) (w 0x10cc1b587210152 0x310c5bb85690116 0x1c64276872f0cb2 0x1c9438f87270e22)) (q (w 0x97438d872b0e66 0x22216cc2a1000a 0x35c46b7816d0792 0x416b88c501da) (w 0xf442b086f508f2 0x1eec3df84db00ee 0x33e416287b70f6a 0x364c16c84ed0ac6))) (q (q (w 0xb5e34486028113 0xa8413887ab118a 0xde60d587c309b6 0x136c076823f042d) (w 0x6843a18655058a 0x8fe16c82a106ea 0x236481808d0d79 0x201c36f8bff01c9)) (q (w 0x19a411f845e81cb 0x8fe16c82a106ea 0xdd411f806d042d 0x6860d082d90542) (w 0xa8416c83750edd 0x10cc09241a18342 0x6ac1f6816f0f92 0x1f343eb8ca509b6))))) (q (q (q (q (w 0x1eac3a087c70fa6 0xb9c594416f8542 0x9340d58379117a 0x8fe46285ff1136) (w 0x362c1e2814d0465 0x181c479823f0fe6 0x5360d08089118a 0x14bc1aa84130029)) (q (w 0x2b641ca846d090a 0x1efc18c8669020e 0x5bc16282d9029a 0x20ba0a6c1a10112) (w 0xb140a6882b047e 0x5360d0808902de 0x2b7c13580090c45 0x198c1d085f50c5e))) (q (q (w 0x15a401780630cca 0x6ac5c6803712f6 0x1f5c6528bb509b6 0x1eac3a087d30f9a) (w 0x10cc16284be8013 0x121456c8654805f 0x19a201bc6fd1b16 0x332c18c848515b2)) (q (w 0x2416c8037005e 0x6840a6802506d6 0x10dc0d8402f89da 0x2e402e83a1085e) (w 0x131460388af0162 0x21ec126835313e6 0x209c415882f16da 0x24162802f0eaa)))) (q (q (q (w 0xa840a6802506d6 0x2f42004c1a109da 0x18c4328867f0302 0x13b427a85691bda) (w 0x93442788030f86 0x1dba017c7db10b2 0xd3427a848515b2 0x6840048833005e)) (q (w 0x6da004c08905b2 0x24040a1402f976a 0x1eac23c81670d62 0x244c54540378f6a) (w 0xb2410b40638642 0x90412b8d6f00d6 0x158437a8001064a 0x9c43df871907a2))) (q (q (w 0x1ebc3da87c30f56 0x158c00384ed0f6e 0x1962035c0090542 0xda044c009000e) (w 0xde03580890ac6 0x1edc27680010f69 0xf442b086f50f86 0x1eac13887bf118a)) (q (w 0xde2b180370542 0x158c01b83d108f1 0x1b4c20f8c60806f 0x28405e80851a66) (w 0x1c0fa82a10566 0x1f0c00480370946 0xa9c130851a80d7 0x90428484d91106)))))) (q (q (q (q (q (w 0x2fdc29e8b3f034a 0x2bfc20f81f904b2 0x28405e80850392 0x128c15086910566) (w 0x24003803703ea 0x2c60b680c68113 0x26fc09682630506 0x133c2f588d50376)) (q (w 0x128c17582db036a 0x1cc04484f48173 0x1a4400381f50172 0x1ce01b82a10012) (w 0x1ed40358d971ad9 0xa843d582710f7e 0xc9c159406b80e6 0x99415140898946))) (q (q (w 0x17d41a28403155a 0x194403887830a8a 0x32945e883ed1142 0x10cc25187d70d22) (w 0x1cc04480150f9a 0x2e61508009006e 0x28420c834b14c5 0x5b46538372825b)) (q (w 0x2ab40d2812d027a 0xcc2cc8921068a 0x194432380710f06 0x2e457f8bd107da) (w 0x128c3eb87cd0866 0x7d40398089002a 0xa840048691000e 0xb9c08c40b9806e)))) (q (q (q (w 0x4661268b2905c2 0x156c1d183f90241 0x1a3424b83430d56 0x17cc48688f30bfe) (w 0xb845b984028243 0x364409088d904ca 0x69408c883d105e 0x1e0c1a2835f155a)) (q (w 0x128c348844b00e2 0xdc0398089002a 0xb1403582a10012 0x338434c41218172) (w 0x46430181a5111a 0x48418c85a1118a 0x22400a80b9058a 0xa84004803700e6))) (q (q (w 0x6942bb406b80d6 0x13d408c80710f06 0x21643e182a10d22 0x1cc00480370946) (w 0xadc11540b98fb6 0x24340d281e504d6 0xd140688aad1136 0x2e427a80710f06)) (q (w 0x211442c8833049a 0x1ac3e187db0eda 0x22400a8691097a 0x2401b80730946) (w 0x35b43df406b8542 0x17e456c8c1e8113 0x4b409e40b98946 0x11b424886471242))))) (q (q (q (q (w 0x32941a28aad0172 0x7d403887830066 0x128c0398141000e 0xdc15080090d22) (w 0x1ac1b587cd0866 0x1a640ea820280e3 0xfb205cc4a303c2 0x133a038c7db00e2)) (q (w 0x37406c899103a6 0x4b448b82a681b3 0xa840d280d90142 0x3394491812c8233) (w 0x1a640a284d901ba 0x59421981150232 0x2e41b581410946 0x17ca06ec2c50542))) (q (q (w 0xa9c0428a63061a 0x5040d280d90142 0x1cc25180b900d6 0x4661508009006e) (w 0x65c12d86410385 0x1a4408c8c2b0332 0x2401b80730946 0x86c3ab41198542)) (q (w 0x37408c811f02ae 0x1cc00381f5058a 0x1a440358025016a 0x1c401b82a10012) (w 0x72467f83e881bb 0xaec06f809d010a 0xd340b281150232 0x2d403880dd1066)))) (q (q (q (w 0x504348800703ea 0x1cc05c806b004a 0x1e1508009006e 0x31f2004c5090ddd) (w 0x5ec03e4037800e 0x48c20283ea80d7 0x2a82038c48505a6 0x339434a88f308ea)) (q (w 0x129426d8297002a 0x1efc3d580371a8e 0x1c3de88cd1a16 0x282416a40738542) (w 0x23cc00a8d9701ce 0xacc4868921111a 0x2842ff86030c0e 0x1ed43d580750642))) (q (q (w 0xa8413880071a16 0x402042c0050e32 0xacc05082930c92 0x1c68580370542) (w 0x9b412885ca813b 0x18242fa8019064a 0x2f444508651051a 0x21404e8d9708ea)) (q (w 0x9c438c8073097a 0x342c4668265000a 0x1cf415087b50006 0x1eac00387bd0f6e) (w 0x222039c0370f7e 0x1eec466809d1b2e 0x1413883790e32 0x1cc00387bd0542))))))))) (q (q (q (q (q (q (q (q (w 0xdc3da87ab0f7e 0x3f404d818480e7 0xa8409a8003090a 0x14c23c8141000e) (w 0x14e03980f30f6a 0xc1c04080fd0285 0x3b40b886c11526 0x5f403d8297047e)) (q (w 0x25ac6a38d0d058a 0x342c6cd8d430ace 0x1c15084a5013e 0x1ce002803700a6) (w 0x36c0c2819d009d 0x121407e8b650286 0x35d450481e6809f 0x1d44fe88f30142))) (q (q (w 0x1c2435583070c0e 0x14c2b38d43009e 0x27400a800304ca 0x1c04f82c512d6) (w 0x5c46b682a1006e 0x3434162807b013a 0x366c6a1856712d6 0x14039809f1a16)) (q (w 0xe72003c053000e 0xde417882b17fe 0x100a027cabb02ad 0x14e200818711aa) (w 0x9a039c0050cb1 0x1438b872503ea 0xeda039c073000e 0x343203ac22b0cd6)))) (q (q (q (w 0xeaa002c073000a 0x6e42a54073800e 0x1a2040c0270182 0x54402487bb030e) (w 0x364c2b180770a16 0x140398081002a 0x12a419780268093 0x1a40248d8e80d3)) (q (w 0x12600280730102 0x1a6002800711e1 0x2312024c0490cad 0x4328867f0aaa) (w 0x1edc23a86f5199a 0xf442b0855f03f6 0x33e41268d930ac6 0x1a400280c10092))) (q (q (w 0x1dc0a8873e8093 0x1240028c7d0ac6 0x61a024c6571b1e 0x93c1b881450b62) (w 0x1a406080270372 0x9c0344073800a 0x25ac29480148103 0xddc05080bb17fa)) (q (w 0x61c2d88371008a 0x6e4039801504aa 0x1a408e8017000a 0x2c02022c0490102) (w 0x9c034c00703da 0x24d409240738092 0x1e3c39c8af90f42 0x1cc00a8049000e))))) (q (q (q (q (w 0x1d6c25a4073804e 0x1a406082b28103 0x1a60398049000a 0x4fa040c0c10101) (w 0xd3c1ed4085869e 0xcc04280a11436 0x1f6c219809f07da 0x1f1c03480150092)) (q (w 0x21600280070f22 0x2fd40d282e31bd1 0x345c44d86090d32 0x163c469865109b2) (w 0x2be449a87a917a2 0x1cc02480070f1e 0x114042824d00d2 0x27656c81c88137))) (q (q (w 0x15c09e816d0d61 0x2a843288ccd00a2 0x1f0c3d88089018a 0xf14002824d002a) (w 0x11403480850136 0x2742b98bf68113 0x5e25180171436 0x28640288107027d)) (q (w 0x35b432882bb199a 0x159c0b88aa10fee 0x5402480171a16 0x26c1e28005049a) (w 0x1140398069010a 0x1db4068409d8112 0x21a04fc3c511a6 0x27c44d896b02a6)))) (q (q (q (w 0x12f40248089013a 0x1a4042809b049a 0x2d22044c04500e6 0x1ac144830505c6) (w 0x12bc304859917ea 0x2f442c780c50ca2 0x22405d8bfd1ada 0x14003809b078a)) (q (w 0x1a400a8073097a 0x1160228085049a 0x1c3d2808102e5 0x14445fb40698f7e) (w 0x31a4310866919de 0x350c00387a50946 0x14024807300d2 0x1a622f8045808a))) (q (q (w 0x1682035c0451b35 0x1ac003879b002e 0x14024804500d2 0x1160138724802f) (w 0x286c03384ef009d 0x5c18880050282 0x3f42034049800e 0xc440ad811f02b2)) (q (w 0x1240028007002e 0x1f9c53980268093 0xc440248005001a 0x32a2002c017000e) (w 0x1e08f811509de 0xd6a00bc2df0009 0x2ed419685bd03f6 0x299c505843d0cfe)))))) (q (q (q (q (q (w 0x1f3c3a08a9f14a2 0x1e440ff86f71a72 0x1f5c38d87db0f9a 0x141c284892d0706) (w 0x1415584a70606 0x21b4652819e8093 0x5fc0d282410986 0x184c26d81d90736)) (q (w 0x1f6c3e687d30066 0x13b422585c70fae 0x12400b80050556 0x7ec5c540338596) (w 0x19d41a98961002a 0x12626d8a5114ce 0x5412081fb0b45 0x190c11e80e1044e))) (q (q (w 0xaac3d2872f050a 0x151c1b2404f800a 0x22341ad83b51896 0x180c0fd85b512c2) (w 0x8f40d380150bfe 0x209c3aa87010b76 0x7fc024879b0e4a 0x16f40a34049800a)) (q (w 0x14740fd867f102a 0x11841e28241040a 0x23c3998833044e 0xe0c02780490f52) (w 0x7fc18185090a0e 0xcc15584a7125a 0x40d34049800a 0x1ae38382c500d3)))) (q (q (q (w 0x1e8442788351056 0x24b40ff804f0092 0xcc15584ed0896 0x150c00a4049800a) (w 0x2a7c1a583530856 0x2042027c4db115a 0x2c3978285047a 0x102039c0050f4a)) (q (w 0x112c0f682c500d2 0x3762034c00509da 0xe0c03480150866 0xf1428484b1040e) (w 0x51a027c005009e 0x69400a835303be 0x72c07081d9022e 0x13c3d4808f0e66))) (q (q (w 0x1403982ab125a 0x213c41a806a809f 0x1cc22f804f0f42 0x171c0ff861302fe) (w 0xaac276844b125a 0x5c00280490066 0x13f451e403381c6 0x314c041848505a6)) (q (w 0x1260028103062e 0x12027c2770009 0xaac002406983fa 0x206085800480d7) (w 0x12041c1030009 0x41400240858212 0x26e17a80048113 0x1204ec0ff0009))))) (q (q (q (q (w 0xbdc002409f81f6 0x34617d8004818b 0x1206dc2f90009 0xbfc00240dd862e) (w 0x39e00b81e881bf 0x12076c2790009 0xc5400240f383de 0x3f6189800481f7)) (q (w 0x1207fc5350009 0x81c002410195e2 0x4165f080048207 0x12083c0171795) (w 0x8dc00241099762 0x45e11c80048217 0x1204ac0950009 0x24b4002411997f2))) (q (q (w 0x47e1238004823b 0x12090c47f0009 0xf5c00241238b9e 0xb600b802c824b) (w 0x3da096c4430009 0x334400240f7802e 0x4f61588004826b 0x120a1ca530009)) (q (w 0xa54002414785a2 0x54e5728004829b 0x120acc2e50009 0x1a4c00241679586) (w 0x5c658c800482df 0x120b9c2e90009 0x884002417d936a 0x61655380048303)))) (q (q (q (w 0x120cbca750009 0xc24002419f835a 0x6b66ab80048343 0x12051c0a30009) (w 0x35400241b19642 0x6d64e2800481ab 0x120dbc25f0009 0x1a8c00241bb8d3a)) (q (w 0x72e35280048387 0x162a0e9c6430009 0xab400241df802e 0x79600b829e83c3) (w 0x120f3c2af0009 0x1adc00241e99612 0x7e6187800483df 0x120d3c1a70009))) (q (q (w 0xc6c00241fd8b1a 0x6ce0d980048407 0x12074c0e90009 0x16ac002420786c6) (w 0x86e3628004842f 0x120bac1750009 0x23c002411b8236 0x8865928004811f)) (q (w 0x12037c06f0009 0x2624002422786ce 0x8de5ca80048467 0x84201dc03b0009) (w 0x5c22e4211802e 0x8f61f880048473 0x12093c1270009 0x5dc002403d807a))))))) (q (q (q (q (q (q (w 0x1fe03f800482ef 0x1211fc5490009 0x6fc00242479296 0x93e6298004837f) (w 0x7c20afc15f0009 0xbcc00241f1802e 0x2e005800484a3 0x120ebc1d70009)) (q (w 0xc74002416382c6 0x12e025800484ab 0xaa002c2150009 0x5c06b402b802e) (w 0x35e0198046802f 0x47a10ac0f30311 0x235404089e10afa 0x35c25283e70b26))) (q (q (w 0x57212bc0330006 0x213c1a987371566 0x191c52380f908da 0x16d4142891b0c5a) (w 0x29ac49f85b70b72 0xd4c08640f9816e 0x1e843d1893509b6 0x43600a87a50f52)) (q (w 0x310c12e84330115 0x1cbc388872b0e66 0x32945da8a4a8117 0xc0429483850706) (w 0x38404780d10866 0x43404580f9016e 0x5400182650896 0xc0407080d08117)))) (q (q (q (w 0x16ec05b83850b2a 0x1e6c39288330f9a 0x5400182650116 0x85406b803304ae) (w 0x22c02481fe8117 0x35c08e81fe81af 0x3b4001408b8116 0xcc04580d7808e)) (q (w 0x2f9a045c0770067 0xf1400a8433016e 0x2c74687801b1a26 0x1ac0198ce7150e) (w 0x1ec2b28caa81f3 0x1df4035803301f2 0x235203dc03300d6 0x3e62ba8103007e))) (q (q (w 0x18c00a415d82be 0x305458e801b058a 0x1cc3eb4063950e 0x23c0ae806280e7) (w 0x7fc06f82650602 0x1ec068803301ba 0x1ee4df810a80c7 0x23e0978051037d)) (q (w 0x3741c48939148d 0x5641cb415d8602 0x142408185810086 0x31412084cd1486) (w 0x17fc323815d0342 0x23c2dc85b5130a 0x10e03d806b01c2 0x354593804f0189))))) (q (q (q (q (w 0x1444d281ad035e 0x113c2e8410380d6 0x1e64081876b025e 0x1ec070804315f2) (w 0xc0412081a08087 0x1c6c26d80a9156a 0x1c9c3958c4304ba 0x1cc27680430e2e)) (q (w 0xdb4237835c8087 0x130c24a8497016e 0x279c32382650552 0x24540628c2511f6) (w 0x35412085b70b6a 0x6dc04783c5034a 0x1f6c4128117035a 0x1ccc037884f0f52))) (q (q (w 0x3840398043108a 0xcc03d849900d6 0x2ba021c08b00c6 0x30545438b1d0036) (w 0x10c037cd0f0006 0x10e03180e10066 0x18d431c844f01e9 0xd4c0fc80b70bce)) (q (w 0x2644688433078a 0xdac12983fb1956 0x10e01980430622 0x1f342da85ff034d) (w 0x1df4070808f0b76 0x1cc09a81fe80e7 0xcc03180430e4a 0x18e0948bd08087)))) (q (q (q (w 0x42c03d89c102bd 0x1ea039c033094e 0x5bc0d9812301aa 0x10c019806b00e6) (w 0x8602180330042 0x952019c375040d 0xe2408740438866 0x67c18083391206)) (q (w 0x31c12a811f0142 0x112c08688d5028e 0x21401980430006 0x10e010823d002a) (w 0x21ec046819f01c9 0x1f342dd8353105e 0x10c3cd882b1066 0x84225823d002a))) (q (q (w 0x504036813a8087 0x10e01080850086 0xdd4019818700f5 0x10e2019c0430042) (w 0xb740a3407383ca 0x99408f88d50602 0x22e04481e680f7 0x2a1c68782c500f6)) (q (w 0xcc0218003182a 0xec08340338042 0x504036813b0077 0x8607180210066) (w 0x68a003c00702ad 0x2541cd81d903a2 0xd40f840338442 0x7540e64035816e)))))) (q (q (q (q (q (w 0x1984154404383b6 0x6540c884b880db 0xbc3ed407b8326 0x23e0b98002805f) (w 0x2560f981f70241 0x4da04cc08500ed 0x2a1c05b8aa1058a 0x1df458e8d0f182a)) (q (w 0x2352054c0151206 0x74c057c08f01e6 0x7bc11083fe818b 0x3560578250818f) (w 0x31040f9801b0151 0x8642668053007e 0xffc0c581770066 0x314047804f01aa))) (q (q (w 0xe32019c0af0042 0x7cc04b814b139a 0xffc10c82350086 0x50401281ff01fa) (w 0x31402780d10066 0xce010808f015e 0x82021c0c701bd 0xcc027c0810392)) (q (w 0x2740e4405380ee 0x13c037408f8042 0x840bb803301c2 0x23c0ff404f80a6) (w 0xf1a019c033009e 0x6e413f81451ac2 0x46c07c80d0809f 0x13c254811700d6)))) (q (q (q (w 0x2e5c01080330372 0x45c0e6811b012a 0x13c0dc84a900d6 0x35a029c0210066) (w 0xcc02780530946 0x6040e440338042 0x7f2027c0330042 0x13c0ce812702ee)) (q (w 0x88a010c0330042 0x13e010803380d2 0x2ed438d85ef0f21 0x11a029c015171e) (w 0x22f444f404f809e 0x37a035c24d0452 0x20aa027c04f04fa 0xc407b88350002))) (q (q (w 0x168c0d581a9015a 0xb144628a5b12fa 0x6010824d02f6 0xb61048b5f0059) (w 0x17fc295886d1375 0xc60d588c51652 0x1be1058b5f0471 0x10a038c0dd00e1)) (q (w 0x11c01080330332 0x1c6c12e8a5a8067 0x13a021c0210356 0x2be43cd40338066) (w 0x1e943d484db0a3e 0x13e3ce80110cfe 0x1e42047ca490041 0x1e42027c021009e))))) (q (q (q (q (w 0x1e94047804f049a 0x106a027c7a10e2e 0x24280408f819e 0x78c00082bd0616) (w 0x1ac4628bf5049a 0x8442587d30e0e 0x16e42ef898509da 0x34c204ac5b50bfe)) (q (w 0x14b4029841b049a 0x2540d586ed0456 0x20c2b0802102c2 0x246c05b84a700ee) (w 0x29ac2dc85df0b6e 0x19401980e1002a 0xd1c21240978042 0x70466986e50142))) (q (q (w 0x27601087d7050a 0xd2c04e824d0e85 0x141c1c184610992 0x6ac115822d03c6) (w 0x177c316831f012a 0x25c0fd812f0b72 0x158407080210f06 0xcc03b80810106)) (q (w 0xb45fa4095894e 0x6612680191bd2 0x37a400c806f0e91 0x19d40314019849a) (w 0x178444d862f11e6 0xaf43928c430032 0x545d080310582 0x1cbc02181fb00ba)))) (q (q (q (w 0x1cac0d5871b0ac2 0x8404a87110e4e 0x66010804f09da 0xb60bd807d0e81) (w 0xe0200cc019008d 0x2abc32940318856 0x13541ac841f0692 0x18405081dd09b2)) (q (w 0x23cc30180770062 0x8438d88c50c0e 0x1c946218aa08063 0xb3c01887210087) (w 0x226c479822903c6 0x296c2ff8607034a 0x93412e8733118a 0x64023871b0e5e))) (q (q (w 0x258403a40318042 0x36fc2ff84d91136 0x10a027c24d118a 0x1ccc462860711e6) (w 0x7ec390871b04ba 0xc601880210e5e 0x10e1ca80690a09 0x19a202eca0f0165)) (q (w 0x1b9405984810286 0xb3c059406380ee 0xf140f186df00eb 0x29c031804f140e) (w 0x13e03b80210142 0x7742ad836d0725 0x9342938269111a 0x5844be8a270b6e)))))))) (q (q (q (q (q (q (w 0x8425e804f0262 0x1ba40508074809f 0x281c0f5897d03c6 0x840278859049a) (w 0x26c0f4404f80ee 0x18e03b8a0f059e 0xa4104806f0ddd 0x2840e4874d11d6)) (q (w 0xcec33f80630166 0x26c4126876d108a 0xa1416282c1057a 0x8427684bd009e) (w 0x64023803100ee 0x156421b8392809f 0x149c13488590ab6 0x2dc5c4897d118a))) (q (q (w 0x16d42ff85b7111a 0x154419407594ee 0x9345fa874d0412 0x17fc03a8285058a) (w 0x2dc53b81610b6a 0x6425e804f002a 0x722027c0210062 0x29c36a805d0102)) (q (w 0x291c3e640558142 0x191c3a1810108da 0x1dc02a81310b6a 0x11c02787d70062) (w 0xe443e640558032 0x5453b85b50c8e 0xc402787db00aa 0xc6010803100ca)))) (q (q (q (w 0x7242e9802901cd 0x71c16682090b12 0x325c4be88eb0e9a 0x13b403180610142) (w 0xa60108077049a 0xa400a812b0f35 0x1e94126833b0ca2 0x1e443ce87390476)) (q (w 0x8452480210f52 0xc400c80470e2e 0xa62eb80e68033 0x724523846d0201) (w 0x7a018c3c500b6 0x10422482fd06be 0x1664127805d005a 0x194400e838301c2))) (q (q (w 0x2f4427c89631472 0xc4215841d1aa2 0x841e2820507c2 0x10a00ec015097a) (w 0x1f3200fc1010ae6 0x7ec46a81e1003a 0x7c0108015017e 0xe0c070818c803b)) (q (w 0xf1403289631472 0x1f6c46a81e88063 0x103c01080310866 0x106024811c8063) (w 0x28043e688d503c1 0x7400f80210062 0x1dc00f86690032 0x1dc00f8652803b))))) (q (q (q (q (w 0x7c1b4401d803a 0x6600c801d00ee 0x194200ec0371065 0x6402340318022) (w 0x306c48e85e68033 0x12c454e883c806f 0x20c0384043895e 0x64012814103fe)) (q (w 0x19c09e401980ee 0x8ca024c0210276 0x19c569404f82d6 0x84024813d02da) (w 0x8dc3a380da80ab 0x4fc058813a80b7 0xf43eb405d80ce 0x6404c8032807b))) (q (q (w 0x11c0a88a1a8067 0xcc00c817500ee 0x16e46a805a80c3 0x6401081fb003e) (w 0x60c11b4063808e 0x18c0a888d500e3 0x19a2031c0470032 0x11c031824d003e)) (q (w 0x7e03b80610042 0x8a418081e30209 0x11e304859917ea 0x7e00c8099003d) (w 0x4ec61a80070079 0x26401980078282 0x23a00cc01f0032 0x444368401f86a6)))) (q (q (q (w 0xce51386b90f36 0x18600c80c30969 0x84251835914c5 0x30c15940638032) (w 0x2f540328a8880eb 0x117c1e28d6d06ae 0x17fc303896111e6 0x18403a828b118a)) (q (w 0x2c42f8aff0042 0x1942d140618032 0x93422f8d6d06ae 0x2bfc01080750516) (w 0x38400c800b10be 0x2924098406180c2 0x106431e85bd006a 0x21c53181a50696))) (q (q (w 0x6401084a303ea 0x102c19f4035802a 0x35b439782990f4a 0x217c57f828b045e) (w 0x542458bff006a 0xd642f802100c2 0x93403ac06512f9 0x1f607481c880ef)) (q (w 0xd5c6b640818032 0x3840b7408f8e4a 0x19450385a303c6 0x841268019011e) (w 0x75c03283be811f 0x93404785230406 0x212a047c0190042 0x20bc37288110682)))))) (q (q (q (q (w 0x23c005872f0532 0x64010885f0596 0x28407081ca811f 0x640108c1b025e) (w 0xd4040808e812b 0x840328094806b 0x26140048212811f 0x5e40f182090512)) (q (w 0x325c3a688eb0b72 0x12f400c80651836 0x16da004c021049a 0x1e443ed81630526) (w 0x1e9204ac01903ea 0x16dc12688590526 0x840328c1b12fa 0x7d404a80978032))) (q (q (w 0x7c37040958032 0x246c47d80210586 0x4443d0401f93ce 0x16dc00f879b0da2) (w 0xba00fc0211836 0xbe36a87d3014a 0xc1328aff0549 0x16dc47d80a7006a)) (q (w 0x1b543c8871b0bca 0x25a04cc85f0042 0x26e57f80190226 0x25a04ec0eb139d) (w 0x217c04d848b15fe 0x321c52d409b8132 0x6404d800b00ee 0x26457f802100ca)))) (q (q (w 0x7b400d407790be 0x1de01a801900ee 0x7c03c82650065 0x122c00a802100ca) (w 0x217c01a809b00ee 0x274397401f8132 0x1b2c38b80610916 0xd442f8099003e)) (q (w 0x694092401f8042 0x934462822b0576 0x177c2ff80190042 0x23c03285b90b6a) (w 0x338042 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2564849777054617920526811954244315089895415822),(1,1917106),(2,87971601719392),(3,100615985512481),(4,39050758093157354488990175719250452502),(5,14429339760),(7,79174098608143),(8,1072086299564922611997035716622),(9,794787731945589051136841809937),(10,1753174),(11,1072090532207275337998464704534),(12,1589363),(13,15705260247),(14,69521130518904649514606624),(15,106664843002008),(16,1589294),(17,2373319253934111589751169952874530),(18,1761313),(19,15436537953),(20,1819512526527094794),(21,6287829258592844106737360927113231),(22,20267261987),(23,569517101210979490910110670895),(24,874015893279261768013175840782),(25,7158160921457884135455),(26,129205636677784),(27,299612622925977292534741983254),(28,15200662105624071036960),(29,10671579169),(30,10671480896),(32,1794205),(33,202316918038575),(34,126456119410718),(35,8782825624177350876732100889018382),(36,8633950012795381825681),(37,986381787554070666),(38,8633846428353745231919),(39,106663299489937),(41,569517102317950765770117341216),(42,70730056527717748347977873),(45,36391551565786661673204179394120384526),(46,7896026206101379883147),(49,8671010164368402301110),(52,15771984011),(53,747785302792677597004547088426),(54,31435871780642546117820438),(55,269902968788015713165857013770),(56,986394982968713354),(57,36574212292842992492085273),(58,19647110820272602343530518),(61,981902379531190386),(62,129208120000626),(63,127008224338034),(64,15772475586),(65,14698127515),(66,14698143899),(67,1058472920387731570),(68,10671579275),(69,15704776859),(70,43525498938714450815287328),(71,1288136158337040415),(72,1040455772025577518),(73,4746383458970722347661785047441430),(74,4766938243795909973083526336348182),(75,571986937767004604112897826838),(78,579390092938286535329393614870),(79,10671595675),(81,129205234032779),(90,8671010165468786344050),(92,8671010146222164820015),(102,8670956089833838878753),(105,3691680832047063111296943720226842),(107,1917111),(108,65288709626221914680901768),(110,1548445),(118,12282388594),(120,202317723639905),(125,1548461),(127,124258908299378),(130,120409141100703),(132,10671579200),(134,70730646913600095439470624),(137,127008022347799),(138,10200817688),(140,120960977617053),(142,14698234013),(149,106392187285919084715622432),(150,15168086130),(155,106696226521751309313826838),(164,85771168260127),(166,10671579256),(167,1400970),(169,10671579248),(171,10470228001),(173,10470162465),(179,118208171581593),(184,129204562944139),(190,120960977617055),(191,194621209395299),(194,120960977551519),(195,1859722),(196,14698242186),(199,14905419600110310195234),(203,986394983639810207),(205,532373156491054271951672852518),(216,120410617757855),(218,15772434605),(221,115462278209651),(222,91282385585819119482429468),(225,100616790687858),(226,38884584370696058699427461822308278304),(228,15503736970),(229,100615649935474),(239,282280554021248159845097685010),(246,986406528108871734),(250,1058472916629209118),(254,1917109),(255,10604478497),(256,38385819395970179001560679186172403744),(258,66196436765371991681392654),(262,1769969634775760968),(263,29319845686869884500394006),(264,2292159902540193879332566172172316),(267,1058466321237368946),(269,1017933376915955826),(270,1017933926738837618),(271,8486322008209855537199),(274,8117414156033902870561),(275,15772180526),(279,8486322012607902048303),(280,819738702582046743),(281,106663366615197),(287,100616723734642),(291,120407194779790),(292,279804675603069025059223126047),(293,871575679870109442291643645984),(295,14698496157),(297,10604183585),(302,100066161795102),(307,123617129618052973334986786),(311,66196436765371992688033823),(313,107212987293711),(314,412439344547089440561368749610893110755334),(317,569507429509234136301787545647),(320,1040394189776609303),(322,12214730809),(323,1396198901304148006),(325,1035911481474351136),(327,1504281447962853390),(328,3357699273068780970006),(329,127247965455200005283831830),(332,86868935172111),(333,11806208971939439173661),(334,15705260227),(345,127008022642802),(348,930967483754975380807849967688),(363,794794079433583558814008270886),(374,124258908258418),(375,188030649950359),(376,36574175471417937675730958),(392,12214255649),(404,14942074387581001416719),(405,4021867640762111950892),(414,119859854786606),(415,26296202859673312393682958),(417,12987052816778924843040),(418,116561924391106),(419,977399330331181209),(424,465523393786755840861655188370248951742470),(436,15436537994),(437,704545),(439,13577348635934797389872),(445,819742553691848737),(446,34155733486820580227538966),(447,8080642278270897930354),(456,12987052816778589110304),(460,8634062633022300176498),(461,96768432914478),(471,34155733405747540530479118),(476,1072086299564922611997169942559),(481,8080642294215360282803),(489,3247018815225808371782),(495,91282385865063193073369135),(497,126453501706273),(499,120410953375858),(509,126454441230369),(510,10604118049),(511,98968060395688),(512,16376160370),(517,1035927977369919527),(582,36574175471421786637598734),(593,129208120270962),(594,15705358563),(597,986398279892820082),(601,8670960626972464005234),(602,986406526230118514),(607,299615645461891783583664103471),(616,8670933594922560315456),(627,299615645646426766220475121711),(629,124808731189362),(665,31435871731103500308176927),(669,124259244089458),(670,1058473471284658290),(680,12987016787981905887309),(706,36573843362457421347078166),(713,1099002568590942322),(716,3547439),(719,1945617168411000880),(721,19647110820264355939172366),(730,3383583),(733,12214599737),(734,3547423),(742,279803768724034196522601160718),(753,34155991687194967395319822),(768,986406527370879090),(772,3547457),(773,107295856132375647535620130),(775,986407080079573106),(790,3481935),(802,34155991763778153507848224),(809,10604331038),(810,15436169318),(820,1130608),(824,87971601793039),(836,1042382087290659613793833115686),(870,100065222270992),(877,91277921235013572783104045),(887,61146921975065661993044060364001869858),(925,12214943798),(934,14508844018487257410486286),(939,1130592),(958,15705260128),(1084,31133049948863736691679246),(1085,126451421356128),(1086,126454038577241),(1087,69518842983037269615321177),(1091,2941215),(1094,3449209),(1096,299616552525263421529146122272),(1101,3383599),(1106,113643491678320666228826199),(1108,11843318655411846119453),(1115,1058466873409683661),(1118,11142297321521979711530),(1122,11806425149669892284448),(1125,15839617219),(1128,10604380193),(1129,1020099166546597742856454406176),(1130,13020586122),(1141,19647258394216945615552526),(1144,12215115830),(1145,3514721),(1150,3579078221848289452046),(1153,1179729),(1157,14765744323),(1158,3383607),(1165,3449175),(1168,3383639),(1172,1292563332980850710),(1178,117659958714422),(1191,118209782136970),(1199,19647258394225192422604814),(1200,3383631),(1201,34155733468821026131673119),(1203,2941271),(1217,14508844000472858901004302),(1218,3481969),(1237,128649974456375),(1245,13208332681418425950255),(1252,13086695479),(1256,19647258430258388293386262),(1280,86867861430287),(1291,19647110851799450076315670),(1293,106664910119050),(1299,16926990841650492131688462),(1300,299615645461891771489036132384),(1308,29319698112917294823981070),(1311,968361341327909006),(1313,1657386792527863856),(1315,1585329197751697440),(1316,819741997224288271),(1333,10551929453568162258970),(1339,10551929453568162258958),(1347,128657491673142),(1348,106397794988027802357596174),(1356,13577312603837364265008),(1360,12987052816778589241376),(1370,34155991687204313848217632),(1374,100957333674372041076719688),(1388,1058466873409265803),(1404,100062068351030),(1407,12215058489),(1416,819742553087795254),(1428,279794095989347741577211330592),(1462,1035927976296177703),(1466,129207784546474),(1471,12617969311018801094687),(1476,26296202859679909463449614),(1479,86865713946639),(1489,128653464518689),(1492,98967590600768),(1498,126458199072832),(1512,1585329197751664672),(1535,14362542169),(1546,15705260096),(1549,1288055334098952214),(1568,8634098664021563957402),(1601,119857237540957),(1605,1035927977906790439),(1607,13577312604388260847663),(1608,129207314825355),(1611,1771099121151472033814),(1612,9664077871),(1618,6510223424),(1619,79169132552207),(1621,119857371365409),(1626,648575525241348134),(1629,34155733486830477442932768),(1631,1945606172422307854),(1647,13023883245182758805518),(1649,15436537968),(1650,113643491624268673533354039),(1651,15705260144),(1658,36574175471427285001044000),(1671,15705260152),(1688,126451354099783),(1693,1585350638228439072),(1694,981863889644150799),(1704,34155733468806181718056982),(1718,34155733468816078933450784),(1736,14362214489),(1751,1400667868462891030),(1756,819738700904136727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7e01a80d7003d 0x87425a8265050d 0x1f41454035810a 0xa2a030c019004a) (w 0x10fc012800b0402 0x2bfc36a87cd0fb6 0xdea03bc7910032 0xe4203cc157013e)) (q (w 0x1e43ed87cd026e 0x36e457f87db005e 0x7c00c8077002a 0x4ea017c7910042) (w 0x1c203bc03d0212 0x612038c01901da 0xaec030407d88da 0x3b400f80c1056a))) (q (q (w 0x86a030c019005e 0x5c40388061030e 0x6401780ed003e 0x12a017c02f01ae) (w 0x2141f38c910312 0x1860b281148097 0x21fc19586db0f51 0x2ad443e83f506da)) (q (w 0x34ec1e28d6d1486 0x26142ff889b049a 0x231430388f30c0a 0x20cc43d868880e3) (w 0x843cd8b6d1056 0x20403880998032 0x94462860309da 0xbc01080190016)))) (q (q (q (w 0x1cc42c409b95fe 0x1c43d286e51a62 0x184010822f0032 0xbc0108081045e) (w 0x26c00a8aff09da 0x1e6c055809c80c3 0x61400d40718dbe 0x83430d8abd0706)) (q (w 0x11b41d383f506da 0x32ec6478bd1156a 0x2584126840f078a 0x10c30388f30bfe) (w 0x944628605130a 0x1e6c089809c8087 0x8401280190dbe 0xbc00f84bd0086))) (q (q (w 0x2c57f80610042 0x6ac02140738032 0x26400d88f1006a 0x180c4868073094a) (w 0x9400588c50bfe 0x84017801f0032 0x1c201acaff00c2 0x24c38540439ada)) (q (w 0x339c42c883d0082 0x1e9441786e50462 0x5403c8bff0086 0x840308aff006a) (w 0xe6201ac02f003e 0x10e04281050c02 0x164c021857d02f9 0xc0fe801b0786))))) (q (q (q (q (w 0x1866d782a48087 0x3b40b880c1129d 0x9c00e40718032 0x7c010808100e2) (w 0xd406b8035005e 0x55c04f8006803b 0x1e01a801f003a 0x764b184591471)) (q (w 0x194a00fc0570b99 0x2843ab846d06fa 0x20bc1268982804f 0x1c943e68b6d1402) (w 0x29dc44389ba805f 0x1cbc14c8d311096 0x5fc15e860a806b 0x812038c33f1306))) (q (q (w 0x845c7805307aa 0xd405b807080a7 0xa643b2840b107a 0x8400c872f0fae) (w 0x183c01384b2806b 0x641f38c910042 0xb146458c96804f 0x14c038c24d00ea)) (q (w 0x5401080b7005e 0x1ccc2198a28805f 0x974392872b0e5e 0xdc3e940538e36) (w 0xac53540378fb6 0x6401085b5121a 0x120445b402b816e 0xf9c0058027068e)))) (q (q (q (w 0xd2013c0070032 0x1232017c015005e 0x1e84524824d15f2 0x1e443cd87a90f4a) (w 0xd40178052806b 0x840408027002a 0x2041b4402789da 0x9e00c8027042e)) (q (w 0xbe1be844f075d 0x6401082b30142 0x2dc2198d5080a7 0x2e3c0298073802a) (w 0x1e4400c81f50042 0x1f343eb87db0f96 0x1a45ba4053804e 0x14ec03181c9068a))) (q (q (w 0x22031c0190946 0x7d405b8095058a 0x2603180150032 0x24d457c88fd0421) (w 0x1e743cd87991492 0x9c01080090e72 0x18c029801903ea 0xa1405b80948013)) (q (w 0x18c00a80090f4a 0x72004c01903ea 0xbc05084270856 0x2e3c65282f10696) (w 0x7601087d30356 0x19445bf844d0685 0x2dc21980170c7a 0x1f4c3e5801d002a)))))) (q (q (q (q (q (w 0x643c887cd0fb6 0x5e0048021004e 0x92200ec0710041 0x1941e283b9197e) (w 0x21143b68833104a 0x194000402f849a 0x114c12440018042 0x2614078824d0b46)) (q (w 0xa2029c8c50c0a 0x402980590652 0xb40358a430416 0x181444d8099130a) (w 0xb1446285ff0c06 0x2b4010824d005e 0x2401384ed003a 0xee42cf4001802e))) (q (q (w 0x1e7439c824d15f2 0x1e6c3d087a909b6 0x2401080170002 0x6ac26d82d68003) (w 0x9743958733118a 0x64000871b0e2e 0xe2000c0210012 0x34c19f84530056)) (q (w 0xa14425840b002a 0x21646c88821105e 0x64397800b0f4a 0x9c00480010042) (w 0x1f2c6528a888003 0x8403280330f9a 0x16d432385b90c5a 0x2046718045011e)))) (q (q (q (w 0x32d2000c001004e 0x322a004c7d709b6 0x3340ff4017858a 0x13a429e401d8002) (w 0x32ac148834b09a2 0x6d40968ba9003a 0x6401280210946 0x1f34000836b016e)) (q (w 0x32945da83d2803b 0x46412783d50706 0x1f342198025090a 0x40ff825306d6) (w 0x16f40778132804f 0x130c036866503be 0xb1c133865b02fe 0xfcc5bf4029857e))) (q (q (w 0x223448d88a50572 0x8ac1e683cb0bba 0x6401482450bc6 0x840d584db0b0a) (w 0x2dfa014c0b70866 0x5fc1ee84c312ce 0x99c0c7865b0652 0x161415f82c70032)) (q (w 0xae05b80210356 0x2dfc1a8844d0aa1 0x19d433e892111e6 0x9d445e402f816e) (w 0xdbc28f820b074a 0x1640158245005e 0x2dc26d802900be 0x9c65580210866))))) (q (q (q (q (w 0x1f3c3e6801d07f6 0x94c1b584ed0e82 0x21a00ec00107fa 0x32406c40278032) (w 0x8405a80b9004e 0x40128141000e 0x21ec29940278032 0x554162802707f6)) (q (w 0x94c1b58311003a 0x76010800107fa 0x1cac12e8433097d 0xff400e81f50e4a) (w 0xc4400c802104a6 0x70a00ec00106d6 0x6411f80690032 0x600081ff003a))) (q (q (w 0x2c00ec26f0041 0x1bba013c01907ce 0xaf410484f30cfe 0x2e24475874d0022) (w 0x72008c24d016e 0x84039801907ce 0xa63e687d70fb6 0x21143b680650021)) (q (w 0x93450b89ab058a 0x4605b800304ca 0x12f40088285012d 0x9c00a80b70042) (w 0x9341408a168023 0x994008882f0b76 0xa400c80210006 0x9e0008c148023)))) (q (q (q (w 0x5413280b7142d 0x6c00182c5049a 0x9c014cd0f19ce 0x4600080210022) (w 0x1e7452480310255 0x7b400a87a5049a 0x1e6c3c880210032 0x4454380110f52)) (q (w 0x93450b40118002 0xbe4948c1a8057 0x641f3801d0fad 0x5c51340318f9a) (w 0x224200bc065005e 0x7443d88330b76 0x164c2a283e70016 0x8425280190062))) (q (q (w 0x1f3200ec0110002 0xbe05b8021006e 0x840018265002d 0x7400a802f016e) (w 0xd200bc0110002 0x7b400a80210022 0x9c008c019002e 0x5c0148020802f)) (q (w 0x454380110002 0x28401540118022 0x6401082b30e5e 0xd8401140178e2e) (w 0x1a345508ce50ab6 0x243412682430c92 0x285c4e8829300c2 0x12f400c8021054a))))))) (q (q (q (q (q (q (w 0x35b4397401d8866 0x5c00a84330042 0x2ca4397401784ca 0x99400b872b0356) (w 0x438b80210006 0x1c94399825d0e36 0x406b40118022 0x13408e40118022)) (q (w 0x32ac0418485044a 0x7fc010856501ba 0x4446880011746 0x12541c1807c8003) (w 0x11c3188651051e 0x329c66f4011849a 0x1acc00a83cf0722 0x91c0b680bd1932))) (q (q (w 0x1f5c01e80850276 0x1f343ea8c150fb6 0x5e00080070042 0x310427482ef09a5) (w 0xfc255863d0362 0xffc46a8047034a 0xc0407d805112be 0x640cb81390276)) (q (w 0x8e010824d010a 0x1c00c80bd06fd 0x20b454c828e804f 0x11c00886310cfe) (w 0x28450b4011849a 0x15c12386af0d9a 0xc132801100a2 0x5b44818011849a)))) (q (q (q (w 0xc00380210046 0x4040801703fa 0x1b0c00983248047 0x28409c816d1932) (w 0x1c2c3b28859003a 0x1e94142882f107a 0x32c01080410046 0x5c0018265000e)) (q (w 0x9c00a80850102 0x10cc6b640138002 0x343c6738015058a 0x843be801b150e) (w 0x4e04080170026 0x5e0a9805d0cd1 0x8cc0ad803b00a9 0x40098141004a))) (q (q (w 0x320c65d40138102 0x19c588814d058a 0x1451f8139007a 0x8405e804b0016) (w 0x1c000816d0032 0x1441e28878800b 0x17409d86550e76 0x54003816d0042)) (q (w 0x224042807a8037 0x6c3ab401d8032 0x93400e801b80ba 0x13c002801700ee) (w 0x4003802102da 0x6ac00440058026 0x263c887d30fb6 0xa24037838b051d))))) (q (q (q (q (w 0xf7c1148a43039e 0x261419188c5005a 0x12bc304859912c2 0x191432886470c96) (w 0x244818c990496 0x16ec43d808c803b 0x1b1c239801e8047 0x7e645870f104a)) (q (w 0xb1446288a90379 0x33d2013c8d31136 0x9c37987a108e6 0x7c469889b07be) (w 0x59c025800b0046 0x326400080070032 0x8400980091206 0x214007805a8047))) (q (q (w 0x15fc281400f8042 0xe5456c806909d6 0x3c0b880a31922 0x9c3d0400f8032) (w 0x743228d3d09b6 0x4007801f0866 0x244818c9909da 0x840118015043e)) (q (w 0x8ca007c013000a 0x9ea00ec00702d2 0x240c0118015001e 0x4c01080051932) (w 0x122002c001003a 0x4003816d0116 0x440e28d0e801f 0x5410f827b021a)))) (q (q (q (w 0x24001804304ca 0x129400080191206 0x140078c990026 0x2c00b40038042) (w 0xec00d40058032 0x840028077049a 0xc0a080250026 0x27c33840058002)) (q (w 0x32640ad890310f2 0xdac188800507c6 0x401080030282 0x22450d40038026) (w 0x400180bb0396 0xcdc000c0070032 0x1619a80008007 0x2003c3310001))) (q (q (w 0xccc0004009801a 0x36004814e8017 0x20c3f381490409 0x4004800508d6) (w 0x19a4139800f8016 0x4600080090e3e 0xe6c30482410535 0x14432889c90f8e)) (q (w 0x1f9c0a4800f148e 0x20c37d890b08da 0x34048879508d6 0x1c00180090002) (w 0x19a4008800b000a 0x3600480010e3e 0x43f1856100fd 0x42006c00d0023)))))) (q (q (q (w 0x14005800d0362 0xd4c0cd87de801b 0x99440182f109b6 0x100417681ab0a8a) (w 0x19a42b080ff0f2a 0x43f1800d0fe6 0xf1400480050006 0x433487e7001e)) (q (w 0x438f82730012 0x2dc21487de801f 0x11b40a4820f0142 0x242c127879501c2) (w 0x89c19e80d708d6 0x400380050fce 0x1f9c1e2800b0012 0x4007871f0cd2))) (q (q (w 0x139c3e340078012 0x142417682651006 0xa7407f88cb0f2a 0x343f986690376) (w 0xc00080070362 0xcf40058009000a 0x2400080070362 0x50016)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  intro h39 h55 h59 h61 h67 h73 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4099 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1072,(R u98 Z2148 98),Z3615⟩,⟨Z405,Z1288,(R u126 Z2363 126),Z3833⟩,⟨Z653,Z1500,(R (R Z2748 u119 119) u125 125),(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,(R u126 (R Z3228 u125 125) 126),Z4026⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4129 u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1126,(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z512,Z1341,Z2513,Z3875⟩,⟨Z719,(R (R Z1629 u31 31) u64 64),Z2912,Z3970⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),Z3397,Z4044⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4147,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,Z2247,Z3741⟩,⟨Z557,Z1399,(R (R Z2615 u55 55) u59 59),Z3913⟩,⟨Z777,(R u98 Z1735 98),(R Z2963 u125 125),(R Z3987 u96 96)⟩,⟨(R Z969 u67 67),(R u39 Z2016 39),Z3489,Z4062⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1233 u96 96) u120 120),Z2320,Z3789⟩,⟨Z618,(R u61 Z1454 61),Z2665,Z3934⟩,⟨Z794,(R u34 Z1800 34),(R u63 (R u61 Z3136 61) 63),Z4007⟩,⟨(R u82 Z1012 82),Z2091,Z3542,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4116,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R u98 Z2157 98),Z3619⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),(R u126 Z2375 126),Z3849⟩,⟨Z660,Z1512,Z2753,Z3956⟩,⟨(R u18 Z887 18),(R u39 Z1866 39),Z3321,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4134 u112 112),Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨Z519,(R (R Z1367 u31 31) u59 59),Z2539,Z3897⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u61 Z2929 61),Z3974⟩,⟨Z934,(R u34 Z1923 34),Z3432,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z262,Z4153,Z262,Z262⟩,Z1189,(R (R Z2275 u112 112) u124 124),Z3760⟩,⟨(R (R Z564 u67 67) u73 73),Z1404,Z2623,Z3918⟩,⟨Z781,(R u98 (R Z1745 u66 66) 98),Z2969,Z3991⟩,⟨(R u18 Z973 18),(R u39 Z2021 39),Z3496,(R Z4068 u96 96)⟩⟩,⟨⟨Z329,Z1239,(R Z2327 u125 125),Z3795⟩,⟨Z622,(R u61 Z1466 61),Z2683,(R Z3938 u124 124)⟩,⟨Z804,(R u34 Z1811 34),(R u63 (R u61 Z3140 61) 63),Z4011⟩,⟨Z1048,(R Z2112 u73 73),Z3560,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4120 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1094 18),Z2172,Z3635⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z671,(R u126 Z1533 126),(R u126 Z2788 126),Z3961⟩,⟨(R u82 Z901 82),Z1887,Z3328,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4138 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,Z2228,Z3688⟩,⟨Z528,Z1381,(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),(R Z2936 u59 59),Z3978⟩,⟨Z941,(R u98 Z1948 98),Z3445,Z4054⟩⟩,⟨⟨⟨Z300,(R Z4158 u120 120),Z300,Z300⟩,Z1197,Z2285,Z3764⟩,⟨Z590,Z1413,(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨Z785,Z1754,(R u126 Z2998 126),Z3997⟩,⟨(R u82 Z997 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3506,(R Z4072 u96 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z1260,Z2331,Z3817⟩,⟨Z632,Z1479,(R u61 Z2708 61),Z3943⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1815 34),(R u128 (R u126 Z3216 126) 128),Z4017⟩,⟨Z1057,(R u34 Z2122 34),Z3577,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4125,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3642⟩,⟨(R Z484 u2 2),(R u82 Z1325 82),Z2488,Z3866⟩,⟨Z690,(R u126 Z1545 126),(R (R Z2880 u55 55) u64 64),Z3965⟩,⟨(R u82 Z907 82),(R Z1901 u103 103),Z3339,Z4040⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4143,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),Z2233,Z3721⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1723 34),Z2958,Z3983⟩,⟨Z961,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3464,Z4058⟩⟩,⟨⟨⟨Z314,(R (R Z4163 u120 120) u124 124),Z314,Z314⟩,Z1211,(R u61 Z2296 61),Z3773⟩,⟨Z613,Z1428,Z2647,Z3927⟩,⟨Z790,Z1780,(R (R Z3093 u59 59) u64 64),Z4002⟩,⟨(R u82 Z1007 82),Z2068,Z3525,(R Z4076 u96 96)⟩⟩,⟨⟨Z400,Z1274,Z2344,Z3829⟩,⟨Z646,(R (R Z1496 u95 95) u125 125),(R u61 Z2720 61),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R u126 Z3220 126),Z4021⟩,⟨Z1064,(R u34 Z2134 34),Z3589,(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4100 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1074,(R u98 Z2151 98),Z3616⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),Z2364,Z3842⟩,⟨Z654,Z1501,(R Z2749 u119 119),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z3317,Z4027⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,Z1129,(R (R Z2219 u111 111) u123 123),Z3665⟩,⟨Z513,(R (R Z1363 u31 31) u59 59),Z2525,Z3881⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),(R u61 Z2917 61),Z3971⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z3399,Z4045⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4148,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1184,Z2253,Z3745⟩,⟨(R (R Z559 u67 67) u73 73),Z1400,(R (R Z2616 u55 55) u59 59),(R Z3914 u120 120)⟩,⟨Z778,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),(R Z3988 u96 96)⟩,⟨Z970,(R u39 Z2017 39),Z3491,(R Z4063 u124 124)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1234 u96 96) u120 120),(R (R Z2323 u111 111) u125 125),Z3791⟩,⟨Z619,(R u61 Z1456 61),Z2670,Z3935⟩,⟨Z795,(R u34 Z1801 34),(R u63 (R u61 Z3137 61) 63),Z4008⟩,⟨Z1023,Z2093,Z3543,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4117,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),(R u98 Z2160 98),Z3620⟩,⟨(R u1 Z421 1),(R u18 Z1303 18),(R Z2377 u112 112),Z3854⟩,⟨Z664,Z1514,Z2756,(R Z3957 u120 120)⟩,⟨(R u18 Z891 18),(R u39 Z1867 39),Z3324,Z4031⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4135 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1154 u31 31) u55 55),Z2223,Z3683⟩,⟨Z522,Z1369,Z2541,Z3899⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z3975⟩,⟨Z935,(R u98 Z1936 98),Z3434,(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z275,(R Z4154 u120 120),Z275,Z275⟩,Z1190,Z2276,Z3761⟩,⟨Z565,Z1406,Z2624,Z3919⟩,⟨Z782,Z1746,Z2981,Z3992⟩,⟨(R u18 Z981 18),Z2025,Z3498,(R Z4069 u96 96)⟩⟩,⟨⟨Z334,Z1247,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z628,(R u61 Z1467 61),(R (R Z2699 u120 120) u124 124),Z3940⟩,⟨Z805,(R u34 Z1812 34),(R (R u61 Z3149 61) u62 62),Z4012⟩,⟨Z1051,(R Z2114 u73 73),Z3561,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1095 18),Z2179,Z3637⟩,⟨Z471,(R u82 Z1319 82),(R (R Z2458 u47 47) u64 64),Z3862⟩,⟨Z677,Z1534,(R u126 Z2799 126),Z3962⟩,⟨(R u82 Z902 82),Z1888,Z3333,Z4036⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4139 u112 112) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,Z2229,Z3706⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3903 u96 96)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),Z2946,(R Z3979 u124 124)⟩,⟨Z948,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3452,Z4055⟩⟩,⟨⟨⟨Z308,Z4159,Z308,Z308⟩,Z1199,(R u61 Z2286 61),Z3765⟩,⟨Z595,Z1415,(R Z2644 u123 123),Z3924⟩,⟨Z786,(R u39 Z1763 39),(R Z3015 u124 124),Z3998⟩,⟨(R u82 Z998 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3517,(R Z4073 u96 96)⟩⟩,⟨⟨Z362,Z1262,Z2333,Z3823⟩,⟨Z633,Z1481,(R u61 Z2709 61),Z3944⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1826 98),(R u128 (R u126 Z3217 126) 128),Z4018⟩,⟨Z1058,(R u34 Z2125 34),Z3578,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R (R Z2196 u47 47) u59 59),Z3644⟩,⟨Z497,(R u82 Z1328 82),Z2499,Z3868⟩,⟨Z692,(R u126 Z1546 126),(R (R Z2881 u55 55) u64 64),(R Z3966 u96 96)⟩,⟨(R u82 Z909 82),Z1905,Z3341,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4144,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),Z2235,Z3722⟩,⟨Z544,Z1394,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z3984⟩,⟨(R Z964 u67 67),Z2011,Z3465,Z4059⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z4165 u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1214,(R Z2298 u47 47),Z3774⟩,⟨Z615,(R (R Z1442 u96 96) u124 124),Z2652,Z3929⟩,⟨Z791,(R (R Z1794 u67 67) u103 103),(R (R Z3094 u59 59) u64 64),Z4003⟩,⟨(R u82 Z1008 82),Z2076,Z3536,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨Z401,(R Z1282 u73 73),(R Z2354 u62 62),Z3830⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),Z2732,Z3948⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R u126 Z3221 126),Z4023⟩,⟨Z1065,(R u34 Z2135 34),Z3602,(R Z4096 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1075,(R u98 Z2152 98),Z3617⟩,⟨(R u1 Z414 1),(R u18 Z1293 18),(R u126 Z2365 126),Z3847⟩,⟨Z658,Z1502,(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1854 39),Z3318,Z4028⟩⟩,⟨⟨⟨Z185,(R Z4131 u124 124),Z185,Z185⟩,Z1135,(R Z2220 u123 123),Z3668⟩,⟨Z517,(R (R Z1364 u31 31) u59 59),Z2537,Z3895⟩,⟨Z721,(R (R Z1631 u31 31) u64 64),(R u61 Z2918 61),(R Z3972 u112 112)⟩,⟨Z917,(R u34 Z1917 34),Z3418,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4149 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1186,Z2258,Z3756⟩,⟨(R (R Z560 u67 67) u73 73),Z1401,(R (R Z2619 u55 55) u59 59),Z3915⟩,⟨Z779,(R u98 Z1737 98),Z2965,Z3989⟩,⟨(R u18 Z971 18),(R u39 Z2019 39),Z3493,(R Z4065 u96 96)⟩⟩,⟨⟨(R u39 Z320 39),Z1235,(R (R Z2325 u111 111) u125 125),Z3792⟩,⟨Z620,(R u61 Z1457 61),Z2671,(R Z3936 u120 120)⟩,⟨Z796,(R u34 Z1802 34),(R u63 (R u61 Z3138 61) 63),(R Z4009 u120 120)⟩,⟨Z1025,Z2096,Z3553,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4118,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),Z2166,Z3632⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2448,Z3858⟩,⟨(R Z665 u73 73),(R Z1525 u62 62),(R Z2778 u62 62),Z3958⟩,⟨(R u18 Z894 18),Z1877,Z3325,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4136 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),Z2224,Z3684⟩,⟨Z524,Z1370,(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z3976⟩,⟨Z938,(R u98 Z1937 98),Z3437,Z4051⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,Z1191,(R u61 Z2282 61),Z3762⟩,⟨Z572,Z1407,Z2636,Z3921⟩,⟨Z783,(R u39 Z1751 39),(R Z2990 u62 62),Z3995⟩,⟨(R u18 Z983 18),Z2028,Z3500,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z340,Z1248,Z2329,Z3813⟩,⟨Z630,(R Z1468 u31 31),Z2700,Z3941⟩,⟨Z808,(R u34 Z1813 34),(R u128 (R u126 Z3214 126) 128),(R Z4013 u124 124)⟩,⟨Z1052,(R Z2115 u73 73),Z3572,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4122 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R (R Z2191 u47 47) u59 59),Z3639⟩,⟨Z472,(R u82 Z1322 82),(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨Z680,(R u126 Z1535 126),(R Z2802 u120 120),Z3963⟩,⟨(R u82 Z903 82),Z1898,Z3335,Z4037⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4141,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1176 u95 95),Z2230,Z3716⟩,⟨Z530,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨(R Z771 u95 95),(R u98 (R u65 Z1694 65) 98),Z2947,Z3981⟩,⟨Z950,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3460,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4160 u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1200,(R u61 Z2293 61),Z3769⟩,⟨Z608,Z1418,(R (R Z2645 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨Z787,(R u39 Z1765 39),Z3091,(R Z3999 u112 112)⟩,⟨(R u82 Z999 82),Z2064,Z3521,(R Z4074 u96 96)⟩⟩,⟨⟨Z377,Z1265,Z2338,Z3826⟩,⟨Z634,Z1490,(R u61 Z2717 61),Z3945⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1827 98),(R u128 (R u126 Z3218 126) 128),(R Z4019 u96 96)⟩,⟨Z1059,(R u34 Z2128 34),Z3579,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),Z2200,Z3649⟩,⟨Z498,(R u82 Z1329 82),Z2511,Z3869⟩,⟨Z703,(R Z1547 u96 96),(R (R Z2883 u55 55) u64 64),Z3967⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z3359,Z4042⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4145 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),Z2240,Z3724⟩,⟨Z545,Z1395,Z2594,(R Z3909 u112 112)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1730 98),(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨(R Z966 u67 67),(R u39 Z2013 39),Z3467,Z4060⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1230 u96 96) u120 120),Z2307,Z3784⟩,⟨Z616,(R (R Z1446 u96 96) u124 124),Z2653,Z3930⟩,⟨Z792,(R (R Z1795 u67 67) u103 103),(R (R Z3096 u59 59) u64 64),Z4004⟩,⟨(R u82 Z1009 82),Z2077,Z3539,Z4081⟩⟩,⟨⟨Z402,(R Z1285 u73 73),(R u126 Z2361 126),Z3831⟩,⟨Z648,(R Z1498 u125 125),Z2736,Z3950⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R u126 Z3222 126),Z4024⟩,⟨Z1069,(R u34 Z2137 34),Z3613,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4115 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1076,(R u98 Z2154 98),Z3618⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),(R u126 Z2374 126),Z3848⟩,⟨Z659,Z1503,(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1856 39),Z3319,Z4029⟩⟩,⟨⟨⟨Z187,(R Z4133 u112 112),Z187,Z187⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨Z518,(R (R Z1366 u31 31) u59 59),Z2538,Z3896⟩,⟨Z722,Z1659,(R u61 Z2919 61),Z3973⟩,⟨Z922,(R u34 Z1922 34),Z3420,Z4047⟩⟩,⟨⟨⟨Z255,(R Z4150 u124 124),Z255,Z255⟩,Z1187,(R (R Z2270 u112 112) u124 124),Z3758⟩,⟨(R (R Z562 u67 67) u73 73),Z1403,(R (R Z2620 u55 55) u59 59),(R Z3916 u124 124)⟩,⟨Z780,(R u98 Z1739 98),Z2968,Z3990⟩,⟨(R u18 Z972 18),(R u39 Z2020 39),Z3495,(R Z4066 u96 96)⟩⟩,⟨⟨Z328,Z1236,(R (R Z2326 u111 111) u125 125),Z3794⟩,⟨Z621,(R u61 Z1465 61),Z2673,Z3937⟩,⟨Z797,(R u34 Z1803 34),(R u63 (R u61 Z3139 61) 63),(R Z4010 u120 120)⟩,⟨Z1038,Z2102,Z3559,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4119,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,(R u18 Z1089 18),Z2170,Z3633⟩,⟨(R u1 Z424 1),(R u18 Z1308 18),Z2453,Z3860⟩,⟨(R Z666 u73 73),Z1532,(R u126 Z2787 126),(R Z3959 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,Z3327,Z4034⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4137 u112 112) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,Z2226,Z3686⟩,⟨Z525,Z1375,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2932,(R Z3977 u120 120)⟩,⟨Z940,(R u98 Z1938 98),Z3439,Z4052⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4156 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1192,(R u61 Z2284 61),Z3763⟩,⟨Z588,Z1412,(R (R Z2641 u119 119) u123 123),Z3922⟩,⟨Z784,(R u39 Z1752 39),(R u126 Z2997 126),Z3996⟩,⟨(R u18 Z985 18),Z2031,Z3505,(R Z4071 u96 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z1251,Z2330,Z3816⟩,⟨Z631,Z1478,(R u61 Z2705 61),Z3942⟩,⟨Z814,(R u34 Z1814 34),(R u128 (R u126 Z3215 126) 128),(R Z4014 u124 124)⟩,⟨Z1053,(R u34 Z2119 34),Z3575,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4124 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R (R Z2193 u47 47) u59 59),Z3641⟩,⟨(R Z483 u2 2),(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨Z681,(R u126 Z1536 126),Z2878,Z3964⟩,⟨(R u82 Z906 82),(R Z1900 u103 103),Z3337,Z4039⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),Z2231,Z3719⟩,⟨Z531,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3905⟩,⟨(R Z772 u111 111),(R u98 (R u65 Z1695 65) 98),Z2948,Z3982⟩,⟨Z952,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3463,Z4057⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z4162 u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1202,(R u61 Z2295 61),Z3771⟩,⟨Z610,Z1423,(R (R Z2646 u119 119) u123 123),Z3926⟩,⟨Z789,Z1770,(R (R Z3092 u59 59) u64 64),(R Z4000 u112 112)⟩,⟨(R u82 Z1000 82),Z2065,Z3524,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨Z378,Z1268,Z2342,Z3828⟩,⟨Z643,(R (R Z1495 u95 95) u125 125),(R u61 Z2718 61),(R Z3946 u96 96)⟩,⟨Z830,(R u98 Z1828 98),(R u128 (R u126 Z3219 126) 128),Z4020⟩,⟨Z1063,(R u34 Z2131 34),Z3582,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z2211,Z3651⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1332 82),Z2512,Z3872⟩,⟨Z715,(R (R Z1628 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3968⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),Z3395,Z4043⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4146 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),Z2242,Z3726⟩,⟨Z548,Z1398,Z2604,Z3912⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1732 98),(R (R Z2961 u123 123) u125 125),Z3986⟩,⟨(R Z967 u67 67),(R u39 Z2014 39),Z3488,(R Z4061 u120 120)⟩⟩,⟨⟨Z317,(R (R Z1232 u96 96) u120 120),Z2309,Z3787⟩,⟨Z617,Z1447,Z2664,(R Z3931 u112 112)⟩,⟨Z793,Z1799,(R u63 (R u61 Z3135 61) 63),Z4006⟩,⟨(R u82 Z1011 82),Z2089,Z3540,Z4082⟩⟩,⟨⟨Z404,(R Z1286 u73 73),Z2362,Z3832⟩,⟨Z652,(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R u126 Z3223 126),(R Z4025 u112 112)⟩,⟨Z1070,(R u98 Z2145 98),Z3614,Z4098⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
