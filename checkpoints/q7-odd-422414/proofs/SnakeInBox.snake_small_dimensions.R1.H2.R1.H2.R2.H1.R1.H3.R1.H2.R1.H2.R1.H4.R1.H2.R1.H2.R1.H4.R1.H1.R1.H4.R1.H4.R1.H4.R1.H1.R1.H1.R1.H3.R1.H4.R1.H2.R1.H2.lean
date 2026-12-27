import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677319203) (lf 90119) (lf 90119)) (lf 8265006124671624741008) (lf 127008023060679) (lf 7852679267)) (node (node (lf 1140973579) (lf 138551351017536) (lf 1140973579) (lf 1140973579)) (lf 8633859947400709554314) (lf 132505178546321) (lf 3293449)) (node (lf 118207768879251) (lf 132504104607889) (lf 121510733439131) (lf 3424585)) (node (lf 103914654638221) (lf 95509714816837451367415836) (lf 13208337187768711561254) (lf 102264245534736))) (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 1876141) (lf 1908937) (lf 68727329415253)) (node (node (lf 783705509597364358) (lf 16912449603) (lf 783705509597364358) (lf 783705509597364358)) (lf 15906250925) (lf 120410953375891) (lf 3473695)) (node (lf 31337759301641) (lf 3825639475) (lf 68725718556701) (lf 3318163)) (node (lf 88521357615247) (lf 9298023808194401697964) (lf 15638257833) (lf 10939990040))) (node (node (node (lf 9740205152083120300038) (lf 123156980039726) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825541159) (lf 7315496973) (lf 2072819)) (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 96768768688294) (lf 5839151127) (lf 3309867)) (node (lf 32437673615379) (lf 1458342) (lf 9298167940976811344028) (lf 3506539)) (node (lf 53328528793617) (lf 581699) (lf 1062978719843958954) (lf 10940022812))) (node (node (node (lf 11476885643) (lf 126456320278586) (lf 11476885643) (lf 11476885643)) (lf 32438747488267) (lf 6510223437) (lf 16980549821)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 1761433) (lf 3522875)) (node (lf 120407060603019) (lf 12685107371) (lf 8929260084949279064226) (lf 3309943)) (node (lf 88521357598865) (lf 1745091) (lf 132507057627309) (lf 10940039198)))) (node (node (node (node (lf 1138823) (lf 12885426211) (lf 1138823) (lf 1138823)) (lf 417827) (lf 1646665) (lf 64329148424243)) (node (node (lf 3154255887) (lf 14631329882) (lf 3154255887) (lf 3154255887)) (lf 4094009387) (lf 1080978823225868432) (lf 3277077)) (node (lf 10268893319) (lf 8855301943827497287824) (lf 1810525) (lf 3457359)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 127558852821158) (lf 117657408552976))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (lf 10846892702916925472774) (lf 7181393995) (lf 16443662549)) (node (node (lf 82209907429036952849055752) (lf 14362124374) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486540) (lf 8929206032956583854226) (lf 3195173)) (node (lf 10330428900450345582600) (lf 4094107701) (lf 139103053766869) (lf 3473761)) (node (lf 87971601793166) (lf 1581121) (lf 8855486620552901755048) (lf 13087473688))) (node (node (node (lf 900812294652502150) (lf 128654538260526) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 14832771277) (lf 1990891)) (node (node (lf 5570224147) (lf 15369764960) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 14430134423) (lf 3506479)) (node (lf 50031738740763) (lf 11946737814) (lf 193520556802128) (lf 3342701)) (node (lf 53328528777241) (lf 1630403) (lf 68726792478765) (lf 10469531676))) (node (node (node (lf 1155085) (lf 138550948364346) (lf 1155085) (lf 1155085)) (lf 90067113590792198824411146) (lf 5436416017) (lf 3195139)) (node (node (lf 10182981059645553156114) (lf 128658296356966) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106114751783081) (lf 1843401) (lf 3408193)) (node (lf 120407194820747) (lf 846779546229620890) (lf 893029) (lf 3219847)) (node (lf 123705863954577) (lf 1745101) (lf 1974385) (lf 10603749406)))) (node (node (node (node (lf 1204363) (lf 1335363) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 7047094345) (lf 16443662563)) (node (node (lf 87420906365067) (lf 15435874371) (lf 87420906365067) (lf 87420906365067)) (lf 7315365933) (lf 50033618231379) (lf 3244315)) (node (lf 118208171532435) (lf 12550840499) (lf 68725718605909) (lf 3277139)) (node (lf 1302559) (lf 139100906021021) (lf 1908841) (lf 15369109520))) (node (node (node (lf 11208351879) (lf 16912449571) (lf 11208351879) (lf 11208351879)) (lf 11342766215) (lf 120410282221707) (lf 16443416757)) (node (node (lf 114910844690577) (lf 131955757547606) (lf 114910844690577) (lf 114910844690577)) (lf 11142049619144025096206) (lf 1745107) (lf 3326245)) (node (lf 720660063086346376) (lf 12685058227) (lf 139103322218709) (lf 3195235)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 1630362445917470794) (lf 10201374744))) (node (node (node (lf 2885902347) (lf 105565599039546) (lf 2885902347) (lf 2885902347)) (lf 11879653513) (lf 14832738445) (lf 1925307)) (node (node (lf 10134659219) (lf 133055940280416) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 15101255893) (lf 3195187)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 15101305041) (lf 3457393)) (node (lf 35736342700049) (lf 598083) (lf 110016824881924623227781164) (lf 123155772080156))) (node (node (node (lf 112709673787531) (lf 119859653066816) (lf 112709673787531) (lf 112709673787531)) (lf 96218878664843) (lf 62128917192781) (lf 3326211)) (node (node (lf 17044108140563) (lf 131957099724906) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607919) (lf 1008923978503880856) (lf 3547567)) (node (lf 8043618172539877081226) (lf 35738222026781) (lf 1941733) (lf 3506557)) (node (lf 106113677893777) (lf 1630279) (lf 1657386792259289136) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 14630469667) (lf 1597587) (lf 1597587)) (lf 1417385) (lf 15638012103) (lf 16309313715)) (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (lf 11611234445) (lf 63228026183699) (lf 3522845)) (node (lf 14429708439) (lf 16308986035) (lf 53332555767837) (lf 3391835)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 16175145191) (lf 133050571571216))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (lf 127005338427527) (lf 1053962173196812426) (lf 843863)) (node (node (lf 7674638256168252850316) (lf 14630559834) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524510375) (lf 16443482325) (lf 3326247)) (node (lf 50029859676187) (lf 16443220149) (lf 139103322218653) (lf 3342697)) (node (lf 18144022437905) (lf 12953551008) (lf 15906726115) (lf 131951596797976))) (node (node (node (lf 11476770955) (lf 119859250413626) (lf 11476770955) (lf 11476770955)) (lf 1400875) (lf 183623811153934) (lf 1711436585663037532)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 62125695688721) (lf 1843415) (lf 3359035)) (node (lf 120407194837147) (lf 1414163272302936090) (lf 1859683) (lf 3277173)) (node (lf 88521357631641) (lf 696393) (lf 139104127639757) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 129205167055019) (lf 123709085556881) (lf 3514795)) (node (node (lf 47830836371463) (lf 138554572243056) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833297) (lf 1558296054712647706) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 7047274567) (lf 85771570872336)) (node (lf 123708011454617) (lf 6912925767) (lf 132506990543024) (lf 128653464518686))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (lf 8265006124671490523280) (lf 127008023044231) (lf 7852679251)) (node (node (lf 1140973575) (lf 14362001475) (lf 1140973575) (lf 1140973575)) (lf 8633913990596238000266) (lf 132506252353681) (lf 3293453)) (node (lf 87421443301511) (lf 7084346957107568115856) (lf 14698569931) (lf 3342667)) (node (lf 121508719763613) (lf 106115557187765) (lf 128108608643239) (lf 105562780467216))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 1646729) (lf 68727329415221)) (node (node (lf 783713206178758790) (lf 16913031292) (lf 783713206178758790) (lf 783713206178758790)) (lf 12684992653) (lf 133605092909203) (lf 3490079)) (node (lf 10330320810210796666888) (lf 4094074931) (lf 123709890978005) (lf 3375457)) (node (lf 88521357582479) (lf 9298023808194401697948) (lf 16175145161) (lf 95667712540696))) (node (node (node (lf 92918464454791) (lf 11677769774) (lf 92918464454791) (lf 92918464454791)) (lf 7046766631) (lf 14027432139) (lf 2072811)) (node (node (lf 3422724115) (lf 133055537627226) (lf 3422724115) (lf 3422724115)) (lf 96768768688270) (lf 5839052823) (lf 3359023)) (node (lf 50029859659795) (lf 1458326) (lf 9298167940976811278492) (lf 3539307)) (node (lf 53330676293663) (lf 614467) (lf 1941613) (lf 95667980976156))) (node (node (node (lf 13624369291) (lf 128655343566906) (lf 13624369291) (lf 13624369291)) (lf 58827831894059) (lf 7583965261) (lf 1139544861982818492)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 106114751783085) (lf 1843413) (lf 3277117)) (node (lf 102815008776339) (lf 12550824107) (lf 8929278099347788546210) (lf 3342711)) (node (lf 106113677910169) (lf 1679561) (lf 9298240007368016167084) (lf 95668115193886)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 811043) (lf 5436416071) (lf 7718330451)) (node (node (lf 2080497675) (lf 15033172035) (lf 2080497675) (lf 2080497675)) (lf 3020251149) (lf 1080987069898653840) (lf 3277079)) (node (lf 118207768879239) (lf 8855301943827363070096) (lf 53332555817045) (lf 3490127)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 1044962122311188646) (lf 119856431841296))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 10847144904496058220550) (lf 6107521035) (lf 16443662517)) (node (node (lf 88520417992845) (lf 15369683030) (lf 88520417992845) (lf 88520417992845)) (lf 1433647) (lf 1744981) (lf 3227941)) (node (lf 10268893333) (lf 7852204085) (lf 121510733455517) (lf 3490145)) (node (lf 87971601760398) (lf 35738221944865) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 15906513101) (lf 1990875)) (node (node (lf 3422773267) (lf 126458870415456) (lf 3422773267) (lf 3422773267)) (lf 35737416622125) (lf 14430036119) (lf 3522863)) (node (lf 50031738707987) (lf 35737953542169) (lf 193520556802080) (lf 3285391)) (node (lf 35736342732817) (lf 1663171) (lf 68727060930605) (lf 13087506460))) (node (node (node (lf 9887797121271134789642) (lf 12885450816) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 90068884478223274941366282) (lf 7584096337) (lf 3227907)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524493969) (lf 15101141145) (lf 3473729)) (node (lf 120409073901723) (lf 1548349) (lf 958565) (lf 3375485)) (node (lf 123708011454623) (lf 1876173) (lf 1657386792527921232) (lf 13087522846)))) (node (node (node (node (lf 1335435) (lf 1597603) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 12101532530700077023240) (lf 16443662515)) (node (node (lf 96216999387275) (lf 15436636262) (lf 96216999387275) (lf 96216999387275)) (lf 7315234829) (lf 63228026200147) (lf 3277083)) (node (lf 14429642899) (lf 12148170899) (lf 68725718605901) (lf 3342675)) (node (lf 18144022454287) (lf 106115557138589) (lf 62129454243913) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (lf 15503532199) (lf 129207314768011) (lf 9298262528114529304756)) (node (node (lf 6493974569610265067656) (lf 133055269191766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899417102) (lf 1810645) (lf 3162407)) (node (lf 1269787) (lf 12148170901) (lf 123709890928797) (lf 3359079)) (node (lf 18144022470673) (lf 106115557105825) (lf 1630362445917470762) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 12482797626) (lf 5033385995) (lf 5033385995)) (lf 15637815465) (lf 15906480269) (lf 1794235)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 1761493) (lf 3277107)) (node (lf 87421711769747) (lf 33539064422427) (lf 15101304993) (lf 3482023)) (node (lf 53328528744465) (lf 630851) (lf 139104396091627) (lf 15369207836))) (node (node (node (lf 95118293049483) (lf 123158187999296) (lf 95118293049483) (lf 95118293049483)) (lf 129204361732267) (lf 62128917192777) (lf 3350935)) (node (node (lf 17044108140551) (lf 133056611369066) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849681) (lf 1794139) (lf 3178821)) (node (lf 1286173) (lf 68723839311931) (lf 2007269) (lf 3539325)) (node (lf 123705863938193) (lf 5839069255) (lf 132507057856689) (lf 10604027934)))) (node (node (node (node (lf 873787397950750854) (lf 14631067738) (lf 873787397950750854) (lf 873787397950750854)) (lf 1482921) (lf 1712329) (lf 16309182643)) (node (node (lf 96217938911371) (lf 16107724912) (lf 96217938911371) (lf 96217938911371)) (lf 15906218155) (lf 102158438002440724053245970) (lf 3359007)) (node (lf 14429642887) (lf 16308920467) (lf 68725987057741) (lf 3473755)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 132506789404873) (lf 138548129792016))) (node (node (node (lf 13745036271623) (lf 13087653934) (lf 13745036271623) (lf 13745036271623)) (lf 15503515783) (lf 1679437) (lf 205616325640278)) (node (node (lf 7674638256168252850312) (lf 15369715802) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524477583) (lf 14832803989) (lf 3162411)) (node (lf 32437539397651) (lf 16443154581) (lf 139103053717661) (lf 3359083)) (node (lf 35736342749209) (lf 106115489988768) (lf 15906726059) (lf 133051108442136))) (node (node (node (lf 10403045515) (lf 123157785346106) (lf 10403045515) (lf 10403045515)) (lf 32438747504683) (lf 183623811121166) (lf 1711436585663037500)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 15101255833) (lf 3391803)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 88521357631633) (lf 11953940565911115726914) (lf 130307900154029) (lf 133051376877596))) (node (node (node (lf 112711552868493) (lf 128655746220096) (lf 112711552868493) (lf 112711552868493)) (lf 129204361715851) (lf 132505178579089) (lf 3547567)) (node (node (lf 10256777027746147745798) (lf 138554706460786) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106114751733905) (lf 1558296054712582170) (lf 3342661)) (node (lf 121506840682651) (lf 68723839311925) (lf 7047274535) (lf 86871082516496)) (node (lf 123708011454609) (lf 5839052807) (lf 132506722107568) (lf 131951999451166))))) (node (node (node (node (node (lf 548871) (lf 12482723875) (lf 548871) (lf 548871)) (lf 319523) (lf 963880284776317062) (lf 7852679219)) (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 1080987069898653896) (lf 3457297)) (node (lf 10671562903) (lf 8855234388183685070992) (lf 14698569883) (lf 3359055)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 128108608413863) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 15638012041) (lf 13724904574675183108148)) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 8043744303020015894674) (lf 3522847)) (node (lf 10330428900450345598996) (lf 3557187605) (lf 123709890977997) (lf 3408225)) (node (lf 720663361889681550) (lf 9298023808194401632412) (lf 16175145129) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 15369355310) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 15906480331) (lf 2072795)) (node (node (lf 1812127763) (lf 138553095848026) (lf 1812127763) (lf 1812127763)) (lf 96768768655502) (lf 1540278906820018198) (lf 3408175)) (node (lf 32437673615371) (lf 11946737814) (lf 9298154428528259072156) (lf 3244397)) (node (lf 18143888220177) (lf 680003) (lf 68727060930667) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (lf 58827026554891) (lf 6510223433) (lf 3162371)) (node (node (lf 1220629) (lf 16912449637) (lf 1220629) (lf 1220629)) (lf 97318524526737) (lf 15101239449) (lf 3350935)) (node (lf 120407194820755) (lf 12550824091) (lf 827491) (lf 3449251)) (node (lf 123705863954585) (lf 1745097) (lf 9298226494919463764140) (lf 102265185058846)))) (node (node (node (node (lf 1335431) (lf 548899) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 7047028807) (lf 7718330419)) (node (node (lf 2080497671) (lf 15033983072) (lf 2080497671) (lf 2080497671)) (lf 7315234859) (lf 1080987069898621072) (lf 3424537)) (node (lf 14429659287) (lf 1466419) (lf 68725987057755) (lf 3539279)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 127558852591782) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 11745435815) (lf 7181262859) (lf 16980549845)) (node (node (lf 97317584773263) (lf 126458199326806) (lf 97317584773263) (lf 97317584773263)) (lf 26941189349391) (lf 7852433491) (lf 3260709)) (node (lf 10805780631) (lf 4094074901) (lf 139103053766861) (lf 3514795)) (node (lf 87421510402190) (lf 1441187618913452064) (lf 59930564976683) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 11342766217) (lf 14027432077) (lf 1990843)) (node (node (lf 5570256915) (lf 128657893703776) (lf 5570256915) (lf 5570256915)) (lf 62125695688749) (lf 118211661586583) (lf 3211569)) (node (lf 50031738707979) (lf 35737953443865) (lf 1585320401323032608) (lf 3375473)) (node (lf 53328528777233) (lf 1728707) (lf 110016382146554406048989228) (lf 117658213859356))) (node (node (node (lf 86321394720907) (lf 13087801408) (lf 86321394720907) (lf 86321394720907)) (lf 90068884532266470469812234) (lf 6510223377) (lf 3260675)) (node (node (lf 954862087519248530) (lf 133056342933606) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849705) (lf 1843353) (lf 3506497)) (node (lf 120409073868947) (lf 35738222026805) (lf 1876195) (lf 3391869)) (node (lf 106113677893785) (lf 1876181) (lf 1657386792527921200) (lf 117658348077086)))) (node (node (node (node (lf 1597579) (lf 14362001443) (lf 1597579) (lf 1597579)) (lf 10773348927599370633250) (lf 14027399367) (lf 134706483716275)) (node (node (lf 87420906365063) (lf 15704342595) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 63228026216531) (lf 3375389)) (node (lf 10671546503) (lf 16308936883) (lf 68725718605853) (lf 3424599)) (node (lf 10551681742394114621454) (lf 139101174472885) (lf 62129453998121) (lf 128652524994576))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 11745419399) (lf 981896882577490058) (lf 942183)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360113478899384334) (lf 2007253) (lf 3211559)) (node (lf 17044376608779) (lf 16443154611) (lf 139103322218701) (lf 3178857)) (node (lf 35736342749213) (lf 106115489988768) (lf 1630362445917274154) (lf 126454038577176))) (node (node (node (lf 9597722763) (lf 13087752250) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 8707854109071898132620) (lf 1135040162709586106)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 14430150809) (lf 3326259)) (node (lf 87421711769739) (lf 1414163272303001642) (lf 15101206689) (lf 3506545)) (node (lf 53330676293657) (lf 696387) (lf 132507057873101) (lf 126454307012636))) (node (node (node (lf 112710479093899) (lf 12885729344) (lf 112710479093899) (lf 112710479093899)) (lf 102815948431499) (lf 62128917192721) (lf 3416479)) (node (node (lf 47830836387863) (lf 138554169589866) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 50033349713947) (lf 3195205)) (node (lf 51131384569883) (lf 68723570860085) (lf 1892455) (lf 3383707)) (node (lf 123708011454621) (lf 6912811079) (lf 132506990739664) (lf 15369224222)))) (node (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 15638077641) (lf 1099011914909499570)) (node (node (lf 96217938911367) (lf 16241279043) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 120410953392339) (lf 3408159)) (node (lf 7895918115861830975622) (lf 8929061900174174208146) (lf 53332555702301) (lf 3490139)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 132506789404841) (lf 85772107743256))) (node (node (node (lf 40133852209159) (lf 117659421818926) (lf 40133852209159) (lf 40133852209159)) (lf 8486285992611741450374) (lf 6241755211) (lf 2007273)) (node (node (lf 7674638256168252833928) (lf 126458467762266) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218744414351) (lf 1761367) (lf 3195179)) (node (lf 50029725442067) (lf 1098981675319574676) (lf 139103053652125) (lf 3391851)) (node (lf 53328528793625) (lf 12953452704) (lf 15772442827) (lf 138548666662936))) (node (node (node (lf 11476787339) (lf 12483076154) (lf 11476787339) (lf 11476787339)) (lf 58827026571307) (lf 183623408467982) (lf 1711436585662906428)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 1761481) (lf 3473723)) (node (lf 120407060603027) (lf 103916399648939) (lf 133606435250403) (lf 3211639)) (node (lf 106113677910173) (lf 1646787) (lf 139104396091597) (lf 138548935098396))) (node (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 6862972516324592599178) (lf 132506252353737) (lf 3383707)) (node (lf 87421443301523) (lf 132504104607913) (lf 1558295504352788506) (lf 3211591)) (node (lf 103914386186389) (lf 68723839311917) (lf 6913024071) (lf 10939924496)) (node (lf 8264866511433774596240) (lf 6912794631) (lf 1085497268139327664) (lf 133051511095326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 352291) (lf 1035937878814244998) (lf 64329148555315)) (node (node (lf 2080514063) (lf 14630469699) (lf 2080514063) (lf 2080514063)) (lf 3288703019) (lf 1008921229187940496) (lf 3522833)) (node (lf 118208171548823) (lf 8855301943827497320592) (lf 990912328639266970) (lf 3408207)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 127558852821190) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 15704809578) (lf 4765048839) (lf 4765048839)) (lf 56628003266567) (lf 1663051) (lf 16980549875)) (node (node (lf 82209907429036952849072136) (lf 123159664394326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 8929188018558074372242) (lf 3178789)) (node (lf 10330428900450345598984) (lf 7852171315) (lf 123709890977949) (lf 3440993)) (node (lf 87971601793174) (lf 9298010295745849426076) (lf 15638012073) (lf 105563317338136))) (node (node (node (lf 900812294115631238) (lf 126455514972206) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 13758980237) (lf 2072763)) (node (node (lf 3422740499) (lf 15033213024) (lf 3422740499) (lf 3422740499)) (lf 96218677297294) (lf 14430134471) (lf 3457327)) (node (lf 50029859659787) (lf 1360022) (lf 1843297) (lf 3260781)) (node (lf 35736342732825) (lf 811075) (lf 62129722712109) (lf 105563585773596))) (node (node (node (lf 7453250302387237781643) (lf 133053390143546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827831861259) (lf 7583965257) (lf 3187075)) (node (node (lf 15944596496403) (lf 16913309820) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849709) (lf 1745049) (lf 3375425)) (node (lf 102815008776331) (lf 12550758555) (lf 860261) (lf 3187075)) (node (lf 106113677910161) (lf 1876169) (lf 9298240007367613317292) (lf 105563719991326)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 1400995) (lf 4899528713) (lf 7718199347)) (node (node (lf 3154370575) (lf 1876163) (lf 3154370575) (lf 3154370575)) (lf 4094042157) (lf 1728595) (lf 3522841)) (node (lf 10671546515) (lf 11289920812058490978322) (lf 53332555816989) (lf 3162451)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 127008761233574) (lf 9664503824))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 127005338443943) (lf 99740291233316286277107722) (lf 16980549813)) (node (node (lf 114909770817679) (lf 128657222615126) (lf 114909770817679) (lf 114909770817679)) (lf 1360113478899417126) (lf 7852433429) (lf 3309861)) (node (lf 10805780629) (lf 7852171285) (lf 121510733389981) (lf 3539297)) (node (lf 1318945) (lf 1441187618913386528) (lf 58830516477995) (lf 123155503644696))) (node (node (node (lf 2885804043) (lf 138550143057966) (lf 2885804043) (lf 2885804043)) (lf 15637749927) (lf 15906611405) (lf 1925339)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (lf 35737416622121) (lf 118211594469526) (lf 3162419)) (node (lf 85231410240267290920763402) (lf 1405154423310975000) (lf 193520556703776) (lf 3408241)) (node (lf 53330676293661) (lf 1859779) (lf 110016824868412175078228012) (lf 119857237147676))) (node (node (node (lf 95117487743115) (lf 117660629778496) (lf 95117487743115) (lf 95117487743115)) (lf 102816082665643) (lf 7583965201) (lf 3293443)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 1646745) (lf 3522881)) (node (lf 8043618171440365453450) (lf 35738222026797) (lf 1908965) (lf 3416479)) (node (lf 123705863938201) (lf 1026937276964864194) (lf 1657386792527724592) (lf 119857371365406)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 1646791) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 15705071722) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 50033618214931) (lf 3391773)) (node (lf 118208171532423) (lf 12550824083) (lf 68725987057749) (lf 3359067)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 13282128667113555558440) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (lf 15503581351) (lf 1053954476615417994) (lf 942167)) (node (node (lf 7674638247921714299016) (lf 123159932829786) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360112928808026126) (lf 1745045) (lf 3309863)) (node (lf 32437673631771) (lf 12685058197) (lf 123709890863261) (lf 3211625)) (node (lf 53328528793629) (lf 12953551024) (lf 1630361895557480490) (lf 128653061865496))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 1044931881915957384) (lf 183623811153990) (lf 2072701)) (node (node (lf 14161191059) (lf 15436914790) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 15101255881) (lf 3211577)) (node (lf 102815008792731) (lf 1414163272303001626) (lf 123709823778976) (lf 3539313)) (node (lf 53330676293649) (lf 630857) (lf 132507057873069) (lf 128653330300956))) (node (node (node (lf 95118293082253) (lf 15369502784) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649227) (lf 132506252353741) (lf 3482023)) (node (node (lf 47830836371475) (lf 133057014022256) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607917) (lf 1558296054712647754) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 7047274595) (lf 83572547584016)) (node (lf 106113677861009) (lf 4899528711) (lf 132506990739632) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 14027399305) (lf 2007157)) (node (node (lf 711647915559436422) (lf 16241942642) (lf 711647915559436422) (lf 711647915559436422)) (lf 11879686285) (lf 133605361377491) (lf 3440927)) (node (lf 1253401) (lf 1482805) (lf 68725987057693) (lf 3539291)) (node (lf 88521357615255) (lf 139100905906333) (lf 15638257865) (lf 86871619387416))) (node (node (node (lf 40133852274697) (lf 119858445107246) (lf 40133852274697) (lf 40133852274697)) (lf 3288670247) (lf 6241787981) (lf 1999080)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 792729753094504590) (lf 5839151175) (lf 3244331)) (node (lf 50031738724379) (lf 12013854871) (lf 9298167940976811344076) (lf 3457387)) (node (lf 35736342749201) (lf 1597507) (lf 15772442795) (lf 86871887822876))) (node (node (node (lf 13624270987) (lf 15369453626) (lf 13624270987) (lf 13624270987)) (lf 58827831877675) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 14430052505) (lf 3506491)) (node (lf 102814874558603) (lf 12685107379) (lf 8634112179769926238370) (lf 3252619)) (node (lf 123705863954589) (lf 1679555) (lf 139104396091565) (lf 10603487262))) (node (node (node (lf 1171471) (lf 133053792796736) (lf 1171471) (lf 1171471)) (lf 8633913991695816810658) (lf 123709085524113) (lf 3178761)) (node (lf 10268893331) (lf 132503030800529) (lf 14832853203) (lf 3342663)) (node (lf 121506840682645) (lf 68723839311901) (lf 6912794663) (lf 95667175669776)) (node (lf 8265006124671624773784) (lf 98531217821732469624815622) (lf 1990771) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23f63c682d91081 0x20da2e7c5690b9d 0x1e0a47fc2d905be 0x23fe47f877f05ae) (w 0x1cca480c46b08ad 0x1dd434d47338eea 0x1b9a481c6e70d37 0x240c1d749058eea)) (q (w 0x24260a48196920f 0x1bb2377c67b0ddd 0x242e35183b10cf2 0x161a486c14910b5) (w 0x137c1f7490f8aba 0x24463ba86c289bf 0x1c8a489c1c30a9d 0x245e0cd89158d36))) (q (q (w 0x1b0a36cc7750db1 0x1dd43a646c3920a 0x1a9633d86a49233 0x1d3213cc279058d) (w 0xb5c1d8491b9222 0x230428787d8923b 0x1b1c3a986a0923f 0x248e1b887d89243)) (q (w 0x153a492c0ef0685 0x662493c47503a6 0x98c15949298292 0x24b63f187e51257) (w 0x24be0e181bf0f19 0x1b3a498c1e90355 0x85418786a70ece 0x24ce08c81ac8d9f)))) (q (q (q (w 0x24d62fd844b0bed 0x66249bc02b0091 0x1b6437349399242 0x24f60f581aa9277) (w 0x166449fc2370b11 0x250643e883710f2 0x250e1d789030335 0x25163b6876f0e49)) (q (w 0x1f8c41e8107034d 0x252608281a6928f 0x252e44288170035 0x1bb44a6c72d0e55) (w 0x1c224a8c54d129f 0xbf41de47098ea6 0x1c2e396870a92a7 0xad422d89558d92))) (q (q (w 0x256648a854c92af 0x256e3b6876f0dd1 0x1c8c38bc7750e2d 0x257e33c86de92bb) (w 0x1a744b0c76f0db5 0x257e4af871c92c7 0x206e444881b0035 0x6a4b2c7170ed5)) (q (w 0x6a4b3c8331146 0x6a405c86d1016 0x6a40fc81f111a 0xe9a403c855100e) (w 0xee41de8969853a 0x14d429883ee92d7 0x135626a84de8a63 0x1b1a26fc94f075d))))) (q (q (q (q (w 0x1bac15a85358cee 0x25b618683568d8f 0x1d5a38ac7650e29 0x4c24b7c5f10cf6) (w 0x19ec3654131820a 0x25ce13882c292e3 0xfba4bac2370691 0x1dbc3b6452d8a5a)) (q (w 0x25e633c86a292ef 0x25ee33c872b0a99 0x1b224bec2e30445 0x19e635182b50cf2) (w 0x1a8e45588170445 0x88a40bc6f307b5 0x1ac2419c8e71066 0x6a2339c2150ce6))) (q (q (w 0x3f40d346b18136 0x25f24bfc16311cf 0x78c098497d85d2 0x260e48887229303) (w 0x8441a44985856a 0x58c40d4987841a 0x17d24c4c16b02ce 0x26c0d6498b8bba)) (q (w 0x133a4c7c167131b 0x21fa4c8c3c9079a 0xeda4c9c86f0c6e 0x1b1c1d7499585e2) (w 0x26663ba8704932f 0x267622d899b8e46 0x23e24cfc76f0e31 0x1a824d0c8ef0b32)))) (q (q (q (w 0x269622d89a38e12 0x269e45885991159 0xd024d4c2f70775 0xd024d5c20d0422) (w 0x8dc4be89ad8662 0x5f4076497d9356 0x69c25b833701a6 0x7e41dc81050262)) (q (w 0x4c611b858c81db 0x1f724d5c237058d 0x1f524d7c37306e2 0x219a4d8c86106e2) (w 0x163a4d9c7db06e2 0x66a4dac3c9079e 0x20ec00d49b79216 0x261c00d49b99006))) (q (q (w 0x9dc16149879322 0xad4490819a9377 0x14f41cf818c937b 0x8f6106823c937f) (w 0x270619a86130639 0x270e11682e90589 0x271631c86351165 0x21843fb81370fa9)) (q (w 0x15bc2b9863e938f 0x272e18b83429393 0x273620d84210bf5 0x22da4e7c6770ea1) (w 0x27463e888d30a2a 0xc2a3bac7750e75 0x98c1ac49d3852a 0x246439d49d586f2)))))) (q (q (q (q (q (w 0x2416482873a93af 0x6a4ecc153034d 0x17924edc1170222 0x1d9c33249dd8ae2) (w 0x277e10a80070d4e 0x17e212ec25d04ca 0x98c15b49e18592 0xacc36183ae93c7)) (q (w 0x199c332800693cb 0x199e39d85b48ccb 0x199a39dc9770e9d 0x59440f46678cfa) (w 0x1d3e14a82828cfb 0x279e36d876f0d89 0xeda49dc93b06b1 0x27ae17e89e9874e))) (q (q (w 0x1b824f6c2190436 0x15b42b0467b8cf6 0x1b643b545618426 0x1c1648c87048dc3) (w 0x19de3a886770dd5 0x1d46030805d0351 0x1cfa294c5290a59 0xa74161452d8ea6)) (q (w 0x98c2da4919852e 0x1cf63b7873c93df 0x19d41b586db06b1 0x1b6e33d83548ceb) (w 0xaca4f8c59b0be9 0x1d9c387491b9236 0x7ac0d346f38de6 0x212c16a87968e1f)))) (q (q (q (w 0x27d615582d713e7 0x197a4f9c8ff13e5 0x17142f749f78b8a 0x149629283ee93f3) (w 0x133a4fdc3790f8d 0xfba4fec0350072 0x27fe224841b0966 0xfba500c21f0615)) (q (w 0x155a501c4d109ae 0x13a41f74a0583be 0x28262e189e0940f 0x6b2505c30d0691) (w 0x98c4284a0d8a0a 0x148e2918524941f 0xc1e1848219060d 0x1b2a184c27b058d))) (q (q (w 0x37c1a1452592de 0x25be08781a70d97 0x1e863d487a10035 0x2e417d80490169) (w 0x11f41f74a118122 0x284e04881a888fb 0xee250ac5910c7d 0x155a50bc3bd053a)) (q (w 0x94c1824a198836 0x19ec1ab4a17942e 0x229409f87cc9437 0x2440f481a8943b) (w 0x157e2b6855e943f 0x152a510c4170809 0xfa42a144df89be 0x11d42a745418a82))))) (q (q (q (q (w 0x288e39687548a87 0x2da512c1e512fd 0xb0a513c44908a2 0x24542a54a2985de) (w 0x28b607a81969457 0x1a72517c3130685 0x10542c64a318ede 0x258c1ac4a33883a)) (q (w 0x28de09b8a2d146b 0x179251cc37f0759 0xbf42fb45e5889e 0x11644cd85489477) (w 0x17142d84a3d88d6 0x29062cc85fa947f 0x1c62521c1ed0771 0x13ec48487199462))) (q (q (w 0x13941f74a318292 0x138c50344e589d6 0x11f623b847c89d7 0x281e214813909f5) (w 0x17ec2fa82a10bc9 0x1cfc3a9871a8bcb 0xfba39fc5b709ee 0x29164e685f70bc2)) (q (w 0x291e32786490951 0x664524c9150a9d 0x2936043846d1497 0x1e72527c137032d) (w 0x1220d9c7770366 0x294605e80b90052 0x152a529c50d09f5 0x295e27c8a5592ba)))) (q (q (q (w 0x1caa52cc1e10355 0x11cc2f5472b9446 0x11ac2f74a238b26 0x29760ac81a894b7) (w 0x69252fc46b0a99 0x115a530c09103c2 0x65a531c54f1336 0x11ac2f54a659492)) (q (w 0x8cc2ce858894cf 0x29ae235884a94d3 0x20f2536c24b0479 0x6f43d14a6f8c72) (w 0x1bee37d83da94e3 0x197a539c0390b11 0x117c2a64a7592b6 0x29e648a819694ef))) (q (q (w 0x211a53dc37906ad 0x152253ec83d0c72 0x17aa53fc5eb0e56 0x2a0623589010e0a) (w 0x662541c2fd076d 0xdc1a34915922a 0x8f2543c039150b 0x2a261a08343006a)) (q (w 0xd0a545c95d0a99 0x8cc2c44a8d81ba 0x11ac2a44a8f8b42 0x1bde37b83da9523) (w 0x1db43b787251521 0x17ac39d86588edb 0x162401c84049523 0x2a562c88a938b0e))))))) (q (q (q (q (q (q (w 0x404538ca710fc5 0x20ec401801b13b6 0x200e0a4835a8203 0x19724edc24f0b51) (w 0x52427d4a978c3e 0x1be637c83da9533 0x2a6e22c899b0a99 0x2a7623681c1010e)) (q (w 0x153a379c6f307b5 0x1cb438e499d933a 0x1cb609984f88e3b 0x17d254fc6e10cb9) (w 0x21c0cc4aa18b32 0x2a961f8845a9547 0x269604389a50331 0x1582553c0870efd))) (q (q (w 0x93449b4561879e 0x157e109855e926f 0x129218ec2110639 0x15cc31944a5879a) (w 0x158e10985628c67 0x12a2202c3c90809 0x83c13e44a9879a 0x9fe107827e84fb)) (q (w 0xa02141c20f0505 0xf2c21a4281841e 0x129e1e684a6886b 0x10da203c3c9080d) (w 0xf2c21c44378796 0x16a62b785a88873 0x178a2f3c5710bcd 0x8444e045e38ae2)))) (q (q (q (w 0x27ce1d489f29383 0x28823a7c20f0e9d 0xf345234a218792 0x9ae103826a948f) (w 0x10ba1ffc3c107fd 0x81c136442f8786 0x165e2b3859684db 0xc3a312c56b0c49)) (q (w 0x814114430f8412 0x17462b485d08453 0x126a2e6c5690b99 0x81c134449b878a) (w 0x8ae102822a84d3 0x26fa105c20b0ab5 0x26c184455b80fa 0x1b3e10486ce937f))) (q (q (w 0x972554c99113fd 0x6e4484425d840e 0x19be33780069557 0x1a338c671000d) (w 0x19ac00346698cd2 0x1e33680068cd7 0x852336c6a70429 0x1aac10a46a78d52)) (q (w 0x1aae35682148d53 0xf6a10ac6af0429 0x1c0420943db8dea 0x1ab63ae863a8827) (w 0x18ea357c7610c75 0x1dbc34b463b8ec6 0x1a363b2868c8d2f 0x1a12209c7650825))))) (q (q (q (q (w 0x1bc434346858ea6 0x1a3e378868e8d0f 0x1aca34cc6f10d31 0x1d9c35d46b38ece) (w 0x1bc63b487308d77 0x1af2368c7690da1 0x1da433446bd8ed2 0x1a9e3b486a68cd3)) (q (w 0x19aa1edc76907b5 0x1d7c354466b8ebe 0x1bd63af86f68d53 0x1a37bc74b0e8d) (w 0x1d2c35540078e96 0x1a0639086808d57 0x19ba341c7210d05 0x1c8437c466f8e42))) (q (q (w 0x1ae637286b88df3 0x19c236ac6e50da9 0x83400d46718dca 0x85e10b801a841b) (w 0x6a109c2130035 0x84400d420f841e 0x1b96408801a8423 0x6a380c7e10035)) (q (w 0x20bc00d47219046 0x1d1e415801a8e63 0x6a3a5c7c10035 0x1df400d4753904e) (w 0x3600682228037 0x88a009c0130445 0x204c1114017802e 0x15941e3820a8447)))) (q (q (q (w 0x1d761e7855e8417 0x84a2b1c56d0ac5 0xefc3724213879e 0x88e44782228dcb) (w 0x1c82380c7eb0e01 0x227c39847219126 0x1d1e44d87468e63 0x1d4a3a5c7cb0e95)) (q (w 0x1e1c00d4753912e 0x1d7e0d88a368037 0x1c1a3b0c1c11499 0x4fc53d4763933e) (w 0x1d5c3528aaa8ecb 0x1da6370865a8ecf 0x8423b7c02b0479 0x28b23bec013001a))) (q (q (w 0x77c3d187e30292 0x13f23e0c1af03de 0xdc41d647e18852 0x211c26c8a6e9023) (w 0x208e22785f89027 0x16d2413c4291461 0x19dc2f7482b86a6 0x223e1b9882f875e)) (q (w 0x28de04387190331 0x662526c225068d 0x29ee22e8a6f9346 0x2aae03f81330351) (w 0xa844ee4aad89f6 0x13f2557c5f50bf6 0xdf43394ab18e32 0x197c4b284fa9567)))))) (q (q (q (q (q (w 0x2ad61bc8515027e 0x2ade41d884509d5 0x1e8c28a80f51461 0x7ac0fc87c30fc6) (w 0x1f8a55cc1af03ea 0x2af64848abb8232 0x5540d48055030d 0xdcc33b83ae957f)) (q (w 0x2a9e55384589583 0xeba561c515140d 0x156454a4a7594ea 0x1cf43a68a3f0bd6) (w 0x2a562e287071332 0x3aa562c0dd0949 0x61c0c580d1066e 0x8ec1a340d1834e))) (q (q (w 0x11e40f98556958f 0x9143674ac98a6e 0x126c33887129597 0x5c00689b8959b) (w 0x1a940cd4acf8026 0x2b4e23785ee95a3 0x21c537ca6f08b1 0x2b5e005816e95ab)) (q (w 0x2b66043846f14dd 0x2a9e22f8479154d 0x2b6256dc4291091 0x2b7e0a48add8372) (w 0xc6c570c10f0685 0x36408a89b895c7 0x1fc06881ab02aa 0x2a5455384590fc6)))) (q (q (q (w 0xfa441d84ed09b2 0x1134224845f1026 0x20d42148ab50f86 0x11dc42585c50c9a) (w 0x2124320884f156e 0x2b7c3d14a958c92 0x2a540ef81ef0fc6 0x17142148ab50f86)) (q (w 0x11e423b877f1096 0x20d442786491092 0x7be55b86410c9a 0x2ad254ac5990bc9) (w 0x212c553c5c50852 0x155c29b87c3152a 0x2b7e4278849108a 0x29d2572c30d0685))) (q (q (w 0x17d42fd85c30592 0x17144254a758b32 0xdcc28a8ab514ea 0xd2c1a686ce95cf) (w 0x13f41d6825f092e 0x267c373835906ae 0x1a7434d814912c2 0x1f0c0ef87c10fc6)) (q (w 0x2ae441b837315ce 0x1364276883d0f46 0x7bc56f81af15b6 0x1904326884f106a) (w 0x192442485ff1086 0xd020f7cab71026 0x192c41f47c18496 0x133a0f7c1ef1027))))) (q (q (q (q (w 0xdac1dd4ab78806 0x116a56dc2c91573 0x115a56fc08307fa 0x1bbc1d64ae787e2) (w 0x2bae4b284f895d3 0x211a576c6371079 0x2bac32e4aef8c6a 0x13e2575c379027e)) (q (w 0x2bc632e87650c12 0x2bce0cb89030759 0x2bd62f5870508ad 0x83257bc1970fc5) (w 0xc344924af98062 0x2bee04a81aa924b 0x2baa57ec1371545 0xa741824aeb8a2a))) (q (q (w 0x26e257fc3bd0772 0x17aa580c16902ca 0x2a7c3b24b038b8a 0x2a7e28a860f0c06) (w 0x2bc628a813f15e1 0x13e2582c6050cb5 0x2a32583c1390a2a 0xb241dd4a8d81c6)) (q (w 0x62c06980ea9613 0xcc2674b0b831e 0x2c3e0de87e2961b 0x2c462d8828d0ba1) (w 0x137a567c845159d 0x1bcc24d4b13839e 0x2c5601083fe8de7 0x2c5e23584591202)))) (q (q (q (w 0x152258cc2250b11 0x19c437f4b1b929a 0x2c5c24c804d0042 0x13dc27d890108b2) (w 0x14f41f74b1788d6 0x1bbc386453b8a76 0x2c7633987488a7b 0x17d2200c4010b0d)) (q (w 0x17da58fc419082a 0x115a590c5f9083a 0x17ea58ac459162a 0xf6458a4b238602) (w 0x19a438886fd0936 0x13401080cd000e 0x115c22c84fb09ee 0x152439189990e2e))) (q (q (w 0x1bf618a834287b3 0x26e258ac4650df1 0xc041de49b982c2 0x29c2593c1f1164b) (w 0x40608081170216 0x1ce2085c11b156d 0x25142a54a718ce6 0x1cba594c65d156f)) (q (w 0x2b3a574c37315d2 0x11412b4b2b866a 0x163c20c8588808b 0x3bc3528196965b) (w 0x2c4e1b88b12965f 0x155a598c959032d 0x13462688b3388fa 0x166e1f1859b155d)))))))) (q (q (q (q (q (q (q (w 0x116259ac3190681 0x19cc3ad4b379346 0x14bc29583ee9673 0x14be30f863e8a57) (w 0x153439289770cba 0x29d62cc8a7508be 0x42e280810b1601 0x1e8c04881d30efd)) (q (w 0x69c4a381a90202 0x4060d7883d0fc6 0x17ba280c64f107d 0x141a4a3c4590e0a) (w 0x2a4c2228b3b898e 0x161c2cd85f5155e 0x2cea59ec5630b32 0x6b405780a100be))) (q (q (w 0x10545498119034e 0x161c01c8b01167a 0x20ec2b185990b12 0x20dc47f888e9677) (w 0x197a447c1dd03b6 0x147c1bc854d128a 0x56444781a6967f 0x20f408c8b3f0f86)) (q (w 0x212c23585c50c6e 0x2124420884d1676 0x2bbc3298835109e 0x14043f1883f109a) (w 0x2cee0188346911f 0x4640d381ab1602 0x6bc3f18637107a 0x223e41f884d111e)))) (q (q (q (w 0x20fa580c115158d 0x212a447c88f0c8a 0x117c2358b41952a 0x14ac3e14b43908a) (w 0x165c1348409167e 0x16cc39c86bf085a 0x180433986a9147e 0x197c123828f0c46)) (q (w 0x17142f585ef0cb2 0x200442188451076 0x1ca44e787230eea 0x14242a6872512ee) (w 0x10265548a94848f 0x212c123810b0201 0x18dc41e81190812 0x1f8c42285751686))) (q (q (w 0x42e577884f1092 0x14a431b84dd1079 0x1404447810b0813 0x210442688451076) (w 0x168c1f7410b907e 0x137426983ee8a53 0x10062cf8400911f 0x2aa62c384171525)) (q (w 0x139e27784e707dd 0xeb2277c5d50be9 0x16141a34b4586e6 0x26e60ae89b8968f) (w 0x117c28f8b3d0f86 0x213c41d854f0a96 0x2d261b983ae967b 0xbdc31f8b2b0685))))) (q (q (q (q (w 0x1cbc3778b49106e 0x24d441a82c9167a 0x1e8c0de8a8f0ca6 0x223c27084030996) (w 0x21142cc8aa90b0e 0x2cae41d8563109e 0x6f43d184e115d9 0x109c4dc8506967b)) (q (w 0xfc4263840314c6 0x2cfc2c887c30b0e 0x273c41e88350bd6 0x153c39486370ca6) (w 0x212c23585c5167a 0x20ec2b1884d1656 0x2134577884f1092 0x14040858841107e))) (q (q (w 0x18fa263c83f0c8a 0x91c5a049b98c5e 0x20f427087a3037a 0x21242ba8b430c6e) (w 0x20ec42289ff109e 0x131c204884d15de 0x2134422883b0a02 0x42e0858841107e)) (q (w 0x42c123c4d915d9 0x257c27c410b909a 0x131e56085f08813 0x1804280c775147d) (w 0x17142f58a910e9a 0x211c2cc884b08d6 0x10a442685910c6a 0x20fe085850d1092)))) (q (q (q (w 0x2b3a4bdc45f12f5 0x9a2548c39d073e 0x2b9a134c7e30292 0x2b062fa858708be) (w 0x49c091832901d1 0x4643f181390326 0x1a2426780e981de 0xfc4207865d000e)) (q (w 0x123c30184930932 0x115c58b8021009a 0x20e451e8a5309ee 0x1a3c31b883d1002) (w 0x1c8c38b89990e5e 0x11ac2a4872512ee 0x46457b41278a1a 0x2d1c267419381de))) (q (q (w 0x464587819295cf 0x64e24784f515ce 0xd0c57380e30951 0x20d40a487e30232) (w 0x13cc0c984f90ca2 0x1c8c3528717024e 0x212c23585490e5e 0x14342ba883f0b32)) (q (w 0x13843d184d30216 0x49e4268637107a 0x1a2440b840f01d1 0x1c33284cf0cba) (w 0x123c30184930932 0x13dc1f88021009a 0x25dc22b845914a6 0x1c9434789990e2e)))))) (q (q (q (q (q (w 0x210c2a4872f0e46 0x20f428688011072 0xc441a140e98c6e 0xdcc2c388350996) (w 0xbfc567856309be 0x17ec17c85d50592 0x20ec422888f0bea 0x1e8c591883703aa)) (q (w 0x11b4425877f09c2 0x21320c9c45f08d6 0x165420940e981d2 0x1bd4354803d07ee) (w 0xdd413586bf0cd6 0x196432e835b0b96 0x124c24c860f09ea 0x200441c88430c06))) (q (q (w 0x137a01ec42b0852 0x20dc47f826b86e6 0x69c08081dd03b6 0x5243e187e30232) (w 0xf427c8133027e 0x20ec422888f0876 0x18dc41e84e10f46 0x1cbc33d8727109a)) (q (w 0x1c944bb87230e2e 0xf6085850d0a92 0xcd41a180ef1579 0x28ec17b863f159e) (w 0x1dfc0e98b49106e 0x17dc2fa82c908f6 0x20d401e884b0baa 0x1cbc35286ef0ca2)))) (q (q (q (w 0x3a421488490a92 0x1e8c093850d0326 0x20f4447843b09c2 0x20ec422884d0c6e) (w 0x464134403d8216 0x19bc26785b70d82 0x13424784990c16 0x13ec27b83f10042)) (q (w 0x266438b877508ae 0x29fc2a485c70e46 0x20f44008839147a 0x2d2010c46b0c6e) (w 0x153c03f877f035e 0x253449b8459124e 0x1d343aa858f1332 0x112c54085eb07e2))) (q (q (w 0x2a4433185c308a6 0x84284850f0f86 0x11ac32188490ac6 0x18f42cc85a11096) (w 0xf4427810b0b22 0x20ec422888f1082 0x20f427087a309ba 0x213a074c84d0c6e)) (q (w 0x2c5a080c03d0c86 0x266438b8457081a 0x20e42a480210e46 0x3aa010c6371002) (w 0x62c0c787e302a6 0x298c03e81af037a 0x2a3c1f88acf1522 0x1f0c4dc87a30b0e))))) (q (q (q (q (w 0x211444785090a1e 0x1f627084d31076 0x212c4cc85dd1581 0x1f42a480210e46) (w 0x18dc41e888f0aea 0x212a010c83b108a 0x8422f846b1316 0x3a408088490ac6)) (q (w 0x210401e884f0216 0x213431b883d111e 0x13ea010c83b108a 0x190c424407d92ba) (w 0x213c08580210852 0x2882010c841007a 0x4cc0d2403d806e 0x21340108aee81d3))) (q (q (w 0x40623e84ee8043 0x8642682470041 0x117c2fc410b8c92 0x17e417c877e824f) (w 0x29aa0c9c45f08da 0x20e442383d90b32 0x171453f42479002 0x2aec267426988d6)) (q (w 0x115c27d83f10292 0x152439189990e2e 0xc5456785e10326 0x64e32688350c3a) (w 0xdd630d84c90685 0x15d42af81938326 0x20ec25e888f048e 0x10a401085ff108a)))) (q (q (q (w 0x9a442585a50c7a 0x91e424850d0b22 0x212c123859914f9 0x1434424859104d2) (w 0x104e315863e848f 0x17ec17c82ff159e 0x11ac236884b0efe 0x200441c83d908be)) (q (w 0x1c8a1ecc0210bfe 0x9a42a485770a02 0x754135426988d6 0x2b3c31581928857) (w 0x10ac41b82f705fa 0x193449a88350592 0x20ec422888f0042 0x212c28684e10f46))) (q (q (w 0x143425e83d904d2 0xbe42fe41938852 0x15d42af819284d3 0x10a441d84bd07b2) (w 0x64e123850d1092 0x18fa1ecc37314e9 0x166a215c0210c22 0x10ac55444938836)) (q (w 0x20f431c8847048e 0x2104085884f0326 0x42e01086411076 0x2b1a0c9c72b0a99) (w 0x25343a042478212 0x12664a6854e8857 0x42e010810b1025 0xeda277c46b1605))))))) (q (q (q (q (q (q (w 0xc6454444f5870a 0x157e386845a8a03 0x42c01084e903dd 0x42e1bc8af08043) (w 0xfba0f7c2530b51 0x1a9c36645958baa 0x166411e42e185c2 0x1cac2f745c78b4a)) (q (w 0xb6c16e86728b97 0x1b0619086ce8d13 0xedc2c882c90bd9 0x7c41dc46cd8c7e) (w 0x1d5635289088e4f 0x6a23d1cb390c49 0x1cac2a7406380c6 0x16323f1c5eb0f87))) (q (q (w 0x12c425448018476 0x20d626984a89027 0x18fa133c26713bd 0x1cac2f8483f8b42) (w 0x210e23a85431083 0xd62422c10f034d 0x3d40cd484792be 0x212e18683409093)) (q (w 0x14c2427c62f0cc5 0x161a4afc55709d2 0x170432a498b8b32 0x294e16483b69477) (w 0x18fc535c4b50c65 0x11d42e5854294fb 0x147c0e68b288b97 0x2106420854e94ff)))) (q (q (q (w 0x17c2540c1050355 0x2aee2c88a9188d6 0x297a55ec13f09f1 0x3741064ac1929a) (w 0x14341354acf806a 0x2bb628684de84d7 0x137a577c72f0a9d 0x282578c37f0a3e)) (q (w 0xdc41d74af78556 0x14344a88b48961f 0x2cae12c82c2962f 0x27e259cc42909f5) (w 0x5143384b3d8cee 0xdec1d64b418282 0xeb4195865c9687 0xb3c3364b4786f6))) (q (q (w 0x24ec5a44b4b8596 0x51c3374b4d86e6 0x14cc1f74b4f8286 0x143c5894b518a6e) (w 0xdb41a583ac9627 0xb2c167821496a7 0x2d5e2878a5696ab 0x2c5a5acc2f30585)) (q (w 0x15225adc1d705aa 0xb0a03ec14900fa 0x12c42524b5d85ce 0x2d7e3918912894b) (w 0xb1a5b0c0cf0d9d 0x13aa5b1c2c50e9e 0xb12080c4e30202 0x16ec2fc4b6585e6))))) (q (q (q (q (w 0x2da60ef81a896cf 0x109c22e4b6b82ae 0x2b162588ac496db 0x13da5b7c4290b6d) (w 0x11625b8c54b12ba 0xbec1de4b739336 0x2dde1c983b896eb 0x34e0c580d3031d)) (q (w 0x2f412a842514a1 0x29460f383bc817b 0x27525bcc2d90565 0x4e40cc4b7b827e) (w 0x2dfe0e687be96fb 0xde44ea86e113ed 0x2e0611282b48dc3 0x1a603485c308a9))) (q (q (w 0xad25c1c5c30bdd 0x98c48d45258a4a 0x110c243491b93f2 0x2e1e49d83ae970b) (w 0x2d8a5c4c0db0421 0x101a5c5c2c700c2 0x2e3e2678b8d882e 0xa244ef4b918942)) (q (w 0xb7c59e8b4893bf 0x10de21b8506967b 0xb1a5c9c237068d 0x1eb25cac20f041a) (w 0x98c4664b9783aa 0xdc40e583ae9733 0x19f60b4867c9737 0x194c3278b9910b5)))) (q (q (q (w 0x2e764f383549733 0xd0a5cfc111034d 0xd1c11e821b063a 0x2e8e40984ce9743) (w 0x1b825d2c19313f1 0xb643c04ba78a3e 0x1b0e36182ae9753 0xad25d5c2f709e9)) (q (w 0xde43ec4bad8112 0x133c0198b8c975f 0x2cee59d8ba0971b 0x163a5cecb9d056d) (w 0x2d225d8c0310066 0x43c4a54bb385aa 0x8944254bb5822a 0x19ec425c2af06aa))) (q (q (w 0x4545c44bb792e2 0x16225dcc3470682 0x8941574bbb8b32 0x92c4f44bbd8592) (w 0x45411e821b0432 0x16525dfc3430682 0x8945054595939a 0x2f0615480129417)) (q (w 0x5da5e1c5c50cb5 0x17d2073c13d01ce 0x18e443c413d8b46 0x18e44754bc590de) (w 0x23c3bd4bc79162 0xfe422d4bc98112 0x2f3623785f09797 0x1e323f1c46b0fc5)))))) (q (q (q (q (q (w 0x2dcc2a74bcf88de 0x1e0a5e8c46b16e7 0x2f4e43987e70382 0x1fb45eac6390fed) (w 0x1fec09b87d897af 0x147c2a54bd990ca 0x2f76235845897b7 0x1f9a5efc639114d)) (q (w 0xbbc43f4be1811e 0x343984be38f32 0x325f2c8e30026 0x1df25f3c2e905c6) (w 0xa0a5f4c2e905c6 0x344034beb852e 0x6aa5f6c85f0026 0x8341604bef813a))) (q (q (w 0x88c009800d041e 0xb0402d8af897e3 0x5c5f64af98586 0x2fc600b8bf097db) (w 0x1fd400680130e01 0x27e4382845897e7 0x5c5f94bf58852 0x5c4054bf38fea)) (q (w 0x2fde43b800d0026 0x27725fcc09d1015 0x2fee2fb85fb0896 0x85a1b0c3610581) (w 0x2fe25fec09b013a 0x59c4054bf98136 0x2cb42024bff82c6 0x30062ae8588965b)))) (q (q (q (w 0xd22601c1e115f5 0x9cc5b14c0581be 0x2840d64c07858e 0x143428787dc9813) (w 0x64e0c985f09817 0x282606c46b0a9d 0x121a607cb8d046e 0x11f42fd4c1187d2)) (q (w 0x305628386549827 0x305e42d850f0f89 0x115a60cc99908b1 0x10a422c4c1b8852) (w 0x155c226818e983b 0x128c5c74c1f8a6e 0x2e7e0b18b9e8947 0x27404c809b0035))) (q (q (w 0x308e40989fc9843 0x309608b809d0359 0xd22613c119130d 0x11b42a74c29846a) (w 0x24404a89869857 0x204c5864c2d8232 0x59c0b58987185f 0x30ce2a084549863)) (q (w 0x231261acb891811 0x302e60587cf0a3e 0x1cd25d1c64d1745 0xee261bc22b0d66) (w 0xd9c1634c398706 0x30ee174822286cf 0x15161f183e50a89 0x28624e8cc0b13a1))))) (q (q (q (q (w 0x17143fc45458a8a 0x2ec411c82c49817 0x19342b185888473 0x11fc1f74c3d8ca2) (w 0xd4162447f88f2 0xb9c5f94c3f805e 0x19242b04c4185da 0x10844ed4c438b82)) (q (w 0x311e5358c458c7e 0x1232608c3e51821 0x2fca245c48b07c6 0xeda246c2f905fe) (w 0x11f42cd4c498712 0x1ff2625c3e507ba 0x16642fb4c4d8c6e 0x102609f8408989f))) (q (q (w 0x314632086350ff9 0x1fda629c6390fd9 0x1fda628c59918a2 0x158c2c48c558c6a) (w 0x92c32087fd0c86 0x19046264c578fd6 0x17744478c598fda 0x1fd43f58c570bee)) (q (w 0x31444dc8c5117e6 0x315e21487ee98a3 0xd6262dc48107dd 0x244436c82b3009a) (w 0x98c2d94c5d84c6 0x318628687ee98bf 0xe92631c74d1799 0x198a1d1c3a3043e)))) (q (q (q (w 0xef21cfc53b073e 0x301442243a585d2 0x38c18e4c05821e 0x319e19a861718cb) (w 0x1222634c9cf1799 0x23d21f2c3e507d2 0xcd41a04c6b8852 0x31be4c3894a98db)) (q (w 0xeda638c1130e01 0xb02639c2e30732 0x36c18e4c7580ba 0x2fca63bc3470682) (w 0xb1263cc3970726 0xbdc5f94c7598ea 0x120c5e44bf385fa 0x31f632487fc98f7))) (q (q (w 0x2fec31f84b50b29 0x31dc1af83408b2b 0x59c0b18c6e98ff 0x2fea640c1191266) (w 0x43c4e54c838b4a 0x321604d89ba9397 0xfb61f383ed09e1 0x1acc1ed80050455)) (q (w 0x90c2cb87350e6e 0xe1c1dc40058ace 0x1dec0eb87f087b7 0x1d345484735925e) (w 0x11f423f83048e6f 0x321e047819a925f 0x394186861f0679 0x25dc0bb83570cba))))))))) (q (q (q (q (q (q (q (q (w 0x3961bc869712c2 0x2b3a2b1c3cf0ac5 0x13245624acf879a 0x276e2b789da958b) (w 0x2f4a5dac1191769 0x7b41ed4bd38e6a 0x1df600b877c9913 0x2d72601c1031805)) (q (w 0x46c6144c8b84e6 0x135600784d49853 0x3112379c3c50de5 0x73c5784c459392) (w 0xe7e110839e95e3 0x320a586c02f1619 0x245084c838432 0x29161108a449423))) (q (q (w 0x1df2607c031181d 0x194c5d1477d8446 0x28460f38a109747 0x2fb254fc379153d) (w 0x8d41a34bed90be 0x323e31c8860991b 0x2fac15f4c9190ae 0x29ce539840497d7)) (q (w 0x152a56bc00915ad 0x325628f8c93929a 0x1e6a64bc395076d 0xa6c1414c9988da) (w 0x1fba64dc2c118ea 0x43c5174c9d8c96 0x327e2218434945f 0x22d2650c3310685)))) (q (q (q (w 0x328e3e688a7167e 0x8f2652c48f171d 0x31fc653c31d0016 0x15c42fb4ca98662) (w 0xbc1a34cab8ade 0x1c944bb89f6995b 0x32c60a98844995f 0xd22659c2371889)) (q (w 0x2fe465ac10f0636 0x32e62e285b2996f 0x32ee00982230419 0x21c265eccb3068d) (w 0x7243e34cbf82b2 0x330e0308af89983 0x229a662c5bf0ac5 0x7ec3bd4cc787f2))) (q (q (w 0x28bc00b4cc98fe2 0x33360aa81a89997 0x20c0534ccf8136 0x29c42cb403b8076) (w 0x33462b1858694e3 0x2dda669c24b18ed 0x15c5084cd583ba 0x2ee411a820c99af)) (q (w 0x336e19c863e99b3 0xd0a498c0991261 0x158a66ec63f066a 0x32cc1a04cdf862a) (w 0x2e52670c3150c56 0x2f9c0098b95802e 0x338e17182e90446 0x2f9c00980170e41))))) (q (q (q (q (w 0x163a672c2e905c6 0x43c3654b2d965a 0x33a630c856299cf 0x2642675c5c50b95) (w 0x33b6007894b176a 0x33be4688637114d 0x2aba678c5631659 0x2202679c5f508a6)) (q (w 0x9cc1604cf58a1a 0x6542148b3699ef 0x10962128048832b 0x2cde1c2838317e1) (w 0x2b0a67cc10d0685 0x280a67dc76b0e2e 0x92c59a4cfd8a6e 0x5c10945018a02))) (q (q (w 0x15b62b6800d0026 0x83267fc3110ef9 0x88c0098d01802e 0x341617184f49a07) (w 0x2cda683c46f0f31 0x1aac3714b37845a 0x342617483b68dc7 0x19c2657ccaf14bd)) (q (w 0x1cec4fc4d0b81e6 0x273c4fc473b93ee 0xe2c18883689a1b 0xbd417d8cfe9a1f) (w 0x2cd401a83429a23 0x33fc1a14d138632 0x158a68ac0350462 0x30a46384d178ca2)))) (q (q (q (w 0x32b60188cac98e3 0x346626c84ed0239 0x346e18c83110c65 0x343a68ec235058d) (w 0x3641a14d1f82be 0x1dea690c31706d2 0x44c1a14d2385b2 0x349e11b83409a4b)) (q (w 0xd0c1a3823319fd 0x34ae31b87ec9a53 0xd1a696c5a514f9 0x19243fc4d2f8236) (w 0x168453e4d318ffa 0x34d608c8b929a67 0x158c58082371659 0x4c00b87a09a6f))) (q (q (w 0x34e63d9800d0f66 0x1d4a261c4c30335 0x236c00b8013001a 0x273c2bc8bcc91b7) (w 0x24a40a486a1134a 0x83a69dc08708de 0x18fa69ec017001a 0x10a454d45f38be6)) (q (w 0x154c40f846d0112 0x191428488971036 0x6c2f986630c86 0x3c00a80191076) (w 0x18d4390483b835e 0xc4c1a04a9b8e62 0x350631a88bc9a7f 0x2c00b85c71a7d)))))) (q (q (q (q (q (w 0xd1c08481fc9a87 0x4dc3e74d459772 0x35260cc89291a8f 0x18d44304d4b8cf2) (w 0x2f246a588671a9b 0x89401a81ad18a2 0xc041648cad1a8a 0x5bc54d81af05ee)) (q (w 0x166432286411a86 0x272431f85a30a76 0x2a0c18082f71076 0xee433185530042) (w 0x350e4ca8647076e 0x4b4278811903f9 0x350c00480111742 0x168c2cc85530a76))) (q (q (w 0x198c25989c90c7e 0xee441d86470c82 0x17cc4ca83b70602 0x8341a045f3876e) (w 0x3417b82231077 0x18bc3be80170026 0xbdc54185f30ae6 0x16442974573876e)) (q (w 0x5c006883a8a5f 0x272400985f38efa 0xe541cc8a838446 0x18d44564d438ae6) (w 0x18fa6a5c8b31a8b 0x350c2b985a50cc2 0x350e313863e8ae7 0x116a6a7c429116d)))) (q (q (q (w 0x18d44744d518afe 0x351a6aac8f31aa7 0x9641604d478292 0x18dc31c88ec9aaf) (w 0x356e22484869ab3 0x4c00b800d103d 0x7340e487769abb 0x4fc0a487be9abf)) (q (w 0x358e09c87c49ac3 0x1e943f280f510ad 0x359e4cf8a069acb 0x35a60dc81bd0f19) (w 0x35ae15989211251 0x35726b6c0130035 0x260c15948c99192 0x5c00687209abb))) (q (q (w 0xee26b7c8d70026 0x5c5f24d71872a 0xacc4aa845897cb 0x35ce2658aa892ab) (w 0xee46bacca91511 0x35e60428d6a9aef 0x297c6bdc08f122d 0x35fe047845c9afb)) (q (w 0x1fc26c0c1e70775 0xb5c1d74d83811e 0x18e408d88a69b0b 0x15ec12185969b0f) (w 0x362e04789bc9b13 0x1b543ad4d8d8fe2 0x1b56193830f0c4a 0x1d6e02e80551781))))) (q (q (q (q (w 0x11641fc842911d1 0x23fc43e4bc188b6 0x171462f4d8f93ea 0x14dc44284e49b23) (w 0x364e26d88ab0f9a 0x36563da81bb0fed 0x272e64289cb19b1 0x2d62642cc751771)) (q (w 0xbd41dd4d978132 0x211e42384fa8777 0x36660a480850331 0x22c26bcc2631af1) (w 0x2ed40d34d9b88d6 0x1be628b86f89b3b 0x252a559c37b1565 0x9b26cfc1a902aa))) (q (q (w 0xbac351404f809e 0x11ac4fc4da185ca 0x146c28b86fa9b47 0x369e4e784ee9b4b) (w 0x13e157804f0569 0x31da37cc51b0df1 0x10545494da98bfe 0x7c11544158b0e)) (q (w 0x153a6d5c2af0566 0x273c6d1447388e6 0xdc5964da38dd6 0x368c1d74dad8b1e) (w 0x56e0ad894a9b47 0x36aa473c15311cd 0x65a6d5c66d0d66 0x2640d44daf81de)))) (q (q (q (w 0x36ce13d82c29b63 0xffa4ddc0931375 0x284a1ffc6710dfe 0x51433246ff82aa) (w 0x36de2cc863e9b6b 0xeba6dcc1370f99 0x2fea504c65f1412 0x1a8a6ddcc4f0536)) (q (w 0x13926dec2ed05ce 0x1e243e684e59592 0x70c0df81b5114e 0x6ec3d588851156) (w 0x370632788a49b7f 0x370e0998b691439 0x6926e2c2df1799 0x13ea6e3c0fd02a6))) (q (q (w 0x28a26e4c65f0b5a 0x138c23e4a2984b2 0x37361cb86a29b97 0x6641ac807f1655) (w 0x373e1c98a429657 0x3746352867b1655 0x6726e6c3931b99 0x19244574dd392c6)) (q (w 0xd5c64986de9bab 0x324e1bc81370a3e 0x2cc60a4850d1661 0x26526ebc64b1149) (w 0x1b645954dd98662 0x1c645034b2b8d36 0x37762878abc9bb7 0xd5a6efc5d3189d))))))) (q (q (q (q (q (q (w 0x138c5994de1826e 0x378e25b818e9667 0x17e2133c25f04cd 0x1a945514a7794ee) (w 0x1a8a6f2c54d0e5e 0x117c5504de78732 0x187c32d89130b86 0x37a645688b11b6e)) (q (w 0x16546f5c4b51489 0x22c44d38c4f1b6e 0x37b645688851156 0x139c2ea847b1541) (w 0x37be44288ab1162 0x17e44e6844f07dd 0x114405e85fc9be3 0x155c27584ed089e))) (q (q (w 0x22c43c481e90906 0x22ac16482d705aa 0x5046da40bd910a 0x37ce286865c9b6b) (w 0x14de2ab853709d5 0xad26f3c3951bcd 0x120c2ab4df58592 0x12cc6f84df783d2)) (q (w 0x198c31780ea9be3 0x307c226844b01a6 0x14dc27584ed09c6 0xdc43e6853903be) (w 0x34e44288ab06d6 0x211a60fc9210565 0x2544a54df98852 0x2cb26fdc1a514c2)))) (q (q (q (w 0x7644a44dfd8aba 0x22943e681591bff 0xd62700c50d0a3e 0x1c5c6e4c9771b92) (w 0x380e37386e90db2 0x38160a4850d1baa 0x1c7c703c4291531 0x5243248dd1115e)) (q (w 0x2d241648e0990ae 0x22d41b9850d1c0a 0x375c45381c310ae 0x1e2417985f89c0b) (w 0x22c422f846d0b86 0x25dc52f854d0cbe 0x382e376894d0dd2 0x368a702ce050fd9))) (q (q (w 0x1b526d1c37305ae 0x197425680cf819e 0x267c4bb835709f2 0x524494869d12c2) (w 0x17842944e0d8a1a 0x316a294c5f90bf6 0x383e2948c5b88f6 0x375a708cb81068d)) (q (w 0x381441e808f1c1a 0xdcc45387ed0386 0x375e2ff8857116a 0x2b8c66c809b1b65) (w 0x22147058b490592 0x2294286885706e6 0x22d44538dd70c96 0x29de2e18a769c0b))))) (q (q (q (q (w 0x383642b82c904d5 0x384e19f8ac50c39 0x9c4351862b0dfa 0x38346428c830586) (w 0x1d745718cd90136 0x14341ec88851c0a 0x229c6eb864b114a 0xd5237ec857116a)) (q (w 0x29dc32f4e0584c6 0x1ba43768977129a 0x1a8c18a8a8894ef 0x17e42fd85d70b4a) (w 0x19745a387a29c1b 0xfbc39284ab12ee 0x117c23d84810a9a 0x1dcc18686da8957))) (q (q (w 0x22bc32f8a8904c6 0x17ec70685c30b4a 0x1e2453b84ab0bf2 0xb2416a82cf0596) (w 0xf6437e883d04d6 0x22a432588a50a1a 0x229c44288151156 0x17fc42b88b506e6)) (q (w 0xd5406586c08957 0x300c4a546fd86b2 0x4145718dfb02aa 0x75c3e687ab0f12) (w 0x12ac0d781cf03aa 0x1a8a255cdd7114e 0x308411682c304e2 0x33845718c8519b2)))) (q (q (q (w 0x382c5a482c905be 0x22c442b8373110a 0x192c452850d0956 0x29de45a88a71bae) (w 0x383616b846b162d 0x192c4528a77107a 0x22c445a88a710ae 0x55466c4a778956)) (q (w 0x1dac54b8c449c2b 0xd5c4a586d90476 0x37ec186813302aa 0x38045718343068e) (w 0x1f343d58789020a 0x6bc0e781d503ae 0x229c6eb84ab14ee 0x12ae42b88b506e6))) (q (q (w 0x25dc4a686351bd1 0xb241d786e90dda 0x215c45a8373114e 0x29de2f484ab1166) (w 0x29dc54bc9c51bd9 0x351253bc5e90956 0x332c66c89bf046e 0x221445582e705da)) (q (w 0x310a6ebc4ab1166 0x313c2fc8b21170a 0x37a613985d71b2e 0x332c5fe8db319b1) (w 0x37a4642822d0d46 0x375e44288ab1bae 0x34de4598d371a89 0x29dc3f68dd70956)))))) (q (q (q (q (q (w 0x9644d54a77907a 0x250c1aa8d4580fe 0x2e4c1a080ef061a 0x1b6431a88ad046e) (w 0x22d41b983af0dce 0x375e25588b310ae 0x31d469f8c3f1295 0x22b411b8b9318ee)) (q (w 0x12ac6eb82c9138a 0x382c1d74dd7907a 0x2294286885706e6 0x37a645a88a70c9e) (w 0xb2464282371a95 0x22146eb87ed1bd2 0x24fa6ebc83d0956 0x22b42f68de98b22))) (q (q (w 0xebc3758635139e 0x20f4459885706e6 0x22bc2e284ab0ac6 0x29dc45888b51bae) (w 0x31d461f8b8894ef 0x30fe11b8b930682 0x20f44428dd79a96 0x29de53b82c90956)) (q (w 0x2a5a6f6c50d14bd 0x38344584dfb8592 0x14344e288ad07b2 0x229c255864f114a) (w 0x382e42b88b514ee 0x22b44d38b19055d 0xebc37389c51222 0x158c45a8dfb06e6)))) (q (q (q (w 0x382c45782630956 0x22bc6d18a7710ae 0x229c42b8a771c16 0x69253bc86f116a) (w 0x41404c8dc71c2a 0x37be6f78d4a9bf7 0x271445689a71551 0x37be4428def0ac6)) (q (w 0x382e6228335188d 0xad41ab807f01d1 0x1522074c9110db2 0xb5c23580e90e46) (w 0x37ec41e8def06e6 0xd0c1a3830d044a 0x1eac3c481051c02 0x7540eb87ed0f9a))) (q (q (w 0x29dc0d781c3039e 0x215c44288b50956 0xd62074c8a710de 0x12ae0a489291a8a) (w 0x1b64484892506ad 0x5241d786e70d36 0x31d414182c0924b 0x37be32089c494ef)) (q (w 0x22c46de89b9134e 0x37ee6f788ac9b7b 0x3a44428dbd187e 0x350c21081ee9b7b) (w 0x380621085a883df 0x210c3c44e0d9372 0x33846a18da10b22 0x1012670c2c90bd2))))) (q (q (q (q (w 0x158c6d64da1806e 0x8dc5c98c3f19c2 0x20f46de86431bf6 0x338607488a7110a) (w 0x17426d6c64301d1 0x10a44aa45d1963a 0x10c12b4b1d8112 0x17ec2c68a33080a)) (q (w 0x18ea021c59d0466 0x162433885630bfe 0xd54112801f0196 0x1b6462e82af06b2) (w 0xebc4f286e71222 0x1a8a00fc2630aea 0x313c3c485df0086 0x220c00f82c905aa))) (q (q (w 0x16644dc8857102a 0x2c7c5494043915e 0x2a3c2c386a30bbe 0x26e432186410ac6) (w 0x95e4428dfb0b32 0x273c6fd8abb003d 0x220c1b583af0dd6 0x215c45782d7102a)) (q (w 0x244436c884a880b 0x98c16b83af0dce 0x28ce42b88af1097 0x14ec33185c30fc5) (w 0x26e431785910b3e 0x19042b18a8f0d46 0x22ac51983710f9a 0x22c42028dfb110a)))) (q (q (q (w 0x101642b88a704ae 0x1cda519c8851551 0x31dc11282af1222 0xb5c4538a330b22) (w 0x190410f82571162 0x37ec20286410ac6 0x33846d688af04c6 0x3a6074886f10ae)) (q (w 0x6ac601805b1295 0x1e240828cb11292 0x75c3f687cd0f56 0x6bc0e181cf03aa) (w 0x3a643788a701d2 0x2d2412bc2c9187d 0xb5450f8788880b 0x1fc0d389e5176a))) (q (q (w 0x5243f68dc303be 0x3a432588a5143a 0x4cc437885706e6 0x2c044df894a8e6f) (w 0x1f343f681df1962 0x193c452810b0956 0x1a6c36c871712ee 0x8dc20286e70dd2)) (q (w 0x192445989c5115a 0x22d41b980e9110a 0x24a2255c86f10ae 0x2aee3528a33811e) (w 0x40258fc6491a95 0x22144558b1f0b32 0x7cc29b4b1f81d2 0xf942a880d098bb)))))))) (q (q (q (q (q (q (q (w 0x287c4a4805519c3 0x32c44a581550352 0x1fb458081df0a6e 0x229408587cd1466) (w 0x1b6444288ab0c9e 0x22cc37489770e2e 0x1a6c32489c5115a 0x3a416b8b490dce)) (q (w 0x12ac41e8b1f1162 0x12ae42b886f116a 0x1b9c59582c91249 0x2c7e42b814906e6) (w 0x97c595c32116c1 0x2b325b0c35906ae 0x2424045808d0192 0x2d8436f89791252))) (q (q (w 0x10a470484fd0a22 0xb241228dd10e3e 0x52458f8b49075a 0xdcc40a88a91106) (w 0x22bc4378857116a 0x3672454c5ff0956 0x28746e181df0136 0x27e2566c8570266)) (q (w 0x11e4458878905be 0x14dc22f84eb08ee 0x273c28a87cd03be 0x221445586eb1c06) (w 0x18ac7094b1f86e6 0x9c403086a3035a 0x3364116809b0586 0xb243ae8ae3190a)))) (q (q (q (w 0x2b3458f8b49080a 0x221432a88a90fda 0x21bc42b88b501d2 0x22a645284ab115e) (w 0xd6436f89791465 0x1952566c3730292 0x1fb405e8b4d0e6e 0x22a441e8263159a)) (q (w 0x3a44378857114a 0x1cde25588af116a 0x17ac3c4845f18b9 0x269c2e285ed05be) (w 0x18d4456893f0b22 0x221445586eb139e 0x22bc43788b501d2 0x1cdc32585631166))) (q (q (w 0x10146a548a98956 0x4dc3e688a9080b 0x21bc42b88b5110a 0x22a639b883d0c96) (w 0x6641ac8d451159 0x215c34d86d90c6a 0x2b343738404959b 0x22d41b988851152)) (q (w 0x192c459886f10ae 0x2cb2202c737107a 0x12ac69b48a99602 0x20f432584050fda) (w 0xb2400f44058e6e 0x170c45889a7189e 0x1814306865b1b22 0x18d44bb8355115a))))) (q (q (q (q (w 0x1b9c37486d90eea 0x98c1b988151106 0x2a5a00fc8af10ae 0x7c5a482c905ae) (w 0x21bc42b88b51166 0x1cdc202864b0956 0x101634d8a32803f 0xd1a255c643003d)) (q (w 0x1fb239bc90901de 0x22b411b87371152 0x190445985630c6a 0x229432188570d36) (w 0x1fc6e14737803e 0x2f4069892b06b2 0x1b6448884050fda 0x1cdc41e8263114a))) (q (q (w 0x190c457885710de 0x7c32280e9003e 0xebc1648dd6817b 0x213c63b4737910a) (w 0x269c12b85ed0b86 0x22b411b893f0b22 0xdc43e68539138a 0x21bc442873706d6)) (q (w 0x158c42b874d01d2 0x1b9c255801f0c82 0x10c4564257817a 0xebc16b88b11bde) (w 0xd6c30787e08087 0x52434e8961133e 0x10c06987ed1466 0x2294074886f1166)))) (q (q (q (w 0x95c41e8263003e 0x1b9c25588af10ae 0x191400f8641017a 0x10a44f7401f803e) (w 0x2f61168c768087 0x34e2ab847909d5 0x14da12bc1d10f55 0xd62255c53308fa)) (q (w 0x14e6131892b13ce 0x34c27682570f11 0x7c0d788851156 0x14da069c86f01d2) (w 0x1e243e6853308fe 0x13b43d581d1038e 0x34c0d788851156 0x7e00f80e910de))) (q (q (w 0x34e2868a2b1b31 0x3732074c5950bed 0x7c1dc83bd05f6 0x16641788a8884af) (w 0xef417d8de68a67 0xaca2cac01f0772 0x153a39bc2d50112 0x248415b483d922e)) (q (w 0x2144de484f8336 0x269e16280209153 0x295c2a584c114f1 0x2664261845a93cf) (w 0x27be39787230d4a 0x1b8c1c04a798a9e 0x1b8e04289428703 0x2a5e152829d189d)))))) (q (q (q (q (q (w 0xada566c6370fb5 0x23ea58fc22500a2 0xb543714b618c6e 0x11b423587968dc7) (w 0x3216236879298bb 0x346a69bc5a10b19 0x10842784d458972 0x22f26a5c63f0966)) (q (w 0x346a6cec8c11b6e 0x321a68dcdb7096a 0x8b41624dad81ea 0x4c69e4dbd85d6) (w 0x19dc2f64d3d8446 0xbe417f877c8cef 0x2f964718be49b87 0x27926e8c0890f31))) (q (q (w 0x296a6ebc2d50112 0x12643764a5b85ae 0x37be31b88f69bcf 0x1e0a6fdc46b10f9) (w 0x31543fe4e038112 0x384e31a88ca9c13 0x1cae52d872b14bd 0x64a70ac2d717c1)) (q (w 0x14343c5419388d6 0x31843ff4e178f36 0x1f6409c88c098c3 0x376e6ed8b7c9c33) (w 0x146628e85190df5 0x279a28ec6a516f9 0x11b45ad4e1b8292 0x27be4f789129c3b)))) (q (q (q (w 0x31da70fc5911085 0xab41ac4e218466 0xab637686df075e 0x388e1e783c90b0d) (w 0x230c3ed813913cd 0x389667f8a8893cf 0x35b20adc15f02b5 0x20ea6b6c00d002e)) (q (w 0x143470d483b8422 0xd1c58f866e9c4f 0x81c10282b6963f 0x81e18a8cf8840b) (w 0x53a195c32b0cb5 0x3340a7c66b0d22 0x73c0eb87788cd7 0x38a631b88668d23))) (q (q (w 0x38ae00a80190e41 0x4c00680170e95 0x22b431b88ec9c5b 0x2b343e64e2f938a) (w 0x29860aa8a60959b 0x4c00680170e8d 0x936126876e9c63 0x1dbe47a850d117d)) (q (w 0x38ce1d082a3030d 0x1f1a71ac62b1b6d 0x98c4014e37836e 0x38e61648d8a9007) (w 0x2a8271dc50f0f8d 0x143c5034e3d8bba 0x38fe15285f6940f 0x662720c2951a79))))) (q (q (q (q (w 0x147438f4e43826e 0x281e50381b70a3b 0x1f3c04781b71a91 0x1e52722c8590fde) (w 0x1de2723c78104c6 0x1fea724c1b70382 0xad40cc8d239a46 0x3912725c9710d4a)) (q (w 0x98c4784e4596fa 0x24a43ff4e4d90ca 0x22448d4e4f90d2 0x2b0a728c78d179e) (w 0x98c36d451d8a3a 0x87c1824e538e5e 0x2dfc3bd4e558436 0x23c3f24b7f9c92))) (q (q (w 0x2e761318b9c9caf 0x35f25d4cba910c9 0x22d43e68e598a3e 0x396e077810d1162) (w 0x78c3e88afd0fe1 0x293a57ec1af03da 0x39143e24e5d836e 0x19246264e459a92)) (q (w 0x24840ce4e5f8fda 0x6760478137056a 0xb643c081370ef1 0x36e442b4e6197b2) (w 0x34ee47e8d3a9b73 0x398e45386391195 0xee2732c3850775 0x3bc72e4e6798f2)))) (q (q (q (w 0x34e0e080d29cbb 0x39a63dc81d510f9 0x39ae0e181bd0f4d 0x39b60e181d50f3d) (w 0x5c009800d1035 0x16846a18c769037 0x6dc3ce4e6f8466 0x7243df4e71837a)) (q (w 0x38c2739ce710f3e 0x11ac5244e3191be 0x292a73bcdad1ceb 0x1e94047846b026e) (w 0x362a73cc79d0f72 0x39ee1a1822501de 0x153c73ec46b123d 0x39fe34d87230a96))) (q (q (w 0x21e240dc8bb1035 0x28741ab4e818c6a 0x74c3c44a1d90ae 0x1e446b64e838f56) (w 0x1e740e987789d0b 0x143464c4d5f9abe 0x1f62743c54f0a96 0x1cba744c8f90a3e)) (q (w 0xc047184abb9576 0x7c41de4e8b85ea 0x393a747c2fb1d1b 0x1c9435289771be6) (w 0x2cd453e4e918e5e 0x3a4e10d824b04a6 0x48a74ace0b068d 0x74c3cf41238082))))))) (q (q (q (q (q (q (w 0x6f43bb4e978382 0x22f274cce970ef6 0x23ba74dc8a50c72 0x1f6274ec8b50c72) (w 0x31da0e4c7b90392 0x1a746d74e9f935a 0x39609b80e50686 0x13c42e1841b13e1)) (q (w 0x36dc30f84b50cb2 0x3a86324887a9b5f 0x8aa751ca2b1b59 0x1c6459c4ea5847e) (w 0x12ec07547198332 0x2c8a25dc1850316 0x1e6471788f70b32 0x18dc236846b0c96))) (q (q (w 0x3a9e2a7845f097a 0x36b431b864b0ff9 0x3a9e753872f0d4a 0xeea754c9c90ef9) (w 0x6f47334eab83e2 0x47c75381af1ce6 0x18dc32588fa9ccf 0x3ab63088aa89d4f)) (q (w 0x3a6c4618d9d0b32 0x3a8a6cec5e91112 0x2302751c1bd0a1a 0x12f47518d9d1cee) (w 0x367631c8637037a 0x2ef41db4ea39cce 0xd64186836b0682 0x258429a82631006)))) (q (q (q (w 0x192434e86a10ede 0x23ec70d89090292 0x18dc7518869118a 0x1dbe07a81bd1cce) (w 0x86c2d2864b14f9 0x2f2462e883c977b 0x27a674789e89ccf 0x86c5de8e6705f6)) (q (w 0x1dbc07a81bd0432 0x1c9a5decd9d0cae 0x39dc47b47278736 0x15cc3208d9d837a) (w 0x200a3b7c76f0c6e 0x23d434e830d12c2 0x8cc32489090682 0x3a9c47d88ef118a))) (q (q (w 0x18dc07a81bd10d2 0x39dc4754ea38c72 0x15cc6ce8d430b42 0x3a8c31c8637037a) (w 0x38ba3b7cbbd0ede 0x1e625dec21b1c42 0x11b42cc845f1646 0x38bc6ce808f14f2)) (q (w 0x18dc25e81bd0c9a 0xe5c3e6476f8ede 0x215c17b8c93076e 0x2e3a591c6a3116a) (w 0x350e1a384cf0072 0x328c1648dcd076d 0x23c2e2846b1236 0x22d442b88af1162))))) (q (q (q (q (w 0xb6448d4ca38a8e 0x39de04284751b3b 0x7f212bc1f104ad 0xe9c1dc83b705f6) (w 0x3752751c2190436 0x28cc34e899f1672 0x22d442b81490a1a 0x13742d44dd5914a)) (q (w 0xa7c0c64ea78c7e 0x28c2757c397076e 0x206c4198bed0a1a 0x3a1c615878a9463) (w 0x2312743c69b0e46 0xe5c7554e4f9c9e 0x18fc2c1861c9d57 0x26f41cb8a529d63))) (q (q (w 0xaac57f8bc903fa 0x132c31e85869d67 0xd0c1a08eb10c22 0x132c2c74eb586ea) (w 0x133a75cc33f1d6f 0x3ae45734ebb8b0a 0x3ad430c86130c7e 0x38fc1db437586ea)) (q (w 0xdd46ea4ae785ee 0x38fe0de876f0c96 0x383c4448abb10a9 0xe5c4e881fd0a96) (w 0xbdc26983bd076e 0xc543098ea91d4e 0x151c15589c91512 0x1dbc3258dd5023e)))) (q (q (q (w 0x18fa55dce3f037a 0xd1c6a1824f18ce 0xbf46414e3f8686 0x38fc07786491cce) (w 0xdd42a38ea31d1e 0xbec7468ea29c7f 0x375471f8aba9d47 0x192c3b781bd023e)) (q (w 0x21a40a488c49577 0x38fe5988bec9bab 0x7c41dc83931975 0xb645d24cbb9d56) (w 0x20cc71f881a9d6b 0x245e03f89169c7f 0x2143c581490f01 0x84a75cc19b032e))) (q (q (w 0x2aea75ec1130236 0x36bc6cd4abb8c9a 0x2424286869d12ee 0x22d442b88a51662) (w 0x38e41db4d9b8a8e 0x16646db8a7d0672 0x7f41c983b69b5f 0x38e610f8aff060a)) (q (w 0x324c4bb86051be5 0x21943ec869d06f2 0x391447c88c111ee 0x151c4e8808f1afa) (w 0x38e471f4e45837a 0x391465d8c5d1d66 0x47c2a382ab1b5e 0x8944e48abb037a)))))) (q (q (q (q (q (w 0x47c3278d9b1a4a 0x2a241a0876f037a 0x16645544d9b8556 0x328e4428ca31b5f) (w 0x213a71fc4cb1315 0x201c3a98263011e 0x38e475980129c8b 0x39643eb4eb38556)) (q (w 0x299272cc8f511e2 0x1154283845f0266 0x289c48b854a9d7f 0x10c40388ebf0a12) (w 0x87c2f184c9111e 0x21a248bc01501de 0xadc726826309de 0x66c35089cf0a6a))) (q (q (w 0x245c53e8591011e 0x32ec6c582c91cb2 0x12471f8e451d66 0x151c6518d250802) (w 0x8941558a891392 0xd0401a86550ac6 0x4dc370440181de 0x366c20046e18a3e)) (q (w 0x6f408f8341006a 0x10060778abb0ede 0x7c43c480d31b81 0x22d442b8c930f9a) (w 0x2c40f88c32922f 0x16f42dc8e3900e2 0x163c6db8217111e 0x289e32789c9136a)))) (q (q (q (w 0xc045e48e870335 0x132c3278a271d4e 0x151c15589170236 0x16647174a2781de) (w 0x324c3e681f11c72 0x151c15588b510ae 0x153c2368e469867 0x1a6c29a87230566)) (q (w 0xc045e4819b0d42 0x30cc265858f1d4e 0x18fc1648a270ac6 0xcc419a83b70772) (w 0xc3406d833f063a 0x1dbc0de811f0802 0x141a200c0ef1576 0x166453e4a2782c2))) (q (q (w 0x32a61988ca91867 0x36dc48b88351a85 0xbdc3be83350626 0x193c65483b70772) (w 0xd0c18689c90556 0x352c25c86329953 0x3540718eaf099e 0x3aa418e858501be)) (q (w 0x2bfc71c81fd14fa 0xd1c1a189c91c16 0x134c52384ce8973 0x33741dc8585122e) (w 0xc341a383310626 0x324c3e646338686 0x38c26788b510ae 0x3aa418e85851d56))))) (q (q (q (q (w 0x382c25c863314fa 0x27242a382ab1952 0x18ce1a1830d068e 0x1e6248bccdd14f9) (w 0x18d46424a4788da 0x1b244a6854f148e 0xb241808bc9056a 0x2c18e8331076e)) (q (w 0x89415585990b8e 0xee40588454990b 0x87c19885e3076e 0x223c18e8c6f00e2) (w 0x133c071850309fe 0x328c32a83431322 0x382c25c823b0b0a 0x18cc2b18917190a))) (q (q (w 0xaac4e48343068e 0x23c5e840b18a8e 0x21a413188f48973 0x47c20080b08a07) (w 0x100655d876f037a 0x17ea319c21b1c41 0x1a6c391854f08be 0x2ef2651c1bd0336)) (q (w 0x3bc5d08a8d1a86 0x18cc1558bc91946 0x151c08f82fd1d46 0x86c63b824f0462) (w 0x311a5decabb0802 0x31dc3198bbd043a 0x10062008abb0436 0x12d420b8e3f09e1)))) (q (q (q (w 0x346c6db898b0686 0x328e3288563177b 0x151c08f84011576 0x27245d58e249953) (w 0xaac2008ca91a37 0x366e235883c9953 0x38864588dc1811e 0x389667f8d1109e9)) (q (w 0x194c4e88d7b0a95 0x44c71283411976 0x3bc7338e210236 0x22c271fc9c90a8e) (w 0x2e8c16487891086 0x161418b8e2509ea 0xd0c69483470b22 0x38fe71f89c9122e))) (q (q (w 0xe1c4b88df5076d 0x2bfc2a781fd0e5e 0x151c1558bc918ba 0x39144e48e249c8b) (w 0x39161a18347044a 0x1dbc55d8e3f0801 0xd0271fcca9037a 0x46c11e89c91c4a)) (q (w 0x6f40778e671c42 0x32a471f84010ede 0x3a5454444018556 0x32a471f8abb1392) (w 0x29f2200c4010556 0x2a241888ca99c02 0x38fe10d8d2c9c4b 0x23aa699c21b1a65)))))))))) (q (q (q (q (w 0x396647b8e478c6a 0x311c1a380ef1b82 0x38fc699821d0436 0x2aec0de8401043b) (w 0x1c8c2368c188803 0x30660478b9c9577 0x4c111800d1a01 0x49e0938a649a03)) (q (w 0xaca743c5730801 0x25c435b82b71d4a 0x153c216872f0cde 0x98c047846b0972) (w 0x215c45780f101e6 0x205444188b11c42 0x1904200442d837a 0x3a563138c449c43))) (q (q (w 0xd04544824b076d 0x153c3228e7c9d4b 0x321c34d87230a96 0x6f40778e670e4e) (w 0x39fa73ece870802 0x399e7338c870e4e 0x7f241ac0e31069 0xedc1dc855b05ea)) (q (w 0x1df433080df01aa 0x16144dc863f063a 0x191441a84cf111e 0x27241a383430c66) (w 0x151c321842d1322 0x3884200876f023e 0x10b673e8e870aea 0xd0c2adc8351a85)))) (q (q (q (w 0x38bc3228e6701de 0x38847438401037a 0x305c42c442d885a 0x1004323842c8edf) (w 0x16647568db68803 0x12f420087eb17aa 0x1b7a216c401189a 0x38143df8bd5992a)) (q (w 0x2fcc1db836b18f2 0xaac544830d062a 0x30aa60bc6490ff2 0x1fbc1b5861f1d22) (w 0xedc31f877b1792 0xbf42d28ea30c96 0x47c2a38375182e 0x10b43f687ff0fca))) (w 0xc178802 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3874275668825586860071),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,117660630597718),(16,1425454),(29,82209907429036953385967623),(30,14362927255),(33,13355929156955450859567),(34,8560081976655523029137),(39,747805852612901954708832616486),(49,914318695957905547),(52,8117504253868194504717),(62,29319845736435871566487583),(88,23021349440859638388810703435573075327273591373855),(94,1089973376486072489),(103,526983834202955827),(104,544757696257681158551681302668),(105,37782510941167466200686609),(114,3813541193582546420594625845911581),(115,703177750965524787600633831443),(116,76171219011325636906451116),(118,1013416029702004872),(128,8892389116999087431874),(133,940939013525403965817992208413),(145,46528334586882875688620297865438298118),(147,596758432052601336326569279510),(152,127558852591791),(158,132506990543049),(167,1338782645162543749576811622776838),(173,7896048723000072126550),(201,4169432588352093552672),(202,264946674421090795667916505102),(206,17833426938436931731824662),(217,5756068777307792465944),(228,8855139800492855271457),(247,1139544312495521969),(258,166029410197518),(259,133605092663449),(261,194621209362531),(262,873790146729820294),(263,873792345753075846),(264,873796743799586950),(265,124804368777350),(266,14905419600110310195234),(267,873797843311214726),(270,76171255621014979923410975),(273,107214464712872),(276,1324083581899038726),(277,1324114368224616454),(284,1040455770549117063),(286,1035923583082487942),(291,15503401095),(294,126455515504777),(299,7896075760540889260118),(302,2170465435547780508135207559380998),(307,17780452848009533727295386665674227718),(308,8892393620597372199057),(309,37782510941170765541015584),(310,10994736881380184383498),(316,1058448728514674830),(318,837765199746654346),(319,1053944579064430763),(320,1053937981860438154),(321,1053944578930204810),(342,1059696320886729280101571313679),(368,2271877479334687806636249575604240),(387,1080969475564880016),(388,1058442130840731787),(391,1378164161628233746),(398,1089973376486105234),(405,14020088505350335438901),(432,851283145722814630),(435,842269348727054478),(442,16309346519),(448,2515266397298923014271456770277404),(463,76473561164692741804105885),(465,1135012671898730652),(466,106114617516192),(477,869298093786661009),(492,596756919013758955509357436960),(493,106115422748829),(498,131955691233424),(502,125909115519128),(511,2069018727022511956627962493747206),(512,7121154834522479779865),(514,15237420464888927748127),(515,126457260597382),(516,11621863147636018077725),(521,16309354677),(522,8560329705974331482306),(530,1049431082355728518),(533,2974049),(534,72844901786615932940312601),(535,12175328519691929477130),(538,119860459298954),(539,70730278001252019729547402),(540,128657491845258),(569,1585329197751541792),(574,8892357587952331268290),(575,8412728724089973784721),(581,131956429430928),(582,8892141388778314014750),(585,1135039612953878729),(588,235851754373152),(589,12470512451469814947858),(593,8966153565944704819334),(594,119861130453138),(595,1089988771796639890),(596,1089990970819895442),(597,72846193360510444545245341),(604,4169401050507298209823),(605,465519862336850895076083253388),(609,10551929462364255281166),(611,309519165813032273038830600224),(616,72846193360509896198996128),(618,1026938926231920775),(623,3579082717203525926944),(626,8412728714190879137937),(627,125358017364121),(629,125359426732226),(631,13577366650333239771233),(634,106115422879917),(640,1094501165839032494),(641,9298212957725321977899),(652,123314123386407213708361757),(654,37782879876034095910985742),(657,8412728729038447247554),(658,34155991687194967395319822),(660,72846193301956502563979437),(661,8412710713539151020189),(662,3481963),(663,958569),(664,9335079445721964413122),(665,8892380088356000112808),(666,3481903),(667,8412728721889943617693),(668,32340979549718945017839630),(669,9335079443521531822237),(670,2744641),(672,1135030266232520860),(673,1585329197751205905),(674,9298172442926029996188),(685,8929260079450915496086),(687,237499880882190),(688,16242229475),(689,16242262243),(694,124806650757288),(697,16980517057),(714,9335016373882610393174),(715,1621353597059530792),(717,9298244509318174605513),(724,1080992019110232232),(739,1085495614979235974),(741,4169450602747650113553),(742,13429734148749316948012),(743,13429788191944845393964),(744,2515296122368525333366585419956258),(753,1135039063399415980),(754,76171219020335037466517712),(755,1135039063399170220),(761,8412589094906856013962),(786,1675403390463148084),(793,133056410632361),(797,224308023312470),(818,14351864145614343323654),(819,1860046026913169450),(820,14499438098204019736582),(821,1683603422718953213516427619811334),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,1878104952422088730),(827,1445717610041507888),(828,1292559484488826894),(829,3547451),(830,8265127720761850642528),(832,3318025),(833,3318029),(834,3481873),(835,3547409),(836,123616834470152191827386402),(838,3449113),(839,3547417),(840,702640713217089569),(843,3416349),(844,3547421),(845,3383583),(849,963869287847886934),(850,3547423),(851,14499591230488700059682),(852,14647165183078376472610),(853,14794739135668052885538),(854,215511930290262),(855,222109000056918),(856,788217906391629963),(857,3186983),(860,3350823),(861,3186987),(862,3219755),(864,34458075464564892649193490),(865,1445681871819456550),(867,1445681871819423758),(869,10403102867),(870,13577902622674797863020),(871,34458075442046894512341010),(872,3219763),(874,526983834202693650),(876,3383611),(877,1950091627960090666),(880,309519165923789295375412879389),(881,19647258389713345988182033),(882,80273610948675),(887,3547457),(888,3219811),(889,282280555275775397087943393298),(890,14647165200672710262850),(891,3285357),(892,122408351372412926619615298),(893,15052993570294320398402),(894,6368958896100940945220405467365416),(895,720663362090967179),(896,711649014735487006),(898,3023183),(900,3481935),(901,3514703),(903,1013416029702013078),(906,3449175),(907,3383643),(908,32342160285446053338234894),(910,3514715),(912,1035908187906162790),(915,139101174210705),(917,34156139337732941200875552),(918,1558330689396105298),(920,1089951383434608754),(921,3383655),(922,1008893187613794337),(923,1360122824748253201),(925,37783101309053563100954672),(926,3416427),(927,32342381650910976496189482),(931,1080944184179867760),(933,702641815480746012),(935,1053944579265749130),(936,94018982895755),(937,1053922586415644778),(938,15975290227836303171606),(941,584376614251204040031361687691),(942,15705358563),(943,26296350451642499535708185),(944,53328394534929),(945,2842959),(946,11585118278274758623261),(947,111526764432600378628030481),(948,1418702609883955260),(950,209464549187676),(951,8265123232005697019962),(954,3383659),(958,1026919683100868776),(976,684627416971264024),(977,289712427268365146958739079202),(992,11946827945),(993,202866405539872),(1008,1558304301049856026),(1009,508966138500882464),(1024,127558852591751),(1025,94904624852840169098043423),(1027,837749804301860922),(1029,864771402066083904),(1032,11806208973589243494429),(1033,133055538421906),(1035,14315123807345938333762),(1037,981883686357368922),(1039,1008886590141939808),(1041,1085489020191482032),(1043,32342160285460896812359702),(1045,109411771653769707727052827),(1047,34156139261156903793066016),(1049,1135006073687965820),(1050,1089990971021222067),(1053,106662426919046),(1054,3579028655864109252622),(1055,16376455337),(1056,4169432588351288246304),(1057,4169432588349140631569),(1058,87971601793171),(1059,27808651491857247890653210),(1060,10551929440923711381518),(1061,34156102300112013117218848),(1063,14206428078128464511811598),(1095,125358755643586),(1108,14508844000472858901004305),(1124,1008905284121591904),(1133,1053941280395296874),(1139,720663362091032723),(1150,8264925050529462878257),(1151,864786795631353905),(1152,1504264404458881094),(1153,2629919),(1154,2974017),(1155,1292568831210160160),(1156,10551947470165694996502),(1157,1292568830941724704),(1158,8264979067335235330075),(1159,1094503917638443206),(1160,3383599),(1161,1585320400517603359),(1162,1589788262728417294),(1163,138554707345558),(1164,103915594293390),(1165,309519165923712734181814820878),(1166,11806425149669892284448),(1167,8855419025868775497821),(1168,2482463),(1169,8855139778499468304443),(1170,27505460743210812423012383),(1171,1585329197751148561),(1172,10551947470165694996494),(1173,11142315338119512449038),(1174,747772005199160331514836926478),(1175,4624946526731039330177480918401192),(1176,1013406134097330321),(1177,118208171557006),(1178,132506722082992),(1179,109962371203209),(1180,1364608281359892494),(1181,1445688469694529562),(1182,1013416029701980302),(1183,127558852821167),(1184,8338793074024669249582),(1185,19647258394216945615552526),(1186,3121505),(1187,4169450593403546238990),(1188,87971601793177),(1189,963850593868234838),(1190,3514721),(1191,2892097),(1192,1445708812874547232),(1193,132504104542368),(1194,2951812344557387202574),(1195,2951794330158877687822),(1196,1292586425543950368),(1197,3121473),(1198,2892123),(1199,9335079445721091948704),(1200,3416379),(1201,2580767),(1202,3121499),(1203,1134987379708313724),(1204,9298010295745849467036),(1205,9298028310144358809756),(1206,1414228693312036890),(1207,10738720915),(1208,3547439),(1209,792729753295634571),(1210,127005539819670),(1211,3416445),(1212,3514655),(1213,1932159145617358880),(1214,8523422688884410425519),(1215,842261101920067731),(1216,869282149525782664),(1217,2892079),(1218,1589797059895279630),(1219,968356393055764614),(1220,842260551895662682),(1221,132506655146182),(1222,788217356300238987),(1223,842269348257251467),(1224,14430003350),(1225,133055269830720),(1226,132504104698031),(1227,19647258394225192422604814),(1228,3383631),(1229,2892111),(1230,436893149017931790),(1231,3416411),(1232,1135035207524417638),(1233,2744607),(1234,2951794321361710825489),(1235,96768164479022),(1236,1085473625686253728),(1237,127005338452110),(1238,12685058214),(1239,1134992872366907451),(1240,8486340029205837258813),(1241,8929061886975671803965),(1242,15503745190),(1243,19647110820264355939139598),(1244,16980443317),(1245,842269899086766219),(1246,14508844000472858901004302),(1247,1058442130840871051),(1248,134702658117778),(1249,106114617516174),(1250,16242098279),(1251,8486340030308973068315),(1252,229),(1253,873801143859667103),(1254,16174882992),(1255,3481969),(1256,1135030266030686301),(1257,8855301943827295961232),(1258,94905289007684416478355482),(1259,3023211),(1260,720663362091008147),(1261,1080992019110232231),(1262,1135037413930401964),(1263,16616688737389691836617105506075492358),(1264,132506990542897),(1265,11142315338119445266446),(1266,19647258394225192691040270),(1267,4908882913093145927914181649235999),(1268,623980117333627604528285425809),(1269,623994624701744420907103101084),(1270,9298244486775166017692),(1271,29319661219447289413885966),(1272,1085497268072218825),(1273,1080959577744744497),(1274,1080943079768596527),(1275,14020088508102268911676),(1276,13577366650333239574576),(1277,7084252354570109820987),(1278,118211594215559),(1279,125359158337730),(1280,8855301946026721869968),(1281,1026944424528675010),(1282,1013430876397363357),(1283,3948040130967558660110),(1284,7708108003858232444792497196466208),(1285,10066747431),(1286,986404327542407310),(1287,7084387452663326171179),(1288,515043509754858294182025461899),(1289,720663361889640587),(1290,1998953),(1291,72544146228908145673240720),(1292,123709823721632),(1293,1950091627960090650),(1294,777492239024432028772729323570),(1295,1013397337668722827),(1296,14362927238),(1297,13577312604388663763017),(1298,1013412731167121555),(1299,8117553796212875042955),(1300,869290945081884715),(1301,157786428899360),(1302,10551929440923711389721),(1303,12148007059),(1304,343040851092165006811980455114436275068950),(1305,10551947470166701637663),(1306,1292566082363932698),(1307,1562766664964194321),(1308,11806479192865420607517),(1309,623994928519799479781247369386),(1310,508960090381434894),(1311,13356005721448725102666),(1312,132506654998704),(1313,106115489833113),(1314,8892375595202806939821),(1315,1089950282312065105),(1316,157786428801056),(1317,3579028655864109285390),(1318,1228839),(1319,10551803340134145040406),(1320,106114684543121),(1321,12953550897),(1322,190771777732640),(1323,3579082731498653351962),(1324,716156463458951310),(1325,13577312604388260847663),(1326,986376289995956366),(1327,1585329197751697440),(1328,5866771764703841624203),(1329,436893149286678560),(1330,3579028655864109285398),(1331,1657386792527921249),(1332,132506655146153),(1333,138554908754100),(1334,1035925232752582790),(1335,2951812335760220307470),(1336,259998239548003133278107533346),(1337,8560329705974331408583),(1338,596756919013758955509357445152),(1339,8633913992795529773222),(1340,3579060207449847095310),(1341,2730433392477196206094),(1342,138554707345588),(1343,4612208489314503598097),(1344,87971601784974),(1345,12081004712),(1346,13356023943),(1347,1630343),(1348,126455783997608),(1349,1562802403186180128),(1350,1728659),(1351,15503999145),(1352,1657386792259428400),(1353,8560329705974331408578),(1354,76171219020334487710703824),(1355,132506654843053),(1356,12765561280205473407007),(1357,1089997563459879046),(1358,436899746356125713),(1359,4612203982417885093917),(1360,132506990731472),(1361,1288047087694594065),(1362,183631797157902),(1363,4612194984015260246045),(1364,1044962122311319746),(1365,87971600752655),(1366,104577987070891935062900751),(1367,9298244509318241714380),(1368,1292583126337929242),(1369,123617277192009961460531234),(1370,4612172457219889520669),(1371,209463475404832),(1372,106114684551229),(1373,1589823999741927438),(1374,12765561280206010277917),(1375,8117288055794293702795),(1376,1932106369059225632),(1377,12765709907790410276893),(1378,14631461015),(1379,15503376519),(1380,123708816728209),(1381,282280554205720108030715330578),(1382,133055269535772),(1383,116009685147786),(1384,1950076232918024206),(1385,1657386792527462417),(1386,2951812335760220307473),(1387,981886983818403975),(1388,4169297444625050714129),(1389,106113609998385),(1390,4169297444074959347729),(1391,1504258905759424519),(1392,11946680467),(1393,16308756627),(1394,1228851),(1395,132506721984685),(1396,13023964301730452537376),(1397,4612208486017445355549),(1398,37782510941170765608124448),(1399,237501021814816),(1400,563003284097728541),(1401,19647258430245742634549270),(1402,4169450606598088638534),(1403,648596970684858415),(1404,7158129430352400441490),(1405,720663361621205127),(1406,708169409438304312587058634769),(1407,8855306445777454497936),(1408,15503450247),(1409,13577366650333239771216),(1410,14020088509201847386163),(1411,12765709898993713274909),(1412,106115489857585),(1413,544757697290793403921059741836),(1414,118211594018951),(1415,11806208973588706623517),(1416,7383693401798483610300883088785451),(1417,3579078213603831447581),(1418,122407429021691294629068866),(1419,309514329630138468605683433504),(1420,127558852821031),(1421,235851754471504),(1422,32342123342427107184951313),(1423,67298292945713629666008068508344238086),(1424,132506990485680),(1425,2810221962777334153380386042630944244262764575),(1426,132504104468625),(1427,132504104444049),(1428,4612208489316651335712),(1429,34458075581661781965504552),(1430,1040455773099180166),(1431,1950141653927059482),(1432,309514329630138465305336471574),(1433,8892357587952868016288),(1434,16308986022),(1435,68915893012529460567990439),(1436,1558304301117038618),(1437,73148498426724169733521551),(1438,309519165923712737481087778833),(1439,37782916796570231252451357),(1440,123615100291544634567647238),(1441,11806479192865420779552),(1442,11806479192865622130720),(1443,114859759342597481028821024),(1444,11806479192865622065184),(1445,117269494144196338226946082),(1446,37781330205425513064038426),(1447,122407096840658888262115334),(1448,8412728729037172129949),(1449,11806208973589042167833),(1450,122105197422654854925770786),(1451,3579078222947868188698),(1452,1085463728873414798),(1453,309514329630138468605683425297),(1454,1085463729074946190),(1455,1855536378159833119),(1456,138554706460759),(1457,8633913992245169733770),(1458,1085463728604979342),(1459,1085496716772638891),(1460,1013397337870123150),(1461,1013412731167154318),(1462,183632065511438),(1463,1630361895557619754),(1464,3579082731498653696032),(1465,436893149286367246),(1466,106114214789265),(1467,106115020095645),(1468,11142342353119804006414),(1469,94905289007702009469853725),(1470,10551947455322220896270),(1471,711654512695975969),(1472,1360178899908419598),(1473,1657454962584191024),(1474,1008921229120831632),(1475,19647258443765338347929626),(1476,873796744135131270),(1477,8633913992245169840270),(1478,1035946125889290383),(1479,1035946125889290374),(1480,8486488680432355401862),(1481,15503581334),(1482,4624869764775942602002249773301894),(1483,8043465016613079097377),(1484,1008926719497068587),(1485,11806208973588706598929),(1486,32340979549720044529565710),(1487,968376734960574611),(1488,73148498426724169733521542),(1489,968382784086392978),(1490,309519165923789313519569469472),(1491,309519165923789295375412863002),(1492,8855274904080005603375),(1493,132504104689837),(1494,1360113478899384337),(1495,8855139785649448001595),(1496,127008760782983),(1497,96718677547955175890878481),(1498,87421308977238),(1499,15975150616248928559146),(1500,106663769268362),(1501,132506655146150),(1502,76171219006820939780808856),(1503,623991300155740479577495167132),(1504,100953940049925980071526414),(1505,14020088509751939129404),(1506,126458200064064),(1507,131956832125040),(1508,86871082655759),(1509,1504258906229702670),(1510,1657386792259026961),(1511,1008885488952279121),(1512,508960089173131278),(1513,1008911880251637793),(1514,1418702608608264221),(1515,126458199785502),(1516,8855274911783164182555),(1517,1585335794820972573),(1518,1504264404458881038),(1519,123159664451680),(1520,864777994169081871),(1521,8929021365024385925136),(1522,1089970077414260850),(1523,8412584591307564245127),(1524,564559297937638673671957897362),(1525,579413066993516285054074077322),(1526,837768498281513018),(1527,788217906391597191),(1528,8412526042313250930856),(1529,8892199937224012447774),(1530,37783101309053013345042446),(1531,864790096045736000),(1532,7084337941660231131200),(1533,9298244509318241452204),(1534,7158151948349799022735),(1535,7084391984856363483200),(1536,1094503917638443174),(1537,87421443252359),(1538,91270203826323),(1539,6862977020473640075402),(1540,52594139911488624389079174),(1541,8633787863964255625246),(1542,193521630584864),(1543,64987511188980886959939722),(1544,123159598211216),(1545,72846340947976033335263408),(1546,623994928445985477490598428826),(1547,41875611089503973821633057430496870425),(1548,32340979549720044529565727),(1549,1504261105521393734),(1550,1504261105521393678),(1551,1292559484488859662),(1552,788217355763310608),(1553,8929206034602898112647),(1554,968370137823658119),(1555,968361340858089606),(1556,118209446797447),(1557,193520556310545),(1558,968361340858146959),(1559,73148055835457595490033799),(1560,599227965676726780499659473039),(1561,1135040163179454644),(1562,480374841093338395980164317318),(1563,1625855543258439686),(1564,106115422920864),(1565,7195099482442733838508),(1566,1044962120163614886),(1567,127006613569711),(1568,8892141388779454971934),(1569,1062978720112394410),(1570,134156526600359),(1571,76171255940843683137880231),(1572,139101174456496),(1573,76171219020334487710736585),(1574,133051510874142),(1575,132506990731440),(1576,1139543208419901470),(1577,117658348216350),(1578,126454441336862),(1579,981871587366625310),(1580,139102583504926),(1581,8892357580805304238225),(1582,131951059804241),(1583,13355929156955920621615),(1584,9298140884736309698590),(1585,1855545175863328785),(1586,1089987120784113843),(1587,134704335896755),(1588,1914091971019145233),(1589,1135035757280059467),(1590,16443154598),(1591,675620217716523094),(1592,64986330633393365083832350),(1593,139101174358189),(1594,96768768655499),(1595,133053390684326),(1596,7121294485151041167390),(1597,8892344068353730928655),(1598,129203220398110),(1599,133053592010918),(1600,7932942212246130442326),(1601,1135039612953428137),(1602,329433378899120791950876511394113528389664),(1603,1288055334098952214),(1604,106115422724249),(1605,1085496714558021774),(1606,11745280135),(1607,126456320155706),(1608,126458200014906),(1609,37782510797047329315872797),(1611,139101174407344),(1612,1134986279256858705),(1613,8744810635517526139046),(1614,133601266712606),(1615,119860794843274),(1616,12685058198),(1617,76171255945347832252686488),(1618,1035946121862627411),(1619,599232499111751435999570624679),(1620,9298249016216269521064),(1621,16175112368),(1622,1171591),(1623,37783101309056312685330464),(1624,87971601817747),(1625,134156526149799),(1626,133601804148883),(1627,73449327879534231757643840),(1628,13356005721448725102634),(1629,564558994783788007437322297478),(1630,134156526149782),(1631,7084265882967285121088),(1632,7084252339176946802713),(1633,7158129430351393734795),(1634,16242204843),(1635,1008923971188162631),(1636,7121168378859754864656),(1637,1026915284316053651),(1638,720663362090942603),(1639,788217906391654539),(1640,1089999768255258822),(1641,1089973376486088873),(1642,106115020087453),(1643,515043509754858295831762706571),(1644,873794545648812170),(1645,15570804917),(1646,15570739350),(1647,128658095644851),(1648,39881403933215597133804905268503511180),(1649,8412584591307564245134),(1650,69521647212432485109850214),(1651,10671579283),(1652,15705333939),(1653,37783101309056309732311057),(1654,878289348310679638),(1655,133055941099616),(1656,8929278100996183343238),(1657,9298244509318241714317),(1658,9298023757610624966720),(1659,1058442681200779430),(1660,14429864089),(1661,14056981992950078890013),(1662,8412728729038178762909),(1663,1026923531391565992),(1664,1026919682631073959),(1665,8412526040113757872262),(1666,106115422871725),(1667,1089950282312196177),(1668,106115489980585),(1669,1012654900665982928595003260938),(1670,15680295474736128458800),(1671,842272647530389658),(1672,8412584595155989176465),(1673,16308985991),(1674,1026923530921762951),(1675,16242204859),(1676,1013396787711590534),(1677,8892366577557721956520),(1678,96218677100679),(1679,842272647530389643),(1680,103366643761299),(1681,8855148803289835233310),(1682,14429864083),(1683,15503605935),(1684,1040456870798917782),(1685,117658348314654),(1686,1135040163179036841),(1687,14429765767),(1688,86869069873182),(1689,138554707337385),(1690,127008022847647),(1691,127006881947814),(1692,810742502202212376),(1693,304921914391015973691520382851814116286481),(1694,1026919682631098536),(1695,12148064403),(1696,126458467868762),(1697,126458267320470),(1698,1135041811104358579),(1699,981870484633411611),(1700,86446239585456102966550542),(1701,1099001469213524120),(1702,126456320385082),(1703,1008926170479853643),(1704,1504258905759604750),(1705,128658296430698),(1706,133056612319338),(1707,96768768655403),(1708,16242229335),(1709,1008927826593251472),(1710,1589797059895312398),(1711,702645114417979425),(1712,711654509138894875),(1713,6862891406993494630427),(1714,7896044219949998620695),(1715,15385066493217536729117),(1716,1008885483583037465),(1717,225322920576877649162462814222),(1718,8412526040113757683728),(1719,1035926881885814886),(1720,139101174407328),(1721,8560329705973324726423),(1722,8929260063506050695336),(1723,73148498458255965805674656),(1724,264946673646399610962649014289),(1725,1589796509132775446),(1726,34155733486820580227538966),(1727,1504242962169978911),(1728,869298093987979409),(1729,1008893184392421391),(1730,11806425149670160719904),(1731,1008889338719428704),(1732,197919140020263),(1733,1771099121151472033814),(1734,554644893711716201782629892118),(1735,8855301942176215605295),(1736,109412398870107956040917039),(1737,1013431422461591580),(1738,8486213926217247629345),(1739,1085463728873529489),(1740,86441553675605619815735313),(1741,4169401027416480202766),(1742,309519165923712734181747466254),(1743,529886699713699103678827380822),(1744,117661167575191),(1745,309519165923789298674753200160),(1746,123315045737123898500644930),(1747,15680295474736128655457),(1748,102266662338675),(1749,50180425894263872336332128754988285986),(1750,10551929449170115747865),(1751,1085494518957654210),(1752,788217906391629969),(1753,1058442681200525451),(1754,117570471193471488694116358),(1755,16376537319),(1756,7896044218846057586715),(1757,76171219020335037667475627),(1758,96218610016398),(1759,963817603619627039),(1760,4169401035662884593686),(1761,8892357563211104788625),(1762,1657386792259166225),(1763,5903674262249740066958),(1764,69293027771475730904177011535785713690),(1765,1085492869623062722),(1766,7896075762190894997590),(1767,106115020071065),(1768,1089950282311655439),(1769,1418650926796947470),(1770,9298140900131283918875),(1771,2398346971401226027025),(1772,1085473625216540847),(1773,32342160285446053338259470),(1774,12765583798204147130397),(1775,1139543212648358064),(1776,11584825526706189361181),(1777,8117526762517664342156),(1778,29319845686869884500394001),(1779,176478126473248),(1780,127008761045097),(1781,9039990091184245964973),(1782,12987070839973862924320),(1783,133057014005847),(1784,8892357585753039454384),(1785,14020088509750865256508),(1786,1360184397399375886),(1787,1085491220019667089),(1788,32342160285461448380203034),(1789,1080969470195408960),(1790,8966176092743229816966),(1791,87421711761561),(1792,131957033582760),(1793,864770297587687439),(1794,11585037196439035723823),(1795,12765628834750780629023),(1796,133056343293982),(1797,76171255940843683137872039),(1798,1139542662556590248),(1799,72846193301948804774600849),(1800,1360169554059583502),(1801,126458870521952),(1802,7084261355171288047631),(1803,9298140877039728304144),(1804,8855419025868774957083),(1805,29319845736439718850330655),(1806,37782510941170765541007377),(1807,8596691698436079353873),(1809,15571148995),(1810,76171255940843680386367656),(1811,37782510941182860168790047),(1812,133053389922362),(1813,126456924520550),(1814,8412526040113757782044),(1815,16242229462),(1816,1080962878159519856),(1817,41875144472763757057525538908229812372),(1818,133606837903541),(1819,7084252339176946802719),(1820,4868332960351350053589740397199504),(1821,7084252339178893434944),(1822,1139543212379734221),(1823,138554707419305),(1824,1026919682966642856),(1825,10551803340134145040398),(1826,39880754841641336366517827770979311648),(1827,131956831314032),(1828,702640713216827423),(1829,8782877617357913024862267493269518),(1830,8855491099955487432747),(1831,708177872841491411418101317646),(1832,4543616315732389673539115950669871),(1833,13023883234188380749871),(1834,1080963428250927248),(1835,837756396002205711),(1836,133057014972528),(1837,41875550031813265638364181779892666399),(1838,10552217707035870093341),(1839,129206978854942),(1840,4868238866329340970683740094455835),(1841,126458871332960),(1842,869297544030847121),(1844,8855301930079440609313),(1845,864774697848676383),(1846,711652310518341665),(1847,1139537711801467049),(1848,702645111263338527),(1849,711654513232846881),(1850,157787502682144),(1851,309519165923789295375412879377),(1852,4868238865724730275253552826015768),(1853,6567793017769804693535),(1856,126456723038272),(1857,7895891089862395871265),(1858,810742502202146832),(1860,9298239962829606887517),(1861,7121253957702868148336),(1862,106114684526737),(1863,106114214764689),(1865,138551015907497),(1866,1139544312495521959),(1867,711652310518079505),(1868,711652313672720417),(1869,126458468679770),(1870,138553901891708),(1871,133053592060070),(1872,133603548545088),(1873,623989486767011052684856983697),(1874,1035934029785219246),(1876,98968060395688),(1877,106114483200145),(1880,9003105609687399547047),(1882,2535581007247682056352313026805777),(1883,1040455773166289047),(1884,708167595791243854139286085654),(1885,8597223188074167853206),(1886,124808999395466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f2415a89831855 0xb2418082250ef6 0x2b9c26580e90b1a 0x1fac3fa8599122e) (w 0x1fb460b87fd18aa 0x1efa216c401085a 0x2cfc1648d231d1a 0x305e3fd85c513f2)) (q (w 0x17c471c859114f9 0xedc1dc82c903e2 0x1fbc08587bf18f2 0x18d43fb86330c9e) (w 0x305c3fc86490ffa 0x1f9408f85470556 0x10043fd846b0ffe 0x19ec38b89cf12ee))) (q (q (w 0x1cbc39187290e4a 0x10b43fd846b0a9e 0x3a3c63c442d8802 0x3a8c63c4c178772) (w 0x100408f85470772 0x6bc7398e970ef6 0x10b6200811f085a 0x1dec60bc1f1182d)) (q (w 0x1dea615ce731d2e 0x32563fd8d230b96 0x86417e859d17f5 0x348c5e4892c9c43) (w 0x358427d492d8556 0x19143f784290a1e 0x1c5c49687270f7e 0x153c397872312e2)))) (q (q (q (w 0x1fec61587e508d6 0x10b432187f90ae6 0x2ef2216c401023e 0xdac366492d8a8e) (w 0x25dc32c89f70c3e 0x152c3948725139e 0x171460b87bf0a3e 0x24b43fd85c5192a)) (q (w 0x19342b187ff023e 0x100421686510ff2 0x6bc1ed8e728d9b 0x47e216811f0d9a) (w 0x3152366ce3f1a35 0x10b432687fd023e 0x47e21686470802 0x20cc5f68e270d45))) (q (q (w 0x3884573862b1036 0xdd42cc8db70c96 0x147c07244018c92 0x7c469c879d062a) (w 0x3961db83b905ea 0x1e7475583931a71 0x39dc3bb80e50dc2 0x1e943de87b70f72)) (q (w 0x21429c40e5823e 0x2f643ec879706f2 0x10b647c886511e2 0x4dc04289150a85) (w 0x20ce43187d70f2a 0x172c3c086e10ef1 0x35742a149158b8a 0x21a43cd8263010a))))) (q (q (q (q (w 0x7dc2168833122a 0x290c1db83b90592 0x373c1cb8e30885b 0x1f645ea89d49067) (w 0x2194478883317b2 0xe5c46d483391f2 0x1a9472e492d9b9e 0x152c186872f0686)) (q (w 0x24b43eb851f1926 0x17ca496c86311ea 0xe5c2f9c0130446 0x192c2524ae79b9e) (w 0x26b41a18eb101fe 0x129610383150c56 0x39843c08ba70ef1 0x14e248ac91505b2))) (q (q (w 0x1e6c09b808505b2 0x245648a88690fba 0xe9c14e83bd03ee 0x20cc4968ae7094a) (w 0x2724072842d06d6 0x2882072c4010c92 0x162c200c0370996 0xd1c1a0863f0c2a)) (q (w 0x39ca5d3c2330b42 0xe9a5decd390726 0xa745de8ae7094a 0x27240d783b9077a) (w 0x47c5d380e5174e 0x129606987ac81cb 0x2e9e047846b14f1 0x2ef25eac64b0f59)))) (q (q (q (w 0xa742a387771d46 0x2ef60d783b9077a 0x39243c88dcf1ad9 0xb644c247918382) (w 0x1f6260bc0850a86 0x30ae47c88651926 0x1ef21dac3a70769 0x4b43bb87a5094a)) (q (w 0xce41db83b90602 0x16646db8a7d122e 0x2c4597872e894b 0x5245de8e1b0a96) (w 0x1ef43d6850d01a6 0x279a058c11f0f4a 0x324c3bc40d38c6e 0x30ac60b879b0f02))) (q (q (w 0xd0c1a3830d044a 0x1cbc3528eb901de 0x2bfc0f689d10a96 0x321a4f3c5470556) (w 0xd0c3528b2f81de 0xe9c2a583310e5e 0xef4573829d13a2 0x151c4f381f70772)) (q (w 0x47c25280b11392 0x129607286330c9e 0x38b41988cf91599 0xee41de8ae7053a) (w 0x2c425281af036e 0x193c07286331392 0x1f1409c88588163 0x16646b98916894b)))))) (q (q (q (q (q (w 0x158c3d489e79316 0xce409683b89857 0x16646db8a7d122e 0x39408f8c2b192b) (w 0x2ddc69c4c2b8162 0x348e3ce8eab03e2 0x1edc73b86e10eee 0x1b863d287bd0f72)) (q (w 0x2b9e4e48ae71485 0xe9c4d683311cf5 0x7dc1de82c905ea 0xdac4968833122a) (w 0x30ac3708ae7085a 0x394319811f0162 0x6dc2708acc885b 0x30ac3708ae7085a))) (q (q (w 0x47c07286330162 0x1a7433a83b68163 0x7046bc8d990592 0x215c072c14904c6) (w 0x10b64578789114a 0x19d672a8339076d 0x22c445a8e7710ad 0x1eea370c8af0f12)) (q (w 0x245632488338c6a 0x25c44cc8d510569 0x2f34496c7570e9a 0x24543da4c2b85b2) (w 0x13847174915823e 0x31da6a8c6491a73 0x24526aec9c9188e 0x348a48ac0b11aa2)))) (q (q (q (w 0x3a8c544830d1926 0x151c3d287bd177a 0xe411e4bbd814a 0x35465e482b29a47) (w 0x86c10c82fb0769 0x2a246538c76876b 0x1ddc0728bd4994f 0x47c48a87a50f6e)) (q (w 0x2c408f82ab177a 0x2c408f87b51066 0x23a473b879281cb 0x2ef6475886111de) (w 0xd1c08686390dc1 0x2ef617e824b177a 0x2f5657381ed077a 0x7b41de82fb15cd))) (q (q (w 0x35ce18a8ea89adb 0x2f52710c2ab1512 0x39448a80b11ada 0x23bc64987d497ab) (w 0x2c8c3704d6d90c2 0x39448a84e10c72 0x2a241868d6d062a 0x2c45ea8b7f0556)) (q (w 0xe9c5de83b68dc3 0x1b84591c21b0432 0x2f5407280b1122a 0xef414e8e208dc3) (w 0x7dc1da81f70772 0x3940588bd50dc2 0xc1464283468dc3 0x18fc1db83b9025a))))) (q (q (q (q (w 0x329c19a821f0662 0x2c41558b231512 0x2dfc37080e5122a 0xed46bb491597aa) (w 0x1b845ea891503ee 0x2c605882ab01ca 0x1dec3ab847513f1 0x2fcc17d8bb70ff6)) (q (w 0xef41b58c790592 0x7b41318dcf1486 0x1fe43ff811f0f3e 0x39605887e50c92) (w 0x1fbc0f6cd611bf1 0xde432487f90c96 0x98c07287bf0a3e 0x1f943ff86490ff2))) (q (q (w 0x138469540e58162 0x1e7c07283b58ffa 0x15cc058c0b1023e 0x1b8632080b081cb) (w 0x1b8463b8225182d 0x1c9c0d787771caa 0x1e7c15583b9076e 0xe6c52180e50f72)) (q (w 0x39e2393c11f0162 0x394393879f1ce2 0xb6442140e5823e 0xe5417d8e2c9087) (w 0x18dc28788c2922b 0x7dc2ca40d381a6 0x138456680d3085a 0x23da069c6430c8a)))) (q (q (q (w 0x1f3a0fbc637174e 0x34a216ca4f1212 0x2c439380e50dc2 0x1f4c1cc891481a7) (w 0x6dc72483b9077a 0x1c9c05880d3035e 0x3942708c5881a7 0x1dda058c0d30162)) (q (w 0xedc0f882c90b96 0x1ee42e283870772 0x19343d4856313ce 0x1ef405886510f6e) (w 0x87472240d3823e 0x279c3dc8d7d01de 0x194432687a90ac6 0x34c3ce851f0162))) (q (q (w 0x20ca069c11f0f7a 0x47c06987b50c9a 0x193464a40d38162 0x1644164819281cb) (w 0x147c694891709ea 0x7dc45a88b11cb6 0x13840588c89159a 0x34c32689c901ca)) (q (w 0x193405840e58162 0xd1c0868e2e83ef 0x1b34712821b188e 0x7dc05882ab1392) (w 0x39c2069c0e501a6 0x38b2072c1af07b6 0xef41c183851d26 0x39464489c90772))))))) (q (q (q (q (q (q (w 0x2c406981af036e 0x8cc129858881a7 0x7de49c82b281cb 0x34e06986470161) (w 0x47c3cf864d0769 0x13c2058c0d30162 0x36dc1ba84930c52 0x2a22069c5470c92)) (q (w 0xef41cb82fd1d52 0xaac0ee8cd50772 0x23a431c88ae823f 0xdd60448b9c843b) (w 0x87450e8e05191d 0xf6e08c8d42876b 0x1534397867b076a 0x186c2fc89d108be))) (q (q (w 0xedc1b582a50c96 0x357c2a38ea905ee 0x47c5df8315061a 0x2c406982ab0c92) (w 0xed410c89ea876b 0x34c08f8bbf062a 0x262a069c0b10556 0x106c20b89f10b72)) (q (w 0x245c25a811909e2 0x229208fc5991b6e 0x22cc3e688b50216 0x34c08f43b590ae) (w 0x13c208fc5470162 0x124c48b84b50996 0x158c2cc8db71316 0x47e2a380d3023e)))) (q (q (q (w 0x2a2471781190ab5 0x34c05882ab1c7e 0x329a2adc64f023e 0x77466a83bd05fa) (w 0x350c59d8a0c8b13 0x28bc32a8e2f0232 0xaac2c489ed194e 0x47c2ad80d30162)) (q (w 0x17c42978a7e81a7 0x1e543eb837905b2 0x47e43188f511e2 0x1de43ec80891b39) (w 0x2eba297cc5d0a3e 0x156e1318bb713f2 0x1e5c2e482d10d9d 0x197c2b583270196))) (q (q (w 0x1974702835913ee 0x156c16483b706d6 0x31742ff82630a5e 0x147c75a40cb8cf6) (w 0x32c3c087c510ca 0x2245bc40cb98ba 0x32c3cd850311f2 0x25c44e78977023e)) (q (w 0x153c39787290e4a 0x11d408f40cb98ba 0x230208fc8f10f2a 0x184c31f42d193ee) (w 0x2bfc129824b0682 0x34c05881dd077a 0x18e43e643278556 0x171459f452f8faa))))) (q (q (q (q (w 0x357c06980ca8ab7 0x9f2065c649064e 0x334c57f427d8ea2 0xaac0ee8cd5077a) (w 0xc9e06580d30162 0x1e6430f8a151085 0xde431b865d11ee 0x1cbc33d8acd076a)) (q (w 0x1c944bb87230e2e 0x16262a389d10a96 0xd1c48b88351d75 0x2d82370c1190686) (w 0x1c944bb83b50b12 0x1c8c38b872f0cf6 0x38a42a389d10a96 0x19ec38b8977076a))) (q (q (w 0x152c39787230e4a 0x2c4370854713a2 0xc9c06980cb1abe 0xcc41db43b58c9e) (w 0xed46ae8bbf1caa 0x32c06980b10556 0x19d431f43b5864e 0x210c3ec458994fa)) (q (w 0x181447b46e18ef2 0x47c32e8e0513ee 0x1c9433d89cf12ee 0xde42a5872f0e52) (w 0x210c47c411f8a3e 0x210c43247278f36 0x1b84393811f0f02 0x357c15585890b22)))) (q (q (q (w 0x32c0698327076a 0x554656883a8197 0x2644069c1a70356 0x20ea08fccb10232) (w 0x34e57180d3022a 0xef466a82fb0445 0x79c75586ff01a6 0x12c42cf84f0864f)) (q (w 0x46418a863f1d62 0x26b419c8bbf0686 0xef417a83a7062a 0x79c2a382ab0772) (w 0xed605880cb064e 0x1b8604881690351 0x20ec3a8c23b1771 0x18e04880628fa7))) (q (q (w 0x95a419c11515f5 0x1bfc398811f0c6e 0x32c0f38cb11066 0x28ea08fc3b50162) (w 0x20ec2f386e100c6 0x160c27883e107d2 0x2efc31f81190b3e 0xcc44d683391942)) (q (w 0xbd418083a704fa 0x25bc41983b9077a 0x4640d5406383ce 0xaac03145e7985a) (w 0x2c408f83b50a8e 0x92c1de40638196 0xee41de896915ce 0x4141a18347062a)))))) (q (q (q (q (q (w 0x11c4c040cb83c6 0xc7419983dd0c66 0xd0c656883b1676 0x69c0d5805b12de) (w 0x11e06581e3020a 0x2b8c193864b02dd 0x31bc31b87308197 0x69c0d5805b12de)) (q (w 0x16c0238c030196 0x78c08281a70356 0x11e05882ab00c6 0x122031c05b0141) (w 0x32e05980b9083e 0x6aa08fc3971351 0xc9e08c81a700c6 0x2ed21dacca30d99))) (q (q (w 0xf7608787310c6e 0x363a12ac2550849 0xbec745441f8556 0x95e12b801e884b) (w 0x33b21f3c3e71895 0x235c6724835802a 0x24e625e8c80922b 0x1bfa4b4c1d91b8d)) (q (w 0x46463846ff83b6 0x14ce2d285329353 0x29c24f3c5731c7d 0x6fc37149eb8ace) (w 0x17462b485d08dc7 0x14a24f8c1b71925 0x88470745298442 0x28564e48c46941b)))) (q (q (q (w 0x3a250ec9c91c15 0x6441a40e99956 0x28be10d8e6e906b 0x283251dccab1be1) (w 0x7e457e4a0d85f2 0xed464a86cc83f3 0x1b362368458876b 0x151c023864d0769)) (q (w 0x30c40d543b58556 0xf72538cb9f034e 0x37bc45843dd822a 0x11c3268e2e94ff) (w 0x17b42e2879495cf 0x1ca44e78a7f1086 0x79c0d7854b0e4e 0x27441da86510c9a))) (q (q (w 0x2c40ee80470ca6 0xe0c00947278a8e 0x1c9c16484f5076e 0x2a3c0f183ed07ba) (w 0x16242c886510ac6 0x151c023864d15ce 0xaac05881e7076a 0x1fc4c2854a87bb)) (q (w 0x34a411284f50592 0xfb41ee81ad068e 0x194c4e881e3035e 0x151c05881dd008e) (w 0xd941a143dd95ce 0x11c05883dd033e 0x162450b83bc87bb 0xfb61ee83b50556))))) (q (q (q (q (w 0x88c393c0130fa5 0xef41c18e931c4a 0x39944e483b912de 0x11c05882ab07da) (w 0x11c32683dd076a 0x5ac611893887bb 0x16145d143ed8342 0xc4418b8589142a)) (q (w 0x79c08c8343068e 0xed402380b10556 0x4640238a7107ba 0x11c32680b107ba) (w 0xed614d8d3c808f 0x2d5a1eec647008d 0x172c3c04589827e 0x19841db493990ca))) (q (q (w 0x18cc63b8c450496 0x1c9a330c5730436 0xac2393c2231996 0x266404484590b5a) (w 0x11d4397872312e2 0x21943c089390a86 0x18dc45742b190c6 0xabc15a82631ba2)) (q (w 0x31742a7872f12e2 0x8942b981e70562 0xe641db82c918ee 0xf743308ca70e4e) (w 0x11c05889c90556 0x150e72a83b68563 0x190c1584661872a 0x2c415581e70cc2)))) (q (q (q (w 0x329a158c0470ae6 0xe6463b824b0e4e 0x27241dc83bd072a 0x1c9c0d782b08e4f) (w 0x11c05882ab07ba 0x30d2158c0470c82 0x350a1eec01101be 0xf72393c34318ca)) (q (w 0x20d4323831d0016 0x198408c8343097a 0xaac32081e70ae6 0xf7605882b1008e) (w 0x16c4b78cad130d 0x20d608c81a70356 0x2c605882b107ba 0x2332158c5c51199))) (q (q (w 0x190c46643dd9ca2 0x261607a8a4e9273 0x262a50bcc4d0fd9 0x1e52538c59914e6) (w 0x29ce1318e4d05b2 0x2bfa573c96f0fa5 0x4fc3ee4afb8c66 0x2c8e0dc877895fb)) (q (w 0x1f720d9c1b30f3d 0x1f625abc7ff0362 0x2f925b0c7fb0362 0x293a5bcc3850706) (w 0x6c45914b7f8362 0x3a4c2f94b238366 0x17ce14e89c90706 0x2e7610d825314f9)))))))) (q (q (q (q (q (q (q (w 0xcc419c85330c7d 0x2e9e1fc88bc973f 0x18e49e80630e1d 0x246a5d7c46f1795) (w 0x4fc45e491b88de 0x26d461f4bbd8faa 0x2f2e0108bbf846e 0x8dc5eac6190681)) (q (w 0x1f544c287f6982f 0x22b645688610f6a 0x2ae24c2c50d0a95 0x2d843dc4ab985de) (w 0x2d5e5ab87bc96c3 0xafa0cac1390329 0x2a8c3cb4c238126 0x7ac0fd87fb17b2))) (q (q (w 0x86c05e4c31835e 0xe5c17183b6817b 0x30d632988c2872f 0x216a48dc2d91235) (w 0xde46f043dd87ba 0x1eec0d887da988f 0x31361748c3e9897 0x319634e85151acd)) (q (w 0x2f242ab83011475 0x2145be4c7198f6 0x31e642c87c50f02 0xde46b085151bf1) (w 0x1ffc3fc87ef04c6 0x31e263dc7e50f7e 0x21643e2886318ca 0xc1154c6590d2)))) (q (q (q (w 0x82435386cf0d6a 0x15942b48c5e8007 0xa3c191823f0006 0x24ac4018359056e) (w 0x1bdc369420984c6 0x1104197830f0b9a 0x39c32f865d04b6 0x14541ac817902ee)) (q (w 0x1f5c3db8379188e 0x14d4104423f91ea 0x1a7435089610e7a 0x1f0454442098292) (w 0x1efc0e2877a851f 0x2ce20d9cb230366 0x4fc2878a5f12ba 0x35846a387ee8647))) (q (q (w 0x11060fa8c30865f 0x23c104c2091465 0xeee1cc83ba8acb 0x34922e6ca330fe1) (w 0xc445f446f7862e 0x8dc1a08c3f062e 0x2c8e1168c748f83 0x36ca618c31b1a49)) (q (w 0x39b43f34c5f8126 0x74c3c14c799cd6 0x2ec0c080b69903 0xabc70a82b68177) (w 0x2fe40eb8c208303 0x21440ea87a49843 0x322618c8342990b 0x25fa649c1db1089))))) (q (q (q (q (w 0x26452c4c9583c2 0x143455b8df294b3 0x328e37f8746956f 0x1efa665c0990405) (w 0x1d2a669c16702be 0xeba672c16302ae 0x32043d346c38d86 0x33b671b87e69903)) (q (w 0x261e0b28bb5130d 0x1efa6afce3b10e1 0x33b667681cf0386 0x359e43c81c30fed) (w 0x35b643d87e110e1 0x1c0640581c30e01 0x255e2bc857b12ad 0xcac1d64c2b9856))) (q (q (w 0x35de04d89328657 0x32923b1c7631835 0x24c5ac4ca581de 0x363e4098b8e9afb) (w 0x2e3a591c2ed1645 0x8b41604d9d951a 0x5a44c34db385da 0x7543bb4987897a)) (q (w 0x70c5fb4dc783ae 0x37862a38bd3091a 0x1a443e381cd0f05 0x1b7c57283568d23) (w 0x98c49d8b9a9be3 0x2e6e0058c2e9277 0x25ce67189730025 0x2e42617c0eb0319)))) (q (q (q (w 0x15c42fa4b918226 0xb5c363456f8ade 0xb5c2f646c7923a 0x2d8c030850699c7) (w 0xc9e2f383269bf3 0x10de00880d9086d 0x199a6abc2c91aad 0x11bc59e466784b2)) (q (w 0x383e044891a9c17 0x1de270ac1cb0eed 0x1e72710c1c703a2 0x7443dc4e159c2a) (w 0xb7c39d4e298f2e 0x2b4e16f8ad29c5b 0x2194434837f13ed 0x1d1a71bc7c510c6))) (q (q (w 0x1e0271cc16302ce 0x2b6c4fc4e3b85be 0x38b61bf8e2c9c7f 0x391646f889b07dd) (w 0x287a06bc0d701d5 0x26ac0104e4982ce 0x38567108e149ca3 0x1e6c46285031639)) (q (w 0x1d8c59c4b1d91ea 0x23d459c88c48ec7 0x2bf657e88c49c43 0x2552168c2d1117d) (w 0x17e272dc42904c6 0x9143554c9b9936 0x2d1c143856b0e22 0x1974256849b1692)))))) (q (q (q (q (q (w 0x28cc45f4e5d875a 0x1b9c131869b1cc3 0x22025a6c3af169a 0x1f1c438887b154e) (w 0x2a9c3fd4e6790fa 0x39be3f787f90f7e 0x1a744bb89af1411 0x22fa504c69b0dce)) (q (w 0x351c0108263047e 0x1edc55387ac847f 0x2a9e73781b116c2 0x117227cc14909f1) (w 0x2ab64cc8717155a 0x236c40d82631ad5 0x39c617e82c917e6 0x3a643d78d690fe1))) (q (q (w 0x2fcc3c888c89ad3 0x1e4617e8d691b9e 0x2fce46681c310f5 0x1d8a739c1c310e1) (w 0x2f3c59e47638292 0x39de43988cf0f1a 0xdcc54c896513ed 0x22dc4668d4f0fe2)) (q (w 0x37c273cc873119e 0x39f60778e7b8e3a 0x1fe2739ce730fdd 0x1fc48d4bf397e6) (w 0x1ac4666878d0042 0x233440f81550dfe 0x328c62e491b919e 0x28a40104e7f88d6)))) (q (q (q (w 0x24a451985b500fe 0x2b64352852d0f1a 0x2a640a4871f0e36 0x23346a787f10b8a) (w 0x1ee2514c8cf116e 0x69c3cb810703a6 0x6bc3a381550dfe 0x2b6e56d89f695b3)) (q (w 0x17143a6876b0bde 0x2f3c55c80209d0f 0x1dac743804313ee 0x2a6438d87170a5a) (w 0x23346a787f10b8a 0xef255cc8cf116e 0x1ee43cb8dcf084a 0x6bc3fd81bd0382))) (q (q (w 0x11645558b38884b 0x2aae21489990e2e 0x2ab423481db0f19 0x1c4400383f71836) (w 0x52c256849b0de6 0x2ce427b865d029a 0x1ba44cc871712ee 0x28ec1648b490dce)) (q (w 0x21cc21d844906e6 0x234c463888b103a 0x10a426c85410a7e 0x12cc2ff8509097a) (w 0x136445b414b8c82 0x1364466414b8296 0x1e0a0a5c14b0c92 0x2dec551802105e6))))) (q (q (q (q (w 0xb245a487c70fce 0x2c3c440414d9ac2 0x1a9433d814d0fba 0x358459c871f0dde) (w 0xbcc3c5414d8592 0x28245a68aa30042 0x23144388d4706e6 0x1e521fbc2c90fde)) (q (w 0x2d34551802105e6 0x23d443d83731412 0xfdc6b0814d0ff2 0x15bc51d8b510592) (w 0x536284855109ae 0x1c7c16486ef1691 0x1fc42248a991476 0x22dc46688731a9e))) (q (q (w 0x52c0a6853f11a6 0x190432484b30a12 0x5360ed88348297 0x150446988cd1cee) (w 0x52c320864909b2 0x1bce73c88d287ef 0x14240a583f709b2 0x20d20a5c6490c82)) (q (w 0x1c460a583f7835e 0x2826733887716a1 0x7b43f781b50f9d 0x6c43f341ed935e) (w 0x7b2556c7c70f4e 0x6d43eb41ed84c6 0x8455681ed0ff2 0x28ec5a881b305e6)))) (q (q (q (w 0x154426d84d70ade 0x98c01041ed8a12 0x52451d884705e6 0x1fc45e9844906e6) (w 0x22dc46688731a9e 0x14240f6853f11a6 0x6ec3ce41ed8966 0x2d5c5538e6f161f)) (q (w 0x1fd40dd87b2954f 0x135c5048aa716a2 0x1c440f686f309b6 0x192432085090296) (w 0x4fc1bc88468297 0x2322379c42903db 0x112451d82fd19aa 0x150429f81dd023e))) (q (q (w 0x52c259864109b2 0xdac1778d808e23 0x10c4fb8bcf0042 0x1c5c296876b1d0e) (w 0x246a3d9c5c50e36 0x4cc0d38111022e 0x233c0ee87b31672 0x150446988b7119a)) (q (w 0x1904284871109b2 0x8fa388c14b0c92 0x7dc34b896112ee 0x31ec6a48d470d3a) (w 0xb24178802118e2 0x154c2b78a3b16a2 0x17fc2a884db09ae 0x52c32686490c82))))))) (q (q (q (q (q (q (w 0x1e3211fc5e90e22 0x2c9c54c8149146e 0x22dc4668d4f0fe2 0x1904284823f0a82) (w 0x8fe388814b0c92 0x8fc26c8a2911a5 0x52c32486410a12 0xc040d9423f8e22)) (q (w 0x135c2b78a3b16a2 0x28ea26bc55109b6 0x2c9c08f84490f22 0x190426b85410a7e) (w 0x234a26bc1af0966 0x6bc26b84d91572 0x14240a58711047e 0xf6a0a5c6490c82))) (q (q (w 0x10a427b848f152a 0x1c5c5a4887110f6 0x152c39787230dde 0x14fc22483eb0a12) (w 0x21c211fc4b30a8e 0x1b141b9899f1672 0x1e521edc92b0a72 0x21ec3a981d71806)) (q (w 0x54c610802107b6 0x69c03f813302aa 0xf6e0d781070356 0x8fa29ccb9710e1) (w 0x13843de423f87ee 0xd4c2da85d1069a 0x1c5c3ba83b11c42 0x1c8c1b7836d0dde)))) (q (q (q (w 0x23d42a584df0e5e 0x27644b345519062 0x1ef437f8c03020e 0x6bc0eb81d50f36) (w 0x231444084290aa2 0x28ec164823f11ea 0x150432485090bd2 0x151c29f84490876)) (q (w 0x8fe320814b0966 0x9ac43e846b1749 0x12b42e487a28adf 0x197c122882911ba) (w 0x2d1c5a289f71be6 0x171441544ad86e6 0x15bc256887d13ee 0x1bbc59c842909ee))) (q (q (w 0x1c8c3ba87170e5e 0x12b62a5872512ee 0x15be438837305a1 0x1e5404c81db0171) (w 0xb5c16f82c90042 0x12b443d88f104d6 0x152c39289770ade 0x21f460189f284d7)) (q (w 0x54c51e8ad91842 0xf6c0d581a700fe 0x1c8a1edc1af020e 0x39a423585491556) (w 0xf6e0d7842907b6 0x15ba2e4cb1b0ee1 0x1d4a2e8c8c10eda 0x1bfc601810713b2))))) (q (q (q (q (w 0x75c0ea87950f6e 0x6bc2e883db10f6 0x5ec499426b84d6 0x152403f87231556) (w 0x23e4214846b147a 0x8fc13588f5118a 0x150432485ff0a12 0x151c29f84510892)) (q (w 0x5ee320814b0966 0x21c443d8e070fcd 0x1c8c37787171692 0x378211fc54b0e5e) (w 0x2f4c63c82f9040e 0x94c2a38649047e 0x70c2a842078592 0x231444087ff0852))) (q (q (w 0x28ec164820711ea 0x192428485e90bca 0x14fc224843b07d6 0x19040a584b30a8e) (w 0x32472e420782f6 0x242427c837306b2 0x1fe4412887b0292 0x19ec38b8977095a)) (q (w 0x1c8c39286ef0d4a 0x27da11fc54b0e5e 0x70c3fd846b0b92 0x25742a4426b86e6) (w 0x1f6235807c87b7 0x10a4135887d0fce 0x151c2e8823f17e6 0x1ffc214807c847f)))) (q (q (q (w 0x1f647a88c511f2 0x12f40bd8207047e 0x192432085ff0a12 0x2244aa417b8296) (w 0x10a4131801b08da 0x236c00680170026 0xbc40108cd51036 0x28ec08f82530592)) (q (w 0xfac3248b270bca 0x774259853f0892 0x47e32085470a82 0x6a404a81111cfd) (w 0x2aac0998c5d034e 0x2e92088c7171672 0xb44235836b1612 0x81e0ee81111182))) (q (q (w 0x18fc1b5861f156d 0x7740c985910772 0xb241de423f91e2 0x25dc10388bf047e) (w 0x7742a587230e4a 0x33547478e30840f 0x8fe2358c5d1d56 0x4444608e3f05a1)) (q (w 0x3a3c46d426b83ba 0x1edc0e987951d56 0x81c13584e119aa 0x25dc39489cf0e46) (w 0x74e11f85490e4a 0x74c47a81111189 0x47c11f85490e46 0x1504324850903ba)))))) (q (q (q (q (q (w 0x5ec320814b0a8e 0x5fc18a833c823f 0x39c41c9863d0772 0xbdc17880211792) (w 0x135c59385e51476 0x11241f585410c92 0x19040a585470a7e 0x5fe08f817b0966)) (q (w 0x74e4608e070ff5 0x7c462e8a5313f1 0x60e39489cf0306 0x27dc0c1846b1c7d) (w 0x273c391871703a6 0x152c39289770e52 0x7c405c41838a12 0x1fc3ca820785de))) (q (q (w 0x28cc4948aa30042 0x60c3fc88bf0292 0x14242a5872f0d4a 0x25dc56d89f88307) (w 0x15243948725139e 0x8fe0d7842508d6 0x1fe40de84e10f6d 0x1f42848183047e)) (q (w 0x11440bd811f02fe 0x151c2a0853f0892 0x192432085090296 0x2040a7407d8966) (w 0x20623686cd15be 0x1bfc0d381171711 0x1874040878103b6 0x2a5431e875d10c2)))) (q (q (q (w 0x1c5c27d8133019a 0x2dc4391848f1332 0x214c40285090a96 0x136442d81910852) (w 0x19042f2817310c6 0x193442f89ff0c92 0x300c0a988068103 0x41c3c081a714c2)) (q (w 0x21440d78c8503ae 0x2e940ed8e3a819b 0x1c8c432811108d6 0x216c066854b0102) (w 0x216428484d90a82 0x21a4428864910c6 0x206326864100fa 0x321c51882e70041))) (q (q (w 0x350c30e80ef062a 0x1a9454a863d0eba 0x152c5b8872f091e 0x94c26c885b0386) (w 0x27fc28485e51476 0x218c42c842910be 0x1f9432088510c92 0x336326808100fa)) (q (w 0x218c3e28cfb1c6d 0x199c161410790d2 0x8403f87230592 0x1cac51e8a5f174a) (w 0x33f442d81c308d6 0x33443285c5020e 0x142442880810fca 0x10a4320886910be))))) (q (q (q (q (w 0x1f4324886310b2 0x33542a040818c9a 0x94c17b8bed09b2 0x192432085e51476) (w 0x336326885f13fe 0x7742358aab1d0d 0x219426c854110b6 0x21a442c8509019a)) (q (w 0x192432688630c82 0x10845a88c64819b 0x41e42f89ff0bca 0x216c366899b0a95) (w 0x1e040108087020e 0x135c51d830105e2 0x217c4ff86410a12 0x192443188590852))) (q (q (w 0x193404080cd0fca 0x81c3c0410780fa 0x1fc72b80870042 0x14fc42d8451147a) (w 0x41c43284d90a82 0x10a404080cd0fca 0x217c42c886313fe 0x190428484b300fa)) (q (w 0x21b203ec64d0c92 0x136429f40818376 0x190403e83e107be 0x33613186f280fb) (w 0x41e13183731bad 0x11b40448abb0a99 0x1ebc0e8878c8223 0xb5458e411f9b8e)))) (q (q (q (w 0x52e1a88c990f36 0x1b9a0a7ce73116d 0x37920bdc021080a 0x1124411417f88da) (w 0x81e04780208307 0x8fe4fb89651671 0x2a62135cc0b0ff5 0x82168c1c31516)) (q (w 0x6d4587433d9852 0xac615888ce87c3 0x2302021c5c50085 0x34ec3c643eb88d6) (w 0x74c478440583e2 0x10962148a3e83a7 0x22da21dcb930041 0x295454c44ad8b9a))) (q (q (w 0xdc442344d78386 0x6d43f8453f827e 0x150667688730fa2 0x152608f8c8110e5) (w 0x1efa2a8c92310f9 0x2ab41f0879f038e 0x17262378e2c87c3 0x2d2a2e6c95b1b09)) (q (w 0x20c33545d1968e 0x116427b8b39009a 0x153439189990e2e 0x2fb2026c42908da) (w 0x12ea041c2f905fe 0x1bfc3d045e58402 0x19ae23588f08ccf 0x1d3452f83ab13f1))))))))) (q (q (q (q (q (q (q (q (w 0x11ac3a08775129a 0x8be1178d368757 0x117422d84290cd5 0x1c4615888d28cd7) (w 0x2a8a2e6c5cd13ed 0x11bc615476d837e 0xb5c72b82b28ee3 0x1e8613d8ebc8f23)) (q (w 0x1ece04382df136d 0x6b240dcc570ff1 0xd0a411c1a71996 0x44c107482b958a) (w 0x29aa107c3491852 0x20c66278db70bbe 0x1fda46dc02f1a39 0x246e3ea88bd140e))) (q (q (w 0x1fc04482c30041 0x256e0ef87c69247 0x7b230ec82b0c39 0x7b621482630a2a) (w 0x2182415c13f108d 0x1f12423c7d506f2 0x257642c88631bb6 0x22ba4b2cd1b1ae9)) (q (w 0x358a4ecc4291782 0x66a503c1971212 0xa444f54a09810e 0x219a514c5f10bde) (w 0xbc5cd4a31986a 0x28f632288fa946f 0x143c28f8a539186 0x2a9e1bf865c94ab)))) (q (q (q (w 0x23ea555c6a51411 0x29640104aad8c8e 0x2ade27287da94b3 0x23ec55cc64710cd) (w 0x2b1632288c29577 0x76c52e4ad98a1e 0x147c28687db1186 0x2a96552858c94bb)) (q (w 0x136408085631b5d 0x2b6e2cc889f11c6 0x2b7e49489031689 0x2b6c584c4d91c5d) (w 0x2c3e61f802095b7 0x109c0344b1d8592 0x145427d81790cbe 0x25dc4cf86970272))) (q (q (w 0xb2416c8b0e80d3 0x3a7c5c0884c961f 0x227c1db8c3f16f2 0xebc6c28b1c969b) (w 0x29c207845a963b 0x273c34287091452 0x1b8c3508329069a 0x23c07a8dad0f66)) (q (w 0x13b43dd47b385ae 0x1e6468387b316af 0x1ff456d88f7105a 0x1314248842e8f67) (w 0x165c37d85ed0b5a 0x116c22e846708c6 0x1acc115800107f6 0x19cc33687030e72))))) (q (q (q (q (w 0x14d438482b30512 0x9041948715139e 0x250c4db869f0d42 0x23c07a8dad1b16) (w 0x23845ab83fb85ae 0x2b6c47b882d113a 0x165e2ba88b30ffa 0x6ec0da8ab70f75)) (q (w 0x1ff444f88e30b2e 0x1e640df87b28b2f 0x15d43fe88b30b2e 0x3bc504459789b2) (w 0x1d3c2df858e8f67 0x47400488db006e 0x30fc1a084ed0622 0x8dc44f8d3f1726))) (q (q (w 0x1d3e26c85970042 0x8bc2748da11725 0x236c68b8b2c845f 0x2e4c61f8c77052a) (w 0x8bc5f28ab7846e 0x8444f84d90e9e 0x31a435045978b2e 0x6e431f819b0b22)) (q (w 0xb245f18335010e 0x30fc63b834101de 0x238c3e082371726 0x318a3a7c87f113e) (w 0x2d3431f89110b22 0x2945878e550cea 0x2d3610d88f7113e 0x32840778c4b1b15)))) (q (q (q (w 0x2ddc4d682c9044a 0x1e640fd83b9077a 0x1d3c426808f169a 0x165c43f84ed0f76) (w 0x2d363fe8adb11ee 0xee41de829d17c9 0x17ca5abc1fb16ea 0x2bee1d98afb0712)) (q (w 0x89435287b3068d 0x23c5e685250eae 0x23cc0ca8ac48f67 0xee40fa87db0c86) (w 0x22cc07a8a7d011e 0x6e43d9859109b2 0x1e64683889f161e 0x1d3c4268b4d16ae))) (q (q (w 0x13b43dd8adb11ee 0x6563fe859710fe 0x8940ca83891d3d 0x136445980f51b16) (w 0x6e43d9859114fa 0x2d5c3cc8d07161e 0x1eec3a7884d169a 0x227c2cb887f09da)) (q (w 0x2c243fe8adb11ee 0x165e01c8346832b 0x8944268dd10a49 0x1e6416f83471726) (w 0x8ec031474f9a0e 0x1d3c1a38b9310fe 0x65456d88f70b22 0x16c57340639612)))))) (q (q (q (q (q (w 0x1c3e0f5870f127a 0x29ac32185631551 0x18c66e84d90c7e 0xad2031c89f1612) (w 0x89411b884d1ba2 0x1d3c6e88aa48e9f 0x30141128996927b 0x23ec0e3873106fe)) (q (w 0x1f6c03f809105ae 0x2b240d5884d12be 0x7a4498883308f2 0x1eec387887f00c6) (w 0x227c47184ed09d6 0x2c240ca8adb11ee 0x1c3e24886d480c7 0x14545538abd01ce))) (q (q (w 0x98c479864311f6 0x1a5c4bb835706b2 0x1b9c37486d90e2e 0x26cc4d5884d1b0a) (w 0x18446181c710ce 0x1b843ed813302ce 0x7a437f8a1f0122 0x22cc5848adb11ee)) (q (w 0x454087873109b2 0x2a960ca81050f76 0x273c6e285911279 0x1b9c37589111332) (w 0x24f63cc82df1a0e 0x17402a8d0f0975 0x1f6c6698b6b03be 0x6445a4837f10ce)))) (q (q (q (w 0x4540878731020a 0x18f45494b4d86d6 0xfbc298844b0cc6 0x257e4af83e50836) (w 0x257c0ef86471365 0x2d3447d86430ac6 0x238c49e8d8506d6 0xb7c26c8b09113e)) (q (w 0x1e640e88adb11ee 0x18c08287bb154a 0x274c4d542df832a 0x8dc117809b18ea) (w 0xea455282df0042 0x1cc426c8b0915b6 0x6540318115021e 0x13ac23c8a1085bf))) (q (q (w 0x15c1ca84798a8a 0x1bfc50f8b570dc2 0xee41de897d15f6 0x1cc416f887f03d6) (w 0x18c08a810f020a 0x65456d889f11c6 0x158c2c740639612 0xb7e4bc8df0832b)) (q (w 0x223a1cac65310cd 0x34ba49ec89f11c6 0x2dc2708255126e 0x168c2fc893d08a6) (w 0x6340ff493d8bf6 0x85c1db833300b6 0x34fc4d683410232 0x34920ffccad068e))))) (q (q (q (q (w 0x24c106895f8626 0x32b45f281ff0b8e 0x134c2708a3b141a 0x17ec2d28063113e) (w 0x21fa055c93d0156 0x18c46880b105ae 0x1cc40898cdc83ff 0x2dc03d807117ca)) (q (w 0x8dc11a89370b52 0x23ca038cdbd058a 0xaf421485c30b82 0xd24461856114ce) (w 0x38c25085750af2 0xfc433884cf0c76 0x66c22d805301e6 0x1a944cc89cf0332))) (q (q (w 0x109c39787230e52 0x2f4405f81130a9e 0x25c3fe873108d6 0x1c403f80990126) (w 0x138444784dd0f76 0x2ac47b81ff0042 0x20b444e889f11c6 0x6bc25e806311a2)) (q (w 0x25e047845a80e3 0x2f92055c34d1565 0x287419a80e398e6 0x841a38b930686) (w 0x274e03188d10162 0xcd40d78e1f0c7d 0x2f8c4be8c770772 0x30fc3e083410592)))) (q (q (q (w 0x8444f88e3046e 0x21fc03188d10162 0x249c555872e9423 0x8419c83b717c6) (w 0x23440de887f0162 0x38bc27087bb00c6 0x38c53541bd9422 0x3bc08c87fd037a)) (q (w 0x13742d4863f13a6 0x2c40108a111c5e 0x21fc2f4806311a2 0xd7461181fc81c7) (w 0xe1c08c811b1712 0x38bc1a38341025a 0xba41de80bd1a12 0x227c0718a11045a))) (q (q (w 0x234443f80b10042 0x11ec49e40e380c6 0x33e4447811903fa 0x2f941c98dd90686) (w 0xef447182bd052e 0x3a7c44f8c3f1c5e 0xbc41db89e716f2 0x2c401080e311ee)) (q (w 0x6f643f806311a2 0x4640fe8d7d0419 0x37641a18cf91a4a 0x8d417883bd0726) (w 0x7f40d1872686bb 0xa942fc80af09c2 0xb0c1ae8be5072e 0x2de47178e9f037a))))))) (q (q (q (q (q (q (w 0x279c1db8c3f077a 0x8407188f705e2 0x234444f887f0162 0x46439340e380c6) (w 0x28320decc3f1396 0xd76008809f09a6 0xc741c3c6531b1d 0x2f9411a834306ba)) (q (w 0x38bc16181bd045a 0x153a1aec89f187e 0x35f4391887f948e 0x44c0cd820d0d36) (w 0x1ff40e1835d01de 0x38c03188d1037a 0x8d444f8c3f1c5e 0x20f20dec2c300fe))) (q (q (w 0x1ff403188d101de 0x4dc0c287da86bb 0x219c27087610402 0xd0c1988cff0666) (w 0x1e645e98a4706ba 0x2ff46be80550ffa 0x2344471820d15f2 0x38bc07183a900c6)) (q (w 0x8d4116889f187e 0x6f410f82c300fe 0x30fc71781bd12be 0x25346f841bd913e) (w 0x295409b854b107b 0x60c0c687db1366 0xcfc1988333111e 0x70c433889f11c6)))) (q (q (q (w 0x249e03188d101c6 0x19540a485dd024d 0x13240c185071186 0x219c44f88e3111e) (w 0x18c46880e30386 0x227c61f8e2f01de 0x24cc3fe89270686 0x9ec02c806100ca)) (q (w 0x38bc4af820d04ee 0xaf411a889f187e 0x27c447d4127837a 0x18f40c686630fb6) (w 0xc3449987fd13fe 0x83469280df01aa 0x9c42fc85f710ce 0xed41378299052e))) (q (q (w 0x6f415e812717ca 0x2344471822d046a 0x227c61f8e2f00c6 0x6f60898730824f) (w 0xb1463a8347195a 0x227c61f8e2f024e 0x66c5238a48824f 0x18c468807f0126)) (q (w 0xd541b98a3c8533 0x23400386d3061e 0x1a9433d88c30336 0x299439781490282) (w 0x2f9418f846b1226 0x96413b827110ce 0x227463a822d0586 0x1cc414c804b105a))))) (q (q (q (q (w 0xea463c811b0226 0x43403188d101c6 0x30fc71781190ffa 0x49c47b80ef113e) (w 0x12162218484857b 0xc74369c3351889 0x441c38e2e924f 0xd0c0938011124e)) (q (w 0xd1c11a889f187e 0xc4c3934127857a 0x49c10686f70686 0x38bc15e8347046a) (w 0x363a093c89f187e 0x38bc4998ce7130e 0xd1c5c982350576 0x8dc4df8cf0857b))) (q (q (w 0x43c08a8e2f0e62 0xaf609382bd0232 0x163a0dec11b0379 0xdc46d8387998a) (w 0x38bc11b83411712 0x2d7a0dec89f037a 0x24c0cd8a470d36 0x158c13d89ab00fe)) (q (w 0x70c7178237165a 0x18c46880e30ffa 0x158c75b47278012 0x8dc14c89ab04f6) (w 0x234407187fd0386 0x3bc0de872700c6 0x3040914299857a 0x164c10a866f0d02)))) (q (q (q (w 0xca41a6808d0522 0x66c50485ef0be2 0x1a3c4e783af0762 0x1cbc39486ef0d4a) (w 0x11ac0e18a651226 0xb24416889d11c2 0x234407187fd024e 0x4343dd804b00c6)) (q (w 0xaf407781bd0e4e 0xd72060c29911da 0xbcc3cc8a47010e 0x70c09380c111ee) (w 0x234407182bd0ffa 0x14ec0c740c180c6 0x2d244d988fb00ea 0x38c44f88e3075e))) (q (q (w 0x253443f412390ce 0x223c10081230dda 0xccc39885a309c2 0x33fc4af8cdd0662) (w 0x238c17982e717ca 0x70c16483a9113e 0x234407182bd0ffa 0x8d4116834300c6)) (q (w 0x2e4c7178127068e 0x1b4c1a341238182 0x48c06083431726 0xc743238a1c837b) (w 0xd1c0de83430022 0xa660608b930246 0x26cc0c284e10401 0x83437b80df01aa)))))) (q (q (q (q (q (w 0x11d46f383af0532 0xb9414e829f0f32 0x48c47b81bd17ca 0xd0c11682351c5e) (w 0x70c06083471726 0x49c16482bd0ffa 0xea403188d1113e 0x31e44db40c181c6)) (q (w 0x3bc08c810d0ffa 0x38c1d4806311a2 0x48e60f819a81ab 0x223a093cc6d1b6d) (w 0x4408e41bd8bba 0x4143dd42998012 0x23440e181d50ffa 0x36aa15ec0e300c6))) (q (q (w 0xebc194834d0522 0xcce37789710762 0xd760318c0d11a1 0x2ab2199c33314b5) (w 0x23443ed89b315e2 0x2a229dc0e300c6 0x27ac1eb803f00d6 0x352a01fc84308ea)) (q (w 0x12ec0c581850676 0x1e640ed806d00d7 0x14ec0b98155007e 0xccc14482150d06) (w 0xebc194834d06d6 0x1bbc34389cf0762 0x7fc1ae872f0e52 0x38c468882d11c2)))) (q (q (q (w 0x271415e80c1109a 0x454398804b0f76 0x4140318119021e 0x28bc5f2403f8ffa) (w 0x61c47d83370722 0x2a5c26f850914ba 0x76c036806b06d6 0x38bc07188d102aa)) (q (w 0x23ea035c09100c6 0x14ec57884df15b2 0xaf407188d10fb6 0x8cc18140a980c6) (w 0x105c09e858d0542 0x12d427889cd0836 0xea4054806b1b6e 0x1cc415e80c101c6))) (q (q (w 0x414031810f022a 0x38bc01f88f70b32 0x3a2035c7fd0232 0x2a4c2b185d30bae) (w 0x313c2fd87990902 0x166403582c905aa 0x464717803f11ee 0x2134071889f0ffa)) (q (w 0x35ec2a7403f8182 0x18c46885fb08be 0xaf407780c1109a 0x113c0c7406b807e) (w 0x13c41f7812d08a6 0x16341128d8a8153 0x316c55080a9082e 0x18c419d8af10fb6))))) (q (q (q (q (w 0x26e46db88fb0672 0xb2417c82ff17ca 0x227c471859900d6 0x2134071806311a2) (w 0x38bc15e80ef0182 0x370401f406b807e 0x30442680ef057a 0x1ac47b806311a2)) (q (w 0x304047884c80d7 0xcb45aa40a9807e 0x142c5294125824a 0x142c28b8a52827b) (w 0x66c34d87230a96 0x234401f80ef0152 0x48a0c2c2bd00c6 0x2d5410a89430512))) (q (q (w 0xeb20c7c34b069a 0x23840c780d5024a 0x30442680e3105a 0x1a34035810d0f76) (w 0x66c34d86e70d3e 0xfc15e80ef0152 0x152c21f8185162a 0x234444e88e10a9e)) (q (w 0x66c34d872300c6 0xfc15e80ef0152 0x18c43f88d08153 0x2140cd869b0e46) (w 0x30442680a90f32 0xfe01f82bd01de 0x144011824113bd 0x66415a82b3018a)))) (q (q (q (w 0xca435289710336 0xec41d7808f0153 0x38c416889d11c2 0x1cbc37780c1109a) (w 0x35603188d10a9e 0xcb4094840f0081 0x1a2c07d834b075a 0x1994003867f1696)) (q (w 0x314261802500a6 0x321c04b84590332 0x35416a82cf011e 0x1bbc352868f1332) (w 0x23842a7872f0e46 0x18c468882d113a 0x106060884d01c6 0x38c1b6837b1575))) (q (q (w 0x152c4cd845c81ab 0xe041158da50afe 0x14409a8053056e 0x25c40478db50cde) (w 0x19cc3528c87018a 0x16646c740fb8d66 0xda418b86530bf6 0xadc12c835310ce)) (q (w 0x7407c80231166 0x3545aa8b4b01f6 0x227447083ad06d6 0x23c22f803f105a) (w 0x18c468804108ca 0x38c16582cf0592 0x1a9464389710266 0x2c7a06ac0c1109a)))))))) (q (q (q (q (q (w 0x1a9c36b834f01e6 0x20b444e88e116aa 0x213416582cf007e 0x3e607180c50182) (w 0xd2c3dd8a411a71 0x1a9464380d501f2 0x23c22f80e312e2 0xb2402080c1109a)) (q (w 0x1eec03d84d481ab 0x238c18f834b17ca 0xfc1a340f981c6 0x1f6c03b8d1481f7) (w 0x19cc6da851910ce 0xc405b80f91696 0x3ec11e802b003a 0x20b444e88e111c6))) (q (q (w 0xb2c167806311a2 0x38bc07180c1109a 0x762d282c91482 0xc405b8079111d) (w 0x227c471823d0056 0x1f6c07d8e2f0182 0x169400e83ad02ea 0x17ec1648a4101c6)) (q (w 0x354397854b0592 0x1042328a4708be 0x62a00ec06311a2 0x2f9403882a7054a) (w 0xb245208e2f0b4a 0x1f6c18f89e10bf6 0x23846d28bdb0ce6 0xb2c167882d113a)))) (q (q (q (w 0x142407180c1109a 0xb2403188d10a96 0x23ec0de85f88057 0x25345208e2f0056) (w 0x238c099801d0dda 0x1194523845f113e 0xb2403188d10082 0x227c47181bc803b)) (q (w 0x19cc559832a8057 0x170c01588fb1b4a 0x2344416889d11c2 0xb3c2fc80e300c6) (w 0x38c060884d0596 0x38bc03188d10a96 0x1b9c39182c91482 0x66434e869b12ee))) (q (q (w 0x2134047845f003a 0x234402084650182 0x142c562401d80c6 0x18c46886730df6) (w 0x38c1d883af0652 0xae470889d105a 0x238c1a684e70f75 0x2ae2018c0e3113e)) (q (w 0xebc018802b06de 0x542015c0e30762 0x1a4c37d85190a16 0x8c02880070ce2) (w 0xad4159892b018a 0x1a6c4888c870332 0x1774479802b0dce 0x20b444e88e10ba6))))) (q (q (q (q (w 0x2134047806311a2 0x14433840078182 0xad415980c50046 0x1a6c4888c870332) (w 0x2d241ca4023811e 0x143446180230dce 0x238400388fb1b4a 0x2134071882d113a)) (q (w 0x10423084650182 0x1e00e806311a2 0x23442868b491461 0x2702015c0e300c6) (w 0x17e41a18dc30626 0x23ea018c6630c8e 0xebc1b580310056 0x142401f80e311c6))) (q (q (w 0x1bec6d2813c8057 0x1c01586e70046 0x117c416889d11c2 0x1194060884d148e) (w 0x18c468804108c2 0x2a41d84007803a 0x152c26f872f0dde 0x2384047801d000e)) (q (w 0x18c468882d113a 0x1e060884d01c6 0x26e42b18a8f17c9 0x2a842cc85d30bbe) (w 0x1e00387fc803b 0xae119859d0089 0xc655082a11481 0x1f6a020c00b1b39)))) (q (q (w 0x37c40ac894d17b6 0x6b44fe81330952 0xdcc5d08b3b068e 0x38c03188d110ce) (w 0x1c717804109a6 0xd1a022c0c1007e 0x6b40d5805187da 0x1c6003803f195a)) (q (w 0x11403884071745 0x38bc26e803f0082 0x3043238ba0808b 0x19142544071807e) (w 0xfc038834713fa 0x11447d8e2f09a6 0x11601f8e2f0082 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282281160255049905683988545575),(2,3874275668825586860071),(3,1090003611578941472),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,9335142504913511776370),(15,117660630597718),(16,1425454),(17,1022662087549966119252370128927),(21,8892371071810292359313),(24,132506654998701),(29,82209907429036953385967623),(30,14362927255),(31,16241582194),(32,126458266828947),(33,109412398870107955571154991),(34,1090003616410779680),(35,138551417905199),(38,145656971797817563039802907948494673379345),(39,747805852612901954708832616486),(40,599227965676735789898273046674),(49,16242188402),(52,69290471925446561645673534496610443293),(53,1089988767702458482),(62,133605495619799),(64,878307482668359705),(65,8892168412026620747834),(75,1504246260704862239),(84,589385676195802809921743210661550512922638),(85,1012672734756945604285812719641),(88,12952805423),(93,62871116281940435107168392),(94,133053390643369),(96,16241778802),(101,435805674616520401644369838214),(102,37782879880570133010571293),(103,526983834202955827),(104,544757696257681158551681302668),(105,8965991406122153779338),(107,954879131560116373),(113,16241279040),(114,127008761061545),(115,703177750965524787600633831443),(116,9298244508216179687596),(118,1013416029702004872),(128,8892389116999087431874),(131,37782879758955350080094225),(133,940939013525403965817992208413),(136,3579082722150455705617),(143,1008889889078911009),(145,14508844018487257410486286),(147,132506654777510),(152,127558852591791),(165,5111746641950376894593562957013039),(166,118208171581585),(167,8265123235304366096417),(173,7896048723000072126550),(189,11843593371688433352735),(191,3579082699059637731345),(192,91280983642259673844105254),(193,132505983885488),(201,4169432588352093552672),(202,1089999768187879590),(206,17833426938436931731824662),(217,711654513233231905),(228,8855139800492855271457),(233,856727051368718126064448798779),(246,4612167953619255418909),(247,1139544312495521969),(251,14508844018487257410519054),(252,86445317270822096967524369),(255,1089933789570146351),(258,166029410197518),(259,11677196303),(260,2312459644815663473041492838440974),(261,194621209362531),(262,873790146729820294),(263,64986920942723869862838410),(264,873796743799586950),(265,124804368777350),(267,873797843311214726),(270,128658297241706),(273,107214464712872),(276,1324083581899038726),(277,1324114368224616454),(279,1040455223343440041),(284,1040455770549117063),(286,1035923583082487942),(287,37783101309053563839152154),(291,15503401095),(294,126455515504777),(298,128103306305670),(299,963872585375948886),(302,2170465435547780508135207559380998),(307,17780452848009533727295386665674227718),(308,8892393620597372199057),(309,8855491084563197567006),(310,10994736881380184383498),(316,1058448728514674830),(318,6862972516324592582815),(319,1053944579064430763),(320,1053937981860438154),(321,1053944578930204810),(327,126455784022190),(332,963857191877664907),(342,1059696320886729280101571313679),(344,8855491120847081283680),(360,240188176272882659873069162527),(367,1292615560454430746),(368,2271877479334687806636249575604240),(387,1080969475564880016),(388,1058442130840731787),(391,1378164161628233746),(398,1089973376486105234),(401,34156102444244243623182365),(403,7932883666001871388806),(407,981871590654828571),(414,118209446469678),(432,851283145722814630),(435,842269348727054478),(442,32340979549720044529565713),(451,1089998116705624230),(459,106114617548957),(463,76473561164692741804105885),(465,1135012671898730652),(466,106114617516192),(469,898782251622495135889449558077),(474,1067478468093370536),(477,1139516820207960209),(492,596756919013758955509357436960),(493,190771777732688),(494,4746638500612454566952378854408239),(496,864778000343957537),(498,131955691233424),(499,9298244509318174744777),(501,1080983763846643793),(502,599227965676762812595817373842),(507,14429708321),(509,153824579533666825044501856720575338373145),(511,2069018727022511956627962493747206),(512,1630359),(514,2497946189136667521361230616804807254927999007),(516,11621863147636018077725),(521,16309354677),(522,8560329705974331482306),(527,1080969473349263407),(530,13356005721448725102683),(533,2974049),(534,86446239585456102966550550),(535,12175328519691929477130),(538,119860459298954),(539,70730278001252019729522835),(540,128657491845258),(541,15503376430),(544,86447051553017398090276976),(569,1585329197751541792),(572,23021193379204709079741283588226085781375571558539),(574,8892357587952331268290),(575,8412728724089973784721),(578,1080987069898645704),(581,131956429430928),(582,8892141388778314014750),(585,1135039612953878729),(588,235851754373152),(589,12470512451469814947858),(593,8966153565944704819334),(594,8043618171433854951451),(595,1089988771796639890),(597,72846193360510444545245341),(598,708169410360627974135089586208),(604,4169401050507298209823),(605,465519862336850895076083253388),(609,10551929462364255281166),(611,309519165813032273038830600224),(616,72846193360509896198996128),(619,29319845736432572427624479),(623,3579082717203525926944),(626,8412728714190879137937),(627,125358017364121),(629,125359426732226),(631,13577366650333239771233),(634,106115422879917),(636,12765561280206010277919),(640,1094501165839032494),(641,9298212957725321977899),(654,37782879876034095910985742),(657,8412728729038447247554),(658,34155991687194967395319822),(660,8892285521011236274349),(661,8412710713539151020189),(662,3481963),(663,126458199769116),(664,9335079445721964413122),(665,1085495616254394545),(666,3481903),(667,8412728721889943617693),(668,8043645190835213647905),(670,2744641),(671,27808651491859996669722653),(672,1008911880251736097),(673,8855306453474908422288),(674,9298172442926029996188),(676,1008911879848984609),(680,8855301932278463569979),(685,309519165923789306921090285597),(687,237499880882190),(688,16242229475),(689,16242262243),(690,282282671486287045049010356255),(694,124806650757288),(695,7707909931336695836263705259753531),(697,16980517057),(708,3579078222949680152605),(714,9335016373882610393174),(715,13355892871),(717,9298244509318174605513),(724,1080992019110232232),(739,1085495614979235974),(740,37783101309053562094067729),(741,4169450602747650113553),(742,309519165923766780676683456544),(743,13429788191944845393964),(744,528181378281776867204016186337521666637856),(753,1135039063399415980),(754,304924906046598412903152962284270470168716),(755,968361891486384273),(761,1135013221654552753),(782,1099011914909565106),(786,1675403390463148084),(793,133056410632361),(797,224308023312470),(816,9335133471322622247056),(818,14351864145614343323654),(819,48060594291948071934803992),(820,14499438098204019736582),(821,100954161428872561898864654),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,9039985566143269421200),(827,1445717610041507888),(828,1292559484488826894),(829,3547451),(830,8265127720761850642528),(834,3481873),(835,3547409),(836,123616834470152191827386402),(840,864776900026572833),(843,3416349),(844,3547421),(845,3383583),(849,963869287847886934),(850,3547423),(851,14499591230488700059682),(852,14647165183078376472610),(853,14794739135668052885538),(854,215511930290262),(855,222109000056918),(856,788217906391629963),(857,3186983),(860,3350823),(861,3186987),(862,3219755),(864,34458075464564892649193490),(865,19647258394225192691089440),(867,34154552733070276633559054),(869,10403102867),(870,1504255606821888014),(871,34458075442046894512341010),(872,3219763),(874,526983834202693650),(876,3383611),(877,1950091627960090666),(880,986376289995858059),(881,2398346971400487747601),(882,80273610948675),(887,3547457),(888,3219811),(889,37782879880570133010530333),(890,14647165200672710262850),(891,14429937811),(892,122408351372412926619615298),(893,15052993570294320398402),(894,6368958896100940945220405467365416),(895,87421711687819),(896,58034269170230913495998497),(898,3023183),(900,3481935),(901,3514703),(903,35365286491252109554901010),(904,9298240005718076661856),(906,3449175),(907,3383643),(908,32342160285446053338234894),(910,3514715),(912,1035908187906162790),(917,34156139337732941200875552),(918,1558330689396105298),(920,1089951383434608754),(921,3383655),(922,1008893187613794337),(923,1360122824748253201),(925,37783101309053563100954672),(926,3416427),(927,32342381650910976496189482),(931,1080944184179867760),(933,702641815480746012),(935,91282828645459510921412656),(936,1040438177221918855),(937,1053922586415644778),(938,15975290227836303171606),(941,584376614251204040031361687691),(942,15705358563),(943,26296350451642499535708185),(944,53328394534929),(945,32342160285472444234817567),(946,11585118278274758623261),(947,111526764432600378628030481),(948,1418702609883955260),(950,1288065229636452369),(951,8265123232005697019962),(952,4169428057811411148814),(954,3383659),(958,1026919683100868776),(968,747772004608661836083826647082),(976,8670992149968147800215),(977,289712427268365146958739079202),(985,279805883901501172902057467921),(992,8523422689434434756783),(993,202866405539872),(1001,1040438177221984394),(1008,1558304301049856026),(1009,508966138500882464),(1024,127558852591751),(1025,94904624852840169098043423),(1027,837749804301860922),(1029,864771402066083904),(1032,11806208973589243494429),(1033,133055538421906),(1035,14315123807345938333762),(1037,1053962170175938590),(1039,1008886590141939808),(1041,554655172496268449266531500182),(1043,32342160285460896812359702),(1045,27808651491857247890653213),(1047,34156139261156903793066016),(1048,8929309626191293317293),(1049,87971601719431),(1050,14429716639),(1053,106662426919046),(1054,1589853135860883482),(1055,16376455337),(1056,4169432588351288246304),(1058,87971601793171),(1059,8486340029207381065789),(1060,10551929440923711381518),(1061,34156102300112013117218848),(1063,14206428078128464511811598),(1095,125358755643586),(1108,14508844000472858901004305),(1110,5801338663746843266007961497813024),(1124,1008905284121591904),(1133,96218677174407),(1139,720663362091032723),(1150,8264925050529462878257),(1151,864786795631353905),(1152,1504264404458881094),(1153,2629919),(1154,2974017),(1155,1292568831210160160),(1156,10551947470165694996502),(1157,1292568830941724704),(1158,8264979067335235330075),(1159,1094503917638443206),(1160,3383599),(1161,1585320400517603359),(1162,8486371567602402451558),(1163,138554707345558),(1164,103915594293390),(1165,569518310358317671408424722446),(1166,11806425149669892284448),(1167,8855419025868775497821),(1168,2482463),(1169,96768431890447),(1170,27505460743210812423012383),(1172,10551947470165694996494),(1173,11142315338119512449038),(1174,13614161041142954975246),(1175,4624946526731039330177480918401192),(1176,1013406134097330321),(1177,118208171557006),(1178,132506722082992),(1179,109962371203209),(1180,139103254167648),(1181,2170378777931900061016850704842769),(1183,127558852821167),(1184,8338793074024669249582),(1185,19647258394216945615552526),(1186,3121505),(1187,4169450593403546238990),(1188,87971601793177),(1189,963850593868234838),(1190,3514721),(1191,2892097),(1192,1445708812874547232),(1193,132504104542368),(1194,2951812344557387202574),(1195,3874280170224311721998),(1196,1292586425543950368),(1197,8301899612819110232092),(1198,4746623645332425715597820526059534),(1199,14429888659),(1200,3416379),(1201,2580767),(1202,73148904453262622925897896),(1203,1134987379708313724),(1204,716158662683549838),(1205,9298028310144358809756),(1206,1414228693312036890),(1207,10738720915),(1208,3547439),(1209,68915892971990466314748043),(1210,127005539819670),(1211,3416445),(1212,3514655),(1213,1932159145617358880),(1214,8523422688884410425519),(1215,842261101920067731),(1216,869282149525782664),(1217,2892079),(1218,1585335794821455904),(1219,986406526565703814),(1220,842260551895662682),(1221,132506655146182),(1222,788217356300238987),(1223,842269348257251467),(1224,14430003350),(1225,133055269830720),(1226,132504104698031),(1227,19647258394225192422604814),(1228,3383631),(1230,436893149017931790),(1231,3416411),(1232,1135035207524417638),(1233,2744607),(1234,2951794321361710825489),(1235,96768164479022),(1236,7932901688646181142558),(1237,127005338452110),(1238,12685058214),(1239,1134992872366907451),(1240,8486340029205837258813),(1241,8929061886975671803965),(1242,15503745190),(1244,16980443317),(1245,842269899086766219),(1246,14508844000472858901004302),(1247,1058442130840871051),(1248,134702658117778),(1249,106114617516174),(1251,8486340030308973068315),(1252,229),(1254,16174882992),(1255,3481969),(1256,1135030266030686301),(1258,94905289007684416478355482),(1259,3023211),(1260,827014676889547573699134709774),(1261,1080992019110232231),(1262,1135037413930401964),(1265,11142315338119445266446),(1266,19647258394225192691040270),(1267,133057081778345),(1268,623980117333627604528285425809),(1269,31738066224962816010682402),(1270,9298244486775166017692),(1271,29319661219447289413885966),(1273,1080959577744744497),(1274,1080943079768596527),(1275,14020088508102268911676),(1276,13577366650333239574576),(1277,7084252354570109820987),(1278,118211594215559),(1279,125359158337730),(1280,8855301946026721869968),(1281,1026944424528675010),(1282,1013430876397363357),(1283,86445058993852977741291542),(1284,1288047087694561297),(1285,10066747431),(1286,1085484071449370769),(1287,7084387452663326171179),(1289,720663361889640587),(1290,9298249016216269521063),(1291,133055269552158),(1292,123709823721632),(1293,1950091627960090650),(1294,9298249016216269512871),(1295,1013397337668722827),(1296,14362927238),(1297,13577312604388663763017),(1298,1013412731167121555),(1299,8117553796212875042955),(1300,61146779970955291979548794257175543842),(1301,157786428899360),(1302,10551929440923711389721),(1303,139103724585129),(1305,10551947470166701637663),(1306,1292566082363932698),(1307,1089990971020664967),(1308,11806479192865420607517),(1311,13356005721448725102666),(1312,132506654998704),(1313,106115489833113),(1314,8892375595202806939821),(1315,1089950282312065105),(1317,3579028655864109285390),(1318,1228839),(1319,10551803340134145040406),(1320,106114684543121),(1323,3579082731498653351962),(1324,716156463458951214),(1327,1585329197751697440),(1328,5866771764703841624203),(1329,436893149286678560),(1330,3579028655864109285398),(1332,132506655146153),(1333,138554908754100),(1334,1035925232752582790),(1335,2951812335760220307470),(1336,1085494518957654216),(1337,594281947880267333963476230187),(1338,596756919013758955509357445152),(1339,8633913992795529773222),(1340,3579060207449847095310),(1341,2730433392477196206094),(1342,138554707345588),(1343,133057014841456),(1344,87971601784974),(1345,12081004712),(1346,13356023943),(1347,1630343),(1348,126455783997608),(1349,1562802403186180128),(1350,1728659),(1351,15503999145),(1352,1657386792259428400),(1354,76171219020334487710703824),(1355,132506654843053),(1356,12765561280205473407007),(1357,1089997563459879046),(1358,436899746356125713),(1359,4612203982417885093917),(1360,132506990731472),(1361,1288047087694594065),(1363,14020088509750529499165),(1364,1044962122311319746),(1366,133053457334386),(1367,9298244509318241714380),(1368,1292583126337929242),(1369,123617277192009961460531234),(1370,4612172457219889520669),(1371,73148535446324103848779949),(1374,12765561280206010277917),(1375,8117288055794293702795),(1376,1932106369059225632),(1377,12765709907790410276893),(1379,15503376519),(1380,123708816728209),(1381,282280554205720108030715330578),(1382,133055269535772),(1383,116009685147786),(1384,1950076232918024206),(1385,1657386792527601681),(1386,2951812335760220307473),(1387,981886983818403975),(1390,4169297444074959347729),(1391,309512515282083774287235506190),(1392,11946680467),(1393,16308756627),(1394,1228851),(1395,1040438177289199754),(1396,13023964301730452537376),(1397,4612208486017445355549),(1398,37782510941170765608124448),(1399,237501021814816),(1401,19647258430245742634549270),(1402,4169450606598088638534),(1403,648596970684858415),(1406,9298140883638609731611),(1407,8855306445777454497936),(1408,15503450247),(1409,13577366650333239771216),(1410,14020088509201847386163),(1411,12765709898993713274909),(1412,16242229473),(1413,544757697290793403921059741836),(1414,118211594018951),(1415,1040438174134181905),(1416,7383693401798483610300883088785451),(1417,3579078213603831447581),(1419,309514329630138468605683433504),(1420,127558852821031),(1421,235851754471504),(1422,96722588838692842268753952),(1424,132506990485680),(1425,132502896582795),(1426,132504104468625),(1427,132504104444049),(1428,4612208489316651335712),(1429,34458075581661781965504552),(1430,1040455773099180166),(1431,1288112509710237727),(1432,309514329630138465305336471574),(1433,8892357587952868016288),(1434,16308986022),(1435,68915893012529460567990439),(1436,1558304301117038618),(1437,73148498426724169733521551),(1438,309519165923712737481087778833),(1439,37782916796570231252451357),(1440,123615100291544634567647238),(1441,11806479192865420779552),(1442,11806479192865622130720),(1443,114859759342597481028821024),(1444,11806479192865622065184),(1445,117269494144196338226946082),(1447,122407096840658888262115334),(1448,8412728729037172129949),(1449,11806208973589042167833),(1450,122105197422654854925770786),(1452,1085463728873414798),(1453,309514329630138468605683425297),(1454,1085463729074946190),(1456,8855148809893817745441),(1457,8633913992245169733770),(1458,1085463728604979342),(1459,1085496716772638891),(1460,1013397337870123150),(1462,183632065511438),(1463,1630361895557619754),(1464,3579082731498653696032),(1465,436893149286367246),(1466,106114214789265),(1467,106115020095645),(1470,10551947455322220896270),(1471,10551803339584254976022),(1472,1360178899908419598),(1473,1657454962584191024),(1474,1008921229120831632),(1475,19647258443765338347929626),(1476,873796744135131270),(1477,8633913992245169840270),(1478,1035946125889290383),(1479,1035946125889290374),(1480,1035948325248065670),(1481,15503581334),(1482,4624869764775942602002249773301894),(1484,1008926719497068587),(1486,138554706895017),(1487,1085473625753428145),(1488,73148498426724169733521542),(1489,968382784086392978),(1491,1035947767103152199),(1492,8855274904080005603375),(1493,132504104689837),(1494,1360113478899384337),(1495,12322934004626560786446),(1496,127008760782983),(1497,96718677547955175890878481),(1498,87421308977238),(1499,15975150616248928559146),(1500,106663769268362),(1501,132506655146150),(1502,8486484144393913065499),(1503,15503589551),(1505,14020088509751939129404),(1506,126458200064064),(1507,131956832125040),(1508,86871082655759),(1509,15503589422),(1510,1657386792259026961),(1511,1008885488952279121),(1513,1008911880251637793),(1514,16309313702),(1515,126458199785502),(1516,8855274911783164182555),(1517,1585335794820972573),(1518,1504264404458881038),(1519,123159664451680),(1520,864777994169081871),(1522,1089970077414260850),(1523,8412584591307564245127),(1524,564559297937638673671957897362),(1525,579413066993516285054074077322),(1526,837768498281513018),(1527,788217906391597191),(1528,8412526042313250930856),(1529,8634085138376321482785),(1530,37783101309053013345042446),(1531,864790096045736000),(1532,7084337941660231131200),(1533,9298244509318241452204),(1535,7084391984856363483200),(1536,1094503917638443174),(1537,87421443252359),(1539,6862977020473640075402),(1540,52594139911488624389079174),(1542,193521630584864),(1543,64987511188980886959939722),(1544,123159598211216),(1545,72846340947976033335263408),(1546,623994928445985477490598428826),(1547,133606166782127),(1548,32340979549720044529565727),(1549,1504261105521393734),(1550,1504261105521393678),(1554,968370137823658119),(1555,968361340858089606),(1556,118209446797447),(1558,968361340858146959),(1559,4462655056206179551408873255616652),(1560,16309215379),(1561,1135040163179454644),(1563,1625855543258439686),(1564,106115422920864),(1565,7195099482442733838508),(1566,1044962120163614886),(1567,127006613569711),(1568,8892141388779454971934),(1569,1062978720112394410),(1570,134156526600359),(1571,11585118260681968443421),(1572,139101174456496),(1574,1040438179503923369),(1575,132506990731440),(1576,1139543208419901470),(1577,117658348216350),(1578,126454441336862),(1580,139102583504926),(1581,8892357580805304238225),(1582,131951059804241),(1583,1058442681200550027),(1584,9298140884736309698590),(1587,134704335896755),(1589,1135035757280059467),(1591,675620217716523094),(1593,139101174358189),(1594,96768768655499),(1595,133053390684326),(1596,864778000075071521),(1598,129203220398110),(1599,133053592010918),(1601,1135039612953428137),(1603,1288055334098952214),(1604,16308986006),(1605,1085496714558021774),(1606,11745280135),(1607,126456320155706),(1608,126458200014906),(1609,716158662750658705),(1610,842260551761551505),(1611,139101174407344),(1612,1134986279256858705),(1613,72846414644858892733243558),(1614,133601266712606),(1615,119860794843274),(1616,12685058198),(1617,72541415948638605697663088),(1618,1035946120788467735),(1619,8929260061856380600488),(1620,9298249016216269521064),(1621,16175112368),(1622,1171591),(1623,37783101309056312685330464),(1624,87971601817747),(1625,134156526149799),(1626,133601804148883),(1627,73449327879534231757643840),(1628,13356005721448725102634),(1629,564558994783788007437322297478),(1630,134156526149782),(1631,7084265882967285121088),(1632,7084252339176946802713),(1633,7158129430351393734795),(1634,16242204843),(1635,1008923971188162631),(1636,7121168378859754864656),(1638,720663362090942603),(1639,788217906391654539),(1640,1089999768255258822),(1643,515043509754858295831762706571),(1644,873794545648812170),(1645,15570804917),(1646,15570739350),(1647,128658095644851),(1648,39881403933215597133804905268503511180),(1649,13577312604388730609711),(1650,6899798441129537486876),(1651,10671579283),(1652,15705333939),(1653,37783101309056309732311057),(1655,133055941099616),(1657,9298244509318241714317),(1658,9298023757610624966720),(1659,1058442681200779430),(1660,14429864089),(1663,1026923531391565992),(1664,1026919682631073959),(1665,8412526040113757872262),(1666,106115422871725),(1668,106115489980585),(1669,1012654900665982928595003260938),(1670,15680295474736128458800),(1671,842272647530389658),(1672,8412584595155989176465),(1673,16308985991),(1674,1026923530921762951),(1676,1013396787711590534),(1677,8892366577557721956520),(1679,842272647530389643),(1680,103366643761299),(1681,1035937327380496551),(1682,14429864083),(1683,15503605935),(1684,1040456870798917782),(1685,117658348314654),(1686,1135040163179036841),(1688,86869069873182),(1689,138554707337385),(1690,127008022847647),(1694,1026919682631098536),(1696,126458467868762),(1698,1135041811104358579),(1699,981870484633411611),(1700,86446239585456102966550542),(1702,126456320385082),(1703,1008926170479853643),(1704,11142545068429752524842),(1705,128658296430698),(1706,133056612319338),(1707,96218407903275),(1708,16242229335),(1709,1008927826593251472),(1710,9298249016216269570228),(1711,8043645193034236928064),(1712,711654509138894875),(1714,7896044219949998620695),(1715,8486367051903113371681),(1716,1008893188151312417),(1717,225322920576877649162462814222),(1718,104580717454782197068726298),(1719,1035926881885814886),(1720,139101174407328),(1721,133602676670632),(1723,968370137823658123),(1724,264946673646399610962649014289),(1726,1085463728873414795),(1727,1504242962169978911),(1729,1008893184392421391),(1730,11806425149670160719904),(1731,1008889338719428704),(1732,197919140020263),(1733,1771099121151472033814),(1734,554644893711716201782629892118),(1735,73148498570861897797746822),(1736,109412398870107956040917039),(1737,1013431422461591580),(1738,8486213926217247629345),(1739,1085463728873529489),(1740,86441553675605619815735313),(1741,4169401027416480202766),(1742,1035946121862733958),(1743,529886699713699103678827380822),(1745,309519165923789298674753200160),(1746,123315045737123898500644930),(1747,15680295474736128655457),(1748,102266662338675),(1749,50180425894263872336332128754988285986),(1750,10551929449170115747865),(1751,1085494518957654210),(1752,788217906391629969),(1753,132502896591017),(1754,117570471193471488694116358),(1755,16376537319),(1756,7896044218846057586715),(1757,76171219020335037667475627),(1758,96218610016398),(1759,963817603619627039),(1760,4169401035662884593686),(1761,8892357563211104788625),(1764,69293027771475730904177011535785713690),(1765,1085492869623062722),(1766,7896075762190894997590),(1768,1089950282311655439),(1769,1418650926796947470),(1770,9298140900131283918875),(1771,2398346971401226027025),(1772,1085473625216540847),(1774,12765583798204147130397),(1775,1139543212648358064),(1777,8117526762517664342156),(1780,127008761045097),(1781,9039990091184245964973),(1782,12987070839973862924320),(1783,133057014005847),(1784,1927623107913670682),(1785,14020088509750865256508),(1786,1360184397399375886),(1787,1085491220019667089),(1788,38884381549102805915778324874065657998),(1789,1080969470195408960),(1790,8966176092743229816966),(1791,87421711761561),(1792,131957033582760),(1793,864770297587687439),(1794,11585037196439035723823),(1796,133056343293982),(1797,37783101309038718284464145),(1798,1139542662556590248),(1799,4612194984013112664081),(1800,1360169554059583502),(1801,126458870521952),(1802,702645114417717281),(1803,9298140877039728304144),(1804,8855419025868774957083),(1805,29319845736439718850330655),(1806,37782510941170765541007377),(1809,15571148995),(1810,76171255940843680386367656),(1811,37782510941182860168790047),(1812,8855121781696299016225),(1813,126456924520550),(1815,16242229462),(1817,41875144472763757057525538908229812372),(1818,133606837903541),(1820,8855279415932480438384),(1822,1139543212379734221),(1824,1026919682966642856),(1825,10551803340134145040398),(1826,1080980472493310064),(1827,131956831314032),(1828,1013412731167056011),(1829,8782877617357913024862267493269518),(1830,8855491099955487432747),(1831,708177872841491411418101317646),(1832,127005002678318),(1833,13023883234188380749871),(1834,1080963428250927248),(1835,837756396002205711),(1836,133057014972528),(1837,32342123342433154566053902),(1839,129206978854942),(1840,708172432674942803185632542751),(1841,126458871332960),(1842,869297544030847121),(1843,623994323983066653078063677499),(1845,864774697848676383),(1846,711652310518341665),(1850,157787502682144),(1853,1562831538096660506),(1854,1562782060006031383),(1856,126456723038272),(1857,7895891089862395871265),(1858,810742502202146832),(1860,9298239962829606887517),(1866,1139544312495521959),(1869,126458468679770),(1870,138553901891708),(1871,133053592060070),(1872,133603548545088),(1874,1035934029785219246),(1876,98968060395688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc4618dd11cb5 0x190c322845f18b6 0x213444f88e3003a 0x119424c401d8182) (w 0xf645a486f90dda 0x24d4164801d11f6 0x166444784d30d5e 0x2274470889f11c6)) (q (w 0x15d4071806311a2 0x7643384bd008a 0x1c60ab81db034d 0x23441bf851f14e9) (w 0x35602280e300c6 0x23cc461850d0099 0x1c43cc86510ca6 0x191c47d80d50fb6))) (q (q (w 0x20b444e801d06a2 0x64401f806311a2 0x1d3c1a3401d800e 0x291c2a7872f12e2) (w 0x11401f806311a2 0x304426879905aa 0x175c627404d81c6 0x16341198be505f2)) (q (w 0x227c6d78a210ac6 0x3374580804d0b32 0x1c022801d0b32 0x2d242e74007807e) (w 0x1714556401d84c6 0x21340ff8351009e 0x744338a4d0182 0x19cc1eb86bb0e92)))) (q (q (q (w 0xa446d58a290cda 0xebc2f783290492 0x1bbc4b889cf0762 0x21042a7872f0e52) (w 0x18c468882d11c2 0x23dc0ff803f01c6 0x116060884d000e 0x112026c24913d5)) (q (w 0x23dc03188d108d6 0xeba022c575000e 0x13e37783b10152 0x2bba054c9711c21) (w 0x23843fe808f009e 0x7fc071882d113a 0x23dc468846b109a 0x35603180c1000e))) (q (q (w 0xd1c0ed83ed1365 0x1fc6e889330356 0x1cbc37780a9075e 0x11ac06a80410a9e) (w 0x23dc0ff80451c5e 0x38c03188d1000e 0x1e01f80c1109a 0x37fc0a98c030e61)) (q (w 0x1eec3ed879914c2 0x7540e781d70ffa 0x38c01f80070386 0x2d72003c06311a2) (w 0x44661403f8136 0x18e2118048808b 0x69a060c46b1339 0x143427b40d583c6))))) (q (q (q (q (w 0x3e64d18bae81c7 0x202a07dc70508b5 0x14544ad41258236 0x163a094c50d10e6) (w 0xd9c0d64135846e 0x58c6898050827b 0x369c3944051822e 0x18fc2c881518a96)) (q (w 0x616215842482eb 0x2e520c7c2b50041 0x322c0dec013001a 0x8562cc8e2283ff) (w 0x926148828d06b1 0x155a144cb9311d5 0x36b2148c1e908fe 0x6400d42a18376))) (q (q (w 0x268c22e42a7802a 0xe7c3168a0c8567 0x2ac449442bd8bbe 0x281c42c43038292) (w 0x43455b432b885a 0x13040cb432d9726 0xd4e4ec84588667 0x270c1168c75013d)) (q (w 0xd9e0fa8b7686bb 0xdb62b18b2d1c5d 0x7a01ec03d068d 0x32544a54381877a) (w 0x1fb21c8cc030dfe 0x39244a543959b7e 0x229c3f68a251806 0x1eac1c887ec873f)))) (q (q (q (w 0xe4645381d50386 0x229c1ebc4ed0f55 0xfb63e681b70362 0x2c401082ef0701) (w 0x1b8423c4381835e 0x25bc4a58a1f00ae 0xe0445384ed1066 0x95c2ca83ed0fda)) (q (w 0x95e0d788ab110a 0x39945ba8c390d45 0x1eaa12bc1af04ae 0x71c0e781b5073e) (w 0xe0612b886f003e 0x7c50f8bb500e1 0xe541c087cd04ae 0xe52038c25710de))) (q (q (w 0x21bc00f807102ae 0xe441c087cd04ae 0x7c43783810f9a 0x25a46cf407184ae) (w 0x1f340e087ed035e 0x229c7418789039a 0x16c6ff415780e2 0x1fb447381571296)) (q (w 0x1e240e687cd0382 0x6bc03888a71d06 0x26040be8a4282af 0x40c06a81ab0052) (w 0x21bc3e687ed02ae 0x75c0e68e830382 0x1c43c481af114e 0x6aa081c4ed0053)))))) (q (q (q (q (q (w 0x1fb45da8157995a 0x2408187ab0372 0x5f60388789035e 0x16c02a8ce10a6d) (w 0x1f34658894b199a 0x221407687ab038a 0xa403887891156 0xef4128895302fa)) (q (w 0x40c3d540ed835e 0x1e2407687ed0372 0x7141eb40ed80e2 0x1e240768dcd0f9a) (w 0x6bc1dc802900e2 0x364c0958abe81db 0x56c4bf81a71296 0x6fc3d587cd0fda))) (q (q (w 0x7c43781d10396 0x1e24014817d01da 0x2a72014c1af00e2 0x17ea076c50d0852) (w 0x1dbc4ae41038b3a 0x1fbc19187f88257 0x1efc3f287f10ff6 0x2224191874a82b7)) (q (w 0x226c446889710aa 0x143c27d417d8032 0xe341c58bf0839b 0xadc5398ba883af) (w 0x118c37d4257856a 0x4fc0e6438188ce 0x25844cf8dc8839b 0x21941bc89290d3a)))) (q (q (q (w 0xe2e324864d11e2 0x23c462e842915a9 0x6d440843918f2e 0x8dc3268e58872b) (w 0xc2a1ebc347073f 0xb1e63a82c70126 0x46c3a343ed84ee 0x18dc45844078226)) (q (w 0x23dc1eb8407081f 0x19346f744178c9a 0x108e1eb81191162 0x38a421482b31411) (w 0xfc4460832d0f2e 0x21f467f807f0126 0x3944d5858f0ca6 0x158c72c8c3f0f82))) (q (q (w 0x237c44d865111e2 0x105c13b83d701de 0xc4459a84230ff6 0x1f5a159c39f0682) (w 0x21921cfc8f50a2a 0x21ca1ebc8c10292 0xb5c15744179cd6 0xee42f983bc8847)) (q (w 0x10b64b18c468857 0x10fe62381371ba5 0xf0c1e385b11129 0x11e631a800688eb) (w 0x357431f821b1c01 0x12a60ef8a188933 0x187226ac05f193d 0x24c54d44fb8c96))))) (q (q (q (q (w 0x14ee23c88ca8a33 0x3892023c021008e 0x191c32884cb032a 0x344457f812d023a) (w 0x1df427a8d051756 0xcfc18883170632 0x34ca2cac9c9005e 0x3464023459d8c8e)) (q (w 0xbc2ca859d0c8e 0x3422023c319062e 0x165402382e906c2 0x14641004047867e) (w 0x31d21b0c02f025a 0xc4418c8a7d04a6 0x17243bd4519867e 0x1f9c3ff87bf0ff2))) (q (q (w 0x17c462e8bce8b2b 0x16540cd86a1139e 0x194c25d859113a2 0xcb43288201187a) (w 0xfb4164829d0566 0x1fc0778c3f1866 0x2f4c02a805b002a 0x32a2196c0930136)) (q (w 0x3aa21f6c3110632 0xcb41f682c105ce 0xc4418b83190a32 0x26c0238277067e) (w 0xcb6173877c808f 0x12ee1888db30582 0x1df41f684d9156d 0x12ec00a83110632)))) (q (q (q (w 0x146419f82771392 0x26d47154047808e 0x84418c833f08f2 0x279c68d4519862e) (w 0x167620f8d508b2b 0x16c62b1858f1c5d 0x105a2e7cd110779 0x31e43d787f10376)) (q (w 0x6bc6b485cf082f 0x1fec27787fe8b9f 0x12c425344ef8ff2 0x12c616b89f8894f) (w 0x16c22e9c637000d 0x18dc43745b18ca2 0x46c01b85b08bbb 0x146618c833f0a32))) (q (q (w 0xfb22d8cac909d5 0x17ce19f82530b1e 0xc4418c8c331c5d 0xc446198e088c5b) (w 0x12ea318c6470632 0x139c08e44bb84ee 0xdfc371411d911e 0x21e447787d50f26)) (q (w 0x4741f48a0d08f2 0x5400480ef062e 0x29f42d2877d0c62 0x191c61985950042) (w 0xc6428c89c90976 0x1792318c311067e 0x38bc1f4810d141a 0x18c40398d19023a))))))) (q (q (q (q (q (q (w 0x16543be836518fe 0x191c53e8c330b4a 0x2418883170632 0x14644e484bb002a) (w 0x4643164073867e 0xdb2039c64700e6 0xcfc28c81190012 0xfb21b6c6510632)) (q (w 0x11c4d582bf04a6 0xcfc188831914fa 0x11e28c827700e6 0x62c25dc0750239) (w 0x54004815f16a2 0x179627683e08b2b 0x6bc4e485a70b2a 0x4342e980288b4f))) (q (q (w 0xfb42cf859507c2 0xc643238a7d0b4e 0x272428c8311062e 0x6bc1dc807306da) (w 0x4342e9807087c3 0xee41f085cf17a6 0x27241b68319035e 0x11e448d8d5480e3)) (q (w 0x39640ba88ee87c3 0x5d629d84791aaa 0xc6453e80730be5 0x9d415445958622) (w 0x1df42d0817484eb 0x1144227859504ea 0x14246a2811d0802 0x146400a8009062e)))) (q (q (q (w 0x29f4038836d1392 0x191c2b180730622 0x12dc07542a98632 0xc5c0c6818b025e) (w 0xc5c0af84bb0622 0xaa41b689c9002a 0x5d2097c5190012 0x4bc32989d114d6)) (q (w 0x29f403980710b42 0x1c618c86470622 0x4be2b184010b1d 0xcfc18c807107da) (w 0x1c6328864700e6 0x146400483171a31 0x1c61af807106da 0x35fa0afcc610fe1))) (q (q (w 0x233a0bacc871346 0x1212154cc5d179e 0x1bc065436d883a 0xf84465406f8012) (w 0x34a450e40cb88f2 0xc643be8d2d068e 0x66a18cc0710622 0xc2403f8c5d12b2)) (q (w 0x1a7439e8b6e87c3 0x11462148a6e883b 0x7bc63b4485919a 0x2c429d44bb8496) (w 0x35a445445199d2a 0x16560c8878d11fa 0x216c3c683751199 0x234c06687d086eb))))) (q (q (q (q (w 0x274442d88b7119a 0x169e0f485e6819b 0x1a6c09c8333160d 0x192413543338e2e) (w 0x1ba44bb865f0666 0x173e28a85d30dce 0x170c271847d0be9 0x29d432f85990fe2)) (q (w 0x1fac3fb837f0b9e 0xccc4bb87e70fea 0x145431c86e70dd2 0x36dc6f58bfa8b9f) (w 0x192458e87fb0b32 0xebc16485d30fd6 0x203c58e88288be7 0x18946db87590d56))) (q (q (w 0xa4c257856b0c3e 0x5dc5538b470cbe 0xccc34a876b02f2 0x195c31b85f30272) (w 0xdfc1d782450a2a 0x12bc3d1456b9472 0x2a9c5a3865f0526 0x1a543b5817902ee)) (q (w 0x1fdc46a81390666 0xebc122856b1042 0x18e431b837f1472 0x36dc43e42938a2a) (w 0x187c324887b0b8a 0x12be28a865f0cba 0xde42b5c64d10a1 0x21e4199876b095e)))) (q (q (q (w 0x174c2e782930fce 0x3b443942938c72 0x21dc62d847d0f06 0x386c428433390da) (w 0x138c439850d0c9a 0x171443e8aa10666 0x130427e43338b86 0x3a82257c71d032e)) (q (w 0x21e43f385d30666 0x19242e943338c72 0x1d0435284ae8983 0x1592257c5b50e86) (w 0x12ba2e7c6370c72 0x21ec4d582590852 0x1172257c63910f2 0x1c246b68429097e))) (q (q (w 0x66434e86a1133e 0x173c41b84af00fe 0x15ac43d84f30292 0x174c3f383330982) (w 0x8846e580308667 0x12fe237845a895f 0x15ae2f684110099 0x413685c50962)) (q (w 0x1aa435a86bf0456 0x26f41bd82410d4e 0xb5c48e8d850246 0x1a6c37386a1139e) (w 0x1d0c21240018336 0x19342e94241809e 0x160c209856c8b9f 0x10042c645f38466)))))) (q (q (q (q (q (w 0x17ce2f98bd48beb 0x2b42000ce570001 0x17b44d5875700fe 0x189661f82c9052a) (w 0x164431280010041 0x1f9442a863910c2 0x17d4142885d100a 0x21846db886501de)) (q (w 0x395c02740018c72 0x17d616b85ed0eae 0x21942e28001068d 0x218c1a086151b6e) (w 0x18e443085d30aba 0x18e443085f30666 0x902000c5d30b9e 0x214c40287e51cae))) (q (q (w 0x218c2ac82d710ba 0x18e443085d30aba 0x2f2402742418042 0x244c62d82c90e5e) (w 0x117c42d8629148a 0x219401884af1b6e 0x8dc2c180210482 0xccc2e985f30002)) (q (w 0x1f9442a863910c2 0x217c42e8853100a 0x21546d740018b9e 0xc54315861c8483) (w 0x187631e861c8be7 0x1cbc2768ded10b5 0x395c1fd804f0f4a 0x217442988050fca)))) (q (q (q (w 0x219449f802105ae 0x12f431c88610482 0x20142fa87e487f7 0x301a2fac85d10a6) (w 0x8dc59680091762 0x171432488628c4b 0x2fb431280210bea 0x17cc1fd85910b42)) (q (w 0x2184000824110ca 0x18e42e984bd0b9e 0xef2000c33309e6 0x104a120c1fb05de) (w 0xe9417889150b52 0x15540344333877a 0x154c0fa852f108e 0x174c27484eb0666))) (q (q (w 0x12f431c88d71126 0x2c1c387865c80d3 0x211c28a80e7188e 0x18dc25e83510a5e) (w 0x267c4b086970c72 0x524516869d12ee 0xdac4b6828e81cf 0x39c0fa83b9077a)) (q (w 0x28b434e896100d2 0x5241a884ed0f6a 0x1a631c8e271196 0x144c37d83f30989) (w 0x1b3c24b84f90a22 0x2d4c12282870ce6 0x1c543738b451692 0x1a7434f869b133e))))) (q (q (q (q (w 0x52431b80f5145a 0xfce27687b48667 0x224441083590666 0x389c465814911aa) (w 0x18e4034887906e6 0xc3c36886d68667 0x3dc1228321069e 0x24245168b451692)) (q (w 0x1b7c36c89790dce 0x21e40a486370666 0xfca07bc63900d2 0xd5c36f8979145a) (w 0x389c465814901ee 0x18e4034887906e6 0x13c2034c6390fee 0x290425a89cd08fa))) (q (q (w 0x17aa07bccab1b6e 0x10aa187c40b081a 0x33fa190c3b90712 0xd1c1a18d05045a) (w 0x2fc41168a768667 0xfce4d487ec869f 0xfee45a8bc3115d 0x18e474d806911dd)) (q (w 0x23e428a838a8817 0x1fec4608e190fb2 0x7ac47e438b8c96 0x1fc2215c3bd14a2) (w 0x125e46788fd137a 0x2dd41de829d1a05 0xee46b98e9e898b 0x29440f382fb05ea)))) (q (q (q (w 0xa746b942fb8682 0x2dd41dc83bd1d3e 0x10b452745a98682 0x1f946b288a8885b) (w 0x21442445cf8f02 0x1efc3bc879d0f9a 0x7d41cd83b88bd7 0xeec6b88ea88737)) (q (w 0x173a1ddc1fb16ea 0x13141dc45cf9752 0xeda2fac9c91ae2 0x346217ac39905ea) (w 0x3bc216462583d6 0x18b61a08347061a 0x104c1a0842113b5 0x26b41dc4413862a))) (q (q (w 0x18f608c88a68c63 0x2a2401a8a971a05 0x390c2f5467f8686 0xad436489790bd7) (w 0x66c2f58d648d03 0x1e246bc88ae8bd7 0x18246f946838fda 0x25dc1ab860989f2)) (q (w 0x52434e8961133e 0x150a345c50d1252 0x150e1c98b7703e2 0x3a942808b9d07d9) (w 0x93c53e4501876e 0xd7c1c188c90682 0x1892127c64d070a 0xe0c1db82b91a42)))))))) (q (q (q (q (q (q (q (w 0xd0411682351a06 0xc84682833300e2 0x16144ed42b99392 0xd040388346870b) (w 0x16164e683ee80e3 0xed2346c5a50bf5 0xb5c72643b58ae2 0x1a3e0b38ce48ae3)) (q (w 0x2e42349c1531925 0xbfc01546958016 0x11600a80448057 0x12ba01fc271007d) (w 0x145437944af842a 0x1be10c806e8d2f 0x16a21f9cbb507e5 0x388c55445a98642))) (q (q (w 0x37606e84368d3f 0x10520bfc1c102fd 0x88c0de44159c46 0x88e1c4824e837b) (w 0x10aa127c31509f5 0xa434143898592 0x76146801c8857 0x1a02146c9e712c9)) (q (w 0x160c2e041b38366 0x2d7402f8c430bee 0xb9c13982c10bae 0x13ee10f8830886f) (w 0x16a2028c0511069 0x8546d745f58bea 0x10608980408d03 0xd72127c62b049d)))) (q (q (q (w 0x241c0cc42e985d2 0x3a21aec08505aa 0x4fc3e846838b32 0x116c5d388a48d47) (w 0x10a4415435386a6 0xb64324842a8d4f 0x22943c488b110ae 0x28bc10d84ba8857)) (q (w 0xe1620c83848977 0x325c20cc64118ed 0x2f240f5878c8d57 0x31cc17a80210112) (w 0x1aee04487968d5f 0x31cc54186410179 0x6643298e188d7f 0x1e5c04381af0882))) (q (q (w 0x11060f587fb03f6 0x1b3e038821f0831 0x4ba20cc0710831 0xd0410d8e0d062a) (w 0x24bc66b412f868e 0x1fb444281a915ce 0x272403f808f0ba6 0x138c26c842109da)) (q (w 0x93c6598aff0042 0x336c3188c450b06 0xef414e8a830672 0x10cc2e044218772) (w 0x22bc452827d15ce 0x2dfc2e2810b142e 0x1eac45a888510ae 0x17b403585d30b86))))) (q (q (q (q (w 0x267c4bb89790e9a 0x1b14364891112c2 0x2bfc2768421056a 0x31142c1824f159a) (w 0xd0c07784d90042 0x164419c8cb30662 0xd9c318822519b6 0xb241dc829d1506)) (q (w 0x93c53f8321077a 0x336c62284d90b06 0xa7454186310672 0x34a035c3b9077a) (w 0x6e4034427d957e 0x193c45e827d0fee 0x1ed47078b5111d2 0x18e447787931126))) (q (q (w 0x1a627484ed1392 0x22bc13e864f0855 0x1e244428e0f16a2 0x2dd44e48069116a) (w 0x13a41d2802112d6 0x138c10d80db01d6 0x18545478bc709da 0x2e741a082530c7e)) (q (w 0x13641de824b068e 0x2a3c648832100d6 0x13641a0863f0c2a 0x1ac1258b9d04a6) (w 0x1fda034c321077a 0x1ae3ea88ef085a 0x1f3445a842d0fd9 0xfea13ec06b0c72)))) (q (q (q (w 0x1a7471789770c92 0x22d43f6837916fe 0x22f21b3c7cd0f56 0x2b7407384270a0e) (w 0x1e4c4e387b50fee 0xd9a1d2c63911de 0x3641d28c450c3e 0xd414c8625159e)) (q (w 0x9f418683430682 0x7ec0f581af09da 0x1a42a984d903ea 0x28743098c4484fb) (w 0x9f40778343068e 0x1ed407a806a84fb 0xd9e325847880d7 0x359442b80f91411))) (q (q (w 0x21843f2808709b2 0x6bc276827d0f02 0x3e603481fb03d6 0x3e607c84d9178d) (w 0x1364458838b0ba5 0x7ac0d787fb010e 0x1fba13ec06903ea 0x7ac72f43a58c9e)) (q (w 0x285c28a8c9c87f7 0x2c3c1fd87f90e76 0x1efc3ff87eb06f2 0x3e403481f503d6) (w 0xfee26c827d08de 0x174c566862d1169 0x8bc5df82e31ae6 0x1632210c2371a4e)))))) (q (q (q (q (q (w 0x6cc2c88225007a 0x108401082d90f66 0x13b426c83fb010e 0x7d40fd81eb035e) (w 0x9f423780f900d2 0x1a846868862807b 0x136453e85eb0c92 0x1ecc2c8863f0cea)) (q (w 0x7ec0d784ed0042 0x2c3c434846f03ea 0x21c07c827d10aa 0x9f603481eb0fca) (w 0x35cc2e984d910ad 0x349c6268bbf05c6 0x3e401e885504fa 0x163c2df8b62807b))) (q (q (w 0x2a7c27c427d91b6 0x19243c580070a2a 0x1a8429a82570c9e 0x2f247258e430e3e) (w 0x18b411282370042 0x1e043cd8cc9026e 0x151c07c803d0ef2 0x7d40fd81eb035e)) (q (w 0x3e6328803d80d2 0x1e5428e86530f15 0x1dfc5e480f90f36 0x6bc2a387791992) (w 0x1a40fa81fb03d6 0x3e601e8071046e 0x18fc33a864d14d5 0x110212bc071046e)))) (q (q (q (w 0x24444bc874d179a 0x8940fa82b50d92 0x2f2412b859101f2 0xf403882370042) (w 0x1a603481eb03f6 0x13d41db83831505 0x3e4164806881f3 0x1a601e80710466)) (q (w 0x1a401e82b90a01 0xae63268a1484af 0x1c403482570706 0x3a54584403d807a) (w 0x1a601e8c490d56 0x38345418c73194d 0x191c0f7c1ef0976 0xf2034c03d00d2))) (q (q (w 0x6cc62c42578c8e 0x7ac0fd85cf1792 0xb241cd84ed035e 0x95c010803d09b2) (w 0x6cc2fa8afe8367 0x12ec03482250476 0xc120d9c03d04ae 0x6cc1a086cf0776)) (q (w 0x6ce01e82570976 0x8dc5418643025d 0x12ec0d9812f98e6 0x6ce034803d04ae) (w 0x31241cc8a2f1505 0x1a40d983b7192e 0x23f45d6403d807a 0x146420c40698f1a))))) (q (q (q (q (w 0x2a0c517803d0042 0x312464b83b70732 0x6ce64b8c490d7e 0x6cc0f784bb025d) (w 0x7be1318938825f 0x332445b808f1ad6 0x6bc05281e70c8a 0x6cc1648d710cc2)) (q (w 0x4bc01080b110b6 0x191445b4257807a 0xee45e786af1cb6 0x190c1cc82f5119a) (w 0x233c42d82571506 0x12ec09780210162 0x191c0d982c9007a 0x6ce2678bde825f))) (q (q (w 0x2a246918617067e 0x232c10f8219142a 0xf409780210162 0x35cc50e4257988a) (w 0xe9a16cc12f1512 0x19340d7885b080a 0xef440f8ae30fe2 0x92c1188a15076e)) (q (w 0x233c12b82d90436 0x4bc01080b11196 0x192c50a4231807a 0x6ca12bc12f0436) (w 0x348c19f83ed18ce 0x8c445b82571512 0x8405888cb188a 0x2e220d9c03d025e)))) (q (q (q (w 0x6cc1a083471b0e 0x84058888d1196 0x7c42d441b3807a 0x19244668e0f0f1a) (w 0x10fc3e8854318ee 0x216c07787f1011e 0x1c41a38bb9061a 0x234c44688cf0682)) (q (w 0x4bc01e80210162 0xe142678cee8463 0x2c419f831b122e 0x2a34097803d0042) (w 0x1f441c984c484af 0x27240d781b10772 0x98c32488cc8363 0x213c16480f910b6))) (q (q (w 0x16540d88d8b19de 0x43c3d787f1011e 0xd0c69280ef01fe 0x8cc11d881f04ae) (w 0x233c0d98231044a 0x6c601e80210162 0x2e24656803704f9 0x349c5c98071136a)) (q (w 0x270424c4037846e 0x6c401b812f0c92 0xd041a380db00e2 0xcd4700863e8367) (w 0xdc0978d5d017a 0x8c603883410362 0x2f9c12bcbeb076d 0x1c44e48cad0366))))))) (q (q (q (q (q (q (w 0x6c401b82310826 0x95e03882568367 0x1d2a13ec2e31875 0x68c59f809f03e2) (w 0x9f41de8257035e 0x1d1c3a9846b0b8a 0x20ec40f8967100e 0x8c420981b30c92)) (q (w 0xd04038834701b6 0x6c401e8037025e 0x1c8c4cc83528367 0x22da118ca5f08d6) (w 0x216c3d788a701ce 0x3fc089823111a6 0x68c41d838b02b6 0x192c4e8834302fa))) (q (q (w 0xd3c50a83970c26 0xef407c8339035e 0x272403f82bb076e 0x311411a822d025e) (w 0x6c401e80370366 0xb8c48c83b681cf 0x6cc11684131506 0x39e07381b1006e)) (q (w 0x1d1c3a98ceb0035 0x38ba0adc81f12ce 0xbbc0ad817d9a4a 0xee41db81af0592) (w 0x39c50a8a1d0672 0xf401b8c45025e 0x39e0d881b3046a 0x19240978a1d02f9)))) (q (q (q (w 0x6c401b81b301ce 0x39c32482351536 0xde0d880370366 0xd1c5c78c671889) (w 0xdc00481190686 0x840588e6281cf 0xf40ee81550d62 0x3a720adc0e7006e)) (q (w 0x14bc324821d0ab6 0x31746488e2f178e 0xf473180e7025e 0x2b52073c15b01ce) (w 0x6c645b8d4f0292 0x11e432488cd0c96 0x216c4658bcf0fe2 0x39c01e88cf0f1a))) (q (q (w 0xedc16485ca8367 0x156c2e287d50726 0x192c6ae847911de 0x8c609781b318ba) (w 0x193c118836711d1 0x22f40778b308463 0x4bc23c8d8f11de 0x38bc01b80110012)) (q (w 0x3a6a12bc1b318ba 0xd4c38686a51252 0xb663918c0c84fb 0x319c65e42f59332) (w 0xdc0048343171e 0xc140778d9a860b 0x8c412b864904fa 0x6cc058802118ba))))) (q (q (q (q (w 0x19241c84231810e 0x6cc12b88c107ae 0x8c447583670462 0x95e1b387928463) (w 0x386c07783050f11 0x95c3c58e171662 0x8462e82310f36 0x8c609781b30162)) (q (w 0x13bc3fc85791835 0x11e44cc89cf0c92 0x1fbc2a687230e52 0x1fda12bc12f18c2) (w 0x1fdc12b827d86ce 0x6cc62e80e70462 0x218c21488588463 0xbd4324864b17ba))) (q (q (w 0x218443281b308f2 0x8c43f28781010e 0x3bc64440e781ce 0x2c45e48a15092e) (w 0x4bc01e80210cea 0x39c0388c45044a 0x347c09681fc8367 0xccc682822d1506)) (q (w 0xdc4e481b304ee 0x39c038803d0642 0xda41d980f88367 0x263c13b8047045a) (w 0x59c1908071025e 0x19d415c4047806e 0x1c462281b3008e 0x88a023c12f01ce)))) (q (q (q (w 0x4bc01085010162 0xbbc07c40e7807a 0x11c03880e7045a 0x6ce19c897281cf) (w 0x24c4e48c45045a 0x11c17783b7006e 0xafc13883a68447 0xef40f88223135a)) (q (w 0x4bc1778093076e 0x88e0738047006e 0x7c4664842d0fa1 0x16a417d830d01de) (w 0x216c0528341068e 0x86c10c89e883e3 0x234c0f8823d14da 0x39c11180210162))) (q (q (w 0x24097803d008e 0x92c0d94047806e 0x27246228a6d0576 0x138445340e78012) (w 0x232c0ad86391ad2 0xe9c5f480210162 0x39c1a085a90c62 0xc841dc83bd053a)) (q (w 0xf44e48047035e 0xdc0088015025e 0x16a40d781f0808f 0x192463b40e780e2) (w 0x1c41648e5507ba 0x2c446980e7119e 0x56e01e812f0042 0xf741db86491d3d)))))) (q (q (q (q (q (w 0x234c073815b11fa 0xf401080b1119e 0x2f320adc071025e 0x1ebc3f888b70ece) (w 0x6ce467885b0f1a 0x6cc0c983e10ff5 0x47402a84550a12 0x16f44df864f0612)) (q (w 0x16442c785630b72 0x18fc0d7812d0802 0x27046b983b90916 0xb24171897d05de) (w 0x3bc0ad8bbf189a 0x27241a08071068e 0x4400a8009007a 0x29aa0adc047006e))) (q (q (w 0x18fc1f88675121e 0x1494385859108b6 0xf7403480890d92 0x89447e878d179e) (w 0x8405888d3119e 0x4bc023815b046e 0x192453e4069807a 0x79c6c641b3825e)) (q (w 0x33741dc80ef035e 0x89431f81b30672 0x56c11b80210162 0x390a0d9c03d008e) (w 0x79c3f8808f0cf2 0x179c67741f1835e 0x3284077819d0fe2 0x1f440f883b9049e)))) (q (q (q (w 0x4400482331976 0x216c03489c9006e 0x11c11b80210162 0x25ac01e815b044a) (w 0x8940d9858303e2 0x1a465d87d110b6 0xdc00880090466 0x8dc01080b11392)) (q (w 0xf4097804702b6 0x234408588b6833b 0x267c4bb86490c9e 0x23c721869d12c2) (w 0xe241de87f1035e 0x234c467819d0592 0x1a465d87d110b6 0xdc00880090466))) (q (q (w 0x8dc01080b11392 0xf4097804702b6 0x148430386d48217 0x36444fb865b0276) (w 0x1cf44bb89d51c0a 0x360a09dc37912c2 0x1b1415782b70712 0xac446682630276)) (q (w 0x1a465d87d10216 0x4400489c910b6 0x233c1198225006e 0x8dc01080b111a6) (w 0x4bc01e804702b6 0x147432988b680d3 0xc840d788d3011e 0x840588651119a))))) (q (q (q (q (w 0x56c01e812f046e 0x251a085c069008e 0x1e345e78d4f0112 0xc8446781e70ca6) (w 0x194446688d30562 0x4bc11b80210162 0x8cc07c82c9007a 0x4ee034804702b6)) (q (w 0x32ec3a68bcf13f1 0x42c15a87d11222 0xb2409d87f1011e 0x1a432880f9119a) (w 0x8405888cf11a6 0x56c1128233046e 0xdc0048011008e 0xde4e4803d025e))) (q (q (w 0x124c4ee828f0bf9 0xdc2b983e30836 0x362c1648bfa807b 0xf427881190fe2) (w 0x171c096863f096a 0x8943288d150556 0x3bc19081af00e2 0x15cc5d583190686)) (q (w 0x265201ec9c9006e 0xdc4e482f1166e 0x2c401e404780e2 0x1a0a01ec0470042) (w 0x19241468047952e 0x1a61db80370ae6 0x171c66d8c830cfd 0x15cc4e48343006a)))) (q (q (q (w 0x216a085c3b7006e 0x23340f387f11832 0xaac085830d06ea 0x2c41db836b077a) (w 0x1a2085c03d044a 0xaac058810b111a 0x125431e834280d3 0x27443b28abd061a)) (q (w 0x22dc25681dd0fa2 0x6bc324864f11a2 0x216c01b857311a6 0x1004668410b807a) (w 0xd0c14785331c6a 0xdc17b82fd1506 0x4ee6db853a825f 0x42c0978d73066a))) (q (q (w 0x1b244b0899f12f2 0x1e3404482b50d8a 0xc0416482250556 0xbf45418b9f0772) (w 0x2c4034803705ee 0xbdc17e8d7280d3 0xfe45b6410b806e 0xa5c15188cb00ce)) (q (w 0x68c1d388a701ee 0x2ee40ee819f0232 0x25e40fc8c870fe2 0x381436e86df0e12) (w 0xedc1de836b035e 0xd0418683150216 0x216c446834701de 0x39c3c68089007a))))))))) (q (q (q (q (q (q (q (q (w 0x1a401b857311a6 0x49c29d40e78162 0xdc01e80e718ee 0x4ea073c0b100d2) (w 0x39c46686491382 0xd041a380db0162 0x1a601e803700d2 0x19241788bbf0a75)) (q (w 0x2c60348021006e 0x170421a847b1709 0x175c13984370bf2 0x15cc53e8a830b46) (w 0x19242b089e70c9e 0x8401b82f1177e 0x93c23c40db80d2 0x2efc058875d1196))) (q (q (w 0x1a4010803705e2 0x2a3418d8c1481cf 0x6841a180f7841a 0x32b444681a3007e) (w 0x60c5c282970582 0x17e40578b21090e 0x2a0c48c83bd054a 0x15cc0588c8301ce)) (q (w 0x1a401082f1132a 0x331a09dc037007a 0x7f409b89a509c2 0x2bc3c6813b0fe2) (w 0xa943e885f908be 0x39c54183971232 0x216c46580b11906 0x6bc5df89950ae6)))) (q (q (q (w 0x1a401082f1077a 0x5fa058c037007a 0x1f3409b80e78a3e 0x4de45a87ed0f12) (w 0x1fdc3c980e70fa9 0x215a073c8ef138e 0x13840738639026e 0xa942fc80af03fa)) (q (w 0x26542b983971232 0x841788bbf077a 0xdc058803d00d2 0x259c5ed874a81cf) (w 0x22d45ed87cc826f 0x1a6c39181371a4a 0x6bc2b983f30336 0x1a401082f1077a))) (q (q (w 0x32b403f80b1006e 0x356209bc34301de 0x13c41f489dd0c92 0x2bc2fc8137097a) (w 0x168c09681fd0126 0xe9c6ec8cdb0686 0xef44ca8bbf0ae6 0xf4034802105e2)) (q (w 0x2a0a057c0e7006e 0x2bc593839305d2 0x1a40108995195a 0x2da057c0e7006e) (w 0xa6402c888f08f6 0xcac7044059802a 0x27442a5872f0d4a 0x16414186490c9e))))) (q (q (q (q (w 0x3bc096806303fa 0x34f46ec83930686 0xb1416189c3046a 0x15cc4e480e7015e) (w 0xef40d78bbf132a 0xf4034802105e2 0x17e202cc0b1006e 0xfa46088b6713ba)) (q (w 0xd0c2d1811909e2 0x246469e8dd919b6 0x79c4ca89c90586 0x1640ee89ed03c6) (w 0x1a401082f1077a 0x2be01b8573007a 0x121c1ef818301ed 0xa942fc8b21170a))) (q (q (w 0xd1c6ec8a8301b6 0x68c0d0809b0686 0x7744f680af195a 0x26541de805903ce) (w 0xf4034802105e2 0x17e201ec0370ae6 0x376454182a50aaa 0xbc41de8995007a)) (q (w 0x18941a14059806e 0xba404f801100b2 0xbc412083bd03d6 0x166656803d006e) (w 0x2a0a034c1fb1649 0x254c1de829d173e 0x402057c0370772 0xa3c299812f042a)))) (q (q (q (w 0xdc178803d1392 0xcd46db8b088163 0xbf454180b10216 0x2c601b803d05ee) (w 0xa5c01b805916b9 0x314a06dc0b1076e 0xd5a073c8ad0bd6 0x218207bc8571b72)) (q (w 0x2f5c07b863900d6 0x2f24073869d12c2 0x15cc1d380db0042 0x7d40d7806909da) (w 0xdc01e80af03d6 0xedc198830d06d6 0x2eac18c40698162 0x1ae01b85731392))) (q (q (w 0xf403584d900d1 0xcc403583a7152e 0x2bc0fa80370ae6 0x1a605883b7007a) (w 0x17ea023c215008d 0xf405780370aaa 0x2d9c141406b8162 0xb0c68c85550022)) (q (w 0x16942e380f900b2 0x2bc0f5803700d6 0xd0401a80b1007a 0x2a2201ac0690686) (w 0x11c01a821901b6 0x15cc05883b700d2 0x18e44494035806e 0x88426c84eb003e)))))) (q (q (q (q (q (w 0xa742fc8a9708ee 0x16c0374037854a 0xf40698170807b 0x139c24384b7030e) (w 0x27fc151829d07de 0x554069403d8442 0x6bc08f87351bfe 0xf623d803c808f)) (q (w 0x2f4c02388351789 0x2a5c01a81af007a 0x21447298984808f 0x2204438887310f6) (w 0xebc16a878c80b3 0x1b644a686e70a9e 0x2d6c45f40698dbe 0x381447a8795119a))) (q (q (w 0x216416a8aec80d7 0x1ac42d88690f02 0x102c647406980d2 0x134c0ed801f00d7) (w 0x1640348a0d007a 0xdac324864b008e 0xa742fc845f061a 0xc6c01b83a3054a)) (q (w 0x2a2410f8ca70042 0x168c01a8a970432 0x143458d86de807b 0x192c44b88891c0a) (w 0x228c44688550b82 0xdc01e83cf0796 0x87c01a8ca70042 0x2a24186829706d6)))) (q (q (q (w 0x17e422f8a970432 0x2a241af82a5053a 0x17da01bca970432 0xde01b82a5053a) (w 0xdc1c78641194d 0xde54b8219043e 0x2f5c4a089ef1195 0xf65e980350c72)) (q (w 0x1e32023c6390e41 0x1d7401e40598362 0xfc6e58035003e 0x7c02380151afa) (w 0x8842f48035171e 0xb0411a82ab152e 0x117c14b8b5d00fe 0x186c152829d0bf2))) (q (q (w 0x1d7430e833f0636 0x17dc54b86490c96 0xa9401b82970582 0x2a6a01ec64d053a) (w 0xb0411a806982fa 0x1364065406f80e6 0x1bc01f86531c5e 0x75c14b8b5d00fe)) (q (w 0x194414e82210432 0x1be01e8a97006e 0x1be037835f0685 0x38bc447847b013d) (w 0x17e45ae8a970442 0xa5c1608235054a 0x4400c8037053a 0x1bc10f8343063a))))) (q (q (q (q (w 0x303c7174073807a 0xb0454b80731b2e 0xa7401b829716ba 0x87c18e8a8d0022) (w 0x1ce01e834300de 0x2be621864f09a9 0x33e407581870195 0x27fc1b08e2f1822)) (q (w 0x540088d7d008a 0x88410f803500d2 0xcfc03f82350546 0x17e405780730582) (w 0xa9401b8b5d007a 0x1a614e8a97052e 0x26c5da810f008d 0x2c458480688163))) (q (q (w 0xb0411a803d00e6 0xdc14b8b5d053a 0x13242534069952e 0x4402281830a0e) (w 0x11604f8487170a 0x2a6c00c852b01b9 0x884022809308f6 0xa742fc80af1642)) (q (w 0x2a5c14b82a516ba 0x37400a811c808b 0x11dc2418527013e 0x88432283a3008a) (w 0x2d7414e85f9015e 0x8d454b8297054a 0xf4039806f0582 0x1a414b8037053a)))) (q (q (q (w 0x8d403980b1006a 0xa7401b82c116ba 0x62201bc297152e 0x5243f0403d9c66) (w 0x35242528198808b 0x23d4214830280d3 0x1be3ff88c510d2 0x1fc4466805910b5)) (q (w 0x2c008809e80b3 0x2be63588c480e7 0x2c63f88485116d 0x32e5e4841f03ed) (w 0x1d0a06dc2591245 0x23c3fd40dd8eaa 0x1f141bf886881cf 0x33d443840f7935e))) (q (q (w 0x406176832c81f3 0x202a085c1db1065 0x7a08ec16902ca 0x72c3c6401f806a) (w 0x4b634887d110e6 0x1a32097c46b10c9 0x9ec163413785da 0x153c2328da48277)) (q (w 0x2b24501415b8a96 0x1fe472d87ee82d3 0x5f631a889282e3 0x216409c8d610f89) (w 0x18dc00f41399a8e 0x67631c801e8313 0x107c3cb81bf009d 0x21f441488dd1132))))))) (q (q (q (q (q (q (w 0x1fec0da87d8833f 0x68e16b85ee8343 0x2b2a0d9c7230a95 0xebc14580c3064a) (w 0x1bbc0bc8177075a 0x2c25140c38d32 0x5e6326800682ef 0x71c09684ed0eed)) (q (w 0x1e0c0b9878f0186 0x1dac3b2865d0c0a 0x2ce438f87170cf6 0xdfc28a8697027e) (w 0x2902061c0350f06 0xd720dacc4f0896 0x253c58e41cb837e 0x1ebc0e787a683af))) (q (q (w 0x71c3e841dd8f3a 0x79e5a88a0483c7 0x4a408884d910e5 0x21ec0d788710852) (w 0x69c32388810ca6 0x1e0c5fc80210232 0x194449986f7185a 0x1e5c0df87fa8253)) (q (w 0x190407c41eb90fa 0x52427e40f98c96 0x1e5c04287fa83e3 0x1ae035801e810b) (w 0x7e65a289031211 0xb020fdc2d71081 0x7f611a826f05ce 0x280204dc09b0041)))) (q (q (q (w 0x192c00342198436 0x88e32480068443 0xaa2118c641000d 0x1904469423d89b2) (w 0x34042b68bba8483 0x1d4c6d1880a849f 0x1e3212bc9670e8e 0x1de2137c2a9167a)) (q (w 0x2cb2061c78b0186 0x9ce6628387150a 0x36c213bc1df1961 0x7944a4428b83d2) (w 0xd6c50582b683cb 0x1a7435089610a6a 0x16646dd428d8332 0x94c125858c851f))) (q (q (w 0xd45ff8128852f 0xa7601a89928253 0x4ea151c21f18ed 0xd1c6568b89024e) (w 0x8dc43b886d0efa 0x26ac15180351a4e 0x194432480bd046e 0xc4c09283468547)) (q (w 0x2f4151827b1c82 0x194411b803510ee 0xa745df86491a4e 0x49601a88370c92) (w 0x4942b184010269 0x8dc1a38035106e 0x32da13dc035106e 0xc54080429d806a))))) (q (q (q (q (w 0x21dc080cd27177e 0xa8e01a827b106e 0xabe65c89d71605 0xabc158c6411101) (w 0xcc2ac81310b22 0x31d412c880b0472 0x21ec41b82370582 0xd443e827b024a)) (q (w 0xabe32588708473 0x2f343a68999183a 0x1e0c43e846f0b22 0x1d344fc82b08573) (w 0x4c41f884bf1332 0x49443d82c90572 0x21f4237883704f6 0x8e401a87830546))) (q (q (w 0x8dc13d829d00e6 0xa8c43e846f106e 0xaba039c0350f06 0x12fc383873d16de) (w 0x94c2ac813107e2 0x21ec43e830b01ca 0x9643c1827b024a 0x1cc16289ab052a)) (q (w 0x8e601a8837046e 0x8e41768e3517ed 0x1cc4d582c5052a 0xd413d8837046e) (w 0x2fdc71a830a80e7 0x305c0724239806a 0x26ac14a827b0472 0x8dc039807f058a)))) (q (q (q (w 0x349a039c035106e 0xb941758bf7062a 0x1cc13d8035106e 0x1ce01a8837177e) (w 0x82072ca970741 0xc34693423996c6 0x20cc658866684a7 0xea40ee8e6d035e)) (q (w 0x65208fc11f0f5e 0x5dc00341958c9e 0x7762f2854082ef 0x214213dc11f0f4d) (w 0x6ec3bb42959cce 0x6fc3cf429d8ef6 0xd5a0dfc29d03a2 0xd6214ec14906e6))) (q (q (w 0xb9c67b42a386e6 0x11b44ac8a08855f 0xae624f80068563 0x1a15dc5ff0639) (w 0x157400342c78c56 0xbbe2ff856285d3 0x1a178c615000d 0x184400342f78c32)) (q (w 0xbf6313800685f7 0x1952180c61b000d 0x18a400343058bfe 0xc2e18d80068613) (w 0x2e82189cae3000d 0x17fc59d43158bfe 0xc6e2ff8a1c8633 0x1a18ec5ff1c5d)))))) (q (q (q (q (q (w 0x17fc05e40d381a6 0xc866188006817b 0x363a192c5ff146d 0x17fc319432b8bfe) (w 0x1f603e8006865b 0x1a198c5ff09f5 0x38d400343339802 0xce62ff8a7c866b)) (q (w 0x1a1a9c5ff1025 0x1874003435b8be6 0x906120800686bf 0x9ca07cc0f9000d) (w 0x32d400342738bfe 0x406080800686c3 0x652003cdfd000d 0x23fc0c741958bfe))) (q (q (w 0xda62a88864831f 0x230445f82630845 0x384c189436b90b2 0x2e8a1bac10f1726) (w 0x45c005813d0072 0x59c6134117813a 0x309a09ec11702c6 0x35da08bc1170dee)) (q (w 0x4a08bc117027a 0x1d9209ec2eb05ca 0x5544c641638812 0x26444c6820c86f3) (w 0x8dc139437f984a 0x365406e85b484e7 0x21e443087f70852 0xd5206ec635117a)))) (q (q (q (w 0xe0e30686010ed2 0x19ec3b58b0506a9 0xe0c2d987430eea 0x191443088ef06e6) (w 0x18d401a88790ca6 0x374077832a86ab 0x2400880611aee 0x964141827f09c2)) (q (w 0x180c32c40dd806a 0x1364465850d09ee 0x1dac06e864711de 0x16d43a087750e3a) (w 0xc741aa88bd0852 0x9642dd829b0c6a 0x3762dd8d530b86 0x8dc09a84cb068d))) (q (q (w 0x16ec14d827f05de 0x8dc107827286ab 0x8dc06e420f86c6 0x9ce2dd829b04fe) (w 0xbbc13983551659 0x9ce2dd800901ba 0x16644c5840119b9 0x191c2f18a69076a)) (q (w 0x16ec177829b04e6 0xf7c107427381ba 0x191c4ee80dd0502 0xa6c2dd82730506) (w 0x21ec34b87c681bb 0xcd43ae835a841f 0x112c09b83b504e7 0x8c413f89dd0bc6))))) (q (q (q (q (w 0x16ec06e81790442 0xdac01040dd8536 0x89401a823710e2 0xa062b585ee84ff) (w 0x22dc3e785b10f15 0x22ec29c81c703a2 0xa0e3d688711112 0x8c210dc21b1c19)) (q (w 0x303445b429b8c6a 0x7c270828309b2 0x9fc364894d0c6e 0x191c32188c10462) (w 0x191414d88bd006a 0xd1c265818884ff 0x22f413f858f0507 0xbbc32286470536))) (q (q (w 0x47a13fc6430462 0xd443c411f83aa 0x86c6d4429b8c6a 0x298a10dc2310c8e) (w 0x10041a3435588d6 0x8c4177821b0b1e 0x1134068421b8c86 0x1204134436387de)) (q (w 0x1f2c0e387a884d3 0x168c134436b90da 0x22da134c5df057a 0x1c0444642bd8d46) (w 0x78a1c1c00f002a 0x330443941e383aa 0x202a0f1c27b03c6 0xaac16b88ff1806)))) (q (q (q (w 0x361416b8676870f 0xe2e32882ee8713 0xe3e07b89fb1101 0xe4632b8373197e) (w 0x2ac21c9c11b1919 0x21421cbc9090292 0x153207bc38f01ee 0x22021c7c78d1c2e)) (q (w 0x21ec43e88510ab6 0x821ccc7c710e6 0x27240b442bf857e 0xe6e4e483ee82d3) (w 0x11f21d0c9c90a61 0x272454a43a39392 0x5e4e48016874f 0x32009c9c90025))) (q (q (w 0x2724447400d9392 0xece4e484d08753 0x11fa1dac9c90a55 0x272460943b79392) (w 0xeee4e48bf08773 0x1d6a1dec9c919fd 0x272429b43dd9392 0xf8e4e484e487c3)) (q (w 0x148a1f6c9c91b85 0x27245a843ef9392 0x7fe4e481fe87e7 0x6f21fcc9c918b5) (w 0x272414841bd9392 0xfee4e48e408523 0x34021a7c9c9069d 0x27242d844059392)))))))) (q (q (q (q (q (q (w 0x93e4e4824e8813 0x2cca0f3c9c903cd 0x27242c244139392 0x4064e481008833) (w 0x4f2210c9c90955 0x27241b1413d9392 0x10ae55983ac86c7 0xf04364870b1afd)) (q (w 0x191c429442d8786 0x12219c42d1256 0x1dd43a685ed0af6 0x10cc45085c5147e) (w 0xf1c1e1842d056a 0x10b61ea83d107a6 0x7c61e283c303e1 0x38e1e283c301c5))) (q (q (w 0x1f22219c2311141 0x10d6099813f16d2 0x10ca21bc6391105 0x214a21fc895147e) (w 0x79c0bc87e903e2 0x222c3e4871d07ce 0x16dc28685150e82 0xf1c1df83c30e7e)) (q (w 0x88444388a1078a 0x20e41318223112a 0x5e44298223112a 0x14341ed43e78202) (w 0x138c1d143db81c6 0xf9c22f83db1116 0x88444383bf1142 0x10dc44843a38462)))) (q (q (q (w 0x47c4c243a38746 0x38c38b872309c2 0xd443582311142 0x222c1d18221110e) (w 0xf6c26c83a287b7 0x11ac08f8a628747 0x21ac1e183c11116 0x47e1d18899006a)) (q (w 0x22641e383c3087d 0x96415143db8746 0x21ac11889ab1142 0x1c7c33d8149006a) (w 0x1c6c3848d7f1072 0x214c110888703e2 0xa8e1e183c102f2 0x224431c84d91105))) (q (q (w 0x1c24480888b0546 0xf0c1e081f10e36 0x5e44298221110e 0x692151c3a31132) (w 0x1f2408f81d9020a 0x267c27e8ddd0266 0xf0444589010e0e 0x5e442983c50786)) (q (w 0xe8c44c8221110e 0x221a08fc2a30fd2 0x5e44298221086a 0x47e08f82a30fd2) (w 0x1c6c296822307b5 0xf141e1811f09fa 0x2f3208fc221110e 0x63c3c289f3000a))))) (q (q (q (q (w 0x220c6678a1f0c72 0x32c408a81190dca 0xf441e981df034e 0x25c401a886b07aa) (w 0x4cc4cc874d0e1a 0xf1427e813f0f92 0x1c1c4cf81f10fd2 0x226408f807f08ba)) (q (w 0x221c1e183c10746 0x63e0bc88530442 0x63c44580e30865 0x1c1c4cf8221110e) (w 0xf0408f807f08ba 0x11b4531411f8786 0x69c0d781db0f0a 0x63e08c83c30782))) (q (q (w 0x1b940d2c35313f9 0x5640aa8153068e 0x63e0c78119023e 0x63c0f8c6371105) (w 0x47a0c7c88b023e 0xf041aa42a38c6e 0x191c19c43558786 0xc441aa88990b32)) (q (w 0x2b40da4311823e 0x69c41183a90142 0xaec00880df1266 0xefc2cc84e119ba) (w 0x2c0408c818f006a 0x14f458e40ad823e 0xdc405688991202 0xf0c1e0831110a6)))) (q (q (q (w 0x22441518883077e 0x63c3e481cf0c6a 0x47c445803510d6 0xa8c44181190686) (w 0x47c31a8890815b 0x22646ef88a0831f 0x267c16482d701c6 0x23c38687070152)) (q (w 0x1fa41e183c11afe 0x222c01a886b015a 0x38e3278887031e 0x70c1e183c102e9) (w 0xd443580ad0fd2 0x38e07180ef1116 0x2b43f482d70859 0x313a0d3c03510d6))) (q (q (w 0x2eec2e182251bea 0x25c439e889908ea 0x23c3868707034e 0x38c44a82ef1afe) (w 0x1fa408f83c30782 0x17c2071c18f015a 0x1cf43a685b71aae 0x240423587071332)) (q (w 0xf0c1e08bbb1132 0x164411b888b078e 0x47c2d582ef127e 0x69e0c780e31072) (w 0x1fc44c8b650f09 0x11744808087039f 0x222c1e183c10e1a 0x20e411b80ad0fd2)))))) (q (q (w 0x73a151c18f01c6 0x115c22e890108da 0x2a420e7c3c30782 0xec418f8899009a) (w 0xfec5b283af06de 0x1e1442980bd0592 0x21c4d58279058a 0x70c1e8880d00fe)) (q (w 0x22542ba886b0fd2 0x1d3415186ef034e 0x63c11b81cf1332 0x2b444580e31072) (w 0x26c11f006a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,282281160255049905683988545575),(2,3874275668825586860071),(3,8671010163816297185394),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,60486364449180741304786930597185806368),(15,14362820694),(16,1425454),(17,1022662087549966119252370128927),(20,14362001441),(21,1085494515131949201),(24,132506654998701),(26,193),(27,16174784685),(29,82209907429036953385967623),(30,5111711971772808855189187672096916),(31,1085463729074856075),(32,15436800147),(33,109412398870107955571154991),(34,12765628834200420835359),(35,1035908187906162775),(38,15032934415),(39,71946493676246668789299004826024402958),(40,968376734893432967),(44,4746638510285410799007433988112416),(49,92369178402950),(52,86446239720617418101612558),(53,76170813119897923394715680),(55,5111746641951926574232986437550094),(56,1532070),(57,15502671918),(62,121510666362994),(64,878307482668359705),(65,8892168412026620747834),(66,8855148803294063091727),(75,1504246260704862239),(77,87420772114478),(84,1950141105245118478),(85,1012672734756945604285812719641),(86,15033688131),(87,1135035763588563019),(88,4746638510284377502080940688752654),(93,62871116281940435107168392),(94,102266326818931),(96,508960088904695822),(97,65892213201735360400810000),(101,4868253721609369236536256702439450),(102,623992510225402346361575964719),(103,526983834202955827),(104,544757696257681158551681302668),(105,7158057363961396936818),(106,869282149592932502),(107,954879131560116373),(109,96759909064719),(110,1941675),(113,15032934447),(114,76171219006802245734318260),(115,1080950779504091151),(116,9298244508216179687596),(118,4612167956919937654801),(123,1135012671697158205),(124,864753807128240192),(125,202865264607246),(128,132506654728306),(129,1085494517749383337),(131,37782879758955350080094225),(133,87421711687815),(136,3579082722150455705617),(139,118210050777247),(142,8080538682834816122944),(143,933955),(145,14508844018487257410486286),(146,129208118935598),(147,132506654777510),(148,968376734893260864),(149,4746638510285410789952951438008334),(150,1008911880117420065),(151,1080966171660525626),(152,127558852591791),(154,127008761233583),(155,132505111224489),(156,8043618172539943247899),(157,594282250333222840224126910603),(158,810745251450986635),(165,5111746641950376894593562957013039),(166,118208171581585),(167,8265123235304366096417),(168,37783101309060161311834144),(171,87971601760391),(173,123323420671525002857168928),(175,9298167939323516395550),(177,37782326473739374294351901),(180,1013428126678753425),(184,4746623636867140924571928196530190),(186,2730433400723600564246),(187,1035946121862733938),(188,1532018),(189,11843593371688433352735),(190,15436636275),(191,436899743470403601),(192,91280983642259673844105254),(193,132505983885488),(194,13023964328121953173595),(196,14362820723),(199,1884227),(201,4169432588352093552672),(202,1040451923734741107),(206,14362820711),(207,1072128616654514500039738646542),(208,8855148809891133005857),(209,13577312604387119996975),(210,8043748781876269080691),(216,4543799525417410410637930893926417),(217,226505905635360),(218,132506654974128),(222,810744151738220686),(223,711652313672458273),(228,8855139800492855271457),(229,2398346971400487780369),(230,12765583798203610259485),(233,856727051368718126064448798779),(235,106696226850513532960079904),(238,105563720744993),(241,1008911880117485601),(242,123705729695897),(243,8301971691855974490269),(245,8855301933380123099169),(246,4612167953619255418909),(247,9335061360394082050091),(248,14362239043),(251,14508844018487257410519054),(252,309512515282083774287235506198),(253,34155991763773754454695968),(254,1085470326278955143),(255,72846451475293346767110286),(258,166029410197518),(259,11677196303),(260,2312459644815663473041492838440974),(261,194621209362531),(262,873790146729820294),(263,579413972580846621836051963946),(264,873796743799586950),(265,124804368777350),(266,16175128771),(267,873797843311214726),(268,1080969475833340048),(269,16980508838),(270,128658297241706),(272,1794162),(273,1925234),(276,1324083581899038726),(277,1324114368224616454),(279,1040455223343440041),(280,2072690),(284,8633913987295756763182),(286,131955824918609),(287,37783101309053563839152154),(288,123153624744032),(291,15503401095),(292,1414190210337841178),(294,126455515504777),(295,1085494515870302376),(297,15503581235),(298,128103306305670),(299,343044507442738779007729504566237886537760),(302,2170465435547780508135207559380998),(307,17780452848009533727295386665674227718),(308,9335137975471468421265),(309,8855491084563197567006),(310,10994736881380184383498),(311,39881383489863208576787750924763750432),(313,1085496167687954546),(314,71333560175304735051579531),(315,123705729720467),(317,1008911879848075288),(318,126458535329822),(319,16980508762),(320,7464206541237453734074509424951330),(321,109413890572403),(324,1080960127903596646),(325,1013406134097363089),(326,371399845175636509957378228238),(327,9298244509318174343339),(328,8302025741648572702865),(329,58034269075629479643316253),(330,623994323983066653080077697088),(331,127006882013353),(332,963857191877664907),(333,15435980864),(334,94905288935630121780789279),(336,10551929459066727030809),(337,28992864323),(339,107212048482320),(340,131956428898385),(342,1059696320886729280101571313679),(343,1085496714558021798),(344,3579082699059637698577),(345,131953946124400),(348,120410953375858),(349,837768498751094899),(350,8265123215508995792923),(351,792727004046802990),(355,16443154546),(360,240188176272882659873069162527),(364,226506979418144),(367,1292615560454430746),(368,2271877479334687806636249575604240),(372,129208120270962),(375,15705333875),(376,134705409581170),(378,184175781748768),(379,15235178610),(381,16443531378),(382,16980549746),(384,14161436786),(385,27506087995559712257204238),(386,1135035763589070963),(387,1080969475564880016),(388,16443416690),(389,12013690994),(391,1657386792527667271),(393,10671513714),(394,69520097600345405832347763),(396,69520097600345405832421491),(397,9298240003516033982579),(398,15436791923),(400,14429610098),(401,34156102444244243623182365),(402,981902925864427635),(403,7932883666001871388806),(405,69521278376613707965841523),(406,127006076641395),(407,981871590654828571),(408,1085494515601875059),(409,1058473471284396146),(410,132506654777458),(412,138554035830899),(414,118209446469678),(423,8633913994994620162220),(425,119860928594035),(429,124259445153906),(430,19647258389713345988214801),(431,1049462972622454898),(432,91270136619122),(433,36558070272440550529311621302948413592),(435,1794151),(436,8855301948774091194429),(437,878307490923741217),(438,1080992018707652811),(442,1008902534469935200),(444,788217356501565579),(447,64986219916900675764797586),(448,15053052125886106181698),(449,8265019652512937033761),(450,131957033328807),(451,475417035532276995045563179055),(452,34156139369243294849949728),(453,15235244147),(455,871585958248666644077842006032),(456,475425196002960847925284413499),(457,14429839495),(458,11806208973589243486237),(459,27506087995559712257204246),(460,41875550224953371713215537228148113440),(461,116561924391106),(463,9298212941231439978587),(464,1139534415615557826),(466,129203220201502),(467,9298244509318174712016),(468,14430077122),(469,898782251622495135889449558077),(473,8892344074404871291040),(474,995415927595483293),(475,1013426478418247825),(476,8892375602350840627376),(477,810744701695393960),(478,102816351092904),(491,8855419042361449373723),(492,596756919013758955509357436960),(494,71333560143779537324466315),(496,1013424278388080797),(497,1013416579323601041),(498,131955691233424),(501,1080983763846643793),(502,1085466478256726161),(503,1013431426891710658),(505,1013431425616593053),(507,14429708321),(508,1085484072456175761),(509,98967926169768),(511,2069018727022511956627962493747206),(512,1630359),(514,98967590600871),(515,1080982118203474032),(516,123708078530705),(517,623991301078203773051583553568),(519,131955757572208),(521,1085491220019953824),(522,1044962122311319761),(523,1008911880251703329),(524,1085484072120631472),(526,1292591923504832554),(527,1080969473349263407),(528,8892344074953217540253),(529,11142342363015744405542),(530,13356005721448725102683),(533,8296297847301297351307029624668192),(535,12175328519691929477130),(540,128657491845258),(541,15503376430),(552,32342123342418310018056206),(569,1585329197751541792),(582,8892141388778314014750),(585,1135039612953878729),(589,12470512451469814947858),(596,1013430875927601309),(598,708169410360627974135089586208),(599,132506655137965),(600,111225787599529898595065903),(604,4169401050507298209823),(607,1504264402646474766),(608,1925207),(609,10551929462364255281166),(611,309519165813032273038830600224),(619,29319845736432572427624479),(623,3579082717203525926944),(641,9298212957725321977899),(654,37782879876034095910985742),(660,8892285521011236274349),(662,3481963),(663,126458199769116),(666,3481903),(671,27808651491859996669722653),(674,9298172442926029996188),(676,1008911879848984609),(680,8855301932278463569979),(685,309519165923789306921090285597),(687,237499880882190),(690,282282671486287045049010356255),(694,124806650757288),(695,7707909931336695836263705259753531),(696,72544183090809514660061227),(708,3579078222949680152605),(715,13355892871),(717,9298244509318174605513),(718,91282754682837882812882986),(723,1013428124329853073),(740,37783101309053562094067729),(742,309519165923766780676683456544),(744,528181378281776867204016186337521666637856),(750,117660630016064),(753,1135039063399415980),(754,1013415479879106593),(755,968361891486384273),(772,517286689366230118061172669833153459150879),(797,224308023312470),(818,14351864145614343323654),(820,14499438098204019736582),(821,100954161428872561898864654),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(829,3547451),(830,8265127720761850642528),(832,132506655146198),(834,3481873),(835,3547409),(836,123616834470152191827386402),(837,2535585955985303143781221217329166),(839,842260551895662620),(841,87421711704209),(842,126458535796883),(843,4612167953619255377949),(845,3383583),(847,127558852821206),(850,3547423),(851,32342160285461448380203037),(852,14647165183078376472610),(854,215511930290262),(857,3186983),(860,3350823),(861,1080943082922696719),(862,3219755),(864,34458075464564892649193490),(865,19647258394225192691089440),(867,34154552733070276633559054),(869,10403102867),(870,1504255606821888014),(876,3383611),(877,1950091627960090666),(887,3547457),(888,3219811),(890,14647165200672710262850),(891,14429937811),(893,15052993570294320398402),(894,6368958896100940945220405467365416),(895,87421711687819),(900,3481935),(904,9298240005718076661856),(907,3383643),(908,32342160285446053338234894),(910,3514715),(912,1035908187906162790),(917,34156139337732941200875552),(918,1558330689396105298),(921,3383655),(923,1360122824748253201),(926,3416427),(931,1080944184179867760),(936,1040438177221918855),(937,1053922586415644778),(942,15705358563),(943,26296350451642499535708185),(944,53328394534929),(945,32342160285472444234817567),(946,11585118278274758623261),(950,1288065229636452369),(952,4169428057811411148814),(954,3383659),(968,747772004608661836083826647082),(976,8670992149968147800215),(993,202866405539872),(1001,1040438177221984394),(1009,508966138500882464),(1024,127558852591751),(1025,94904624852840169098043423),(1029,864771402066083904),(1035,14315123807345938333762),(1037,1053962170175938590),(1039,1008886590141939808),(1043,32342160285460896812359702),(1047,34156139261156903793066016),(1049,87971601719431),(1053,106662426919046),(1054,1589853135860883482),(1055,16376455337),(1058,87971601793171),(1061,34156102300112013117218848),(1063,14206428078128464511811598),(1154,2974017),(1156,10551947470165694996502),(1157,1292568830941724704),(1158,8264979067335235330075),(1160,3383599),(1161,1585320400517603359),(1167,8855419025868775497821),(1168,2482463),(1170,27505460743210812423012383),(1172,10551947470165694996494),(1173,11142315338119512449038),(1174,13614161041142954975246),(1176,1013406134097330321),(1177,118208171557006),(1179,109962371203209),(1181,2170378777931900061016850704842769),(1183,127558852821167),(1185,19647258394216945615552526),(1186,3121505),(1188,87971601793177),(1189,963850593868234838),(1190,3514721),(1192,1445708812874547232),(1194,2951812344557387202574),(1195,3874280170224311721998),(1196,1292586425543950368),(1199,14429888659),(1200,3416379),(1203,1134987379708313724),(1207,10738720915),(1208,3547439),(1210,127005539819670),(1211,3416445),(1212,3514655),(1213,1932159145617358880),(1217,2892079),(1218,1585335794821455904),(1219,986406526565703814),(1220,842260551895662682),(1221,132506655146182),(1224,14430003350),(1227,19647258394225192422604814),(1228,3383631),(1231,3416411),(1232,1135035207524417638),(1235,96768164479022),(1237,127005338452110),(1240,8486340029205837258813),(1244,16980443317),(1245,842269899086766219),(1246,14508844000472858901004302),(1247,1058442130840871051),(1251,8486340030308973068315),(1255,3481969),(1256,1135030266030686301),(1265,11142315338119445266446),(1266,19647258394225192691040270),(1269,31738066224962816010682402),(1273,1080959577744744497),(1274,1080943079768596527),(1275,14020088508102268911676),(1278,118211594215559),(1284,1288047087694561297),(1286,1085484071449370769),(1287,7084387452663326171179),(1289,720663361889640587),(1292,123709823721632),(1293,1950091627960090650),(1295,1013397337668722827),(1297,13577312604388663763017),(1299,8117553796212875042955),(1301,157786428899360),(1305,10551947470166701637663),(1306,1292566082363932698),(1312,132506654998704),(1317,3579028655864109285390),(1319,10551803340134145040406),(1323,3579082731498653351962),(1324,716156463458951214),(1327,1585329197751697440),(1329,436893149286678560),(1330,3579028655864109285398),(1332,132506655146153),(1335,2951812335760220307470),(1336,1085494518957654216),(1338,596756919013758955509357445152),(1340,3579060207449847095310),(1341,2730433392477196206094),(1344,87971601784974),(1347,1630343),(1349,1562802403186180128),(1350,1728659),(1351,15503999145),(1352,1657386792259428400),(1355,132506654843053),(1356,12765561280205473407007),(1359,4612203982417885093917),(1360,132506990731472),(1361,1288047087694594065),(1367,9298244509318241714380),(1369,123617277192009961460531234),(1370,4612172457219889520669),(1374,12765561280206010277917),(1376,1932106369059225632),(1377,12765709907790410276893),(1379,15503376519),(1385,1657386792527601681),(1386,2951812335760220307473),(1387,981886983818403975),(1391,309512515282083774287235506190),(1392,11946680467),(1394,1228851),(1395,1040438177289199754),(1396,13023964301730452537376),(1397,4612208486017445355549),(1399,237501021814816),(1401,19647258430245742634549270),(1402,4169450606598088638534),(1403,648596970684858415),(1406,9298140883638609731611),(1408,15503450247),(1409,13577366650333239771216),(1413,544757697290793403921059741836),(1414,118211594018951),(1416,7383693401798483610300883088785451),(1417,3579078213603831447581),(1419,309514329630138468605683433504),(1420,127558852821031),(1422,96722588838692842268753952),(1425,132502896582795),(1428,4612208489316651335712),(1429,34458075581661781965504552),(1430,1040455773099180166),(1431,1288112509710237727),(1432,309514329630138465305336471574),(1436,1558304301117038618),(1438,309519165923712737481087778833),(1439,37782916796570231252451357),(1440,123615100291544634567647238),(1441,11806479192865420779552),(1442,11806479192865622130720),(1443,114859759342597481028821024),(1444,11806479192865622065184),(1445,117269494144196338226946082),(1447,122407096840658888262115334),(1449,11806208973589042167833),(1450,122105197422654854925770786),(1452,1085463728873414798),(1454,1085463729074946190),(1456,8855148809893817745441),(1457,8633913992245169733770),(1463,1630361895557619754),(1464,3579082731498653696032),(1465,436893149286367246),(1470,10551947455322220896270),(1472,1360178899908419598),(1473,1657454962584191024),(1475,19647258443765338347929626),(1477,8633913992245169840270),(1478,1035946125889290383),(1479,1035946125889290374),(1481,15503581334),(1484,1008926719497068587),(1489,968382784086392978),(1497,96718677547955175890878481),(1498,87421308977238),(1499,15975150616248928559146),(1501,132506655146150),(1502,8486484144393913065499),(1503,15503589551),(1507,131956832125040),(1508,86871082655759),(1509,15503589422),(1510,1657386792259026961),(1513,1008911880251637793),(1515,126458199785502),(1516,8855274911783164182555),(1517,1585335794820972573),(1518,1504264404458881038),(1520,864777994169081871),(1527,788217906391597191),(1529,8634085138376321482785),(1530,37783101309053013345042446),(1531,864790096045736000),(1532,7084337941660231131200),(1535,7084391984856363483200),(1540,52594139911488624389079174),(1542,193521630584864),(1544,123159598211216),(1549,1504261105521393734),(1550,1504261105521393678),(1554,968370137823658119),(1555,968361340858089606),(1556,118209446797447),(1558,968361340858146959),(1559,4462655056206179551408873255616652),(1563,1625855543258439686),(1568,8892141388779454971934),(1576,1139543208419901470),(1578,126454441336862),(1583,1058442681200550027),(1584,9298140884736309698590),(1591,675620217716523094),(1594,96768768655499),(1598,129203220398110),(1601,1135039612953428137),(1603,1288055334098952214),(1606,11745280135),(1608,126458200014906),(1612,1134986279256858705),(1613,72846414644858892733243558),(1617,72541415948638605697663088),(1618,1035946120788467735),(1623,37783101309056312685330464),(1624,87971601817747),(1639,788217906391654539),(1644,873794545648812170),(1645,15570804917),(1646,15570739350),(1647,128658095644851),(1649,13577312604388730609711),(1651,10671579283),(1652,15705333939),(1657,9298244509318241714317),(1669,1012654900665982928595003260938),(1671,842272647530389658),(1682,14429864083),(1683,15503605935),(1685,117658348314654),(1688,86869069873182),(1690,127008022847647),(1696,126458467868762),(1702,126456320385082),(1703,1008926170479853643),(1705,128658296430698),(1709,1008927826593251472),(1711,8043645193034236928064),(1715,8486367051903113371681),(1719,1035926881885814886),(1723,968370137823658123),(1726,1085463728873414795),(1727,1504242962169978911),(1729,1008893184392421391),(1730,11806425149670160719904),(1732,197919140020263),(1740,86441553675605619815735313),(1742,1035946121862733958),(1745,309519165923789298674753200160),(1750,10551929449170115747865),(1752,788217906391629969),(1754,117570471193471488694116358),(1755,16376537319),(1758,96218610016398),(1760,4169401035662884593686),(1770,9298140900131283918875),(1771,2398346971401226027025),(1774,12765583798204147130397),(1777,8117526762517664342156),(1780,127008761045097),(1784,1927623107913670682),(1785,14020088509750865256508),(1787,1085491220019667089),(1788,38884381549102805915778324874065657998),(1789,1080969470195408960),(1791,87421711761561),(1792,131957033582760),(1793,864770297587687439),(1794,11585037196439035723823),(1797,37783101309038718284464145),(1799,4612194984013112664081),(1801,126458870521952),(1802,702645114417717281),(1804,8855419025868774957083),(1806,37782510941170765541007377),(1811,37782510941182860168790047),(1820,8855279415932480438384),(1822,1139543212379734221),(1825,10551803340134145040398),(1826,1080980472493310064),(1827,131956831314032),(1830,8855491099955487432747),(1831,708177872841491411418101317646),(1832,127005002678318),(1835,837756396002205711),(1837,32342123342433154566053902),(1840,708172432674942803185632542751),(1850,157787502682144),(1853,1562831538096660506),(1854,1562782060006031383),(1856,126456723038272),(1858,810742502202146832),(1860,9298239962829606887517),(1869,126458468679770),(1870,138553901891708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c0d3c0ef1725 0x2b43f481c3009a 0x20e4445803510d6 0xa8c352818f01c6) (w 0x13608f81f109b2 0x22e04581470331 0x2b602680f11a15 0x2dba071c38b02f1)) (q (w 0x1c242968d7f0afa 0x220208fc4290e36 0x1bfc405418f8462 0x17e20e7c6930216) (w 0x83c0c741f187f2 0xea20c7c5ab04c6 0xce2107c86d0bb2 0x8cc19982798b42))) (q (q (w 0x193c43842a38b42 0x2fdc2ed83a8858b 0xa8e107886d0546 0x15246588833064d) (w 0xc460d781e3082e 0x27ac3f3830f012d 0xb34169850d0722 0x17bc32c865b031a)) (q (w 0x273c4bb861f0676 0x1c9466d863f1332 0x16443e387230e52 0xc443f18b3f0a9e) (w 0x113c229887d1bf6 0xea427088730baa 0x2144151831f09b2 0x170c43688090ca2)))) (q (q (q (w 0x220409282ab0aea 0x14c1ff420f841e 0x292c0628025081a 0x23c25c8dc10182) (w 0x662029c04d08d6 0xacc43242a39216 0xb4e04a81ac859b 0x1f9a187ca35032d)) (q (w 0x6fc3d387830372 0x1fac04087a88373 0x6fe00c83828103 0x3022188c149061d) (w 0x54c008800b0d26 0x1bfc4b34153821e 0x1a218fc6930216 0x8c447c40699242))) (q (q (w 0xcee27087b88667 0x821aac2e70a51 0x914133438b92ea 0xe541d78b5306b2) (w 0x99e02686ef0cf6 0x3a221c8c36711d5 0x1cbc1cac54b0c8a 0xd443e836904ce)) (q (w 0x237441480bf01e6 0x6dc0b688650266 0x5943fd815d0fb2 0x1a6c391839484cf) (w 0x4cc4788267032e 0x1fec0ae87d9036e 0x233a0dbc64f02ca 0x390a0dbc1b709b2))))) (q (q (q (q (w 0xd6436f897901ce 0x1fec09982231c9a 0x5b41b487d910ca 0x5740b2887d0342) (w 0x6dc19d415d8042 0x25d40ae86371162 0xe4406f80d9006a 0x3934047828c81bf)) (q (w 0x101c32782890042 0x4411086371162 0x1bf20aec57510ca 0x19ec1d783ad048a) (w 0xb244f241658dde 0x8f405b8e4d011e 0x298c03180210146 0x111c221832d0512))) (q (q (w 0xfc41b98507084e 0x23e41da88cf0c9e 0x136427083a9099e 0x101c43e864509ba) (w 0x18dc45880350942 0x21940ae8bd90442 0x37c00880190016 0x18e0c883910aea)) (q (w 0x2ca439786050db5 0x39343ec8e8917b6 0xdcc467802102a6 0x23e443e84d90512) (w 0x193c13f80350232 0x1fec11086371162 0xe442ba84f300c6 0x105a031c65310ca)))) (q (q (q (w 0xd442284e109b2 0x6bc06f86371162 0x23c2031c22100c6 0xc3450d40a3983a) (w 0xd0c3978369027e 0x2842a682b3059a 0x233c3ec891f0552 0x37fc0d781e1035a)) (q (w 0x2c06a884503ca 0x3f403188c10022 0xd82050c0fd0d96 0x7242a540d5846e) (w 0x76c6d840df923e 0x14344a88b4481fb 0x37e06f88ce82bb 0x5b608780d502ed))) (q (q (w 0x54c0b68d351c8d 0x22c431b831282db 0x37a0b6c16d036f 0xda46f8894d09b2) (w 0x1f6401a813f06a2 0x2840b6810f1182 0x39346eb41c980c6 0x18dc06a82230042)) (q (w 0x1e5c0e488b1178e 0x21f40e3835106d2 0x5b43dc87d9006a 0x7a44b741c78142) (w 0x37c44a680df038e 0x28401a810f06d2 0x5b43ec813f06a2 0x2192050c0631182)))))) (q (q (q (q (q (w 0x2860db80a10dee 0x28a06fc4db1161 0x23041f0822308be 0x21c3b686a10e12) (w 0x5e41eb84090f2e 0x2843fd80630032 0xcca051c03510fa 0x34945e3413f86e6)) (q (w 0x4fc1ae80211a4e 0x1fec031886507ae 0x7d443e81af0142 0xc2c05181f30f2e) (w 0x349c01040a382f2 0x1e5c1ae8020827f 0x22c420381691726 0x4400c86371c8e))) (q (q (w 0x21f405180a10ff6 0x21941eb8373006a 0x21f403180a10ff6 0x18dc051416d806a) (w 0x6dc37b88b0836f 0x214151416d82da 0x2163fd802113e6 0x984332823d0075)) (q (w 0xdbc065866d0d0a 0xd74194834d0d42 0x844f980851b32 0x237441480bf1726) (w 0x219401a887d1182 0x18c05087fb07ae 0x4420387970f72 0x191c0518e47009a)))) (q (q (q (w 0x22c40b4816d11f2 0x13b405180190c6e 0x7ac00c84088077 0xee05080350076) (w 0x21631b84d91161 0x23040ee82930665 0xec3ec80a100c6 0x28e01a808501be)) (q (w 0x2fe2148b1116dd 0x32e0cb808b0159 0x1fec3ec8ac30665 0x88c47880a10076) (w 0x37e03188c1010a 0x23c077830b0715 0x1c7c3528b7d032e 0x38643ec88c101be))) (q (q (w 0x2d8404280630ff6 0x2f1c01dc0a10076 0x44e089817681bf 0x214051803b01be) (w 0x216026825c8077 0x19c2051c04d0cdd 0x13437a40df809a 0x5b6026881682d3)) (q (w 0x19920dbc04d0df5 0x13433441c7809a 0x76e0268b4e8393 0x36d20f0c04d1681) (w 0x13402741f3809a 0x8e0268022809f 0x56a0fac04d0701 0x88c478404d809a))))) (q (q (q (q (w 0x9761a8801e82b7 0xac209cc1910271 0xd40e741c18382 0x9862108412839f) (w 0x218a12ec40b04b9 0x214443288690b9a 0x72e0e5802084cf 0x23ba13fc4cb19b9)) (q (w 0x2c345b142898c6a 0x30a411a83010012 0xae4037428d8446 0x375453d406f891e) (w 0x2245b942b1815e 0x88c3cd8c99015e 0x88c03742cd863e 0x1f7416687ff011e))) (q (q (w 0x1ef446281d50b12 0x123c15c802111a6 0x21a414684d909c2 0x220408d8179099e) (w 0x2684400406f806a 0x1bc45a863911de 0x49a037ca870bd2 0x178420c4127846e)) (q (w 0xdc5ae83dd09a6 0x2c8c009827105ce 0x1bc13983211076 0x18e445a88a30442) (w 0x255c2f8403791de 0x18e445a406f925a 0x59c0aa80f68573 0xc0626c825c859b)))) (q (q (q (w 0x91612282870d81 0xae2143c223006d 0xc0428481af0766 0x228c057811f1532) (w 0x23d447788c510d2 0x88c14380210a06 0x24ea08fc1790ffe 0x21a43ee80f715fa)) (q (w 0x98215cc88105aa 0x228c15c830183be 0x1f7407b86a68573 0x1e6c6fb831f0a12) (w 0x84281811f0572 0xd411188f5050e 0x47e462817910d2 0x1e92143c10f02ed))) (q (q (w 0x1ee215cc7e50542 0x70c0dd88cf07c6 0x1fec44d81a103d6 0x92432f41a190fa) (w 0x283c43d41bb86ee 0x21440e187e483d7 0x1ffc0e188808493 0xc2e31b894a8387)) (q (w 0xc7e28689591251 0x1c8431c84d91295 0xcb60da83a88643 0x8542cc833101d1) (w 0xcc610a832c81d3 0x29a081c2ff0205 0x28a053c3b10242 0xfac22d412181e2))))))) (q (q (q (q (q (q (w 0x52442842ff8cd6 0xb8c5e9435190e2 0x13643d742e385ca 0xd4e1a984ce85cb) (w 0x1f1a1aec46f1cb5 0x71670a8783038a 0x232a1b0c4e1082d 0x92442d436f9ace)) (q (w 0xd8601a83608493 0xd820e1c1c311a5 0x63c43d436189b2 0x2e4128804886ef) (w 0xfdc1b040b9816a 0xd86179802084a3 0x632058cd830161 0x12407580b700b6))) (q (q (w 0x2d521c0c0090022 0x7f4010438b83b6 0xe46574898483fb 0x7ea1cac2570041) (w 0x12cc6f143a38b22 0x1de03b8a0d152e 0x1d1a1d9c90d116d 0x3459643bf80c6)) (q (w 0xdbe31c836e801b 0xad21e0ca3310e1 0xa721e1c2b70ae2 0x242434e896104a6) (w 0x25341564253834e 0xf161298020855b 0xf1e5c987a11355 0xf462ba85650875)))) (q (q (q (w 0xf4e2b385690bd9 0x1321eac22310f5 0x265a1edc34b0ce6 0xd341a5822b16aa) (w 0x1bb44a6804c87bb 0x28c35a83dd168a 0xdcc07980ad0392 0xf7609a80208393)) (q (w 0x2d121f1c4cd068d 0xf9e373872307b6 0x1964d5806516c5 0x2e4c51580ef149d) (w 0xb5c02743f78a3e 0x821ffc021011e 0x143c29f440b991a 0x25dc304829c8827))) (q (q (w 0x1b9c37486d90e2e 0x3cc090441986e6 0xb5c047806e8243 0x109e1c980208843) (w 0x37e24d80df0e25 0x2d145a480c70489 0x2584373829d06b2 0x5241b9869d0d36)) (q (w 0x7d634481f4818f 0xea2122ca2b0331 0xd6610a8aa10baa 0x234c3cd8dd50ec1) (w 0x21c0538a08885b 0x1a1c5a487810f4a 0x72a053c6ef0d4a 0x22dc1d9825306e6))))) (q (q (q (q (w 0x72e1c7891310b6 0x10b40e580a70e5d 0x121c0da82c909c2 0x190c1ac845f0836) (w 0xfe2053c637003e 0x18dc00f835909a6 0xea2053c0a7042a 0x1a415a41cb842a)) (q (w 0x841008bc91616 0x101454b82e709c2 0x1134164824b1372 0xfa40da8e3d0892) (w 0x8942cc81910396 0xbbc34083051776 0x26e41274069814e 0x72e2cc80310206))) (q (q (w 0x72c1fc84d30829 0x3320e5c2150b32 0xb9e4e880f709be 0x265a158c08f0561) (w 0x72c182435986e6 0x1a605382ef00d2 0x82053c2c70c7d 0x93c585813705ce)) (q (w 0xc410080a701ca 0x29041648cf3074e 0x8c41118aaf07d2 0xbec53840a78b32) (w 0x166c05384e11b6e 0x29e11882230322 0x1e0442c80ed10c5 0x6d437782c91692)))) (q (q (q (w 0x10b4489839b0e5e 0x117c60880590926 0x8540c88231014e 0x93a02cc0690446) (w 0x1a40188103066a 0x29d406640a780b2 0x18fa072c9d101ee 0x16405383f90612)) (q (w 0x1662cc821500d2 0x1a64b88205009d 0xc0c4b0860f1005 0x39c51984290d3a) (w 0x11ac0c8886511e2 0x1d1400e40a78c86 0x8dc10d401d8d52 0x8405383ea8207))) (q (q (w 0x7414040a78206 0x1b9c12d834d0696 0x1a6c0fb82a3139e 0x24a423182d70d42) (w 0x22dc1d988cf05ca 0x360c42d881d118e 0x6440818021014e 0x62427080590aea)) (q (w 0xecc32180b0803b 0xf5c0738a4a814f 0x23c03440b18322 0x2c416b81fb0ace) (w 0x8405389130e5e 0x16400e81910206 0x94c103868a803b 0x11ac47c886506e6)))))) (q (q (q (q (q (w 0x5ec58e40a787d6 0x234c467837304a6 0x2c642d888d116e 0x16442f882c9177d) (w 0xf1c03f80c082f7 0x24fc09882ef07e2 0x1ca44e783ff02f6 0x2194286854d0e5e)) (q (w 0x2174402885910d2 0xc7c12982068263 0x7de46088f9036b 0x69e0a481a714c9) (w 0x69c0108e751465 0x2b4046819a834f 0x244a0fdc14503c2 0xdcc58e86ed129a))) (q (q (w 0x69c44488c5040b 0x29c0c4813103ee 0x7602c801d0162 0x94c010856502b5) (w 0x4bc235857511f2 0x37a401040a787d6 0x1a243c882e90326 0x2d1c1be826d10c6)) (q (w 0x25dc58e808b084a 0x1bbc4b886a50eea 0x1cbc39187250416 0x18ec2a686f10d7a) (w 0x219428680010d5a 0x215442e880510d2 0x2992000c5750322 0x23d2098c14901de)))) (q (q (q (w 0x4c411183d1036a 0x81446040018002 0x442c8889118a 0x7411880b1014e) (w 0x25142b7400180b2 0x10a426b401d8a9a 0x11430580be80b3 0x1ed2053c99f0e7a)) (q (w 0x29c34e80cb09c2 0x142c0b481b70e8a 0x354c46a882100b2 0x5242f48635063a) (w 0x198a02cc46108ca 0xeec06e862f073a 0x841798dbd16b2 0x1fc04787d504d2))) (q (q (w 0x29bc284850f0f26 0x224c21482d115aa 0x1640a486351aa6 0x16632b86431a9a) (w 0x7fc62f895f042d 0x8405e8393060a 0x5fc04782c90f26 0x1fc31a8b491126)) (q (w 0x1434345801f0832 0x52414483731c4e 0xeea02cc0591a9a 0x1742053c137141a) (w 0x25dc37389bd038e 0x1a7434d857f07fa 0x2ea058cc8702ea 0x2e3c5c684cf005a))))) (q (q (q (q (w 0x3ac03c848f031a 0x5dc27083a916e2 0x51c0a180b101de 0x395c09587190266) (w 0x20c21480a70042 0x1e04111827310c6 0x217442a845f08da 0x21a42868861100a)) (q (w 0x8c403584d300fa 0xff41c5402d8322 0x395c04b804f0332 0x1a94402885d0322) (w 0xfe417980a68107 0x9cc43180ed0f02 0x2d1c04180210446 0x1c94377899912ee))) (q (q (w 0xb42a6872f0e46 0x21540c8806b09a6 0x8c4434850d10c2 0x28cc2be841c805b) (w 0xdc01085030562 0x8c411188ef11ea 0x3a143c383548107 0xcfc1af4097826e)) (q (w 0x29c2fd8c9b1322 0x9cc00f809705e6 0xd340dd83da812f 0x1edc4b089770e46) (w 0x1a6c270882511b2 0x28cc56f87190d3a 0x5fc04b8021011e 0x7c111850d0292)))) (q (q (q (w 0x2c6077883c814f 0x29c22f8b310a9a 0x7c26982230eba 0x20c1b98e270a1a) (w 0x402c802d0292 0xb40008d40805b 0x117c236809680b3 0x29e1fc80968107)) (q (w 0x4e205dc8890f16 0x3ac5258133007a 0x2ec05280870402 0x9cc0c884e10106) (w 0x13843d6403d897a 0x2ee45c881907b6 0x278c11381e10099 0x1b9c34d89110332))) (q (q (w 0x59439780bb168a 0x98c4f282cf0596 0x44c01e8021011e 0x206445e807d09a6) (w 0x8c446283731172 0x88c45f875d10b2 0x1ac016800100b2 0x40c880590462)) (q (w 0xf63218288805b 0x28cc34d82d91c8d 0x297c0588b3080b3 0x1434723807d88d6) (w 0x35340a4803d06e6 0x24246528044807b 0x2c616c869b0e2e 0xe4c6a68e471aa6)))))))) (q (q (q (q (q (q (q (w 0x2ec02c80208177 0xb4000803d1a9a 0x46a08001063a 0x1667138e9c807b) (w 0x61205dc03d0445 0x14340a8854d0aee 0x4bc431823110d2 0x2c205fc86110ca)) (q (w 0x2c647a88f9051a 0x23c40e98e7d104d 0x143403e81490322 0x52411880b106e6) (w 0x1594474407d817e 0x1c241e1866b0afe 0x28cc04786a10a6a 0x1f605f807d0042))) (q (q (w 0x1f400f823100b1 0xb400080bb017e 0x16bc2c04059807a 0x1d5c3a681650e66) (w 0xfd4511822915ea 0x28c0b686b70b26 0xb6c16e842103e6 0x1f60a08145105e)) (q (w 0x28e04683fd0181 0x1c8c08683db0f59 0x65c579869b05be 0x2c61b988b91032) (w 0x37c405dc94d1819 0x28c03e80b101de 0x145c41782dd05b6 0xdcc00e85c50a36)))) (q (q (q (w 0x230442c8231118a 0x22f440c88b907d6 0x16474d8223117e 0x76000802d007a) (w 0x740008e130445 0x6dc23481b0805b 0x97c492867305c2 0xd2c1a685130a22)) (q (w 0x20740fc8827061e 0xf61b988b7118e 0x31c55180a70f19 0xaac27087af007a) (w 0x22dc463888d10b6 0x12f42f488cd0766 0x98c0638310807b 0xdcc01e8021095a))) (q (q (w 0x644269823111a6 0x1d7445b88c710b6 0xf6465819d119a 0x249414e82dd1655) (w 0xe5c34e825f12c2 0xdcc48481f9061e 0x11406480de80b3 0x24a4045871d011a)) (q (w 0x16407780c71be2 0x234c1b9823f0a22 0x12f4463881d0462 0x233c0ce8d4f116e) (w 0xb44668e13007a 0x7442d88cb0766 0x9fc19c40018002 0xbbc2c38645003b))))) (q (q (q (q (w 0xbbc340802d8b32 0x201ec2210c9e 0xfc407d40458c9e 0x16649f813502f6) (w 0xb5c258804f0ead 0x201442e80590042 0x5442848506809f 0x2d8c2c883e300c2)) (q (w 0x24fc09a89ab00ca 0x1fc72b8021046e 0xbbc3228869009e 0x21940c8804510c6) (w 0x624000803d025e 0xb201ec0010442 0xb600081890c9e 0x13e36182c901d1))) (q (q (w 0x202ccbd90489 0x3dc0eb407d8c8a 0x22e28483b514be 0x17c447280690ead) (w 0x23604782d7098e 0x250c283807f00c9 0x1f641648161076a 0xdcc1fb8c7501de)) (q (w 0x18c4d08747068e 0x18e11b859f0aea 0x1fc4d580651bf1 0xf8c031808b0182) (w 0x8dc1c9813507e2 0x162031c59f05de 0x1660c88509076a 0x6445ec8e890489)))) (q (q (q (w 0xefc2038ac68117 0xa9410f83808147 0x127472284550bc6 0x58405b805f0a0e) (w 0x126004804900da 0x72202fc3e30b1d 0x894427806d81e2 0x1241b6850700be)) (q (w 0x12c0b084e10f72 0x107c02c808b0146 0x39341b989e50592 0x15d441488dd1342) (w 0x23c2cf82ef151e 0x1f402280630042 0x126000803d005a 0x84024846b0119))) (q (q (w 0xf4000859100c6 0x126022807d005a 0xb2c643869b07cd 0x12c4f2806d059e) (w 0x23e405187b906e6 0x15d441488dd1c9a 0x1cbc6064059811e 0x2342b3806900bf)) (q (w 0x23c02c846b05ae 0xbbc49f802109c2 0x6409a839480b3 0x12400783c9002a) (w 0x1f402282ef00b2 0x624016803d0002 0x912016c0010442 0x7c201ec191138e)))))) (q (q (q (q (q (w 0x1c846be82f301ba 0x70431a80458f26 0x12cc27f8b8f01de 0xcdc06b40498a12) (w 0x1d4283818b030e 0x1f5202cc43102c2 0x16201ec03d0a3e 0x1141cd80a50402)) (q (w 0xf202cc72109a6 0x23bc02c8045010e 0x12431a84d30322 0x137434a839309c2) (w 0x116000802d0c8a 0xc641a3824d016d 0x85c2648a268093 0x1246b784450236))) (q (q (w 0x1e450681f11906 0xed43c982c907f2 0xdcc01e8dd713ca 0x18d46a988ef04c6) (w 0x134c1cd864f0d2a 0x114010808f09ba 0x401686451a9a 0xed2022c02d063a)) (q (w 0x33740de404989ba 0x141c2648e0104e2 0xe6c2188dbd0586 0x1374049816109a6) (w 0x1e4c164804900b3 0x171401e8b3d105e 0x11ac32288ef06e6 0x1c843278d531c8e)))) (q (q (q (w 0xf634a86350726 0x1f5428482c900b1 0x17142ad8caf105e 0x1e4c32288ef06e6) (w 0x193c6a9803d010e 0x1a546a683930e42 0x391c23586350002 0x10ba01ec045005a)) (q (w 0x1c0c52f8145087a 0x1cbc0cc892b17ba 0x1a6c48889990046 0x23c16b82d900d2) (w 0x2354410803d0042 0x353427986351c8e 0xc74000802d008a 0x884016817d005a))) (q (q (w 0x193c177402d8002 0xcc201ec599127e 0x233413189e50592 0xf40108d830c9e) (w 0x64432288d306e6 0xf6016885b0002 0x188c58181f50bd9 0x24fc32d85910c42)) (q (w 0x193c46682ef0e22 0x1ba44bb88c7103a 0xdcc58e86eb139e 0x216c000864511a6) (w 0xb4446803d119e 0x24ac32788cc808b 0x1140108d8305ae 0xdcc58e86e71222))))) (q (q (q (q (w 0xf4467864511a6 0x223442d80010322 0xb47098189005a 0x72a000c0010442) (w 0x58a01ec64305de 0x11657585150c0a 0x1262ab8a190911 0x23a202cc5270a0d)) (q (w 0x18e45e8bbd1672 0x23d43eb8765117d 0x1d6116802080db 0x8203cc2350041) (w 0xb04010407d813a 0x23617680208117 0x82049c2370041 0xbac01040998132))) (q (q (w 0x28e1558306813b 0xc52052c9bf0041 0xaac18c40a78556 0x2fe62080208163) (w 0x82060cbf90041 0x336401040c798ea 0x32e49880208193 0x8206bc93f0041)) (q (w 0xaac19340dd9a6a 0x3a66bb802081bf 0x932075cb230041 0x8bc01040f18556) (w 0xfe01f802081f7 0x82086c2b30041 0x26ec010411b869e 0x4be09d80208257)))) (q (q (q (w 0x82098cccf0041 0x309401041358516 0x4060808020826f 0x8209cc2af0041) (w 0x4f4010413b86fe 0x5061ba8020827b 0x8208bc1170041 0x2e2c010414386f2)) (q (w 0x51e1558152828b 0x8206ac0d50041 0xdc01040fd81fa 0x5261468020806f) (w 0x82093c1270041 0x2fbc010415385c6 0x40e081802082b7 0x82041c0830041))) (q (q (w 0x25c01040bd817a 0x860328020812f 0x32014c2510051 0x224037400d8ada) (w 0x1be5458b3880cb 0x202022ca9f0089 0x43f2408189da 0x26120b0c03510a2)) (q (w 0x5820b1c6df129a 0xf620b4c0350492 0xdf4140416d8a1a 0x77c1f041758b8a) (w 0x11bc2d6845882ef 0x5ee39b8ad30112 0x57a07ec15901f9 0x1e6a0beccaf0442))))))) (q (q (q (q (q (q (w 0x2eea0c2c8f502f6 0xa620c3c213041a 0x10ec11c818b89da 0x42c56b418d8126) (w 0x7aa0c8c11505a6 0x1bfc3e84193806a 0x5d20cbc549103e 0x104400241758652)) (q (w 0x61e10a8186834f 0x144c28881a70d85 0x27dc25882630712 0x1f743e787d70b8a) (w 0x124406741a785ae 0x1b41cf8abd0cba 0x49414d406d917e 0x496327815e819f))) (q (q (w 0x2c74376894d14be 0x1ffc1b986350fee 0x43f587fb0fe2 0x33c321803502c2) (w 0xc7c16240cf8446 0x2f8432188810363 0xd43f388731bf6 0xe920dac0cf02d2)) (q (w 0xb5c32187ff162e 0x43fd87f108d6 0x33c01a8169036a 0xd40398e80819f) (w 0xd442288870836b 0x14c3f141b7806a 0x191444080538b8a 0x2f8453c8635036e)))) (q (q (q (w 0x21cc43d8dfb036a 0xd4404887d0fce 0x40c3fb41bb819e 0xd40dd80010c6a) (w 0x18d45e587f6837b 0x9ac1b9882f0592 0x11ac0b081bd0ffe 0x6ec00087fb0fe2)) (q (w 0x162a0dec035019e 0x1fbc60d83f10746 0x26640c082250c8a 0x18d43fb82d91222) (w 0x6f41318da30ffe 0x1fec3f887f908d6 0xbbc0b081bb0002 0x1d8a0b0c0cf006a))) (q (q (w 0x21c428681510af2 0x21e411888810442 0x21cc43d8dfb00e6 0xd4000885110fa) (w 0x5f20a8c161019e 0x1fe411887ff06e6 0x1f943f387fb0fe2 0x584067803502a2)) (q (w 0x2f8411081b682a3 0x4439887b1bf6 0x5440b080cf006a 0x368c11887fe82fb) (w 0x1f9c3fd87f10ff2 0x5840a8817d0fca 0x4ea067c035019e 0x25346f88133151a))))) (q (q (q (q (w 0x21844778373181a 0x6d45c783470c6a 0x33c08c84270c86 0x62406781190876) (w 0x24cc03f8b7282a3 0x22f4195842901c2 0x4ea0b0c119171e 0x4ee08c8695130e)) (q (w 0xaa431a81611aa5 0xcac07089330132 0x5445c783470276 0x3740678119084e) (w 0x41452c40dd819e 0x37606e818881c3 0xd1c049813b0655 0x62409dc4270232))) (q (q (w 0x37606780dd0142 0x3740c481410275 0x380c4aa40dd819e 0x10a43e381cf083e) (w 0x64c32288710646 0x37ec428864310f6 0x380c5c04141806a 0x73c4b88347083e)) (q (w 0x11452f87c70e5e 0x54601a88510a1a 0xe6470781cf0f05 0x544438864f10f6) (w 0x21446fd81411102 0x33c08c80dd006a 0x30344d882ac8283 0x4cc4888159056a)))) (q (q (q (w 0x24cc16c822506a6 0x2c443083470072 0x18d408c8041014e 0xaa42a7415185ae) (w 0x1fc054872f185a 0x2c0408c89871266 0x50416b80cf02a2 0x2c644cb416181ba)) (q (w 0x16440b0814701ee 0x191432782ef1522 0x24cc03f80a90eae 0x2c0416b8035130e) (w 0x46406e814102a2 0xaec1a14151819e 0xd1c1a9838504fe 0x2a402f41618232))) (q (q (w 0x584673893300fe 0x157a02fc2d70232 0x54402f41618152 0x62406780dd0282) (w 0x30b420f80a880bf 0x391a0a0c11900fe 0xd6447c415180be 0x1fc6168645083e)) (q (w 0xd443e89871266 0x2da0bec0a110ca 0x4cc02b8df112f6 0x5344998551123e) (w 0x21f416489f5185a 0x5820dac1190142 0x1f620ddc2a90d76 0x6d40dd814d1626)))))) (q (q (q (q (q (w 0xd4c1f884e1126e 0x13743a3817d1182 0xd1c11281511602 0xd443e80dd0232) (w 0x17c06780a110ca 0x2e644f2405f8312 0x1fc32288d306e6 0x21cc42d867d1266)) (q (w 0x2240b04151806a 0x233c16b82a90f1a 0x2e1c0f788d282c3 0x1f4415e8371008a) (w 0xfc40b04045916e 0x1140a3814d06a6 0x18d44658b0102a2 0xb5c067885b0232))) (q (q (w 0x17c467803510e6 0x309a022c18901ba 0x1cc0898143084e 0x109c08e405f8232) (w 0x11408980c11266 0x376067803500e6 0x123c39187171bb9 0x2b5c6af8b8f14be)) (q (w 0x17c3e380dd10e2 0x46408980c11266 0xd40398851019e 0x1cc43c819d008a) (w 0x1cb4074405f806a 0x12f45c78c6f091e 0x1c5c21380dd8232 0x21642868a5f0e46)))) (q (q (q (w 0x37c208ec28710d2 0xb3409989d11582 0xd463780e90286 0x4740a48119097a) (w 0x11414382210462 0x33c08c843b019e 0x476022822281d3 0x2cf429780fd0f25)) (q (w 0x21842e2846b167e 0x17c31c821d1d3a 0x1140748231003e 0x32ba07ec11d019e) (w 0x3a6c43083730a1a 0x3f431c821d1d3a 0x8c400f805f023a 0x4fa02fc04501d2))) (q (q (w 0x45407ecb2d05ee 0x3a402f80930876 0x21c202fc045019e 0x380c72d40e98442) (w 0x21440c781cf083e 0x1141ea8149806a 0x33c01a8dfb00be 0x3a6022803501d2)) (q (w 0x88c43187c30961 0x546118846b10d2 0x8945a485030845 0x1cbc1a386ef12e2) (w 0x1bfc07b4161981a 0x273c6c28b49030a 0x1cbc39486ef12e2 0x4540878257181a))))) (q (q (q (q (w 0x88c11882d7006a 0x3a4067815105ea 0x88c0b0804500be 0x3a416b823102a2) (w 0x37202fc04500be 0x1c8c06487170012 0x73206ec50d0a9a 0x24cc3ec81331cf6)) (q (w 0x3741548099029a 0x8c421488f906e6 0x226c08c82211182 0xd443e8bc70142) (w 0x23c402280cf10ca 0x4fa06ec05f023a 0x45408c8b2d19d2 0x47406e80930876))) (q (q (w 0x2a457740dd819e 0xd4154841f0d76 0x882074c05f01ba 0x42c651411d808a) (w 0x393421484130fb2 0x474460822311e2 0xd443e804501d2 0x33c02f80a110ca)) (q (w 0x260c39b40e981ba 0x54615487970a9e 0x47446084290825 0x39340a886ff0fb2) (w 0x4543a3822311e2 0x219405080dd01d2 0x33c01a805f10fa 0x674465405f808a)))) (q (q (q (w 0x53413740dd80be 0x1c446a78ab50fa2 0x8c44698223119a 0x37411088cf116e) (w 0x33c01a887310b6 0x16ca06ec04500be 0x234c3888b49120a 0x394416482590462)) (q (w 0x26c06388cd0ab2 0x46440f8007165a 0x354049843b022a 0x33c01a887310b6) (w 0x1e06e804500be 0xb5c5a489050085 0x22dc11188cd0482 0x1c42d80450442))) (q (q (w 0xd402f8873119e 0x269c03e8746800f 0x1a022c0a1018e 0x31e18e805f89b2) (w 0x7941f483df06c5 0x56402484a90aae 0x102a024c1df0a4e 0x136418e40cf822a)) (q (w 0x3a6063822081bb 0x1e0c43d8087036d 0x672043c0350fce 0x8c412e411d80be) (w 0x3a408e886100be 0x4540ad411d818e 0x30e70580c282a3 0x15140598937057d))))))))) (q (q (q (q (q (q (q (q (w 0x7a4070805700c2 0x1c82059c09b026a 0x5440adcc27033a 0x4c60ef82770262) (w 0x47209bc137184d 0x136400f41518192 0x21840bec63902c3 0x2ce09e80b2831f)) (q (w 0x87474e80c3178d 0x1d741ad80b309b2 0x8c40c78035052a 0x3a4111811d0262) (w 0x30a059c007018e 0xec10e8e9d0196 0x2cc0a88113021e 0x4c41188295031e))) (q (q (w 0x88c074811d006a 0xc82059c007018e 0x30e00780150032 0x1f9a059c0070166) (w 0x31e01a88510782 0x1041a985970655 0x88c47440e98232 0x21e443089b11096)) (q (w 0x7c18e8bc70c72 0x7a4204896f0bce 0x1c08e80b3006a 0x1e0c70187708263) (w 0xd420f887d10f2 0x1e042378064827b 0x3a418e406590c2 0x396c474822301d3)))) (q (q (q (w 0x1940448049117a 0x11bc0598035083e 0x4740be81310f26 0x90c61b4049800e) (w 0x2f3420680271b12 0x1bac4cc89cf097e 0x26c46c289970dce 0x4f401a841f0092)) (q (w 0x5f409887930112 0x5f447580b3000e 0x9e00380c3000e 0xd4204810301ed) (w 0x218a024c027000e 0x582032c78102f6 0x40e00380b38c6e 0x393c3f782930f7d))) (q (q (w 0x634077807f0336 0x1a6c26c801f0876 0x10240248b1d0dce 0x8841118073006a) (w 0x1c01381030462 0xbc0c5809e8093 0x12402f843b031a 0x1c01381030446)) (q (w 0x1a6c73087f8805f 0x36145c386e704c6 0x8c407b404985ae 0x14d40bd409f806a) (w 0x1a4350870d0eae 0x217415c878110c6 0x1c3425f40ef9792 0x36b43d8877700d2))))) (q (q (q (q (w 0x8c40c2411d8986 0x14d438486e71692 0x474350869b139e 0x882077cbc901de) (w 0x82443d411d8206 0x21443f38be110e2 0xcbc0244131806a 0x3614373869b0572)) (q (w 0x7c20484ed013e 0x88c08e813100be 0x9c2ba8103000e 0xd743fc4049805e) (w 0x2f243f287ef0ef6 0xb5c02484ed01de 0x7c111811d0262 0x1c017810300be))) (q (q (w 0x652017c0270aea 0x9c04982210506 0xf1410d88f88093 0x9c04980491182) (w 0x1fec432803510fa 0xda47024049805e 0xb2c16784090006 0x48c427859d16a6)) (q (w 0x23c44b085350dce 0x1a74350869b1c9a 0x18dc07a82a10446 0x1364276801f0f72) (w 0x23740138575000e 0x1fec432803510fa 0xe017804901ce 0x3640b780611ca1)))) (q (q (q (w 0x32c09a80990442 0x13a41f78290805f 0x1b447a404989c6 0x25dc4e781a71096) (w 0x1ba437586d90e2e 0x99c14a8d850dce 0xa4404f85090742 0x136427184e9003e)) (q (w 0x102401780490446 0x1c0138575006a 0x3f2017c1030006 0x24c21d81150232) (w 0x21ec237814880bf 0x26601a878310e2 0x79c1b1815501a5 0x69a065c1df07e6))) (q (q (w 0x1940c2884b00da 0x266438b8977139e 0x1ba437589110db2 0x32c07b8d850dce) (w 0x13b400f80990462 0x17c26c84e309d2 0x40c017811d0446 0x9c2ba8007006a)) (q (w 0x1a5c199402f8006 0x1844788e5104c6 0x18dc0488a1f0446 0x1f64460801f0e8e) (w 0x102402485a71066 0xec432802703d2 0x17e001802f000e 0xa7c010814500cd)))))) (q (q (q (q (q (w 0x3404d80a507f6 0x46410c874701f6 0x24c21d8045022a 0x1c01d8027006a) (w 0x8602f8003005e 0x375c22f817706d1 0x88c4788e4d1cb6 0x1aec08e88c10166)) (q (w 0x17c3cb8021083e 0xc017887d10ca 0x228a001c007006a 0x212c010c23106e6) (w 0x7c26088970c6e 0x215444d83dd09b2 0xc1e783c910da 0xe01a8007004e))) (q (q (w 0xc003c6370051 0xc2608028804f 0xee084840a805f 0xc014803506dd) (w 0x17e20485e4808b 0x1160018035008a 0xd45e984ed0371 0x337a032c00300c3)) (q (w 0x3fc108800d025e 0xec5968153013a 0x24c5e5843b027e 0x105c032804504a2) (w 0x2cb2006c003006a 0x91c128834105ee 0x105c0328045004e 0x53a01dc003006a)))) (q (q (q (w 0x1b1439e80430442 0x98c01d82250302 0x34124802f17e6 0x68401382310386) (w 0x19402f8003006a 0x20ea006c003006a 0x2524540896f00b6 0x73c0ea8196805f)) (q (w 0x9ec0f181730d26 0xee0d78833005e 0x3240698ae70161 0x37fc0aa81051502) (w 0xec09685491962 0x2d201dc1af006a 0x18fc12a84e3076e 0xedc2a280b8808b))) (q (q (w 0x15c022830905fa 0x25bc41d80911426 0x20cc01784090092 0x6bc006803b004e) (w 0x4540ab40278006 0x113406881551076 0x13b420d848907e6 0xec1f083e504ee)) (q (w 0xc01381af001a 0x38540e287a6808b 0xec01384ed008a 0x360018035001a) (w 0xc01a8081037d 0xf744494027801a 0x1ea45408af70c72 0xa40d782a703a2))))) (q (q (q (q (w 0x541e4800f079e 0xd5c31b8020808b 0xc3415a86c512c2 0xd0c099807f044a) (w 0x25245408387068e 0x6400a810501c2 0x56402c402190da 0x754061888c8093)) (q (w 0x10c5db874280b3 0x228c44b837304c6 0xb5c31b82310446 0x124444805907ba) (w 0xf2c1e483cd079e 0x843d481d5111a 0x215444d8027008a 0xd443681af0052))) (q (q (w 0x841b5800d0006 0x215444d8027008a 0x6bc014800d10da 0x672001c0350006) (w 0x3601a887909c2 0x34000c0350001 0x86110806a801b 0x25a006c4ed0019)) (q (w 0xd440bf808707f2 0x88407c875d0106 0x18d400f822309a6 0xd443988790c72) (w 0x9e26c80010006 0x9c18e82310041 0xd41b388788043 0x14340d940278002)))) (q (q (q (w 0x9c06388710d36 0x21cc31a82311102 0xd4010800110f2 0xc74021c4d9004f) (w 0x1e4c5d98e9c808b 0x218402284090462 0x1ed4150869b0dce 0x84013863910f2)) (q (w 0xd4021801f001a 0x98c32788e8804f 0x9c297809f0ebe 0x18e43da8861008a) (w 0x34021801f0042 0x34118806a801b 0x1b32006c043008a 0xb840b2899901b6))) (q (q (w 0x1cbc391834d0696 0x15340ae8b17050a 0x1fbc05f811b06e6 0x9cc01b8c610106) (w 0x134c110875d1036 0x17a431a82230462 0x1f9c3f987df0fca 0x1e7c25e87f7006a)) (q (w 0x86006800309c2 0x3401084d90fe1 0x9e270879e8043 0x137a01bc00d04f9) (w 0x7c2021c3730596 0x197c3bd82c90b86 0x1bbc4bb8bb31692 0x10c1ed872f0e4a))))))) (q (q (q (q (q (q (w 0x1fcc3ef8391069a 0xdc3f78c6106e6 0x18d411884d30ffe 0xd43f387e50fe2) (w 0x3401080270fee 0x345eb84d90006 0xbbc09c856c801b 0x35c0938093017a)) (q (w 0x21a010c0030b32 0x1e0c23686430c8a 0xd44398003007a 0x117c0d84027801a) (w 0x1774440820f1542 0x13201bc003006a 0x25e44a6819903f6 0x2eec11282b70d92))) (q (q (w 0x1e9c01b82ef0326 0x9c44085dd09c2 0x202443a887317c2 0x840b48003006a) (w 0x1ca013c001001a 0x88c09840378002 0xdc00082210aea 0x1364000c00d004e)) (q (w 0x10041a240278312 0x36dc125829705e2 0x136434f8335049e 0x9c27184af0772) (w 0xc00685990002 0x190c32281708003 0x1dec5e4845f05aa 0xc628803d0062)))) (q (q (q (w 0x9e01a87e70fca 0x98c5dd8225009d 0x1ffc1b987f905de 0x1fc409283d8806f) (w 0x34ac01b84d90ffe 0x340018021004e 0x401a87e70fca 0x8c4147808a804f)) (q (w 0xcd463e8093017e 0x8840b687ee806f 0x123452084830fe2 0x1ffc1b98dd70ef6) (w 0xcd401b82630462 0x1f943f380271a62 0xc01a800d0002 0x93a006c0070003))) (q (q (w 0xdbc19a80770056 0x340ee8261082e 0x40d7802900c2 0xba000c003006a) (w 0x367409d400d83b2 0x406780210232 0x30ba010c021063a 0xc454b8c111ab6)) (q (w 0x6b466e8055049e 0x5542cc84dd0466 0x46461380a7068e 0x6240a38003029a) (w 0x40018301001a 0x564074400d8042 0x2c0408a80b1035a 0x40108147001a))))) (q (q (q (q (w 0x27f42828932801b 0x10405383470162 0x8418e80e90232 0x94418e40278002) (w 0x6ac0088af68053 0x46401a820301be 0x9e417c824e8057 0x46466e803d065a)) (q (w 0xc2cc8637003e 0xaa017c001004e 0x7c270802f09b2 0x340008b010c6e) (w 0x884006c0270042 0x9e00682308043 0x1e04214850d0221 0xae42c886310d2))) (q (q (w 0x234c3c681071199 0x2bc2818412805f 0x21c2018c7dd118a 0xde01a885106ee) (w 0x6b4041813300dd 0xa1c08c84d30182 0x21e44388639003e 0x1cc11080f90eba)) (q (w 0x34000822310f6 0x44201ec0350006 0x10a40e7878301f2 0xf40108871006e) (w 0x88c01a887310f6 0xde000803b001a 0xf608586ff008d 0x4dc03e80790289)))) (q (q (q (w 0x340008223184e 0x10c06a81128087 0x400681190286 0xc4c01f80c8808b) (w 0xaa023c2c90236 0xec1118231029a 0x216c00680010042 0x1bfc0c340499922)) (q (w 0x13e00080030322 0x166001800d0201 0x14341b9804709bd 0x218474d8e9d1196) (w 0x8c400f863900b2 0x9cc01b803b008a 0x3400082230042 0x13c01540458006))) (q (q (w 0x88c42d80490462 0x51c010803b001a 0x3812023c001008a 0x1e543c5816315ca) (w 0x1261b981191bae 0x98c45f8e1d0f29 0x88c0a580498092 0x11c01b803b001a)) (q (w 0x40a68021004e 0x88c0a6802f008a 0x11c01b803b001a 0xbe0008045004e) (w 0xdcc6eb803d0f25 0x87474e863904c6 0x34111802f003e 0x9c02380370076)))))) (q (q (q (q (q (w 0xf60008045028e 0xbc34082fb1b6d 0xbe001800d007a 0xf601f80eb0025) (w 0x3400082870085 0x18c0878e7a807f 0x18e44308bbd0192 0x3dc4e8803f003e)) (q (w 0xf401a802f004e 0x34111802104e6 0xfe02c80030002 0x24cc247813314ad) (w 0xac0c88c2d171e 0x3344e8803b10b2 0x88c0178021004e 0x408c800d050e))) (q (q (w 0x3c41a3402b807e 0x24cc02b83ed016e 0x30b41fc8c6f0686 0xac01880490322) (w 0x12f408c84d3050e 0x33413980370076 0xbc0108027007e 0xc00680010446)) (q (w 0x18e40f688608057 0x3a6c10e8e9d0a5e 0x34111802b003e 0xfc010802f004e) (w 0x3940188868803f 0x9c01f80cd003e 0xec01b8021005e 0x340008223006a)))) (q (q (q (w 0xc4c064401f8006 0xbe0c7801e8057 0x884139803d0055 0xc00680010446) (w 0x23a40f687d48057 0x47c017817d117a 0x9c006802b0446 0x400f83010042)) (q (w 0xbec53440018006 0x4257824f107e 0x88c00f802104e6 0x1faa000c003001a) (w 0xd443681bf005a 0x56a006c001111a 0x400780150032 0x40018215001a))) (q (q (w 0x340618000801b 0x60018001042a 0x194400040038c8e 0x7e1b28000801b) (w 0x2010c16b0001 0x194c000402782ce 0xb60bc80008057 0x2017c3170001)) (q (w 0x26240004031871a 0xee5ff8000806f 0x201ecba30001 0x343c000403f877a) (w 0x11637b80008087 0x2023c68f0001 0x14400040499c72 0x1460868000809f))))) (q (q (q (q (w 0x202bc0710001 0x4ac000405984ea 0x17e0fe800080b7 0x2030c1290001) (w 0x38c0004063822e 0x19603a80568003 0x2c19281a5134d 0x19c046803e80cf)) (q (w 0x13da01fc05f067a 0x1c8c21287170c16 0x14346578a5f0756 0x22f447788790852) (w 0x14400186351aa6 0x146006802b006a 0x178403d818308a9 0x257c1d4801708f6))) (q (q (w 0xd8402d84390e42 0x22f447780ed0f26 0x18d46a9803f0fee 0xac0288003063a) (w 0xa4709800d00ca 0xc740164017805a 0x15a00bc01700c6 0x37401640298636)) (q (w 0x24c02b4017802e 0x21415b4017802e 0x1461198056807f 0x16e3528b2f0151) (w 0x202443d805310e5 0x12f42ba80351102 0xad405d86c880a7 0xb5c0478057044a)))) (q (q (q (w 0x265c0ba86c680bf 0x89402b406385ae 0x234c034875700c6 0x17c40e88c7119a) (w 0x23c2ba805305ae 0x11ac5fa88a480a7 0x22bc45388b50056 0x14c2ee82d70c6e)) (q (w 0x1962029c035011e 0x11c400286210a2e 0x2a440d1847300c6 0x1a439787570ee6) (w 0x34029801680cb 0x171403240538006 0x208446a88ef1196 0xb5c0478d530c6a))) (q (q (w 0x5c01a80531d02 0x132029c003001a 0x2302032c8cf11ba 0x19cc01586231be6) (w 0x1cbc3b980651566 0x233c47c882911ba 0xd443e82cf0596 0x940ed4067802e)) (q (w 0x266401588c105fe 0x2acc5aa80650e46 0xeb40cd819906f6 0x237403386ef0d4a) (w 0xb3c46788f91052 0x9600b803510fa 0x1cbc35281210335 0x1ee41a583db16aa)))))))) (q (q (q (q (q (w 0x8ec3a3804b09c2 0xb3c0128057008a 0x20a446e80170596 0x233c01a887d11f2) (w 0x2acc1a6833a804b 0x8c37383af0762 0x94034872f00ca 0x23e441488dd002e)) (q (w 0x103c723803510fa 0x5c001805301ce 0x13642ee4025801a 0x196a022c025006a) (w 0x1439c86211566 0x119c2318d890486 0x1714258806319c6 0x136445788b5102a))) (q (q (w 0x16c3ab877307a6 0x23c02282d70c6e 0x3401280030aea 0x1601280dd002e) (w 0x67c11e870d1839 0x230428e87d90812 0x23e431b88b10056 0x23c400b80350006)) (q (w 0x5c012800501ce 0xac0af4005801a 0xc3ff85c50e56 0x1f9c00687f90fe2) (w 0x5c00287fb006a 0x1426c8d2a804b 0x743404005804a 0xbbc00185991316)))) (q (q (q (w 0x10aa002c005001a 0x13416582cf07b6 0xec405583ae803b 0x1b9c391801c804b) (w 0x8ac13282b6803b 0x11607986b9015a 0x2d2c359822b007d 0xd2c5a1403f859e)) (q (w 0x13439786ef007e 0x31407982cf008a 0x7434d8199190e 0x7600e8911011e) (w 0x13401186e70049 0x1ed400e805b0e5e 0x235447788cb09c2 0xc746a986351042))) (q (q (w 0x37414d800d011e 0x7600b80050006 0x1c00e800518a9 0x762018352800b) (w 0x2a40a082d70141 0x6ea011c07f0232 0xc41f880591706 0x80c0218013007a)) (q (w 0x107c154875709c2 0x17402a80230146 0x18406f8c270122 0x4e02881191266) (w 0x1434011c02b1149 0x3445785c50e56 0x177445388b51162 0x2b82009c6370026))))) (q (q (q (q (w 0x1d42009c013005e 0x1400b80130012 0x50457740098006 0x232c23580411266) (w 0x18d4004831d1c8e 0x12004c005002e 0x13c18e40138fa6 0x18dc5da8c6f0026)) (q (w 0x14004802719ce 0x337419c4007800e 0x2608c832b0b32 0x1c004802f0685) (w 0xac00180050232 0x4e340831c8013 0x1c006802585de 0xd4c01240098012))) (q (q (w 0x2c08a81ad0066 0x14006802b0012 0x746134009800e 0x339c01080270232) (w 0x1400480070d02 0xd22003c00d05de 0x841a98039003e 0x4646738027184e)) (q (w 0x1c18e8009000a 0x2604a81a8800f 0x6b2003c035000d 0xc2a005c1e915ee) (w 0x8a00ec00709b2 0x1e24044846f17ea 0x18dc45888af116a 0x4e1778013083e)))) (q (q (w 0x7450f8003002e 0x14003800d09b2 0x2114087800a803b 0x1400b801d0022) (w 0x7a4004400b800e 0xc00680128013 0x5c005800909b2 0x2601a8007000a)) (q (w 0xc2a005c0290685 0x1c0f48833184e 0x140048ce7004e 0x12428a85c88023) (w 0xec3a9801b12ce 0x339c0138037008e 0x27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,227),(1,253),(2,13020414067),(3,15033974899),(4,13020381299),(5,1135039062928965747),(6,235),(8,13020307571),(9,623994323982949541345743732870),(19,10671579275),(22,114),(26,193),(47,4169401045559495884831),(110,15436882035),(266,16175128771),(375,15705333875),(449,8265019652512937033761),(494,127008761233454),(931,1080944184179867760),(1001,1040438177221984394),(1053,106662426919046),(1501,132506655146150),(1555,968361340858089606),(1651,10671579283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x339c01387d30015 0x4c08a80050012 0x20ea005c0050012 0x140048ce7004e) (w 0x37411d8bba800b 0x44001800b000a 0xd400682ef000e 0x160078003805a)) (q (w 0xa003c3c90005 0x640014009802a 0xe0c02f886c8017 0x1fac3a3888d006a) (w 0x14004800b0006 0xc26c8884801b 0xf74006802d0c6e 0xb2000c001000e))) (q (w 0x461388850c6e 0x2400580050006 0x224c31a802c8003 0x60018001000b) (w 0x400282150005 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h39 h59 h91 h92 h95 h108 h124 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3981,(R u1 Z8 1),(R u1 Z8 1)⟩,Z828,Z1780,(R u59 Z2914 59)⟩,⟨⟨(R u39 Z304 39),Z4078,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1072,Z2056,Z3357⟩,⟨Z542,Z1228,Z2309,Z3654⟩,⟨Z711,Z1525,(R Z2617 u55 55),Z3902⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z912 82),(R u108 (R u98 Z1839 98) 108),Z2971⟩,⟨⟨(R Z349 u103 103),Z4101,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1115 82),Z2103,Z3464⟩,⟨Z573,(R u18 Z1290 18),Z2348,Z3756⟩,⟨Z752,Z1548,(R u124 Z2682 124),Z3921⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4025,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z972 18),(R u34 Z1924 34),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1177 u95 95) u119 119),(R u59 Z2186 59),Z3524⟩,⟨Z630,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2378,Z3808⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z3942⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4059,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1037,(R u39 Z2013 39),(R u125 Z3210 125)⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,(R u124 (R u108 Z2259 108) 124),Z3596⟩,⟨Z653,(R u125 Z1482 125),Z2538,Z3856⟩,⟨Z808,(R u98 Z1732 98),Z2795,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3987,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z838 1) 18),Z1799,Z2922⟩,⟨⟨(R u39 Z310 39),Z4084,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1081 18),(R Z2060 u103 103),Z3417⟩,⟨(R u91 Z546 91),Z1233,Z2329,Z3684⟩,⟨Z720,Z1530,(R (R Z2642 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4009,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z938 u27 27),(R u39 Z1866 39),(R u124 Z2994 124)⟩,⟨⟨Z379,Z4116,Z379,Z379⟩,Z1126,Z2115,Z3489⟩,⟨(R Z591 u44 44),(R u18 Z1299 18),Z2361,Z3761⟩,⟨(R (R Z774 u95 95) u111 111),Z1606,Z2696,Z3927⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4029,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),(R u98 Z1942 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4134,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1182,(R u108 Z2200 108),Z3542⟩,⟨Z634,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3817⟩,⟨Z790,(R u98 (R u65 Z1689 65) 98),Z2762,Z3947⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,Z1044,(R u39 Z2018 39),Z3319⟩,⟨⟨(R Z484 u2 2),Z4153,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1213,(R u124 (R u108 Z2266 108) 124),Z3615⟩,⟨Z659,(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z812,(R u98 Z1739 98),Z2859,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3991,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R u125 Z2943 125)⟩,⟨⟨Z328,Z4091,Z328,Z328⟩,(R u18 Z1094 18),Z2065,Z3445⟩,⟨Z551,(R u91 Z1262 91),Z2335,Z3703⟩,⟨Z724,Z1536,Z2647,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z951 91),Z1887,(R u124 Z3007 124)⟩,⟨⟨Z399,Z4120,Z399,Z399⟩,(R Z1152 u55 55),(R u108 (R u98 Z2145 98) 108),Z3496⟩,⟨(R Z612 u92 92),(R u82 Z1319 82),Z2367,Z3767⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4050,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1008 82),(R u98 Z1949 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,(R u108 Z2250 108),Z3555⟩,⟨Z643,Z1447,(R u108 Z2472 108),Z3829⟩,⟨Z794,(R u34 Z1714 34),Z2779,Z3952⟩⟩,⟨⟨⟨Z277,Z4069,Z277,Z277⟩,Z1052,Z2025,Z3327⟩,⟨⟨Z513,Z4158,Z513,Z513⟩,Z1217,(R u108 Z2271 108),Z3620⟩,⟨Z670,Z1503,(R u98 (R u82 Z2586 82) 98),Z3878⟩,⟨Z817,Z1746,(R (R Z2884 u55 55) u64 64),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z906 82),(R u98 Z1828 98),(R u125 Z2956 125)⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,(R u82 Z1108 82),Z2083,Z3458⟩,⟨(R u91 Z557 91),(R u91 Z1274 91),Z2342,Z3735⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,(R u124 Z2678 124),Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z962,(R Z1904 u103 103),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,Z1156,(R u98 Z2160 98),Z3506⟩,⟨Z622,(R u82 Z1332 82),Z2371,Z3800⟩,⟨Z782,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u125 Z2731 125),Z3936⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4055,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1023,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1192,(R u124 (R u108 Z2255 108) 124),Z3589⟩,⟨Z648,(R (R Z1471 u31 31) u61 61),Z2488,Z3847⟩,⟨Z804,(R u34 Z1720 34),Z2787,Z3957⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,Z1064,Z2052,Z3337⟩,⟨⟨Z530,Z4164,Z530,Z530⟩,Z1224,(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z695,Z1510,(R u59 Z2602 59),Z3896⟩,⟨Z822,(R u39 Z1763 39),(R (R Z2909 u119 119) u128 128),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z829,Z1792,(R u59 Z2915 59)⟩,⟨⟨(R u39 Z307 39),Z4081,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1074,Z2057,Z3378⟩,⟨Z543,Z1229,(R u125 Z2319 125),Z3670⟩,⟨Z713,Z1527,Z2624,Z3903⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),(R u108 (R u98 Z1840 98) 108),Z2972⟩,⟨⟨(R Z352 u103 103),Z4102,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1119 82),Z2106,Z3465⟩,⟨(R Z587 u44 44),(R u18 Z1293 18),Z2356,Z3758⟩,⟨Z755,Z1549,(R u124 Z2690 124),Z3922⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R u18 Z974 18),(R u98 Z1932 98),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2190 59),Z3536⟩,⟨Z631,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2379,Z3809⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),Z2753,Z3943⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4060,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1038,(R u39 Z2014 39),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1210,(R u124 (R u108 Z2261 108) 124),Z3602⟩,⟨Z656,(R u125 Z1491 125),Z2539,Z3857⟩,⟨Z809,(R u98 Z1735 98),Z2801,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),(R u59 Z2926 59)⟩,⟨⟨(R u39 Z315 39),Z4085,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1082 18),(R Z2061 u103 103),Z3427⟩,⟨Z547,Z1234,Z2330,Z3686⟩,⟨Z721,Z1532,(R Z2644 u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z941 u27 27),(R u39 Z1867 39),(R u124 Z2995 124)⟩,⟨⟨Z381,Z4117,Z381,Z381⟩,Z1129,Z2117,Z3491⟩,⟨(R u108 Z595 108),(R u18 Z1303 18),Z2362,Z3762⟩,⟨(R (R Z775 u95 95) u111 111),Z1620,Z2700,Z3929⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,(R u82 Z997 82),(R u98 Z1943 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4135,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1184,(R u108 Z2205 108),Z3543⟩,⟨Z637,Z1406,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3823⟩,⟨Z791,(R u98 (R u65 Z1692 65) 98),Z2768,Z3948⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4065,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1046,(R u39 Z2019 39),Z3321⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1214,(R u108 Z2267 108),Z3617⟩,⟨Z660,Z1500,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z813,(R u98 Z1740 98),(R (R Z2880 u55 55) u64 64),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3992,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),(R Z1824 u44 44),(R u125 Z2945 125)⟩,⟨⟨Z329,Z4092,Z329,Z329⟩,(R u18 Z1095 18),Z2070,Z3446⟩,⟨(R u91 Z554 91),(R u91 Z1264 91),Z2337,Z3706⟩,⟨Z726,Z1538,Z2653,Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z952 91),Z1898,Z3016⟩,⟨⟨Z400,Z4121,Z400,Z400⟩,(R (R Z1153 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3498⟩,⟨Z618,(R u82 Z1322 82),Z2368,Z3784⟩,⟨Z779,Z1646,(R (R Z2722 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4051,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1189,(R u124 (R u108 Z2252 108) 124),Z3559⟩,⟨Z645,Z1455,(R u108 Z2474 108),Z3830⟩,⟨Z795,(R u34 Z1715 34),Z2781,Z3954⟩⟩,⟨⟨⟨Z281,Z4070,Z281,Z281⟩,Z1053,Z2028,Z3328⟩,⟨⟨Z517,Z4159,Z517,Z517⟩,Z1218,Z2276,Z3632⟩,⟨Z671,Z1504,(R u98 (R u82 Z2587 82) 98),Z3879⟩,⟨Z818,(R u39 Z1751 39),Z2898,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3998,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z907 82),(R u108 (R u98 Z1836 98) 108),(R u125 Z2957 125)⟩,⟨⟨Z340,Z4096,Z340,Z340⟩,(R u82 Z1109 82),Z2088,Z3460⟩,⟨(R u91 Z558 91),(R u91 Z1277 91),Z2343,Z3738⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,Z2679,Z3917⟩⟩,⟨⟨⟨Z146,Z4021,Z146,Z146⟩,(R u91 Z963 91),Z1905,(R (R u59 (R Z3042 u27 27) 59) u60 60)⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,Z1161,(R u98 Z2161 98),Z3517⟩,⟨Z624,(R u82 Z1334 82),Z2374,Z3801⟩,⟨Z783,(R (R Z1656 u95 95) u128 128),(R u125 Z2735 125),Z3937⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1025,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,(R u108 Z2256 108),Z3591⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),Z2512,Z3849⟩,⟨Z805,(R u34 (R Z1729 u2 2) 34),Z2789,Z3958⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,Z1065,Z2053,Z3339⟩,⟨⟨(R Z536 u27 27),Z4166,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1225,(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z701,Z1513,(R u59 Z2603 59),Z3897⟩,⟨Z823,(R u39 Z1764 39),(R (R Z2910 u119 119) u128 128),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3985,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z833 1) 18),(R Z1794 u103 103),(R u59 Z2916 59)⟩,⟨⟨Z308,Z4082,Z308,Z308⟩,Z1076,(R Z2058 u103 103),Z3395⟩,⟨(R u91 Z544 91),Z1231,(R u125 Z2321 125),Z3680⟩,⟨Z718,Z1528,Z2630,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u98 Z1841 98),(R Z2989 u60 60)⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,(R u82 Z1120 82),Z2112,Z3467⟩,⟨(R Z588 u44 44),(R u18 Z1296 18),Z2357,Z3759⟩,⟨(R Z771 u95 95),Z1550,(R u124 Z2691 124),Z3924⟩⟩,⟨⟨⟨Z184,Z4027,Z184,Z184⟩,(R u18 Z981 18),(R u98 Z1937 98),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2192 u44 44) u47 47),Z3538⟩,⟨Z632,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2380,Z3813⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),Z2755,Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1039,(R u39 Z2016 39),Z3317⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1211,(R u108 Z2262 108),Z3613⟩,⟨Z657,(R u125 Z1492 125),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z810,(R u98 Z1736 98),Z2804,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R u59 Z2927 59)⟩,⟨⟨(R u39 Z318 39),Z4086,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z1083 18),(R Z2062 u103 103),Z3434⟩,⟨(R u91 Z548 91),Z1235,Z2332,Z3688⟩,⟨Z722,Z1534,(R (R Z2645 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z948 91),(R u39 Z1868 39),(R u124 Z3003 124)⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,Z1132,(R u34 Z2125 34),Z3493⟩,⟨(R u108 Z598 108),(R u18 Z1305 18),Z2363,Z3763⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2710,Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z999 82),(R u98 Z1944 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4136,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1186,Z2211,Z3546⟩,⟨Z638,Z1411,(R (R Z2459 u47 47) u64 64),Z3826⟩,⟨Z792,(R u98 (R u65 Z1694 65) 98),Z2776,Z3950⟩⟩,⟨⟨⟨Z275,Z4066,Z275,Z275⟩,Z1048,(R u39 Z2020 39),Z3323⟩,⟨⟨(R Z510 u66 66),Z4155,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1215,(R u124 (R u108 Z2268 108) 124),Z3618⟩,⟨Z663,Z1501,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z815,(R u98 Z1742 98),(R (R Z2881 u55 55) u64 64),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3995,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2947⟩,⟨⟨Z331,Z4093,Z331,Z331⟩,(R u82 Z1103 82),Z2076,Z3451⟩,⟨(R u91 Z555 91),(R u91 Z1265 91),Z2339,Z3719⟩,⟨(R Z746 u47 47),Z1539,Z2666,Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z960 91),(R Z1900 u103 103),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,(R (R Z1154 u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3500⟩,⟨Z620,(R u82 Z1323 82),Z2369,Z3793⟩,⟨Z780,(R (R Z1653 u92 92) u95 95),(R (R Z2724 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),Z1955,(R u125 Z3175 125)⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,(R u108 Z2253 108),Z3561⟩,⟨Z646,(R (R Z1469 u31 31) u61 61),(R u108 Z2479 108),Z3831⟩,⟨Z796,(R u34 Z1716 34),Z2782,Z3955⟩⟩,⟨⟨⟨Z282,Z4071,Z282,Z282⟩,Z1057,Z2031,Z3331⟩,⟨⟨Z519,Z4161,Z519,Z519⟩,Z1222,Z2294,Z3633⟩,⟨Z681,Z1507,Z2594,Z3881⟩,⟨Z819,(R u39 Z1752 39),(R (R Z2906 u119 119) u128 128),Z3974⟩⟩⟩,⟨⟨⟨⟨Z88,Z3999,Z88,Z88⟩,(R u82 Z909 82),(R u98 Z1837 98),(R Z2962 u123 123)⟩,⟨⟨Z343,Z4097,Z343,Z343⟩,(R u82 Z1113 82),Z2091,Z3462⟩,⟨Z560,Z1286,Z2344,Z3739⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,Z2680,Z3918⟩⟩,⟨⟨⟨Z150,Z4023,Z150,Z150⟩,Z966,(R u34 Z1910 34),(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,Z1167,Z2170,Z3519⟩,⟨Z625,(R Z1337 u92 92),Z2375,Z3803⟩,⟨Z784,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u125 Z2743 125),Z3939⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4057,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1027,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,(R u124 (R u108 Z2257 108) 124),Z3594⟩,⟨Z651,Z1478,Z2525,Z3852⟩,⟨Z806,(R u98 Z1730 98),Z2793,Z3960⟩⟩,⟨⟨⟨Z293,Z4075,Z293,Z293⟩,Z1070,Z2054,Z3341⟩,⟨Z539,Z1226,(R (R Z2302 u47 47) u61 61),Z3644⟩,⟨Z703,Z1515,(R u59 Z2608 59),Z3899⟩,⟨Z825,(R u39 Z1765 39),(R Z2911 u128 128),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z836 1) 18),(R Z1795 u103 103),Z2921⟩,⟨⟨(R u39 Z309 39),Z4083,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1077 18),(R Z2059 u103 103),Z3399⟩,⟨Z545,Z1232,(R Z2324 u111 111),Z3682⟩,⟨Z719,Z1529,(R (R Z2641 u119 119) u123 123),Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,Z1852,(R u124 Z2992 124)⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,(R u82 Z1121 82),Z2114,Z3488⟩,⟨(R Z590 u44 44),(R u18 Z1297 18),Z2359,Z3760⟩,⟨(R (R Z773 u95 95) u111 111),Z1551,(R u124 Z2693 124),Z3925⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4028,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),(R u98 Z1938 98),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u1 Z420 1),Z4133,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1181 u95 95) u119 119),(R u108 Z2198 108),Z3540⟩,⟨Z633,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2435,Z3814⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),Z2757,Z3946⟩⟩,⟨⟨⟨Z244,Z4062,Z244,Z244⟩,Z1043,(R u39 Z2017 39),Z3318⟩,⟨⟨Z460,Z4152,Z460,Z460⟩,Z1212,(R u124 (R u108 Z2265 108) 124),Z3614⟩,⟨Z658,(R u125 Z1493 125),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z811,(R u98 Z1737 98),Z2805,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1803 34),(R u59 Z2928 59)⟩,⟨⟨(R u39 Z320 39),Z4090,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u18 Z1087 18),Z2064,Z3439⟩,⟨(R u91 Z550 91),(R Z1259 u27 27),Z2333,Z3697⟩,⟨Z723,Z1535,(R (R Z2646 u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,Z950,Z1877,(R u124 Z3004 124)⟩,⟨⟨Z388,Z4119,Z388,Z388⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3495⟩,⟨(R u108 Z604 108),(R u18 Z1308 18),Z2364,Z3764⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),Z2719,Z3931⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4033,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4137,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1187,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z639,(R (R Z1418 u27 27) u60 60),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3827⟩,⟨Z793,(R u98 (R u65 Z1695 65) 98),Z2778,Z3951⟩⟩,⟨⟨⟨Z276,Z4068,Z276,Z276⟩,Z1051,(R u39 Z2021 39),Z3325⟩,⟨⟨Z512,Z4157,Z512,Z512⟩,Z1216,(R u124 (R u108 Z2269 108) 124),Z3619⟩,⟨Z669,Z1502,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z816,(R u98 (R Z1745 u66 66) 98),(R (R Z2883 u55 55) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),(R u108 (R u98 Z1827 98) 108),Z2948⟩,⟨⟨Z332,Z4094,Z332,Z332⟩,(R u82 Z1107 82),Z2077,Z3452⟩,⟨Z556,(R u91 Z1273 91),Z2341,Z3733⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,(R Z2671 u60 60),Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z961 91),(R Z1901 u103 103),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R (R Z1155 u31 31) u55 55),(R u108 (R u98 Z2158 98) 108),Z3505⟩,⟨Z621,(R u82 Z1331 82),Z2370,Z3794⟩,⟨Z781,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1021 u92 92),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3177⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,(R u108 Z2254 108),Z3582⟩,⟨Z647,(R (R Z1470 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3832⟩,⟨Z797,(R u34 Z1719 34),Z2783,Z3956⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,Z1063,Z2051,Z3335⟩,⟨⟨Z525,Z4162,Z525,Z525⟩,Z1223,(R (R Z2297 u47 47) u61 61),Z3635⟩,⟨Z694,Z1509,(R u59 Z2596 59),Z3895⟩,⟨Z820,(R u39 Z1753 39),(R (R Z2907 u119 119) u128 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4000,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),(R u98 Z1838 98),Z2965⟩,⟨⟨(R Z348 u103 103),Z4098,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1114 82),Z2102,Z3463⟩,⟨Z565,Z1288,Z2345,Z3741⟩,⟨Z751,Z1546,(R u124 Z2681 124),Z3919⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,(R u18 Z971 18),(R u34 Z1916 34),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,(R Z1176 u95 95),(R u59 Z2184 59),Z3521⟩,⟨Z628,(R u91 Z1381 91),Z2376,Z3806⟩,⟨Z785,Z1659,(R u125 Z2744 125),Z3940⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4058,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1032,Z2011,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,(R u108 Z2258 108),Z3595⟩,⟨Z652,(R u125 Z1480 125),Z2537,Z3854⟩,⟨Z807,(R u98 Z1731 98),Z2794,Z3961⟩⟩,⟨⟨⟨Z300,Z4076,Z300,Z300⟩,Z1071,Z2055,Z3351⟩,⟨(R u91 Z541 91),Z1227,(R u125 Z2308 125),Z3651⟩,⟨Z710,Z1516,(R u59 Z2614 59),Z3900⟩,⟨Z826,Z1770,Z2912,Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
