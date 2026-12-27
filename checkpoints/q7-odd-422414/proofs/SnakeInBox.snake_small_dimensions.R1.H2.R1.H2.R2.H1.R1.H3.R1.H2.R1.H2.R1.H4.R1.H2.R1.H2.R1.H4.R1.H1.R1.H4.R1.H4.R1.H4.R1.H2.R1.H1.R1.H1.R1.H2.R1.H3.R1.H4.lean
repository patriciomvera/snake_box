import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 598083) (lf 876647)) (node (node (lf 9961448974183116652550) (lf 16241680498) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 26941189316623) (lf 7584096273) (lf 1693419987324829752)) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (lf 4094107701) (lf 136904298930391) (lf 3244331)) (node (node (lf 14832345243) (lf 138554706460786) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 9298167940976408625308) (lf 3539297))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 7046766631) (lf 13490512007) (lf 132506990739632)) (node (node (lf 11879456911) (lf 131953073193006) (lf 11879456911) (lf 11879456911)) (lf 35737416622097) (lf 133605361344659) (lf 139104127525053)) (node (node (lf 10330573028832560988180) (lf 123159664394326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1499191) (lf 1794139) (lf 3359035)) (node (lf 12953313437) (lf 33539064438813) (lf 1908965) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 117658348077086) (lf 13745036271623) (lf 13745036271623)) (lf 32438747504683) (lf 15638012103) (lf 112434676543674628493180980)) (node (node (lf 12013756563) (lf 133053121708086) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 14295916693) (lf 3547567)) (node (node (lf 50029859659795) (lf 138553095848026) (lf 50029859659795) (lf 50029859659795)) (lf 35737953558569) (lf 1810525) (lf 3260741)) (node (lf 15101075609) (lf 139100906021037) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (lf 3020251149) (lf 761933) (lf 2040039)) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (lf 92484965266054652776169490) (lf 14430036119) (lf 3522845)) (node (node (lf 102815008776331) (lf 16643981413) (lf 102815008776331) (lf 102815008776331)) (lf 106115288703129) (lf 139103322218715) (lf 3490135)) (node (lf 368681) (lf 175926223011888) (lf 7181459499) (lf 133050571571216)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 1745091) (lf 1974385)) (node (node (lf 10671497359) (lf 100067235512366) (lf 10671497359) (lf 10671497359)) (lf 3154468879) (lf 63228026200147) (lf 16712016089)) (node (node (lf 100615985488019) (lf 15436636262) (lf 100615985488019) (lf 100615985488019)) (lf 7852236853) (lf 136903762043033) (lf 3162419)) (node (lf 1302559) (lf 103366643826858) (lf 15101305049) (lf 3211625))) (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 14430036103) (lf 1666395641519816754)) (node (node (lf 3422724115) (lf 102266795671606) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 8929206034056095482002) (lf 139104060407996)) (node (node (lf 14564139161) (lf 14362165334) (lf 14564139161) (lf 14564139161)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3522875)) (node (lf 15100797081) (lf 68723839311925) (lf 7047274567) (lf 3424633))) (node (node (node (lf 756688309946753158) (lf 15369224222) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831861259) (lf 1044953874296258696) (lf 139104664576181)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 16443482325) (lf 3277077)) (node (node (lf 85232590957988797898440714) (lf 131956428636256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279136281) (lf 53332555816989) (lf 3211591)) (node (lf 1008911880251736216) (lf 106115557073053) (lf 132506789404841) (lf 10939924496))) (node (node (node (lf 11476885643) (lf 14362001443) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 14832738507) (lf 1990871)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 102816485367955) (lf 53332287348809) (lf 3490079)) (node (node (lf 120409073868939) (lf 131956831289446) (lf 120409073868939) (lf 120409073868939)) (lf 136902151184553) (lf 139103053766861) (lf 3359067)) (node (lf 1482915) (lf 12953559225) (lf 68726792478765) (lf 10200834072)))) (node (node (node (node (lf 1335435) (lf 95667980976156) (lf 1335435) (lf 1335435)) (lf 127005338427527) (lf 1745101) (lf 7584161841)) (node (node (lf 11745222795) (lf 13087653934) (lf 11745222795) (lf 11745222795)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 2072701)) (node (node (lf 118209782210711) (lf 16107724912) (lf 118209782210711) (lf 118209782210711)) (lf 16443154611) (lf 136904298930377) (lf 3408183)) (node (lf 157232243326990) (lf 102816283967642) (lf 1035953273856082082) (lf 3162479))) (node (node (node (lf 11208302727) (lf 10603487262) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 598087) (lf 16443662515)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 7852433491) (lf 3227907)) (node (node (lf 17044376608779) (lf 138552827412566) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957927) (lf 121510733373595) (lf 3408193)) (node (lf 10537345169) (lf 95509714816837451367415836) (lf 6913024039) (lf 3187075))) (node (node (node (lf 2885787659) (lf 133051511095326) (lf 2885787659) (lf 2885787659)) (lf 102816082649227) (lf 12175328511995280900106) (lf 136905641074869)) (node (node (lf 10182981059645553156114) (lf 123157785346106) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8855301943827363070096) (lf 1761367) (lf 3375385)) (node (node (lf 120407194837147) (lf 15435874405) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023577) (lf 53332555767837) (lf 3342667)) (node (lf 319523) (lf 139100905906333) (lf 136904835670185) (lf 105562780467216))) (node (node (node (lf 24740957921293) (lf 15033720928) (lf 24740957921293) (lf 24740957921293)) (lf 15906218155) (lf 13624729743) (lf 1761463)) (node (node (lf 47830836371463) (lf 12885770304) (lf 47830836371463) (lf 47830836371463)) (lf 133603213598867) (lf 66526426882073) (lf 3227941)) (node (node (lf 8043618172539877081226) (lf 16107044970) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1531963) (lf 123709890928797) (lf 3539291)) (node (lf 1482925) (lf 581699) (lf 139104396091565) (lf 102264782405656)))) (node (node (node (node (lf 873787397950750854) (lf 10469531676) (lf 873787397950750854) (lf 873787397950750854)) (lf 8486322021408760414342) (lf 1630279) (lf 132506990739632)) (node (node (lf 11745353871) (lf 11677769774) (lf 11745353871) (lf 11745353871)) (lf 96768768688270) (lf 118211795902611) (lf 1711436585662906428)) (node (node (lf 7896026205551489900678) (lf 16644595832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685058197) (lf 9150593986187843240136) (lf 3178809)) (node (lf 10671546511) (lf 35738222026781) (lf 860261) (lf 3424627))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 598025) (lf 66528306159701)) (node (node (lf 14161191059) (lf 15369420854) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 7852433429) (lf 3326211)) (node (node (lf 32437539397643) (lf 14630600794) (lf 32437539397643) (lf 32437539397643)) (lf 828762948696850582) (lf 120960977617050) (lf 3547567)) (node (lf 15100780689) (lf 139101174472891) (lf 128108608413863) (lf 3416479))) (node (node (node (lf 5033287691) (lf 11678277678) (lf 5033287691) (lf 5033287691)) (lf 837765199679471754) (lf 630859) (lf 9150688575524852891828)) (node (node (lf 99516339626131) (lf 131953878499386) (lf 99516339626131) (lf 99516339626131)) (lf 63225878454323) (lf 1540278906820018198) (lf 3244315)) (node (node (lf 120407060603019) (lf 16107044965) (lf 120407060603019) (lf 120407060603019)) (lf 101717107974297) (lf 68725718491165) (lf 3342675)) (node (lf 1368227) (lf 35738222010417) (lf 7315742819) (lf 123154966773776))) (node (node (node (lf 17043571204107) (lf 1335402) (lf 17043571204107) (lf 17043571204107)) (lf 15906218125) (lf 1622158) (lf 1693419988130267224)) (node (node (lf 87421443301523) (lf 138551351017536) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 123709622509781) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 133057014022256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1414163272303001642) (lf 139103053717661) (lf 3408225)) (node (lf 1368103) (lf 1630403) (lf 1135037413527748780) (lf 117657945423896))))) (node (node (node (node (node (lf 548871) (lf 10201415704) (lf 548871) (lf 548871)) (lf 56628540137479) (lf 630857) (lf 876591)) (node (node (lf 9731956875) (lf 16643981347) (lf 9731956875) (lf 9731956875)) (lf 3288719399) (lf 1513271052548505616) (lf 16712114409)) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (lf 3825639445) (lf 123709622509721) (lf 3309867)) (node (node (lf 12684861589) (lf 138555109113976) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 1843297) (lf 3162467))) (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 127008023060679) (lf 1990771)) (node (node (lf 1204243) (lf 133052584837166) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 8043744303020015894674) (lf 139104597410012)) (node (node (lf 10330573028832560988168) (lf 14362124374) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 31339772796951) (lf 51133398212635) (lf 3391803)) (node (lf 15100797085) (lf 68723570860077) (lf 1941733) (lf 3252619))) (node (node (node (lf 22541129293831) (lf 119857371365406) (lf 22541129293831) (lf 22541129293831)) (lf 58827831877675) (lf 13490512009) (lf 112434676557187076642734132)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 14832836821) (lf 3383707)) (node (node (lf 32437673615371) (lf 15369764960) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558553) (lf 53332555817045) (lf 3293509)) (node (lf 15101075601) (lf 139100906021021) (lf 108807456308923179341512744) (lf 83572547584016))) (node (node (node (lf 10403045515) (lf 12885426211) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 893005) (lf 2040023)) (node (node (lf 30238650343447) (lf 13087801408) (lf 30238650343447) (lf 30238650343447)) (lf 92487031301390908245950482) (lf 972895731106496662) (lf 3359007)) (node (node (lf 120407194820747) (lf 16644874360) (lf 120407194820747) (lf 120407194820747)) (lf 136902151184565) (lf 123709890977949) (lf 3539287)) (node (lf 10773348927599370633250) (lf 175926222979120) (lf 7181262891) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 1679561) (lf 7584194665)) (node (node (lf 11745239183) (lf 102266258800686) (lf 11745239183) (lf 11745239183)) (lf 3154436111) (lf 63228026216531) (lf 16712016057)) (node (node (lf 118208171532435) (lf 868419) (lf 118208171532435) (lf 118208171532435)) (lf 12416622771) (lf 136904298930389) (lf 3277107)) (node (lf 1288046537603203086) (lf 103366643826842) (lf 15101296856) (lf 3309929))) (node (node (node (lf 4764917767) (lf 133051376877596) (lf 4764917767) (lf 4764917767)) (lf 7046766601) (lf 15503777927) (lf 1666395641519685682)) (node (node (lf 5570207763) (lf 105565330604086) (lf 5570207763) (lf 5570207763)) (lf 35737416572945) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3277117)) (node (lf 12953313425) (lf 68723839311917) (lf 7047274535) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 126454441230366) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 1663051) (lf 134706483601589)) (node (node (lf 15944596496403) (lf 13087752250) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607889) (lf 14832803989) (lf 3293461)) (node (node (lf 87421711769747) (lf 133055940280416) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 51133398229021) (lf 3293511)) (node (lf 1008911880251736208) (lf 139101174472877) (lf 136905372803273) (lf 95667175669776))) (node (node (node (lf 13624369291) (lf 14362632278) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 15906480331) (lf 1990839)) (node (node (lf 47830836371475) (lf 12885729344) (lf 47830836371475) (lf 47830836371475)) (lf 133603213615283) (lf 66526963769431) (lf 3522847)) (node (node (lf 6862900449933387776138) (lf 133056342933606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136902151184537) (lf 121510733389981) (lf 3391835)) (node (lf 1417385) (lf 12953559217) (lf 68726792233005) (lf 10939990040)))) (node (node (node (node (lf 1597579) (lf 100066027552796) (lf 1597579) (lf 1597579)) (lf 6715398561535624495238) (lf 1876173) (lf 925745)) (node (node (lf 96217938911367) (lf 117659421818926) (lf 96217938911367) (lf 96217938911367)) (lf 96218744414351) (lf 102158438002440724053245970) (lf 68727329235005)) (node (node (lf 7895918115861830975622) (lf 16241279043) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685090997) (lf 123709622395033) (lf 3424567)) (node (lf 1288046537603203086) (lf 1548349) (lf 8929260084949279064226) (lf 3285391))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 7047028807) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 119858981978166) (lf 5570453523) (lf 5570453523)) (lf 106114751783085) (lf 5704933397) (lf 3260675)) (node (node (lf 32437673631771) (lf 123159932829786) (lf 32437673631771) (lf 32437673631771)) (lf 12416639155) (lf 120410684874907) (lf 3440961)) (node (lf 12953297049) (lf 106115557187765) (lf 6912794663) (lf 3219847))) (node (node (node (lf 5033271307) (lf 136350046027806) (lf 5033271307) (lf 5033271307)) (lf 837765199746654370) (lf 14698520779) (lf 139104664330421)) (node (node (lf 86321931657363) (lf 12483076154) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 1540279456911474758) (lf 3424537)) (node (node (lf 102814874558611) (lf 15436914790) (lf 102814874558611) (lf 102814874558611)) (lf 66524279021593) (lf 68725987057741) (lf 3211601)) (node (lf 352291) (lf 9298010295745849426076) (lf 9150666052579048063144) (lf 13087408144))) (node (node (node (lf 42333143965709) (lf 15435874339) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 1654982) (lf 1117025763931635894)) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 66526963769417) (lf 3260709)) (node (node (lf 1286173) (lf 16241279082) (lf 1286173) (lf 1286173)) (lf 33539064487979) (lf 139103322218701) (lf 3244381)) (node (lf 1876141) (lf 614467) (lf 132507057627309) (lf 105563317338136)))) (node (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 12027736542807803314182) (lf 132506990739632)) (node (node (lf 6420178585566483398790) (lf 15369355310) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96768768655502) (lf 133605361361107) (lf 1711436585126035516)) (node (node (lf 7896026205551422750854) (lf 16912449603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443220149) (lf 9150593986187843240088) (lf 3211577)) (node (lf 87421510402190) (lf 68723839311931) (lf 893029) (lf 3506547))) (node (node (node (lf 11208417415) (lf 105563719991326) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 7047159881) (lf 66528306159669)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 14564368595) (lf 3350935)) (node (node (lf 50029725442059) (lf 131956025983066) (lf 50029725442059) (lf 50029725442059)) (lf 1515577) (lf 120960977551514) (lf 3178821)) (node (lf 15101075613) (lf 103916399665309) (lf 15503777959) (lf 3441021))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 6241755211) (lf 9298262528114529304756)) (node (node (lf 117108525703317) (lf 133053390143546) (lf 117108525703317) (lf 117108525703317)) (lf 32439284424723) (lf 14564384967) (lf 3391773)) (node (node (lf 120409073885339) (lf 16108003440) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 1400995) (lf 1441187618913452080) (lf 7315742763) (lf 126453501706256))) (node (node (node (lf 17043571204103) (lf 16107044899) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 13557612686) (lf 1693419988130267192)) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (lf 3825639475) (lf 136903762043093) (lf 3260711)) (node (node (lf 10478164998020038606868) (lf 136355548954736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1414163272303001626) (lf 139103053652125) (lf 3440993)) (node (lf 30239724216359) (lf 1663171) (lf 925803) (lf 119856968712216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951596797976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811084653856798556166) (lf 11953940565911115726914) (lf 843823)) (node (node (lf 96216999387271) (lf 16644333688) (lf 96216999387271) (lf 96216999387271)) (lf 3288719375) (lf 1728595) (lf 16712114393)) (node (node (lf 100615582834823) (lf 1876163) (lf 100615582834823) (lf 100615582834823)) (lf 7852204085) (lf 136903762043081) (lf 3326251)) (node (lf 14832607389) (lf 102816351084699) (lf 6510321753) (lf 3342691))) (node (node (node (lf 2617368583) (lf 126454307012636) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 127007083520135) (lf 64329148424243)) (node (node (lf 1543675923) (lf 136351119769646) (lf 1543675923) (lf 1543675923)) (lf 62125695688721) (lf 8929188018558074372242) (lf 139104597409980)) (node (node (lf 10268893321) (lf 15369683030) (lf 10268893321) (lf 10268893321)) (lf 31339772698647) (lf 1558296054712647754) (lf 3440955)) (node (lf 10671562897) (lf 68723570860061) (lf 2007269) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 123155906297886) (lf 22541666230281) (lf 22541666230281)) (lf 32438747488267) (lf 15638143177) (lf 139104933028083)) (node (node (lf 14161436819) (lf 138550679928886) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 16443449557) (lf 3244303)) (node (node (lf 50029859659787) (lf 126458870415456) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023607) (lf 53332555817037) (lf 3342661)) (node (lf 864778000343957648) (lf 106115557138589) (lf 136905372803303) (lf 85771570872336))) (node (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 630797) (lf 2039991)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 1777753) (lf 3408159)) (node (node (lf 120409073901723) (lf 16913309820) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 139103053766869) (lf 3211609)) (node (lf 1384611) (lf 1441187618913452080) (lf 1941613) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 1745097) (lf 925805)) (node (node (lf 96217938911371) (lf 105564793733166) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510375) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 100615985488007) (lf 1597546) (lf 100615985488007) (lf 100615985488007)) (lf 12685058227) (lf 123709622493337) (lf 3309875)) (node (lf 157232243359766) (lf 103366643761306) (lf 63229100089443) (lf 3244397))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 89464347826477860678582280) (lf 8486466154191170060422) (lf 1666395090623021106)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 5973385299) (lf 3162371)) (node (node (lf 1269787) (lf 133055269191766) (lf 1269787) (lf 1269787)) (lf 1396146674501730326) (lf 121510733439179) (lf 3350935)) (node (lf 15100797073) (lf 68723839311901) (lf 57731273252903) (lf 3506553))) (node (node (node (lf 1138699) (lf 10604068894) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 58829979623499) (lf 139104933028053)) (node (node (lf 46731190542357) (lf 117660227125306) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 16443416725) (lf 3326229)) (node (node (lf 87421711769739) (lf 136354475212896) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023605) (lf 68725718605853) (lf 3342663)) (node (lf 1008911880251703440) (lf 139101174472861) (lf 136905372803241) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 14630469667) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 13758980237) (lf 1892567)) (node (node (lf 47832446984211) (lf 15369502784) (lf 47832446984211) (lf 47832446984211)) (lf 133602810945683) (lf 53332287348761) (lf 3178789)) (node (node (lf 8043492070650799079562) (lf 136354877866086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136901614182553) (lf 139103053766813) (lf 3440987)) (node (lf 1482921) (lf 12953526449) (lf 110016382146554406048989228) (lf 95667712540696)))) (node (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (lf 8486322024707362447522) (lf 1876181) (lf 132507057856689)) (node (node (lf 10671480967) (lf 119858445107246) (lf 10671480967) (lf 10671480967)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 1711436585663037532)) (node (node (lf 7896026205551489900690) (lf 16241942642) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12416622741) (lf 136904298930329) (lf 3506487)) (node (lf 10671579287) (lf 35738222026805) (lf 1089996469384528034) (lf 3359091))) (node (node (node (lf 10134610055) (lf 95668115193886) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 729161) (lf 2007157)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 97318524526737) (lf 7852499029) (lf 3285391)) (node (node (lf 50029859676187) (lf 14630559834) (lf 50029859676187) (lf 50029859676187)) (lf 12282388647) (lf 120960977617098) (lf 3506497)) (node (lf 15100780697) (lf 106115557187757) (lf 15638257863) (lf 3375485))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 783720904639398026) (lf 14698504331) (lf 9298276040563618513108)) (node (node (lf 99516071190675) (lf 126456320278586) (lf 99516071190675) (lf 99516071190675)) (lf 32439284441139) (lf 1540279456911474710) (lf 3490073)) (node (node (lf 120407060603027) (lf 868453) (lf 120407060603027) (lf 120407060603027)) (lf 94300641436780481642561560) (lf 53332555702301) (lf 3162451)) (node (lf 417827) (lf 9298023808193998979228) (lf 8855486620552901755048) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 15436374118) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 13557612686) (lf 2039929)) (node (node (lf 47832446984199) (lf 133053792796736) (lf 47832446984199) (lf 47832446984199)) (lf 8929061901273753084066) (lf 66526963769369) (lf 3309861)) (node (node (lf 51129237069845) (lf 16643981418) (lf 51129237069845) (lf 51129237069845)) (lf 33539064422427) (lf 123709890863261) (lf 3318163)) (node (lf 1876149) (lf 680003) (lf 1135039063399366860) (lf 10201096216)))) (node (node (node (node (lf 1006706695) (lf 117658213859356) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 14430052551) (lf 16175169712)) (node (node (lf 3288473615) (lf 126455514972206) (lf 3288473615) (lf 3288473615)) (lf 96218677297294) (lf 120410819158163) (lf 139104664527069)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 16443154581) (lf 9150562459341049888920) (lf 3309881)) (node (lf 10671595673) (lf 33539064504349) (lf 958565) (lf 3539315))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 7047028745) (lf 68727597867093)) (node (node (lf 12013723795) (lf 12214681654) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 14832804051) (lf 3449251)) (node (node (lf 50031738724379) (lf 133055537627226) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558581) (lf 990912328639266970) (lf 3195205)) (node (lf 12953264273) (lf 139100906021045) (lf 1044962122311188646) (lf 3506557))) (node (node (node (lf 5033385995) (lf 12215148598) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 7315497035) (lf 9298276040562678857908)) (node (node (lf 954862087519273109) (lf 136351925076026) (lf 954862087519273109) (lf 954862087519273109)) (lf 63225878470707) (lf 118211661586583) (lf 3440925)) (node (node (lf 102815008776339) (lf 16241279077) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 123709890978005) (lf 3408215)) (node (lf 1466531) (lf 1441187618913452080) (lf 59930565173323) (lf 9664544784))) (node (node (node (lf 25840603766799) (lf 16107462768) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 6510190609) (lf 1693419988130136120)) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (lf 3557187605) (lf 119311441764505) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 138554572243056) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3490145)) (node (lf 56628540153895) (lf 1728707) (lf 925799) (lf 123155503644696))))) (node (node (node (node (node (lf 1138823) (lf 133051108442136) (lf 1138823) (lf 1138823)) (lf 100617059377319) (lf 1679555) (lf 1648379043383132206)) (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 3154468903) (lf 63227757764691) (lf 16712114361)) (node (node (lf 118207768879239) (lf 15435874371) (lf 118207768879239) (lf 118207768879239)) (lf 4094074901) (lf 119311441666201) (lf 3211569)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 193520556802136) (lf 3178857))) (node (node (node (lf 4764852231) (lf 10469851164) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 15503909063) (lf 1666395641519816786)) (node (node (lf 1812111379) (lf 138550143057966) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 8929206032956583854226) (lf 139104597278908)) (node (node (lf 14563877015) (lf 126458199326806) (lf 14563877015) (lf 14563877015)) (lf 11437233557518980268054) (lf 1558296054712647706) (lf 3506491)) (node (lf 12953313433) (lf 35738221977629) (lf 1892455) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 10604027934) (lf 40133852274697) (lf 40133852274697)) (lf 58827831894059) (lf 15638012041) (lf 139104664576213)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 14564368533) (lf 3178773)) (node (node (lf 50031738740763) (lf 15033253984) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136297) (lf 68725987057755) (lf 3162439)) (node (lf 1008893188419813520) (lf 139101174472885) (lf 132506789404873) (lf 86871082516496))) (node (node (node (lf 13624270987) (lf 1597603) (lf 13624270987) (lf 13624270987)) (lf 3288702989) (lf 7315628109) (lf 1990887)) (node (node (lf 47832447000599) (lf 119859653066816) (lf 47832447000599) (lf 47832447000599)) (lf 102816619602099) (lf 53332287348821) (lf 3440927)) (node (node (lf 120409073868947) (lf 15435907174) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 121510733455517) (lf 3293529)) (node (lf 1417379) (lf 106115557171377) (lf 68727060930667) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 1876169) (lf 925801)) (node (node (lf 10671480971) (lf 11677491246) (lf 10671480971) (lf 10671480971)) (lf 97318524510351) (lf 63227757748243) (lf 1121530463204868280)) (node (node (lf 118208171532423) (lf 16107044931) (lf 118208171532423) (lf 118208171532423)) (lf 12148170901) (lf 136903762026649) (lf 3359031)) (node (lf 157232243359758) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3342701))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 1646665) (lf 16443662547)) (node (node (lf 3422773267) (lf 13087719478) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 6241820755) (lf 3187075)) (node (node (lf 17044376608787) (lf 136353804124246) (lf 17044376608787) (lf 17044376608787)) (lf 1396146124410372118) (lf 121510733439131) (lf 3375425)) (node (lf 15101075615) (lf 68723570745373) (lf 6913024071) (lf 3539321))) (node (node (node (lf 1006739467) (lf 131951999451166) (lf 1006739467) (lf 1006739467)) (lf 96218878664843) (lf 58829979607051) (lf 139104933028021)) (node (node (lf 10182981059645284720658) (lf 119859250413626) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3277079)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023593) (lf 68725987057749) (lf 3162443)) (node (lf 1008911880117485712) (lf 139100905971869) (lf 132506789159081) (lf 102264245534736))) (node (node (node (lf 15944059559947) (lf 14631067738) (lf 15944059559947) (lf 15944059559947)) (lf 11611234445) (lf 15906611405) (lf 1892535)) (node (node (lf 30238650327047) (lf 126456722931776) (lf 30238650327047) (lf 30238650327047)) (lf 102816619585683) (lf 66526426882121) (lf 3195173)) (node (node (lf 8043618171440365453450) (lf 138553901154406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 9150418326558640242840) (lf 139103322218709) (lf 3490139)) (node (lf 1876137) (lf 106115490054320) (lf 139104396091597) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 1026937276964864194) (lf 16175169768)) (node (node (lf 11745222791) (lf 123156980039726) (lf 11745222791) (lf 11745222791)) (lf 792729753094504590) (lf 120410953392339) (lf 1711436585663037500)) (node (node (lf 7896026202252887867526) (lf 16643981379) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16443187381) (lf 136903761928345) (lf 3522871)) (node (lf 10671579279) (lf 35738222026797) (lf 827491) (lf 3391859))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 860233) (lf 68727597867123)) (node (node (lf 10403094675) (lf 12214640694) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 6241820693) (lf 3293443)) (node (node (lf 50029725442067) (lf 126458467762266) (lf 50029725442067) (lf 50029725442067)) (lf 12282290327) (lf 990912328639266970) (lf 3522881)) (node (lf 12953297041) (lf 106115557187741) (lf 15638257831) (lf 3391869))) (node (node (node (lf 2885804043) (lf 11677319203) (lf 2885804043) (lf 2885804043)) (lf 837764100167843978) (lf 981896882577490058) (lf 9298276040563618513076)) (node (node (lf 117108257235091) (lf 12483117114) (lf 117108257235091) (lf 117108257235091)) (lf 63225610018867) (lf 1540279456911376406) (lf 3522841)) (node (node (lf 102814874558603) (lf 1876074) (lf 102814874558603) (lf 102814874558603)) (lf 106115288719541) (lf 68725987057693) (lf 3293523)) (node (lf 811043) (lf 1581121) (lf 9150634525732254580904) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 868387) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 1654926) (lf 66528305946681)) (node (node (lf 84022336846697872777953286) (lf 136352327729216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8929043885775664726162) (lf 103972048106303450790821912) (lf 3326245)) (node (node (lf 51131384569877) (lf 16912449642) (lf 51131384569877) (lf 51131384569877)) (lf 32439015923739) (lf 139103322218653) (lf 3375457)) (node (lf 1026919682631073954) (lf 811075) (lf 1080994217999302828) (lf 13087473688)))) (node (node (node (node (lf 2617319431) (lf 119857237147676) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 15503794375) (lf 16175136944)) (node (node (lf 3288473609) (lf 11677810734) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 120410953375891) (lf 139104664395965)) (node (node (lf 48932092846103) (lf 119861129461846) (lf 48932092846103) (lf 48932092846103)) (lf 9002857885867424759956) (lf 9150593986187843141784) (lf 3326265)) (node (lf 10671595665) (lf 68723570860085) (lf 1876195) (lf 3309941))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 14564270279) (lf 68727597867061)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 16443416787) (lf 3514795)) (node (node (lf 32437673615379) (lf 136354072559706) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136309) (lf 120410617757850) (lf 3227973)) (node (lf 15100747921) (lf 103916399599773) (lf 1908841) (lf 3539325))) (node (node (node (lf 5033517067) (lf 12482723875) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 5167996941) (lf 2040051)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 63225610002451) (lf 14430134423) (lf 3490077)) (node (node (lf 120407194820755) (lf 16242221170) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 123709890977997) (lf 3424599)) (node (lf 1859747) (lf 175926223011896) (lf 7181459531) (lf 131951059927056))) (node (node (node (lf 25840603750407) (lf 16241279011) (lf 25840603750407) (lf 25840603750407)) (lf 3288719403) (lf 6510157841) (lf 13872496542763149099064)) (node (node (lf 87421443301511) (lf 14631329882) (lf 87421443301511) (lf 87421443301511)) (lf 7852171315) (lf 123709622509769) (lf 3424553)) (node (node (lf 10478164998020038557708) (lf 136355683172466) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3514795)) (node (lf 30239724199943) (lf 1859779) (lf 925743) (lf 10201374744))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa9615282af1119 0xa943e582a30fa1 0x25a42ff889c854b 0x17f430288a0930b) (w 0x1f043714985930a 0x6344c4c72f130f 0x263603284769317 0xf824c7c4f51001)) (q (w 0x13d440249919312 0x6324c9c97b1292 0x1b0439b4995828e 0x25b44c789448e6f) (w 0xf8c35f8734931f 0x1eac3d449978dd2 0x19ec4cdc7331333 0x23424cfc3e3133b))) (q (q (w 0x141c20b49a1828e 0x268e3d5877a8a0f 0x261c3bb47a98f52 0x269e3e087a4934b) (w 0x1c824d4c07708ed 0x12043e347218f82 0x1dd437a47c7909e 0x26ae20281e30e86)) (q (w 0x11ca4d3c9a70e1d 0x109c23949ad8832 0x26c624087dc935f 0x11da4d9c06708f1) (w 0x115429d89b580c6 0x1bae36086ea936f 0x26e649d85491051 0x20a24ddc0f31329)))) (q (q (q (w 0x106423c49bd8732 0xa6a4e0c077137f 0x18044b449c38132 0x63a4e3c5fb138b) (w 0xbc400c49c9828e 0x1ec438449cb83ba 0x78c17186ed0e13 0x2736088819a85c7)) (q (w 0x175a4e7c3450651 0xf724e8c4410b72 0x38c0c849d38736 0x9b413886a493ab) (w 0x2766390872e93af 0x1b9c0c849db86f2 0x23a42b088f893bb 0x26240c849df91ce))) (q (q (w 0xedc46f49e187c2 0xd840fb49e391f2 0xf341e188c693cb 0x1ee43bc49e393c6) (w 0xf0c1c549e78f6e 0x23f4435801893d3 0x27b604c888893d7 0x1df24f7c6c30f69)) (q (w 0x27c639a877d8efe 0xcb435ec6bd0e25 0x1b8e4f786e293e7 0x27d63db87b90e61) (w 0x56400c49f787c2 0x1f043b449f982aa 0x1c9a4fec77713f7 0x1ee439149ff8d7e))))) (q (q (q (q (w 0x1dba500c6e50e47 0x27e446749ff93fe 0x62430c8cb10c2 0x54c0ab88ff10de) (w 0x1ed2430c86102b6 0x247400c486f93f6 0x219400c48cb910e 0x240c00c486591c6)) (q (w 0x15bc20b487190e2 0xd9c4f248ff8ae6 0x15a4229853a923b 0x13f627e850693cb) (w 0x5ae009801702d5 0x141e1fd83fd0a69 0xcb24fcc7c10e1d 0x266c33e4a03934e))) (q (q (w 0x281e4fc872e940b 0x1afc38a4a09865a 0x2836374832d1417 0x283e2d185a50d45) (w 0x1b9c508c7ab0ebd 0x1d6a50ac4d71427 0x285e3d2875b8f82 0x46a50cc6bd0dcd)) (q (w 0x217400c4a1b8176 0xd14497485d915e 0x105a50ec8e51162 0x13ac4614a1f8ad2) (w 0x1dda510c8b51162 0x1ee43db4a238eb6 0x1afe35f86e88f6f 0x22d447483451299)))) (q (q (q (w 0x1c6c3d986ee8dd3 0x221c48e471b83c6 0x28961da83b912ca 0x1c2a513c0990531) (w 0x1ad637982e50d6a 0x21ae492886b03ed 0xe22514c73b0809 0x1a92515c1db03ba)) (q (w 0x2474516c5a30b4a 0x221c0fb491d9456 0xd9c48e888792ca 0x18142e14a2b86c2) (w 0x1aec37b4a2f8bfe 0x115429d46bb83c6 0x28c605f85388def 0xed41f7826b0711))) (q (q (w 0x28d61dc838a9467 0x21c251bc9f107c1 0x219251cc89704a2 0x2340cd4a3b811e) (w 0x66a51fc161147b 0xb041f74a418132 0x29163dc876a9487 0x109c23c4a478eba)) (q (w 0x292e20e84789493 0x249a526c48b0a4d 0x1872527c92b0b8a 0x1eac4ee4a518bde) (w 0x19c04d47138e26 0x10b204dc47908e6 0x28540c849dd87f2 0x295641a889314a7)))))) (q (q (q (q (q (w 0x213c52bc5fb1099 0x296e107829c94b3 0x11e423b842d00da 0xe644174a5d8122) (w 0xe644124a5f8736 0xe6446d4a6191aa 0x180c46b4a639056 0xeb44534a659116)) (q (w 0xeb44bb4a679022 0x9c414a4a69904e 0x29b615b8a6b8c3a 0x62537c9970321) (w 0x24ca42cc8591122 0xa62538c821026a 0x29d60488a7384a2 0x25c210bc1d9042d))) (q (q (w 0xa6a53bc6010bfa 0x209253cc2070572 0x29ee46a884b0266 0x29f61d982e70711) (w 0x228253fc4450c3d 0x227a540c9710c06 0x2a0654085ff0bf6 0x2a0e44984eb1149)) (q (w 0x225c542c603128d 0x253c2a68932950f 0x171c2244a899042 0x2a3621584789517) (w 0xdba547c5bf0c3d 0xf8a548c1eb03e2 0x187c4a44a938542 0x1e663d58798952b)))) (q (q (q (w 0x1e5254bc6191291 0x8e430f47c18f82 0x2a6e21484789533 0x11ca10ac2310429) (w 0xf7a54ec3f907f6 0x2a8634c8a9f93ea 0x114c23884fd09c5 0x2a8e24f80fd0a7e)) (q (w 0x1a024f7c9ef0f29 0x12044954aa58f4a 0x2aa630e892a954f 0x25aa555c5a30bf1) (w 0x24b2556c66d0cd2 0x2ab44938aaf8cce 0x2ac601e8478955b 0x2ace18583130715))) (q (q (w 0x1a5455ac7b70f4d 0x27641bd4ab78cf6 0x2aee3d886ac9573 0x2af60f180050dda) (w 0x19f255fc6390cf9 0x18dc4294ac189ea 0x1e5e3dc87969587 0x24ba562c29f0c39)) (q (w 0x24c449386370cc2 0x1e543144ac7955a 0x179430b47958d86 0x2b2e336892e9593) (w 0x198c4934acd92da 0xf82566cacd0cc2 0xd144784acf8e5e 0x2b0c42a4ad192ea))))) (q (q (q (q (w 0x2b4e2e6861e9587 0x2b5632f86631259 0x2b5e458866b1259 0x2b5c33886691181) (w 0x1abc356800495af 0x1abe22a84768d5b 0x1c3e361870f0655 0x11e256cc2c10c3d)) (q (w 0x28c40cd4adb807e 0x18dc3154a3182be 0xcb44d3868095bb 0x2b86135825695bf) (w 0xa6a571cadb0539 0xa72572c29d15c2 0x2b94573c1d903b6 0xd0c1a2880895cb))) (q (q (w 0x2bae4ec837c95d3 0x7b416483d307dd 0x91c45243d383d6 0xd144464aed91ba) (w 0x59429c4aef9112 0x1b06360872895e3 0x1a62394c5e50d35 0xd245604af38c6e)) (q (w 0x2bd604c84769583 0x1ff257bc7210f69 0xc843748349034e 0xd141f14af9929a) (w 0x7e411f829c95f7 0x18d41c986a695fb 0x2c061a2883a95ff 0x2c0e33286631161)))) (q (q (q (w 0x1f52582caa70fa9 0x19bc2c94b078902 0x159450f45938cd6 0x2c2620e8472943f) (w 0xcaa585c4c50cb1 0x2c3e1ef8b0d940e 0x5c27e80fd09c5 0x150431a86a69623)) (q (w 0x2c560b385389627 0x2c5e354831b0d45 0x2c6613682730531 0x86258dc22f0531) (w 0xa6414e822f0076 0x2b94034829c963b 0x2c8616e837a963f 0x28741a481a70ff1))) (q (q (w 0x12fc2524b238642 0x2c9e1ad83ee964b 0x187a594c41f08f1 0x13243544b2b853e) (w 0xfec1fe853e965b 0x1d563d88754965f 0x18d433e4b318e76 0x1d3e3d8874e9667)) (q (w 0x2cd604a809910b1 0x1a9a59bc5bf0d01 0x110411e4b398772 0x187c427423d8886) (w 0x228415087de9677 0xa8e13e82a3167b 0x23da59ec2a51679 0xec0cd4b3f8692))))))) (q (q (q (q (q (q (w 0x14cc0cd4b41812a 0x2d16213847a9687 0x205a5a3c55f082d 0x280c33d4b49874a) (w 0x2d2e26184169407 0x66a51dc0951475 0x8dc2eb4b4d82be 0x105a5a7c6170c3a)) (q (w 0x105a5a8c4f909fe 0x10fc20b4b538a22 0x2d5e5a8858a96ab 0x19f25a3c55d168d) (w 0x26423d4b5989e2 0x1fdc3f5801896b7 0x1b0c3da869a8fd7 0x1455d873a8d87))) (q (q (w 0x11c020873b880a 0x48409180cd0196 0xb5416d8abc8083 0x1a7c18d865c9577) (w 0x7960f280188cbb 0xe325aecaf706f1 0x13143514b5f876a 0x2d8e360837a96c3)) (q (w 0x2d9648f813d1039 0x2d9e44483430fd9 0x164211ec23d0859 0x28dc2c345918b3e) (w 0x2da62b086a6946f 0x2dae444807d0f99 0x161a35ac6b503c5 0x2db60c689a5934a)))) (q (q (q (w 0x2dbe29f84690a71 0x1b925b8c0e50319 0x28040c74b738f72 0x48a5bac39b06f6) (w 0xdf21a9c04506a6 0x9dc3514b779402 0x1c4e389832a96f3 0xf7a5bdc3ad07bd)) (q (w 0x11bc2fc4a05940a 0x2df60b2838a8bf3 0x1b0e29286c30ed1 0x1daa3b4c5c50c3d) (w 0x14a44ca876b96e6 0x143420b4b73828e 0xa7c54745138a26 0xf8c5c0c68116ff))) (q (q (w 0x142c5a94b8386a2 0x185c13a85f896a7 0xc6c1c44b858c3e 0x4cc0c64b878622) (w 0x3942768a149713 0x151c2944b8b96e2 0x2c6e58d829c971b 0x2e3e23c80370135)) (q (w 0x161a5c8c06b1369 0x1d425c9c52713fa 0x1422886b90e5a 0x2e5e2298476972b) (w 0xcaa505ca0b0ec1 0x28641954b9985a6 0x161a5cec18d1737 0x6423afc75f1346))))) (q (q (q (q (w 0x2e7e26a89a39426 0x3cc50aca150319 0x2e8e27a85869743 0x11da3a2c7450809) (w 0x16ac1964ba5811e 0x23c0cd4ba78cf6 0x1d863bf87609753 0x2eae3c0873716f5)) (q (w 0x11ca38bc7390e2d 0xdea5d6c4770072 0x13942c54baf874a 0x2ece16483ee9763) (w 0x10b62398bad0859 0x6325dac38d1115 0x11bc2c54bb781e6 0x1d0c3ba879e9773))) (q (q (w 0x13525ddc4050c82 0x2efe3bd8bbd9422 0x1fb239fc73f0809 0x222457783490382) (w 0x1494225842c9783 0x2f160a385289787 0xf7a3a1c7430809 0x2cc42024bc795de)) (q (w 0x22325e4c4951663 0x16fc30b4bcb87c2 0x1dbe3bf876e979b 0xcaa5e7c1690a7d) (w 0x2f1c4464bd181e6 0x2eae5d58586978f 0x22225e9c99b07bd 0xe4c1f74bd581e6)))) (q (q (q (w 0x2f661db838a97af 0x185a5edc23907dd 0x2f041ef4bdd8b8a 0x16460ef859097bf) (w 0x1952109c1d90425 0xff425146558b4a 0x19662d286588947 0x165232dc5a50cb5)) (q (w 0x77417b459583be 0x129e1fe84a685ef 0x95a129c1db04a5 0x76c12a425783b6) (w 0x12961fe84a484ab 0x862254c3fd0951 0x16844e8421983b2 0x195e2d2865693a3))) (q (q (w 0xbca17ac1dd05e9 0x76c12c42f383ba 0x115e1fd845684b3 0x174a2fbc5a30bed) (w 0x16842ea45d38b42 0x17d62d185f48bab 0x2cf22ebc5a10bad 0x23c59a4b3d87ae)) (q (w 0x8560ec8214966b 0x2c2a592c3fd1649 0x76c5704b0b8b4a 0x77e0ef859295c3) (w 0x92a2c9c4c90cb9 0x16642e1424b83a6 0x19062ce86408b87 0x190a228c3f308a1)))))) (q (q (q (q (q (w 0x75417246438b3a 0xb860ea82e085cb 0x12522f6c59b0bd9 0xfd4248449587ea) (w 0x124e1fa84928923 0x106a102c1d10409 0x75c2c7441b87e2 0x19762cc8a2e8b1f)) (q (w 0x28aa517c41f1515 0x2c8c4974a25944a 0x2a2e5738b1c9457 0x8f2171c1d505c5) (w 0xfcc5ca423d87f2 0x29760098a5c87e7 0x12551cb2f1545 0x1ae400246b78d6e))) (q (q (w 0x1ac635880048d73 0x78a002c6b30009 0x1bbc0f146b38dda 0x1bbe37881e28ddb) (w 0x78a378c6f303c5 0x1bfc11641e38dea 0x1bce39e8404845b 0x181a202c7410809)) (q (w 0x1ee436d46078f22 0x1b4e3d586d28db7 0x1b52116c7ab0459 0x1dfc36f46d58efe) (w 0x1b5e39c86d68dbf 0x1e0a370c7390dc1 0x1ec43a346f58f62 0x1be63d886f88dff)))) (q (q (q (w 0x1bb2303c7b10c0d 0x1ecc37946ed8f66 0x1ac63d186b08de7 0x1cfa377c7a30ddd) (w 0x1e4c37d47398f46 0x163c980048df7 0x1012378c7930de1 0x1dd436544058f26)) (q (w 0x1cf63ba874a8d97 0x1d9a39fc7750ead 0x1dd435b47418eea 0x1d0e3ba87428d6f) (w 0x1c12366c72d0d99 0x1cb438f47058e5a 0x1ae639686b88e3f 0x620ecc1d90031))) (q (q (w 0x76c00c41e983d2 0x7760ee801883b7 0x620f3c1e70031 0x21d400c472d9066) (w 0x1d2e44080188e8f 0x623abc87d0031 0x221400c4767901e 0x1dfe43c80188eeb)) (q (w 0x7da00cc7c90031 0x440fb400b8016 0x5600a81f68023 0x163a0fbc86703ed) (w 0x16422c7c59707ee 0x167c2ca478387fe 0x1e4611989d08b2b 0x164a0efc3ff03bd))))) (q (q (q (q (w 0x24140fb45938b4a 0x1cb641f872c83ef 0x1d2a3a3c9090e8d 0x24443ab474b922a) (w 0x1d9e40d87668eaf 0x1dfa3bac9190ee9 0x1f4c00c477f921a 0x1e4e1dc891c8033)) (q (w 0xdea3d1c00714b9 0x175c30f47ab8e46 0x1ec6555827503d6 0x4f45d747b3969e) (w 0x1f26300889c8f73 0x2c0ee47d3913e 0xe641ef480f8022 0x20ce237861c9037))) (q (q (w 0x952433c35107c5 0x9b412a487580d2 0x30c43cc3910716 0x1cdc1f0487d801e) (w 0x1c3635b870c9103 0x221633e8a1709a9 0x24164448bc101e6 0x1b9248ec4530859)) (q (w 0x266434047ab8f56 0x297609a8bb693a3 0x20d2573c5ef169d 0x19c22b4b1d831e) (w 0x2e5623c84731647 0x185c30f82751555 0x2f8633387d2975f 0x1aea5f1c14f0715)))) (q (q (q (w 0x2a3442c43ab8756 0x21bc2944be5966a 0xe942a6813d0d36 0x2fa6371869a97cf) (w 0xe6c5f5c35107bd 0x2fbe2788b8297db 0x63a5f8c06504a9 0xf82371c69b0dc6)) (q (w 0x266c3404bf3853e 0xa7c2df8bf587c6 0x21625fbc61d0c2e 0x2fe600880150016) (w 0x63a5fdc00902dd 0x4d45b84bfd80ee 0x7040dd87ed1022 0x1dc414f888097ff))) (q (q (w 0x14a4600c5e50c3a 0x30162e28b849807 0x2ef637384f11779 0x2f5a603c3b90d51) (w 0x21bc2934bd78676 0x149c52384d49813 0x302e24584f101ca 0x22245e080e3174d)) (q (w 0x4d460588930ce2 0x6bc0e088350fda 0x224c2458bc2974f 0x2f0e5f088a31122) (w 0x299c5e1867117bd 0x27ec4cc8ba7111a 0x1ed43dd87370e2e 0x2d3c2f286950f7e)))))))) (q (q (q (q (q (q (q (w 0x22542b888110a82 0x2f8445186370aba 0x226c20b856f114e 0x22944c2889d1122) (w 0x1fb42788904974f 0x24160d781c1106a 0x299c5bd89f50d31 0x2f042458905111a)) (q (w 0x1504336866f1126 0x157444a85711022 0x24162b788a70c6e 0x2e9a442c0e71109) (w 0x226c20b88a5120a 0x24165f088a31122 0x27d648286611309 0x226c1b1836917f1))) (q (q (w 0x2f0e3b58526974f 0x20d43f6813516e2 0x1b0a5efc1af0382 0x10b422585251802) (w 0x122c5ef888d14ce 0x229c2a086631126 0x22542b888110ade 0x105c4fa86610aba)) (q (w 0x228c48288911136 0x302434c456f97c2 0x1a52361c3a5027a 0x1edc29286270bba) (w 0x1c4ee84788bbb 0x27d622b890580ce 0x180444f4c01885a 0x303633087d29813)))) (q (q (q (w 0x162a607c98907bd 0x12fc3534c118ade 0x304e16e8b9c897f 0x15341d689f70d31) (w 0xf0c35349f78c6e 0x2ef60728bbc982b 0x6bc41a848b17fe 0x13525ffc1c10fda)) (q (w 0xdc0ec4c1781ce 0x22161a488849833 0x306e27880e5173d 0x19f260ec0e509a9) (w 0x1cdc3d283df15fe 0x170a57fc7630eb6 0x189a60fc6ed0f12 0x1f0444e84d30b5e))) (q (q (w 0x22243d2866f0eb6 0xd4431b88850cfa 0x20d404784569843 0x1064072847308f2) (w 0x229c57f84d309aa 0x2ffc44683511842 0x143444987ed0916 0x148460884e509f2)) (q (w 0x15bc448889b082e 0x2ffe5f088a3114a 0x14cc5c88bad10b1 0xcac312867c8a67) (w 0x13544448bc11843 0x1af450889990cde 0x2dc430086e7113a 0x2f060d7883501ca))))) (q (q (q (q (w 0x261c4cc872f1705 0x57c5f24c238dce 0x22746118b71106a 0x227c5e0888d0c02) (w 0x1fb4096806b1502 0x143444985350a72 0x304427284f90976 0x226c20b8bff112a)) (q (w 0x228c452856f1122 0x1534361456f97c2 0x58c0af88588d87 0x2f961cd8a049783) (w 0x105c2b7850b1821 0x1a8a285c8911136 0x1534293456f8c9a 0x219c3f64bff826a))) (q (q (w 0x6ec0da888d054a 0x304618d865890cf 0x1aa2433c1b910cd 0x2fe2608c6a31822) (w 0x2cc42494bf99136 0x8a611485c29663 0x15ee2bc857b082d 0x1aa2612c44b0a49)) (q (w 0x2d82613c61d04e6 0x30a66088b618986 0x17b22f3c5e70d29 0x19b45a7478d8f1a) (w 0x1a542df8ac89857 0x163c3144ac98cf2 0x30be2208616985b 0x1902618c2cb0c3d)))) (q (q (q (w 0x190633c8681060a 0x8a633c82290cf9 0x156a3c4c6f30f12 0x22222adc7390ee6) (w 0x135431583230cde 0x1a644f385868e73 0xf7c4f885868ee7 0x179e31b85e693e3)) (q (w 0xe32619c6fd0409 0xe6451b4c358772 0x30e618682f6986f 0xe3261dc391071a) (w 0x30c2524c3d82ae 0x11145d74c3f8a76 0x310e07284d69883 0x2eba622c0c510f9))) (q (q (w 0x18aa623c40b0b8e 0x26645644c49890a 0x159c20b4ac98f6e 0x1c041254c4b8ad6) (w 0x17bc3514c4d8dde 0x141427d8416989f 0x145c287841689f7 0x143e61f85348a0b)) (q (w 0x14e261fc39b07bd 0xe6c1f04c5182aa 0x31561de86a698a7 0x30417b4c578c9e) (w 0x187a62cc389071a 0xc6c32d4c5b846a 0x1034208850a98bb 0xf3c1e88bf898bf)))))) (q (q (q (q (q (w 0x15042a486a71022 0x318e071818c98c3 0x3196237846b0a69 0xfba633c5f10d49) (w 0x112c4d64c69876a 0x27ec269852518d7 0x171444e4c6d8eb6 0x31be44f86011502)) (q (w 0x31c6239843f0859 0x31ce03b8b351639 0x106a63ac4530a1d 0x1ae41f9874d0806) (w 0x149c015805d015a 0x17626a84d30a4a 0x14fc0968bc11639 0x106403b84d3090a))) (q (q (w 0x100e2398477175a 0x1c1a4d5c21d1355 0x2612158c2b10dda 0x20c23d4707975e) (w 0x18b417f86428107 0x11542394b1d8c4e 0x305e2768c1698ef 0x105a63cc41118e9)) (q (w 0xe2a2b7ca1f0ade 0xac20d4c7b817a 0x17263ec4d509a6 0x2b243bd405d8916) (w 0x31fe2c38ac98ef2 0x14ca640c41f08e5 0x1ea42c345338186 0xf2c1e38bf88f53)))) (q (q (q (w 0x3216206857c9907 0x1aea564c6371591 0x1f4a154c2a9055a 0x2ad433c42ad8cda) (w 0x18dc306860f0d2a 0x2ad6312832a8c1b 0x1c5c0738349182e 0x321e3bb875b0f02)) (q (w 0x161a644c0f30321 0x228c54088a71592 0x4cc0968bb49593 0x204441a80f3031a) (w 0x95464181b3034e 0x187c22a85f10592 0x2254201c4030c2e 0x2bbc3f687390916))) (q (q (w 0x19e433e8ac10b7e 0x1f043ad87810dd6 0x19bc444877b1332 0x227c3bb8601113a) (w 0x28a421986808e73 0x113c31686ad0646 0xac07685df089a 0x122c26984d50a4a)) (q (w 0x287c64186a681db 0x226c44885c70b92 0x19bc4448aef0806 0xf8c201888c8647) (w 0x18b2201c61f053e 0x16fc201444d8bc2 0x19bc44483230d02 0x225444f8601113a))))) (q (q (q (q (w 0x18e464387ed01da 0x19bc44487390c6a 0x1f044cc8601113a 0x1cdc375875b13f6) (w 0x22643c087770ef6 0x2a0444f8857111e 0x22944518ac90b0e 0x30341568a831126)) (q (w 0x1dc23c40ed912e 0x135c4e081908647 0x1ce62348b4a8807 0x185a564c44108e5) (w 0x172c5d74aef88d6 0x2c8c23c4b4b882e 0x1462591c427135e 0x2e525dac40b0822))) (q (q (w 0x11ac3d84c0d883a 0x2bbe5778bae8f63 0xe423d8c7b1169d 0x1dac0c94c8385e2) (w 0x3b2643c1470a52 0xee45e340ed97c2 0x27ec02e4bc78726 0x1762c387770eb6)) (q (w 0x1e7a170c70b05c1 0xcec5994c8b8e86 0x1dc5cb8bae9667 0x100a5cbc4d114aa) (w 0x1ebc3d286eb0eb6 0x16fc2198b968807 0x226420187890cf2 0x100e3048189111e)))) (q (q (q (w 0x1e22156c2ad1125 0x1e263d28679086e 0x100a5cbc49d0a71 0x229431b866f17aa) (w 0x154c2a785a70cc2 0x225c0768547112a 0x228c54088a7055a 0x1f22201c89f0f92)) (q (w 0x13442018a830cc2 0x100e44b889f055a 0x2f561cd82dd161d 0x127c20b8b351495) (w 0x14e444d8891092e 0x20d40a8853b08a6 0x15042ab88110806 0x3b44538547112a))) (q (q (w 0x2f944454a4b912e 0x22343f6887d06a2 0x66c0d0819d166a 0x135431580df05a6) (w 0x18dc3c4875b0f82 0x22642d38661114a 0x224c5408609111e 0x54429c84851496)) (q (w 0x100c41a88950a82 0x154c2ab88111146 0x229c07685470a9e 0x302444e8585112e) (w 0x3142201c89701da 0x199c201487d8942 0x1bfc63e44038fa6 0xf345e54a4b9452))))))) (q (q (q (q (q (q (w 0x1d843cd4bcb8726 0x10442f78c1097cb 0x2f2c2e48b2a9813 0x1e2431a86a718c2) (w 0x134c3b1875b0e6e 0x22646048b950832 0x15244088541111e 0x2a0433088a50c12)) (q (w 0x3b42a285430b4e 0xab445188950916 0x227c3e488970806 0xab607688970b0a) (w 0x31cc0c7815f1069 0x222a5e5c077025a 0x1a9c1c98bc706f6 0x11843c486350c4a))) (q (q (w 0x261c391872f0bf6 0x169c44788990dca 0x19b44498487113e 0x121429c812d1146) (w 0x100c15680ed0a82 0x314633088a50cde 0x2f2c41a8a8d1781 0x19bc4448c51176e)) (q (w 0x14e4096866d1126 0xab40768541090a 0x15542a88a4a9783 0x67420b8811085e) (w 0x1fb441a8b35093a 0x135460b853901e6 0x22444c3875b1796 0x150444788991136)))) (q (q (q (w 0x314611782129497 0x105c2e385bd0c3e 0x20d459a8095093a 0x22445e585391912) (w 0x114c23c80771136 0xde259ac88908e6 0x2f1c44582dd089a 0x8a2226c8890726)) (q (w 0x1a9c37f86350f0e 0x113407a84310836 0x1e5c50884d509a6 0x2cd437286e70e46) (w 0x1824525872f0f4a 0x19bc45288891502 0x11e423984530cc2 0xab40768541112e))) (q (q (w 0x19b444985a70806 0x228c44f88910b2a 0x19bc22642ad9782 0x12ac3c486350d4e) (w 0x19844528c09082e 0x1e5c54085fb08c2 0x1d743ad87370d82 0x106420f84d30ec6)) (q (w 0x223c44c889b055a 0x169c20180ed0a82 0x227c448866d1126 0x2a0a076cbc11146) (w 0x225c33680ed0cc2 0x10442fb40ed8fa6 0x100e23589ae855b 0xc261ef83090cf5))))) (q (q (q (q (w 0x114c4f285330a69 0x1f4c33380ec889b 0x12ae210847881db 0x1352299c5d90d2d) (w 0x122c26945d98916 0x225e21f8b948f13 0x281244cc1b901d9 0x272c1c54a4b8c6e)) (q (w 0x109c5fb89849507 0x1394452851d06a2 0x10fc285846b0fda 0x3b462f847708f2) (w 0x2f066378616966b 0x142c2358b351502 0x3b423b8479087e 0x3942458b9e966b))) (q (q (w 0x2fdc201889c978f 0xd4444f8a810c02 0x224c2808b51114a 0x224444d80ed178e) (w 0x102c44b440389ca 0x22765f088a2912f 0x225459a80770806 0x106452a44038fda)) (q (w 0x114c449847301ca 0x226c4488b530a02 0x142a52ac83509ca 0x228414f845314fe) (w 0x56c43383e30a76 0xe6c3d7888b0e6e 0xd4431b8a4b0cfa 0x162c2728a55114a)))) (q (q (q (w 0x1fb40dd888d0346 0x2cd403b889d036a 0x6d444688350806 0x3b42c581bb0346) (w 0x291c26c4403914e 0x110438348678a4a 0x142c23c8707883e 0x129c271488b81da)) (q (w 0x107404d8009006a 0x149463584d8894f 0x1b943738a451422 0x224c072848b0322) (w 0x3b462f8623094e 0x129e03b8835112a 0x1c4c1ef83a905c9 0x144448b670e16))) (q (q (w 0x14a424681450cd6 0x112c00d8b730a4a 0x215c44784730136 0x1cbc3728a451146) (w 0x1fb40728191130e 0x19a44498707106a 0x222c03b84a71146 0x68c0da888d0fda)) (q (w 0x142c44a85890376 0x100c2a085750ac6 0x26e44c88a701da 0x30aa201c66d1309) (w 0x1f4a246c47308d6 0x2d44201848d084e 0x226c076850109fe 0x187454044039122)))))) (q (q (q (q (q (w 0xf8434d829f0bca 0x223439787b514ce 0x224c2458bdf18da 0x153407684e50806) (w 0x26c40888a7112a 0x11a44d789848807 0x100c2c5809b0afe 0x2d3a246c0ed18be)) (q (w 0x26bc246861718de 0x15fc2348bb90816 0x317c201858b0136 0x27da246c0ed1136) (w 0x187445284a7853e 0x2f7c4468a810cc2 0x1234449842d0916 0x15fc2058bb908d2))) (q (q (w 0x22542a684030b16 0x204444880ed18be 0x1f4a04dc8a70136 0x3b45a88453135e) (w 0x142a201c8911136 0x157c63a448d9882 0x100c540848d0aff 0x26c31180ed18be)) (q (w 0x227c62387c88807 0x162c2af850b1502 0x2274076809b0806 0x100e07281908137) (w 0x2f02246c55f0a1d 0x224444d8b530bde 0x3022287c0ed0136 0x224444d850b11fe)))) (q (q (q (w 0x225c28780ed0136 0x107c3e447079502 0x23fc2b9889f172a 0x224444d87070b16) (w 0x1c1e5f080ed0136 0x2e3c3e4c5bd0f91 0x284222889f0b2a 0x142c53f843f08f2)) (q (w 0x15842c58a81089a 0x3b4448809b0e0e 0xb3411787c88fa7 0x11e405087d3035e) (w 0x17c4222843f14fe 0x143c2268c110a16 0x227c2c585951502 0x317c04d87070ac2))) (q (q (w 0x26e5f080ed1122 0x1a9a050c0e30e25 0x11bc30b40ed8c92 0x314252444d882e) (w 0x143e2b0858a8a17 0x1dca383c68d0c2d 0x11b403a47c98aae 0x1f4e09e852688db)) (q (w 0xe32408c4811169 0x120445f483584a2 0x222e2ab8baa90af 0x22361d68557146d) (w 0x231244cc3511185 0xe9434d489b875a 0x228611f8298913b 0x27c2452c09108ed))))) (q (q (q (q (w 0x1ae2453c4f506a2 0x1a624fbc13f0286 0xea41ef8305860a 0xe6c5758c5294ab) (w 0x2cd6045829894cf 0x5060a081450d6d 0x15c62ba8571082d 0xf7a5b3c549186d)) (q (w 0xe421a5c3950696 0x2eae1c68b8f861a 0x21725e0c399159d 0x2f2e45c80150022) (w 0x15d42b9889b1025 0x2f7e31b86269137 0x2f8645f85fb1179 0x30ae01b829118a1))) (q (q (w 0x17ec2de88bf0c3e 0x310645788bd0b2a 0x111445d866708f2 0x180445e4c51887e) (w 0x3102628cc5118bf 0x22f430088bb0cce 0xf1c5e54c4188f2 0x2d842f886a70396)) (q (w 0x266433c8637118a 0x4b40aa818f0dce 0x131425d8b950a72 0x19b428c8bb50986) (w 0x27b441b807709ca 0x16fc239806710ba 0x31042e485c51186 0x17ec45f86011176)))) (q (q (q (w 0x11e404b808b18a2 0x230445e86031112 0x204c25388aa98c3 0x70446288b30c3a) (w 0x3024229846b036a 0x22e445784170a3a 0x230c2fd88bf18a2 0xa52635c5891182)) (q (w 0x95c0e28c6d8582 0x2e5429c816702aa 0x31ac208850d0976 0x19b42db8a6d0b12) (w 0x25c42e808b13da 0x11cc03386031112 0x22fc62085c508f2 0x22f430088bb0bf6))) (q (q (w 0x180445d866718c2 0x11ac23a450d917a 0x18dc2a38c7e94db 0x31862a48b929883) (w 0x11e2635c00b1795 0x16dc14a4c6f9856 0x31d62a3805c98e7 0x222263fc0850535)) (q (w 0xadc14c4c8d8bfe 0x57c07c819a991f 0x324e048847a9923 0xa7264ac4bb0945) (w 0x1a9a64bcb1b0432 0x16ec14e4c99861a 0x22ec036850d1937 0x24445288bd0c02))))))))) (q (q (q (q (q (q (q (q (w 0x327e30188bc993b 0x22aa64ecc9d1112 0x2fb646187ef17da 0x144c4588c430fdd) (w 0x139445c88af16a2 0x105a621c50d0832 0x284c5b8448d891a 0x4b40af88371886)) (q (w 0x130c25d87ef0a72 0x22e445784170a26 0x217421388b118a2 0x143430088bb0856) (w 0x14d2650c8bd193a 0x114c2af848d0942 0x22e44578ca10822 0x10ac42e842718a2))) (q (q (w 0x143445e86011176 0x176c34b448d993a 0x32862da8bae8abf 0x328e2dc8615052d) (w 0x187c16082c30395 0x2d842f882571946 0x14e40af81551942 0x17ec45f86031112)) (q (w 0x180445d842b10ba 0x11c42468c9d117a 0x114c20b84bb0a1a 0x2c5445788b918a2) (w 0x22bc22984170976 0x10ac42e8c511172 0x143445e86011176 0x30c29a4b61993a)))) (q (q (q (w 0x21745b085358a76 0x22f430088bb0856 0x14625b0cc9d0a1a 0x2d842618a1f180a) (w 0x314445c88af091a 0x22ec21385fb117e 0x123628688bd0c02 0x22ac4c3889b159d)) (q (w 0xa7c1608135031e 0x11dc30e881300ee 0x20dc5ee85190aea 0x105c237846915ea) (w 0x314445c88af0986 0x17ec45f86031112 0x22f430088bb084e 0x146624688b30a1a))) (q (q (w 0x1b8a44dc5b50c2d 0x231403b83ad0a9a 0x179423585ef08ee 0x22ac40981351136) (w 0x6a40e081b5106e 0x31442088bb50a3a 0x22ec21385fb117e 0x22cc28688bd0c02)) (q (w 0x1e945f7451d891a 0x1d8c3ad87ef0e6e 0x22e44578c430a26 0x109c45885fb117e) (w 0x20dc28686011176 0x123464e845715ea 0x1b8e45e86031112 0xa7c44dc5b50c3d))))) (q (q (q (q (w 0x22ec2fd88bf07c2 0x2b3e28688bd0c02 0x1d6c3c486671181 0x10642728acf0e5e) (w 0x180445d84271162 0x1234459850d117a 0x2d86160889a959f 0x22ec2fd889b117d)) (q (w 0x226e28688bd0c02 0x226c15b86a71555 0x314420b84c50a32 0x17ec45f88af1172) (w 0x226e45e86031112 0xc7c62082ed1181 0xadc19d88c51796 0x18745fb86ab0b92))) (q (q (w 0x22d41c9889b0c2e 0x217427286e3159e 0x146424688b30856 0x314420b84c5098e) (w 0x2d8445588af1172 0x17ec45f86011176 0x327445e86031112 0xbb6461851d0a1a)) (q (w 0xbb430086611175 0x39452942ed917a 0x130c25d8538891b 0x131e04c84788977) (w 0x14362c886330ce5 0x14662c389fd0a49 0x14762958a4709a5 0x2172371c2eb0711)))) (q (q (q (w 0x147a44dc16102ba 0x190228dc51b081a 0x22e4635451f9916 0x27f6178838a8c83) (w 0x11dc23c846916a9 0x13b458188c2948f 0x22c14d4a5389ea 0x10b433185d6959f)) (q (w 0x8625aac5b50882 0x138408b4b618b76 0x8cc10c44e1807a 0x2f2e1058294976b) (w 0x2fbe1da83b30c81 0x30161c680c10711 0x105a620c135031d 0x31464f28c43883e))) (q (q (w 0x2032635ca1f0a71 0xb743144c8b875a 0x328615b861c993b 0xf825a6c10b1699) (w 0x28241f14aeb95d6 0x329605e81dc9947 0x325c10c81eb04ad 0x329e64b806915ca)) (q (w 0xe641a18a0907bd 0x32a64cc867a9413 0x2b62655c2511875 0x76414e4cad8b8a) (w 0xfec5ad4caf83b6 0x26454d4cb187f2 0x32d616081ce9967 0x1b410c842716b5)))))) (q (q (q (q (q (w 0x26414d82990462 0x109c0368c96996f 0x328a65cc47908ee 0xe641f04ca38686) (w 0x32f62b6881c9977 0xca265fc2dd0c55 0x165c55e4cc185ba 0xb146344cc387ee)) (q (w 0x331630b895a98d3 0x19ea62ec69f18b9 0x1a52663c9990c6e 0x1d5a664c7b70c6e) (w 0x314a00cc0190902 0x2fc0cd4ccb8542 0x12f429d4ccd82be 0x45a5e7cbcf094a))) (q (q (w 0x2c1a667c007001e 0x9d42fb4cd18356 0x2ebc220847899a7 0x159425f8c6a99ab) (w 0x2a3225fcb2f081a 0x107c47f4cd7812a 0x336e234845699b3 0x277266ec44113b9)) (q (w 0x1c455e4cdf887e 0x32c0bd4ce180de 0x163431440cb826e 0x33962e5861699c7) (w 0x20a2673c0f309a9 0x33a646c884f0266 0x29ba675c5570b0d 0x3cc3894ced81c6)))) (q (q (q (w 0x44005874a99df 0xacc0054cf192be 0x9b412b4cf38572 0x76414a4cf5852a) (w 0x7dc008800b03b6 0x33e62758b9299ef 0xa6414a80631831 0x33ee2458b929833)) (q (w 0x33da67ecc051831 0x33f41c64cf7802a 0x1cb267fc24d19fb 0x54424800b0022) (w 0x544324d019092 0x934128800b1a07 0x446814d0591da 0x66a681c8ed0016))) (q (q (w 0x1872683c0f902ba 0x18dc3614d0984e2 0x342e3d4867c8d87 0x85e01b8099042d) (w 0xe22686c0c50a7d 0x8c414a4d0f8626 0x122c67c4d11846a 0x344e1e08c5899f3)) (q (w 0x196225ec4bd0945 0x17c46504b2d965a 0x93458c838c9a2b 0x343e1858d0e9a2f) (w 0x20ba32bcb2d0cad 0x2052596c5470a92 0x66a68cc8d10a92 0x34760878d1b8126))))) (q (q (q (q (w 0x34740ed80991699 0x34761288165165e 0xe3268fc48112e1 0x155c4a04d2182ca) (w 0x17624a0cb2d103e 0x1be43c3475f8ebe 0x1ca63db87288f0f 0x1a9c352846f0bed)) (q (w 0x348e1de8388965b 0x541d982e9070d 0x349614782b30572 0x2a22286c6670a19) (w 0x199c2c849419282 0x5c4fe80c30c66 0x19a429784bc8b23 0x84414d452f8c66))) (q (q (w 0xd401d829a9513 0xaf415b8d008077 0x26c107884a9a4f 0x95a694c6030c02) (w 0x3444695c29b00ca 0x34b611a823103d6 0x1862697c3b907dd 0xef43524d318b8a)) (q (w 0x18044254d338c9e 0x2aca69ac84d0cc2 0x173462d4d3790ea 0x212c300884c98b7) (w 0x34ee1b48d2e9a73 0x14e269ec2bd0c3d 0xf3c3534d3f82b6 0x221627888849a83)))) (q (q (q (w 0x122c4334d438fce 0x237427887f090cf 0x230c27887ee9a8b 0x1fac27887749a8f) (w 0x352e13b861c9a93 0x353627584f10ff9 0x353440484ed1299 0x248427a87f89a9f)) (q (w 0x353e6a7892f1aa3 0x1a5a6a9c67113d5 0x13b440149ef93de 0x13b44a54d55928e) (w 0xf2c1f74d57900e 0x19414a4d598566 0xf241e28d009ab7 0x32e60488cb89abb))) (q (q (w 0x18b26adcd5b0535 0x2f9624585d917ca 0x357e11b82330535 0x11da66ac40b19a9) (w 0x358e2058d6188ae 0x1f7239cc73908e5 0x100c4264d659a3e 0x359e03b88030807)) (q (w 0x1bac6b381ab1361 0x251c4b885870f02 0x198430289669363 0x26c430f82c1113e) (w 0x11e422284e50a82 0x24a448689570e72 0x72244fc5890a36 0x2a020e4c1cf0112))))))) (q (q (q (q (q (q (w 0x2d2c20189b18132 0x1e0437581c90ada 0x24a428d889f0b0e 0x251c27288030a82) (w 0x2e54261847900ee 0x255c2c487390816 0xa4c1c841c9921a 0x100e08482ef0336)) (q (w 0x76239cc08d14e5 0x944652489f9962 0x2502539c38b071a 0x1d426b3c5410a72) (w 0x194c20b47518e0a 0x3e407f885c9ad3 0x16561ff85949ad7 0x31720efc59f03bd))) (q (q (w 0x184236459f8992 0x17e62d185f888db 0x35425b0c03f16c1 0x4046b54c5d9a9a) (w 0x203e00a880e9a9b 0x2d520ebc1d71985 0xfd45984b5587f2 0x32de0038cb69663)) (q (w 0x291a65cc0071971 0xfe46284a478986 0x12fe20a84be98a3 0x46248ec40b1239) (w 0x203a08ac1150012 0xbc42c8411983ee 0x203e0078caa8b23 0x202655c2710bed)))) (q (q (q (w 0x115a040c6b10d8a 0x187a362c06b0a62 0xeb45504cc38586 0x35ae2a085389aa3) (w 0x33ee2a4813d19f5 0xfba5fdc00717f5 0x16e45da4d6d9522 0x33dc5fc4d6f807e)) (q (w 0x187c30e85a104ee 0xd5c1e383ee9ae3 0x356c13882569ae7 0xd5c1f74d75852a) (w 0x2aaa6bcccf71aef 0x168c30c4d7b8816 0x35d430e4d7d8b42 0x35ee6bd85d69aff))) (q (q (w 0x131c6c0cd6313b9 0x361603684769b07 0x25126c3c0691831 0x1f226c4c7db0902) (w 0xf9c3524d8b8c6e 0x363604a84aa87cf 0x363e084810d195d 0x364604b80910e59)) (q (w 0x2bca6c9c0971561 0x546574d95874a 0x7dc67980111b2f 0x1dd2679c2b30572) (w 0x258c0058011002a 0x24cc2ec89209b33 0x18dc4984d9b9296 0xe0419c4d9d925a))))) (q (q (q (q (w 0x1ea63d486809b3f 0x18726d0ca9906dd 0x21bc34c4da38be2 0x1e4423c486f97fe) (w 0xecc6b84da58536 0x33da6b8c2c104fa 0xe2a6d3c3b50766 0xecc0f88a7d10ea)) (q (w 0x2c9e1648b269b53 0x187a6d5c5f10d51 0x195c6334dad8b9e 0xebc0f14daf8be2) (w 0x257c31b8964875f 0x18dc678496592c6 0x4400a87751196 0x4624b2c9650016))) (q (q (w 0x540ec4db185ce 0x25f431b89789b67 0x29f414683ee9b6b 0x1bc43954db78766) (w 0x230431b88c28de3 0xda415c83ee8e57 0xe34035816c9b73 0x351c4584dbb980a)) (q (w 0x175656485d49b7b 0x2b2663883f908e5 0xe2a638c28f08ed 0x2b8a686c1671a1a) (w 0x4bc35c4dbf812e 0x56c29d4dc18262 0x37166af868e9b87 0x371e1dd82e7070d)))) (q (q (q (w 0x37261db8153070d 0x17626e5c6570d49 0xab432c4dcd89e2 0xc5c156cb2d1b96) (w 0x37462988dba9b9f 0x372a6e3c1571b8d 0x187a6e9c2ad04ea 0x279c5794d7b9af6)) (q (w 0x172430f49e78b0e 0x2f2a6ebc2c91bab 0x172469c4dd98572 0x340452c82c90c3e) (w 0x30622e4c3b50766 0x16243474d0182ce 0x39c56f4ddb8b3e 0x2bd256fc34909e2))) (q (q (w 0x26452d8ae500da 0xb741954ddd841e 0x27be4f786289bbf 0x36926f0c3bd0715) (w 0x2de43534da58132 0x44005877e96f3 0x30126f1c957002a 0x2c0ed4de5849a)) (q (w 0x180c4864de7802a 0x180c3bf48919122 0x180c4b3485990b2 0x37ae04d8de98c0a) (w 0x23526f6c133103d 0x378a6f7c8d70c02 0x180c0e44df18c06 0x130c20b843f0136)))))) (q (q (q (q (q (w 0x1a3c33185050d4e 0x1a942d185ef0c2a 0x7261f78a431122 0x7243278df117f1) (w 0xfbc1628bb31486 0x1d1c3008de28393 0x185a448c3c70796 0x2c5d9c5a10b46)) (q (w 0x2fe60e483cb078e 0x22446f8cbb30021 0x7241e583c70cc2 0x2ecc00a489197f2) (w 0x7241e383cb1122 0x7241648ad28393 0x22463cc86e68393 0x2e9a5fcc1471bd9))) (q (q (w 0x7640ed8c6d0c06 0x540058de303ee 0xd8c2d185f10022 0x18620ecc1c906d2) (w 0x1a2c34381d907ce 0x18043a341c98392 0x4c0ecc017121a 0xee41c443e7801a)) (q (w 0x2e9e1dc86a48d0f 0x31b60fc823f0529 0x37b63fc80a11161 0x37ce07980e30ff1) (w 0x21c26fac6031271 0x37de00880150016 0x1c01b82570531 0x4f40a3880c9bf3)))) (q (q (q (w 0x37f609a88149bf7 0x8546ffcdf90431 0x39446642158462 0x22c2700c7f11072) (w 0x380e6f987ef01ca 0x1d1a4a1c9431bed 0x254c00880150016 0x33c600a8cf09bef)) (q (w 0x3816461820112d9 0x25d2703c60312e5 0x3cc1964e098c06 0x38360998c629c17) (w 0x92a707c34307bd 0x38461bc837b00b6 0x41e07e810703b5 0x251c709c5fb1291))) (q (q (w 0x385e3b58bfe9c2b 0xcb232ac4c50ca9 0x1c8c35e837d050e 0x29ba70cc6e50dce) (w 0x32fa70dc2a100fa 0x15b43534cbf8916 0x24c448f881d1c3b 0xa8c15288f29c3f)) (q (w 0xeb42a6886e8547 0x22c47018c12854b 0x24a42fd892a90df 0xa6a711c5f11c43) (w 0x1f44204e258412 0x38a62a787429c4f 0x1d121d5c3a90755 0x38a2715c5530a9e))))) (q (q (q (q (w 0xba41c54e298aa6 0x38440f082049c5b 0x377c16e8cc10052 0x8120f0c72113f2) (w 0xcfc35d4e118052 0x54c4f54e2f868e 0x38ce2258bc49c63 0x327271ac23f06fd)) (q (w 0x81264ec92d1b3a 0xa43598e378df2 0x38ee04882989c73 0x27aa71ec09715c9) (w 0xaac2414e3f8122 0x39064fb818e8907 0x1ab2721cb051241 0x1bbc3c64e458286))) (q (q (w 0x24ac527861e8f1b 0x18044934e478b4e 0xaf415b886a9c93 0x39365da861e9c97) (w 0x782727c7171981 0x16c35b86fd0e06 0x18043118aac83c3 0x39463308a1c8e07)) (q (w 0x162a381c7031251 0x2902729c4e50a82 0x377c1bd80df025a 0x395616e89f90e42) (w 0xde4056802903c1 0x1c846ef8cc106f6 0xb741ef872f13f2 0x8143c385c2815b)))) (q (q (q (w 0x87421d802903c3 0x19ec33e8ddf1982 0x1cc43d3871113a6 0xde42f08c9c8053) (w 0xd1401487230f2e 0x2ab45668ac705ba 0x17ec30089270cce 0x1a4413e88b11252)) (q (w 0x862014c8e50736 0xa44664787845e 0x274e72489288053 0x2b1e1ef8e550e5d) (w 0x327655686011251 0x1ca630e87290dc9 0x395e58d8b6108f1 0x228272cc2bf1609))) (q (q (w 0x22860c7837d00ee 0x24a272dc0770535 0xb047104e5d8bf6 0x15fe208857e9cbf) (w 0x27bc34b85e116b9 0x187449785e51b3a 0x180449589270ed2 0x1a4472f89290bf6)) (q (w 0x2334458892d05ba 0x24bc6a7835293df 0x1b543568e470d66 0x1c5402a807b027e) (w 0x377c6f6886f0faa 0x290c19d81bb036e 0x180449589270582 0x1fe470189290bf6)))))))) (q (q (q (q (q (q (q (w 0xe8c1cf881d0366 0x23ec4f78393074a 0xb7442088691246 0x1c0c46688b1125a) (w 0x397c01443538052 0xdbc3008a4e93df 0x9c452189290c32 0x293e495886b04da)) (q (w 0x95c2dc806d16b5 0x82c52781f10c3e 0x249c04c82990536 0x69c49589290c02) (w 0x27bc1a980291cba 0xd4e2e3861e8053 0x380c1a18b0d1c1d 0x273a4f7c8b10ff2))) (q (q (w 0x3bc3564a4f83f2 0x8c21a873a961b 0x119402784b9014a 0x63c0c685870d32) (w 0x1df43da817d02f6 0x1c9c39086df0d7e 0xe94099855706f6 0xc341858a42814b)) (q (w 0x119615e8e20886b 0x2d761e783d110d5 0x22864c387211141 0x249a6f6cda31c41) (w 0x24a46ba86010416 0x3884730c61d1c8f 0x2a9a732c86b1cc7 0x399e4988b5d057a)))) (q (q (q (w 0x1872734c4470c3d 0xdc5da4e6b8d42 0xaec73387d49cdb 0x399e490893116ba) (w 0x18d43228ac1125d 0x15b4733ce670d4e 0x261c4cc8995123e 0x24841f1872f0e66)) (q (w 0x39be14f83431262 0x19f2232c46516b9 0x1ccc4cc8e719762 0x18d4322892f07c6) (w 0x39bc2bb84650d4e 0xa7c45883431262 0x1cbc4c38c6288cb 0xe6409983db1cdf))) (q (q (w 0x210414f8465103a 0x274a1edc8b10686 0x36b420b44658416 0x39d60d887d49ce7) (w 0x39de5ae80ed10d5 0x2cc273cc5490fa5 0x32c3e9845f019a 0x1b6c522817d02f6)) (q (w 0x2b472889268197 0x21a447d85fb0bfa 0x2b649688b111ca 0x24a4598c5e10c51) (w 0xaf45ae86a70c6a 0x1f041bc80ad1256 0x9f41f0872f0e42 0x22c449682dd11ca))))) (q (q (q (q (w 0x12c43214e51853e 0xe4c35389308c87 0x16ac1108e389cf7 0x287433d89cf1bbe) (w 0xb744348923125e 0xe541cb88b1125a 0x16c45664e3991ca 0x15c0c74e7d8cea)) (q (w 0x3bc0eb814306fe 0x3304197834101d2 0x18d43148e391cfa 0x1c843e089991cf6) (w 0x1cbc399898713f2 0xe5c458892d05ba 0x2c120ebc8e5072a 0xaee49082bd0576))) (q (q (w 0x21aa582c2b71c41 0x1a9c3278b050576 0x9f40eb83e3143a 0x23941c9829f1262) (w 0x394442081b503af 0x193c43542bb9262 0x24ac50e8e1f1b46 0x11940568cc116ba)) (q (w 0x51c11f829503f2 0x27e439088a106f2 0x24b416e893104fa 0x2d72056c1731162) (w 0x228635386a31c8e 0x193c6d18e6110d5 0x287445086131256 0x2b439783df07c2)))) (q (q (q (w 0x23940148931119a 0x105c1a98926815b 0x21ac49486530c02 0x23f44928e470bde) (w 0x24c47118e210ca7 0x17ec55448a18052 0x24c435388a11252 0x2b605683930052)) (q (w 0xdb61b685cd0d1d 0xa446682bb0159 0x2392056c7031082 0x19846ff42bb97e6) (w 0x24c44eb829b08ca 0x1aa2450c2990052 0x193c435826d04e2 0xa6c23282991142))) (q (q (w 0x287403b80291262 0x1cbc15d83df031e 0xdec39386bf0e42 0x4cc458892d05ba) (w 0x2334472881d0732 0x2b63818841015a 0xaee6f68e631ced 0x22c446682dd1939)) (q (w 0x27be4f788409143 0x2da429c86351891 0x4b40a38797123e 0x75c6ef886f0e22) (w 0x380c49883db125a 0x22c43fc83431082 0x75e47289ef0726 0x207415dc2bb1261)))))) (q (q (q (q (q (w 0x75c47289ef0732 0x233401488a1015a 0x11ac32985f687b7 0x388c437812d0a7a) (w 0x1c5435f8995123e 0x18ac24280291262 0x377c38887970c6a 0x1aa446688b11c06)) (q (w 0x75c1ed892d0d4e 0x1fe41a189ef0726 0x24c445888cd015a 0x228442088e50052) (w 0x12b422c873a815b 0x3a4077805903af 0x27245e285270b0e 0x1afc3b7877d132a))) (q (q (w 0x24840a3837b0e4e 0x15ec2bb891f085e 0x249449188fb0ada 0x150442088fd10d2) (w 0x14f60998ab887b7 0x3a4077804f0d59 0x1acc0998b89031e 0x1b7c35f817d04ce)) (q (w 0xd0419e837b0e4e 0x248c47d83e107be 0x150447288b110d2 0x172c30f404f8266) (w 0x207429e804e84cf 0x13e42088b107b6 0x3a4077805703ad 0xdfc5e285270b0e)))) (q (q (q (w 0x27ec3be818d031e 0x1cbc39a89870e42 0x27fc5e241d7828e 0x1ab402b805906fe) (w 0x6340c780e901de 0x122427b4059828e 0x29143bb85270b0e 0x24b402c86e5130e)) (q (w 0x1acc0f187410cbe 0x23ec50e83450682 0x47445888691246 0xf6e4728147085e) (w 0x16435982ab1ce9 0x166434892311f6 0x78c15487530905 0x11643a187450de6))) (q (q (w 0x2f142938587095a 0x1b944c38a450eee 0x75c1ed83e300b2 0x247c2178921028e) (w 0x20742b6857b0aee 0x13c1cb8399072a 0x21a4492892311f6 0x210447288b111fa)) (q (w 0x12b44d5404f8a82 0x149c1938587072e 0x383c1a583e308b2 0x75c52286bd0eee) (w 0x2dcc37286e7130e 0x10bc4908147132a 0x15b42bd8577123e 0x21a4492892311f6))))) (q (q (q (q (w 0x1661a1854111fa 0xe6409987ab1c19 0x1fe47018059103a 0x233445080ad009e) (w 0x239401489311162 0xa415d404f9082 0x24c4733892080b3 0x2b639989990346)) (q (w 0xf8a0ebc19d009d 0x1fe41a1829f015a 0xa740968e34815b 0x37c0fc80991482) (w 0x24b416e8ddf1982 0x1cbc4fc8721015a 0x1fe41a1829f07c6 0x12045c1892a815b))) (q (q (w 0x33044fc872f0f4a 0x353c04c829b03f2 0x24843fc8343125e 0x34c471182568553) (w 0x2d044958ccf0432 0xf8c09682af0336 0x27e4391872f06fe 0x7e42328cc10e22)) (q (w 0x26414c829b047e 0x67c3ea82a905ba 0xd0c02c892d0346 0x13c0eb80ad0ff2) (w 0x22c4014893111ca 0x2b1c5574059919a 0x18044938661143a 0x13c49488e51162)))) (q (q (q (w 0x233402c881d0732 0x6b4027405991ca 0x12040d287d4815b 0x239449788a70ff2) (w 0x19d42fe8acc83af 0x24a43308e488553 0x1df42c38d4f0577 0x150414f83e30e6a)) (q (w 0xc9e0ce85771242 0x18043c08e4f1559 0x854347434b8b0e 0xd2c6a785cb0cc2) (w 0x17c44948d7503f2 0x150453f861d0d3a 0x248449288fd0af6 0x1fe41a183270aee))) (q (q (w 0x13c02c88b1033a 0x2334014893111ca 0x1b457242159c42 0x13c04c8b61053a) (w 0xaf404c84c708ee 0x395456a4327809e 0x6943fc8d4f0686 0xc9c49584810faa)) (q (w 0x248461b83e10e5e 0x1642a0804f1162 0x233410a881d0732 0x8b2193c29f11ca) (w 0x1ac402181fd0b82 0x180412540438dde 0x24bc50e80430e02 0x984333865f124e))))))) (q (q (q (q (q (q (w 0x24b416a82db00a2 0x2c841be837b02fa 0x1cc439987210db6 0x2d943ea8cbb0e5e) (w 0xa7c1938561015a 0x22c4434892311f6 0x1504014893104fa 0x85440e839900b2)) (q (w 0x2ed2021c8e5119a 0x35d430f8df90b6e 0x75c495861d0be2 0x13c01489311242) (w 0x20741cc80590a82 0x10c47288cd042a 0x75e11f8a26815b 0xf7c397872106fa))) (q (q (w 0x2874056856116ca 0x16402780291262 0x233410a881d0732 0x3932027c04311ca) (w 0x17c46ba80599bf2 0xaa449586610c3a 0x13c02180291262 0x1cbc3908b208087)) (q (w 0xd240e087f8809f 0x85672f8042815b 0xf1c1f783170d4d 0x11945678b06845b) (w 0xf2c73242a99242 0x24c40218215045a 0x368c49543278052 0x24a4696886b0bf6)))) (q (q (q (w 0x24c4116832707de 0x8b610a80430052 0x24aa193cd2b0529 0x1a84435861d0552) (w 0xa449883c70796 0xaa6021822d042a 0x26547068cbd123d 0x353c2c387810dd6)) (q (w 0x150445887f91c06 0x368c55343db9242 0xd9c0de886b0faa 0xaa41f783db06c2) (w 0x10c0148931119a 0xf6e490822d042a 0x24a46ba81f90695 0x16fc72188cd0c32))) (q (q (w 0x161c3bd89990d02 0x6ac0d38a2b1a9e 0x22c449083db1082 0x150410a892f0086) (w 0x21bc0654215845a 0x318c70186e516e6 0x150445889231082 0x33424940cb8ff2)) (q (w 0x33840f181790e7e 0x249c16d820303fa 0x199c3e9832b065a 0x24b436d8a450d7a) (w 0xe741d086e50dce 0x1f546318e0310de 0x70c42080cb0ff2 0x2d9405681af0382))))) (q (q (q (q (w 0x158440e842f123e 0x150410a857711fe 0x249449188fb045a 0x22c446688fd10d2) (w 0x24bc02180291262 0x724668892a815b 0x33632f892c8197 0x7f649081c91cb1)) (q (w 0x2cd210ac1b7160d 0x21bc496864513ae 0x85440e81c70266 0xcec1b1836b10d6) (w 0x7f415483ef1b72 0x72449588cd1242 0x24c44208043015a 0x174434741fd8052))) (q (q (w 0xf2c34f886b06d2 0x23f447f8511078e 0x19842ea4215924a 0x72432783630d1e) (w 0x249447e88ff0a22 0x21bc06642a98896 0xaa44358d590676 0x36e40e08e0316e6)) (q (w 0x158448f8b65042a 0x233442081fd0aee 0x2b402180291262 0x2482066c22d0a82) (w 0x2b406681af0196 0xa601489310086 0x10e44986031251 0x11bc20b40298052)))) (q (q (q (w 0xca2056c61d14fe 0x3912065c34703f6 0x3a458640cd827e 0x7fc0fd8aba83fb) (w 0x1a620fdc241048a 0x1bd42c741ff8a8e 0x18b2116c6b3042b 0x163c120c6290c86)) (q (w 0x1acc35d86f50f42 0xaa632386a6848b 0x2b216dce031081 0x30c29740ad8986) (w 0x19bc4e9434b8c66 0x1d9427b43db8052 0xc4c35244598de6 0x2cac1f14465862e))) (q (q (w 0x124e22584748907 0x259a27bc5f117b9 0xf7a288c9c714ee 0xd14409452f868a) (w 0x170638682e48a7b 0x1e941ef86930cf9 0x1756300896c8ba3 0x26c315c6031099)) (q (w 0x1d1c300877e8c87 0x194e1288c3c8c8f 0x1a7e3e586030fb9 0x2cd2377c0970539) (w 0x20a2380c2b5049a 0xf52386c8270bf6 0x1cfe1c5839104da 0x52635886d90291)))))) (q (q (q (q (q (w 0x25d2358ce090135 0x1d064b686d98c02 0x63a3a9c0970535 0xfd426c47659312) (w 0xa6c04d47a187e2 0x1dc0fc82810f57 0x2bc2e04281853e 0x25c54440af83aa)) (q (w 0x1f2e60c809a8b83 0x26a434c47f1c55 0x180c04d486f852a 0x3cc5cd8bb69127) (w 0x1cbc079870e9143 0xec637883b08e1f 0x2782378c0911635 0x17ec4bb492380fa))) (q (q (w 0x27be68b809a9357 0x23ca515c75b19cd 0x180c4784a898bf6 0x17ec4a34aa78136) (w 0xa8615089229553 0x3222491c5fb1275 0x13ac2c34aaf80ee 0x2aee2458bfe9573)) (q (w 0x200a563c13516d9 0x151c3af4ad58c06 0x93415a8298960b 0x2ba444c87ee856b) (w 0x2ba459f87f29133 0x1ea62a387a8960f 0x134470180e70fcd 0x7dc0088de6961b)))) (q (q (q (w 0x29742a489a4966b 0x2cfe301805c934b 0x15ec20b85ef0d51 0x2d7603e8cee9683) (w 0x2b1a5b2c4190f11 0x9546024ac78a92 0x33c25b6c2f7001e 0xf046d54bc592be)) (q (w 0x1f8c1a287cc97e7 0x30f62758bf697ff 0x24ea624c06302d9 0x1d1264ec829026a) (w 0x1f7265ec5550aa2 0xdfa668c60300fa 0xf82670c32f050e 0x1c8c397837d04fe))) (q (q (w 0x209a13fc6e5130e 0x27c2678c27f0732 0x2baa695c4eb068a 0x19e2144c2850512) (w 0x26a698c59d0b32 0x3cc4594dab99a2 0x281c705491f923e 0xa0c4f94de787c6)) (q (w 0x27ce0c88a6f0dce 0x5b26f6c1571c61 0x20aa6ffc0070012 0xc4408c4e0d8aae) (w 0x38860a388a89c3f 0x19ea576caed12e9 0x388e3528635179a 0x38c60ab815310e1))))) (q (q (q (q (w 0x1a0213cc2790c39 0x21aa71ac34509d6 0x14f44164e398776 0x19041a28d988a7b) (w 0x27c627589f09c87 0x4400580150ecd 0x2c00a87569c8b 0x151c49c4e478022)) (q (w 0x9cc6d14e4992ee 0x1c6e38d83549c9b 0x14aa727c4870e75 0x2cd2227c145089e) (w 0xb2408c4e5184d6 0x39561dc8a2d055a 0x63a1e5c3cb1b5d 0x1e4c6974e598266))) (q (q (w 0x7c41e38b2c9cbf 0x7b40f882ce9cc3 0x1c8c35e8ce09cc7 0x2cb2670c6e50dce) (w 0x13ac4d24e658c92 0x39d613e8a809ccf 0x39de1f782cb038d 0x368a723c95b1c8d)) (q (w 0x51c46e4e7b858a 0x2cd43434e7d927e 0x3a065168db11cff 0x25ea741c07d0321) (w 0x13b44004e858902 0x3a263378de89d0f 0x135a745cb910ee9 0x1f45e34e8d937e)))) (q (q (q (w 0xf2e0f883ca9d1f 0x3a462ec8a131329 0x21cc4838c7512d5 0x142a63ac93712de) (w 0x15b469f838b097e 0x16e430f450b82b6 0x3a56235861c9d27 0x1f3a591cb23135e)) (q (w 0x63403e87d7028e 0x38344c04e978322 0x3a662fd89749c1b 0x25ea74dc455135d) (w 0x36a274ec9750bf6 0x2c6d94da985ce 0x233a6d9c01103ee 0x6f43ee4d199a32))) (q (q (w 0x2e244ca881e9d3f 0x208e4118e449d43 0x391640284ed1255 0x1b12751cd551251) (w 0x2646c846c588d2 0xa8e13e82a29b23 0xf2a586c3211619 0x101c48e43cb8392)) (q (w 0x24760f88dae880f 0x1e32201c15d0805 0x7540fd459b8b36 0x7ee1e1850a83ab) (w 0x147a285cdd10719 0xd5c6db451f9a62 0x2b66be80ac8f1b 0x1d9c3ba8d8b1195)))))))))) (q (q (q (q (w 0x1e2447d47678e96 0x24ea465c3f11226 0x2cd26d7c9370bfa 0x46473f4db784e2) (w 0x318609e8c609ba3 0x287c3538c091ad1 0x7245404e7f83ea 0x3a9e13582549d4b)) (q (w 0x25125b1cb630ee1 0x1edc2f34ea98bfa 0x29143cb85dc8bcf 0x3aae1ad8d2e8bbb) (w 0x1f0a756c15b17b1 0x3aaa757c7e309e2 0xe2c6db82711caa 0xee46e58a2d186a))) (q (q (w 0x3aae0728b889cab 0x15842bf8cd3180d 0xcce199838899a7 0x37226a2cd451199) (w 0xecc6cc4dc985de 0xecc5e24eb1876a 0x1e8447d4eb3876a 0x24a427888029d6b)) (q (w 0x209409e89369d6f 0x3aee15c809a9d73 0x27ac3ba84eb0ecd 0x19bc288476790e2) (w 0x3afe2fe896c9d7b 0xbbc0ee4ec192f6 0x3aa675489489d87 0x233646684eb11a1)))) (q (q (q (w 0x9440b680bb0671 0x3b161c4838b051a 0x2002170c00505c1 0xe1a763c92709e2) (w 0xa5414c8331032e 0x18746be8cf704e2 0x2c9c52182c106ae 0x1c0467b4ec98136)) (q (w 0x39dc16083571afa 0x3a24764809b038e 0x26a380cebd164e 0xd761ae8e779486) (w 0x24543fb8bc7107d 0xe1c60c88611bda 0x83419880771b92 0x9c414a82990e02))) (w 0xd5c30e8d7d19ee 0x3b2404d8a430582 0xd746a78b2706e2 0x198ce891d7a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,8855094760100280189025),(20,117660227911766),(29,96768768532615),(32,3122240455364105195389349438561857214248787978),(33,14362722390),(39,11843327642267988451354),(44,596756619033189680999826817191),(46,19109802627395240610011181250073083938),(64,163421989087055435124835434502),(65,111063963148427),(77,1425454),(80,2066283061724846432270),(82,2535548817783202240660741470543901),(86,1085489020795371696),(87,282270278373146871828672757766),(101,11437526291494759424041),(102,117570471193471488694116358),(118,1139544311153000629),(131,7932973744041330139274),(138,963870386419859607),(140,1026919683100868776),(160,122407096840658888262115334),(164,1825580289944514897476308764278790),(181,878304192523108507),(228,139104932995265),(234,247607957310063223079140941863),(235,96768768598059),(236,126456924553350),(237,873792345753075846),(238,873796743799586950),(239,1859767),(240,277330306866150141094611181574),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(253,9335142492817742848157),(254,117570471175457090184601610),(255,14020088509750865256508),(258,10847144907794660253702),(265,819750800968704134),(266,213862125977699),(267,1035920284480430223),(268,1035927981128999046),(276,931039717331005828323848421448),(278,262474119626695491017844785186),(286,569517102945257209550647640198),(288,921139219441970303187357696050),(290,4125806661722910743014263376384913609589063714),(293,10994736874783114616842),(297,102266259734699),(298,95669055742090),(299,102266125508746),(300,102266259726474),(307,136905372541104),(316,132502963724429),(319,10588723865274370351130),(320,3288653839),(324,2398346977998631288847),(336,2398346971400487747601),(337,1080969473349263407),(338,37783211917454912755327005),(340,1139544311153205436),(342,76473708765688919074701484),(344,2271877479334687806636249575604240),(346,842269349196734606),(349,16711860310),(365,7896026205551489368087),(368,1338782651207984607975840436797446),(369,282280554095039643588122443794),(370,11289920815357093109778),(374,14564114486),(377,837769598330101906),(378,1089973376620331187),(379,1089971177462849682),(386,14020088496554242416693),(388,113650833504975050414424117),(401,1622031),(403,837766299459616934),(408,614091407762740522872661827767),(409,846779546699489450),(421,9003105606939358675099),(425,132506654941360),(430,8892199941622461571118),(438,9187577559522083152025),(469,123617277192009961460531234),(471,1000293334364073782189368819741),(472,2515266397298923014271456770277404),(485,1139543762806513837),(489,76171218835662161023672476),(493,14362820694),(499,1884355),(505,32039338462675541940060166),(513,6899906538517657018515),(514,14794739153262386675778),(515,126458535788749),(525,1468229558448218118),(534,1035945575597015234),(538,1085473625216540847),(550,72846340947973834312057026),(551,12765628834200420605963),(552,1486246156249423882),(555,119860459298954),(556,2434136767347830231678982132613144),(562,139104060121269),(566,111611974123661),(577,1441284387479494712),(582,3247018808625449869326),(584,12470404365078758055954),(585,13288718411),(586,12470512453668838203410),(593,981902380739747986),(594,1089988771796639890),(595,53499579748964551306518557),(596,1089990970954113170),(597,13490045063),(605,120411087610010),(606,995415378779332754),(607,1139531116543705242),(611,13288988831),(624,896316391606640786),(635,1139547611097522349),(637,9187505488733838868674),(638,8412692696941886718105),(642,9187505488733100589209),(643,14765744323),(645,66800641758581733673123996),(646,614092012926626614334463590578),(647,139103322202328),(648,1966310),(649,8412728726838417309849),(652,3579082731499056414794),(653,1117015867454570648),(654,27506309415048039130251290),(655,62476231120297846563851675032787419202),(663,1441218405574606903),(665,14020088509751536410684),(666,120960977551507),(670,9150404801458388541468),(685,2515266406971510306941989988876316),(687,14020088509751536091179),(695,626472924218563573681246240962),(696,8412728729037172129949),(701,9335079443521531822237),(703,1089994819580379341),(711,194620672491619),(712,1099011912359174291),(713,136355885326525),(714,1982691),(717,277331515939561726010775109666),(719,134706416558269),(736,127005405601927),(737,13282160193960348811304),(740,869298644481982494),(744,1020159311048953521966351392824),(745,1117024664621465768),(746,136354877866091),(747,1117020816129196200),(748,12618090910408166268950),(750,1032479775976032704315389599826),(755,126035128925842303265628252),(758,13429734148749316948012),(762,138554573168844),(763,131957301805228),(764,138554371711148),(771,1751961834812653614),(774,4612231017211802386520),(789,10603585566),(800,819754099772031030),(801,11678236702),(803,126453636219014),(809,846779546028187787),(810,1135043461982863577),(811,9150688575525389566132),(812,1117027414004367540),(813,1135041812513849524),(814,1621353595046060072),(835,1139516821147631786),(847,11678122000),(854,14351864145614343323654),(855,14698004619),(856,16644423800),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,3514655),(864,3547451),(865,37783396492986989851140125),(866,14832722075),(869,3318037),(870,3350805),(873,3449113),(874,3514649),(875,3547417),(876,16643981415),(877,3416349),(879,3514653),(880,3547421),(881,1094478076094881962),(884,9150593972441799458873),(885,3547423),(886,14499591230488700059682),(887,96218677297287),(888,96218677321867),(889,14499591248083033849922),(890,3187043),(891,120960977158283),(892,3186983),(893,3285287),(895,3187015),(897,16309207126),(898,3350827),(899,1121531013564825817),(900,3186995),(902,16107405340),(903,11843201539279130345503),(905,2066283061724846407694),(907,3547447),(909,2434136759790973803798492227059736),(911,3350841),(912,3383611),(913,3416379),(916,10589516562584891523132),(917,9150675031733708955702),(918,711649014735487006),(923,3547457),(924,842269899086880907),(925,2028448957264014187361744988487686),(926,3318087),(927,76169411027718040785748122),(928,16644882552),(929,14942313105852063088706),(930,15052993570294320398402),(931,1035908187906162790),(933,1089951383434608754),(935,3187019),(936,2711851),(937,96768768655495),(938,3187027),(939,1080944184179867760),(941,3383639),(943,34760196396652087829258262),(944,3514711),(946,176473696845838),(947,41875712504037242366666638965278294076),(948,136905372786864),(949,2842911),(951,3514715),(953,4612208489316651565116),(954,1116972981198831736),(958,3514721),(959,80273610948714),(961,1884387),(963,1035927981732978822),(964,12618090910408166268998),(966,7121285486199667286183),(968,136355079839911),(969,9334921798841869369497),(970,1860050425496748082),(971,3416435),(972,3449203),(976,188022327369750),(977,963880283702419595),(980,37783396443450693089165368),(981,96768164479022),(984,76171477306276167280058568),(985,76171477306276167280066760),(987,3416445),(988,11585118278274758623261),(992,3383667),(995,1080950781651984414),(996,4612208489316382900253),(997,7158129427602614665262),(1001,12765561280206010277917),(1013,684627416971264024),(1031,8929066404873044705419),(1032,1008906379672862737),(1037,1441187618846343197),(1041,810742502202245148),(1049,132505983885488),(1050,846779546028163211),(1067,1080963972637048849),(1068,95667310641286),(1070,819735405792378934),(1074,864771402066083904),(1075,34760011924705551143452694),(1076,123315045737123898500595729),(1077,963869287847886934),(1079,96768433111086),(1080,1008886590141939808),(1082,95669055742107),(1084,842270998531358858),(1086,1094495670428213395),(1088,238048629981232),(1090,4464634531228745654297),(1091,1135006073687965820),(1093,4612122915974116999197),(1094,4612122915974116933661),(1096,3039519),(1097,1425515),(1099,14631510217),(1100,1116992773347090489),(1101,6899902026121131114550),(1102,14020088505352482938909),(1103,6457112614357087371398),(1104,3209985700644520189978),(1106,13557424267),(1107,4464548965583463874585),(1125,12618662935181008764995),(1126,8265105217604838694970),(1151,9335079445721964413122),(1154,1035945575664124043),(1166,9335169527061702738093),(1167,8043744286519219970071),(1169,131956025942106),(1184,1135030266030686301),(1185,1008905284121591904),(1202,76171477310752275358351477),(1218,16108011694),(1219,3383583),(1220,2629919),(1221,176473696845846),(1222,13557391499),(1223,9150621011629736509529),(1224,157784281153584),(1225,9150666047626010296409),(1226,1288079525166702614),(1227,157784281120816),(1228,3449209),(1229,3088705),(1230,1445722008624889912),(1231,4464634540573453647920),(1232,8264979067335235330075),(1233,188568324718606),(1234,29319808829440772280672285),(1235,3088695),(1236,1654799),(1237,16912449649),(1238,1654855),(1239,15503909066),(1240,16107430031),(1241,13624721547),(1242,13557260427),(1243,14765744267),(1244,8855419025868775497821),(1245,10551947485560669921311),(1246,8855139778499468304443),(1247,1163335),(1248,581647),(1249,96768768655519),(1250,131956831289451),(1251,16108011627),(1252,1288079525166702606),(1253,8965991420966902775942),(1254,968374535870169230),(1255,11437526296992653131814),(1256,1896081970556502072),(1257,15436791894),(1258,1288059732078305294),(1259,139104596893867),(1260,2629947),(1261,1445688469694595114),(1262,1035945575462789254),(1263,8154325639884241059904),(1264,2398346971950243561486),(1265,851266649557827642),(1266,139102919434394),(1267,37783396492990289057349692),(1268,1139513522008596634),(1269,963850593868234838),(1270,819742552952848430),(1271,842268248410013742),(1272,36573585126071831024336952),(1273,19647110851797799667941390),(1274,8486484176286596554952),(1275,123615100291544634567647238),(1276,3383607),(1277,3383643),(1278,1094478076094660755),(1279,2842939),(1280,2580767),(1281,36574286156372784414244886),(1282,4464634531777360658488),(1283,2629943),(1284,19647221532257293988732950),(1285,2810167),(1286,1292563883072208918),(1287,16980418780),(1288,3449175),(1289,2810143),(1290,3247018808625449877526),(1291,3088727),(1292,2547999),(1293,7896026205551691227270),(1294,9150548936445525671993),(1295,9335079443522806939842),(1296,9150593984536427307062),(1297,2892119),(1298,7121285487298574753916),(1299,96768768688287),(1300,14315123807345938333762),(1301,15237406969485557424159),(1302,16980418748),(1303,1085494518286459016),(1304,990912325216264334),(1305,869297544769192109),(1306,1139516821147631770),(1307,3579082729848245289008),(1308,67706745750898610778406958),(1309,864778549428609088),(1310,788217356300238987),(1311,842269348257251467),(1312,96217939001494),(1313,1085473625686343855),(1314,3416411),(1315,1026942225639555214),(1316,15503909006),(1317,37783396492985339442855992),(1318,12765664863547799822362),(1319,11437733493362508881970),(1320,139104395829424),(1321,819708464468508697),(1322,14020966716625669070901),(1323,10604126238),(1324,16107421726),(1325,1040432130981970062),(1326,10551947485560401289245),(1327,1134992872366907451),(1328,8486340029205837258813),(1329,8929061886975671803965),(1330,12483674170),(1331,4611978784841981575194),(1332,1134992875118403645),(1333,1085464278965002406),(1334,130305886830734),(1335,2398328957551734079502),(1336,8265123215508995563547),(1337,58639839069350577686372486),(1338,102816149790859),(1339,1966183),(1340,869295345141883022),(1341,8486340030308973068315),(1342,869297544702107818),(1343,132505715417264),(1344,1966254),(1345,73449401725068866288173190),(1346,15033172015),(1347,15033811040),(1348,131954281111616),(1349,8486322025257252348046),(1350,15503310983),(1351,16174678121),(1352,1116994424628682904),(1353,1441187618644942865),(1354,1044958270664343648),(1355,8707908161061572706400),(1356,132503567728809),(1357,14429569159),(1358,195),(1359,209461327659064),(1360,4612208486566060326968),(1361,68916852360296740290715791),(1362,1855549573910167608),(1363,12886327360),(1364,15033311328),(1365,138554371571884),(1366,7651246166),(1367,1288108114348269599),(1368,10134601863),(1369,102816753819802),(1370,93696068076206599713513494),(1371,37783396497499936804012088),(1372,1585333595798208599),(1373,104576695600647841765384221),(1374,2028404384168011861222355525255174),(1375,13872496542212319518776),(1376,13872496542762679066649),(1377,9298275992726473170974),(1378,16175169585),(1379,3579078226246335963158),(1380,126458401571018),(1381,136354944974934),(1382,8053899350),(1383,96768768655505),(1384,1116998267818156087),(1385,136905372336297),(1386,10200932376),(1387,7651115062),(1388,132506721984687),(1389,11208343687),(1390,13651153631026661179442),(1391,4464580488031405129753),(1392,102266461053066),(1393,96218677100679),(1394,837765749099577482),(1395,76473708761179824573751496),(1396,1116976274834137143),(1397,2398346977998698528794),(1398,1116994973847191595),(1399,138554640236747),(1400,990912328639144095),(1401,14020088512500852293692),(1402,13557424287),(1403,3121467),(1404,9150593954294085918775),(1405,1441218405574565936),(1406,96216797241383),(1407,103674724075314193145274424),(1408,7084261359569871495198),(1409,16710811702),(1410,37783175050993312446734358),(1411,1116998270905163831),(1412,14430060745),(1413,1117027414004408500),(1414,711652309847171095),(1415,2398346976349900914710),(1416,68916704763853643288092819),(1417,139100838338653),(1418,990912328639144083),(1419,139104060407989),(1420,103915594293390),(1421,96218677321870),(1422,921139219441970303187357958226),(1423,837765749099683982),(1424,11585073225236054728730),(1425,1085494518420791472),(1426,1103514963975757970),(1427,1085473625686335657),(1428,15503794318),(1429,16175136817),(1430,1139544862250991788),(1431,14698438810),(1432,13651113095330942828587),(1433,1693488162481840216),(1434,1026919682631098536),(1435,1693481561116835896),(1436,1139544860908855483),(1437,1044931881177317406),(1438,1080959577744744497),(1439,19109721485375914416294164928141844514),(1440,626470506071704371203474423965),(1441,8080624275417260540046),(1442,127008023068814),(1443,8412728729038447247554),(1444,7084252354570109820987),(1445,76171514199763214113800386),(1446,986406526565638286),(1447,9150670557827942875336),(1448,8412728726839155589314),(1449,9187505493132019597506),(1450,128106662256808),(1451,8412728728488423030978),(1452,13872496542762007986201),(1453,111063963394207),(1454,26296202859679910470082577),(1455,869297544030929050),(1456,109413622153383),(1457,1562782060006227994),(1458,12618469225971206258775),(1459,29319808829428677921341469),(1460,1139544861244612796),(1461,6715398548333900587023),(1462,599219805427547978290001461420),(1463,120410617782426),(1464,1288077324264357913),(1465,3394610777814538117142),(1466,37781330205426611837419534),(1467,1292566082363932698),(1468,139104597278893),(1469,1441220604597829661),(1470,986391685037965471),(1471,16174096433),(1472,13873036977466138624049),(1473,113650834045416353091297305),(1474,1135039612819636445),(1475,134702725243050),(1476,1288061931101593622),(1477,3579060201952221806617),(1478,12765709902292852490266),(1479,851283146058317978),(1480,1269899),(1481,3579082731499056414746),(1482,14631403718),(1483,990912328840200339),(1484,1396214294534086678),(1485,1292563883072307222),(1486,2066283061724846440470),(1487,3247018815222519611406),(1488,3247018808627060531226),(1489,1585333595798208537),(1490,13557293195),(1491,1139544861982597307),(1492,87421510402187),(1493,102816485294234),(1494,1654919),(1495,138554640236748),(1496,15101296729),(1497,1974501),(1498,1049465169229701254),(1499,1288077325875011610),(1500,130307229155533),(1501,2515308503280075497729613917339700),(1502,10588976081698453446681),(1503,1589819052812550166),(1504,1855518784564363293),(1505,1292583676697788442),(1506,1089970077414260850),(1507,34759975017706601956188174),(1508,2312442310028077872559061452996626),(1509,1040428282691272873),(1510,16175169641),(1511,599229175598864247485581377675),(1512,11437373169657520209951),(1513,207262304403512),(1514,37783174906860530037088278),(1515,106114683740217),(1516,869297544366366874),(1517,1049444828667314345),(1518,136905372827879),(1519,13651153631026661310546),(1520,16107618358),(1521,846779546229530781),(1522,34760233285634986286137366),(1523,4612172457219889520669),(1524,1292601819780579388),(1525,1441218405574606873),(1526,792356585627828945952193339446),(1527,7121294495598012334134),(1528,95669055742095),(1529,1139543211641364653),(1530,4464580488581832179760),(1531,8892393559566422908984),(1532,981870484633411611),(1533,981886983818403975),(1534,157239759593498),(1535,9150404794861318774800),(1536,8486484176286596530370),(1537,596720045558748568961329627162),(1538,103366643761299),(1539,1139540462862344379),(1540,9335169527061703000269),(1541,299616249518986732073845473305),(1542,119861197504713),(1543,157784281153592),(1544,9335169527061367455956),(1545,34758794281953104282992662),(1546,1139544860908806301),(1547,12618009843415447429145),(1548,7158129430352400441490),(1549,4464503924087350042638),(1550,12617969311018800898073),(1551,2271889873848535090615370251567138),(1552,7626953570371634206016490371997718),(1553,10589516532345838510105),(1554,1558357077675171922),(1555,1139543212715376813),(1556,9335169527061367455961),(1557,100067437764751),(1558,111838699131638170830815282),(1559,132506990485703),(1560,132506721984657),(1561,14905428604010761609222),(1562,1139516821147566234),(1563,29319845722916825340444701),(1564,1089975025887764626),(1565,8929066404872709161106),(1566,72846488039973085749190712),(1567,1441220604597854264),(1568,1288079523287638030),(1569,8523422699330777702594),(1570,116011027513491),(1571,138554640228553),(1572,8043492070650799079567),(1573,8412710713539151020189),(1574,2150183021712667094620374800023562),(1575,1139544862318362829),(1576,76473081513328474905436314),(1577,1441220604597854256),(1578,1139544860908806325),(1579,1139547609687875765),(1580,8929070911221921120426),(1581,136905372410025),(1582,1008923974476701785),(1583,12214657078),(1584,3579078226249758760989),(1585,1288059732078313497),(1586,130306826453197),(1587,1139544862318100653),(1588,1085473625619234989),(1589,76472970792326687394119834),(1590,96768767647783),(1591,108863866413223),(1592,111062554108075),(1593,1049465718582927530),(1594,5111766452620512956582715514880087),(1595,14698463371),(1596,1089992070801309901),(1597,846779544618852499),(1598,103375185313602399407587400),(1599,792729752825897095),(1600,15503802569),(1601,1094477525197996179),(1602,8265136760399987286172),(1603,27808651491856696255627278),(1604,1288077325875011598),(1605,5829873757557927419934),(1606,100067235995702),(1607,1085463729074946190),(1608,986375739837407374),(1609,111063963394187),(1610,981904030141407378),(1611,8486322025257252274310),(1612,1139544860908757171),(1613,1040440927074992270),(1614,8855419025868774957083),(1615,12214255663),(1616,132506990272685),(1617,2398324453952576495638),(1618,873796744135131270),(1619,69520097636387947350704262),(1620,1896081971361939512),(1621,131957301805227),(1622,1121528813870129327),(1623,7158124910807975280774),(1624,13087662239),(1625,118209245339783),(1626,72846045570359781437407376),(1627,64986588919345491624583307),(1628,118209715232907),(1629,1441187618846277661),(1630,123314123386407213708361757),(1631,111829918476942290041921591),(1632,11437499272096421175334),(1633,132506721837201),(1634,129757943210096),(1635,15532721526545035624504),(1636,15385147573955359244380),(1637,11806479192865622056977),(1638,986404327542382734),(1639,963870386017198219),(1640,79167991570447),(1641,5132048865246737939428604623937713),(1642,138554639982734),(1643,15503450247),(1644,76473081513331774044299458),(1645,121510666264714),(1646,1049465171377447046),(1647,1035947225669755014),(1648,86742604520875811462660118),(1649,13651113095330943262770),(1650,136905372827849),(1651,12617969311018801094687),(1652,8855274911783164182555),(1653,1585335794821431325),(1654,19647110851798349423779854),(1655,3209985700644520189966),(1656,86746183418917939254255642),(1657,8412584591307564245134),(1658,6973707026161670078602),(1659,8412526042313250930856),(1660,36574249231379233229168666),(1661,34760196392146838867107869),(1662,7158183480145401471146),(1663,7158183480145401471149),(1664,66195846802871445708161179),(1665,864790096045736000),(1666,58035339234529919429312576),(1667,842260551761551502),(1668,132502963724459),(1669,4464634536726975152184),(1670,986399381686542483),(1671,102816753819818),(1672,101716571013289),(1673,76473487157030168680571050),(1674,139104395583661),(1675,842269349196808334),(1676,8265123232005697019962),(1677,788217356300238983),(1678,8080642281020750913695),(1679,131948509667345),(1680,986391685037899935),(1681,1139513522210095274),(1682,564558995484809328130700501135),(1683,8892141388779454971934),(1684,824250551633797150),(1685,36573585126071831024336951),(1686,102266997956777),(1687,1139516821147680944),(1688,206716307021912),(1689,1139547610761617589),(1690,16711401502),(1691,6899915549015916511403),(1692,15436333086),(1693,9335174003719671251113),(1694,132506721837225),(1695,990912328639144093),(1696,1139544860908757149),(1697,391234996059960054005507743774),(1698,9150548933144977547322),(1699,9150404799260976144438),(1700,74959009283906837427200087),(1701,132503836164269),(1702,716156463526002742),(1703,1117015867252736089),(1704,4612208486566060294173),(1705,824239005419749462),(1706,1008889886528970839),(1707,8929233021562488823895),(1708,1139516820946280621),(1709,96768768655499),(1710,7121294485151041167390),(1711,128104850071694),(1712,119860458799242),(1713,119860257472650),(1714,131951059877985),(1715,9298167934925336166493),(1716,76473598022154291630325941),(1717,120410617364573),(1718,74960522106096258035064984),(1719,128106460790951),(1720,8892199942172486000808),(1721,1139516820879220912),(1722,1067455378080784550),(1723,869298094457921712),(1724,564558995521729838427049132200),(1725,623996742093045888653330841768),(1726,16175112368),(1727,1085469776590266534),(1728,69521278372137046104948870),(1729,569518312424438604646801555590),(1730,11476779147),(1731,7158129430351393734795),(1732,1035951069262127206),(1733,37783396492990288788684829),(1734,13490184327),(1735,58639654547857848767987850),(1736,96217066496030),(1737,11745288327),(1738,114852565094406981989916701),(1739,4624869764775942602002249773301894),(1740,1116991675178483832),(1741,846824135148410040490903928854),(1742,9298249001915302977622),(1743,57128644887837744104259734),(1744,74962292980016535538368664),(1745,139104395591853),(1746,1117020812505112735),(1747,68915893012529460567990440),(1748,869297544702107822),(1749,95667175546895),(1750,132504641470633),(1751,131956832157786),(1752,8412557571359201657000),(1753,1026919682631073959),(1754,9298249016208954138736),(1755,1067478468093370536),(1756,1121502422705234089),(1757,65893947393870761792094364),(1758,9150548930945954291766),(1759,11745443975),(1760,123615100178952994481725446),(1761,990912328102273181),(1762,75264635254997322713866382),(1763,6899906541816393212043),(1765,9335169527061367193780),(1766,103367622207080622914215958),(1767,626472622319213125289305907372),(1768,76472970675220451356410024),(1769,76473708765688919074701489),(1770,132506654736553),(1771,132506654875817),(1772,1040437628540108969),(1773,75264561540101164989128888),(1774,1040433780786323615),(1775,11437499272096421175318),(1776,1139513522210095258),(1777,98967590600810),(1778,846779546028318867),(1779,26296534905579585715617823),(1780,1884207),(1781,1884334),(1782,7896048723000072126550),(1783,15436562490),(1784,1085466477786890379),(1785,963853886832238615),(1786,14630469679),(1787,1035926881885814886),(1788,6862981525173181931655),(1789,711654509138894875),(1790,6862891406993494630427),(1791,981871590655615111),(1792,7896044219949998620695),(1793,963870386016215063),(1794,9150620988537844391975),(1795,16241279023),(1796,16643981359),(1797,11437373169657520111647),(1798,9298248970028995846237),(1799,1441187618913443865),(1800,10847144907794660253719),(1801,131956428595296),(1802,16107962464),(1803,10588994098295986184221),(1804,710595718614070529746301829142),(1805,2398328957001978265617),(1806,1139544860841705629),(1807,1103507265045233832),(1808,6863008500583537827867),(1809,113648362181773704641323064),(1810,792729753027199111),(1811,7895918079570966880271),(1812,122408351372412926619615298),(1813,123315045737123898500644930),(1814,846779546430816403),(1815,123617129618052973334986786),(1816,8264983604474263158880),(1817,12766061180315008196639),(1818,113643491624268673533354039),(1819,14352026281799475060742),(1820,64684505060910222651138134),(1821,96768768688267),(1822,837765749099544711),(1823,7895994673756424421462),(1824,1012721392766779459654928941062),(1825,74960116241692341310070841),(1826,8855401009271242760281),(1827,1080962878159519856),(1828,1135026959979126877),(1829,8892294512816187367510),(1830,139104395698349),(1831,156546505898354161178027518096747805097990),(1832,1026919682966642856),(1833,15100256345),(1834,626472622208311955327913722010),(1835,819751350858735758),(1836,1288061931101593614),(1837,96768768655375),(1838,14362222678),(1839,9334921798841265389721),(1840,1139544862251032757),(1841,1080963428250927248),(1842,9335147007960497430700),(1843,36573585121568230725640221),(1844,132504641470601),(1845,1139543211708489904),(1846,1049465169229701263),(1847,1445685719036280857),(1848,13872964974300141355064),(1849,72846193301954303540723881),(1850,1966127),(1851,1085473625686343726),(1852,12765583798204147130397),(1853,139104395731117),(1854,9150566947541339070491),(1855,5132063721132262569601880192155829),(1856,626455997486016870419141066920),(1857,1288055334031769617),(1858,1117024657037074449),(1859,8486186877131357364311),(1860,1499183),(1861,1116977929538027640),(1862,1540309143792574486),(1863,284753715345052492021589286929),(1864,34759975017706603835285526),(1865,1085494517145403559),(1866,132504910127280),(1867,86446239720610822038478870),(1868,16643981425),(1869,127008291610763),(1870,16644964472),(1871,106113140604944),(1872,10552519480646496935958),(1873,1008923974476578905),(1874,139104932602030),(1875,97318457401482),(1876,131956832206944),(1877,10551929455767118389273),(1878,986394433817034909),(1879,9150269686874108518416),(1880,9150454359204419666040),(1881,8929093430319905046642),(1882,188030850195478),(1883,963853891262038105),(1884,8486484144393913065499),(1885,106114751733806),(1886,1966263),(1887,136354877866097),(1888,136355549855864),(1889,7158178974346951868550),(1890,36225276441189636083413009260082348188),(1891,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c064bb860112dd 0x2132430c08b038d 0x27dc434496f9a52 0x1f0c3ff87e90fea) (w 0x380407280f10ffa 0x1edc0c8818f0d2a 0x19f43d787a70dd6 0x25cc300896a8fd3)) (q (w 0x274c31b87e88fff 0x1d044b787ff0e02 0x1dc10b8861036e 0x179413882950532) (w 0xd5c30e8d7d19ee 0x26c52182c10676 0xd746a78b270662 0x33da10bce891d7a))) (q (q (w 0xd5c14a8d7d1a12 0x26c521820f0582 0x3af47448b27042e 0xa540cc8d9e842f) (w 0x35f46d3820714f2 0x1c02198c3eb07d2 0x2fc0c88d6717d2 0xce42f280df0226)) (q (w 0x17241c083830c3a 0x29e414a8077010a 0x35f40e38da7040e 0x3af4744809b0662) (w 0xedc1f583e90726 0x3ec3b34085842e 0x356c1c083390076 0x35f46d38207052a)))) (q (q (q (w 0xfac1f483930136 0x19bc04240fb876e 0x85c75e8e8901f6 0x3ee6bd861c810b) (w 0xfac198c61d04ee 0x85c1f4808507a6 0x81c19343579d7a 0xf141e48cf706bb)) (q (w 0x19bc1f58d7d06ae 0x85c74480850136 0x39a402540859d7a 0xd5e0488774842f) (w 0xcca198c3d30661 0x290c6bb8cf7049a 0x1d9e1608d7d164e 0xec11e87b108e5))) (q (q (w 0xa542e783810672 0x369c33782070c3e 0xb046be876707d2 0x1e9c2a08cc8847b) (w 0x29fc340858b0ffe 0x35f430f87b30b7e 0x3adc3008ec68ecf 0x17cc38087410ece)) (q (w 0x29ac30e820f0bca 0x290c6bb833b19ee 0xb046be81c1164e 0x3af40428e890136) (w 0xfa433783308be7 0x26c160823d0be6 0x3a2475e80850376 0x2094755884a810b))))) (q (q (q (q (w 0x8f649388d51002 0x33d2198c5470b0d 0x8cc19345f39ab6 0x209430088268467) (w 0x24dc30089388ecf 0x21633580848fd3 0x21a60db81bb1b11 0x27de14c823f06f9)) (q (w 0xf261e482b307dd 0xe94535c13306f5 0x2fa6301897094f3 0x212664c54d1b29) (w 0x36a474040858ce2 0x19ac1dc8b27123a 0xa6267ac0851502 0x372c72a8db7032e))) (q (q (w 0x28b46978d7706b6 0x65419c4d298772 0x374c6d88de10f1a 0x34a41f682b30572) (w 0x25a20cac3b9145a 0xafc0e38a7710d2 0x41400c8a3890d3 0xafc0ca827d10d2)) (q (w 0xce405d8a7d04a2 0x374c6f083ed0f1a 0x33d415c82b31b62 0x6604283b9145a) (w 0x640dd8cd31d89 0xfb415982b91b62 0x33d40ca83b9145a 0x36dc1994019810a)))) (q (q (q (w 0x34bc6bb835b1b96 0x2141dc8a2d0032 0x34546bc40198ce2 0x620cacb270582) (w 0x28b467a81950cd6 0xd7200cc0850772 0x13ac4a141958572 0x2522199c86b1b32)) (q (w 0xd6e4bd892b09d6 0x24fa1aec8cd11b9 0x2fe4421478d8a92 0x65467b48699bf6) (w 0xb0468a8d7d1ae6 0x21400c85111bd6 0x93459a40198cde 0x6561038d5a810b))) (q (q (w 0x233637385a913a1 0xbbc08484030671 0x25a430089708807 0x29f62a4875e93a3) (w 0x66a593ccb1195d 0x279420b4cd38112 0xbbc0ed4cf5883a 0xf6a694c38d0716)) (q (w 0x14726b9c4eb0ce2 0x11dc225851d937e 0x184c3078bf49aef 0x2fd62b685388c1f) (w 0x29026bcc3c31a51 0x1b044fb4d7b8212 0x2dc44668b8a93ef 0x2e2e04689cc919b)))))) (q (q (q (q (q (w 0x36260ae81610ee9 0x29f406f8a3b0335 0x28ee47388f5001e 0xb4c2a389e3070d) (w 0x1b406f8be50ebe 0xdc404784770336 0x23c447288ef0b1a 0x23942758a3b102e)) (q (w 0x1fe22c6c8f511ce 0x266420c84d71706 0x1dec23c87370eb6 0x353c2c387810eee) (w 0x23c0cd80df0202 0x15243b341018b06 0x40608087e913c7 0x371c58d82b71be1))) (q (q (w 0x37ac128808d0e72 0x64335858d0202 0x2732080cd390a22 0x4060808d39011e) (w 0x1636477860111e1 0x152409a8cf913a5 0x1ce633587ff0ece 0x149420c844b1925)) (q (w 0x1ddc3ad89fb0f12 0x194a4e6c48b0b0e 0x27342a387010786 0x37ac3ff89d309d6) (w 0x1fa408087390cd6 0x1b44c641018ce2 0x2636275892c8e73 0x1746bc85491049)))) (q (q (q (w 0x25ac00b84eb18ea 0x21cc4838747124e 0x26c33886050c06 0xa3407d496b8202) (w 0x189c2d789669477 0x1d6c3e085dd0f12 0x122c2c387770ef2 0x1c043ff85470c6e)) (q (w 0x13ac4e945dd93a6 0x122eec5dd17cb 0xcec36784031062 0xe4c5f583df01ee) (w 0xac32380171a52 0x1e2409d8135026e 0x1cdc3ad8b931196 0x1e043bb875f0916))) (q (q (w 0x161c4e987ff0ece 0x4042c689e30642 0x35e2002c01912d6 0x4042ee800503b2) (w 0x1fa4335867117ca 0x3de0ce8802800b 0x6744004101909a 0x2e0c08086011096)) (q (w 0x1cdc37587a5132a 0x13ac2ec87630eb6 0x2441f9851c8203 0x213407880eb028e) (w 0x136026860110ee 0x212c0a380911aed 0x40406f8a3d009a 0x122c2a485450ece))))) (q (q (q (q (w 0x37bc2c687ff139a 0x6433883db09d6 0x1362888deb000a 0x200a080cae7082d) (w 0x19ac02641378c02 0x4ee15e8194809b 0x102c209846b169d 0x10640cacb9508e6)) (q (w 0x27243738a110f12 0x7660a38d7700ee 0x37ac3008d7b109a 0x191c6f784eb0a22) (w 0x141ed848b009a 0x35ec0ec884a8807 0x1ffc323848b0806 0x14446f5804d1bde))) (q (q (w 0x19c400283db09d6 0x1361a888cc800b 0xa52002c66b0009 0x1fa20ecc2bd040e) (w 0x20d46944005800a 0x147600c858c8807 0x1b3e0078455179d 0x93419c82071475)) (q (w 0x2fc52583910676 0x14e432387ff05de 0x100c1c985110a3a 0x1ffa28ec005165e) (w 0x14742a087730c6e 0x1459784030726 0x146f586cf0e02 0x1ffc4f387008a3b)))) (q (q (q (w 0x1476338851c8ee7 0x20d6275867113a5 0x1274739451d8a3a 0x219473585391812) (w 0x23b468182bd0276 0xa7c735413b965e 0x232e1c98541146e 0x5420b82bd1b59)) (q (w 0x30245078647093a 0x4ec36788cb0a72 0x2cbc20183bd0ce2 0x6428e8deb1a2a) (w 0x19c45f28511000a 0x111c222812a8277 0x127405c8417175e 0x11543bf8445817e))) (q (q (w 0x18044ab880308a6 0x115422286468a3b 0x14744a9880108a6 0xcec1a885390a76) (w 0xe6c3b98a4b0a82 0x1c043ff8b2f1bde 0x1444002813b0b1a 0x115445244458032)) (q (w 0x4ec6b984448a3b 0x1b3e1888c98888b 0x31f403b8e410e99 0x2354425874d88f2) (w 0xac20c83f110e6 0x1dce24284d509a6 0xf3c452c08b0395 0x1a9c0ec8de308f2))))))) (q (q (q (q (q (q (w 0x189c22a863504ae 0x106424286010b5e 0x105c217874c8b5f 0x212c22a8647093a) (w 0xac52085af10e6 0x134c06f83f10832 0x1bac3ad87c109aa 0xf6c59787810eee)) (q (w 0x1214507853b0ce2 0x134a015cdef0a72 0x121433883db0b5e 0x10fc221812a8b5f) (w 0x29fc10b812a887f 0x10fc23c808b0522 0xd4419c8803042f 0x1f0455244438676))) (q (q (w 0x2bfc26985af0b52 0x35ec0ec84170886 0x31405f849d0172 0x180422a864704ae) (w 0x14ec33883db165e 0x163429c8485141e 0x266425a82288887 0x1cf437386f30f16)) (q (w 0x121463e87730e92 0x2002114c951120e 0xcec1a88339042e 0x105c217822915fe) (w 0x127405c8d7b03b2 0x191c12b80c5017e 0x161c230844308aa 0x160c2c687ff0056)))) (q (q (q (w 0xf6c2758b2f0c12 0x283c29d85390ce2 0x345409d80191812 0x142888deb088a) (w 0x4cc520896e8057 0x33dc18f80c902f6 0x35d41038335066e 0xcec6be861d0d3a)) (q (w 0xe6461b83df053e 0x16346f787671196 0x1e0437087370ada 0xdf205cc5410b0e) (w 0x2e401542078732 0x345433883db09d6 0x6409d84451bd6 0x1633580050a22))) (q (q (w 0xae33885dd0fd1 0x2e60b381690c8d 0x4ee47c8557102d 0x1c042c6888d0ecd) (w 0x37a404d8c19053e 0x4c007806902b2 0x18dc52f87c882b3 0x1c046f7858d0ece)) (q (w 0x56432381550ffe 0xac05c8d730172 0x3102015c0050032 0x13ac4f3415980ee) (w 0x8a61d289e6842f 0x152433889cd13a5 0x37a43ff87670136 0x1432381570fd2))))) (q (q (q (q (w 0x2e4c24589d2866b 0x1ffc3b385490ce2 0x4b419a81530fd2 0xce219ac835000a) (w 0x2e419a442f8676 0xa7c60c40b9800a 0x37bc3b3809b16ce 0x1a42c687e91bd2)) (q (w 0x1400c816f0026 0x534323416f8172 0x5c20b7c00502de 0x2e4002816f1722) (w 0x13ac5c88d5282df 0xf8a0b7c00502de 0xa7c1488737085e 0x3374269861f0ec6))) (q (q (w 0x122c6bb81950832 0x37a43ff858d0136 0x35cc09683db0fd2 0x30405d80190172) (w 0x19c4288800502de 0xa645fe896e82df 0x1e0414f86eb052a 0x27720b8c587186e)) (q (w 0x229423c4335887e 0x200a19ac359066a 0x8f2026c601009a 0xcd402688011846) (w 0x2dc05d83db0b06 0x5c42a08a0f002a 0x642c681550ece 0x95c0ec812d1bde)))) (q (q (q (w 0x37a404d802b1a2a 0x57c69c85110172 0x5bc0028b910c8e 0x19ac05c8d730ce2) (w 0x393a015c741000b 0x114c5a9404d891e 0x5be1068e3c8173 0xa6c14e82350109)) (q (w 0x8d60b18ba882e3 0xe4211ec099164d 0x5a45e7433584a2 0x2c2c5b4442f801e) (w 0x158461481f104ee 0x11160af8b968887 0x1aba2d4c1630ded 0x13fc08045af811e))) (q (q (w 0x168457744f989f2 0x16843d944ff8f62 0x140427c45dd975e 0x2e61fd80b889f3) (w 0x1a5a313c49f1629 0x4b459046e1953e 0x1cf622a842e8def 0x2cd216dcb0d05b5)) (q (w 0x34741c8474d858a 0x1ec600384568ee7 0x2a823d9cccf0335 0x2d2a41ac3ad0c6e) (w 0x7ac5b048a59766 0x1d5a465cae504ae 0x325a466c15d02c2 0x197c62c496b84a2)))))) (q (q (q (q (q (w 0x256c488841692df 0x248e49189389223 0x200a4adcb071155 0x51c29349cd8692) (w 0x278e4ca876b0a4f 0x383a507c10f1949 0xe6c4794a3b9cde 0x2a96161829a953f)) (q (w 0x3212506ca0d0319 0xd343594ae78816 0xe646078b88960f 0x26f64de88f29617) (w 0x2362586c89907c5 0x2152593c8d70bf6 0x4d46314b4b9916 0xbac1268118972f))) (q (q (w 0x2a0e3298a82979f 0x2f3e1c68bcf0715 0x30625f2c21118fd 0x2fae0ab815303b6) (w 0x272c0a981db0711 0xdba541c6531506 0x9440ed4bfd8366 0xa7c1c98cfc981f)) (q (w 0x32a43734c2987be 0x30a661483e2986f 0x1e4a63ac29f1945 0xee452182c119fe) (w 0x1d36164874c98ff 0x1ee66648af70f71 0xa7c03b81f9052d 0x1c5c1f18191065a)))) (q (q (q (w 0x27d214bc7370dd6 0x27d630e842d08d6 0x20da57bc2990135 0x2e216dce0305b6) (w 0x2e62808ac91766 0x1362642c2c10135 0xbc2244c8b9426 0x5ac597402f8072)) (q (w 0x11265a3858a82d7 0x33da597c0370431 0xa621b4c36906c6 0x37f264cc2951cda) (w 0x1f52654c18d132a 0xd8c62c47d59c4e 0x212664cd2f0772 0x34ec6648363145a))) (q (q (w 0x9ea042cd2f0772 0x262461f427b849a 0x1d9465d43639392 0x11543a547658266) (w 0x25e2664c477151a 0x3c0894cf9855e 0x2c439d4d29800e 0x332449e40b1895e)) (q (w 0x12dc053873a9a77 0x2f7413a8768896f 0x484053818c8e77 0x3e43a540a781c2) (w 0xd845e240e181fe 0x131c04d436786ce 0x354e0468c8e97bb 0x25ca6b9caf50135))))) (q (q (q (q (w 0x2f343404d758bf6 0x361a5e6c7331332 0x8741d54d79801e 0x36560b38de09b0f) (w 0x7726cfc5d911cd 0xe426d4c6ef0122 0x364c0ee4dad8176 0x285c5ac4dc7817a)) (q (w 0x426e4cdcd0c6e 0x345e1288d171636 0x131a6e6ca2309ad 0x322c0c94dd38856) (w 0x37c630089448327 0x37f616e81331141 0x135a700c2dd1141 0x122c2954e039416))) (q (q (w 0x390618986a69c4f 0x26a727cd3510a5 0x1dac2954e55857a 0x440058d968ed7) (w 0x115c63882549b2f 0x3612638c26b0e72 0x361612982570122 0x336654e8cd91729)) (q (w 0x3002734cd0f18b1 0x1da430f85ef0b96 0x2cf2600ca9d0c3a 0x297259ec29f144e) (w 0x30e2736c1350ed6 0x7b41684c39817a 0x173462d868e85a3 0xbe01784aa98b7)))) (q (q (q (w 0x2e52737c29d0135 0x1ec45644e818882 0x2a745ca84fb19be 0x954036842e89f7) (w 0x18cc0ef850c885f 0x1fcc07388aa83bf 0x9a4131837c8a1b 0x9a644c895a84c7)) (q (w 0x6323d8c5731811 0x121409684d51426 0x22662358c650a76 0x94a4adc2dd065d) (w 0x1dac4e44253885e 0x32646f5442f828e 0x319650f86a69427 0x1a8c66dc90519b5))) (q (q (w 0x172c3418615085a 0x37aa341c6631802 0x1632351c471053a 0x1a8c23b4eab94de) (w 0x34d416d8eab00ee 0x2e540f68b61053e 0x31c433283650676 0x198c60086170bde)) (q (w 0x1a8e32786830d1e 0x11dc36287b308ad 0x26404482cc9d8b 0xd9435386a31d8a) (w 0x7b4327868f0626 0x17c43318c010cca 0xb3634186170bde 0x37aa351c0991bd5)))))))) (q (q (q (q (q (q (q (w 0x115c0038ec5992e 0x543234ec788ee 0x26c15e80911d93 0x17c45d980391bd2) (w 0x17bc5ca86631802 0x17bc63886651d8e 0x185c16686631802 0x316a166c6610d06)) (q (w 0x2ecc00a8a310d3a 0x105c3268c5a8d07 0x191c5d984ab0016 0x101c23b84550d06) (w 0xb3433086a30cc6 0x105c50f84448d07 0x95c3518ec4888b 0x11142e5868f1566))) (q (q (w 0x19945d981e902be 0x198433182cd080e 0x133a222c6830c9e 0x11e418c803d1686) (w 0x25420b8a1f18ca 0x193c2228d8d175a 0x198c2038bb30d06 0x111633082cd0b5e)) (q (w 0x284a2b7cce50add 0xc4c12b868f0c2a 0x1a9c5d9800b18ae 0x1a0e2f8864d18b6) (w 0xc640f4849d099d 0x316c3418ec9099f 0x287c22a864d0d4e 0x17c4332842d082e)))) (q (q (q (w 0x2ecc33184070ade 0x5415e8dea8d07 0x17c45d989b70c8e 0x4476446a38c3e) (w 0x2ecc351869d18b6 0x1b1406346a38be2 0x1dc75549b78a5a 0x14fa4dbc9b708ee)) (q (w 0x7a42528b9108aa 0x1a9c16d8115136e 0xc2c18a831306ca 0x1a8c327868f0676) (w 0x172c017861f053e 0x111469a8683081a 0xb34203856f0be2 0x198432f86650cc6))) (q (q (w 0xbe33083e71766 0xb367508ca9119d 0x328a189c2b719fd 0x8dc2e9431581c6) (w 0x11162788c1c846f 0x92a252c349166d 0x116c2b7c4510ea2 0x149c295825f00be)) (q (w 0x1b043b7837f06f6 0x51c316879d0f36 0x13942c5892080bf 0x354450285410aae) (w 0x27ac6f68e2c88b7 0x1a8e4cb818e8d07 0x1eca3a8c3bf1c71 0x33f23d9c25517e2))))) (q (q (q (q (w 0x265e12683b50566 0x26de1d983b510d5 0xa52509c2810659 0x310a597c299165e) (w 0x2cde23b847908a6 0x2fc673482711b95 0x1bba600c5490a51 0x63c4204c1d8422)) (q (w 0x7c43278b2c9887 0x4b40ae8c4298b7 0x21ac7258dd49887 0x37b6638829a9aa3) (w 0xa3430f879108e9 0x59c03b84571bda 0xba46f08c051886 0x35441de85ef001e))) (q (q (w 0x9441c444758be2 0x8444e789eb05a6 0x1bbc71f4e3983f2 0x185414d4e3f853a) (w 0x27ac21580970b7a 0x11d471c8e3f04a2 0x19d42f88d51077a 0x35441de8e2288eb)) (q (w 0x11d43998999049a 0xf8c397898713f2 0x2e1c3524e23868a 0x344c6a84e39877a) (w 0x24ac23a8e231c72 0x27e44c380291cba 0x22c41a283e30e5e 0x11946e5447593a6)))) (q (q (q (w 0xd4e1a988fe88cb 0x2d6c0b285bb1bd9 0x1bac63188410132 0x31745adc5870f02) (w 0x150436283531242 0x2acc18b812d1672 0x11942f789d31aa2 0xee41f78cfd0ff2)) (q (w 0x23941e582c118fe 0x249445888fd08ea 0x19d40148e5d1256 0xd4c18b8b3888eb) (w 0x249447e8d511b97 0x37b61dc82c107de 0x2ce42a086c516b5 0xc5c4908c5d025a))) (q (q (w 0x274c6a88ded1566 0x1fe467e84650bde 0xf2c63f83b907de 0x397449588b111fa) (w 0x11d414f86750052 0x1fe62dd847a88cb 0x72a458c5b70c3d 0x25c6a883bd0d06)) (q (w 0xa6c567824d0132 0x24ac53a88b1052a 0x2da2490c0291cba 0x105c5ca84c5077a) (w 0x31cc2da858b1b6e 0xd4c30e8dd50b8e 0x23f449087b10c3e 0xa472e892b124a)))))) (q (q (q (q (q (w 0x119423a829f0cea 0x89e1138c1e86a7 0x1a3a1a9c35313a5 0xaec49744658a0a) (w 0x169c56642bb86a6 0x1d44329868286a7 0x20741d6845a88eb 0x287460e845b88ea)) (q (w 0x392c15e82c111ca 0x19d40148e5d1256 0x19ec4cd8c28898b 0x26dc2df88e5143a) (w 0x131467e8bcb0c3e 0x3974495802911fa 0x116a262c9310cea 0x19ec2df85bd0856))) (q (q (w 0x28741f187331332 0xaf4160828d11ca 0x24ac014829f1c96 0x2dea22dc6751cba) (w 0x19d44728a1d133a 0xcec61b8c428d07 0x1a0c4db8a430716 0xa472e892b00ee)) (q (w 0x16dc14d46839262 0x375423a881d0d06 0x17044f582e90b7e 0x9440148e5d1256) (w 0x24ac6ea886b0c3e 0x116c014824d1cba 0x24c41a98d9d098a 0xa62ca89d30576)))) (q (q (q (w 0x185c14f85bf133d 0x185423242bb8c3a 0x315c3278d3308de 0x116e63785bc86a7) (w 0x343a014c0290085 0x2a641f740439a6e 0x25c71244658592 0xa6381802888eb)) (q (w 0x13161c588750711 0x362a1b0c3611485 0x230c341c8b51442 0x1c0e40988c1118a) (w 0x1d461df83bb19ed 0x65240ec40b1d01 0x10b226dc66d09b6 0x11a4239486b99b6))) (q (q (w 0x139c274874490eb 0x1cbc3d28b828e8b 0x22ec33088c291fb 0x24864558601114e) (w 0xfa45f78dc50e05 0xe4c0c289210772 0x150431a838b1a3a 0x1caa381c531116a)) (q (w 0x275c10c88c50cc2 0x95c572803b03d6 0x1c0a01dc63515c2 0x1fbc523803b1b8e) (w 0x22e452080991a9a 0x1b445e8531115e 0x1f3430e88568077 0xbdc05e819b0112))))) (q (q (q (q (w 0x21e40f8827104d6 0x22d401d825904aa 0x22fa01dc06d0a62 0x2bbc3ae88c50bce) (w 0x107c2da84d7143e 0x150445788b90832 0x198446186671182 0x11e445e866d0052)) (q (w 0x66c06f8d4d1b7a 0x226330866d0a62 0x22f4044860313d9 0xd4558408988aa) (w 0xee41c58ca5006b 0x1b423d4259915e 0xe2c05e84e104b2 0x69c0cc83b9186a))) (q (q (w 0xb4c67188bc84b3 0x1cac57983930716 0x198c56b88bb1186 0x333c268866d0cd2) (w 0x7c426387b28a63 0x2f417b8a0f09c2 0x1de43db8531115e 0x294c67587770f82)) (q (w 0x6bc45a85570fde 0x96446281a11026 0xec5784531834e 0x135445984850a7e) (w 0x1a644618b030ebe 0x14c41c5839313ce 0x1ddc3ad855701be 0x294c67587790f6e)))) (q (q (q (w 0x6bc45a81a70fde 0x231446081a11026 0x30e41c6403b84b2 0x2b5a01dc03b0722) (w 0x1d6c01d86231d1a 0x9644628ceb0eee 0x684409819901be 0x1fbc0d788b514a6)) (q (w 0x203c42e403b834e 0x966334810f0216 0x94440786671515 0x360c2c98af08a63) (w 0x264333865f03be 0x1a6630088ba8bcf 0x22423b4703917a 0x22d447f88c48113))) (q (q (w 0x22cc6b18a7d1b92 0x22e40c288130112 0x22633088c3115e 0xa6c39b829f07c9) (w 0x131c2ec85bb0ec6 0x9a40448af11166 0x230438186611b7a 0x22ac3f780bf0bce)) (q (w 0x353442e8ca50726 0x14c4539803b0052 0x226c52080df04b2 0x16f201dc099115e) (w 0x2902044c6670b2a 0x10ac34c42599b26 0x325a1f2c8bd098e 0x232a2ddc0991936))))))) (q (q (q (q (q (q (w 0x11e423b85bb00da 0xf9401d85bb8132 0xf9609e8c008077 0x7413283071579) (w 0xf8c0538121044a 0x2c1a112c1910246 0xf841ef82a70556 0x11f423f8a28860f)) (q (w 0x89611283de8bcf 0x209a34cc98b07bd 0x210a395c9770a9a 0x1ece3c484d7123e) (w 0x215e46e8345118d 0x226e4608c8910a1 0x232e49d814711b1 0x37c248fc1111971))) (q (q (w 0x14e2490c9470cce 0x18c4317838b0b26 0x1a842fc45938cbe 0x37c44a3462f84ee) (w 0x17ec6398a96924b 0x251c6f88947150e 0x24c6136827704e6 0x26c2fd8c731529)) (q (w 0xfba4c5c9470c06 0xe94474882117fa 0x19840f581f10736 0x14cc314499d8cde) (w 0x1c9439087990f6a 0x234416e899d06f2 0x253c31b8a8704f6 0x9c4137865713ae)))) (q (q (q (w 0x253445a898b047e 0x252c0f886610cde 0x37c449889471242 0xadc4a4427b928e) (w 0x9ec4a38a870bf6 0x66332801884f7 0x1c8c3db855f06f1 0x109621285bc8a67)) (q (w 0x29e22afce17172d 0xaf45e546579402 0x24c65058dde9243 0x2676073898b89ae) (w 0x164c0ef499f89e2 0x26de00b81670942 0x12524f6c6670f05 0x125626b84d9095a))) (q (q (w 0x25fa256ca491259 0x283e1a28a0b8cc2 0xf7a256c0f30959 0x874111832906e6) (w 0x2876099882a86e7 0x33b2529c0bb18f5 0x26444d4a8b8686 0x3060608c48952b)) (q (w 0x322254bc3c317c5 0x462558c0f31916 0xaf42884abd856e 0x2b5e6cf88e4959f) (w 0x24ea581ce451291 0x18742884b078ebe 0x2da62758cea96b7 0x2f8e1188ab31669))))) (q (q (q (q (w 0x13b45f7c0e709ad 0x30066b7861e97fb 0x142a60fcb19070d 0x1a1c61a86cf0302) (w 0x11ac655450b8772 0xe2c23b86c5180e 0x2cb414d8cf30622 0x11ea343c3b9132e)) (q (w 0x213a23dc3f907f6 0x252446c8b89035e 0x195c5c44c379052 0x1f475787d48caf) (w 0x149c31281fe8fab 0x1c8c52287b706f6 0x151c4e481470dca 0x149e2b48c7883ff))) (q (q (w 0x37522e6c5cd1a79 0x5943b94c39857a 0x310e20f84c68ee7 0x2d5a624c1f11a25) (w 0x31242fb4c5d8ac2 0xf045e24c6f9956 0x10343268c6498f3 0x25604a819a8c9b)) (q (w 0x125e206849718d5 0x594049810d0335 0x31ee529819a98cb 0x28aa63fc5a31b6d) (w 0x7240174a2b890a 0x15a62b48c089937 0x354a604c0131af1 0x34323424f849e)))) (q (q (q (w 0x193620a864c9957 0x125a4b7c66512dd 0x2ecc5c24497882a 0x2d3e5d98b4e970b) (w 0x2414216ca9d0859 0x336e1fc8cf4920b 0x31320fbc1f71b2d 0x166411341d383a6)) (q (w 0x26de33489b6844f 0x267a021c1f10085 0x198c26d499f8692 0x1f560c487d489b7) (w 0x360a2facc6f0be9 0xc6c2674c4d8132 0x2c61fa80b08637 0x1eca267c1611a2d))) (q (q (w 0xfd402647b389a2 0x2fc61e08bf0809b 0x32aa237c46f1131 0x102432648998026) (w 0x1633a80048c9b 0xc6a4dbc2f1136d 0x234267431b8812 0x133e0f88bf08813)) (q (w 0xa21a9c36506a5 0x9dc5554365976e 0x164e2c9863284ef 0x26a5f8c0ff1a35) (w 0xffc3194c6f944e 0x2bfc26a41df83be 0x2ce44f6834a87ff 0x342a57fc3b90716)))))) (q (q (q (q (q (w 0x5a419a4cab89d6 0xcd6580883682d3 0x27c641d89f11089 0x2c0602a8025015d) (w 0x2ce2671c29f1cb5 0x13d44f34ced8c6a 0x4f44104cf58aae 0x3b61e380ec9a1f)) (q (w 0x344e1dc8a2d1ba1 0x12a68bc6cf0231 0x2a0a025c12b037a 0xcd44294d1b8786) (w 0x215e42b88a8866b 0x22fc479834512f5 0x34ce1a28c3e9a3b 0x237a69bc39b1475))) (q (q (w 0x353652f8815075a 0x2af26a0c6491a81 0x36a414e4abd857a 0x354e04b8a9a9aa3) (w 0x64a1d7c301075d 0x11cc20c847700ee 0x58c0af88648327 0x2fc4648886482c7)) (q (w 0x5442b3853897e3 0x2ff45118cea82a3 0x21945a688e509da 0x23e42638d930832) (w 0x23b44718a4118d6 0x2b6c57248e58132 0x2640b28163169b 0x23940a8881698d7)))) (q (q (q (w 0x103447487f318d6 0x219466b858c82a3 0x2d0a0a8c151093a 0x239604c84771b26) (w 0x9640b280991699 0x54459b858c84b3 0x22ac5f888ed11c6 0x58c43280991af6)) (q (w 0x30bc168415184b2 0x15840d68b470e7e 0x61431784c702a2 0xa6c63d8b15049a) (w 0x23b4471829d15ca 0x290443280bd0132 0x2d82168c25902c6 0x158439f84c703da))) (q (q (w 0x31ec58a8151030a 0x219405e8d7b0132 0xb4412c81631482 0x58c4328d7b0b76) (w 0x2394432415184b2 0x16bc0a88099199a 0x22ec079884a82a3 0x7e41008e6e82c7)) (q (w 0x966261844c8403 0xde402d825d03a5 0x26cc58441d386f6 0x84414e42d1883a) (w 0x112605c8448889b 0x16fc14f86111675 0x13621eec67b07ba 0x27fc59045bb935a))))) (q (q (q (q (w 0x1cfe16e87b88c23 0x21040e0848b1a85 0x2b0c1ee883b0cda 0x2d1c421866f106e) (w 0x1eec4cc87bf0e6e 0x214c2a0885115e6 0x23fc42a86670cc2 0x1f9a1eec849107e)) (q (w 0x20dc19a83490382 0xb0432147b990a6 0x16fc2f28ab691cb 0x2212476c61f0c3a) (w 0x239447649ad8916 0x1ee41ee83ad1076 0x296433088531586 0x1504337866710a2))) (q (q (w 0x15c440688ff10aa 0xf7669c8849107e 0x122c3c4811f09b1 0xb04586858c823f) (w 0x326c220861f053e 0xfe45d9858911fe 0x1ffc08f83e28b13 0x162400c866b0b1a)) (q (w 0x28443b887370832 0x1fa430f829f0eda 0xfe45d988ff0882 0x4dc400411f8ac2) (w 0x29045398dee8b13 0xb0429481c5027a 0x1b1404d811f1986 0x1a846f487e90ece)))) (q (q (q (w 0x10842208c2f0c3e 0x15dc2a08bb311fe 0x47422583f90ac2 0xe346f7411f8a22) (w 0x1dc439b83e10732 0x1b142c681350a52 0xa7c63887e90ece 0x30bc30f86a11a72)) (q (w 0x7040d488ff0882 0x47c2c485111766 0x15842b985770a82 0x274a08fc44b07f2) (w 0xfe45d988ff083a 0x47e288811f0843 0x30144c38bc11bdd 0x34e4323858d1882))) (q (q (w 0x26c57a80910582 0x31c46f487e90ece 0x30bc30f86a1053e 0x134403b88ff19ba) (w 0x2eb421084771766 0xfe42b085730aee 0x2e5208fc511023e 0x47e08f85610ae6)) (q (w 0x23c445e8afb12e9 0x1a861a282ba8843 0x3061c680c10711 0x20523b6c72f1035) (w 0x2fe446781351bf6 0x21265e1818c8f73 0x23f2472cc390135 0x2f5c59048ed89e2))))))))) (q (q (q (q (q (q (q (q (w 0x1af437287231bbe 0x388445949b38dce 0x1aa42f88ebc93ff 0x19bc08f4ab78782) (w 0x1bfc3634ab7956e 0xbf402380d10836 0x1b4c09081230966 0x64460d86e70166)) (q (w 0x1b4c091404789e2 0x64402386e70042 0xd2427880e30142 0x11e18b8e408043) (w 0x1d6c4fc8ab509a9 0x99e133841685fb 0x2112154c5790551 0x325a259c8b51142))) (q (q (w 0x15e604c829d15b6 0x26a55ac439096d 0x2cee30e8afb851e 0x26a5a1cb911751) (w 0xecc3714b4d812e 0x2d8631b8cbe8dc7 0x2ea647985fb11e1 0x2ece00c866f0b19)) (q (w 0x1cbc4c38b710b11 0xd6409683e31a72 0xa7c19d81711566 0x364c19c41718536) (w 0x7da5e0c20d05ce 0x1bbc1268bc1159e 0x83433780970536 0x25c1068c6502e2)))) (q (q (q (w 0x18044ab41718cde 0x274a106c66f12a6 0x5c6337820d02e2 0x5c4106ce890135) (w 0x13fc23b41719766 0x8dc23a8984959f 0x37aa11bc6650ba6 0x19946b185d71abe)) (q (w 0x174e0b880070cde 0x19942e980390329 0xe60b8866f046e 0x2eb430b846b08ad) (w 0x3af401c8171000e 0x5c622b8bac8073 0x25aa0b7c00702dd 0x174211bc0070122))) (q (q (w 0x17463b1875b0e6e 0x2e3a2e9c2c11afd 0x1026539840904a2 0x25ae3ee82af11e1) (w 0x29225c7c0e31329 0x3a1c4a24bad8132 0x2f060d48d449767 0x2fea5e1c3eb1b4d)) (q (w 0x43e087819b0342 0x33da5ebc0df0335 0x2fc66be8bc306c2 0x9341da80c1191d) (w 0xed629081b3034e 0x148434889410e51 0x1ca462087668e53 0x290c03b83930b92))))) (q (q (q (q (w 0x2fc46eb82391abe 0x187c0d381b3076a 0x1dc52482da876b 0x1726096818f031a) (w 0x1fac42e80e30659 0x1dd2394c1f90422 0x54c71887eb1746 0x1ddc394829b012e)) (q (w 0x172437389870d7a 0x170439645c982a6 0x1ca419d85c88e53 0x8e454880fb02a6) (w 0x151c2e08a388b93 0xe2432981530b92 0x2a4407d827d17b2 0x641da836f086a))) (q (q (w 0x187c1db8a430472 0x13d43d443b78d22 0x17263368028886b 0x10d440386371956) (w 0xedc0e344358a8e 0xed630f8da5076a 0x2cbc521824d06d1 0xed456985c51786)) (q (w 0xed630f8d7d0032 0x16443738cc71295 0x25345388a3918c6 0x9f442288b50ffa) (w 0x157c24585c8876f 0x230c416885312fe 0x283221ac4351012 0xedc071829503f2)))) (q (q (q (w 0x211445a87fd14e2 0xc5c5f28667086a 0x641b48cf701f6 0x6ac0db85bf1afa) (w 0xfa419d83b5037a 0x1a44290861f0472 0x2a442e28c98876f 0x6f400c83b7049a)) (q (w 0x357a1dbc61f076a 0xedc5218bc30116 0xed66be861f076a 0x22d43fe8adf1299) (w 0x10d66848c98876f 0x2bb2043c0870531 0xb0474241d783ae 0x2bb40d7894d03ae))) (q (q (w 0x1f8c15f808683af 0x2bb4429823f03ae 0xf84503832e810f 0xa7452081f901be) (w 0x230c52d896c83af 0x25d404c81d70c02 0x23dc5138853053e 0x2bb411f8853010e)) (q (w 0x23741ba8377025a 0xa54107896c810f 0x1ec06641d78c02 0x25e21bac191031a) (w 0x12b446043778bf6 0x1ca60ae874a8abf 0x1d2a3d4ce071145 0xd245cd47eb8856)))))) (q (q (q (q (q (w 0x1312451c0e318c6 0x27c0914a078796 0x2ab4275897e813f 0x2bb6336892c9473) (w 0x3732546c0971519 0x24f426383310832 0x6145be4b9b8f52 0x312a5d1c0bd162a)) (q (w 0x2e8c578874b1b1a 0x33225d1c91512be 0x6660cc8ba3199a 0x10ac4c08ca5152d) (w 0x1ffc0cc84c71736 0x66606f87a9122a 0x32d254bcd930f51 0x2602552c29b154a))) (q (q (w 0x3acc51a8b7d1736 0x26046f08bc49737 0x73c1a1888b056a 0x2a941058b9b11ea) (w 0x1ffc2fd882b12f2 0x25cc40380df0332 0x4244608915194a 0x384085892d1aae)) (q (w 0x5743d480990b06 0x1022070ca970e96 0x584003891512be 0x13ac50541998f52) (w 0x3860cc80e0856b 0x1ffc52d866d0235 0x1c04881998f52 0x3843d48251001e)))) (q (q (q (w 0x10261f088f481c3 0x30743a58ca51b59 0x282e3d489150ffe 0x201c44580fd1319) (w 0x25fc46088a7068a 0x19bc4c0882b1ace 0x160c6f083bb0cc2 0x2fc05d8915194a)) (q (w 0x23d41c980e10e96 0x1ea41268bc51d66 0xed616083b4914f 0x25e461c88a714e5) (w 0x282c4b987ff0bf6 0x1d2c05d89150f52 0x333a070ca9701c2 0x66452d866d0352))) (q (q (w 0x3844a587ff0122 0x3863d48251001e 0x11e423b85b915dd 0x245465283908333) (w 0x16e6070874b0176 0x244c0c88b010319 0x131c2da8aee914f 0xcac453885115ea)) (q (w 0x1cbc4c389f9065a 0xbe46f0834507be 0x3acc5e2897f11ea 0x19bc61c86611182) (w 0xe4c3ff85fb12f2 0x2ec2dc824d14e6 0x2454070874b194a 0x25cc1b880df0f52))))) (q (q (q (q (w 0xd2419640bb806a 0x17ec61c897881c3 0x1ea41268973178a 0x30e415b8bc48b73) (w 0x1ea44b985fb12f2 0x29e45008e58931b 0x1afc2568b889417 0x83c1be88c10e4e)) (q (w 0x1ea414c829b047e 0x21443ff8133074a 0x2a5e46d89811056 0x261c52d855f1711) (w 0xf84533872f047e 0xa7c09983a50f52 0x299e6ba89788abf 0x157c580c8f50582))) (q (q (w 0x26043d48a970ffe 0x157e46d882b10a2 0x1ea414f83e11601 0x2a5e4c0882b074a) (w 0x92c2f687050f1d 0x98402880730bb6 0x102125c17d0d36 0x201c272834901c6)) (q (w 0x7042c5824912fe 0x252c4b987ff0ed2 0x92c2a085590aae 0x22c3f08d7512f2) (w 0x9f44ae891310fe 0x1b9c36987b70db6 0xdf44c3872f152e 0xe9409986e50e46)))) (q (q (q (w 0x6446087a91cb2 0x21444c0882b00ee 0xd142e2897e8083 0x25e4171861f0ffe) (w 0x1f843a582af0146 0xbec111808b0122 0x23d41f083df04ba 0x2a5c14a80370082)) (q (w 0x1c8c397837d047e 0x396450586e5130e 0x2144099855f00ee 0x20ac1d287a912ba) (w 0x1ffa01bc98111b6 0xdc3d480990332 0x1ce4572404192f2 0x2640208199853a))) (q (q (w 0x11e201bc0370f52 0x300423c40419d26 0x976160824b8536 0xb8e14f82c10811) (w 0x98402880730add 0x29140be837d0a52 0xda028c6db0e46 0x13c45f740379aea)) (q (w 0x2f0c6ac803680e7 0xfa43d4895f178a 0xbee1de8c7884c3 0x1dc04c818f10a1) (w 0x12b40c644098f52 0x16dc3ff44ad8812 0x15663d4861f1afe 0x10242afc0410535))))))) (q (q (q (q (q (q (w 0x102635f87a90ffe 0x1024171c2e30f51 0xdf439387210e5e 0x15be073892c8813) (w 0x19bc4bf86a11181 0x1aac3ff86350c9e 0x10645fe88068bdb 0x68c263819d1296)) (q (w 0x261c3ad84ad10a2 0x24b450783e30e5e 0x1ffc337866d1182 0xa7c16088f514c6) (w 0xdc43d484090ab2 0x1c162bd86aa8813 0x299a119c1eb0465 0x229c195478f8812))) (q (q (w 0xf3c50e88da914f 0xba43a54a0b877a 0xe2c3ff85b90b82 0x28763d48a75071a) (w 0x23022dcc5b90ffd 0x2a5e0798a678cde 0x150c2a284310a3d 0x13ac55c8a150662)) (q (w 0x1da430f897f0b7e 0x198451c451f9226 0x35bc23c4a158b4e 0x1dc54a4a398536) (w 0x28c43a54a958f52 0x2d9c2a0893d0b52 0x24b453182b5146e 0x25e4160866d11ea)))) (q (q (q (w 0x1ffc2fd8099183a 0xa7c3d4817312e6 0x15bc65145a986e2 0x7e4460866d11ea) (w 0x25e414e8a5b0582 0x25cc3ff85fb0132 0x15be403829f0f52 0x8fc2d4882b033a)) (q (w 0x1fac23c45a98f1e 0x264520815d0f1f 0x1ea405d8a3f0ffe 0x6746ee8cce8fd7) (w 0x290448f813d1056 0x1fac46d85a9025a 0x1d2c69d87ff0f52 0x290401a87ff0132))) (q (q (w 0x1fac46d85a9025a 0x2b842b7491f8f52 0x290448f800f01f2 0x236c2d4812d0f52) (w 0x92c4bc456f8fd6 0x25cc3ff85fb041e 0x15bc3d480990536 0x83c5a2811a8adf)) (q (w 0x3c6ad809100da 0x49451745a98b82 0x9bc0c38c4b024e 0x1d2c12b80d304da) (w 0x51c415893d0b52 0x2ec46d84090266 0x15bc428891512be 0x25e43d487ff0b82))))) (q (q (q (q (w 0x49611f89730bf6 0x24f462585c70c41 0x9c41378147030e 0x236c12b840904da) (w 0x9be11f891512be 0x34c13787511439 0x30e42b7885112be 0x1d2c4b985fb12f2)) (q (w 0x9be3d487ff0b82 0x3cc15a8bbf16d1 0x12144bf866d125a 0x31c4c087691182) (w 0xba406a8de10cde 0x25e42b788510b72 0x1d2c09289730bf6 0x20ac3d487ff0b82))) (q (q (w 0x4cc20440d584de 0x9bc41580d511b6 0x17ec4bc856f10a2 0x35639c823f12e6) (w 0x17ec4bc855f0f51 0x2302092c7ff12e6 0x266433785bd094a 0x64424686e70832)) (q (w 0x25fc09280770526 0x160c6ab80e50ed2 0x25e42ca856f10a2 0x1ffc40389730bf6) (w 0x1ffc06a8aed0f52 0x354458829481ab 0x25cc3ff85fb12f2 0x147c5e440d58f52)))) (q (q (q (w 0x135c25784610862 0x25e450a8ce70b0e 0x28443bb89730bf6 0x3cc37389871332) (w 0x24b433788c1095a 0x17043a580a30cda 0x15bc428895d1226 0x1ea406a8c09025a)) (q (w 0x383451b40d58ffe 0xa7c1c982fb0776 0x23d43ff898d03da 0x25cc2fd89790582) (w 0x1e3a092c0d50f52 0xa3c092838b05d2 0x203c49682b51756 0x26343d4866f0cda))) (q (q (w 0x1ffa137c0d50ffe 0x30143a542fb942a 0x4941478091012e 0x49606a87a905f6) (w 0x12963738a111d19 0x12940c6812d04dd 0x19b44968a97024a 0x1ffc2b7885105f6)) (q (w 0x28dc2a785e6824b 0x314423c426f8736 0x9bc4c08a0b097e 0x26541ba812d127a) (w 0x244c43f84a5031a 0x23d414f895f12ba 0x1ea416187e10582 0x25e415a812511b6)))))) (q (q (q (q (q (w 0x263454b89730bf6 0x1ffc2b7885101aa 0x17b430a85bc84df 0x135c2c384190a82) (w 0xe6c50887771302 0x278437389870726 0x9bc03b82910322 0x15bc42882b5152e)) (q (w 0x1ffc4c68595053e 0x17ec4bc82c111ea 0x236c06a87a912e6 0x3563ff8aed024a) (w 0xda092c5a71559 0x6d4415426f878e 0x3544a589871712 0x25e41b88558856b))) (q (q (w 0xc2435a42fb9aea 0xaac15389990e5e 0x29bc3f086e7130e 0x1dc0458a950e26) (w 0x230451c80f3068a 0x16fc3a580a30cde 0x21fc30f85c114ea 0x25fc17d88db12ba)) (q (w 0xddc3d481250ed2 0x1ca40cd42fb92e6 0x2ee3d480bb147e 0x10240738cf91945) (w 0x6a409687e1100e 0x3544a5819b035a 0x20ac50488068613 0xc2406f81a30352)))) (q (q (q (w 0x8fc14980bb11b6 0x214409280d51296 0x1ea410881f905f6 0xbec42887a9144e) (w 0xbec42887a91386 0x230410789c28613 0x1ea417d88510612 0xbee1368a26841f)) (q (w 0x23d406a81af1295 0x9bc1304309841e 0x257c1f78bc30376 0x98606a894b0f52) (w 0x4cc46d824d17c5 0x9be09687a912be 0xa6413781bb1055 0x1c5435f889b00ee))) (q (q (w 0x98419d8e0b141a 0x252c3d481f90416 0xc2442880f301aa 0x23d400c88c1024a) (w 0x1bec102426f841e 0xb9401680450e16 0x2cc26b81230fc2 0xbe422284f10386)) (q (w 0x2f141b8897f100e 0x257c12b836906ce 0x3544a585a704fa 0x28443698d5b052a) (w 0x2144079832b1c16 0x226c37386bd1182 0x64137829b00ee 0x23d41308309024a))))) (q (q (q (q (w 0x2a42022c7a9041e 0x98402281c10cc2 0x252c10788f50032 0x16e412b404581aa) (w 0x356c14a81ed03d6 0x112059c7a904de 0x23d405982610676 0xb041bb4045841e)) (q (w 0x2ce4b980450f52 0x139426b80e714cd 0x23fc397858b0eb6 0x2ec46d80371976) (w 0x131c66b8419083e 0x1ea448a895f0132 0x23d4022829f024a 0x201c0d1882b0166))) (q (q (w 0xde06a894b0352 0x143c23b8c711b75 0x1ec4537851300ee 0xeb44c08353141e) (w 0xa7c48a895f0726 0x17ec4bc80b311ea 0x2a5c06a894b12e6 0x21440928045131a)) (q (w 0x125205dc82b006e 0x10640978dc10eb2 0x1d6c23c818d14ba 0x1cbc03b807b130e) (w 0x71405d83e113c2 0xa7c489887f1056 0x49454b80b311ea 0xb0c3f0803710a2)))) (q (q (q (w 0x1ea44b985fb12f2 0x27e445340bb808a 0xd0c1f1872f130e 0x2ec0da8807062a) (w 0xa7c06a894b06e2 0x2a5c17c80b311ea 0x21440928045131a 0x7e40cc40bb806e)) (q (w 0x666545831500ee 0x6d43978a6305c5 0x236c0cc8807056a 0x1ea406a894b0176) (w 0x25e405988f5053e 0x11454b89730bf6 0x299c01b8851024a 0x11630a8c98806f))) (q (q (w 0x2d3a01bc0370ffd 0x2ee20580b38bde 0x300a06ac66d0b11 0xe6c2a68be7027a) (w 0x66639b8b0c824b 0x1fb2107ce3308ed 0x1514514426195aa 0x19a401b426f8a86)) (q (w 0xdbc61c82ac856b 0x373c59642e3899e 0x2bfc18b8da08613 0x28b44cb83690032) (w 0xee467e838507de 0xc543338510862b 0x28d43a989ca862b 0x33f41288293062a)))))))) (q (q (q (q (q (q (w 0x192457f43158772 0x2f8c11883851a26 0xa6a1b3c3b9145a 0x265c67e8367062a) (w 0x265c51283b907de 0xc561dc83ef0d22 0x1b9c2d689990cfd 0x20fc0c58ba1141a)) (q (w 0x1dc0cb89090c6a 0xe1414d866715fe 0x352448c833b06ce 0x5c32f800d0026) (w 0x1a4451287f701ce 0x22bc01483b907de 0x4e0968019062a 0xe2468886e30231))) (q (q (w 0xb4c0508d908317 0x4c14d8a3500ee 0x28943fb818b06ce 0xfbc19d8a2d0d22) (w 0x6445780170772 0x228441f4013862a 0xe240d3812d05a6 0x7ac1268a91179e)) (q (w 0x4c00c88af0676 0xa41f783150cbe 0x4e1dc8a2d0032 0xae41598e651a25) (w 0x4e1dc80130582 0x62e16083b91659 0xee4516847b0d0d 0x62c5c3828f051a)))) (q (q (q (w 0x62e16082b91a26 0x218218ac7f90535 0x1b140c08315032e 0xb8c55983171672) (w 0x2143488a250ce6 0x4c0c583ef0032 0x372c68941818772 0x187c11c8a9d0ce6)) (q (w 0x2141848a2d0302 0x4c0c583ef0032 0x93462440858772 0x4e00c8013010a) (w 0x21600983cb1501 0x275c13586451ad9 0x2a020c0c3b90032 0x2a44634418b8026))) (q (q (w 0x640e0818b0392 0x65e31886a48317 0x32ac46188a110a5 0x269c5e8426b8966) (w 0x2dac0c742e38cfa 0x1ebc45086eb0613 0x150433e8bf30f8e 0x9ae259826b09d6)) (q (w 0x301c2a08cab150d 0x9ac169838904e2 0x62c00983b90052 0xdac19d81bd034e) (w 0x2d74422426b8032 0x150465588b50fb2 0x28d413882d3180e 0xa4135812d186a))))) (q (q (q (q (w 0x69c009809b0316 0x9ae00c833b037a 0x1bac3e388a10611 0x4b42598ab90f02) (w 0x275c2a082d316be 0x18d459c8c6715fe 0x2141dc802904d6 0x69c00980190316)) (q (w 0x38120c5c33b037a 0x1b9c35e8e0b0cce 0x1f8c079807d0322 0xdac0c588c310a6) (w 0x26c04280290676 0x6f40d380130032 0x34bc13a81968317 0xee40c58a33032f))) (q (q (w 0x65c1c4418b810a 0xee4042818b0302 0x7c432f836e8303 0x2140c5818103d6) (w 0x4c75240858032 0x62e00989848303 0x2bfa0cbc2d30989 0x19ca135c64905d6)) (q (w 0x8d412a42758c62 0x39c45f42359a42 0x10c6894309900a 0xb2c61883ef0472) (w 0x8424643158772 0x1194689402180fa 0xee400c867304d6 0x15046764367810a)))) (q (q (q (w 0x6041b3818a86df 0xd9e1298d208317 0x199c01b8a7d1166 0x4c1dc81a11026) (w 0x62c0148d47010a 0x13121bbc1810032 0x22fc2a08dd71a2e 0x261c3bb84810b0e)) (q (w 0xddc41b8b6b0322 0x4c1dc8a2d0f9a 0xa46a3818b010a 0x2cb21bbc1810032) (w 0xf2e26282ad0622 0xc54204cc8d117d 0x64009808506ee 0xdde00c8408862b))) (q (q (w 0x22cc23982530a15 0x2dac2468bc70832 0x6bc6eb88371a26 0x351c042801306ee) (w 0x199c01b87ef0052 0x6418a88b50316 0xc5445a81c30302 0x152459f43158032)) (q (w 0x199c01b81af116a 0x8d40d088b31026 0xee418a80df05b6 0x216c0c585a7010a) (w 0xa40c08d47115a 0x8d600c80131112 0x22218acdd71a25 0x1c543b084d70832)))))) (q (q (q (q (q (w 0x8e426282d30656 0xb1c1f7833b0462 0xee41e540898772 0xb6c0448d1304d6) (w 0x8d40e181ab1a9e 0xa400981810316 0xfba118c0850032 0x344c11882cb0086)) (q (w 0x6ac6a782db0112 0x4c1dc80290386 0x62c00c8181010a 0xdbc3af4043846a) (w 0x21144218089935a 0x2f1a0d5c7e71c9e 0x843eb423199a2 0x3a3c49f40218462))) (q (q (w 0x268a010c0210fc6 0x1fec3e185d900fa 0x5cc0fd81ab0042 0x4c01481c70136) (w 0x8d40c585a70032 0xdc0c08d4f0086 0x20b4044881e8043 0x225453e8df48087)) (q (w 0x10e0d0804314fa 0x10c3f28a7d0ff5 0x65c19540438342 0x2be46cd87630e2e) (w 0x4c1dc80290086 0x353c11a8019010a 0x9ac01080370302 0xee4135802106ce)))) (q (q (q (w 0x21418a80850026 0x39c13040218316 0x6400980290042 0x158466c4021846a) (w 0x1fec278893e8087 0x22626b84d90916 0x28b40f680431a2d 0x840c586670f62)) (q (w 0x4c04284c50302 0x199c2628b6d0772 0x21400983b90032 0x860098a810316) (w 0x6063fe80e71b35 0x252418489b9160d 0x161c340894c8317 0x16f44cc87770b7e))) (q (q (w 0x1064373898703f2 0x65e5d08bb7141a 0x39fa034c0691d4d 0x7240068dff0956) (w 0x344c167821304d6 0x640d98c2b045e 0x1e4c0d381bd1a5e 0x8400983b9010a)) (q (w 0x37fc2128e7e801b 0x12a0d5c5bd07f2 0x6ac50d843f04b2 0x38e430a85bd07f2) (w 0x13141c286cf061e 0xb24689826b0ce6 0x6cc51680190392 0x1e4c00681a71a5e))))) (q (q (w 0x8400983b9010a 0x131413a8b2c801b 0x25ba0d5c3cb0cce 0x6473181ab00d2) (w 0x2143c981bd1a5e 0x3401080130772 0x344f68594801b 0x46c261804a801b)) (q (w 0x94c003857d15ce 0xc3c5d385ef1d4e 0x345c135831105d2 0x28d454082c90e9a) (w 0x7040d3800d186a 0x840d987931a5e 0xee45168013010a 0xd8032)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1035928528602734689),(5,1026919682631073927),(6,139102583791803),(8,1026919682631073931),(9,1139528366422450351),(10,1026919682631073939),(12,1581239),(20,14362787926),(21,1117019163707097185),(23,1139547611097399488),(26,1237127),(27,1982578),(28,117660295028871),(29,100067303481398),(32,1085494515601825934),(33,9335092958170382573772),(34,72846525437937515333279914),(35,139102986379445),(38,2332724718724998253256490438705158),(39,11843327642267988451354),(40,69288159443515199456957111334787563537),(44,596756619033189680999826817191),(46,19109802627395240610011181250073083938),(47,2332739577330310856679650824142879),(57,12618117929805699014681),(64,163421989087055435124835434502),(65,111063963148427),(67,9150422796064212107291),(68,846825948315481241548315213846),(74,87421510402183),(77,1425454),(79,84628054252209533956046865),(80,2066283061724846432270),(82,2535548817783202240660741470543901),(83,86448526675474818955157523),(86,1085489020795371696),(87,282270278373146871828672757766),(88,2028471242300489109506482273075206),(89,9335169526511208865992),(92,9187564042676491477209),(93,1139547061341700301),(96,65893393987035604224016527),(101,11437526291494759424041),(102,117570471193471488694116358),(106,14429650968),(112,11437526291493953937430),(118,1139544311153041589),(123,87421711368216),(125,76171477306276163790143656),(128,626472622171585122908642017474),(131,7932973744041330139274),(135,65894390138245978464043143),(138,963870386419859607),(140,1026919683100868776),(143,139103657795805),(146,72842392727668087547453469),(155,10201391128),(157,9298023790046486437952),(160,122407096840658888262115334),(164,1825580289944514897476308764278790),(168,986393883255758912),(172,1288108114616508445),(177,8486322015906839584791),(180,986391134678147211),(181,986395533261389980),(183,102266863739015),(184,119860458766471),(192,56829405717592269223790770980137918519),(197,39881383673095563170576202846341627991),(201,7452876464028297412630),(202,1117025214175854790),(203,2765606863080066585173327414180370484304232470),(204,15975997360605818789936),(228,139104932995265),(233,52174349017582079009859655311515041832),(234,247607957310063223079140941863),(235,74960153117167739621802091),(236,1085468127255675049),(237,873792345753075846),(238,873796743799586950),(239,9150684072474041794738),(240,277330306866150141094611181574),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,8412526041763293757582),(254,117570471175457090184601610),(255,309519770017737200168606097422),(256,765690008891220007),(258,10847144907794660253702),(259,11584848044703789326362),(262,1499310),(263,12765786460737738596383),(266,213862125977699),(267,37783396492990289057341500),(268,1035927981128999046),(274,29233222134314316329596799643072931737703702249482),(275,277330306866150144393750085666),(276,309521584070576447957808668701),(278,262474119626695491017844785186),(281,1049440979571302569),(283,1035930730847658123),(286,788217355763269766),(288,921139219441970303187357696050),(290,4125806661722910743014263376384913609589063714),(293,1085467577567010958),(295,1085463729074856075),(297,8929210537653239644331),(298,95669055742090),(299,102266125508746),(300,72846340947973834647601346),(302,1085473625283616910),(305,1414190210337841178),(307,75264524628591471094153392),(308,1116998272919207993),(311,117269494288334069109948482),(315,138554371571901),(316,132502963724429),(317,15033802848),(319,10588723865274370351130),(320,3288653839),(324,2398346977998631288847),(331,1072108970797933207916078424086),(336,2398346971400487747601),(337,1080969473349263407),(338,37783211917454912755327005),(340,1139544310683238557),(342,76473708765688919074701484),(344,2271877479334687806636249575604240),(346,1761394),(349,8892393559568301957176),(358,10552519497145680912406),(360,14430052491),(365,963870386419859479),(368,1338782651207984607975840436797446),(369,299616551602849651702133833759),(370,11289920815357093109778),(374,14564114486),(377,837769598330101906),(378,1089973376620331187),(379,1089971177462849682),(381,851277098341736607),(382,1022573837773095336522956595222),(386,14020088496554242416693),(387,960738189015586725194300145681),(388,8855256894083166822423),(393,8892204445222357557421),(397,544759813944144032382082695302),(401,1622031),(403,837766299459616934),(408,1585335794821455960),(409,74961665921321318558793817),(410,9150449851754554531870),(421,9003105606939358675099),(425,5132066196709629957515717866037401),(427,9150373270768673931384),(429,9150666047630171045977),(430,9150593984536695742522),(432,8892199941622327533721),(433,37782289463144991978414094),(434,10552501480541370179610),(436,75264044855604722401665196),(438,9187577559522083152025),(441,792375319292005981896594251817),(442,963203791195364248658964037649),(469,123617277192009961460531234),(471,1000293334364073784938147889181),(472,2515266397298923014271456770277404),(474,72846045642423973819949147),(475,614085966046746482738434072614),(484,869295894897729693),(489,76171218835662161023672476),(493,14362820694),(494,1013431425616298014),(498,12765583798203610259485),(499,1884355),(505,32039338462675541940060166),(511,5131994359914411246737367526473750),(513,58639839069354977142194310),(514,14794739153262386675778),(515,126458535788749),(525,1468229558448218118),(528,11807033205447031865392),(534,126458200146120),(535,3357676757270472679438),(538,72846377850447738093035693),(545,76473708765680674818171053),(548,616566985831280376638730731714),(550,1040427732599685255),(551,12765628834200420605963),(552,1486246156249423882),(555,119860459298954),(556,2434136767347830231678982132613144),(557,8560329705973257519281),(566,111611974123661),(567,71636935409357371346247702),(570,96768768680071),(573,1597582),(577,1441284387479494712),(584,12470404365078758055954),(585,13288718411),(587,9335038907827223019674),(593,981902380739747986),(594,1292611164287197206),(595,53499579748964551306518557),(596,1089990970954113170),(597,13490045063),(601,554652149554246349471216975898),(603,16617236399593237087901235419493253126),(605,120411087610010),(606,995415378779332754),(610,846779546229653676),(611,13288988831),(621,132505782657239),(624,896316391606640786),(635,1139547611097522349),(636,626470506145563418837789630658),(637,9187514501980608995532),(638,8412692696941886718105),(639,9298276038363789746376),(642,9187505488733100589209),(643,14765744323),(646,7084369463005371957271),(647,139103322202328),(648,1966310),(649,8412728726838417309849),(652,3579082731499056414794),(653,1117015867454570648),(654,14698274955),(659,1139543761330290893),(663,1441218405574606903),(664,56523997470041351514079371),(665,126035128903319903525101618),(666,120960977551507),(670,9150404801458388541468),(685,2515266406971510306941989988876316),(692,9335169527061702992077),(696,8412728729037172129949),(700,1035927981598785695),(701,9335079443521531822237),(703,1089994819580379341),(708,15436283928),(710,15436611648),(711,194620672491619),(712,1099011912359174291),(713,73450582456313818746601626),(714,1982691),(717,277331515939561726010775109666),(719,134706416558269),(727,14698143883),(733,1540342129074257942),(736,127005405601927),(737,13282160193960348811304),(740,15503638614),(742,136905372328105),(744,103670001262959567227592760),(745,1085473625552052390),(746,136354877866091),(747,1117020816129196200),(748,12618090910408166268950),(750,9298276038363789754568),(755,14315123814493300736017),(761,851282595967000742),(762,8929305125891811532982),(763,131957301805228),(764,138554371711148),(771,1751961834812653614),(774,4612231017211802386520),(775,544997683224911928),(776,12802558334100885135386),(787,990912328974688403),(789,10603585566),(791,15906611389),(800,819754099772031030),(801,11678236702),(803,126453636219014),(806,1139547609620979900),(809,846779546028187787),(810,1135043461982863577),(811,4611951758295274070038),(812,1117027414004367540),(813,1135041812513849524),(814,1621353595046060072),(833,41210611658976957585359223545498353693),(844,2398346976348290105366),(847,11678122000),(848,8892393559568301957175),(849,2398328957551734112270),(854,14351864145614343323654),(855,14698004619),(856,16644423800),(857,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,3514655),(864,3547451),(865,37783396492986989851140125),(869,3318037),(870,3350805),(871,139102986346675),(873,3449113),(874,3514649),(875,3547417),(876,16643981415),(877,3416349),(879,3514653),(880,4612208495362153349176),(884,9150593972441799458873),(885,3547423),(886,14499591230488700059682),(887,96218677297287),(888,96218677321867),(889,14499591248083033849922),(890,3187043),(891,11585253399457786454071),(892,3186983),(895,3187015),(896,16913318012),(897,15436529718),(898,626471413061289044948746207389),(899,1121531013564825817),(900,3186995),(902,16107405340),(903,11843201539279130345503),(905,2066283061724846407694),(907,3547447),(909,2434136759790973803798492227059736),(911,3350841),(912,3383611),(913,3416379),(917,1134992875118633051),(918,711649014735487006),(923,3547457),(924,1400971),(925,136905372786861),(926,1089991520709730443),(927,37783396492986988307603485),(928,16644882552),(929,14942313105852063088706),(930,123314123386405015691821122),(931,1035908187906162790),(935,3187019),(936,68915745429563624255717533),(938,3187027),(939,1080944184179867760),(941,3383639),(943,34760196396652087829258262),(944,3514711),(946,2398342468350616248334),(947,15436316700),(948,136905372786864),(949,1292583126337929242),(950,1855518784564428829),(951,3514715),(953,8080642281020952273055),(954,1116972981198831736),(958,3514721),(959,80273610948714),(961,1884387),(963,1035927981732978822),(964,12618090910408166268998),(966,9150566911255912357917),(968,136355079839911),(969,9334921798841869369497),(970,1860050425496748082),(971,3416435),(972,3449203),(976,188022327369750),(977,963880283702419595),(981,96768164479022),(984,9335169527061703041229),(985,846816880043695580120248672326),(987,3416445),(988,8043618172539943247899),(992,3383667),(996,4612208489316382900253),(997,7158129427602614665262),(1001,12765561280206010277917),(1002,614082942625356764696279244815),(1012,15436824666),(1020,127007150366862),(1031,8929066404873044705419),(1032,1008906379672862737),(1037,1441187618846343197),(1038,15638151369),(1041,810742502202245148),(1049,132505983885488),(1050,37783396492987538466078749),(1060,3394610782210705539094),(1067,9150449853955188408377),(1068,95667310641286),(1070,819735405792378934),(1074,864771402066083904),(1075,34760011924705551143452694),(1076,981871590654828571),(1077,8486497689285172986050),(1079,96768433111086),(1080,1008886590141939808),(1082,14832738502),(1084,842270998531358858),(1086,1094495670428213395),(1088,238048629981232),(1090,4464634531228745654297),(1091,1135006073687965820),(1093,4612122915974116999197),(1094,4612122915974116933661),(1096,3039519),(1097,1425515),(1099,14631510217),(1100,15436636306),(1102,14020088505352482938909),(1103,6457112614357087371398),(1104,3209985700644520189978),(1105,4464359791307088150553),(1106,9298280541962209165506),(1112,132506654736551),(1125,8855419042361449373723),(1126,8855279415932480438384),(1138,132506654679086),(1142,15201202550773159305241),(1150,15201202550773226414105),(1151,9335079445721964413122),(1154,126458200129675),(1160,1080980472493310064),(1166,9335169527061702738093),(1168,1085494515534741673),(1169,16107913306),(1170,15436873824),(1176,12654984380961251581974),(1184,1135030266030686301),(1185,1008905284121591904),(1197,11437499272096353927190),(1202,76171477310752275358351477),(1205,864770300876505137),(1207,1121499673859096746),(1218,16108011694),(1219,3383583),(1220,2629919),(1221,284752808613717738307371589654),(1223,9150621011629736509529),(1224,157784281153584),(1225,9150666047626010296409),(1226,1288079525166702614),(1227,873804443132747949),(1228,3449209),(1229,3088705),(1230,284752808613717738307371589657),(1231,36574249186331140179812377),(1232,8264979067335235330075),(1233,188568324718606),(1234,29319808829440772280672285),(1236,1654799),(1237,16912449649),(1238,36574286205931623916429337),(1239,15503909066),(1240,16107430031),(1241,710635919714376543991970873366),(1242,13557260427),(1243,1117026312949031059),(1244,8855419025868775497821),(1245,10551947485560669921311),(1246,8855301932278463569979),(1247,1163335),(1248,581647),(1250,131956831289451),(1251,16108011627),(1252,1288079525166702606),(1253,8965991420966902775942),(1254,684613670927802423),(1255,11437526296992653131814),(1256,16108011632),(1257,15436791894),(1258,1288059732078305294),(1260,2629947),(1261,1445688469694595114),(1262,1035945575462789254),(1263,8154325639884241059904),(1264,2398346971950243561486),(1265,3394610782212584628246),(1266,139102919434394),(1267,37783396492990289057349692),(1268,1139513522008596634),(1269,963850593868234838),(1271,842268248410013742),(1272,4543735167950094162212434165039134),(1273,19647110851797799667941390),(1274,72846267115957694104092848),(1275,130872714015405558066536474),(1276,3383607),(1277,3383643),(1278,1094478076094660755),(1279,8043618185727237677083),(1280,2580767),(1281,36574286156372784414244886),(1282,4464634531777360658488),(1283,626470808782689045786756792494),(1286,2066283055127776673814),(1288,3449175),(1289,11437233557518913028111),(1291,3088727),(1292,2547999),(1295,9335079443522806939842),(1296,9150593984536427307062),(1297,2892119),(1299,96768768688287),(1300,14315123807345938333762),(1301,15237960912789815353375),(1303,1085494518286459016),(1304,990912325216264334),(1305,869297544769192109),(1306,1139516821147631770),(1307,3579082729848245289008),(1309,2398346975798534291481),(1310,788217356300238987),(1311,842269348257251467),(1312,96217939001494),(1313,1085473625686343855),(1314,3416411),(1315,1026942225639555214),(1316,15503909006),(1317,37783396492985339442855992),(1318,12765664863547799822362),(1319,11437733493362508881970),(1320,139104395829424),(1321,103366643605651),(1322,14020966716625669070901),(1323,10604126238),(1324,16107421726),(1325,1040432130981970062),(1327,1134992872366907451),(1328,8486340029205837258813),(1330,12483674170),(1332,1134992875118403645),(1333,11584825526706189361181),(1334,130305886830734),(1335,2398328957551734079502),(1336,8265123215508995563547),(1337,58639839069350577686372486),(1339,1966183),(1340,11585118260681968443421),(1341,8486340030308973068315),(1342,34760196392146838866862102),(1343,132505715417264),(1344,1966254),(1345,73449401725068867697614982),(1346,15033172015),(1347,15033811040),(1348,131954281111616),(1350,15503581319),(1351,16174678121),(1352,1116994424628682904),(1353,1441187618644942865),(1356,132503567728809),(1357,14429569159),(1358,195),(1359,8855301915236033339451),(1360,4612208486566060326968),(1361,68916852360296740290715791),(1362,72846045561347634380341390),(1363,12886327360),(1364,15033311328),(1365,138554371571884),(1367,1288108114348269599),(1368,3210102802481504575502),(1369,102816753819802),(1370,16617236399591422518548664261655207942),(1371,1139534413333717165),(1372,1585333595798208599),(1373,104576695600647841765384221),(1374,8892357563211104788655),(1375,13872496542212319518776),(1376,13872496542762679066649),(1377,9298275992726473170974),(1378,16175169585),(1379,3579078226246335963158),(1380,126458401571018),(1381,136354944974934),(1382,8053899350),(1383,9298276038363789721742),(1384,1116998267818156087),(1385,136905372336297),(1386,10200932376),(1387,846816881224440323224990384150),(1388,132506721984687),(1389,11208343687),(1390,13651153631026661179442),(1391,4464580488031405129753),(1393,96218677100679),(1394,837765749099577482),(1396,1116976274834137143),(1397,2398346977998698528794),(1399,138554640236747),(1400,990912328639144095),(1401,14020088512500852293692),(1402,13557424287),(1403,96768432914478),(1404,9150593954294085918775),(1405,97318255845422),(1406,96216797241383),(1409,8855446079355061403737),(1410,37783175050993312446734358),(1412,14430060745),(1413,2398342472748662759446),(1415,2398346976349900914710),(1416,68916704763853643288092819),(1417,139100838338653),(1418,990912328639144083),(1419,139104060407989),(1420,103915594293390),(1421,96218677321870),(1422,921139219441970303187357958226),(1423,837765749099683982),(1424,11585073225236054728730),(1425,1085494518420791472),(1426,1103514963975757970),(1427,16107651130),(1428,15503794318),(1429,16175136817),(1431,8486322025807343861928),(1432,13651113095330942828587),(1433,1693488162481840216),(1434,1026919682631098536),(1435,8523422703179605229710),(1436,1139544860908855483),(1437,1085497264045154350),(1438,8855202854738076377137),(1440,626470506071704371203474423965),(1441,10671538315),(1442,127008023068814),(1443,8412728729038447247554),(1444,7084252354570109820987),(1445,9297870667657008095262),(1446,9597673518),(1448,8412728726839155589314),(1449,9187505493132019597506),(1450,128106662256808),(1451,8412728728488423030978),(1452,13872496542762007986201),(1453,15839576240),(1456,916113412467674390415538610231),(1457,1562782060006227994),(1458,12618469225971206258775),(1459,29319808829428677921341469),(1460,12987070844371909402653),(1463,120410617782426),(1464,1288077324264357913),(1465,3394610777814538117142),(1466,37781330205426611837419534),(1467,1292566082363932698),(1468,139104597278893),(1469,1441220604597829661),(1470,986391685037965471),(1471,16174096433),(1472,13873036977466138624049),(1473,113650834045416353091297305),(1474,138554640236765),(1475,134702725243050),(1476,1288061931101593622),(1477,7932924206644854997131),(1478,12765709902292852490266),(1479,10551947470167238500377),(1480,1269899),(1481,3579082731499056414746),(1482,14631403718),(1483,10551947467966604615705),(1484,1396214294534086678),(1486,2066283061724846440470),(1487,3247018815222519611406),(1488,3247018808627060531226),(1490,13557293195),(1492,16107700288),(1493,102816485294234),(1494,127008022847647),(1495,138554640236748),(1496,15101296729),(1497,8486511163792654278743),(1498,1049465169229701254),(1499,1288077325875011610),(1500,130307229155533),(1501,2515308503280075497729613917339700),(1502,10588976081698453446681),(1504,74961702814812763639717946),(1505,8412584596256037658792),(1507,34759975017706601956188174),(1509,1040428282691272873),(1510,11843895192582221398072),(1511,73450656103665879947215002),(1512,11437373169657520209951),(1513,207262304403512),(1514,37783174906860530037088278),(1515,87421510336535),(1516,869297544366366874),(1517,1049444828667314345),(1518,13288857646),(1519,13651153631026661310546),(1520,16107618358),(1522,1040428282691068039),(1524,16107044911),(1525,58639802126322834567553158),(1526,792356585627828945952193339446),(1528,596745436506224711679658492057),(1530,1139531116342124698),(1531,8892393559566422908984),(1533,981886983818403975),(1534,12618009843414642122777),(1535,9150404794861318774800),(1538,103366643761299),(1540,96768768565387),(1541,299616249518986732073845473305),(1542,119861197504713),(1543,7158178969948368552070),(1544,9335169527061367455956),(1545,34758794281953104282992662),(1546,1139544860908806301),(1547,12618009843415447429145),(1548,7158129430352400441490),(1550,127005338452103),(1551,56523849896099208473297038),(1552,7626953570371634206016490371997718),(1553,10589516532345838510105),(1554,1558357077675171922),(1555,1139543212715376813),(1556,96721223748140282277273656),(1558,111838699131638170830815282),(1559,132506990485703),(1561,14905428604010761609222),(1563,708174245141695362744783208470),(1564,132506654728361),(1565,8929066404872709161106),(1566,72846488039973085749190712),(1567,1441220604597854264),(1568,1288079523287638030),(1569,127007083323551),(1570,116011027513491),(1571,138554640228553),(1572,9335142475223409205418),(1573,8412710713539151020189),(1574,69521278372123853106266246),(1575,1139544862318362829),(1576,76473081513328474905436314),(1577,1441220604597854256),(1578,1139544860908806325),(1579,1139547609687875765),(1580,8929070911221921120426),(1581,1139547611030061237),(1582,76472970819353233967382722),(1583,12214657078),(1584,3579078226249758760989),(1588,1085473625619234989),(1590,96768767647783),(1591,96768433053742),(1593,1049465718582927530),(1594,6530440166308080459798),(1595,14698463371),(1597,6936818032266620067982),(1598,103375185313602399407587400),(1599,130304208887976),(1600,15503802569),(1601,1094477525197996179),(1602,132504104607790),(1603,27808651491856696255627278),(1604,1288077325875011598),(1605,1292580927314640918),(1608,986375739837407374),(1609,111063963394187),(1610,981904030141407378),(1611,8486322025257252274310),(1612,8597218666330316988586),(1613,139104932995288),(1614,8855419025868774957083),(1615,12214255663),(1616,132506990272685),(1618,873796744135131270),(1619,69520097636387947350704262),(1620,10552375365460568563734),(1621,4464634536726975143992),(1622,1121528813870129327),(1623,7158124910807975280774),(1624,13087662239),(1625,118209245339783),(1627,64986588919345491624583307),(1628,118209715232907),(1630,123314123386407213708361757),(1631,111829918476942290041921591),(1632,11437499272096421175334),(1634,129757943210096),(1637,11806479192865622056977),(1639,963870386017198219),(1641,87421510402193),(1642,138554639982734),(1643,15503450247),(1645,76472970792329436978536602),(1646,1049465171377447046),(1647,1035947225669755014),(1648,86742604520875811462660118),(1649,96218407903247),(1650,136905372827849),(1651,12617969311018801094687),(1652,8855274911783164182555),(1653,1585335794821431325),(1655,3209985700644520189966),(1656,86746183418917939254255642),(1657,8412584591307564245134),(1658,37783396492990286909382681),(1659,8412526042313250930856),(1661,34760196392146838867107869),(1662,7158183480145401471146),(1663,7158183480145401471149),(1664,66195846802871445708161179),(1665,864790096045736000),(1666,58035339234529919429312576),(1667,842260551761551502),(1669,4464634536726975152184),(1670,986399381686542483),(1671,8264843959346414444571),(1674,139104395583661),(1676,8265123232005697019962),(1677,76473524082046261934661766),(1678,9150666030035837517881),(1679,131948509667345),(1680,986391685037899935),(1681,1139513522210095274),(1682,564558995484809328130700501135),(1683,8892141388779454971934),(1684,963857191877664907),(1685,36573585126071831024336951),(1686,102266997956777),(1687,1139516821147680944),(1688,206716307021912),(1689,11806479223652350386231),(1690,16711401502),(1691,37781330205429360616488985),(1692,15436333086),(1694,132506721837225),(1695,990912328639144093),(1696,1139544311152943261),(1698,9150548933144977547322),(1699,9150404799260976144438),(1701,132503836164269),(1702,1135009371148263485),(1703,1117015867252736089),(1704,7158142941151282643090),(1705,14429839495),(1706,1008889886528970839),(1708,1139516820946280621),(1709,96768768655499),(1710,7121294485151041167390),(1711,128104850071694),(1712,119860458799242),(1713,119860257472650),(1714,131951059877985),(1716,76473598022154291630325941),(1717,120410617364573),(1719,128106460790951),(1720,8892199942172486000808),(1721,13557293102),(1723,5239285192883954139162),(1725,824254949747802259),(1726,16175112368),(1727,1085469776590266534),(1728,69521278372137046104948870),(1730,12483657899),(1731,1012672734756945604285275889698),(1732,9150427321111833264248),(1735,58639654547857848767987850),(1736,96217066496030),(1737,11745288327),(1738,9335038892431912616083),(1740,1116991675178483832),(1745,139104395591853),(1746,1117020812505112735),(1747,68915893012529460567990440),(1749,95667175546895),(1751,131956832157786),(1752,8412557571359201657000),(1753,1026919682631073959),(1754,9298249016208954138736),(1756,1121502422705234089),(1757,65893947393870761792094364),(1759,11745443975),(1760,123615100178952994481725446),(1761,990912328102273181),(1764,309521584070549423609117614102),(1769,127005338361991),(1770,132506654736553),(1771,132506654875817),(1772,1040437628540108969),(1773,75264561540101164989128888),(1775,11437499272096421175318),(1776,1139513522210095258),(1777,98967590600810),(1778,846779546028318867),(1779,26296534905579585715617823),(1780,1884207),(1781,1884334),(1783,15436562490),(1784,126458870456416),(1785,963853886832238615),(1787,1035926881885814886),(1788,6862981525173181931655),(1790,34759827313132582266462237),(1791,981871590655615111),(1792,34759827313132582266462234),(1793,1400667868462891030),(1796,16643981359),(1797,11437373169657520111647),(1799,1441187618913443865),(1800,10847144907794660253719),(1801,131956428595296),(1802,16107962464),(1804,710595718614070529746301829142),(1805,2398328957001978265617),(1806,1139544860841705629),(1807,1103507265045233832),(1811,12765664862997775466522),(1812,122408351372412926619615298),(1813,123315045737123898500644930),(1814,846779546430816403),(1815,123617129618052973334986786),(1818,113643491624268673533354039),(1819,14352026281799475060742),(1821,96768768688267),(1822,837765749099544711),(1825,74960116241692341310070841),(1826,8855401009271242760281),(1827,1080962878159519856),(1828,1135026959979126877),(1830,139104395698349),(1832,1026919682966642856),(1833,15100256345),(1834,132503030800430),(1835,819751350858735758),(1836,1288061931101593614),(1839,9334921798841265389721),(1840,1139544862251032757),(1843,36573585121568230725640221),(1845,1139543211708489904),(1846,27506272499037494252396573),(1847,93469629595694),(1848,13872964974300141355064),(1849,72846193301954303540723881),(1850,1966127),(1851,1085473625686343726),(1852,12765583798204147130397),(1853,139104395731117),(1854,9150566947541339070491),(1857,1288055334031769617),(1860,1499183),(1861,1116977929538027640),(1862,1540309143792574486),(1864,34759975017706603835285526),(1866,132504910127280),(1867,86446239720610822038478870),(1868,16643981425),(1869,127008291610763),(1870,16644964472),(1871,106113140604944),(1873,1008923974476578905),(1876,131956832206944),(1878,986394433817034909),(1880,9150454359204419666040),(1882,188030850195478),(1883,963853891262038105),(1884,8486484144393913065499),(1885,106114751733806),(1886,1966263),(1887,136354877866097),(1888,136355549855864),(1889,7158178974346951868550),(1890,1035927981263011974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda010c0e301a9 0x169470f404b8cce 0x15cc2f786aa80d3 0x3562b08538810b) (w 0x6520d5c9b30319 0x141a0f6c5d70882 0xb641bd41fb8ac2 0x197c01b4213873a)) (q (w 0x860108df2845f 0xf4a118c48b1cd9 0x11ac23942359532 0x64a135caab04c3) (w 0x12c2458e270896 0x3cc5db86e5148a 0x19b4337892f1186 0x214c49f86d912da))) (q (q (w 0x64e096815d02ce 0x1dd213acc1d1d15 0x3622163cb911b7e 0x6344298d9115c6) (w 0x214a164c12d0326 0xb2e03b80990322 0x1cbc4c382c90721 0xa7c6cc83e1061a)) (q (w 0x23dc1c982991632 0xb4c1c842c99d62 0xa7c14a81f9065e 0x1b9c0c989e10d7a) (w 0x25c165877510a6 0xb2403b80910132 0x3ac447b83931186 0xa7c0eb89748593)))) (q (q (q (w 0x1dc04c885313c2 0xb3e52d874083af 0x3ac447b82c903ae 0xbbc1c341d78726) (w 0x24404b87750326 0xe32164c1d7059e 0xa4423c41d783ae 0xfc48c81931832)) (q (w 0xa4413a8c9703ae 0x75c0c98c190592 0xd5c14e403f9232 0x75c0c9803f0dde) (w 0x27841c98c04807f 0x349447b829f00ee 0x1dd44b18193052a 0x26442986f1012e))) (q (q (w 0xaf476041d79636 0x3cc5654275852a 0x75c13a866f1186 0x75e58d809910a6) (w 0x75e0eb820b0e81 0x19b401f80f3125d 0x29041398853165e 0xbbc6528d991186)) (q (w 0x64c60283911756 0x75c48c8009001e 0x38ec04b81e6807f 0xe346cc82731632) (w 0xfc0eb89191756 0x64c01f82c68327 0x64e6418036807f 0x75e4ba86670ba9))))) (q (q (q (q (w 0xce41af83591669 0x394461880905de 0x9d606f896301e6 0x9d4497866d0ba9) (w 0x93404c885312ea 0x25c3ba803f0526 0x30e44bd42758122 0xa4630085fb12da)) (q (w 0x2aaa14acb5508e5 0x11ac5ca85130a1e 0x187c30e829508e2 0x2aaa163c91912c6) (w 0x18742358b951b2a 0x1602164c2e908e2 0x37843a8849d1066 0x59c686853f0a6a))) (q (q (w 0x122c2dd42cf85d2 0xb66336892f127e 0xb2401b82c7059e 0x18044b685fb12f6) (w 0x258c4ba8291166a 0x24404b877503ae 0x284401f824d051e 0xb1e13a82cb0dce)) (q (w 0x20b447b826916f5 0x3ac405f89830672 0x14fc6f08ab30ea2 0xba44b181671a1a) (w 0x284439782c705b2 0xdc16586e7130e 0x25b42fd897b0592 0x9d41488b350c02)))) (q (q (q (w 0x1dd40eb896312ea 0xa3c1498091012e 0x10a0ebc03f049a 0x173404d42758ae6) (w 0xa462fd8756851f 0xb1e0a3839b06f5 0x88c16e833d03a5 0x88e335803683a7)) (q (w 0xda164c2eb006d 0x18cc01b42cb8c96 0xb663118658859f 0xda175c6230cb5) (w 0x188c2ca43159396 0xbde31182f68673 0xda1abc645006d 0x188c25443598936))) (q (q (w 0xd9e250803686bf 0xbd21b7c6230ce5 0xbc401b42f58c46 0xdde3118b2485e3) (w 0xda1cec6231821 0x188c40743cb90fa 0x1026311859e87a7 0xda1a5c34b006d)) (q (w 0x164401b442593fa 0x1116311891c887f 0x2592232c6231b69 0x188c6ed448d8c46) (w 0xab631182ac892b 0x15a224dc6230afd 0x188c22144a18c46 0x12a6311873c8887)))))) (q (q (q (q (q (w 0xda256ca83006d 0x188c3d844af979e 0x94e3118252897f 0xda261c62318b1) (w 0x26dc01b41df83be 0x142e31185f4899f 0x149a28fc6230ca9 0x188c61d45278c46)) (q (w 0x153e2c980368a6b 0xda2acc6231891 0x3b401b455f9a36 0x15a66a0803681db) (w 0x60201bc2a9006d 0x188c50341818c46 0x15be5ff87d08553 0x43a2b9c9bd11b1))) (q (q (w 0x1e344a6410f8126 0x1094607838c8afb 0x32cc0b0823c884b 0x32cc11e457f82ba) (w 0x164e1a288348b23 0x29022caca8f0cf5 0x16462bf85910216 0x2e2c51f808d0a61)) (q (w 0x28f2046c57f0b22 0x27dc3c0414d829a 0x14c651b8587053e 0x1cbc2bfc9f91bbd) (w 0x1a9c2f78d688b23 0x24fa0fac1f50d52 0x61a2cfc93309d6 0x288c3c445a581b2)))) (q (q (q (w 0x16a62a484eb1572 0x2ef22d6c1c10041 0x9a22dccb710916 0x1aaa2e6c1af0352) (w 0x5c425645d58e0e 0x372470d809b0ca6 0x22bc606802905b6 0x5c641b88b30fde)) (q (w 0x1cbc03b89fb041d 0x5c44548bed06c6 0x22cc0d18185106e 0x15c42ba8563118a) (w 0x22bc45c85410aee 0x22ac46181b90f9a 0xbb42c5417184d2 0x83c0dd8170841f))) (q (q (w 0x22ec2fe88be82e3 0x6d43308170841f 0x29b455541718e06 0xa6c30f861d1ade) (w 0x1a8447843638116 0xadc04d860312ea 0xd5c31a861d058a 0x32ac1a28aa686af)) (q (w 0x1a9431a86b1150e 0x17c416282b704e6 0xa430e85610a82 0x309c15a85f10642) (w 0x2262162c22f0be2 0x287a2b8c0170cc2 0x17c40f9857119ca 0x18643468c9a8ae3))))) (q (q (q (q (w 0x17c43548b7904e6 0x393422245718ae2 0xb1616285710aeb 0x17522b8cce50af5) (w 0x17561e88c9b0be2 0x175439d83e70ae1 0x11120f9c5f103e6 0x37aa0f9c1f307a2)) (q (w 0x7cc02543d19a2a 0x328404d41f387a2 0x206c1cc804e87a3 0x209c47888d7027a) (w 0x93459743e79272 0xc4c04d457183d6 0x235448483c11bd2 0xadc2b88dee8bab))) (q (q (w 0xc842ea86050136 0x17c430283d08bab 0x1cbc56283e087a3 0x23bc1cc8b210e42) (w 0x17c41e88eb9104a 0x17541628e7b03e6 0xf46687893283e7 0x19ea2eac13d127d)) (q (w 0x13dc2ba45ed97a6 0xd142f641f383e6 0x15d62ea882c89ef 0x9cc35281f306ad) (w 0x9020f9c5f11b46 0x1d3c3cf84510bbe 0xd0c06786c70d96 0xc0c0558489068a)))) (q (q (q (w 0x14a440d845f00a6 0x1cbc0be817b0fa6 0x1c8436f876f0f32 0xe641bd87270e4a) (w 0x1a6a029c2dd027a 0x1bcc37683a30bd6 0x10cc016841b0e92 0x384419440ab8442)) (q (w 0x1a2430f413d8656 0x329c5eb417d9936 0xa44258cb30132 0x90619080e701c6) (w 0x224c1208ddf045d 0x22ea120c8d512ce 0x315c12083298cca 0x27e43be85870a82))) (q (q (w 0x13941f1872f0e6a 0xaf46fb829f1936 0x724477817d056e 0xca2120c9671126) (w 0x14440e488ef0686 0xf3c75c8e268653 0x249c117844b11aa 0x2b2462b8085126e)) (q (w 0x47c5a980b90a02 0x904397894513f6 0x24244a9832907c6 0x37dc327829f1936) (w 0x23bc0be82b7057a 0x259c44985110392 0x20941e78704810b 0x101c46a893716ce))))))) (q (q (q (q (q (q (w 0x14241a989450bde 0x200428a85170a0a 0xadc6fb864f010a 0x13940be829f057a) (w 0x254c0e48c9b11de 0x259c44985111212 0x5f6546823c810b 0xbd2120c1a1109d)) (q (w 0x39140c5430d861a 0xd4e31b88848653 0x20a20b0c16107a5 0x11321abc8d918c2) (w 0x184473c43cf8126 0x236441488bf0ae6 0x1df42c3818087a7 0xa4c63d41818ec2))) (q (q (w 0x2442149c15d180a 0x103c1468d7d0bf6 0x2902146c4150826 0x378c1468391194a) (w 0x57414983bd1b66 0x8440b0889f002e 0x3622146c66f0416 0x6643b142939ba6)) (q (w 0x122c60784d91a0e 0x131c49f84190856 0xa4c0cd80df08f6 0x28c42b28b368333) (w 0x23dc0cc840f88f6 0x11ec607866112c6 0x2a942fd8e468827 0x103c06a81ef12ae)))) (q (q (q (w 0x31ec1e183bd1a0e 0x7be0ae819b017e 0x17ec6828c3911e5 0x1d8c39b852f0842) (w 0x7bc26384190112 0x66c1c983bd01be 0x341c209815d18f6 0xa7c23d8cd7181e)) (q (w 0xa3404c829d0536 0x19bc01486610076 0xd4a0f7c00d0136 0x239c3f988f90916) (w 0x2243b187370a5e 0x2d62044c4c70832 0x2bcc40584f105fa 0x1cc439987b71332))) (q (q (w 0x28c42a083df0e5e 0xe4c06f808902a2 0x341c63d819b04d2 0x5f401d809902ba) (w 0x22633781610cc2 0xa7c0cc8b471461 0x7e41dd829b154a 0x30e4621832d1b32)) (q (w 0x17ec397897b13f2 0x341c1c9826907be 0xec6588caf14e6 0x25d447b8963007e) (w 0x1984149819b01be 0x335c04c866f02c2 0x58633780290112 0x333a0bec39316f9))))) (q (q (q (q (w 0x250a0ccca3f034e 0x123444388230f92 0xecc1f5829b0416 0x198463d8d4f0726) (w 0x2640d081af1a0e 0x66466b823d02ba 0x26c0f7866f02c2 0x35345a488f882c3)) (q (w 0x66e2a68a4c8333 0x168466285fb12ad 0x158c69f428d8b46 0xa760b780048527) (w 0x103e1a284eb0c1d 0x104e11184a906bd 0x105626a8a170d01 0x1daa20dc66f1a71))) (q (q (w 0x1f3c74b842b828e 0x10ac4ca44338fae 0x113647388c70857 0x37aa082c1050c8d) (w 0x44c01c845182de 0x2fc08284df017e 0x10343d141058cde 0x41405f84df0946)) (q (w 0x207c123820688bf 0x14ac4738939119e 0x1ee43728723148a 0xa842264207859a) (w 0x61c0d883930866 0x1ac22f809b040e 0x121406f844b00c2 0x12f420d8d290032)))) (q (q (q (w 0x41420984a30982 0x2992103c0bf09be 0xdc4bb42479926 0x23c41508ccb0726) (w 0x1cbc649809b1126 0x6474b869f130e 0x20c1238c930136 0x23c467888d68107)) (q (w 0x20c16687b91126 0x104c1038c930136 0x6406f84a306be 0x2fc20d84df020a) (w 0x268a041c10518ee 0x121423b84d900ee 0x104c1ed84550832 0x137405f841b01be))) (q (q (w 0xd7c11141058106 0x91e64a858a840f 0x128c206866f13b9 0x137405f803d020a) (w 0x137410341058106 0x2162150c0bf0106 0x145cf807714b6 0x7940ed87750666)) (q (w 0x21c40f481e713d6 0xb3624283fd0cca 0x107c5a381270b15 0xa841668647051a) (w 0x137401e8113020a 0xff406f841b0106 0xd408d4083817e 0x1f72041c083017e)))))) (q (q (q (q (q (w 0x231a082c84d1d06 0x22a2089c1991a9a 0x20a08dc8b30856 0x8f4106408389be) (w 0x43605f8083021a 0x44405f85af040d 0x45a086c083021a 0x19b46f54111806a)) (q (w 0x20c26e84c7024f 0x44608680bf0222 0x66620884530945 0x115c036808f1d89) (w 0xd7c08680ff0096 0x20c08881030332 0x8f442c4103817e 0x44407f810308aa))) (q (q (w 0x1dfa081c083017e 0x20c57a8893174a 0x11cc01e80bf0206 0x1a2c30c40838206) (w 0x43614684168207 0x13f2088c28d11fd 0xa345514199851a 0x8361468b10840f)) (q (w 0x2d4a150c28d16a1 0xa3428942cd851a 0x5614680148667 0x2a008c28d0021) (w 0xa34625400b851a 0xff6146850486bf 0x291a206c28d0af5 0xa3408c4413851a)))) (q (q (q (w 0x105e1468c508233 0x33ca20dc28d19ed 0xa346d84433851a 0x117e1468da6889b) (w 0x402246c28d1669 0xa3427c4101851a 0x12a61468cda8947 0x2d1a257c28d095d)) (q (w 0xa340fb44bd851a 0xda6146836883ef 0x3942260c28d09f5 0xa3473944dd851a) (w 0x13e61468db289bf 0x112227dc28d18b9 0xa341334449851a 0x13f61468b4084cf))) (q (q (w 0x2af212cc28d04b1 0xa345e14505851a 0x9d614682748a27 0x2d5a021c28d0085) (w 0xb04543428d851a 0x38607380e08a2f 0x14a630087691289 0x159600c89471522)) (q (w 0x302451e8cb7022d 0xa6c12b8df9001e 0x159408bc099144e 0x145c5438019034e) (w 0x145c5138a868acb 0x2b4c3b482188af7 0x12c4a245a18032 0x1c8c1bc860105ba))))) (q (q (q (q (w 0x168457c832d0e22 0x356c0328bd703f2 0x8fc12b80071812 0x6445a89470af6) (w 0xfbc1c988d1150e 0xfbc17d85170aca 0xbee28b8a870aca 0x6404c825d1c29)) (q (w 0xb0429489468a2f 0x2d1435f83648a53 0xdf4032806d0e4e 0x4cc639823f04ae) (w 0x250c46883c51042 0x22d430f8dd70a26 0x641608517108a 0x9ec4928a430726))) (q (q (w 0x208470e893280cb 0x7e45068133028e 0xc5c3fe80e3064e 0x2344696894306c2) (w 0xcec1608517108a 0x22d40f9806507d2 0x19b400943178032 0x2f946074013862e)) (q (w 0x2acc7568167038e 0x33f44a18bf10616 0x240c1da893319fe 0x2a644a783e90a2e) (w 0xc2e03282c10026 0xa450186370569 0x7e43fe83b701c6 0x250c19385bf06c2)))) (q (q (q (w 0x145c42288b50c3e 0xcec294894d0032 0x4c54c894f07d2 0x9ec18580650582) (w 0x19654c80fa8027 0x384c4a380131be1 0x3cc5854013928e 0x48455a812284f7)) (q (w 0x3cc75a430b88c2 0xfd41fb8bde862f 0xede13e889286cb 0x16521e2c66d0019) (w 0x117c52187a50676 0xd9444787c10582 0x246c6eb83b70c6e 0x224a1dbc04b078a))) (q (q (w 0xedc48b85c515b2 0x20f40d48012876f 0x3ad426980f309d6 0x267c3cd87f50ec2) (w 0x198416e89170c5a 0xfc4336804b11f6 0x92a1f4c3f507ee 0x23221f8c2c10132)) (q (w 0xede1db889307d2 0x1e6c41e8761062d 0x23ec34883650112 0x782044c661122e) (w 0xe20080030442 0x24042c584bf0085 0xc3408e3509ca 0x1d6c38b87a51c16)))))))) (q (q (q (q (q (q (q (w 0x20f407987a10ec6 0x22448d81f303de 0x198447d8917068a 0x23842d386090cda) (w 0x224c13e804b076e 0x2c841cc88188007 0x1fd4520812d033a 0x37c07980e7107a)) (q (w 0x1e6c36087610f42 0xfdc16e862d0f3a 0x2384464804b07ea 0xe0018893076e) (w 0x242c001866d11f5 0x10e300890a8007 0x242a001c003120e 0xe001890f0bf6))) (q (q (w 0x22b2044c2750b15 0x10c48380030cde 0x10e1cc8a6a8007 0x1bac1f18ce30321) (w 0x12f42c541e18e6e 0xc5e34e858a83df 0x89a1b2c3bb1c59 0xede340867d0c76)) (q (w 0x63217bc6cf05ed 0x198428843e996ee 0xfde4d5897c87eb 0x183433684eb0051) (w 0x2eea200c6090a22 0x134e00185450a86 0x22fc4bd8d3311b1 0x2eca289c97d11e6)))) (q (q (q (w 0x155c11445178c02 0x2c2268d228453 0x158455c89488a53 0x19b428845658a82) (w 0x1656330897a8af7 0x159458b85270bed 0xae415987771c8e 0x3cc5db81ab130e)) (q (w 0x19844bd866d1256 0xace09688d9109e 0x1afc5db866d1255 0xacc4be8a790e4e) (w 0x236416e8829109e 0x4b40af816702aa 0x2edc2978acc8567 0x1c9c39086bf0e5e))) (q (q (w 0xacc47985730086 0x20a40af884f025a 0x236416e85a702aa 0x3962159c8bf02ce) (w 0x213c096827f0512 0x59c2b9882911b2 0x26c0aa815f11e6 0xa26025851084ff)) (q (w 0xace288866f0565 0xb740798ce1176d 0x6433688bf1256 0x4b4159809b04fe) (w 0x59c46c815f109e 0x342a13fc2890a22 0xace4bd89491326 0x135c34085b30155))))) (q (q (q (q (w 0x1d6c3db899901c2 0x1dec31e863f0e2e 0x32ac3c087770ef2 0x256443d83491572) (w 0xc42780f30a82 0x34ac5fa85728157 0x1cdc45f88f30a26 0x144e4bd8ab90f02)) (q (w 0x15ca293c6571051 0x20122d1cbf51cc2 0xd6c4bd80ab0366 0x24ac2b186611292) (w 0x149e293884e8157 0x2ac33085131291 0x150446c85270ac6 0x22fc42780f30a72))) (q (q (w 0x1a62055c92b0cde 0x168c67488f31a3a 0x25f45fa8c5b1cc2 0x290442780f30156) (w 0xc3417a8be90136 0xb4c4e8866f117e 0x240078017194a 0x24ac14480c504fe)) (q (w 0x2f6c2de40ab8af6 0xae4105829b08e2 0x2f2c288430d8a22 0x391c15c830d0702) (w 0x14fc00b8a81132e 0x9fc19c80ab05d2 0x72a289c289018a 0x22c0c283d501aa)))) (q (q (q (w 0x391c52084c31636 0xd6c20e820c8987 0xd7c4a482b31a16 0x5c2c988290526) (w 0x150413f8b6f0512 0x11941a28675162a 0x25ea106c97d0512 0x1a94106829387ea)) (q (w 0x22fc58a84c30702 0x2dbc177850b05d2 0x3c652827f0512 0x2ac28988f30012) (w 0x2cba159c017018a 0x1564139820d0b2a 0xacc0f58de5049a 0x31405582ef117e))) (q (q (w 0x2a0428988f30512 0x14fc24285ba841b 0x213c079876104fe 0x19842c5835a84e7) (w 0x12142968ce709ca 0x11e21afc92b0567 0x130e4278465955e 0x119642786bf08c9)) (q (w 0x135c25e83f506b5 0x2c542328419083e 0x213c079827306be 0x9f41c8824d02c2) (w 0x24ac144827f002e 0x11961068761117e 0x434264820d10f2 0x114c13f800f002e)))))) (q (q (q (q (q (w 0x107c2614513962a 0x24ac45f86bf0a26 0x132433082d8883f 0x107a261c20d05d2) (w 0x22fc42787610566 0x22fc49582731256 0x2fc5208c4484e7 0x29042048a728567)) (q (w 0xa2400b800908ca 0x9fc13982b3162a 0x107c2618878883f 0x3c13982b3162a) (w 0x22fa139c28904fe 0x2ca44b442b39d7a 0x1274229810d0c02 0x11dc00b807712e2))) (q (q (w 0x19bc4e8441f80ee 0x28441af847288cb 0x322455886e70832 0x107c23288bf0a22) (w 0x121413f8a41109e 0x2a0424f892b017e 0x10cc1f6831e817f 0x18d41f088f307d6)) (q (w 0x178414c8629053e 0x2ff214cc379047e 0x37c2b98c37137e 0x2a7c4be435f9256) (w 0xa641af8bf50342 0x1d8439187970e5e 0x1c5438889f90d7e 0x2b9440281f9065e)))) (q (q (q (w 0x42c05a80f9017a 0x3c520809901be 0x2a0413f80bf12e2 0x2d614488d905ba) (w 0x42e28886611a39 0x1c9435e82999bbe 0x37c14488d90642 0xc84388829886bf)) (q (w 0xa6606f828911b2 0xe6c2ed8d6b0d35 0x25c45fa897d11e6 0xde414c87b711b2) (w 0xe6c14482dd06be 0x2fc5fa897d11e6 0x2f5214cc8d904fe 0xc4417a435f81c6))) (q (q (w 0xd7a055c2890156 0x31c06988050686 0x236414488f30532 0xc8405580b5109e) (w 0x9fc05f8bf512fa 0x6ec58181208533 0x377c38a857b0daa 0x32414c88d90512)) (q (w 0x31c069880501c6 0x9fc05f83210156 0x36e217ac0b5109e 0x25ec1e48e470306) (w 0x201417a833b0692 0x9fc06380d901a6 0xa6419080ab017e 0x198c4bd40ab9502))))) (q (q (q (q (w 0x6cc336811481b3 0xc8414c80ab0a22 0x15944bd40ab816a 0x25f43bb86610a72) (w 0x3cc5db8657130e 0xb74288866d1256 0x2ac674882911b2 0x9fc05f80b5109e)) (q (w 0x3ab2055c2b30512 0x159c1b282eb041a 0x2c54144827f17ea 0x1a205ac0bf0156) (w 0xce41068409061a 0x2fc29f8b150512 0x2ac00b899704fe 0x31c2bd811480d3))) (q (q (w 0x16040e081af01ba 0x2c5405a8b6f1d7a 0xe2c1d98a35017e 0x376055827f00d2) (w 0x201408a8cf501b1 0x1ef4579897a81b3 0x18044b482730cc2 0x150475e828912e2)) (q (w 0x25f41c980bf162a 0x9fc034838b146a 0x3f406c41158156 0x252406381150ee6) (w 0x25f406e855d0996 0x1a41c58a350726 0x2c5414480b51052 0x2ac13f80bf1d7a)))) (q (q (q (w 0x1cd4336827280d3 0x2ac75e83df0a22 0xe4c085806911e6 0x2ac13f8ebd0716) (w 0x19844e2406980d2 0x83417484c905b2 0x2c54144897100d2 0x1a654080bf0156)) (q (w 0x2ae5c48a010085 0x2a0205ac5911035 0x36607c80bf9482 0x1a44dc81a91291) (w 0x116206ec0d90296 0x11fc23e80530e7e 0x256415a83d30912 0x20a403488d91276))) (q (q (w 0xc479892b117e 0x261404c853080a7 0x14c0d287de81fb 0x69c479857301fa) (w 0x233446c812d023a 0x6a44a480dd0012 0x24ac06c866d0296 0x122c1e940539d7a)) (q (w 0x42e11f8b3c81fb 0x34ac4bd80fd045d 0x4b449d88f30ae6 0x22fc0348009119a) (w 0x6a44a4814b00a6 0x69c06c8ebd01ba 0x1b5c04f83e280a7 0x23cc3b183430e6e))))))) (q (q (q (q (q (q (w 0x37c45f81a10bb2 0x1a449d8a411af6 0x27e0a58053100a 0x1e5c1f183511639) (w 0x31f43b1875d0e6e 0x1bd437f879f0b1e 0xc23f85e70e86 0x151c12088f30546)) (q (w 0x181402e85450a86 0x1f7c04f809b1126 0x20140c4895910f6 0xa244958e450916) (w 0xc034893b00a6 0xd0c549409f833e 0x27c0d1894881b3 0x37c0ae8cd2813f))) (q (q (w 0x2c0c4dc875f06ae 0x122c02981ad1292 0x1a449d82891256 0x640e740dd813e) (w 0x1a44958b030316 0x42405f40fd80a6 0x4261a180b4817f 0x22fc08481af11e5)) (q (w 0x5841268c1e822b 0x290404c80bd189a 0x45446c8a8104fa 0x3c00480bf0612) (w 0x1a44958053100a 0x27c06e80fd1052 0x39c08a40bd8512 0x42c1be40bf8642)))) (q (q (q (w 0x42e39b86c107c2 0x14ac2258af51501 0x23cc2b9810b0ee2 0x236405f88bf0032) (w 0x3f405e812d119a 0x122c04f882901ba 0x1a449d80091256 0x14e1448053100a)) (q (w 0x14c4d88a490a21 0x27e1a1881a80a7 0x2f629789891911 0x2fe46c88cb1a6d) (w 0x1bf41968a770409 0x27e40c8807b0282 0x391c397821b130e 0xe4c1df8a3b1c1e))) (q (q (w 0x240a9842506ca 0x1a449d887b002e 0x20141a18e1b0136 0x6e43ef81bb11e6) (w 0x6d411188bf0042 0x260018053109e 0x5e35386351ce1 0x8bc2bb899912f6)) (q (w 0x28ec4be86e70726 0x236446580bf171e 0x88c45f83430012 0x6d40dd880511e6) (w 0x14c42780691276 0x2fe3cb8cbe8013 0x142a06ec66d13a1 0x15dc1e186a91772))))) (q (q (q (q (w 0x23644658c1281fb 0x1bac36b82248217 0x2f1c3b180790e6e 0xa4a08ac0030bb2) (w 0x6ec47983431b92 0x2475e88bf0042 0x1a449d8053109e 0x37449581b5100a)) (q (w 0x139407e897c8297 0x37449581150296 0x23cc3ef83430216 0x201401081bb0372) (w 0x2475e88bf036a 0x1a449d895910f6 0x1762004c053109e 0x291449d8a4d1ca6))) (q (q (w 0x6343738a110dca 0x213c0348009193a 0x15ec495400980a6 0x442004c00901bb) (w 0x37207ec11f0846 0x14c427800901e6 0x37614482b30013 0x161c19882ff09a5)) (q (w 0x10c44cc87770cfa 0x2e8445086e7130e 0x256468e810b976e 0x134a088c97b117e) (w 0x161c19882ff086e 0x26643bb867d0d02 0x6345ce86e7130e 0x52e00186b6822b)))) (q (q (q (w 0x156a0c1c0030d71 0xc202418b8006 0x6960018742833f 0x1bca106c0031451) (w 0xc35642418006 0x506001814084e7 0x370202ec00300b9 0xc714427f8006)) (q (w 0xa660018e2a8527 0x7f2052c0030149 0xc06641fd8006 0x75600181d4819b) (w 0x522151c0031979 0xc05741498006 0xace00184b6815f 0x1d12112c0030449))) (q (q (w 0xc2f342d98006 0x206001808085d7 0xdd2170c00305c1 0xc13742f58006) (w 0xe001830a84df 0x1ee2185c37107b5 0x8bc267430d8312 0x43e046810e8623)) (q (w 0xaa21a8c1fb09f5 0x13440c042a98772 0xd7e03186ae8303 0x1abc33780911bd5) (w 0x7ae0f582188123 0x8660798c8b176d 0xdd619a89f110a5 0xefe52c80f317c1)))))) (q (q (q (q (q (w 0x23c446b8d3312e9 0x37a21e4c977117a 0xf4e28e809b1d36 0x22f21f5c4851561) (w 0x106444986431562 0x23c03b851d08e6 0xf4c04880290d5e 0x26d422a853f090a)) (q (w 0x9cc106408f88aa 0x2461958abf05be 0x30821e9cae50135 0x276c62943ed868a) (w 0xde402d837a880b 0x13e02783e080b7 0x10ac39185e306fd 0x29241ed437b8dca))) (q (q (w 0x22842bd83da8813 0x107e46c82dd1196 0x1a6a211c07903f9 0x522131c3a304c6) (w 0x15409180a7003a 0x742a282b2884b 0x48c09085870872 0x15438a86d50efa)) (q (w 0x38c050832b173a 0x740a280028567 0x48c0c689d50b0e 0x38c36a86bf0efa) (w 0x15143128b92803b 0x9cc0cf82e5028a 0x34436386c90e12 0x10f400f80a90972)))) (q (q (q (w 0x2a617f81230242 0x151421b8091015d 0x27542c38145004a 0x1b5c4c38781031a) (w 0xcb417f80a90da2 0x1eb438a8ac10d02 0x13d407182b3003a 0x2a613986b28123)) (q (w 0x1dfa057ca9d03b5 0x7ac57240d18522 0x15b40b541db84ae 0x2bf41bf416b8a0e) (w 0xb7445141eb939e 0x2c844ec852e8523 0x273c636837e85cb 0x72a17fc7150e4e))) (q (q (w 0x51c463442b97e2 0x32c404d443391ce 0x32c1168628887b 0x8b600487568197) (w 0x26a22ac21f0e35 0xed404d42c38586 0xe0c103877e88b3 0x24e423a8d5f07de)) (q (w 0x6f421580651932 0x8dc4cb8ad9076a 0xb043368019121a 0x2921dac9770366) (w 0x25dc1da88d705ba 0x22f42c1895510ee 0x198c0d3884d0032 0xc9a1dac1b3104e))))) (q (q (q (q (w 0xed40f982c100b2 0x19b42888de90136 0x7cc72f8019117a 0x144404d82c1076a) (w 0x6445e866d1bd2 0x3b46f14059856a 0xed600c88bd03e6 0x2b1c215c1b3104d)) (q (w 0x16449480f31272 0x69c4268019117a 0x13ac117897488cb 0x16449484650913) (w 0x212409a842a88cb 0x22f4079800d1c92 0x122c0d3884d0032 0x164494893908ca))) (q (q (w 0x278c2a4842a896f 0x119424584b711ae 0x16449480f31272 0x69c4268019117a) (w 0x13ac23785f688cb 0x26c38d8d591486 0x97c143821f0d52 0xdfc19783930602)) (q (w 0xcec39186bd1642 0x2edc45086e50dce 0x4741eb895510ee 0x213402c892901e6) (w 0x22f446b82dd034e 0x10aa12fc4650032 0x69c426825f0266 0xe8422a425f91ae)))) (q (q (q (w 0x2c84109832f1572 0x261c39186bd0eee 0x2e246fe86e50dce 0x15042b688270266) (w 0xf5c4aa887704be 0x16449480f3023a 0xb7423281a7109a 0x84e00c88bd11ae)) (q (w 0xcbc55c839f08a9 0x1af43bb8b2104c6 0x1b9c4c387230f6e 0x3cc5db88a10dca) (w 0x19846f5425f85ba 0x11e420c898a850f 0x9c058439f8b0a 0x3cc4c58ce70862))) (q (q (w 0x1d844508cef00aa 0x115616e8bd10e2a 0x69c42680a50855 0x235c16e895510ee) (w 0x84c4bb8019117a 0xb6421884d6814b 0x5ea109c5530532 0x87c1aa83030602)) (q (w 0x1b6c07988a1065e 0x2edc37386bd0dca 0x5e40378e9e8603 0xb7c16b8183019e) (w 0x21dc366871f0602 0x1b9436d811d07ae 0x1be00c88bd176e 0x303a0bcc47d1d3d))))))))) (q (q (q (q (q (q (q (q (w 0xe2c1c484c502ce 0x28cc067817b0726 0x6c00082d305ae 0x1c74364806f0602) (w 0x5e40d2819f05b2 0x13a44ba84e706d6 0x209c6758b690aae 0x261c36d87770366)) (q (w 0x24344aa8bb70dca 0x22f4494811d07ae 0x11940d3884d0032 0x164052800d12ee) (w 0x382c35e86dc8037 0x1f74038820302fe 0x6f41aa86bb12ce 0xecc6f1821b0cc2))) (q (q (w 0x28cc1c580cf0726 0x255443b82d305ae 0x47400c88bd07ae 0x6cc413871f0d9a) (w 0x94197406f92ea 0x3cc4c389f91912 0xd541d7830480e3 0x3cc5e8832f043e)) (q (w 0x5fe03d8e9e819f 0x5e435e81a5019d 0x1ed40bf8c890dce 0x4bc13f806f00e2) (w 0x13ac27481b3104e 0xf5c4aa887709ce 0x213408e8019117a 0x344bb8929034e)))) (q (q (q (w 0x6c0968059014a 0x9c0c1406f8e3e 0x339c26b8055091e 0x1ddc375875b1912) (w 0x67e07985870f02 0x13ac037836b12e9 0x6445e8877033e 0x16449481a7109a)) (q (w 0x18dc655406f8036 0x24a419d836b12ea 0x164052800d12ee 0x31a45218252833f) (w 0xe4c200838d12e2 0x24a400c84eb13ce 0x294006897708ca 0x67c00d812d00b2))) (q (q (w 0xe2c1b68d70833f 0x37a416984c90136 0x33c20985810a22 0x14e45b786610e32) (w 0x5fc24282730296 0x1edc6448ce700ee 0x1de437587170eb6 0x21dc2c387810eee)) (q (w 0xf5c2c1890d12aa 0x24a408e8019117a 0x164006897708ca 0x209c0978131025a) (w 0x2940cf89750366 0x6e00d81a7109a 0x1bc00d817905b1 0x6e02c892912aa))))) (q (q (q (q (w 0x6c037c5570855 0x164052800d12ee 0x2961088e3c8037 0x2a046f48dd70769) (w 0x1bc4bb85410036 0x13ac59940cf8136 0x378c4ba8d5916f2 0x150400d80ed045e)) (q (w 0x209c5c486e71332 0x25dc00688d70366 0x16449480f300de 0x69c4268019117a) (w 0x8cc69e8d1e81db 0x3b415c81bd0fba 0x1640378977001a 0x2704644406f819e))) (q (q (w 0x1d6c3c086eb09ae 0x3cc03785870eee 0x69c4268019117a 0x6c24480591252) (w 0x25d200dc0591252 0x16675184f50cc6 0x1be00d88030b06 0x33e16082bf1ac9)) (q (w 0x265c22f836907dd 0x9c40818a4281db 0x2cbc081c25704da 0x33c2888ad301da) (w 0x23c00c890d0cc2 0x17f456c897081db 0x2754426411d92ce 0x92c6d28077025f)))) (q (q (q (w 0x16fc34087af0dd6 0x33c2fe8971023a 0x200c4ba834912ce 0x3b400c88bd0036) (w 0x77a08ec66d00de 0x1e0431a87171732 0x21320bcc5871956 0x4b40af88d70522)) (q (w 0x235a0bfc539162a 0x25dc59c87171bbe 0x305c1a986350ec6 0x200c0738349110a) (w 0x67e00c88bd0036 0x2c7c14880931099 0x209a049c12d11ae 0x25dc42681970aae))) (q (q (w 0x24c006816502b6 0x5fc096877f0422 0x160c0cf84850a72 0x24a40738349011e) (w 0x25d40258339023a 0x6c401806f01da 0x1dda049c019117a 0x15042c38cab05fa)) (q (w 0xd24037804b0126 0x24a407380ed12ea 0x22f400d8803023a 0x10d46c2406f8032) (w 0x5fe30f80939932 0x265c3bf847501f5 0xdbc0bf800d0622 0x259c06785fd12e2)))))) (q (q (q (q (q (w 0x23c486811d00de 0x8ba037c01901da 0x24e40e48e490ebe 0x6c40180e700de) (w 0xfd44ba8019117a 0x38da076c92912ea 0x7c115826f0b56 0x38455c86810872)) (q (w 0x1c5c3bb87a50246 0x1cc3b1875b0dae 0x42a070c34901ce 0x24438a8ddf028e) (w 0x131c42689a5003a 0x3b41a480e10832 0x24e413e895510ee 0x200c49480e700de))) (q (q (w 0x7600c88bd0036 0x290c2d3823903d9 0x181c16081c90c3e 0x1f7424082eb12e2) (w 0x39242a183cd036e 0x1bc49c827d12aa 0x1dc04c812e81c3 0x6c4018019117a)) (q (w 0x33c74a851081db 0x11e423b842708ae 0x161c3c086eb01da 0x1bc00c8cb901c2) (w 0x2ed456c40e1803a 0x2d1406785110536 0x23446b83e50896 0x2e5c076884d021e)))) (q (q (q (w 0x1e043bb86eb13f6 0x38441385490b0e 0x6c4018019117a 0x16400e806f1272) (w 0x7600d88030b06 0xb7408a4059850e 0x38c04882b3028e 0x255443b81a1109a)) (q (w 0x13d400c88bd0692 0x6c401805912ea 0x1a4c0c5406f904e 0x161c25a843708c2) (w 0x26643bb8ac10d02 0x754373898707d2 0xd245ce8a0d031a 0x412067c0e309ea))) (q (q (w 0x7c00140e1836e 0x1ddc091832d0b0e 0x1b9c4c386d30d7a 0x50c07084f50692) (w 0x26c4aa8877019e 0x209c02c8975003a 0x22f442680e300de 0xe00d88030032)) (q (w 0x1b5435f80a70291 0x28438a805500fe 0x3ab416988a30656 0x2134071800311ae) (w 0xd2400e809b10ee 0x25d427a8019117a 0x209c00d880300b2 0x37a2001c06f1272))))) (q (q (q (q (w 0x684001401f8096 0x377c0254003904e 0x1fe336892880df 0x49a050c66d1bd1) (w 0x200c0738929003a 0x29e00c88bd0036 0x7e00e801f0135 0x37a43bb82fd00fd)) (q (w 0x7404d85871a16 0x25d405384f50692 0x22f400d880300b2 0x2c8203fc01f0032) (w 0x1c8c090817502ee 0x377c38a87110daa 0xbdc1548a80819f 0x33c46b800d0c4e))) (q (q (w 0x15242ab893912ee 0x29c00f807f0a82 0x25d41a484f50006 0x6c401801d00b2) (w 0x14ba001c019117a 0x25da00dc6a70726 0x7631a8637182a 0xec4158847f0525)) (q (w 0xb5c141821d03c6 0x1084195832d04ca 0x19f43d787370e2e 0x21dc46b801d140a) (w 0x19d42a0832112aa 0x209c00188f10c1e 0x1e945c08420803b 0x377c4fc801f8e5e)))) (q (q (q (w 0x183c4b886750642 0x7a02cc00311e2 0x14ba00fc6750006 0x64439b884d02fa) (w 0x16fc34082810f5e 0xc478829f0c3e 0xcac169832d130e 0x1fe190801f13f2)) (q (w 0x16ac0d2878b0b85 0x266434084370442 0xcb403f83e30e66 0x155449c801f13f2) (w 0x235c00e85490aa2 0x25c4190895500b2 0x7600188f10c1e 0x86c15e865d0135))) (q (q (w 0x8842d585c280ff 0x378c62a88d71982 0x7cc3c5861f00fe 0x10dc2308977034a) (w 0x2afc31a86370b7e 0x27e44cc867d0d02 0x15044aa872f0e66 0xc478860f12e2)) (q (w 0x29e4fc801e80ff 0x18d42d88795003d 0x1acc37c86a7027a 0xb746608283043a) (w 0x25c4053895510ee 0xc8400188f10c1e 0x38c426401f85f2 0x4ac04d8da51006))))))) (q (q (q (q (q (q (w 0x187c2e384471bd2 0x11c0fa831d14fe 0x243400f88d718aa 0x23c430789710cea) (w 0x7e14f80df0006 0x2fdc555846b0a75 0x392453483c902b6 0x25c42a081f1003e)) (q (w 0x9941c9801d0c1e 0x1fc21088f10a5e 0x7e00186750642 0x32c63f82d3071d) (w 0x26c3e08bf70c0a 0x56c33e83130f4a 0x29a41e486370752 0x378c0f989771c92))) (q (q (w 0xe4c486895510ee 0x1fc210852f04ca 0x183c4b880a70cea 0x7c190800311e2) (w 0xf2427f8dc2803f 0xc4788e4914d2 0x133409540478a82 0x17bc08081990d4e)) (q (w 0x3cc4018929008e 0x26c6d2884d01c6 0x173c11d82391bd2 0x243430f8bf71baa) (w 0x108414f80df0a82 0x14bc1c986750642 0x25c400f800311e2 0x23c403f801d0c1e)))) (q (q (q (w 0x47c2c5401d8006 0xadc04d401f8b4e 0x1fe4cb809a808f 0x2a1a053c24d0135) (w 0x22445b040cb8026 0x176449f40cf9376 0x3b61cd8a4a81c3 0x40647384330b71)) (q (w 0x166408d885f0121 0x16e420a8523028e 0x416245875f14fa 0x1c540c0846108a9) (w 0x24d445988cf1bbe 0x1762082c10510da 0x1094644410b9262 0x2664698410f976e))) (q (q (w 0x26540a386e7022a 0x46e614809a822b 0x20ea088c11114b1 0x21a42dc41018202) (w 0x5c445988371152 0x1352080c1010032 0x266435e8a1107da 0x233c58288de823b)) (q (w 0x2dc40a282248243 0x1cdc37586d70686 0x22a4463885f11a6 0x3942ec8e910ec6) (w 0x1afc39782248247 0x1c544fc81430daa 0xd0c16e8ddf173a 0x24d447388b3119e))))) (q (q (q (q (w 0x48e072812310da 0x1bf2090c12111a1 0x24ca093c2050296 0xf640e9412f9342) (w 0x4861ae8120828b 0x2b5c508811d01c1 0x13ac74c40e19422 0x9bc424414986b6)) (q (w 0x3cc245814712c2 0x28842cf84eb09d2 0x103c49d41758616 0x5f60a9836482ef) (w 0x1d5a0bfc0f312b5 0x3afc1ad418180d2 0x183c427419789d6 0x66641d8853066a))) (q (q (w 0x3a420cfc4810101 0x3cc62f41bd81e6 0x15c20b1cd3902c6 0x5c440941d3856e) (w 0x7561cd86c305ca 0x207c49f834504f5 0x28ac3bb41f19166 0x12042b7417982f2)) (q (w 0x84613983068407 0xb9210ecd3112c1 0xe6c59042218732 0x89647b88c31306) (w 0xf6a115c39b05c9 0x2d94239424d8cda 0x10bc373844b1422 0x2a2129c48b1392)))) (q (q (q (w 0x1cbc1bf824906e6 0x1b9c4c387230d7a 0x3a44e486a30dca 0x32a2074cb9d01de) (w 0x16fc241426d836a 0xd7408e84150e66 0x9be1ed80f311ba 0x48c373826d0fe1)) (q (w 0x9bc04484e5023a 0x19b41ed848b01e6 0x231c46e88a910ae 0x3cc1bd41238cde) (w 0x230c4ba89bb05ba 0x12ca136c48b028e 0x288427582dd068a 0x94c03b8d7684df))) (q (q (w 0x51c0c4826f04a7 0x13ac0de42718916 0x9c445588e904ff 0x6f4176426d84da) (w 0xf6c136808909ca 0x48e33781230cda 0x1fc440a81b50241 0x122c4d680f3054a)) (q (w 0x237c31b866d07b6 0x48c46388dd1152 0x1dc20441218cde 0x1afc4e489bb04db) (w 0x51c46182250e4e 0xb741a288a0844b 0x51c13881d5118a 0x33c47c41d58916)))))) (q (q (q (q (q (w 0x19b41ed81d51156 0x48c3378121044a 0x48643a8b94819f 0x1ca067c0cf0095) (w 0x266c33c41238eb6 0x185c14f85bf18a6 0x19e20eac6370c3a 0x1cdc4cc8c5316fe)) (q (w 0x179434b87bf0f76 0x75631b839b03aa 0x167c71a8437076d 0x24fc1a2886d1266) (w 0x6d447687fa84e3 0x14bc1f1839704e2 0x2f444fc872f0f4a 0x169c33683db03e2))) (q (q (w 0x239c49f83450c12 0x233c33788b305ba 0xd72067c04b019e 0x33c59341f18cda) (w 0xa0e275824c84e3 0x33c45f8d1d083d 0x215c30742878cde 0x2652149c1f111ba)) (q (w 0x1e7437589c90846 0x91616e86b3048a 0xd04450826d0d45 0x13c1cb8395048a) (w 0xb740a385a7055e 0x17c10a8174848b 0x25341ed848b037a 0x292402fc8c305ba)))) (q (q (q (w 0x1a4412287e30116 0x258444188c3044a 0x17fc04d85fb0b4e 0x5d633782870526) (w 0x932101c2030dd1 0x1f343ec8215881e 0xf6c0798810849b 0x1dc4c389951492)) (q (w 0xabc1f186a30e5e 0xa4c0a38203049a 0x28842458d768407 0x51c1a28a4907b6) (w 0xf6c137860e849b 0x80c045824d1492 0x26c149814702ea 0x19bc0c482870bfe))) (q (q (w 0x24cc10a88b282eb 0x33c0ba893f1276 0x17ec12241758cde 0x230c46e888312c2) (w 0x9a40108b9c8407 0x1a4410187e3037e 0x230c112814705ba 0xd145f0420391ba)) (q (w 0x152c1f942038406 0x3ac4fd80511c4e 0x1ec03c872f0e62 0xe643b283e30d32) (w 0x5c43e68813055e 0xf6c700814710b6 0x17fc2fd82030cda 0x6fc6a34051828e))))) (q (q (q (q (w 0x10642458d770432 0x22c524847907b6 0x51c02885ff0136 0x19bc067828704e2) (w 0x146067892302ea 0x22843728677017d 0x1ee1ed81bd1376 0x12c06780511751)) (q (w 0x2fe35d82d880a3 0xbd2067c40f1551 0x1c9c35986bf03fa 0xaac1538145067a) (w 0x5d60c1829882e3 0x2312054c3a70151 0x60e27589e71a56 0x253c0dfc0f317a9))) (q (q (w 0x856079811c8407 0x204c29e81bf105d 0x277c32b8816837f 0x8662c185210ac6) (w 0x89646e8ab911a1 0x5d64aa887702e9 0x105c2e3845b0c3d 0x5545fa849d021a)) (q (w 0x91460e8774848b 0xce425082c504ae 0x9364618919011e 0x1c40a58c3302fd) (w 0x13c397814313f2 0x2fa136c2dd07c2 0x1efc34d84630bd2 0xa9c1b187e2817f)))) (q (q (q (w 0x161a12dc29f04b6 0x28443bb8213017e 0xbd437389870dd6 0x96c35d86b30562) (w 0x25d444189610c12 0xd044c1839b01e6 0x9b212dc8c3067a 0xd0412d804f027e)) (q (w 0x260c1cd88c31106 0x20b4126898317aa 0x19b41ed80f30156 0x230c301889305ba) (w 0x169c46e894d12ea 0x2c4a055c0510cde 0x14bc112867d0726 0xa5c399877b0f5e))) (q (q (w 0x19b41ed80f3042a 0x7c404782c504ae 0x382c6c38212844b 0xf8c33683db01e6) (w 0x1ebc2e887370e2e 0x18dc525867d1a16 0x215c449822511be 0x234446b81f11152)) (q (w 0x14433788d310be 0x307442e42258156 0x11144098257048a 0x23c19c83930732) (w 0x8c72c424d8942 0x261c0f1814b1712 0x2bac39782430492 0x7d20a5c13307c2)))))))) (q (q (q (q (q (w 0x171c721810d0636 0x30e430e861f0be2 0x78e0478ab90a82 0x3c402b82110101) (w 0x1b045c48e5906fa 0x78c3c087370dd6 0x204c099814b053e 0x23c42e80a3048a)) (q (w 0x216c45b834d069e 0x224c12680a5068a 0xd1445e82ed0c06 0x19b41ed808f0dd2) (w 0xce4055866f044a 0x144250818902d6 0x13ac079805880af 0x31f2040c947117a))) (q (q (w 0x90402187490c4a 0x2ae421b84610316 0x1d6c4cc877d0d02 0x1ccc39a86390e42) (w 0x9341ef8a050e5e 0x1a4429085a7116e 0xf6c275818902d6 0xe7c55c40438cda)) (q (w 0x854677877b00ee 0x10c0a5c2dd01e6 0x10e33683db09d6 0x2fd439783770035) (w 0x4b44fc856d048a 0x37f42598bd11042 0x19b40c488b505ba 0x6c02188928037)))) (q (q (q (w 0x5ac25080570102 0x89433683db0312 0xce405580510cde 0x231427581d48037) (w 0x19b41ed86e9068a 0x6c055866f044a 0x3b40a588c48087 0x80c45a405789d6)) (q (w 0xf6c00d804300ae 0x19bc05582250cda 0x2042fd81808037 0xf6c0528e9d068a) (w 0x2f843368b271502 0x144047866f0036 0xe8471782a28037 0x1c8c3bb8b211572))) (q (q (w 0x2e8437289870862 0x13ac0998dfd1712 0x1284122404381e6 0x1ddc03880cc80af) (w 0x1c616e858704be 0x6c403a82b704f1 0x1acc0388541030e 0x13ac04783930746)) (q (w 0xd2419f834702aa 0x23ac021881701a6 0x10dc026407190c6 0x339c26b8143004e) (w 0x154c33c8bb71912 0x279c3d386e50eba 0x3cc27582dd0a66 0x1dc1f5404d8c6e))))) (q (q (q (q (w 0x11cc23b85370832 0x9a2055c4530ad6 0x205c0aa80ab00e2 0x218c47588f70086) (w 0x18dc02682e31156 0x10c40b805711f2 0x219433683db09d6 0x22ac16e8893014a)) (q (w 0x14404783390cde 0x231c475886311c6 0x6c47488f111ee 0x12c00d88f11512) (w 0x13ac0bc8ab88037 0x6e4413404381e6 0xa5c3d78b82809b 0x1fc410a88930e66))) (q (q (w 0x33ba038c8dd11ae 0xb740a5c98b1382 0x95c134802100e2 0x1394221833307b6) (w 0x1284287828d05da 0x1440fd8561011e 0x2c9c038c66f0036 0x606176808882f3)) (q (w 0x6e4397896b0841 0x8b438689f90bf6 0xd140528dfd1bbe 0x6040798e9d1502) (w 0x1c433683db02f2 0x6c3378051011e 0x1b5c08740718096 0x6d43d786e70fe2)))) (q (q (q (w 0xeb433e821501e6 0x292c31b83db0226 0x237442b88df0cda 0xbb4272852110be) (w 0x1c462384bd0b16 0x19bc00d8a9d00a2 0x9a40108b0e821f 0x10640998ba082f3)) (q (w 0x114c1ed8473037e 0x44c0bc83330a06 0xbb408782dd09ca 0x1c462384bd0b16) (w 0x19bc00d8a9d00a2 0x260c47e880a82f3 0x841958bd513f2 0xb740bc81b504d2))) (q (q (w 0x162c27282ed021e 0x14454e8c47097a 0x43e33780710036 0x43c0bcc66f17c1) (w 0x62e0878b268303 0x6c668e83451d31 0x62c0d88bd507ed 0x19b41ed818101e6)) (q (w 0x12c038866f021e 0x9a4010814a80e3 0xa34272833307b6 0xb7447184a10a1e) (w 0x19bc03888ab118e 0x2a24028801b0ac2 0x87c07111e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12952879201),(2,1035928528602734689),(4,8855450546118566215735),(5,98967590600839),(6,139102583791803),(8,98967590600843),(9,123158255755360),(10,98967590600851),(11,113648362109707314510372920),(12,1581239),(13,9150625515232048922655),(14,299616250035522591037837475895),(15,139103322177639),(16,83566574952471),(20,14362787926),(21,1117019163707097185),(23,1139547611097399488),(26,1237127),(27,1139527816330846322),(28,117660295028871),(29,100067303481398),(31,1116995523670524024),(32,1085494515601825934),(33,41210408604603520989492516335418531871),(34,72846525437937515333279914),(35,132503030833198),(37,1892466),(38,123704789778460),(39,34759015660898587941142554),(40,9150625511933514039327),(41,131952066846832),(43,344406966280491768507586894527336035803251),(44,2454456320291001043248023547076630),(45,1414163272303001611),(46,2332739578539458082276755523690530),(47,185596095355723900836850780346287327053759807343673375),(50,76171477306276164394156204),(52,131956093378672),(55,11438021689653196152854),(56,9150625497639459233823),(57,12618117929805699014681),(61,35560621715049028292824804198677995546),(63,873804443132731438),(64,4543710397966523325293126517981215),(65,1728663),(66,139104932905062),(67,9150422796064212107291),(68,139103724904664),(70,118210050777247),(71,1794187),(72,164713282907300581937537245383196120678425),(73,72846377850449937518952623),(74,87421510402183),(77,1425454),(79,11806208973589176360985),(80,1761327),(82,1040433780249149575),(83,102815948431406),(84,16616668454977670222599963511674191878),(85,66196252496120977962754079),(86,1085489020795371696),(87,94018043199622),(88,2028471242300489109506482273075206),(89,9335169526511208865992),(90,34759015656393339046174742),(92,9187564042676491477209),(93,1139547061341700301),(94,36573216069578322816000014),(95,4817131121846527992575238000453777203944292386),(96,65893393987035604224016527),(101,15033966688),(102,14351832620417824284678),(103,8264686342705036927031),(104,131951194357894),(106,1139534415481421978),(108,11806208971389616201745),(110,131956496031856),(112,69955653855569445169670854628402978838),(116,80076041099541893366844659886790242649859148422004750),(118,37783396492985339442847800),(123,87421711368216),(125,76171477306276163790143656),(126,9335065932723656384706),(128,37388959407305806638238261813950464025),(129,616566984466032137058886443146),(130,167636614816232281719457502895606133460501026769674262),(131,7932973744041330139274),(132,34759015656392787545497622),(133,284753715345052498620337020950),(134,116561924391106),(135,76473708716122934759809055),(136,2765619107595205059084710391686814678769131546),(137,1135012671697158205),(138,20106885871129542798751118058454245398),(139,460569614148726211445309825176),(140,98968060395688),(141,96721223748137526451699758),(142,1042382087327481035551121268758),(143,139103657795805),(144,14832844998),(145,15237555588272455344153),(146,72842392727668087547453469),(147,252553672137058329290067755014),(151,8265123232001669980187),(155,10201391128),(157,9298023790046486437952),(158,767611684168065468537604784168),(160,14942272545964605792262),(162,52174531574135881825906638357912756270),(164,74962256262186360202010711),(166,788217356501565579),(168,986393883255758912),(172,1288108114616508445),(176,69823362131476081516896302),(177,1035927980457254935),(180,986391134678147211),(181,1139531115335729310),(183,102266863739015),(184,10505725093935134790259932359499017140886546030602),(186,309517049934652081046535880710),(187,594277109778700493727029796919),(188,16108019766),(190,102816485187731),(191,93695994163116321102151711),(193,5111617866868770056634003565846588),(201,842266599142613106),(202,1117025214175854790),(203,614090803521236691977627181143),(204,74962256118053584033742878),(205,104576695600647841765367834),(207,279803767026875183949909409798),(210,1824012830304206920),(213,477898052143236709364611104790),(222,34759975017706603835482143),(228,139104932995265),(233,8892366574258851537069),(234,72842392862798617900490811),(235,1116995523670302840),(236,1085468127255675049),(237,569508639837290073493062369414),(238,873796743799586950),(239,9150684056530854494322),(240,130872677081342682534764566),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(245,52178486814857015110190098567072727066),(246,9150670556178675351720),(247,1013430327178756290),(248,9150625515231645474874),(249,139104395567159),(250,76473450412170705508991157),(251,810744151738220686),(254,14351814606019314769930),(255,309519770017737200168606097422),(256,765690008891220007),(258,10847144907794660253702),(259,8080642262877332463759),(262,1747451636638908488),(263,131956831862838),(265,1010262439826583786834803482646),(266,1042382087327481035551121268767),(267,37783396492990289057341500),(268,4564089396514762445357703835672598),(270,206724829847640),(272,36574249087245900795060250),(273,1499250),(275,277330306866150144393750085666),(276,37783396492990288788676637),(277,37783396492972694656442394),(278,72543850833281343355224119),(279,2039922),(280,34759975013195857113899037),(281,1049440979571302569),(282,76171218835662160486801564),(283,1035930730847658123),(286,788217355763269766),(291,8302025744948450189458),(293,1085467577567010958),(295,1085463729074856075),(297,284753715345052511264921870362),(298,95669055742090),(299,102266125508746),(300,8892375600152152965314),(302,1085473625283616910),(304,15906480326),(305,114859537981668596111482906),(307,9187564032779477336240),(308,1116998272919207993),(309,138554371522732),(313,1751918947952836614),(314,139103724904669),(315,138554371571901),(317,26296534919090934823247901),(319,299616249703454172812820275231),(320,3288653839),(321,1040433776624935001),(324,1966194),(326,1013430876867494082),(327,136905372278830),(328,36574249060222102396944409),(330,15638020264),(331,1072108970797933207916078424086),(334,8486340044054143639649),(336,1013429227600052418),(338,37783211917454912755327005),(342,76473708756653131980701811),(346,1761394),(349,8892393559568301957176),(353,132503030603822),(355,94905288935630121780789279),(356,102816485367922),(357,134704470073458),(358,1121520016837673154),(359,1099002567986659442),(360,14430052491),(365,963870386419859479),(368,143617366974359995321851920390),(370,36574249087246450819522586),(374,14564114486),(376,102816350888050),(377,837769598330101906),(378,117578587760863920896786449),(381,8892339555959890501728),(383,8681307118151712408278467210526746),(388,8855256894083166822423),(390,981886983817388059),(394,7158178972145177116786),(395,1139545411805782232),(401,1622031),(403,837766299459616934),(404,326708295050078089514040086137340563300439),(408,1585335794821455960),(409,1013429226861772953),(410,9150449851754554531870),(412,1859699),(421,9003029042994028437618),(424,1139534415481462988),(427,594267439663483219696270639186),(428,120410819158130),(429,9150666047630171045977),(431,14698111115),(432,8892199941622327533721),(433,76171218786117066960502929),(435,120410684416114),(436,9187347845152077373612),(439,1117019165787865203),(442,5030592236878368783466428287647774),(462,9335169523761758765171),(463,2880386919247455449561810877210646),(469,123617277192009961460531234),(472,2515266397298923014271456770277404),(474,76473450412166855472857194),(479,1080963976730959895),(482,139103724642491),(485,990912325082046578),(487,1040427732599824519),(488,8265123215508995792923),(489,837760799686606894),(493,14362820694),(494,1013431425616298014),(499,539799892430658722247259652151),(504,1085473625283616927),(507,16913399932),(510,1121515617918664857),(511,5131994359914411246737367526473750),(513,58639839069354977142194310),(514,37781330209935160542363690),(515,126458535788749),(518,1139532215182966941),(519,4464621025927757307959),(525,810744701695393960),(534,126458200146120),(542,13087531054),(543,1098981675721973874),(548,75264524637605818181157058),(550,842273747646120104),(551,12765628834200420605963),(552,126456320942215),(554,156546506020061001525023940822899930447903),(555,119860459298954),(556,72846045642423970464227374),(559,7121294495597609738408),(566,111611974123661),(570,96768768680071),(573,1597582),(582,98967590625448),(584,12470404365078758055954),(585,13288718411),(586,75264192573692292235722867),(587,9335038907827223019674),(589,1013430327044579443),(593,76473450457220447221768386),(594,1292611164287197206),(595,53499579748964551306518557),(596,9335038907827155951770),(597,13490045063),(598,58639839069350577887559794),(599,6936818041063652671602),(605,120411087610010),(606,1013431426891710658),(607,9335169526510873321587),(608,1121522765683957964),(621,132505782657239),(622,98967926169768),(623,8892285518812213018793),(624,896316391606640786),(635,4464634540573453680695),(636,98967590600871),(638,76473450376141908490027165),(642,1085466478256726191),(645,8855504620655008465011),(646,7084369463005371957271),(647,139103322202328),(648,1966310),(651,8486511163792989823063),(652,3579082731499056414794),(653,1117015867454570648),(655,1135043461982658675),(660,76471457997162163891142791),(663,1441218405574606903),(664,3549773284930045095105665733976090),(665,126035128903319903525101618),(666,6899902032168378056819),(679,68312389427989571186147442),(684,9334894774494520754291),(687,76471716269595242729095282),(692,1139531664151781490),(698,9150566931048664883227),(700,1035927981598785695),(702,9150593986731289845789),(703,15237528551280588808214),(708,15436283928),(710,15436611648),(713,37783396492987538466070557),(717,277331515939561726010775109666),(719,9150593986729276547159),(720,9187564022332237602950),(722,66497856869814173953056908),(724,36574249231378683204780061),(726,1013416022721683479),(727,14698143883),(732,36574249204354882658844697),(736,127005405601927),(740,15503638614),(742,1117016414861123641),(744,103670001262959567227592760),(745,1085473625552052390),(747,1117020816129196200),(750,9298276038363789754568),(761,851282595967000742),(764,138554371711148),(787,990912328974688403),(789,10603585566),(791,15906611389),(800,819754099772031030),(803,126453636219014),(806,1139547609620979900),(811,4611951758295274070038),(833,41210611658976957585359223545498353693),(844,2398346976348290105366),(849,2398328957551734112270),(857,14315123789751604543522),(861,15089887040847405711394),(862,3449143),(863,3514655),(879,3514653),(880,4612208495362153349176),(885,3547423),(891,11585253399457786454071),(892,3186983),(896,16913318012),(897,15436529718),(902,16107405340),(903,11843201539279130345503),(905,2066283061724846407694),(907,3547447),(912,3383611),(913,3416379),(917,1134992875118633051),(918,711649014735487006),(923,3547457),(924,1400971),(928,16644882552),(931,1035908187906162790),(938,3187027),(939,1080944184179867760),(941,3383639),(943,34760196396652087829258262),(944,3514711),(947,15436316700),(950,1855518784564428829),(958,3514721),(961,1884387),(963,1035927981732978822),(968,136355079839911),(969,9334921798841869369497),(971,3416435),(981,96768164479022),(985,846816880043695580120248672326),(987,3416445),(992,3383667),(997,7158129427602614665262),(1002,614082942625356764696279244815),(1012,15436824666),(1020,127007150366862),(1037,1441187618846343197),(1038,15638151369),(1049,132505983885488),(1060,3394610782210705539094),(1067,9150449853955188408377),(1074,864771402066083904),(1075,34760011924705551143452694),(1077,8486497689285172986050),(1079,96768433111086),(1088,238048629981232),(1093,4612122915974116999197),(1094,4612122915974116933661),(1097,1425515),(1099,14631510217),(1102,14020088505352482938909),(1105,4464359791307088150553),(1106,9298280541962209165506),(1112,132506654736551),(1138,132506654679086),(1150,15201202550773226414105),(1154,126458200129675),(1168,1085494515534741673),(1169,16107913306),(1170,15436873824),(1184,1135030266030686301),(1207,1121499673859096746),(1219,3383583),(1223,9150621011629736509529),(1224,157784281153584),(1228,3449209),(1230,284752808613717738307371589657),(1231,36574249186331140179812377),(1234,29319808829440772280672285),(1236,1654799),(1239,15503909066),(1245,10551947485560669921311),(1251,16108011627),(1252,1288079525166702606),(1254,684613670927802423),(1255,11437526296992653131814),(1257,15436791894),(1258,1288059732078305294),(1262,1035945575462789254),(1266,139102919434394),(1268,1139513522008596634),(1271,842268248410013742),(1273,19647110851797799667941390),(1274,72846267115957694104092848),(1276,3383607),(1277,3383643),(1279,8043618185727237677083),(1280,2580767),(1282,4464634531777360658488),(1288,3449175),(1289,11437233557518913028111),(1292,2547999),(1296,9150593984536427307062),(1299,96768768688287),(1303,1085494518286459016),(1312,96217939001494),(1313,1085473625686343855),(1314,3416411),(1316,15503909006),(1317,37783396492985339442855992),(1318,12765664863547799822362),(1319,11437733493362508881970),(1320,139104395829424),(1321,103366643605651),(1322,14020966716625669070901),(1323,10604126238),(1324,16107421726),(1327,1134992872366907451),(1328,8486340029205837258813),(1335,2398328957551734079502),(1336,8265123215508995563547),(1337,58639839069350577686372486),(1341,8486340030308973068315),(1344,1966254),(1346,15033172015),(1347,15033811040),(1348,131954281111616),(1350,15503581319),(1352,1116994424628682904),(1357,14429569159),(1358,195),(1360,4612208486566060326968),(1362,72846045561347634380341390),(1365,138554371571884),(1369,102816753819802),(1371,1139534413333717165),(1372,1585333595798208599),(1373,104576695600647841765384221),(1377,9298275992726473170974),(1380,126458401571018),(1383,9298276038363789721742),(1384,1116998267818156087),(1385,136905372336297),(1386,10200932376),(1388,132506721984687),(1389,11208343687),(1390,13651153631026661179442),(1391,4464580488031405129753),(1394,837765749099577482),(1396,1116976274834137143),(1399,138554640236747),(1400,990912328639144095),(1401,14020088512500852293692),(1403,96768432914478),(1405,97318255845422),(1410,37783175050993312446734358),(1412,14430060745),(1418,990912328639144083),(1420,103915594293390),(1421,96218677321870),(1423,837765749099683982),(1424,11585073225236054728730),(1425,1085494518420791472),(1427,16107651130),(1429,16175136817),(1432,13651113095330942828587),(1437,1085497264045154350),(1441,10671538315),(1445,9297870667657008095262),(1446,9597673518),(1452,13872496542762007986201),(1453,15839576240),(1457,1562782060006227994),(1464,1288077324264357913),(1465,3394610777814538117142),(1466,37781330205426611837419534),(1474,138554640236765),(1475,134702725243050),(1476,1288061931101593622),(1478,12765709902292852490266),(1480,1269899),(1482,14631403718),(1487,3247018815222519611406),(1488,3247018808627060531226),(1492,16107700288),(1493,102816485294234),(1494,127008022847647),(1495,138554640236748),(1496,15101296729),(1499,1288077325875011610),(1500,130307229155533),(1504,74961702814812763639717946),(1510,11843895192582221398072),(1512,11437373169657520209951),(1514,37783174906860530037088278),(1516,869297544366366874),(1518,13288857646),(1520,16107618358),(1525,58639802126322834567553158),(1530,1139531116342124698),(1531,8892393559566422908984),(1533,981886983818403975),(1538,103366643761299),(1541,299616249518986732073845473305),(1543,7158178969948368552070),(1550,127005338452103),(1553,10589516532345838510105),(1554,1558357077675171922),(1558,111838699131638170830815282),(1559,132506990485703),(1561,14905428604010761609222),(1566,72846488039973085749190712),(1567,1441220604597854264),(1568,1288079523287638030),(1571,138554640228553),(1575,1139544862318362829),(1577,1441220604597854256),(1584,3579078226249758760989),(1591,96768433053742),(1594,6530440166308080459798),(1600,15503802569),(1602,132504104607790),(1603,27808651491856696255627278),(1604,1288077325875011598),(1608,986375739837407374),(1611,8486322025257252274310),(1612,8597218666330316988586),(1613,139104932995288),(1615,12214255663),(1618,873796744135131270),(1619,69520097636387947350704262),(1621,4464634536726975143992),(1622,1121528813870129327),(1623,7158124910807975280774),(1632,11437499272096421175334),(1639,963870386017198219),(1642,138554639982734),(1646,1049465171377447046),(1647,1035947225669755014),(1650,136905372827849),(1655,3209985700644520189966),(1661,34760196392146838867107869),(1662,7158183480145401471146),(1664,66195846802871445708161179),(1665,864790096045736000),(1669,4464634536726975152184),(1670,986399381686542483),(1674,139104395583661),(1676,8265123232005697019962),(1680,986391685037899935),(1683,8892141388779454971934),(1685,36573585126071831024336951),(1687,1139516821147680944),(1689,11806479223652350386231),(1690,16711401502),(1692,15436333086),(1694,132506721837225),(1698,9150548933144977547322),(1701,132503836164269),(1703,1117015867252736089),(1704,7158142941151282643090),(1705,14429839495),(1706,1008889886528970839),(1710,7121294485151041167390),(1711,128104850071694),(1712,119860458799242),(1713,119860257472650),(1719,128106460790951),(1721,13557293102),(1727,1085469776590266534),(1728,69521278372137046104948870),(1730,12483657899),(1735,58639654547857848767987850),(1737,11745288327),(1749,95667175546895),(1751,131956832157786),(1757,65893947393870761792094364),(1764,309521584070549423609117614102),(1771,132506654875817),(1772,1040437628540108969),(1775,11437499272096421175318),(1776,1139513522210095258),(1778,846779546028318867),(1779,26296534905579585715617823),(1780,1884207),(1781,1884334),(1783,15436562490),(1791,981871590655615111),(1793,1400667868462891030),(1796,16643981359),(1804,710595718614070529746301829142),(1834,132503030800430),(1835,819751350858735758),(1836,1288061931101593614),(1843,36573585121568230725640221),(1845,1139543211708489904),(1847,93469629595694),(1850,1966127),(1851,1085473625686343726),(1854,9150566947541339070491),(1860,1499183),(1862,1540309143792574486),(1870,16644964472),(1876,131956832206944),(1883,963853891262038105),(1885,106114751733806),(1889,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c05584bb0219 0x205c0aa8a89188e 0xf6c07982190cae 0x26c05288650cda) (w 0xb7408788f90c06 0x238c028808f0036 0x1c445588f1118e 0x37bc00dc04b0cde)) (q (w 0x1c600d874080a3 0x1c4002c4510009 0x6c49287030036 0x1afc14f82fe8157) (w 0xd1403b89c90d46 0x43e16e8477028e 0x61a0a5c4710329 0x434030806b01b6))) (q (q (w 0x186059840d08ae 0x18603082d11ac5 0x2434401810f0296 0x51c17283930522) (w 0x1dc03089a880d7 0x2544439890901d2 0x26c03586011002 0xb741a282911bd2)) (q (w 0x1d9c1cb83950726 0x1fa40a382e50732 0x1c43f4827f07b6 0x249402880ab0036) (w 0x25c32340618036 0x12a45fa8479093e 0x4b409984970ece 0x37ac0c4816b011e)))) (q (q (q (w 0x1dc59586a280d7 0x25c72b8ae4812f 0x1d9c2b686a9008a 0x1ac17283930732) (w 0x37ac047808107b6 0xdfa022c703068a 0x20639187971662 0x19f433d84f3044d)) (q (w 0x20439887a707c6 0x29842b686a70c6a 0xb941c98395072e 0x1804439834505ba) (w 0x3cc27583fe8103 0x2fd41ed856d090a 0x204096806b14f6 0x1c0c1a280450c02))) (q (q (w 0x37ac68a8257053a 0x23c304801b0312 0x2494028806100e2 0x1c840f540458036) (w 0x114288406193f2 0x11600d87010036 0x10ec077853302e9 0x2a843988143027e)) (q (w 0x8ac27b80ed17aa 0x1c0c16e83451a66 0xe6c0388637000a 0x249400d8def008a) (w 0x6d440040458036 0x1e40c74081904a 0x20609b8080812f 0x13543f4848501a9))))) (q (q (q (q (w 0x3943ad812d028e 0x139447e8c2316e2 0x1624055c11f0b16 0x2ec251833307b6) (w 0x37bc08f858b153a 0x1c0403880450036 0x36e00d85110036 0x1d9a072cbb103a9)) (q (w 0x11e42b180771cb2 0x35fc119879103da 0x1cdc3758c53053e 0x15045c28af30f7e) (w 0xe6c6f4809b01ca 0x11400d80711bde 0x6c28880db0d22 0x11400d858c808b))) (q (q (w 0x1c66a9809a808b 0x63a06dc16f0135 0x335456740e98d7e 0x4ce05e83da821f) (w 0x45209bc0450569 0x1c0c0b184eb068a 0x4dc1ed89250fd2 0x11402882230312)) (q (w 0x115c56441158036 0x2a7405d84a3120a 0x45408f858b112e 0x103c08841158036) (w 0x3aa415a83db032e 0x83c02287410312 0x44602881470036 0x1b9c1c98999002d)))) (q (q (q (w 0xf6c0798bb70d32 0xd14088811f056a 0x4546d7820f028e 0x11402887410446) (w 0x5e00d87010036 0xbcc242863503bd 0xf2c2b483ff0cfa 0xa5c2a087670f5e)) (q (w 0x58c275804304f6 0x1c0c15a834507b6 0x202002c189000a 0x101c055827b0666) (w 0xad4287834507b6 0x1411189250e06 0x23c6f58d1504ae 0x5ac00d80510e82))) (q (q (w 0x14440c48045002e 0x1600d87010036 0x88c15a81330e05 0x6c3a0810f00ee) (w 0x141cd8691008a 0x163400d851100a2 0x4fc0cf40058036 0x744093401780aa)) (q (w 0x4c04d4043843e 0x4fc021832e8027 0x1f52021c2dd1bbe 0x35fa022c1c30382) (w 0x224c160861f0b6e 0x14600c88bd17c2 0x30ca02ac25d1125 0x10c40168461034a)))))) (q (q (q (q (q (w 0x87426b8587090e 0x17cc5214081973e 0x224c04081490582 0x160c1ed80030c06) (w 0x1ddc0bf821f03f2 0xcec4cc86bd1422 0x322467786e7130e 0xb741ed80f30b4e)) (q (w 0x974034405180a2 0x224c2fd80a5195e 0x11ec04780190006 0x7ba028c05100ee) (w 0xbb45f0850f188e 0x2ae00c88b5115e 0x8b2088c9cd12e9 0x224c2fd80a50ba6))) (q (q (w 0x7e404781c10222 0x1b9c35e817f022b 0x2ac16e8c8919de 0x47e02880cb07b6) (w 0x136449804d1b55 0x5fc38a87611d19 0x2e240268ae503f2 0x32c05580f3011e)) (q (w 0x4546ef404d80ee 0x13437386bd02fe 0x32c1ed80ab01e6 0x1f92026c11f00a2) (w 0x1afc5c4882d09e2 0x2b940fc817f0e2a 0x1140e0809b0376 0x32c08f8077009a)))) (q (q (q (w 0x14405580f3011e 0x19e2022c04b07b6 0x7e42df832f0c4a 0x266435e8d7f0c3e) (w 0x3cc6448b9f0dce 0x104572404d89d6 0x22a4047804d00ee 0x224c59382c10032)) (q (w 0x2b7c3f8404191ae 0x35fc0e085bf03f2 0xb0402088d10c3e 0x22a446b8b271126) (w 0x237402583db0032 0x202020c66d008a 0x28443bb817f043e 0x1b9c4c389990d7a))) (q (q (w 0xb740798c890e26 0x9c701832e808b 0x26645ac4027804a 0x2e7c38986e70c4a) (w 0x1361a480f31912 0x25ea028c01917c1 0x2eda040c93b04fe 0x9c43684a5002e)) (q (w 0x3cc02281bd00ee 0x13ac02f401785ba 0x17ec2ff80170b3e 0x641ed80510102) (w 0x1042d3866d0b06 0x94a00bc04b164e 0x288445989ff0916 0xf6c2c180191152))))) (q (q (q (q (w 0x1fec1a48104804f 0xc340a384eb0366 0x6416081ab1cfa 0xa022c0f30b06) (w 0x5c01380451126 0x235a022c3db0082 0x122c5cf807700aa 0x3cc02288cf03e2)) (q (w 0x10400c83db004e 0x12c33680170b06 0x9e1e38360802f 0x15040e08c0b0fdd) (w 0x27fc336858b07b6 0xbb446188b51166 0x70456a40458032 0x24e416e81471146))) (q (q (w 0x26c54388d712ea 0x5c02080451126 0x11741a3859a808b 0x2dcc13182d51c32) (w 0x1cac32b83a5113a 0x1c8c0a3887712ee 0x14641386e50f6e 0x1566eb82750769)) (q (w 0x6ec07980511375 0x24e44ba88d707b6 0x16b42258c8680a3 0x6ec4d783230e56) (w 0x24e402a8051084e 0x26c2ff8a8711ae 0x224c02288bd1502 0x11600c8041002e)))) (q (q (q (w 0xf6c08081c10fdd 0xf5c46188b50cda 0xb7403d40518032 0x2c9c74e81470cda) (w 0x10400b80511246 0x6ec09740558312 0x17e07981ab061a 0x17c03dcb2307b5)) (q (w 0x624020801700a2 0x14602280550582 0x1fc418685b900f5 0x233c46881c10376) (w 0x154160805111ba 0x12c02280170082 0xc4a340178cc2 0x18a425884908007))) (q (q (w 0x24c56c40418c5a 0x11616080170032 0x25a028c08b0495 0x5c28840558262) (w 0x5c0228dea80bf 0xbec422401780be 0x19b44c74045802e 0x1ee00b8a5880bf)) (q (w 0xf6a040c0a50ead 0x2040478a490652 0x271c2fd809900a6 0x69c00180191502) (w 0xa24065807b0342 0x24e04c8aa48117 0x5c69c40978136 0x32e1608a268157))))))) (q (q (q (q (q (q (w 0x224a080c01907e1 0xc0f98d850196 0x175a082c0ab0116 0x26456c823519aa) (w 0x1c08141158582 0x24c06581150b42 0x68408288930582 0xc04580ab034e)) (q (w 0x28bc20681f4800f 0x13e433680490a36 0xb042e083270416 0x6cc0db83cd1126) (w 0x20fc0e480070006 0x12604581f3002e 0x82c27c8027038d 0x224c160832700a2))) (q (q (w 0x1c00180190092 0x353a013c08b03e6 0x45c521404980be 0xc9c10584f9078e) (w 0x9c0d388930582 0x7cc00380030032 0x8a402540278116 0xc9a02fc853101a)) (q (w 0x2b641f78a910b6e 0xa0c02f81b31aba 0x9c42a8dd710a6 0x22c1608839000e) (w 0x5c00c80031126 0x1c0018893195a 0x40444940078116 0x11404580070006)))) (q (q (q (w 0x172c5c240078116 0x9e05c84490b16 0x26a022c1af0155 0x9f412a405f8412) (w 0x24e128809a8117 0x26a04cc0990135 0x2c6404d40ab8416 0x40658d809a8197)) (q (w 0x26a081cc970135 0x329c04d4105995e 0x45e67e809a822b 0x26a08fcd270135) (w 0x29cc04d41278836 0x4c6520809a825f 0x26a099cd8f0135 0x357c04d41379b26))) (q (q (w 0x51e22f809a827f 0x26a0a5cde50135 0x76404d41559a02 0x5be201809a82d7) (w 0x26a0bac4ad0135 0x12bc04d418197d6 0x62e6bf809a8313 0x26a0cbcc990135)) (q (w 0xda404d419f83ee 0x696127809a8343 0x26a01dc03b0135 0x307404d41a79242) (w 0x5a60b4809a8357 0x26a0d8c4750135 0x354404d415182a2 0x6de282809a8367))))) (q (q (q (q (w 0x26a0dcca8d0135 0x8dc04d41bd8af2 0x7560eb809a837f 0x26a01fc03f0135) (w 0x157c04d41d78496 0x78e607809a83b3 0x26a0f5c5310135 0x74c04d41ef975a)) (q (w 0x7de1b1809a83a7 0x26a0fdc3cf0135 0x23404d4203847a 0x5360a6809a811b) (w 0x26a104cb1f0135 0x78404d420b864e 0x83e69e809a83c3 0x26a108cdd90135))) (q (q (w 0x14404d41db83b6 0x206040809a80a3 0x26a052c0a50135 0x1ebc33e406180c2) (w 0x1c00c88bc8137 0x20dc301803a8433 0x86400c8007002e 0x1ee03d81af000f)) (q (w 0x2b7c23582a11081 0xf743f384730b16 0x171c0e081f91ade 0x187430f818b0b7e) (w 0x34e44268603190a 0x1ec00380170032 0x1c0d7801710a6 0x1ec330804480f7)))) (q (q (q (w 0x20da022ca9d000e 0x640038017035e 0x2b6c3d54007808a 0x37c0968130802f) (w 0x1866ef8061008b 0x297c05a804505c9 0x18a2022c345105e 0x13a03dc59d0b2e)) (q (w 0x1bdc098404f8c26 0x2f5439780df0e42 0x187a0c5c39b187e 0x1064249421995f6) (w 0x13642928077043b 0x1bac3ad89fb0322 0xb1a10fc7810eee 0x1d7a112c9bb1402))) (q (q (w 0x6743f9850d09da 0xb0c0284227902e 0xd45fd809480a3 0x25638783de806b) (w 0x6620a8c1511075 0x666429884509d6 0x5320bbc177127d 0x5dc499422b999e)) (q (w 0x15d41cc804e82ef 0x13e141835b105a 0xd5c630840f1059 0xa40bb848b009e) (w 0xf44110404f8642 0x13e027894d1042 0x209a0afc15f0261 0x10a04fc803013e)))))) (q (q (q (q (q (w 0x32245db8143004a 0x2ea2021c17f01e6 0x6741154177800e 0x204047804f0443) (w 0x3a7459380cf00a6 0xa4003801b14b2 0x13e19085110cda 0x39c08481a30e19)) (q (w 0x14e19080291006 0x204084822b0e19 0x17ec00488050612 0xa402781a900a6) (w 0x1c00d866d14b2 0x2c9c0bb85110642 0xd0c073810a8013 0x144433080088037))) (q (q (w 0x4c2004c2891cea 0xa2027c0990412 0x674524881719f6 0x143408540538132) (w 0x14c134866d0052 0x1634141815111ce 0x20ec47b88c70642 0x1c4748007000a)) (q (w 0x206025858c80a7 0x267a029c00700a6 0x19b45ee80290832 0xc840d487f30b1a) (w 0x1441d88f7118e 0x204029c053000e 0x1c4788603000e 0x324405282028103)))) (q (q (q (w 0x1462084c099011e 0x346424585a9043a 0x20540148109119e 0x2344190819d1492) (w 0x31d457b410b8132 0x5de1e9825703f2 0x161c110808f1a31 0x39c08e877b02ee)) (q (w 0x42c3f881ef0052 0x23446f781f10132 0x20400481f30642 0x1c002883911ba) (w 0x106409188fc8413 0x2f743f88d450052 0x8246f781a903de 0x1419088dd1072))) (q (q (w 0x48e0048081000e 0x9cc34084370419 0x155425a81391332 0xb94502873301ea) (w 0xe6440d80b51a56 0x1cb40518057101a 0xcd4004808f014a 0xa0c4238831107e)) (q (w 0x20419c866d0052 0x48c003800510a6 0x22c410540578642 0x1469c800903e6) (w 0x17bc5ca40a5800e 0x1d6c3d98c3d0832 0x29414f83e30e5e 0x19b4141802900ae))))) (q (q (q (q (w 0x211419a88531a72 0x20400380050642 0x138423c40578012 0x31bc12b800f029a) (w 0x26400481f30642 0xb744fc8060801f 0x3a030c099068a 0x206c14f8767033a)) (q (w 0xd14030872f07c6 0x15c09180810e82 0xf8c14f81d6801f 0x26403080a58e5e) (w 0x4e61a280090642 0x53602b81230102 0x15d41cc8b631499 0x424416857d127e))) (q (q (w 0x8844164109833a 0x202407380b502ee 0x7bc014810904d2 0x1c007814d0132) (w 0x20400481f30642 0x3e02b812305ba 0x1f9c16d857f11f9 0x13945fb85ef0666)) (q (w 0x20469c866d0112 0xcd400781230012 0x1441f88530642 0x1db43b34057800e) (w 0x1d041a281a300c2 0x48c09c8056816b 0x13944ce41398102 0x22440480290832)))) (q (q (q (w 0x6a40f785cd17ba 0x20419080b50272 0x3e02b800f0246 0x1c002804b1a71) (w 0x36140de4057801e 0x2402581f30642 0x18aa007c00f00ae 0x15e0078007000a)) (q (w 0x19b401480e701ed 0x2b44025832100b2 0x74025405992ea 0x206c39a877d0b0e) (w 0x25d41418059104e 0x180c54288d715a2 0x3c04080071bd2 0x39c037405980ae))) (q (q (w 0x27e42f7828d0052 0x27c272872f179a 0x68c13a80891006 0x180c54e88d70352) (w 0x3c04083451bd2 0x24190805900ae 0x200a007c00f1c12 0x2f4407180290a12)) (q (w 0x15e16e83211bbe 0x2724014806b0fd1 0x118404e8455031e 0x1df4397858707c6) (w 0x15c38a89f90d7e 0x25546f780070b1a 0x37a402887dd10ee 0x18041178c9b09ca)))))))) (q (q (q (q (q (q (q (w 0xc84004800f010a 0x7e406f804e80af 0x292027ccc11bbe 0x34d404c804f13f2) (w 0x37a4003858d00ae 0x24007822f1bde 0x1a2430b404f8642 0xd0c40183fd0bde)) (q (w 0x180464d890d009e 0x1c2c68085124a 0x3a027c00f0012 0x200a027c04f0cc2) (w 0x14543f480290036 0x7c27280b90a02 0x16340428def0c02 0x3c0048321000e))) (q (q (w 0x1984007822f009e 0x964627400f801e 0xd140c5401b8816 0x1c0400287411a72) (w 0x37a4003858d001e 0x198c014401f9bde 0x2f540c58163009f 0x3c3808de90642)) (q (w 0x7c6f780070b1a 0x27e40bf804e80af 0x1661908c530e5e 0x1c9c0a1807901d1) (w 0x802035c14502e2 0x6441bc8077047e 0x1cbc19289870e42 0x1f740358c5300b2)))) (q (q (q (w 0x37a44aa887712ce 0x13a02cc2dd0736 0x1c9435f86bd0086 0xc842f083790e4e) (w 0x135a021c60105ba 0x7fc0208213017e 0x9401687971422 0x1b9437386eb0002)) (q (w 0x1be43aa82f5040a 0x1012000c6b30d76 0x961cd8243054e 0x616e83250001) (w 0x7f4066807916e9 0x286417a402d81de 0x1acc000802d065e 0x25443ed8043004a))) (q (q (w 0x37a402c860110e6 0xd0419e82dd0736 0xf4c2d787e88003 0x112c5778d6f024a) (w 0x6743b38d7317ba 0x34e404c83431006 0xc8402880570002 0x16346f7801f0012)) (q (w 0x37a40078701000e 0x39bc0d28d84804b 0xb604c800907a6 0x4ac36f80c902f5) (w 0x2c8401884e50e4e 0x4c4096811503d6 0xb601680990642 0x35cc081806d0e8d))))) (q (q (q (q (w 0x155c01680ff01f2 0x1804400819d0ece 0x469c8099004a 0x14402b833b0686) (w 0x37a46f7839b003e 0x1c38089250b1a 0x600780090642 0x961908225009d)) (q (w 0x6f401a806d03b5 0x34e40d180991ae6 0x7c01387e9004a 0x2a7400787010642) (w 0xb746f480070b1a 0x600480011bde 0x43a00fc4071149 0x1469c80090132))) (q (q (w 0x9600780071bd2 0x92016c41917b9 0x89a000c001045e 0x8a447380290a8e) (w 0x180c141815103de 0x23e447b883b11d2 0x3c19088c711e2 0x9600380050002)) (q (w 0x1fc42e8802d00e5 0x42c31b8d0b0052 0x20e430181f103de 0x237c46e885711a2) (w 0x4007832111ae 0xb60128007000a 0x2ae440580e7073d 0x184014819d0eee)))) (q (q (q (w 0x7bc0228099068a 0xc844a7898310aa 0xd633680008063 0x1b8423384ef0161) (w 0x18dc57980ed15ba 0x16c03d81d1010e 0x1edc6608b2106f2 0x3d44fc87210f82)) (q (w 0x30fc5ea872f0e62 0xe6c16e8007000a 0xd140848ae88083 0xd40148041066a) (w 0x400783210062 0xb740128007000a 0xa0c0764031805a 0x2a144bb897515a2))) (q (q (w 0x9401680310c06 0x12c000800f000e 0x2f0450240258002 0x7bc0d186370226) (w 0x237c46e88571072 0x40078321118e 0xb60128007000a 0x260c42a81a30089)) (q (w 0x1c002800f11f2 0x392018c02d004a 0x10e429883b07ba 0xd401485cd0081) (w 0xb4018804300a6 0x311c00380050642 0x240078001004a 0xb40258000805b)))))) (q (q (q (q (q (w 0xf9c25e80e4805b 0x240008c47153a 0x25dc46b800711e2 0x2b440d1804b001e) (w 0xb4301884d12ea 0x40128007000a 0x5e4000c0010cc2 0x57c08240098a22)) (q (w 0x10f404c808f0266 0x966c08478801f 0x20da016c0010e05 0x1c33080050076) (w 0x34e2016c02d0002 0x11e2002c007000a 0x1994002400799be 0xac4924005805a))) (q (q (w 0x2d0c19b8e6e8057 0x11dc05d84570e72 0xb400480db001e 0x2408780050132) (w 0xb433280050132 0x37a4002c02d0cde 0x22f430180048013 0x19bc00440018002)) (q (w 0x2bbc23b40018002 0x261b88000800b 0x3600082b50019 0x2007c2e70001) (w 0xb24000402d85d2 0xd61d980008063 0x201dc3bd0001 0xc5400040418776)))) (q (q (q (w 0x1160b380008087 0x2027c15b0001 0xe14000405382ca 0x1660ab800080af) (w 0x202dc14f0001 0x54c000406182ba 0x1b61c4800080d7 0x2037c38d0001)) (q (w 0xf0c00040738716 0x2061c8800080f7 0x2042c3870001 0x24c0004087814e) (w 0x2761dc80008127 0x204fc2f10001 0xe0400040a585de 0x2c61e08000814f))) (q (q (w 0x205ac3830001 0x2e1c00040bf8f26 0x33658a80008193 0x206dc1930001) (w 0x348400040df980a 0x3a6697800081cb 0x2076c1170001 0x27bc00040f5887e)) (q (w 0x3e6559800081ef 0x207fc12f0001 0x36ec0004103889a 0x4260a38000820b) (w 0x2085cd0d0001 0x52c00041139bc2 0x45e0aa8000822b 0x2091c0090761))))) (q (q (q (q (w 0x5d4000412582de 0x4ce0c08000825f 0x208dc11b0001 0x2bc400041398312) (w 0x5165ec80008287 0x20a3ca530001 0x25bc000407f80fe 0x53628580008297)) (q (w 0x20a7c6270001 0x14d4000415182d2 0x5562a7800082a7 0x20abc5590001) (w 0x304000415b956e 0x57622c80008183 0xb820afc1bf0001 0xe400041638012))) (q (q (w 0x5965d580008073 0x20b3c1d50001 0x764000403f807e 0x5be0f1800082d3) (w 0x20b8c1d30001 0x584000408d811a 0x5d61e2800082c3 0x20bbcec30001)) (q (w 0x14a4000417982fa 0x64f4800082f7 0x67a004c0090121 0x40607b80918202) (w 0xd9c0aa417d82ca 0xe20bfc16f0086 0x81c09f403980e2 0x7dc30f836f038e)))) (q (q (q (w 0x321404e81450212 0x39aa04ec07302e2 0xdbc00a814f1caa 0x274a09fc1710076) (w 0x2a842758541029e 0x1c041a286371496 0x4fc381858d0e82 0xe4c288816f013a)) (q (w 0x39540d8409d80e6 0x2d3454d836e827f 0x276492809d028b 0x2740228145015d) (w 0x101c086409d8126 0x2bc0c0cb4d0956 0x24c0aa836706b2 0x6263c1809d056a))) (q (q (w 0x2c1ac82cb059d 0x2e15a813f0302 0x2740c48045015e 0x1e0c049851102e2) (w 0x138c23881d6813b 0x3340db836f015a 0x3294062802d0216 0x29c049851102de)) (q (w 0x4e2056c145013a 0x29c0568043027e 0x1444049809d00ae 0x540cb820e813b) (w 0x54c0b28081036e 0xd1435140ad82e2 0x47c681864100ee 0x3954642829f0122))))))) (q (q (q (q (q (q (w 0x3140a281e8818b 0xd7c0968171007e 0x2740568117008a 0x2c32340cd8a22) (w 0x5c40408151008a 0x18bc30d410b8f06 0x17c0f280670a76 0x1f2c0768af7032e)) (q (w 0x27c0db811910de 0x274066810b0062 0x1a02fc51102e2 0x12ec133818115f6) (w 0x198c0e489e5005e 0x223428b8d54800f 0x24942c687670e02 0x19e02083190256))) (q (q (w 0x1cc187812b0399 0x337401e803300ce 0x3e4328868f08f2 0x321472a8afb09ba) (w 0x12ec555861d053e 0x2b4003801f0822 0x8bc331802902e2 0x1e288805f00a2)) (q (w 0x1c045db83ad1321 0x34e4381858d0ece 0x187414f8c85003f 0x604208864d1556) (w 0xa40b880b5015e 0x23c02f85110cc6 0x1c022804f025a 0x191c5a684788067)))) (q (q (q (w 0x13941768ba10832 0x321400f8d35005e 0x1140198117053e 0xa4003812d009e) (w 0x23c02f85110cc6 0x7e01c802a800f 0x5a003c0070cca 0x2d340804017969a)) (q (w 0x36c0b2808103ba 0xbe0cb861e8057 0x244004033990a 0x25b44398951126e) (w 0x18040b988bb1096 0x3a419d80bf038e 0x321400981c90006 0x262888171000e))) (q (q (w 0x3104413840d030d 0x1cc16989cf0502 0x2a2027c7170dd6 0x6343b3802300f2) (w 0x13c096806b031e 0x1f7440182ab01ae 0x9941c9887712aa 0x63a011c6eb0146)) (q (w 0x1bf407782810282 0xd1409e832b139e 0x632027c7170dd6 0x1acc096805503fa) (w 0xb4c16b80c70246 0x1f6c06b82ab009e 0x180443989511002 0x51c13286910046))))) (q (q (q (q (w 0x2752011c6eb0726 0x1c5c01180e31426 0x122011c3450dd6 0x4ac024c8030c02) (w 0x19ec31a86a70996 0x16fc0f682390476 0x161c27284f50c3e 0x13340998186809f)) (q (w 0x15042a486a70ece 0x1e043d7804f809e 0x51c08684990046 0x115c03a816f1612) (w 0xe4c14f8a51002e 0x8e1a2852f07c6 0x310472a807703ad 0x1ec01d8767091a))) (q (q (w 0x13c086405582e2 0x115c03a81471612 0x13e00b8a5102de 0x2bec6b180b31ac1) (w 0x26643be8055009e 0x1cbc3998735130e 0x57c2c683450046 0x1fa41b7817100a2)) (q (w 0x56404840238e82 0x13e03d803b0ece 0x37c1698a4f0365 0x261c4fc804f00da) (w 0x16341a2811b0e5e 0x5c43f48023007e 0x240038d390e06 0x13f2004c51100a2)))) (q (q (q (w 0x5a401b8b4d0956 0x399c3b3402380f6 0x34e401187e90e82 0x2415a80290e06) (w 0x1302004c511000e 0x326c34286890036 0xdc0048924806f 0x4aa004c511000e)) (q (w 0x1940b7823b01a6 0xde00b861f01f6 0x5e4027c4290c8d 0x395457d848d08f2) (w 0xaea01bc107006e 0x1cc43db86950bca 0xdc017829f07c6 0x274c27284f50092))) (q (q (w 0x164c6558d0b0ece 0x18dc2a3858d068a 0x1d043f4870102ba 0x24288815f02e2) (w 0x274a01bc703000e 0x1d04024c4eb056a 0xa7c00b812e80ab 0x1cdc29783e30726)) (q (w 0xcc444587810ece 0x163402483450fd2 0x1d043f4870102ba 0xdc0048511000e) (w 0x42473b40378e06 0x1266428ad30342 0x1874555846b0529 0x17e14781710c3e)))))) (q (q (q (q (q (w 0x274c02085a5009d 0x4b409a848b0ece 0x11b45c6852508d2 0x11e423b844b08ae) (w 0x1fa42a3848d15f6 0x13e33189d28083 0x13442458c250859 0x1a6c2f28ce5009e)) (q (w 0x212027c547045e 0x2edc5e8812d05a6 0x13c1c986630052 0x27e44fd87b70082) (w 0xf8c3978731130e 0x57c02f829f1caa 0x1634381822f00a2 0x1fa438081710092))) (q (q (w 0x1a3c064814a8083 0x3cc245821e80cb 0x1c0c11786630052 0x219a033c7e90a8e) (w 0x112c331802901e6 0x2bec23c84770832 0x1d63f485470e06 0x1cc44fd87b7009d)) (q (w 0x6da027c3e10e5e 0x4b40428187061e 0x115c236884908d2 0xa421680f30916) (w 0x1943b385cb0cc6 0x1d40278393075a 0x10419d805f053e 0x8bc028815f09ca)))) (q (q (q (w 0x5c4024858d0e06 0x1063f487010a8e 0x1c0402080670661 0x144401b8d390fd2) (w 0x1e49280070012 0x1ac0f44009803e 0x177c316403780b2 0x2954227852502c6)) (q (w 0x1f043db80eb01e2 0x1de410f873713f6 0x10624587810eee 0x1e00386650011) (w 0x2600a80b10229 0x126003808d06dd 0x10c0cf813f0a21 0x3dc04181550062))) (q (q (w 0x1e0c04c808f0262 0x10e003804900a6 0x21ac22b846b0d51 0x2646b1808d1ae6) (w 0x3214446858c809f 0x14443b380550e02 0x13c02d8017053e 0x9401e8131016a)) (q (w 0x6f45ee808d0132 0x1c024804302be 0x168200fc01f124a 0x14404b81cf0f0e) (w 0x80c0c28c910a22 0x264047801f01fe 0x14c09880830a72 0x14c0988137000e))))) (q (q (q (q (w 0xf40124043800e 0x2640af813117ba 0x10c003803d811a 0x1c5c8804e8093) (w 0x1dc41d6888080ab 0x1d9c642819b0b1a 0xa428887e90e02 0x154117829f011a)) (q (w 0x7c0de8017016a 0x80c02d812d0086 0x1c0248b9100c2 0x1c332801e800f) (w 0x11e457d8b5a800f 0x35425e85f9083a 0x21c003849f029e 0x144200bc16f06de))) (q (q (w 0x5e0a28017015a 0x7e2ae83590a71 0x1e0c15a818102fd 0x1c00f808f0056) (w 0x6dc0174017802e 0xae05382ac803f 0x12fc14680fd1729 0x5c1b785110087)) (q (w 0x136c5dc4049800e 0x187c30e8cdd1556 0x43c0ca8b4d15f6 0x21c00380170a22) (w 0x10c1b740498092 0x845374055800e 0x140c1348d390b1a 0x2bbc2c582ed1592)))) (q (q (q (w 0x43c0f68b8500ee 0x154017829f1caa 0x124010c5110066 0x44a019c017000e) (w 0x173c4fa40498062 0x123472a80558c3e 0xad404380170092 0x3ea024c0330a22)) (q (w 0x2bec087405580aa 0xad4024805580aa 0xcc00b80870a22 0x20400f85108067) (w 0x177200fc03302ca 0x10742c58afb1066 0x10c0ca84db021e 0xdbc038816f008a))) (q (q (w 0xce00f80070a22 0x144425f835106dd 0x2d340f44043800e 0x14440b8810f018a) (w 0xd7c096803f022e 0x10c00f8033008a 0xcc01080068087 0x2c0b740218086)) (q (w 0x2e02b8087008a 0x277407a8317185d 0x7146ff816d0666 0xad400680230176) (w 0x2c0ca8055000e 0x2d42888051056a 0x57c010801f010e 0x30c123400b8f06))))))))) (q (q (q (q (q (q (w 0x32408581df0696 0xbc15a80c50062 0x2c01f851102e2 0x7c09680070f06) (w 0x2d2c41d400b8042 0x9c05c850e801b 0x7e003800b0a22 0xb3434486850035)) (q (w 0x1444003800b1936 0x86331800a8037 0x8e435881d1709 0x162c564868915dd) (w 0x6c00f80238046 0x8428880070016 0x2c02980168017 0x13c0878510802f))) (q (q (w 0x57c01e81bd016a 0x5e00b800b0132 0x3fc1ea80f90929 0x12f45ee81370882) (w 0x20c07b814301aa 0xf4098822f035e 0x2c00381a30132 0x8c288401b802e)) (q (w 0x2340de80b5009e 0x2c0298b91000e 0xe72005c01b002e 0x5e2b080d5093a) (w 0x2424e8e5509bd 0x2cea004c0d50076 0x5bc004810f04ee 0x5dc3388081080e)))) (q (q (q (w 0x2c01c808f024a 0x19c40054009800e 0x9466e82188037 0x2c01c80930036) (w 0x40c040401b832a 0x5ac0f6861f008e 0x2600580090036 0x2400fc6650015)) (q (w 0xe40b740098a22 0x6c0058009008a 0x44323401b8a22 0x5ec036803b002a) (w 0x129c30f401182b6 0x1ac3f481ed0ece 0x43c0318647008a 0x1d042c687010072))) (q (q (w 0x5ac00c80090022 0x1c28882230036 0x6dc3e540078016 0x1444003800f014a) (w 0x7c004800b0036 0x17ec0018ba8800f 0xa45f08e9d019e 0x2603480070cda)) (q (w 0x248c1fb81491609 0xa40ba8013077e 0x41fb400b8cda 0x26943af870d0a8e) (w 0x2ea4067894906b6 0x2f8474e83bf1246 0x19b4014800b0332 0x200a004c0070012))))) (q (q (q (q (w 0x295c2fd8eb7009a 0x3aec3d5807702ce 0x7045f0848d0156 0xa40438073006a) (w 0x2400380dd0cda 0x1b8430584f68017 0x3a741fb83450c6e 0x53400b8be11752)) (q (w 0x19b4039849b0726 0x1a62007c0dd000e 0x1cc3868393026a 0x6d440140018002) (w 0x18dc1528dc90e1a 0xd14245800107ee 0xefc4918ba90bf6 0x3c5f08e9d14b2))) (q (q (w 0x1c33680290016 0x5ba000c00901ba 0x1c00080098372 0x604080070096) (w 0x24ea005c009000d 0x5242fd8069160a 0x1c4a007c0130006 0x1eac2fd80770222)) (q (w 0x3aec00780dd0382 0x2c016848d0156 0x2f8452c83bf07ee 0x4169866d0052) (w 0x12c0038175010e 0xb4015400f800e 0x4604380010016 0x18dc1ad81e10135)))) (q (q (q (w 0x2ea41fb80cf068a 0x6645f08e9d077e 0x30b2009c66d0052 0x7841d5879d0f0a) (w 0x18dc43b8955012a 0x2ea41fb85fb068a 0x2f8474e8a59077e 0x2ac008801301ba)) (q (w 0xa4016848d0436 0x1c2d3866d0016 0x3c000808705a6 0x52000c0070096) (w 0x8440b2815300fe 0x1b9a005c001000e 0x2f45d4400f81c2 0xe4c03b8a5917c2))) (q (q (w 0xa401f806f02fa 0x2c00080070cda 0x85a000c0070096 0x2e47c88e90276) (w 0x230c46286831025 0xd1453886988023 0x3cc4a0800b0306 0x16d413082768017)) (q (w 0x12009c61f0c3a 0x4c57d84790b6a 0x2394246811300e6 0xb40438001000e) (w 0x239424681b902de 0x160438001000e 0x2e014800b0021 0x2a82008c0471a95)))))) (q (q (q (q (q (w 0x2154561880d0a9a 0x5641d83351086 0x46200bc0050101 0x69c03781650022) (w 0xcc42a380408023 0x216c0148a21116a 0x400880168033 0xd6a000c005000e)) (q (w 0x1b9c5d48215019e 0x160148be1176e 0xbb4079800f176d 0x14044800f89ca) (w 0x1652c866d0052 0x6e40b78045025a 0x4600381750002 0xfdc4918a450335))) (q (q (w 0x29645f08bb70dca 0x11400880178e1a 0x3a740dc816f00d6 0x4b4003866d0052) (w 0x11400440118002 0x7d2004c001000e 0x12fc22b82751902 0x2d404981750396)) (q (w 0x21c472848d00a2 0x6e40b7806b0012 0x6e00080070022 0x187c30e85b504d5) (w 0x167a00fc007190a 0x1b9c0708a45149a 0x865db80f30dca 0x231445980191155)))) (q (q (q (w 0xa44a08021117a 0x4842da8b848033 0x714094831e8043 0x8e010858b0a3e) (w 0x250400c800d06e9 0x2dc00d801f0046 0x12340b7802900d6 0x14447281b90cda)) (q (w 0x2d4043812d000e 0x24008800100ae 0x342004c0070096 0x1141af800d8356) (w 0x460048001000e 0x3603580590019 0x4401f81750009 0x1c000812d0012))) (q (q (w 0x19b4014800d002e 0x24000812d000e 0x79c06240058022 0x1141af811703d2) (w 0x3600381ab025a 0x46076803b024d 0x1b406f8b9103b9 0x55c00880c50076)) (q (w 0x1c0d581a7025a 0x4400980ec8023 0x1c0048005007e 0x3c2c540138002) (w 0xe4c00a800b0042 0x39ba005c029025a 0x2c06081050ff2 0x11c062866d006e))))) (q (q (q (q (w 0x340088013190a 0x409681ab007e 0x12c0038009000a 0x1984003866f000e) (w 0x32c0374001800e 0x7ec0f340058132 0x1845c88007010e 0x58404380050002)) (q (w 0x12c0038001011a 0x166f48001800e 0x109c5688de70051 0xa1419188f10cc2) (w 0x1400086030516 0x2003c00502ea 0x3cc2e440099cea 0x180c4788ad113e6))) (q (q (w 0x4003866102ea 0x327c000862b000a 0x2b444f940078002 0x379a005c60311e2) (w 0xa2c14288f115a2 0xa4079800b0c06 0x1400086610cda 0xe30180028017)) (q (w 0x180c56a804d12e9 0x16d42c5832309ca 0x126c0e08baf097a 0x1c3308003188e) (w 0x4002866d0052 0x209a006c0090016 0x29144bb89391576 0x3e64486e50c06)))) (q (q (q (w 0x1f1422582310fad 0x1dc03e84770386 0x3400181bb001e 0x433680290016) (w 0x43158005000e 0x2002c001193e 0x1600280079d12 0x22a005c0a10001)) (q (w 0x394047897703e6 0x32ac1c989390c6e 0x13ac00e8d2b00ba 0x23c43308ad112ea) (w 0x37a454288bd10ee 0x24002800b0052 0x3a2400086030c0a 0xc00040098002))) (q (q (w 0x3adc08e40038012 0x39c06c89750e66 0x200c3ee88bd0cc2 0xa43018de911e2) (w 0xc0d680010016 0x140d48007000a 0x6bc00240078006 0x37a402580070006)) (w 0xe1fc80018002 0xc23983fb0001 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h55 h59 h61 h80 h95 h103 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3934,(R u1 Z9 1),(R u1 Z9 1)⟩,Z935,(R u34 Z1714 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R Z323 u39 39),Z4012,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1135,(R u40 Z2031 40),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z544,Z4085,Z544,Z544⟩,(R u18 Z1299 18),Z2255,Z3521⟩,⟨⟨(R u80 Z701 80),Z4166,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1478,Z2381,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z974 18),(R u103 Z1779 103),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u80 Z387 80),Z4030,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1190,Z2109,Z3223⟩,⟨⟨(R Z588 u16 16),Z4115,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1341,Z2276,Z3589⟩,⟨(R u80 Z806 80),Z1508,(R u98 (R u82 Z2583 82) 98),Z3849⟩⟩,⟨⟨⟨Z146,Z3970,Z146,Z146⟩,Z1025,(R u98 Z1828 98),Z2990⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,(R u98 Z2152 98),Z3339⟩,⟨⟨Z631,Z4132,Z631,Z631⟩,Z1399,Z2329,Z3637⟩,⟨(R u80 Z822 80),Z1535,Z2656,Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3986,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1082 18),(R u40 (R u34 Z1916 34) 40),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,Z1256,(R u123 Z2216 123),Z3458⟩,⟨⟨Z658,Z4149,Z658,Z658⟩,Z1432,Z2358,Z3722⟩,⟨(R u18 Z890 18),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u55 Z2713 55),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z949,(R u98 Z1732 98),Z2859⟩,⟨⟨(R u103 Z335 103),Z4017,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u55 Z1145 55),Z2070,(R u123 Z3105 123)⟩,⟨⟨Z550,Z4092,Z550,Z550⟩,(R u18 Z1306 18),Z2259,Z3553⟩,⟨Z724,(R (R Z1495 u95 95) u125 125),(R u80 Z2474 80),Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),(R u103 Z1790 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4034,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1197,Z2116,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u80 Z610 80),(R Z4119 u117 117),(R u80 Z610 80),(R u80 Z610 80)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨(R u80 Z810 80),Z1513,(R u55 Z2600 55),Z3860⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3974,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1043,(R Z1850 u104 104),Z2998⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,Z1226,(R u98 Z2160 98),Z3417⟩,⟨⟨Z643,Z4137,Z643,Z643⟩,Z1404,Z2333,Z3644⟩,⟨(R u80 Z826 80),Z1540,Z2680,Z3899⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3995,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u98 Z1936 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,Z1267,Z2228,Z3465⟩,⟨⟨Z664,Z4154,Z664,Z664⟩,Z1438,Z2363,Z3733⟩,⟨(R u82 Z903 82),(R u80 Z1644 80),Z2762,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3943,(R u65 Z29 65),(R u65 Z29 65)⟩,Z962,(R u98 Z1739 98),(R u55 Z2866 55)⟩,⟨⟨(R u103 Z342 103),Z4021,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1161,Z2086,Z3177⟩,⟨⟨Z557,Z4096,Z557,Z557⟩,(R u82 Z1323 82),Z2266,Z3574⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R Z2537 u117 117),Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3961,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R u40 (R u34 Z1800 34) 40),(R u123 Z2942 123)⟩,⟨⟨(R u1 Z424 1),Z4039,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,(R u34 Z2125 34),Z3321⟩,⟨⟨Z620,Z4123,Z620,Z620⟩,Z1369,Z2311,Z3615⟩,⟨(R u80 Z814 80),Z1525,(R u55 Z2607 55),Z3866⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3978,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1063,(R Z1875 u39 39),Z3007⟩,⟨⟨(R Z484 u2 2),Z4056,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1234,Z2170,Z3432⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,Z1413,Z2342,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),Z1546,Z2693,Z3903⟩⟩,⟨⟨⟨Z261,Z4000,Z261,Z261⟩,(R u82 Z1109 82),(R u103 Z1997 103),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z530,(R Z4074 u117 117),Z530,Z530⟩,Z1280,Z2233,Z3491⟩,⟨⟨Z670,(R Z4158 u117 117),Z670,Z670⟩,Z1447,Z2368,Z3741⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1663 1) 34),Z2794,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3947,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z967,Z1746,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u103 Z346 103),Z4026,(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1179 u95 95) u119 119),Z2094,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z563,Z4100,Z563,Z563⟩,(R u82 Z1331 82),Z2270,Z3581⟩,⟨(R u80 Z755 80),Z1503,(R u34 (R u18 Z2557 18) 34),Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R u40 (R u34 Z1812 34) 40),Z2968⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R u34 Z2137 34),Z3327⟩,⟨⟨Z626,(R Z4128 u117 117),Z626,Z626⟩,(R Z1388 u95 95),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨(R u80 Z818 80),Z1530,Z2630,Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3982,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1075 u117 117),(R u40 (R u34 Z1906 34) 40),Z3015⟩,⟨⟨Z491,Z4061,Z491,Z491⟩,Z1242,(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨⟨Z653,Z4145,Z653,Z653⟩,Z1423,Z2349,Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),Z1617,(R u55 Z2701 55),Z3909⟩⟩,⟨⟨⟨Z302,(R Z4008 u117 117),Z302,Z302⟩,(R u82 Z1121 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z539,Z4078,Z539,Z539⟩,Z1288,Z2250,Z3498⟩,⟨⟨(R Z693 u16 16),Z4162,(R Z693 u16 16),(R Z693 u16 16)⟩,(R (R Z1469 u31 31) u61 61),Z2374,Z3759⟩,⟨Z917,(R u98 (R u65 Z1689 65) 98),(R Z2804 u117 117),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3935 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,Z937,(R u34 Z1719 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u103 Z330 103),Z4013,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u55 Z1136 55),(R u40 (R Z2034 u39 39) 40),(R u123 Z3099 123)⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,(R u18 Z1302 18),Z2256,Z3524⟩,⟨⟨(R u80 Z709 80),Z4167,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1481,Z2435,Z3765⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),Z1780,Z2912⟩,⟨⟨Z406,Z4031,Z406,Z406⟩,Z1191,Z2112,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z590 u16 16),Z4116,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1344,Z2285,Z3591⟩,⟨(R u80 Z807 80),Z1509,(R u98 (R u82 Z2586 82) 98),Z3854⟩⟩,⟨⟨⟨Z147,Z3971,Z147,Z147⟩,Z1032,(R u98 Z1829 98),Z2991⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R u98 Z2154 98),Z3341⟩,⟨⟨Z632,Z4134,Z632,Z632⟩,Z1400,Z2330,Z3639⟩,⟨(R u80 Z823 80),Z1536,Z2670,Z3895⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3987,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),(R u40 (R u34 Z1917 34) 40),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z518,Z4066,Z518,Z518⟩,Z1259,(R Z2218 u111 111),Z3460⟩,⟨⟨Z659,Z4150,Z659,Z659⟩,Z1433,Z2359,Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u55 Z2716 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,(R u98 Z1735 98),(R u55 Z2860 55)⟩,⟨⟨(R u103 Z336 103),Z4018,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u55 Z1148 55),Z2076,(R u123 Z3106 123)⟩,⟨⟨Z551,(R Z4093 u117 117),Z551,Z551⟩,(R u82 Z1316 82),Z2261,Z3559⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z1496 u95 95) u125 125),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z986 18),(R u103 Z1791 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z415 1),Z4035,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1199,Z2117,(R Z3229 u128 128)⟩,⟨⟨Z615,Z4120,Z615,Z615⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨(R u80 Z811 80),Z1515,(R u55 Z2601 55),Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3975,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,Z1852,Z3001⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,Z1228,(R u98 Z2161 98),Z3418⟩,⟨⟨Z645,Z4138,Z645,Z645⟩,Z1406,Z2338,Z3649⟩,⟨(R u80 Z827 80),Z1541,Z2690,Z3900⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3996,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),(R u98 Z1937 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1268,Z2229,Z3467⟩,⟨⟨Z665,Z4155,Z665,Z665⟩,Z1439,Z2364,Z3735⟩,⟨(R u82 Z906 82),(R u80 Z1646 80),Z2773,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3944,(R u65 Z30 65),(R u65 Z30 65)⟩,Z964,(R u98 Z1740 98),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨Z343,Z4023,Z343,Z343⟩,Z1167,Z2088,Z3196⟩,⟨⟨Z560,Z4097,Z560,Z560⟩,(R u82 Z1325 82),Z2267,Z3575⟩,⟨(R (R Z750 u31 31) u47 47),Z1500,Z2538,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R u34 Z1802 34),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z426 1),Z4040,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1210,(R u34 Z2126 34),Z3323⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,(R u123 Z1371 123),Z2320,Z3616⟩,⟨(R u80 Z815 80),Z1527,(R u55 Z2613 55),Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3979,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1071 u117 117),(R u103 Z1880 103),Z3010⟩,⟨⟨Z486,Z4057,Z486,Z486⟩,Z1235,(R (R Z2191 u47 47) u59 59),Z3434⟩,⟨⟨Z650,Z4142,Z650,Z650⟩,Z1414,Z2343,Z3690⟩,⟨(R u18 (R u1 Z836 1) 18),Z1551,Z2695,Z3905⟩⟩,⟨⟨⟨Z262,Z4005,Z262,Z262⟩,(R u82 Z1113 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R u123 Z3068 123)⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,Z1282,Z2240,Z3493⟩,⟨⟨Z671,(R Z4159 u117 117),Z671,Z671⟩,Z1452,Z2369,Z3745⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1666 1) 34),Z2795,Z3925⟩⟩⟩,⟨⟨⟨⟨Z88,Z3948,Z88,Z88⟩,Z970,(R Z1769 u39 39),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z347,Z4027,Z347,Z347⟩,(R (R Z1180 u95 95) u119 119),Z2096,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z564,Z4101,Z564,Z564⟩,(R u82 Z1332 82),Z2272,Z3582⟩,⟨(R (R Z776 u95 95) u111 111),Z1504,(R u34 (R u18 Z2560 18) 34),Z3840⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3966,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),(R u34 Z1813 34),Z2969⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R u98 Z2145 98),Z3328⟩,⟨⟨Z627,Z4129,Z627,Z627⟩,Z1394,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨(R u80 Z819 80),Z1532,(R u123 Z2640 123),Z3876⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R u34 Z1910 34),Z3016⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,Z1247,(R u123 Z2204 123),Z3452⟩,⟨⟨Z654,Z4146,Z654,Z654⟩,Z1425,Z2354,Z3716⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1627 u16 16) u31 31),(R u55 Z2704 55),Z3912⟩⟩,⟨⟨⟨Z305,Z4009,Z305,Z305⟩,Z1126,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z541,Z4081,Z541,Z541⟩,(R u18 Z1290 18),Z2252,Z3503⟩,⟨⟨(R Z694 u16 16),Z4163,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1470 u31 31) u61 61),Z2375,Z3760⟩,⟨Z922,(R u98 (R u65 Z1692 65) 98),(R u63 (R u55 Z2808 55) 63),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3936,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z940,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z332,Z4014,Z332,Z332⟩,(R u55 Z1139 55),Z2064,(R u123 Z3100 123)⟩,⟨⟨Z546,Z4090,Z546,Z546⟩,(R u18 Z1303 18),Z2257,Z3525⟩,⟨(R u80 Z713 80),Z1490,(R u40 Z2446 40),Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3955,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),Z1782,Z2922⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1192,Z2114,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u80 Z596 80),Z4117,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1349,(R (R Z2297 u47 47) u61 61),Z3593⟩,⟨(R u80 Z808 80),Z1510,(R u98 (R u82 Z2587 82) 98),Z3858⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z1037,(R u98 Z1839 98),Z2992⟩,⟨⟨(R u65 Z452 65),Z4049,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,(R u98 Z2157 98),Z3385⟩,⟨⟨Z633,Z4135,Z633,Z633⟩,Z1401,Z2331,Z3641⟩,⟨(R u80 Z824 80),Z1538,Z2678,Z3896⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3988,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),(R u40 (R u34 Z1918 34) 40),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,Z1260,Z2223,Z3462⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,Z1436,Z2361,Z3726⟩,⟨(R u82 Z901 82),(R (R Z1632 u16 16) u64 64),Z2753,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,Z960,(R u98 Z1736 98),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨Z340,Z4019,Z340,Z340⟩,Z1156,Z2077,Z3111⟩,⟨⟨Z555,(R Z4094 u117 117),Z555,Z555⟩,(R u82 Z1319 82),Z2262,Z3560⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1497 u95 95) u125 125),Z2499,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,Z1796,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4036,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1200,(R u34 Z2119 34),Z3317⟩,⟨⟨Z618,Z4121,Z618,Z618⟩,(R (R Z1366 u31 31) u59 59),Z2307,Z3613⟩,⟨(R u80 Z812 80),Z1516,Z2604,Z3863⟩⟩,⟨⟨⟨Z194,(R Z3976 u117 117),Z194,Z194⟩,Z1051,Z1860,Z3003⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,Z1229,(R u98 Z2163 98),Z3420⟩,⟨⟨Z646,Z4139,Z646,Z646⟩,Z1407,Z2339,Z3651⟩,⟨(R u80 Z828 80),Z1542,Z2691,Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3997,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),(R u98 Z1938 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z528,Z4072,Z528,Z528⟩,Z1271,Z2230,Z3488⟩,⟨⟨Z666,Z4156,Z666,Z666⟩,Z1440,Z2365,Z3737⟩,⟨(R u82 Z907 82),(R u80 Z1649 80),Z2776,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z965,(R u98 Z1742 98),Z2898⟩,⟨⟨(R u103 Z344 103),Z4024,(R u103 Z344 103),(R u103 Z344 103)⟩,(R (R Z1177 u95 95) u119 119),Z2089,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z561,Z4098,Z561,Z561⟩,(R u82 Z1328 82),Z2268,Z3578⟩,⟨(R u80 Z751 80),Z1501,(R Z2539 u117 117),Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3963,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),(R u40 (R u34 Z1810 34) 40),Z2965⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1211,(R u34 Z2134 34),Z3324⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,(R u123 Z1382 123),(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨(R u80 Z816 80),Z1528,(R u123 Z2628 123),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1072 u117 117),(R u103 Z1893 103),Z3012⟩,⟨⟨Z488,Z4059,Z488,Z488⟩,Z1236,(R (R Z2193 u47 47) u59 59),Z3437⟩,⟨⟨Z651,(R Z4143 u117 117),Z651,Z651⟩,Z1420,Z2344,Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1552,Z2696,Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4006,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3071⟩,⟨⟨Z532,Z4076,Z532,Z532⟩,Z1283,Z2242,Z3495⟩,⟨⟨Z678,(R Z4160 u117 117),Z678,Z678⟩,Z1455,Z2370,Z3756⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1668 1) 34),(R Z2800 u117 117),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3950,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),(R u103 Z1777 103),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u40 Z363 40),Z4028,(R u40 Z363 40),(R u40 Z363 40)⟩,(R (R Z1181 u95 95) u119 119),Z2097,Z3220⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,(R u82 Z1334 82),Z2273,Z3586⟩,⟨(R u80 Z804 80),Z1506,(R u34 (R u18 Z2561 18) 34),Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3967,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,(R u34 Z1815 34),Z2977⟩,⟨⟨(R u65 Z446 65),(R Z4045 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,(R u98 Z2148 98),Z3333⟩,⟨⟨Z628,Z4130,Z628,Z628⟩,Z1395,(R Z2327 u125 125),Z3633⟩,⟨(R u80 Z820 80),Z1533,(R Z2643 u119 119),Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3984,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),(R u34 Z1911 34),Z3017⟩,⟨⟨(R Z511 u66 66),Z4063,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1248,Z2211,Z3454⟩,⟨⟨Z656,Z4147,Z656,Z656⟩,Z1426,Z2356,Z3718⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1628 u31 31) u64 64),Z2706,(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z308,Z4010,Z308,Z308⟩,Z1129,(R u40 Z2026 40),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z542,Z4082,Z542,Z542⟩,(R u18 Z1296 18),Z2253,Z3505⟩,⟨⟨(R Z695 u16 16),Z4164,(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1471 u31 31) u61 61),Z2377,Z3762⟩,⟨Z926,(R u98 (R u65 Z1694 65) 98),(R u63 (R u55 Z2811 55) 63),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3937,(R u65 Z24 65),(R u65 Z24 65)⟩,Z948,(R u98 Z1731 98),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,(R u55 Z1142 55),Z2067,(R u123 Z3101 123)⟩,⟨⟨Z547,Z4091,Z547,Z547⟩,(R u18 Z1305 18),Z2258,Z3546⟩,⟨Z722,(R Z1494 u95 95),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3956 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u103 Z1789 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4033,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1196,Z2115,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u80 Z598 80),Z4118,(R u80 Z598 80),(R u80 Z598 80)⟩,(R Z1362 u31 31),(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨(R u80 Z809 80),Z1512,Z2594,Z3859⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,Z1038,(R u98 Z1841 98),Z2997⟩,⟨⟨Z455,Z4050,Z455,Z455⟩,Z1225,(R u98 Z2158 98),Z3412⟩,⟨⟨Z634,(R Z4136 u117 117),Z634,Z634⟩,Z1403,Z2332,Z3642⟩,⟨(R u80 Z825 80),Z1539,Z2679,Z3897⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1088 18),(R u34 Z1922 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,Z1262,Z2224,Z3463⟩,⟨⟨Z663,(R Z4153 u117 117),Z663,Z663⟩,Z1437,Z2362,Z3730⟩,⟨(R u82 Z902 82),Z1643,Z2755,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3942,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,(R u98 Z1737 98),(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨(R u103 Z341 103),Z4020,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1158,Z2080,(R Z3123 u128 128)⟩,⟨⟨Z556,Z4095,Z556,Z556⟩,(R u82 Z1322 82),Z2265,Z3572⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z1498 u125 125),Z2511,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3960,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),Z1799,(R u123 Z2941 123)⟩,⟨⟨(R u1 Z423 1),Z4037,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,(R u34 Z2122 34),Z3318⟩,⟨⟨Z619,Z4122,Z619,Z619⟩,(R (R Z1367 u31 31) u59 59),Z2309,Z3614⟩,⟨(R u80 Z813 80),Z1520,(R u55 Z2606 55),Z3864⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3977,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1052,Z1872,Z3004⟩,⟨⟨(R Z483 u2 2),Z4055,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1231,Z2166,Z3427⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,Z1412,Z2341,Z3661⟩,⟨(R u80 Z829 80),Z1545,Z2692,Z3902⟩⟩,⟨⟨⟨Z249,Z3998,Z249,Z249⟩,(R u82 Z1108 82),(R u98 Z1948 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z529,Z4073,Z529,Z529⟩,Z1273,Z2231,Z3489⟩,⟨⟨Z669,Z4157,Z669,Z669⟩,Z1444,Z2367,Z3739⟩,⟨(R u82 Z909 82),(R (R Z1654 u95 95) u128 128),Z2793,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z966,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u103 Z345 103),Z4025,(R u103 Z345 103),(R u103 Z345 103)⟩,(R Z1178 u119 119),Z2091,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,(R u82 Z1329 82),Z2269,Z3579⟩,⟨(R u80 Z752 80),Z1502,(R u34 (R u18 Z2551 18) 34),Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u40 (R u34 Z1811 34) 40),Z2966⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1212,(R u34 Z2135 34),Z3325⟩,⟨⟨Z625,Z4127,Z625,Z625⟩,(R u123 Z1387 123),(R Z2324 u111 111),Z3619⟩,⟨(R u80 Z817 80),Z1529,(R u123 Z2629 123),Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3981,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u117 117),(R Z1903 u117 117),Z3013⟩,⟨⟨Z489,(R Z4060 u117 117),Z489,Z489⟩,Z1239,(R (R Z2195 u47 47) u59 59),Z3439⟩,⟨⟨Z652,(R Z4144 u117 117),Z652,Z652⟩,Z1421,Z2345,Z3704⟩,⟨(R u18 (R u1 Z840 1) 18),Z1606,Z2697,Z3908⟩⟩,⟨⟨⟨Z300,(R Z4007 u117 117),Z300,Z300⟩,(R u82 Z1120 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3087⟩,⟨⟨Z533,Z4077,Z533,Z533⟩,Z1285,Z2247,Z3496⟩,⟨⟨Z690,(R Z4161 u117 117),Z690,Z690⟩,Z1464,Z2371,Z3758⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1669 1) 34),(R Z2802 u117 117),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),(R u103 Z1778 103),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u40 Z372 40),(R Z4029 u117 117),(R u40 Z372 40),(R u40 Z372 40)⟩,Z1182,Z2103,Z3222⟩,⟨⟨Z575,Z4114,Z575,Z575⟩,Z1337,Z2274,Z3587⟩,⟨(R u80 Z805 80),Z1507,(R u98 (R u82 Z2577 82) 98),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3968,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u98 Z1827 98),Z2978⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,(R u98 Z2151 98),Z3337⟩,⟨⟨Z630,Z4131,Z630,Z630⟩,Z1398,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R u80 Z821 80),Z1534,Z2647,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3985,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),(R u34 Z1912 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1251,(R u123 Z2212 123),Z3456⟩,⟨⟨Z657,Z4148,Z657,Z657⟩,Z1428,Z2357,Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 Z2712 55),Z3914⟩⟩,⟨⟨⟨Z317,Z4011,Z317,Z317⟩,(R u55 Z1133 55),(R u40 Z2029 40),(R Z3095 u59 59)⟩,⟨⟨Z543,Z4084,Z543,Z543⟩,(R u18 Z1297 18),Z2254,Z3510⟩,⟨⟨(R Z697 u16 16),Z4165,(R Z697 u16 16),(R Z697 u16 16)⟩,(R (R Z1473 u31 31) u61 61),Z2380,Z3763⟩,⟨Z934,(R u98 (R u65 Z1695 65) 98),(R u63 (R u55 Z2815 55) 63),Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
