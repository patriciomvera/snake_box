import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119856968712216) (lf 155655) (lf 155655)) (lf 35736342749201) (lf 11953940565911115726914) (lf 59930564976683)) (node (node (lf 95118293082253) (lf 1876131) (lf 95118293082253) (lf 95118293082253)) (lf 3288670247) (lf 15906611405) (lf 139104933028053)) (node (node (lf 15944596496403) (lf 1876035) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 118761685926038) (lf 3490079)) (node (node (lf 87421711769739) (lf 15704342630) (lf 87421711769739) (lf 87421711769739)) (lf 1414163272303001642) (lf 123709890977949) (lf 3162467))) (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 123705863954589) (lf 118210990497927) (lf 68727060930637)) (node (node (lf 96216999387275) (lf 117659421818926) (lf 96216999387275) (lf 96216999387275)) (lf 102816082665643) (lf 7584096333) (lf 1693419988130267224)) (node (node (lf 47830836371463) (lf 119860592590926) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827497320616) (lf 119311441764505) (lf 3506479)) (node (lf 8043492070650799079562) (lf 68723839311931) (lf 9298167940976811278492) (lf 3408241))) (node (node (node (lf 110511187435657) (lf 105563719991326) (lf 110511187435657) (lf 110511187435657)) (lf 8265006124671624741008) (lf 1044953874296258696) (lf 1974479)) (node (node (lf 7600842271574581174410) (lf 119859250413626) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879686315) (lf 8929188018558074372242) (lf 139104597410012)) (node (node (lf 14429708439) (lf 131955757547606) (lf 14429708439) (lf 14429708439)) (lf 7852171315) (lf 1794139) (lf 3473729)) (node (lf 121508719763613) (lf 139100906021045) (lf 106994141352965631956762658) (lf 3473789))) (node (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (lf 1482915) (lf 129206509461643) (lf 134706483585203)) (node (node (lf 1812127763) (lf 12885729344) (lf 1812127763) (lf 1812127763)) (lf 1360112928808026126) (lf 16443449557) (lf 3383707)) (node (node (lf 1269787) (lf 128657893703776) (lf 1269787) (lf 1269787)) (lf 1482905) (lf 53332555817045) (lf 3162451)) (node (lf 88521357582479) (lf 175926223011872) (lf 6912794663) (lf 15369109520)))) (node (node (node (node (lf 1204359) (lf 128653061865496) (lf 1204359) (lf 1204359)) (lf 35736342732825) (lf 1679561) (lf 1630361895557480490)) (node (node (lf 918820095555379338) (lf 16107462768) (lf 918820095555379338) (lf 918820095555379338)) (lf 1450153) (lf 1695823) (lf 9150688575524852891828)) (node (node (lf 86321931657363) (lf 1597542) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 1777753) (lf 3260709)) (node (node (lf 120407060603027) (lf 16912449638) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 121510733389981) (lf 3178857))) (node (node (node (lf 10134610055) (lf 10469810204) (lf 10134610055) (lf 10134610055)) (lf 106113677910161) (lf 963883583311200390) (lf 139104396091627)) (node (node (lf 113809185431687) (lf 15369355310) (lf 113809185431687) (lf 113809185431687)) (lf 102816082649227) (lf 1728595) (lf 16712016089)) (node (node (lf 118207768879251) (lf 13825261646) (lf 118207768879251) (lf 118207768879251)) (lf 11289920812058490978322) (lf 136903762043081) (lf 3309875)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 6510321753) (lf 3506545))) (node (node (node (lf 900812294652559497) (lf 117658348077086) (lf 900812294652559497) (lf 900812294652559497)) (lf 417827) (lf 58829979639883) (lf 1695919)) (node (node (lf 97316510998665) (lf 12483084346) (lf 97316510998665) (lf 97316510998665)) (lf 12685025453) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 10330573015638421454868) (lf 123159932829786) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12685058227) (lf 1558296054712582170) (lf 3178821)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 827491) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (lf 1482925) (lf 8634004080183119200394) (lf 134156727763122)) (node (node (lf 5570453523) (lf 131954281152576) (lf 5570453523) (lf 5570453523)) (lf 11745452199) (lf 9003002018649834406036) (lf 3277079)) (node (node (lf 50029859676187) (lf 138553498501216) (lf 50029859676187) (lf 50029859676187)) (lf 2040001) (lf 68725718605909) (lf 3359067)) (node (lf 87971601793174) (lf 12953559201) (lf 62129454243881) (lf 133050571571216)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 53330676293661) (lf 1876173) (lf 130307900137643)) (node (node (lf 43432789811215) (lf 16644333688) (lf 43432789811215) (lf 43432789811215)) (lf 15637749897) (lf 113813011087502) (lf 991335)) (node (node (lf 954862087250813074) (lf 16107724912) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524493969) (lf 53332287348761) (lf 3211559)) (node (node (lf 102815008776339) (lf 138554169589866) (lf 102815008776339) (lf 102815008776339)) (lf 103366643826858) (lf 139103322218701) (lf 3457387))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (lf 123705863938201) (lf 860233) (lf 139104396091565)) (node (node (lf 96217938911371) (lf 133052584837166) (lf 96217938911371) (lf 96217938911371)) (lf 8633913990596238000266) (lf 133605092925651) (lf 68726792364093)) (node (node (lf 10268893319) (lf 136353267253326) (lf 10268893319) (lf 10268893319)) (lf 133603213615283) (lf 123709622493337) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 15101296856) (lf 3252619))) (node (node (node (lf 1812062219) (lf 15369224222) (lf 1812062219) (lf 1812062219)) (lf 1466531) (lf 99740291233316286277107722) (lf 16175177961)) (node (node (lf 792721505079378060) (lf 136351925076026) (lf 792721505079378060) (lf 792721505079378060)) (lf 15906349229) (lf 7852466261) (lf 3227907)) (node (node (lf 10268893321) (lf 128657491050586) (lf 10268893321) (lf 10268893321)) (lf 2007221) (lf 121510733373595) (lf 3293509)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 1876195) (lf 95667175669776))) (node (node (node (lf 7453250302387237781643) (lf 13825761358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1368103) (lf 761933) (lf 68727597867093)) (node (node (lf 10403111059) (lf 13825065027) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 5839151127) (lf 3375389)) (node (node (lf 50029859659795) (lf 16107044965) (lf 50029859659795) (lf 50029859659795)) (lf 12953493657) (lf 68725987057741) (lf 3539291)) (node (lf 1318945) (lf 581699) (lf 136905372803241) (lf 86871619387416)))) (node (node (node (node (lf 873787397950750854) (lf 102265050841116) (lf 873787397950750854) (lf 873787397950750854)) (lf 53330676293649) (lf 47834057990151) (lf 1941613)) (node (node (lf 25840603750407) (lf 105564793733166) (lf 25840603750407) (lf 25840603750407)) (lf 32438747488267) (lf 7583948873) (lf 843863)) (node (node (lf 17044108140563) (lf 16644595832) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 66526963769369) (lf 3326251)) (node (node (lf 120409073901723) (lf 136355683172466) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 139103053652125) (lf 3309933))) (node (node (node (lf 9740205152083120300038) (lf 10603487262) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 123705863905425) (lf 13490512009) (lf 8855504637150434525356)) (node (node (lf 113810124955783) (lf 12482797626) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 120410953375891) (lf 1711436585126035516)) (node (node (lf 118208171532435) (lf 14362124374) (lf 118208171532435) (lf 118208171532435)) (lf 133603213598867) (lf 136904298930329) (lf 3350935)) (node (lf 121506572230797) (lf 106115557187757) (lf 15101264032) (lf 3219847))) (node (node (node (lf 5033385995) (lf 133051511095326) (lf 5033385995) (lf 5033385995)) (lf 434221) (lf 120410282221707) (lf 64329148424243)) (node (node (lf 1543675923) (lf 113262583201856) (lf 1543675923) (lf 1543675923)) (lf 26941189349391) (lf 14564368595) (lf 3350935)) (node (node (lf 14563877013) (lf 138553095848026) (lf 14563877013) (lf 14563877013)) (lf 1466519) (lf 120960977617050) (lf 3342667)) (node (lf 1288047087694594062) (lf 9298010295745849426076) (lf 7047274595) (lf 113259361976336))) (node (node (node (lf 112709673787531) (lf 14631067738) (lf 112709673787531) (lf 112709673787531)) (lf 11745435815) (lf 7315496973) (lf 136905641320661)) (node (node (lf 14161240211) (lf 14630469699) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 119311441748119) (lf 3359007)) (node (node (lf 50031738707987) (lf 16643981413) (lf 50031738707987) (lf 50031738707987)) (lf 16711688361) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 53328528793629) (lf 1630403) (lf 1080992018976014504) (lf 105563317338136))))) (node (node (node (node (node (lf 548871) (lf 123155503644696) (lf 548871) (lf 548871)) (lf 53328528793617) (lf 1646787) (lf 1630362445917470794)) (node (node (lf 112710479126669) (lf 835619) (lf 112710479126669) (lf 112710479126669)) (lf 7046766631) (lf 14832738445) (lf 139104933028021)) (node (node (lf 29139004497941) (lf 1597541) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 972895731106496662) (lf 3522847)) (node (node (lf 102815008792731) (lf 16107044966) (lf 102815008792731) (lf 102815008792731)) (lf 1414163272303001626) (lf 139103053766869) (lf 3309923))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 88521357598865) (lf 118211393151111) (lf 68727060930605)) (node (node (lf 113809185431691) (lf 119858445107246) (lf 113809185431691) (lf 113809185431691)) (lf 102815948431499) (lf 7584096329) (lf 136905641238745)) (node (node (lf 10256777027746147745798) (lf 123159127523406) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8855234388183685070992) (lf 123709622509769) (lf 3522863)) (node (lf 8043618172539944263826) (lf 33539064504349) (lf 9298154428528259072156) (lf 3441009))) (node (node (node (lf 110512261177481) (lf 10603749406) (lf 110512261177481) (lf 110512261177481)) (lf 8265006124671490523280) (lf 1663051) (lf 1974447)) (node (node (lf 7600842271574581174406) (lf 123157785346106) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12684992683) (lf 8929206032956583854226) (lf 139104597409980)) (node (node (lf 14429642887) (lf 133055269191766) (lf 14429642887) (lf 14429642887)) (lf 4094074901) (lf 51133398212635) (lf 3506497)) (node (lf 121506572181645) (lf 103916399599773) (lf 1053967672365564066) (lf 3506557))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 1417385) (lf 129207314768011) (lf 133605898215603)) (node (node (lf 3422740499) (lf 15369502784) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 14564368533) (lf 3211529)) (node (node (lf 17044376608787) (lf 131956428636256) (lf 17044376608787) (lf 17044376608787)) (lf 2039989) (lf 53332555817037) (lf 3342675)) (node (lf 87421577519247) (lf 1441187618913386528) (lf 13208337187768711561254) (lf 9664512016)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 53328528777241) (lf 1745097) (lf 15906726115)) (node (node (lf 918828891648401546) (lf 16241279011) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653513) (lf 1504245711217672206) (lf 9298262528114529304756)) (node (node (lf 117108257235091) (lf 15704342595) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 53332287348821) (lf 3309861)) (node (node (lf 102814874558603) (lf 131957099724906) (lf 102814874558603) (lf 102814874558603)) (lf 103916399648923) (lf 139103053766813) (lf 3211625))) (node (node (node (lf 11208351879) (lf 15369207836) (lf 11208351879) (lf 11208351879)) (lf 123705863954577) (lf 1646665) (lf 139104127639757)) (node (node (lf 96217938927759) (lf 11677777966) (lf 96217938927759) (lf 96217938927759)) (lf 129205167055019) (lf 50033483997203) (lf 136905574121688)) (node (node (lf 87421443301511) (lf 128656685744206) (lf 87421443301511) (lf 87421443301511)) (lf 12550840499) (lf 119311441666201) (lf 3326259)) (node (lf 1286173) (lf 35738221977629) (lf 6510288929) (lf 3539313))) (node (node (node (lf 1138699) (lf 119857371365406) (lf 1138699) (lf 1138699)) (lf 811043) (lf 50033081278475) (lf 131957100495022)) (node (node (lf 6493974569610265067656) (lf 128655343566906) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 6241820755) (lf 3162371)) (node (node (lf 10330573015638421454856) (lf 14630559834) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 16443154611) (lf 1558295504352788506) (lf 3195205)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 860261) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 1335363) (lf 11476885643) (lf 11476885643)) (lf 1876141) (lf 8634058123378647646346) (lf 133605831098546)) (node (node (lf 10134659219) (lf 133053792796736) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 1761367) (lf 3424537)) (node (node (lf 50029725442067) (lf 835685) (lf 50029725442067) (lf 50029725442067)) (lf 1384601) (lf 68725718605853) (lf 3391835)) (node (lf 87971601793166) (lf 12953460897) (lf 66528037642281) (lf 136349106503696)))) (node (node (node (node (lf 1597579) (lf 86871887822876) (lf 1597579) (lf 1597579)) (lf 35736342700049) (lf 1876181) (lf 15772442827)) (node (node (lf 43433863553039) (lf 16912449571) (lf 43433863553039) (lf 43433863553039)) (lf 1400875) (lf 6510207053) (lf 991319)) (node (node (lf 954862087519248530) (lf 16241279043) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751766673) (lf 66526426882073) (lf 3309863)) (node (node (lf 120407194820755) (lf 133057014022256) (lf 120407194820755) (lf 120407194820755)) (lf 103366643826842) (lf 123709890863261) (lf 3506539))) (node (node (node (lf 13356032135) (lf 133051376877596) (lf 13356032135) (lf 13356032135)) (lf 106113677893777) (lf 598025) (lf 132507057627309)) (node (node (lf 113810124955787) (lf 136351119769646) (lf 113810124955787) (lf 113810124955787)) (lf 8633913991695749628042) (lf 118211795902611) (lf 1711436585663037532)) (node (node (lf 118207768879239) (lf 138552290541646) (lf 118207768879239) (lf 118207768879239)) (lf 12550824083) (lf 136903762026649) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 95509714816837451367415836) (lf 123709823844512) (lf 3424633))) (node (node (node (lf 2885804043) (lf 10604036126) (lf 2885804043) (lf 2885804043)) (lf 1859747) (lf 120410416455883) (lf 132506990739632)) (node (node (lf 792721505079378056) (lf 138550948364346) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906218125) (lf 7852499029) (lf 3260675)) (node (node (lf 14563877015) (lf 131956025983066) (lf 14563877015) (lf 14563877015)) (lf 12685058197) (lf 120410684874907) (lf 3342661)) (node (lf 1302559) (lf 139100905906333) (lf 1908965) (lf 102264245534736))) (node (node (node (lf 9887797121270329483274) (lf 14362001443) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 56628003282983) (lf 893005) (lf 68727597867061)) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (lf 26941189365777) (lf 5839052823) (lf 3391773)) (node (node (lf 32437673615371) (lf 16108003440) (lf 32437673615371) (lf 32437673615371)) (lf 16711688373) (lf 53332555702301) (lf 3244381)) (node (lf 18144022470681) (lf 614467) (lf 132506789159081) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 88521357631641) (lf 56630151012359) (lf 68727060930667)) (node (node (lf 43432789794823) (lf 11677491246) (lf 43432789794823) (lf 43432789794823)) (lf 58827831894059) (lf 7584096335) (lf 2039929)) (node (node (lf 17044108140551) (lf 16912449603) (lf 17044108140551) (lf 17044108140551)) (lf 132503030800529) (lf 103972048106303450790821912) (lf 3359023)) (node (node (lf 120409073868947) (lf 138554706460786) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026805) (lf 9298167940976811344076) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 10940039198) (lf 84122371432583) (lf 84122371432583)) (lf 123708011454609) (lf 15638143177) (lf 9298226494919463764140)) (node (node (lf 113811198697607) (lf 13087752250) (lf 113811198697607) (lf 113811198697607)) (lf 7315267629) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 14429642899) (lf 15369683030) (lf 14429642899) (lf 14429642899)) (lf 8929061900174174208146) (lf 136903761928345) (lf 3375425)) (node (lf 121508719730843) (lf 106115557187741) (lf 123709823844512) (lf 3375485))) (node (node (node (lf 5033517067) (lf 136350046027806) (lf 5033517067) (lf 5033517067)) (lf 10773348927599370633250) (lf 129206375243915) (lf 7718330451)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 1360113478899417126) (lf 14832804051) (lf 3482023)) (node (node (lf 14563942553) (lf 15033213024) (lf 14563942553) (lf 14563942553)) (lf 1368215) (lf 120960977551514) (lf 3359055)) (node (lf 1288047087694561294) (lf 9298023808193998979228) (lf 7047274535) (lf 117657408552976))) (node (node (node (lf 95118293049483) (lf 15033172003) (lf 95118293049483) (lf 95118293049483)) (lf 11342766215) (lf 14832738507) (lf 136905641320629)) (node (node (lf 14161436819) (lf 14631329882) (lf 14161436819) (lf 14161436819)) (lf 35737416622097) (lf 119311441649815) (lf 3408159)) (node (node (lf 50031738707979) (lf 16644874360) (lf 50031738707979) (lf 50031738707979)) (lf 1116998272785121432) (lf 123709890978005) (lf 3490145)) (node (lf 18144022437905) (lf 1663171) (lf 1117020815994978472) (lf 13087473688))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369175064) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293663) (lf 1679555) (lf 1630362445917470762)) (node (node (lf 112711552868493) (lf 1335398) (lf 112711552868493) (lf 112711552868493)) (lf 1384615) (lf 15906480269) (lf 139104664330421)) (node (node (lf 46731190542357) (lf 1876163) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 118761685827734) (lf 3178789)) (node (node (lf 120407194837147) (lf 16241279078) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272302936090) (lf 121510733455517) (lf 3342691))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (lf 106113677910169) (lf 927851487757353094) (lf 110016382146554406048989228)) (node (node (lf 87420906365063) (lf 123156980039726) (lf 87420906365063) (lf 87420906365063)) (lf 129205167038635) (lf 7584096273) (lf 16712114409)) (node (node (lf 87421443301523) (lf 13825253454) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497287824) (lf 136904298930391) (lf 3162419)) (node (lf 8043618172539944263818) (lf 68723570860085) (lf 9298167940976408625308) (lf 3457393))) (node (node (node (lf 756688309946753158) (lf 13087522846) (lf 756688309946753158) (lf 756688309946753158)) (lf 319523) (lf 50033081294923) (lf 1925327)) (node (node (lf 7600842271574514024582) (lf 12483076154) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11611234445) (lf 8929206034056095482002) (lf 139104597278908)) (node (node (lf 7895918115861830975622) (lf 136353804124246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852236853) (lf 1558296054712647754) (lf 3522881)) (node (lf 121508719730837) (lf 139100906021037) (lf 1089996469384528034) (lf 3539325))) (node (node (node (lf 10403045515) (lf 12483584058) (lf 10403045515) (lf 10403045515)) (lf 1482921) (lf 8634058124478226456770) (lf 134156727894226)) (node (node (lf 5570224147) (lf 12885737536) (lf 5570224147) (lf 5570224147)) (lf 11879702671) (lf 16443482325) (lf 3244301)) (node (node (lf 17044376608779) (lf 133055940280416) (lf 17044376608779) (lf 17044376608779)) (lf 1581225) (lf 68725987057755) (lf 3539287)) (node (lf 720663361889681550) (lf 175926222913568) (lf 1908841) (lf 128652524994576)))) (node (node (node (node (lf 1597575) (lf 133051108442136) (lf 1597575) (lf 1597575)) (lf 35736342732817) (lf 1876169) (lf 15906726059)) (node (node (lf 1171471) (lf 16241680498) (lf 1171471) (lf 1171471)) (lf 1384585) (lf 13893198023) (lf 9298276040562678857908)) (node (node (lf 99516339658901) (lf 15705071722) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526737) (lf 53332287348809) (lf 3326245)) (node (node (lf 120407060603019) (lf 133056611369066) (lf 120407060603019) (lf 120407060603019)) (lf 103916399583387) (lf 139103322218709) (lf 3359083))) (node (node (node (lf 13355835527) (lf 10469818396) (lf 13355835527) (lf 13355835527)) (lf 123708011454623) (lf 598087) (lf 139104127639725)) (node (node (lf 113810124972175) (lf 128654538260526) (lf 113810124972175) (lf 113810124972175)) (lf 129205167022219) (lf 102158438002440724053245970) (lf 2072701)) (node (node (lf 10671562903) (lf 131955220676686) (lf 10671562903) (lf 10671562903)) (lf 16308936883) (lf 136903762043033) (lf 3359035)) (node (lf 51131384569883) (lf 68723839311925) (lf 1585320401323098144) (lf 3309941))) (node (node (node (lf 1006739467) (lf 123155906297886) (lf 1006739467) (lf 1006739467)) (lf 1368227) (lf 99739700883462732043010058) (lf 1974385)) (node (node (lf 720655664502898824) (lf 131953878499386) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906250925) (lf 7852433491) (lf 3187075)) (node (node (lf 10330573015638421438472) (lf 15369715802) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1548469) (lf 121510733439179) (lf 3227973)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 893029) (lf 86871082516496))) (node (node (node (lf 13624369291) (lf 1597603) (lf 13624369291) (lf 13624369291)) (lf 1876149) (lf 1679437) (lf 2007157)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 792729753094504590) (lf 5973401683) (lf 3244315)) (node (node (lf 50031738724379) (lf 1876070) (lf 50031738724379) (lf 50031738724379)) (lf 2039977) (lf 68725987057749) (lf 3473755)) (node (lf 87971601760398) (lf 106115489988768) (lf 108807751456828358694338600) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 53328528744465) (lf 1026937276964864194) (lf 15772442795)) (node (node (lf 25840603750411) (lf 16912769148) (lf 25840603750411) (lf 25840603750411)) (lf 58827026571307) (lf 7583948877) (lf 942183)) (node (node (lf 954862087519273109) (lf 16241942642) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607917) (lf 53332287332377) (lf 3326247)) (node (node (lf 102815008776331) (lf 136355548954736) (lf 102815008776331) (lf 102815008776331)) (lf 103366643761306) (lf 139103322218653) (lf 3539307))) (node (node (node (lf 7305658333200028598407) (lf 136349911810076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938193) (lf 14564270279) (lf 139104127393965)) (node (node (lf 113811198697611) (lf 138550143057966) (lf 113811198697611) (lf 113811198697611)) (lf 1417261) (lf 133605361361107) (lf 1711436585663037500)) (node (node (lf 14429659287) (lf 119861129461846) (lf 14429659287) (lf 14429659287)) (lf 16308986035) (lf 136904298930377) (lf 3244349)) (node (lf 121506840682651) (lf 95509714830349899516968988) (lf 123709823844512) (lf 3449251))) (node (node (node (lf 5033287691) (lf 128653464518686) (lf 5033287691) (lf 5033287691)) (lf 434211) (lf 113813212455051) (lf 1990771)) (node (node (lf 792721505079361672) (lf 12885450816) (lf 792721505079361672) (lf 792721505079361672)) (lf 8707709976289488486540) (lf 6241820693) (lf 3293443)) (node (node (lf 119307817394325) (lf 133055537627226) (lf 119307817394325) (lf 119307817394325)) (lf 16443220149) (lf 120960977617098) (lf 3211591)) (node (lf 17044242358287) (lf 7084401006900703232156) (lf 1941733) (lf 105562780467216))) (node (node (node (lf 86321394720907) (lf 14362632278) (lf 86321394720907) (lf 86321394720907)) (lf 56628003266567) (lf 630797) (lf 112434528969722038816768052)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 12617969311018801217558) (lf 3490077)) (node (node (lf 50029859659787) (lf 16241279077) (lf 50029859659787) (lf 50029859659787)) (lf 16711590041) (lf 68725987057693) (lf 3318163)) (node (lf 18144022470673) (lf 680003) (lf 136904835670185) (lf 95667712540696)))) (node (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 88521357631633) (lf 98530627489893313900199942) (lf 62129722712141)) (node (node (lf 43433863667727) (lf 13087653934) (lf 43433863667727) (lf 43433863667727)) (lf 58827026554891) (lf 6510206993) (lf 8121131113)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 123709622509781) (lf 3408175)) (node (node (lf 120409073868939) (lf 138555109113976) (lf 120409073868939) (lf 120409073868939)) (lf 35738222026797) (lf 8265136760400524181660) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 95668115193886) (lf 110511187370119) (lf 110511187370119)) (lf 7084274890716363292816) (lf 14564270217) (lf 9298240007367613317292)) (node (node (lf 113811198828687) (lf 113262180548666) (lf 113811198828687) (lf 113811198828687)) (lf 7315365933) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 10671546503) (lf 14362132566) (lf 10671546503) (lf 10671546503)) (lf 1482805) (lf 9150562459341049888920) (lf 3408193)) (node (lf 103914654638229) (lf 139101174472891) (lf 1859683) (lf 3391869))) (node (node (node (lf 9597722763) (lf 138549069316126) (lf 9597722763) (lf 9597722763)) (lf 1384611) (lf 129207314800843) (lf 7718199347)) (node (node (lf 3422724115) (lf 119859653066816) (lf 3422724115) (lf 3422724115)) (lf 1360113478899417102) (lf 16443416787) (lf 3514795)) (node (node (lf 14563877001) (lf 15369764960) (lf 14563877001) (lf 14563877001)) (lf 11946737814) (lf 120410617757850) (lf 3457359)) (node (lf 88521357615255) (lf 1581121) (lf 6913024071) (lf 119856431841296))) (node (node (node (lf 112710479093899) (lf 15033720928) (lf 112710479093899) (lf 112710479093899)) (lf 11745419399) (lf 15906480331) (lf 139104664576213)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 118211661586583) (lf 3440927)) (node (node (lf 85232590957988797898440714) (lf 16912449637) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1531963) (lf 123709890977997) (lf 3514795)) (node (lf 35736342749209) (lf 1728707) (lf 1925227) (lf 113259898847256))))) (node (node (node (node (node (lf 1138823) (lf 10201382936) (lf 1138823) (lf 1138823)) (lf 18143888220177) (lf 1745091) (lf 1630362445917274154)) (node (node (lf 112711552966797) (lf 15704809578) (lf 112711552966797) (lf 112711552966797)) (lf 11342766217) (lf 1062970472097464460) (lf 9298276040563618513076)) (node (node (lf 46732801155093) (lf 835651) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 118211594469526) (lf 3195173)) (node (node (lf 102814874558611) (lf 16643981414) (lf 102814874558611) (lf 102814874558611)) (lf 1414162721943142426) (lf 139103053766861) (lf 3359079))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 123705863954585) (lf 963880284776317062) (lf 110016824881924623227781164)) (node (node (lf 96216999387271) (lf 11677769774) (lf 96216999387271) (lf 96216999387271)) (lf 129204227498123) (lf 12396716463577138528272) (lf 16712114393)) (node (node (lf 10268893331) (lf 15369617486) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 123709622509721) (lf 3277107)) (node (lf 8043618171440365453450) (lf 68723570860077) (lf 1843297) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 113260301500446) (lf 900812294652502150) (lf 900812294652502150)) (lf 352291) (lf 58829979623499) (lf 1925295)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 1744981) (lf 139104060407996)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 1482931) (lf 1558296054712647706) (lf 3547567)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 1876069) (lf 3383707))) (node (node (node (lf 11476787339) (lf 12885426211) (lf 11476787339) (lf 11476787339)) (lf 1876137) (lf 8043708269824413548682) (lf 134156727894194)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 96218744414351) (lf 14832803989) (lf 3211543)) (node (node (lf 32437673631771) (lf 136354475212896) (lf 32437673631771) (lf 32437673631771)) (lf 1581209) (lf 53332555816989) (lf 3277145)) (node (lf 720663361889681550) (lf 1441187618913386528) (lf 62129454243913) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 53328528777233) (lf 1745101) (lf 130307900334251)) (node (node (lf 25840603766799) (lf 16643981347) (lf 25840603766799) (lf 25840603766799)) (lf 1908905) (lf 13893165199) (lf 991347)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 66526963769431) (lf 3162407)) (node (node (lf 120409073885339) (lf 136355146301546) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 123709890928797) (lf 3391851))) (node (node (node (lf 11208417415) (lf 128653330300956) (lf 11208417415) (lf 11208417415)) (lf 88521223381137) (lf 729161) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 131953073193006) (lf 113811198713999) (lf 113811198713999)) (lf 8633859947400709554314) (lf 120410953392339) (lf 68727329235005)) (node (node (lf 118208171548823) (lf 133054732320846) (lf 118208171548823) (lf 118208171548823)) (lf 102816485367955) (lf 136904298930389) (lf 3391803)) (node (lf 85837127537679366701088780) (lf 68723839311917) (lf 123709890961569) (lf 3342709))) (node (node (node (lf 2885787659) (lf 10604027934) (lf 2885787659) (lf 2885787659)) (lf 1400995) (lf 99740291179273090748661770) (lf 1657386792527921200)) (node (node (lf 792713258540826760) (lf 133053390143546) (lf 792713258540826760) (lf 792713258540826760)) (lf 12684992653) (lf 5704933397) (lf 3195139)) (node (node (lf 10805780631) (lf 14630568026) (lf 10805780631) (lf 10805780631)) (lf 1482901) (lf 121510733439131) (lf 3260741)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 958565) (lf 10939924496))) (node (node (node (lf 13624500363) (lf 13825064995) (lf 13624500363) (lf 13624500363)) (lf 1026919682631073954) (lf 630859) (lf 68727597867123)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 5973401623) (lf 3277083)) (node (node (lf 32437673615379) (lf 15705350250) (lf 32437673615379) (lf 32437673615379)) (lf 2039961) (lf 53332555767837) (lf 3490139)) (node (lf 87421510402190) (lf 1597507) (lf 136905372803273) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 95667980976156) (lf 1597587) (lf 1597587)) (lf 53330676293657) (lf 1630279) (lf 1062978719843958954)) (node (node (lf 43432789794827) (lf 102266258800686) (lf 43432789794827) (lf 43432789794827)) (lf 58827831877675) (lf 6510207049) (lf 942167)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 53332287234073) (lf 3244331)) (node (node (lf 120407194820747) (lf 138554572243056) (lf 120407194820747) (lf 120407194820747)) (lf 102816283967642) (lf 139103053717661) (lf 3244397))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 123708011454621) (lf 15638012103) (lf 9298240007368016167116)) (node (node (lf 96217938911367) (lf 105565599039546) (lf 96217938911367) (lf 96217938911367)) (lf 7315234859) (lf 133605361377491) (lf 1711436585662906428)) (node (node (lf 10671546515) (lf 123159664394326) (lf 10671546515) (lf 10671546515)) (lf 16308920467) (lf 123709622395033) (lf 3277117)) (node (lf 121506572230805) (lf 106115557187765) (lf 15101296800) (lf 3187075))) (node (node (node (lf 2885902347) (lf 131951999451166) (lf 2885902347) (lf 2885902347)) (lf 434217) (lf 129207314784459) (lf 7852679219)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 7852433429) (lf 3326211)) (node (node (lf 10268876937) (lf 136354072559706) (lf 10268876937) (lf 10268876937)) (lf 1466535) (lf 990912328639266970) (lf 3162443)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 2007269) (lf 13087408144))) (node (node (node (lf 95117487743115) (lf 14630469667) (lf 95117487743115) (lf 95117487743115)) (lf 10847144904496058220550) (lf 7315628109) (lf 139104933028083)) (node (node (lf 12013756563) (lf 14362894422) (lf 12013756563) (lf 12013756563)) (lf 26941189333009) (lf 119311441748167) (lf 3522845)) (node (node (lf 50031738740763) (lf 16242221170) (lf 50031738740763) (lf 50031738740763)) (lf 12953395353) (lf 68725718556701) (lf 3375457)) (node (lf 35736342749213) (lf 811075) (lf 1117024664621449384) (lf 102264782405656)))) (node (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (lf 106113677910173) (lf 118211393167559) (lf 62129722712109)) (node (node (lf 87420906365067) (lf 113261375242286) (lf 87420906365067) (lf 87420906365067)) (lf 90068884532266470469812234) (lf 7583948817) (lf 8121131097)) (node (node (lf 47830836371475) (lf 117661569302606) (lf 47830836371475) (lf 47830836371475)) (lf 7084346957107568115856) (lf 136903762043093) (lf 3457327)) (node (lf 6862900449933387776138) (lf 35738222026781) (lf 9298167940976811344028) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 8265006124671624773784) (lf 15638012041) (lf 1974507)) (node (node (lf 7600842263877932630150) (lf 117660227125306) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315234829) (lf 8043744303020015894674) (lf 139104127525053)) (node (node (lf 118208171532423) (lf 128657222615126) (lf 118208171532423) (lf 118208171532423)) (lf 4094074931) (lf 9150593986187708924056) (lf 3440961)) (node (lf 103914654638221) (lf 103916399665309) (lf 63229100089443) (lf 3416479))) (node (node (node (lf 10403029131) (lf 11677319203) (lf 10403029131) (lf 10403029131)) (lf 1417379) (lf 120410416439435) (lf 134706483716307)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (lf 1360113478899384334) (lf 14832836821) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 15033221216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581237) (lf 1810525) (lf 3211601)) (node (lf 88521357615247) (lf 175926223011888) (lf 6913024039) (lf 123154966773776))) (node (node (node (lf 112711552835723) (lf 1335397) (lf 112711552835723) (lf 112711552835723)) (lf 783718705347707014) (lf 13758980237) (lf 139104664576181)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 62125695688721) (lf 118761685926086) (lf 3473695)) (node (node (lf 87421711769747) (lf 16913309820) (lf 87421711769747) (lf 87421711769747)) (lf 33539064422427) (lf 139103322218715) (lf 3539297)) (node (lf 53328528793625) (lf 1859779) (lf 59930565173291) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22624cfc4b709fd 0x1f524d0c2ff0612 0x26864d087d105fa 0x259c4d1c49b1261) (w 0x1f1c3c349a5932a 0x1be63e386f88f0f 0x146440349a78e76 0x26ae3e3873a9353)) (q (w 0x202a4d6c9a707c5 0x26be4ca89630a32 0x8144d8c17703ad 0x26ce4ab885b11a2) (w 0xf943a2c6df0e89 0x261c4d4895e936b 0xf9436e87429353 0x5841c949b78e02))) (q (q (w 0x1ece3da87b29373 0x10524ddc1771185 0x1f1c38d49bd8a56 0x253c0bb88c8937f) (w 0x270e37c87769383 0x1f8a396c7c70e59 0x1f324e2c983094a 0x1c2a4e3c857094a)) (q (w 0x100412d87510eea 0x272e4d5871a9393 0x1e7a4e6c45d0aa9 0x1b7c38149cf8f8e) (w 0x274625287ea8e07 0x20c24e9c2fd07c9 0x1bfa4eac9530ace 0x20c24ebc71f0f4e)))) (q (q (q (w 0x9c41ae49d9873e 0x2776099850493b7 0x277e34886931279 0x277c4c386991289) (w 0x278e0bb81d893c3 0x1a4c45049e5840a 0xc9416a49e79166 0x19c05a80a300ba)) (q (w 0xb72192c01104de 0x8043ef49e98536 0xce400c49eb840a 0x8ac0f649ed84a2) (w 0x27c6348894e93df 0x1c14392c7b70e49 0x7ba4f9c25b0652 0xd4434649f58282))) (q (q (w 0x19cc1d286b493ef 0xbe42f5864e93f3 0x27f6012804693f7 0x7624ffc03304fd) (w 0xe644dc4a0193ae 0x1cec37f83e103b2 0x1c6c38f86e10db6 0xb0c16386c28e37)) (q (w 0x280e396873a9373 0xe84502c3e10702 0x8b40f64a07840a 0x1dcc3d8874c9413) (w 0x19a22bcc5790802 0x269c0ed47738cee 0xdc41374a0b87c6 0x283629b85b886e3))))) (q (q (q (q (w 0x283e3de87bf0ef1 0x7b2508c5390b71 0x4bc0f44a13825e 0x285e41e88a1142b) (w 0x6250cc12d03d1 0x1dea50dc8f710ea 0x28763a1877b8efa 0x1cf23aec7a70eb9)) (q (w 0x6250fc7bd0f7e 0x1da2510c189031a 0x28963bb8a238f8e 0x1cba513c6dd0e61) (w 0x28ae37d8a298f7e 0x62513ca270edd 0x1eea43cc8fb10f2 0x247400c4a2d9446))) (q (q (w 0x21a400c4a2f912a 0x23fc00c486991ae 0x219400c487d90fa 0x163420a48659176) (w 0xddc1b84a318b22 0x161c229855a86e3 0x26f629089bc9467 0x1c7a51ac57f0b6d)) (q (w 0x1d0416f871f8db6 0x175c1ea86c2946f 0x28e6135826d0baa 0x68e0d2800f0345) (w 0x69646c86491131 0x28ee0098017033d 0x220620a88810031 0x28f61fd83fd0aa9)))) (q (q (q (w 0x1b0251fc3270705 0x1c8a520c5d50bae 0xc2c1f647238dbe 0x161c20a4a43879a) (w 0x1ef63df87bc948b 0x259a36ec6dd0e01 0x7aa380c9370d26 0x29260ca8a478166)) (q (w 0xdc64bf889506e1 0x21d649d887504dd 0x1b0a525c7490801 0x9ba526c5d50bae) (w 0x1c3244ac97f112a 0x7aa36cc25b0db2 0x4940f4470d8162 0x199a527c19112ff))) (q (q (w 0x294e2e88a518bae 0xf8a52ac067072d 0x12e42804a57943a 0x296e059886894b3) (w 0x2976126825106b9 0x65452fc0b103dd 0x296e52d88d894c3 0x298e1fc83fd0a0d)) (q (w 0x199a532c0bd03dd 0x28dc1f14a678cee 0x29ae0c981e894d3 0x1ddc3adc7c70eb5) (w 0x29be3df876a94db 0x16da538c6770d55 0x1d7437f4a739462 0x29de18a83ec94eb)))))) (q (q (q (q (q (w 0x7140894a79879a 0x109a0e2c35309ce 0x1a4c49d442787f2 0x117c2aa4a7b92f6) (w 0xe841cf883694fb 0x23241cf882c94ff 0x20cc1cf88ce9503 0x205c1d888b49507)) (q (w 0x2a1e4db81da950b 0x2a26430889d0031 0x29765318a5d0031 0x3b427381b70225) (w 0x23cc438801881db 0x17442eb86648227 0xb7c4eb81da90e3 0x2a3625985009517))) (q (q (w 0x250a547c24d04fd 0x20b2548c6990d2a 0x2a4e464885302ce 0x2a561db832b0721) (w 0x252254bc6db0f49 0x2a6641389690ad6 0xe1254dc7c70f19 0xf9254ec3a90536)) (q (w 0x28dc1f24a9f85f6 0x193c4e7878c9543 0x86c0f449cf8c0a 0x1e32552c12f1547) (w 0xa2418f478d9356 0x2a9e2118034863f 0x1102554ca1f07c1 0xd341ec4aab851e)))) (q (q (q (w 0x4fc09c801887b3 0x2abe2ea863a955b 0x2ac61a3834d0725 0xe0a559c73b07c1) (w 0x1b2a55ac3e11406 0x143828ab78f6e 0xa5414e8ab984b6 0x2af614d82e09577)) (q (w 0x2afe16e89cb07c5 0x1b2e36686cb0009 0x21f2366c66d0d69 0x280c1f14ac18326) (w 0x2b1616082b09587 0x1cbe39787bf0e39 0xf82563c4db0b49 0x280c1c24ac99406))) (q (q (w 0x234414d88b29407 0x1b7e36f87329597 0x171612985d10b89 0xe0c399c72d0f75) (w 0x2b3e05c81ec959b 0x1d02568c4a51259 0x1b0236dc7a50db6 0x129442b47a58c52)) (q (w 0x29162c18a4495a7 0x13843444ad58aaa 0x2b660cd855895af 0x181a56dc7a70f21) (w 0x1efc3c74add8536 0x2b7e27286c68f1f 0x2b861fd83fd0ab9 0x1d863a487b70ec1))))) (q (q (q (q (w 0x1d243abc7b70ead 0x2a22226c401089a 0x1f9a571c0b9017a 0xbf4572c8af05f6) (w 0x26845724ae785ae 0x2ba630d86b895cb 0x140420f851d0829 0x107c2824aeb8a0e)) (q (w 0x136c2d84aed8a46 0x127c4744aef89b2 0x2bce25b855c95e3 0x105257ac285151d) (w 0xea440d4af78afa 0xbc019850695f3 0x2bf626f841495f7 0x2bfe01580330921))) (q (q (w 0x296e46c80b914b5 0x23a4580c49f0fa9 0x147429184149607 0x2c1e16483d4960b) (w 0x1052584c4230a0d 0xc9c1ae4b0b8a6a 0x2c3e131837a961b 0x1052588c29b116d)) (q (w 0xd443454b1389b6 0x15ec57b4b158d56 0x1aac14785f8962f 0x2c6e57a835c9633) (w 0x2c7609b81e901ee 0x1fce3fd87f30031 0xfb258fc5250b71 0x1eec35c4b21869a)))) (q (q (q (w 0x2adc3a446e18dc2 0x170a3a4c401000a 0xd543464ab78c8e 0x97400c4b238d7a) (w 0x1aac2eb8b1484bb 0x2c9e04f81ea964b 0x1b02594c335072d 0x5b44114b2b89c2)) (q (w 0xbec44f4b2d926a 0x2cbe57286410fb2 0x2cc604f822b03d5 0x2cce35e835507b5) (w 0x10522e1c5d10b85 0x16b2021c2670086 0x103c2d04a5794ae 0xcd41ae459f8b3e))) (q (q (w 0x2cd625b85008b43 0x19924eec9bd13b9 0x12d42ac8b3789ca 0x2cee1138a4e9673) (w 0x1aaa59ec57f0d89 0x12fc2fac5f50a52 0x1aaa59fc4db082a 0x10d42804b41851e)) (q (w 0x120c0674b438a0e 0x2d1e4e185ac968b 0x5842af8b4983ae 0x2d2e25b8af30aaa) (w 0x2d362ae847b0ab1 0x19aa5a7c11d03ad 0x1efc37d4b51866a 0x2d56515838496a7))))))) (q (q (q (q (q (q (w 0x14025abc167169e 0xb443604b598a4a 0x1554036846896b7 0xec41f04b5d8ab2) (w 0xd2c330868896bf 0x18ee240863a96c3 0x1da25b1c1990725 0x180a370c5450dc2)) (q (w 0x10e40234b658c36 0x2d9e1468439804e 0x26c45a9cb530ed5 0x10525b4c1770a92) (w 0x2c2a298c5370a62 0x5a42a44b0b8a5e 0x1e9c3b64b6b8892 0x18242a287918f22))) (q (q (w 0xd541c847a78892 0x59c0eb4b6d8696 0x1f240fa87ee96df 0x344011804696e3) (w 0x15942a44b7381aa 0x2dde51285ac96eb 0x88c0f64b798a8e 0x2df619a866696f7)) (q (w 0x7925bfc18503d5 0x22ba0f2c09f0446 0x60440b4b818936 0x2e0e0ff820b107a) (w 0x22aa5c2c2ad1651 0x2e264598b878d22 0x3325c5c5190b59 0x1a644504b8d80ea)))) (q (q (q (w 0x2e460ff87f4971f 0x16b25c9c6911165 0x3c458d4b958ef2 0x1d4e3a98400972f) (w 0x1ae25ccc0b303dd 0x85c1f08b9b943e 0x13942d84b9d8742 0x8e42dc4b9f89c2)) (q (w 0xe0c39986b89743 0x640ce88970752 0x205c0b0832701ee 0x2886430889d1442) (w 0x2d7a5d1c9c303ad 0x2e9e3bf8ba58e8a 0x205a5d4c49b113d 0xc42804bab8752))) (q (q (w 0x1a644554bad89fe 0xea41c14baf9142 0x2ece1c888969763 0x16da5dac3990752) (w 0x19145d44bb783e2 0x2eb421284fe9753 0x2ea65d488ae9773 0x16c25ddc5251631)) (q (w 0x2efe5c78bbd8a4a 0x2ece1cc83a11765 0x225a5e0c36f0fe9 0x12042d84bc3872a) (w 0x19ec1968666978b 0x2f262888bc0978f 0x10023a6c74d0801 0x1d3e3ce874f0942))))) (q (q (q (q (w 0x185a5e5c3550725 0x3a42a3445b88b6 0x2f3e33b86c0979b 0x4a45c8cb911079) (w 0x22744308019155a 0x14943228bb8955b 0x2ea644e8ba9114a 0x22625e8c177070d)) (q (w 0x16e42c9822d150a 0x2ea45d74bd38b62 0x115c2be85549753 0x19ec196866897ab) (w 0x2f660bb854897af 0x13fc28381350a7d 0x1d463a8840097b7 0x1a325eec4570aa9))) (q (q (w 0x2f7e332866b0696 0x16e25d4cba91711 0x14945dc4be1845a 0x2ea631f8ba897c7) (w 0x1dba3b0c7610801 0x6742ae476f8efa 0x26ae4d5876897cb 0x18fc5c04be787c2)) (q (w 0x13a608784e897d3 0x16b25f5c51d1771 0x16343604ba7974e 0x159436088b497db) (w 0xc9c1c04bef8abe 0x2fce0b0854697e3 0x7b25fac7330d6d 0x2e3a5fbc1e900ca)))) (q (q (q (w 0x197c5c388b31776 0x18fc4558ba91152 0xd74142827e97f3 0x19845dd8b9284ff) (w 0x1f425fdc8a91156 0x2a1404888990476 0x1eec37d86b703b2 0x1da43b587c70f7e)) (q (w 0x22d440b81690a8e 0xcc13f476983e2 0x20f40a0850506ba 0x12a443085b90ed2) (w 0x10542c885930abe 0x19b4454889d0962 0x228c5d78bfb0cce 0x2ea431f8645113e))) (q (q (w 0x14945c4427f97f2 0x76213fcbaf04fe 0x14945c947698122 0x22ac5d7827f0b62) (w 0x9fc25b8b8e84ff 0x171213fc8ab1752 0xa1c4fe45c587fe 0x170e12985c28ed7)) (q (w 0x12fa19dc2510675 0x175c34444bf87fa 0x1a2e2eb868a8d13 0x130a214c3f90851) (w 0x93c15844c387fa 0xabe12782ae8563 0x1302233c3fb08cd 0xff426244c187fa)))))) (q (q (q (q (q (w 0x10961fc8424898b 0x27da343c5d70d0d 0x175c34647c78bae 0xace12782b28d1b) (w 0x18e2235c3fb08d5 0xfec23446398baa 0x11961fd846488d3 0x17e22fbc5d30bed)) (q (w 0x175431e45f98ba6 0x18de2ea86368c7b 0x2b922fdc5d30bf5 0x2cc571486187ba) (w 0x27f62eb8ad693ef 0x2ada562c24f1589 0x175c5b04ab784a6 0x2b8e2728b2295af))) (q (q (w 0x11424ffc24d13fd 0xfcc227445187e6 0xa7e123829e889f 0x19d22f6c5cb0bd9) (w 0x92419446758b9e 0x189e2e686268653 0x12b2312c5cd0c49 0x91413b44ad87ea)) (q (w 0x10761f8841c84ef 0x2cba125c24b0b81 0x9244f945c187ba 0x2b965318aea93e7) (w 0x2cfa55dc2471575 0x1b540024aeb84ce 0x1b5e36b80048dab 0x12367c6cf0009)))) (q (q (q (w 0x1b4c00246d18da2 0x1b4e382825a800b 0x96a382c70704b5 0x1c2c12d47078e12) (w 0x10063a5840084b7 0x1baa379c7bf0de5 0x1df437a46eb8f6a 0x1bde3a386f68deb)) (q (w 0x1c3a384c7b70f01 0x1ee4367470b8f6e 0x1c163dc87048d9f 0x1b42200c7b90801) (w 0x1ec43a646d18f62 0x163ce80048e1f 0x1b52383c79d0e0d 0x1dd43a846d58eea))) (q (q (w 0x1c5639c87148e8f 0x1caa38cc7390e31 0x1ce436b472b8e72 0x93612680188daf) (w 0x62130c2610031 0x93c00c425384a6 0x9461288018849f 0x6212fc25f0031)) (q (w 0x21fc00c473990d6 0x1d3641d80188e97 0x623a8c8850031 0x222400c4775911a) (w 0x1e0640a80188efb 0x623cec8910031 0x1f3c00c47b1910e 0x2e005826e8033))))) (q (q (q (q (w 0x9ba008c01104dd 0x21b41374015802a 0x17241fb824a84df 0x1ed61ff85c28497) (w 0x2b5a3dbc5d1156d 0x175c57147b989ba 0x94e1ff82528f7f 0x1d2a39cc3ef0e71)) (q (w 0x2414137474b9206 0x1d36422874c84df 0x1dd23a8c9090ea1 0x24443be4775922a) (w 0x1e0640f87808efb 0x1ec23cec9190f39 0x1f5c00c47b1921a 0x1f3e0f98b568033))) (q (q (w 0x226240ac3fd15d5 0x5b45d8483b86d2 0x21b62e1866490d7 0x2e7c43fc27f113a) (w 0x2bbc44e88a9082a 0x221644e88a9082a 0x2a3a443c7330d69 0xac1ae4889804a)) (q (w 0x440058250911b 0x240e1cf83e09123 0x164c2a3816d102d 0x14945c7490d8abe) (w 0x1d145af883a956f 0x227c22485450ee2 0x157c2dc81f10c82 0x12a42d88593102e)))) (q (q (q (w 0x2c642d88a31116a 0x22b4442889d1152 0x2e2443f8ab704fe 0x225a41dc8a31156) (w 0x1b7c435887f866a 0x19dc45a88a30f8a 0x22742e1866b064e 0x2b5e13f883b1712)) (q (w 0x2b5c35b83a910fd 0x19b42af8593102e 0x20ec5c48677116a 0x9fc44e85c30cd6) (w 0x22ac55b85b1110a 0x2eac35b487f9712 0xaba56bc55f0b26 0x3d458d4ae380d6))) (q (q (w 0x2f841ed4aeb8012 0x2ca41c9883d0586 0x2c8e40b816102d2 0x2ed41c9806b0341) (w 0x1eec35b839917a6 0x2c8e59185471446 0x2cbe1c982c3055d 0x3c07c8b3f872e)) (q (w 0x12a44518b2316af 0x164c40b855f116a 0x1eec511890c9647 0x228c591889715ae) (w 0x181a486c8b50952 0x24342d84ad786fe 0x22145c4867b0cee 0x21fc330866d04fe)))))))) (q (q (q (q (q (q (q (w 0x2adc5c4427f9076 0x2e4a13fc8ab04fe 0x15f441dc8ab177e 0x243622c855a90ff) (w 0x9fe442887f04fd 0x19aa43fc4db166d 0x762442c66709ba 0x7aa55bc48b14ea)) (q (w 0x2d4c2a54b2382c2 0x1b141688638966f 0x1b625cfcbed16c3 0x28b42a44bab875e) (w 0xea42b5816d0d72 0x4f409b82529763 0x2efe1e583ec976b 0x12fa5e9c56b16d5))) (q (q (w 0x3ec25f4bf981ea 0x2ff62de866a97f7 0x73407583530221 0x16da075c1e90392) (w 0x30062c98bff846a 0x2a22601c067055d 0x301600880150016 0xc9c603c4a90cd1)) (q (w 0x302e00481a69813 0x2ff619384a917f9 0x2a22606c3bd0d8d 0x2ca2607c13b0286) (w 0x2ef2597c335165e 0x1ef435b4c118afa 0x30563a283e09827 0x1ada60bca2d0a8d)))) (q (q (q (w 0x1a3c4594c19943e 0x186c22486e09837 0xdcc1bc8c048dc3 0x2d4c2a34c1d9152) (w 0x22c434a88aa983f 0x1ada611c27f1843 0x1d742454c17982e 0x1f143a283e6984b)) (q (w 0x21ac32c854687cf 0x269c1f04c278d6e 0x1e62615c1d71853 0x7b2616c6250e8e) (w 0x1b45444c2f814a 0x2eb42aa855901e2 0x89c5094c318a02 0x188c31089c89427))) (q (q (w 0x188e3de86b48c43 0x30ce18a83b907d9 0x1b0261ac16103ad 0x15625b0c68116c2) (w 0x12a42804c3782c2 0x15ac0b68c269873 0x5a42b58546984f 0x30f61b283229877)) (q (w 0x1a22575c0fb15d5 0xb42834c3f86aa 0x1b0461f86c69883 0x180c15b8626987f) (w 0x30164548c049887 0x12b2622c21114ad 0x11242a247618ec2 0x31260978500988f))))) (q (q (q (q (w 0x312e2cb85990829 0x13a633e84b109d1 0x2caa626c6d90f35 0x30fe61f8b2b89be) (w 0xf82627c2170fe9 0x186c3594c51842e 0x13fc07a84c298a7 0x12a42a34c558a0a)) (q (w 0x285c624816118af 0xc741f64c59907a 0x1f4440b83cf18b7 0x85c10a820b1132) (w 0x12c43324c5d83e2 0x4d42824c5f8cfa 0x19fe33f866698c3 0x332631c47d08d1))) (q (q (w 0x4cc5c84c6588fe 0x1412556caad027e 0x12dc6184b91882e 0x319e50785ac9863) (w 0x28742d64c698d6e 0x6345794a1d87c2 0x674231855a98d7 0x31be336866698db)) (q (w 0x31c61cb83c5055d 0x3112639c3bd0729 0xd543464c45873e 0x31de0c5839498eb) (w 0x42407e4c79855a 0x31f628485b298f7 0x2d5a63fc6190ca5 0xc1c1ef4b5781f6)))) (q (q (q (w 0x1adc33986710c42 0x148c2dc46218d72 0x19ce234855a8ce3 0x279a637c5bd18dd) (w 0x307c0eb49e78a46 0x46c04b8ab8983f 0xae41d583070232 0xf841f281d703b2)) (q (w 0x1052640c7450e06 0x1f42641c5890b0a 0x2ab43fa809f042a 0x20f40f48a1703d6) (w 0x141250bc1f11142 0x18bc3604c858842 0xd741a3833a990f 0x14a428f84149913))) (q (q (w 0x14ec29984149917 0x11463ac84508a67 0x2c5229dc4e51629 0xf823acc40b0bde) (w 0x6242ac4c8d8742 0x32461d083e2991f 0x1b1a5c0c62f1701 0xd72649c62d078a)) (q (w 0xd543454c958666 0x18b41e986c6992f 0x313e62788989933 0x16c2611c40b1845) (w 0x289c2a34c9b8abe 0x17e4132868a993b 0xf441e98c04993f 0x328e1d08a569943)))))) (q (q (q (q (q (w 0x13fa652c6a70ccd 0x1ada5d4cba9086e 0xa941c84aa99552 0x12f43354ca7866a) (w 0x2fa65f488a49953 0x225c10b83a117cd 0xcd4655c8990a8a 0x199433383690952)) (q (w 0x32b62b28b891842 0x18cc657c3170ca5 0x1fd43538cac9963 0x170c2248b890a5a) (w 0x22d45d788ad113a 0x205a656c8a517d2 0x157c2b386c51942 0x29bc62e8b949967))) (q (q (w 0x12a428485450c96 0x32d45c08bee996b 0x122444e85c30cca 0x14b43fa88ad0892) (w 0x19dc454889d1916 0x32b45d78c211712 0x1fd25c0c8a517d2 0xda425483351956)) (q (w 0x3084332866706de 0x170c35285651712 0x22b42248b89113a 0x32ae160865297df) (w 0x225c19a8bb3058e 0x226410b8aa90742 0xdbc1b48c050fea 0x19ec24d88af06da)))) (q (q (q (w 0x2e2461086ab0cda 0x2fbe45a8bef0aca 0x205c1e682111131 0x32861a68ca1180a) (w 0x1dc462e83991829 0x15143fa88990d86 0x12a41b783690c5e 0x170c62f8665082a)) (q (w 0x227424d88af0bde 0x1aac45684491152 0x2e246108bef0cee 0x19dc5a08cb3175e) (w 0x2e246108b8117de 0x21b25c0cbe9114a 0x15525f7c89d0d46 0x301262ec48108fa))) (q (q (w 0x194c3e8831b1962 0x22bc436867b093a 0x322c62e8bef0936 0x12dc44e88a91712) (w 0x161c5e7486d9842 0x22944368bae97df 0x21b65c088a317d2 0x322a165c2cb03a1)) (q (w 0x2ee2656c4b718ba 0xd643354cb5886e 0x12dc28085c3196f 0xcd41c94cb9913a) (w 0x308465c8bae9977 0x2fa45c088a310da 0x322c6568bee90db 0x30741ba8c4e9703))))) (q (q (q (q (w 0x18c43614375980a 0x19945fd866697d3 0x16e411a85a297df 0x267c5c74bfb977a) (w 0x2fec5c74c059146 0x308c2a0849f0fa2 0x9fc45585350812 0x30145c48c2110da)) (q (w 0x9fc45584370a6a 0x2fee5c48c2110da 0x2aa2602c1d50a8d 0x8d411d8899150a) (w 0x127c3e885b903e2 0x2fec355866d116a 0x3084436827f0a6a 0x32ec44b4a859712))) (q (q (w 0x70444c8aa90742 0x21b461081b5046e 0x32dc2804bfb83e2 0x14d4627c4b7183b) (w 0x2e244368c2104fe 0x16e45fd85a3171e 0x18fc45585c30b62 0x22bc2f786ab0cda)) (q (w 0x1024611889d150a 0x21b4610827f0a6a 0x14d464d88b51712 0x2e244368c2104fe) (w 0x151c6408770950b 0x50444c883d02d2 0x217c44d88a706d2 0x205c0f885ef115e)))) (q (q (q (w 0x16c42bf88a30b2a 0x10dc282814f0fea 0x2a1433b86ab0b72 0x3084436827f0a6a) (w 0x1aac5d484a91712 0x308413f85350cee 0x2e3c542886d1712 0x17bc244864b1156)) (q (w 0x14d454286770d56 0x2e24610886d04fe 0x9fc29a85b10abe 0x217e5c48c2110da) (w 0x7aa436c3a9184d 0x205c542c0ad043a 0x5840bb816d107a 0x2b455681ec9753))) (q (q (w 0x20f450b87d11706 0x13ac0f881ff042a 0x217c322889e942f 0x102c3408b18955b) (w 0x2a40518a889707 0x292c3ab844e97f7 0x1d5e31686c2889f 0x156a5b0cb610829)) (q (w 0x107c62a4c279906 0x42c07e4c818816 0x32b6205859c8217 0x32de18183070db1) (w 0x20f40a089f703dd 0x2de40b089f782ee 0x12ec19a88a3112e 0x199433384a9096e))))))) (q (q (q (q (q (q (w 0x1acc336889d0b86 0x22b430d87790f7a 0x22d442f889f175e 0x14b40bb8c589973) (w 0x228c44b87f50a8e 0x12a425b8335142e 0x1a6433286671142 0x32e40f888ab0b86)) (q (w 0x288c3de86b30cda 0x227c44e87770ef2 0x22b430d88b310be 0x1eb433a4c59916a) (w 0x285c5e047ad8e8e 0x2ebc5e0c85f113e 0x22945568c590b5a 0x316645988af1842))) (q (q (w 0x58419a89f7112d 0x12dc25d88a30a8e 0x170c33286670952 0x227c44e87771446) (w 0x3164556867710be 0x3324fbcc211166 0x12ec3618bfb05a6 0x19941ba8ca1087e)) (q (w 0x170c3558b411632 0x12943fa87d10a5a 0x27dc2d681f1142e 0x217c44f88a9113a) (w 0x31645568677115e 0xdd64528c211166 0x2eba4fbc47b15f9 0x285c5a5437586ea)))) (q (q (q (w 0x5043fa845f107a 0x217c44f8135181e 0x2e1c1ba4a17822e 0x1f1438189b086eb) (w 0xd1426887ac9697 0x31660ce8b84868b 0x328625d813b0a01 0x225c41e8b4b0d65)) (q (w 0x2d4408b81410cda 0x1aca5a5c5010cca 0x16821a2c6b9068a 0x108c27e8cb995ea) (w 0x110c5d48491112e 0x2d2c25485450a8e 0x2bca44bcca117f6 0x108c246866b1442))) (q (q (w 0x225c451899f096e 0x1f441a287bb1446 0x2f0421784a50942 0x191445685c30c36) (w 0x229c44e86991142 0x142445786551136 0x227c45a88ab1166 0xdd461088a510be)) (q (w 0x199c1ac85048fa3 0x228458c85c3086e 0x2294454889d1792 0x30843e886770d56) (w 0x2ab445983750a12 0x190444f4375970e 0x14021bac37510be 0x26d43bf47d18976))))) (q (q (q (q (w 0xc0418289f2912f 0xc1623d8b128603 0x2c22453c3270ccd 0x62454488ad8286) (w 0x157c25b8a7d0ab2 0x217c44f8575102e 0x22d42b288a31842 0x323a40bc8a506ea)) (q (w 0x205c5d74a21897a 0x2a2626c84c2902f 0x2e4a556c6771711 0xdd440b8cb306da) (w 0x205a589c8ab114a 0x18e2556cc21155a 0x2ab45894b4b881e 0x285c2834aad9146))) (q (q (w 0x170c62f853f083e 0x15544e68453137a 0x30c425b85091702 0x157c45288a9113a) (w 0x2ab440b8c2106ea 0xdd65d7885f113e 0x205e20f84bb09fd 0x306a452c9ed0725)) (q (w 0xdd434b88a10a4a 0x9fc29a89e6942f 0x279e1ba8a171162 0x2282556c13703d1) (w 0x2c4e32a86971902 0x2eca5c3ca270709 0x19c50588150cc2 0x2264454808d064a)))) (q (q (q (w 0x1bc5b48bc2864b 0x303c19284910886 0x2bb427f8363022e 0x1a64450841f102e) (w 0x16e40f884091146 0x9fc29a85b10abe 0x6d40e089a1107a 0x168c11a82370442)) (q (w 0x14d431b85b90b62 0x308c610827f0812 0x190445788ab06ea 0x22d442f889f0c8a) (w 0x13fa192c8ab1726 0x2e3c40ac4b7083e 0xc94610827f13ce 0x217c44f83751156))) (q (q (w 0x205e50b88b0864b 0x205c2d88b131461 0x22a442f889f1162 0x205e1ba8325113a) (w 0x2fbc333835915d9 0x9fc1928c230cee 0x22742e18375102e 0x2e4c42f889f0c8a)) (q (w 0x15fc41d45c39156 0xc961ba83250b86 0x16e42db85351461 0x170e270868a86eb) (w 0x7b240bc12d03d9 0x5b42a3483b815a 0xbc07a824c907b 0x217e09f81ee805f)))))) (q (q (q (q (q (w 0x328a44cc4230a09 0xa4c16e489d8aca 0x228e2938504913f 0x93a454c575174d) (w 0xea435c48af80d6 0x279e5cd8c90916b 0x287250bc2ad072d 0x272c16e4b138a32)) (q (w 0x5bc0b986d69713 0x2e4e1d683e0971f 0x2e6e17882f50da5 0x2e9e1d08a031921) (w 0x2ea60b881750da9 0x2ebe2c9858f0829 0x11cc3134bb38b62 0x2f0e2b38c449783))) (q (q (w 0x96a5e4c39b07c1 0xe52607c2f105ea 0x159c5bc4c1b831e 0x138426c86649843) (w 0x30c61e386c69847 0x12fa622c3c70729 0x3a44f94c8f89b2 0x2bde26f8af69947)) (q (w 0x60c659c22103d5 0x2fe626c8bf8997b 0x28962d68a250a89 0xe4a5dfc313177d) (w 0xa2c21c4cbf8672 0x2dca660c0cd01a2 0x330e06a8291087e 0x3316198867b0ccd)))) (q (q (q (w 0x331e0f6802d0a09 0x33261ca80f70721 0x7240e582cf0115 0x332e0b68a9c8117) (w 0x122666c16903b1 0x2ba2024c15d051a 0x5761d48a9d0e66 0x1cce21180a90921)) (q (w 0x1aaa667ca450ab1 0x327c58c453b8a76 0x2b4c4264b15962a 0xbc2824ad38f9a) (w 0xa4128402f89fe 0x280c1f14c9f81e6 0x334e1a483da99a3 0x94266aca890a09))) (q (q (w 0x4e45354cd781e6 0x336621a842494d7 0x12e466dc5070a02 0x337e24f87de99bb) (w 0x19aa670c4b70cd5 0x338e25b86650696 0x339609f813910f1 0x339e1cf820d07c5)) (q (w 0x141263dc4bb18f5 0x33a62118b0909b2 0x18f2560c1971581 0x4e40f44ceb8902) (w 0x1ffc09c87f299db 0x33c60cb81ea99df 0x3222679cadb0c11 0x9cc55c4cf595ea))))) (q (q (q (q (w 0x12042ce4ab984ea 0x57267bc6c50d86 0x1c8c16d4cf98aea 0x272e4e582da99f7) (w 0x33f621d84370a09 0x1ca67fc63f0f69 0x325a680c6d10dca 0xb4c0384c978d7a)) (q (w 0x1aa43294d03858e 0x14040168cd89a0b 0x120430b4cd98a0e 0x18f2683c4570ab6) (w 0xac644463d85a2 0x19c1594d0999ea 0x12cc26f85009a17 0x343e17d8c909a1b))) (q (q (w 0x344609e81371435 0x156a638cc710725 0x344e5f284c109b6 0x199a68ac4db0981) (w 0x320c1214d178f6a 0x105425a8cce9a33 0x347631a86c69a37 0x2fba586c2711619)) (q (w 0x109a5f6c67717da 0x186c35a4d1f886e 0x348e21a84269a43 0x6c2692c18103d5) (w 0x2df2080c16b0202 0x127c3e9416b8cee 0x2362694c8bd1a4f 0x34b646f8d2b8936)))) (q (q (q (w 0x34be4a086991305 0x34c6049809d0f99 0x34c4423808f0fb1 0x34d624d88de9a67) (w 0x209a69bc49b11d1 0x34b44744d398762 0x210410187d49a5b 0x126c4264d3b91be)) (q (w 0x156a69fc8471a7b 0x249a6a0c4570afa 0x7a26a1c6450936 0x126c4c14d458306) (w 0x20826a4c95f1a8f 0x352e45e884702ce 0x233442b81671061 0x353e2ba85ac9a9b))) (q (q (w 0x168a69fcd3f10ad 0x35462d885b9036a 0x24a26a9c49b108d 0x355e48f8d558d32) (w 0x25046acc49b123d 0x357634c89369ab7 0x21026afc49b1a5d 0x1dd26b0c8d9013a)) (q (w 0x358e4bb80110016 0x3596187830b0015 0x231c008800b10c9 0x35a60cc83969acf) (w 0x4ac6b5c0b703d9 0x35be0c9897e9adb 0x1f4a6b8cd3d10ad 0x35d645e8d73893a))))))))) (q (q (q (q (q (q (q (q (w 0xe526b3c0151acd 0x126c45e4d77832a 0x153c26d84c29af3 0x2c008874c9af7) (w 0x35f6428801510a2 0x8342b583e715d1 0x139434443e78762 0x127c3e64d7f8d86)) (q (w 0x360e00a88689b03 0x360a6c2c4a511bd 0x360e471800b0022 0x361e13e813106b9) (w 0x362633388850f8d 0x237a6c5c0b710d1 0x362a6c6c7d5093a 0x56c0f64d8b8162))) (q (q (w 0x21a26c8cc491b1f 0x1f526c9c191032a 0xd341c84d859b0a 0x18b46bf8c929b2b) (w 0x88c6174c93878a 0x365e26d84be9aff 0x57a56fcadf0d11 0x190c31c403d807a)) (q (w 0x1b1436182af0902 0x190c1574d999372 0x139436382c70c72 0xd726cccd99081e) (w 0x127445e4d9b81ee 0x21f26cec7d31186 0xd1c6ca4d9f893a 0xa2414282ec9b2b)))) (q (q (q (w 0x1a1e56f86869b43 0x20da568c49d15a1 0x21f256fc5650ace 0x368e46181950322) (w 0x1f4a6d2c22703d9 0x36a64668da7894a 0x36426d5c6350d85 0x363c0174d91825a)) (q (w 0x93c1ae80330056 0x298c0358191071e 0x12dc0d34dad825a 0x2dc19d821b1b22) (w 0xd840048d871ada 0x90c292837a9adb 0x36c63db86669b5f 0x24846d9c49b12a5))) (q (q (w 0x20d428c87ee9b6b 0x255c28c88009b6f 0x36ee67e86aa9b73 0x23326deccfd0bf5) (w 0x14a40244d299a52 0x19926dfc505006a 0x20626e0c5010d4e 0x92a6e1c8c30ace)) (q (w 0x29ca6e2c6d90f0a 0x5fc6764a738a46 0x372658285b89b8f 0x33b26e5c4bb19b5) (w 0x2c400c4ced8322 0x33526e6c0b70156 0x23a26e7cafb0066 0x126c3f34dd19a56))))) (q (q (q (q (w 0x15745a684689ba7 0x4fc05b81ee88d3 0x105c612876c9bab 0x50452e4c258a8a) (w 0x376613e835c9baf 0x2bc63218af10349 0x376e1b983790015 0x1052024c43d0091)) (q (w 0x11f45824ddd8966 0x27c0528a5c9bbf 0x2bbc2614de18282 0x37960cc83949bc7) (w 0x7ba6f3c02d03dd 0x4fc6f34de9817e 0x37ae24e87e49bcf 0x1faa6f6c6150f69))) (q (q (w 0x15d44ac4def893a 0x248256fcadf104a 0x27444ca4df1893a 0x7ac03383949be7) (w 0x327c1c94df5832a 0x19dc3614c9f83d6 0x37e638587889bef 0x1ff264fcdf5193d)) (q (w 0x120431c4dfb893e 0x37fe1e083909bfb 0x258a603c66d180d 0x1f6266fc92319be) (w 0x337c568cad11ba6 0x102420585a29ba7 0x2a6656f8a989c03 0x19a2701ce010b6d)))) (q (q (q (w 0x2152702ccbf01f2 0x37f43624e078c36 0x157c63e4dfd8d86 0x382605382ec98fb) (w 0x1d32705c1f10b71 0x57a706c0a30152 0x8ec2dc4e0f8082 0x306e1e38c1a9c23)) (q (w 0x67a709c5ef0ca5 0x17ec3294e1580da 0x1a0c1e086c28bf7 0x386634a88529c2f) (w 0x11244254e1b90b2 0x387e22485489c3b 0x3886424869910a5 0x130c62a80090849))) (q (q (w 0x38966458c8e9c47 0x1ca413b82570651 0x7c07386d50e26 0xb6c16e8381070a) (w 0xf7c39d89bf0e5a 0x1441c242578536 0x1464df872d05ba 0xa6c1ef82570e76)) (q (w 0x14614d805084af 0x212a389c29b0c09 0x157c36347298aca 0x312c1e986c89c4f) (w 0x143c28988029c53 0x203c28889668a27 0x14643ff45138a26 0x366c5564e2b926e)))))) (q (q (q (q (q (w 0x3ec19d4e2d826e 0x251219dc34b0cc2 0x259a1a5c5131c56 0x11244c84513894a) (w 0x38be52e8a1a9c57 0x38c62be84590aad 0x215a65accb509fd 0x14c42dc4e338936)) (q (w 0x38de34888529c6b 0x27d40ca81911c5d 0xc13b4e398282 0x1e243c5870b0802) (w 0xe2e582830bda 0x27ac3e682191099 0x1e262c085b68b97 0x10523c5c5931c69))) (q (q (w 0x148c57b46858d0a 0x2bde1ea86c693d7 0x16da71dc4850106 0xffc3db4e3d8456) (w 0x2fe627c8bf88f6f 0x35ea64bc4e5192d 0x175431d4d7b81f2 0x2be0578bfa8c77)) (q (w 0x34ea5fdc1411a21 0xfec4fb4d118b96 0xc161fe830493ef 0x224269dc0ad1c19) (w 0x4ac6bf4891802a 0x35fe0a18dd88257 0x1d62274c52109d1 0xff47124759881a)))) (q (q (q (w 0x324e1348c929bb3 0x2d724eec00d13b9 0x21c45ef4b5d947a 0x1d861fa876097bf) (w 0x1eb25c1c4131705 0xfcc22747ad8b9e 0x38361358e28889f 0x2ae2712c02919b1)) (q (w 0x56c6d74ab9848a 0x38a60428e3a9b5f 0x30a578c2d715e1 0x2242060c0c1000e) (w 0x165c27440c384de 0x165e2948c8089d3 0x3812448c64919b5 0x85c5894e058672))) (q (q (w 0xf9e18483e69627 0x38a26b6c0071ad9 0x15442354e298906 0x7e441b4e3b80da) (w 0x231c6b34e3f92d2 0x221434686669acf 0x31060148c409c83 0x3222721c6dd03b1)) (q (w 0x240cf4e4584fa 0x1a64464419f800e 0x107c724c8bf1c8f 0x39361d88aa89c97) (w 0x157c2bf866d11a6 0x1a444688bbd0d56 0x10dc21a88c90852 0x68c40c81f11c96))))) (q (q (q (q (w 0x8ec45b822b046a 0x302e0038c0a9c97 0x1dec2d64e4f83de 0x394e24e87ec9ca3) (w 0x11245d84e559266 0x396624e87e29caf 0x2ab272dc4250a09 0x8ac3ea4e5d82fe)) (q (w 0x82c40d4e5f893e 0x1f8c24f89289cc3 0x399624f87ea9cc7 0x12744984e679262) (w 0x39ae24d895e9cd3 0x39b63f184a512bd 0x2432737c9f70b6d 0x24360098d1b148a))) (q (q (w 0x1d324f7c0ab13dd 0x1d4268dc0bb016a 0xc2c6b28011002a 0x543ce430f861e) (w 0x35964bd800b0022 0xa24185835f06d2 0xb8c6cd81ee8617 0x298a171c13705ca)) (q (w 0xb960068a1b17f6 0x18226cdc4490a95 0x13742804e718892 0x30ec51686b69ce7) (w 0x10fe21f80469ceb 0xe4a73bc0f10725 0x9a454a8ae395c6 0xcd46c443b7876e)))) (q (q (q (w 0x1e463c88608952b 0x390273cc6310d8d 0x1a1c5f44e7b8f6a 0x15fc3634e7d8c62) (w 0x3a062c98b049cff 0x3a0e17683570721 0x3a163f4849f125d 0x2c008801504a5)) (q (w 0xcac0614e878ba2 0x3a2e00a824c9d13 0x1a2a746c26f0022 0x19bc4c94e8f89ba) (w 0x15ac4ab466f932e 0x1c1c39b4e91906a 0x1cde58585b08e0f 0x33241ca806d0341))) (q (q (w 0x3a562728b149d27 0x2eb274bc4b70cc9 0x58c36b4e99896e 0x46c36b416382ca) (w 0x3a760c7855a9d37 0xe5c1ca83c31d11 0x3a862e286169d3f 0x1d4a751c3350721)) (q (w 0x199a24cc499196e 0x1a1c3614ea586a2 0x1ee46bd86c48d0f 0x298c21a8afc9d4f) (w 0x324a57ec5010a0e 0x324e1dc82a51d46 0x1a22754c54f097d 0x2d2e6fe86871696))))))) (q (q (q (q (q (q (w 0x1fc22a8c5511d25 0xb343434e93826a 0x301c35b4eab9696 0xdb47434c078a8e) (w 0x13745d64ead86c6 0xe4a2e1c5c30d16 0x2f2c5be468b8782 0x1ac0378af29797)) (q (w 0x3ac611085b89d5f 0x3ace275813f19dd 0x3ad609b813d0fe5 0x1fca75bca3707bd) (w 0x2c4028011002a 0x2d5c3344eb9900a 0x2d6e5ad86c49d77 0x93a75ec2a11991))) (q (q (w 0x390275fc0150016 0x3b061b483651d0e 0x54008800b0225 0x1a543a84ec3924e) (w 0x253a763c7751d8b 0x3b2e4aa8ec98d2a 0x278c766c1671049 0x1a544644ecf83b2)) (q (w 0x3b0c6cf80189da3 0x20ba6cfc0110016 0xe041c1829b02ce 0x3b4e76786fb1452) (w 0x252276ac6bb0ca5 0x3b3276bc9230892 0xef41c84ecd82ee 0x3b6e049892e9db3)))) (q (q (q (w 0x1e0443e856710f1 0x3b7600880150016 0x4400a800b10f9 0x83c10587c89dbf) (w 0x5b40bb88129dc3 0x3b960b488189dc7 0x3b9e16e89d713c5 0x3b7a774c0110031)) (q (w 0x2c3a84edf92ba 0x3bae4b68011002a 0x3b9a6b1c0151ac5 0x1a3c4b34eed811e) (w 0x2d3457e85589ddf 0x10ec4cf4ef1896e 0x16542d84ef3886e 0x3bde04e848a9deb))) (q (q (w 0x7a277cc22907d9 0xbf41f14efb8052 0x176c14185ec9dfb 0x3bfe04e89228bdb) (w 0x166a780cb531875 0x3c0e0e581c70106 0x3c1617d808f150d 0xca433a872b0f5d)) (q (w 0x174c355472b8682 0x268447445d38bae 0xa241904f0795ce 0x3c2e30d87129e13) (w 0x208c2c988f70a61 0xc82786c5271276 0x3c3e06880cd0516 0x3c4640381fd10a5))))) (q (q (q (q (w 0xffc1fe840717bd 0xee41518ea29e27 0xec42b58e749e2b 0x3c5e19a86689ceb) (w 0x3c663db8615055d 0x283278dc31307d9 0x9a45874f1d844e 0x3c7e5c38548961f)) (q (w 0x1a3c348839b04ad 0x5dc04781d89e43 0x3c9614d8eec9e47 0x2eaa793c74518a1) (w 0x327c0f44bab875a 0x3ca64248c9f8306 0x1d4a795c053053d 0x229a796c5710ada))) (q (q (w 0x3cac16f48a78cda 0x7c13b4f2b85b6 0x2122797c2db05ba 0x60c5424f31813a) (w 0x15b424d844c9e67 0x2ba425185650ae2 0x11361f1873d0f7a 0x25fa2b6c1871435)) (q (w 0x1c2c797457182fe 0x12f456c497f8da6 0x3cde05581ea9e6b 0x1cf279cc1771091) (w 0x60459346238c46 0x2aa434f8a1c9e77 0x3cfe01585a09e7b 0x2aa27a0c1730d95)))) (q (q (q (w 0x300471a4f4383e2 0x19d27a2c7db1046 0x3d1449b46758f5e 0x7c4102820103ee) (w 0x7f43ff88f71276 0x5846598b2c8f5f 0x3d160b08a649967 0x8343ff85711045)) (q (w 0x2c43ed8a1b0426 0x15c60f880ab016e 0x12fa690c66d1a41 0x15227a3c66b110a) (w 0x305a7a4c6b90c02 0x301a60bc4a90cda 0x24fa603c7bd14de 0x191c6d889411a42))) (q (q (w 0x1d22690c8f70c86 0x135c06c801d085e 0x16b435b8475009a 0x6cc0d881d903ae) (w 0x1bd436e877b0f76 0x15d41c187310e5a 0x16d2026c3a902ce 0x133c3b040d98a62)) (q (w 0x36c65a98b6a88eb 0x35627a5c6f903b1 0x159c41e4f4d8c92 0x3d460b383829e9f) (w 0x1da27a9c6770d89 0xf3443a4f558e06 0x120c66186529eaf 0x16dc58585390902)))))) (q (q (q (q (q (w 0x25043ed822b0b72 0x24ec17782fd05f6 0x31bc35a4f5991ee 0x5bc7a04c6f8e26) (w 0x3d062b286b682df 0x15f47adcb0b0b71 0x164c7ad4f5d8b6e 0x25027afc5b71eb7)) (q (w 0x3d8e17e8f618c7e 0x3d5a728ce510f25 0x21fc5b04f578792 0x1b527b2c40b081e) (w 0x1f6a7b3c099012a 0x208a5ffc2fb17fe 0xe641cf8f530b2a 0x208c1108f5e9ed3))) (q (q (w 0x3dae47b893b073e 0x301a7b6c9d705b9 0x356a7b7c56502ee 0x3c7a7b8c6430c92) (w 0x12a43d34f738892 0x250c34789449eeb 0x5dc51f8f6e9eef 0x3d267a483849edf)) (q (w 0x21d27bcc44917b1 0x181a7bdc36306da 0xa6c30d8051089a 0xbf41f1873b1536) (w 0xa6c1c040518742 0x9641a08c2d089b 0x1adc23984d10f5a 0x10bc39687bd0d72)))) (q (q (q (w 0xf8c44e873b0e7a 0x21d2217c5650742 0x1f6c239c31b062e 0x3df61778abf0126) (w 0x199c63786a518fd 0x2a6c3de8381064e 0xf8439d873d0e5a 0x3df445f829b0742)) (q (w 0x228448f893f0536 0x190467f863f178e 0x22fc4a383a10c86 0xdbc3ff4c6f93c2) (w 0x24dc6378f7d842e 0x3d3449b4c6f93c2 0x35627a6cc6f1282 0x2284028893f0c8a))) (q (q (w 0x24dc49c88f51e9a 0x31bc4a088bf128e 0x31be4f089371efa 0x35664a186951279) (w 0x45c4d84c6f98de 0x31be63788da9e9b 0x1b0a7b8cf71126d 0x286a7bec351069a)) (q (w 0xcb433f4f7f824e 0x189e62686269f03 0x2a443968bf114cd 0x3dea5f8c3e30e76) (w 0x3136548867717d2 0x281653383271409 0x2fc649e87b517e1 0x162c5f74f838732))))) (q (q (q (q (w 0x2a4433b8f651ea6 0x1ed45f8839f1046 0xbf447b893b127a 0x2fc649f829b1282) (w 0x7b409580651435 0x3e160968e5d1432 0x27827c3c78f0c11 0x19146ad4f8986de)) (q (w 0xe645024f8b8c7e 0x278449e87b51522 0x22fc7b888a10536 0x24dc6378f8b127e) (w 0x31345f84a0591b6 0x228450288bf127a 0x24dc7c589e11ee2 0x1f6a502cc6f11b6))) (q (q (w 0x212441187ff1f0a 0x81410882170432 0x236c49b8a0503e2 0x313634e864e940b) (w 0x278a637c9cb1921 0x8d47af4f71813a 0x3c8c7c5c7db1f0b 0x301a7c6c8f71276)) (q (w 0x208c1938f8f8ad6 0x3e460bb8f8d0706 0x250c32e856b1079 0x3e347c883831046) (w 0xc247c54f8d82ee 0x2ffc04789e89f17 0x16042db82350fb6 0x1cb41c281671046)))) (q (q (q (w 0x1caa5ffc29b137e 0x4040d886b709ae 0x1cb437987bd0706 0x135e2b5873b0e7a) (w 0x2fb27c8c6311ef5 0x112456e4bed8f6a 0x2fb631f8bec95bb 0x23dc49d8f6517dd)) (q (w 0x27f42d84f658cee 0x7ac11587da9f27 0x2afc0b0808d0126 0x2e9a7cac3a1174e) (w 0x278a79ccf951e72 0x5dc04e83851456 0xa6c79c8f591092 0x18fc450891f127e))) (q (q (w 0x3ce61d086430c82 0x2d947cbc5d90c9d 0x1cec3a08a9b152e 0x208c7c5861b1922) (w 0x24fc224861b1762 0x1924323893d123e 0x3ce44a088f71276 0x208c59684d69f17)) (q (w 0x14e411084d78ffe 0x1a6c45f85b10b6e 0x1a5464883a1126a 0x3ce44a082fd127a) (w 0x28144a3893513c2 0x3802596c8bf11b6 0x3e662dc8b190442 0x2c2c29c859309ad)))))))) (q (q (q (q (q (q (q (w 0x1a6c45f88f71276 0x1adc3368f99126a 0x24f434a8b2d0abe 0x288c3de8f8d1092) (w 0x1cec39e86f90e5a 0x3e2c45082fd1922 0x24ec49a8f391282 0x22fc4a383a1140a)) (q (w 0x3c2a26bc9e111b6 0x31bc39d85df1536 0x24fc17e829b1922 0x19144508941127a) (w 0x2afa596c6490c82 0x31be1d08f951e62 0x212455983a117fd 0x24fc14d8c6f1eb2))) (q (q (w 0x2814321863f1142 0x247c26b89e10742 0x22fc46d8947165a 0x1254228848a9567) (w 0x38413a85e10dae 0x27450581d905be 0x8ac7ae445185fa 0x1144424849f0fb6)) (q (w 0xa6437c89bf0eb6 0xbf46488c6f0e76 0x17f432388a1127a 0x23dc439893b11ea) (w 0x2cb448f85410742 0x38c32b872a8533 0x21240b38b6f0706 0x16dc2bc87db0456)))) (q (q (q (w 0x134c2388431093e 0x2ba435a864f0abe 0x1be439687bd152e 0x324439d873d0e82) (w 0xe842d3893911ea 0x2cb448f85410d36 0x135c14c893f0c36 0x22fc46d8a0513c2)) (q (w 0x11465598941128e 0x59c2db82351045 0x2ba4193855f0706 0x1cb454887bd1a42) (w 0x15e649e873b0e7a 0xe0c07187250651 0x2f240b38b6f0da6 0x21cc49c82351046))) (q (q (w 0x236c45f83a1140a 0x19d232bc72d0df2 0x2ba435a8cb709a6 0x1a5432b87bb1792) (w 0xe8443989390af2 0xa6449f861b0d36 0xc0c1838947117e 0x3d7417e88a1127a)) (q (w 0x24ec47b89e109ae 0x236c22883090fb6 0xa665028ab31282 0x3d7414c822b1091) (w 0x250422883090fb6 0x23dc49d84d71566 0xa664f08a0511b6 0x1edc3238f651ab1))))) (q (q (q (q (w 0x32cc1c243038c86 0x23404e88491ed6 0x1e5439186df13d2 0xa6c4a185bf0c12) (w 0x24f449f8bed0892 0x190431f8f91123e 0x24d414c8a0511b6 0x8ac1ba4307917e)) (q (w 0x127c3ed8f711092 0x24ec1f1873b0df2 0x3da4548445191ee 0x191448f893d08a2) (w 0xa6c7c18bf088a3 0xc1c4a08451127e 0x22fc4f083031142 0x24d414c8a0511b6))) (q (q (w 0x1bec2df8f86860f 0x2fb42248f711286 0x3e4414d891f127a 0x250449f88490c82) (w 0x228417e8f631eb2 0x24d418389e10606 0xa6450288db117e 0xc1e11c85b68607)) (q (w 0x2a4433b8b5b1ef5 0xc0c4f0857f127a 0xe1214cca050532 0xc0e14d89e90e5e) (w 0x10541048f1d0ffd 0x16042bd857d1046 0x134e78685b888a3 0x212447b893b08a1)))) (q (q (q (w 0x2edc14c44518f5e 0x2458e44d7940a 0x134c0d581a70af3 0x28645fb8da50ae2) (w 0x1ebc42481f1025a 0x236c502829908a2 0x208c7af89e088a3 0x135c22887ff0412)) (q (w 0x7c450288f71276 0x3c8a14cc29911b6 0x3402228c565168e 0x46c23c804f057e) (w 0x6cc1c286b90232 0x1bdc36f87bd16de 0xea43bf87790e06 0x3d5c78d404f82ce))) (q (q (w 0xa641af836510ea 0x1a4c34b89988367 0x11e644b85ac857f 0x265a269c2a918ed) (w 0xb140e744d7894a 0xe5c16183da8ae3 0x1bb40be45bf8726 0x45c61a46578da2)) (q (w 0x76c4eb82e08ceb 0x1bb627589e08da7 0x261a392cc070df5 0xbec55f472f8d2a) (w 0x16b42788ba29143 0x13bc60f44f196f2 0x295a278c4f109da 0x1c1c1d949398a12)))))) (q (q (q (q (q (w 0x1a6434b89848767 0xbec0478a0a8e0f 0x24bc24e87e893af 0x2ace0b48b48940b) (w 0x37c2596c0991751 0x76a5a4c5ad0aca 0x2fb608e8ba3813a 0x1e725f8c68f1019)) (q (w 0x4475f4bff8d1e 0x17543614c1f84de 0x31be33b8bee986b 0x31de00a80110341) (w 0x312c20a862f0d8d 0x1b6e36d864e9967 0x32de18b831b0185 0x25da559c5671565))) (q (q (w 0x12843a44d0190e2 0x1c6e38d82e09a43 0x3400980171d8d 0x2b8e57183909ab3) (w 0x2afa6b1c9771ac5 0x39e26f8c2fb0126 0x126c4ca4ebf878a 0x1bc3088c629d8f)) (q (w 0x318e2ce8a408c23 0x259478ec69512bd 0x265c2b289529e63 0x1fb42b287dc9e73) (w 0x1ca6394885c9eaf 0x265a7acc55f039d 0x6827b1c8310762 0x36c46664f6580ca)))) (q (q (q (w 0x15cc2b787529ed3 0x15ce348895e8adf 0x1c0c6664f6b92ce 0x1cec0b08f4a9ef7) (w 0x13c60bb84f09e97 0x26227c1c9a716bd 0x1a643f14f878d32 0x3e3634c894e9f17)) (q (w 0x208273cc3d31cf1 0x257a7c8c92102da 0x30a40ec4f958d32 0x3e6e34c88e49f33) (w 0xa6c4734f9d8532 0x28a41d08f6e9f3f 0x3e8e39d83e49f43 0x1cc41f182d90709))) (q (q (w 0xe7c61442d98e86 0x3e9e71b885a9f4b 0x24f27d4c69111c9 0x3eb65488fab8e0e) (w 0x1d4a7d7cf8b0fb5 0x292a7d8c5610946 0x94c7a34fb38942 0x3ede15183949f6b)) (q (w 0x3dda2b6c18b0ad9 0xdac74342bf857e 0x3ee604081cc9eef 0x3eee00380090341) (w 0x3ef61f089d31ec5 0x1a2a7dfcaf51929 0x44a7e0c0111d12 0x1faa7e1c19d0336))))) (q (q (q (q (w 0x55c06a4fc58d1e 0x2c00a8ee882af 0x1c00481a89dd3 0x3f261cc82d49f8f) (w 0x13c27dcc3d31f71 0x43c0e44fcb8aca 0xbec7924fcd8b0a 0x3f4634c87509f9f)) (q (w 0x10927e9cacb131d 0x1cbc4cc4fd5800e 0x3f5e347892e8e5f 0x24a27ecc3c5194d) (w 0x1b9c0914fdb8d22 0x3f762b28f3c8dcf 0x3f7e34786911309 0x916123824505c1))) (q (q (w 0x91e31683d31bed 0xa7a1e9c4971e59 0x1124417429f8892 0x84410c87ca9fc3) (w 0x3f9624d88cc9fc7 0xcd47f3c7b51b11 0x3fae093874c9fd3 0x24b27f6c5651311)) (q (w 0x20c27f7c92b0c36 0x3f9445e4ff18936 0x7960c081e49fcb 0x4400580150ef9) (w 0x3fd610888209fe7 0x22225c6c0411719 0x15944a84287850e 0xb3c0e448899322)))) (q (q (q (w 0x37dc7d64ff787ae 0x3fee3da86649ff3 0x44a7fec49b125d 0x5ec36a4fff8936) (w 0x1a54475417982f2 0x3ea4476417b91ca 0x400e0fc881aa003 0x23a25e8c29b17a1)) (q (w 0x1a4c46d4d359a6a 0x2daa803c8ed200b 0x1e445ec50098ace 0x28b435947918536) (w 0x40360c58868a017 0x307a807c59d0d8d 0xf3473e50118582 0x40560b381d8a027))) (q (q (w 0x40240fc8f7b0ee1 0x289c2a54f7b813a 0x215479187e4a02f 0x7e476750199196) (w 0x24844258825013a 0xf24743501b9182 0xf246b2501d879a 0xd5433343c9879a)) (q (w 0x20d4665895686ab 0x407e468898f133a 0x20d442d81671539 0x406a810c8d1133a) (w 0x3242435023999a 0x38fe71f885c8193 0x4096466829b1315 0x409e45e809d107d))))))) (q (q (q (q (q (q (w 0x2dba814c6951301 0x408c40c502b83f2 0x1fb2816cecf2047 0x40644a8502f893e) (w 0x3c6e1dc8f1aa033 0x3dba818c36913c1 0x80c2284f6f9452 0x374267872a88a3)) (q (w 0x21ac61d886d0d6e 0x28a453787bd0362 0x7d466686fb0de6 0x23a206ec3a9011e) (w 0x1fe2267c80b042e 0x1fc2436c20503fe 0x1fc261dc205042e 0x1ff440087f71ee2))) (q (q (w 0x40d67cd88daa067 0xc4c18c835f1ac9 0xd7c60f431987da 0x440058878a06f) (w 0x2acc41a5039802a 0x47449e503b92ae 0x3fce4b98ff2a07b 0x24c281fc6931329)) (q (w 0x126c820c7fd0a32 0x3f6c4985043935e 0x24a434a892e9fb7 0x411e1b48fa6a08b) (w 0x41264988693123d 0x40e2825c23315a1 0x14644685039929a 0x41048198f71209b)))) (q (q (q (w 0x14643e450339b72 0x16b4820849d0fd6 0x3a2460f8ed8a09f 0x8543ed5051949a) (w 0x1f8477450538ffe 0x1fbc10a87ca8fc3 0x14644ce4ee19dc2 0x3dc47d34ee99022)) (q (w 0x20fc8139022a0ab 0x413682687f6a047 0x24ca82bc5751069 0x395282cc8210aea) (w 0x24d282dc5ad0aca 0x15d44184f8d9f1a 0x21bc0274575932e 0x1c0c7b888211266))) (q (q (w 0x129479c505d8efe 0x15947744f399eae 0x415c4ce505fa09e 0x417e82f905aa0af) (w 0x3fa27ebcfd71261 0x2746665061994e 0x16b2831c8371266 0x3b0a832c5a72086)) (q (w 0x251a833cff30936 0x14444034f879f0e 0x41ae193886aa0d3 0x126c81fd03f1281) (w 0x202c1058830a0db 0x24cc7f786b8a0df 0x7645a98e1ea0e3 0x7342738110a0e7))))) (q (q (q (q (w 0xc5456844e7838e 0xda437650758626 0x41de0618a668ddb 0x329a809c2692025) (w 0xa42d050798772 0x3a2481b8390a0f7 0xef452683692026 0x1f1c2708500a06f)) (q (w 0xd644f08e97096e 0x18fc3da83691b12 0x75c4e19064a0fb 0x15742aa81610abe) (w 0x75c04e8d4a9387 0x308c5ef507f83b6 0x102c2708bb8a103 0x1f1c2728554a107))) (q (q (w 0x42166c486690c26 0x320c61186130aa9 0x336c0cf84210a7e 0xd6477885070a02) (w 0x12dc4388f13210a 0x41f42d38d5b0c96 0x1f1a83ec36905ae 0x13945ae5083a106)) (q (w 0x41f2842c7c7081e 0x155283ec6ed028e 0x308c43f899f091a 0xda45ef5087896e) (w 0x191425b87b5210e 0x24fa83ed07d2062 0x29bc70f849b1ec2 0x5dc2b28f710df6)))) (q (q (q (w 0x24d44a388bf123e 0x408c4d8901a9ec3 0x2a64832877f0e06 0x41d416a50878b4e) (w 0x45c84383cb00f6 0x422616b8b1b04a6 0x288c8168c052035 0x41943bf87770e06)) (q (w 0x30162d38a99210e 0x3f1c56882331e05 0x185430583cb2112 0x18fc2d38d891d82) (w 0x742781c35f0222 0x120422d502da096 0x1ec153902d0b36 0x185a22dc3cb0b4e))) (q (q (w 0xb1404382d308ce 0xb4c82581c685a7 0x419c1e5845b0352 0x4446028f030cc6) (w 0x12a425d84b106be 0x3d841b4863f028e 0xb4e0ff907d0dda 0x1c0c811905d2035)) (q (w 0x301483283f50efe 0xc4c06780811532 0x141c21c8ad1018e 0x19a4743835919b2) (w 0xb4c1af90830cca 0x169c31f83691e26 0x1bb483e8f61028e 0x1a444b642d383fe)))))) (q (q (q (q (q (w 0x116e0618d650873 0x416c72a8b490fb9 0x5840ec86f90eee 0x194c12884651a06) (w 0x13dc29f80350812 0x1262d385090092 0x3d5c4ac8db91691 0x73a232d04f20be)) (q (w 0x109403d84090b36 0x21c16a4b4984a2 0x108415984150c66 0x7640b08b49000e) (w 0x1414232877f0e06 0x8cc69980c10092 0x169c16b83cb07da 0x407a024c31504d6))) (q (q (w 0x1be451487771716 0x21e2d38a990df6 0x408c80d817716f1 0x169c54c80872066) (w 0x2de2043c1ff028e 0x35942b281770a32 0x7fc81c88951ace 0x4446de80488c67)) (q (w 0xd7c1ab835908b6 0x21c32587b51b12 0x51c25484bb0962 0x3d8416983691e26) (w 0xb5c83e81ff0dda 0xd7c0618ec08093 0x102c6118bb8810f 0x3c4c02487b517be)))) (q (q (q (w 0x41f47b082d306d2 0x1261b281ff0dda 0x1f92169cf390b59 0x23c3ee87d317a2) (w 0x1dfc38186df03b6 0x5dc4ac445b85a6 0x27444d74b4991a6 0x169c22d8b8b8a32)) (q (w 0x265222dc1ff028e 0x301625289c50d22 0x2e2e0a385a71715 0x2e2c2d68c051ead) (w 0x3c0e03b80ce9717 0x3f9a5dfc233177d 0x124322836906b2 0x13c5df88229e73))) (q (q (w 0x159422885ad0fb6 0x23d445f88750696 0x169c49a894710e6 0x122027c1ff028e) (w 0xbfc3ee44518c82 0x7540bb82dd12a6 0xa6c39186df070e 0x232434888d083ab)) (q (w 0x1c0c80c81d510e7 0xc9c22d8b8b0efe 0x1ed483e81ff1b12 0x18cc254887083ab) (w 0x10f4282445b8186 0x3c0a319c04716ce 0x22fe52e86330146 0x1414553843d0a7d))))) (q (q (q (q (w 0x22fc2118ce90152 0xcdc1ab845b0626 0x13c22881d51fce 0x51c2d386451e72) (w 0xd7c024907d0dda 0x5dc3e9404986d2 0x76c0eb808f0fba 0x1261b28048809f)) (q (w 0x3b020eac40f0a7d 0x116e83c845186be 0xda473d48bf866a 0x22fe19a88bf076e) (w 0x24d609d814304a5 0x12616b88bf0091 0x263a45fc55f168d 0x1a443f54aa7a042))) (q (q (w 0x20d25a3cc05138a 0x223c4bc899d009a 0x37ca026c8d1122e 0xa6c4c84b8b9fbe) (w 0x268c4ca4c0591a6 0x32240198cf49be7 0x14042828e7b95d6 0x1cbe7ef872e9d83)) (q (w 0x1260248f0386d2 0x27121dbc32b076d 0x1a3c4ca4f398d22 0x3d8634a89829eaf) (w 0x40a44c64fe79326 0x408e34a8988a037 0x18c40ed88bf0d8d 0xf244988d65013a)))) (q (q (q (w 0x389c5bc48bf86d2 0x440bb83cd0c62 0x1a444648751129e 0x199c67084a90bae) (w 0x50c09d83590cd6 0x45c45f836913c2 0x22fe3208cff1f02 0xc5631883150ca5)) (q (w 0xda44a28d651b7a 0x30c0058b1a928b 0x33fc7c083151c4f 0x167218ac3691b7a) (w 0x290474b86c3079e 0xc542eb84110baa 0xb5c45f903118be 0xe1245fccff0b4e))) (q (q (w 0x23447e9883502ce 0x22fe1b288bea05b 0x40ce0da854f1f75 0xabc6198631181a) (w 0xff4575806b049e 0xef45a88ed90726 0xb5c67f88bf066a 0x2c74548bf8c7e)) (q (w 0x3c0a137c01104de 0x22fe0ff8049117e 0x36e2619c365206d 0x19ac2af85df1eea) (w 0xd6436386d319c2 0x35944a28631022e 0x3e0404e83650792 0x190467f89a92082)))))))))) (q (q (q (q (q (q (w 0x3f4c4c785a70696 0x1cbc31f836905ae 0x112459b494586d2 0x5846dc84a903b2) (w 0xe4c670866b013a 0x190419a8cff2082 0x263c4a283bd1866 0x22fc28c834b0c7e)) (q (w 0x7fc0a385a706d2 0x208245fc0490dda 0x275424d89211566 0x409c0bb8920928b) (w 0x30ce0ed81d7013a 0x3a2e1e783cd1db9 0x2ace4168ab3129d 0x270a76cd03b0d22))) (q (q (w 0x270e25b8ce10c26 0x182e80e860b0d8d 0x10543158e8b0d8d 0xff427c84fd0882) (w 0x2904305866b110a 0x52c2d680370abe 0x1bf437c86eb0eee 0x192c6ad89c31866)) (q (w 0x7fc0a385a705ae 0x1d4201bc5f7022e 0x446b285f78d22 0x182c5df8ed88c17) (w 0x27840a18ce1168e 0x19ac3338aeb0bae 0xd6401b86450f6a 0x45c1af836906ca)))) (q (q (q (w 0x22fc37681ff05ae 0xf343ab40378092 0x141c21a853e8c17 0x11ac57f47578a02) (w 0xbc29f84091387 0x326257fc0070846 0x389c21a819f148a 0x336c28085071de2)) (q (w 0x326653184b710e2 0xf343168bbf201d 0x14fc204840d1c4e 0x1c0198ad1005e) (w 0x298c2d3835d1636 0x326616b864b1932 0x3264833833b0c15 0xd7c01b81470962))) (q (q (w 0x12416b864b06ca 0x1bb445f83691ab6 0x18b4595853e8c17 0x14042838e27086a) (w 0x192c6ad860b10e2 0x1bb40a385a705ae 0xd7c01b8049117e 0x2c6a305c36506d2)) (q (w 0x2cae531835d15fe 0xf3c6fe8bbf168d 0x30c2088c62968f 0xcec5a38cf7079a) (w 0x317c3ab84b71656 0x182c32287b513c2 0xdc1af836906ca 0x22fc0a385a705ae))))) (q (q (q (q (w 0xda482140378092 0x1c3c39a460b8b4e 0x151c19f83b50ac6 0x29bc5e883851e9e) (w 0x5dc4d886fb1452 0x19ac15a8db90952 0x3f4c4c78d6519c2 0xd2c826891712f2)) (q (w 0x3e041b4836506b2 0x45c30586450f6a 0x1ab41ee85a705ae 0x105419d8daa876b) (w 0x317c20f84b71656 0xf246b285050a02 0xd941a5897b1232 0x19143da8f8106d2))) (q (q (w 0x145c28c83b50c16 0xb5c01b85090a2a 0x1240ff81470b4e 0x13745ae4037917e) (w 0x1b1436386890c6a 0xde01b8f028697 0x1a221dacdc31181 0x307a305c9fd1ce6)) (q (w 0x41e430a8f8106ca 0xef47518a4d0c96 0x93a39ac2d70d13 0x2d1e60683ed2066) (w 0xb1c16083fd15d6 0x19143da82af16a2 0x3a8c1c9806b0e6a 0xef445f82d7066a)))) (q (q (q (w 0x389a01bc049006e 0xdc781404986ca 0xb1c07c8b46806f 0x3a8c5a883930582) (w 0x1cd61de83351e2a 0xc0a01bc037208d 0xb3419148bf811e 0x20640b488c08647)) (q (w 0x3725a3c1d91d9e 0x1fac41a895702ce 0x2b4206ec99d11a2 0x1a444034c0d8c8a) (w 0xd9c1b48c63901e 0x1a544034037806e 0x19146f94c99901a 0x36ae24d89289ab7))) (q (q (w 0x36e65b789b11049 0xb726e1c1351f59 0x1a6449f4a019402 0xa6c7b9493f9302) (w 0x202c28889409ce7 0x135e26b87ec8a23 0x208a523c181148d 0x2622745c82d0d32)) (q (w 0x3b764ce8ed98d22 0x33c278ac0b315a1 0x4f46174cf1813e 0x37840a081ec9ee7) (w 0x1e743498bfa9eeb 0x403c3498e2ea01f 0x87c72e83690f3a 0xf2c228500f806e)))))) (q (q (q (w 0x7ac1ac805d09ce 0xd9c1af818103d2 0xfb202ec21f1cba 0x29ec00583cb20ea) (w 0x4f4567836506be 0xdc10f805d201e 0xb2c1f644e786d2 0x10342cd800b0796)) (q (w 0x12c429f81110812 0x169c27385051882 0xd941b4836706be 0xb40f481851cba) (w 0x403c10f813d03da 0x255a02ec03700ba 0x2782165c94f0d22 0xda401b84e78282))) (w 0x14f7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648864107700828045351),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(23,7969961822627082592394),(27,106113476075567),(30,65289410570967669760229511),(33,7822338328240803946633),(36,8412584591307362893974),(38,5111781294600513032167596247744543),(39,708167595791243854139286085654),(40,20771479611373918284407259527203119136),(46,9298253493972474011695),(67,9298253513216344031400),(69,544755278406032920444406988938),(87,932325396946477102),(96,927837191354318991),(97,1026919683100868776),(100,71334740848004539675189385),(108,68917073743771113484451993),(110,41875712444604633545805676750385307679),(117,544757696257681158551681302668),(118,121508115734677),(128,703177750965524787600633831443),(133,64383048328715367900954771),(137,927821796849270862),(149,87421443252359),(171,6493974574008781381772),(174,309519165923766777377276010522),(177,123615100178952994481725446),(181,1139547611231699131),(183,117570471193471488694116358),(188,122407096840672632358789126),(189,16241918016),(207,837756402579759239),(209,981886983952629915),(210,105558351282222),(217,9335016373882610393174),(226,121508719665298),(234,9150593986187239162008),(242,5866771764703841624203),(290,166029410197518),(291,9335174031210683146397),(293,194621209362531),(294,873790146729820294),(295,873792345753075846),(296,873796743799586950),(297,124804368777350),(299,18943669410322359606202808424385077282),(301,14905419600110310195234),(302,873791246241448070),(303,873793445264703622),(304,873797843311214726),(311,1026919682631073959),(315,1324114368224616454),(319,1094498417932353582),(323,11678310537),(332,117660630597718),(335,737839769391406242160554893322),(343,1053937981860438154),(344,1053944578930204810),(345,1053944579064422538),(351,16644980950),(357,16644784218),(361,871585958838962454437688967200),(364,1059696320886729280101571313679),(369,97318524412051),(370,878289348310679638),(384,282280554500868013210067943441),(385,32340979549718945017839630),(386,1026942225236975816),(387,123709823328401),(389,106114751783032),(391,8412584591307564245094),(394,5132051341429158627531309316374678),(396,9150454358652851724408),(399,864788446912544912),(401,8855504605810728960144),(402,1425454),(404,1378164161628233746),(413,134704335896755),(418,517249969341432039186687935647780430217282),(421,42041866003513379386973340070493716653),(426,1094498966950027442),(440,1135013220513423484),(442,9335174022963675021472),(473,2515266397298923014271456770277404),(474,8265123232005697019962),(475,1053948428227616942),(484,9335169500120178032760),(489,123315045737123898500702274),(492,1135011022429847708),(499,37783101309053012338253841),(512,14499591248083033849922),(526,12027664488512367419398),(530,113263121064070),(531,117661167575174),(532,117661570228358),(535,11419319741546961422224856298497859665496098856992),(540,1876089),(543,1049431082355728518),(550,11585037196439035723823),(551,262473514573395310948597170186),(552,1135040709713608876),(557,9298253517064634851506),(562,7140032177226632345236223594078240),(563,981897982156300426),(564,8634062630277010899082),(565,1053962173263995018),(569,8892294512816187121750),(570,282280555275770889639756472338),(572,3579082729848245190688),(588,18777373889420107560892317077718048802),(598,12470512451469814947858),(607,981902380739747986),(608,1089988771796639890),(609,1089990970819895442),(610,1089990970954113170),(615,8855301930079440609313),(617,846779546028187787),(619,1135039057157390433),(627,16644300951),(628,9335146994218279608473),(632,29319845736439718850330655),(648,8855401009271242760281),(649,1117015860944183313),(664,8412728726838417309849),(665,9187505488733100589209),(669,76171514204269013838307544),(680,547230857286301562250231775387),(694,7896048723000072126550),(695,123314123386407213708361757),(696,66497856833793073716871316),(697,15033376864),(698,9298239962829606887517),(700,95668250337427),(715,9187568539678377894089),(719,1135030266232520860),(720,133603213492374),(735,76169411027718040785748122),(736,783705505234690097),(737,9298262528113656627335),(738,1982691),(741,1008893187613794337),(745,16711983320),(758,1621361843598065703),(762,1121530462063894697),(763,80273610948729),(764,131957033337000),(765,9150670557825929183400),(773,9150688575523980214422),(776,130305953980587),(784,4237577169922119083631047376055497164277121058),(785,1445724207648178236),(786,13429734148749316948012),(787,2515296122368525333366585419956258),(793,7932856640005456601222),(795,1135039063399416012),(796,1080994218401956012),(797,1135037413930541228),(798,1135039063399170237),(811,1825580289944514897476308764278790),(823,9298249016208954138736),(824,123709488177312),(825,70730278001249820706291850),(826,1288114715712815135),(831,1139544311555596466),(834,76473598022154291630325941),(835,9335169527061367193780),(836,76473524289222291362373806),(837,1139513522210095258),(838,1135043461982617780),(869,14351864145614343323654),(870,1711502556964683836),(871,14499438098204019736582),(872,14647012050793696149510),(873,14206428078128464511811598),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,1445717610041507888),(878,3514655),(879,3547451),(880,309519165923766794971811274812),(883,14462634676551925514246),(885,3449113),(886,1581143),(889,3416349),(890,3514653),(891,3547421),(892,3383583),(896,136354475982944),(897,3547423),(898,14499591230488700059682),(899,1982551),(900,3187043),(901,3186983),(902,788217906391629963),(903,14647165200672710262850),(905,13355929156955920621615),(906,3350823),(908,3350827),(909,3793251322183626716508730083762190),(911,3481903),(913,3547439),(914,710651031360953757292124667930),(916,9298140884736309698590),(917,4427745561524495081490),(918,3383611),(919,2031858),(921,968387732895309959),(922,626471110460746133581170319518),(923,9187505493132220924098),(924,80273610948675),(930,3547457),(931,14942313105852063088706),(932,2028448957264014187361744988487686),(933,80273610948709),(934,711649014735487006),(935,121198982830940527811690562),(936,80273610948710),(937,15052993570294320398402),(939,74961665925842512922214550),(940,9298280542513911234761),(941,3383631),(942,3481935),(944,282280555275775397087943393298),(948,10551893412126692425745),(949,109962371203209),(951,3514715),(953,1139547611231568050),(954,1089951383434608754),(957,3514721),(958,1080944184179867760),(960,702641815480746012),(963,3383655),(964,123709756276893),(965,68917073748269213271957657),(966,2974017),(967,3416427),(968,264948790484262715057731133471),(974,1116972981198831736),(978,1139544862318485724),(979,32342381650910976496230442),(982,297140974714950986839901093940),(983,963817603619627039),(984,1053922586415644778),(985,3449209),(986,1917155),(987,1859759),(988,136355885244595),(990,3416445),(991,136355885326525),(995,138555110105300),(999,26296350451642499535708185),(1000,1094493471136465043),(1008,810742502202146832),(1017,684627416971264024),(1034,8966104026902922125513),(1035,87971601784974),(1053,932333094467453073),(1054,12765561280206010277917),(1071,968361341394993287),(1072,1080959577744744497),(1074,837749804301860922),(1076,864771402066083904),(1077,11585118278274758623261),(1078,864774697848676383),(1080,16309330130),(1081,16644522042),(1082,963869287847886934),(1084,981864992377716826),(1086,1008886590141939808),(1087,133605831188693),(1088,64080595611984007657504902),(1090,133605831123122),(1091,1418702609883955260),(1092,9298212975316300472413),(1094,97866602373255),(1096,968389380350853254),(1098,1135006073687965820),(1099,194068164771872),(1100,972895730904776839),(1102,309514329630174497402702397472),(1103,1360181098931675150),(1104,19647258389718843613388814),(1105,1013428126947156118),(1106,73449401725068866288173190),(1107,133605830336563),(1108,4612122915974116802589),(1110,118211594543239),(1111,873792346357121158),(1114,14020088505352482938909),(1119,264937304471297597586477891601),(1153,1441187618846146589),(1158,76473524235186243129000075),(1178,124808999395466),(1180,65587804796810836253736992),(1183,15705227370),(1186,39881261948919520122895509551101239318),(1215,50180425894263872336332128754988285986),(1231,1094495120471548102),(1232,864786795631353905),(1233,1117005965339533409),(1234,1117024664017289336),(1235,2629919),(1236,1117015863091576921),(1237,2842945),(1238,1292568831210160160),(1239,9150666047626010296409),(1240,10551947470165694996502),(1241,5801383230797183359292692140400662),(1242,238048629882912),(1243,157784281055264),(1244,139104596893867),(1245,8264979067335235330075),(1246,8412692696941886718105),(1247,3383599),(1248,981886980193509403),(1249,70730204160229228344852615),(1250,131951059845217),(1251,1080950781651984414),(1252,2028448957264014187371642338213922),(1253,1445681871819456550),(1254,1058466873409683663),(1255,34156139382775536758947882),(1256,1116971880479072353),(1257,1441214007527989280),(1258,8855419025868775497821),(1259,19647258389713345988182033),(1260,8855139778499468304443),(1261,11946606631),(1262,8412683683694915035271),(1263,1753209),(1264,2031830),(1265,10551947470165694996494),(1266,86441775180659589822799886),(1267,309517654212968340240143351840),(1268,11142315338119512449038),(1269,68917073748282960992985282),(1270,8965991420966902775942),(1271,1013406134097330321),(1272,14630723674),(1273,34458075442046894512341010),(1274,118208171557006),(1275,1026942225639629000),(1276,14020088512500382261301),(1277,13577348635934796931113),(1278,1117027414004408500),(1279,109413085282471),(1280,14508844018487257410519054),(1281,1445688469694529562),(1282,1089984369185931361),(1283,37782510824073876090470431),(1284,1013416029701980302),(1285,19647258394216945615552526),(1286,123708548317337),(1287,3121505),(1288,136904298463385),(1289,1013428124329910414),(1290,968361891486449817),(1291,1058448728715903115),(1292,87971601793177),(1293,963850593868234838),(1294,3579082729848245288992),(1295,3121473),(1296,1094495670428213395),(1297,3383643),(1298,29319845736440270149992480),(1299,2842939),(1300,3416379),(1301,2580767),(1302,3121499),(1303,1134987379708313724),(1304,9335079445721964413122),(1305,1139531116141191322),(1306,139103322202272),(1307,1445681871819423758),(1308,1139536612692541596),(1309,878304192523108507),(1310,14765744323),(1311,1414228693312036890),(1312,16980418780),(1313,1139516820342284448),(1314,9335079443522806939842),(1315,932333094467510411),(1316,932347937941610635),(1317,14315123807345938333762),(1318,16980418748),(1319,842261101920067731),(1320,133606032556210),(1321,16309330098),(1322,842270997189091467),(1323,29319845722916825407553568),(1324,986407080079573139),(1325,7084265876919165763648),(1326,968356393055764614),(1327,788217356300238987),(1328,842269348257251467),(1329,14430003350),(1330,932341340804694166),(1331,1139547611231699122),(1332,19647258394225192422604814),(1333,986406526632845459),(1334,2892111),(1335,3416411),(1336,1139547611231748312),(1337,76472970819352134455672992),(1338,2744607),(1339,1085473625686253728),(1340,1139543209829310624),(1341,106113006313519),(1342,990912328639307915),(1343,1134992872366907451),(1344,837755299443515453),(1345,8929061886975671803965),(1346,932332544577454225),(1347,2398292919958622093326),(1348,1089990971155439762),(1349,14508844000472858901004302),(1350,972895731307430035),(1351,95668787273862),(1352,16242098279),(1353,837756402579324955),(1354,1135043461848514747),(1355,3481969),(1356,1135030266030686301),(1357,3383659),(1358,94905289007684416478355482),(1359,1441187618040840209),(1360,2398292928205429145614),(1361,716158662750707862),(1362,968361341596418201),(1363,6369300612288459074867893543829551),(1364,4612208486566060326944),(1365,972888033719558280),(1366,87971601793171),(1367,1135037413930401964),(1368,12550840474),(1369,539789008998963458975094530070),(1370,2398346977998832664602),(1371,23879015370781403396653070),(1372,2089335797133173826439968242941962),(1373,2170465435547780508135207559380998),(1374,11142315338119445266446),(1375,19647258394225192691040270),(1376,8265127720761850642528),(1377,1418669620776534048),(1378,1053944579265749130),(1379,9298167940976341516444),(1380,173177443942432),(1381,9150422825756194070571),(1382,1715904447336824858),(1383,932333094467453063),(1384,131955220938849),(1385,1080987066475610142),(1386,76472970792326687528386754),(1387,109411771653769707727052827),(1388,990912328639144083),(1389,3481963),(1390,109411771653779054783848495),(1391,1135026963334570077),(1392,14698438810),(1393,8633923006042299809964),(1394,68917073721256414755258518),(1395,1080943079768596527),(1396,14020088508102268911676),(1397,14161395859),(1398,1013428127551529110),(1399,15101239507),(1400,105564860842001),(1401,1094495120404332698),(1402,11678310534),(1403,626468994619191868047584755868),(1404,7084252354570109820987),(1405,118211594215559),(1406,8412710711340798935190),(1407,337598992448247222607637803818225264427143),(1408,864770300876283968),(1409,1080969473349509184),(1410,8412728726839155589314),(1411,7084401006900703273116),(1412,968389382498336903),(1413,9187505493132019597506),(1414,10066747431),(1415,136352328163480),(1416,7084387452663326171179),(1417,4464548965583463874585),(1418,623997044361407790160098787528),(1419,8412728729038447247554),(1420,9187577558973133029576),(1421,97868213043334),(1422,783714306764202118),(1423,136904298913952),(1424,106115020226720),(1425,87971601694747),(1426,9298280542513307254996),(1427,720663361889640587),(1428,133603213525146),(1429,337598992448247222607637803809429641166998),(1430,1002758937318736161087940681743),(1431,8966171564951662182538),(1432,1013397337668722827),(1433,9039899997201130422428),(1434,1094495120471548054),(1435,1292583126337929242),(1436,1094498968963555482),(1437,1013412731167121555),(1438,1139544861244612796),(1439,8633918497494601515146),(1440,136905573990569),(1441,118211594494102),(1442,8154384215269987958920),(1443,86446239720617418101612558),(1444,9298140900131283918875),(1445,626472622208523650349258932396),(1446,120410617782426),(1447,10551929440923711389721),(1448,133605831098555),(1449,2842911),(1450,1292566082363932698),(1451,1053958323832209555),(1452,1121520016703504534),(1453,139104597278893),(1454,8634067138824709456076),(1455,1441220604597633053),(1456,5132066196407620016681475903127746),(1457,986391685037965471),(1458,13356005721448725102666),(1459,13355909257),(1460,27808651491856696322809878),(1461,104576031414278396255133725),(1462,134702725243050),(1463,10551803340134145040406),(1464,5756068777307792465944),(1465,60452784991338113027678348),(1466,12765709902292852490266),(1467,1562802403186245664),(1468,29319845736440270149648410),(1469,716156463458951310),(1470,134156727894203),(1471,986376289995956366),(1472,626472924476817990714052501698),(1473,1139547611030290645),(1474,1094503914617913483),(1475,1562782060006162458),(1476,1445681871819456526),(1477,1117025764602151009),(1478,60754426100887966954143883),(1479,123615100291544634567647238),(1480,118761685434439),(1481,1441220604597805088),(1482,1873550777474809888),(1483,801736401586643078),(1484,932332544376094859),(1485,117269494144196338226946082),(1486,37782916796576828725092377),(1487,626471413208890032881827225804),(1488,123709554892945),(1489,10551893420373096783894),(1490,1950127362490499101),(1491,37781330205425513064038426),(1492,122407096840658888262115334),(1493,123617277192009961460531234),(1494,118761685926023),(1495,8412728729037172129949),(1496,4612172457219889520669),(1497,8412728726288393060509),(1498,124805241299082),(1499,15101296673),(1500,7969961829224957935810),(1501,75264635363107906382389448),(1502,136904298954967),(1503,106114483200145),(1504,1639378441600868396),(1505,29319808829428677921341469),(1506,130307229155533),(1507,136905506963637),(1508,1441187618846318624),(1509,8966135536155113177242),(1510,12765561280203929632787),(1511,1139547611231781084),(1512,94904624852840169098043423),(1513,104576695564619044209549341),(1514,1058469622188753101),(1515,136905506832565),(1516,12765561280205473407007),(1517,74961665925842512922607814),(1518,1058466873409683661),(1519,9298276039463033012434),(1520,123709555220639),(1521,75263934274233217855324354),(1522,986403780672577675),(1523,190769629986848),(1524,1139544862318100653),(1525,68010010412656769361313986),(1526,86441406191725022686732313),(1527,9003105606939157643476),(1528,133051108499480),(1529,1558330689396105298),(1530,1418702609883824188),(1531,87971601760395),(1532,119861331779735),(1533,87421308977238),(1534,133597307232307),(1535,1116972981198831731),(1536,123708816728209),(1537,1053937981860438159),(1538,9298212957725321977899),(1539,1032515441575152628765896966170),(1540,134156726722611),(1541,981886983818403975),(1542,131957167095905),(1543,122105197422654854925770786),(1544,1121520016971981005),(1545,1878069771875614780),(1546,238048629981216),(1547,74054491540395679445123098),(1548,1445724207648047164),(1549,1139531114798727325),(1550,1094498968762245330),(1551,1026919682631098536),(1552,29319808829438021958082586),(1553,133605831155925),(1554,60147454136610015368790030),(1555,68916852301775236653883546),(1556,157784281153568),(1557,2398346963154150572054),(1558,2271899778577775247328590166507564),(1559,720663361621205127),(1560,1139540462862295197),(1561,5801308950768048777592174132060182),(1562,139104597352636),(1563,120960977616923),(1564,118761685434451),(1565,711652310518341665),(1566,8855306447427124691088),(1567,9335169527061367455961),(1568,118211594018951),(1569,7383693401798483610300883088785451),(1570,1139513521471725722),(1571,12765628834750780817487),(1572,972895731106177177),(1573,9335079443521531822237),(1574,13577348638134156230704),(1575,1094498968963580119),(1576,1441205211435073561),(1577,14020088509751939129436),(1578,8929206035155875692742),(1579,1558361475721682970),(1580,1094503916765667467),(1581,1085473625686147217),(1582,130306826453197),(1583,1139544311555875029),(1584,118761685827737),(1585,16644243480),(1586,7564079388915934544008),(1587,1715924790516842528),(1588,37783211944482009621430304),(1589,8966104026352293486731),(1590,1058466873409495179),(1591,76473745663672971553325268),(1592,76473192009122789901680778),(1593,1139516821147566234),(1594,1135043461982617789),(1595,564566551012904980684949651611),(1596,1058449279075721355),(1597,601703845423247139973876596883),(1598,123705796304985),(1599,132506721845357),(1600,8929206035155875651785),(1601,8412710713539151020189),(1602,972895730502123655),(1603,1139544862318362829),(1604,1089973375546343570),(1605,9187505488733838868674),(1606,1441220604597854240),(1607,981904030141407378),(1608,11806479192865622065184),(1609,9335169523210190807213),(1610,102815478497427),(1611,134706416558269),(1612,16241590296),(1613,15101263965),(1614,1418684466264162330),(1615,7158183480144327598237),(1616,133605160050835),(1617,34458075581659033186435112),(1618,1121529913046409394),(1619,1094503914685292717),(1620,1094498968963268755),(1621,1085497268139040939),(1622,8265136760399987286172),(1623,1085497268139040913),(1624,1085495067303846033),(1625,626470506071704371203474423965),(1626,8597155634079757615298),(1627,8892357563211104788625),(1628,1094477525466398854),(1629,133603280773274),(1630,1013412731167154318),(1631,1094478076094660755),(1632,7342524800849396482188),(1633,8596975459854200217740),(1634,1121529913046163637),(1635,7969961801734012715143),(1636,103366643761299),(1637,94905289007702009469853725),(1638,10551947455322220896270),(1639,76472970792326687394119834),(1640,19647258443765338347929626),(1641,9298023808193931870364),(1642,73148055835491134084399250),(1643,873796744135131270),(1644,968389382431228047),(1645,968389382431228038),(1646,8080642291464433459334),(1647,1080987069696835680),(1648,1094498968963571890),(1649,1094498968963571893),(1650,8043748777478558138458),(1651,11806208973588706598929),(1652,968391031765778567),(1653,1135039063399309484),(1654,968376734960574611),(1655,48060409819999336426815512),(1656,986376289995858059),(1657,1914088672081821738),(1658,8929061896873693036678),(1659,76473561110659443088392348),(1660,309519165923789295375412863002),(1661,1950085030084952102),(1662,128107534688406),(1663,1974499),(1664,15369650290),(1665,8744666513181148037259),(1666,1121528814205870256),(1667,8670987648569556943002),(1668,8929061896873693036687),(1669,1053944579064422543),(1670,995413729444282515),(1671,96718677547955175890878481),(1672,1008911880251637793),(1673,599229175598864247485581377675),(1674,1089992620221554834),(1675,134156727959730),(1676,37887541686857013784266881230458519696),(1677,7637740263321761865758),(1678,1139531665762648237),(1679,128107467563142),(1680,18777373921608059592012752877174996998),(1681,119311374540934),(1682,720663362090942603),(1683,837748703112060986),(1684,1080977172750008378),(1685,927847083938684992),(1686,1080987069697228864),(1687,16107880560),(1688,711647911263723535),(1689,927828394320977935),(1690,1080987068756779072),(1691,1080969470195392576),(1692,8264843975289668640829),(1693,932325396946477086),(1694,1008893185533534238),(1695,1080987069696950302),(1696,1058469622188712090),(1697,129207985119329),(1698,842261101920100502),(1699,131948241231951),(1700,131956428554319),(1701,7600896314770914394139),(1702,8855274911783164182555),(1703,12987070831177165439005),(1704,76170628652458287556034715),(1705,927828392241012766),(1706,13825138766),(1707,14362984526),(1708,1982659),(1709,1117024664754782305),(1710,123159664451680),(1711,131955757424719),(1712,7600923336362504347663),(1713,1089970077414260850),(1714,1116991675178483832),(1715,837768498281513018),(1716,986391134678106271),(1717,788217906391597191),(1718,64986625781299094461030535),(1719,986376289995923603),(1720,1080987066475077662),(1721,837748702038319162),(1722,927843787484176442),(1723,846779545692659851),(1724,927843785403801658),(1725,133055739748507),(1726,810742502202261534),(1727,118209446797447),(1728,711647913545687070),(1729,864790096045736000),(1730,1008911879311859776),(1731,97868280176775),(1732,1135043461848514738),(1733,7084337941660231131200),(1734,1008911879311581248),(1735,977368540582690958),(1736,968389379277136014),(1737,7084391984856363483200),(1738,12550840490),(1739,995415378779332754),(1740,9335106460720444039306),(1741,12765628834200420999194),(1742,1008919578712080442),(1743,564568365360901125458321621136),(1744,96218677321870),(1745,8264857502583775559738),(1746,1013397337601654926),(1747,837748703112208442),(1748,1080966174814773306),(1749,113257281798241),(1750,7932942218844341231769),(1751,537330963897019790231537418384),(1752,86744375574962615928217629),(1753,1080983763846643791),(1754,1080983771161567322),(1755,9150287705671201398812),(1756,86446239585456102966550550),(1757,9187577545778120958102),(1758,1117020815122301078),(1759,616559126632581996418067185799),(1760,9187573047676051800214),(1761,16241598615),(1762,282281160255261575416230772770),(1763,968361891486474387),(1764,8412728725738905682080),(1765,8966086007002491936902),(1766,788217355763310608),(1767,73148055835466941607329927),(1768,1080977173152276544),(1769,131956429406352),(1770,968370137823658119),(1771,968361340858089606),(1772,75264044968212307621019794),(1773,1121521664494239879),(1774,68916704768357243050016915),(1775,71637267540893617756922050),(1776,968361340858146959),(1777,1089994819513245842),(1778,986391685037899935),(1779,968383331963191431),(1780,510083890325488161882828259462),(1781,1053921484756230223),(1782,1859755),(1783,1116971880478941263),(1784,23878683284360327426474001),(1785,1117024662808625249),(1786,846779545021571211),(1787,1139547611231781052),(1788,2957607),(1789,927825093705531409),(1790,9335151511563211866284),(1791,1139513522210095274),(1792,1135028616763613340),(1793,9298172442926029996188),(1794,1099011912359174291),(1795,8633787863964255625246),(1796,6494042137350181625991),(1797,15101263905),(1798,76473561164692741804105885),(1799,65289410570967669760229521),(1800,123709555220625),(1801,1121528814205739184),(1802,7490215850328657715346),(1803,1139547610761617589),(1804,10604142622),(1805,16241639454),(1806,8043492043707663343646),(1807,12765628834750780792858),(1808,14362591262),(1809,599228873441254880666002768072),(1810,968389382431170695),(1811,8412526041213537943702),(1812,76472122120488911333630093),(1813,9298212923638247186507),(1814,91270203826323),(1815,675620217716523094),(1816,8302021236950171861131),(1817,1080950778497720350),(1818,8412728719690920362137),(1819,10604191774),(1820,7932942212246130442326),(1821,1053963822531436699),(1822,123709823377553),(1823,9298167906338033598497),(1824,9298276039463032750258),(1825,1932061834408574990),(1826,8929061897423448850567),(1827,12482961466),(1828,14362820666),(1829,4564039872868341008046624271810618),(1830,4612208486566060097565),(1831,65893320073950822701056135),(1832,1634859997224173600),(1833,1134986279256858703),(1834,1135020365459718241),(1835,37782916841612276182507549),(1836,79171683098703),(1837,7969961827025531617414),(1838,87971601817747),(1839,68009161628214154310049856),(1840,7084252339176946802713),(1841,113259362263142),(1842,1116971880479072335),(1843,1117005966950203505),(1844,1117005965339402257),(1845,123152886448207),(1846,123154966913126),(1847,8412728726838350250144),(1848,13355924648408021327914),(1849,264946977058585754074440130586),(1850,37783211917454912755327005),(1851,846779546229465235),(1852,1139543211641249949),(1853,8929174500610688794774),(1854,76473708765689468830515373),(1855,1139540463198101692),(1856,68917073748281861346967709),(1857,6936818041613878378638),(1858,1089984369185931377),(1859,124806650757288),(1860,1026923531391565992),(1861,14362574876),(1862,8412526040113757872262),(1863,1135041812513841332),(1864,9150566931049000927325),(1865,968360791436935192),(1866,5111783788315420822728589188989128),(1867,1099011914909573335),(1868,1094495120471548039),(1869,1012654900665982928595003260938),(1870,990912328102273181),(1871,8412557564211637756058),(1872,1090000867967975594),(1873,133603280773290),(1874,133605830860978),(1875,76473708765672976156090523),(1876,8154424767462272884882),(1877,626472622208523650349258932401),(1878,16711966892),(1879,1094495120404078731),(1880,123709554942109),(1881,7932816107608877383704),(1882,716155913770188824),(1883,2398346971951317434382),(1884,810742502202212376),(1885,73753441168057331587858579),(1886,846779546028318867),(1887,1139543211641364653),(1888,8929197027404918669462),(1889,927840490828922958),(1890,80273610948723),(1891,1117024657037074511),(1892,14630674522),(1893,16242131034),(1894,981870484633411611),(1895,86446239585456102966550542),(1896,12483190842),(1897,38884340828257813667862648739894386702),(1898,9335156015712460841136),(1899,8265123242997524987979),(1900,16912449657),(1901,8929151935873978343439),(1902,16913465468),(1903,1008905284121591904),(1904,702645114417979425),(1905,711654509138894875),(1906,6862891406993494630427),(1907,225322920576877649162462814222),(1908,9298275989428407902297),(1909,98967590600806),(1910,225322920576877649162462814225),(1911,136354475171936),(1912,8966144560948835467414),(1913,1094502817254269129),(1914,139103322177693),(1915,12322780866295170981919),(1916,869298093987979409),(1917,720663361889624199),(1918,11806425149670160719904),(1919,8265069139324829949967),(1920,10588994098295986184221),(1921,1982657),(1922,2398288416358994722833),(1923,8855301942176215605295),(1924,1080969475564880044),(1925,109412398870107956040917039),(1926,8302030247994227081244),(1927,594269253716565678909459382412),(1928,711652310853885985),(1929,138555110088899),(1930,8855153306895771590753),(1931,134156727763131),(1932,124806113878154),(1933,869297544030847121),(1934,15033327712),(1935,27808651491857247890653210),(1936,2454436501159933558788927737159714),(1937,86441553675605619815735313),(1938,264946673646399610962649014289),(1939,1950111969327939609),(1940,529896976653212099988375126046),(1941,747805852612901954708832616486),(1942,123315045737123898500644930),(1943,91284746525813397331984424),(1944,16242180192),(1945,932347937874485393),(1946,1094495670428459155),(1947,788217906391629969),(1948,131951060000865),(1949,720663362090967179),(1950,37783396411922745173442592),(1951,1094477523855728775),(1952,14020088509750865256508),(1953,5940414605465745891388),(1954,932341340804661275),(1955,8966135553199758000274),(1956,63145348290970494991996903881989120026),(1957,1445740694684819470),(1958,10552217703737335218207),(1959,12765583798204147130397),(1960,11584825526706189361181),(1961,1139547611231649980),(1962,15975236169797300600849),(1963,136355548913776),(1964,6936682921528617173085),(1965,75264044999739702894657693),(1966,9187505493132153733280),(1967,9187505493130475733149),(1968,16107069552),(1969,9298239962829606625341),(1970,8043492070650799079567),(1971,122406174417886809864421391),(1972,264946977058585738679398146062),(1973,16644833376),(1974,1292559484488859662),(1975,1032515439619671655611281924127),(1976,86441553765684210439553055),(1977,87971601719431),(1978,968361891486384273),(1979,124806650757273),(1980,104576031414278396255363103),(1981,32342344752912630030786589),(1982,16980476085),(1983,7895895597313065795670),(1984,139104530219189),(1985,1292601816894406685),(1986,9187505493130475708561),(1987,16913186940),(1988,1753241),(1989,9664389136),(1990,14631485530),(1991,1032515441575152628214060523546),(1992,8043708243427744768027),(1993,9150688575524651630772),(1994,15033172055),(1995,13577312604388663779376),(1996,2398346963154150572046),(1997,12885614656),(1998,117660630597696),(1999,8633940952812857188395),(2000,1032515439619671655611617468447),(2001,226503757791264),(2002,1292568831142920221),(2003,16644292638),(2004,12885893184),(2005,16242098278),(2006,1982678),(2007,14362476560),(2008,1010193227901060132631034298434),(2009,117269973917192982993895490),(2010,73450287285873046319087750),(2011,846779545893945483),(2012,76472675437228434505547921),(2013,981871590655615111),(2014,96723363809133160428855328),(2015,842268797897433222),(2016,76472970648190606449524875),(2017,8080601748622762098766),(2018,136349106462736),(2019,981886983952621703),(2020,8707655931444491026493),(2021,37782510941182860168790047),(2022,66196547657538609962229900),(2023,264946673867810079443064709137),(2024,80273610948695),(2025,9150639005139001606187),(2026,113263121064075),(2027,136355683876942),(2028,1139544312159625389),(2029,16644685902),(2030,37783396411922195417628704),(2031,1982585),(2032,8633778838071021232156),(2033,702640713217089569),(2034,1080977172749623354),(2035,16242311280),(2036,1135043461848580283),(2037,5829860261057596014622),(2038,1134963187700703323),(2039,8855491110951476633678),(2040,1080949678986092572),(2041,1080962878159519856),(2042,7600761173241754034209),(2043,41875144472763757057525538908229812372),(2044,1139547610761838780),(2045,134156727959762),(2046,1089984367172657249),(2047,7600716159789227188321),(2048,16644571200),(2049,7084252339176946802719),(2050,117660630065216),(2051,136353804714048),(2052,104576031436796394391986205),(2053,1562817797959811164),(2054,58035339130936131205513280),(2056,1026919682966642856),(2057,9335169527061702779053),(2058,10551803340134145040398),(2059,1418683915904303130),(2060,5801348568476083368658189708288032),(2061,16242262122),(2063,6369300612288459218998474782474287),(2064,6369300612286688061334925932847151),(2065,16912449651),(2066,8855491099955487432747),(2067,7600896314764337471503),(2068,15704416362),(2069,10551974491763392094230),(2070,6369290704535133481699118665924639),(2071,1134986279256989775),(2072,1753281),(2074,14362869824),(2076,981883686357368922),(2078,963826397430882327),(2079,136355549724784),(2082,16242032718),(2084,136353804828750),(2088,76471679380617293550944424),(2089,7895891089862395871265),(2090,708176661701634622544108970016),(2091,9298275991627162722397),(2092,9298086840441269624910),(2096,9298276039460482670765),(2097,5801393130689613225708247631265823),(2098,871584749913088801011032358944),(2100,684603224963620951),(2101,11585361491348481859613),(2102,1117024663345307727),(2103,8855139800492855271457),(2104,940910601039015841510602686524),(2105,264946977058585738679398121486),(2107,626472924476817994559859818664),(2109,1094477524929470599),(2111,5801279234161443803717103689916438),(2112,9298276039463033053394),(2113,76171477324282318244397250),(2114,76171477324292764208873678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7419b8a5d13c1 0xd941b482d7151e 0xcdc58d500f94f6 0x20bc56e8820a03b) (w 0x2b744995033904a 0x40cc45a899112b2 0x1de43de87771536 0x12dc3209082a067)) (q (w 0x40de31f87b51d2e 0x119463fcc7f2065 0x169c54c8dbd1dc2 0x18fc1f583670c82) (w 0x40c481b8a7b06ca 0x1741b4900f0026 0x3bc2819c36910e6 0x40ee25b819710e2))) (q (q (w 0xe0c34883a91059 0xb4c3bf86df203e 0x1a444c742d389ae 0x3ba46db89af02ba) (w 0x27d40b082d31352 0x2a64606864b0166 0xc9c6d489e12076 0x403c8198a8f06ba)) (q (w 0xdc2d382d714f6 0x174770836506d2 0x31fc6ba42d386ce 0x40dc6de8a9908ca) (w 0x169c31f864113c2 0x4212232c00d1dc2 0x135e25b8e971612 0x7bc4d7c0b90c95)))) (q (q (q (w 0x30343da84d7034e 0x2409e846513c2 0xb5c1f582d3000e 0xd941b48367006e) (w 0x2a3c71642d380ba 0x1940d344658012 0x29ee25b8c4089af 0x7b403281a714ba)) (q (w 0x11944f0814103d2 0xdc16b805d05a6 0x2ab202ec36506d2 0x3dd44f042d38326) (w 0xb5c02e822908ca 0x1761b28369006e 0x7a253bc3cb14ed 0x1743974c7f8302))) (q (q (w 0x34240f6405d86d2 0x194a6bac14108ca 0x3b6c3f44da9955e 0x36f623d8e3a9b6f) (w 0x346a148c291087d 0xb5c78340bd817a 0x346e0978eb2887f 0xb92716c12d1d69)) (q (w 0x25b418742e58026 0x38e62758e38861f 0x3cea71dc3692025 0x3cc73b4eb3843a) (w 0x2f2e1958bca81e7 0x39f25cfc58d173d 0x17346164e7784d2 0x39f619c8eba985b))))) (q (q (q (q (w 0x3c124ebc20113ad 0x17343134eb58402 0x309e5708c268c4f 0xe5212ac2551e41) (w 0x5c17245518aa2 0x2e7e33e8b9e85cb 0x344a454c2111151 0x12443254ebb80d2)) (q (w 0x4f409b824e9db7 0x3ba634889829dc3 0x103c3394f05932a 0x19ce23484c109b6) (w 0x77c0cc8dcf1c71 0x26bc52e4dcf8282 0xe541c980670666 0x3efa4d7c9f50282))) (q (q (w 0x3c8616b8f078012 0x3356620802d19a9 0x11441b483b920c1 0x17602e8f03066a) (w 0x3082228c2c7183d 0x37b47a34c2182da 0x3a8c1c981990322 0xaba6f6c3bd066a)) (q (w 0x3a8c1f68df50582 0x35ec57e4df5877a 0x1a1c3628481135e 0x29341af81410c16) (w 0x2bfc32549af877a 0x36640cc819114ba 0x1684751839300d6 0x5041de89af066a)))) (q (q (q (w 0x26be11284eb05ca 0x2bfe01b82291715 0x2cac33083e919ed 0x192c62f8757096e) (w 0x89410f81410f6a 0x2bfc16b85a7006e 0x1f8a57fc05d2062 0x1225c5c7eb0d22)) (q (w 0x324e1de8a4d1926 0x366666c8e4f19b5 0xdc1148c0d15fd 0xef4526804895ff) (w 0x98c18a8e768093 0xef452683b70092 0x30d471340498c7e 0xd7c305836507d2))) (q (q (w 0x175c67b4c0d9c76 0x12dc1b283e9062a 0x1ed46068c5f0eae 0x18fc112821f0b4e) (w 0x40c401b814115fe 0x8961b482d700ba 0xfb41668de11879 0xd7c1de868719da)) (q (w 0x2bfe1b28d7487d3 0xfa60a081ed07d2 0xd7c0a08c931be9 0x1b0c19183ec981b) (w 0xd740d38661079e 0x2974620802b096e 0x7a40f680651bc2 0x303423283650282)))))) (q (q (q (q (q (w 0x1672191c36507d2 0x290474b86c30376 0x317c2eb84110baa 0x1247438aff062a) (w 0x7a41af832314f2 0x8941b483650282 0x169c01b805d2062 0x186c4b0403785ae)) (q (w 0x8960078eba80bb 0x2934639836508a1 0x385218ac3bd0d0e 0x19ac2ac8555066e) (w 0xfa608e8b6e8647 0x21f2520c3fd0cc9 0x19142334aff9d66 0x4f456744679d42))) (q (q (w 0x30d60b68836981b 0x333261ec1fb0f95 0x20dc639c08f03ea 0x324e42e87ed12b2) (w 0x1fa44aa8c731065 0x2dc43f84c7390b2 0x21740f9883696e3 0x215c0f988309aeb)) (q (w 0x38ee0f98b6e9beb 0x38d6183857d1c69 0x2dc65b881f31879 0x27ec4fc85c91b89) (w 0x1f2261ec61b1e16 0x5b40ae4dc59bf6 0xfb4160905082bb 0x393e1af83bd1d46)))) (q (q (q (w 0x3aee416816d129d 0x3baa79dc33304a1 0x190c192500f8d22 0x20b41f48852a027) (w 0xfa649e88c9100e 0x3fa280fc5650b59 0x37d44054fe98c7e 0x1ed41db8e409beb)) (q (w 0xbfc3f143b7866a 0x116c1db50319306 0x2f6a22dc72f066a 0x26525edc3f9080e) (w 0x127c3f150339cce 0x1ed454a872ea083 0x272222dc45b0c8e 0x8dc2dc49c984e6))) (q (q (w 0x1fac11b8512a087 0x1f9425289608a27 0x412e3368e96a08f 0x22d42b586b5129e) (w 0x8dc736504d8752 0xc9c67042338466 0x1b7c665844d129e 0x39b61d4904d0f8a)) (q (w 0x253c0bc8bcd070d 0x220c33686af1d2e 0x31f43504179920e 0x1e0c36a81790d66) (w 0x1c4c303824b00aa 0x1e8c5118a9b0f66 0x25fc4fd85eb0f3e 0x1b7c4f482db003e))))) (q (q (q (q (w 0x241c44186550e46 0x186c4fc829b12d6 0x1eac61e4179874e 0x19541d381790f2a) (w 0x150c30341799106 0x1e7c36f8a9b070a 0x3a5c327894f0f56 0x2ba435a866d0d3a)) (q (w 0xa6c30d869102f2 0x3cbc38a878482f3 0x2a5c38989fb0496 0x1eec3e087231536) (w 0xa6c4af81790f8a 0xc3c30d8325006e 0x1a444c488c91302 0x1ed44f082ef07d6))) (q (q (w 0xd7c397865508b6 0x41345078d4e82f3 0xc3c119882c861f 0x7c4348895f1352) (w 0xc3e32489288467 0x1f1445587030ed2 0x2a4c3f1904d1cda 0x8b411d882d10a6)) (q (w 0x23240f88233046e 0x4212119c61b0d22 0x150e74b84b70c92 0x3aec2b58e1f061d) (w 0x22ac5118543129e 0x20b48268e6d0f76 0x8cc1f68eeb0796 0x262446489810c36)))) (q (q (q (w 0x1ed44f081790d22 0xd9c1af872f08b6 0x3a420bccee906ca 0xea445a86b52096) (w 0x2efc2894233906a 0xc3e1af83651aca 0x4192026c04d12cd 0xdc82b88b30c92)) (q (w 0x144e0f8836712ce 0x1da42f5c6491261 0x216c3f58167205a 0x7c4289822d0476) (w 0x23444ce88350752 0xc942ec8f0a8a27 0x186c177830b0c9e 0x5840a081e88bb3))) (q (q (w 0x23444ce8a9d2042 0x387c2f5469d906a 0x150c748895702da 0x1dec289869d1166) (w 0x1f0c38186df1446 0x20d411987c50f76 0x263c30d88d113c2 0x2652119c99d132a)) (q (w 0x504504430f861e 0x144e046808f10b6 0x26fc3c7879f0bb1 0x259c28989e90e3a) (w 0xbbc1858325006e 0x2efc3f5830f07da 0xd7c1b28d650796 0x261c468898f0466))))))) (q (q (q (q (q (q (w 0x1cbc0bc899d132a 0x5e622d89e10f6a 0x24a44af823b2081 0x302441e42338d22) (w 0xc2e3968a230706 0x2c14189848316e5 0x127c2dc85b70fc6 0x2ee2187c92912da)) (q (w 0xf2e25b8bd5160a 0x1a447758671061d 0xd9c1af82330ae6 0x2784789864506ca) (w 0x1cbc3238325006e 0x15ca119cee902f2 0x8ec732430f846e 0x2fdc0d345439262))) (q (q (w 0x50423285d983d2 0x28a48358c068d3b 0x216c0f98f710df6 0x3a444ab816d0d3a) (w 0xd9c1b283cb101e 0x20d41d485430ce2 0x23444ca891912f6 0x27843228931133a)) (q (w 0x191c192803712ce 0x8cc22d81790e5e 0x21c5df8e6488b7 0x1914498845b06ca) (w 0x8cc4bd89950e5e 0x12dc2aa408782f2 0x212c2b5815c82f3 0x57641f88551026)))) (q (q (q (w 0x215a119c08f1401 0x142461c415d82ba 0x1a762548bb888b7 0x15ca350c7031e99) (w 0x3332357c325006e 0x230440c87d3011e 0x2a745158f228f07 0x20b454987e3129e)) (q (w 0x1a444c489811192 0x8b40f88e370f0b 0x21fc5ef47958476 0x1e543cfc4b70646) (w 0x18fc3da86af045a 0x21c7f4832513c2 0xc9401b830f0e5e 0x1cc42898e42861f))) (q (q (w 0x2a9c42d87eb02ce 0x8dc116823b106a 0x7c418788d112ce 0xc9401b89e10c7e) (w 0xc3e39780871fd2 0x7b4232903709ad 0x13ac0a082e503d2 0x38dc5b8878488cb)) (q (w 0x17ec16883d889af 0x135c1eccc5b063a 0xc94357867106ce 0xc3c1b284650f3e) (w 0x21c7f4863f0f6a 0x37226bc9e10e5e 0x216c748867107b2 0x1e7c26b899d12ce))))) (q (q (q (q (w 0x278431f87b508ca 0x1cbc7f48325006e 0x376043830f06ca 0xd7c1ecd00f1ac9) (w 0xc3c1b280dd14ee 0x413b40dd810e 0x92438289f30e22 0x17242e687128003)) (q (w 0xae419f82810002 0x27a45e8838505c2 0x1e3c38f82498536 0x5dc37d86ff1452) (w 0x21c32180dc861f 0x8b44d78dec810f 0x98c1fe8e4f0e6a 0x19143da82af16a2))) (q (q (w 0x3a8c344839300d6 0x21c1de872f066a 0x39dc1af905081bb 0x37b2232c3bd06ca) (w 0x93c39a813d0092 0x1ac15783fd15d6 0x3a8c3da83930cd6 0x374232863f066a)) (q (w 0x3a0a024c087077a 0x1a1c18a845103be 0xef4526835f06ca 0x1a4473340dd87d6) (w 0x1df47ff887c83bf 0x29c5688f3088cb 0x11960328ebd08ca 0x8dc0d0857f0695)))) (q (q (q (w 0x3a0c032864908ca 0x414418a84511d7a 0xfac1af83650d0e 0x21c1de8a4d01ba) (w 0xd7c75540dd8092 0x191c1de80dd07da 0x414206ec0870092 0x1ed433f82a106ca)) (q (w 0x37432383351d46 0x21c1de80490c86 0x3762bf83228093 0x1fac0b385131401) (w 0xc561928fd3106a 0x12dc595866119ed 0x504116821f0eae 0x2f421a5c7b518be))) (q (q (w 0x2bb45184465864e 0x1b141fe835904d6 0x135e33286671bfa 0x121a06ec4b701b9) (w 0x2974246863500fe 0x2c242838ae51462 0x19840618a6315da 0x1fe2eb8359066e)) (q (w 0x26543f582ff0629 0x3c944a742ff864a 0x1a444c087e32062 0x3747d3887305fe) (w 0xd2c7b582370476 0xdc3da864b06ce 0x1cbc024832513c2 0x3daa1a5c1f1010e)))))) (q (q (q (q (q (w 0x150c4ca448d806e 0x398c4c145138d22 0x144e11d85130a87 0xc941a58645091a) (w 0x144e2898f6a8697 0x172601b822d1ed5 0x26043f19031117d 0x21cc17f8ecd0d22)) (q (w 0x3dac11d80dd1f4e 0x7c401b87b50b92 0x144a17fc32513c2 0xe641e782ff0c8a) (w 0x12419280370696 0x16e217fc0870e5e 0x19ac1fe834b94e6 0xf2203fc5d700fe))) (q (q (w 0x135c1e4c3cd201e 0x192c1b28f6b00fe 0xc944f080370f6a 0x21c17f835f0e5e) (w 0xf362ca85b680ff 0x135e2a186912065 0x135c18c8313201d 0x1fc322835f07da)) (q (w 0xd941e482ff06ca 0x36aa03fc08706be 0xc4e03f82ff8c92 0x192418986911345) (w 0xc4e7828f6b00fe 0xd7c521836507b1 0x19240ef8e628633 0xc64189823b00fe)))) (q (q (q (w 0x1fe782808700fe 0x20fa0efc48d0649 0x9244a743138f06 0x11dc31342499302) (w 0x387c17982f70746 0x24c418a902d15ba 0x263c41a87eb12ae 0x1c7c1248691111e)) (q (w 0x1bfc5148a6f0f1e 0x3e9c7678ecd0df6 0x3743208d3310e6 0x8dc11d872f0caa) (w 0x193435681f1045a 0x21c4f0863f0f6a 0x77c024832500fe 0xd7c53c83d88093))) (q (q (w 0x1fc043804906ca 0x3dc2024c07f0c86 0x2f6a03fc09d061e 0x35206ec40307fa) (w 0x13843ab41df8102 0x328419b813b0cd2 0x4ec52c42f38976 0x21b461d884085ef)) (q (w 0xc5610a87d4861f 0x6fe06981bf019d 0x373218cc1911559 0x1fca1b2cd8b0432) (w 0x6546c983a3842e 0xc3c0f8836503d6 0xc660f8830f0632 0x39021e4c7b71529))))) (q (q (q (q (w 0xcd45c287b51796 0x2ab223bc19507b3 0x85c434448d843a 0x32e409b84771c5a) (w 0x3c5218cc30f0632 0x4ec58d44d7813e 0x75c7d345138666 0x16b43bf85438e06)) (q (w 0x6740c58adf0b93 0x17362fb83d902c2 0x1734313c6911351 0xbcc58d81170282) (w 0x1cbc19a83190792 0xc664f080490b4e 0x1444c086451b55 0x25ac4c488e51306))) (q (q (w 0x1244398691120e 0x29722e6c319064a 0xc3c58e814117ee 0x278402485cd03e2) (w 0x1ef43668e968b9b 0x31442b2873d129e 0x260430d83a11626 0x26244728983100e)) (q (w 0x191c3da88730d22 0x278439780490b9a 0xd940f643198632 0x293a1b2c1f1025a) (w 0x4d471745cd8446 0x1a261298a948ce3 0x32e4357c13513c1 0x1b3618c872f0792)))) (q (q (q (w 0x3d02382c0ab16f5 0x336a388c56518ce 0x253c2af84b7139a 0xe8444e89811e7a) (w 0x241c4b5898900a2 0x277c4398691026a 0x1c4e0248fa905fa 0x214c58e8eb30ea1)) (q (w 0x814348882d0fc6 0x1c4c0f882110432 0x1cbc19280491f52 0x2242389c3190d9a) (w 0x4d42b2894f096e 0xe844ef86911e7a 0x4b4382473590e6 0x81434887e310a6))) (q (q (w 0x1cd476c47838432 0x1cbc3898fa90f06 0x1c4e02483190d9a 0x3ba239ac18d184d) (w 0x159455447138e26 0x1a4434f83a1129e 0x3ea42d58ed910e6 0xa6409a8501096e)) (q (w 0x1cbc38985090a1e 0xc6602483190d9a 0x2df47a386bd0ab5 0xe4c1cb87b500de) (w 0xf147e045ab970a 0x368463b469f872a 0xf041e2819d00ca 0xcd41548ea3072e)))))))) (q (q (q (q (q (q (q (w 0x16ae19a85aa8d7b 0x1574366c4fd0921 0x3f02389c0a308be 0x403234fc69f0546) (w 0x21040fc881b030e 0x1247d447839b26 0x16ae00785aa8f0b 0x5042d586911f55)) (q (w 0x7bc04f8f388f2b 0x214a3cac3190f2a 0x1e8e34887e31d6a 0xf1c03a80ff1eb1) (w 0x1dec55981490b5a 0x1cfc3a187130dd6 0x214c24d89d31252 0x5143d18691100e))) (q (q (w 0x1cba07fc00f022e 0x1e5407f87b39972 0x3fe3c28319064a 0x2b643228945108d) (w 0x157c08b813701ea 0xdec14680d28f2b 0x1e540f7823f1e12 0x295c55f808d0936)) (q (w 0xa4c1cc83c71e72 0xe5c3458393054a 0x3fc2fb833318e2 0xbf418c85a70092) (w 0x214a07fc3250f0a 0x3f7a3cac6911566 0x6743ca81171972 0x214a3e0c1950316)))) (q (q (q (w 0x1e545f88691207a 0x66c0c381911972 0x1f042fb851301e2 0x311412140ff81fe) (w 0x7bc0f4809f00ce 0x107c51984148bef 0x169c31380fe8f2b 0x1fec1e38c9e81ff)) (q (w 0x84410b830f0fde 0xc6402480ff03e2 0xe6455f40ff8f0a 0x1f061cb83930526) (w 0x3fe3d986af01fd 0xe541c98333049d 0x1f0e09a8f7e8f67 0x22460ca818b1025))) (q (q (w 0x1e02455c12d1fd5 0xf8a45ac1910306 0x3fc77448bf9396 0x25164d389d281ff) (w 0x1a447d3894f1362 0x1c4c6d5497f90e6 0x3ea44bf87a30d22 0xc9402484e7028a)) (q (w 0x1abc08b800f01fe 0x135e26b81ee89cf 0x4642d686d71f61 0x1d0c3bd84a10a32) (w 0x214c4a7811b13a6 0x220c483896b100e 0x12c192897f0d22 0x1046258fb88a33))))) (q (q (q (q (w 0x1d4357c0cd1e1e 0x4c4e280a3045e 0x126c49487a392da 0xc9417e8bc3105a) (w 0x1dbc16c830292ff 0x19142a38a811302 0x24a446485a90f46 0xa6428084a90936)) (q (w 0x5dc4bf85090a1e 0x1a444648853129e 0x1247d482fd0a32 0x3fc27384d7064a) (w 0x2a0452b43038632 0x36aa26bc55f0b16 0xbf426b855b08be 0x12bc3ca8daa8f47))) (q (q (w 0x143c14c85010a0a 0x1a444b687a30a12 0x12427383031f52 0x4c07f83250632) (w 0x4c05186ae8607 0x206c69584e780ea 0x2c9c187884103f2 0x7c447184a50faa)) (q (w 0x286459387c883f3 0x21442738d528d5f 0x1abc1878d111026 0x84410c8205042e) (w 0x7e60f885a703f2 0x2c9c18ac3150ff1 0xc0a357c1f11432 0x7e618c804903f2)))) (q (q (q (w 0x31ea181c13514b1 0x3f7c09d82f3066e 0x32823d1c5a713be 0x2f0c4ef8fdf0a12) (w 0xbf44a787a3105a 0x12f439747a39192 0x25fe17e84d70ab2 0x143c4d483030531)) (q (w 0x1243d1897f0a12 0xc6434887510b4e 0xc943c281f901fe 0x1d3445581e88607) (w 0x2ab471b47a38fe6 0x7c410282170f46 0x7e60fc87850606 0x206c096820b0ff1))) (q (q (w 0x1940f8818103da 0x1e1680188408607 0x312c20a82cd0191 0x107c06880cd1e1e) (w 0x2714494822f0922 0x277c7ef84e90936 0x2f0c41681810a32 0x1b400982fd129e)) (q (w 0x23244b6806500be 0x1240fc8fa90d22 0x32607f8319064a 0x15544ef84b71fbd) (w 0x1b417e80c909ae 0x3fc0fc8fa90d22 0x32618c83250092 0x3a5c1c38c9d129d)))))) (q (q (q (q (q (w 0x33d414d83270f72 0x19143da89811636 0x16a428089290952 0x26a414c81350936) (w 0x232406485090a1e 0x58419285a70d22 0x3c02480ff03f2 0x143c28082988193)) (q (w 0x3dc5cb40ff8a12 0x7e434887510633 0x2fec52e40c98192 0x4b43f741938326) (w 0x13a671b84d78302 0x7c427481ed1f4d 0x32410b82050422 0x7e403280491f52))) (q (q (w 0x1d440bf882c89d3 0x113a287c2110d22 0x113e2a48547099a 0x814274850f1f4d) (w 0x1240fc8fa90192 0x7e611784e68193 0x2782064c0c91dd1 0x51c3ab44e793ea)) (q (w 0x1ba42568123098e 0x39436b80050ec6 0x1c0c4d889e3003a 0x16b45bc877f0952) (w 0x2c4a091c1770b4e 0x157c2c588071502 0x12dc7788559026a 0x1a4417f44c792da)))) (q (q (q (w 0x12c433440c98192 0x13a609d8c9485ff 0xdea287c6710fe5 0x143c12e8261028e) (w 0x204a287c4eb01ba 0x14663c28211040a 0x19c646c8205108d 0x214a374c58b0ab1)) (q (w 0x1a443c2c8e5040a 0x1e8e10b87a28f73 0x239c46e8d9b11b1 0x25fe102874c9157) (w 0x26be28c8783030e 0xe8a4bfc97f10d1 0x3ba21b2c86906ca 0x10406640c98192))) (q (q (w 0x272e1cf8b128747 0x1bc27e84911be5 0x1f041cb8b51011a 0x32e45c283350f6a) (w 0x22cc17e89e10e5e 0x144c4f047c1932a 0x24c23e0c7c10f3a 0x27e624d89f38c8a)) (q (w 0x245c4ce8051131e 0x117c4d149fb92f2 0x19147e983849413 0x126c39d89310e5a) (w 0xbf41cf816d07c6 0x2742507c8d11166 0x33ec3b849d19d66 0x110c3c885490bbe))))) (q (q (q (q (w 0x157c625841f0922 0x1d40fc8111039e 0x3c9477387eb011a 0x263c7e98c5f1f02) (w 0x261c48c897b0f6a 0x23b44ca88b305fa 0x5dc39789e1001e 0x274442d864511a2)) (q (w 0x23444fd8a0f106a 0x2654459804911da 0x45c1938b1a83f3 0x1be439689b30706) (w 0x7e41cc83e30e76 0x216c0bb849b1262 0x22cc46882fd13a2 0x1f044ab8a0f106a))) (q (q (w 0x3244ca804911da 0x7e45048af283f3 0x3244ca89e10e5e 0x1cbc09d901c83f3) (w 0x7e43ce87c193c2 0x2ac6f741f98192 0x1c0c4d949d19262 0x48c2d681170efe)) (q (w 0x255c4688917111e 0x19240fc4a0990b6 0x290e05889f483f3 0x3244ca81f91345) (w 0x268e09b8a6483f3 0xdea527c3371951 0x3f413c834f02b2 0xcdc25d8ca106ba)))) (q (q (q (w 0x1d1477e4a598276 0x151c35e87711166 0x2d445b684a91c82 0xe6419a897b16fa) (w 0x27e43da4a739d46 0x255c2b3872f14e6 0x6540c5819d106a 0x3244ca804911da)) (q (w 0x29ce0fc806b02c2 0x283c2f5c49b0bd5 0x1244768181106a 0x29bc5e68bd0941f) (w 0x4644d986fb1452 0x203c28a87530dae 0x121c31a8f0f045e 0x124420f8c4b082a))) (q (q (w 0x245c44784a10946 0x265448c897b12f2 0x216c4ab88d111da 0x2643f589311166) (w 0x3b9c776849b18be 0x22cc7e982fd13f6 0x1cbc032805f00da 0x28240d1885b0f6a)) (q (w 0x255c34a898f141e 0x13ac4c3816111a2 0x12c4ca81f913c2 0x32402488ed14e6) (w 0x27e406489950bd6 0x27220d1c0c9132a 0x128c16d839d0736 0x1bfc36e871f05b2))))))) (q (q (q (q (q (q (w 0x1cec4e9463585fa 0xc9c5e8872d1393 0x18d44d981171636 0x22cc7e982fd1dce) (w 0x261c4bc8917111e 0x158c2b088d102c2 0x159c41a818110b6 0x29cc4ab81a3131e)) (q (w 0x265402488ed03f2 0x3244ca85eb0192 0x68e064899513f2 0x40b42f5c2fd1585) (w 0x234441a839f1166 0x4d43bd90648c6b 0xe0c57e87310c92 0xc8c193855f0b0e))) (q (q (w 0x1cbc25b8ce10f3e 0x26544bd87b50c6a 0x234441a839f10b6 0x6346ad804911da) (w 0x29cc4f081a3032e 0x68e0fc81610192 0x3240d183190f39 0x1edc335431983f2)) (q (w 0x3e407b83190e5e 0x3240fc81a30f3a 0x3974759879c8347 0x81441a87eb10b6) (w 0x68c0f882110432 0x32602480c911da 0x396a0d1c21b1431 0x7e6261840b09b2)))) (q (q (q (w 0x5040598cb919b2 0x3e9c00789f51486 0x26a4559431993c2 0x32e408b81350d22) (w 0xe4c1cb83c70552 0x169c397833507b2 0xaba18cc9e10632 0xe5c16186430c7e)) (q (w 0x32439783350726 0x7e466d43198632 0x210452d89f483f3 0x1fc32089288647) (w 0x18d632a81411f4e 0x15944d9c3a11e79 0x20b47598e5893f3 0x12a403f8c2110a6))) (q (q (w 0x18d43208cdb1252 0x3c7a4fdc6550192 0x20b45408ebb0ace 0x112403f88530346) (w 0x27ec32089a91252 0x1a4447289810536 0x12419289e110e6 0x195418c80c90b4e)) (q (w 0xc6606486430e5e 0x1dfa4d4c0b313e9 0x48e2d681230d42 0xc66064863f0631) (w 0x1a8619b8aeb0cd5 0x1ed439789df0a1e 0x18fc18c85a70092 0x296428749fb8192))))) (q (q (q (q (w 0xc644fd872f13c2 0xc664f885a70092 0x1ecc037800f1a25 0x31c24fdcae11bca) (w 0x2bac67a4a0984a2 0xf661ec8688941f 0x1cbc2ac84b713c1 0x1efc78b4a598632)) (q (w 0xcd41ec8393097a 0x23944d9898894e7 0x29cc4d9c8730d22 0x29642af83190e5e) (w 0x3abc2d54a598092 0xcd4594863f18e2 0x1a4426388e494f3 0x29640648a7913be))) (q (q (w 0x190c02483190e5e 0x10c22043198192 0x29cc79a40438be6 0x143c50d44c787b2) (w 0x29ce3218b1a94b3 0x64e27581970325 0x17cc021831f0ca5 0x2fe427e8487082a)) (q (w 0xf1435d8a7318ee 0x2db43df8e410d7a 0x1ac0ca818b1d46 0x12fc287806d00be) (w 0x22141fe80f90bae 0x12419a8b5116fa 0x1cbc18c80c90b4e 0x12a480b40438f6a)))) (q (q (q (w 0x24a466d83870892 0xa6c58d8641064e 0x21cc34889810c6a 0x278418c81610192) (w 0x10c39789f1064a 0x26cc7f6894e8087 0x190c021431f8d22 0x3e433540438192)) (q (w 0x189c2e4448781ee 0x161c57e8117026a 0x6342aa879f0abe 0x2d44438825100da) (w 0x37425b8ce10326 0x121c0b085a713c2 0xc6439787b50086 0x1f22021c0c90c7e))) (q (q (w 0x2c9c06ec219042e 0xc660f886af025a 0x161e42a8e1f108d 0x7a418c87a310d1) (w 0xc660f881d3155a 0x1e0c0ca82111169 0x84410b84d68b93 0x7c4032830303da)) (q (w 0x14640c589ae8607 0x12418c87b88be7 0x143c4f043198086 0x169c0248303163a) (w 0x1ee4021462783e2 0x10c18c86270092 0x18d610887808c4f 0x162c23187b517bd)))))) (q (q (q (q (q (w 0x1f52357c5590aba 0x1e0e7f1881b041e 0x3c40bf81ed0156 0x1ee40f8830306ca) (w 0x189c02180490632 0x214410288e28087 0x1fac3208e688607 0x139a18cc0430192)) (q (w 0x10c3ce8319013e 0x4dc80e872e8633 0x268c4e843658632 0xc6409b81ef06ca) (w 0x19c4fa43198086 0x131a1b2c9fb1bca 0x3dec41a44c794f2 0xe4c32083c71262))) (q (q (w 0xf645c28335131e 0xcfc65144e78f3a 0x2f442a582b905ea 0x3f4c22489e9070a) (w 0x23440bb8979131e 0x2ada15cc8b3013a 0x18fc15c433f8886 0x1bfc5148a6f0e3e)) (q (w 0x19044988f710df6 0x3244ab84e711a2 0x23b418c885b040a 0x195402188b30092) (w 0x59c55b42b98e5e 0x1abc36988350bc2 0x3f4c4988b39013a 0x118c22f81170f6a)))) (q (q (q (w 0x12dc5798ef10886 0x261c459897b13c2 0x1cbc15c84c711a2 0xc6442d82050192) (w 0x10c3ce804911da 0xc6632180c88573 0x3bc215cc7c10572 0x1d0c1f044c78276)) (q (w 0x32432182b889cf 0x189e11081a68573 0x1132357c22103d9 0x114c585479f864e) (w 0xa6c5018ce68f47 0x268e2a984908f83 0x2c224d7c0330a09 0x27460048ce90986))) (q (q (w 0x2e624fdc00919a9 0xaa41cb4a73832e 0xbfe33e82fe94f3 0x149428e8bf917bd) (w 0x19e633c8bba8cfb 0x2a9e19b84bb0cd5 0x95a559c3d51bf9 0x241c4c088c91502)) (q (w 0x36841bd42579106 0x3c0ce8d129587 0x5c6ee8ae495a3 0x1142204ad995da) (w 0x110629285d2808b 0x13fa56ec4590aa9 0x297256fc3fd07f2 0x7bc2ad84b900d2))))) (q (q (q (q (w 0x2b960a0819319b6 0x9441ae812d06f5 0x2c76130825d049a 0x156a595c13b19b9) (w 0x10925b8c459033a 0x1b7c1c24b7b886e 0x274c17e8a36972f 0x1e8e1fd87a2946f)) (q (w 0x193a56ecadd16b9 0x127c3ee4bc385fa 0xcd40ca8a549797 0x117c5684a559c72) (w 0x17fe2ff82da95a3 0x148c4bd89190829 0x205420a4bcd8a4a 0x2f6e25b8871160a))) (q (q (w 0x28c22a6c54d0921 0x3a5458c4bf1883e 0x308610687c89813 0x1c12617c13f185d) (w 0x84c3e54c3d825e 0x4e43e84c458412 0x308661087ee8fa3 0x31c63f382131015)) (q (w 0x6263bc3b115d1 0x19b45544c7b8426 0x153427f4c7d8d56 0x233463b88d28a9b) (w 0x2f8a63bc8191196 0x6543be4c9d8962 0x244420a4c9f8322 0x3bc0884ca392e6)))) (q (q (q (w 0x32a60ca8b3081df 0x69a66ac2ad049d 0xe8478f4cdd9faa 0x30866228c2099f7) (w 0x344e3fb82091031 0x26444998e1f12b1 0x30d661a89589a57 0x234c40c83e71199)) (q (w 0xf9e46088cb0fa6 0x24ca564cac90709 0xa42824d53813a 0x3dc44954d5b805a) (w 0x1cec14d86f912a2 0x395a6c5c3e3174e 0x23644778ddd8c36 0x23a440d88dd11ce))) (q (q (w 0x204c6ee88569bcb 0x37b6425884710aa 0x390e10081f70f95 0x20243fe8ddd1001) (w 0x37766f681f31bea 0x151a6c0cd8110ad 0x8d48174e4f82ee 0x395e49989970b72)) (q (w 0x399e4d88b531c9d 0x1092693c2351a4d 0x5044fa85051ab6 0x19c633889229cd3) (w 0x39b64b0820511cd 0x21f2748c20511b9 0x8643ec4e958936 0x2372755c92311b2))))))))) (q (q (q (q (q (q (q (q (w 0x1f92774c7dd0432 0x28b45744eed8432 0x3b5c42683a117b2 0x237c4b1894912c2) (w 0x34dc1028e329e17 0x3a46748884a9e1f 0x265a78acf0f0ce1 0x26ac70f4f238936)) (q (w 0x11247718f1e9e5f 0x1fe40f988409e63 0x7f43f74f359036 0x37766ee8ded1e73) (w 0x37b60b683a91e3d 0x142423c4f4d8892 0x2ba430d8ad69eb3 0x387c2248c8d11d2))) (q (q (w 0x2a6c511877f0e8a 0x16b43bc87bd0eee 0x3dee24d84ce95af 0x23744738f791081) (w 0x1ddc3a28a231922 0x239a7bfc5ad0efe 0x1dfc3a28ad7191a 0x3c3e6d98f0f0b5a)) (q (w 0x3de64a98f7910ad 0x206463b8a2d17a5 0x230a63bc8d31196 0x7f446b4fa98936) (w 0x404180886a9f57 0x1bdc36f8ce71792 0x12a441e87710e8a 0x8ac5dc87fd0fb2)))) (q (q (q (w 0x20842dc81f1044e 0x249432a855f1c02 0x236449983a11242 0x1f2a180ceb117c2) (w 0x112414d8ded1be2 0x1a444c046f78742 0x26ac687486b931e 0x1bdc41787e5107a)) (q (w 0x3ec614d8f4c8def 0x1bde37b88e71036 0xa6c7dcc3a11be1 0x254446e87dd1f83) (w 0x2ee425486f71fbf 0x157c2dc81f10456 0x380432183250602 0x112453f8f1e8def))) (q (q (w 0x25644778c35180a 0xc042af86f71322 0x3ac41be8643064a 0xc2a180c63f17c2) (w 0x3234554873b0cda 0x1a7441e46f78752 0xc9454e87310ede 0x20847c8892b0c86)) (q (w 0x3cc234ec9331242 0xc9c3924f318536 0x2740fb8ed31ee2 0x3b8c7988855105e) (w 0x1a7480987258742 0x3f8e180855f1c02 0xea47f4cf312025 0x1a747f188e71036))))) (q (q (q (q (w 0x3f8e2af83011c02 0x27454e8a2b1d9d 0x7dc8098feb9d9a 0x212c4a888dd104a) (w 0xc04700869d1fc6 0xa040004fe38abe 0x27a424582e10bba 0x204c5e88609013a)) (q (w 0x1b7c3ae8adb1052 0x37b41d283a70e46 0xa6c79887710eda 0x677184491c3e) (w 0x40647b88a9d1025 0x151c3b887030dbe 0x7c411d8bb90952 0x1a741be8ee30b72))) (q (q (w 0x190c192855f1c02 0x3faa140c3011fc6 0x212c4a888251c16 0x1a7432183250502) (w 0xa062af83011c02 0x157c4c88a7f1fd1 0xbbc11d83ec9053 0x2744f48c930732)) (q (w 0x23bc32183251e62 0x1dc439187031052 0x256442e8c351c3e 0x157c34e82811322) (w 0xa0631f8e010602 0x5dc14d85c1174d 0x2484423892b11b2 0x1f321f6c3251266)))) (q (q (q (w 0xe8478f8df102ee 0x2f6234ec29b0892 0x1a7442089e316a6 0xbec6c5469d8892) (w 0x239c3f281770742 0x3f7c699869d10aa 0x1fb417d8ee68d3b 0x256442e88ef180a)) (q (w 0x8d469983ed0d3a 0x16e419281f1046e 0xfb61be855f0c86 0xfb234eca3f180d) (w 0xa0614083010c7e 0x1f6458982fb085d 0x249410d821d0ffa 0x10ba180c3a111e2))) (q (q (w 0x356c08943ed93f2 0x120c2e08eb301a2 0x167c67f887f0b36 0x166a217c2ef0fa2) (w 0xfb22e0c4090816 0x19542af8301085e 0xa04491859f0c9a 0xc9449088f1124a)) (q (w 0x3dd475543018c86 0xa043e8830103e2 0xa6c6f8430191b2 0x167c0da8e68885f) (w 0x1512414c2810b82 0xa6c226860917fa 0x2a6c511872d0892 0x258448583ec947f)))))) (q (q (q (q (q (w 0x1ef435b85cf147e 0x1954648873b0e7a 0x356c05f43ed8742 0x2c4e0a081ed17ee) (w 0x330c6ad812f1cb5 0xbbc3298b1301a2 0x190c192864d07da 0x339466388789627)) (q (w 0xa6c6f887dd1d66 0x12042418b1312a2 0x20a467f887f0b36 0x1f442e0859f0abe) (w 0x190c19283010502 0x3bb44b048298742 0x3c7c0b08e689627 0x1ec25fec4490536))) (q (q (w 0x85c75988090256 0x157c5fe89611626 0xa043e885c10b3e 0xe8432183250602) (w 0x3dd47744b139052 0x20a40f88b131292 0x3dd2414c2810fa2 0x12743ea8b13843a)) (q (w 0x20a446f87d10b3e 0x1f7a180c3010502 0x37606e88030426 0xc02414c21710f9) (w 0xde46cf43018c7e 0x29dc3e8804906e6 0x28546614373843e 0xc7477c86530376)))) (q (q (q (w 0x166c208848306e6 0x18fc31d87b510fe 0x167c180821f14ee 0x2c4c72a421f8502) (w 0xa044b487d10b3e 0xb644f1421f843e 0x393c3b8876f0e06 0x1cec646430182ee)) (q (w 0x211c42a8a3f06e7 0x2ee419284a90602 0x87c2e0855f0c86 0x281a1bcc3a10502) (w 0x125c26887ad0682 0x1dfc3e285ad0d6e 0x1d1464644d18742 0xc9414d84d114ef))) (q (q (w 0x21fc2cd846d0c86 0x25444908f3d0f6a 0xde44a488f91096 0x87c32a855f0742) (w 0x3dc480943798502 0x2c4e3b8870309a3 0x239c5fec1771c3e 0xde446e88d91082)) (q (w 0xc3a1bcc21f0abe 0x21347d38c0786de 0x39b40bb8e729927 0xe8432183251926) (w 0x87c1bc86710abe 0x17742454c938502 0x23941928d610f22 0x387c3b6875d0c86))))) (q (q (q (q (w 0x210447381770892 0xde4338855f1926 0x2522649c281043e 0xa041bc8c931d22) (w 0x1cb434e4379843e 0x40e234ec73b0e7a 0xde2649c31b062e 0x2f9c70f43798c7e)) (q (w 0x393a672c17712c2 0x3dc25c3c177170e 0x1225a9ce1f16a6 0xde61bc8d8b86d2) (w 0x23bc1028b131a55 0x24cc42e895902ee 0x2252589c55f12d2 0x18fc5894d2b86da))) (q (q (w 0x87e1bc821f0502 0x87c1b483791db9 0x23641d09070843f 0x380466e8e688503) (w 0x2c721bcc1410a0a 0x7b40f48d5b0302 0x2c4e0a083790442 0x229e1c188a70d6d)) (q (w 0x1eec45383a12001 0x393c3b88a230dbe 0x331a66ecfa702ee 0x14147348425036a) (w 0x36d44a44cc78282 0x3f6c3488d489b3f 0x396e76389669a93 0x25226a4cfdb1a92)))) (q (q (q (w 0x7dc6464e6d8936 0x1dc471b87451ce7 0x12a425d883d1626 0x38045dc882d11ca) (w 0x3b1e348837d0abe 0x45c09a8f111361 0x288c2a384a90a02 0x18843e287bb0e06)) (q (w 0x5dc441890712d6 0x38dc0bb869d11ca 0x32845d78b130856 0x260c1be855f12da) (w 0x188610f86911d8e 0x1a4431083a111c9 0x2c4c739885a8c43 0x2ee40b684bb0d3a))) (q (q (w 0xdf42af8e01106a 0x38de31088ed0742 0x7f439886dd1361 0x4d4193880f0706) (w 0x5dc2808669022e 0x70c18682d49ce7 0x10846b28b1b038a 0x228c1b5815f06c2)) (q (w 0x1fac40781350082 0x32340f8820103fa 0xa4c36f8383064e 0x12a47278b870ee2) (w 0x25ec5d7866d1ce6 0xe840bb869d1942 0x1f1c33441c58abe 0xe0c2a383270952))))))) (q (q (q (q (q (q (w 0x1f143dd86df1446 0x157c30c81c50d6e 0x7160bb858f0742 0x4d44d881fd101d) (w 0x151c2548501022e 0x1f143dd87031446 0x216c0bb81c50d72 0xe8471b8ca11626)) (q (w 0xdf42af862111da 0x1f8c3e88f74838b 0xc7c10c81f10f0a 0xdf4348895f11ca) (w 0x71610f81c5134a 0xc7e13685d11c81 0x41920e2c0490389 0x248c42387fd03fe))) (q (q (w 0x7160e282ca8c43 0x3234451c1f11ebd 0x2c4e6c288e8934b 0x157c2548e4f1ae1) (w 0x34d61d08d349acb 0x132424984970ec1 0x1f4475883789ae3 0x19b473a4e3786fa)) (q (w 0x20845f18b190952 0x2692739c5d31c02 0x228c4d849a58ba6 0x393c2548501022e) (w 0x1f143dd87031446 0x39ca451c66d0d6e 0x211c0bb869d134a 0x71410f855f11b2)))) (q (q (q (w 0x305c58c4e739c6e 0x157c7008ee317c6 0x8d46c04c178ba6 0x269434e8f5f02ee) (w 0x399a4d2c55f0ba6 0x45c2548f5f03e2 0x3b1e2e98cfd196a 0x210476388a30d55)) (q (w 0x39cc60b8baf134a 0x7142e9821f0abe 0x402c70f48a39c6e 0x382c7b849a58c36) (w 0x1dc43818647064a 0x21040bb88d90a8e 0x8d40608070982f 0x3544153807b0c26))) (q (q (w 0x307443486471ebe 0x1ee65085d3175a 0x239c03d84a9182d 0xdb43368d83134a) (w 0x2ebc76383630d56 0x206c0bb858f0b26 0xea446c88e91082 0x174c71b88a30742)) (q (w 0x1ee0e2821f0abe 0x1ec2e08cc70b3d 0x5dc34e8c8c8183 0x236442386710742) (w 0x35945dc42a78abe 0x19b435b87bb1446 0x1ec06082a70b82 0x2c62309c55f043e))))) (q (q (q (q (w 0x71430988a38ba6 0x184e10f807b0b82 0x26965748a2d1c3d 0x3041538d350c25) (w 0x1f1203dc21f00f6 0x3dbc37d40c1972e 0x1b7c2328666854f 0x387c3c887710b7a)) (q (w 0x215a232c1770892 0x8dc7af45bd9c0e 0x8de2e98bbb1c02 0x1ee0e2836900f5) (w 0x228c3368f430b71 0xe8410f855f1c02 0x184e0e2807b11ba 0x184c2dc82351795))) (q (q (w 0x1ec10f89531242 0x1ec4a989211cda 0x3b347aa4613843e 0x1adc42587dd0f8a) (w 0xea40f8822d0476 0x24842af88250b72 0x1ec11b866d2086 0x39b40e28613043e)) (q (w 0x87c03d89531242 0x71624d892080f7 0x204442e81fd1ccd 0x8de08b81350282) (w 0xc92309c49b12d1 0x109418087919afe 0x16e4282885d03e2 0xe0c193823706f2)))) (q (q (q (w 0x12ec41e87710dbe 0x30d453f8bb90952 0xdf42af8e01106e 0x395c03d88ef12b2) (w 0x24cc309807b043e 0x8de10f807b132e 0x1c0c42e87690fd9 0x1dc45f081f10476)) (q (w 0x2ee4254883d0b72 0x157c7008837186a 0x1ec82189591266 0x87c4cb8613046e) (w 0x3f6a03dc07b1266 0x239a10fc07b0a4a 0x12ec2ec87250002 0x190c33e8bdf064a))) (q (q (w 0xdf432a863f0f6a 0x5b437b40018a4a 0x23a440588310412 0xdf40a08d98846f) (w 0x2fe425d85d88cfb 0x323233ec37d0cfa 0x7dc79c46f79bba 0x28b632383248e4b)) (q (w 0x1c946488b1985fa 0x3b8c34e8fa70dee 0x8dc80083a10cfa 0xb2c29285270002) (w 0x16bc26f855f043e 0x25ea000c07b0a4a 0x4740821f8872 0x1494024807b0a4a)))))) (q (q (q (q (q (w 0x3c3c785400180f6 0x3e841028b94846f 0x10e6476896710b6 0x1ff4140821718cd) (w 0x258a140c92311b2 0x36cc4a4405d80ba 0x8740558b228cfb 0x258c66f8961134a)) (q (w 0xe1c1d08f9e8157 0x2dc19388a7064a 0x2c746c486df0f76 0x6042a387711446) (w 0x86c0f481ed02c2 0x1ed466e46f78f6a 0x2fe425d82cb0dee 0x14fc3da8bdf0952))) (q (q (w 0x19c47d08b948def 0x8643f148a7908e 0x1a440f68e5d1bc2 0x15cc69b837d1366) (w 0x86c097863f1cb6 0x2c8e26f853f0abe 0x15cc3dc837d1365 0x157c7ed8b230872)) (q (w 0x157c37b82cb0a12 0x1ec26f85c10b3e 0x1b7c3cf44398002 0x19b43bf83250cce) (w 0x1bde63485ad0c86 0xa043cfc3a1042e 0x248c46c87fd1256 0x1514513844c8503)))) (q (q (q (w 0x199433384a9064e 0x28fc3dd86b70cda 0x237c4b083a10892 0x2a9c6f089f48f73) (w 0x1ddc0b085ad01ba 0x112451f829b1e3e 0x1f9410e8cc29367 0xfb417782fb0ca6)) (q (w 0xe844d98809042e 0xfb63da87b90c9a 0x7c410a8f750fa9 0x2a9c6e084a9144a) (w 0x1fe447384490282 0x190c19287b907da 0xc921f6c7b50502 0x237c3dc83a10156))) (q (q (w 0x1dfc79388088157 0x26ce1d085ad15ae 0x37451fcaa71ee9 0x157c4d98ad783e2) (w 0x34dc3da852d0a12 0x12042cf83ed0156 0xa0426f859b0906 0x421c852d0f6a)) (q (w 0x2ae2af807b0a12 0x25244a8879f0cf9 0xa04055880111ba 0x14b400085090abe) (w 0x2ae3da807b0872 0x248c49088a711b1 0xfb63dc90128503 0x3dc42548c4710a9))))) (q (q (q (q (w 0x190c35183250cca 0xbbc3818a230ca6 0x16b47bf877f0eee 0x142414083ed061e) (w 0xe8437b43ed8abe 0x23744a489511d22 0x2ac140823707da 0x1204284855f0f6a)) (q (w 0x14b400084df0b36 0x1dfa055c07b0872 0x85c11bc5ad1e4e 0x248c46c87fd0742) (w 0x29a433189da87db 0x5840f7808d19b2 0xbf4648869d0282 0x37843ef46638742))) (q (q (w 0x2a9c0b08df103de 0x185c34e82930282 0xc9417e86631922 0x3dd2331c3a10c8e) (w 0x7c406e867d9cba 0x237c31f89630cc6 0x157c284852d07da 0x1bde53b877e8cc7)) (q (w 0x18fc7bd479f8b5a 0x14b4284855f0f3e 0x27d40da81ec8f73 0x18fc69b48a78282) (w 0xfb42cf86630f72 0x2ac2af85090a5a 0x166c240847b0872 0xfb603d84df0002)))) (q (q (q (w 0x18fc19282fd12a5 0x85c1d08a570c8e 0xfb440088dd1292 0x14b400085090abe) (w 0xfb6055807b0872 0x324431f8b1912c5 0xe840bb81fd0d3a 0x252446f884d1006)) (q (w 0x1e7a331c52d0abe 0x28b234ec55f0a12 0x2374420879f9ee2 0x16b43bf87030d3a) (w 0xfb41408663061e 0x157c21c852d0156 0x362c03d80010a12 0x2ae7bc898a8003))) (q (q (w 0xa064a48f711099 0x403d85251db9 0x8145bb8bd887db 0x198e0008edc8873) (w 0xbbc33286a30ca5 0x15142548f590f6a 0x256449989910892 0x85c2d687771446)) (q (w 0x157c284852d1022 0x3c8a34ec9331e46 0x198c34e89330c7e 0x137c2cd848111de) (w 0x41f6807b12d2 0x41b486628003 0x82414d8ac88003 0x20843fe892b073e)))))))) (q (q (q (q (q (q (w 0x140203dc8d91f22 0x2c1c36143ed8282 0xbec12b46638ca6 0xe7c6f842578fc6) (w 0x1a4441a8fd30fd6 0x40041be832504ae 0x1a76348883484af 0x139c351ca81073e)) (q (w 0x2bc43ea47b986fa 0xb2c2a3876f0f72 0x108458e8a5f02c2 0x12a412b81410a0a) (w 0x7c41158fdb07da 0x157c2dc87d10caa 0xdf42ca8a391462 0x1ec80942578002))) (q (q (w 0x387c7b8885480f7 0x387c4c749b39dc6 0x1c7c124869112ae 0x1bfc5148a6f0f1e) (w 0xc9404e8ecf0df6 0x9267d386431d9a 0x276e4908e67108d 0x151c3dcc76f0f71)) (q (w 0xb2c3dc8e1e9593 0x3e9c766900110d6 0x1b0a3dcce0b1fb6 0x95c3dc4af1859e) (w 0x95e00085950abe 0x14123dcc42113b9 0x39a40a081a71faa 0x317c2ce84091633)))) (q (q (q (w 0x2c8e1be87d10f6a 0x1124282808d1849 0x157c4358141114e 0xfb42548fdb0596) (w 0x2c8e12b80011646 0x3c7a5bbc39f09cd 0xa6c5cac16d073e 0x2e5e4b088271dae)) (q (w 0x2f2e4908f4f1041 0x12a41804bd99246 0x190c09a83250a02 0x211c338839f00f6) (w 0x404a03dc8d91042 0x92428c88df172e 0x19542af82cb00f6 0x339203dcb2304ae))) (q (q (w 0x237c413884d073e 0x263c4e588088493 0x1ddc5118e1f105e 0x240c4184301a0ca) (w 0x151c3b887450936 0xc0409a85010952 0x92677182491a6e 0x237c41381f71099)) (q (w 0x9247ed43018a32 0x157c03d8d9f0602 0x2d4a03dcb2304ae 0xc947d3886b02ee) (w 0x2c8c7ed855f0c86 0x57c0db82b88493 0x312c28280410842 0x3dac1878303026a))))) (q (q (q (q (w 0x412481f11a22 0xb2c03d8b2304ae 0x40041028f6a80f7 0x95c6a442499f4e) (w 0x4a40af407b80f6 0x1a7475d42578212 0x14042548ac902da 0xae62af90010282)) (q (w 0x6c4080844508e9 0x288c37985470a92 0x201c1f0873b0e7a 0x1a444b5882d1502) (w 0x40423a467186fa 0x1bec22286f30362 0x140408b8db916d2 0x20d41cf8ac90952))) (q (q (w 0x13ac3388979101e 0xdf435141018caa 0x4d42158100888b 0x2b2425485011772) (w 0x3b8c7d390011fb6 0x3daa080c55f0572 0x40400082b98b2a 0x102465641018596)) (q (w 0x11d63e88b188857 0x4042d3842b06fa 0x3b8c56490008ce3 0x248431f8db28d3b) (w 0x2ee425486710d3a 0x169c03d855f0856 0x356c06446718202 0x321234ec8a70c7e)))) (q (q (q (w 0x18fc06446a38286 0x19c410f8c4b0d46 0x406080807b0002 0xdf47b58a391461) (w 0x19c42dc842a8ce3 0xae408081f10002 0x10ac23a46718002 0x169c1be81010a32)) (q (w 0x1ec338869d0ce2 0x19c431f85a71e2a 0x199a03dc07b0202 0x40667e87b506b2) (w 0x19dc35585d31462 0x211c79888548a33 0x2dcc6998ed31096 0xf5411f83250592))) (q (q (w 0x120c1cc836f0c86 0x167467b8327068e 0x1ed44518c5f0cce 0x11d433b8b410abe) (w 0x403d85190856 0x10ac23a830106fa 0x403d851906fa 0x11d40808c4a88eb)) (q (w 0x1ec33b86ab0ba6 0xe7c60a41018002 0x151c40988410ee2 0x2dba23acee31cce) (w 0x2094425839f1852 0x7c40a0847511ba 0x28c467e8375022e 0x19dc35585d30abe)))))) (q (q (q (q (w 0x10ac31f88a286eb 0xdd6254867706ea 0xc5606e831511bd 0x11d64a48e671099) (w 0x45c7338e3313b5 0x11d608b84751b6a 0x21340fe836f1005 0x11d4241cc0711be)) (q (w 0x312c2f78cfd0282 0x32d425483750b2a 0x1aac2e9855f0202 0x1ee000807b0cee) (w 0x1ea080c29b0f4d 0x1ee03d83690092 0x237a1bac5231461 0x3fd446c4475972e))) (q (q (w 0x17640f88a248ce3 0x3f6c55384490952 0x176667f886b1b32 0x21bc76780550245) (w 0x288c4d985870a92 0x1dfc3bb83f50e06 0xc0477185ad16f2 0x157c23a81350bb2)) (q (w 0x10ac29f85090caa 0xdd4321832509be 0x13ac000807b1472 0x11d631f82cb06fa) (w 0x28922c3c0010572 0x26f422484a915ae 0x87c8008fdb19b2 0x5044538cff10d6)))) (w 0x16542cc85090abe 0xbb3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,623995230197816030781236592699),(1,36271648864107700828045351),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(23,7969961822627082592394),(27,12952805423),(30,65289410570967669760229511),(33,136348435423329),(34,574469467639158560255265341574),(36,2031809),(38,5111781306086415285293226949607455),(39,708167595791243854139286085654),(40,20771479611373918284407259527203119136),(46,8855491120847081283680),(61,601705660287981833731079422011),(63,2312459644815663563120083462258719),(67,16913465537),(69,544755278406032920444406988938),(85,7018308004812538888719964559761467),(87,932325396946477102),(94,932341339932188702),(96,1715904447336759322),(97,1026919683100868776),(100,136355549069409),(108,68917073743771113484451993),(110,1008889889078911009),(117,544757696257681158551681302668),(118,121508115734677),(119,954879131560116373),(121,103366643605651),(127,63475689917244338323857497),(128,264948790484262719457119920175),(133,64383048328715367900954771),(137,927821796849270862),(145,185595272101254884112373159229188203632500553191514122),(149,87421443252359),(171,6493974574008781381772),(174,4868357726708106529163214493966366),(177,123615100178952994481725446),(181,1139547611231699131),(183,117570471193471488694116358),(188,1094495670428688586),(189,16241918016),(201,986406526565703814),(207,837756402579759239),(209,87421711761561),(210,105558351282222),(217,9335016373882610393174),(223,6973661979718022447240),(226,981897976048525402),(234,9150593986187239162008),(239,6494033124652764766344),(242,5866771764703841624203),(252,73148055835488382084071558),(271,2031845),(274,73148092724462484783751307),(281,14508844018487257410519057),(283,29319845722916825407422489),(290,166029410197518),(291,9335174031210683146397),(292,1117015865776390177),(293,194621209362531),(294,873790146729820294),(295,873792345753075846),(296,873796743799586950),(297,124804368777350),(298,299613830707999702000601530415),(299,65289927079803932852248712),(301,14905419600110310195234),(302,873791246241448070),(303,873793445264703622),(304,873797843311214726),(311,1026919682631073959),(315,1324114368224616454),(319,1094498417932353582),(320,5801323809674264364125649811922976),(323,11678310537),(328,128103306305670),(332,117660630597718),(335,737839769391406242160554893322),(339,710651029405472784137509625887),(343,1053937981860438154),(344,1053944578930204810),(345,1053944579064422538),(348,1139547059998924896),(351,16644980950),(357,16644784218),(361,120407261962387),(364,1059696320886729280101571313679),(369,97318524412051),(370,13087531094),(377,9150679558429120594067),(379,120411020517523),(383,1139544310817661106),(384,1008911880251736097),(385,1031429878388105249),(386,1026942225236975816),(387,123709823328401),(389,8377239354492949303023205873852442),(391,864778000075071521),(393,5801308944722386652897029327806496),(394,1008911879848984609),(396,136351186993249),(399,1135043461848539314),(401,64986847047645234807177246),(402,1425454),(404,1378164161628233746),(413,134704335896755),(415,61355900246275644908060686),(418,517249969341432039186687935647780430217282),(421,9335079445721561710752),(426,1094498966950027442),(434,599229174639565986265111289990),(440,1135013220513423484),(441,1855551770315939872),(442,76472970819354333613318338),(444,41875164819554404071346400056415846546),(465,7416311777693990502540),(473,2515266397298923014271456770277404),(474,8265123232005697019962),(475,76171477315285563209113774),(484,1135043461848195247),(485,4929207434422893781021946627555522),(486,139103321718941),(489,123315045737123898500702274),(492,76171477315259722068279430),(499,5111761502069281994993905250607162),(500,708166386865487349836331925536),(502,118761685926047),(512,14499591248083033849922),(526,12027664488512367419398),(530,113263121064070),(531,117661167575174),(532,117661570228358),(533,1008927827197239452),(535,264943047090355745753244368913),(540,240188176272918688670088126495),(543,1080969473349263407),(544,136904567431383),(546,1116978473857425467),(550,11585037196439035723823),(551,470970237928200221631537325737655631298570),(552,1067478468093370536),(557,118207567044691),(562,4949509614492260563728624028868639),(563,73148720008353628869181578),(564,8634062630277010899082),(565,1053962173263995018),(569,8892294512816187121750),(570,337600488174550872447113970761736935145531),(571,9298276039460415332491),(572,3579082729848245190688),(577,1121519465403760673),(579,133605830647955),(582,716158662750658705),(588,18777373889420107560892317077718048802),(598,12470512451469814947858),(607,981902380739747986),(608,1089988771796639890),(609,1089990970819895442),(610,1089990970954113170),(611,8966144560948835467411),(615,8855301930079440609313),(616,86447087842960514755067935),(617,846779546028187787),(619,5866762756404336099352),(627,235299850911776),(628,118210050703507),(632,29319845736439718850330655),(647,74961665925831513510854790),(648,8855401009271242760281),(649,968376735900000390),(652,5132066197314314367882199463289026),(664,8412728726838417309849),(665,9187505488733100589209),(669,76171514204269013838307544),(673,15975997347403625873430),(678,66801232180508277591294094),(680,66800641758581733673123996),(694,7896048723000072126550),(695,123314123386407213708361757),(696,66497856833793073716871316),(697,15033376864),(698,9298239962829606887517),(700,95668250337427),(707,337600488174550872447113970761736934654011),(715,9187568539678377894089),(719,1135030266232520860),(720,133603213492374),(725,9335146993666778939531),(734,8855491084563197567006),(735,76169411027718040785748122),(736,1135030266232520905),(737,9298262528113656627335),(738,1982691),(740,58035339139943329654644769),(741,1008893187613794337),(742,842260551761551505),(745,16711983320),(748,1551071085187424928688119796065670906355977685413741207643),(757,11621957708933065203744),(758,1621361843598065703),(761,58035339135439730027274273),(762,1121530462063894697),(763,5132004284896811607564590490239115),(764,131957033337000),(765,9150670557825929183400),(767,91277921253052160548397094),(773,9150688575523980214422),(776,130305953980587),(777,1135030259722100815),(784,7140022271288687783896949638004814),(785,1445724207648178236),(786,13429734148749316948012),(787,557138910998504083376164716682),(793,7932856640005456601222),(794,47153494035810483368894497),(795,1135039063399416012),(796,1080994218401956012),(797,1135037413930541228),(798,1135039063399170237),(811,1825580289944514897476308764278790),(817,5132053817309532422757683182338204),(823,9298249016208954138736),(824,7600923335265207566369),(825,599233709255209296722970951818),(826,1288114715712815135),(828,616567590663125065427240788168),(830,968361891486474385),(831,1139544311555596466),(834,76473598022154291630325941),(835,9335169527061367193780),(836,76171477315259721531342982),(837,1139513522210095258),(838,1135043461982617780),(847,9335079424827686338699),(848,133605830803603),(849,118761685852295),(855,1013397337870090382),(862,626471110534501574781065986187),(869,14351864145614343323654),(870,7933050325029493072014),(871,14499438098204019736582),(872,14647012050793696149510),(873,14206428078128464511811598),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,1445717610041507888),(878,3514655),(879,3547451),(880,309519165923766794971811274812),(883,14462634676551925514246),(884,1139531116342124698),(885,3449113),(886,1581143),(890,3514653),(891,1589839392301080608),(892,3383583),(896,136354475982944),(897,3547423),(898,788217356233130129),(899,1982551),(900,3187043),(901,3186983),(902,788217906391629963),(903,14647165200672710262850),(904,37783211944481459865616416),(905,66196621656182437818015883),(906,3350823),(908,3350827),(909,3793251322183626716508730083762190),(911,3481903),(913,3547439),(914,702645109115854879),(916,9298140884736309698590),(917,4427745561524495081490),(918,3383611),(919,2031858),(921,968387732895309959),(922,8412701696994047139979),(923,9187505493132220924098),(924,80273610948675),(930,3547457),(931,14942313105852063088706),(932,2028448957264014187361744988487686),(933,80273610948709),(934,711649014735487006),(935,121198982830940527811690562),(936,80273610948710),(937,15052993570294320398402),(939,74961665925842512922214550),(940,9298280542513911234761),(941,3383631),(942,3481935),(944,282280555275775397087943393298),(948,10551893412126692425745),(949,109962371203209),(951,3514715),(953,1139547611231568050),(954,1089951383434608754),(957,3514721),(958,1080944184179867760),(960,702641815480746012),(961,864776900026572833),(962,864777996719628321),(963,3383655),(964,123709756276893),(965,68917073748269213271957657),(966,2974017),(967,3416427),(968,118209446469678),(970,5132014196578408429393584810639514),(974,1116972981198831736),(975,86446866482031630240448543),(977,75264044999738604926918859),(978,1139544862318485724),(982,297140974714950986839901093940),(983,963817603619627039),(984,1053922586415644778),(985,7158183480143924772998),(986,1917155),(987,1859759),(988,8412683683695116361863),(990,3416445),(991,136355885326525),(992,2170378777931900061016850704842769),(993,689133765377704022),(995,138555110105300),(999,26296350451642499535708185),(1000,1094493471136538771),(1008,810742502202146832),(1017,684627416971264024),(1034,8966104026902922125513),(1035,87971601784974),(1044,67705232969259177191153689),(1053,932333094467453073),(1054,12765561280206010277917),(1071,968361341394993287),(1072,1080959577744744497),(1074,837749804301860922),(1076,864771402066083904),(1077,16644915306),(1078,864774697848676383),(1080,16309330130),(1081,16644522042),(1082,963869287847886934),(1084,981864992377716826),(1086,1008886590141939808),(1087,133605831188693),(1088,64080595611984007657504902),(1090,133605831123122),(1091,1418702609883955260),(1092,9298212975316300472413),(1094,97866602373255),(1096,842258351797813276),(1098,1135006073687965820),(1099,194068164771872),(1100,972895730904776839),(1102,309514329630174497402702397472),(1103,1360181098931675150),(1104,19647258389718843613388814),(1105,1121530463741739208),(1106,73449401725068866288173190),(1108,563003285641371677),(1109,856725237389638869256136818714),(1110,118211594543239),(1111,873792346357121158),(1114,6899798441129537486876),(1119,19647258394225192691089440),(1153,1441187618846146589),(1158,76473524235186243129000075),(1178,124808999395466),(1180,65587804796810836253736992),(1183,15705227370),(1186,1292595219824762912),(1215,58034269170230913495998497),(1231,1094495120471548102),(1232,864786795631353905),(1233,8080624277618901082254),(1234,309519165923766794971609792538),(1235,2629919),(1236,968387730009702539),(1237,2842945),(1238,1292568831210160160),(1239,972895728220422279),(1240,10551947470165694996502),(1242,238048629882912),(1243,157784281055264),(1244,139104596893867),(1245,8264979067335235330075),(1246,8412692696941886718105),(1247,3383599),(1248,981886980193509403),(1249,70730204160229228344852615),(1250,131951059845217),(1251,1080950781651984414),(1252,1855545173246074912),(1254,1058466873409683663),(1255,34156139382775536758947882),(1256,8929206034605582499975),(1257,1441214007527989280),(1258,8855419025868775497821),(1259,2398346971400487747601),(1260,8855139778499468304443),(1262,8412683683694915035271),(1263,1753209),(1264,2031830),(1265,10551947470165694996494),(1266,86441775180659589822799886),(1267,309517654212968340240143351840),(1268,11142315338119512449038),(1269,68917073748282960992985282),(1270,8965991420966902775942),(1271,1013406134097330321),(1272,14630723674),(1273,136355213410382),(1274,118208171557006),(1275,1026942225639629000),(1276,37783396411922195417620512),(1277,8929206034601757237383),(1278,1117027414004408500),(1279,109413085282471),(1280,14508844018487257410519054),(1281,1445688469694529562),(1282,1089984369185931361),(1283,37782510824073876090470431),(1284,5132029044302060292531397067882630),(1285,19647258394216945615552526),(1286,123708548317337),(1287,8929174493463057711238),(1288,136904298463385),(1289,1013428124329910414),(1290,968361891486449817),(1291,1058448728715903115),(1292,87971601793177),(1293,963850593868234838),(1294,3579082729848245288992),(1295,3121473),(1296,1094495670428213395),(1297,3383643),(1298,29319845736440270149992480),(1299,2842939),(1300,3416379),(1301,2580767),(1302,1925166),(1303,1134987379708313724),(1304,9335079445721964413122),(1305,1139531116141191322),(1306,139103322202272),(1307,4169256920475211399182),(1308,1139536612692541596),(1309,878304192523108507),(1310,14765744323),(1311,8966135551546866524305),(1312,134156727894211),(1313,968370137823658123),(1314,9335079443522806939842),(1315,932333094467510411),(1316,932347937941610635),(1317,14315123807345938333762),(1318,16980418748),(1319,133605831172243),(1320,133606032556210),(1321,16309330098),(1322,8966085996557735387270),(1323,29319845722916825407553568),(1324,74961665822223432776990806),(1325,7084265876919165763648),(1326,968356393055764614),(1327,788217356300238987),(1328,842269348257251467),(1329,14430003350),(1330,932341340804694166),(1331,1139547611231699122),(1332,19647258394225192422604814),(1333,986406526632845459),(1334,2892111),(1335,3416411),(1336,1139547611231748312),(1337,986402128519151755),(1338,2744607),(1339,1950127362490720288),(1340,842270998598467723),(1341,1094495120403849351),(1342,990912328639307915),(1343,1134992872366907451),(1344,837755299443515453),(1345,8929061886975671803965),(1346,932332544577454225),(1347,2398292919958622093326),(1348,1089990971155439762),(1349,14508844000472858901004302),(1350,972895731307430035),(1351,95668787273862),(1352,16242098279),(1353,837756402579324955),(1354,1135043461848514747),(1355,3481969),(1356,1135030266030686301),(1357,3383659),(1358,94905289007684416478355482),(1359,1441187618040840209),(1360,2398292928205429145614),(1361,716158662750707862),(1362,968361341596418201),(1363,133605831139475),(1364,4612208486566060326944),(1365,972888033719558280),(1366,87971601793171),(1367,1135037413930401964),(1368,12550840474),(1369,5132053817007227000730447018033308),(1370,2398346977998832664602),(1371,23879015370781403396653070),(1372,2089335797133173826439968242941962),(1373,2170465435547780508135207559380998),(1374,11142315338119445266446),(1375,19647258394225192691040270),(1376,8265127720761850642528),(1377,74960485176575464903475342),(1378,1053944579265749130),(1379,9298167940976341516444),(1381,9150422825756194070571),(1382,1715904447336824858),(1383,932333094467453063),(1384,8929210537655454359691),(1385,1080987066475610142),(1386,76472970792326687528386754),(1388,68917073721254765286047891),(1389,3481963),(1390,8634067138824709456011),(1391,14497276099),(1392,14698438810),(1393,8633923006042299809964),(1394,8117553798961922564230),(1395,1080943079768596527),(1396,14020088508102268911676),(1397,14161395859),(1398,1013428127551529110),(1399,15101239507),(1400,1139544861982433421),(1401,1094495120404332698),(1402,11678310534),(1403,626468994619191868047584755868),(1404,7084252354570109820987),(1405,118211594215559),(1406,8412710711340798935190),(1407,67705712670180088998838368),(1408,864770300876283968),(1409,1080969473349509184),(1410,8412728726839155589314),(1411,7084401006900703273116),(1412,968389382498336903),(1413,9187505493132019597506),(1414,10066747431),(1415,136352328163480),(1416,7084387452663326171179),(1417,1080987068757311552),(1418,623997044361407790160098787528),(1419,8412728729038447247554),(1421,97868213043334),(1422,74960559017586157566378118),(1423,136904298913952),(1424,106115020226720),(1426,9298280542513307254996),(1427,720663361889640587),(1428,133603213525146),(1429,986406529719754886),(1430,1002758937318736161087940681743),(1431,8966171564951662182538),(1432,1013397337668722827),(1433,9039899997201130422428),(1434,1094495120471548054),(1435,1292583126337929242),(1436,1094498968963555482),(1437,1013412731167121555),(1438,1139544861244612796),(1439,8633918497494601515146),(1440,136905573990569),(1441,118211594494102),(1442,8154384215269987958920),(1443,86446239720617418101612558),(1444,9298140900131283918875),(1445,626472622208523650349258932396),(1446,120410617782426),(1447,10551929440923711389721),(1448,133605831098555),(1450,1292566082363932698),(1451,1053958323832209555),(1452,1121520016703504534),(1453,139104597278893),(1454,8634067138824709456076),(1455,1441220604597633053),(1456,5132066196407620016681475903127746),(1457,986391685037965471),(1458,13356005721448725102666),(1459,13355909257),(1461,104576031414278396255133725),(1462,134702725243050),(1464,990912328303599755),(1466,12765709902292852490266),(1467,1927576378602160157),(1468,29319845736440270149648410),(1469,128106930692230),(1470,134156727894203),(1471,986376289995956366),(1472,626472924476817990714052501698),(1473,1139547611030290645),(1474,1094503914617913483),(1475,27808651527886044909617183),(1476,1445681871819456526),(1477,16644177936),(1478,60754426100887966954143883),(1479,123615100291544634567647238),(1480,118761685434439),(1481,1441220604597805088),(1482,27808651491859996669722653),(1484,932332544376094859),(1485,117269494144196338226946082),(1486,37782916796576828725092377),(1487,76473524289237686672859340),(1488,123709554892945),(1489,10551893420373096783894),(1490,1950127362490499101),(1491,37781330205425513064038426),(1492,122407096840658888262115334),(1493,123617277192009961460531234),(1494,118761685926023),(1495,8412728729037172129949),(1496,4612172457219889520669),(1497,8412728726288393060509),(1498,124805241299082),(1499,15101296673),(1500,7969961829224957935810),(1501,75264635363107906382389448),(1502,136904298954967),(1503,106114483200145),(1504,1639378441600868396),(1505,13577312604388730609711),(1506,130307229155533),(1507,136905506963637),(1508,1441187618846318624),(1509,856720401243413320762238025787),(1510,8302012232500166361208),(1511,1139547611231781084),(1512,94904624852840169098043423),(1513,104576695564619044209549341),(1514,1058469622188753101),(1515,136905506832565),(1516,856722215075089812891990868027),(1517,601706869250690431258845610178),(1518,1058466873409683661),(1519,9298276039463033012434),(1520,123709555220639),(1521,75263934274233217855324354),(1522,986403780672577675),(1523,190769629986848),(1524,1139544862318100653),(1525,68010010412656769361313986),(1526,86441406191725022686732313),(1527,9003105606939157643476),(1528,626466576952150699860255367362),(1529,1558330689396105298),(1530,1418702609883824188),(1531,87971601760395),(1532,119861331779735),(1533,87421308977238),(1534,596719441095838764395118460959),(1535,1116972981198831731),(1536,123708816728209),(1537,1053937981860438159),(1538,9298212957725321977899),(1540,623997044361407790160434364616),(1541,981886983818403975),(1542,113810192195719),(1543,122105197422654854925770786),(1544,1121520016971981005),(1545,1878069771875614780),(1546,238048629981216),(1548,1445724207648047164),(1549,1139531114798727325),(1550,1094498968762245330),(1551,1026919682631098536),(1552,702645114417717281),(1553,133605831155925),(1554,60147454136610015368790030),(1555,8412701696994047139994),(1556,157784281153568),(1557,2398346963154150572054),(1558,277331515939597768003812868140),(1559,968361891486376071),(1560,1139540462862295197),(1561,5801308950768048777592174132060182),(1562,9298140883638609731611),(1563,120960977616923),(1564,118761685434451),(1565,711652310518341665),(1566,968370137823649937),(1567,9335169527061367455961),(1568,118211594018951),(1569,7383693401798483610300883088785451),(1570,702640711069343769),(1571,12765628834750780817487),(1572,972895731106177177),(1573,9335079443521531822237),(1574,13577348638134156230704),(1575,1094498968963580119),(1576,1441205211435073561),(1577,14020088509751939129436),(1578,8929206035155875692742),(1579,1558361475721682970),(1580,1094503916765667467),(1581,1085473625686147217),(1582,130306826453197),(1583,1139544311555875029),(1584,118761685827737),(1585,16644243480),(1586,7564079388915934544008),(1588,37783211944482009621430304),(1589,8966104026352293486731),(1590,1058466873409495179),(1591,76473745663672971553325268),(1592,8855121781696299016225),(1593,708174850526816272957429399599),(1594,1135043461982617789),(1595,343044507442723926747875334920051576225823),(1596,1058449279075721355),(1597,44131105699797613446176793),(1598,616564265231213465769741877280),(1599,720663362091008139),(1600,8929206035155875651785),(1601,8412710713539151020189),(1603,1139544862318362829),(1604,1089973375546343570),(1605,9187505488733838868674),(1606,1441220604597854240),(1607,981904030141407378),(1608,11806479192865622065184),(1609,8892312527214696603738),(1610,102815478497427),(1611,134706416558269),(1612,16241590296),(1613,15101263965),(1614,616567590109664189823124570306),(1615,8855279415932480438384),(1616,133605160050835),(1617,1080980472493310064),(1618,1121529913046409394),(1619,1094503914685292717),(1620,1013412731167056011),(1621,1085497268139040939),(1623,1085497268139040913),(1624,1085495067303846033),(1625,626470506071704371203474423965),(1626,8597155634079757615298),(1627,8892357563211104788625),(1628,1094477525466398854),(1629,133603280773274),(1630,1013412731167154318),(1631,1094478076094660755),(1632,7342524800849396482188),(1634,1121529913046163637),(1636,103366643761299),(1637,94905289007702009469853725),(1638,10551947455322220896270),(1639,76472970792326687394119834),(1640,19647258443765338347929626),(1641,9298023808193931870364),(1642,8670843515787013144710),(1643,873796744135131270),(1644,968389382431228047),(1645,968389382431228038),(1648,1094498968963571890),(1649,1094498968963571893),(1651,11806208973588706598929),(1652,968391031765778567),(1653,1135039063399309484),(1654,968376734960574611),(1655,48060409819999336426815512),(1656,986376289995858059),(1657,1914088672081821738),(1658,8929061896873693036678),(1659,76473561110659443088392348),(1660,309519165923789295375412863002),(1661,309512818472836928721450778650),(1662,128107534688406),(1663,1974499),(1664,15369650290),(1665,8744666513181148037259),(1666,1121528814205870256),(1667,8670987648569556943002),(1668,8929061896873693036687),(1669,1053944579064422543),(1670,995413729444282515),(1671,96718677547955175890878481),(1672,1008911880251637793),(1673,6862891440529069260833),(1674,1089992620221554834),(1675,134156727959730),(1676,37887541686857013784266881230458519696),(1677,968361341193633816),(1678,1139531665762648237),(1679,128107467563142),(1680,18777373921608059592012752877174996998),(1681,119311374540934),(1682,720663362090942603),(1683,68008940267284170283802682),(1684,1080977172750008378),(1685,1135044007376027772),(1686,1080987069697228864),(1687,16107880560),(1688,711647911263723535),(1689,927828394320977935),(1692,8264843975289668640829),(1693,932325396946477086),(1694,1008893185533534238),(1695,1080987069696950302),(1696,1058469622188712090),(1697,129207985119329),(1698,842261101920100502),(1699,131948241231951),(1700,136355549806798),(1701,7600896314770914394139),(1702,8855274911783164182555),(1703,12987070831177165439005),(1704,76170628652458287556034715),(1705,9298086822845727629327),(1706,13825138766),(1707,14362984526),(1708,1982659),(1709,118761685377159),(1710,123159664451680),(1711,131955757424719),(1712,7600923336362504347663),(1713,1089970077414260850),(1715,837768498281513018),(1716,986391134678106271),(1717,788217906391597191),(1718,64986625781299094461030535),(1719,986376289995923603),(1720,282280555681626286357427642386),(1721,837748702038319162),(1722,9297870667660967288857),(1723,846779545692659851),(1724,927843785403801658),(1725,133055739748507),(1726,810742502202261534),(1727,118209446797447),(1728,1080950781651836958),(1729,864790096045736000),(1730,1008911879311859776),(1731,97868280176775),(1732,1135043461848514738),(1733,193),(1734,1008911879311581248),(1735,977368540582690958),(1736,968389379277136014),(1737,7084391984856363483200),(1738,12550840490),(1739,995415378779332754),(1741,12765628834200420999194),(1742,1008919578712080442),(1744,96218677321870),(1745,8264857502583775559738),(1746,1013397337601654926),(1747,837748703112208442),(1748,76171219020335035855536300),(1749,113257281798241),(1750,7932942218844341231769),(1751,537330963897019790231537418384),(1752,86744375574962615928217629),(1754,1080983771161567322),(1755,8929151952371149299727),(1756,86446239585456102966550550),(1757,9187577545778120958102),(1758,128657693171867),(1759,616559126632581996418067185799),(1760,9187573047676051800214),(1761,16241598615),(1762,927825095786635288),(1763,968361891486474387),(1764,8412728725738905682080),(1765,8966086007002491936902),(1766,788217355763310608),(1767,599227965676762812595817373842),(1768,1080977173152276544),(1769,131956429406352),(1770,968370137823658119),(1771,968361340858089606),(1772,75264044968212307621019794),(1773,1121521664494239879),(1775,71637267540893617756922050),(1776,968361340858146959),(1777,1089994819513245842),(1778,5111761502069282085085689812615227),(1779,968383331963191431),(1780,510083890325488161882828259462),(1781,1053921484756230223),(1782,37782326473734976247775261),(1783,1116971880478941263),(1784,23878683284360327426474001),(1785,1117024662808625249),(1786,8855148809893817745441),(1787,1139547611231781052),(1788,2957607),(1789,927825093705531409),(1790,9335151511563211866284),(1791,1139513522210095274),(1792,1135028616763613340),(1793,9298172442926029996188),(1794,1099011912359174291),(1796,6494042137350181625991),(1797,15101263905),(1798,76473561164692741804105885),(1799,65289410570967669760229521),(1800,123709555220625),(1801,1121528814205739184),(1802,7490215850328657715346),(1803,1139547610761617589),(1804,10604142622),(1805,16241639454),(1806,8043492043707663343646),(1807,12765628834750780792858),(1808,14362591262),(1809,599228873441254880666002768072),(1810,968389382431170695),(1811,8412526041213537943702),(1812,76472122120488911333630093),(1813,9298212923638247186507),(1814,87421308977176),(1815,675620217716523094),(1816,8302021236950171861131),(1818,68917073739262014017183889),(1820,968376734893326470),(1821,10551803339584254976022),(1822,123709823377553),(1823,9298167906338033598497),(1824,9298276039463032750258),(1825,702640711069343775),(1826,8929061897423448850567),(1827,12482961466),(1828,14362820666),(1829,4564039872868341008046624271810618),(1830,4612208486566060097565),(1831,12765561280206010277919),(1832,1634859997224173600),(1833,1134986279256858703),(1834,1135020365459718241),(1836,79171683098703),(1838,87971601817747),(1839,68009161628214154310049856),(1840,7084252339176946802713),(1841,113259362263142),(1842,1116971880479072335),(1843,27808651527885493341773846),(1844,7969961827025531691162),(1845,123152886448207),(1846,1008926170882457679),(1847,8412728726838350250144),(1848,13355924648408021327914),(1850,37783211917454912755327005),(1851,9335169527061702738093),(1852,1139543211641249949),(1853,8929174500610688794774),(1854,9003105611335123452051),(1855,1139540463198101692),(1856,68917073748281861346967709),(1857,6936818041613878378638),(1858,1089984369185931377),(1859,124806650757288),(1860,1026923531391565992),(1861,14362574876),(1862,8412526040113757872262),(1863,1135041812513841332),(1865,968360791436935192),(1866,8264798946442771046479),(1867,1099011914909573335),(1868,1094495120471548039),(1869,1012654900665982928595003260938),(1870,990912328102273181),(1871,8412557564211637756058),(1872,1090000867967975594),(1873,133603280773290),(1874,133605830860978),(1875,76473708765672976156090523),(1876,8154424767462272884882),(1877,8265069192107898028065),(1878,16711966892),(1879,1094495120404078731),(1880,123709554942109),(1881,87421711687819),(1882,292759816382890001),(1883,2398346971951317434382),(1884,810742502202212376),(1885,981870487519322139),(1886,846779546028318867),(1887,1139543211641364653),(1888,8929197027404918669462),(1889,927840490828922958),(1890,80273610948723),(1892,14630674522),(1893,16242131034),(1894,981870484633411611),(1896,12483190842),(1898,9335156015712460841136),(1899,8265123242997524987979),(1900,16912449657),(1901,8855491108757352857742),(1902,16913465468),(1903,1008905284121591904),(1904,873792346625597578),(1905,711654509138894875),(1906,6862891406993494630427),(1907,225322920576877649162462814222),(1909,98967590600806),(1911,136354475171936),(1912,8966144560948835467414),(1913,1094502817254269129),(1914,139103322177693),(1915,12322780866295170981919),(1917,720663361889624199),(1918,11806425149670160719904),(1919,8265069139324829949967),(1920,10588994098295986184221),(1921,1982657),(1922,16644964464),(1923,102816015368339),(1924,1080969475564880044),(1926,8302030247994227081244),(1929,138555110088899),(1931,134156727763131),(1932,124806113878154),(1933,869297544030847121),(1934,15033327712),(1935,27808651491857247890653210),(1936,102814404730927),(1937,1135039055814991951),(1938,264946673646399610962649014289),(1939,1950111969327939609),(1940,529896976653212099988375126046),(1941,747805852612901954708832616486),(1942,123315045737123898500644930),(1943,11843291631065303212058),(1945,932347937874485393),(1946,7084261378817700397089),(1947,788217906391629969),(1949,873801144060690566),(1951,1094477523855728775),(1952,14020088509750865256508),(1954,932341340804661275),(1955,8966135553199758000274),(1956,63145348290970494991996903881989120026),(1957,1445740694684819470),(1958,309517351981630540618521722909),(1959,12765583798204147130397),(1960,11584825526706189361181),(1961,1139547611231649980),(1963,136355548913776),(1965,75264044999739702894657693),(1966,9187505493132153733280),(1967,9187505493130475733149),(1968,16107069552),(1969,9298239962829606625341),(1970,8043492070650799079567),(1971,122406174417886809864421391),(1972,264946977058585738679398146062),(1973,16644833376),(1974,1292559484488859662),(1975,1032515439619671655611281924127),(1976,86441553765684210439553055),(1977,87971601719431),(1978,968361891486384273),(1979,124806650757273),(1981,8855301930078433828897),(1982,16980476085),(1984,139104530219189),(1985,1292601816894406685),(1986,9187505493130475708561),(1987,16913186940),(1988,1753241),(1989,9664389136),(1990,14631485530),(1991,1032515441575152628214060523546),(1993,9150688575524651630772),(1994,15033172055),(1995,13577312604388663779376),(1996,2398346963154150572046),(1997,12885614656),(1998,117660630597696),(2001,226503757791264),(2002,1292568831142920221),(2003,16644292638),(2004,1008908578696323130),(2005,878307482668359705),(2006,1982678),(2007,14362476560),(2008,309517351981630540618521763869),(2009,117269973917192982993895490),(2010,73450287285873046319087750),(2011,846779545893945483),(2012,309508888504624925452580159505),(2013,981871590655615111),(2014,96723363809133160428855328),(2015,842268797897433222),(2016,309517351501898090115840081937),(2017,8080601748622762098766),(2018,136349106462736),(2019,981886983952621703),(2020,8707655931444491026493),(2021,37782510941182860168790047),(2022,66196547657538609962229900),(2023,264946673867810079443064709137),(2024,80273610948695),(2025,9150639005139001606187),(2027,136355683876942),(2028,1139544312159625389),(2029,16644685902),(2030,37783396411922195417628704),(2032,8633778838071021232156),(2034,1080977172749623354),(2035,16242311280),(2039,8855491110951476633678),(2040,1080949678986092572),(2041,1080962878159519856),(2043,41875144472763757057525538908229812372),(2044,1139547610761838780),(2045,134156727959762),(2046,1089984367172657249),(2048,16644571200),(2050,117660630065216),(2051,136353804714048),(2052,104576031436796394391986205),(2056,1026919682966642856),(2057,1974318),(2058,10551803340134145040398),(2061,16242262122),(2063,12987070831177367224352),(2065,16912449651),(2066,8855491099955487432747),(2067,7600896314764337471503),(2068,15704416362),(2069,10551974491763392094230),(2071,1134986279256989775),(2072,1080943082251624495),(2074,14362869824),(2076,981883686357368922),(2077,8966104026349407748235),(2079,136355549724784),(2080,79172421337167),(2082,16242032718),(2083,1053965467771609194),(2084,136353804828750),(2089,7895891089862395871265),(2090,708176661701634622544108970016),(2092,9298086840441269624910),(2097,5801393130689613225708247631265823),(2100,684603224963620951),(2102,1117024663345307727),(2103,8855139800492855271457),(2104,940910601039015841510602686524),(2105,264946977058585738679398121486),(2107,626472924476817994559859818664),(2109,1094477524929470599),(2111,5801279234161443803717103689916438),(2112,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48c4f180550871 0x23c443788d9108e 0x1dfc381865509d6 0x1dfc38190550b5a) (w 0x157c4de830f0b5a 0x176419285990a12 0x119442840558c86 0x1542eb892712de)) (q (w 0x161c32183250bb2 0x11d403d80010abe 0xdd202ac63f0596 0x1dec27341239472) (w 0x11964ec88e88873 0x3c1423ac49b1fb5 0x48c02a8d488b0f 0xae403d837d0002))) (q (q (w 0x12402a85870002 0xae63da8a6680ab 0x1dc436f8383064e 0x2584413816d1c3e) (w 0x198a2c3c5251246 0x1ed453383490d52 0x433b8cf706fa 0x149426f859d0902)) (q (w 0x19c22ecc07b00aa 0x2f62331c5ad1ef6 0x12a441e85451fc2 0x1ddc51187b50cca) (w 0x14b428485d90cc6 0x137c67b83990b0e 0x1ec02a85250cee 0xc2a2c3c55f0002)))) (q (q (q (w 0xda42c345d982da 0x82c11b458780aa 0x25242af8509104a 0x19dc26f8cf70732) (w 0x14b440085250002 0x19c646e807b00aa 0x14242af823711b9 0x19dc26f8cf70732)) (q (w 0x2004412820b0002 0x14942c389490a5a 0x1541b4807b00aa 0x238c7938770846f) (w 0x11241cc83cf0a8a 0x25bc4028a4d0952 0x25744a6892710e2 0x42af82371896))) (q (q (w 0x154294852d0a4a 0x12641f1423780f6 0x40c082863f12c6 0xc2c39d86f10362) (w 0x209c46f816d0412 0x23f443d89231006 0x14b433b852512b6 0x85c52b41038732)) (q (w 0x206c418830b85fa 0x191c19285d90fde 0x40c31f86630eee 0xe6429686770a12) (w 0x1674236867106d2 0x8dc33b84df19ee 0x154292855f0002 0x40e02a836900f6))))) (q (q (q (q (w 0xf3c192830b11c5 0x293465186470732 0x312c31f895d100a 0x14a411b81030b32) (w 0x137c02a85250a5a 0x157c000807b0a12 0x19ac1ac8a628003 0x600083ff07fa)) (q (w 0x1ed402ac7c716f9 0x40e000807b90e6 0x380408184db1771 0x40c26f807a8207) (w 0x36c4831407b8002 0x24cc41b899110ba 0x1fcc65487c88207 0x311211bc209041a))) (q (q (w 0x1fbc3c088911662 0x204a11bc1d3046e 0x3082185c7f10412 0x8dc09f81ed014a) (w 0x1c94185423799da 0x2c0c46c430b9e6a 0x126626d8bea879f 0x21ca2c3c5270b71)) (q (w 0x26bc65c45d98002 0x19c60a086638b42 0x32e43b881170a85 0x2ca40b08fbb0a8e) (w 0x157c33880550c2a 0x167c2d781f10c8e 0x17642d78bb90952 0x38042cf807b0932)))) (q (q (q (w 0x7b479f8b1c8a87 0x11de676814108ee 0x16be2cf85430b71 0x2ca45fc8fbb1635) (w 0x1543e386150cd2 0x191c23b85af066a 0x167c03d84990bb2 0x23ba03dc5431c02)) (q (w 0xb2a23bc83703ee 0x1dc203dc08700f6 0x11242a28543974a 0x232c4698819116e) (w 0x21022d7c8c1117a 0x75c35b88910762 0x288c38187bb0206 0x40e0b085470ee2))) (q (q (w 0x2d14148c2910ca5 0x68403281031926 0x45c0a181dd047a 0xdbc2df866d0cc6) (w 0x168c240833516fa 0x16bc321827f198a 0x1ed45f184a90976 0x149464e85b903e2)) (q (w 0x167c03d855f0002 0x3c0418941039c02 0x23044698819107e 0x1ec1b481028627) (w 0x22dc63b883e8207 0x295471745af917a 0x3bf234ec4eb0282 0x35fc21246f1943e)))))) (q (q (q (q (q (w 0x34a42df81dd0a0a 0xd6c17646f38456 0x14141c883db0592 0x684212806500d6) (w 0x1bcc2d785bf1f76 0x198433d864b0a4a 0x2f8c25d85251146 0x209472688dc8b5f)) (q (w 0x228c33685af12b2 0x3804000855f03e2 0x40c2cf807b0a4a 0x1ec29285b906d2) (w 0x16be31f81038b3e 0x3bf21bcc67106f1 0x39d41d888571832 0xab40d085be8ce3))) (q (q (w 0x22dc33888d28de7 0xde437988c11032 0x9fc0f880010abe 0x93a1bcce010b3e) (w 0xc4c15682a51bb6 0x9fc1bc8be10476 0x198432f86170c8e 0x16bc451866d0cf6)) (q (w 0x168c2dc848103e2 0x126425484bb060a 0x14942e9810317c6 0x4700859f00f6) (w 0x40e26988a480f7 0x359a13fcb931735 0x16b2189c3170636 0x29bc3bb85451ae2)))) (q (q (q (w 0x30921bcc6fb0df2 0x126628085050952 0x32ec0358187049d 0x154439459f9d46) (w 0x168e3da887f0002 0x1f4c24c81171d69 0x3ac411a883f204e 0x231c2af85251ebe)) (q (w 0x87451f45af917a 0x2892338c7b51b3a 0x12646e085090952 0x5c41bc8ba3022e) (w 0x20fc813820520e6 0x11242d788c30ce2 0x232c46288b7064a 0x19542af84eb117a))) (q (q (w 0x168c3da807b0002 0x70465d43798c86 0x164c29285b91aa2 0x19c619a8ca48b5f) (w 0x6ec1e18011167d 0xdb433181430b3e 0x166c2088335194a 0x190c1bc8cc50b5e)) (q (w 0x1ed443f807b0b46 0x19ee0c18aa486f3 0xf0c3528cab0721 0xcd45be836d2072) (w 0x33142d7859b0902 0x21fc1bc88c10596 0xde603d80010f6a 0xde432183b70bb1))))) (q (q (q (q (w 0x94a1bcc37906d2 0x3acc3f943b7830e 0x22f47d488cc8b5f 0x61c12783908de7) (w 0x40e269810313da 0x25a21dbc18b076d 0x3bf44cb44d380ba 0x61c089472591de)) (q (w 0x1bc457447a78316 0x1f1e0c1885e8de3 0x33f2412c1831ba9 0x19b433386ab06b2) (w 0x151451187bb0d66 0x14945d78c1d0952 0x112430d86f30abe 0x22f446588d3119a))) (q (q (w 0x93a379c7b5118e 0x6ec594882f8552 0x1a8c553859f0c96 0x20bc1cb485f8f6a) (w 0xcd46bf859f0376 0x1bcc3da8aa70c96 0x403d83790b46 0x149442f8bae8de7)) (q (w 0x1bcc460894d06f2 0x39b403d85a30002 0x1bcc1bc89531242 0x1a8c1db83d886f3) (w 0x1547408baf1942 0x1ec2c78335063e 0x137c5dc431f8bb2 0x185472043d989b6)))) (q (q (q (w 0x163e1c98397077e 0x3a8a2d1cd3305b9 0x1542c786150376 0xde42e0807b07b2) (w 0x139478b4055866a 0xc7c02a44e589b6 0x349c7af40558bb2 0xde445e863f119a)) (q (w 0x154292807b0ba6 0x2e14127431f8002 0xc7c2cf81bb1652 0x174c5d78ca10d46) (w 0x1541bc807b0a4a 0x2ee432f88a2863f 0x3f9431f83788b1f 0x197e18f80011186))) (q (q (w 0x32840a18cd50c2d 0x2ca22c7c6630b1e 0x19c430a8ea30376 0x12042e0807b0b1e) (w 0x166c31f864708f6 0xde402a831f09ca 0x8ac2dc40558cbe 0xc7e375873e80f7)) (q (w 0xde6409820d0f99 0x11ee418821112c5 0x12064b3820510b5 0x14622c7ce1d10a9) (w 0x3a1c83b45198a4a 0x3a8c35188ae8b83 0x1efc51883751976 0x197e5538b7d0bae))))))) (q (q (q (q (q (q (w 0x19c62ec80550f6a 0xabc0d08dad161d 0x1efc65d8ea300d6 0x190c67f8aa716fa) (w 0x188417e88968de7 0x3a8a310c8d9125a 0x296442fccbb00d6 0x192c5be8d7f0f7e)) (q (w 0x1bcc19a84eb0f6a 0x336a379c5d90ce2 0x2417984bb024e 0x2c3a338c6710de6) (w 0x35fc20a82af0f72 0x167c7518a4d10be 0x13943388599078e 0x19c602a85d9066a))) (q (q (w 0x75c379c9a71df9 0x2364423892d10e3 0x215c6148ba29123 0x1be45d18fa6914b) (w 0x40044528efd0e76 0x4d4192830b1122 0xe640b0869d022e 0x2ca465086a30cc6)) (q (w 0x185451883751d46 0x18fc32f86470ba2 0x197e2ec867100aa 0x198c0158d8f0a7d) (w 0x22960a085a11972 0xbf404e83991415 0x237c4b1884d10be 0x45c0a180c90a1e)))) (q (q (q (w 0xbcc29f86210cc6 0x32e2179c8a5064a 0x4d41b0836b0016 0x191c452830105e6) (w 0x197c215859d0822 0x18fc7ec84e50abe 0xbce2ec867100aa 0x34cc21f8a0115a5)) (q (w 0x9401580cb1a22 0xa4c19285a11e12 0x60c0da81b90286 0x32ec2cf8ea302c2) (w 0xbcc2ca83c70c8e 0x19c42ec8fd90c7e 0x2a9a024c04900aa 0x2f9c2a241b58f6a))) (q (q (w 0x199467b84a90732 0x10ac10887b507b2 0x22dc33b855f1032 0x22f446088cb0892) (w 0x15402485191186 0xd6453342f38002 0x322c3558cfd0f6a 0x19dc17985991896)) (q (w 0x446380550092 0x20fc8138a8685e7 0x233408b814105fa 0xdbc2f78cfd1a26) (w 0x19dc0918a310d56 0x24e2091c8b7118e 0x18fc46688a305fa 0x8441ec8cf70732))))) (q (q (q (q (w 0x206409188c30856 0x445b86770abe 0x1241798647064a 0xd8c6b3412380aa) (w 0x91c62585f50857 0xbcc09188c70cee 0x48e02a80490002 0x5ac3da8fd91d59)) (q (w 0x91c1b48122848f 0x2d42024c0550092 0x22ec1ff805587fa 0xde2000c0010092) (w 0xf6471140499c86 0x93a091c0011772 0x91e1ae8d7f0276 0x2ad2026c04d10b5))) (q (q (w 0x2592179c35d064e 0x2dac804855f177a 0x26145488955125e 0xe4c54143798e5e) (w 0x3ec3558c9707c2 0x48c6bd84c319fa 0x149428085b109b6 0x190c4c940fb922a)) (q (w 0x3ec4b244e58936 0x27408b832509ca 0x1d143818ccd03ae 0x2a4439783790ee2) (w 0x5a40fb89850356 0x48a07dc92f12aa 0x2ef43ac8123962e 0x24544bb89430a4a)))) (q (q (q (w 0x13961ff8a4086f3 0x112414d856b1bd9 0x14660b68f1e8a1f 0x98c144863b0ca5) (w 0x4f421480448b3b 0x33fc5f740458282 0x10a633b858d0afe 0x174c35585ef1461)) (q (w 0x19dc27284290a4a 0x232c7b488188853 0x2b822ecc8c1117a 0x1f3c41645f59476) (w 0x188640388c910a6 0x18ee0eb89b11dc9 0x1ada32fc02913f5 0x1d40e446638762))) (q (q (w 0x3e403287748ce3 0x1d4a452c1ed03d2 0x1262453c5150a2e 0x22c442c8db7008a) (w 0x190c22480fb062e 0x2554497898d0ca6 0x20cc320863f0bde 0x157c2ca8a310afe)) (q (w 0xda44758977177a 0xd8c6b1863106de 0x3eb4292836d122a 0x24e64d38c8c915f) (w 0x1a64457864106f1 0xdbc11e4379930a 0x165c2c88b14915f 0xbdc09d8ad91a1a)))))) (q (q (q (q (q (w 0x25dc0518775177a 0xbde2928d5b06f2 0x22ba4adc57f1779 0x302217bc2f706d2) (w 0x22be48a89771462 0x22bc20f854d0b2d 0xde417b8525177a 0x2ecc2c0859685ef)) (q (w 0x149448a8977177a 0x3eb429285b905ee 0x2adc02d8a0085ef 0x14140b186d7082e) (w 0x2a1c08b811b0232 0x3a844c6405b813a 0x122c32786010886 0x7f43ad8a97157e))) (q (q (w 0x1cec3a082c305a2 0x358c40685db0bc2 0xdb41b78eb707be 0x264c04e82fd06c6) (w 0xbdc497885906f2 0xe641b488eb130a 0x325c6dd88ae82c7 0xde40ed8117177a)) (q (w 0x1cec37c8fad0a4a 0xdbc40681fd07c2 0xe641b488eb10b2 0x24406787e88a9b) (w 0xbb413e835b0c66 0xb0c167854d011a 0xdb41b78d630592 0xbdc497885906c6)))) (q (q (q (w 0x58e0b183251f5a 0x233c39d86f91c75 0x266c2df883316be 0xd6462a8b3d0b02) (w 0x33f421b8d7b022e 0xbdc48a8cb50d4a 0x20340fe836302c6 0xda4475885906de)) (q (w 0x3eb429288af0816 0x269c666416386f2 0x191c458809d13a6 0x255441980fb131a) (w 0x58c29d857f0b2a 0x24bc1bc899312ee 0x7f47d6852505ee 0x23ac42c836f101a))) (q (q (w 0x3ee7d68bbd06d2 0x22bc1158aed1d09 0x14940a08bbd0b72 0x3ec1bc89931f5a) (w 0xd8c6b140fb8e5e 0xbde09d8a8c82c7 0x259401b82fd11d5 0x20411f437981f6)) (q (w 0x13b43b0454d819e 0xfb44a144c98992 0xfb628484a909da 0x2814276c6411325) (w 0x31c07d8965094a 0x146c3a78766915f 0x1c1c4898975028e 0x146e34d80fb12ca))))) (q (q (q (q (w 0x228a3a7c1431131 0x151a3b3c69f1d1e 0x62c4aa88330ace 0xdb43b38161033a) (w 0x3efc58d87750656 0x1d3c07d896505ae 0x140425489771446 0x2744978505083e)) (q (w 0x1404507889990b2 0x274497874f05ae 0x5bc7d949af90b2 0x264445891312ea) (w 0x23ac102811703ae 0x26ce07d8965006e 0x272e07d84a112c9 0x255422f86cd17c9))) (q (q (w 0x272c52586cb02e2 0x75c3ba89b3119e 0x1be44d781170276 0x814445891312ea) (w 0x3ec4b2803711d6 0x25404c808d0c9a 0x216404e892f0e9e 0x272447549af9286)) (q (w 0x26ce07d8965006e 0x46408d80571a41 0x26bc0ed81d905ba 0x20344d986f9137e) (w 0x222c48989750a36 0x23ac10287070a12 0x3ec4b28859006e 0x11bc2a2451b8e5e)))) (q (q (q (w 0x124c497446f8ac6 0x25542578415083e 0xf9439d8a2308de 0x81448a897708da) (w 0x3ec4b2803711d6 0x11be28084a90a0a 0x194c32083171409 0x26be3528e8f0c62)) (q (w 0x31c6398a4516b5 0x3834419805b094e 0x244c48a89770c62 0xf9439d86f91116) (w 0xdc4758859040a 0x1aac2f780fb12ca 0xa74365405b9326 0x3ad416e81190236))) (q (q (w 0x180416e49b3811e 0x26cc253809d0916 0x16c4cd83450c4a 0xd8c6b182b5135e) (w 0x26fc3ad87bd0b52 0x1d7c1f2873b0e7a 0x292c20087530f32 0x141420b846f0e8e)) (q (w 0x23ac102888b0a02 0x1a6c4b28859006e 0xdbc406850906da 0x250c28d89930e5e) (w 0x25d448980fb0e0e 0x1006320892e80b7 0x23ac1028a87013a 0x45c07d8965006e)))))))) (q (q (q (q (q (q (q (w 0x146c4c9885900b6 0x16e78188ea806f 0x3ff2237c13b0ee9 0x50c23744a78c92) (w 0x146e67e85f888df 0x259432184a71325 0x46436b44a781f6 0x18060c78e9e8bf3)) (q (w 0x4d442c830f150d 0x3ec4b281170282 0x76a312c05b07ba 0x1e66047875f9eda) (w 0x512475c1411f59 0x20324d9c007001e 0x81410b8859025a 0x272e02d80fb12ca))) (q (q (w 0x181430c8291019d 0x18fc4c2898d0bbe 0xbec1bc87e91326 0x1e3c38f82dd05de) (w 0x2e8c36986fb0dfe 0x129c458805b013a 0x19c0a18293022e 0x370c7d6846f00c2)) (q (w 0x26fc7d142919396 0x19044c9837900b6 0x22c44e58291125e 0x312c61846d3894e) (w 0x5a40bb8833119e 0x266c38989550b2e 0x24544bb86190c36 0x19044c98645131a)))) (q (q (q (w 0x3304625823e93b3 0xf8c1cc84910d8e 0x1c4c37c85970e76 0x186c4ec899b03ae) (w 0x177c2ed89cf0c32 0x1e643f486d305b6 0x1cbc4c6899306f2 0x24bc3228641130a)) (q (w 0x184035806f0522 0x74c7d6846f00ce 0xf7407d891512ee 0x45c25388b100b6) (w 0xa466e189cb0526 0xa44369c8eb10b1 0x145c28a80368523 0x129c45880fb12ca))) (q (q (w 0x1c4e1ca88ce806f 0x23ae4e589b500b5 0xa5430f8f970c09 0x135406d8748852b) (w 0x274c18f81488c0b 0x222c48989750c0a 0x11bc025811700b6 0x23ac3bf85ad0132)) (q (w 0x129c4588379006e 0x74c7d68135101a 0x272c07d89650da6 0xc7c4db81d6863f) (w 0x25941bc84a30942 0x272c08b805b01f6 0x13b436984a71162 0x129c458809d125e))))) (q (q (q (q (w 0xd0c607431f8da6 0x13540a443438292 0x1bac7d68135101a 0x1be43bb85ad0dfa) (w 0x1b4c08b831f03b6 0x13564e580fb12ca 0x25d4312834307c1 0x129c458805b1116)) (q (w 0x1bac7d68135101a 0x76c37c873b0dfa 0x1b4c4e58117063e 0x1d1c219814a8687) (w 0x16b423884d50686 0x3ec4b2891312ea 0x1bac7d68135101a 0x76c37c87770dfa))) (q (q (w 0x1b4c4e58117063e 0x259424984008297 0xdc1bc899301f6 0x3eb409a880d0296) (w 0x129c45886d303a6 0x18c403b82d48687 0x2eac19e899b1ac6 0xe641a188a70db2)) (q (w 0xbc44c9836d07c2 0xdc177837905ea 0x1be439d872f0296 0x4d4406831f03b6) (w 0x244c4ba8fad08de 0x16c07d89651116 0x272c08b84a71162 0x1de36981d30522)))) (q (q (q (w 0x1dc3f48eb500b5 0x1b4c08b84a71162 0x52e31f898c80ef 0x2f042b08e510c0d) (w 0x195c3cd87530892 0xa4624984970dae 0x39dc4dc89af0dd1 0x12c0ba82af12aa)) (q (w 0xa4c17080210522 0x20cc31f8395131a 0xeb41d588cf1336 0x244c4ba833d0736) (w 0x193407d89651116 0x58402d82f1013a 0x1c0c5d180e10e46 0xa461cc84a71162))) (q (q (w 0x17842d68a6d0915 0xb841d982771e5a 0x1b5402b816500b2 0x384391809d02de) (w 0x1c2c36c87031746 0xa4c1bf871280b3 0x2e6c02c802105c2 0xf841cc8291181e)) (q (w 0x274445891312ea 0xbd407d8965092e 0x1c8c0b0805b05e2 0x129c45887031746) (w 0x2040b14059925e 0x2a3c012802b019e 0xb40674025894e 0x2042828425004e)))))) (q (q (q (q (q (w 0x20cc1b186a91ac6 0x17bc2f883e1035a 0xbbc7d6807700b6 0x322c1ca8ec082c7) (w 0x11447138cb105a2 0x3eb4253891512ee 0x5961b6807706c6 0xbbc0b1816f8ca6)) (q (w 0x1dfc2d6872f02c2 0x3ec4b28a0500b2 0x122c3548b9080b3 0x194c2f78c270886) (w 0xbbc7d6807712ee 0x58c328816482c7 0x353c2b2883312aa 0x58e07d89650b5a))) (q (q (w 0x59632886a50d81 0x1cbc0b1899b02de 0x1d6c3bd85ad0abe 0x58402c873b0e86) (w 0x129c458809d140a 0xbbc07d8965125e 0x6b65d583e080b3 0x63c64442919e5a)) (q (w 0x20cc4aa8189004a 0x266c6a7856502c6 0x157c03b85f102ca 0xbbc07d89650b5a) (w 0x18c41b68d62804b 0x194c1b182911336 0x1ddc2d6872f004a 0x1bfc37c875d0e76)))) (q (q (q (w 0xbbc17a805903b2 0x16c445891312ea 0x129c458809d140a 0x3ec4b2892f092e) (w 0x1661f2805a804b 0x1d4c2b7856102f9 0x58e00286d70dde 0x38401080570dad)) (q (w 0x2e8c0ec82df05ba 0x59604e86f9137e 0x158432b89e90295 0x15bc070802100ae) (w 0x76416f82dd0ea6 0x1be44df81651746 0x244c4ba80590e76 0x129c458809d1116))) (q (q (w 0x25944978493092e 0x9423c802501f6 0x190402d80fb12ca 0x1534069402190b2) (w 0x1942f7816e804b 0x946ad80c5084a 0xd8c1b78d6316ce 0x1dc1ee80fb0a0a)) (q (w 0x1fa4177872f06da 0x16c25388b105f6 0x142432087071286 0xdbc40640258042) (w 0x843978025006e 0x20cc2a185468043 0x3dd40f7821d02c2 0x159403b805b1bc2))))) (q (q (q (q (w 0x39a2012c0fb12ca 0x1fa202bc9f5091e 0x12bc4aa8025115e 0x1dc7d6850105ee) (w 0x9601083ed0a12 0x130c0cc86411cd1 0x14142808e7b15d6 0x947d6872f0eb2)) (q (w 0x8403b84a70d5a 0x1a7c3d940258a12 0xf143638d7b1bce 0x39ec1ae8e890c62) (w 0xdb4282850113fe 0x24544bb8fad0e5e 0x266c062c077094e 0x960108509004a))) (q (q (w 0x15a062c0c50041 0x39ec45488330306 0x1cbc3ac85050a02 0x2594062899b1f5a) (w 0x1dc253805b01f6 0x1dd202bc0250042 0x129c7df8e390166 0x336a062cfad00ee)) (q (w 0x20ca0a5c00915d6 0x139c0c2877b1a9e 0x32240f78afb0986 0x233c1d08cf51a12) (w 0x9402d80fb12ca 0x52c39780570a3e 0x1dc0108fad0c82 0x3784502416f894e)))) (q (q (q (w 0x5f601080fb12ca 0x5f43e388a91065 0x9402d80fb12ca 0x378468c40258042) (w 0x7e43ba8e3916e2 0x5bc0128cdb114a 0xf7407d86410296 0x8403b84a700b6)) (q (w 0x24544bb8c8b0a5a 0x3eb402b872f0a52 0x1dd40ca85f6804b 0x16c1ee80fb19ea) (w 0x34120b7c077094e 0x373c121835d196e 0x5f40f781ed0f8e 0xf7407d8e170c82))) (q (q (w 0x322c317807700b6 0x266c0b7891512ee 0x15c397852d004a 0x321a0bec0211f5a) (w 0x7bc57d8d7b0d4e 0x5bc0be8d091912 0x14b40108077094e 0x15c4bb872f1916)) (q (w 0x944cd8fad122a 0x84320814a8043 0x8603b84a71f5a 0x960c1821d03d1) (w 0x186435886c71335 0x39ea02bc55f0732 0xdbc4068037018a 0x14243a785050a02))))))) (q (q (q (q (q (q (w 0x844c9837900ee 0x3eb439784a71162 0x7640b08766806f 0x3143ba88591132) (w 0x14044bb8e7b15d6 0x1cec37c836306da 0x1d3c282841f13a6 0x22c403b8fad0e5e)) (q (w 0x844c9805b094e 0x264c1bc8058818b 0x16625388b10042 0x1d4c01c81070299) (w 0x1b3c36b825b0dc6 0xe604a80991ece 0x4640a480db03ad 0x178c2ff864e81b7))) (q (q (w 0x1d542f48273083a 0x128c06d86cf0072 0x2a6c3758a97052a 0x1d0437c89bf0f0e) (w 0x263402c873b0e7e 0x129404c80950c8a 0x2594445891312ea 0x844c9837901f6)) (q (w 0x261434c84a71162 0x11b440680370912 0x3eb44bb80c51916 0x1cca01cc72f122a) (w 0x159c4aa819308a6 0x12943f4821d1066 0x264c07d89650b5a 0x36e01b8fad0042)))) (q (q (q (w 0x21644fa81ed112e 0x1dc02d808d0072 0x22c4010899306f2 0x25dc0628c8b094e) (w 0xe639789151f5a 0x2b44fa80db03d9 0x3eb44bb80c51916 0x12943f4872f122a)) (q (w 0x1dc1bc89b50efe 0x264c02d84a71162 0x36e07d89650042 0xf8c02b85db0c9d) (w 0x1be438f873b05be 0xde402d81d90dfe 0x129c45880211326 0xa740b14057930a))) (q (q (w 0xb744f4811b0232 0x1cec37c89bf03b6 0x19144c6805700b2 0x2034445891312ea) (w 0x25dc0628c8b08da 0x1eac39789151f5a 0x26d43bf84a30b5a 0x129c45883790072)) (q (w 0x844c9803700b6 0x36c42c80fb12ca 0x264c7fe872f06de 0x8607d89650042) (w 0x68c0bf812b0ee9 0x203441987e903ca 0x85c108821910b2 0x16c03b8021040a))))) (q (q (q (q (w 0x1672010c0fb12ca 0x1afc32940378c7e 0x57a01bc28f006e 0x285a01cc5b501da) (w 0x1e2c2db4057832a 0x194c0408aae80b3 0x2ebc21e843b01aa 0x38f4758863f0b2a)) (q (w 0x27455b405b9802 0x31611c80d880ef 0x3a8206cc3b11df9 0x8846a240db8aa2) (w 0x3ee0cc855a81db 0x2c6a083c5650a89 0x3c41cb414d911a 0x7042ad41638666))) (q (q (w 0x1ed42d58f4707b6 0x2c020b7ccbb066a 0x19146de417d814a 0x3c9442641a38922) (w 0xe520f2c7df12c2 0xc9c1c34291878a 0xadc1c242958536 0x7f45f642b7857a)) (q (w 0xb7656f88f6857b 0x6217bccb50d55 0x278a18fc013002e 0x41ca19ec177166e) (w 0x1a5477543439936 0xdfe52286c486f3 0xeae6dc863b1181 0x34721d9c1fd169d)))) (q (q (q (w 0x7dc41043ed878a 0x10061cc83c307c2 0x107647b86971229 0x7c447b87af1e51) (w 0x6cc1b48086884b 0x38f2043c1f10532 0x7cc49b8849006e 0x208c1bb87ff0416)) (q (w 0x316c59083bb10ea 0x21c0f8831d1e36 0x208c02d8848806f 0x85c10481fd126e) (w 0x236c0f8893b11ee 0x173450d405b806e 0x21220d9c12b1d66 0x21c0d981f38f5e))) (q (q (w 0x16c3ff803711b6 0x54c5fb8a1a8417 0x212459d85b90256 0x208c10881f7126e) (w 0x236c04381f10416 0x16e02d87ff006e 0x2cec0958ca91435 0x7dc0a9c9371092)) (q (w 0xdc46d80870422 0xdc21288da8417 0x21c02d8473077e 0x1ffc0d9884880b7) (w 0x21e49b8217040a 0x208c104820b0ffd 0xde01b88db00b6 0x8440fb81530ffd)))))) (q (q (q (q (q (w 0x362c46d82990412 0x2cc45fd802480b7 0x16c4118d8b0532 0x54e0ac85ba804b) (w 0x362c46d802503e5 0x29c1e18f08804b 0x20c06680d503a2 0x7c449d88f7018a)) (q (w 0x7f43ff803b006e 0x15b446d81831092 0xa6402d8823004a 0xa406640379b16) (w 0xdc78681b902be 0x7f43ff803b03e2 0x15b446d81831092 0xa6402d8823004a))) (q (q (w 0x6dc0a940299b16 0x21240fe87ff0052 0xa640f880250306 0x16c4118d8b11b6) (w 0x236c02d8823010e 0x236a012cd8b0532 0x24dc10c905306ce 0x208a014c0250fb6)) (q (w 0x84c10687ff00b2 0x1f6c0148d8b11b6 0x24ec47b81f1004a 0xa614480d4804b) (w 0xc8201bc3b50bb1 0x2e2202dc26504d2 0x21e17e89d3013a 0x28c4062c5371741)))) (q (q (q (w 0x159c2a44153860e 0x9a43418dfc82b3 0x6de7be86868367 0x3aa202cc23100b1) (w 0x6e61c9866b090e 0x18fc67f835515c5 0x1d4a0f9c33104d2 0x30fa105c50b0a1a)) (q (w 0x5b40ac431d86ea 0x155470a855882b3 0x41426581ae8663 0x33f47788b24820b) (w 0xd560fb8902835f 0x3c121b3cea31fcd 0xaac1508c1f0366 0xaae13c897306ce))) (q (q (w 0xaac1e083c51fe5 0xd347f942ab84f2 0x3384697437584f2 0x262c5e989531fce) (w 0x192432387b7125a 0x7dc5af873b1446 0x9f41c58c9f10ae 0xee447482ab132e)) (q (w 0xdde1ba83c31062 0xb0c1bb8b291fcd 0x32ec7f3437586ea 0x62c3be437786ea) (w 0xa841b34393830e 0x1ac1b343b586ea 0x26543378e4c86cf 0xd8c6fa88e91c0a))))) (q (q (q (q (w 0x265c1b0835f06a2 0x66c4a9856b1062 0xed47f983670efa 0xdd4155899704f2) (w 0xddc1c98831193e 0x16847f342ab84fa 0x327c53c42ab8556 0xaac09b813d0efa)) (q (w 0xd9e1cc8c2886bf 0x3c141b1836d1fe5 0x5840fe8c2a86eb 0xe441cb88570732) (w 0xaac1ac811706be 0xda447483750542 0x3f9a1afc36f1016 0xe441af83c50792))) (q (q (w 0xaac1ac83750542 0x4ec0a1877c8557 0x97c12e832086bf 0x14e429389e08643) (w 0x5dc46643698b72 0x21b446f437592a6 0xe4e0a0870086ef 0x242a1dac2fd05b5)) (q (w 0xee61f983f70c06 0x152a1ddc6950041 0x2d5c23443c98952 0x383a212c00f0336) (w 0x4c43e14433845e 0x11be07b8f648877 0x35da239c187038d 0x2b1c2ae4479855a)))) (q (q (q (w 0x26b43b4448b8ab6 0x127c6e644a78612 0x13b621f85a289ab 0x200c42681fd06ed) (w 0x287c7a0430f861e 0x16441f6437787c6 0x322c299814487db 0x144628889628a1b)) (q (w 0x36a299c4dd0985 0xa8c16a40db855a 0x1cec77e88e48a6f 0x150e5d186f90776) (w 0x3bda2a4c7291099 0x237a2a6cba314ea 0xc0c4ae45519a72 0x6740c58a988607))) (q (q (w 0x214c4eb87e28adb 0xeec4b6456f91ca 0xcac19a836d0186 0x168e0f289488b3b) (w 0x25a44918fb1104d 0x2a64461894912c2 0x17361158f748b57 0x307a03bc0770649)) (q (w 0x2d3a2ecc2851562 0x201a2f1c1771272 0x13ac4f085e306de 0x178e34c86ed11ca) (w 0x214a1b9c72d06e5 0x7aa2f1c6990bc6 0x44a0b7c06f02de 0xbae05b82eb192a))))))))) (q (q (q (q (q (q (q (q (w 0x26222f8c4fb1a45 0x178e34c8f8d0bc6 0x8ca2fbc699128d 0x19647a0423382ce) (w 0x29bc3de83831c9e 0x278c0bb86fb1452 0x15fc0d045ff8aca 0x6dc3638cbb0d42)) (q (w 0x89c11882a3058e 0x194c3528b0f1c82 0x199c75182c72022 0x39020dbc33504c6) (w 0xf1416486530d4a 0xcd433381b705a2 0xa3c76a8e40836f 0x3b0c333828906da))) (q (q (w 0x18fc6c581b715c6 0xcd467f864303e6 0x1efa0dbc641124e 0xa3e5718b331ebe) (w 0x2c3c72083ed0a61 0x16dc2dc828f0d4e 0x23cc4938667036e 0x190c3208cff03e6)) (q (w 0x6de19a8d8b0c7e 0x32ec0dc854f0001 0x2d441e286310d8e 0x194a147c335110a) (w 0x249c75182c72022 0xa3c72086670d4a 0xcd413181f319fe 0x2aa2298c6410c86)))) (q (q (q (w 0x14c41cc83c320b2 0x39041b787fd042e 0x190c0f9828f1266 0x190446c81b71246) (w 0x33fc333866d1b16 0xdb47ed41b7866a 0x190c0f981b71d86 0x38b456741b78c82)) (q (w 0x1c3ea8d11042a 0xc42d0421583e2 0xac83d428f8066 0x58c16180f28a63) (w 0x17647438a508c07 0xa1419a8b290586 0x94c02a45d9869a 0x3a8c0798055849e))) (q (q (w 0x180c78c8b5081e7 0x58e007816301ea 0xcd41ae85d91975 0x121c3db8cb88bb3) (w 0x58e00481630bb2 0x1ff448f815b005d 0x75c0658119023e 0x1b444238d3303ee)) (q (w 0x248402987170332 0x26fc7c783b51e56 0x1cf449988210df2 0xf0c16782c90e76) (w 0x3adc1ef82b51fb2 0x365417e83991d0e 0x21bc49688d91d46 0x17f4322861511e2))))) (q (q (q (q (w 0x27fc0a680070036 0xc9457a87b5050e 0xdf46c583ff0f6e 0xd741428271036e) (w 0x6e2ec8161066a 0x154c029c6171db5 0x2a5435385051e8e 0x58c1c683c505a2)) (q (w 0x14c41478b510bb2 0x199c1a885d70016 0x47e19a835d050a 0xad65a889a31e8d) (w 0x154e298828f066a 0x36b436385991f75 0x1a9c1bd8e4113ba 0x192c2a9874f096e))) (q (q (w 0x47c7518ca708a2 0x17640b1828f0016 0x175c5a8835d050a 0x47e19a866706a2) (w 0x32e2228ce75108d 0x6c0db8d8b023e 0x24842288932823f 0x3f0c41083c5032a)) (q (w 0x3a8c1268e8d0f4e 0xba413e8649034a 0x175c1a8811f05ae 0x199c1fe84a90cda) (w 0x1764142801b16a2 0x58c19a8d8b06ba 0x1be439d84008037 0x208442381f703ae)))) (q (q (q (w 0xf0c2df816111b2 0x362c13483c5066a 0x14c44d18fba823f 0x6963da8b51051e) (w 0x51403680650d99 0xff41b781a504be 0x19143da8b51152a 0x16fc08b8163023e)) (q (w 0x9a41e283350786 0x5047da411f9b16 0x47c0ca8199027a 0x9a41e283c30b7e) (w 0x47e0b183351b16 0xcd402b806702dd 0x5be59480551652 0x5bc0ca81991f69))) (q (q (w 0x362c09e8141069a 0x6c08f8163066a 0x6404680d282df 0x53c0a881f71416) (w 0xc843c082fd13ae 0x19241fe818f064a 0x94c0898b511e8e 0x362c434877d0e9a)) (q (w 0x58c0a28117066a 0x6747bb8f4681a7 0xe640b1814501a6 0x5bc0db801b023e) (w 0x2242069c335069a 0x1edc3da83250c8a 0x1aec35e8052829f 0x2d4433384fd0bae)))))) (q (q (q (q (q (w 0x1941ed830b029e 0x45c6c5818b00da 0x5bc0db811f0732 0xe340b08335069a) (w 0x14e00d80d3026a 0x19240fe88710649 0x1df43a681130fe6 0x34c09a805310d2)) (q (w 0x58c0db8d8b02c2 0x5bc1cc801b022e 0xdac366814480a7 0x2d4433385d7183e) (w 0x2e1415487b50c96 0x2ca402a806700de 0x6c08f816300a6 0xcd41a6816f036e))) (q (q (w 0x3b0c1b6904880a7 0x1ed415a8b2e81a7 0x58c19a80d30c8a 0x34e298828f000e) (w 0x34c0a7c6491aad 0x47c0298143069a 0x50c0a740538036 0x6c029885f01e6)) (q (w 0x22140dc86c681a7 0x2b8c78c8e410c1a 0xcd4132826306da 0x3a9208fcea310be) (w 0x53e587837b1e32 0x54657186451d85 0x6943da818f1e8d 0x4f40a18163066a)))) (q (q (q (w 0x7f44db83b282df 0x211c3fe891f05fa 0x329c0b7892d11b2 0x47c0a7836302a2) (w 0x50c09e80d3064a 0x3a8c0b080f30262 0x6c0298cbb10be 0x6e6c58335036e)) (q (w 0x15fc39b40539f5a 0x47e229849081a7 0x53e205868106fd 0x333a0a8c0b903dd) (w 0x7ba0b7c40b095e 0x6960cc80b7027a 0x6e620a8c8b0d45 0xad625e84b70289))) (q (q (w 0x4092190c7b519c1 0x1ba4180437f85fa 0x21040fa87d48803 0x2f320fac0491036) (w 0x65445a44518a3a 0x166633b86648aa7 0x2e7a0f9c64303e5 0x242894605881e)) (q (w 0x12360bf848c8a27 0x2caa26bc4d71c59 0x217c079460d8012 0x53e209814e81e7) (w 0xc8a017cadf005d 0x29f456e43239b16 0x18960038a548c3f 0x1ee231dc56b1e99))))) (q (q (q (q (w 0x8e41b446518812 0x5be209816e86d3 0x14ea32bcadf1771 0x2b7c65a453b8ba6) (w 0x18ce14686328cb3 0x30ca337c1d320fd 0x102c33c468183a6 0xfe61fc87948cf3)) (q (w 0xf6211bc1f1046d 0x6541b243d98816 0xbae32482ea86cb 0x48a341c5d31811) (w 0x31e406d412395be 0x113e2e7844e81b7 0x6ba022c12d0089 0x17c42dc41af8a52))) (q (q (w 0x124411581ed0062 0xc42f846b1815a 0x53e203814e8be3 0x1942021c69b0085) (w 0x104c33c4651881a 0xf6620383d88cf3 0x52a112c19d0449 0x2c4175414b8276)) (q (w 0x36e23c80da85d7 0x23c17d89ad03b1 0x8c61188788880f 0x1e6223cc09d0649) (w 0x11f423546bb85f6 0x1b4e0c28aa28d9b 0x1b561e283c11d0d 0x4042371c19d14f1)))) (q (q (q (w 0x32c0e88311021a 0x377c2ad41d1845e 0x1b0218ec57f063a 0x175c2ea89770002) (w 0x1bbe0fd8f248ddb 0x2ef2389c6911339 0x15ba38bc5250246 0x23222b7c807023a)) (q (w 0x97a391c6990bc6 0x279239bc1430276 0x72a153c3a1054e 0x5dc6cd473f9fee) (w 0x1d56224833c8e93 0x30a3adce2b12b1 0x299c7a98bcf05a2 0x120624088ec8ecf))) (q (q (w 0x1a323b4c36d0ecd 0x1e3c73844e189c2 0xb445e7468d8df6 0x1cf41f047759ea6) (w 0x26f412b47878742 0x1e2e77f884c84af 0x24b23cac5651265 0x3f23ccc857013a)) (q (w 0xec4469479b8252 0x24823d3ca7f1032 0x11bc0d147958f2a 0xb745f884fe88df) (w 0x8747b947af89d6 0x156c68a855c8f73 0x1f6e1d089e68f87 0x397452d8d2510d1))))))) (q (q (q (q (q (q (w 0x39bc2dc47e98912 0x1cd23ffce030d62 0x8543f4473588be 0x83c40d8d1103e2) (w 0xa62107c8df0faa 0x3dec2d642159b16 0x237c10687de8533 0x31aa106c783104e)) (q (w 0x94c335478388c6 0x14042ac8cd701e2 0x5e425b8bad08c6 0xf4e1e985ac8fd3) (w 0x3a8a406c1411d25 0xf7a411c85f055e 0x11ca1efc7c50e8a 0x30435c44738212))) (q (q (w 0x20ce6008dc88183 0x2282424cbbd1c41 0xc943e68d110536 0x210404680bd1a76) (w 0x2bb45d785b290b3 0x84c3f8880d0a4e 0x216455f81f10092 0xc943e6829b05f6)) (q (w 0x214404680bd1a76 0x2172024c3dd108a 0xd0442d86b70572 0x14393832904aa) (w 0xe041c2832701ce 0x1cf400f872d0f7a 0xf8c55f88bf0e76 0x20e4421829b05f6)))) (q (q (q (w 0x57212ac8550caa 0x28c45d7885d0c82 0x5764228851162e 0xe8411e859510b9) (w 0x19142828255026a 0x2f43e68325091e 0x20fc6c588411a76 0x12c2af84890036)) (q (w 0x7c4650874f0e9a 0x1d144e98322817b 0x212c22185450ee2 0x12440d184a90976) (w 0x157c24484ff133e 0x190442b8649064a 0x57212ac5b903e2 0xc9412a841f0036))) (q (q (w 0x57624486490c8a 0x210441f87a70091 0x12246c5801b036a 0x2ebc518864510aa) (w 0x21444228b170002 0x3e9c292815c8093 0x148c05e8dc882bb 0x21440ae80490812)) (q (w 0x39344204049908a 0x37243368d8b03e2 0x3bcc4098fa70d56 0x15f42c0885d0a46) (w 0x124000857f162e 0x38842af884510a2 0x2f6508830a8093 0x12470d415d83e2))))) (q (q (q (q (w 0xb2416686c684ab 0xc8e34a89088573 0x28c421b8c551ff1 0x37dc2c6826b1ab2) (w 0xae42bf82c9059a 0xb341648ff88683 0xf944d58b6a891f 0x411441688e510a6)) (q (w 0x2a042a145b38776 0x41147f388e510a6 0xc940fc81170776 0x119c323800f01b6) (w 0x15fc2c885950c7e 0x150c2d9901a8a87 0x15fc76585950abe 0x7e41718aea8a87))) (q (q (w 0x150c03d804515fa 0x10842dc81f107d6 0xb7462a8a31083e 0x37dc1a0848f09d6) (w 0xb34135826305de 0x16442c682c10592 0x57a022c2b90afe 0x3b8c40c42b9869e)) (q (w 0xb0676688c102d2 0x852171c6771681 0xa6c49543418d2e 0xfae34c8214869f) (w 0x129a247c39907c1 0x45c61544a78402 0x16c420e8b0a8a87 0xfb4135853316b2)))) (q (q (q (w 0xe441ac8cc916b6 0x10761e286c7058e 0x9ac20e8a3d01a5 0x2d6c1348f9307da) (w 0x13ec0a0846e81a7 0x9ac7d68afd0f5e 0xe442c684c307da 0xb1c1e28cc9072a)) (q (w 0x107606985950afe 0x3c1c29987af1f59 0x1a9c13580d30afe 0x107434386c30c92) (w 0x14a237c3c504d2 0x11bc30185330f5e 0x107434386c30d4e 0x15fc1e2826b04d2))) (q (q (w 0x119a20ec48901a6 0xfb431682a501b6 0x36e069857f078a 0x17c58580450a6d) (w 0xf141f6826b0026 0xb54353804488cf 0x119c0d089ef0112 0xa841c8839506b2)) (q (w 0x1a1c361864b1d7a 0x16541e283ed04d2 0x107406d80d30afe 0x3a0c26a82ea8113) (w 0xe441ac864b0556 0xe5466481a11992 0x194741864a85ab 0xb3416382d5072a)))))) (q (q (q (q (q (w 0x15fc06d841d0112 0x2261e280d30b2a 0x3eb206dce131461 0x1a9c02280db15be) (w 0x22473b863117d2 0x1161e2826b01a6 0x2c3c0d081311b49 0x37dc29885950afe)) (q (w 0x58c16380550d8e 0x114751885f1976 0x407a022cd8b078a 0xb1475140898a12) (w 0x2bcc00040d3859e 0x259c10c87ea81b7 0xb360048dca8343 0x1f22167c6550eb1))) (q (q (w 0x1f5460a820906de 0x5b470f87711716 0x362c3ea83b10ad6 0x174c1a685c085ab) (w 0xd52175cf5305c6 0x140220ec39f1406 0x1fe2233c4b10a42 0x11be3f788030422)) (q (w 0xf5226ac209104d 0x3e043ba8f5302d6 0x14865fa838489f7 0x5ee0a085d902f5) (w 0x2c5a29bc68f11d9 0x1dd4175458d818a 0x214c03d87e285d7 0x260a2c8c09d0126)))) (q (q (q (w 0x19144c086410de2 0x16ca2e9c9890b67 0x2c2c2af85b903e2 0xec44b689090afa) (w 0x1604416857f1312 0x45c0b081ae8b67 0xaf45d181d9127a 0x8e4115880710a6)) (q (w 0x1cec37c849f0fc6 0x26242dc81f101b2 0x24245858591105a 0x16042bf857b12da) (w 0x2c5c2be85b31252 0x31f206cc96d1212 0x260c2dc85ef03e2 0x20b458583b101b2))) (q (q (w 0x16042be8b171312 0x157c4b689090afe 0x61477d8b7e81b3 0x8e66c59034835f) (w 0x362c0f88c0d061d 0x15f60bb854a8af7 0x21042c8c13d02a1 0x16ce6c5816102ee)) (q (w 0x180e4c483b11059 0x3032029c48900a5 0x794461462d8456 0x1a1e391821483cb) (w 0x257c46480511311 0x1a64361c90712d6 0x1ebe10a8d2f127e 0x1a9c2dc81f10e45))))) (q (q (q (q (w 0x3fea391c2150cee 0x2425f87230c8a 0x14bc32088a29027 0x14be39188130816) (w 0x1c8e64689a71361 0x3eb2409c0091c89 0x14943a7452f8a5e 0x303431385909033)) (q (w 0x206400480070a5e 0x189e32488608a5f 0x192419287c11191 0x3a2c49f87e31502) (w 0x58432086270d32 0x164431682210c8a 0x14c10a8239181a 0x8c440345919032))) (q (q (w 0x1aec119811d1d16 0x1882118c6990402 0x1f8c1838f851502 0xa6c17e80d90462) (w 0x23244b68649064a 0x1a647108d2f127e 0x3411c8591042a 0x2064029852f0c8a)) (q (w 0xdbc83442318c82 0x8ce284874f042a 0x6a297c6411389 0x191468b45918912) (w 0x36fc353862186ae 0x1d3c0a184230172 0x22c2428bce8c4f 0x2345a3873f0392)))) (q (q (q (w 0x16b42af86211b7e 0x1cec3a186f90ef6 0xd8c35383e50222 0x19044308009000e) (w 0x9042848ce90846 0x8c46c5874f0a5a 0x2c2425b86271f8e 0x189c4e385910286)) (q (w 0x1a641dd8591042a 0x22e29782d70c82 0xeec4b6811f1915 0x1d3c0a1842313a2) (w 0x3eb404580a9001a 0x1dd432287ae823f 0x8cc3bd85ad0abe 0x274c34c87431dd6))) (q (q (w 0x8c40298d2f042a 0x47c1b683630c82 0x1044235873280a7 0xbbc7e44233800e) (w 0x234a120c3e507c2 0xe6422688c1203e 0x22243dc8fc7039e 0x1cb43bd85ad1532)) (q (w 0x1dd4120873b0e86 0x199c182847d064e 0x2c64580850e66 0x19143da82b30466) (w 0x14a435384b70222 0x2c24674801b0a12 0x47c029874f0286 0x12241b7836306da)))))))) (q (q (q (q (q (w 0x8c40068009000e 0x181a029c08b05ae 0x134c14d8c8d0f1a 0x6c5e788c312d2) (w 0x27dc229847d1512 0x191439989610886 0x50c58486410012 0x25743a78c8b0a52)) (q (w 0x1224324832500a6 0x792042c00d0462 0x2a244a485910c4e 0x14c4b182fd0012) (w 0x192419286410462 0x2140a18b090e9e 0x2c241dd84b70c8a 0x8c4029895f0286))) (q (q (w 0x257c6ae8649064a 0x1924192823100a6 0x15943b488ee80a7 0xd8c2d98b790abe) (w 0x22dc46e86450f6a 0x12241dd801b096e 0x239411888df11c6 0x12a43a785091b16)) (q (w 0x14c11c81431612 0x14c1b7857a80a7 0x2d6c1ea40538462 0x3d42ec40858d8a) (w 0xcd45a88f4701f2 0x47e0fb882a8117 0x21420f2c5271c15 0x7d208fc8e3023e)))) (q (q (q (w 0x8c6185830106d2 0x7dc3c042339b16 0x85c26b41f790d2 0xe6442f87a68473) (w 0xe641ca87a6860b 0x11ae8408bac86d3 0x2d7a23ec68f1069 0x2ef46e944859e5e)) (q (w 0x14be320800089af 0x102c28f84b10cad 0x16ce2b2895e8af7 0x1ce43d8805110d1) (w 0x181e517877d0e96 0xb563ee82d50f95 0x3972310d06912bd 0x8ac79b46278442))) (q (q (w 0x1aee1138a188c5b 0x3a8a3a5c49d12cd 0x190c4ca4769878e 0x28449887eb093e) (w 0x1ed4553879d016a 0x1e3611a88328143 0x1d52050c0a11331 0x24c425489570402)) (q (w 0x29ec42d87eb11a2 0x29c29880bb1c4a 0x23b404680a1016e 0x2864c789991b16) (w 0x3684061830d1cc9 0x2ee1a3897b05da 0xc1c0e881f10099 0xec5a280cb0d8e))))) (q (q (q (q (w 0x119c20a849f0fd6 0xb1c1628b0f0ca2 0x2ec56282b10586 0x19244988643132a) (w 0x50c6bf85a1064e 0x25ec48c800704fa 0x1d244ab404d9b16 0x362c61488ec8177)) (q (w 0x12a425b80ba8187 0x1342738cdb0ede 0x23b4498809d064a 0x2344c78d8b10b6) (w 0x3bf432089948177 0x362c47686491166 0xe143248aca83a3 0xca45e4873b0e5a))) (q (q (w 0x223c07180050e4e 0xdf46c588ed122e 0x1cec0e840058096 0x1e7400283830e5a) (w 0x2652002c01d0caa 0x3f4c32083850bd6 0x6d4002804d1166 0x75c04681170176)) (q (w 0x216c47680c303b2 0x1cbc4c7837d1b16 0x2ce43748bde800b 0x5dc41a8957096e) (w 0x399200ec16102ce 0x259c49889950f1a 0x246418c86490c86 0x23b41cf883512f6)))) (q (q (q (w 0x28402640bb9b16 0x7400286550176 0x16da002c85b0f6a 0x2a9200eca0d162e) (w 0x162c74e404d830a 0x194c3528be88143 0x184436340bb8c62 0x7460c0870c8187)) (q (w 0x2db4744836d1695 0x229a162cdfd0722 0x16042da42c78bf2 0x362c6c9817a8633) (w 0xca62bf855a82f7 0x362c0a1813b10d1 0x17ae3c687c888cf 0x318a2fcc52518c5))) (q (q (w 0x362c11e4611977a 0x74c0008581018e 0x1fe47c18ba28d4b 0x1f24321823b0fea) (w 0x45c0f887fd0d4a 0x16043f785f9166a 0x459a880d0002 0x184409187590b72)) (w 0x318c40885f9100a 0x15fc29741238c82 0x32642fc81230b62 0x247)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(1,36271648864107700828045351),(2,5030639291294800295576825382789152),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,16308985934),(14,8412728727937257570457),(16,1982578),(18,14362001441),(20,761196307687768200),(23,972895730300936330),(27,38884462676264130927638662805811617806),(28,557138306314228841378277933192),(30,65289410570967669760229511),(33,8993579105),(34,139103321940141),(36,1094498419341508638),(38,986406526565720217),(39,708167595791243854139286085654),(40,20771479611373918284407259527203119136),(41,16711803015),(42,8965959886971203567750),(43,1058448728715944075),(44,1026944423119003801),(45,1080969475833340078),(46,8855491120847081283680),(59,52591188072104872689000474),(61,123709554942097),(63,2312459644815663563120083462258719),(66,76473561092630749182853276),(67,34155069282436737415774239),(68,12987485177736650776608),(69,1094498968896454843),(80,1139531115805499549),(85,7018308004812538888719964559761467),(87,932325396946477102),(93,9335174030108017426605),(94,75263934170622935413522465),(96,37782916774041237999403034),(97,9335043406478376927403),(98,123708548259985),(100,136355549069409),(105,133603213549709),(108,75263934301259756441444399),(109,8966113033551817031834),(110,1008889889078911009),(117,544757696257681158551681302668),(118,1013412731167154326),(119,954879131560116373),(121,1094478076094636166),(125,990912328102273183),(127,63475689917244338323857497),(128,264948790484262719457119920175),(129,73449401725068867697614982),(130,703175635050066454381190127628),(131,12765709902292852555850),(133,64383048328715367900954771),(137,927821796849270862),(143,1031429878388588577),(145,1085491219684065304),(149,87421443252359),(165,118211325837459),(166,97868213043343),(167,1139547609620979900),(168,932332544376094855),(169,9335079445720152088721),(171,6493974574008781381772),(172,12765583798203610259485),(174,9187491964187235811361),(177,16308986003),(178,8377647825138995449960361045000223),(181,1139547611231699131),(183,9335038907827223019674),(188,1094495670428688586),(189,968376734893260864),(190,58034306050206611356115008),(201,986406526565703814),(207,837756402579759239),(208,9150593946049359388705),(209,995409330391179406),(210,986391134476689543),(214,1012731670813146649328397598752),(215,986376289995956359),(217,9335174029561348718773),(218,133606368010387),(219,133606837542990),(220,75264044954698759489994887),(223,6973661979718022447240),(226,981897976048525402),(232,788217906391654539),(234,9150593986187239162008),(239,6494033124652764766344),(242,123709487783969),(249,133606837543093),(250,864778000343892001),(251,58034195383254618657267743),(252,73148055835488382084071558),(261,123314123386405015691821122),(262,1008911880117420065),(263,8265073695707525283873),(266,14362820694),(271,2031845),(274,8929210537654111821963),(280,105563720744993),(281,10604478497),(283,557138004341023851702978617377),(284,48060520500441234064810012),(288,96722773211589328304087072),(290,166029410197518),(291,64986920942723869862838410),(292,1117015865776390177),(293,194621209362531),(294,873790146729820294),(295,873792345753075846),(296,873796743799586950),(297,124804368777350),(298,123709890478110),(299,4624921765511848427887129443590280),(301,14905419600110310195234),(302,873791246241448070),(303,873793445264703622),(304,873797843311214726),(311,1026919682631073959),(315,1324114368224616454),(319,7870367245624612272400289526726688),(320,5801323809674264364125649811922976),(323,11678310537),(327,133604018970759),(328,1139513521673158810),(330,11585361481450729627674),(332,871582330290318916059782643791),(335,737839769391406242160554893322),(339,601676641603635984366515249166),(341,131953946124400),(343,1053937981860438154),(344,1053944578930204810),(345,1053944579064422538),(346,73450324165839400142561414),(347,1414190210337841178),(348,7969808679346279465096),(350,86441406191734919298015257),(351,16644980950),(352,8043618172539943247899),(354,5132048865247070021340033988264106),(355,136129065463146919049809389030130734678022),(357,16644784218),(358,1094492920776671379),(359,9298280541962477576307),(361,120407261962387),(362,539789010548616072404778049552),(364,1059696320886729280101571313679),(366,14497112150),(369,1139547611231617193),(370,13087531094),(373,1139547611231650008),(377,50175955829996188703391770),(379,75264635255014367493210306),(383,1139544310817661106),(384,1008911880251736097),(385,1031447472856350753),(386,9298253473630300676157),(387,123709823328401),(389,864778000343957537),(391,1008911880251703329),(393,8892168412026620747834),(394,1008911879848984609),(396,1013430327178428573),(398,42041866003511566182711364912953180314),(399,107212048482320),(400,1094503367010082994),(401,1597555),(402,1425454),(404,1139534415481356442),(408,66499000698567076326113426),(413,134704335896755),(414,27506087995559712257204238),(415,61355900246275644908060686),(416,14362820723),(417,4564076983260720467581598351704078),(418,517249969341432039186687935647780430217282),(421,9335079445721561710752),(423,8634004010904221769771),(426,1441187618846138397),(431,1080982118203474032),(434,73148092607368894807629958),(435,157792602693664),(436,9297924710858509262909),(440,1135013220513423484),(441,1418702606461001760),(442,8855419042361449373723),(443,309520072249192106574746091552),(444,98967590600819),(447,72544183090809514660061227),(457,1117015863561740384),(465,7416311777693990502540),(469,86446239720617418101612566),(473,10551929459065653248025),(474,11142342363015744405542),(475,1022419930287661190),(476,199027308986435),(477,1982567),(484,1558361475654434842),(485,4929207434422893781021946627555522),(486,139103321718941),(487,1080977173152661568),(489,8276094665860160089353458796740640),(492,121510465020110),(495,209461327659056),(499,5111761502069281994993905250607162),(500,708166386865487349836331925536),(501,14362820711),(502,1139534414541709485),(508,626466576730762747728709083290),(512,626465367804920604102992543777),(515,19647258389713345988214801),(526,2398342465052081365018),(530,8634062628076712738963),(531,117661167575174),(532,9335174031211086225629),(533,1121498573340737594),(535,264943047090355745753244368913),(537,65289410557456870878118033),(540,194068164870176),(541,84122774093910),(543,1080969473349263407),(544,136904567431383),(546,1116978473857425467),(550,11585037196439035723823),(551,57491484122092335728539755907505143818),(552,1013429227600052344),(557,118207567044691),(562,8855301932278463569979),(563,118207634554944),(564,8634062630277010899082),(565,76171477315281166639186055),(567,8265006121922442043416),(569,56826413324833400894414988),(570,136353267196001),(571,9298023790048297885727),(572,95662813470735),(573,8855446047466539458593),(574,136349911769116),(576,9150593972440189042721),(577,1121519465403760673),(578,2535566147433517388750227817865242),(579,133605830647955),(581,76170591763467142023053466),(582,87421711704209),(583,175934544551968),(588,534855082268526168386226962446),(595,34155069282443883503108113),(598,12470512451469814947858),(607,981902380739747986),(608,1089988771796639890),(609,1089990970819895442),(610,1089990970954113170),(611,8966144560948835467411),(612,34458075608697675058839570),(615,8855301930079440609313),(616,86447087842960514755067935),(617,9298240005718076661856),(618,8264843959344669401113),(619,9187559533578634772624),(624,1135043461982658740),(626,16376553667),(627,235299850911776),(628,118210050703507),(630,747788326878469900157426458666),(632,29319845736439718850330655),(637,76473745663672971687362716),(646,5050884557558932928429125058838662),(647,37782879876059936313434141),(648,8855446079355061403737),(649,118210050769043),(652,27808651491857247890653213),(653,1080992018103337110),(656,37783211921946417352228890),(664,133603213303943),(665,1103514964244193426),(667,136352327688256),(669,9298280542513307295960),(673,5571209477223560241178),(676,9298167939323516395550),(678,23879015370789649801011222),(680,8265006121920630620221),(681,842260551895662620),(694,9298167922280885215325),(695,3894613878898029168628872134385695),(696,66497856833793073716871316),(697,15033376864),(698,9298239962829606887517),(700,95668250337427),(701,1121529912308179150),(702,12765556771658043711519),(707,123709487841433),(710,68917073748282959448973457),(711,8634058098081557733406),(712,16309149883),(715,9187568539678377894089),(716,1139547611231699154),(718,136901748482220),(719,8965991421517195616390),(720,133603213492374),(721,38884462676249622268006569637300264992),(725,5111746643766496111482519551737903),(727,48060594291948071934803992),(729,1008875042853593179),(734,8855491084563197567006),(735,76169411027718040785748122),(736,76473745663674068514472104),(737,9298262528113656627335),(738,1982691),(740,58035339139943329654644769),(741,1008893187613794337),(742,1013428124329853073),(745,623984345474546873549571088416),(748,133603213394070),(753,76170370379994962885828640),(757,564568667924460464589758464016),(758,1621361843598065703),(760,14564253847),(761,58035339135439730027274273),(762,986395533261389980),(763,138552827412583),(764,1013429227599626264),(765,9150670557825929183400),(767,2535585955985303143781221217329166),(768,8412701688745696755869),(769,1134992874849968189),(770,9335147007963584798933),(771,343044507442738779007729504566237886537760),(773,9150688575523980214422),(774,120410953334931),(776,1013430876867067928),(777,1135030259722100815),(783,1053963273782313099),(784,1008889886260535383),(785,1445724207648178236),(786,1094492919501676683),(787,123705729720467),(790,1013406134097363089),(793,968357492835819654),(794,47153494035810483368894497),(795,1135039063399416012),(796,1080994218401956012),(797,37782879876059936313393181),(798,1135039063399170237),(808,118210990121095),(811,972895731106562248),(812,1049457474863251662),(815,1089990971020664967),(817,14020088509750529499165),(823,708163969013839053447290413078),(824,66496823744058005491163275),(825,599233709255209296722970951818),(826,1288114715712815135),(828,9187573055373304324309),(829,968376734893449369),(830,968361891486474385),(831,1139544311555596466),(832,708167596529302768272017711126),(833,76171514204273411415015624),(834,76473598022154291630325941),(835,9298140915528608497696),(836,76171477315259721531342982),(837,1139513522210095258),(838,10588913037351588585514),(846,8966085996557735444614),(847,9335079424827686338699),(848,133605830803603),(849,118761685852295),(855,1013397337870090382),(856,1013423729169129617),(861,123705729695897),(862,626471110534501574781065986187),(865,5111721873477040855380016698351648),(869,14351864145614343323654),(870,1067481769178652810),(871,14499438098204019736582),(872,14647012050793696149510),(873,986375740105891990),(874,1139535512979595432),(875,15089733908562725388294),(876,15089887040847405711394),(877,1445717610041507888),(878,3514655),(879,3547451),(880,309519165923766794971811274812),(881,986391134678147211),(883,14462634676551925514246),(884,1139531116342124698),(885,3449113),(886,9335083945472898482290),(887,264946673646399610962581856273),(888,309519165923766780676683456544),(889,10588940040805330313248),(890,3514653),(891,1589839392301080608),(892,3383583),(896,136354475982944),(897,3547423),(898,788217356233130129),(899,1982551),(900,3187043),(901,3186983),(903,14647165200672710262850),(904,37783211944481459865616416),(905,138555109113959),(906,3350823),(907,9187505493131885396168),(908,3350827),(909,3793251322183626716508730083762190),(911,3481903),(913,37782289463144990367801366),(914,792357796324581012256233742368),(916,9298140884736309698590),(917,4427745561524495081490),(918,3383611),(919,2031858),(921,968387732895309959),(922,8412701699742826209419),(923,968380584123621514),(924,80273610948675),(927,5111711971772808855189187672096916),(930,3547457),(931,14942313105852063088706),(932,104576031409769848825667615),(933,1117015860943904785),(934,711649014735487006),(935,118761685901447),(936,80273610948710),(937,15052993570294320398402),(939,74961665925842512922214550),(941,9298212975317508284491),(942,3481935),(943,14508844018487257410486286),(944,282280555275775397087943393298),(947,626472924476817994562544238760),(948,1139544308938260637),(949,109962371203209),(951,3514715),(953,1139547611231568050),(954,1139547611231649965),(957,3514721),(958,1080944184179867760),(960,702641815480746012),(961,8966176086146227085451),(962,864777996719628321),(963,1873566168825421856),(964,123709756276893),(965,8265069173412978876431),(966,8412728725738234290321),(967,3416427),(968,118209446469678),(970,9298140911124588765262),(972,8855364983772758269967),(973,64987511238522682488291475),(974,1116972981198831736),(975,86446866482031630240448543),(977,75264044999738604926918859),(978,1139544862318485724),(979,1135009371148263485),(982,297140974714950986839901093940),(983,5111761502069503482040066704269344),(984,1053922586415644778),(985,7158183480143924772998),(986,1917155),(987,1859759),(988,87421711687815),(990,3416445),(991,136355885326525),(992,2170378777931900061016850704842769),(993,8929210537655118545042),(995,7932942212247137140871),(999,26296350451642499535708185),(1000,1094493471136538771),(1005,37782916774043986778521632),(1008,810742502202146832),(1012,73450914502215694894686402),(1017,684627416971264024),(1023,5111731788788256146312184233951377),(1033,1089973376150323335),(1034,8966104026902922125513),(1035,87971601784974),(1041,8966171565502290575532),(1042,7932942221043364503687),(1044,67705232969259177191153689),(1047,7158178969948368552070),(1053,932333094467453073),(1054,12765561280206010277917),(1060,1121520017038622750),(1071,133603280773259),(1072,1080959577744744497),(1074,837749804301860922),(1076,864771402066083904),(1077,16644915306),(1081,16644522042),(1084,981864992377716826),(1086,1008886590141939808),(1087,133605831188693),(1088,64080595611984007657504902),(1090,133605831123122),(1091,1418702609883955260),(1092,9298212975316300472413),(1098,1135006073687965820),(1102,309514329630174497402702397472),(1103,1360181098931675150),(1105,1121530463741739208),(1107,123314123386405014953541657),(1108,563003285641371677),(1109,856725237389638869256136818714),(1110,118211594543239),(1119,19647258394225192691089440),(1158,76473524235186243129000075),(1178,124808999395466),(1180,1292601816894627872),(1183,15705227370),(1186,1292595219824762912),(1197,1139547610023682263),(1215,58034269170230913495998497),(1231,1094495120471548102),(1232,864786795631353905),(1234,309519165923766794971609792538),(1235,2629919),(1236,968387730009702539),(1240,10551947470165694996502),(1241,963857191877664907),(1242,238048629882912),(1243,157784281055264),(1244,139104596893867),(1245,8264979067335235330075),(1246,8412692696941886718105),(1247,3383599),(1248,981886980193509403),(1249,70730204160229228344852615),(1250,131951059845217),(1251,1080950781651984414),(1252,1855545173246074912),(1254,1058466873409683663),(1255,34156139382775536758947882),(1257,1441214007527989280),(1258,8855419025868775497821),(1263,1753209),(1264,2031830),(1265,10551947470165694996494),(1269,68917073748282960992985282),(1270,8965991420966902775942),(1271,1013406134097330321),(1272,14630723674),(1273,136355213410382),(1274,118208171557006),(1276,37783396411922195417620512),(1278,1117027414004408500),(1279,109413085282471),(1280,14508844018487257410519054),(1283,37782510824073876090470431),(1284,5132029044302060292531397067882630),(1285,19647258394216945615552526),(1287,8929174493463057711238),(1288,136904298463385),(1289,1013428124329910414),(1290,968361891486449817),(1292,87971601793177),(1293,963850593868234838),(1294,3579082729848245288992),(1296,1094495670428213395),(1297,3383643),(1298,29319845736440270149992480),(1299,2842939),(1300,3416379),(1301,2580767),(1302,1925166),(1303,1134987379708313724),(1304,9335079445721964413122),(1305,1139531116141191322),(1306,139103322202272),(1307,4169256920475211399182),(1309,878304192523108507),(1310,14765744323),(1313,968370137823658123),(1314,9335079443522806939842),(1315,932333094467510411),(1316,932347937941610635),(1317,14315123807345938333762),(1318,16980418748),(1319,133605831172243),(1321,16309330098),(1323,29319845722916825407553568),(1325,7084265876919165763648),(1326,968356393055764614),(1327,788217356300238987),(1328,842269348257251467),(1329,14430003350),(1330,932341340804694166),(1331,1139547611231699122),(1332,19647258394225192422604814),(1333,986406526632845459),(1335,3416411),(1336,1139547611231748312),(1337,986402128519151755),(1339,1950127362490720288),(1341,1094495120403849351),(1344,837755299443515453),(1346,932332544577454225),(1347,2398292919958622093326),(1348,1089990971155439762),(1349,14508844000472858901004302),(1351,95668787273862),(1353,837756402579324955),(1354,1135043461848514747),(1355,3481969),(1356,1135030266030686301),(1358,94905289007684416478355482),(1359,1441187618040840209),(1360,2398292928205429145614),(1363,133605831139475),(1364,4612208486566060326944),(1365,972888033719558280),(1366,87971601793171),(1368,12550840474),(1369,5132053817007227000730447018033308),(1370,2398346977998832664602),(1371,23879015370781403396653070),(1372,2089335797133173826439968242941962),(1373,2170465435547780508135207559380998),(1374,11142315338119445266446),(1375,19647258394225192691040270),(1376,8265127720761850642528),(1377,74960485176575464903475342),(1381,9150422825756194070571),(1382,1715904447336824858),(1383,932333094467453063),(1384,8929210537655454359691),(1385,1080987066475610142),(1386,76472970792326687528386754),(1389,3481963),(1392,14698438810),(1394,8117553798961922564230),(1395,1080943079768596527),(1396,14020088508102268911676),(1398,1013428127551529110),(1399,15101239507),(1400,1139544861982433421),(1401,1094495120404332698),(1403,626468994619191868047584755868),(1404,7084252354570109820987),(1405,118211594215559),(1407,67705712670180088998838368),(1408,864770300876283968),(1410,8412728726839155589314),(1411,7084401006900703273116),(1413,9187505493132019597506),(1414,10066747431),(1415,136352328163480),(1416,7084387452663326171179),(1417,1080987068757311552),(1419,8412728729038447247554),(1421,97868213043334),(1422,74960559017586157566378118),(1423,136904298913952),(1426,9298280542513307254996),(1427,720663361889640587),(1428,133603213525146),(1430,1002758937318736161087940681743),(1432,1013397337668722827),(1434,1094495120471548054),(1435,1292583126337929242),(1439,8633918497494601515146),(1441,118211594494102),(1442,8154384215269987958920),(1444,9298140900131283918875),(1445,626472622208523650349258932396),(1446,120410617782426),(1447,10551929440923711389721),(1448,133605831098555),(1450,1292566082363932698),(1452,1121520016703504534),(1454,8634067138824709456076),(1455,1441220604597633053),(1456,5132066196407620016681475903127746),(1457,986391685037965471),(1458,13356005721448725102666),(1466,12765709902292852490266),(1467,1927576378602160157),(1468,29319845736440270149648410),(1469,128106930692230),(1470,134156727894203),(1471,986376289995956366),(1472,626472924476817990714052501698),(1473,1139547611030290645),(1474,1094503914617913483),(1475,27808651527886044909617183),(1477,16644177936),(1478,60754426100887966954143883),(1479,123615100291544634567647238),(1481,1441220604597805088),(1482,27808651491859996669722653),(1484,932332544376094859),(1485,117269494144196338226946082),(1486,37782916796576828725092377),(1489,10551893420373096783894),(1491,37781330205425513064038426),(1492,122407096840658888262115334),(1493,123617277192009961460531234),(1495,8412728729037172129949),(1496,4612172457219889520669),(1498,124805241299082),(1499,15101296673),(1501,75264635363107906382389448),(1502,136904298954967),(1503,106114483200145),(1505,13577312604388730609711),(1506,130307229155533),(1507,136905506963637),(1509,856720401243413320762238025787),(1511,1139547611231781084),(1512,94904624852840169098043423),(1514,1058469622188753101),(1515,136905506832565),(1517,601706869250690431258845610178),(1518,1058466873409683661),(1519,9298276039463033012434),(1522,986403780672577675),(1523,190769629986848),(1527,9003105606939157643476),(1529,1558330689396105298),(1531,87971601760395),(1532,119861331779735),(1533,87421308977238),(1534,596719441095838764395118460959),(1535,1116972981198831731),(1536,123708816728209),(1537,1053937981860438159),(1538,9298212957725321977899),(1541,981886983818403975),(1542,113810192195719),(1544,1121520016971981005),(1545,1878069771875614780),(1546,238048629981216),(1549,1139531114798727325),(1551,1026919682631098536),(1552,702645114417717281),(1553,133605831155925),(1555,8412701696994047139994),(1556,157784281153568),(1557,2398346963154150572054),(1558,277331515939597768003812868140),(1559,968361891486376071),(1562,9298140883638609731611),(1563,120960977616923),(1564,118761685434451),(1565,711652310518341665),(1566,968370137823649937),(1568,118211594018951),(1569,7383693401798483610300883088785451),(1570,702640711069343769),(1571,12765628834750780817487),(1572,972895731106177177),(1573,9335079443521531822237),(1574,13577348638134156230704),(1575,1094498968963580119),(1576,1441205211435073561),(1577,14020088509751939129436),(1578,8929206035155875692742),(1579,1558361475721682970),(1580,1094503916765667467),(1582,130306826453197),(1583,1139544311555875029),(1584,118761685827737),(1586,7564079388915934544008),(1588,37783211944482009621430304),(1590,1058466873409495179),(1591,76473745663672971553325268),(1592,8855121781696299016225),(1594,1135043461982617789),(1597,44131105699797613446176793),(1599,720663362091008139),(1600,8929206035155875651785),(1601,8412710713539151020189),(1603,1139544862318362829),(1604,1089973375546343570),(1605,9187505488733838868674),(1606,1441220604597854240),(1607,981904030141407378),(1608,11806479192865622065184),(1610,102815478497427),(1612,16241590296),(1613,15101263965),(1615,8855279415932480438384),(1616,133605160050835),(1618,1121529913046409394),(1619,1094503914685292717),(1623,1085497268139040913),(1624,1085495067303846033),(1625,626470506071704371203474423965),(1627,8892357563211104788625),(1628,1094477525466398854),(1629,133603280773274),(1630,1013412731167154318),(1631,1094478076094660755),(1632,7342524800849396482188),(1637,94905289007702009469853725),(1639,76472970792326687394119834),(1640,19647258443765338347929626),(1641,9298023808193931870364),(1643,873796744135131270),(1644,968389382431228047),(1645,968389382431228038),(1648,1094498968963571890),(1649,1094498968963571893),(1651,11806208973588706598929),(1652,968391031765778567),(1653,1135039063399309484),(1654,968376734960574611),(1655,48060409819999336426815512),(1656,986376289995858059),(1657,1914088672081821738),(1658,8929061896873693036678),(1660,309519165923789295375412863002),(1661,309512818472836928721450778650),(1662,128107534688406),(1663,1974499),(1664,15369650290),(1665,8744666513181148037259),(1667,8670987648569556943002),(1668,8929061896873693036687),(1669,1053944579064422543),(1671,96718677547955175890878481),(1672,1008911880251637793),(1677,968361341193633816),(1679,128107467563142),(1681,119311374540934),(1684,1080977172750008378),(1685,1135044007376027772),(1686,1080987069697228864),(1687,16107880560),(1688,711647911263723535),(1694,1008893185533534238),(1695,1080987069696950302),(1696,1058469622188712090),(1697,129207985119329),(1699,131948241231951),(1701,7600896314770914394139),(1702,8855274911783164182555),(1703,12987070831177165439005),(1705,9298086822845727629327),(1706,13825138766),(1709,118761685377159),(1711,131955757424719),(1712,7600923336362504347663),(1716,986391134678106271),(1717,788217906391597191),(1718,64986625781299094461030535),(1719,986376289995923603),(1721,837748702038319162),(1722,9297870667660967288857),(1724,927843785403801658),(1725,133055739748507),(1726,810742502202261534),(1727,118209446797447),(1728,1080950781651836958),(1729,864790096045736000),(1730,1008911879311859776),(1731,97868280176775),(1732,1135043461848514738),(1733,193),(1734,1008911879311581248),(1736,968389379277136014),(1737,7084391984856363483200),(1739,995415378779332754),(1744,96218677321870),(1745,8264857502583775559738),(1746,1013397337601654926),(1747,837748703112208442),(1748,76171219020335035855536300),(1749,113257281798241),(1751,537330963897019790231537418384),(1754,1080983771161567322),(1760,9187573047676051800214),(1762,927825095786635288),(1763,968361891486474387),(1764,8412728725738905682080),(1768,1080977173152276544),(1769,131956429406352),(1770,968370137823658119),(1771,968361340858089606),(1772,75264044968212307621019794),(1776,968361340858146959),(1777,1089994819513245842),(1778,5111761502069282085085689812615227),(1780,510083890325488161882828259462),(1781,1053921484756230223),(1783,1116971880478941263),(1784,23878683284360327426474001),(1785,1117024662808625249),(1787,1139547611231781052),(1788,2957607),(1789,927825093705531409),(1791,1139513522210095274),(1793,9298172442926029996188),(1796,6494042137350181625991),(1797,15101263905),(1800,123709555220625),(1804,10604142622),(1808,14362591262),(1812,76472122120488911333630093),(1814,87421308977176),(1815,675620217716523094),(1816,8302021236950171861131),(1818,68917073739262014017183889),(1820,968376734893326470),(1822,123709823377553),(1823,9298167906338033598497),(1824,9298276039463032750258),(1827,12482961466),(1828,14362820666),(1829,4564039872868341008046624271810618),(1831,12765561280206010277919),(1833,1134986279256858703),(1834,1135020365459718241),(1836,79171683098703),(1838,87971601817747),(1839,68009161628214154310049856),(1840,7084252339176946802713),(1841,113259362263142),(1842,1116971880479072335),(1843,27808651527885493341773846),(1845,123152886448207),(1848,13355924648408021327914),(1852,1139543211641249949),(1854,9003105611335123452051),(1855,1139540463198101692),(1856,68917073748281861346967709),(1859,124806650757288),(1860,1026923531391565992),(1861,14362574876),(1866,8264798946442771046479),(1867,1099011914909573335),(1868,1094495120471548039),(1869,1012654900665982928595003260938),(1872,1090000867967975594),(1873,133603280773290),(1875,76473708765672976156090523),(1877,8265069192107898028065),(1878,16711966892),(1879,1094495120404078731),(1881,87421711687819),(1882,292759816382890001),(1884,810742502202212376),(1885,981870487519322139),(1887,1139543211641364653),(1888,8929197027404918669462),(1890,80273610948723),(1892,14630674522),(1896,12483190842),(1899,8265123242997524987979),(1900,16912449657),(1902,16913465468),(1903,1008905284121591904),(1904,873792346625597578),(1907,225322920576877649162462814222),(1909,98967590600806),(1911,136354475171936),(1912,8966144560948835467414),(1913,1094502817254269129),(1914,139103322177693),(1915,12322780866295170981919),(1918,11806425149670160719904),(1922,16644964464),(1924,1080969475564880044),(1929,138555110088899),(1934,15033327712),(1935,27808651491857247890653210),(1936,102814404730927),(1937,1135039055814991951),(1945,932347937874485393),(1949,873801144060690566),(1952,14020088509750865256508),(1954,932341340804661275),(1955,8966135553199758000274),(1956,63145348290970494991996903881989120026),(1957,1445740694684819470),(1959,12765583798204147130397),(1960,11584825526706189361181),(1961,1139547611231649980),(1963,136355548913776),(1965,75264044999739702894657693),(1966,9187505493132153733280),(1967,9187505493130475733149),(1968,16107069552),(1969,9298239962829606625341),(1971,122406174417886809864421391),(1973,16644833376),(1975,1032515439619671655611281924127),(1976,86441553765684210439553055),(1977,87971601719431),(1978,968361891486384273),(1982,16980476085),(1984,139104530219189),(1986,9187505493130475708561),(1987,16913186940),(1988,1753241),(1989,9664389136),(1990,14631485530),(1991,1032515441575152628214060523546),(1994,15033172055),(1996,2398346963154150572046),(1997,12885614656),(1998,117660630597696),(2001,226503757791264),(2002,1292568831142920221),(2003,16644292638),(2005,878307482668359705),(2006,1982678),(2007,14362476560),(2011,846779545893945483),(2012,309508888504624925452580159505),(2014,96723363809133160428855328),(2016,309517351501898090115840081937),(2018,136349106462736),(2021,37782510941182860168790047),(2022,66196547657538609962229900),(2023,264946673867810079443064709137),(2024,80273610948695),(2025,9150639005139001606187),(2027,136355683876942),(2028,1139544312159625389),(2029,16644685902),(2030,37783396411922195417628704),(2034,1080977172749623354),(2039,8855491110951476633678),(2040,1080949678986092572),(2048,16644571200),(2050,117660630065216),(2051,136353804714048),(2057,1974318),(2058,10551803340134145040398),(2063,12987070831177367224352),(2065,16912449651),(2066,8855491099955487432747),(2067,7600896314764337471503),(2068,15704416362),(2069,10551974491763392094230),(2071,1134986279256989775),(2072,1080943082251624495),(2074,14362869824),(2077,8966104026349407748235),(2079,136355549724784),(2080,79172421337167),(2082,16242032718),(2083,1053965467771609194),(2102,1117024663345307727),(2103,8855139800492855271457),(2104,940910601039015841510602686524),(2105,264946977058585738679398121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc0d2828f1bc5 0x29842fc85010a0a 0x32841dd423b8282 0x8ee2fc88070476) (w 0x1412297c4231bf5 0x1fcc40383bb051e 0xeee68d85f90322 0x13ac6ad85131c5d)) (q (w 0x346c1dd81ef0d4b 0x1fca11dc5f90476 0x2cc6fd43bb9ab6 0x65459887c91c72) (w 0x48c405823b000e 0x288c64d883c8477 0x1fbc1848ce70e76 0x6043e484a91002))) (q (q (w 0x27d42e68501032e 0x8ec3fb87f90282 0x17e4091880b001e 0x27c0598dc48613) (w 0xc26091880b0612 0x346c11d85f91d81 0xeea11dc2d70612 0x29946e243bb8fa2)) (q (w 0xeec11d83250c5a 0x346c091880b0bf2 0xc2468d81ef0612 0xeee2fc807a8477) (w 0x140407c852f0fe5 0x346c091880b0a0a 0x1f2411d83090bf2 0x3bd43f7423b8776)))) (q (q (q (w 0xc263fc85f9073e 0x201418582010bd5 0x8ec3f887f90ff6 0x200408b8b348777) (w 0x393a297cf711746 0x203c2548bbd0abe 0x26c408b86910a02 0x1fdc11d87f11002)) (q (w 0x1be440385f90776 0x30dc0eb45eb9446 0x2cd440a8117162e 0x201437c85eb096e) (w 0x8ec3f885f90ff6 0x20422f5c3bb1932 0x1cec6488efd0612 0x1fdc3fc82fd0bd6))) (q (q (w 0xc26091880b0776 0xc242f5c6490649 0x16c462780008613 0x14bc19286470f6a) (w 0x1fc437c83090ffa 0x17e41dd87f70476 0x3234408452f9932 0xc2430880010afe)) (q (w 0x32641dd852f0e76 0x2022184c7f90fee 0x1cec5748efd145a 0x75c37d86f90f7a) (w 0x2cd42c081170616 0x1fe4091880b0bf2 0x48e2af823b0fe2 0x48c1ddc5910001))))) (q (q (q (q (w 0x48e64c88110612 0x14be18485810775 0x328419a86e30fe5 0x1ff42a683251d32) (w 0x105c20f81170886 0x267c59a8b1715e6 0x1fbc18581691002 0x8ec3f887fb100a)) (q (w 0x14bc2fc81610612 0x1fba091c1231932 0x1fe409183b10a5e 0x3262091cc991022) (w 0xc24091857f0776 0x2a5c62641238c22 0xf8c1ef87410d6a 0x8ee6c5812282d3))) (q (q (w 0x292a184c56519f5 0x16ba1d8c5610ac6 0x30ec0f88f731cba 0x37440183dd08de) (w 0xeee670802081bb 0x33a1eecf6f0041 0x15fc2ac43df808e 0x11be5aa901487c7)) (q (w 0x28f2297c66b0041 0x149432b45918afe 0x18461fe84030b5f 0x19ae0008ef3162d) (w 0xdea386c7730041 0xb340104727826a 0x47c0f88e34859b 0x1fe208fc30b03ea)))) (q (q (q (w 0x379445b475581ba 0x1f340fe87c88eb3 0x84c10087f08ee7 0x29c438347738ee6) (w 0x2322383c93d13c2 0x26242458cf9033a 0x260c383895f105a 0x260432483250c82)) (q (w 0x10246918d1f0c8a 0x117c2488007084e 0x174a245c9290146 0x23942af857f0c06) (w 0x31470885b10616 0x109c691848b0d62 0x12443248325000e 0x31649480a308be))) (q (q (w 0x122e422809d11e5 0x8225bc4b70041 0x199c010432d865a 0x199633280208c07) (w 0x82333c6690041 0x1954261466993da 0x19de33b80208987 0x82258c4b10041)) (q (w 0x195426044b5896a 0x131632a84c48983 0x8225ec4bd0041 0x198401044bb8976) (w 0xcd619a80208cc3 0x8219cc3390041 0x2bcc0104337866e 0x171632a85c48e0f)))))) (q (q (q (q (q (w 0x2c923e4c65513f9 0x2d4401047cb8caa 0x1f465ef80208f9b 0x823f7cb850041) (w 0x168401047f5979e 0x1fde5eb80208b43 0x3152302c6050041 0x317c01048018caa)) (q (w 0x202643f80209007 0x82406c8850041 0x2e04010480f933e 0x20665f78020902b) (w 0x82419cca10041 0x1954640483d994a 0x216e611802090b3 0x822cbc6550b2d))) (q (q (w 0x195467a486d9442 0x21c6671802090df 0x8243ac6551911 0x1954684416b82d6) (w 0x14ee32a853a90ff 0x35ea442cdc10041 0x32fc010488b8caa 0x223e6c48020911b)) (q (w 0x82448ca670041 0x39040104897952a 0x228674c80209133 0x82452ce970041) (w 0x2df401048af921a 0x22ce75180209163 0x8245acdf70041 0x3c4c010467f8cfe)))) (q (q (q (w 0x170e32a85c2919f 0x3a9a471c6551695 0x3abc01048eb8caa 0x240e653802091ef) (w 0x82486cef10041 0x195475049139cfa 0x247e7a98020922b 0x82493cf810041)) (q (w 0x3d1c010492f978e 0xafe32a82be926f 0x1cba4a1c6551f59 0x1954305472f8caa) (w 0x255632a90448c17 0x824b2c6551fad 0x40ec01043cb8796 0x89632a822492eb))) (q (q (w 0x824bbccb90041 0x19e401046a18d42 0x25ee55380208cf3 0x824c2ca4f0041) (w 0x2f6c01042ff85fe 0x264e32a8a0e931b 0x7e232fc6550cbd 0x1a2401041f98caa)) (q (w 0x1af635e80208d13 0xd92263c4c70041 0x189401043658caa 0x266632a8ad08c4b) (w 0x82243c4870041 0x40c01040018002 0x5e60bc80208207 0x8242fc85f0041))))) (q (q (q (q (w 0x3f64010459f8b3e 0x1a7634e80209337 0x82341c6550d05 0x1954339499f9652) (w 0x268e63780208ce7 0x822ccc5990041 0x29c401044e589ca 0x10a621480209357)) (q (w 0x824d6ccbb0041 0x6c01041f383e6 0x6de0db80208037 0x824d7cf8f0041) (w 0x195418e405580aa 0x17662ec8020863b 0x2a22079c0f30041 0xc8401049cb8caa))) (q (q (w 0x58e0b180208643 0x8215ac2b50041 0x294c01045318a62 0x14ce32a853293a3) (w 0x1f0a147c28f0041 0x12401047c38caa 0x1dd63ba80208093 0x822e0c5c10041)) (q (w 0x36c01047e98fd2 0x1d9e3b3802081b7 0x82411c8230041 0x1e0c01042e385c6) (w 0x6d60da80208f07 0x82069c0d30041 0xc1401042a7854e 0x1da63b48020860b)))) (q (q (q (w 0x204a002c0050041 0xbac01048138caa 0x275e62c802085d7 0x824eccb350041) (w 0x13ec010446b88d6 0x15ee2bd802089f7 0x82045c08b0041 0x195416249db94f6)) (q (w 0x863358020858b 0x2332183c58d060d 0x2f44473446588ca 0x163646e8841116e) (w 0x7a4056817f0419 0xb1232ac1f103da 0x1141c5838f149a 0x4fc6ea85a11afe))) (q (q (w 0xb1613e86470c86 0x146c6d786ab06f5 0xd1c1c785c31b42 0x20946ea85a11afe) (w 0x284c116827d0c86 0x2dc09f81ed0456 0x2bbc261422d858a 0x13dc21e8034858b)) (q (w 0x374a01ac7570a7e 0x8b611686490c86 0x35fc1a3838f1585 0x8b411487051baa) (w 0x8a605b813f03da 0xe3c176830d06f1 0x16846bf836d06c6 0x375413e822d0452))))))) (q (q (q (q (q (q (w 0x22aa114c0b7027e 0x6546eb422d8952 0x452335c2290322 0x55427181bd06a6) (w 0x223425d850101fa 0x3f609c8ced0672 0xccc64a82e7072d 0x8a46eb813903de)) (q (w 0x4563358a430cd6 0x5b42b583a91e91 0xc44186801082ab 0x8a60c08a5e837b) (w 0x1b1c362862f0d09 0x18ec40d42e784da 0x322188c8e711b2 0x85c06e433986de))) (q (q (w 0x2bfa06ecd831dbe 0x10240ea4353985e 0xea6110878883ab 0xf5a271c0f70ccd) (w 0x160400043d78592 0x18ee29285b10ad7 0x23b2335c5270b75 0x8243fd41a18342)) (q (w 0x32ba342c8d7103e 0x312c73c47898bde 0x2096318826b0f12 0x223641a816d12ad) (w 0x23fa131c2630bf5 0x17ee006801312fe 0x95a4eec6970049 0xc5c0ef4257802e)))) (q (q (q (w 0x2796322800083bf 0x371c7598c2f10d1 0x330421e84fe93cf 0x85c26a443d819a) (w 0x135473088de89ab 0x5f452d44d58eaa 0x21a404f8b0082fb 0x10020beca5b02fa)) (q (w 0xbf436d43e387c6 0x1a9c3e444019dfa 0x18d631a88688db7 0x6443e821910d1) (w 0x1e9c57c88ee8f93 0x2206759888093d3 0x87c34c84411275 0x9ac133826d1dd6))) (q (q (w 0x27b62938c488883 0x22c44b6c69512d9 0x20124fbc5d70ba2 0x1cb41b7873b18a2) (w 0x2744193844d043e 0x360c1d0844112ba 0x231c135826d04ce 0x18fc4b78eeb0d2a)) (q (w 0x22544fb8643064a 0x2016135826d04ce 0x162c40c86410dd9 0x25b43608a4d07aa) (w 0x175c2e8826d06fa 0x20142ea841304d6 0x20144fb88c6900b 0x14c4d48dd6900b))))) (q (q (q (q (w 0xa6c5c3821f10a2 0x206437689e512de 0xf540dd858b129a 0x1b04526855f0732) (w 0x175c2e8826d064a 0x231c2ea841304d6 0x340425489d1066e 0x162c37688188377)) (q (w 0x19243608a4d07aa 0x9ac2eb85d104da 0x6ee0dd85d50826 0x1f8210fc1431025) (w 0x86418180dd187a 0x9ac13682671b06 0x6ea06ec44112ba 0x350c4ae41bb92da))) (q (q (w 0x175640289730882 0x1b065748a770f89 0x22944a6856501ba 0x174477586991276) (w 0x25cc220895d0bae 0x6ec44a83a1100a 0x9ac13682671b06 0x25b42ea896f118e)) (q (w 0x39747b9888081bb 0x864181882b0fc2 0xc9402881f10422 0x22542ea896f01ba) (w 0x104420688c70376 0x241448085c70826 0x9ac13682671b06 0x20144b9844112ba)))) (q (q (q (w 0x28f206ecd8b13ee 0xc620ddca3b0b02 0x25fc43e4219846a 0x9ae68880a304cf) (w 0x122400d89990989 0x3e9c12a8bbc84db 0x386425843039c42 0xd6444843199c42)) (q (w 0xc94028885d081b 0x213c06487b50c92 0x1d3c6c588411086 0x104642a864110ae) (w 0x103606487b50819 0x130c4cf8411107d 0x117c230806f00da 0x362c181830f109a))) (q (q (w 0x1d3c3a68319026a 0xc6671080f509f2 0xc0e320830315a5 0xc0c208c0a30921) (w 0x1d3c27e874d0632 0xc0e07a8e2109f2 0xd7c51782fd1921 0x1e7443286410b82)) (q (w 0x1a54348873b0036 0x1d440fe81db0df2 0x21a439b82610fe6 0x23405180af04ba) (w 0xff408b84890922 0x13e43a78d8b01ea 0x76a057c0dd026a 0x239a18cc08d128a)))))) (q (q (q (q (q (w 0x22dc3fc87d50dde 0x1dcc18c441391ba 0x45c4d086450826 0x6c19281351b16) (w 0x31c454343198912 0x4d408b831911d2 0x362c192843f011a 0x1d3c09a82b50c82)) (q (w 0xc0c057864909f2 0x191414d90288633 0x2392220c6951192 0x13166c58695150e) (w 0x7c42e3c5b91a21 0xc9421f8319098a 0x362c08b86410c92 0x23418180af09f2))) (q (q (w 0x21a475a8018815f 0x2bc24843199b16 0x131634a801a815f 0x104e6c588e50826) (w 0x13c2e8c177166d 0x1f8c26287dd0fa6 0x117c20987731d6a 0x1904192843f0632)) (q (w 0x12a424486490c8a 0x26c2027c4431b16 0x45c02743198ba2 0x13e43a7830301ea) (w 0x21e2027c0af026a 0xad437c88651362 0x274c34a873b0036 0x1924320832506be)))) (q (q (q (w 0x21a43f9875103fa 0x362c07a81170912 0x4d427c874f0606 0x17430d8888856b) (w 0x73c1cc8aa90d6a 0x2d241ba8f850b36 0x1be43de81d70756 0x19b4120873b0e7a)) (q (w 0x224430180ef0c6e 0x17606e83fd0962 0x17442c85331145 0x19041b1836d0022) (w 0x17606e87b5072e 0x11c7be8859111d 0x3c24067828d06f6 0x22da146cb0f0c72))) (q (q (w 0x12a402e88dd0632 0xc3a02ec3971b16 0xeae0f883198b72 0x19043da828d00ba) (w 0x110c3a78d8b0c92 0x118422f84550146 0x3d408b806d00c6 0xd6409a84f90606)) (q (w 0x1bc05782b5009e 0x10ea027c0af056a 0x17607a81311fa2 0x1740a2805313c1) (w 0x72202ec04f01ea 0x26ca031c06300da 0x13e02e804f1f12 0x3d40188f890289))))) (q (q (q (q (w 0x19c2018c04f09fa 0x1e9c45b404f845e 0x18c180405d93d2 0x1a642e9406383e2) (w 0x8547cd806d864a 0x15fc00d864900ba 0x157c26d8d970982 0x16e42d881f10442)) (q (w 0x5046c580f50912 0x1e8c58e40af8062 0x72606e8d8b08be 0x31142af86f11129) (w 0x1ec43be8a3506d2 0x38b412f825d04c2 0x7846858a5b0ab6 0x124435881e30166))) (q (q (w 0x17c432083250392 0x6c32283a90c92 0x2bc64784d90982 0x362c07a83fd0912) (w 0x2be0188141027a 0x3d410a826d17f5 0x23920e4c0310282 0x228a0f0c6990f5e)) (q (w 0x2fe425f840b09ba 0x10340f041e381ea 0x65c3e181eb03e2 0x2bc06481e308be) (w 0xc940e4813d1b16 0x3d40a0826d0166 0x3e5432480310c8a 0x3d47e881c9015e)))) (q (q (q (w 0x19040e48031027a 0x3d62618000815f 0x3d20e4c0dd0f19 0x10520f0c40f0b12) (w 0x374518422f81ba 0xa3606e89bc84db 0x2c1215ac0dd1489 0x3745dd430381ba)) (q (w 0x103606e8b0a86d3 0x4200ac0dd0029 0x374005401181ba 0x104e06e8c8a8017) (w 0x205220ac0dd16c1 0x374641443b81ba 0x12c606e8c4a88c3 0x333a25fc0dd15a9))) (q (q (w 0x3746ec44c181ba 0x136606e8e88898b 0x243226dc0dd115d 0x3747ad44dd81ba) (w 0x14ce06e8f5e89fb 0xf2a2cdc0dd183d 0x37461343cb81ba 0x174e06e869e8ba3)) (q (w 0xfe2263c0dd098d 0x37465b43f981ba 0x175e06e8b168bab 0x2eba2f8c0dd1d01) (w 0x374300463781ba 0x16606e80588c03 0x54a338c0dd1b91 0x374137415381ba)))))))) (q (q (q (q (q (q (q (w 0xc7606e831c84df 0x1c5a286c0dd0a19 0x3740dc469f81ba 0x170606e85c08373) (w 0x32ca35ac0dd0ecd 0x3743ff46ed81ba 0x1c5e06e87348ddf 0x3d7200ec0dd0039)) (q (w 0x3741a5473581ba 0xc1e06e83068697 0x1af2010c0dd0041 0x3740de46bd81ba) (w 0x95e06e8256837b 0x131206ec0dd13d5 0x348a22ac45f08aa 0xfcc2be44c589ee))) (q (q (w 0xfcc08344f787ea 0x3d14421410787ea 0xfd41f984f70a96 0x81429988fc8afb) (w 0x23541f788430462 0x126c47e476783e2 0x1e8e0008bbc8f1b 0x207414d839f19a1)) (q (w 0x6740c682311172 0x362c46a8161032e 0xd645ac47a79216 0x23d425b83bb0f8b) (w 0x1ed434889170d32 0x241a3f0c647120e 0x8c42a647ff8d22 0x5042c088f11086)))) (q (q (q (w 0x2d643f4898d022e 0x12dc33c85251822 0x1ffc48b869911ea 0xfbc1f983f10c9a) (w 0x241c3f0889b1b16 0x19e431f890e8cf3 0x1a443e289168cf3 0x1ed448384b70776)) (q (w 0x1a6447a46798cf2 0x105233cc9070cf2 0x1a6448344158b06 0x19e43c6458391ea) (w 0x191447847c5921e 0x1e9a402c7c50fc3 0x1c1c324889b05fa 0x6d4456873908be))) (q (q (w 0x12dc3e288f1100a 0x362c46a890f0b06 0x226a3e2c6410f4f 0x2adc04e88058c86) (w 0x1e9c1f983f102c2 0x362c46a8843040a 0x2012409c67911fa 0x204c26e81170a9a)) (q (w 0xfcc1f88843040a 0x19e447e8d8b11aa 0x1f163e288f10f4e 0x2d72402c691122d) (w 0x33c31f82b51c52 0x90c45485d51236 0xd740f6834702b6 0xcc013802d103a))))) (q (q (q (q (w 0x6142848423086a 0x276428381930332 0x12dc3e2814109ba 0x23f46c588d507de) (w 0x1762211c7a70cf2 0x108c2c144358332 0xbac64384128847 0x190400046798cee)) (q (w 0xfbc34889170cf2 0xfbe2c189070846 0x8140db8c8d1171 0x23541f983f11dee) (w 0x1d743b887451b16 0x108c47c81070eda 0x189441e802e820f 0xcd42d08977051e))) (q (q (w 0x242c47881011172 0x50431f864119fe 0x190c44d81071086 0x15942c183f507ee) (w 0x1ffc48b842311f2 0x40647e83ef1236 0x16e43b881f114ed 0x14942d8855f0a8a)) (q (w 0x362c46a83f507e6 0x4042c1842311f2 0x22e440283ef1236 0x2ef444c4107920e) (w 0x1ed424481f30002 0x41c19a863f0036 0x108c2c1810107de 0x108c24487a28203)))) (q (q (q (w 0x6c080890f0f1a 0xe640b089ac820f 0x41c3da808a836f 0x22a447e41078846) (w 0x246c40e85090a4a 0x266c48183c30a0a 0x2a3c019826f06b6 0x362c083864711aa)) (q (w 0xd6e1b1836d0b06 0x50442187670a99 0x160c1ad835d022e 0x6c08386471136) (w 0xcd46c583f307e2 0xd6e3ff8916820f 0x1d9c19e4107820e 0xfcc04680b31086))) (q (q (w 0x108c47c8d8b07ea 0xfbe47881071172 0x13dc0b089f51085 0xfbc3c9876f0a96) (w 0x6d414d87390c12 0xfdc1f987e11216 0x23e408388b907ea 0x23c402985830846)) (q (w 0x1dbc5bb881c87df 0x7b42be822903e2 0x22e46c588d50282 0x23c421188f9020e) (w 0x22d448d43f18b06 0x242c1dc8b650c32 0x40448783f707e6 0x2b6c27383990c8a)))))) (q (q (q (q (q (w 0x1d9c27b876d0ede 0x362c46a83f11086 0x108c47c81071172 0x41e1f7889b11e2) (w 0x41a1dcc6470369 0x226c1dc8739016a 0x160c478805307de 0x1e8c47a410786b6)) (q (w 0x241c3488699122e 0x1224211849b11fa 0x406080890f020e 0x3d42083c695120d) (w 0x41c080435b873e 0x41e00085b08203 0x7621dcc69511c9 0x3a6a1f7c09702ea))) (q (q (w 0x39c21f8c1010232 0x1d7456d8ef70bba 0x40021f9c4490eda 0xc445ba88df0c76) (w 0x40021fac84102ee 0xa6c1fa88ef0b32 0x17f445584a90f6a 0x40d442081770a82)) (q (w 0x2394244884107e6 0xfce224829b0772 0x12241fac2d70c95 0x3acc43443f78bfa) (w 0x433c44238f72 0x400434c821509ef 0x1504244837d11ae 0xfde1fb83b911ca)))) (q (q (q (w 0x52c31d84231b19 0x12248008699042a 0x108a2bec8e505ae 0x15f41884423891a) (w 0x12241be83f711de 0xfcc14d83b90bfa 0xfce20281c88623 0x27821fbc36d0015)) (q (w 0x225c13d85a1126a 0x150a2bec3f70016 0x13ac3f98e2f03fa 0x21a4344893706de) (w 0x61c0b083b70e9a 0x362c0c1818b031e 0xefc1e1857d066a 0x62c45987690732))) (q (q (w 0xc361868e08876f 0x19c22a1c9b703b1 0x18f430b457d83e2 0x118c31f8d07072a) (w 0xf642ac4583855a 0x12bc11743d9895e 0x185e05281ee8c13 0x12ec283841f0599)) (q (w 0x18f622e87068c77 0x19f2085c4b30215 0x137c3ab464b843a 0x2d540eb44df8a02) (w 0x1f540fd88408ce3 0x1fea33cc7730ff2 0x17ea33ec8451f56 0x40c2a84689802e))))) (q (q (q (q (w 0x40e1cc88ff12d2 0x268a338c1770ce1 0x2efc1b8473990b6 0x242468de886e3) (w 0x1d9e09b817f001e 0x7ec4b481c90fd9 0x247442e8d7503fe 0x1fa45ea830283f7)) (q (w 0x3acc5174769896e 0x2de23b9c48d0f72 0x2cb40eb478d8aca 0xfda3c9c10103b6) (w 0x188449e47a786c6 0xeec4c28a1a8c43 0x25ec12846698cd2 0x1a5433482150776))) (q (q (w 0x13646ff46698d32 0x1e344cb47c58016 0x12dc4cd896312a6 0x58428485250952) (w 0x1764282850707ee 0x3d84147814306c6 0x66c0ce877c87ef 0x1f8616b8b1a8f1b)) (q (w 0xc9407b80f10012 0x260c34a89850f6e 0x18ec22e84be81e3 0x34bc7b084c688bb) (w 0x144414c40f181e2 0x28ac1ad429992c6 0x8846e9463ba056 0x2419c421d843a)))) (q (q (q (w 0x287219cc6bb12c6 0x20c44ea821101fe 0x26546c5846511d2 0x258c4f6903e81ff) (w 0x327c0bf836f01fe 0x24078833901f2 0x41bc2d640ff824a 0x224280412593aa)) (q (w 0x19140da40898ef6 0xce60f88dc682ff 0x1fa66978f6102fd 0x1ffe4b185110249) (w 0x34ba10ec7e90439 0xdea10ec21d1b8e 0x3d3a33fc8910cfe 0x258c3ff812508b6))) (q (q (w 0x20ca22dc83112a6 0x149478247e99ec2 0x1dec22d87e9100b 0xdf423284e70ede) (w 0x20c46c588e90412 0x3fc10e81371016 0x1eca10ecd2f01e2 0x3c00b80090732)) (q (w 0x116e10e88cd0322 0x126438c844b053d 0x4942498509114e 0x1d0c4df877b05c2) (w 0x24b422d83e10e76 0xbc424680ad13aa 0x5ec1388aa1087e 0x7c40468d8b09d2))))))) (q (q (q (q (q (q (w 0x45467681ef064a 0x254c4b880090272 0x64407f880b01e2 0x4044b1821d119a) (w 0x4dc34b85d881ff 0x250410e88cd0322 0x1a9207fc0ff024b 0x3f40f78f570a4a)) (q (w 0x3c0928139022a 0x3fc10e88cd0322 0xe842cf88cc81fb 0x23a400b80090732) (w 0x17c42db40ff9b16 0x39c210ec5b9024b 0xfc214fc4491886 0x20ca178c1d707de))) (q (q (w 0x3d847828d2f0a4a 0x265c07f8f628897 0x3c1207fcd8b11d2 0x1cac1c1445b86de) (w 0x2de43bf84cd0dbe 0x3fc2b2901f0e22 0x58c466870d132e 0x3c44a980d70d36)) (q (w 0x362c4748205066e 0x112c4b180fd10ae 0x35e41985090976 0xbfc4cb80ff1fb9) (w 0x4ec06b89950eae 0xcdc07889530976 0x215c6c588e9040a 0x116c225896301fa)))) (q (q (q (w 0x1dd4756889081af 0x407c2af8997207e 0xecc37c87770b5a 0x202c06b89410a22) (w 0xcdc474820508b6 0x215c07889531b16 0x35e225896301fa 0x1b4207fc1011575)) (q (w 0x40436b43b38202 0x13a6080870e899b 0x292a2cfc1010e8d 0x4043a946d18202) (w 0x1b2e08086ca8daf 0xd12367c1010d9d 0x4043d643458202 0x1c3e0808ba88dbf))) (q (q (w 0x2ae2388c101171d 0x40461647198202 0x14608080508e8f 0x229a3a9c1011ecd) (w 0x4040b247758202 0x82e080820a82cb 0xec21e9c10107a5 0x40416343b18202)) (q (w 0x275450e88e88203 0xb1e1cc83c7077a 0x41dec4890035 0xb1c48f85411a5e) (w 0x215a163c541132e 0x1a744bb87ef0cea 0x1ed428983f704a6 0x151c0db8f4087ef))))) (q (q (q (q (w 0x1f3445884a90cda 0x1dfc38183f70aca 0x1de43de87771446 0xaac69782c7203e) (w 0xb1e1db899e836f 0x50c07983671745 0x9ec4ff4367822e 0xd9c1ae85051636)) (q (w 0xcd4474832503fa 0x215c4968d8b0556 0xf847a585d8876f 0x50c1ae436786ce) (w 0xfde25b8afb066a 0x3c43be88f7133d 0xeda1fbc3f70f1a 0xfdc08343b78d3a))) (q (q (w 0x215a083c3bd100a 0x11ec26782050cf6 0x202a23dc96311d2 0x12ec1de83b708b6) (w 0xede282828f0a02 0xedc28481b71e09 0x11ec4b183f712a6 0xd9a083cd8b020e)) (q (w 0x215c3cc839903fa 0x50407983251016 0x24b41558143026a 0x362c4748107077a) (w 0x6de1be8214820f 0xb021b3c3510db5 0x74c11942c183a6 0xede2e485f28467)))) (q (q (q (w 0x108a07ac0f51b2d 0x362c27d43bd9b16 0xd961b2885e87ef 0x2c72211c1151ad9) (w 0x178c0db445b9b16 0xc762c8831c836f 0x65c53980af0ab9 0x1f044c0447b88be)) (q (w 0x19148188a810fc6 0x2324472882d018a 0x6340b08d8b0912 0x85434c8649064a) (w 0x12dc244801b018b 0x101c7c544cf8c82 0x3a2c7238167073e 0x8c47cd8e21042a))) (q (q (w 0x150619284fb842a 0x6c22f87071f39 0x2e322e4cd8b0912 0x16042e5830f04d6) (w 0x1c0f882310e2e 0x1ebc192426b801e 0x190438386450c92 0x362c23d85c904d6)) (q (w 0x6c22f855b0b16 0x2d42a045cb8912 0x2d6244801b1b16 0x26e46818af100e1) (w 0x2c6c19d832d1566 0x362c00386450c92 0x157401884890036 0xc6320847b08be)))))) (q (q (q (q (q (w 0x169401880a30169 0x12d438384090b96 0x11ec22f855b0aba 0x301437890468063) (w 0x28c4308abf204a 0x117c2ad855f011a 0x109c2484071864a 0x192402e864500e2)) (q (w 0x1c01884db0e2e 0x190438384890036 0x117c2ad85c904d6 0x1b2018cd8b08f6) (w 0x1c1c10a855f0c92 0x11ec13584890036 0x17242c083051b16 0x117c2ad80310afe))) (q (q (w 0x4c4c680c48063 0x102c20484890036 0x3daa036c0310c82 0x16942cc80718192) (w 0x191432087b500da 0xcc400384090816 0xc4267800f031a 0x1b623d84890036)) (q (w 0x233446986f11195 0x1adc39240a3916e 0xe0c396873b0f76 0x14bc33683270146) (w 0x1ed432083250cca 0x8c40b086450c92 0x11ec00783310abe 0x117c03684bf00ba)))) (q (q (q (w 0x6c6c58013099e 0xc6018818d0912 0x23244c482fd174d 0x58434a8f610882) (w 0x192419286410062 0x8c46c580310772 0x21ba036cd8b032e 0x1c2ae80b5815e)) (q (w 0x316018845f001e 0x312036c64900da 0x1b60368649031a 0xc946c286f12045) (w 0x9ae68890291ec2 0xe54151859d0e5d 0x9ae6c5826b0732 0x107c262868300e1))) (q (q (w 0x2c6c2af826b0822 0x175a038c0af000e 0x1904038426b95da 0x9ac2e2858308f6) (w 0x117c2ad8be5015e 0xc40368999033a 0x1cba036c6490026 0x2bc1fc85050826)) (q (w 0x6745f28a3302de 0xc422f80131332 0x316062807180da 0x5be15a841f0345) (w 0x1c0b780b50aa9 0xc422f800f0026 0x314032807100da 0x192403880310682))))) (q (q (q (q (w 0x1b625b85588063 0x2042038c03b18c9 0x2d60f881fb0b0e 0x38fc102837111dd) (w 0x80c3f681ff1022 0x2d642e80b512d2 0x74c0db86950001 0x265c1b48612818b)) (q (w 0x2624348899d0c86 0x22140dc86610812 0x2624348899d0af6 0x24cc48e8d7f0f6a) (w 0x5be32381430c92 0x68e3ad8b49156d 0x226444a82a50f69 0xb1c1b7836106d6))) (q (q (w 0x74c0fe82311022 0x7ee6c588ef066a 0x1fb417d809314d1 0xc941438271019e) (w 0x4f449986470b42 0x64451780530a62 0x362c477833500ae 0x11e400d41ff933e)) (q (w 0x7fc42e81d90c8e 0x5841f0873b0df2 0x240c4cf83990592 0x34c6c588ef054a) (w 0x7640298d5283ff 0x1cec08b86f91636 0xcd476e83e11856 0x5841928d8b11de)))) (q (q (q (w 0xcd413483c30b7e 0x34aa101c3991b16 0x80e1018edd069a 0x217c48e87371f0d) (w 0x3b741b1836d112a 0x27400d42698406 0x9a42d082710e36 0xc9410188b30526)) (q (w 0x80e6c588ef066a 0x336c4ac875b0791 0x16844a3827d0642 0x1cec08b811d1446) (w 0xe640b083e11856 0xa840ff8391133e 0xdbc1b688951022 0xcd42448edd06c6))) (q (q (w 0x6c1018d8b11de 0x22c35385048407 0x28bc3da828f1162 0x21742ec81950322) (w 0xd8c44a81ff0406 0x16fa0ffcedd06da 0x3cc51783c3032a 0xcd46c58137027a)) (q (w 0x9a421a81fe84d3 0x3b741b1836d112a 0x25a20ffc20310ba 0x16fc4088cbd042e) (w 0x2ac47708067025a 0xcd448e83970bb2 0x7ec42e8d8b11de 0x36944b4406783fe))))))))) (q (q (q (q (q (q (q (q (w 0x844298813d1022 0x64441b8a2f0412 0x21740338183032a 0x362c47781ff03f6) (w 0x6540c0805c80cf 0x26240a085f683f7 0x40ba0ffc0b103da 0x77424d896913de)) (q (w 0x190c0ff8933132e 0x89c00e41ff8c92 0x6dc5de899c803b 0x21744c480c50d22) (w 0x80403388d3018b 0x80e6c588ef10ba 0xc9417d808f0a85 0x23bc10082030c92))) (q (q (w 0x21740338b491b16 0x11dc0e485f68403 0x234c6c5891d018a 0x1904033885d1312) (w 0x1f02062c2010fda 0x234c41b805d186a 0x1c4a100c8ef05f6 0x247410082210a66)) (q (w 0x146422489328403 0x157c41b805d0dde 0x1fb471e822b0ee6 0xc9460280c50402) (w 0x262431f89910c86 0x256403388d31b16 0x4dc0bf82cc818b 0x80e3d389e08403)))) (q (q (q (w 0x89e1d382b70d71 0x9a64d582e30a35 0x23ba135cb1111cd 0x1202102c85d040a) (w 0x1a5c50d42a38d1e 0x1d4434a8054856f 0x24642d78e9485c7 0x1df434c8691042a)) (q (w 0x100c32486430226 0xb8c3a8824f07fa 0x17ec08b875e860b 0x24642d7874d0916) (w 0x1a4410a82e51c5e 0x1d441fe84030d32 0x362c43482fd1b16 0xacc31f86450efa))) (q (q (w 0xa4c1718305064a 0x16bc48c42b3849e 0x100c34c86911436 0x2b82171c75107fa) (w 0x162c2fa41bb8376 0x5c1594305947a 0xb9a123c2471afe 0xec2159c3d10962)) (q (w 0xaec35c42e78946 0x2e4c5d5825b1416 0x1bec3de86f90e76 0x5dc45b42bb83b6) (w 0x1b3c373433191ba 0x4cc01d82b886e3 0xf2667f88988763 0xd1e1a883470ccd))))) (q (q (q (q (w 0x21f21a9cdc706a5 0xdf46768da3164e 0x42db437d985e 0x14742f880ea87f3) (w 0x13ac22882dc81d7 0x4cc01e42dd880a 0x11642e8403d8a56 0x12dc62e828c8807)) (q (w 0x12ec271440593b2 0xe62938038884f 0x15cc21ac6911cb1 0x3aac6ad852d0342) (w 0x6866c580a50172 0x4fc0f480230072 0x149c0d0403983e2 0x4fc0f880390572))) (q (q (w 0x272c28340238046 0x8c0f640398a0a 0x7b2011c13f03e2 0xfe418a41a183e2) (w 0x362c0f88c2f159e 0x7a215cc023027e 0x4fc28185b51116 0x1104292872e8883)) (q (w 0x7c4052802d062a 0x206a052c0231b16 0x110661087d5040e 0x4fc0f880a503d9) (w 0x11460f88c2e814b 0x1f4215cc0a50571 0x149428e845f8f6a 0x276425b80dd0ed2)))) (q (q (q (w 0x114418a834b0572 0x7c409f8023014a 0x19e2011c00d1b16 0x34293830307e6) (w 0x8c6c582311142 0x3444038828c814b 0x7c40bc80a5061e 0x2284011800d1b16)) (q (w 0x14ac187407193b6 0x228403885f108c2 0x8c0068d8b0462 0xc04328846080e3) (w 0x8c0068d8b061e 0x29406e85b8814b 0x2965db800d03e2 0xc3c038852d0545))) (q (q (w 0x1c66c58023014a 0x73414482c90015 0x1084555413f81aa 0x20c040822f0016) (w 0x356c06642a3801a 0x57c08782a30573 0x4cc01d80710762 0x29418783011a22)) (q (w 0x1c60118d8b03e2 0x171c0f8803b0571 0xc640118d8b03e2 0x2960118d8b03e2) (w 0xae60118d8b0755 0x16ec31b81c30079 0x43c151403d801a 0x344401d83b102be)))))) (q (q (q (q (q (w 0x29415c8133007a 0xf60118d8b03e2 0x7c401e85b90601 0x257a01ec0231b16) (w 0xd8400540a58f0a 0xec06a81df0636 0x34146808303e2 0xf42938d110602)) (q (w 0x4fa005cd8b0046 0x2400385310352 0x33405380d500b6 0x3444180808303e2) (w 0x310432f81e10016 0x33405480710012 0xa3404181f10076 0x362c6888301001a))) (q (q (w 0x2e011803d0a4e 0xc2c01dc1c90cf1 0x362c005830f007b 0x155a005c023001a) (w 0x55a011c4b90312 0x13c0e6810d07ae 0x8c1338075031a 0xc04187800b03e2)) (q (w 0x8e3568d8b1a22 0x63406d86950149 0xc0400582670062 0x10ca027c0231b16) (w 0x4a40848461051a 0x8c2c4804f002e 0x362c6888301061e 0x6241f180b48047)))) (q (q (q (w 0x13e6c583010972 0x156a038c20512d1 0x99c0c680710b16 0xc040058023009e) (w 0xe8c11740239b16 0x1a422c810f014f 0x99c2c5807500c6 0x2c0f8804f00e2)) (q (w 0x362c6888301061e 0x29a027c02307f6 0x1d403484591f9a 0x3444180830f03e2) (w 0x95a031c3fb1b16 0x1062c484610082 0x1040e583490e7d 0x99c08484b90f36))) (q (q (w 0xc3c00581f100c6 0xfec6c58d110602 0x62413340418d5a 0x8c0278041031a) (w 0x8e0058d8b0602 0x1d340fe866b0245 0x2c6c581f110d2 0x7c433540418b02)) (q (w 0x4c01d80230b02 0xee0118d8b0082 0xc2c0fa8013060d 0x7dc3a640419b16) (w 0x2c6c5803b0082 0x362c08f403b8046 0x149c33c4041802e 0x1042c081c90b6a))))) (q (q (q (q (w 0x7c4011803b002e 0x308443440239b16 0xc0c06e8e3d1c62 0x1a14535800b1c16) (w 0x7c40f4812f0752 0xee00581931b16 0x12dc0f8888b0b6d 0x346c0f4403b8076)) (q (w 0x29ac00587810412 0x33c4610404183e2 0x1060f88041142a 0x8ec1038cf10fa9) (w 0x10440d8869142a 0x7c4535800b1b16 0x1b4a01dc03b0752 0x21a410b87551a36))) (q (q (w 0x29ac0058d8b10fa 0x106011803b03e2 0x1340f88cf10629 0x8c01d8d8b0082) (w 0x27c31a887c8083 0x1354106812f03ce 0x29ac0058d8b0082 0x106011803b03e2)) (q (w 0x65c0c286351581 0x8c535803b0082 0x8e0058d8b03e2 0x1a3c29b82111069) (w 0x69c07c8c490a5a 0xb346c584d50046 0x1354097820d015a 0xee0118d8b034e)))) (q (q (q (w 0x7b2020c31111cd 0x135409781f10076 0x4bc0d0403b9b16 0x14b477782cc809b) (w 0xec02680ad1892 0x83401181a701f2 0x7a46c584d5025e 0x362c26a812f03e2)) (q (w 0xec04f81ec8077 0x7c426a820d025e 0xa2c023403b9b16 0x8ba023c0cd01a2) (w 0xea026ca631686 0xce43e4404f8c96 0x7c463f8d8b0016 0x13c6c58315025e))) (q (q (w 0x84c677403b8076 0x235c3eb8a6313da 0x362c27583fd0026 0x110411d404f8016) (w 0x60403e80ea80c7 0x31ec43440718a4e 0x16ec29385f900e2 0x362c0f885931b8e)) (q (w 0x11042fc40718016 0x18a03ecd8b0a4e 0x1f42dc40639b16 0x1c42be407d83e2) (w 0x1c601d804f00fa 0x11f203ec1f107f1 0x2edc2f885370412 0x2ffc2928d8b002e))))))) (q (q (q (q (q (q (w 0x2c705852500fa 0x11a03ec1e50476 0x7c4291830308fe 0x1ac42dc83fb0016) (w 0x7940f8807d015a 0x8e038803b0046 0x148c1818079008d 0x4c00585870b72)) (q (w 0x1c401181f1013e 0xbb419240238076 0x107c05784fe8077 0x161c688407195da) (w 0x1f66c581f10cf2 0x362c0118e0b0491 0x29c2938248814f 0xc2a053c0231b16))) (q (q (w 0x29c187867d0392 0x1f60118d8b00fa 0x120a01ec67d0079 0x8c6c581f1163e) (w 0xefc0e3402380fa 0x107c117407d821a 0x99c0c58fb6814f 0x7c404083c308e6)) (q (w 0xc0418780230016 0x42040cd8b1a22 0xc040c5807d06d6 0x7c40118d8b061e) (w 0xfc01440118102 0x99c0c3807d002a 0x8c00581f10022 0x362c6888301061e)))) (q (q (q (w 0xcbc08540118102 0x10cc01f822f002a 0x95c0c381290212 0x1d40418267051a) (w 0x344434480810022 0x362c0f8830f0602 0x794008c0230016 0x460088d8b007a)) (q (w 0x3ae200ac17d11d1 0x97412f82131426 0x13c00c80bf04c2 0x446768869022a) (w 0x2c6c581f10046 0x8dc5ff856a8033 0x640f28e3d163e 0x33b40058d8b10d2))) (q (q (w 0x66011801103e2 0x7a4097821d00c5 0x6400981951662 0x660f880230022) (w 0x3b47998c7b1a35 0x33b400c8a4910d2 0x362c0f880230022 0x79411b40298016)) (q (w 0x6452488690052 0x44676800b1b16 0x7a200cc1f10046 0x834097837d076e) (w 0x2c6c581f109aa 0x2e00c80230022 0xc541a9821713cd 0x64005867b0eaa))))) (q (q (q (q (w 0x7c46c580230022 0x4631587f48017 0xc9200cc43d008d 0x6742e940238542) (w 0xf637b901e8053 0x25a201fc9bb1291 0x1df2023c03f174e 0x1a64052404f81e2)) (q (w 0x23747b888d880c7 0xb841bf82de80eb 0x20620b8ab680fb 0x3f12052c2350799) (w 0x2a634789650e96 0xf4a05ac77507a5 0x27455e40cd8202 0x1822068c931131e))) (q (q (w 0x3560c685590806 0xaea06dc20b07a5 0x142c2d4820b0b3e 0x3e9480a40eb89de) (w 0x3c604e849b1062 0x187c12882530775 0x3e625b858b10da 0x2342084c305119d)) (q (w 0x159c5ca40d181a2 0x43605287e28217 0x1864087c62307c1 0x18dc2f88070823f) (w 0x4a63a780428247 0x21cc097c1770595 0x162c03689e08267 0x59c0b0899d106a)))) (q (q (q (w 0x26243748a92827f 0x5844ef8691096e 0x74c0998873027e 0x50c02141338e5e) (w 0x39c20abc4dd027f 0x21ac7e980d10bbe 0x1bfc3c7871f0c7e 0x261c4988f710df6)) (q (w 0x190c320832512ae 0x7242228efc81a3 0x127c37c87eb0e76 0x24c44ca89191ee2) (w 0xc94323800482bf 0x74c6f9896702be 0x1ccc36686c682bf 0x3f3c66887eb0732))) (q (q (w 0xbf4322898f1fa6 0x19245bc83250abe 0x22b43a784a90a12 0x26544ab80c9000e) (w 0x255c322815e82fb 0x8d441a418781a2 0x33441a587eb073e 0x61c4c78fd31f9e)) (q (w 0x259c324832505fa 0x255c48c815f02fa 0x26744f080d1132a 0x34643981330e5e) (w 0x3f6c435807f129d 0x190c192863f0d22 0x201c0a987e282bf 0x19040af417d92be)))))) (q (q (q (q (q (w 0x274c782415f8e5e 0x61e37c873b145a 0x3f6c0c4c09d1459 0x5220c3c18703b2) (w 0x5f408b850901be 0x1bac28384ff0ec2 0x105c216849b092a 0x2adc37e84a90996)) (q (w 0x13ac0ec9073067a 0x112424f890912d6 0x20b40e48e6a8293 0x12a4297832706b6) (w 0x1bec5148a6f0e92 0x41425641939212 0x1bd43b780730e92 0x139c23686e5052e))) (q (q (w 0xc0c3b183b3083a 0xbc408c882d088a 0x257c0be80a50b62 0x26c0c981d70936) (w 0x127c3f18149012e 0x21ac4418909129e 0x13ac3488f051fb6 0x57c0c387b50002)) (q (w 0x1cbc099887301a2 0xa6c679407393c2 0x92c2a5886b0eda 0x1ccc38484430c8a) (w 0x158c4e284a30da2 0x12a41928b790ac2 0x4a445686490a12 0x25ac78289df0086)))) (q (q (q (w 0x8d422240978d22 0xa6c1a587e319a2 0xbf4322886b1f9e 0x25c4af8649064a) (w 0x1a447828909129e 0x3440af872f13be 0x1ce039813310e6 0x25e25684cd0ec5)) (q (w 0x1ce06880731db1 0x1ed443582950775 0x76437d8a290c7e 0xc944f08fdb013a) (w 0x9441dd40d18c86 0x261401884b7115a 0x34632080d0820b 0x3f4c17e809d1401))) (q (q (w 0x4a60e98005064a 0x50c22180810a0d 0x20b42c580f902f2 0x76437d8a2906b6) (w 0x1ed41dd8327096e 0x50c20287568103 0x162c07c810d0d8e 0xd6c1c1882d0732)) (q (w 0xeec1938803096e 0x300473540f98f6a 0x137466d804d033e 0x1cc436e81d7022e) (w 0x20404887e301f2 0x1ed440181290d22 0x74c0848fdb030e 0x278425b80d11e0a))))) (q (q (q (q (w 0x94c49a845c8103 0xc445681050f6a 0x4244f084b70102 0x187c128408183a6) (w 0x20476e40918a5e 0x1cc099872f10e6 0x105c19f817880e7 0x67c5a1850708c2)) (q (w 0x74c0218157027e 0x30a43cf4081896e 0x23444ab80730742 0x5dc4f840d193e6) (w 0x3f742b940f990e6 0x1bcc0ec410d8742 0x18fc516809d1e0a 0x34407c88730742))) (q (q (w 0x19147ed40d180e6 0x190449840d181a2 0xbf449c8f051ee2 0x145658325174e) (w 0x1643581d312ae 0x2ec43f181c91059 0x190c782861b094e 0xe84224807f064a)) (q (w 0x1fe348894f1212 0x186c0b482fd0bd5 0x1fc7ed86411e0a 0x14348894f021a) (w 0x21cc09783a110d6 0x278439780d100e6 0x1614231845e800b 0x15aa03fc8350f3a)))) (q (q (q (w 0x1a44549895f0246 0x1b40a1807f02ae 0x12dc26384dd0e0e 0x59c4f081610212) (w 0x74c002872f0d5a 0x30aa03fc07310e6 0x110c03b40d18742 0x105c3da81790c8e)) (q (w 0x141c235819f08c2 0x45c26e8cdb1686 0x424356848901a2 0x31a203bc4b703a6) (w 0x109c2af85090cda 0x1e7431e89cd13b2 0x41445687b5126a 0x42403b89310062))) (q (q (w 0x1de25b83a103a6 0x19b43b4855f0d6d 0xc9c1dd86670f6a 0x12dc51487bd0706) (w 0x259c07cc78701a3 0xe840e9810900ee 0x1ed40c4808080ef 0x10c456846b1fb6)) (q (w 0x20625b81d30212 0x1a4404080f912bd 0xe840e981090d5a 0x21cc03f89e100ee) (w 0x1600280730e5e 0xf2a039cfa503b1 0x206a03bc4b71686 0x5840b385590b02)))))))) (q (q (q (q (q (q (w 0x16002900080ff 0x14040c00b13c1 0x3e600589dc800b 0x426499809d0345) (w 0xa7a086c09d2025 0x29bc3c787490cb6 0x4a437d84d08253 0x2ff42b084e90f2e)) (q (w 0x193434a902912d6 0x3b444aa8493092e 0x2552094c6ad0c7e 0x408c1d085ff021a) (w 0x1ce2086c1291da2 0x157c17587a50f6a 0x13dc10a8e4709e2 0x10aa094c67709ca))) (q (q (w 0x1b2c13f412f86da 0x178420d873b1516 0x4ce340854d0df2 0x33642838027037d) (w 0x20c25481cf19b6 0x14b42098a250222 0x45c16684990a12 0x5840ba81710266)) (q (w 0xc94813803720e6 0x232c18984490c86 0x12743e9863f06c6 0x232443188c51176) (w 0x44698565117a 0x74c09486870af6 0x3dc42ee868c806f 0x190c1928c050212)))) (q (q (q (w 0x18fc4c489331322 0x30e472741098252 0x407c3b781170a12 0x1bec3bc82d91362) (w 0x191c15383dd064a 0x4a62b283a102ee 0x190c192809d054d 0x12a408b80888267)) (q (w 0xe145c386710e62 0x24ac32183250536 0x15941d081770266 0x4247e582150252) (w 0xde002810d006e 0x13dc7c640899d92 0x4ec166410991f6 0xdc438880cc821b))) (q (q (w 0x2af4071817304ea 0x1be44df868103b2 0x124c6468a070e76 0x27414d8c150efe) (w 0x253c2758643064a 0xe84490894b10ee 0x2544460810912b2 0xdc00280890c7e)) (q (w 0xdc04481090d0e 0x3d8201bc00503a6 0xdc4aa80898936 0x4420982ea819b) (w 0x126c48889970023 0x1cf2084c09d054e 0x24cc1d08c9107ba 0x24b447982fd0022))))) (q (q (q (q (w 0x432383250212 0x4a67e58f228213 0x42410a8d5f1aa9 0x33401b80051fca) (w 0x4ce1b686b48213 0x126c0e98be70155 0x4cc79183a10aca 0x47f287b506c6)) (q (w 0x1e541d086c08157 0x4cc495892d1266 0x1ed41b180010156 0x1ce417540ab9fca) (w 0x4fc0948932827f 0x8547e584f10abe 0x4243da8fe50156 0x36d40668037000a))) (q (q (w 0xa045164037806e 0x400889691272 0x74c34a8699042a 0x257c47f88c3000a) (w 0xa02055c0371246 0x25a432183251272 0x23fc46181d309ee 0x257c00283eb1246)) (q (w 0x1d240728096819b 0x278c1f7876f0136 0x15a4391893909ce 0x4cc4b483a1134a) (w 0x248c00084eb10f6 0x258c1f583631292 0x1ed44b08f1d019a 0x230c4af803f0156)))) (q (q (q (w 0x1fd201bc005006e 0x2a4c039403f8c52 0x1a54039c1d3105a 0x53c37640978b16) (w 0x3baa04dc3991502 0x2ae159882506da 0x2ac4168a9308dd 0x74c04d8df10fc6)) (q (w 0x40a414d8695013a 0x26e32183250c7e 0x32bc5408df10fc5 0xd8c77586311cf2) (w 0xa6c04d85ef06da 0x18fc19286952052 0x27476880970c86 0x25e0028643064a))) (q (q (w 0x26e257851f0cad 0x33a055c529059d 0x50c43f8875050e 0x20c23080d50ea2) (w 0x2afc3f182ef045e 0xa6c1d080731be2 0x183434a90291312 0x274055809b0c7e)) (q (w 0x3b440028643064a 0x262204bc037012e 0x250a066c96b01b6 0x162c0394097812e) (w 0x255404b808880e7 0x25e24d89108113 0x1662044c3230111 0x190c7f240d58f6e)))))) (q (q (q (q (q (w 0x4263218d4681b7 0x1ed4094c3590775 0x3fc20a4c4dd0c8e 0x19a408b818d0c76) (w 0xeec19384b719b6 0x1a9c450414f8f6a 0x1ed4452814f02af 0x190c08481490c8e)) (q (w 0xdc04480db000a 0x584443838281b7 0x19942ac83270cda 0x36c6af41098a5e) (w 0x25e32180970c86 0x195a06dc35909b9 0x142430c812f0f12 0x242097c5ad0d66))) (q (q (w 0x1ddc097855f02ae 0x76437d86f90f7a 0x19b446980db02c2 0x1ed445285990a5e) (w 0x233424e87d30c7e 0xfac25b810d0936 0xbda048c09d1192 0x4be25b86770876)) (q (w 0x14342a68417101d 0x2d3422181170286 0x12dc0e9855d09ba 0xe1c1d08c04829f) (w 0x1ed429783270706 0x55e25b812f0c7e 0x105c0bc84431ded 0x57e0dc85070b12)))) (q (q (q (w 0x3c40c6804f06be 0x1bfc514875d02ae 0x53c0b081d90df6 0x12dc086857b0936) (w 0x4ca078c091013a 0x1b143da83f707a2 0x1ce33b863f00e6 0x2afc63482f501d5)) (q (w 0x2604332829b0cda 0x25ac2af863f19fe 0x55e1d086991106 0x58455b84f31855) (w 0x55c2aa85590886 0xe8404e84970926 0x106409084f482af 0x1d943bf80cd0e22))) (q (q (w 0x2afc17a80eb182a 0x25ac31f89810536 0x27424b84931106 0x12a47cc83a10d32) (w 0x1cc7c383a102ae 0x27434c849b1a5e 0x1ce07882150122 0x157c14d83a10a41)) (q (w 0x1ec4517866d02c2 0xc1424d804f0c7e 0x22ec2728ae1147a 0x1cc0068013002e) (w 0x140e98097064a 0xeea039c0370112 0x24aa048c0db19fe 0x28a41c2829b0c7e))))) (q (q (q (w 0xc8204bc8bd0df6 0x5e406784570baa 0x67c01385890106 0x23466d8507009a) (w 0x25c0eb81d9022e 0x2440b084070fb2 0x4bc19289330742 0x22f447981d30c86)) (q (w 0x20e25b87f70af6 0x41c2048c6590d55 0x44c37d87830f7a 0x45c0a1855f03b6) (w 0x5846a584dd00da 0x24cc1d08f9903a6 0x1e0c495406d917a 0x50c192811300a2))) (q (w 0x5846a584dd0292 0x24cc08688bd124a 0x1ada04bc8f3025e 0x19b4193855f159a) (w 0x3fbc452852f0212 0x4bc49984b70f6a 0xcd91e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,36271648864107700828045351),(2,136352328269855),(5,1761313),(8,76473745627640875797987442),(10,8855301933930013384768),(12,532377691401886016692835942534),(13,12550291534),(14,1013430325702025369),(16,70428231022799047699742834),(17,102815948431406),(18,14362001441),(20,1139531114798710923),(23,972895730300936330),(24,14698537099),(26,41210611666414574669019477041283711111),(27,554663031657942712200563261471),(28,8043748798918967836787),(29,792727004046802990),(30,37782510941183410327478304),(31,9335174030111171903602),(32,70729244407051112283594799),(33,8993579105),(34,139103321940141),(35,343041848662213785122819237991125008777247),(36,1013431422797365278),(38,968390482211733654),(39,1080984316354281584),(40,2535581007247792759326507889188896),(41,16711803015),(42,6899852479377263607922),(43,1058448728715944075),(44,123708078530713),(45,1080969475833340078),(46,1135012671697158205),(49,1008911880251170849),(51,138551015473266),(54,23021327175508625240250770186331514982609746911246),(56,1013428677844263113),(57,4543769840549461718827661992919071),(58,5801308950768269715189291750260767),(59,581899828622124343561051881586),(61,123709554942097),(62,747788327911460495553596801038),(63,557139214115542261926719643675),(64,2031649),(65,338961284889007809883343284954452025671711),(66,76473561092630749182853276),(67,34155069282436737415774239),(68,4543769840549461799902350890237983),(69,1017933376915988594),(72,9187577545778121031886),(75,22747061455238482713596793322707584002799106785307),(77,9187464955237546705096),(80,1139531115805499549),(81,41875550224943700084874300167228350496),(82,139103321694353),(83,7933054828629255053506),(84,1117015866715799667),(85,9298280541962410467443),(87,14161666199),(90,8276094665860160089348510792810521),(93,9335174030108017426605),(94,75263934170622935413522465),(96,37782916774041237999403034),(97,9335043406478376927403),(98,9298244504369499177074),(100,136355549069409),(102,338961119039754387064769475275841142743066),(104,69290573364732285628656891101526319130),(105,102815948185714),(106,1139547609016688754),(107,1080944732324888602),(108,75263934301259756441444399),(110,8302030249098034733250),(118,1013412731167154326),(119,954879131560116373),(121,846779544417386610),(122,8154442781860782784658),(124,942113),(125,990912328102273183),(126,131952066846832),(127,264949393471234821048244518918),(128,16617317561419300461217300369379508230),(129,5111721875293160009187239610023997),(130,8338914727846504579186),(131,1080982120619196528),(133,29319808766378283138105373),(134,118211325616242),(135,4612208495362153349152),(138,118210050777247),(143,8744319704667785756704),(145,8302030246898340216989),(146,8302012232498958041245),(148,1017933926738616434),(149,87421443252359),(151,76473745555580532377010290),(153,9335174021863827734642),(159,76473745587108479353143410),(165,118211325837459),(166,97868213043343),(167,338957629430837753750924737302173998907423),(168,932332544376094855),(169,1139534413803233425),(170,940939013525403961419945697309),(172,12765583798203610259485),(174,9187491964187235811361),(175,249951219058138285716297196480323525315809629518028831),(177,12550561906),(178,1022662088029581465168818470943),(181,1139547610090528882),(183,9298127383285826814066),(189,968376734893260864),(190,9334926255706278658064),(191,118211392725106),(210,986391134476689543),(214,1012731670813146649328397598752),(215,986376289995956359),(217,9335174029561348718773),(218,128657290059890),(219,9298140915526728638496),(221,1013430325769355422),(222,810745251450986635),(226,981897976048525402),(228,1013428126678753425),(232,788217906391654539),(234,1117015867454496920),(241,9187559532479056076951),(249,132503701987442),(252,65894390196772981538078835),(253,9298023791699646570557),(255,9297947230505981272188),(256,118208171499634),(257,14362706055),(262,1008911880117420065),(263,8265073695707525283873),(266,14362820694),(268,1013430327178403985),(271,968376186211197043),(274,8080637777418975797363),(275,114859537981668596111482906),(276,788217356501565579),(278,856725237389661394958237040666),(279,116561924391106),(280,105563720744993),(281,10469253151),(284,48060520500441234064810012),(288,96722773211589328304087072),(290,166029410197518),(291,7932901688647523549322),(294,873790146729820294),(295,873792345753075846),(296,873796743799586950),(297,124804368777350),(298,123709890478110),(301,14905419600110310195234),(302,873791246241448070),(303,873793445264703622),(305,9150670557825929183405),(308,76473745650156674911223922),(309,8633941019883402027051),(310,1139534415615557826),(311,98967590600871),(315,1324114368224616454),(327,109413957427314),(328,1139513521673158810),(332,7140002459411986941418864359735375),(341,131953946124400),(343,1053937981860438154),(344,1053944578930204810),(346,1139532216458084546),(347,963850593868234867),(350,86441406191734919298015257),(351,16644751475),(352,981886983817388059),(354,1013429777086955635),(355,102815746990194),(359,9298280541962477576307),(361,120407261962387),(362,539789010548616072404778049552),(364,1059696320886729280101571313679),(366,123709488128120),(369,8301962681904719282310),(370,13087531094),(371,14315182362938596630619),(373,1139547609688113266),(377,50175955829996188703391770),(383,1139528917520367730),(385,1013429227600052418),(386,1139531115335729310),(387,1013430325701976209),(388,309514329630111447007919161370),(390,6457139642003507781767),(391,1008911880251703329),(392,58032387354604975325405231),(393,8892168412026620747834),(394,1008911879848984609),(398,626472621581239766906922287219),(399,107212048482320),(400,1053962723757801586),(401,1597555),(402,1425454),(404,1139534415481356442),(406,12148170866),(408,8043645209524696244251),(410,12550824050),(411,12013690994),(413,134704335896755),(416,14362820723),(417,4564076983260720467581598351704078),(418,63140865398124028221031242144504447048),(419,14094344306),(423,8634004010904221769771),(426,1441187618846138397),(434,8080520683829737906310),(435,16443449459),(436,9187577558972931694792),(441,1418702606461001760),(442,8855419042361449373723),(443,309520072249192106574746091552),(444,98967590600819),(457,1117015863561740384),(468,123709756268701),(474,11142342363015744405542),(476,12885844032),(477,1017933926738837618),(478,87421711687744),(484,9298276038360434098290),(487,1080977173152661568),(492,986406530190000282),(495,495229214649005789277230039174),(499,5111761502069281994993905250607162),(500,708166386865487349836331925536),(501,14362820711),(502,1139534414541709485),(504,15089589791725851959306),(506,131957100494895),(507,9335174021863827538034),(508,8302016736099390718066),(512,34156139369243294849949728),(515,19647258389713345988214801),(518,1121520016837673154),(520,932356186828841099),(521,1121515618656944322),(522,5132066196407619976145230966096066),(529,7932888169051474567303),(530,8634062628076712738963),(532,9335174030110500823154),(535,264943047090355745753244368913),(538,79172958167119),(540,194068164870176),(543,1080969473349263407),(544,7084252369418885275673),(546,1116978473857425467),(549,131956496031856),(550,11585037196439035723823),(551,57491484122092335728539755907505143818),(554,75263639108311990523805835),(557,9150458846308620910726),(562,8855301948774091194429),(563,118207634554944),(564,8634062630277010899082),(570,136353267196001),(578,2535566147433517388750227817865242),(579,124255217016946),(582,87421711704209),(583,175934544551968),(600,1139532215182966941),(602,120410819158130),(603,120410953375858),(606,120410684416114),(607,9335038905077705801922),(608,9335038905077571535002),(609,981901281160478835),(610,119311173214342),(612,34458075608697675058839570),(617,9298240005718076661856),(618,1008911880117485601),(619,9187559533578634772624),(620,102816351092904),(622,986406526230118514),(623,74961665952865759953879190),(624,1135043461982658740),(626,16376160370),(627,235299850911776),(630,747788326878469900157426458666),(635,626472924402985976223178965106),(637,64684615736863367894269999),(638,9187491980132570366109),(647,37782879876059936313434141),(648,8855446079355061403737),(649,118210050769043),(653,1080992018103337110),(663,124258908258418),(664,102813934870642),(665,1121520015293808797),(669,9298280537015010918515),(673,2398292919958622126094),(676,9298167939323516395550),(680,8265006121920630620221),(681,842260551895662620),(693,8302030246898272804978),(694,9298167922280885215325),(695,3894613878898029168628872134385695),(696,66497856833793073716871316),(698,9298239962829606887517),(700,95668250337427),(701,1121514519011115122),(710,6369256037378551627566080588136495),(711,8634058098081557733406),(712,139103322202307),(715,9187460451637516640371),(716,1139547610090717298),(717,98967590625448),(720,102815478497394),(721,38884462676249622268006569637300264992),(725,5111746643766496111482519551737903),(729,1008875042853593179),(734,8855491084563197567006),(735,76169411027718040785748122),(736,9335173996571838972018),(737,9298262513267900473459),(742,1013428124329853073),(746,1085466478256726161),(747,1013431426891710658),(748,102814673191026),(757,1695790),(758,1621361843598065703),(768,986391134141218973),(769,134155586650226),(770,9335133493865563725938),(771,343044507442738779007729504566237886537760),(773,9150688560678224183411),(774,120410953334931),(776,1121520016703471811),(779,716157013214765191),(784,1008923974476546137),(786,968376734893301874),(787,123705729720467),(790,1013406134097363089),(793,968357492835819654),(796,1080994218401956012),(805,118208171581585),(810,67707483715244299234992161),(815,981902925864427635),(816,134704335839346),(817,14020088509750529499165),(819,134154512908402),(820,8338914716297001484391),(823,708163969013839053447290413078),(825,579422134970316159343226077299),(827,139104933027954),(828,864778000075456545),(830,878307491057958945),(831,76472896883735608283037810),(833,76171514195255766464135283),(835,9298140915528608497696),(836,1008913531800895521),(837,1139513522210095258),(847,1121520016703471816),(848,124256492085362),(849,118761685852295),(850,65289927201410468438728842),(855,1013397337870090382),(856,1013423729169129617),(861,123705729695897),(862,76471457961125669351022706),(865,5111721873477040855380016698351648),(869,1751918947952836614),(874,1139535512979595432),(875,1837523629186318408),(876,15089887040847405711394),(878,3514655),(879,36272091640008665385730100),(880,309519165923766794971811274812),(881,986391134678147211),(887,623989789920897730672067838097),(888,309519165923766780676683456544),(889,10588940040805330313248),(890,3514653),(892,3383583),(896,136354475982944),(898,788217356233130129),(901,3186983),(902,1139547609016713330),(903,14942272545964605792262),(906,3350823),(908,255045873156951779398740230154),(911,3481903),(915,9150553440045019496599),(916,9298140884736309698590),(917,4427745561524495081490),(918,3383611),(919,2031731),(922,1121520016971808928),(923,968380584123621514),(930,3547457),(931,33853944816845430664527916),(935,118761685901447),(936,80273610948710),(937,14942074387581001416719),(938,1008911879848075288),(940,5111761502069282085085691826634816),(941,9298212975317508284491),(942,3481935),(943,14508844018487257410486286),(947,927837191421534355),(949,109962371203209),(951,3514715),(957,3514721),(958,1080944184179867760),(964,9187564045973415370897),(965,8265069173412978876431),(968,118209446469678),(969,1002817873374779577945752330262),(972,8855364983772758269967),(974,1116972981198831736),(977,9187491978484712587378),(979,16711516295),(984,1053922586415644778),(986,1917155),(987,1859759),(988,87421711687815),(990,3416445),(991,136355885326525),(993,8080637785666051260531),(994,9334894768996761272455),(995,7932942212247137140871),(996,67706930105748257946779681),(997,9298280537014675341427),(998,124258908332146),(999,26296350451642499535708185),(1005,37782916774043986778521632),(1008,97866602299439),(1015,1058448727105167474),(1017,684627416971264024),(1023,871582331471207838678326116464),(1024,8043753311868605218931),(1028,124259646742642),(1030,124259109585010),(1031,986407080079966322),(1035,87971601784974),(1036,9003029041347177382002),(1041,8633923006042031358066),(1044,67705232969259177191153689),(1047,7158178969948368552070),(1053,932333094467453073),(1060,1121520017038622750),(1069,124259378307186),(1071,103366643507314),(1074,837749804301860922),(1076,864771402066083904),(1077,16644915306),(1079,6862972504228286742643),(1080,1017933926738862194),(1081,16644522042),(1082,837760800223543411),(1086,1008886590141939808),(1087,6862972504228286816371),(1090,9187496480434736513138),(1092,9298212975316300472413),(1094,9150566931048664883227),(1095,1135043460707270770),(1096,1139547610090455154),(1099,1135043460707344498),(1100,9298276030114096889970),(1102,309514329630174497402702397472),(1103,1360181098931675150),(1104,986407080079450226),(1105,1121530463741739208),(1106,1099002568590942322),(1112,134155586723954),(1113,103366643761266),(1119,19647258394225192691089440),(1137,626472622134709627167352127603),(1141,76473708626048742719709299),(1153,1058449279075852402),(1161,9003065053099081228402),(1162,1062978718233084019),(1167,1139547609687883890),(1171,139103388999794),(1175,136904365744242),(1183,15705227370),(1185,1753203),(1194,13825368142),(1197,1139547610023682263),(1210,8080642265625910141042),(1211,842268797897326706),(1213,124259243548786),(1218,124259511984242),(1225,7785363764303700738163),(1229,1139539910891774066),(1231,102815746965618),(1233,76473745587107379573063794),(1235,2629919),(1238,103366643630194),(1239,1032495794575179479080858001434),(1240,10551947470165694996502),(1241,963857191877664907),(1242,238048629882912),(1244,139104596893867),(1247,3383599),(1248,981886980193509403),(1249,70730204160229228344852615),(1250,131951059845217),(1251,1080950781651984414),(1252,1855545173246074912),(1255,34156139382775536758947882),(1257,1441214007527989280),(1259,1058466321505804402),(1260,986407080079573106),(1264,2031830),(1270,1013428127752511641),(1271,1013406134097330321),(1274,118208171557006),(1276,37783396411922195417620512),(1284,5132029044302060292531397067882630),(1285,19647258394216945615552526),(1288,136904298463385),(1289,1013428124329910414),(1292,87971601793177),(1297,3383643),(1299,2842939),(1300,3416379),(1302,1925166),(1307,4169256920475211399182),(1313,968370137823658123),(1315,932333094467510411),(1323,29319845722916825407553568),(1326,968356393055764614),(1328,842269348257251467),(1332,19647258394225192422604814),(1335,3416411),(1344,837755299443515453),(1346,932332544577454225),(1353,837756402579324955),(1355,3481969),(1356,1135030266030686301),(1358,94905289007684416478355482),(1359,1441187618040840209),(1364,4612208486566060326944),(1366,87971601793171),(1370,2398346977998832664602),(1374,11142315338119445266446),(1375,19647258394225192691040270),(1383,932333094467453063),(1394,8117553798961922564230),(1395,1080943079768596527),(1398,1013428127551529110),(1403,626468994619191868047584755868),(1405,118211594215559),(1411,7084401006900703273116),(1414,10066747431),(1415,136352328163480),(1417,1080987068757311552),(1423,136904298913952),(1432,1013397337668722827),(1439,8633918497494601515146),(1442,8154384215269987958920),(1444,9298140900131283918875),(1447,10551929440923711389721),(1452,1121520016703504534),(1455,1441220604597633053),(1457,986391685037965471),(1466,12765709902292852490266),(1468,29319845736440270149648410),(1469,128106930692230),(1471,986376289995956366),(1473,1139547611030290645),(1477,16644177936),(1481,1441220604597805088),(1484,932332544376094859),(1485,117269494144196338226946082),(1486,37782916796576828725092377),(1489,10551893420373096783894),(1496,4612172457219889520669),(1498,124805241299082),(1499,15101296673),(1502,136904298954967),(1505,13577312604388730609711),(1506,130307229155533),(1509,856720401243413320762238025787),(1512,94904624852840169098043423),(1518,1058466873409683661),(1523,190769629986848),(1529,1558330689396105298),(1531,87971601760395),(1537,1053937981860438159),(1538,9298212957725321977899),(1541,981886983818403975),(1542,113810192195719),(1545,1878069771875614780),(1549,1139531114798727325),(1552,702645114417717281),(1556,157784281153568),(1557,2398346963154150572054),(1571,12765628834750780817487),(1577,14020088509751939129436),(1579,1558361475721682970),(1584,118761685827737),(1590,1058466873409495179),(1594,1135043461982617789),(1603,1139544862318362829),(1607,981904030141407378),(1608,11806479192865622065184),(1624,1085495067303846033),(1637,94905289007702009469853725),(1640,19647258443765338347929626),(1641,9298023808193931870364),(1643,873796744135131270),(1644,968389382431228047),(1645,968389382431228038),(1652,968391031765778567),(1653,1135039063399309484),(1654,968376734960574611),(1656,986376289995858059),(1660,309519165923789295375412863002),(1662,128107534688406),(1663,1974499),(1671,96718677547955175890878481),(1684,1080977172750008378),(1686,1080987069697228864),(1687,16107880560),(1688,711647911263723535),(1694,1008893185533534238),(1695,1080987069696950302),(1696,1058469622188712090),(1702,8855274911783164182555),(1703,12987070831177165439005),(1709,118761685377159),(1712,7600923336362504347663),(1716,986391134678106271),(1717,788217906391597191),(1719,986376289995923603),(1721,837748702038319162),(1724,927843785403801658),(1726,810742502202261534),(1728,1080950781651836958),(1731,97868280176775),(1733,193),(1736,968389379277136014),(1737,7084391984856363483200),(1739,995415378779332754),(1744,96218677321870),(1747,837748703112208442),(1748,76171219020335035855536300),(1749,113257281798241),(1754,1080983771161567322),(1768,1080977173152276544),(1769,131956429406352),(1770,968370137823658119),(1771,968361340858089606),(1776,968361340858146959),(1781,1053921484756230223),(1783,1116971880478941263),(1784,23878683284360327426474001),(1788,2957607),(1793,9298172442926029996188),(1804,10604142622),(1808,14362591262),(1815,675620217716523094),(1822,123709823377553),(1828,14362820666),(1829,4564039872868341008046624271810618),(1831,12765561280206010277919),(1833,1134986279256858703),(1834,1135020365459718241),(1838,87971601817747),(1839,68009161628214154310049856),(1841,113259362263142),(1842,1116971880479072335),(1843,27808651527885493341773846),(1845,123152886448207),(1855,1139540463198101692),(1859,124806650757288),(1861,14362574876),(1878,16711966892),(1881,87421711687819),(1885,981870487519322139),(1887,1139543211641364653),(1890,80273610948723),(1896,12483190842),(1899,8265123242997524987979),(1903,1008905284121591904),(1904,873792346625597578),(1907,225322920576877649162462814222),(1909,98967590600806),(1918,11806425149670160719904),(1922,16644964464),(1934,15033327712),(1935,27808651491857247890653210),(1936,102814404730927),(1949,873801144060690566),(1957,1445740694684819470),(1959,12765583798204147130397),(1968,16107069552),(1973,16644833376),(1977,87971601719431),(1978,968361891486384273),(1987,16913186940),(1990,14631485530),(1997,12885614656),(2001,226503757791264),(2003,16644292638),(2007,14362476560),(2012,309508888504624925452580159505),(2014,96723363809133160428855328),(2016,309517351501898090115840081937),(2023,264946673867810079443064709137),(2024,80273610948695),(2029,16644685902),(2048,16644571200),(2050,117660630065216),(2051,136353804714048),(2057,1974318),(2058,10551803340134145040398),(2063,12987070831177367224352),(2066,8855491099955487432747),(2068,15704416362),(2074,14362869824),(2079,136355549724784),(2080,79172421337167),(2083,1053965467771609194),(2102,1117024663345307727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c28086a70ccd 0x1cb40eb8383022e 0x3bf416c873b0dba 0x25c0668647064a) (w 0x4bc49983a100da 0x12dc0868083125a 0x22f4479800503a6 0x224039892907d6)) (q (w 0x1ce78e806d806e 0x20e47f812f07d5 0xe1414d863f12c1 0x5840ec86fb1452) (w 0x248c47f810d029e 0x25a41d081d30f16 0x257c32183250106 0x230c002803700e6))) (q (q (w 0x1b44af83eb00da 0x2294336810e8107 0xe8432387b509a6 0x230c47f812f12d2) (w 0x53c7a58efc8113 0xe8404483250f16 0x74c086812f12d2 0x258c49188ff1186)) (q (w 0x1cc4af808307d6 0xde01b800500da 0x36d2039c7a30429 0x335c2974083a03e) (w 0x16042ab4089815e 0x5dc0b388fb103e 0x25e1fd83fd02c2 0x33636f82590e8d)))) (q (q (q (w 0xc9206dc2550b6d 0x9f419240eb84f2 0x2de05b832481e3 0xaba05fc2d7017d) (w 0xaa4192410985ae 0x2c60588324821f 0xc92089c2e90649 0xb5c43741218f6e)) (q (w 0x55e16b887e8293 0xc920b3cd870649 0x368419241698846 0x5ce4f7832482e3) (w 0x300a0bac2d71225 0xb5c4bb417985ae 0x62616b86a0830f 0x264a0c9c2d70a25))) (q (q (w 0xb5c2bc419f85ae 0x68e52183248343 0xc920d4c2d71411 0xb5c59f41b994c2) (w 0x70e1238324837f 0x52a0a6c2d70299 0xaac192414b85ae 0x72e16b8424838f)) (q (w 0xc9202dc2d700b5 0x69419241cd8dc6 0x74e3828324834b 0xc920edc2d71045) (w 0x18b419241d183a2 0x7866ea832483bf 0x1a920f2c6bd0649 0x20bc19241e785ae))))) (q (q (q (q (w 0x6f60de832483eb 0xc9208ac1150649 0xc3419241f78452 0x40e081832483fb) (w 0xc92102c2d70ecd 0x5bc19241ff83fe 0x81e6b5832482df 0xc9206ac0d50649)) (q (w 0x2c012420b843e 0x35bc0958750804b 0x362c696412b99e2 0x16602c82308423) (w 0x46008812f0001 0x165c2098b83045d 0x87e11a8532843b 0x14942cb86831779))) (q (q (w 0x7c427e8bb68453 0x8ee1108532846f 0x8ba123c7470689 0x26e20982cf0136) (w 0xfa055c0ab0d3d 0xa14137403f8852 0x92613685b0845f 0x1052125cd8b1ba1)) (q (w 0x29c27f42558816 0x12fa053c41304aa 0x29e053840908a6 0x13da095c2230255) (w 0x147d34223825e 0x4ec25c8b5884ab 0x14942cb82488277 0x250c124c69b05ba)))) (q (q (q (w 0x4ee09d894284af 0x302a12acd8b04a9 0x96609e86170f72 0x27d43f080f70291) (w 0xcdc3f040f78282 0x362c1354261826e 0x9ae6c5900084cf 0x5840c0844519a1)) (q (w 0x5fc0a08dd71732 0x21cc4f082fd0536 0x21ac39782551e0a 0x9ae2f5864504d6) (w 0x8840ea89c30069 0x33a408281a70436 0x54456789e10e9e 0x24006813d0172))) (q (q (w 0x954397826b000e 0xd604086450f6a 0xc5443e8eb3104d 0xd632080348173) (w 0x303443e81370ca9 0x205c26a410583e2 0x7c410780ad077a 0x1354096883a82a3)) (q (w 0xe12106c1f1041a 0x362c1dc420f86e6 0x67e0cf85008437 0x8a601a82291285) (w 0x1a5405384b90ea1 0x191401880531286 0x1444c440a7806a 0x40a434a86c284d7)))))) (q (q (q (q (q (w 0x17ac10d80a704db 0xd4029804f0c8a 0xc14303404f8062 0x13c00b88bb11fe) (w 0x14c2f58d8b0062 0x2de2027c645006a 0x40432e86cb05ce 0x1cb44d88bd10232)) (q (w 0x2544e9873b0df2 0x3b9c403846d0132 0x25ac4af894f1382 0xa6c1b7821d1106) (w 0x40a44a1869505fa 0x17ac32280351ec2 0x3864027821b1da2 0x86c1368f60809f))) (q (q (w 0x13a04ac6450bd6 0x2e0a027c0950646 0xc14334409590b6 0x21f443287510c0e) (w 0x17ac6c58031130a 0x19143da803500a6 0x10445894101809e 0x2bc13484c508aa)) (q (w 0x6d443487b50b32 0xd40298645009e 0xbe412d426d9b16 0x1c6455e82db0ea6) (w 0x393c513858c84eb 0x237445b80e501c6 0x28a42c640e39b16 0x75c73386fb01d2)))) (q (q (q (w 0x237419888b701c6 0x111c26440e39b16 0x151c5ba85ad0946 0x1c743908a6f0ef6) (w 0xe9c1d280e304ea 0x23bc30d85650182 0x6d4434804b04da 0xcc446e8699042a)) (q (w 0x2394473826711be 0x22dc43388e111d2 0x17ac01a80531b16 0x38e322804f0202) (w 0x131422a84111b4d 0x1ed42cc80af04d2 0x8540da8865119a 0xd402988c90d32))) (q (q (w 0x176c2ef89ce81d3 0x16b2136c2fd076a 0x1dec3de8279868a 0x1ea43d084a30942) (w 0x3942a3427d8c9e 0x1d4c37c8a230f26 0x9e204cc0990e1e 0x3963bb87bb0942)) (q (w 0x3944df809900f9 0x176c2f485e704b6 0x28c1d783ad04fa 0x3a4469861b0aca) (w 0x232446188c105fa 0x218c46288cb119a 0x17ac01a869b1b16 0x1f740468ee680fb))))) (q (q (q (q (w 0xa6c2f584a50922 0x10442d185eb208e 0x94413484c508aa 0x268c27280af066e) (w 0x19dc2cc8891012a 0x1f43da803500a6 0xbf4322804f0202 0x113a04cc5eb01c6)) (q (w 0xddc25184a11446 0xe8402581770e76 0x1ec444489511922 0x393a072c9611322) (w 0x1b5c53785610956 0x4640eb84a30df6 0x9cc36c836f1022 0x9b41da82750c3a))) (q (q (w 0xa6c4be88930096 0x12c4df89c88097 0x2564668839b073a 0xa6c17e80351692) (w 0xddc4a5404b8bd6 0x12c02883a10b9e 0xd40298d8b0c0e 0x12e0da85eb05fa)) (q (w 0x11c025896b04d5 0x1a1c0da80e50536 0x17ac24482fd0132 0x38c03e803500a6) (w 0x11e322804f0202 0x9a426284550821 0x12e0298599015e 0x12c4cb83a1041d)))) (q (q (q (w 0x3f3c06b87e70efa 0x262c4a983751a5e 0x38c03e8047204a 0xd402985eb0202) (w 0x11e02786450f6a 0xc44d1804b138d 0x224404a833704a2 0x213442a805110ba)) (q (w 0x213c420884510ae 0x1ed40278047107e 0x191401a80531b16 0x365c17540478bd6) (w 0x12f4386404f991e 0x9443014051866e 0x14c018805104a6 0x21f2028c67709ca))) (q (q (w 0x1644053407d8c0e 0x11c01a8257008e 0xc409d8ec48133 0x8a4023803500a6) (w 0xda204cc099008e 0x166440c80af15da 0x14433b86050f6a 0x6ec3348750814f)) (q (w 0xd40298031130a 0x19143da8099008e 0x48c02e80c0815f 0x1a1c29285b10abe) (w 0x99c47783310c36 0x22dc46b88e911ce 0x26405385eb1b16 0x2bc01a8645008e))))))) (q (q (q (q (q (q (w 0x1cf46098c048183 0xb040518efd19a2 0x157c091866d00ba 0xb7403885b11146) (w 0xd434d8d8b0a4a 0x29c34385eb05fa 0xd432280470132 0x198a06bc0c1015e)) (q (w 0x157c41887bb0cda 0x16c40e4872d1146 0x14943f3838500e2 0x265c6978fcf0742) (w 0x40944c5837512a6 0x30406b8911119a 0x26405385eb015e 0x2be01a8645008e))) (q (q (w 0x176c13b8df90bd9 0x22fc1418431003e 0x16f41d08401157e 0xa6c04c80a710ba) (w 0x210442b885505fa 0x362c02380af107e 0x17ac32280350d36 0x14404a89a2803f)) (q (w 0x1460318024808f 0x26600f80959b16 0x26411b8a110cf9 0x7c401a8d8b0466) (w 0x8dc0ae40af803e 0x7c05788450132 0x7e32080351b16 0x257c07b80ad1389)))) (q (q (q (w 0x7c2f586951286 0x90a04cc03500a6 0x2fdc025852d0302 0x5046eb82691732) (w 0x17ac6c580470312 0x11e01a8053003e 0xef40b08cf91035 0x5046eb87d51732)) (q (w 0x1a6410a84a502fe 0x239c46f88e511de 0x17ac6c588b711d2 0x11c01a8053003e) (w 0x12e04c86450f6a 0x23040fd85650145 0x2cc018821513ea 0x230c46988650d32))) (q (q (w 0x7c2f58d8b1192 0x1ed4023803500a6 0x3ef2051c0990c8a 0xc9c1c1872d0e76) (w 0x1f840b0818103f6 0x2cc025814113ea 0x11c051807d003e 0x14c32280990f6a)) (q (w 0x2b66c585eb006a 0x1a641d085b30de1 0x34bc49f8f871f1a 0x1f401880ad042a) (w 0x14c2f58d8b0146 0x19143da8047006a 0x14c130804b0132 0x7c01a85eb0132))))) (q (q (q (q (w 0x5040cf40478c82 0x17ac02989430a4a 0x12e023801f006a 0x2d643f0866106d1) (w 0x14c292814100e2 0x11c42bb800280e3 0x1f6c45f882d0862 0xa6c11d82fd0802)) (q (w 0x2424472861b0742 0x34bc34c8f871192 0x29c0388215127e 0x17ac6c5804b0c8a) (w 0x11c00f80350d36 0x8e454240478c82 0x291c3e481051076 0x8340a881ab1cba))) (q (q (w 0x3082025c1f1181a 0x7c411d86ef1422 0x1f607c804680e3 0x362c0238f9b0049) (w 0x944044835c8133 0xc41698253049a 0x1c60f88c0d00e2 0xc7c109836f0fe5)) (q (w 0x4c00b83fb0d62 0x1f4053809900e2 0x12c0f88c0d0c8a 0x11c01a8d8b003e) (w 0xd6108801f8c82 0x7c6c580371a7d 0x7c1254047806a 0x1c624d89548097)))) (q (q (q (w 0x4b40e9407d803e 0x12e40348dd68113 0x26615a84c10ab6 0x28e00f834f1179) (w 0x126c2548bcb1179 0x1cec2848a230a02 0x2a6402e8efd14ae 0x29e17e801f1b16)) (q (w 0x29c056c64b1ba5 0x3c7403e8f60814f 0xdec158817080fb 0xcb40b480af961e) (w 0x2dc0f08a2d0f22 0x2ce6c580c9000e 0x28b41b187b50265 0x12dc0908884816f))) (q (q (w 0x12a45f981a28183 0x5042758cdb1c5e 0x38e00f8d7881af 0x139c3b780d70389) (w 0x68c0fb81fb1532 0x13ac00f8d8b1c5e 0xe8455a40d78282 0x1e440b78161064e)) (q (w 0x2dc07180d703c2 0x7c10080c10002 0x1f405981410096 0x1a646d5404b808e) (w 0x12c06bc01f042a 0x38e00f84748097 0x2f7402e855f14ad 0x13428481850f6a)))))) (q (q (q (q (q (w 0x12dc4ec84dd110a 0xb940a08d8b025e 0x39600f857b09d6 0x29c074c01107e9) (w 0x38c01a82fd01ca 0x11c275814105ca 0x35c00f804b00fa 0x12e04f81ee806b)) (q (w 0xd403e80b3207d 0x2f9c0ac40a7808e 0xe846e9864b1062 0x254c05b8449132e) (w 0x24b40a080c10002 0x23346c588e91a5e 0x7c053807d008e 0x29e01a8a2d1316))) (q (q (w 0x2f72059c0351e09 0xbbc5738027168a 0x141c66d8cd9009a 0x362c47484b701ca) (w 0xd40238141014e 0x7c059807d0af6 0x13600f8dd2804f 0x139c66d876f18ad)) (q (w 0x20c44fa816d1816 0x1594026864b1bc2 0xe840a080fd12a6 0x11c05980e9132e) (w 0x7c03e80a71222 0x362c01a88e9119a 0x9c3da8884809b 0x1f40a0804d096e)))) (q (q (q (w 0x12a013c0b3008e 0x9c697404b832e 0xfac4af4027806a 0x2b44134035804e) (w 0x25842698ed71762 0x252405b8969145a 0x504060404d8002 0x230c7b58035009a)) (q (w 0x1f40138047003e 0x1360138f6a806b 0x1f8457d84b71815 0x5841c1832706ba) (w 0x1f7c3258de113ea 0x324439d872d093e 0x3a40a589690742 0x7c49188ff1186))) (q (q (w 0xd417e807d008e 0x362c01388df12c6 0x1a6410a8141009a 0x9e013804712be) (w 0x1f2a01ac01f1a51 0x2d6428d84af12b6 0x2a0461540478a4a 0x214c30881c91526)) (q (w 0x9c00f8d8b11ca 0x1a54494804da082 0x1cbc1b68047022e 0x2f9a023c027003e) (w 0x157c2ca8e4f1502 0x12a425987cb177a 0x7c5ac851b03f2 0x362c47280270a4a))))) (q (q (q (q (w 0x13203ec94f1192 0x214c494807d022e 0xdb410580470d2a 0x1fea023c72f003e) (w 0x14e44228097169e 0x13611a82190a66 0x854026830707d1 0x250a026c8c91212)) (q (w 0x1d42023cf61008e 0x77c09e8137032e 0x5cc820407d82e6 0x1a5449489430282) (w 0x3d84023801f004e 0x48409480c0808f 0x29e2bf83f6812f 0x11c12a809707d5))) (q (q (w 0x3a2c39d8354815b 0x2394026821f0df2 0x362c42980051192 0x24a400280972082) (w 0x7c6c580ad10a6 0x13601380470376 0x14056c0971a5d 0x11c6c5804d10ae)) (q (w 0x9c00f87a2809b 0x268a059c04d008e 0x2cc1f540b78c0a 0x2dc0db40c184aa) (w 0x140598a2d0f6a 0x13406088531192 0x1602380271b16 0x1dc4ba8347015d)))) (q (q (q (w 0x50417289ed19b2 0x7c6c584eb096e 0x14023802713c2 0x24a403e9040809b) (w 0x7c04b82150d32 0x11c013804d015a 0x4f4103404d800a 0x88431381d108b6)) (q (w 0x116c0d381e080fb 0x19fa04bc4eb05ca 0x21419d835d01d6 0xb52056cd8b124e) (w 0x2b40ff40af893e 0x68c66d8a13015e 0x21ac04b80070162 0x5cc03e8a2d0f6a))) (q (q (w 0x40a0820105ca 0x2784782887309d6 0x11c013801f1fb6 0x3d203ec04d000a) (w 0x18141fb80b712f6 0x25e51687b501aa 0x380c065876b0075 0x8ac044805f00d6)) (q (w 0x1d62035c0b103be 0x2266c5801f07ce 0x3e1a056c1e11bad 0x3e3449f8e8b02aa) (w 0x288c3de8089015a 0xf8439d873d0e5a 0x1d6402e81a703be 0x14026823b012e)))))))) (q (q (q (q (q (q (q (w 0x11c5168d8b003e 0x1ca044c02700fa 0x7c46480738d32 0x1ae0de806a815b) (w 0x1a6449480af1a5d 0x1e8c10a893f1f0e 0x25c056836300d6 0x28b4002823b003e)) (q (w 0x9c023804d00fa 0x1a64057892880d7 0x85449f8f8702e6 0x22408681370896) (w 0x8ec04b80ad00d6 0x28b40268005003e 0x16013807d008e 0x34009801705c5))) (q (q (w 0x9c00f8005008f 0x239406c8bbc800b 0x1cbc34a8943009b 0x1ae00280271b16) (w 0x157c37d805d1825 0x19b45de81d9031a 0x24403f88ef08ce 0x183409789d9029e)) (q (w 0x1a6410a8525096e 0x210446c8d6111ca 0x95400f8d8b116e 0xe6434c856e80fb) (w 0x4bc48f836f042a 0x87c2c0801f1b16 0x1a64731407f84aa 0x87c5de82151a5e)))) (q (q (q (w 0x9c00f82550b02 0x2284725814e8113 0x2c7c292860d101e 0xd434c82150d3e) (w 0x95441f88bd1192 0x9c00f800500d6 0x3bf44d3866e806b 0x4bc4ec805d022e)) (q (w 0x24600f8d8b0a4a 0x1a641cf86f307d1 0x95404882151d16 0x1bec0688996812f) (w 0x34bc6a69015025e 0x362c3cc84651062 0x1ac0028027003e 0x2be01a808904aa))) (q (q (w 0x24404b830709f5 0x1f412a8d8b015e 0x224013800500d6 0x1244244035806a) (w 0x1ac12a80350093 0x1d44204035804e 0x1ae00f8d8b116e 0x362c472869500e5)) (q (w 0x95401a801f004e 0xbf404e854280e7 0x1a547b089551382 0x9a03ac005003e) (w 0x22612a8035015a 0x24a408e809d1415 0x1a6417e817d073e 0x85469781b71d16))))) (q (q (q (q (w 0x7c06387a3043e 0x22400280270b4e 0xd412a807300ea 0x1b141cc84068123) (w 0x5dc33b85950fc6 0x8547c681b70d32 0x426b409784aa 0x9540398075003e)) (q (w 0x13ea056c091006a 0x22404880ad012e 0x140138d8b00ea 0x1e8a039c073006a) (w 0x1cc4298e210d2a 0x7c013803504aa 0xd6013801f008e 0x1ce0a0807707e9))) (q (q (w 0x6bc2ad8069017d 0x8842c0818516fe 0x7e4019887480eb 0x7c0a0814b0072) (w 0x116c0928d5a8113 0x88435781e90302 0x27841008141004e 0x3992048c0350e5e)) (q (w 0x2c3453440978d22 0x1f8c75d80930706 0x3bf439d872d012e 0xbf42e68091088a) (w 0x21cc0a0820100e6 0x27847ed90011e0a 0x7c0138d8b0e5e 0x2622039c035000a)))) (q (q (q (w 0x78c19389af0e1a 0x3aec0f6872d0706 0x27c39d873d1f1a 0x2a043a88efd19e2) (w 0x3a2c34c88e51192 0x3dd410a89431a5e 0x8ac10f8f730342 0x1cc01a80051b16)) (q (w 0x27643d14005804e 0x1a6410a85250282 0x250a048c01f0d2a 0x1482040898112) (w 0xd403980911252 0x2444c1801f004e 0x11c01a802700e6 0x172002c027003e))) (q (q (w 0x9e6c58399123e 0x1ec29a85d71c79 0x1ce0408004806b 0x1203dc0f90009) (w 0x14cc05e4095812a 0x1cc0f88d8b012a 0x85c05c4095800a 0x13540d5848d077a)) (q (w 0x7c47b9836f0eaa 0x25c1b78314812f 0x1a9c2dc40979b16 0x78c1ac8666813f) (w 0x1940d081a6815b 0x2b40b981e903da 0xd4005807b013e 0x1cc04a80970a66)))))) (q (q (q (q (q (w 0x25a032c00503e2 0x7c403980950a66 0x11043fc407b800a 0x194508807b1842) (w 0x362c0398095012e 0x23fa032c00503e2 0xdbc3fd8217008e 0x362c46b801f00e6)) (q (w 0x404c002c065000a 0x7c6c5803680cb 0x1ce1b78254806f 0x15ac2ca85ef0a75) (w 0x1400f8bbd0d3e 0x119c0af407b8a4a 0x25625b818d10d2 0x206c54e863f11cd))) (q (q (w 0x1bfc514875d012a 0x53c0b081d90df6 0x15ec6b088d9116e 0x1a5411188ef021a) (w 0xdc6c5800511ca 0x25612a801f00ca 0x124c24b8515048d 0x1ef43bb85ad044e)) (q (w 0x1be418885651452 0x1ac19888dd0df6 0x1a5411188ef012a 0x22dc34d80050c9a) (w 0x1fe446f88d911c2 0x19401b88e500e6 0xfac6c58255003e 0xde6c5803711ca)))) (q (q (q (w 0x2602026cd8b0099 0x27041a1806b8c7e 0x1a5404e804d129e 0x1494002801f12aa) (w 0x1f4614866e812b 0x402e89d9022e 0x25411185b100f6 0x1412a8d8b0a4a)) (q (w 0x1f601b801f00ca 0x343c7c340959286 0x95410f807f0fc6 0x1be439d88c9012a) (w 0x23944948807057a 0x19400f80370d32 0x362c03e821500e6 0x1f3c14d806a80ff))) (q (q (w 0x36403f8e8b004e 0x239404a800504aa 0x1a6440388c91b16 0x1f410a8065006e) (w 0x1ed409f402780e6 0x9c343803f0852 0x1401b807d012a 0xdbc3f8402784aa)) (q (w 0xfe31f8004806f 0xa6c19383730701 0xfc3da88550776 0x88c42e83a100ca) (w 0x1400f88530d2a 0x9c420883f04aa 0x124c066403f9b16 0x2e7455485170a2a))))) (q (q (q (q (w 0x19342fe83a1007a 0x1ce28a872a80d7 0x39c1d0803d1552 0x163c14d844d1e3e) (w 0x1ca41b9806b10aa 0x21741d0803f1096 0x1a6c42686950446 0x211c6c58841107e)) (q (w 0x19401b8853003e 0xf60028255004e 0x1aac3c4866d023d 0x846be83a1047a) (w 0x36c42e869f00f6 0x386411185b106c6 0x51c01e852506da 0x20fc002801f006e))) (q (q (w 0x9540138d8b1082 0x2d2010c0271c42 0x14cc03140278926 0x840f880250462) (w 0x21f2010cd8b04aa 0x3acc41440258086 0x7c418a87551ee6 0x8140a08148806f)) (q (w 0x1940108341003e 0x7bc0c28088807b 0x81401e813d02ae 0xf6010801f00ca) (w 0x321c3bd8d4f1311 0x1424209836709ce 0x2bec4fa85050a9e 0x52443a81570066)))) (q (q (q (w 0x2394540882d12be 0x1a5404481410296 0x1400f8d8b1286 0x843978065007a) (w 0x1a540268088807b 0x1cbc010803d1286 0x137201ec0f900ca 0x6144f0803f8282)) (q (w 0xbca021c021007a 0xfc66d8afb02c2 0x27842228141096e 0x362c021900110e6) (w 0x10e010803d003e 0x7c7ed84351bdd 0x26244fc894e809b 0x192c02640638d22))) (q (q (w 0x1f82026c02113c2 0x2e2a035ccdb0cc2 0x2146f8806b04b2 0x33fc43589270536) (w 0x3f6c002863f2026 0x7c4f080010282 0x21cc7b5804d088a 0xf401080432002)) (q (w 0x125c264406b9b16 0x3d3c249901f01be 0x1bd43b7877b0362 0x20d44ab888d09ce) (w 0x2a640318979133a 0x3dac026844500d6 0x10c7ed900110e6 0x10e01e801f1b16))))))) (q (q (q (q (q (q (w 0x13843178b0f15ed 0x229443880dd0606 0x362c1d4801d13b2 0x1401e863f0f6a) (w 0x98a00ec0210282 0x18bc36383d5160e 0x1360028d8b124e 0x31416a842f00c9)) (q (w 0xc0c2918445009a 0x41fc85b10442 0x278410085cd003a 0x21ac7ed900110e6) (w 0x362c021863f0f6a 0xf40108005003e 0x7621c8d4e8003 0x25a43ef8fc112c1))) (q (q (w 0x301408540439246 0x13641b89590eb6 0x2372000c0810001 0x362c45b88d90082) (w 0x12dc4424041803e 0x23941f580638282 0x40028d8b19fe 0x104035c021007a)) (q (w 0x106002863f00ca 0x1ee497858b0265 0x1f63dc8eb31fa1 0x1ec7298fb90fc5) (w 0x257c494898500fa 0x194c31885c080f7 0xad42ea85ef06da 0x1fe49783f71122)))) (q (q (q (w 0x3e1c09586210039 0x2a046f887e300fe 0x257c14d807b1d16 0x24fc34c88c91252) (w 0x404c67f8063042a 0x1401e863f003e 0x1040008021012e 0x843258d72803b)) (q (w 0x392400f88bd1186 0x1fe027859880f7 0x21467f88091345 0x7c6c582230cee) (w 0x14000803d06c6 0x88c67f807e8103 0x401e8005003e 0xddc073807280ff))) (q (q (w 0xbec2268385113a 0x28c3ec87fd06e6 0x25c34d89211256 0x81403f8e550742) (w 0x8431f801d00ca 0x7c002803d0002 0x27d2039c04100f6 0x11340b08327029a)) (q (w 0x1f7422483730612 0xe840a08df10fca 0x21414d8dea810b 0x18fc72a8073010b) (w 0x1fc03d8041012e 0x192c00e801f040a 0x4032802106de 0x18fc3258043000a))))) (q (q (q (q (w 0x1040008097000a 0x194102807f00f6 0x10e00e8021003e 0x24a46f8807d0fc5) (w 0x3e1c34c829b0742 0x18fc0218215127e 0x1040008097000a 0x194102807f00f6)) (q (w 0x10e00e8021003e 0x17c039c633019d 0x37841898e2f13ea 0xd8c45e8d7304b2) (w 0x10c00e80810b56 0x80400f84eb0c7e 0x840a0836f007a 0x1ee002800100ca))) (q (q (w 0x248449583731995 0x1ca03ec8211266 0x1f844fa805f0baa 0x21412c8de11c5e) (w 0xdbc03d807d009a 0x25c27581410402 0x1942d583630082 0x10c00e8081003e)) (q (w 0xf400080210c7e 0x143c4644041800a 0x3e1c74586991252 0x10410a8f8d127e) (w 0x204002863f003e 0x76032801d0086 0x8400e80911191 0x10bc3f140418002)))) (q (q (q (w 0x1ac048893f1252 0x29c031805d0082 0x1cd401a81f119fe 0x7411d863f1b16) (w 0x14000802100ca 0x20b201ac03d003e 0x24a44a789810a1e 0x7c06280410122)) (q (w 0x20401e80650c7e 0x8400e823b006a 0x2112000c0050002 0x235c00f868900da) (w 0x1600088ff1b16 0x5c6eb8fd10429 0x14000800d0026 0x7c0238000800b))) (q (q (w 0x161958001800a 0x2006c3c10001 0xa940004013877e 0x761568000802f) (w 0x200fc19d0001 0x63c00040218336 0xf60cc8000806b 0x2020c1950001)) (q (w 0xe2c0004043871e 0x1360c58000808f 0x202ec1830001 0xe44000405f8322) (w 0x1961ca800080c7 0x2035c3c70001 0xcd4000406d872e 0x8e011800080e7)))))) (q (q (q (q (q (w 0x203dc10f0001 0xe24000407d8666 0x2061e2800080ff 0x2042c3c30001) (w 0x1f340004089871a 0x2563f780008123 0x204bc5a10001 0x5ac000409f98da)) (q (w 0x29e6c980008147 0x2056cc1b0001 0x225c00040af99da 0x2ce26c80008163) (w 0x205ac8b10001 0x1a2c00040b79166 0x2f648180008173 0x2060c1750001))) (q (q (w 0x61c00040c5844a 0x32e0c98000818f 0x2066cf210001 0x6e400040cf8352) (w 0x3562a9800081a3 0x206bc7c70001 0x16fc00040d990be 0x3760df800081b7)) (q (w 0x206fc99f0001 0x1804000405780ae 0x39607d800081c7 0x2073c1c70001) (w 0x72c00040e9935a 0x3ee0f9800081ef 0x207ec3ed0001 0x734000401b8036)))) (q (q (q (w 0x41636a80008203 0x2085c1a50001 0x1764000405580aa 0x3ce0798000821f) (w 0x208cc56d0001 0x58c000411d96c6 0x4862988000823f 0x2091c28f0001)) (q (w 0x76c0004045808a 0x34e0698000824b 0x2094c9d70001 0x22c000412b9d7e) (w 0x4be31280008117 0x2099c17b0001 0x79400041379336 0x4fe6b480008277))) (q (q (w 0x20a3c3650001 0x7d4000414983ce 0x45608a8000829f 0x2076c0ed0001) (w 0xb1c00041519e76 0x286050800082ab 0x2081c1030001 0x1f1400041578522)) (q (w 0x19e033800082b3 0x2083c1070001 0x162c06140018052 0x6a014c06b0142) (w 0x39c39780a18936 0x2040ac40c39ed6 0x8c1b1859a82bb 0x58e061815f86da))))) (q (q (q (q (w 0x1c62f5807101cd 0x48401d41699e3a 0x3c612f82c901e2 0x2dc497810107b6) (w 0x5a403980a3130a 0x30c1b6816301c6 0x404c6c58a2d0f6a 0x96012879c8187)) (q (w 0x58e284866d1145 0x31d20b4c4b1039d 0x53c06c81550276 0x20343c8810d004a) (w 0x1cc04580b50912 0x28b43da872f0036 0x404c03840258186 0x28407340719e3a))) (q (q (w 0x1b82050c0712026 0x97c08180df0232 0x4343c884a90046 0x22c0488edf00ce) (w 0x1ed44b0892f1122 0x30c0508949145a 0x1224039836d1b16 0x1c480980e70036)) (q (w 0x4544f04025804a 0x1352050c02500e3 0xa40564037806e 0x4c042859a8053) (w 0x3440a8401381c6 0x42c0af813f06b2 0x1ed44a1808a810b 0x21408a80ad945a)))) (q (q (q (w 0x238a012c0250142 0x31d430140a180fe 0x18a03fc07f0187 0x29433c40c38186) (w 0x14ec21b8800814b 0x149434f8bbd0816 0x39e059806c81a3 0x28600280a100e5)) (q (w 0x166c07581c313c1 0x8c51680a10172 0x203403f40a180f6 0x1ed4397807301d2) (w 0x37a03fc0a1145a 0x1f2a03fc07f0e5e 0x28629283d90a36 0x19cc03483570075))) (q (q (w 0x11416480a10f86 0x1b403e83590166 0xee06f836d00ca 0x250a03ec04501cd) (w 0xec03e80a181a2 0x1fc1b6815f01be 0xee51685eb004a 0x362c1ae834d0e4d)) (q (w 0xee809803a80fb 0x103c5e281670a79 0x53c31c87910812 0x8c51680211cfe) (w 0x9401d80890086 0x22c08981c28047 0x28b43da80230e5e 0x8e01d804300f6))))))))) (q (q (q (q (q (q (q (w 0x1ed4011872f0161 0x1f2011d013145a 0x27843c8824d04ba 0x2dc0aa84870276) (w 0xec3da872f00e6 0x30a021ca2d0046 0x10c3978073101a 0x8e0118a2d0f6a)) (q (w 0xd8c1bc404382be 0x1d4203dc36d008a 0x342010c021003e 0x1a543c880210bd6) (w 0xec012807b1286 0x3c405b40218046 0x4043d1808a80fb 0x121c2f583db00fa))) (q (q (w 0x2dc497889102aa 0x28b43da8d8b0042 0x10c01180250076 0x8f458f89428043) (w 0xd400f815103fa 0xdbc01d80431b16 0x1cc1b680b306ae 0x28401080250046)) (q (w 0x1cc05985eb008a 0x8c1b680250042 0x2b2011c0710043 0x8408a8023010a) (w 0x118c00e89148043 0x9607f82e08047 0x8c03282d119d5 0x7e04f801f003a)))) (q (q (q (w 0x3d844aa86951cd5 0x1a8c2e183688047 0x7c762852506c6 0x84065807b01a2) (w 0x7e4a180230e5e 0x7c01dc3f50041 0x10e29d8bbc803f 0x1162928bc30bca)) (q (w 0x2ea006c00d0365 0xdb41b18eeb0102 0x1c600f869505de 0x1d7c1cc829300c5) (w 0x18e08b83591416 0x1cec0ab89bf113d 0x150c1f28eeb02c2 0x1c403dc36d06c6))) (q (q (w 0x8410d809d0d2a 0xbd40d6407192aa 0x1ddc1f2807d804e 0x1cec3bb807c80ff) (w 0x9dc14e82e080fb 0x20608d871507e2 0x2e6c38582770049 0x1dfc3a28b9305ea)) (q (w 0x46c17a8081004e 0x1be40ec8ba301c2 0x1f44df809d00fa 0x9c0b28fa2804b) (w 0x201c01289b50efe 0x25ac4c4895f06de 0x18fc81486951106 0x250a012c21b12aa))))) (q (q (q (q (w 0x8403880250156 0x1b200fc72f003e 0x96234855d00de 0x191400fc01f1c31) (w 0x1ac0268168804f 0x130c03c8019047e 0xbf403d40198222 0x1454001404d9306)) (q (w 0x10c480f84a1100e 0x1145e1895f06de 0x1344c4861b146e 0x1a6c4da877f0f56) (w 0x32c3a88031129e 0xe4c182fd00a6 0x9241b7840f0031 0x14c6c5821d001a))) (q (q (w 0xc42cb80210196 0x58c629400d803e 0x1144af8565203e 0x1d0c3de8a970ef6) (w 0x262430d873d0e82 0x344c189d31306 0xc046808f0fc6 0x253c01390290436)) (q (w 0x32c3a880310b2e 0x7c02986950042 0x1cbc00f86411286 0x375a001c0f91c32) (w 0x840a08b990196 0x8c4a18053001b 0x375c15b40198006 0x6400fc04100be)))) (q (q (q (w 0x1cbc001802300a6 0x286401b80148033 0x8e0f881eb155a 0x9e01485890135) (w 0x194a018c63f0031 0x26414486bf19fa 0x250c0a089f515ca 0x3dc06781470002)) (q (w 0x90a000c0030042 0x7bc0f4814902b6 0x1c09e86170ce6 0x3dc00c80290002) (w 0x600180210062 0x704121836f0151 0x12c034814701ca 0x5044fa8dd703d2))) (q (q (w 0xd6409f402981ee 0x1f0c062806f03de 0xa607b80290ce6 0x9c009857101c5) (w 0x36a2009c36d0f4e 0xdec5878cfd0512 0x3bc00981d50a7e 0x12bc002815b0486)) (q (w 0x3740f781e90292 0x4f430b84690ce6 0x3dc0008029000e 0xc400c80030042) (w 0x4e0a081f88003 0x7bc01680391285 0x32c0094027827a 0x250c00080030042)))))) (q (q (q (q (q (w 0xa400480268053 0x192000c0030002 0x190400c40278212 0x2ec3d340018002) (w 0x1b146c884de8053 0x11c32f860b11d6 0xe4019835d000a 0x17c0208dd7007a)) (q (w 0xc5c12140058282 0x143d3836f0052 0x197c0f6805d0032 0xe4019835d008e) (w 0x17c0208dd7007a 0x2622002c0030282 0x40a44a7882d090a 0x2a641dc869512aa))) (q (q (w 0xf402e8161000a 0x250c01880030002 0x362c07c80190c82 0x1605f81ee8003) (w 0x1200cc5250085 0x3c05781390456 0x1a41948012800b 0x27d4002814114ba)) (q (w 0x14145bd8018800b 0x1439781410a4a 0x8400180011286 0x250c0068002800b) (w 0x14946ad4005800a 0x4f40f7800d9286 0xe46a08302801f 0x7bc00080210292)))) (q (q (q (w 0x2400382bf0006 0x3c09e81ef005a 0x4e0018001000a 0xc745878cd3004d) (w 0x1c0a4803906ba 0xac01680ed0012 0x4c15f813d03de 0xc0108005001e)) (q (w 0x400186bb0002 0x8243f940059b16 0x17c02080d5014e 0xc00f80048013) (w 0x4f400681ec801f 0x360008003001e 0x7741628b591285 0xf402f8001001a))) (q (q (w 0x63978003000a 0x443d38145018d 0x40108137023e 0x1605282308007) (w 0x150c149816101bd 0x6c69e809d010e 0x3c1401082fd0002 0x43a006c30f1a5a)) (q (w 0x2e8c0ec811702c2 0x3e000801b0042 0x3a008c0032001 0x400d8021013a) (w 0x1cec37c8fa7001f 0x44002802113a6 0x431f800d020e 0xe00189e10006))))) (q (q (q (q (w 0x236c002c49b020d 0x237c47286990c7e 0x80a006c0010036 0x9c404b80f30286) (w 0x2dc05e829305c2 0x1c7c39d83e10732 0x27400786ff0df2 0x4601080010036)) (q (w 0x6c24d863f10ad 0x34008884d0002 0x1da008c30f001b 0x1e8c000812908ce) (w 0x2394800869911b6 0x2782009c0010022 0x3ef408387e7043e 0x1be439d89d3153e))) (q (q (w 0x660008021001e 0x6400080491f4d 0x4431f80030026 0x8c429989e08007) (w 0x4400181f10016 0x41118d3e8007 0x1600080048023 0x46e882232001)) (q (w 0x6646f90350027 0x400fc7b50145 0xa64e98020804f 0x3d4095848f0249) (w 0x47c67f80910776 0x1cc01082ff020e 0x7c4f0402b8002 0x1cec00c80290056)))) (q (q (q (w 0x4001800f0df2 0x447d34019861e 0x4600c8e210032 0x12a446e8565188d) (w 0x6c03980910776 0xc46f88e70f6a 0x29bc000801100ce 0x66187800f0df6)) (q (w 0x93c39b81230a09 0xe6405b80d9024a 0x33fc05a86a707c2 0x1cec0008021023e) (w 0x223a00fc00f0df2 0xa4083801f0f6a 0x4403980030032 0x3c37c873b0002))) (q (q (w 0x7e81a8019861e 0x15d40318035021d 0x25c414c808300fa 0x19c405851112c6) (w 0x6412287770022 0x1be439d801f0052 0x27400786ff0e3e 0x8418780010036)) (q (w 0xe6401a80e8805b 0x22c5af83e11d16 0x44033802d19fe 0x3c37c873b0002) (w 0x6600f8019061e 0x1600080050035 0x1dc4511874500fd 0x212c2a4858f0a8a))))))) (q (q (q (q (q (q (w 0x33fc04883bb0952 0x20e400d80730042 0x19c4268005109e 0x210471087f10002) (w 0xc18780110032 0x31c13d826e800b 0x13e41e480fd012e 0x3d42d88bbd0606)) (q (w 0x3ec04883bb101a 0x1cc010811f19fe 0x1cec01440118002 0xfd200cc00f0df2) (w 0xc00fc0210022 0x26cc06e4029800a 0x40398021021e 0x153c35385b0805b))) (q (q (w 0x33fc04880b50116 0xa401680050076 0xa44f080010006 0x321c20682ea8007) (w 0x1600086770852 0x104c1218cb11ba1 0x35c01786a903da 0x25c09081230f4e)) (q (w 0xc09781410266 0x28a014c8df0002 0xb600081371d5a 0xf409f8ee1021d) (w 0x4fa018c00100e6 0x304756804f1372 0x8405186770e1a 0x40d2019c00100e6)))) (q (q (q (w 0x223a014d0010052 0x25c13d87b50cfe 0x401403981410266 0x4f472f81ec806b) (w 0x15c474801510d2 0x47c03988d90c7e 0x7e00f80158002 0x36a01bc0150075)) (q (w 0x33fc07d808b007a 0x7c01b823b000a 0xd2002c00100e6 0xa400288ed002a) (w 0xe4a002c0030002 0x400d803320da 0x99402d83de802b 0x542d283db0812))) (q (q (w 0x7ac25a81c10486 0x5e4030802501ca 0x1c04a82c300de 0x4fc08e810f007e) (w 0xc010803d0062 0xed2003c00100e6 0x1cec0ac89bf0526 0x25c4e9827104f6)) (q (w 0x5040a5810714ba 0x4dc03980570042 0x365c36440158002 0x4141a883470c1e) (w 0x33413d837b02b2 0x3dac5da80c9012e 0x4dc01680150116 0x14001802100ae))))) (q (q (q (q (w 0x7e003800100e6 0x25c3da82850cfd 0x403980030282 0x40fc24d8700804b) (w 0x6c00f8027004a 0x15444d7401f8002 0xa624d88271292 0x58402e83e50e7a)) (q (w 0x504083810f05fa 0x19c00d80730042 0xa43ff40338002 0x3ef439e87430ef6) (w 0x84087816100ba 0x4033801b00e6 0x14003801f0066 0x15c3da40298006))) (q (q (w 0xcc0458029176a 0x1cc0028003003e 0x8a003c0070002 0xc00384d500ba) (w 0x1bc3df855a800f 0xf4018813f023a 0x1ed405a808b0146 0x1cc001863f004a)) (q (w 0x1a9c017401f8002 0x1ed409180b5111e 0x37404b805f049a 0x1cc010812f0282) (w 0xd3406d40238002 0x5e407281eb0382 0x4fc08e82c300de 0x4039803d0062)))) (q (q (q (w 0x1c00f863f0042 0x33fc04540258006 0xc31f8023004a 0x1e0008007003e) (w 0x25c05b827b02b9 0x116c045813d0c2a 0x15c01680150062 0xfd4000811f00e6)) (q (w 0x5601080050006 0xbc04985251715 0x17341388123146e 0x41c0a580971c5e) (w 0x6c01084eb0282 0x24c7d740258002 0x1cec21f89bf05be 0x9c40f68fbd0456))) (q (q (w 0x2ed404b80ed029a 0x15c01880250116 0x4010801b00e6 0x1d41a683da804b) (w 0x4fc08e8b310586 0x4039803d0062 0x1ed404540298042 0x5401280230052)) (q (w 0x1c00280030002 0xf41d480da802b 0x7c67f80fb0116 0x403980030022) (w 0x4840f64007800e 0x6840458253176a 0x1cc01080570062 0xb0c0bc401f8002)))))) (q (q (q (q (w 0x8406f80e903d6 0x3dcc61040238002 0x7c011805d0012 0x1c00a81f10016) (w 0x6a001c003000a 0x362c00080030912 0xf3a002c36f0007 0x25c1cc81171416)) (q (w 0xb7c1498271016e 0x3c37f871f09da 0x400d8d310912 0x54c6c08021087e) (w 0x6c006863f0006 0x90480040078002 0x34c00b80bd05a2 0xdac1b080b11d0e))) (q (q (w 0xc00786f90e76 0x147d380050002 0x4c402a4007800e 0x260018001024e) (w 0x2404b8361045d 0x40aa801d002e 0x1e00382310006 0x23b4349801311b5)) (q (w 0x400d848911be 0xac4f04009804e 0x122401380090032 0x6c00786f90e76) (w 0xc82004c0070002 0x2262005c00100e6 0x1cc00183610f6a 0x1c00480050002)))) (q (q (q (w 0x240028fa68013 0x6481f400980a2 0x8b2006c005200e 0x43c280801902c2) (w 0x149c09a800b020e 0x3c37d8a6f001a 0x122400380090006 0x2782003c0010036)) (q (w 0x6c24480070022 0x16400480050002 0x147d380090006 0x56c63089e0800b) (w 0x116c0908123102e 0x43c1b7804100be 0xc0008005025a 0xe1ff80019b16))) (q (w 0x242002c3fd0001 0x242400180050d2a 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h40 h59 h91 h92 h95 h111 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,Z785,(R u34 (R Z1729 u2 2) 34),Z2710⟩,⟨⟨Z287,Z4004,Z287,Z287⟩,(R u18 Z971 18),(R u98 Z1948 98),Z3003⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,Z1196,(R (R Z2219 u111 111) u123 123),Z3465⟩,⟨⟨Z646,(R Z4153 u115 115),Z646,Z646⟩,(R (R Z1469 u31 31) u61 61),Z2359,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,Z807,Z1781,Z2767⟩,⟨⟨Z329,Z4023,Z329,Z329⟩,Z1051,(R u40 Z2025 40),(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,Z1230,Z2253,Z3542⟩,⟨Z666,Z1504,Z2379,Z3827⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,Z828,(R Z1850 u104 104),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z350,Z4055,Z350,Z350⟩,(R u82 Z1103 82),Z2114,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u91 Z557 91),Z4120,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u18 Z1297 18),Z2276,Z3617⟩,⟨Z713,Z1533,Z2512,Z3877⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3982,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z903 82),Z1894,Z2948⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3341⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,(R u92 (R u91 Z1423 91) 92),Z2330,Z3697⟩,⟨Z755,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u59 Z2614 59),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z789,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z295 u66 66),Z4010,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u92 (R u82 Z1007 82) 92),Z1958,Z3015⟩,⟨⟨Z486,(R Z4092 u115 115),Z486,Z486⟩,Z1202,Z2223,Z3493⟩,⟨⟨Z651,(R Z4157 u115 115),Z651,Z651⟩,Z1478,Z2364,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3953,(R u65 Z125 65),(R u65 Z125 65)⟩,Z811,(R Z1798 u115 115),Z2781⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,Z1063,Z2064,(R u92 Z3117 92)⟩,⟨⟨Z542,(R Z4108 u115 115),Z542,Z542⟩,(R Z1259 u27 27),Z2257,Z3560⟩,⟨Z670,Z1510,(R u40 Z2446 40),Z3831⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3970,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 (R u1 Z838 1) 18),Z1866,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z391,(R Z4059 u115 115),Z391,Z391⟩,(R u82 Z1113 82),(R u34 Z2119 34),(R Z3229 u128 128)⟩,⟨⟨(R Z588 u28 28),Z4124,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z719,Z1539,(R u34 (R u18 Z2551 18) 34),Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3988,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z910 82),Z1901,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4075,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u119 Z1168 119),Z2166,Z3427⟩,⟨⟨Z622,Z4140,Z622,Z622⟩,(R u92 (R u91 Z1427 91) 92),Z2335,Z3733⟩,⟨(R (R Z773 u95 95) u111 111),(R u92 Z1644 92),Z2654,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,Z793,(R u98 Z1740 98),Z2736⟩,⟨⟨Z309,Z4014,Z309,Z309⟩,(R u82 Z1012 82),(R (R Z2006 u104 104) u111 111),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R Z509 u66 66),Z4096,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1214,Z2230,Z3500⟩,⟨⟨Z656,Z4161,Z656,Z656⟩,(R (R Z1495 u95 95) u125 125),Z2369,Z3806⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3957,(R u65 Z129 65),(R u65 Z129 65)⟩,Z816,(R u40 (R u34 Z1811 34) 40),Z2794⟩,⟨⟨Z340,Z4031,Z340,Z340⟩,Z1074,Z2093,Z3197⟩,⟨⟨(R u91 Z546 91),Z4112,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1268,Z2262,Z3595⟩,⟨Z694,Z1516,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z864 65) 82),Z1877,(R u119 Z2886 119)⟩,⟨⟨(R Z403 u104 104),Z4063,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1120 82),(R u34 Z2131 34),Z3321⟩,⟨⟨(R u92 Z599 92),Z4128,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 (R u82 Z1329 82) 92),Z2311,Z3639⟩,⟨Z723,Z1545,(R u98 (R u82 Z2577 82) 98),Z3900⟩⟩,⟨⟨⟨Z244,Z3994,Z244,Z244⟩,Z917,(R u40 (R u34 Z1916 34) 40),Z2977⟩,⟨⟨(R u65 Z443 65),Z4079,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1184,(R u59 Z2186 59),Z3451⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,(R u92 Z1432 92),Z2343,Z3741⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2691,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3945,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z797,Z1764,Z2753⟩,⟨⟨Z317,Z4019,Z317,Z317⟩,Z1037,(R u40 Z2017 40),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z513,Z4100,Z513,Z513⟩,Z1225,Z2242,Z3525⟩,⟨⟨Z660,Z4165,Z660,Z660⟩,Z1500,Z2375,Z3816⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3961,(R Z164 u2 2),(R Z164 u2 2)⟩,Z821,(R u98 Z1829 98),Z2802⟩,⟨⟨Z344,Z4051,Z344,Z344⟩,(R u18 Z1087 18),Z2103,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1280,Z2268,Z3613⟩,⟨Z706,Z1528,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3978,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z894 18),Z1887,Z2922⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1132,(R u98 Z2145 98),Z3328⟩,⟨⟨(R u92 Z607 92),Z4132,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 (R u91 Z1370 91) 92),(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨(R (R Z748 u31 31) u47 47),Z1551,(R u59 Z2596 59),Z3906⟩⟩,⟨⟨⟨Z277,Z3998,Z277,Z277⟩,(R u91 Z948 91),(R u34 Z1924 34),Z2994⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1189,Z2200,Z3460⟩,⟨⟨Z637,Z4149,Z637,Z637⟩,(R u92 Z1438 92),Z2351,Z3759⟩,⟨Z781,(R u98 (R u65 Z1689 65) 98),(R Z2696 u115 115),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3931,(R u1 Z11 1),(R u1 Z11 1)⟩,Z786,(R u98 Z1730 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z288,(R Z4005 u115 115),Z288,Z288⟩,(R u18 Z974 18),(R u98 Z1949 98),Z3004⟩,⟨⟨Z471,Z4089,Z471,Z471⟩,Z1197,(R Z2220 u123 123),Z3467⟩,⟨⟨Z647,(R Z4154 u115 115),Z647,Z647⟩,(R (R Z1470 u31 31) u61 61),Z2361,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,Z808,Z1790,Z2768⟩,⟨⟨Z330,Z4024,Z330,Z330⟩,Z1057,(R u40 Z2028 40),Z3111⟩,⟨⟨(R Z536 u27 27),Z4105,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1231,Z2254,Z3543⟩,⟨Z667,Z1506,Z2380,Z3828⟩⟩,⟨⟨⟨Z186,Z3967,Z186,Z186⟩,Z829,Z1852,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z351,Z4056,Z351,Z351⟩,(R u82 Z1107 82),Z2115,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u91 Z558 91),Z4121,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u18 Z1305 18),Z2285,Z3618⟩,⟨Z715,Z1534,(R Z2537 u115 115),Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z906 82),Z1898,Z2958⟩,⟨⟨(R u1 Z420 1),Z4072,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u119 Z1162 119),(R u98 Z2158 98),Z3352⟩,⟨⟨Z619,Z4137,Z619,Z619⟩,(R u92 (R u91 Z1424 91) 92),Z2331,Z3706⟩,⟨Z761,(R (R Z1630 u31 31) u64 64),(R Z2617 u55 55),(R Z3912 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,(R u98 Z1736 98),(R u119 Z2727 119)⟩,⟨⟨(R Z296 u66 66),Z4011,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1008 82),(R (R Z1984 u47 47) u55 55),Z3016⟩,⟨⟨Z489,Z4093,Z489,Z489⟩,Z1210,Z2224,Z3495⟩,⟨⟨Z652,Z4158,Z652,Z652⟩,Z1479,Z2365,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,Z812,Z1799,Z2787⟩,⟨⟨Z334,(R Z4028 u115 115),Z334,Z334⟩,Z1064,Z2071,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z543,Z4109,Z543,Z543⟩,(R u91 Z1262 91),Z2258,Z3561⟩,⟨Z671,Z1512,(R u40 Z2453 40),Z3832⟩⟩,⟨⟨⟨Z194,Z3971,Z194,Z194⟩,(R u18 (R u1 Z840 1) 18),Z1867,(R u119 (R Z2855 u115 115) 119)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3317⟩,⟨⟨(R Z590 u28 28),Z4125,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3633⟩,⟨Z720,Z1540,(R u34 (R u18 Z2557 18) 34),Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3991,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z912 82),Z1903,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u119 Z1174 119),Z2170,Z3434⟩,⟨⟨Z625,(R Z4141 u115 115),Z625,Z625⟩,(R u92 (R u91 Z1428 91) 92),Z2339,Z3735⟩,⟨(R (R Z774 u95 95) u111 111),(R u92 Z1649 92),Z2665,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3940,(R u65 Z30 65),(R u65 Z30 65)⟩,Z794,(R u98 Z1742 98),(R u119 Z2738 119)⟩,⟨⟨Z310,Z4015,Z310,Z310⟩,Z1023,(R u40 Z2013 40),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R Z510 u66 66),Z4097,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1222,Z2233,Z3505⟩,⟨⟨Z657,Z4162,Z657,Z657⟩,(R (R Z1496 u95 95) u125 125),Z2370,Z3808⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,Z817,(R u40 (R u34 Z1812 34) 40),Z2795⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,Z1075,Z2094,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,(R u91 Z1273 91),Z2265,Z3596⟩,⟨Z695,Z1525,(R (R Z2483 u104 104) u111 111),Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3975 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R u65 Z866 65) 82),Z1880,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4064,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1121 82),(R u34 Z2134 34),Z3323⟩,⟨⟨(R u92 Z601 92),Z4129,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u82 Z1331 82),Z2320,Z3641⟩,⟨Z724,Z1546,(R u98 (R u82 Z2583 82) 98),Z3902⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3995,(R Z270 u2 2),(R Z270 u2 2)⟩,Z924,(R u40 (R u34 Z1917 34) 40),Z2978⟩,⟨⟨(R u65 Z446 65),Z4080,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1185,(R u59 Z2190 59),Z3452⟩,⟨⟨Z632,Z4146,Z632,Z632⟩,(R u92 Z1433 92),Z2344,Z3745⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2692,Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3946,Z88,Z88⟩,Z804,Z1765,Z2755⟩,⟨⟨Z318,Z4020,Z318,Z318⟩,Z1038,(R u40 Z2019 40),Z3071⟩,⟨⟨Z517,Z4101,Z517,Z517⟩,Z1227,Z2247,Z3536⟩,⟨⟨Z663,Z4166,Z663,Z663⟩,Z1501,Z2376,Z3817⟩⟩,⟨⟨⟨Z172,Z3962,Z172,Z172⟩,Z823,(R u98 Z1839 98),Z2804⟩,⟨⟨Z345,Z4052,Z345,Z345⟩,(R u18 Z1089 18),Z2106,Z3221⟩,⟨⟨(R u91 Z554 91),Z4117,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1286,Z2269,Z3614⟩,⟨Z707,Z1529,(R (R Z2487 u104 104) u128 128),Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3979,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 (R Z900 u2 2) 18),Z1888,(R u59 Z2926 59)⟩,⟨⟨(R u1 Z411 1),Z4068,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3335⟩,⟨⟨(R u92 Z610 92),Z4133,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u92 (R u91 Z1375 91) 92),(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨(R (R Z749 u31 31) u47 47),Z1552,(R u59 Z2603 59),Z3907⟩⟩,⟨⟨⟨Z281,Z3999,Z281,Z281⟩,(R u91 Z951 91),(R u98 Z1936 98),Z2995⟩,⟨⟨(R u65 Z452 65),Z4084,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1190,Z2205,Z3462⟩,⟨⟨Z638,Z4150,Z638,Z638⟩,(R u92 Z1446 92),Z2356,Z3762⟩,⟨Z782,(R u98 (R u65 Z1692 65) 98),(R Z2697 u115 115),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3933,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z787,(R u98 Z1731 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z289,(R Z4006 u115 115),Z289,Z289⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1950 98),Z3010⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,Z1199,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨⟨Z648,(R Z4155 u115 115),Z648,Z648⟩,(R (R Z1471 u31 31) u61 61),Z2362,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,Z809,(R Z1795 u115 115),Z2776⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,Z1058,(R u40 Z2031 40),(R u92 Z3112 92)⟩,⟨⟨Z539,Z4106,Z539,Z539⟩,Z1233,Z2255,Z3553⟩,⟨Z668,Z1507,Z2381,Z3829⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3968,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 (R u1 Z833 1) 18),Z1854,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z352,Z4057,Z352,Z352⟩,(R u82 Z1108 82),Z2116,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z560,Z4122,Z560,Z560⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z716,Z1535,(R Z2538 u115 115),Z3879⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z907 82),Z1899,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),(R Z4073 u115 115),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u119 Z1165 119),(R u98 Z2160 98),Z3375⟩,⟨⟨Z620,Z4138,Z620,Z620⟩,(R u92 (R u91 Z1425 91) 92),Z2332,Z3724⟩,⟨(R Z771 u95 95),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2647,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,Z791,(R u98 Z1737 98),(R u119 Z2730 119)⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,(R u92 (R u82 Z1010 82) 92),(R u119 Z1996 119),Z3017⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,Z1211,Z2228,Z3496⟩,⟨⟨Z653,Z4159,Z653,Z653⟩,Z1481,Z2367,Z3801⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3955 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z813,(R u40 (R u34 Z1800 34) 40),Z2788⟩,⟨⟨Z335,Z4029,Z335,Z335⟩,Z1069,Z2088,Z3177⟩,⟨⟨(R u91 Z544 91),Z4110,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1265 91),Z2259,Z3589⟩,⟨Z681,Z1513,(R (R Z2458 u47 47) u64 64),Z3848⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3972,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R u65 Z859 65) 82),Z1874,Z2859⟩,⟨⟨(R Z401 u104 104),Z4061,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3318⟩,⟨⟨(R Z591 u28 28),Z4126,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u92 (R u82 Z1325 82) 92),Z2307,Z3635⟩,⟨Z721,Z1541,(R u34 (R u18 Z2560 18) 34),Z3897⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3992,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z914 82),Z1905,Z2965⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1176 u95 95),(R u59 Z2173 59),Z3445⟩,⟨⟨Z628,(R Z4142 u115 115),Z628,Z628⟩,(R u92 (R u91 Z1429 91) 92),Z2341,Z3738⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),Z2671,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R u98 (R Z1745 u66 66) 98),(R u119 Z2739 119)⟩,⟨⟨Z314,Z4016,Z314,Z314⟩,Z1027,(R u40 Z2014 40),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z511 u66 66),Z4098,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1223,Z2236,Z3506⟩,⟨⟨Z658,Z4163,Z658,Z658⟩,(R (R Z1497 u95 95) u125 125),Z2371,Z3809⟩⟩,⟨⟨⟨Z139,Z3959,Z139,Z139⟩,Z818,(R u98 Z1827 98),Z2799⟩,⟨⟨Z342,Z4033,Z342,Z342⟩,Z1076,Z2096,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4114,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1274 91),Z2266,Z3601⟩,⟨Z701,Z1526,(R (R Z2484 u111 111) u128 128),Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z887 18),Z1882,Z2912⟩,⟨⟨(R Z405 u104 104),Z4065,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1126,(R u34 Z2135 34),Z3325⟩,⟨⟨Z604,Z4130,Z604,Z604⟩,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z735,Z1547,(R u98 (R u82 Z2586 82) 98),Z3903⟩⟩,⟨⟨⟨Z275,Z3996,Z275,Z275⟩,Z936,(R u40 (R u34 Z1918 34) 40),Z2989⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,(R Z2192 u47 47),Z3456⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,(R u92 Z1436 92),Z2345,Z3756⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),Z2693,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,Z805,Z1768,Z2756⟩,⟨⟨Z320,Z4021,Z320,Z320⟩,Z1039,(R u40 Z2020 40),(R u59 Z3073 59)⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,Z1228,Z2250,Z3538⟩,⟨⟨Z664,Z4167,Z664,Z664⟩,Z1502,Z2377,Z3823⟩⟩,⟨⟨⟨Z176,Z3963,Z176,Z176⟩,Z824,(R u98 Z1840 98),Z2805⟩,⟨⟨Z346,Z4053,Z346,Z346⟩,(R u18 Z1094 18),Z2109,Z3222⟩,⟨⟨(R u91 Z555 91),(R Z4118 u115 115),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1288,Z2273,Z3615⟩,⟨Z709,Z1530,Z2488,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3980,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z901 82),Z1892,(R u59 Z2928 59)⟩,⟨⟨(R u1 Z414 1),Z4069,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3337⟩,⟨⟨(R u92 Z611 92),Z4134,(R u92 Z611 92),(R u92 Z611 92)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨Z751,Z1606,(R u59 Z2608 59),Z3908⟩⟩,⟨⟨⟨Z282,Z4000,Z282,Z282⟩,(R u91 Z960 91),(R u98 Z1937 98),Z2997⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,Z1191,Z2211,Z3463⟩,⟨⟨Z643,Z4151,Z643,Z643⟩,Z1447,Z2357,Z3763⟩,⟨Z783,(R u98 (R u65 Z1694 65) 98),Z2700,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3934 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z788,(R u98 Z1732 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z293,Z4008,Z293,Z293⟩,(R u82 Z999 82),(R Z1955 u104 104),Z3013⟩,⟨⟨Z475,(R Z4091 u115 115),Z475,Z475⟩,Z1200,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨⟨Z650,(R Z4156 u115 115),Z650,Z650⟩,(R (R Z1473 u31 31) u61 61),Z2363,Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,Z810,(R Z1796 u115 115),Z2779⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,Z1059,(R u40 Z2034 40),(R u92 Z3113 92)⟩,⟨⟨(R u91 Z541 91),Z4107,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1235,Z2256,Z3559⟩,⟨Z669,Z1509,Z2435,Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3969,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R u1 Z836 1) 18),Z1860,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R u82 Z1109 82),Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,(R u92 (R u82 Z1316 82) 92),(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z718,Z1536,Z2541,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3987,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z909 82),Z1900,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1167,(R u98 Z2161 98),Z3424⟩,⟨⟨Z621,Z4139,Z621,Z621⟩,(R u92 (R u91 Z1426 91) 92),Z2333,Z3729⟩,⟨(R Z772 u111 111),(R (R Z1632 u28 28) u64 64),Z2653,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,Z792,(R u98 Z1739 98),Z2733⟩,⟨⟨Z308,Z4013,Z308,Z308⟩,(R u92 (R u82 Z1011 82) 92),(R u119 Z2003 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z498,Z4095,Z498,Z498⟩,Z1213,Z2229,Z3498⟩,⟨⟨Z654,Z4160,Z654,Z654⟩,Z1490,Z2368,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,Z814,(R u40 (R u34 Z1810 34) 40),Z2793⟩,⟨⟨Z336,Z4030,Z336,Z336⟩,Z1072,Z2091,Z3196⟩,⟨⟨Z545,Z4111,Z545,Z545⟩,Z1267,Z2261,Z3591⟩,⟨Z693,Z1515,Z2474,Z3849⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3973,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R u65 Z862 65) 82),Z1875,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z402 u104 104),Z4062,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1119 82),(R u34 Z2126 34),Z3319⟩,⟨⟨(R u92 Z597 92),(R Z4127 u115 115),(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 (R u82 Z1328 82) 92),Z2309,Z3637⟩,⟨Z722,Z1542,(R u34 (R u18 Z2561 18) 34),Z3899⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3993,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1906 34) 40),Z2966⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R u59 Z2180 59),Z3446⟩,⟨⟨Z630,Z4144,Z630,Z630⟩,(R u92 (R u91 Z1430 91) 92),Z2342,Z3739⟩,⟨(R (R Z776 u95 95) u111 111),Z1659,Z2690,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1746,(R Z2751 u125 125)⟩,⟨⟨Z315,Z4018,Z315,Z315⟩,Z1032,(R u40 Z2016 40),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1224,Z2241,Z3521⟩,⟨⟨Z659,Z4164,Z659,Z659⟩,(R (R Z1499 u95 95) u125 125),Z2374,Z3813⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,Z819,(R u98 Z1828 98),Z2800⟩,⟨⟨Z343,Z4050,Z343,Z343⟩,(R u18 Z1083 18),Z2102,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u91 Z550 91),Z4115,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1277 91),Z2267,Z3602⟩,⟨Z704,Z1527,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3977,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z891 18),Z1886,(R u59 Z2916 59)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,Z1129,(R u34 Z2137 34),Z3327⟩,⟨⟨(R u92 Z605 92),Z4131,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 (R u91 Z1369 91) 92),(R Z2324 u111 111),Z3661⟩,⟨(R (R Z747 u31 31) u47 47),Z1548,(R u98 (R u82 Z2587 82) 98),Z3905⟩⟩,⟨⟨⟨Z276,Z3997,Z276,Z276⟩,(R Z941 u27 27),(R u34 Z1922 34),Z2992⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1188,Z2198,Z3458⟩,⟨⟨Z634,Z4148,Z634,Z634⟩,(R u92 Z1437 92),Z2348,Z3758⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),(R Z2695 u115 115),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3948,(R u1 Z100 1),(R u1 Z100 1)⟩,Z806,Z1777,Z2757⟩,⟨⟨Z328,Z4022,Z328,Z328⟩,Z1048,(R u40 Z2021 40),(R u59 Z3074 59)⟩,⟨⟨Z525,Z4103,Z525,Z525⟩,Z1229,Z2252,Z3540⟩,⟨Z665,Z1503,Z2378,Z3826⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,Z826,(R u98 Z1841 98),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z349,Z4054,Z349,Z349⟩,(R u18 Z1095 18),Z2112,Z3223⟩,⟨⟨Z556,Z4119,Z556,Z556⟩,(R u18 Z1293 18),Z2275,Z3616⟩,⟨Z711,Z1532,Z2499,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3981,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z902 82),Z1893,Z2946⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3339⟩,⟨⟨Z613,(R Z4135 u115 115),Z613,Z613⟩,(R u92 (R u91 Z1421 91) 92),Z2329,Z3690⟩,⟨Z752,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u59 Z2609 59),Z3909⟩⟩,⟨⟨⟨Z283,Z4003,Z283,Z283⟩,(R Z966 u115 115),(R u98 Z1938 98),Z2998⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3464⟩,⟨⟨Z645,Z4152,Z645,Z645⟩,Z1455,Z2358,Z3764⟩,⟨Z784,(R u98 (R u65 Z1695 65) 98),Z2707,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
