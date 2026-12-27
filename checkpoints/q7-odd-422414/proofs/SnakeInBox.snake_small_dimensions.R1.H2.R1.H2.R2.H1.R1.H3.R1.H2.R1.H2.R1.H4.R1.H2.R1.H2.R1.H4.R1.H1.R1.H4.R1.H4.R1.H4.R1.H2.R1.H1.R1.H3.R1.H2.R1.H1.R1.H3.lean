import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35738222026805) (lf 3326211) (lf 128657222615126)) (node (lf 84628054252200188107210760) (lf 761933) (lf 3490135) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 53332287348809) (lf 113259898847256) (lf 1368103)) (node (lf 35737416572945) (lf 1908841) (lf 119858445107246) (lf 35737416572945))) (node (node (lf 95118293082253) (lf 1441187618913386528) (lf 3490079) (lf 15436914790)) (node (lf 102265185861787) (lf 13893189774) (lf 3309923) (lf 102265185861787)) (node (lf 11879653543) (lf 1558295504352788506) (lf 10469769244) (lf 11879653543)) (node (lf 837769598330101922) (lf 13429720636300764741676) (lf 12482773050) (lf 837769598330101922))) (node (node (lf 1187857) (lf 1745097) (lf 3408183) (lf 16241361010)) (node (lf 53328528793629) (lf 133605361377491) (lf 3252619) (lf 53328528793629)) (node (lf 1417261) (lf 68725987057693) (lf 15369224222) (lf 1417261)) (node (lf 101717107957911) (lf 1990771) (lf 14362001472) (lf 101717107957911))) (node (node (lf 47832447000599) (lf 7047028745) (lf 3178821) (lf 47832447000599)) (node (lf 811043) (lf 16443449557) (lf 10939924496) (lf 811043)) (node (lf 3288719375) (lf 1876195) (lf 14362632278) (lf 3288719375)) (node (lf 101717107875993) (lf 134706483601589) (lf 15705071722) (lf 101717107875993)))) (node (node (node (lf 2617368583) (lf 68723570860085) (lf 3547567) (lf 15369715802)) (node (lf 50029859676187) (lf 14832738507) (lf 3440987) (lf 50029859676187)) (node (lf 100617059377319) (lf 66526963769429) (lf 126454038577176) (lf 100617059377319)) (node (lf 97318524493969) (lf 15638257833) (lf 12214337590) (lf 97318524493969))) (node (node (lf 43432789811215) (lf 614467) (lf 3227941) (lf 16242221170)) (node (lf 1302559) (lf 6510207049) (lf 3342697) (lf 1302559)) (node (lf 8560118009301034123400) (lf 120960977551514) (lf 10469998620) (lf 8560118009301034123400)) (node (lf 4094107701) (lf 1067481769849749676) (lf 119859250413626) (lf 4094107701))) (node (node (lf 3422724115) (lf 118211393167559) (lf 3359035) (lf 3422724115)) (node (lf 53328528793617) (lf 5973385299) (lf 3449251) (lf 53328528793617)) (node (lf 7315267629) (lf 6510321753) (lf 10604216350) (lf 7315267629)) (node (lf 1515577) (lf 1666395641519685682) (lf 1876032) (lf 1515577))) (node (node (lf 30238650327047) (lf 15638143177) (lf 3293509) (lf 30238650327047)) (node (lf 1859747) (lf 12617969311018801217558) (lf 13087408144) (lf 1859747)) (node (lf 11142049619144025096206) (lf 1892455) (lf 1335392) (lf 11142049619144025096206)) (node (lf 32439015923739) (lf 1693419988130267192) (lf 119860592590926) (lf 32439015923739)))) (node (node (node (lf 110511187435657) (lf 68723839311917) (lf 3375385) (lf 14630748250)) (node (lf 32437673615371) (lf 647239) (lf 3318163) (lf 32437673615371)) (node (lf 819750800968704162) (lf 119311441764505) (lf 86871887822876) (lf 819750800968704162)) (node (lf 11879653521) (lf 7315742763) (lf 119858981978166) (lf 11879653521))) (node (node (lf 25840603750407) (lf 1663171) (lf 3309863) (lf 1876092)) (node (lf 1288047087694561294) (lf 1728595) (lf 3285391) (lf 1288047087694561294)) (node (lf 102816082665643) (lf 53332555817037) (lf 102265185058846) (lf 102816082665643)) (node (lf 16443154611) (lf 843855) (lf 126456320278586) (lf 16443154611))) (node (node (lf 5570256915) (lf 963883583378350274) (lf 3522875) (lf 5570256915)) (node (lf 53330676293649) (lf 7852466261) (lf 3219847) (lf 53330676293649)) (node (lf 15906218155) (lf 133606435250403) (lf 12483584058) (lf 15906218155)) (node (lf 35737953558553) (lf 134156727763122) (lf 1015872) (lf 35737953558553))) (node (node (lf 100615985504407) (lf 120410416455883) (lf 3162443) (lf 100615985504407)) (node (lf 1384611) (lf 118211661586583) (lf 9664659472) (lf 1384611)) (node (lf 96768768688270) (lf 6913024071) (lf 15704809578) (lf 96768768688270)) (node (lf 1414162721943142426) (lf 1711436585663037532) (lf 126457662455886) (lf 1414162721943142426)))) (node (node (node (lf 5033287691) (lf 103915929829532) (lf 3391773) (lf 15704342624)) (node (lf 102815008792731) (lf 5302181903) (lf 3490145) (lf 102815008792731)) (node (lf 7046766631) (lf 1794139) (lf 10469507100) (lf 7046766631)) (node (lf 92487031319405306755432466) (lf 129758144315562) (lf 126456051843126) (lf 92487031319405306755432466))) (node (node (lf 113810124972175) (lf 11953940565911115726914) (lf 3211569) (lf 15436054630)) (node (lf 87971601760398) (lf 102157552558725185994768402) (lf 3424627) (lf 87971601760398)) (node (lf 837765199746654370) (lf 68725718605901) (lf 117658348077086) (lf 837765199746654370)) (node (lf 1396146674501828646) (lf 1941737) (lf 12483264570) (lf 1396146674501828646))) (node (node (lf 1237015) (lf 729161) (lf 3440961) (lf 1237015)) (node (lf 1335331) (lf 7852433429) (lf 3539325) (lf 1335331)) (node (lf 26941189349415) (lf 827491) (lf 1335363) (lf 26941189349415)) (node (lf 66524816023605) (lf 66528306159701) (lf 1597536) (lf 66524816023605))) (node (node (lf 117659959230615) (lf 981897982156300482) (lf 3342675) (lf 117659959230615)) (node (lf 1876137) (lf 118761685827734) (lf 100065759117336) (lf 1876137)) (node (lf 35737416622125) (lf 127558852821158) (lf 1015843) (lf 35737416622125)) (node (lf 103366643761306) (lf 3162371) (lf 13825441870) (lf 103366643761306))))) (node (node (node (node (lf 1589410) (lf 35738222026797) (lf 3350935) (lf 14362312790)) (node (lf 7969822190145161576596) (lf 893005) (lf 3539287) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 66526963769431) (lf 119856968712216) (lf 30239724216359)) (node (lf 11215841098488869093392) (lf 66527500755017) (lf 11677728814) (lf 11215841098488869093392))) (node (node (lf 1171471) (lf 1441187618644951072) (lf 3522847) (lf 15704342629)) (node (lf 51131384569877) (lf 13893157006) (lf 3342691) (lf 51131384569877)) (node (lf 11342766217) (lf 120410684874907) (lf 15369207836) (lf 11342766217)) (node (lf 1089971177462849698) (lf 15906726093) (lf 13087752250) (lf 1089971177462849698))) (node (node (lf 792721505079378060) (lf 1026937276964864194) (lf 3424567) (lf 1015928)) (node (lf 35736342749209) (lf 981902380739748034) (lf 3375481) (lf 35736342749209)) (node (lf 3288703019) (lf 105180088500219139439820828) (lf 126454441230366) (lf 3288703019)) (node (lf 101167352135846) (lf 64329148424243) (lf 14630469696) (lf 101167352135846))) (node (node (lf 30238650327059) (lf 14564270279) (lf 3195205) (lf 30238650327059)) (node (lf 1368227) (lf 1761367) (lf 100065222246416) (lf 1368227)) (node (lf 3154468903) (lf 1908965) (lf 14630469667) (lf 3154468903)) (node (lf 101716906541208) (lf 134705476960436) (lf 16241942642) (lf 101716906541208)))) (node (node (node (lf 2617434119) (lf 68723570860077) (lf 3383707) (lf 126458467762266)) (node (lf 50031738724379) (lf 15906480331) (lf 3490139) (lf 50031738724379)) (node (lf 127005338443943) (lf 66526963769417) (lf 128653061865496) (lf 127005338443943)) (node (lf 11879702697) (lf 1049465172316979368) (lf 13087719478) (lf 11879702697))) (node (node (lf 43433863553039) (lf 680003) (lf 3309861) (lf 983141)) (node (lf 17044242358287) (lf 6510206993) (lf 3244397) (lf 17044242358287)) (node (lf 1400875) (lf 120410617757850) (lf 10603487262) (lf 1400875)) (node (lf 3825639445) (lf 876647) (lf 12483035194) (lf 3825639445))) (node (node (lf 1812127763) (lf 127007486189767) (lf 3391803) (lf 1812127763)) (node (lf 53330676293663) (lf 6241820755) (lf 3506553) (lf 53330676293663)) (node (lf 7315365933) (lf 1585320401323098144) (lf 11678277678) (lf 7315365933)) (node (lf 35737953558581) (lf 1666395090623021106) (lf 15435874368) (lf 35737953558581))) (node (node (lf 47830836371463) (lf 1663051) (lf 3342661) (lf 47830836371463)) (node (lf 368675) (lf 1540279456911474710) (lf 113259361976336) (lf 368675)) (node (lf 96218744414351) (lf 7047274595) (lf 15435874339) (lf 96218744414351)) (node (lf 1414163272303001642) (lf 1693419988130136120) (lf 13825212494) (lf 1414163272303001642)))) (node (node (node (lf 109962438312073) (lf 68723839311901) (lf 3490073) (lf 827488)) (node (lf 50029859659787) (lf 647183) (lf 3375457) (lf 50029859659787)) (node (lf 1035927981128999074) (lf 119311441666201) (lf 10940022812) (lf 1035927981128999074)) (node (lf 1466419) (lf 59930565173323) (lf 12214599734) (lf 1466419))) (node (node (lf 43432789794823) (lf 1728707) (lf 3244331) (lf 128658296356966)) (node (lf 1288046537603203086) (lf 63228026200147) (lf 3309935) (lf 1288046537603203086)) (node (lf 129204361732267) (lf 68725987057755) (lf 10603724830) (lf 129204361732267)) (node (lf 16443187381) (lf 843823) (lf 128655343566906) (lf 16443187381))) (node (node (lf 5570453523) (lf 1035945575462789314) (lf 3350935) (lf 5570453523)) (node (lf 88521357631641) (lf 5973385237) (lf 3375485) (lf 88521357631641)) (node (lf 12685025453) (lf 8634112179769926238370) (lf 524323) (lf 12685025453)) (node (lf 66524816023607) (lf 133605831098546) (lf 13826023502) (lf 66524816023607))) (node (node (lf 118208171548823) (lf 129206509478091) (lf 3342667) (lf 118208171548823)) (node (lf 1417379) (lf 118761685926086) (lf 9664692240) (lf 1417379)) (node (lf 96768768655502) (lf 6913024039) (lf 16241680498) (lf 96768768655502)) (node (lf 103916399648923) (lf 1711436585663037500) (lf 128656685744206) (lf 103916399648923)))) (node (node (node (lf 2885902347) (lf 35738222010417) (lf 3359007) (lf 983136)) (node (lf 120407194837147) (lf 113813078204559) (lf 3514795) (lf 120407194837147)) (node (lf 3825606697) (lf 1558296054712647754) (lf 13087506460) (lf 3825606697)) (node (lf 102816619602099) (lf 129207784521898) (lf 128655075131446) (lf 102816619602099))) (node (node (lf 113811198713999) (lf 1646787) (lf 3162419) (lf 133056611369066)) (node (lf 87421510402190) (lf 102158438020455122562727954) (lf 3506547) (lf 87421510402190)) (node (lf 1053937981860438178) (lf 68725718605853) (lf 119857371365406) (lf 1053937981860438178)) (node (lf 1396146674501828630) (lf 1941681) (lf 548928) (lf 1396146674501828630))) (node (node (lf 17044108140563) (lf 860233) (lf 3506497) (lf 17044108140563)) (node (lf 319523) (lf 14564368595) (lf 3383707) (lf 319523)) (node (lf 3288719403) (lf 860261) (lf 1597603) (lf 3288719403)) (node (lf 66524816023593) (lf 66528306159669) (lf 1876163) (lf 66524816023593))) (node (node (lf 117659959279767) (lf 1679437) (lf 3359063) (lf 117659959279767)) (node (lf 1876141) (lf 118211594469526) (lf 102264782405656) (lf 1876141)) (node (lf 35737416622121) (lf 1044962122311188646) (lf 1335420) (lf 35737416622121)) (node (lf 846779546229620890) (lf 3187075) (lf 14362124374) (lf 846779546229620890))))) (node (node (node (node (lf 1006706695) (lf 35738222026781) (lf 3449251) (lf 14630518874)) (node (lf 1269787) (lf 630797) (lf 3359067) (lf 1269787)) (node (lf 56628540153895) (lf 53332287348761) (lf 10201333784) (lf 56628540153895)) (node (lf 97318524526737) (lf 66527500754985) (lf 11677925422) (lf 97318524526737))) (node (node (lf 17043571204103) (lf 1597507) (lf 3178789) (lf 15705350250)) (node (lf 85837127663781805736280084) (lf 113813011087502) (lf 3211625) (lf 85837127663781805736280084)) (node (lf 15637749927) (lf 120960977617098) (lf 126454307012636) (lf 15637749927)) (node (lf 1089973376486105250) (lf 15906726061) (lf 113262180548666) (lf 1089973376486105250))) (node (node (lf 792721505079378056) (lf 1630279) (lf 3506487) (lf 792721505079378056)) (node (lf 53328528793625) (lf 1089990970954113218) (lf 3408249) (lf 53328528793625)) (node (lf 7315234859) (lf 121510733455517) (lf 128653464518686) (lf 7315234859)) (node (lf 101167352037526) (lf 1666395641519816786) (lf 786496) (lf 101167352037526))) (node (node (lf 47830836371475) (lf 15638012103) (lf 3227973) (lf 47830836371475)) (node (lf 1400995) (lf 48934106587159) (lf 102264245534736) (lf 1400995)) (node (lf 3154468879) (lf 1941733) (lf 14631067738) (lf 3154468879)) (node (lf 1531963) (lf 66528305946681) (lf 1597560) (lf 1531963)))) (node (node (node (lf 4764917767) (lf 68723570860061) (lf 3178773) (lf 128657491050586)) (node (lf 32437673615379) (lf 1695823) (lf 3539291) (lf 32437673615379)) (node (lf 127005875314855) (lf 66526963769369) (lf 10201530392) (lf 127005875314855)) (node (lf 11879702673) (lf 1925227) (lf 113261912113206) (lf 11879702673))) (node (node (lf 25840603750411) (lf 811075) (lf 3326245) (lf 1876088)) (node (lf 1288047087694594070) (lf 6510190609) (lf 3309933) (lf 1288047087694594070)) (node (lf 58827831894059) (lf 1810525) (lf 10940039198) (lf 58827831894059)) (node (lf 12416622771) (lf 876623) (lf 12483076154) (lf 12416622771))) (node (node (lf 5570224147) (lf 127008023060679) (lf 3440955) (lf 5570224147)) (node (lf 53330676293661) (lf 7852433491) (lf 3539321) (lf 53330676293661)) (node (lf 11879686315) (lf 1859683) (lf 12215148598) (lf 11879686315)) (node (lf 66524279136309) (lf 134156727894226) (lf 15704342592) (lf 66524279136309))) (node (node (lf 47832447049751) (lf 50033081278475) (lf 3162439) (lf 47832447049751)) (node (lf 368681) (lf 1540279456911376406) (lf 9664462864) (lf 368681)) (node (lf 96768768688294) (lf 57731273482279) (lf 15436374118) (lf 96768768688294)) (node (lf 1414163272303001626) (lf 1693419987324829752) (lf 13825253454) (lf 1414163272303001626)))) (node (node (node (lf 1812062219) (lf 68723570745373) (lf 3522841) (lf 1876064)) (node (lf 50031738740763) (lf 5302214727) (lf 3408225) (lf 50031738740763)) (node (lf 1384489) (lf 119311374647496) (lf 100066027552796) (lf 1384489)) (node (lf 63225878470707) (lf 129758144512202) (lf 12214640694) (lf 63225878470707))) (node (node (lf 43433863667727) (lf 1859779) (lf 3309867) (lf 133056342933606)) (node (lf 87971601793174) (lf 63228026216531) (lf 3359091) (lf 87971601793174)) (node (lf 129205167038635) (lf 53332555816989) (lf 13087522846) (lf 129205167038635)) (node (lf 16443220149) (lf 647215) (lf 133053390143546) (lf 16443220149))) (node (node (lf 10182981059645553156114) (lf 598087) (lf 3375425) (lf 10182981059645553156114)) (node (lf 88521357631633) (lf 7852499029) (lf 3391869) (lf 88521357631633)) (node (lf 15906250925) (lf 8929260084949279064226) (lf 1335360) (lf 15906250925)) (node (lf 66524279136297) (lf 2007157) (lf 14362894422) (lf 66524279136297))) (node (node (lf 118209782161559) (lf 129207314784459) (lf 3162451) (lf 118209782161559)) (node (lf 1482915) (lf 118761685926038) (lf 86871619387416) (lf 1482915)) (node (lf 96218677297294) (lf 128108608413863) (lf 983075) (lf 96218677297294)) (node (lf 103366643826858) (lf 1711436585662906428) (lf 133054732320846) (lf 103366643826858)))) (node (node (node (lf 5033385995) (lf 1441187618913452080) (lf 3408159) (lf 1015904)) (node (lf 120409073885339) (lf 13893189830) (lf 3539297) (lf 120409073885339)) (node (lf 7046832169) (lf 1558296054712647706) (lf 113260167282716) (lf 7046832169)) (node (lf 133603213615283) (lf 1941613) (lf 12214796342) (lf 133603213615283))) (node (node (lf 113811198828687) (lf 1745091) (lf 3309875) (lf 15704457322)) (node (lf 1318945) (lf 120410953392339) (lf 3539315) (lf 1318945)) (node (lf 1053944578930204834) (lf 68725987057749) (lf 10603986974) (lf 1053944578930204834)) (node (lf 1396146674501730326) (lf 1908913) (lf 1597504) (lf 1396146674501730326))) (node (node (lf 30238650343447) (lf 598025) (lf 3522881) (lf 30238650343447)) (node (lf 352291) (lf 16443416787) (lf 85771570872336) (lf 352291)) (node (lf 26941189316623) (lf 893029) (lf 13825064995) (lf 26941189316623)) (node (lf 66524816023577) (lf 112434528969722038816768052) (lf 15435874371) (lf 66524816023577))) (node (node (lf 1253401) (lf 630859) (lf 3408215) (lf 1253401)) (node (lf 1876149) (lf 1777753) (lf 10201071640) (lf 1876149)) (node (lf 35737416622097) (lf 127558852591782) (lf 11677466670) (lf 35737416622097)) (node (lf 102816283967642) (lf 3227907) (lf 15369683030) (lf 102816283967642))))) (node (node (node (node (lf 2617319431) (lf 68723839311931) (lf 3514795) (lf 14630559834)) (node (lf 32437673631771) (lf 7315628109) (lf 3391835) (lf 32437673631771)) (node (lf 88859811084653856798556166) (lf 66526426882121) (lf 15369175064) (lf 88859811084653856798556166)) (node (lf 11879702701) (lf 13282128667113555558440) (lf 102266795671606) (lf 11879702701))) (node (node (lf 25840603766799) (lf 581699) (lf 3195173) (lf 16241279077)) (node (lf 85837127663781805736280076) (lf 6510207053) (lf 3309929) (lf 85837127663781805736280076)) (node (lf 12416589993) (lf 120960977617050) (lf 10469965852) (lf 12416589993)) (node (lf 7852171315) (lf 15906480301) (lf 117660227125306) (lf 7852171315))) (node (node (lf 1812111379) (lf 98531217785703672605851654) (lf 3522871) (lf 1812111379)) (node (lf 35736342749201) (lf 1744981) (lf 3424633) (lf 35736342749201)) (node (lf 3288702989) (lf 121510733389981) (lf 10604183582) (lf 3288702989)) (node (lf 100617260679318) (lf 1666395641519816754) (lf 827456) (lf 100617260679318))) (node (node (lf 47832446984211) (lf 13490512009) (lf 3260741) (lf 47832446984211)) (node (lf 1466531) (lf 1540279456911474758) (lf 9664200720) (lf 1466531)) (node (lf 3154436111) (lf 2007269) (lf 786467) (lf 3154436111)) (node (lf 33539064422427) (lf 1693419988130267224) (lf 1597564) (lf 33539064422427)))) (node (node (node (lf 92919001391241) (lf 68723839311925) (lf 3277077) (lf 14630715482)) (node (lf 50029859659795) (lf 647243) (lf 3244381) (lf 50029859659795)) (node (lf 127005875364007) (lf 66526426767385) (lf 10201563160) (lf 127005875364007)) (node (lf 11879686289) (lf 7315742795) (lf 117659958689846) (lf 11879686289))) (node (node (lf 43432789794827) (lf 1630403) (lf 3162407) (lf 1015909)) (node (lf 1288047087694594062) (lf 6510157841) (lf 3211631) (lf 1288047087694594062)) (node (lf 90068884478223274941366282) (lf 53332555817045) (lf 100066161770526) (lf 90068884478223274941366282)) (node (lf 12685058227) (lf 876591) (lf 15369453626) (lf 12685058227))) (node (node (lf 3422773267) (lf 127008023109831) (lf 3506491) (lf 3422773267)) (node (lf 53330676293657) (lf 6241853525) (lf 3187075) (lf 53330676293657)) (node (lf 12684992683) (lf 106993846205060452603936802) (lf 12482723875) (lf 12684992683)) (node (lf 35737953558569) (lf 134156727894194) (lf 983104) (lf 35737953558569))) (node (node (lf 47832446984199) (lf 99740291179273090748661770) (lf 3342663) (lf 47832446984199)) (node (lf 10773348927599370633250) (lf 1540278906820018198) (lf 15369109520) (lf 10773348927599370633250)) (node (lf 792729753094504590) (lf 7047274535) (lf 15704342563) (lf 792729753094504590)) (node (lf 1414163272302936090) (lf 68727329235005) (lf 15369617486) (lf 1414163272302936090)))) (node (node (node (lf 2885804043) (lf 103916399599773) (lf 3244315) (lf 15435874400)) (node (lf 85232590957988797898440714) (lf 5302214671) (lf 3440993) (lf 85232590957988797898440714)) (node (lf 3288670247) (lf 119311240331416) (lf 102265050841116) (lf 3288670247)) (node (lf 63225610002451) (lf 129758144512170) (lf 15369420854) (lf 63225610002451))) (node (node (lf 96217938927759) (lf 630857) (lf 3359023) (lf 15436021862)) (node (lf 87971601793166) (lf 63228026183699) (lf 3391859) (lf 87971601793166)) (node (lf 129205167055019) (lf 68725718605909) (lf 113260301500446) (lf 129205167055019)) (node (lf 1499191) (lf 1648375744579616814) (lf 12483231802) (lf 1499191))) (node (node (lf 99516339658901) (lf 5973286983) (lf 3408193) (lf 99516339658901)) (node (lf 88521357598865) (lf 6241820693) (lf 3416479) (lf 88521357598865)) (node (lf 1433647) (lf 8929278099347788546210) (lf 1597475) (lf 1433647)) (node (lf 66524279136281) (lf 68727597867123) (lf 14631329882) (lf 66524279136281))) (node (node (lf 118209782210711) (lf 129207314800843) (lf 3277139) (lf 118209782210711)) (node (lf 1417385) (lf 972895731106496662) (lf 10939990040) (lf 1417385)) (node (lf 1450033) (lf 127558852821190) (lf 1335416) (lf 1450033)) (node (lf 103366643826842) (lf 1711436585126035516) (lf 13825409102) (lf 103366643826842)))) (node (node (node (lf 5033517067) (lf 1441187618913452064) (lf 3440927) (lf 15435874405)) (node (lf 120409073901723) (lf 113813011087502) (lf 3162467) (lf 120409073901723)) (node (lf 7046897705) (lf 1558296054712582170) (lf 119857237147676) (lf 7046897705)) (node (lf 133603213631667) (lf 68726792478765) (lf 12214829110) (lf 133603213631667))) (node (node (lf 113260302041231) (lf 1679561) (lf 3359031) (lf 15704490090)) (node (lf 35736342749213) (lf 133605092925651) (lf 3309941) (lf 35736342749213)) (node (lf 1053944579064422562) (lf 68725987057741) (lf 10604027934) (lf 1053944579064422562)) (node (lf 1396146124410372118) (lf 15839592624) (lf 13825065024) (lf 1396146124410372118))) (node (node (lf 30238247673863) (lf 7047159881) (lf 3547567) (lf 30238247673863)) (node (lf 417827) (lf 14832836821) (lf 86871082516496) (lf 417827)) (node (lf 3288719399) (lf 958565) (lf 13825761358) (lf 3288719399)) (node (lf 101717107974297) (lf 112434676543674628493180980) (lf 15436636262) (lf 101717107974297))) (node (node (lf 84628054252200188107210772) (lf 7315497035) (lf 3424599) (lf 84628054252200188107210772)) (node (lf 1026919682631073954) (lf 53332287348821) (lf 13087473688) (lf 1026919682631073954)) (node (lf 35737416605713) (lf 127008761233574) (lf 13087653934) (lf 35737416605713)) (node (lf 1548349) (lf 3293443) (lf 126458199326806) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x115420dc4db0835 0x1422323c0ad0c8b 0x136c22a4509861a 0x192e32282208c93) (w 0x1172326c0950159 0x142430b445d8812 0x101c22d45098c6e 0x131a327c4210446)) (q (w 0x194e22c86518992 0x90a32ac35106ed 0x136c21b43138626 0x195e2648496886f) (w 0x106c24944c7898e 0x196e26d84c28cb3 0x10aa224c4db0891 0x197607784690922))) (q (q (w 0x196c21f465f8472 0x198613b83248cb7 0xc92331c24f0539 0x15c400146658582) (w 0x101c26545718bc2 0x108e20484228ccf 0xe5a334c095015e 0x4dc0ba466b8256)) (q (w 0x19be036864c8cdb 0xa8a338c2450545 0x25405746738072 0x32c06384ec8ceb) (w 0x19e607380028cef 0x6e221dc4cf0875 0x81c10e467b83a6 0x19f60d983e2843b)))) (q (q (q (w 0x19fe062805d0161 0x1152340c1ad0341 0x87c0f586838892 0x1192342c0cb040e) (w 0xd0c11c848f0982 0x119608783788687 0x123e11086450161 0x1a1e26a84d70929)) (q (w 0xa344c03d016d 0x134a345c5d50ac2 0x126c24c468d8816 0x110a347c45b0933) (w 0x110e0de8405880a 0x1a4626a84d708ad 0x124c349c4db0909 0x1a5e203844e8d2b))) (q (q (w 0x1074225c4d70895 0x1a5e34b848a8d33 0x15462d185510005 0x15962eb85650005) (w 0x1a6e2bd85e70005 0x15562de85550005 0x15a62b485d90005 0xc92189c3110625)) (q (w 0x10fa34ec2310466 0x199c1f5443f89b6 0x1a7e32983ea8ccf 0x7b2350c43f08a9) (w 0x101c22246a38326 0x1a9e21081bd0d4b 0x107c354c4c908fd 0x11ea356c2ed0d57))))) (q (q (q (q (w 0x101420f46af89b6 0x162c2a680028d63 0x199e33384808a9b 0x1672359c10f038d) (w 0x163e2c9858f0606 0x108226ac4d709a9 0x192423d4407880e 0x17140e9861a8843)) (q (w 0xf40b8447b8b26 0x17f42b080fe8c93 0x17f623082388ac3 0x15ee318857b01fd) (w 0x100e07784030859 0x6ae11c81ab0cb9 0x10b61b08367079d 0x71a318c68f0441))) (q (q (w 0xbea32ec0e301ce 0x2ea35ac22f0466 0x135c24346b7807a 0xa8a35dc47d0d73) (w 0x8bc12946bd849e 0x1afe087837c84a7 0x14da360c10f02e9 0x1512361c5430762)) (q (w 0x14a2362c537075a 0x16fa363c207040a 0x15f62be86c9876a 0x1b2e117823506fd) (w 0xa366c64f0161 0xa2a5c54b0afe 0xa2bfc6b50cba 0xf322afc5d30abe)))) (q (q (q (w 0xefa32ec36106ce 0xebc30c43a7874e 0x18122c1c5830d9f 0xcee290861d0676) (w 0x12e2368c17d0445 0x132622684b98992 0x115426dc4db0969 0x2d606980b48da7)) (q (w 0x8c414e46d580e6 0x1a4410f46d7845e 0x135c22046d987ea 0x1a3425a46db896e) (w 0xea61b283a8896b 0x7b2346c4d50989 0xfe236ec21f0d06 0xe041f446df899e))) (q (q (w 0xf661ec83ea8dc3 0x151a371c30d07d5 0x135c25b46e587ae 0x18f40e985cc896f) (w 0x1b9637285488dcf 0xfe61fd83f90001 0xfb21fdc3d70791 0x4f2374c1bd0cb6)) (q (w 0x74c286413d829a 0x1a0c0f746eb83a2 0x16dc09685848ddb 0x10262048450825b) (w 0x1b8a228c2770729 0xd841aa458583ae 0x1124269435581d2 0x1bbe13b82a08dc7)))))) (q (q (q (q (q (w 0x1792378c1d30a65 0xa72379c5bd03a6 0x54c0b846f58492 0x4840b8414f829e) (w 0x1bde0ca81ec82a7 0x1be611882330655 0x11c223ac4cf08e9 0xf5c2fc4471899e)) (q (w 0x1bf62f280028df7 0xcaa37fc03d0a95 0xe041bd470184ee 0x1c0e08081bc86f7) (w 0xbe2382c1d70b9d 0xb0419547078492 0x1c2e10685188e13 0xa8216fc2df0485))) (q (q (w 0xf4152470d807a 0x13fc27b8002854b 0x102c26983f689ef 0x436f84608817) (w 0x3c400144618472 0x1b7e0e481c281e3 0xd2a1a9c36106a5 0x9dc14e46318c62)) (q (w 0x2b432c834a8e1f 0xcac14483268cb3 0x1c4626b841c8513 0x31c0f68699015d) (w 0x1ac40584713840e 0x84c10f47158376 0x1a7e34f821e8e2f 0x102e18d840b0909)))) (q (q (q (w 0x121a009c2670025 0x21c05642678e22 0x90c15e8278890b 0x93c17d44878462) (w 0x1c66199831e8e23 0xd2a0a9c15302e9 0x11ca34ac31d0d2a 0x4137840108a6)) (q (w 0x35e06b80b888e7 0x2da38dc19f079d 0x1a94240471d8136 0x1c7e35881ba8d4b) (w 0x11fe23f86570695 0x195e17586ab0161 0x1ab603686ad0159 0x1c86086838906f1))) (q (q (w 0xfda235c46b0471 0x1a1c1f847238d22 0x120624d84808e4b 0x1c5a393c4d307e1) (w 0x111a38bc49d08ba 0x1b4056444788be 0x11a424884be8e53 0xbaa1efc23907be)) (q (w 0x7da395c4970d52 0x25418f41b5836a 0xbec03a831683ef 0x11a411c431785e6) (w 0xf4c0d883e288d3 0x126c245472d879a 0x1cbe03681ba8917 0x87a38bc7170695))))) (q (q (q (q (w 0x1b8c1fa46538ca6 0xd5611a83548e63 0x6921a9c0e906a5 0x38c08841a581ce) (w 0xb0e11982c28223 0x9421abc0e906ad 0x39c0d14251845e 0x4e607281388347)) (q (w 0x9e209dc0e50275 0x8cc16242798462 0x44e0718112858b 0x19f20d0c0e70341) (w 0xd9c1f1467d86ce 0x4fe072813e87c7 0x1a021c5c3630715 0x39409e40e781ce))) (q (q (w 0x4be06e812e827b 0x9ba1c3c35b070d 0xd7c1ee426f8452 0x66606f819887bb) (w 0xaea1d0c35d0741 0x8ac15c42bb8456 0x41e06d81068573 0xd3a113c227048d)) (q (w 0x15dc37e40e181c2 0x3960728002848f 0xa1a7c22908e5 0xffc00040f381e6) (w 0x1006200800087ff 0x3ba000c3fd0001 0x109c07743fd884a 0x109e21480ee884b)))) (q (q (q (w 0x8e2077c42b01dd 0x119c11c442988c6 0x10ae25783b68473 0x10621dbc4b3076d) (w 0x126c209441989ae 0x105622f84148827 0x11b222fc4cf093d 0x133c2174463899e)) (q (w 0x10962688424885f 0x2214c4d10851 0x130421340018982 0x8e62588238884f) (w 0x11a21ffc49107fd 0x114c20044678922 0x38e07180028803 0xa07ac0f50005))) (q (q (w 0x36400140e981d2 0x114e2ac800281b3 0xa234c52d0005 0x15cc001446d8ada) (w 0x1246289800288e7 0x3fa001c4e10005 0x8b407040ff8ab6 0x8d41a940e186b2)) (q (w 0xd4e1b08356845b 0x362074c23501d1 0x89422940d98aae 0x3fe2ed80fe844b) (w 0x11b21abc53508d1 0x178c23944538bbe 0x11b628d849088d3 0x39a001c4e90005))))))) (q (q (q (q (q (q (w 0x1b8c1f940e78382 0x11ce102821e8383 0xe0e1c183850cbd 0xf4a1c2c3ff0879) (w 0x2da16ec3cf05ba 0x99c190443d810a 0x1ac03284008923 0x84420140658162)) (q (w 0x126e20084a280d7 0xfc224fc2b107a1 0x135418d83c50726 0xe8423384ac8727) (w 0x10942528386895b 0x126e24d80e0894b 0xd3a257c3710789 0x13541f9427f84fe))) (q (q (w 0x12ce04287288963 0x1222260c2b105e9 0x33431844cf8972 0x135e08f838689a3) (w 0x87a270c07305e9 0x12ac1d04513819e 0x12ae1a8872c8743 0xdf228dc3510729)) (q (w 0x13415d437d849a 0xfaa026c2e705da 0xae226bc3e709ae 0x14e1e383c500a6) (w 0xfd415cc6870695 0x87c347834a8a5b 0x3e00781288aaf 0xde2094c431020d)))) (q (q (q (w 0xd2a2acc37f04ca 0x814268455b8e56 0x7e40d781a289a3 0x21435141a383fa) (w 0xb9a2b6c32707a2 0xd1412145738562 0x10cc0974345868e 0x6b40d24347884e)) (q (w 0x87a0d2c1c7038a 0x81c1104433840e 0x178e139829c8aef 0x198a32fc24f06ed) (w 0x8dc113427184e2 0x12c200834f08de 0xc6c18e800d003a 0x4e21a7c2eb05ce))) (q (q (w 0x109421c468182a2 0x11c413741838306 0xd1419444258bfa 0xb9c00682268873) (w 0xad41a7400d85d6 0x1a8e125829c869f 0xfd237ec2770cc5 0xf5c1fa46878d0e)) (q (w 0x131e263834a8e57 0xf72399c06d0161 0xd3a1eec467097e 0xd2c24986af0d26) (w 0x36231800c869f 0xb9a231c2b505d5 0xf5c34f44bf856a 0xa7412284be8e6b))))) (q (q (q (q (w 0xc6c35d82ee8e6f 0x1cee34b81ee8e73 0x1c5239ec1930385 0xae41f8473f80ba) (w 0x1d0e03880b88e83 0x16323a2c0390171 0xeb42c647478556 0xb4c0d547498b36)) (q (w 0x29408d8147050a 0xd0438b40a5814e 0x51e0ee859c814f 0x7f20d5c74709c5) (w 0xd441cd4285826e 0x1c5e10683f685a7 0x155a391c7230aed 0x10022abc30d03ba))) (q (q (w 0x87a3a3c08d0122 0xff20ecc1d9041e 0x15da3a5c17902f6 0xffa376c2070dda) (w 0x3ba047c08f0126 0x7f20bcc17902f6 0xf320d7c1f9035e 0xb861a882e105b6)) (q (w 0x1d360a9811302e9 0x5d23a7c39107e5 0x1a1a09ec173027a 0x81c39a468787ae) (w 0x1d4e01e82a28ea3 0x1aee19086bb05cd 0xe6c1cb828b04f1 0x1d56092811284f3)))) (q (q (q (w 0xdfc1c081010dd1 0x6c40d046e986ee 0xf4a3abc3d3079a 0x6c616083cd0362) (w 0xb040d881a107a5 0x71608781c48363 0x1d6607280e302e9 0xa9611782310549)) (q (w 0xddc1bf81250221 0xe6c34083948223 0x1a06127837e824b 0xa7e1178231053d) (w 0xe6a3adc24f0221 0x13241e4475d84ee 0x1d7e0ca83c88993 0x18823b0c1950371))) (q (q (w 0x1d8e1b083630cbe 0x996134826505f1 0x15da3b2c24d05f1 0x19e40e1476782fa) (w 0x1a3634683f28ed3 0x1dae1cb828b0735 0xae015803509bd 0xac29b802709d5)) (q (w 0x1db603682ea8057 0x171429980c909cd 0x139e1a0834a8193 0x1c521d2c3a5072d) (w 0x38c0b6476f80da 0x169415584e48ee3 0x1a3634683e88ee7 0x19f61e782dd0cf9)))))) (q (q (q (q (q (w 0xfaa25ac4b50e55 0x156412844c7898e 0x1dde1a8837e8eeb 0x13942d582ab0b49) (w 0x4c40a781f889cb 0xccc19a8528829f 0x1dee01b80028ef3 0x1a523bec3d7098d)) (q (w 0xaac278477f8666 0x147c1a086108f03 0x1bec2fa451f8ef2 0x11fe23f84628df7) (w 0x127a13cc13704f1 0x147c19d449f87aa 0xe9609983a48677 0x195228fc3330a75))) (q (q (w 0x1a2a134c26904c6 0xa942af457f8afe 0x34429e477981c6 0xd4a26fc67709be) (w 0x8cc0714353846a 0x1de03b868a8cef 0x1cb2064c4df0191 0xd7c1ee44df8cba)) (q (w 0x8a6114842487bb 0x19e21c1c35b0705 0x33c2ab442581fe 0xb741f183ce8aaf) (w 0x12fc1eb8666879f 0x199e196832687c7 0x1d5232ac2510ca9 0xaac279437586ea)))) (q (q (q (w 0x14723aac5f90e5b 0x17da26ec4dd0556 0xec15147838556 0x1e1e09c83968f0b) (w 0x1d623c4c0e30ed1 0x1dd41bf478b81fe 0x1e3601f81728eeb 0xea23c7c13302d9)) (q (w 0x67c33e428b8516 0x1e4615a83c48753 0x1a6c3c9c3d708d1 0x66c2124795848e) (w 0x1e6616083cc8f2f 0x1e5a3cdc18d02e1 0x7e60fe81f9042e 0xbec35a826305bd))) (q (q (w 0x9141bd421785ea 0x70e08781c284c7 0xfd216fc2b10ccd 0xd2a17dc31d093e) (w 0x6540dd437b8d0e 0x6d60da871a893f 0x21415884c903e1 0x18ca192c329064a)) (q (w 0x107a264c3b3075e 0x4ac0b646678972 0x85c19346878202 0x6f210bc2c10512) (w 0x6c097428980da 0x1d7a3cec1eb03da 0xebc2f9475f856a 0x8f426f479f876a))))) (q (q (q (q (w 0x1e6a26fc2350466 0x1cec18f47a1806e 0x1e8e19e84668e77 0x1aa3d2c0e50735) (w 0xcf4235406b841e 0x43c3b447a7867e 0x1e8e19f87a28ed3 0x100a3d4c00b020d)) (q (w 0xf120e6c1d5039a 0x12c422b47ab8562 0x18041d585fe8963 0x43c0e4873c8c03) (w 0x1eb604883f88e7b 0xe621d0c4270741 0xb0a1d1c3a304e6 0xbea16ec3d305ba))) (q (q (w 0xfe217dc4d50d72 0x4ac0b7442780d2 0x10bc1fe416f8046 0x115422486f6885f) (w 0x1ec622586f68f5f 0x6e23d9c2770249 0x1eb2081c1d50206 0x18c21347ad811a)) (q (w 0xff422f80e0884f 0x3841ed83c68f6b 0xe6a3dbc4a101de 0xb41ff43238646) (w 0x5541cc47b98062 0x840214155829a 0x10e0e985148043 0x66228ac3030f05)))) (q (q (q (w 0xccc3074385870a 0xfbc1f547838c86 0x15c21f7c4c3043e 0xd2a3ddc4530756) (w 0x105c04b45158a2a 0xa0c1fb40018002 0x25e0e5817908ce 0x4040ae81730a95)) (q (w 0xe120aec1770046 0x1ca2027c0df009e 0xfd206fc06d0e3e 0x9c24743858666) (w 0x1c7e109851c882f 0x105a3dec1010cd9 0xc0c278441782fa 0x1d5228ac5150696))) (q (q (w 0x137628a84dd0682 0x11fa044c0890cb1 0x6140b8447f8666 0x1bac0a384f88a2b) (w 0x1bac38284fc828f 0x19661d6850a89f3 0x22207fc0ff01c9 0x19743144089866a)) (q (w 0x147e28f8548866b 0x11540f7815b0441 0x56e20e841b0896 0x19d40b081650dd9) (w 0x56e103809502b6 0x18a611a822f06ed 0x8232ec6a10511 0x19741114021831e)))))))) (q (q (q (q (q (q (q (w 0x110a32ec0cb031f 0x18f2221c41f02be 0x8bc088412d825a 0xaa43d346ed846a) (w 0x74c18183ec8e0b 0x10e02185268f7f 0x1f062c681d30bed 0x1f0e2a681d3048d)) (q (w 0xf2a28ec0cd0a39 0x18323e2c195056a 0x14623e3c63f0666 0x53407f47c98182) (w 0x1f2e21282dc829b 0x121216dc2db0629 0x31427e43158182 0x33c27a44858196))) (q (q (w 0x3a43e544f58196 0x140418685f68f97 0xb4c0a8851a8f9b 0x190c1a085268a37) (w 0x18d4199834e8f9f 0x182c31c856b0bba 0x16e404a86108bbb 0xd04106837a8fa3)) (q (w 0x1f5601e83568fa7 0x6d23ebc07109ed 0xd74256419b8336 0xe861ae83a0836b) (w 0x10e2063c0c7082d 0xd441e644178df2 0x2260608088879b 0x3fa053c0cd014d)))) (q (q (q (w 0x12dc1c940c182a2 0xc0c2d541518d72 0x1b2c3b443938b4e 0xeac31c4439821e) (w 0xeac31a44ad8c7e 0xec42f545a78c76 0xec42fc463b8c2e 0x1e4e3c983f28ed3)) (q (w 0x180e30e83030c05 0x16c23ecc3330695 0x18323edc5b30756 0xc5a3eec60b0756) (w 0x182a11ec22f047a 0x21c0f643178666 0x13023f0c20d0fbf 0xeb42f844c185fa))) (q (q (w 0x1da63b486388fc7 0x158412383030ad1 0xac419686608fcb 0xe4e1c985b68fcf) (w 0x8ee11d82330479 0x8f624284f50a65 0x13d62aa80d10ef5 0xf3a3bdc0cf09ed)) (q (w 0x13d405c419b8336 0x15fa3f4c0bd00e2 0xea43c4457f80ea 0x35a3f5c4df01d2) (w 0xae41c240d7806e 0xa943ac47ed8666 0x1fc603a868a8fdf 0x11b23f9c07106ad))))) (q (q (q (q (w 0xcb42ad47f58132 0xcae19583290562 0xbf418182f50d15 0x1f263e485328ab7) (w 0x13da3fbc7f109ed 0xb3411447f38fe6 0x13da166c31f063a 0x19c435d457f8afe)) (q (w 0x78a338c2a104d6 0x1e2407880f500fa 0xb8e171823b0afe 0x1f2406680cb0a21) (w 0x16fc06585368aff 0x172c06585428d77 0x155406583568f93 0x15543f4877a8ff3))) (q (q (w 0x16061d985808fd3 0x17323fdc3ab0a89 0x17723fec5cb0756 0xed41d785ff0606) (w 0x17762a582e30766 0x7f41cd82310cf1 0xdc431945ff826e 0x136c0a884bf078a)) (q (w 0xd2c24984950d5e 0x169c19983d7056a 0x18020a8c601095a 0xd542ff81510606) (w 0xccc3be41518bba 0x546171815086e3 0x7f409b822d0335 0xecc31c419b833e)))) (q (q (q (w 0x5463f58150833f 0x8b60a885810c15 0xd5411685ff0fb9 0x66c2c0422d82a2) (w 0x5460a8860b045a 0x1fb20cdc3b30b61 0x114a116c3d7040e 0x169e2a585818766)) (q (w 0x3a407a8679079d 0x11a4116869a8bbb 0x19c2116c5550aa2 0xc0c11646018046) (w 0x54617181510d16 0x19d2116c4df0bb9 0x8b40a844918922 0x62c084816c82a3))) (q (q (w 0x5460a885648213 0x169a338c3b30a95 0x17fe1aa87bb0bfe 0xca41ce832d0e81) (w 0xec42d24741872a 0xec42af45b18b62 0xf5c3a0827708a6 0xcb415c87928e83)) (q (w 0x9dc1ca8329073a 0x18d410383b10bea 0x1eec1aa87410b6a 0x5442ff869b0aaa) (w 0xc0c171868a8573 0x1be42ee42b98572 0x18ca0a8c1510572 0xad43bf42b98fc6)))))) (q (q (q (q (q (w 0x1594234869b0d16 0xc0c34545b5810a 0x16d60a882e30b6a 0x84c1a0830306f5) (w 0x11a434d85550d16 0x16d404e846d05c6 0x1a743d242e382a2 0x157c19682770beb)) (q (w 0x81c1eb83b10a5a 0x11a434d855508a6 0xc8a296c3550aa2 0x1fdc11d855b01ca) (w 0x14b4181830d0d16 0x5443dd82e30b6a 0xec42f9415186aa 0x150a11dc2b90756))) (q (q (w 0x8b40a842b98ff6 0x8b61d987c882a3 0xb8e2aa80cd0fe9 0xc3f987450abd) (w 0x114c06880cf0762 0x54405480bd0aaa 0xc8c116854a8647 0x334236422d82a2)) (q (w 0x4600882528647 0x1fe2129c03b0f35 0x54611681510fd2 0x8b62a080cb0b91) (w 0x18f2296c151048d 0xf43f745438756 0x8cc11782f28ab7 0x71c03881e28b6b)))) (q (q (q (w 0x3c407186790f12 0x3a434045c981ea 0x1b4c1e245ff81c6 0x18d603980d68c67) (w 0x1a7611a82330ead 0xc7227cc4f90b11 0xa427946d3812a 0x193413386d28e83)) (q (w 0x1d163aa861c84cf 0x173235dc6bb0bd5 0x1df62a286190196 0x17323bfc79f0a95) (w 0xec42e54793875a 0x1e4e3c985be8f37 0x183630683ad0bd1 0x18fa3cdc79b0b7d))) (q (q (w 0x10f23d2c5f9075a 0xe6221ec0d5006e 0x2fc29e43998256 0x2fe2bf85c50a42) (w 0x14862f583ad0c31 0x2b22bfc18d02e5 0x14742df46a78d4e 0x1c7e38f85f88a3b)) (q (w 0x1f8e2d283ad0b65 0x1fa633c80e503e9 0x1dc23f5c3b50a95 0x17aa3f7c22302ee) (w 0x32c2a3451d8a3a 0x1b3429b47f38c36 0x1bec2fb47f58b7e 0x17dc1d6863c8df7))))) (q (q (q (q (w 0x7b4371872a8fef 0x1fee14980ae8dc7 0xa3c18f848d0846 0x7240c986dc8fff) (w 0x71e08781c5038e 0xbba045c08b0e75 0x1ae418e46ab8d56 0x4cc1a946dd883a)) (q (w 0x6160c2816d0eea 0x2ba205c1ff0815 0x2740fc4775810e 0xb2c028846083f3) (w 0xb5c023846080a3 0xe240f0800e8597 0x11c056400f821a 0x1aa023c05b00fe))) (q (q (w 0x118c2e1405b822e 0x7860a885ce821b 0xc6a16bc1370e99 0xdfa230c47d0d72) (w 0xef41bc447d821e 0x2ce35580b2877b 0x12420a3c14709f1 0x4dc3f74491812a)) (q (w 0x20063e085be89f3 0x2ba099c1330a29 0x44c0b645158c9e 0x129608e84a48c9f) (w 0x1db424f83e50ebd 0x1aa4246844700da 0xf9615a84890972 0x1c5c0f7839d0731)))) (q (q (q (w 0xc04235420d841a 0x191c10f439985fe 0x191e103873a8913 0x118625f82b508c1) (w 0x1c5e2db81d30b41 0x7aa242c4850b89 0x1cee22584d50e9e 0x1a9617686a5093d)) (q (w 0x1d3e24f86a10865 0xbb417782c90575 0x5c4090866c8577 0x2f405c4121826e) (w 0x1b4355873282e3 0x19b60c384248593 0x14f4061c0c30909 0xe1211ec23d0a0a))) (q (q (w 0x1702242c2210d22 0x147c29e410d821a 0x8b611686148a3f 0xe5a2e0c24f0d15) (w 0x1b5c2e94691826e 0x11fe23f85b88d57 0x1b4e36983c30709 0x112c35c84d503da)) (q (w 0xccc33a8095083a 0x200e1d7854a8edb 0xd2a2b9c2450ae5 0x1f406148058606) (w 0x3e0c8800e80fb 0xd1a061c5b50bfd 0xd6c252419181ba 0x1461158050868f))))))) (q (q (q (q (q (q (w 0x25a115c35f0599 0x192c05740978436 0x2d2013c02702fa 0x1bc429740b58136) (w 0x12963478804859b 0x1522297c15d0511 0x1742c8464b8e82 0x7742db45038a06)) (q (w 0x2542d246f189f6 0x173a3a0c5370bd2 0xb342a347f38fe6 0x1c5e38b8586900f) (w 0x17e2404c1d30865 0x44c0b9480b8666 0x145c10985b8901b 0x202c2f445178d8e))) (q (q (w 0x62e0c5866c9017 0x19b62fb83b10c6d 0x8a2391c2070e45 0x3041cd422984fa) (w 0x1a5c0f840c1872a 0x1a5e15a81950642 0x1902407c1930d65 0x7bc0f88207032a)) (q (w 0x2046036868a8c83 0xb0433c80e907a5 0x1c16382834a9027 0x7ac00d81430321) (w 0x964052481583da 0xd0e1438342814b 0xbb236ec6dd0159 0x205e20f86a90522)))) (q (q (q (w 0x88410f80a50695 0x106c20c84550926 0x13c2052c205083a 0xe6a20cc61b01a2) (w 0x206609b82350462 0xc4417a44f989f2 0x37c29e4311857e 0x1ef42d0481b8b26)) (q (w 0x19340de87bd8046 0x207621184470cfe 0x207424e87d90ba1 0x1f40a385cf061a) (w 0x207627e858900ba 0x127c00480150001 0x19fc0568047037a 0x13342118415088e))) (q (q (w 0x17441eb84e707d6 0x1f418685530b76 0x127c3de400180ba 0x108c223867f037a) (w 0x1274000404780ba 0x16242e7881d008e 0x1742000c4fd028e 0x11e266858507ae)) (q (w 0xb43dec25d0595 0x20403f81bd0012 0x1054223867f015a 0xd2c14080470846) (w 0xc342a985bb0b8e 0x6f2016c05d00fa 0x108c223867f02ce 0x42a5802d093a))))) (q (q (q (q (w 0x16242e784fd00ba 0x1cc40f74001828e 0x11e07287a0805b 0x1d7a03ec6790509) (w 0x9a4121414787ae 0xeac30b426985c2 0x1e442fd42858c32 0xd7c1ac86070c4e)) (q (w 0x10cc322864c85c3 0x17ee35580e48b77 0x44a303c0e90735 0x1cca089c12302a2) (w 0x108c22382230a5e 0xfba091c4cd08ba 0xfbe24186af08ba 0x115417284db07f5))) (q (q (w 0x1704151452f8e9e 0x3a404f81b08b83 0x1a3c2194217842e 0x1a3e01e86bc8c4f) (w 0x6fa324c6490fed 0x2f402c82210d42 0x5d434486b70202 0xf43fb46a18fee)) (q (w 0x167436086368d6f 0x18f435b86a10756 0x173c324854702ee 0x214096812b0a8e) (w 0x4b62db81e703d2 0x2c405680250f59 0x79e18184e6804b 0x1dd2273c34707d1)))) (q (q (q (w 0x2c2324c7e10d32 0x1ade40b86a18526 0x1aca398c1d30cb9 0xdd4151475f835a) (w 0xb042b6437582e6 0x1ddc234477588d2 0x191e19986468eef 0x1e4619783310bf9)) (q (w 0x6543b0815903d5 0x138c014858c82b3 0x13c401485f689c7 0x13ee02e84fa8f5b) (w 0x16921e9c3d308d1 0xed42fc85e902b6 0x25410381ec8fc3 0x12ac1f083cc902f))) (q (q (w 0x6540e58814879b 0x61c3c743e18236 0x1bec40584c68f1f 0xb061608468902b) (w 0x11a20cec19d08d1 0xd4423443d187a2 0xd4e1e0835286a3 0xb1215fc2bf08d1)) (q (w 0x1c2423442c58782 0xd561e083548e13 0x11a2255c4ab08d1 0x6c4234456d8ada) (w 0x6961e081a48363 0x11a233ec67d08d1 0xf3c23443a98752 0x195632a8468879f)))))) (q (q (q (q (q (w 0x1e523ccc79908d1 0x1c6c23447958782 0x137e26f84688e37 0x11a23abc75708d1) (w 0xbec23442dd85ba 0xb4e169846885f7 0x11a228dc51b08d1 0x199423445dd8bba)) (q (w 0x1a7634e84688ccb 0x11a237dc3c10df5 0xf040c247cb8f96 0x68e1e081a2830b) (w 0x11a2216c42d08d1 0xf0432048139026 0x85e10b84688c83 0xb82134c26908d1))) (q (q (w 0xc4423442e18782 0xf361e684688623 0x157a1e0c3c11029 0x20562b88469875a) (w 0x3a404f855b04f2 0x207e2ad8468903b 0x207c2b8881900f9 0xaac30e407d903a)) (q (w 0x13d42b4481989e6 0x1814181860e89eb 0x7060e081ea903b 0xf5c395834307e5) (w 0xfcc0a484028687 0x62401b8172903f 0xa2c1df410b8216 0x62601d82a106ea)))) (q (q (q (w 0x1fda145c4190b9d 0x193a1bac4cd07da 0xfa220cc0f70262 0x17dc2df864f8ca6) (w 0x74c32746539002 0x6ec3d481b88c9f 0x1ea61d885988373 0x20863b086db0f89)) (q (w 0x155225ac4b5028d 0x3442aa43238646 0x209600185691047 0x1f1403780670935) (w 0xa5424084b905de 0x1a5c227844d04da 0x19e0ca82b503e2 0x9b629083030fed))) (q (q (w 0x186a177c4210da1 0x74c10f44218f06 0x1a5e1eb86e08937 0x1b8628b870b0ba1) (w 0x152a252c4a50935 0xecc312870b8d22 0x209e1b283610756 0x1142414c43f0ec1)) (q (w 0x1882228c36506c2 0xb9c413824506ee 0xd8c1b084450902 0x150405a85068903) (w 0x6ec397805900c2 0x1f9405385230902 0x64c30a85550f86 0x158419a82b1085a))))) (q (q (q (q (w 0x3e407e80fb0f32 0xd841b3871b0b2e 0x2d64018624814f 0xed431284510bdd) (w 0x114a19ac54b1006 0xcd41b3c465104e 0xfaa228c36306c2 0x1f9411683570246)) (q (w 0x17bc32f855b0ac2 0x189441383ad0c42 0xd941b183610d22 0x29c3ca862d0b2e) (w 0x3f42aa87c30af6 0xcd407d845101f2 0xd5c0808288814f 0x156c21f83790ac2))) (q (q (w 0x205422a86210cbe 0x13bc0688223104e 0x15541b18177031a 0x185407d80fd01f2) (w 0xefc1b283610d22 0x6dc3e1836506c6 0xd9c2cb41238aaa 0x48e1b183610246)) (q (w 0x9ac2b087e508c1 0x18942f780c10ec6 0xddc1228803076a 0x3e41b080fd0c42) (w 0x1854199836301f6 0x29c30483b30a96 0x3f407d80f90af6 0x10b2053c1230a96)))) (q (q (q (w 0x29e2ed80a70cf2 0x141c2a080d30d11 0x155c04280950a46 0x182419986470116) (w 0x304095826b04ee 0xec431285ef072e 0x18541b283610756 0x3f407c8555040e)) (q (w 0x3e42bd80a70b5e 0x19c431680fd01f6 0xd943c380b48117 0x2d61b080fb014e) (w 0x48e07e81a10859 0x112c312866b03d5 0x6543b084410e76 0x165c3e181230f2a))) (q (q (w 0xde408080b508ca 0xd8c1b0808b0c42 0x29c2d7820706ca 0x3ec07c857b0aaa) (w 0x1fe42b4408b81fa 0x3c407a81e2814f 0x8cc3c480750466 0x3943ae87ba816b)) (q (w 0xb7207cc23301d2 0x3ee16280e90cf2 0x2d605a823301f2 0x19dc05a80e906fd) (w 0x3c416287ca816b 0x8cc07a80f305e2 0x200c2b840f9816a 0x8c36086ef01fb))))))))) (q (q (q (q (q (q (q (q (w 0x91c3f281510cae 0x3cc34580f101ca 0x15542b480cb01ea 0xbc407c82b10466) (w 0x1ec02c8357016a 0x3e63018642816b 0x48e37085170b41 0x7ec1ce826b0815)) (q (w 0x2142a883970736 0x1a6c19986dd04ce 0x3a433c85690aca 0x8cc02c80e506ae) (w 0xbc438780a70562 0x8cc2ff41a1816a 0x78c0d087ba83c7 0x1de03b80b5816a))) (q (q (w 0x28c02280d508d9 0x1b4403f81770006 0x124c1a582230a26 0x120c357845d082a) (w 0x914009829b05d2 0x3c403882b100b2 0x1dc182855b0a96 0x8cc33c86df019e)) (q (w 0x2d433b87d70aaa 0x4c1bf85808027 0x19dc2ad854b01d2 0xbbc1744013816a) (w 0xa7401c82450006 0xac402c80130542 0x1dc182855b0a96 0x8cc33c86df019e)))) (q (q (q (w 0x2d433b87d70aaa 0x17fc2d340138ad2 0x2d411982f10ea6 0x3ea038c01300f2) (w 0x1c4039823304ee 0x156c07e4071816a 0xa84038c0b500e2 0x3a406080fc80ef)) (q (w 0x1dc01e80f101ea 0xf603880b50466 0xf5c07c407185e6 0x90a03bc3e907da) (w 0x22c18940798116 0x2d604584868147 0xd12060c08b0955 0x22c20b40d58116))) (q (q (w 0x686045821681f7 0xf320f1c08b04d1 0x6b433e408b8116 0x1fc3de808083f7) (w 0x1bd406a42178502 0x8b616082770cc2 0x3ea102c2050fbd 0x21438042438d46)) (q (w 0x4e02c8013015a 0x2d613a80b5064d 0x203a133c0fb01aa 0x9cc03c426980b2) (w 0x2ba125c22f0496 0x3fa162c02f0126 0xf6c1a341df83be 0xca216ec3ed07d6))))) (q (q (q (q (w 0x6bc3c540a18142 0x48609b8121029e 0x13a20a7c2770e11 0x3462ec85bd01a2) (w 0x6be19987250fb1 0x894198832f07bd 0x1e40f1876485d3 0xafc17a42ef8d6a)) (q (w 0x78e35a81e305de 0x78c3b586b501c9 0x178c05141e386a2 0x2c422186cc857f) (w 0x8c042812085df 0x2b2179c7330e52 0xdf2182c1bb0d62 0x12a41c3426584ca))) (q (q (w 0xc5434c82048627 0xbee17d8456862b 0xcd624d86450e65 0xd2c3ec81a705d1) (w 0x954328849307d6 0x1ab406f841f0836 0x96c17443458e52 0xfb41a587d9034e)) (q (w 0x106c328849307d6 0xba60568305083e 0x10021a3c22507fd 0x8940324361844a) (w 0x8e6112823880cb 0x17f21b1c22508cd 0x8942354365844a 0xdde112842886cf)))) (q (q (q (w 0xf721bec22507f1 0x89404743bf844a 0xd3e112834e811f 0xe0a1e6c2250e8d) (w 0x8940da4383844a 0xf6e11287a2836b 0x1ee21eec2250f4d 0x89421343df844a)) (q (w 0x25e112809687f3 0xb2a027c225009d 0x8941cc42cb844a 0xffe11287048733) (w 0x92052c2250149 0x8943c84025844a 0xd0e11283428803 0x85a033c22500cd))) (q (q (w 0x64c0dd4217844a 0xb8e17187f8844b 0x15121c5c38b074d 0x65c0df43a7875e) (w 0x105e07485f48817 0xd92213c02f06c1 0x6ec1ec819706fa 0x187406585d0832f)) (q (w 0x4f42a543d98a92 0x3dc0aa838a8853 0x8fc1d186630272 0xf0c0dd40f784e6) (w 0x7b20aac1d307d6 0x88200dc1eb0036 0x5c0c841ed8f5e 0xbac16f834a84e7)))))) (q (q (q (q (q (w 0x115422d86af0932 0x1419882ca85bf 0x20403f834b04ba 0x5422284130932) (w 0x31439f81bb060a 0x24c10b401580ba 0x2b433f834b000a 0x104c20384990102)) (q (w 0x1a52002c05d018a 0x66404983310786 0x103c21d837d0472 0x12416c8055081a) (w 0x20403f8261000e 0x13a003c1a7018a 0x24198825b032e 0x2b433f834b0126))) (q (q (w 0x104420a841b093a 0xfb40de81a7000e 0x1426584450b0a 0xc34062805d002a) (w 0x1e13b8416800b 0xa00ac0cf0aa9 0x11c2be40039046 0x10f403340498b7a)) (q (w 0x8cc2c585a30116 0x4ac09b810f0aca 0x1c743ac85d50f16 0x4cc08587a10afe) (w 0xed42a580370c6a 0xe34236855f01b2 0x33427b80bd06d2 0xde00180150092)))) (q (q (q (w 0x1f0c34d83e30bb9 0x159407882470fca 0xc8c010855501ea 0x1bbc122824f0d16) (w 0xe414f87430ce6 0x13dc00180bd006e 0xde3fc8015802a 0x1262d080cb0a61)) (q (w 0x392027c1370221 0x2ec29a40558d3a 0x175a033c05900da 0x179434d81470df2) (w 0x112c25b81f1010a 0x137203fc1950882 0x2f406985690932 0x7c405c80d7089e))) (q (q (w 0x184042853509fe 0x6fc02c806700da 0x654095810100fe 0xdfa030c0e5053e) (w 0x3940748061045e 0x1862a8854d00aa 0x394030816b0d95 0x49409f4061836e)) (q (w 0x6fc32d83e680cf 0x1ad42da805905fa 0x4042f2869b07ae 0x1a2c314837f0702) (w 0x3a40ca806700c2 0x3942a88231045e 0x162c23e806680c3 0x8c411780e900c2))))) (q (q (q (q (w 0x146c09c406181ca 0x18402a847d027e 0x394118822f01d2 0x15409a80fc80ab) (w 0x3a4072822f08fa 0xe541dc862880c3 0x8bc23e813b0462 0x18603080e501d2)) (q (w 0x15c40b5829f08d1 0x3a4027811106fe 0x18402a80e5045e 0x114c1d885fa809f) (w 0x197c3d2404f809e 0xfb41f5838107ae 0x1561a9843f0986 0xc12033c36d078d))) (q (q (w 0xec418b407f80ba 0x1fa040c80b0ed2 0x1d7c0e2407f83ae 0x1fe0ca807e8177) (w 0x31637b86830935 0xb1415483f90801 0xccc2bc862f080e 0x19ec34381f0819b)) (q (w 0x2c2067c445089e 0xa9c1b2829307f2 0x139c11140d3880e 0x34e069845b0996) (w 0x1682085c4390a95 0xf42088c5c3012a 0x1dda092c1b3035a 0x1ed41e3413385e2)))) (q (q (q (w 0x93403c41038206 0x3a433c83ce826b 0xc7426783fa8273 0x4fe3e486168277) (w 0x532024c0490b55 0x49e0b98175024e 0x15520a6c3b50a39 0xe6a0b5c0730ef6)) (q (w 0xe40b84173809e 0x35c3f5417182d6 0x5c42aa855f0ef6 0x35e412856902d6) (w 0x1e4a0b5c7a10a95 0x94c2a54037806e 0x5d60c6854a82e3 0x1a9206bc0d7014d))) (q (q (w 0x65e1a482a3048a 0xf741cc825505d9 0x240df4199867e 0x1b420d843f0e66) (w 0x6b611283d0834f 0x152a0d9c195037d 0x4c42a541bb830e 0x19bc33381468263)) (q (w 0x75e231860e837f 0x62e280010a65 0x1f6210bc333098d 0xbcc2a542258c4e) (w 0x94e3f7854a8467 0x12fa090c1210a95 0xad41eb834f095e 0x124c26d86af0666))))))) (q (q (q (q (q (q (w 0x55417542558fb2 0x55632884050d52 0x16a212ec4f90a95 0x1f842be426188fe) (w 0x11d41b2429f8a96 0x9842d5404d809a 0x86e10d83e084c3 0x1b41c986b70b49)) (q (w 0xb2e32284f8858b 0x75a130c39304c1 0x1aa408686a902aa 0x75e16582f2821b) (w 0xe041f6865b0ec1 0x6ce03681b28597 0x9543f682070aa5 0x5ca16cc30307ae))) (q (q (w 0x150c31b42eb8462 0xbc61d5859a85db 0x7120c3c1870831 0x6bc2dc4127824e) (w 0xbce2d585a90726 0x13c218bc1d30689 0xc8e2db85470e26 0x6e21a2c06d0a99)) (q (w 0x2ec0934349885e 0x39c33e4127821e 0x1564128835103c6 0xd44087843908fa) (w 0x190c10386f681cf 0x71a128c5cf0b3a 0x10843ff436d80b2 0x1d603a81a486fb)))) (q (q (q (w 0x112c2dd873d102d 0x5b21bfc64d083a 0x20640c6838b809e 0x1544087855506fe) (w 0x60a1dcc3b50a96 0x18bc08a85150082 0x8c0e4803f0af2 0x81c1018201084a)) (q (w 0x1acc05d8127038a 0x1e3c1dc8059038e 0x43c2aa828d0152 0xed42a58551012a) (w 0x14843e387fe8177 0x154404a80bb038f 0x34a05dc3ad051a 0x844049830b0612))) (q (q (w 0x1b643ff84c7041e 0x1c5c2dc83d70666 0x153c2d085b70b0e 0x34e1b485ab0b5a) (w 0x88c3b081170691 0x804066845b088a 0x74c06283050406 0x15e4317859f032a)) (q (w 0x2541da87ff0666 0xd2610380c4819b 0x254066861d0b26 0xee619987fe819b) (w 0x3341e1c5c50ba2 0x2ec069809506fa 0x6140ef40bb86d2 0x43c007843902da))))) (q (q (q (q (w 0xa54059400f831a 0x1b41f28321052e 0xad404a800f0a9a 0x32411e80490fe6) (w 0x2a405d80d70d16 0x3e1da854b051a 0x254103836d06fd 0x39c3f187a50167)) (q (w 0x1a2a05dc54b0aaa 0x168c2ee40cd858a 0xee42cf40d3801e 0x4cc3ab41858b26) (w 0x1a9c301810103c6 0x18bc30e835105d2 0x1b40f1868a8267 0x16ec09941df80b2))) (q (q (w 0x4ce0e9809503be 0x71e1d6828d038d 0x6140e381330785 0x2ec069809506fa) (w 0x2ee14683b5001e 0x34e0c6810f0715 0x30612082c30181 0x7ec16d807b0105)) (q (w 0xe243e5808b00ae 0xd441d280c10caa 0x35c05e823d0efa 0x2ec06480d3017e) (w 0xeb414680a9001e 0x3e2b283b50a96 0x17dc2c688090bf1 0x1f3202bc5bf0b4a)))) (q (q (q (w 0x1aa439b407580ea 0x19d4248841f04d6 0x74c40d407b856a 0x20e2c78303032a) (w 0x20c03dc60100f5 0x20e15a80950152 0x81c05980c50b19 0x1d042fb85f9053e)) (q (w 0x22e05485bf0b4a 0x76c051827b0741 0x52c263820f0de2 0x16ac0d783330fda) (w 0x153c2d180c305fa 0xd3a05dc38d0b6e 0x153c2d583930666 0xda41c680bb0d16))) (q (q (w 0x118205dc5b707ae 0x9143458333071e 0x1a042d5839305e6 0x16cc401810f08fa) (w 0x16e41eb80bb06a6 0x3c04585a10b6e 0x56c059854a8177 0x3062e786430167)) (q (w 0x4ce12780e908f9 0x4cc2a5815b0d35 0xc0c03d41338aaa 0x187203dc2b5012a) (w 0x1a2c03d85c50166 0x22c05d80c10266 0x85c2d5407b801e 0x2ce2db80c305fa)))))) (q (q (q (q (q (w 0x2cc345806d04c1 0x161c38b85b907ae 0x1ec007808b0b6e 0x19bc01185c08167) (w 0x94422784070cea 0x143a05dc0950b3a 0x13f2060c5e7057e 0x3041a485bd057e)) (q (w 0x30c127854d00fe 0x16240df85d080ff 0x19ea041c68b0106 0x133202ac1d300aa) (w 0x1af41f380230cd2 0xe0402a85d107ae 0x654340865f0202 0x1fc17e854d06a6))) (q (q (w 0x25405d80830186 0x3c045807b0166 0x1560718680801f 0x3c03dc4df0bb9) (w 0x187418b859e801f 0x1fe321862f01f2 0x1592041c1c90f11 0x404165400f801e)) (q (w 0x30c340865f05fa 0x3c05480a68117 0x6340108188801f 0x2ce2c180218076) (w 0xe4a05dc0211005 0x1a2a099c2fd0186 0x52e17e83030186 0xe620c2c2c70495)))) (q (q (q (w 0x43c09e41bf8806 0xfc09341c78076 0x634030816c807f 0xed42a5810f0ee6) (w 0x123a030c5a50b56 0x1d62093c2070526 0x1e340bb848f0046 0x1b2c02c8745040e)) (q (w 0xfe054810f007e 0x5a4250800b068d 0xf241e281e901c2 0xcb40b4c3270562) (w 0x10dc26d84d50e56 0x115c0428091011a 0x1d9c01380c708aa 0x5f437d85f9040e))) (q (q (w 0xac2ae85f709d6 0x2a401f854b076a 0x184007838d06d2 0x2c413481ea804f) (w 0x87c22a841b0892 0x9e06980268057 0x214048808d02d1 0x106c1c680af091e)) (q (w 0x88422a84db086e 0x14e0708052807f 0xf3425184790332 0xc40b281ef0156) (w 0xfd4196833d007e 0x112435784db09aa 0xc64110845508ae 0x157a018c207071a))))) (q (q (q (q (w 0x9e013854b076a 0xfe1c383db094d 0x14a030c069068d 0x3ac23b80650942) (w 0x6d411c836706c6 0xaa4048833d06ba 0x2bc39583f3054e 0x115c20d84db09aa)) (q (w 0x81c1eb857708aa 0x2ac09340538eaa 0x14c271864b0692 0x182029c0a90f02) (w 0x112400d8061811a 0xd243a78207076e 0x20042fc8455032a 0x15742fb80570b1a))) (q (q (w 0x3c18c836900a6 0x101c1fc802480a7 0x86c0e5844f07fa 0x10d2032c18102fe) (w 0x1a4055c12f068e 0x1943a78685018f 0x5fc1918091011a 0x13c43d68643032a)) (q (w 0x2a431585750b3a 0x1edc36d81b880cb 0x9c0d540d38862 0x50c1ed80d281d7) (w 0xd6c08e825f01ba 0x193c34287350db2 0xf5c075819503a6 0x1941b4872d040e)))) (q (q (q (w 0xe3401384e500a6 0xedc048806081d7 0x20042fc83490e9e 0x194075855d0b1a) (w 0x9c1c6836900a6 0x13541a1405389ca 0x18622b82cf04be 0x192439a86d90c9e)) (q (w 0x81c1eb81951012 0x18742c9847b0052 0x184c30d85eb09da 0x17e40be80308053) (w 0x17b42ae84eb0df6 0x13940148053076a 0x9c007831906d2 0xc2c08e803e8053))) (q (q (w 0xf5c39a86d90c9e 0x128415483da8063 0xc9c15883cb01c2 0x6d201fc38d065a) (w 0x1c8c16881450552 0xa9c01f863107ea 0x112426d84d503d6 0x7b422a8457010a)) (q (w 0x81c0ca838d0aee 0x52401f83f680a7 0x11240c184b909a6 0x46c10d81cb089a) (w 0x2141038195071a 0x1d3c0a180c6807f 0x244046803f0d0a 0xfe0298195071a)))))))) (q (q (q (q (q (q (q (w 0x94422784070ff5 0x190c2ba862b007e 0xfe2fb83b50b3a 0x1902032c0b501f5) (w 0x194042851502de 0x1a2c294826501aa 0x1cbc102810100b2 0x10fc224867b093e)) (q (w 0x74c0ca822308aa 0x93413340658bce 0xa4c38a805905f2 0xaa416e807705fa) (w 0x45c3b0843f0986 0x80c1008183023a 0x74c0ca804106d2 0x2142f3862f0af2))) (q (q (w 0x34a03bc0870a52 0x2c08b8143068e 0x112433d849f03d6 0x1dc24d8455087e) (w 0xe341b48091011a 0x18bc2bc81d3032a 0x190401780aa80ef 0x1104203844b015e)) (q (w 0x60c08b8761088a 0x80c100806300d2 0x19403b80c5060a 0x1041c685790c5e) (w 0x74c0ca854b031a 0x1961b083dc805f 0x374034830b06b6 0x193c36c8091011a)))) (q (q (q (w 0xd24342874f0e6a 0xbc03bc20707ae 0xed42a6819503a6 0xa40208551007e) (w 0xbe1b4800f004e 0xfec185833f00a1 0x1cd436c809100d2 0x81c1a4874f09b6)) (q (w 0x1bec2fc8455032a 0x157402b858d1002 0xda401f802f0bda 0x9c01485510082) (w 0x21c0304029801e 0x202439a864f0db2 0x11ec10383d70692 0x184c30d861d0b26))) (q (q (w 0xc6401385510052 0x1d43454027801e 0x1faa014c5f70606 0x3342c3402f81ce) (w 0x9c0078813005e 0x9c017403f8b46 0xe641df881e805f 0x87c153811b0396)) (q (w 0x107420d84d508aa 0x1abc15d404185fe 0x104350406188f2 0x190c10381270d6e) (w 0xaa431585750b3a 0x10418186b68083 0x204c345802f068a 0xfc013800f09be))))) (q (q (q (q (w 0x2341e68060805f 0x122422a80330532 0x11ec1a28809066a 0xed42a580e70b26) (w 0x204c30e868b040e 0xfc013800f0632 0xbc30d85670bb2 0x43c0d240278abe)) (q (w 0x354091837a805f 0x1a019c007065a 0x5842a5403f81aa 0x29400980af005e) (w 0x284043832d09a2 0x15e4317803f0a52 0x1a2c18180330b72 0x9dc35180a90dfa))) (q (q (w 0x3c12386d70ad2 0xfc2934013804e 0x654345806d062a 0x16dc2ce861b0dfa) (w 0x9dc35180130bca 0x12ca017c027001e 0x1b40aa832b083e 0x4cc2c386fd0d16)) (q (w 0x21406f403384ee 0x167c07d819503a6 0x167a020c2070246 0x104181837b094a) (w 0x18619680068083 0xcc37e868b0082 0x3c13b86a30026 0x1d3a017c02f004e)))) (q (q (q (w 0x1a2c019c61d00da 0x16ac2c9847b0dfa 0x4c0078027005e 0xbe03681548027) (w 0x9dc00985fb05a5 0x15540078027051a 0x9dc351803e8027 0x4c0658568804f)) (q (w 0x10401b85c48083 0x16f400780270026 0x2a40098041017e 0xde23e854a8027) (w 0xaa419e81490369 0x15dc39583f3054e 0x1334262845d09aa 0x142a020c3d7040e))) (q (q (w 0x77418181c50fe2 0x1041f483e70392 0xd4c2328381075a 0x64c39d404187ae) (w 0xf9c0e484c50386 0x1042f980290ea2 0xe043d2820707ae 0x1fdc1a98465021e)) (q (w 0xa63cf854b0fc6 0x106311856f00c9 0x6540e980770f49 0x14843f180290e92) (w 0x1aea014c0130fee 0xa4032c77d075a 0xffa014c0130152 0xa9c15483670612)))))) (q (q (q (q (q (w 0x4c014879280eb 0x15340e9808a8053 0x20e36b808280ef 0x20c045c7510d35) (w 0x15434583030aa2 0x20e12383530dae 0x8c34683910055 0x4f40e4820707ae)) (q (w 0x43c3c483810c3a 0x20c30c858308ca 0xd4c36b8551048e 0x1562f280548057) (w 0x69c1a381290365 0x7b422a8091087e 0x6fa041c1950442 0x13641fb8283073e))) (q (q (w 0x5fc0c484f08143 0xd2a052c1770282 0x1aa424981990142 0x9420f841b0846) (w 0x29420183fd0306 0x1b431e85750c56 0x72c0e78643040e 0x23404140258b3a)) (q (w 0x15d40e7802503da 0x1d3c32182070b3a 0x154345806d0c86 0x18f42ce83af1006) (w 0xd4c1b485b70c36 0x9600980290056 0x93c05184fb0dd1 0x15613885a30186)))) (q (q (q (w 0x1b4144805b0331 0x111c11180550d16 0x131c26683ef08ba 0x16e41eb873507d6) (w 0x16ac09985870e2e 0xac1a985ad0a9e 0x9400780130052 0x8c0cb880480ab)) (q (w 0x1b4017876f092e 0x74c2a6402f832a 0x4c01480250056 0x1d44017859e80b7) (w 0xcc2c9402f8606 0x1dc345805b005e 0xac1a9802500aa 0x200a012c0130052))) (q (q (w 0x2ec064877d038e 0x32405f80bd0052 0x9400980a90efa 0x4c3f140258aaa) (w 0x49436581388053 0x1dfc1608439021e 0xae012800f0026 0xcb435f85730ad9)) (q (w 0x12641ba88050702 0x11741ea84490d5e 0x10cc34f845508b6 0x10e40e487a5040e) (w 0x3c181879f0a96 0x1a2c01480250026 0x4c29082470056 0xae00980a900ca))))) (q (q (q (q (w 0xa4c1e680690161 0x1a40318426805f 0x1d40178489015e 0x74c1d686230ade) (w 0x126422a841b040e 0x1e942af880908b6 0x91c00980290a9a 0x19400985210056)) (q (w 0x4e2014c0130152 0x3f421c80e903f6 0xa401286d70026 0xbe07481b08057) (w 0x1b424482070d35 0xb7c219869a8067 0x74c2a88033010a 0xbc345806d0606))) (q (q (w 0x94123802b0a9a 0xf540d6402f801e 0xbf438883eb00b2 0xfb2019c0c30582) (w 0x41c1138119060e 0x11bc23c84310576 0x24404683cd068e 0xcd439482890012)) (q (w 0x1944019868b00da 0x116420d843f0d5e 0x1874103880908aa 0x159c2c9847b075e) (w 0xda401786190b56 0xa414680130632 0x3c01282470056 0x2fc05e80b28013)))) (q (q (q (w 0x2406580a90192 0x155400980290056 0x3e04283488013 0x14542038177019d) (w 0x41413940258cea 0x10fc224867b03e2 0xae17885988053 0x9604a81d30049)) (q (w 0x11740a887a900ad 0x1cac36c84d903a6 0x1da4103866d07ae 0x54431d402f8b62) (w 0x14c0e9803080ab 0x81c1d8861f0b32 0xdbc21f867a8063 0x16343298455032a))) (q (q (w 0x15401880570be2 0xf5c103802f0102 0x16c43b4866d0c76 0x1b4c40b40318012) (w 0x115c224869309aa 0x8aa029c20708aa 0xe1400c825904fa 0x126426981f70fb2)) (q (w 0x94422784490916 0x1e0c04a876d0a5a 0x81c14680090c1e 0x5ca00cc5b70c86) (w 0xd5400c805584ee 0x19ea00cc38d0012 0x1134202802502ba 0x6541cd812b0c82))))))) (q (q (q (q (q (q (w 0x190408b8272804b 0x111c20486750cf6 0x80c10081950846 0x9ac012405b818a) (w 0xe3402d848d03ee 0xa422a40258a96 0xa60e985150446 0x604279803b1019)) (q (w 0xc2c1b180ef022a 0xcc4197838307da 0x5dc02d8025099a 0x31410082030052) (w 0x5442cf819503a6 0x18bc2bc83b30a96 0xd5430886390fa2 0xc400c838d0012))) (q (q (w 0x76c0c840258aa2 0x165400b814303b2 0xd2401680530db2 0x254199876d090a) (w 0x20a2014c20707ae 0x2024327845506de 0xf5c305859103a6 0x56c014402d840e)) (q (w 0x240128151005a 0x15440188019071a 0xc4004835500aa 0x2425680198ad2) (w 0x2400c82ec804b 0x1a439d80408053 0x115c048808d04be 0x193c3a8874f0db2)))) (q (q (q (w 0x6540e988090692 0xa41eb81510056 0x643ed8025040e 0x2400c82850012) (w 0x96258821e8033 0xe0a014c0190ba1 0xb24345402d867a 0xa7437a8589048a)) (q (w 0xac401180fb03c2 0x1c0437782770a32 0x16840428111010e 0x6400487fd0f36) (w 0x1a400b827e8063 0x2bc0f8871907e2 0x102424584d3015a 0x12f425d84db0846))) (q (q (w 0x7540c840178666 0x1c641f4801f803e 0x112c35c865103e2 0x1d32020c41d083e) (w 0x136420481f10256 0x1c62029c33307e2 0x1a4c3b081f1003e 0x127424984470812)) (q (w 0x654371820b0412 0x9640da401f8666 0x14c00f834b0506 0xdac02080af0046) (w 0xacc00b83c706e6 0x4ec104820b056e 0x5442c481950dc6 0x16842e385530666))))) (q (q (q (q (w 0x152c1d883ab07ae 0x1c9a00bc5cb0766 0xc940f8832d0892 0xe740a88589032a) (w 0x9dc1cd83950256 0xd5401880170b86 0x173c01483d70b42 0x2400c87fd0f36)) (q (w 0x201200bc0190b8a 0xd741f9401980c2 0x13043ec401f86be 0x106c35c8493063a) (w 0x15a2014c333083a 0x1c1c03c403182a2 0x5c03d40418146 0x1140088784802f))) (q (q (w 0x18ec2a5818d0076 0x4fc11e80c90766 0x35c05e80090152 0x1712008c0170196) (w 0x6342bf80450226 0xecc064854b0076 0x442e785cb0f36 0x2a40048017017a)) (q (w 0xbe415e81348013 0x1f9c1a5401185ea 0x28c00840178cae 0xee33c83d28023) (w 0x92405180710081 0xc0c12a404180f2 0x91c2b280d9008b 0x156386854a80a7)))) (q (q (q (w 0xf5c3b0806707d1 0x4dc2a5405b832a 0x1960b6854a80c3 0x152a033c10f0a95) (w 0x1d342a5407182a6 0x1de3a9854a80eb 0x1d6a03cc7590a95 0xa942a5407b82ae)) (q (w 0x20e3b8854a8103 0x152a043c2790a95 0x1f542a5408d8ef2 0x2560ab87b28123) (w 0x152a050c1090a95 0x156c2a540a58f16 0x2ae0c5854a8153 0x152a023c0470a95))) (q (q (w 0x61c2a540b38d1e 0x2ee0c4854a816b 0x152a03ec07d0a95 0xb5c2a540c789ea) (w 0x3360ab80f68197 0x3f2067c1d70a95 0x55c37640d382ae 0x86010854a81ab)) (q (w 0xbaa06bc0d70d15 0x1f141a840d9846a 0xe740e040dd869a 0x9dc1cd83950256) (w 0x1b6425a80d681bf 0x1524103853b0a3e 0x39c06f86c281cf 0x81c0ca83550dca)))))) (q (q (q (q (q (w 0x201c29985310a92 0x3ae0048547036e 0x3ac00485350bb9 0x1e6063807881d7) (w 0x102077c4990031 0xecc05440418622 0x116c077833a81ef 0x14a43638473094a)) (q (w 0x2a407540ef83a6 0x37c1c2860a81fb 0xd540ca83d700b6 0x214196820c81bf) (w 0x8b40a786650a4a 0x102082c5df04ee 0x182c3ec850900e6 0x177c34580cd020a))) (q (q (w 0x64112860a819b 0xecc06f80cd0606 0x136c26a86510932 0x116422d843f0892) (w 0x2024103845508ae 0x3ac07e819f0336 0x1da4066c55503a6 0x15ac005805081bf)) (q (w 0x6c1fd833f0616 0x1d443a7805b0ec2 0x74c0ca802f0692 0x115426d8449087e) (w 0x135400f84590ca2 0xbe103880908ae 0x37c01780d90bb9 0xbe2aa80cd0b62)))) (q (q (q (w 0x115416a86af0099 0x74c24d84a50d3e 0x185c07b863a809b 0x342017c0eb005e) (w 0x16e03c804f02d6 0xbe075802f0b02 0xbc07580a90cd9 0xbe01786370766)) (q (w 0x1e61af8359078d 0x143a049c0930451 0x1b9407340cd8082 0x1d442a440d18a8e) (w 0x6dc2a382cd0296 0xbc00985330a62 0x6e4076879c81bf 0x39e1a38431086a))) (q (q (w 0x3ae017801306ad 0x3e36a800f0d35 0x1a6c3a8830d09ed 0xfea076c00f03a6) (w 0x136c143801b00a2 0x1b64187805f0892 0x1d443a78455004a 0x20241eb82070692)) (q (w 0x14142b386130c3a 0x74c0ca800f01da 0x74c181808a801f 0x2024297875080bf) (w 0x3c345805f0c3a 0x39a007c1d3032a 0x6c06d800b0096 0x10fc2248761093e))))) (q (q (q (q (w 0x48c24d80c508aa 0xda41c681d3001e 0x3ac2a88195005e 0x6141bb400b8aaa) (w 0x17dc215805500ee 0x13c415682ab055e 0x2c315861b008e 0x3ac0178369071a)) (q (w 0x3e00a85c48017 0x364075805b0015 0x1efc08082628017 0x194433d82e701ba) (w 0x116421f86af09b6 0x57c410404b88aa 0x8043a5845f01c2 0xad4025849b0446))) (q (q (w 0x74c0ca8369071a 0x10240ac821c8097 0x156103845d088e 0x40a02dc34d0129) (w 0x1274249844709b6 0x1fb43ec82090416 0x1bf42e885c307ae 0x171c2a98369071a)) (q (w 0x26c121405f832a 0x170c28c807784ee 0x1a2c2e882d90fa6 0xed4364814b00be) (w 0x1684005838d0b8a 0xbc00985330b9e 0xccc00385a880bf 0x16e41eb84c7065a)))) (q (q (q (w 0x1c5c2d585a50266 0x37c29b40078b6e 0x25601780130a7a 0x11240f581630cf5) (w 0x17e422a8207087e 0x15e1da81b700ae 0x74c06182fd0115 0x12c03b86108117)) (q (w 0x15e431780f901de 0xfea025c68b0c3a 0x1d3c02a82e5097a 0x22c345804b0ea2) (w 0x65401781d300ae 0x91c00583b5012a 0x17c01781b7000e 0x1b62003c00b076a))) (q (q (w 0x542d5404b865a 0x3c29940498092 0x34401386ba801f 0x16c3024027817e) (w 0x15425e8147078e 0x542f5861d07ae 0x65406b81d3004e 0x2c024800f076a)) (q (w 0x2e0178013000e 0x2c2a380150c35 0x364003802f0026 0x6dc34e85dc800f) (w 0x25c1104007800e 0x10a2005c45509a6 0x31c05c80590e06 0x10a2007c0bd000e)))))))))) (q (w 0x11c14540138dfe 0x3e00781d30de6 0x132400480a90571 0xc4a00ac0070476) (w 0x2780d6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8670789456647290773568),(1,9664471073),(2,164713282907300581937537245383196120678425),(3,15772106807),(4,1523743),(5,37635061093973892901918832062380410165777196662816),(6,963220717485135060304172531784),(7,93698613925037259564105761),(8,69823546725035202713952406),(9,8634008573884658606126),(10,15436562487),(11,479156623139417778155876111317073861459982),(12,871580820129416288927610495008),(13,1414163272303001611),(15,208915598712892),(16,70729798219245426123612206),(18,37783211994006760236449824),(19,2535561198696006806133832484716578),(20,710642567847198789508945674266),(21,128658296979510),(22,20771641865699894035115444214281109538),(24,15436537977),(25,62480003920862672815812206777862651959),(27,1040455772025577518),(29,124258908389490),(30,14161666199),(31,8670956116774760235165),(32,64987400675173820775186546),(33,819740898450939932),(34,20771641890459601515178759533948583968),(35,106663299391534),(37,66797763742179984220291104),(38,90553363750259384712343385261445972170757882067214368),(39,171),(40,2028471242300489109506482273075206),(41,539779640303517328863578931232),(48,129205167022126),(50,96768433111086),(51,127005875298350),(56,93469830922286),(58,1035927981263011886),(60,203417369485362),(61,8523413693780991590447),(62,12550660142),(63,35560540592837951690526592687690473498),(64,113812541005870),(65,106664440447022),(67,8670987648019868377134),(68,3579078226246335963158),(70,91819891867694),(71,14942272545964605792262),(72,113809050419230),(73,2150183033501095941552592843431963),(80,100616723832878),(81,977399330331181209),(82,810742502202130478),(83,1294369),(84,13892837422),(85,98968060436526),(89,1040449725315407918),(90,1035930730847641646),(93,70729798219254223223267374),(95,10604478497),(96,71032398757675186586091544),(97,127008090284239),(99,87420771352609),(100,10604380193),(101,8671005645374336647214),(102,532376786331023938139315912728),(103,4766829272729370187430001906024479),(105,1916975),(106,127006680727599),(108,1925315),(112,194620672491619),(113,1589415),(114,1589419),(116,227),(120,1589417),(121,1589421),(122,1589429),(124,14362312793),(125,986399382491603098),(127,98967590625448),(133,127005942538286),(134,1042411407431183614644270325782),(144,1058448727105191982),(150,8633913962000344662043),(152,102815948431406),(165,1040445321497026649),(166,113260167028769),(168,126456119107681),(170,1042382087327481035551121268758),(184,113810863169582),(186,11879456814),(188,122105197422654854925770786),(199,215421213946507966182341214239),(206,102816485367922),(208,8080642278270897930354),(209,842273197286178931),(215,37783211994024354503131168),(221,11879686190),(230,123617129618052973334986786),(243,106390084357094681826557981),(252,8080516178031825715357),(274,309514329630174497402702463008),(281,708172733762614003680923615263),(285,15705358542),(291,120),(297,96721223671518607821881376),(302,96722736381093845670412320),(310,128656685604951),(311,12175328513094859710474),(322,15705358432),(356,26297162157928485549760526),(368,1666451723256750181),(369,102814739865633),(374,15705358456),(375,160949132097927575430135726094),(381,794811307032386466852062593050),(425,15705333875),(426,15436898419),(427,1294366),(434,1747451636638908488),(440,309521584070576447408052830240),(442,15939040835254534996024),(445,309521584070576447957808676896),(449,299613227610234533879222730786),(464,32947139636544433371283490),(465,129206509478058),(467,128653464035358),(468,1017916332539568242),(478,127008761061542),(480,4422075361466498960470792552775712),(492,10604216353),(495,14942074387581001416719),(503,849264650346164774728439889952),(509,13651153631026661179442),(517,11437499269896189689875),(525,3383583),(528,14630715485),(529,3547423),(532,1053944578527313966),(537,11806479192865622130720),(543,3383607),(548,3383611),(553,1884262),(558,3547457),(568,3187019),(573,12214599737),(588,3514721),(589,11806461178467179749408),(594,299610809352780439751368302624),(598,15705358460),(603,3416435),(611,36574286124867380446691360),(618,3416445),(619,113652309244507546731610184),(621,3383667),(624,972895731106177177),(641,8043600154838469697559),(650,19647110820264355939172366),(655,119857371389982),(656,15705161824),(662,15436537953),(678,1490998),(680,1523770),(682,64),(687,1687630),(692,96),(694,777500097263769101223275757627),(696,1917034),(701,98967590600828),(704,1884207),(740,13020618911),(750,1589362),(753,129206509478086),(767,127008023109826),(771,15772237994),(774,128657491869786),(793,1445719259778662482),(808,3449209),(812,128653061644312),(814,240186664156269352916145717279),(828,1589427),(832,1040455773166624934),(837,1753174),(841,3383643),(843,13873000950870357991480),(845,124),(847,36574286084320138514333728),(849,127007486197961),(853,1597518),(860,3416411),(862,127008023109774),(866,128656686170142),(868,13824950319),(871,15704260655),(876,37783211921949166198521888),(878,27808651527870649867649046),(882,86869271273502),(883,128649974456375),(885,83567246254135),(887,129207314800782),(891,11585073225236054728730),(893,113257550340174),(894,1058472920723677391),(901,1062978719843835950),(911,927827290380312637),(912,127008761110697),(917,14020088512500852293692),(920,299610809168213914324107051039),(921,10551929453568162258958),(924,27808651550416138681237526),(935,309519768837001462063827255318),(936,309521584070535900715809177632),(944,11437499272096421175334),(954,777500097263769103972054827067),(969,15705161792),(971,842273747646120104),(975,15705161775),(978,15705161852),(981,1666447868389384290),(984,15385102504420222361626),(989,1917158),(992,927841584031473721),(998,927825092632322126),(999,85769960824925),(1004,12987070831177367224352),(1006,128658297274458),(1009,128656686399546),(1012,13020659899),(1018,510079051633395754579089604622),(1019,15705161848),(1022,15705358400),(1024,113261912113209),(1026,12987052816778924843040),(1027,100066161795102),(1028,96718677800160054364004384),(1032,117651435413527),(1038,119852807954519),(1042,1179681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x14cc017c3af0151 0x2400385cd0f26 0x1f8c01785308093 0xbe00380090b66) (w 0x1563d280a90a91 0x404096869706f1 0x19443b086f703d6 0x115422c843f0892)) (q (w 0xd4c00480150866 0x15e1038195000e 0x201c0e980b30fed 0x2400a81b700ae) (w 0xc1c0284057800e 0x1d441fd8025050e 0x36c09683d70e56 0x1bdc0f5801b00f2))) (q (q (w 0x112426d84d50ec2 0x115422b806f087e 0x2400384330e9e 0x1fda00dc207032a) (w 0x6c40381d30152 0x6dc02a80570d16 0xbc0248009000e 0x1b9c0a587508037)) (q (w 0x1e7c367863f0c7a 0x124017801b075e 0xa00dc015000e 0x16f429985c5008e) (w 0x1e9405483d88007 0x1b12017c00701a6 0x2f406480bf0042 0x2143d8402181a6)))) (q (q (q (w 0x3c06380b70882 0xc01782070042 0x6c05e80d30aa2 0xe0048007036e) (w 0x1c3c980a90a65 0x2a4298400f8012 0x6e00480070fc6 0x152400380a90f49)) (q (w 0x244151402f8012 0xa0412d804d048a 0xfb4019834b0d16 0x10fc32884990a76) (w 0x115422c845b044a 0x14f436284330296 0x6dc40385470a7e 0xc0048015000e))) (q (q (w 0x3c00d802f040e 0xe3c147826e8067 0x11c418e831b003a 0xa0c27083650562) (w 0xfdc17e83090616 0x68430683330fb2 0x76103801f00e6 0x1fdc18686590f99)) (q (w 0xf541968774803f 0x89434f834b0c1a 0x135424c801d003e 0x115c22d84490d26) (w 0x1fdc0e9880908aa 0x81c0db80b30a42 0x1c0718012803b 0x32009c0330102))))) (q (q (q (q (w 0x96c17383650522 0x11241ba856d0562 0xcfc306835f07aa 0x117419683ef067a) (w 0x1294112869f08aa 0x1fdc13681d31012 0x7434580130a42 0x6c01782070066)) (q (w 0xc1b48007001e 0x3542ee400d802a 0x5400181b7001a 0x31c04684288007) (w 0x34c2b88021075a 0x2400381b70006 0xd5a003c54d0007 0x1c2e480098012))) (q (q (w 0xa3435585c8800f 0x2600480030a9a 0x91a006c3b50a6d 0x79c2e8400f8062) (w 0x177a009c5cf0b8a 0x8bc11a80370762 0x242e980030b16 0x242e983b5000e)) (q (w 0x1e0f28003800e 0xa004c1a30005 0x1840014015833a 0x7604e80028037) (w 0xa00fc09f0005 0x264001402183e6 0xce0fa8002805f 0xa01bc1fd0005)))) (q (q (q (w 0x21c00140478262 0x1361d480028093 0xa028c7970005 0x7e400140558fd2) (w 0x16e385800280af 0xa02fc25d0005 0x2d4001406185c6 0x1be03e800280d7)) (q (w 0xa039c0cb0005 0x8cc00140778242 0x16003800480f3 0x292001c0cf0005) (w 0xeec041400780e2 0x16e027835500b6 0x74038c0f50431 0x20a00ec033006e))) (q (q (w 0x16c00e80150156 0x145200ac04f00d6 0x15542a6802303a6 0x1e0bb800706ae) (w 0x2ea00ac0150f75 0x1c4019401d82ea 0x15c04181bb00a2 0xa12028c01b0142)) (q (w 0x5402882ed02a2 0xde33c8036802b 0x146057802300e5 0x142019c6790065) (w 0x8c03b40298052 0x14605680b1010a 0xfc41f4833f0059 0x84410784d50ca2)))))) (q (q (q (q (q (w 0x17c012845708b2 0x18442e183d703a6 0xb62c885630c16 0x21417b829b00ed) (w 0x9ac18d831f0562 0x108c349805100b2 0xc0c26c84d30d16 0xccc0d783f105fa)) (q (w 0xe74016869b07ae 0x91c1aa83970736 0x104281402d8036 0x1a2c20d805100b2) (w 0x74c02f800308aa 0x6c1d185910b86 0x16402e80cc80af 0x17c22a841b00a2))) (q (q (w 0xea02dc5d103a6 0xa6014803d01d2 0xdc042824700b6 0x1fc2e8403b8036) (w 0x1e420d84930fb2 0xe8c01d868b0606 0xb402b8037010a 0xee00a801b048e)) (q (w 0x6c01b80850051 0x2bc01180748053 0x1a2c402849d0846 0xec2cf83330052) (w 0xb401b808500ae 0xd5c00d8247002a 0xce419b83828053 0x135432883f107d2)))) (q (q (q (w 0x115c22c8211041e 0x11ec2e2805f004a 0xd541cb83d7073a 0x181430e85670c2e) (w 0x1412012c01b048e 0x14402c805d0082 0xc22a868b0836 0x9423d85c500be)) (q (w 0x14f42c9801b0746 0x322001c0150052 0xe00d800302e2 0x5400180e90091) (w 0x1b640ff80548007 0xf5c19987fd03a6 0xc17687dd095a 0x96001802b002a))) (q (q (w 0x7fc042802105f5 0x394019803704a6 0x12b419987fd03a6 0xc00a82ed0fba) (w 0xa14001802b004a 0x1ac00e80c90006 0xe001823b0006 0xc296861b0062)) (q (w 0x1842b4400380de 0x260728008802b 0x1a00ec0e5006d 0x91c04180f501e6) (w 0x1e072801d010a 0x1c06481750105 0x3d407f400781ca 0x6c02383530e42))))) (q (q (q (q (w 0xef200dc003000e 0x19c00d806501d2 0x13200dc003000e 0x1c00d810b01d2) (w 0x9a001c06f0006 0x126c1f483eb04be 0x1e0e984550986 0xa00dc0630815)) (q (w 0x474111401d8b02 0x1e1eb80068043 0x1a012c6c90005 0x2c43fa841b02f6) (w 0xfa2013c55d0bda 0x194422a80070042 0x12a003c41f0836 0x9d407d83290e3e))) (q (q (w 0x462fc8011047e 0x5e415886330445 0x1b6417e820f05ea 0x3842f583330782) (w 0x442f4808f0942 0x17b41c683690006 0x17dc37d85f90aba 0x1c40880af010a)) (q (w 0x16402e80690a02 0x1f0437d85f7004e 0xed42f6855d0bf2 0x741b48003004a) (w 0x1eaa003c003001a 0xbf425082f501c2 0x6f41f583df00b2 0x10fc26d86510036)))) (q (q (q (w 0x2004111845508b2 0x15741c683690b7e 0x63a008c0350bee 0x4434585bf1002) (w 0xd437d816702c2 0x340018007003a 0x1e7c00140078006 0x24c18d4007800e)) (q (w 0x3619982ff0dba 0x8c00e86bd000d 0x17404480048023 0x184430e864303a2) (w 0x15e431780c10ba2 0xdc4286400585fa 0xbbc02e85030a0a 0x178c05180010dd6))) (q (q (w 0x93c06182fd000a 0x7400380030dfa 0x3e40aa86428003 0x4c28c40058ba2) (w 0xc0417f800a8027 0x18ac00b87cf0426 0x74c23d80430aea 0xfc002801305de)) (q (w 0x1b400182770d46 0x1ccc20d8493083e 0x11ec177400b8d16 0xb2412b800d0b8a) (w 0x1ae4002881d056a 0x43420e84b705c2 0x1a2c399841f00da 0xa3400180010016))))))) (q (q (q (q (w 0x600e8007071a 0x1601186ef000d 0x174430e87310c85 0x171402285ce8017) (w 0x183a006c5530b86 0x1ce2009c6050e62 0xa84151826b048a 0x74c0c740178046)) (q (w 0x4c15a80170842 0x1b4146800b001a 0x584008868b000a 0xe34001800102ce) (w 0x1b9c1774001800e 0x1972002c3af0b9a 0x58436785cd0dce 0x1b400283af02ce))) (q (q (w 0xc1a9807b0d16 0x600e80070002 0xe84254823709ad 0x6a410a811f039a) (w 0xdec26383f107ce 0x125c1a084d50ca2 0xc0c00c8511092a 0x14f43728547007e)) (q (w 0x9dc37e86a30a72 0x14fc295800706d2 0xe34000801d0a92 0x151c40384c6800b) (w 0x14f428f82fd0dca 0x4003801d0186 0x1142a3400b800a 0x14ac003828d0a7a)))) (q (q (q (w 0x2c29c838d0a92 0xe9c00080050a76 0x62a680030002 0x162af83b50005) (w 0x6000800f0bfe 0x1e13b804f0c0d 0x1a2c34d80530ad1 0xc1d7828d000e)) (q (w 0xebc2b880050002 0x1724000c0a70006 0x14c34540078012 0x38c229857b0d02) (w 0x3a407880f501e6 0x1c000801f0ad2 0xecc1d783b5000a 0xbc0a640058006))) (q (q (w 0x140008003000e 0x2dc01c88248007 0x140018015017a 0x8bc000c5dd0002) (w 0x1611880008007 0x1782003c0d90001 0x42e98007075a 0x18005053a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h67 h69 h73 h95 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1501,Z3327,Z4119⟩,⟨Z590,(R u40 (R u34 Z1916 34) 40),Z3722,Z590⟩,⟨Z917,Z2228,Z3928,Z917⟩,⟨Z1199,Z2647,Z4024,Z1199⟩⟩,⟨⟨Z287,(R (R Z1630 u31 31) u64 64),Z3465,Z4142⟩,⟨(R (R Z665 u69 69) u73 73),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3773,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z997 82),(R (R Z2302 u47 47) u61 61),(R Z3952 u112 112),(R u82 Z997 82)⟩,⟨(R Z1282 u73 73),(R Z2776 u56 56),(R Z4050 u96 96),(R Z1282 u73 73)⟩⟩,⟨⟨Z353,(R u98 Z1736 98),Z3574,(R Z4166 u126 126)⟩,⟨Z781,Z2102,Z3854,Z781⟩,⟨Z1076,Z2345,Z3974,Z1076⟩,⟨Z1370,Z2912,(R Z4068 u96 96),Z1370⟩⟩,⟨⟨Z522,(R u34 Z1815 34),Z3632,Z522⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3899,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u55 Z1139 55),(R u98 (R u82 Z2577 82) 98),Z3996,(R u55 Z1139 55)⟩,⟨Z1428,Z3001,Z4094,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1507,Z3339,Z4126⟩,⟨Z622,(R u98 Z1936 98),Z3737,Z622⟩,⟨Z948,Z2235,Z3934,Z948⟩,⟨Z1214,(R u120 Z2680 120),(R Z4035 u96 96),Z1214⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1666 1) 34),Z3491,Z4148⟩,⟨Z724,(R u40 Z2016 40),Z3800,Z724⟩,⟨Z1021,(R (R Z2326 u111 111) u125 125),(R Z3960 u126 126),Z1021⟩,⟨(R u18 Z1299 18),(R Z2804 u126 126),Z4055,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1777,Z3589,(R u1 Z414 1)⟩,⟨Z786,(R u34 Z2119 34),Z3861,Z786⟩,⟨(R u18 Z1089 18),(R u40 Z2446 40),(R Z3980 u126 126),(R u18 Z1089 18)⟩,⟨Z1394,(R (R Z2935 u59 59) u61 61),(R Z4072 u96 96),Z1394⟩⟩,⟨⟨Z529,(R u98 Z1839 98),Z3639,Z529⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2192 u47 47),Z3905,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1150 u31 31),Z2594,(R Z4000 u112 112),(R Z1150 u31 31)⟩,⟨Z1464,(R (R Z3093 u59 59) u64 64),Z4104,Z1464⟩⟩⟩,⟨⟨⟨Z185,Z1515,Z3432,(R Z4132 u126 126)⟩,⟨Z632,(R u55 (R u40 Z1964 40) 55),Z3756,Z632⟩,⟨(R Z964 u67 67),Z2253,Z3940,(R Z964 u67 67)⟩,⟨(R u120 Z1227 120),(R u55 Z2704 55),Z4040,(R u120 Z1227 120)⟩⟩,⟨⟨Z317,(R u98 (R u65 Z1692 65) 98),Z3505,(R Z4152 u126 126)⟩,⟨(R (R Z749 u31 31) u47 47),Z2064,Z3823,(R (R Z749 u31 31) u47 47)⟩,⟨Z1051,Z2331,Z3965,Z1051⟩,⟨(R u82 Z1323 82),(R u63 (R u55 Z2823 55) 63),Z4059,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1794 u67 67),Z3596,(R u1 Z424 1)⟩,⟨Z797,(R u34 Z2131 34),Z3868,Z797⟩,⟨(R u82 Z1109 82),Z2525,Z3986,(R u82 Z1109 82)⟩,⟨Z1400,(R (R Z2961 u123 123) u125 125),(R (R Z4078 u96 96) u126 126),Z1400⟩⟩,⟨⟨Z544,Z1880,Z3661,Z544⟩,⟨(R u82 Z901 82),Z2211,(R Z3916 u124 124),(R u82 Z901 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u55 Z2606 55),Z4008,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3198 u61 61) u64 64),Z4108,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1552 u96 96) u126 126),Z3452,(R Z4136 u112 112)⟩,⟨Z647,(R u55 Z1977 55),Z3762,Z647⟩,⟨(R u18 Z974 18),Z2276,(R Z3946 u96 96),(R u18 Z974 18)⟩,⟨Z1260,(R (R Z2750 u119 119) u125 125),Z4044,Z1260⟩⟩,⟨⟨Z335,(R u34 (R Z1729 u2 2) 34),Z3546,(R Z4157 u126 126)⟩,⟨(R (R Z775 u95 95) u111 111),Z2086,Z3837,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1070 u69 69),Z2337,Z3970,(R Z1070 u69 69)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u128 (R u120 Z2896 120) 128),(R Z4064 u126 126),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z512,(R u40 (R u34 Z1810 34) 40),Z3616,Z512⟩,⟨Z830,(R u34 Z2137 34),Z3879,Z830⟩,⟨Z1130,(R u34 (R u18 Z2551 18) 34),Z3991,Z1130⟩,⟨Z1407,Z2968,(R Z4086 u112 112),Z1407⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z1900 u69 69),Z3706,(R (R Z562 u67 67) u73 73)⟩,⟨(R u82 Z909 82),(R (R Z2221 u111 111) u123 123),Z3923,(R u82 Z909 82)⟩,⟨Z1184,(R (R Z2642 u119 119) u123 123),(R Z4015 u126 126),Z1184⟩,⟨(R (R Z1497 u95 95) u125 125),Z3317,(R Z4113 u126 126),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z1502,Z3328,(R Z4123 u126 126)⟩,⟨Z614,(R u40 (R u34 Z1917 34) 40),Z3724,Z614⟩,⟨Z922,Z2229,Z3930,Z922⟩,⟨(R Z1205 u56 56),Z2655,(R Z4025 u112 112),(R Z1205 u56 56)⟩⟩,⟨⟨Z300,(R (R Z1631 u31 31) u64 64),Z3467,Z4143⟩,⟨Z690,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3774,Z690⟩,⟨(R u82 Z999 82),Z2320,Z3954,(R u82 Z999 82)⟩,⟨(R Z1285 u73 73),(R u120 Z2782 120),Z4052,(R Z1285 u73 73)⟩⟩,⟨⟨(R Z403 u104 104),(R u98 (R Z1745 u66 66) 98),Z3575,(R (R Z4167 u124 124) u126 126)⟩,⟨Z783,(R Z2112 u73 73),Z3858,Z783⟩,⟨(R u18 Z1077 18),Z2351,Z3975,(R u18 Z1077 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2922,(R Z4069 u96 96),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z524,(R u98 Z1827 98),Z3633,Z524⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3901,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u55 Z1142 55),(R u98 (R u82 Z2583 82) 98),Z3997,(R u55 Z1142 55)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z3017 u124 124) u126 126),Z4098,(R (R Z1446 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1509,Z3341,Z4127⟩,⟨Z628,(R u98 Z1937 98),Z3739,Z628⟩,⟨Z950,Z2240,Z3935,Z950⟩,⟨(R u120 Z1215 120),(R Z2697 u124 124),Z4037,(R u120 Z1215 120)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1668 1) 34),Z3495,(R Z4149 u124 124)⟩,⟨Z735,(R u40 Z2020 40),Z3813,Z735⟩,⟨Z1023,(R (R Z2328 u111 111) u125 125),Z3961,Z1023⟩,⟨(R u18 Z1302 18),(R u63 (R u55 Z2817 55) 63),(R Z4056 u112 112),(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1778,Z3591,(R u1 Z417 1)⟩,⟨Z787,(R u34 Z2122 34),Z3863,Z787⟩,⟨(R u18 Z1094 18),(R (R Z2458 u47 47) u64 64),Z3982,(R u18 Z1094 18)⟩,⟨Z1395,(R (R Z2938 u59 59) u61 61),(R Z4073 u96 96),Z1395⟩⟩,⟨⟨Z530,Z1852,Z3641,Z530⟩,⟨(R u18 Z886 18),(R (R Z2193 u47 47) u59 59),Z3906,(R u18 Z886 18)⟩,⟨Z1167,(R u55 Z2595 55),Z4005,Z1167⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3094 u59 59) u64 64),(R Z4105 u112 112),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1516,Z3437,(R Z4133 u112 112)⟩,⟨Z633,(R u55 (R u40 Z1968 40) 55),Z3758,Z633⟩,⟨(R Z967 u67 67),Z2258,Z3942,(R Z967 u67 67)⟩,⟨Z1235,Z2706,(R Z4041 u112 112),Z1235⟩⟩,⟨⟨Z318,(R u98 (R u65 Z1694 65) 98),Z3521,Z4153⟩,⟨(R (R Z750 u31 31) u47 47),Z2070,Z3824,(R (R Z750 u31 31) u47 47)⟩,⟨Z1053,Z2332,(R Z3966 u96 96),Z1053⟩,⟨(R u82 Z1329 82),(R u63 (R u55 Z2824 55) 63),Z4060,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1796 u67 67),Z3613,(R u1 Z426 1)⟩,⟨Z804,(R u34 Z2132 34),Z3873,Z804⟩,⟨(R u82 Z1113 82),Z2537,(R Z3987 u96 96),(R u82 Z1113 82)⟩,⟨Z1401,(R (R Z2964 u123 123) u125 125),Z4080,Z1401⟩⟩,⟨⟨Z545,Z1881,Z3670,Z545⟩,⟨(R u82 Z902 82),(R (R Z2217 u111 111) u123 123),(R Z3917 u126 126),(R u82 Z902 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u55 Z2607 55),Z4012,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1479,(R (R Z3199 u61 61) u64 64),Z4109,Z1479⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1617,Z3460,(R (R Z4139 u112 112) u124 124)⟩,⟨Z648,Z1997,Z3763,Z648⟩,⟨(R u18 Z981 18),(R (R Z2297 u47 47) u61 61),Z3948,(R u18 Z981 18)⟩,⟨Z1262,(R (R Z2752 u119 119) u125 125),Z4045,Z1262⟩⟩,⟨⟨Z336,(R u98 Z1730 98),Z3553,Z4159⟩,⟨(R (R Z776 u95 95) u111 111),Z2089,Z3840,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1072 u69 69),Z2339,Z3971,(R Z1072 u69 69)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u128 (R u120 Z2900 120) 128),(R Z4065 u96 96),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z513,(R u40 (R u34 Z1811 34) 40),Z3618,Z513⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2145 98),Z3881,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u55 Z1133 55),(R u34 (R u18 Z2557 18) 34),Z3992,(R u55 Z1133 55)⟩,⟨Z1412,Z2969,Z4090,Z1412⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z1905,Z3716,(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 Z912 82),(R (R Z2222 u111 111) u123 123),Z3924,(R u82 Z912 82)⟩,⟨Z1187,(R Z2643 u119 119),(R Z4016 u126 126),Z1187⟩,⟨(R Z1498 u125 125),Z3318,Z4116,(R Z1498 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1503,Z3333,(R Z4124 u112 112)⟩,⟨Z618,(R u40 (R u34 Z1918 34) 40),Z3733,Z618⟩,⟨Z926,Z2230,(R Z3931 u112 112),Z926⟩,⟨Z1211,Z2656,(R Z4032 u124 124),Z1211⟩⟩,⟨⟨Z305,Z1659,Z3488,Z4144⟩,⟨Z694,(R (R Z2010 u111 111) u119 119),Z3794,Z694⟩,⟨(R u82 Z1000 82),(R (R Z2323 u111 111) u125 125),Z3955,(R u82 Z1000 82)⟩,⟨(R Z1286 u73 73),(R u120 Z2783 120),Z4053,(R Z1286 u73 73)⟩⟩,⟨⟨(R Z404 u104 104),Z1746,Z3578,(R Z404 u104 104)⟩,⟨Z784,(R Z2116 u73 73),Z3859,Z784⟩,⟨(R u18 Z1083 18),Z2362,Z3976,(R u18 Z1083 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R (R Z4070 u96 96) u112 112),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z525,(R u98 Z1828 98),Z3635,Z525⟩,⟨(R u82 (R u65 Z862 65) 82),Z2174,Z3902,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u55 Z1145 55),(R u98 (R u82 Z2586 82) 98),Z3998,(R u55 Z1145 55)⟩,⟨Z1447,Z3087,(R Z4100 u124 124),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1510,Z3412,Z4128⟩,⟨Z630,Z1958,Z3741,Z630⟩,⟨Z952,Z2242,(R Z3938 u124 124),Z952⟩,⟨(R u120 Z1218 120),Z2700,Z4038,(R u120 Z1218 120)⟩⟩,⟨⟨Z314,(R u34 (R u1 Z1669 1) 34),Z3496,(R Z4150 u124 124)⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 Z2026 40),Z3816,(R (R Z747 u31 31) u47 47)⟩,⟨Z1038,Z2329,Z3962,Z1038⟩,⟨(R u82 Z1316 82),(R u63 (R u55 Z2820 55) 63),Z4057,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1780,Z3593,(R u1 Z421 1)⟩,⟨Z793,(R u34 Z2125 34),Z3864,Z793⟩,⟨(R u82 Z1103 82),Z2488,Z3984,(R u82 Z1103 82)⟩,⟨Z1398,(R (R Z2959 u123 123) u125 125),(R Z4074 u96 96),Z1398⟩⟩,⟨⟨Z531,Z1867,Z3642,Z531⟩,⟨(R u18 Z890 18),(R (R Z2195 u47 47) u59 59),(R Z3909 u112 112),(R u18 Z890 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2598,Z4006,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3096 u59 59) u64 64),Z4106,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1520,Z3439,(R Z4134 u112 112)⟩,⟨Z634,(R u55 Z1970 55),Z3759,Z634⟩,⟨Z970,(R (R Z2270 u112 112) u124 124),Z3944,Z970⟩,⟨Z1248,(R (R Z2747 u119 119) u125 125),Z4042,Z1248⟩⟩,⟨⟨Z320,(R u98 (R u65 Z1695 65) 98),Z3524,Z4155⟩,⟨(R (R Z773 u95 95) u111 111),Z2076,Z3833,(R (R Z773 u95 95) u111 111)⟩,⟨Z1058,Z2333,Z3968,Z1058⟩,⟨(R u82 Z1332 82),(R u63 (R u55 Z2826 55) 63),Z4062,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z484 u2 2),(R u40 (R u34 Z1800 34) 40),Z3614,(R Z484 u2 2)⟩,⟨Z805,(R u34 Z2134 34),Z3874,Z805⟩,⟨(R u82 Z1115 82),Z2538,(R Z3988 u96 96),(R u82 Z1115 82)⟩,⟨Z1403,Z2965,Z4082,Z1403⟩⟩,⟨⟨Z548,Z1886,Z3697,Z548⟩,⟨(R u82 Z903 82),(R (R Z2219 u111 111) u123 123),Z3919,(R u82 Z903 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2630,(R Z4013 u124 124),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),Z4111,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1628 u31 31) u64 64),Z3462,(R (R Z4140 u112 112) u126 126)⟩,⟨Z654,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3764,Z654⟩,⟨(R u18 Z983 18),(R (R Z2299 u47 47) u61 61),Z3949,(R u18 Z983 18)⟩,⟨Z1268,Z2753,(R Z4048 u124 124),Z1268⟩⟩,⟨⟨Z346,(R u98 Z1732 98),Z3560,(R Z4160 u124 124)⟩,⟨Z777,Z2091,Z3841,Z777⟩,⟨(R Z1074 u69 69),Z2341,(R Z3972 u112 112),(R Z1074 u69 69)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u128 (R u120 Z2903 120) 128),(R Z4066 u96 96),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z518,(R u40 (R u34 Z1812 34) 40),Z3619,Z518⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3896,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1135,(R u34 (R u18 Z2560 18) 34),Z3993,Z1135⟩,⟨Z1413,Z2989,Z4091,Z1413⟩⟩,⟨⟨Z565,(R u40 (R u34 Z1906 34) 40),Z3718,Z565⟩,⟨(R u82 Z914 82),Z2223,(R Z3925 u96 96),(R u82 Z914 82)⟩,⟨Z1190,(R (R Z2645 u119 119) u123 123),(R Z4019 u96 96),Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),Z3321,Z4117,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1504,Z3337,Z4125⟩,⟨Z621,(R u34 Z1922 34),Z3735,Z621⟩,⟨Z940,Z2231,Z3933,Z940⟩,⟨(R u120 Z1212 120),(R Z2670 u56 56),Z4034,(R u120 Z1212 120)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1663 1) 34),Z3489,Z4147⟩,⟨Z695,(R u40 Z2013 40),Z3799,Z695⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),(R Z3959 u124 124),(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),(R u120 Z2795 120),Z4054,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1769,Z3579,(R u1 Z411 1)⟩,⟨Z785,Z2117,Z3860,Z785⟩,⟨(R u18 Z1088 18),Z2364,(R Z3979 u124 124),(R u18 Z1088 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),(R Z4071 u96 96),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z528,(R u98 Z1829 98),Z3637,Z528⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2191 u47 47) u59 59),(R Z3903 u96 96),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u55 Z1148 55),(R u98 (R u82 Z2587 82) 98),(R Z3999 u112 112),(R u55 Z1148 55)⟩,⟨Z1455,(R (R Z3092 u59 59) u64 64),(R Z4102 u126 126),Z1455⟩⟩⟩,⟨⟨⟨Z184,Z1513,Z3417,(R Z4131 u124 124)⟩,⟨Z631,(R u55 (R u40 Z1961 40) 55),Z3745,Z631⟩,⟨Z961,Z2243,(R Z3939 u126 126),Z961⟩,⟨(R u120 Z1224 120),(R u55 Z2703 55),Z4039,(R u120 Z1224 120)⟩⟩,⟨⟨Z315,(R u98 (R u65 Z1689 65) 98),Z3498,(R Z4151 u126 126)⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 Z2029 40),Z3820,(R (R Z748 u31 31) u47 47)⟩,⟨Z1046,Z2330,Z3964,Z1046⟩,⟨(R u82 Z1319 82),(R u63 (R u55 Z2821 55) 63),Z4058,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1789,Z3595,(R u1 Z423 1)⟩,⟨Z796,(R u34 Z2128 34),Z3866,Z796⟩,⟨(R u82 Z1107 82),Z2511,Z3985,(R u82 Z1107 82)⟩,⟨Z1399,(R (R Z2960 u123 123) u125 125),(R (R Z4077 u96 96) u124 124),Z1399⟩⟩,⟨⟨Z532,Z1875,Z3651,Z532⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2196 u47 47) u59 59),Z3911,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1178 u119 119),(R u55 Z2601 55),Z4007,(R Z1178 u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3196,Z4107,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1534,Z3445,(R Z4135 u112 112)⟩,⟨Z643,(R u55 Z1974 55),Z3760,Z643⟩,⟨(R u18 Z971 18),(R (R Z2275 u112 112) u124 124),Z3945,(R u18 Z971 18)⟩,⟨Z1251,(R (R Z2748 u119 119) u125 125),Z4043,Z1251⟩⟩,⟨⟨Z334,(R u34 Z1719 34),Z3536,(R Z4156 u124 124)⟩,⟨(R (R Z774 u95 95) u111 111),Z2083,Z3835,(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,Z2335,Z3969,Z1064⟩,⟨Z1341,(R (R u55 Z2829 55) u56 56),(R Z4063 u124 124),Z1341⟩⟩,⟨⟨Z497,(R u34 Z1801 34),Z3615,Z497⟩,⟨Z808,(R u34 Z2135 34),Z3875,Z808⟩,⟨Z1129,Z2539,Z3990,Z1129⟩,⟨Z1404,Z2966,Z4084,Z1404⟩⟩,⟨⟨Z557,Z1892,Z3703,Z557⟩,⟨(R u82 Z906 82),(R Z2220 u123 123),Z3921,(R u82 Z906 82)⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),(R Z4014 u124 124),Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),(R Z4112 u124 124),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1629 u31 31) u64 64),Z3463,Z4141⟩,⟨Z660,(R (R Z2006 u104 104) u111 111),Z3765,Z660⟩,⟨(R u18 Z985 18),(R (R Z2300 u47 47) u61 61),Z3951,(R u18 Z985 18)⟩,⟨Z1274,Z2762,(R Z4049 u126 126),Z1274⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u98 Z1735 98),Z3572,(R Z4161 u126 126)⟩,⟨Z780,Z2093,Z3848,Z780⟩,⟨(R Z1075 u69 69),Z2343,Z3973,(R Z1075 u69 69)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u120 (R (R Z2908 u104 104) u119 119) 120),(R Z4067 u96 96),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z520,(R u34 Z1813 34),Z3620,Z520⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3897,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u55 Z1136 55),(R u34 (R u18 Z2561 18) 34),Z3994,(R u55 Z1136 55)⟩,⟨Z1423,Z2990,Z4092,Z1423⟩⟩,⟨⟨Z588,(R u34 Z1911 34),Z3719,Z588⟩,⟨(R u82 (R Z916 u66 66) 82),Z2224,Z3927,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1196,(R (R Z2646 u119 119) u123 123),Z4021,Z1196⟩,⟨Z1500,Z3325,Z4118,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
