import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 133602945179827) (lf 120960977551514) (lf 3228003)) (node (lf 954862087519273109) (lf 1414163272302936090) (lf 13282128667113555558440) (lf 117657945423896)) (node (lf 157232243326990) (lf 14564270279) (lf 66528306159669) (lf 128654538260526)) (node (lf 129205167038635) (lf 16309215443) (lf 3326251) (lf 14630748250))) (node (node (lf 2885787659) (lf 7852171285) (lf 121510733455517) (lf 3285391)) (node (lf 118209782161559) (lf 33539064438813) (lf 130307900137643) (lf 117658213859356)) (node (lf 434217) (lf 5436448843) (lf 1711436585663037500) (lf 12214829110)) (node (lf 90673421238059478307651596) (lf 14832836821) (lf 3277113) (lf 1015909))) (node (node (lf 25840603766799) (lf 1396146124410372118) (lf 128658297356515) (lf 3539321)) (node (lf 7969822186296669536392) (lf 175926223011888) (lf 1067481769849749676) (lf 119857371365406)) (node (lf 127005338443943) (lf 14027415751) (lf 3211529) (lf 786496)) (node (lf 3154468879) (lf 118761685926086) (lf 3227973) (lf 3154468879))) (node (node (lf 1269911) (lf 66524816023605) (lf 6913024071) (lf 9664225296)) (node (lf 12550660251) (lf 14430052551) (lf 64329148424243) (lf 786467)) (node (lf 12416524455) (lf 1712273) (lf 3522845) (lf 119861129461846)) (node (lf 35737416572945) (lf 66526963769417) (lf 3490135) (lf 35737416572945)))) (node (node (node (lf 1543626759) (lf 12550856883) (lf 53332555817037) (lf 3178857)) (node (lf 47830836387863) (lf 102816351084699) (lf 1925227) (lf 126454038577176)) (node (lf 10671595673) (lf 15638143177) (lf 112434676543674628493180980) (lf 102266795671606)) (node (lf 128654538801323) (lf 5973385299) (lf 3211569) (lf 15704342624))) (node (node (lf 2885902347) (lf 12685090997) (lf 121510263619740) (lf 3391859)) (node (lf 118209782210711) (lf 68723839311917) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 1876137) (lf 7315529805) (lf 3187075) (lf 119859250413626)) (node (lf 15906218155) (lf 16443416725) (lf 3506491) (lf 15436021862))) (node (node (lf 10671497359) (lf 828762948696850582) (lf 860261) (lf 3391869)) (node (lf 50031738724379) (lf 680003) (lf 201217742258222) (lf 126454441230366)) (node (lf 126455515512999) (lf 13960298694) (lf 3178773) (lf 15704342592)) (node (lf 97318524510351) (lf 118761685827734) (lf 3162439) (lf 97318524510351))) (node (node (lf 1728667) (lf 94298575369917379513745432) (lf 128108608643271) (lf 126453501706256)) (node (lf 981886983952629915) (lf 126458200129735) (lf 1666395641519685682) (lf 983075)) (node (lf 15637881001) (lf 63228026216531) (lf 3473695) (lf 126458199326806)) (node (lf 11879702673) (lf 119311441666201) (lf 3440987) (lf 11879702673)))) (node (node (node (lf 4764917767) (lf 1482805) (lf 68725718605901) (lf 3359083)) (node (lf 47832447049751) (lf 103366643761306) (lf 59930565173323) (lf 10201563160)) (node (lf 10604478608) (lf 58829979607051) (lf 1693419988130267224) (lf 119858981978166)) (node (lf 4094009387) (lf 7852466261) (lf 3309875) (lf 15435874405))) (node (node (lf 24740957921293) (lf 16443220149) (lf 193520556802128) (lf 3309941)) (node (lf 10330573028832560988180) (lf 95509714830349899516968988) (lf 68726792478797) (lf 10469998620)) (node (lf 125356406571176) (lf 7315496973) (lf 3285391) (lf 126456320278586)) (node (lf 8707709976289488486540) (lf 48934106488855) (lf 3375425) (lf 15704490090))) (node (node (lf 1187857) (lf 35737953558581) (lf 1908965) (lf 3506557)) (node (lf 50031738707979) (lf 696393) (lf 15906513073) (lf 10604216350)) (node (lf 3288670247) (lf 1712209) (lf 3375385) (lf 14362001475)) (node (lf 96768768688270) (lf 66526426882133) (lf 3244369) (lf 96768768688270))) (node (node (lf 1243039680132481045) (lf 101717107875993) (lf 127558852821190) (lf 9664692240)) (node (lf 10478164998020038606860) (lf 7047028807) (lf 134156727894226) (lf 11677466670)) (node (lf 32438747504683) (lf 120410953392339) (lf 3195173) (lf 14362312790)) (node (lf 32439284441139) (lf 1558296054712647754) (lf 3318163) (lf 32439284441139)))) (node (node (node (lf 92919001391241) (lf 4094107701) (lf 68725987057741) (lf 3342701)) (node (lf 12282175639) (lf 35738222026797) (lf 7181262891) (lf 100066027552796)) (node (lf 352291) (lf 129207314784459) (lf 68727329366109) (lf 126456051843126)) (node (lf 7315267629) (lf 7852433429) (lf 3424567) (lf 16241279077))) (node (node (lf 112161730035853) (lf 30239992635415) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 14563877015) (lf 103915929829532) (lf 15906726093) (lf 102265185058846)) (node (lf 30239724199943) (lf 14832771277) (lf 3449251) (lf 12483264570)) (node (lf 26941189316623) (lf 1540279456911376406) (lf 3522881) (lf 26941189316623))) (node (node (lf 10035389090457605750792) (lf 66524816023607) (lf 7047274595) (lf 85771570872336)) (node (lf 120407194837147) (lf 1745101) (lf 1712305) (lf 524323)) (node (lf 7046832169) (lf 1712333) (lf 3244315) (lf 15704342595)) (node (lf 35737416622125) (lf 66526426882121) (lf 3342675) (lf 35737416622125))) (node (node (lf 14295441557) (lf 33539064422427) (lf 127008761233574) (lf 100065759117336)) (node (lf 1302559) (lf 7047159881) (lf 133605831098546) (lf 11677728814)) (node (lf 90068884478223274941366282) (lf 14698586323) (lf 3326245) (lf 126458467762266)) (node (lf 11289920813158069854242) (lf 121510733439179) (lf 3490145) (lf 11289920813158069854242))))) (node (node (node (node (lf 1006706695) (lf 12550840499) (lf 120410617757850) (lf 3309923)) (node (lf 1237015) (lf 1414162721943142426) (lf 15638257865) (lf 119856968712216)) (node (lf 1288046537603203086) (lf 15638012103) (lf 68727597867093) (lf 133052584837166)) (node (lf 129205167055019) (lf 16309248211) (lf 3457325) (lf 827488))) (node (node (lf 1812062219) (lf 12416622771) (lf 121510733389981) (lf 3342703)) (node (lf 12282224791) (lf 68723570860077) (lf 129207851638955) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 1711436585662906428) (lf 12482773050)) (node (lf 11879686315) (lf 16443449557) (lf 3359035) (lf 1876092))) (node (node (lf 25840603750411) (lf 828762948696850582) (lf 133056343867619) (lf 3187075)) (node (lf 1269787) (lf 175926222979120) (lf 876647) (lf 10603986974)) (node (lf 127005875314855) (lf 14027415695) (lf 3244303) (lf 827456)) (node (lf 3154436111) (lf 972895731106496662) (lf 3260741) (lf 3154436111))) (node (node (lf 1466519) (lf 35737953443865) (lf 6913024039) (lf 117657408552976)) (node (lf 14698143899) (lf 15503794375) (lf 63228563054643) (lf 15435874339)) (node (lf 11342766217) (lf 1728595) (lf 3359007) (lf 14362083414)) (node (lf 11215841098488869093392) (lf 66526963769369) (lf 3539287) (lf 11215841098488869093392)))) (node (node (node (lf 2617368583) (lf 133603213631667) (lf 68725987057755) (lf 3211625)) (node (lf 47832447000599) (lf 846779546229620890) (lf 7315742819) (lf 128653061865496)) (node (lf 10671595665) (lf 15638012041) (lf 134706483601589) (lf 12214337590)) (node (lf 128655344107691) (lf 6241820755) (lf 3162419) (lf 16241279072))) (node (node (lf 5033385995) (lf 12416622741) (lf 53332555800657) (lf 3424627)) (node (lf 1253401) (lf 68723839311901) (lf 129758144315562) (lf 128653330300956)) (node (lf 1482925) (lf 5436448781) (lf 3195139) (lf 12483035194)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3522875) (lf 15436054630))) (node (node (lf 11745239183) (lf 101167352037526) (lf 893029) (lf 3416479)) (node (lf 32437673615371) (lf 811075) (lf 1941737) (lf 128653464518686)) (node (lf 126456052383911) (lf 13960298638) (lf 3277077) (lf 16241279040)) (node (lf 97318524477583) (lf 118211594469526) (lf 3342663) (lf 97318524477583))) (node (node (lf 1728691) (lf 94300641405253634983526424) (lf 128108608643239) (lf 128652524994576)) (node (lf 1286173) (lf 1646665) (lf 1666395090623021106) (lf 1015843)) (node (lf 15637749897) (lf 12470404365078758056002) (lf 3490079) (lf 128657222615126)) (node (lf 11879686289) (lf 119311374647496) (lf 3490139) (lf 11879686289)))) (node (node (node (lf 4765048839) (lf 3825639475) (lf 68725718605853) (lf 3178861)) (node (lf 47832446984199) (lf 102816283967642) (lf 59930564976683) (lf 86871887822876)) (node (lf 10604445840) (lf 12175328511995280900106) (lf 1693419988130267192) (lf 12214599734)) (node (lf 3020251149) (lf 5973385237) (lf 3326259) (lf 15436914790))) (node (node (lf 42333143965709) (lf 1499191) (lf 193520556769360) (lf 3342709)) (node (lf 10330573028832560988168) (lf 103916399665309) (lf 68726792478765) (lf 10603487262)) (node (lf 1368103) (lf 14027432139) (lf 3293443) (lf 128655343566906)) (node (lf 1433647) (lf 1540279456911474758) (lf 3408193) (lf 16241328242))) (node (node (lf 44533509398543) (lf 66524279136309) (lf 1941733) (lf 3539325)) (node (lf 10404369013426366930954) (lf 11953940565911115726914) (lf 1908945) (lf 11677319203)) (node (lf 3825541159) (lf 53331750395921) (lf 3424537) (lf 14630469699)) (node (lf 96768768655502) (lf 53332287348809) (lf 3162451) (lf 96768768655502))) (node (node (lf 1243039680132513813) (lf 101716906541208) (lf 127558852821158) (lf 85772107743256)) (node (lf 12684861589) (lf 5973352521) (lf 134156727894194) (lf 11677491246)) (node (lf 58827831877675) (lf 133605092925651) (lf 3227941) (lf 14630518874)) (node (lf 63225610018867) (lf 1558296054712647706) (lf 3375457) (lf 63225610018867)))) (node (node (node (lf 109962438246537) (lf 3825639445) (lf 53332555702301) (lf 3162479)) (node (lf 14429659287) (lf 35738222026781) (lf 13355929156955920744490) (lf 102265050841116)) (node (lf 417827) (lf 15772377291) (lf 68727329235005) (lf 128655075131446)) (node (lf 4094009357) (lf 14564368595) (lf 3506487) (lf 16242221170))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 14563877013) (lf 35738222010417) (lf 15906726061) (lf 10603724830)) (node (lf 56628540137479) (lf 15906513101) (lf 3514795) (lf 548928)) (node (lf 3288719399) (lf 1540278906820018198) (lf 3547567) (lf 3288719399))) (node (node (lf 7674638247921714299016) (lf 66524279136297) (lf 57731273482279) (lf 100065222246416)) (node (lf 12550643867) (lf 125358554317000) (lf 129757943038128) (lf 548899)) (node (lf 3825541129) (lf 14027432081) (lf 3375389) (lf 16241279043)) (node (lf 35737416622121) (lf 66526426882073) (lf 3359063) (lf 35737416622121))) (node (node (lf 12147990677) (lf 32439015923739) (lf 1908841) (lf 102264782405656)) (node (lf 1288046537603203086) (lf 5973286921) (lf 2007157) (lf 11677769774)) (node (lf 90068884532266470469812234) (lf 16309199059) (lf 3309863) (lf 128657491050586)) (node (lf 11289920815357093109794) (lf 120960977617098) (lf 3514795) (lf 11289920815357093109794))))) (node (node (node (node (lf 1543577607) (lf 133603213615283) (lf 1810525) (lf 3342691)) (node (lf 17044108140551) (lf 103916399648939) (lf 15638257833) (lf 10201333784)) (node (lf 10671579279) (lf 13490512009) (lf 68727597867061) (lf 11677925422)) (node (lf 102266259734699) (lf 1089990970954121427) (lf 3359023) (lf 1876064))) (node (node (lf 2885804043) (lf 12685058227) (lf 121510666338508) (lf 3482023)) (node (lf 14429708439) (lf 68723570860061) (lf 129758144512202) (lf 10469769244)) (node (lf 1417385) (lf 7315497035) (lf 1711436585126035516) (lf 12482797626)) (node (lf 12684992683) (lf 14564368533) (lf 3391803) (lf 128658296356966))) (node (node (lf 25840603750407) (lf 101167352135846) (lf 133056612303075) (lf 3219847)) (node (lf 32437673631771) (lf 581699) (lf 876591) (lf 10604027934)) (node (lf 127005875364007) (lf 14027382927) (lf 3457297) (lf 1876032)) (node (lf 11142049619144025096206) (lf 118761685926038) (lf 3293509) (lf 11142049619144025096206))) (node (node (lf 1728663) (lf 66524816023593) (lf 6912794663) (lf 119856431841296)) (node (lf 120409073901723) (lf 127008023060679) (lf 1666395641519816786) (lf 15704342563)) (node (lf 15637749927) (lf 63227757764691) (lf 3408159) (lf 14362124374)) (node (lf 11879702701) (lf 66526426767385) (lf 3359067) (lf 11879702701)))) (node (node (node (lf 4764852231) (lf 16308953267) (lf 53332555816989) (lf 3309929)) (node (lf 30238650327047) (lf 103366643826858) (lf 7315742795) (lf 133051108442136)) (node (lf 10671562897) (lf 8560262142083443769480) (lf 134705476960436) (lf 12214362166)) (node (lf 1417261) (lf 7852433491) (lf 3195187) (lf 983136))) (node (node (lf 5033517067) (lf 16443187381) (lf 1585320401323098192) (lf 3506547)) (node (lf 48932092846103) (lf 68723570810909) (lf 129207784521898) (lf 133051376877596)) (node (lf 1876141) (lf 7315628109) (lf 3227907) (lf 12483076154)) (node (lf 15906250925) (lf 1761367) (lf 3309885) (lf 133056611369066))) (node (node (lf 11745353871) (lf 100617260679318) (lf 958565) (lf 3441021)) (node (lf 50029859659787) (lf 598083) (lf 1941713) (lf 133051511095326)) (node (lf 126456052433063) (lf 13960265870) (lf 3326229) (lf 983104)) (node (lf 96218744414351) (lf 1777753) (lf 3162443) (lf 96218744414351))) (node (node (lf 945853788618670228) (lf 94300641436780481642561560) (lf 128108608413863) (lf 133050571571216)) (node (lf 51131384569877) (lf 5436416071) (lf 134706483716307) (lf 100067235512366)) (node (lf 8560118009301034123400) (lf 12470512451469814947906) (lf 3522847) (lf 133055269191766)) (node (lf 11879653521) (lf 119311240331416) (lf 3539291) (lf 11879653521)))) (node (node (node (lf 22541666230281) (lf 4094074931) (lf 68725987057749) (lf 3244397)) (node (lf 10256777044238889312262) (lf 1548349) (lf 7181459531) (lf 10469269532)) (node (lf 10470228112) (lf 14698520779) (lf 1693419988130136120) (lf 12214640694)) (node (lf 7315234859) (lf 7852499029) (lf 3359031) (lf 15704342629))) (node (node (lf 95118293082253) (lf 31339772796951) (lf 1585320401323098192) (lf 3252619)) (node (lf 10330573028832560971784) (lf 103916399599773) (lf 68726792233005) (lf 95668115193886)) (node (lf 30239724216359) (lf 14832738507) (lf 3326211) (lf 133053390143546)) (node (lf 26941189349415) (lf 12617969311018801217558) (lf 3440961) (lf 16241361010))) (node (node (lf 44533509398537) (lf 35737953558569) (lf 2007269) (lf 3383707)) (node (lf 10671595675) (lf 1679561) (lf 1908913) (lf 12214255651)) (node (lf 7046766631) (lf 53331750363153) (lf 3490073) (lf 786499)) (node (lf 96218677297294) (lf 66526963769431) (lf 3277139) (lf 96218677297294))) (node (node (lf 10537345173) (lf 1531963) (lf 1044962122311188646) (lf 86871619387416)) (node (lf 14832607389) (lf 7047094345) (lf 134156727763122) (lf 117659421818926)) (node (lf 58827831894059) (lf 14430150867) (lf 3260709) (lf 14630559834)) (node (lf 63225878470707) (lf 1558296054712582170) (lf 3408225) (lf 63225878470707)))) (node (node (node (lf 109962438312073) (lf 7852204085) (lf 68725987057693) (lf 3211631)) (node (lf 100615985504407) (lf 68723839311931) (lf 130307900334283) (lf 10469507100)) (node (lf 811043) (lf 128657491853515) (lf 68726792364093) (lf 133053121708086)) (node (lf 7315365933) (lf 14832804051) (lf 3522871) (lf 983141))) (node (node (lf 17043571204107) (lf 1396146674501828630) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 119309428007061) (lf 1441187618913452080) (lf 130307900154029) (lf 10603749406)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 3547567) (lf 14362001472)) (node (lf 3288719375) (lf 119311441748167) (lf 3178821) (lf 3288719375))) (node (node (lf 1466517) (lf 66524279136281) (lf 7047274567) (lf 102264245534736)) (node (lf 14698127515) (lf 1630279) (lf 1990771) (lf 14362001443)) (node (lf 7046897705) (lf 1712329) (lf 3391773) (lf 983107)) (node (lf 35737416622097) (lf 66526963769429) (lf 3408215) (lf 35737416622097))) (node (node (lf 99516339658901) (lf 1414163272303001642) (lf 66527500755017) (lf 10201071640)) (node (lf 157232243359766) (lf 7047028745) (lf 68727597867123) (lf 15369355310)) (node (lf 102816082665643) (lf 133605361377491) (lf 3244331) (lf 133055537627226)) (node (lf 102816619602099) (lf 990912328639266970) (lf 3539297) (lf 102816619602099))))) (node (node (node (node (lf 2617319431) (lf 16308936883) (lf 53332555817045) (lf 3359079)) (node (lf 30238650343447) (lf 103916399583387) (lf 1049465172316979368) (lf 15369175064)) (node (lf 87421510402190) (lf 14564335817) (lf 112434528969722038816768052) (lf 11677958190)) (node (lf 1053944579064430763) (lf 1744981) (lf 3522863) (lf 15435874400))) (node (node (lf 5033287691) (lf 16443154611) (lf 121510666272924) (lf 3359091)) (node (lf 14429905047) (lf 68723839311925) (lf 129758144512170) (lf 15369207836)) (node (lf 1482921) (lf 6241787981) (lf 3162371) (lf 117660227125306)) (node (lf 11611234445) (lf 16443482325) (lf 3440955) (lf 133056342933606))) (node (node (lf 9961448974183116652550) (lf 101167352135830) (lf 827491) (lf 3375485)) (node (lf 50029859676187) (lf 614467) (lf 843823) (lf 15369224222)) (node (lf 100067236446375) (lf 13624729743) (lf 3522833) (lf 15435874368)) (node (lf 97318524510375) (lf 972895731106496662) (lf 3342661) (lf 97318524510375))) (node (node (lf 1466523) (lf 66524816023577) (lf 13208337187768711561254) (lf 9664462864)) (node (lf 14698373275) (lf 15503909063) (lf 1666395641519816754) (lf 16241279011)) (node (lf 12416589993) (lf 63228026200147) (lf 3440927) (lf 15369683030)) (node (lf 11879702697) (lf 119311441764505) (lf 3391835) (lf 11879702697)))) (node (node (node (lf 2617434119) (lf 16308986035) (lf 68725718605909) (lf 3342697)) (node (lf 47830836371463) (lf 103366643826842) (lf 7315742763) (lf 10201530392)) (node (lf 10537345169) (lf 1663051) (lf 66528305946681) (lf 117659958689846)) (node (lf 3288703019) (lf 6241853525) (lf 3277107) (lf 1015904))) (node (node (lf 15944059559947) (lf 12685058197) (lf 193520556802136) (lf 3539315)) (node (lf 48932092846101) (lf 68723570745373) (lf 1941613) (lf 10469965852)) (node (lf 1876149) (lf 6241755149) (lf 3260675) (lf 15369453626)) (node (lf 15906349229) (lf 48934106587159) (lf 3350935) (lf 15704457322))) (node (node (lf 95668115996815) (lf 1515577) (lf 1876195) (lf 3473789)) (node (lf 50031738740763) (lf 630857) (lf 1941681) (lf 10604183582)) (node (lf 1384489) (lf 13557612686) (lf 3211543) (lf 1015872)) (node (lf 96768768688294) (lf 53332287348821) (lf 3342667) (lf 96768768688294))) (node (node (lf 1220629) (lf 101717107974297) (lf 127008828350631) (lf 9664659472)) (node (lf 10478164998020038606868) (lf 5973286983) (lf 133605898215603) (lf 102266258800686)) (node (lf 1400875) (lf 12470512453668838203458) (lf 3178789) (lf 14362280022)) (node (lf 1466419) (lf 1794139) (lf 3244381) (lf 1466419)))) (node (node (node (lf 9740205152083120300038) (lf 7852171315) (lf 53332555767837) (lf 3309933)) (node (lf 10671562903) (lf 35738222026805) (lf 7181459499) (lf 95667980976156)) (node (lf 319523) (lf 15772262603) (lf 1693419987324829752) (lf 15369420854)) (node (lf 3288702989) (lf 6241820693) (lf 3408183) (lf 15705350250))) (node (node (lf 112161729937549) (lf 31339772698647) (lf 1859683) (lf 3375481)) (node (lf 10268893321) (lf 103916332548268) (lf 13429720636300764741676) (lf 100066161770526)) (node (lf 56628540153895) (lf 15906480331) (lf 3350935) (lf 12483231802)) (node (lf 3288719403) (lf 1540279456911474710) (lf 3506497) (lf 1015928))) (node (node (lf 10035389090457605750796) (lf 35737953558553) (lf 1892455) (lf 83572547584016)) (node (lf 102815008792731) (lf 1745097) (lf 15638077617) (lf 12482723875)) (node (lf 3825606697) (lf 1513254010118275088) (lf 3522841) (lf 15435874371)) (node (lf 1450033) (lf 53332287348761) (lf 3293523) (lf 1450033))) (node (node (lf 12147957909) (lf 33539064487963) (lf 127558852591782) (lf 95667712540696)) (node (lf 8117414155484147122316) (lf 5436416009) (lf 1099011914909499570) (lf 119858445107246)) (node (lf 58827831861259) (lf 133605361361107) (lf 3309861) (lf 15369715802)) (node (lf 11289668611578937106466) (lf 1558295504352788506) (lf 3440993) (lf 11289668611578937106466)))) (node (node (node (lf 1006739467) (lf 7852236853) (lf 105180088500219139439820828) (lf 3244399)) (node (lf 118208171548823) (lf 68723570860085) (lf 130307900334251) (lf 10469531676)) (node (lf 368681) (lf 1679437) (lf 1711436585663037532) (lf 12214796342)) (node (lf 7315234829) (lf 16443416787) (lf 3211577) (lf 1876088))) (node (node (lf 17043571204103) (lf 1396146674501730326) (lf 133606435250403) (lf 3506553)) (node (lf 14564139161) (lf 175926223011896) (lf 15906480301) (lf 117658348077086)) (node (lf 100617059377319) (lf 15906480269) (lf 3383707) (lf 14630469696)) (node (lf 3154468903) (lf 119311441649815) (lf 3195205) (lf 3154468903))) (node (node (lf 1728661) (lf 35737953542169) (lf 7047274535) (lf 9664200720)) (node (lf 120409073885339) (lf 12027736542807803314182) (lf 64329148555315) (lf 14630469667)) (node (lf 11879653543) (lf 14027399313) (lf 3490077) (lf 1015875)) (node (lf 35737416605713) (lf 66526426865689) (lf 3424599) (lf 35737416605713))) (node (node (lf 117108525703317) (lf 1414163272303001626) (lf 66527500754985) (lf 10201096216)) (node (lf 157232243359758) (lf 14027399367) (lf 66528306159701) (lf 126455514972206)) (node (lf 129204361732267) (lf 14698602707) (lf 3309867) (lf 14630715482)) (node (lf 12282405043) (lf 120960977617050) (lf 3162467) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2a3dcc30705b5 0x181a3ddc34f05fe 0x19542b146078caa 0x3f43dec5b10ac7) (w 0x1f061f186888f7f 0xb023e1c6550b61 0x33c07e47c58f7a 0x1f26030828e8f8f)) (q (w 0x1e1a2dcc53d0b71 0x16da3e0c7a90f82 0x1f2e2b582c30a76 0x16d43e6c63d0c75) (w 0xb0c3e8c5130f9f 0x1f56067872a8fa7 0xb6a3ebc43f08e1 0x19542c247d987d2))) (q (q (w 0x1f6e31e85f68b0b 0x1f7e21987dd8c76 0x158c2f947e18a2a 0x1f9632a86368fc7) (w 0x17ca3f3c2670a29 0x1f8c21947e98caa 0x168e32a85a28fd7 0x1fbe14087ed8be6)) (q (w 0x48c2e285f10aed 0xb0a3f9c2d30fe3 0x3f23fac5150f9e 0x1f942ca47f78fd6) (w 0x1fe618d83fa8fcb 0xfea3fdc24f048d 0xccc3dc47fd86fa 0xb6a400c34d0fff)))) (q (q (q (w 0x91a1adc35b06be 0x18fa1afc099041a 0x17cc21948038a76 0x201e29e856c900b) (w 0x129a404c0cf01fe 0x60c0ea480b82de 0x203e1058246901b 0x1f1a408c20b0519)) (q (w 0x20c12348138122 0x205e07183fe902b 0xd3a40cc0cf01fd 0x5a412248019002) (w 0x162a40dc14308ee 0x7e42b7858b8c86 0x2a4083481d8246 0x208612c823a903f))) (q (q (w 0x208e181846d090d 0x1432412c29d0579 0xd6416d4827845a 0x402415c2ff1053) (w 0x168c2d8482d810e 0x20c62b38100905f 0x20ce351831b0d55 0xb4c2f786350b81)) (q (w 0x514239441f883e 0xb043de81008bdf 0x192432585f4906b 0x1bb241cc431106f) (w 0x17ec2fc483b809a 0x10c441fc5b7107b 0x14e629c85989083 0x1f8c2184843847e))))) (q (q (q (q (w 0x192432585b2908b 0x1792424c2c1108f 0x21362f9884b8caa 0x1692427c53b0b51) (w 0x21462b285a58c96 0x1ca2427c84f0bd5 0x191a429c0db01ba 0x210416048559096)) (q (w 0x152c310857490af 0xd22038c0710246 0xf9c3ec485985ce 0x216e41f82c08fb3) (w 0x165242ec04d0df1 0x200c28a485f8caa 0x21863e785149007 0x8fc431c85f0b61))) (q (q (w 0x219e0f7827e90cb 0x8fc434c53b0b35 0x18f42ef486b8ad6 0xee4437c56710db) (w 0x21ce32a85da90e3 0x14e42b348758c6e 0x161e29e858690ef 0x1dba401c8030bc1)) (q (w 0x21e639e870f04b2 0x1c7a43dc1450499 0x21f6389870f07aa 0x192243fc8730be5) (w 0x14ec2b548818c96 0x1d0412c878c8a77 0x19142b8456b8e26 0x742441c1230b3e)))) (q (q (q (w 0x14c42c74885809a 0x4c2298c57503f6 0x16f416948878ece 0x222e3d181309113) (w 0x15e2446c4c70901 0x1fc229bc1230a6e 0xa322bcc2d30436 0x5f43f8c29100ce)) (q (w 0x176e2ed83b8911f 0x2246227845509e5 0x12aa449c37f0789 0x13408348958306) (w 0x226621f84a6912f 0x177444dc64b0bcd 0x227e21f84f8913b 0x3ea450c2e10699))) (q (q (w 0xfca07dc5e3100e 0x121423b48a386d2 0x18f441848a58282 0x13c1a645998b32) (w 0x229e43881009063 0x752454c14508ed 0xa6c35848ab828a 0xa6c39a48ad853a)) (q (w 0xaac38348af8d5a 0xaac3d848b18d2e 0x1f2c08048b38d56 0x1e74441826a916b) (w 0x1a940638772916f 0x113c22a84f09173 0x5fc25e84a89177 0x12fc26d44a9862e)))))) (q (q (q (q (q (w 0xdd41e244bd86b2 0x82412344bf87ce 0x1c1245fc099117b 0x1e22460c6f507aa) (w 0x231637c88c3898a 0x1a943c784130ee5 0xd74241830c918f 0x6940d784aa861b)) (q (w 0x184632a86109193 0x18aa465c1dd0585 0x23362d3862b8c7a 0x16c4313c6550c4d) (w 0x234642382be919f 0x165a469c8470a45 0x8ec46ac6290c96 0x23663ee843491af))) (q (q (w 0xd3246dc5a30c6d 0x114c26048dd86a2 0x88c114828e8983 0x2386440863891bf) (w 0x9fa471c5b1057d 0x149a472c2bf105e 0x42b788e78c86 0x11ec28948e98246)) (q (w 0x23b627f851491d7 0x1b3a477c3e30a29 0x192c31448f189fa 0x1ebc12c87488c53) (w 0x23c647886d091e7 0x247ac1ef0485 0xba2293c5290a4e 0xf8c21a452985fe)))) (q (q (q (w 0x23de27e84e8886b 0x23e611f87e50a2d 0x23ee1a785290695 0x74c47ec1a30315) (w 0xe7421448ff83aa 0x95c12c868e9203 0x241641782809207 0x5d639b81750e09)) (q (w 0x241e37682590de1 0x16aa484c35d05b5 0x974477453d8a7a 0x23661f188d90b57) (w 0x191a221c44f0885 0x107428f48ef8b46 0x243612c82c29217 0x752487c7dd0a2d))) (q (q (w 0x742488c13302de 0x42435149138306 0x245e12c86ba922b 0x100a48cc1f509d5) (w 0xf0a48dc0e706fe 0xffa1e1c7d90136 0x6ac0e8491d81ce 0x57c0e8491f834a)) (q (w 0x248e0fa827e9243 0x174a492c35d0699 0x249e2de85d38c86 0x1732494c4fb0a29) (w 0x38c3bf45cd8c86 0x24b623d85169257 0x8fa497c47b08e9 0x7bc12349318266))))) (q (q (q (q (w 0x24d612e874c9267 0xf2249bc2e308e1 0x8b4139493985c2 0x24f61be84029277) (w 0xb6a49fc2e7069d 0xe8416d494185c2 0x2516026834a9287 0xffa4a3c2e10691)) (q (w 0xc5416d4949866a 0x253609282729297 0xd3a4a7c3db0a29 0x5840a44951809a) (w 0x254e1268149848e 0x14fe29f86470a49 0xb4c00088e70b79 0x239e0f888e88b7b))) (q (q (w 0x9324aac2310a19 0x82c14949578416 0x256e29e827e92b3 0x25763b080c90d41) (w 0x10ba220c44f0881 0x584098485b90b6 0x91c12682290302 0x257e105828f0526)) (q (w 0x13c24b0c37d0789 0xddc1ff8963874e 0x259e18d834892cb 0xeda298c5310245) (w 0xe8c286496990de 0x1fca4b5c4f5078a 0x9941cc8331033e 0x3c4291852504c2)))) (q (q (q (w 0x156c32382bf01de 0x1f8c21743318b62 0x2524201496d81fa 0x25be04480fc9293) (w 0x110a4b8c20b09f1 0x7fc123497388de 0x25de325856492eb 0xcc615580c70661)) (q (w 0xa024bcc43f09e1 0x166411e497b90a2 0x25f615582be8b33 0xa3a430c861057d) (w 0x14fc2f2497f81ca 0x21fc219453f87e2 0x25dc2f349818772 0x33c1fa87c70bcf))) (q (q (w 0x1fae3f580fe92ef 0x21c24c1c0c501f9 0x26164b7808907ae 0xfd24c3c2e70795) (w 0x24840ea49898816 0x129c0d184da9243 0x2134217498b8976 0x173a4c6c3f3109b)) (q (w 0x418985350b5e 0x264610586ee931f 0x17824c9c20b09e5 0xa54148486990d2) (w 0x7bc11e49958dde 0x266643b823c932f 0x1f6c217499b81fa 0x26761dc87db8bbe))))))) (q (q (q (q (q (q (w 0x17ec2cd84650481 0x4024cfc0910bf2 0x3f24d0c3b710de 0x11ca4d1c09110e2) (w 0x10ba4d2c143090a 0x269e324864b0bea 0x26ae20589a98a3e 0x17cc4cf86550bb5)) (q (w 0x13ec4d587068bb7 0x2442ed842e933f 0x171e2e382d28bb7 0xe8c4d6c0a70789) (w 0x26c60508676935f 0x26be4d7820d09e9 0x241c289845f047d 0x192432586390b2e))) (q (q (w 0x1bb4257840b0a3e 0x1c1c04184fb0dfe 0x19261d183c50df2 0x8f421787e90b29) (w 0x26ce42385248fd3 0x1bbc378829d057e 0x12bc383840b041e 0x1bb41f3867704ba)) (q (w 0x1fa24dac64909ea 0x1c1c20586ed120e 0x26de1e2808303de 0x17cc4dcc3510861) (w 0x165401d86550696 0x1bb4483823d0b32 0x27c35a87070816 0x20c4db83e30cee)))) (q (q (q (w 0x13d40f789b5078a 0x1bdc4d787050c92 0x13341a445958df2 0x26022cac59505d2) (w 0x17ec2f046498116 0x19563f684308bc3 0xfec1d3806709e9 0xf122cac5950806)) (q (w 0x12bc4cf49af80c6 0x1bdc37c849d09e2 0x26de46086f8936b 0x19c1ff49b5936a) (w 0xe9c4d789b51377 0x127427884f90746 0x16e44be45958b2a 0x241c34b89b58bfa))) (q (q (w 0x26f6084842f0de2 0xd222cec5bb0b39 0x267c37c49bf86a2 0x26d4217499f936e) (w 0x26de152827e936b 0x270628b845f1041 0x14924e1c45d0771 0x27162fc85fb0ca2)) (q (w 0xf024e3c08b1339 0x13c41d189c985ce 0x1bdc4cf8595087e 0x165421f84f1095e) (w 0x267c0338964933f 0x16562ca843f09f2 0xb6a4cfc2e90691 0x165637e85950972))))) (q (q (q (q (w 0x3f241cc8390a49 0x17c431849cb8122 0x273616985090b8a 0xeda4e7c1670495) (w 0x91a4e8c5f710da 0x50c23949d380ca 0x17062e082d293ab 0xfc24ebc5f3085d)) (q (w 0xd4440249d9909a 0x2776118828e93b7 0x12e44efc37b05b5 0xfd22cac5950dfa) (w 0x2841f649e1819e 0xb4a4f1c3c10796 0x89c28645c58b8a 0xafa4f2c4f109f2))) (q (q (w 0x1f7428849e784ce 0x27ae04d867693d3 0x27b61e683e3078a 0x1b434b807b12d5) (w 0x30c0638083041e 0x206407f81010dde 0x257c4de49ef8dfa 0x136a4afc6fd01c2)) (q (w 0x61409281a3090e 0x2941e283ed12be 0x16ec2b689ef0d6a 0xec4f6842f0bfa) (w 0xd64255899f0696 0x1bf416d8595062e 0x1c1c37c840b0e0a 0x614095896a8adb)))) (q (q (q (w 0x2524073806700c2 0xb6c18c85950956 0x257e2b686f70dfa 0xdbc493c92705a5) (w 0xce44af899e92d7 0x15b437b831907f6 0x17aa2b6c6fd05b6 0x1fb414145eb8bf6)) (q (w 0x1f0c2f2495f8862 0x1f0e048823c8bcb 0x241c11e83b10a2d 0xd444cf43b18dda) (w 0x19dc14886490946 0x1ad406b810901ea 0x1bfc10586ed0bb6 0x9fa06bc1ef0dea))) (q (q (w 0x1926067842f0fda 0xd4413e87ed0859 0x26f6255899f02de 0x271c4f7c1090ced) (w 0x192435a820d0dda 0x109c06b86ef053a 0x102c0f786f507de 0xa7432440d78df2)) (q (w 0x176c376820b0dde 0xeaa2edc40b03de 0x15b416c80d700ba 0x13c437c88c10de2) (w 0x22c3f440d789ea 0x834376890713de 0x1be40f786f5084e 0x82c06486ee884f)))))) (q (q (q (q (q (w 0x166c2b083b101de 0x17f42fd85bb0c7e 0x22c4217845d0bf2 0x1bc420581ef0d2e) (w 0x10bc22e890e8763 0xec403f867704ce 0x35c21383ab00de 0x230437885db0d6a)) (q (w 0x15b416c86f90816 0x1bd41f786ff0e0a 0x10ba037c70709ea 0x241a03fc40b0bee) (w 0x18f431d8515041a 0xeae27d80d780fe 0x241c12380831385 0x18ec2888515049e))) (q (q (w 0xeac03f863d0bbe 0x13ec38386f91182 0x1bd437f870500de 0x1bb448389c080df) (w 0x166c10683ab8de2 0x10bc2fc85fb0c7e 0x1bfc38286f90816 0x13d438381ef079a)) (q (w 0x1be2b6806f0746 0x26421d8c9af09e9 0x166c15f83ab053a 0x17e42fd85b70c7e) (w 0x19dc3788267085e 0x7bc1d883cd0fb2 0x15b416c86fd09ea 0x1be420586ff0e0a)))) (q (q (q (w 0x99c4d843ab80de 0x1fa213c6f1120e 0x1fe28a863b0c7a 0xe8c1e289ed084e) (w 0x15b437c83ab09f6 0x1be383806f0e0a 0x145c1d5c7cf057d 0xa244de86ee8bb7)) (q (w 0x108425584031162 0x1bc43fc831b080a 0x13d40f786f91182 0x1bc37b856d0b2a) (w 0x17e61d387f88bbf 0x1bc37b856d0bbe 0x1fe41d083b08bbf 0x15b403786f70bbe))) (q (q (w 0x15b403786f70bf2 0xa140d2818480df 0x15b618b82da8763 0x13ec27c88c101ad) (w 0x1bdc4e4870509e2 0x13c41d187070636 0x1bc2ca843f094a 0x23bc29140d78df2)) (q (w 0x1bf406b856c8bbf 0x1654037843f094a 0x35e133886080df 0x208a00ec1630039) (w 0x1154413456d88a2 0x143622a850c8bf3 0x2552243c451090d 0x4640bc463b874e))))) (q (q (q (q (w 0x1206224848082f3 0xc4a284c44d0a11 0x4640bd4313858e 0x141e226850682f7) (w 0x7e20fdc11b03f5 0x46c0fb41f98236 0x12de22584b683ef 0xdaa1b7c2c906dd)) (q (w 0xb241b6436b8592 0x4f608b813c86db 0x10ea16fc2c505bd 0x47421c443b823a) (w 0x47608e843c8873 0x12fa21ec4491119 0xb8c18644bf8136 0x192608d881c861b))) (q (q (w 0x263a3f4c6e9116d 0x14cc000481d858e 0x14d629a80008a67 0x2295c52b0001) (w 0x14bc000452d8a5a 0x14be2b781228003 0x48a2b7c5710245 0x15d409145718ae6)) (q (w 0x48e2bb81228ae7 0xb4a0d0c5830341 0x170c16945758b7e 0x15de30f84c885a7) (w 0x13222c1c61d0991 0x186c26445bf8c46 0x1576325855c8993 0x15122a9c63d0aa5)))) (q (q (q (w 0x18940d045458c4a 0x15562fd85548343 0x151a2afc5fb0abd 0x16ec2ab45478b76) (w 0x15862dd85608aaf 0x17222ddc6430bfd 0x190c26445c38c86 0x1636322858c8993)) (q (w 0x15ba295c6450a55 0x19142ba456f8c8a 0x172631a86008aeb 0x15c2296c6350a59) (w 0x18d42e045718c6a 0x631080008b83 0xb4a2b9c6210ae5 0x17c42eb42d38c42))) (q (q (w 0x14ce2f885328baf 0x15322e2c5f10b89 0x16bc2c0454d8b5e 0x164e2d785928b03) (w 0x10ea29ac5af0a69 0xb2c21c443b8596 0x476165811c8873 0x10e221dc4470875)) (q (w 0x111c08e4439888e 0x11162278444823b 0x18ea2b6c1650ad9 0xb741a445af88aa) (w 0x17ee06489b68be3 0xafa2ffc8ef0a41 0x1ac27946018536 0x11f423f87f28c37)))))))) (q (q (q (q (q (q (q (w 0x187e03289528c3b 0xa4c14781a50311 0x3fa311c0690c43 0x14cc2c846258bce) (w 0x145443a83b68b23 0x18ee26186fe8c6b 0x1c0231ec7cd0a2d 0xe744b146438986)) (q (w 0x13cc1cf84f88c8b 0x208e07f86b48c97 0xfda413c31d0691 0xaa429b488d8bce) (w 0x243e1b18986916f 0x21624aac5350c09 0xd8c27a4963861e 0x11da4d8c1ef131f))) (q (q (w 0xb744dbc47b0266 0x270601d80fe937b 0x270e10680a3048d 0x21824e3c1ef0ff5) (w 0xfca4f6c4fb052a 0x22c31a49ef90aa 0x179e2f383f28c6b 0xa9406489ef0a45)) (q (w 0x1394248851e93df 0xafa248c88107e2 0x212429149f18f7a 0x13f420982ab1093) (w 0x27d604583b693e7 0x18d240ac1ef1029 0x1714306463584ba 0xf6c04489a093ef)))) (q (q (q (w 0x12dc2e2861693f3 0x12024fec19d13f7 0x28062b789ff8c16 0x234a4aac9550871) (w 0x1392469c97d0826 0x28161d98a0388c2 0xf12503c31b0801 0x138428a4a0980c2)) (q (w 0x6c0604a0b847a 0x283e192881c941b 0x139a4f7c41313dd 0x22042904a1183de) (w 0x285614e88609427 0x272a50bc0c30801 0xd8c1e24a198186 0x31c20983f29437))) (q (q (w 0x187e035861e943b 0x10ca50fc62b0bd1 0xdb2510c5b7107a 0x574240436d924e) (w 0x289604f83c49447 0xfc2513c43709d5 0xc3c1f84a2986c6 0x1bc21f8363094a)) (q (w 0x28b603283c09457 0x67425b4a2f8792 0x12da518c51f0a46 0x120c23846158c2a) (w 0x111423842e585ca 0x28d621f82e49467 0x10fc4f245958b2a 0x28e621f84a4946f))))) (q (q (q (q (w 0x145251dc36f0765 0x182c511c5111446 0x10dc238460b8aea 0xdac2724a3d89ca) (w 0x12e418c84a486d7 0x29061678a22947f 0x1f6c1d94a319462 0x148a522c3631487)) (q (w 0x20fc2174a47934e 0x1ba525c2bf1493 0x293637e8a3705ae 0x22fa1b5c92706d5) (w 0x5b2493c515049e 0x15ec09e40198032 0x11e4181847282db 0x29464e8842e949f))) (q (q (w 0x1432529c29b10b5 0x10742174a558462 0x211642280fc94af 0x2966376825d0479) (w 0x100252dc07500d9 0x19c1234a5d80d2 0xcc6209833094bf 0x148a530c06b0c45)) (q (w 0x82c1224a63852a 0x299e20e843094cb 0xb6a534c24f057d 0x5e2535c4230842) (w 0x20e22bec5710afa 0x11ca41cc41d054a 0xe6c3ff4a6d828e 0x29be25c84a48fff)))) (q (q (q (w 0x1ee61d083390f71 0xafa538ca5d07f5 0x3741ff4a73853a 0x29de14e82c094eb) (w 0x93253cc0891301 0xc3c1fb4a7b8412 0x29fe14e885a94fb 0x2762540c8d10a45)) (q (w 0x21c07e4a8386c6 0x2a1e19c82da950b 0xa3a50bc405142d 0x7bc11d4a898416) (w 0x2a3615382be9517 0x14ba30dc61b09e1 0x17c2547c11d0b76 0x212c1d983f1061e))) (q (q (w 0x2a464eb85f190e6 0x267a549c2e708e1 0x1fe254ac3490602 0xc545384a978736) (w 0x172c16782de9533 0x440158535103a 0xedc1d983f107e6 0x30c0718822859f)) (q (w 0xec1d983630806 0x208e1a4834b05ba 0x162254dc0a50d69 0xc4a0f1c1e30ade) (w 0x14da2c4c8890b9a 0xe7c3fc45cd83c2 0xf5c4fa439f874e 0x2a76015858893eb)))))) (q (q (q (q (q (w 0x2a6a54fca6b0801 0xf2c54dc0830202 0x212c550c3f106c6 0x10bc2fe85f3100e) (w 0x21641a6830f0076 0xb7a551c3cd05ce 0x461db83b30022 0xf22552c3691521)) (q (w 0x2a9e4e482e700ca 0x28c2167c369059d 0xca42184a3189fa 0x28be1708a2e9553) (w 0x281643986271409 0x2a9a54bc3a1152d 0x27ac1e44aa39546 0x28c24f5c3cd07c6))) (q (q (w 0x182430989c9079a 0x1f3427284c906c6 0x17dc21b86271102 0x10c454985f30bea) (w 0x115c551835109a6 0x132638384fd0912 0x241c309c93309cd 0x145422c824f084e)) (q (w 0x17dc31387cd0a22 0x29ba213c42f0be6 0x12fc16d4933862e 0xf8c51786771266) (w 0x1bfc2218427079a 0x1bdc38384fd0992 0x1c1438186f90dfa 0xdc454b89c8884f)))) (q (q (q (w 0x21641ac835d05b6 0x1326213831b0dfa 0x12b40d4891b0309 0x1324221831b094a) (w 0x29743fc4427884e 0x20dc29144c98636 0x1bc44588a46906f 0x1324535870709fa)) (q (w 0x1bdc18d834905c6 0x1bd438186fd154a 0xa9c12c81f69463 0x1454273858d053a) (w 0x13f421b85830a46 0x133438386f1094a 0x1f3416786f70636 0x21cc42586271102))) (q (q (w 0x10b42f985f50bee 0x1bcc22b8a3106a2 0x1bd424487030da6 0x13f450289d68b1b) (w 0x1b4e37f83690e0e 0xb740738a450805 0x6a437a8349030a 0x133418d84a5095a)) (q (w 0x1b4c37b831b094a 0x1bd4460858d0886 0x1c1438186f9084e 0x16360538986884f) (w 0xc5416d814706e2 0x1bf455388590612 0x1e4036437182ca 0x281627e85228da7))))) (q (q (q (q (w 0x1bf453587071162 0x278c4258a289463 0xc740a389d705b2 0x2a9c42c89630612) (w 0x11e4549816513d6 0x1bdc37c870505ce 0x2a4c23c84d306e2 0xb7451e496385ce)) (q (w 0x13f41d984d313c7 0x1c1c43986270be2 0x10ba514c36913ae 0x11ec28887dd8fba) (w 0x214c1ff4a3d88e2 0x148c518829d1162 0xd8c21785f51102 0x28f416e82e30766))) (q (q (w 0x1c1c378887309fa 0x230451486f713ae 0x1c1437c89630dea 0x18ec3818427088a) (w 0x16aa213c4270e02 0x24408048b18fba 0x275e1b485f092c7 0x19224f1c9e30765)) (q (w 0xc3c1a54a298426 0x28f6170806e9463 0x29162e286310a0d 0x10a219ac3351285) (w 0x100c16a82d701ba 0xdf418d806f0ff2 0x13ec483851494bb 0x2a8e073840294df)))) (q (q (q (w 0x241c41089b70a2d 0x1bc40f7820b0dda 0x99c4938676936f 0x13d427d8515120e) (w 0x26ec27a49278de2 0x87c1c88a44954b 0x26b61c089ac9557 0x2aae2928aab0a3d)) (q (w 0x2a8a51eca3d0781 0xef41a44aa38706 0x298a556c31700de 0xe6c0374a6389f6) (w 0x24cc17182db155f 0x2ac637e843f0fae 0xd64559c3170691 0x24261ac8908956b))) (q (q (w 0xf124a3c35d128d 0x2a4437a4ab78702 0xc7442c4a918dee 0x1bdc54189869573) (w 0x216418783150136 0xfb4380863b079a 0x1be416a82d9155a 0x28ac37b4a83884e)) (q (w 0x165652e8595146a 0x2ae41be8a9b130d 0xb9c1a6803b0b2a 0xb6c1b9806e8b2b) (w 0xc3c5504a2b8dfa 0xc0440083490076 0x297437b8a2b05ae 0x165437f86430dfa))))))) (q (q (q (q (q (q (w 0x17f42f988071096 0x109c37c8a83085e 0x29c52c4595879a 0x11040f789870106) (w 0xe8c2ce84f109ea 0x28ac2fe867706e6 0xd7421687d905b6 0x1bf42ca835106b2)) (q (w 0xf3438284270df2 0xb5416c83ea8b2b 0x149425784da9457 0x29dc14e81d7146b) (w 0x1bc41078a598dde 0x1c1c1f7882708d2 0x29744dd86f694bb 0xe6c27884f5149a))) (q (q (w 0x249a4ddc3a30742 0x1bc452c8383041e 0x120c1808ab1104e 0x1c1c21389bb07d6) (w 0x16e438285951456 0x1f342fa88810bfa 0xf3437c842f0bee 0x29dc4ca82c09377)) (q (w 0x128c26d81d70de2 0xb5c18489e5093a 0xfd41b180c300de 0x1bf418d86f70be2) (w 0xc3c42583cd0e0e 0x26ec37f8a950c86 0x10bc2fe85f30b72 0x1bd41e684270df2)))) (q (q (q (w 0x2abc1f549958b2a 0x1494247827c9377 0x83c3774a4d853a 0x7bc3788a5d949a) (w 0x1c0429e888109ea 0x17f42fa83a30736 0xd7421683eb1376 0xf342ca899506a2)) (q (w 0x165638384270df2 0x1bfc32183811479 0x24cc4ef4995954e 0x26ee03786fd087e) (w 0x26ec4cf831b1521 0x267e03783631182 0x1bc4cf835913bd 0xa74291406f8dfa))) (q (q (w 0x249c27d86ef133f 0x1bba493c6f109ea 0x249c0f789b7149a 0x1c1c38086f1124f) (w 0x22042fe853d0b3a 0x10bc2fb87cd0bea 0x13d41268a6e936f 0x26ec0f78a5c9377)) (q (w 0x1bb24efc6f10106 0x293441086ef12e2 0x4cc23784f903de 0xb741dc86f113be) (w 0x16743838701136e 0x17cc43985fd0a7a 0x17dc3e685f51102 0x252c41149b7885e))))) (q (q (q (q (w 0xd8c2f886f706ee 0x17cc4038873136e 0x1bd437e842f0bfa 0x1c0431d806f1182) (w 0x249c37f494b80de 0x249e1bd86f10986 0x208452689910dd9 0x4cc237864b03de)) (q (w 0xee41d9836313be 0xb6c378892705ba 0x14f42ce86fd06b2 0x17d444088730bfa) (w 0x130c37f85f70f9a 0x252c1a8842d0be6 0x1bd4383806f0e02 0x120c49b406f9182))) (q (q (w 0x25643764927887e 0x40440c80910dde 0x252e1078292926f 0xafc12789c3120d) (w 0x1ad44a586ef053a 0x30c4f284a3126e 0x1bdc2f883f506c6 0xd2401d830f0636)) (q (w 0x212c38386fd069a 0x17e412345f18de2 0x26ea483c20b09ea 0x2964483814d041e) (w 0xee41d9808306c6 0x249c2f882dd0606 0x21cc1ae82d70e0e 0xe0c413414d8de2)))) (q (q (q (w 0x130c37f82e3136e 0x22043e6814d0e02 0x17d42fb85b9100e 0x1bd421785fd0be6) (w 0x1bc1ae82d51182 0x109c37c8595132a 0x1f7428b406f8e0a 0x21cc42582ce829b)) (q (w 0xfca167c42f0be6 0x163c0fb43038c4a 0xa3c53184f483ef 0x16561ea8432884f) (w 0x17c628883510fbd 0x2372312c2e713d5 0x101426447df85ba 0x12b425d818491bb))) (q (q (w 0x237437b4907894a 0x249e37c806f0816 0x1c141b884fd0be1 0xb9c549847908f6) (w 0x1bc20586f70c76 0x1bd438087070df2 0x18ec312870486e3 0x1c0437c86f506e2)) (q (w 0x144417a860a86e3 0x17c62f986370866 0x278c305c36314e9 0xffa312c51108f6) (w 0xb6c07f80c306f2 0x11c41a684830076 0x182c1d946fd8dfa 0x208c18a86fd05ba)))))) (q (q (q (q (q (w 0x18fc41e843306a2 0x107434b84050c4a 0x21cc2b1840b0dee 0x115c27e85f10c4e) (w 0x1be403784150832 0xdc438286fb0de6 0x1c0c3838927088a 0x1c1c49387010c76)) (q (w 0x11141b883ad1182 0x1c1c38186f9124e 0x3641bf83fe86e3 0x107434b83710d6a) (w 0x1c1c20586f7080a 0x1bba305c6f900de 0x19dc3118267142a 0x13a40f781090de2))) (q (q (w 0x1c1427e85f10c4e 0xd8c37986fb08ae 0x364200831b07fe 0xdc435a86f7080a) (w 0x106420e86970e06 0x1c1c037840b082a 0xc6c32145f18df2 0x107434b80d90802)) (q (w 0x1bc20586f7080a 0x23042f846238df2 0x1ad430586230dfe 0xdc637c870706e2) (w 0xdc42f8c38314e9 0x102c37b841d0d2e 0x1bc20286f90e0e 0x1a4030898680df)))) (q (q (q (w 0x182e0c284a686e3 0x42311c9e90865 0x51a312c8890b86 0x122c290463b82be) (w 0x19de1b483b68c87 0x218235ac3690765 0x83c14746ef89fa 0xfc444e83ba8df3)) (q (w 0x1bf642782808df7 0x272a37fc0870b31 0x107452347018bce 0x208e06483f28e0f) (w 0x1c22424c4fd1091 0x1c82460c2950522 0xa4414a885b0816 0x24de2058a7e924f))) (q (q (w 0x2bc1c9821b00e1 0x3c40778157032e 0x16e42b082bf0582 0x21f2038c29b0bfa) (w 0x212c1f98363144a 0xe4c2bc40af879a 0x3bc0ab81970656 0xafc160819781e2)) (q (w 0x32405785b10ab6 0xbcc38a86d50e1a 0x86e0c78280815f 0xe4e1608a771181) (w 0x1c422adc1dd0e15 0x15e6202840b0802 0xdba460c41d1369 0x25ac31245d58baa))))) (q (q (q (q (w 0x13f417a84190816 0x145c21784330a06 0x21cc3e6883d0a2a 0xb0c2d885b50b6e) (w 0xaac20e885a8c4b 0x19e4084869912d7 0x21f42ad862504ce 0x196c38987210e3e)) (q (w 0x1c5438684c70092 0x1896385883b075a 0xa5414e828f0e11 0x1c44205885b1323) (w 0x261c1e6806b06fe 0x29455383710ab6 0x131c38c80490cb6 0x1c4c38587211076))) (q (q (w 0x1c7a312c6250e1e 0x27c33c499584ce 0x26de0c18292936b 0x26ee205884114ed) (w 0x1c7c43e83e31369 0x277e2068712936b 0x7424f1c2a50a49 0x1bb44f4c28102de)) (q (w 0x16e44ca82be93d7 0x1c2414d810d0cf2 0x196c385810b0d32 0x28f61b0834c942b) (w 0x17f421783e30e3d 0x1c444ef80e1142a 0x43433c871301c6 0x285632d810b0d32)))) (q (q (q (w 0x75c2ad853d13d5 0xa6c2178a530bfa 0x2bc03884308ab7 0x1c244ef829b0ab6) (w 0x38434c81150e22 0x1c5436a80d501c6 0x285402880c30c4a 0x13d2028c7130e16)) (q (w 0x26cc53b40af8512 0x102c40b87108ab7 0x41c0328713080a 0x26744d9c62500a2) (w 0x29438783d70106 0x41c04b86790e26 0xb74390862500a2 0x1c224cec625069a))) (q (q (w 0x13d421384fb133e 0x2642213c70b00a2 0x1c7a4c8c70b00a2 0x2644291899f89fa) (w 0x17d444084270e3a 0x10cc03280631366 0x1c4c3128051020e 0x41c4da899d06a2)) (q (w 0x146389862500a2 0x1c82213c31b0e21 0x130426d405180a2 0xf8c1338a4a8c4b) (w 0x267626387189323 0x14d24d9c4c50e35 0x98454649b58196 0xafc10e852293bf))))))))) (q (q (q (q (q (q (q (q (w 0x76c297421d854e 0x241453b49eb83b2 0x109c2bc4a15853a 0x3c0e244278816) (w 0x14bc29380450202 0xfd41548265019a 0x220416082c3043a 0x16e42c388071096)) (q (w 0x15e62fe85f30bea 0x26c25f89410791 0xf3443e83e30cf2 0x1bb22c3c71f0e2e) (w 0x1c340b785790306 0x14435b87150daa 0x10bc14e8709124e 0x109c38f858710b6))) (q (q (w 0xc6c3888317061e 0x13f4107871c884f 0xa4414982950a46 0xf122bcc5f51102) (w 0x21438786790fb2 0x1140808083011e 0x60c37689eb0a4e 0x1c5c213821d0af2)) (q (w 0xc5c38a86d50e1a 0x22042fe88070b72 0xd8c06680c30bea 0x2624067870907e2) (w 0x1c442f9884b061e 0x1c2c02886b70636 0x10ba042c71f0e42 0x33429944278b0e)))) (q (q (q (w 0xa5c12f82be8b0f 0x7640ed812284bf 0x25061128292924f 0x130c38c4a598522) (w 0x1c5c0984a5d8e36 0x29be27e84e494c7 0x130c38c85f11465 0x1a641a4831b0e36)) (q (w 0xc24205841d0e22 0x1c8420283070602 0x29fe042842c9467 0xd2231dc1cb0c75) (w 0x11c431d84db093a 0xc1c1a6871908ee 0x1c2224ec3010612 0x126c292820f04f2))) (q (q (w 0x184444084f501fe 0x17cc2fa850d100e 0x1304217812b0bfa 0x1adc25783830e42) (w 0x18ec41d830f09b6 0x20041a488270076 0x127438d8445098a 0x1c5c2388477086e)) (q (w 0xc2416b82d5079a 0x1c6451983070602 0xd24042842e893b 0x28cc1838301079a) (w 0x1c4c24e84c30e36 0xe8c1cd8aa4893b 0xb6c413c8270742 0x111431d84db066e))))) (q (q (q (q (w 0x127438b847108ee 0xd341a484c30e32 0xe044c34a338e36 0x2a0e1f683eb0136) (w 0x209e54182d9104d 0xe4c2e381df0b99 0x30c20c841506aa 0x277c07f842f0866)) (q (w 0x18fc2dc8807107a 0x11e428881cd0c82 0x209c38e844509fa 0x1c34390870b0e26) (w 0x12741e687150daa 0x196c41d86b70076 0x1314376834d0096 0x1c64519871f08f6))) (q (q (w 0x26321c9c71b0986 0x30c14045cd881a 0x13c241dc3ff104f 0xb3a519c3a30736) (w 0x2142134a838816 0x1c4439087130816 0xb641c9834912ce 0x2a3455982da951b)) (q (w 0xe4e24e87170726 0xa42546c29d1409 0x13440e84a918306 0x28ca268c183112a) (w 0x20243844a95887e 0x133421988950bfa 0x225601d871306a2 0xd3c44a8361009d)))) (q (q (q (w 0x102c53f48958d6e 0x1c4c44a83510e42 0x22560288393079a 0xe4c24e8a971051) (w 0x25a43e348298e2e 0x2254388496986d2 0x13f428848299052 0x1114238847b0e3e)) (q (w 0x1c6c26187190e3a 0x278424c8282912b 0x7940e84499819e 0x1264107870894ff) (w 0xe8c44a84f503de 0x12741ac82db0736 0x1c84205853d0e2e 0x17cc42585f70f9a))) (q (q (w 0x1c4c1a884330bfa 0xf34414871b0726 0x1adc18e89508933 0x131437683ef0932) (w 0xe4c414871b06b2 0x38c04b81068933 0x2a9444a87209537 0xf3421985f70f9a)) (q (w 0x126438883510e26 0xd6416d83a30736 0xe4c3dc8829093a 0xcec25543938e2e) (w 0x24840a581d48677 0x10b6205842c8933 0x10ba3dcc0271039 0x66432448298816)))))) (q (q (q (q (q (w 0x149415f889582ae 0x33c14e8a7704fe 0x25ca550c40b043a 0x74c5508aa589ba) (w 0x133426c8709094a 0x1adc38a834b09a2 0x14f42dc808500a2 0x10bc2fa88810bfa)) (q (w 0x216390840b0e16 0x1c2406181830af1 0x21401d881901fe 0x201c38f80510d6e) (w 0x1c84205842f0bfa 0x1ad454a871c810b 0x1c64173870f07d6 0x21cc04286ed098e))) (q (q (w 0x1c84205842f0be6 0xe4c16e849d079a 0x1c4454b83ea810b 0x28fa268c49d010a) (w 0xe4c26882e70886 0x2143888a9705b6 0x1c1a268c717093a 0x1c2427a82a509f6)) (q (w 0x39c03387210d32 0xc6c1be893d01ba 0x1c4454b84d107d6 0x1c4c24e83cd010a) (w 0x13462478520810b 0x109c2bcc4fd106d 0x1a6427a841d0e3a 0x1c2c06e8067053a)))) (q (q (q (w 0x1c241ff871f0e42 0xb6c1d1839b123a 0x1c4c24e8717062a 0xe841f5442794e2) (w 0x1c64173849d084e 0xe4c042871b0986 0x1c2410784f48743 0x201c4eb88190e3a)) (q (w 0x10bc01d85fd0be6 0xe6c18e840b0696 0xfac51587210746 0xf3402886b70e26) (w 0x1c64173870f093a 0xe4c042871b0986 0x1ad21f5c3a10e22 0x13c42f9871d10e6))) (q (q (w 0x74c390846f085a 0xe6c1a882dd09b2 0xd6416d87130746 0x12741e68717068a) (w 0xb9c38784c50dda 0x21438d84c30e32 0x2161d087110726 0xec1c9c089114d)) (q (w 0x21604283ea8743 0x11ca1f5c1e903a5 0xa7437744278282 0x1bb6026834c893b) (w 0xeca41bc3330639 0x74a453c3f7113a 0x5940a54aa18096 0x2abe0a081ce955b))))) (q (q (q (q (w 0xb6a558c0c701fd 0xaac3494abb85c6 0x2afe1ae8348957b 0x11e423d813311f1) (w 0x38c0834ac188e2 0x24141604ac3814a 0x219643282c2920b 0x100c200839d150d)) (q (w 0xd3217fc2ff150f 0x2b164a88837906e 0x1ffe1a687ff0791 0x92a563c37d09f1) (w 0x95c4324ac9828a 0x11e40b2814690cb 0x11fc4744acb88e2 0x2b3e1738478959b))) (q (q (w 0xbfe1a782ff0695 0x13a2568c2e71595 0x7d42744ad3919a 0x2b5625784aa89d3) (w 0x1e4a56bc1f50475 0x2b6622784511526 0xb9c49f87ff130d 0xe6c1de88008fff)) (q (w 0x24fe1738476877b 0x2b6e2d8885f0475 0x41a56ec1dd14ed 0x2b5256fc0e300ca) (w 0xf6c3f34ad582de 0xd4451847e789f6 0x238647085209463 0x13d2570c10d0ccd)))) (q (q (q (w 0xa7c13e4ae380ca 0x13ec4304ae583e2 0xbc01888e895cf 0x129c19b84ac805f) (w 0x23a604883b68063 0x129a574c2ab0d49 0x2bb60c08aeb8976 0x15fa2ccc0910b31)) (q (w 0x1b1c0984aef8a66 0x2386470851295e3 0x1d14579c17d0261 0x2bde3a2813095eb) (w 0x2be6279864b0bf1 0x2bee04b80e1020d 0x27be1b484fd13dd 0x1452512c0bf1449))) (q (q (w 0x1ac20147dd8fba 0x2bfe084869c95fb 0x11ca580c43f08f1 0x8a41464b03887e) (w 0x59c0b081ce960b 0x2c2616e8478960f 0x2c2e0be891f0521 0x1ac2582c2231609)) (q (w 0x1caa586c40b081a 0xf8c3394b0f81c2 0xf8c3414b118d5e 0x103434d4b138efe) (w 0x13f43ee4b158e56 0x2c66205898c962f 0x2c34351841d0f01 0x1bac30e87aa9637))))))) (q (q (q (q (q (q (w 0x2c7622484fd0a02 0x12b23edc7db0ced 0x13ec4c74b1f8306 0x231e58d88c69643) (w 0x2c8e37c806909e9 0x2bc256dcadb0579 0x12aa592c1e703ca 0x5fc5754b278976)) (q (w 0x7fc09884431653 0x62c5834b2b841a 0x192c16d4b2d824a 0x2cc626186ca965f) (w 0x1b02599c0df07fd 0xc043eb4b358816 0x50448343098612 0xf441ec8a9c966f))) (q (q (w 0x212c1d983f107e6 0x104c28f864710e6 0x1a436080f70d26 0x1afc36286bd0706) (w 0x13ec286823106c6 0x1b444f2805f0c36 0x28e4257833d067e 0x1b1c16c831f062e)) (q (w 0xcfe367843f0912 0x1b0c20583d51485 0xd8c1bb86c10da2 0x2cdc23943d18d7e) (w 0x6a41078af1090a 0x290e21f8a39095a 0x11ec2fd88db0a21 0x69c07b8a6d0d26)))) (q (q (q (w 0x7bc0c283b1024a 0x121426d43b18d72 0xec45948b2515e2 0x208435d43b18942) (w 0x194c239859d0266 0x12bc578851f090a 0xf541d884a715d6 0x1adc0f786c30816)) (q (w 0xd04107820d00ce 0xea436086d11486 0x13c43fc84fb0a16 0xb6c322864b07a2) (w 0xb8c35f86cf067e 0xb7421f86c705ce 0xec61ed8634867f 0xf4625c848305b5))) (q (q (w 0x1b1c2418ab505b5 0xcfc30d850b0fae 0x192c2864635887e 0x18d4035864589e6) (w 0x83456548db887e 0x290c46d84f89487 0x59431a8af102fe 0xcfc3eb843f08f2)) (q (w 0x2bc4103864a8c6b 0x5943638aeb07a2 0x129c19f87d708f2 0xd2a0b2c43f0c6a) (w 0xda437d433f8636 0xf541ed868487a3 0x1a3c1eb878c8c6b 0xf8c34048db8c6a))))) (q (q (q (q (w 0xf8c33a4a438ec6 0x236c521876e94db 0x1a341eb878a953b 0x2cde22084f8964b) (w 0x92c59cc0630489 0x2cf60b286cc9677 0x2cfe16a831d0f75 0xa3a5a0c203051d)) (q (w 0xffc4634b4380c6 0x16042e74b45880a 0x2d1e182801a8b9f 0x290a42bc29b10ad) (w 0x5fc59346358c6a 0x279645d89e49487 0x29121b6c2c906d9 0xf5c53c4a45889a))) (q (q (w 0x1626163858894f3 0x2c7230ec4490c39 0x83c5914b1d89fe 0x2b160268ac49647) (w 0x11a038c0c900e1 0x4c2023c52d0a86 0xaac54045438e5e 0x1ad427e8802964f)) (q (w 0x2d2620283fe9007 0x2ab25a5c31b05fd 0x4fc595446d88da 0x251429489509657) (w 0x2d3611282468a53 0x13de27d836309ed 0x2d3e051820d0499 0xd2c16e830f114d)))) (q (q (q (w 0x11ec16e88a896a3 0x15bc2cf826896a7 0x15be27e870684d3 0xa94502459f854a) (w 0x2d5e3cf813096ab 0x225c52fc0a314bd 0x13f43b84b598146 0x5fc0e74b5b8eda)) (q (w 0x130619b84c096bb 0x215650e88550a45 0xd3202dc04b00b5 0x91a50ec1d30ada) (w 0x82c57c4b5f8142 0x2d8e1b484e496c3 0x1e7c3cd84fd0f45 0x113c0984b658262))) (q (q (w 0x2da60fe813096cf 0x2dae35784130efd 0x2bf60738afd051d 0x13c25b6c1830fe1) (w 0x36c1454b6f86fa 0x2dc603082928517 0xf141e583011285 0x2dce1ed86769287)) (q (w 0x91a497c2dd125d 0x5141224b75814e 0x2d261b18b4896ef 0x91c125814316d1) (w 0xfcc590852296f3 0x15e62bc842e9643 0x59636681650d95 0x9741ed808b11f1)))))) (q (q (q (q (q (w 0x2dee0fa823c91f3 0x2df65828b0716cd 0x13d24eec9dd1325 0x2b4c1414a6194c2) (w 0x10041fd80c306c6 0x1fce0ad87f295a7 0x2dfe26384c50f49 0x159a5c0c0c50d45)) (q (w 0x33c5c04b838c56 0x2e1626187309703 0x2e1e099816f039d 0x2e2604880870d01) (w 0x2e2e06480cf0d25 0x1c3a5c6c0c70d35 0x2e265c486790112 0x4c25c7c7850261))) (q (q (w 0x250c1ff4b918f26 0xb025c9c37d1292 0x24411f4b9583ba 0xa4c2518970972f) (w 0x2e660738aa30706 0xafa5cdc36109b5 0x133c2534b9d84ae 0x9fc0148178973f)) (q (w 0x2b8c1234ba184fa 0x18c5714ba3841a 0x77402088b495c7 0x13a61b484e8974b) (w 0x7e428385930c65 0x104c42a4507842e 0x82c27a48558556 0x2ea603589ae974f)))) (q (q (q (w 0xfd24a6c12b1299 0x1cc05a46fd8dfa 0x2eb6490806e9757 0x12da5d7c4c50de9) (w 0x12845cd46178c2e 0x12c0e8834b143a 0x13cc5ad44a186c2 0x198a50ec1ef09f6)) (q (w 0x75c39e81e10942 0x13f42828a8e9763 0xa745b68726951f 0x1cf43b88bb3852a) (w 0x17141a98430976b 0x9843288123107a 0xf841ee8a810a46 0x148442389de976f))) (q (q (w 0x10642e289fb0246 0x198c0ef8a8f176e 0x1b743b287510942 0x75c5da873d0ee2) (w 0x1d8c1f083dd0ed6 0x6645474bb78ede 0x2eda5dcc5230a4a 0x1dac26386f51762)) (q (w 0x11fc13285da9763 0x2ede5da873d0ede 0x2ee45ddc4150b89 0xd4c1aa88810246) (w 0x2184311863904c2 0x198c0ef8a8f0a22 0x1d943a884590942 0x1dc43b1876f0dba))))) (q (q (q (q (w 0x2edc0eb8bb50e7a 0x2ec43b584c70dea 0x80456d870e9763 0x13ec5ad84f303de) (w 0x16d43e684630a26 0x11fc1328131057a 0x1dbc21b8767029e 0x106425a8524976f)) (q (w 0x2a3c08e86030b8a 0x4761f083dd09fa 0x102c252831b0ec1 0x14842918bb9895e) (w 0x16cc440811d177b 0x1b743b287510582 0x1cf43b887630ede 0x2edc21b876b176a))) (q (q (w 0x2ca45d8873d176a 0x10025dbc76b086e 0x102c3b0831b01ba 0x25ac350885b080a) (w 0x2ed43b887630e7a 0x2ec65d8876b176e 0x19125dbc1fb15b5 0x2b6c5db81ef0422)) (q (w 0x22de15388b695b7 0x2ec65d884c70de9 0xaf628b87cf0579 0x1f3e27d899316b5) (w 0x171a5d8c4c31761 0x9125dfc419082a 0x1944074bc195f2 0x2eea4b8cb6112e2)))) (q (q (q (w 0x2ee42904bbb8832 0x221a5dcc4fd140a 0x14dc387814f0402 0x6fc0b88aeb1042) (w 0x13cc0f7827d02de 0x1b743b284fb0a0a 0x2ee43b68bbd053a 0x168c440876f0aee)) (q (w 0x10dc2d885b310be 0x10e42e486050ed6 0x29dc14e87631762 0x13f456d4aeb8e4e) (w 0x1484387887916b6 0x1dbc2578133028a 0x60c2538b9f039e 0x164c3b58769086e))) (q (q (w 0x9d45d884390c0a 0x11ec15e4adb95d6 0x4cc09a8473023a 0x1f3c3878879176e) (w 0x1b743b287510a0a 0x18142c98769086e 0x9d43b18bb10872 0x1dbc56d86f515d6)) (q (w 0x10dc3b78bb9177a 0x16cc44087630ed6 0x1714554851e823b 0x14541ee83e11776) (w 0x1dbc3b187650ea2 0x7bc09a8820857b 0x2d6c3e784f30e1e 0x1dbc13282bd09f6)))))))) (q (q (q (q (q (q (q (w 0x22042d8885f0c06 0x20f42da87cd0b66 0x10dc5d986f50b6e 0xaa429b876b15d6) (w 0x2ec421c86050eca 0x47608e82a70dba 0x1c3c15ec8bf0d01 0xaa429b825504c6)) (q (w 0xb0c12782c1054e 0x4742c9c6dd0eca 0x2ec421c860515d6 0x10e42e48576823b) (w 0xf8424045779762 0x2a3c13088610a26 0x15dc0ed81d913d6 0x16ec30486dd0eca))) (q (q (w 0x16d43e68bb10872 0x15de08e87630ede 0x2ed415389eb0de9 0x1dac36e87650aee) (w 0x4745d884390b76 0x51459c8ac88aef 0x182612788790b93 0xa743b486f5057e)) (q (w 0x27aa547cbb10aee 0x1d943b78a8f13be 0x2ec421c85bb0dba 0x21e2547c577023a) (w 0x2ed40e782bf028a 0x277c4f586f50306 0x15dc54787270ede 0x1dac3b486dd0eca)))) (q (q (q (w 0x75c5d884390b76 0x8345e0411d823a 0x2ec43b48437028a 0x9f450e85208aef) (w 0xa7421b84970916 0x1dbc2d988810b46 0x13ca50ec11d0b62 0x148427d8b5b041e)) (q (w 0x16cc44084370916 0x2874393811d0ede 0x37c4b282da951f 0x4cc3b0831f149e) (w 0xf8441083f10b8a 0x10bc0f783630c06 0x13cc278843b0e1e 0x13f428187cf0a36))) (q (q (w 0x1d943a884fb16b6 0x2ec43b484370ece 0xa3a3e7c2ab0d42 0x1d8406f8b3300d6) (w 0x1f3c28f84050816 0x217c3b184950916 0x20f42d988811096 0x4742d8876f0b6e)) (q (w 0x1a8414a8a1d0e4e 0xafa245ca8f0556 0x27ac37a857710f2 0x13f4282843b0b76) (w 0x2ec436e876516b6 0x2ddc43c443b8ede 0x4722bbc2bf049e 0xa7453b843b0c86))))) (q (q (q (q (w 0x15da21dc48b0e4e 0x125c37a827d03de 0x10ec329853d098a 0x2ec43b48727053a) (w 0x21e221dc48b023a 0xafc340824f117e 0x122c3b7849793ce 0x99c15e448b8876)) (q (w 0x109a15ec24f10f2 0x36c5a04427890a 0x5f421388870c87 0x1da421b87cf8fe2) (w 0xaac3508baf1762 0x47421d848b052a 0x10ee007813c823b 0x14da08ec11d0ee1))) (q (q (w 0x1cf2245c25b04a6 0x37c503411d823a 0x287603089b6940f 0x1d82547c20914f6) (w 0x2aa6202840b0ff2 0x10743b08a070d41 0xa0a56dc4050816 0x20c1264aeb82de)) (q (w 0x93c3e4880e9673 0x82c16082c3052a 0x2ec61c1891c901f 0x21e2547c145151d) (w 0x203e39e82c3101e 0x1a02468c8d10a41 0x1a825dbcac90132 0x102c20e87610be2)))) (q (q (q (w 0x2ef62928bb9880a 0x2f0629184fb1745 0x93c43c814514c9 0xa3c06d86a09787) (w 0x1afa5e2c2950556 0x1bf44ae80cf0216 0xd8c554495d8ec2 0x1db45ad84e50a46)) (q (w 0x1dbc3b88763023a 0x2f1e1b683f09553 0x102c19483dd07c2 0xc6c3b089bb126e) (w 0x1d9425784a5061e 0x16c4425876f0ec6 0x26ee39e877114ee 0x26ec29084fb0c35))) (q (q (w 0x29dc2d98881053a 0x26ee26e873d0ee2 0x1afc0f78b391069 0x5bc01d804d04fa) (w 0x168c14e81cf03a6 0x1cf43b88a770b62 0x27ec0c68b669673 0x140c1f0832904de)) (q (w 0x10bc2188bc10d02 0x1d445dc89910a46 0x12243b787710eca 0x2f0609f873d0ec6) (w 0x914126822d15c5 0x79c0f288870402 0x2aa44dd8bc11672 0x16cc44085b7107a)))))) (q (q (q (q (q (w 0xa7453b85b10c4e 0x100a59cc73d0ee2 0x20643b08bc18706 0x13450a86bf0186) (w 0x74c0b784a30076 0x29dc2d88563039e 0x1afa5e4c73d0ee2 0xe0c44b8761019e)) (q (w 0x28525e5c0c315c6 0x13d44fd8bcb032a 0x13ec28183e10652 0x81c291842f0862) (w 0x79c0f288871772 0x1dbc3b287511792 0x16cc440829d0912 0x1dc453b85b7107a))) (q (q (w 0x52a5e4c73d0ec6 0x2ee44dc4bcd83ce 0x1dc43b18aad09b6 0x12bc59c8bc9179a) (w 0x20f455489bb087e 0x189c2d988810b6e 0x1dc414e8a770b62 0x22045548bbd0e7a)) (q (w 0x29dc2d885b30c4e 0x1cf43b18771053a 0xc6c5e387609373 0x12bc19484ab061e) (w 0x2ed42924b398eca 0x10c41ee83e11672 0x1dbc3b88adb085e 0x220441e81830ec6)))) (q (q (q (w 0x16c42d985b71096 0x13744dc8727101e 0x189c508828c901f 0xb0c54085b1052a) (w 0x47456d8a8f10f2 0x1c9c0c1873d0ec6 0x1db43b78b5b1372 0x284640784430ee2)) (q (w 0xb042578a130b65 0x2d6c5088bb3094e 0x26e43938183101e 0x203e3b7873d0ee2) (w 0x10fc4dcc4c70ed1 0x26ec508c80f0dea 0x203c4dc86f49377 0xb6c107864a9427))) (q (q (w 0x49c0a34a4f949e 0x4cc11d81ef0c8a 0x1d9c4998971149e 0x16c442f870f101e) (w 0x1c9c4b888790586 0x284c39e8a111376 0x189c4408aa8828f 0x29dc407c5b10b66)) (q (w 0x51c3b8873d053a 0x1dc45e28a809377 0x1dbc39e82bd0e7a 0x28463b8876315b6) (w 0x147c30c8329096d 0x20f432385930862 0x18bc31686270b72 0x1d8c39e84890ee2))))) (q (q (q (q (w 0x139c0f78a108b27 0x2b6c42482a90b26 0x1db43b78b5b023a 0x26ec3938771028e) (w 0x1da20a3c7630e7a 0x51c2c9c76b0986 0x13d45e582809377 0x148c29284fb091e)) (q (w 0x1cf414e87631772 0x7bc5264a118ee2 0x1dc43b18a111772 0x16cc2d188810e7a) (w 0x1dac53b8a118b62 0x1c9c3b8873d028e 0xffc0618a149427 0x14843b08363091e))) (q (q (w 0x2204202840b09ca 0x16c42d988490c4e 0x284c53b876d16b6 0x1c9c14e84c50dea) (w 0x1dbc39e8763023a 0x284e3b881470ed6 0x13d41f883830ec1 0x13ec258848d06da)) (q (w 0x148c29283dd07c2 0x1d945dc8bc510b6 0x1d8c39e87710ede 0x212c440820f09ba) (w 0x2f0c16185b10b66 0x284c0a3876b0e7a 0x51c3b58baf1376 0x51c261876a86db)))) (q (q (q (w 0x102c48e87609377 0x1dc45e28849080a 0x7bc3b1873d0ede 0x47427284e706c6) (w 0x1dbc5ad876d1426 0x1824161436d86da 0x1cf41b6862f0b72 0x1dac5d789bb0ed2)) (q (w 0xd544fd4147828e 0x149421885030652 0x20f42d988810a46 0x2ee43b1436d8b6e) (w 0xd7c43c46098ee2 0xdb434082bf049e 0x198c0ef86091322 0x1d943a8876b0942))) (q (q (w 0x1dc414e81d70ede 0x21e2424c73d0ec6 0x284415f8577041a 0xa7442484c30ed2) (w 0x51c39e87710e4e 0x1cf414e880e9093 0x2cac12349bb8ee2 0x115c508c0990496)) (q (w 0x7840ef85370b7e 0x1d9c3b284a10cc6 0x1dac0d9873d0dba 0x93c43c868103ae) (w 0x26ec4ef82bf13ce 0xa740a3876f0ed6 0x1d82509c73d0ee2 0x1014205848f1076))))))) (q (q (q (q (q (q (w 0x1394291852106c6 0x16cc2d186271102 0xa743b1811d0b62 0x2d6c3b687710e7a) (w 0x2edc43c483b8ede 0x20ec15f89e7049e 0x1dbc50984c30ed2 0x212439e8771053a)) (q (w 0xc6c4ae483b8e4e 0x10fc4838609061e 0x131c0db876b0ed2 0x1dc4393829d098a) (w 0x1cf437a81dd0cc6 0x9f2304c1471076 0x91a424c4e7119a 0x21e442481ef0132))) (q (q (w 0x279c34082bf049e 0x13140db876b1376 0x1dc4393829d023a 0x1cf40a3883b0dea) (w 0x1dbc3048b5b0eda 0x20ee2e989ea8c13 0x2b6c33181df06d9 0x1dc43b287510942)) (q (w 0x1d8c39e81d70ede 0x284443c436d8ed6 0xafc2bb8681049e 0x2b6c1b6820f1322) (w 0x1dbc3b887670ed6 0x1d8c39e8609028e 0x17440f0835686db 0xf842e385c10a6e)))) (q (q (q (w 0x141428181990962 0x2a042928431085e 0x16dc41e85b31102 0x1da45e18bb9057e) (w 0x1d943a8836d0986 0x51c3b787710dba 0xdb63b1873d0c12 0x2b2c10782e3165d)) (q (w 0x1da421f89711266 0x1bd426284c70ed6 0x83c5e244a18ece 0x12841b6873d0ee2) (w 0x203c24b436d8c12 0x1cf4304836d0ed6 0x235c38744978ede 0x2f140f7820909ce))) (q (q (w 0x1dbc5ad811d0376 0x1dc415d836d0eda 0x125c5da86f50c12 0x51e39e81470ed6) (w 0x102c20c862706d5 0x2a042d883dd07c2 0x1d4415e82bf0dde 0x1cf4304811d0eca)) (q (w 0x1db43b78b5b0ec6 0x1bd208ec77106da 0x130c26287690f9e 0x47414a82ab0d42) (w 0xdb40a38489088a 0x47639e87710c12 0x51e5838b0504e5 0x185215ec0cb0a4d))))) (q (q (q (q (w 0xc5c255436b8ae2 0xc64255436d8972 0x4cc12044978972 0x149424983f48943) (w 0x220444d8b208927 0x15de01d81d28ae3 0x149a304c1331041 0x19c44b4615811a)) (q (w 0x2417985bc8cc7 0x148c195801f0732 0x3fc07e842f0862 0x20f432380f101de) (w 0x16a42d1855f0a76 0xa94062841d04fe 0x33c2058844803f 0x158c2d88b9c81df))) (q (q (w 0x1034411432b950a 0x206401d81d08d03 0x1c3e0618aea8deb 0x1d9e2d885a31245) (w 0x8ea3e7c3170695 0x148a09ac25b026a 0x16ec21c480f8816 0x10c29948498a5e)) (q (w 0x2e2435f4879808a 0x102c0678570919b 0x257657c824691af 0x235a4ddc29d1501) (w 0x12aa433c0cf10ce 0x9f246bc1a3035a 0x205413f4a119452 0x16c42b185a30f8e)))) (q (q (q (w 0x275240ac0cf0582 0xe4428449d582d2 0x9121c8c5130a2e 0x1ac2509c2250452) (w 0xafa514c6ad09fa 0x96434c4a4d84b2 0x16462c881fa949f 0x2aa63db840b0efd)) (q (w 0x18dc15f851b0a29 0x2b6e26187a88a37 0x2924486c1dd1219 0xac2c44a498816) (w 0x21de43b8b968057 0xa3c14981a50571 0x14b42ac80d295d7 0x1714194852481a7))) (q (q (w 0x1eba296c251124e 0x131c3d44559898a 0x2c1626187ae95f3 0x74a575c8df15d5) (w 0xb241dd4b2183ce 0x74c0374b2b858a 0xec09981b9165f 0x46c2c841b983ae)) (q (w 0x2ce60e7806e8b23 0x1ba5adc1e10585 0x13143654baf898e 0x2ece262806e8d97) (w 0x2ed604889991395 0x1eaa5dbc4c70ef1 0x2c2c0374bb9898e 0x2f0e43988e8977b)))))) (q (q (q (q (w 0x12825e2c1331019 0x128614981cf03de 0x10ba5e3c8c70a45 0xc2c00d4bc987aa) (w 0x25b6063896c8617 0x1f6a5e5c4c50e91 0x265433c4bcd8816 0x24d433e46799206)) (q (w 0x102c0a649359206 0x2e240458674932b 0x22ac0374bcf875a 0x2f4e0de82c297a3) (w 0x153a5eac13f03a5 0x1ad204ac0950a56 0x10344b6454f85ba 0x22ee45d879a92db))) (q (q (w 0x196a5ebc79b0261 0x24325ecc66f04b2 0x7745ec4bdb907e 0x1ea25eec2c1057e) (w 0x102c3324bdf960a 0x102c39f4be18ce2 0x2cd659a86d097c7 0x2f9620d84170b8d)) (q (w 0x16c414081b70581 0x2f9e2b285630b4a 0x2fa61ea82591495 0x1e1a0b2c1650d91) (w 0x50c59d4beb898e 0x6f40e08a1497db 0xa740678be71032 0x1134224851097df)))) (q (q (w 0x1d84048871097e3 0x149c0ad852e97e7 0x148c19489fc82b7 0x218c5cb49fd8a3e) (w 0x210a5fbc2c317eb 0x2efa421c5670376 0x89c0984bf9916e 0x2fee0678708844f)) (q (w 0xaa0bac1750f5d 0x12ec0d8402b8642 0x145a01ac0350302 0x1aba0d8c25907aa) (w 0x9645ab4a4f949e 0xda42754a6394c6 0x102c3bd4bfd83ea 0xbff8f62))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(8,103375185313602399407587400),(12,70124486732194071539032209),(14,109962371203209),(15,2535548817783202240660741470543901),(21,32040223946949318993838107),(23,2028404384167864260245419238465542),(24,129207784546474),(26,71031328720401077758042257),(35,19948973277227347091734534),(40,12215115830),(45,7674638264414590042248),(55,1425454),(56,7159938205905548295122350609023005),(63,37783396497493888617611320),(66,14564114486),(74,212945636025510544207677308934),(87,9003105598140983894171),(105,222849156487367541195838406662),(107,4464634531777360658457),(119,37782510941179011878084630),(125,1544751716363321358),(142,1753174),(145,14905419600110310195234),(154,11437526291494759424041),(158,10847144907794660253702),(163,842274846889296024),(164,8486326530506415726742),(166,4464580493531446706232),(173,2028404385679464301660219319066630),(178,711631420401696798),(182,14905428604010761609222),(186,1053944579064004651),(188,10994736874783114616842),(189,10994736881380184383498),(203,25942769225122153660684405521167855167062856146970),(208,128452353101016640017219596),(216,113643491624268673533354039),(220,3288653839),(241,247603725700719154157431570448),(251,1801471740409708595),(252,1378164161762459699),(253,1378164162030895155),(269,11584825526706122367002),(270,14020966716625669070901),(275,1103507265045233832),(303,1441187618846318617),(308,2028399433919380983149711151349784),(325,846779546229620893),(350,117570471193471488694116358),(359,19109802627395240610011181250073083938),(361,14794739153262386675778),(367,1468229558448218118),(370,127008761372873),(383,1026941125120966798),(385,3394610782210705539086),(388,1094503917571219657),(389,128104380104841),(390,127008090169480),(393,1486246156249423882),(405,2398346975798534291481),(408,560806112327559904653583697038207839625245),(410,1026942225639629000),(413,1058460825156141226),(415,129207314808974),(429,125358554357905),(431,133603012305049),(437,269902968788123804504984715298),(438,15772262570),(439,1522279352254496851),(440,15503909019),(456,931043344219167655751412285492),(457,3247018808625449869326),(463,134705946779861),(464,5276165169681594048537),(469,207262304403512),(472,4464634531228745654297),(478,1026940026482221198),(481,8412683686993852940441),(488,34760011924705551143452694),(501,96218408689806),(527,2028478672963555933725056765018140),(531,127008761045161),(534,12987070831177367224400),(538,12987052816778924785689),(540,194620672491619),(541,10847144907794660253719),(542,1621353595046060072),(544,15705358563),(545,16242229475),(546,16242262243),(566,128106460790951),(576,1621353597059530792),(579,128108541313192),(581,123617129618052973334986786),(584,69293514628534381390676508779802746962),(585,7708172341677700124820318760296474),(587,129207314784426),(588,1035927981598785678),(590,37783396492985339442847800),(592,767579348133044891700750114838),(596,1058470171004756141),(603,1639370194860736556),(606,127557107581101),(607,14430150809),(608,130307833028780),(612,15772385499),(616,14020088509751536091179),(628,111829918476942290041921591),(635,1094498966211305555),(643,4427745561524495106099),(644,13724936101522781667380),(646,16443408564),(653,1020159311048953521966351392824),(659,1751936541212622854),(660,1035945575596810399),(661,1769950939722104838),(662,2329486767356351424437063343924869841002446768916767563810),(663,14315123789751604543522),(664,282280554242613596177798856738),(665,1823994135250550790),(666,1842008533760032774),(667,15089887040847405711394),(668,3449143),(669,3514655),(670,3547451),(671,37782916774058281973399612),(673,837768498281513018),(674,3481873),(675,3547409),(678,3350805),(679,12618469225971206258775),(681,3449113),(682,3514649),(683,3547417),(684,15704457263),(685,37782916774043986845720624),(686,3416349),(687,3514653),(688,3547421),(689,3383583),(693,12214599737),(694,15637995687),(695,37783396492990288788684829),(696,1032515441575152628765896966170),(697,14794739135668052885538),(698,14499591248083033849922),(699,96768768655375),(700,37783396492990289057349692),(702,2150183021712667094620374800023562),(704,3350827),(705,215511393419310),(706,3383599),(707,122407096840658888262115334),(708,32040223946946570214768650),(709,3186995),(710,127008023134391),(712,34456821090472030252384262),(713,128658297241686),(714,1585333595798167632),(716,3209985700644520189966),(718,3547447),(719,37783396492990288788676637),(721,3383611),(722,3416379),(725,13872496542762679066649),(727,16443482301),(732,3547457),(733,3187043),(734,247613398103517356855681695750),(735,224307486441518),(736,14647165200672710262850),(737,3187015),(738,14942313105852063088706),(739,15052993570294320398402),(740,127005942538415),(742,3579078226249758515226),(743,2711851),(745,3187027),(746,1801502529151467603),(747,3318099),(749,4464580488581832212536),(751,1418702609883824188),(752,3514711),(754,2842945),(755,1292583676697788442),(757,3514715),(759,1044962122311065775),(760,133605428519069),(764,16443408569),(765,11585118278274758623261),(767,1418702609883955260),(768,1441187618846343197),(771,3383655),(772,11437733493362508881970),(773,8707921672960638042284),(776,3383659),(777,111832427540413526741770338),(778,117570471175457090184601610),(779,1819514179955556396),(781,16376553698),(782,2454431560583041301546289728946210),(783,126457998663854),(784,1053945129088696474),(785,4464634540575601393744),(786,8634121175972521050284),(787,3383667),(788,3416435),(789,3449203),(794,117657945710681),(797,100067437764751),(798,1896081970556502072),(801,103366643851421),(802,133605830852786),(804,34458075451054643992690728),(805,133605831123122),(810,173179591688272),(817,98418036039830),(827,12618090910408166268950),(828,100065759207481),(832,12765583798204147130397),(858,12618090910408166268998),(869,128653464035358),(873,7859258829188887683222),(886,114362498277535),(887,37783396492985339442855992),(890,86444690144583331139248159),(892,133603280773274),(893,27808651550416138681237526),(894,27808651491857247890653210),(895,2066283061724846432270),(896,27808651550416137405849626),(899,4612208489316382900253),(903,1414224301640867890),(947,11843327642267988451354),(988,3911052058432072966150),(989,13557637262),(990,2629919),(991,176473696845846),(992,126454038577241),(993,11437373169657520209951),(994,157784281153584),(995,1288079525166702614),(996,103366643826839),(997,157784281120816),(998,3449209),(999,129206576586894),(1000,1445722008624889912),(1001,4464634540573453647920),(1002,837722313356206107),(1003,1094503917638443206),(1004,1026940026482163865),(1005,34760196396652087829258262),(1006,4464634536726975152184),(1007,9530122311),(1008,4464634536726706651192),(1009,2892063),(1010,3088695),(1011,13873054991864581070873),(1012,36269877760486248263516184),(1013,3579064711049407315982),(1014,2892091),(1015,1589803657770385434),(1016,12617998506),(1017,16617053857906804222971016431100248073),(1018,4464634531777360625712),(1019,3579064711049407315990),(1020,129207382008018),(1021,100617260548153),(1022,1094495670428688586),(1023,1040456872677785742),(1024,1026940026280788110),(1025,309521584070549424160954171448),(1026,226505905602640),(1027,3547423),(1028,1950108670390165518),(1029,129758144512043),(1030,1058448728514674830),(1031,14020088509750865256508),(1032,1094478076094898346),(1033,10551947485560669921311),(1034,455617246170867498827846647839),(1035,120960977617055),(1036,1288079525166702606),(1037,1040440377856114857),(1038,3911052058432072925190),(1039,968374535870169230),(1040,11437526296992653131814),(1041,12765561280206010277917),(1042,11806479192865622130736),(1043,1414215499172503594),(1044,1585335794821455960),(1045,125358554357959),(1046,1288059732078305294),(1047,2629947),(1048,936857585822449808),(1049,914316493377454108),(1050,2398346971950243561486),(1051,1053962173196845198),(1052,4612172460518827057181),(1053,102460152853917130836795426),(1054,3514721),(1055,2892097),(1056,176478126571600),(1057,10588683330128273858582),(1058,3579082725447916797974),(1059,3121473),(1060,262474119626695491017844785186),(1061,3383643),(1062,190771777732696),(1063,2842939),(1064,2580767),(1065,86322065391674),(1066,37783211917454912755327005),(1067,29319845686888028321480733),(1068,127008023118026),(1069,3579082729848245289008),(1070,87420771762222),(1071,3383607),(1072,4464634531777360658488),(1073,2629943),(1074,2398324453952576495638),(1075,8458542304514273450104985848602655),(1076,2810167),(1077,1292563883072208918),(1078,3449175),(1079,2810143),(1080,1292581477405999126),(1081,3383639),(1082,3088727),(1083,10588822942266880737311),(1084,14942159963120948469775),(1085,1040432131183337622),(1086,117659958714422),(1087,2892119),(1088,3416445),(1089,11548112178695171801122),(1090,96768768688287),(1091,963869287847886934),(1092,14315123807345938333762),(1093,98967590600828),(1094,1292583126337929242),(1095,103366643802285),(1096,16309330098),(1097,120411020517526),(1098,282283275875256750932985536561),(1099,96217939001494),(1100,1094504467595583658),(1101,3416411),(1102,2842967),(1103,1094503917571162290),(1104,118211460276366),(1105,12765664863547799822362),(1106,127006881996969),(1107,27506309415048039130251290),(1108,1044962120432017583),(1109,1040432130981970062),(1110,85766269542459),(1111,8929061886975671803965),(1112,36574286124867380446683161),(1113,1053928081825734717),(1114,2398328957551734079502),(1115,123617277192009961460531234),(1116,981870487116439579),(1117,15369650290),(1118,102816686727318),(1119,102816686727321),(1120,4612122915974116999197),(1121,15704260655),(1122,15704899680),(1123,14631010397),(1124,129206173802669),(1125,1441187618644942865),(1126,7896026205551489368087),(1127,3039553),(1128,4612208495362153349176),(1129,37783211917445566571151389),(1130,3039543),(1131,129206173704365),(1132,36574286124867379909812249),(1133,10201276503),(1134,15772377181),(1135,102816753819802),(1136,37783396497499936803749944),(1137,226503757889592),(1138,2398346977999235465242),(1139,16616688732438838669006218255830958086),(1140,12617969311018801094687),(1141,1693481561117065272),(1142,13872496542212319518776),(1143,3121467),(1144,86869271273502),(1145,128649974456375),(1146,828762947891413043),(1147,13651153631026661179442),(1148,4464580488031405129753),(1149,126458200146062),(1150,128655344148651),(1151,1053944579131490446),(1152,121510196510876),(1153,83567246254135),(1154,2398346977998698528794),(1155,1058470170803519662),(1156,15302557905),(1157,14020088509751603503133),(1158,11806461178466844139537),(1159,127008022642771),(1160,96216797241383),(1161,1058448728581857422),(1162,981872140209569820),(1163,711635265403674654),(1164,13651108582383788974135),(1165,120410953302203),(1166,120960977617083),(1167,103915594293390),(1168,96218677321870),(1169,11585073225236054728730),(1170,13490503822),(1171,122105197422654854925770786),(1172,1693488158186602552),(1173,87421577265242),(1174,1693481561116835896),(1175,1040455769877454919),(1176,1396207697464320022),(1177,15772434637),(1178,10201014327),(1179,37782510941183410327478320),(1180,118761685852310),(1181,134702590918808),(1182,1094495120404332698),(1183,127558852731046),(1184,851283146058317978),(1185,8412710711340798935190),(1186,114362766712991),(1187,14430060745),(1188,120410617782426),(1189,133603213525146),(1190,12416557208),(1191,13872496542762007986201),(1192,111063963394207),(1193,1035928531555958934),(1194,32040297801471359153422342),(1195,1094477526070509718),(1196,1094477526070542490),(1197,1950091627960090650),(1198,1094498966547349654),(1199,29319845686884729182568474),(1200,1094495120471548054),(1201,1288077325875011598),(1202,1094498968963555482),(1203,129207314809030),(1204,34759975017706603835285526),(1205,4612122915974116933661),(1206,3579078226246335963158),(1207,1288077324264357913),(1208,133605830910135),(1209,133056142303399),(1210,101167352160406),(1211,3394610777814538117142),(1212,1099011915513651410),(1213,1292566082363932698),(1214,1441220604597829661),(1215,986391685037965471),(1216,3579064714900986707990),(1217,1288061931101593622),(1218,3579060201952221806617),(1219,127008023134358),(1220,12765709902292852490266),(1221,1058473470949195949),(1222,3579082731499056414746),(1223,134156727500883),(1224,4464548965583463874585),(1225,1099011914909311159),(1226,37783396443450693089165368),(1227,1396214294534086678),(1228,1292563883072307222),(1229,2066283061724846440470),(1230,126456051449903),(1231,819723859510845494),(1232,3247018815222519611406),(1233,3247018808627060531226),(1234,127008761110697),(1235,209463475404888),(1236,4612208495364301095000),(1237,4612208495364301086808),(1238,133605160050871),(1239,118761685926067),(1240,134156726722611),(1241,128655074705455),(1242,123615100291544634567647238),(1243,1058448728716075162),(1244,126458199195695),(1245,4612208486566060318776),(1246,127000640020519),(1247,13557612625),(1248,157239759593498),(1249,133603012305055),(1250,1589839395187032124),(1251,100615380738099),(1252,127008090284242),(1253,1288077325875011610),(1254,2515308503280075497729613917339700),(1255,824256049930616982),(1256,1589819052812550166),(1257,116010826260658),(1258,1040455771153162409),(1259,124829265238709666251997271),(1260,3579082731499056414794),(1261,226513421869144),(1262,73450582312183786861117594),(1263,1441220608355999797),(1264,12765561280205473407007),(1265,14020088505352482938909),(1266,133605831114962),(1267,1441218405574606873),(1268,94907170881870340119027738),(1269,117269494144196338226946082),(1270,9039755842973612908600),(1271,37783396492986990186684445),(1272,157784281153592),(1273,37783396492986988710199325),(1274,12618009843415447429145),(1275,13318999627365622546498),(1276,4464503924087350042638),(1277,269902968788159846498022473772),(1278,63140865388218089759925032312006836290),(1279,1765468785135386664),(1280,259998239548003133278107533346),(1281,13651113095330674655303),(1282,14020088512500852293692),(1283,1058466873409495197),(1284,118761685926043),(1285,7626953570371634206016490371997718),(1286,534850550051423518200377278608),(1287,4021867630863151349766),(1288,52174511276858908223245567086349860904),(1289,103916131229862),(1290,4611978784841981575194),(1291,120410079993883),(1292,1288114711418036255),(1293,118761685434451),(1294,1058448728716075159),(1295,3039579),(1296,176478126538832),(1297,113652309244507546731610184),(1298,968389381022015641),(1299,1666456664415027250),(1300,1089956879851757596),(1301,14564376781),(1302,118761685827735),(1303,14497276105),(1304,9530122315),(1305,133605831155925),(1306,114856513089485460734705724),(1307,8966176092744169717970),(1308,1094504467595583690),(1309,846853145309220565352855535686),(1310,13288743054),(1311,129207784661197),(1312,113652309244507546731610189),(1313,129206173687981),(1314,297140974714950986839901093940),(1315,4612208489316651565116),(1316,2535600811265774694448609651712017),(1317,3579082729848245289016),(1318,1441218405574606903),(1319,819740898450939932),(1320,3579082729849721864214),(1321,29319845722916825340444701),(1322,16443408573),(1323,1585335794821431325),(1324,102816485294234),(1325,7748434238013682426006),(1326,128658296979510),(1327,101167351980187),(1328,9003105611335123484846),(1329,6715425585332478287929),(1330,1094477526137757862),(1331,1585335794821365789),(1332,175934276116540),(1333,1026942225773822109),(1334,5829855740962542395422),(1335,13651153631026661310546),(1336,14765744330),(1337,1441220604597854264),(1338,120960977617053),(1339,1441220604597854256),(1340,3579060207452397232153),(1341,102816619479190),(1342,1558357077607989274),(1343,96218878656654),(1344,4612208486566060326968),(1345,20771520173717849972199756823441981474),(1346,1288059732078313497),(1347,8412701700842472407194),(1348,1094478076094898330),(1349,1396214294534086694),(1350,114852565094406981989965883),(1351,1058472918575931567),(1352,1058449279075868826),(1353,127558852821207),(1354,1094503917571219669),(1355,129207314882773),(1356,14765744333),(1357,120407194804366),(1358,14362542169),(1359,8412701696994047139994),(1360,96768768655505),(1361,133605361270971),(1362,124807925784691),(1363,15503917271),(1364,119854821285981),(1365,517249969341432039186687935647780430217282),(1366,128108541165735),(1367,1040428282691272873),(1368,1288079523287638030),(1369,129206576586950),(1370,15772262598),(1371,133605160050838),(1372,8634116677871190278348),(1373,1040456872476901575),(1374,5829873757557927419934),(1375,13557637318),(1376,571996609764109550677930729494),(1377,120410952949902),(1378,1053962172861112479),(1379,1094498968963571890),(1380,1040432681274695830),(1381,1040455772025569454),(1382,20106703344301109676547727708534161414),(1383,127008761372838),(1384,1040455773166420142),(1385,544759813427198308464242081834),(1386,129206173147179),(1387,11437499272096421175334),(1388,15369691238),(1389,15436021867),(1390,11806479192865622056977),(1391,120410684514446),(1392,87421442850832),(1393,16376553623),(1394,11585118260682304167978),(1395,9039449580055466311736),(1396,702630267789516861),(1397,842274847090507930),(1398,129207784399021),(1399,1346612574749278214),(1400,810742502202261534),(1401,8412557569709665771688),(1402,6899893027719043416128),(1403,98967590600768),(1404,15436021807),(1405,102815008759950),(1406,120410080772283),(1407,87421442588700),(1408,1094503917571063974),(1409,1094503917638443174),(1410,15704457319),(1411,101716571013289),(1412,127008760971335),(1413,842269349196808334),(1414,85768417288283),(1415,87421577068602),(1416,702645111263797276),(1417,981868288160776281),(1418,837755298839748666),(1419,37783396492990289057349688),(1420,4612122917624928157722),(1421,119857237205085),(1422,569488992394374353920775962668),(1423,1058470170803527855),(1424,96218610188430),(1425,134156727582907),(1426,1089954680358510679),(1427,4612208486566060294173),(1428,129207784300717),(1429,188022327369750),(1430,1053944579802652841),(1431,96768164479022),(1432,128653464494110),(1433,990912328639144093),(1434,981871586695684126),(1435,1094503367748239538),(1436,96768433111086),(1437,12349530278),(1438,1058472916629209118),(1439,128657491828878),(1440,103366643851418),(1441,103366643630231),(1442,115459191160925),(1443,109412682432649),(1444,120406858768467),(1445,1058471271455735950),(1446,851281496925184150),(1447,133602945056927),(1448,515043205641529215043431448602),(1449,1040432130981437511),(1450,114852565094406981989916701),(1451,98967590600824),(1452,101167352111263),(1453,1441187618644893713),(1454,1058442681200779430),(1455,968375087236792473),(1456,1094498966815842487),(1457,13651113095330339184727),(1458,1089970077414260853),(1459,124806650757288),(1460,8412557571359201657000),(1461,981870489063325789),(1462,129205234262191),(1463,1099011914909573335),(1464,102816283967639),(1465,103367622207080622914215958),(1466,118209849516210),(1467,1040432681274720431),(1468,69823878640316744065187990),(1469,11437499272096421175318),(1470,8375664084311025746090),(1471,15705358383),(1472,981870484633411611),(1473,3039519),(1474,126456320319546),(1475,96768767647783),(1476,963870386016215063),(1477,711654509138894875),(1478,6862891406993494630427),(1479,98967590600800),(1480,1035926881885814886),(1481,8966144560948835467414),(1482,1441187618913378321),(1483,11437373169657520111647),(1484,8966176086144348250290),(1485,129757942775953),(1486,1441187618913443865),(1487,129207784317098),(1488,777516413555760094553181634604),(1489,134156727550135),(1490,2398328957001978265617),(1491,1099011913835569335),(1492,14497276083),(1493,5679758058523620585373368039186440),(1494,93469830922286),(1495,1425511),(1496,133605428519099),(1497,1425515),(1498,3209985700644520189978),(1499,126458467663919),(1500,15436054575),(1501,122408351372412926619615298),(1502,842268248410013742),(1503,123315045737123898500644930),(1504,133605361270938),(1505,15237406969485557424159),(1506,1058448728514478119),(1507,14020507366508322521148),(1508,1585333595798208599),(1509,15703998511),(1510,37783175050993312446734358),(1511,6715326495140123959319),(1512,1040432130646196270),(1513,1441187618644942863),(1514,824255500577480846),(1515,1089970077414260850),(1516,819734301381173264),(1517,13023946287331674546193),(1518,11806735941475494232111),(1519,15705358456),(1520,981863890114289680),(1521,981853444753825856),(1522,123314123386407213708361757),(1523,10588723865274370351130),(1524,36573585126071831024336951),(1525,15435825199),(1526,127005942538409),(1527,4612095881731566329887),(1528,206716307021912),(1529,8043744286519219970071),(1530,11843201539279130247199),(1531,26296534905579585715617823),(1532,20771215915288153484462613428554760226),(1533,6863008500583537827867),(1534,111829881506892948957519927),(1535,1053962166686457949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b2600c0d10a65 0xd942de426d9106 0x220e206869c86cb 0xc46066831107ed) (w 0x3fa601c1a30261 0x20643684c05818a 0x131c3644c078e72 0x302e3bb81309813)) (q (w 0x1eda606c3e30e6d 0x19ea607c69107c6 0x10743574c0d981a 0xc6c4834c118f6e) (w 0x305643787c69827 0x1b8c3ab8a830f4d 0x1e02541c7790f56 0x33c3c04c07980e))) (q (q (w 0xb641f64c178e72 0x1edc00f86ae9833 0x1cdc3ae86e90f3a 0x307617383c89837) (w 0x1ca258acb150e51 0x2644ba4c1f818e 0x306e0f78c1a92eb 0x1a22610c2a50af1)) (q (w 0x1f1c3514c23898e 0x131c5414c259306 0x190e1598642984f 0x1f225e7c233179d) (w 0x7f44ee47c980c6 0x2e661078b9893bb 0x2d3201ac1eb0069 0x112c4fd41eb8452)))) (q (q (q (w 0x29861078a6093f7 0x239a1b5c44b06d5 0xad401a411b8236 0x239e0d48130806b) (w 0x17b22e6c0c90b99 0x18a4248495b92b6 0x2cac3a844919136 0x1c9c1ea872a969b)) (q (w 0x27be4f786a48e4f 0x1eaa0fbc00103ed 0x1e9a614c7b10986 0x28a2615c7ad0986) (w 0x30b62928521083a 0x30be292840514e1 0x1dc63c783d50ee1 0x1aaa5c2cb850e65))) (q (q (w 0x1dea618c6a90986 0x1caa619c7790986 0x19aa0a6c737029a 0x7241a54c358082) (w 0x26c44114c378956 0x208e2d1884b04fe 0x286a4d8c0c504fd 0x2dfc0374a1b879a)) (q (w 0x1ea426387049873 0x2d562098b548e0b 0x221c5ab83d5171d 0x30f620287f89877) (w 0x1c9c39b4c3f86c6 0x310e206877e9883 0x2dd2622c13311fd 0x8345ba4c478412))))) (q (q (q (q (w 0x159c22e863c9893 0x312e05388928c7b 0x191622089dd0c89 0x526105814912ad) (w 0x8244eec0a712a5 0x2c6c4568a4a989b 0x2d64083824f01aa 0x13d2525c0a9009a)) (q (w 0x269c4074c4f874e 0x1ac1264c518816 0x3156104828e98a7 0x10041b1840514a1) (w 0x2844494a518806 0xf541f1811d0cfa 0xf1408e40a1879a 0x1622449c3cd07aa))) (q (q (w 0xe361fa83f3071a 0x60c62bc2090525 0x212c4ed834c98b3 0xc3c45383f705ba) (w 0x220c39f48a791f6 0x276e05188969107 0x26124f4c53d13d1 0x2b3231ec96f0c7a)) (q (w 0xfd428b8009004e 0x212c3e688190f8e 0x17dc14c8297100e 0x10bc4c885fd0be6) (w 0x119a4c2c267019e 0xb7414183f709c6 0xd2c1a6816f061e 0x75c0dc835103a2)))) (q (q (q (w 0x181c41e82c30866 0x18fc2dc853d1096 0xec28b86410c6e 0x14042ab8baa89c7) (w 0xd5c21987e10bfa 0x152c29a803d002e 0xb4c2e385d10a82 0x11fc23e85c10aea)) (q (w 0x20643e3800909c6 0x101c2048267019e 0x28bc16d4017930a 0x31521abc4bf0fb2) (w 0x2f413944e3852a 0x934036813f0456 0x8341c08c49135a 0x130c3a440bd814e))) (q (q (w 0x150626386f68457 0x1db2115c22b0e8d 0xf5454145c187aa 0x313426384c50ed2) (w 0x11843d245d180de 0x189c24886b509ca 0x10bc2f985f510e6 0x30ac20584fd06d2)) (q (w 0x164a37bc5931852 0x316437bc6f707aa 0x102c58b4a2f8ba2 0x2b366148c2b1507) (w 0x27f2271c4e3057d 0x124421887950eb2 0x30a4615840b09fa 0x16cc2db8881107a)))))) (q (q (q (q (q (w 0xf141b1822b09c6 0x2b341e683dd07c2 0x28bc623824f014e 0x1912248c5d118b2) (w 0x138e10582930306 0x13ec1ea8c511771 0x31340378ae3023a 0xa3c14a84e30292)) (q (w 0x1de2248c4910416 0x174624885418a82 0x12442e88c591865 0x17461328b5a8923) (w 0x284408c848f0af9 0x277c5f882650332 0x22043e682bf0a4a 0x24dc14e85b90a7a))) (q (q (w 0x8ac2fe85f50bee 0xf54614840b085e 0x131c39846458466 0x6dc0ed8a10945f) (w 0xa7453b82bf03b2 0x1e443a385b90a7a 0x102c21784c70bfa 0x2d6e1ea8c26962f)) (q (w 0x309e27e829d18a1 0x1cc43d38c5b8f56 0x317603784c70e8e 0x3174053861f1125) (w 0x12440378b5b023a 0x1eaa5adcc390912 0x8cc2638731162e 0x47426e83d500de)))) (q (q (q (w 0x8344ee8b5b0922 0x309c61449dd96b6 0x1ad422e8510962f 0x17cc2fb88730f9a) (w 0x1ce427e840b085e 0x2d6e1ea87310e6a 0x33c31388f109c9 0x309e217898d0be6)) (q (w 0xfdc219830f137d 0x15942b1889b0be6 0x33c453803b1032 0xb742308c27166a) (w 0xec453446186d2 0x102c59a8c07019e 0x21cc40385f3085e 0x276c23086b50bc6))) (q (q (w 0xda44ee8b5b07aa 0x1d1a4dfc491023a 0x2d6c1ea89bf18b6 0x1ee24dfc491023a) (w 0x20644f08525064a 0x212c44087c7011e 0x17cc2fa86cd100e 0xa7421789db0bfa)) (q (w 0x1d2c37387b50816 0x12241ea8b5b137e 0x12444ee811d0dee 0x116412786128f73) (w 0x1f34309c5110a2a 0x26fe2f985f70c4e 0x309e20584fd085e 0x316e39887350e72))))) (q (q (q (q (w 0x25258bcb170455 0x26143e38009004e 0x1bac3af8c0713c2 0x26fc27e88f10e9e) (w 0x29c1d6823313b6 0x17cc42585fd100e 0x10bc2fb87cd17e2 0x1d1c54687aa812b)) (q (w 0x10bc2fa8881012a 0x1f3a04ac0a718b6 0x1a4425f83571212 0x1e8460380170076) (w 0x5e3af86eb0f46 0x99c14c8b1d0a2d 0xd5c270869104fe 0x1e8c187831707ee))) (q (q (w 0x99428b4a8d8ebe 0x14062808b1d0a6e 0x140414c81df0581 0x12c33883550b8e) (w 0x1bac3d08a8d0696 0x10cc30983510ebe 0x18a43e685b10be6 0x159c2b185a51136)) (q (w 0x2cd406780170aca 0x102c3d5874f13b6 0x254203840d0812 0x2560538c5b162e) (w 0x1a34280c93306ad 0x1ed414e840b1322 0x2543a5879b1856 0x1244053844318b6)))) (q (q (q (w 0x136a04ac7b913ba 0x1ccc2a181e50976 0x303441584c304de 0x26ea2a1c72f0e62) (w 0x8ac309c40b09fa 0x12a457b49bb9852 0x1d1433e826f06ae 0x9bc594888a86af)) (q (w 0xf8c1ab8613181e 0x93c22189bb049e 0x7944408a3486af 0x9bc15f8bd70b66) (w 0x1a34415840b053a 0xd5c3a5879b0f6a 0x29c1e683c907c6 0x4fc2b68543049e))) (q (q (w 0xdd40358c5316ea 0x2541e688930792 0x277424887b9014e 0x2b8c3f3867a812b) (w 0x263c1d943578132 0x53428a845d09f6 0x1f341ab8247049e 0x10bc2f985f710e6)) (q (w 0x83405e840b023a 0x53639187310e72 0xec1abc30f11f5 0x201c425881913c2) (w 0x276c2fe85f30d76 0x12a63a7840b085e 0x34462884f71319 0x30a43228bff053a))))))) (q (q (q (q (q (q (w 0x2e8a068c4dd0882 0x17f427d85b914d2 0x102c14e842f18a2 0x13d403c85f889ef) (w 0xd8c04c835f00da 0x8344c2898d0d22 0x13dc3af86eb0f42 0x99c31e4079819e)) (q (w 0x184e44688188a87 0x229c255803b061e 0x222c1b184bb02fe 0x1d4137827100da) (w 0x150c348809906be 0x1b440678079118e 0x130c06884f713b6 0x834254811d0366))) (q (q (w 0x277404a8491029a 0x1e427b87aa80f3 0x277404a814d0952 0x2f408e83d50922) (w 0x73a03cc9dd012a 0xda04ac1e7027e 0x4fc07b8aa11266 0x7fc09882b703ce)) (q (w 0x304087801a81a3 0x4fc1c282d70736 0x1d4068824300da 0x2645238405118e) (w 0x1bbc12782670d06 0x1cfc3c084fd053a 0xf543be87290eee 0x1bc6198b29023a)))) (q (q (q (w 0x110c2488079176e 0x91c02e80d08037 0x291c351824f080a 0x1ddc4df8a570dde) (w 0xa743be84fd014e 0x34639f87290f02 0x2ca406885011625 0x110c00d85411866)) (q (w 0x124403c87790eee 0x99c1af86828037 0x11741d940d1849e 0x1f3427a851706c6) (w 0x16c42da84fb10e6 0x83406882bf10c2 0x4741ea8781053a 0x34639487790e7e))) (q (q (w 0x6c06880bd0a81 0x1bc200dc49100f2 0x1d1c1158c59098e 0x1943fd86ee80f3) (w 0x1e41ff8c2b0412 0x1e600d8c55052a 0x101452384fd1855 0x30a462a829500f2)) (q (w 0x101430f83fe80f3 0x1e9a068c4fd148e 0x1bc068814d898e 0x1bc62a82951772) (w 0x1e600d807918b2 0x34661585791851 0xf3400d8c4b0b25 0x26e215bc07907aa))))) (q (q (q (q (w 0x1e40378c4d07aa 0x1d1a03cc2b718b2 0xe1603782b7898e 0x15e2248c4431825) (w 0x124461c44a9853a 0x472248c01b00f2 0x14061e683d51896 0x100425784051351)) (q (w 0x8ac2a0c31b094a 0x1d2c050874f09fa 0x1ac4e940a18886 0x101412783ff0a87) (w 0x2e1414e80d10dde 0x1502068cc291856 0x269c617454189fa 0x129420084af080a))) (q (q (w 0x150439a829d0636 0x150605080d10886 0x12b40e6806518a5 0x1e8c18d82ff0806) (w 0x28422180d10a82 0x140400d80790922 0xc1406040798036 0xc6c5e040a18602)) (q (w 0x13d41d385f881a3 0x1102248c20d1386 0x100c10684f90636 0x6c03c83830036) (w 0x1e648483488037 0x2b3437b824f16e9 0x150600d80671866 0x187e03080691125)))) (q (q (q (w 0x1a722a0c01b0a82 0x1c1a31ec74f083a 0x8ac61884fd115a 0x3746158c29170a) (w 0x6c2a0850101ce 0xf2c1a381d08a83 0x1840348b9f095a 0x2c62322cc4d0306)) (q (w 0xb3c3b446f786d2 0x1b8c3ab87790f4e 0x30b43c047b9898e 0xc3c257829507ea) (w 0x60c25684a70fe2 0x212c44087b900de 0x2c6c21785f30bea 0x110c24480c301b6))) (q (q (w 0x158c01d8ab08f73 0x75c198818303a2 0x131c4f986bf00de 0x1d443b286a101c2) (w 0x1cf43b4876d0dba 0xf541f0876101b6 0x150432287b90ee2 0x15e2198c01b0886)) (q (w 0x39c198464587aa 0x22544f143318036 0x24dc4ef897d0bf6 0x1d2c3cc87b50d5a) (w 0xda42dc853d1102 0x10bc4c685fd0bea 0x1bdc3a746dd9636 0x63c32446f78e96)))))) (q (q (q (q (q (w 0xafc13f828104ca 0x14142fe85b90a7a 0x31442178579089a 0x1d8649b829d0816) (w 0xecc01d88090bc5 0x1b441b48461114e 0x1bdc3b087ab0f6a 0x30c5ad86dd01aa)) (q (w 0x1fec4304461823a 0x1e0439484fd053a 0x118436ec73f0efa 0xcc403080670466) (w 0x309c3a744618036 0x316a37bc7470e96 0x2c723b0c2330ec2 0x145428b84090532))) (q (q (w 0x1f342d8898513ce 0x9bc2b385630d22 0x4fc0758131002e 0x93407486d1049e) (w 0x1bc5948a4b048e 0x1d7c3da8739098e 0x1e843d587a30dd6 0x110c06186f70ec2)) (q (w 0x18423080670a82 0x18436e801b0662 0x187c198801b00ce 0x18f461040178036) (w 0x1c8c3a5874f0d3a 0x1186155870681d3 0x1a6c4568c3d148d 0x86c324446188c2)))) (q (q (q (w 0x17f4132801f0a7a 0x1d6c37386cd0e6a 0xaac52b896b1182 0x1134514850509fa) (w 0x1fbc217401f88c2 0x1fe4256840502de 0x7c39c88ad0636 0x1a407180dd01d2)) (q (w 0x5c28084430186 0x6c11985410662 0x7e59886c8802f 0x13e2050c0a105d1) (w 0x6c074c06700d2 0x254a10dc441002e 0xcc600d806700c2 0x74426d83430955))) (q (q (w 0x121c0f284bb02fe 0x17e409f82d716ce 0x91c12684f5045a 0x19c030806901d2) (w 0x5c10d801b0662 0x6e1a884da802f 0x276c10dc0170e09 0x169414e886685af)) (q (w 0x23ec1b48a7c8663 0x29c5c944618ede 0x150662c8b048a03 0x17ac40c803b08c1) (w 0x1fa2230c0cf0a76 0x26340cc815707ae 0x29dc10e8525057e 0x1b3c067829d0816))))) (q (q (q (q (w 0x11842db86510f6e 0x1dbc1b485410e6e 0xb5c36787a90466 0x1dfc3d9821b0e9a) (w 0x271c13f4461802e 0x187e2db85a9057e 0x20f41f98a1b085d 0xa74205861f0bd6)) (q (w 0x150439b80cf0f6e 0x1b3c3d48461014e 0x1dfc10d874d05ae 0x93c1af4461802e) (w 0x13dc2d98a9d057e 0x1cdc3db829d0662 0x1dfc23084e3017a 0x5c3a682d70d9e))) (q (q (w 0x2a1c4b340bd8436 0x59c579421b8636 0x247216bc1d303aa 0x30c491433186fe) (w 0x138e5e788cc88c3 0x2ada27bc083130d 0xe0c40b4541814a 0xaac27e8a808dbb)) (q (w 0x1c1627d8a808def 0x1c2a383c2cb12a9 0x33c1f94761926a 0x1ee612e8ac08f47) (w 0x28423f3c5eb0c3d 0x4dc11f47e98a7a 0x169443347ef84b6 0x278240bc5650ff7)))) (q (q (q (w 0x7bc13e482b909a 0x1a1e0848686909b 0xe42433c86b01f9 0x98429743918c66) (w 0xa6c4f889828c67 0x225633c82c290d7 0x1b42411c0c91045 0x81457948a7957a)) (q (w 0x24d61ce8c4e919b 0x233614888cd051d 0x2a224aac20f0c41 0x36c37c498581b6) (w 0xafc14a87f0931f 0x26a60438864934f 0x21921c8c5370721 0x23bc2fd49b983ae))) (q (q (w 0x23bc50249bb96aa 0x29c12648ef84fe 0x93c0f788e4937f 0x23960a28ac9049a) (w 0x1b324e1c1d100dd 0x138c35b49c792c6 0x32437e44e39712 0x277604d8ab693a7)) (q (w 0x73a437c86f0775 0x1f1c5c649e7955a 0xc5442c49f181fa 0x292e205877c946b) (w 0x29a640c87bd14e5 0x16f2145c2090515 0xe5c2de4a7d8716 0x16002815a8b7b)))))))) (q (q (q (q (q (q (q (w 0x620adc37f130d 0x660a1848504e2 0x2302510ca211195 0x33c3be4a8d849e) (w 0x2ab612c871c9543 0x1eb2558c26f17ad 0xc044b34ab7898a 0x54445b4301860e)) (q (w 0x259e20583f0860f 0xd3a55ec6770e7d 0x5c3a64837906e 0xa2e15a828a959b) (w 0x2dcc27e8875129d 0x2bce205874090eb 0x2c5e2ee889b07e1 0x11e258ec3db0e99))) (q (q (w 0x9bc1234b31828a 0x7d40628bb496ab 0x2dce0f3806e96b7 0x29fa1d0c2dd0741) (w 0x272a5c4c13102fe 0x22c3854b8d90a2 0x6541404bb78cfa 0x19e43b04bc1833a)) (q (w 0x2f3e2f7806e8ec3 0x184a610c1df0a6d 0x130c3c44613819e 0x27c43944c278f0e) (w 0x60c4d349f1984a 0x30b60bf8130984b 0x5e2496c25d1259 0xc8c189c3130b9e)))) (q (q (q (w 0x1e8c1fb8191005a 0x14f42f5828304fe 0x33c275862f0c5a 0xc8e5bb806e8323) (w 0x232c2e7cc2500dd 0x30f618d84029873 0x2aea627c14b039d 0xd6c1a5834d062a)) (q (w 0x316e10a85309577 0x280262ec40d07e9 0x7bc3044a0182b2 0x75c23d87d28c13) (w 0x281e5358a068fa7 0xd3231dc63b0699 0x12341fa4c5f8092 0x21f42b74c618a4a))) (q (q (w 0xacc098456f8e26 0x2b541404c63856a 0x171a4f1c2a513c6 0x26da56ac3cf07a6) (w 0x130c38d4c6580c6 0x31760648c5c98cf 0xafc0ef81e10c65 0xd5444446338582)) (q (w 0xf6c1c94c6986a6 0x1efe3df82be98d7 0x1bf2636c0831305 0xda458b46fd853a) (w 0x9643914b178d6a 0x271c38e4c6f8e6e 0x1bc4db8788938f 0x9f2638c4c70986))))) (q (q (q (q (w 0x13462d2888109a2 0x2dea639c1e7155d 0x29ca63ac3b910d2 0xdba63bcb7b10c6) (w 0xe261dc83bb0712 0x1ab43be8319153d 0x31e655b806e8633 0x48a63dc7ff0ed9)) (q (w 0x2d2c3be4c7d852e 0x20c0488c7a98ff 0xb8c55f4c7b8f36 0x1eee18d87ba9903) (w 0x320e12b80871169 0x2032642c04d138d 0x321e0c181d102be 0x302a644c2570dfd))) (q (q (w 0x1ba645c27104de 0x7f41234c8d8306 0x21bc4b14c8f84de 0x24042014c918122) (w 0x79409849018802 0x7f404a81cf1927 0xb04423880e83fb 0x2af655e873c908f)) (q (w 0xccc19d4c958e96 0x325e59a86c28677 0x129a574cae90e81 0x13ec3ee4c998306) (w 0x327607e86ce9937 0x1b425aac20116a9 0x327e39c86b1180a 0x4c2650c3d514ad)))) (q (q (q (w 0xee2651c16111be 0x329e1eb8ca58116 0xd32654c14314f5 0x203a199c34f0666) (w 0x9fc3d1c7a309c2 0x15942d2889b1102 0x32ae2058819019e 0x304415f85710b65)) (q (w 0xad414a80c30efe 0x2d9c4478c591732 0x9bc13881490882 0xd7c04c824f16c2) (w 0x2e663db874d0416 0x13ec6088b270d5d 0x10fc3108a6101b6 0x2641278b6110f6))) (q (q (w 0x1edc3a6820b06be 0x2a741ea8b99195b 0x32be1e689ad023a 0x8b413987dd1959) (w 0x2e9c0a1824f09f6 0x1a412682471636 0x82c03080e701b6 0x93c573867c9963)) (q (w 0x21ec532809915c6 0x2a2414a820b028a 0x25c621f897095cf 0x2b9e1058ae70c42) (w 0xb9c1c080a70795 0x2b9c656868e9967 0x1a3a573ccaf1962 0x2b9e57380171732)))))) (q (q (q (q (q (w 0x1a44638705174d 0x26dc15a829501ce 0x584098824f111e 0x91c0a48c8f0882) (w 0x82c448895d049a 0x1a143c787410132 0x10fc462416195ce 0x58404c887b12ba)) (q (w 0x5861058ae70d0a 0x50c4a6822d171d 0x9341238149174e 0x526105806100d2) (w 0x5244aa897117d5 0x27b43e4414980de 0x32cc43d8a9d15c6 0x1e3413380ab0416))) (q (q (w 0x223e0308c708e0b 0x91c2208183028d 0x1c143c3888f12ba 0x1d04055820b0292) (w 0x328c126414782c2 0x13ec0a4cae31746 0x2a240d2829510c2 0xf8c1338cb112b2)) (q (w 0x522382c20b1122 0x2a244ac81a50416 0x31445d8877e8293 0x524447c4fb0b5e) (w 0x22446588a89052a 0x2e524acc7b70416 0x1c144ac495d8b72 0x2ec4628873e8e0b)))) (q (q (q (w 0x52414a84fb0b5e 0x1c143a78cb11512 0x82c4488cb3153a 0x1c160a381610156) (w 0x522447c295111d 0x91a0a4cba700d2 0x26143e486af151a 0x2a72447c20b111e)) (q (w 0x52444783cd135a 0x5c3db820b1122 0x2ac0a38705159a 0xd8c648414782c2) (w 0x5863e481068293 0x2f0a105c45311cd 0x9bc4ba470586c6 0x660f68018911f))) (q (q (w 0x280208cc1190af9 0xb2453e41ed8892 0xd9616483648893 0x14b21c6c44d0719) (w 0x1f1407f452d8576 0x1ba2bec04103ba 0xf543ee47c5910a 0x245e48b86b691cf)) (q (w 0x2f224acc1d903d9 0x1aec36182bf107e 0x25d60dc8b9692e3 0x1a922bbc1d70aed) (w 0x2e0460f49858192 0x1004429869a93db 0x214e1f78405083a 0x28060ed821d0ae5))))) (q (q (q (q (w 0x205e14e88171031 0x29f634180870e21 0x1edc34885ab0e41 0x99c39b4a898f1e) (w 0xf8c3ee4a8d8cf6 0xe0410784f895cf 0x57e0af89ce972b 0x1b3a109c2130b21)) (q (w 0x31bc38449cf922e 0x2e8e1d1850c9733 0x74a5e1c25914e5 0xaac39c4beb8296) (w 0x324a60fc8ad0d36 0xa742ad4c6f83ce 0x102c264873e8ab7 0xc842c44c71880a))) (q (q (w 0x323e0ce836a8b13 0x2b32649c0991591 0x2eba656c7611966 0x12b2657c317163e) (w 0x1d02105c4a50416 0x29444b4cb1959a 0xc7265bc06f196b 0xf543a6431d87de)) (q (w 0xd3c16e83b91973 0x10c42f98873063a 0x20c037804d0816 0x311411f431d8e7a) (w 0x4543b084211666 0xd8c051870b1536 0x17cc2ce8873076e 0x1cfc65c84330bfa)))) (q (q (q (w 0xd6465b873d063a 0x225c041890906c2 0x1bc02683510e8a 0x10841ff431d8912) (w 0x21fc52b442181b2 0x2b0c39e83d7194e 0x1d3c18e86ed05ba 0x1a7218ec04d0366)) (q (w 0x1d24071831d0842 0xc761bc87410cfa 0xb6c11582e31249 0x276c385831d1292) (w 0x1d140718a9b187a 0x13456f431d809a 0x213c141431d863a 0x10861b481f507ee))) (q (q (w 0x2ff41878437120d 0x1bc26287490842 0x7d414185a70c56 0x289c56544218e46) (w 0x241e4c382e706c6 0x40c35d809f0ec1 0x20c1208b7b0386 0x18ac210873d120e)) (q (w 0x169c3a3853b0a72 0x1cfc14184c70b52 0x1bc39181f50466 0x1d341ea82ce8843) (w 0x131439f86d90e82 0x241e39d806f098e 0x1ed2492c1ef10f5 0xa04141829d03ea))))))) (q (q (q (q (q (q (w 0x1cac1678728944f 0x2b0e36b87250e6a 0x2b7e38c80910d91 0x9f4014818f0231) (w 0x99c3674c4584fe 0xbcc0cb4cb78cea 0x6260c48810832f 0x2cda20fc32d083d)) (q (w 0x204610683811966 0x1a6a4ddc1f51375 0x2e0439480c71716 0x179e2f380fc966f) (w 0x2e063a68b9d0d1d 0x19d25c5cbfb0e21 0x1a725cec6cf07b6 0x65c2174bfb84ce))) (q (q (w 0x17cc16082bf0862 0x15942b1855d0b62 0x2fec3394cbb8536 0x834030887a8ce7) (w 0x32f621f80e897f7 0x32fe1b983e70789 0xdcc3258a33135d 0x8a40d78b8e935f)) (q (w 0x1c4c5da86c29467 0xc6c26784aa971f 0x2a5c18082da9983 0xec5e287228603) (w 0x20b43e3823f178b 0x1d3a661c8070b3a 0x330c2fe8cc59052 0x21c3b0874d07c6)))) (q (q (q (w 0x34a661c67d0e16 0x8fc5bd800b0046 0x201c2ce882d01fa 0x13f452b85150c82) (w 0xf8c36c873b0e9e 0x2dec5e240d3810e 0x201c2ce882d047e 0x17f40694bc5810e)) (q (w 0x1c2c3a68cc3178a 0x1d3a069c67d0ec2 0x2f1632085ab09fa 0x10c661c2f70b79) (w 0x2cc058823f0016 0x201c2ab859d105a 0x10cc2178327178a 0xf8c36c873b0e86))) (q (q (w 0x70c11f4bc5810e 0x17f4403859d105a 0x21c069806f178a 0x1d84385874d0cfa) (w 0x1d143ff8acc81a7 0xf9c18b8078978b 0x331e60e82e70fb2 0x40423382370a2d)) (q (w 0x17dc40386070f9a 0x10bc23d85fd0be6 0x30dc4a284db0d76 0x24cc21b84c700de) (w 0x1c2c16e803b18e2 0x2b3403c834b0e9e 0x12e418b83590e9a 0x1d1c1e687d907ce))))) (q (q (q (q (w 0x1ba11bc745198e 0x177c14044678392 0x1cf44c389528973 0x220c1f9870b06d2) (w 0x354070873f0842 0x18442580c301c6 0x1d3a210c06900ce 0x1cf22efc69d054a)) (q (w 0x102c1f98369178a 0x3ac06e82b10e7e 0x8540fa870b0bbe 0x6141418281031a) (w 0x212c2d180c304ea 0x8560b7874100c2 0x261c62687d901a5 0x207439e831f078a))) (q (q (w 0x220c1f983f506d2 0x1c8c07380db0e7e 0x21e402185ad042a 0x1aec07f803b008a) (w 0x1cec3a2806f0842 0x212c2b180c30db2 0x1d2c034806102de 0x2b32021c7410912)) (q (w 0xa0c0fa870b10f6 0x30c02181830e46 0x19c030816f0b46 0x30f2021c7410e96) (w 0x26da10ac38301c6 0x37461e42b1841e 0x1d322d6c3830843 0x158c2f987411792)))) (q (q (q (w 0x1c8c3fc8405180a 0x1a74068838301ce 0x85435d803b0b5a 0x1cf41be8c3c81a3) (w 0xa94523421581a2 0x1fe420287410e9e 0x13d44b084fb079a 0x39c03380610e46)) (q (w 0xdf410a80dd0d3a 0x2eba068c0d10e7a 0x12c08942158562 0x29404d84c700de) (w 0x33143a045ad8e8e 0x17cc1e28607879a 0xe0401d81030ac6 0x1c8c068873f019e))) (q (q (w 0x13d41d483ec903b 0x21c385820d00da 0xb841e2867d103a 0xea61c085ad0796) (w 0xf141d482370e81 0xe1211bc3810b5a 0x85411b86bb009a 0x17cc30342158e8e)) (q (w 0x13435d80ff0ac6 0x1a403080c3078a 0x34439f803b042a 0xc2a10ac747175e) (w 0x2d2c39f416b82d6 0x3f43e3803b0186 0x8de048874512c6 0xb6a185c4fd09d1)))))) (q (q (q (q (q (w 0x12aa184ca950612 0xc6c1cf8c3d015e 0x257a057c22b06ee 0x30c202816f03de) (w 0x30f43fc84ab09ea 0x1c8c115831b073e 0xddc3a08351015e 0x17f429e827c815f)) (q (w 0x28e41a087d686ef 0x192c03181068683 0x278425180c30d76 0x1bc42581d11312) (w 0xf5421684c70be6 0x1aea1c2c30f0816 0xf2c04180a501de 0xe1439e83730e82))) (q (q (w 0x29402743858e82 0xea61ba834f0796 0x13ec2ce8a8b09e9 0x4cc21a88d90bfa) (w 0x102c0e9867d195a 0x1cfc385806f097e 0x2bc65882b706e6 0xd4417383450886)) (q (w 0x1d343a084cd09b2 0x2be3a289090e9e 0x73423b82150885 0x134c057834f0752) (w 0x12ac1b087451212 0xada1d4c4cd094a 0xd0626684d30682 0x1d041f7840b120d)))) (q (q (q (w 0xf540218804885b 0x2a1c25583a90e7a 0x1d343a083510636 0x10e266874506ba) (w 0x8ac64382370e45 0x258c01d81d30296 0x17f44038acd0e16 0x8de3a683d50866)) (q (w 0xc3c2c184b30935 0x14bc238834f086e 0x96c16e85270a56 0x260401e803f04a6) (w 0x1c2c0488963172e 0x744099814502de 0x1b6439d874303a6 0x167440381b30e9e))) (q (q (w 0x10cc2f986110bfa 0x22a221ac45707aa 0xec4b1870b068a 0x10cc2fe8807086a) (w 0x1aec11b835107aa 0x1d0426984d906a2 0x325211bc65f0e9a 0x20c1748529070a)) (q (w 0x1d041ea83ad020e 0x1c8c18e873f0e8e 0xd5c4c443859226 0x1cfc11583850186) (w 0x1d14484835d063a 0x212c43983ad0e9e 0x1d341ea84330be6 0x13426c874106a2))))) (q (q (q (q (w 0x2544251883686af 0x225a1c2c04d08de 0x1ad4041874b01d2 0xe1423882dd1302) (w 0x134442873f03a6 0x10cc2f98873063a 0x8dc1ab835107aa 0x1d343a084d309b2)) (q (w 0xde45358a74846f 0x8de1b0823686af 0xf2c1e083a315c5 0x24241b989af015e) (w 0x172465840af8e8a 0x16ac3f0870b049e 0xf8c21985f70f9a 0x1d2a1c2c7410e9a))) (q (q (w 0x19f41c284fd015e 0x1d3c3a68351097e 0x8dc39e87451212 0x10c216873e815f) (w 0x13143a483410e96 0x10e057806f0e9e 0x1d1c1d483430ffd 0x1d1426284c70e92)) (q (w 0x29411bc0af00de 0x10c418d8be28683 0x158c3a485f30752 0x8dc0418101098a) (w 0xd4402080430e7a 0x2bc037874f0e82 0xd0435d40af8cbe 0xd84021873d015e)))) (q (q (q (w 0x2be06783f68087 0xd06187823786d2 0xe1639f83690c25 0xea63d582ab0d51) (w 0x1dd43cc8b630ec9 0xeca216c44d088e 0x16e461c443587aa 0x2f2427e85fd1856)) (q (w 0x16543c344d991ce 0x2da2274c7690f52 0x1144125824d02d2 0x29cc3de87c68a53) (w 0x16b602086708a57 0x131c3648bef0ef1 0x1d962dc8adc8c0f 0x315a06bc63501ad))) (q (q (w 0x32a4221476981ce 0x1940308c3c900b 0xce419e84da903b 0x220e026806e867b) (w 0x236620284011635 0x11ca483c89700dd 0x257e0e9895389aa 0x3a41c1896513c9)) (q (w 0x93c2a18a4e92cb 0x1abc47386a493cb 0x13cc27d83810d42 0x231c34e89e500d6) (w 0x307c6284a3992ca 0x1a84352869d07aa 0x81c358850d135e 0x13c427c84fb041e))))))))) (q (q (q (q (q (q (q (q (w 0x1abc4b286a31472 0x58c00b814a840f 0x1436262869689e3 0x1674161897512c5) (w 0x19044b2c5b9100e 0x101453888c692eb 0x19cc1af8a4e935f 0x47251cc6af049e)) (q (w 0xf341ea8b1113ba 0x13ec47349dd8d5e 0x29c5718b450d42 0x83443d8bfb00ca) (w 0x1a9435780171472 0x10fc355850d0d3a 0x1a9410386af002e 0x231c5d88c1e8a1b))) (q (q (w 0x13ec3ee8861080a 0x1abc4ee806909ea 0x1a742868a4f0d4a 0x126e24d86aa9473) (w 0xa3418784a302de 0x147414a861107f6 0x218431b8405118e 0x10dc35785150fba)) (q (w 0x293c35886a5040e 0x13d427d869d0a1a 0x25942f188e887f7 0x1a8c463898c8a3b) (w 0x14743504a758d4a 0x29d4072837d0d26 0x1a742868a4f0d32 0x1a9228ec3630186)))) (q (q (q (w 0x128c24d4a7593ba 0x10bc28c88d9061e 0x16c42db8611107a 0x5bc14a82bf10c2) (w 0x10dc3578293051e 0x293c35886a5040e 0x231a24dc69d0a1a 0x16dc41e842f0706)) (q (w 0x29d424d869b14e6 0x143452786b10d4a 0x1f7224dca390d3a 0x13d45a284fb13ba) (w 0x1a943578a390936 0x126e34e850d149e 0x16e415f820f183d 0x293c5a2842f0bfa))) (q (q (w 0x13bc449869d0a1a 0x1abc35282070936 0x18c103c49b00ce 0x21cc2dc851a8937) (w 0x14741fd44ef8bc6 0x1a7414a8c1f051e 0xedc35043fb8936 0x1ac446384ef06fa)) (q (w 0x13d41b182070106 0x1abc1fd886109f6 0x126c34e850d149e 0xafc2db883d085e) (w 0x143452786a507f6 0x81e35289dd0d3a 0x2a0414a828f183d 0x28a4463869d13ca))))) (q (q (q (q (w 0xdfc03486af0d62 0x26c4498ba9040e 0x1abc1ea8b11023a 0x189c47b43fb879a) (w 0x31dc2d883af0937 0x1a6452789648a1b 0xfee1fd86a48a33 0x3841048aeb048d)) (q (w 0x5c352451b8146 0x276c033887b0a3b 0x1bba308c0a30d5e 0xfec35786b1183e) (w 0x216a350c2070d5a 0x27940ee8b45183e 0x19cc08686590d4a 0x19661fd86af0d42))) (q (q (w 0x1a5c32c824f14bd 0x1a8434e851b0c22 0x23da28dc69d0a36 0x189c1ff81ef06c6) (w 0x1014463897f01ca 0x1f7414a8c1f0c6e 0x1ac451486ef0a2a 0x1abc10386ad0d4a)) (q (w 0x1a7428d8a4f07f6 0x1464198811c8a37 0x75c61881d3028a 0x231c2dc82c3184a) (w 0x1f7460f8641080a 0x1ac451486ef0a2a 0x1abc10386ad0d4a 0x146c349869d07f6)))) (q (q (q (w 0x264564851c8a33 0x14641278673149e 0x15e228cc69d0d5e 0x1abc3588c1f168a) (w 0x1a941fd82070d5a 0x279404c824700ce 0x293c3578673049e 0x19cc52788bf0d3a)) (q (w 0x1a74357851d849e 0xd4419f86aa8c23 0x1f743f084c5118e 0x1a5c30886a51452) (w 0xfec35782070a32 0x2c344198afc8a33 0x1f742628295118e 0x1a943588a290dde))) (q (q (w 0x1abc10386ad0d42 0xd1c46c461187f6 0x73406187dd08f2 0x3fc35284451862) (w 0x16e44038c25134e 0x1bbc28a8c1f0c82 0x81c35686b11452 0x146c34983fb0d5e)) (q (w 0x184434b85190076 0x1a74357851d0d3a 0x93c3e88a72840f 0x146602487fe87f7) (w 0x18ea28dc83f14e5 0xb9c5498acf09ae 0xe04052898689af 0x184604181068a3b)))))) (q (q (q (q (q (w 0x20da31dc3e31329 0x196656782e7039a 0x20c16088630481 0x19ce0ea88970266) (w 0x130c38f88ab0f51 0x75c3d7804d0ce6 0x1b3c3a688850d9e 0x9ec061817502de)) (q (w 0x1ea20bac73704f2 0x9e626181cf028a 0x40407e803f0579 0x2a1412e899884f7) (w 0x28ec3b64673810e 0x21642e982d105e2 0x1e9c29781ed0636 0x7640ed821f0f5a))) (q (q (w 0x131426385150a2e 0x21cc3e682c3057e 0x17f42f985f70b72 0xfbc38187990dce) (w 0x87e1f1874b04ce 0x10bc20284c9156d 0xf8c3818361043e 0x1ed210fc7b30d1a)) (q (w 0x2a9c3b642d18816 0x1a861e68b250d2f 0x7b417e85031755 0x18ec28a854b12fa) (w 0x1ecc10e8a0104ce 0x1e6437381d90f6a 0x16e422b877d0e06 0x17d444085fd0aae)))) (q (q (q (w 0x1d2c21785f70f9a 0x1f4613387b28a07 0x17f42dc85030586 0x1df4168874b085e) (w 0x1eca0a6c703029a 0x87c346814d07c6 0x87e3e8874a829b 0x145c1ca89f70879)) (q (w 0x20f421787b30a2a 0x232c2da85b70f9a 0xd4c1aa86a1043e 0x1d2c34687990eb6) (w 0x131c3d3814d0cda 0xf8c510421f8e06 0x140e3d982d184ce 0x1d2c3468703043e))) (q (q (w 0x142210fc14d0cda 0x153431880731182 0xe5c28a85c70b8a 0x1a8421780b50f66) (w 0x1e643ad835306aa 0x154c3e680150242 0x232c2db883d0b6a 0x98c33684c70f4e)) (q (w 0x1c0c346814d043e 0x53433685030e96 0x1e2c346874b0e06 0x2d660e876c802b) (w 0x201c45f8c050e69 0x328446085fd049e 0x1e2c1ea874b002a 0x1df453584c8829b))))) (q (q (q (q (w 0x1ab401a873517de 0x12ec5cd8483029a 0x1c7400c888f17ae 0x20c663876d0122) (w 0x6f400a874b0f36 0x1ed426387a70f66 0x1c0c26287ad03ae 0x20a41c5836e8033)) (q (w 0x5361ea83b71792 0x53210fc09b198d 0x16c42f989df1076 0x1ed42b3856310da) (w 0x6f400c81010f66 0x1d2c3c587990dce 0x131c3d3821f0eda 0x5438184c50f5a))) (q (q (w 0x13243be40198f36 0xf545e48829080a 0xd45bc414d8f16 0x93c12c87350e3a) (w 0x17f42dc82c314ee 0xf544b586ad029a 0x87c3b6874b0f16 0x1ecc3da879b002a)) (q (w 0x98e0e18bf6806b 0x26438e8259116a 0x643d980350106 0x1eb43d3821f0eda) (w 0x1c0c3cd84c5098e 0x15f200cc0150e96 0x2a1c35680c30556 0x1ed418d835d140e)))) (q (q (q (w 0x19b43a587030f36 0x30c2be40358032 0xd743da8a87053a 0x1e6c01a87350636) (w 0x1c0c00c866d0e96 0x13c19f403598f2 0x31e400c80f9006a 0x3e4027834a806b)) (q (w 0x31544e3421f8032 0x2b0c42d8807052a 0x20a420589370bfa 0x1040ee80f90f16) (w 0x131c3be8c790912 0x1d2c00c866d006a 0x331c3b6438b8e06 0x20d442d808307aa))) (q (q (w 0x77400a878b0f36 0x131c3d38c790082 0x1c0c3a580190cda 0x1db41ea838a872f) (w 0xe2e3da87b30f16 0xc5c1c587d9154d 0x31e400a879b043e 0x36c38184c70f4e)) (q (w 0x1cd41cb82ab0d5a 0x1e2c3da840b17de 0x1d2c01a87b30efa 0x334002421f8e06) (w 0x3fc02c821d0552 0x220446582c10202 0x17d42dc88070a8e 0x77420584310bfa))))))) (q (q (q (q (q (q (w 0x87c1a887b50082 0x6433680350efa 0x1c0c3cc875b0dce 0x1ab2002c74b0f16) (w 0x43433640198212 0x1b340868014806b 0xaac00c421f800a 0x1b3400a874b0033)) (q (w 0x42400a438b800a 0x19b21cbc0050d9a 0x10c410f85fd12ba 0x1c0c1cb86ad083a) (w 0x1ed41a8874b0f16 0x1d2c00a87b50032 0x1a5a00cc0050d9a 0xf343d387b3029a))) (q (q (w 0x1e2c3be8829098e 0xb0455b85b7107a 0xe5e381874b0716 0xdfc3b6814d0f65) (w 0x2adc19f8105187a 0x77416085b7107a 0x1d2c381821f0cda 0xe2c00c80050d9a)) (q (w 0xe5c0ee80348033 0x543a587030032 0x163da80050d9a 0x1ed200ac3eb0229) (w 0x18c5b840199496 0x230404d85c0806b 0x1c744c882590d1a 0x1ed43568b450f66)))) (q (q (q (w 0x1446f82b316ee 0xa54032806100c6 0x140be8bd70e96 0x111461584271686) (w 0xd60308005006a 0x1401a80631439 0x97411f40358f16 0x5361bf8c3c820b)) (q (w 0x404366421f8eda 0x2f5a1c5c083012e 0x60c0be8445084e 0x7945eb4397800a) (w 0x12ee0028445084e 0x140e0eb82c10e95 0x5e425b85810c31 0x84019848f096f))) (q (q (w 0x142607885250326 0x1e2a2a3c04b0221 0x153635687b5083a 0x31fa2c0c3d51181) (w 0x17063cd80c30192 0x64c01080330625 0x226c078828107ea 0x3292010c55d0b4a)) (q (w 0x2bbc0bc403387b6 0x64e1408bc102f3 0xec02680ff0d99 0x31ec07e4313800a) (w 0x2ab43d945c78626 0x18660028c2b028a 0x1e6c30c80dd1695 0x664246836a8c63))))) (q (q (q (q (w 0x87421885250642 0xafc0ab89890816 0x1ab41a88a668d43 0x1df430c8631067e) (w 0xc4c15f81d30d42 0x17ac41e85b10c8e 0xa042d485a30a76 0x1d2c50a829d03ae)) (q (w 0x186600286e70f16 0x1ed2318c08b0ed9 0x9c455846198c32 0x1ab463187348d43) (w 0x1c0e3cd80c7019e 0xa3c6158203072d 0x1e9e0028b6d0522 0x140c183971855))) (q (q (w 0x2abc1128bd6872f 0x1eb60028183136e 0x1a3438e86a11591 0x1404180890122) (w 0x1f4612c8bf68d43 0x1eca419c6190e69 0x88c43d483b87aa 0x236614e87b4907f)) (q (w 0x744442803b138d 0x29cc39a495d800a 0x5a4bec005184a 0x93c12c871d0b92) (w 0x2656002874b12fa 0x1c724ccc25912f9 0xd41278255117a 0x269e0a28a7a917b)))) (q (q (q (w 0xd324edc145002d 0x3212236c1d308da 0x12b24eec0050076 0xb024a8c95112e6) (w 0x17b42dc874b115e 0xc3c18d877d18ba 0x1402681d512a2 0x25ce075827503ae)) (q (w 0x20ec2a6c54d10b5 0x135c3a5876d115e 0x1114615804d1156 0x75c00280eb12e6) (w 0x18c443248af84ea 0x4cc38e84d70e96 0x30ac02681d51156 0x18c60eb8005088a))) (q (q (w 0x1ed453b85e51311 0xc3c18d877d0e96 0x1402681d512a2 0x424346863103ae) (w 0x18640b788af0d5a 0xd40708896915f 0x24dc3da4951800a 0x23f4318868c92e7)) (q (w 0x30c0028897012e 0x18c64a88735115e 0x30f43be89730e95 0x1cd445780c303ae) (w 0x1db4592863112a2 0x225c0328097014a 0x1cd445780c3000a 0x154219463192a2)))))) (q (q (q (q (q (w 0x166c2aa883d0166 0x95c3b6823f164a 0x28c38e80a510ca 0x74c099868d0106) (w 0x1560028631009a 0x1cd40b780c30c31 0x22be00288850306 0x42c33680550e95)) (q (w 0x18c400288af112e 0x1ab42e0861880ab 0x5bc0c1873500aa 0x18c4002804d110a) (w 0x16c453987b480ab 0x1d2c12b823f10be 0x1cd430c80c30c22 0x30ac0a2871d12a2))) (q (q (w 0x5bc0e9813300aa 0x18c40028885009a 0x5bc30c40558d1a 0x1cd43188005110a) (w 0x225a2e0c0c312a2 0x1402a85c1012e 0x2e405b830c80ab 0x6940d380f714d6)) (q (w 0x1ab43be818b00ea 0x1cd430c80c5019e 0x154366879b006a 0x136a04bc16f1856) (w 0x1df4535848306ba 0x6a40d380cf01ee 0x1cd40c58619034a 0x1e9a05bc16f0f36)))) (q (q (q (w 0x1e6c03a80b718c6 0x111421380550d9a 0x1db205bc0051856 0x1df432c80c70e02) (w 0x111402a86cd000a 0x274465040b99856 0x56c3b680911076 0xd8c20e87b30172)) (q (w 0x21ec03687b50e3a 0x1b341cb820300ee 0x14615809700aa 0x186203bc0b70d5a) (w 0x1ab403b8735018a 0x5bc02a86cd016e 0x41f785d480ef 0x23a4006803d106e))) (q (q (w 0x21cc38e810113ba 0x17f42f98b31100e 0x10cc1c3866d05ba 0xd44484836114f2) (w 0x143cd875b0dce 0x1b340448c2b088a 0x25942f1409780aa 0x1d2c3b0871d194e)) (q (w 0x74c1a6814505ba 0x1a3402a86cd000a 0x24b438e40b79856 0xb743e68b3108ea) (w 0x73408083930ace 0x25c3d980b70076 0x1543668b250112 0x14615868d088a))))) (q (q (q (q (w 0x1c7404187b8812f 0x2cc41e687b302b6 0x1db41738aa70cb2 0x111403b868d012e) (w 0x1d2a03bc0051856 0x159c29c823f04ae 0x1543668087105a 0x1f340d8874a812f)) (q (w 0x56c00c842e816f 0x1db4553809b079a 0x159c2b185f3016e 0x11ec00281450e3a) (w 0x1c0c3f887348033 0x1db40ad877d1032 0x6418989c70716 0x1ecc21380550d9a))) (q (q (w 0x1c7404b868d088a 0x5140e8803b0266 0x666158005039e 0x25741ea809110e1) (w 0x2a4c238876d05ba 0x1c7402a86cd0032 0x143d981cf028a 0x1dc00cc4451856)) (q (w 0x1cd40678c7e80ef 0x272c4e3803b1226 0x15436680050f36 0x1a5c04bc71d00ee) (w 0x6bc23584da816f 0x1eb40e780310676 0x1dc0028b6d0306 0x31406783188063)))) (q (q (q (w 0x1f641f480310e6a 0x1e6c07f882d0d1a 0x1c7403b80550d9a 0xc605b80970eda) (w 0x1e6c5a58aa10b8d 0xc401d89130e6a 0x1dc02a86cd000a 0x26543d940318e3a)) (q (w 0x16c403b80978f6a 0x402018c0310ac6 0x16c42b1821f0d42 0x1ed4067897d0efa) (w 0x1d2c02a86cd0c32 0x74c01d85c9049e 0x60c39a817f02de 0x1dc0188145039e))) (q (q (w 0x5c3d94031800a 0x277410f40b78062 0x16c453485630efa 0x154366899904b2) (w 0xec39a871d0f6a 0x33c30c40b98f66 0x7445a5816f0efa 0x15436680050f36)) (q (w 0x2e43a541a580ee 0x2dc03b8735034a 0x1db420584d88173 0x1ecc1e5877d04b2) (w 0x1d2c1a3831b0cda 0x26dc58f804b00d6 0x1c7405c80351226 0x1dc00287b5016e)))))))) (q (q (q (q (q (q (w 0x25a018c0310886 0xc4c03bc5630b62 0x2de61580310186 0x744489816f1065) (w 0x30c61580b7000a 0x1dc2e340b78062 0x184033887b0e3a 0x2dc01880c3000a)) (q (w 0x20a203bc0550d9a 0x39c3be87b51076 0x640b786190e6a 0x158c2f983710eda) (w 0x19c43d871d0b8e 0xc4061800500c2 0x1dc02a86cd016e 0x66c17d87f28033))) (q (q (w 0x164218838f065e 0x15a42a287eb00ae 0xc607f85630be6 0x29dc5fc88bd0e69) (w 0x1e643ad86e70f6a 0x140c0eb874b0586 0x140f4866d06aa 0x9943d940578032)) (q (w 0x75c3a582c300b3 0x143c28f40778032 0x1ed43cc875b1556 0x15c2178077191e) (w 0xb0c018835506a6 0x22042d885f30a06 0x1b9c07f85650ac6 0x15436687990eb6)))) (q (q (q (w 0x19b43a5848903ae 0x79c5eb821103d2 0xc600c800503ca 0x115c06084f104d5) (w 0x1f42d08615101a 0x15cc29787350b7e 0xaa414e88b70d5a 0x1e643ad86e70556)) (q (w 0x15436680050366 0x20c12782110912 0xacc3f840578d1a 0x7a402a811080ef) (w 0x1da03ec019000a 0x141a03bc0050306 0x148411a838f0a1e 0x1cd40c9827f0a4a))) (q (q (w 0x1b9c02b807d00ee 0x1d2c24481b30eb6 0xfc0f281e717ae 0x22042d183cd007a) (w 0x158c07e80ad0b66 0x7a433680970b62 0xc401d8019000a 0x1643da80550d9a)) (q (w 0x5e430c40578e96 0x140d9875b0dce 0x15403b811080b3 0x115c119849880ef) (w 0x14d42c785bf03f2 0x5bc14c827f0002 0x1dc39a861900b2 0x12240d9875b0dce))))) (q (q (q (q (w 0x7940f38bd70422 0xc401e803f0076 0x16c42d181e90cda 0x143a580570586) (w 0x154366801903ae 0xd4419f877c80af 0x25a02cc4331052 0x1ed402c85fd0b72)) (q (w 0xc6018803b00ae 0x33c3be831b11ad 0x140d58a910e6a 0x30c00c80550d9a) (w 0x72466040578062 0x1e6c067877d1696 0xc402a86cd0186 0x2a4202cc019000a))) (q (q (w 0x16439a81831282 0x6400281e717ae 0xc602b80310186 0x75c14a82b30a99) (w 0xc43a58c2b0976 0x20ec5a080578032 0x237c56484d70eda 0x30ac25d8445000a)) (q (w 0x16601a80310032 0x30ac1e6883b0169 0x72c56740778062 0x7243f8407d8ffe) (w 0x1401a807700ae 0x1f7c21940578032 0x158c43685f30772 0x30c02c40978ace)))) (q (q (q (w 0x1a8402b809701fa 0xd403b807d0eda 0x15436680050f36 0x30ac25d812b088a) (w 0x10ca01ac0310032 0x216c41e841518d2 0x1ed453b829d0b6e 0x1d6c373809704f6)) (q (w 0x19b43a581d70f32 0xd439a800503d2 0x12ec09586a11076 0x30ac02a86cd0032) (w 0x236441a40578062 0x1b3435080570076 0x12ec09581d700aa 0x64018874b1856))) (q (q (w 0x135a01ac0350e6a 0xd43b682e71662 0x6401884451856 0x12da002c78b000a) (w 0xfd40ca802d064a 0x29dc2d8884b0ab6 0x20741c280048033 0x235c0d6830f1132)) (q (w 0x3ea018c6bb0076 0xd639f8c95019e 0x1d3427a83db187a 0x19f40188af7045a) (w 0x29c04c86bb0e7a 0xec03080a300ca 0x51445581cf160e 0x20c5bb8a8f0e46)))))) (q (q (q (q (w 0x207443d403190f6 0x15e58e873c80ab 0x15402b889f0069 0x26fc0418a8f0e46) (w 0x28c35d8065028a 0xec43d80990cfa 0x1cfc60a8c94806b 0x1cf433e83db0d76)) (q (w 0x8b43a689791696 0xd40e981670262 0x28c03280610132 0x1d14018817f137e) (w 0x20c5478723028a 0x22a2018cb7710f6 0x57c0b481d30742 0x7fc0318b3b04e6))) (q (q (w 0x1cf40558031028a 0x1aec0318662806b 0x1cf458e8031006a 0x1d140ff8c6e806b) (w 0x30b202ac6f10062 0x17240e7822304e2 0x1d1401a867d00aa 0xd63788031028a)) (q (w 0xd40318c53130d 0xc637881450062 0x1d3c20188030e7d 0xd1c39e87411972) (w 0x93c59882dd159e 0x142e481450e9a 0x19c3788031088a 0xc40a288ff00d6)))) (w 0x358de2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(2,1982578),(8,103375185313602399407587400),(10,788221204725170318),(11,126456119107681),(12,20771337597365770280435595472303120410),(13,129757942775889),(14,109962371203209),(15,128658296782878),(16,69288159443515199456957111334787563537),(21,32040223946949318993838107),(23,2028404384167864260245419238465542),(24,1058472918306521134),(25,12618117929805699014681),(26,73148535320217266900434990),(33,1712192),(35,19948973277227347091734534),(40,12215115830),(45,7674638264414590042248),(55,1425454),(56,7159938205905548295122350609023005),(60,125358554300614),(63,37783396497493888617611320),(66,14564114486),(74,100617059385513),(75,10589070662788589477910),(80,69521130730622216419066004),(87,12765556771658043711519),(94,1035947773344825441),(104,1094503916765306944),(105,71031107201812666079772703),(107,64683139704580399499280409),(116,16309305499),(119,37782510941179011878084630),(130,11437526291493953937430),(140,262473513392659557448776220682),(141,2028404386284037923462673126735878),(142,1753174),(145,14905419600110310195234),(154,11437526291494759424041),(158,10847144907794660253702),(163,16308986039),(164,7784917850759610228750),(166,129207314866330),(173,127008291610774),(176,846779544954421390),(178,711631420401696798),(181,15637545097),(182,14905428604010761609222),(186,8633913962000344662043),(189,10994736881380184383498),(196,73450877464594764998754476),(200,2332739577330310856679650824142879),(203,3166841946426044148030950735741819418986127386),(208,128452353101016640017219596),(216,113643491624268673533354039),(220,3288653839),(241,247603725700719154157431570448),(245,103916131229846),(246,31738066224962816346259490),(251,163425616602537183590800769030),(252,1378164161762459699),(253,1378164162030895155),(254,68915671624574580175487142),(259,1277980),(261,1058470170803470504),(265,34456821090474779031453702),(266,8966176092193540923456),(269,8670996655768476369050),(270,14020966716625669070901),(275,1103507265045233832),(277,15705358400),(283,104576326557677776622018591),(303,1441187618846318617),(305,215421213946507966182945185807),(308,2028399433919380983149711151349784),(310,2434136759790973803798492227059736),(316,6752301060730790019179),(317,963203791195364248658964037649),(325,842273747243450525),(344,1094503914618085530),(347,15435563055),(350,117570471193471488694116358),(359,19109802627395240610011181250073083938),(360,36573585072016539659739153),(361,14794739153262386675778),(363,68915671633582329186009230),(367,1468229558448218118),(370,127008761372873),(383,1026941125120966798),(384,1058471271456252108),(385,3394610782210705539086),(387,1012672734756945604285275889698),(388,8966176092744169758924),(389,916113412467674390415538610231),(392,12765628834200420605963),(398,120408268595264),(401,1040432681274720302),(405,2398346975798534291481),(408,120960977658043),(409,13758939278),(410,1026942225639629000),(414,127558181560496),(415,129207314808974),(416,104579573292723340455665695),(427,1026941125859541149),(429,125358554357905),(431,133603012305049),(434,2332724718724998253256490438705158),(437,32947139636544433371283490),(438,15772262570),(439,1522279352254496851),(440,15503909019),(443,1589803657770450986),(452,103375628089504463476801558),(454,7018003432872599576236663391862794),(456,511805285337479959051515517612377982173218),(463,134705946779861),(468,1035913683047817277),(469,207262304403512),(472,4464634531228745654297),(478,1026940026482221198),(481,8412683686993852940441),(488,34760011924705551143452694),(501,96218408689806),(509,55917431388194360284160059),(527,2211030263823540322784191168659484),(528,129207314825373),(531,127008761045161),(534,1666464917665529957),(538,12618117935304398225478),(540,194620672491619),(541,10847144907794660253719),(542,1621353595046060072),(544,15705358563),(545,16242229475),(546,16242262243),(548,247616118444883924500302872582),(560,11585253399457786454071),(563,97318255845422),(566,8597119587138514837646),(576,1621353597059530792),(579,128108541313192),(581,123617129618052973334986786),(584,1094496219580260511),(585,7708172341677700124820318760296474),(587,129207314784426),(588,1035927981598785678),(589,15237573621365682618418),(590,37783396492985339442847800),(592,767579348133044891700750114838),(596,309521584070576447957808717883),(604,37783211921946417352228890),(606,127557107581101),(607,14430150809),(608,130307833028780),(612,15772385499),(616,126035128903319903525101618),(625,963870386419859479),(628,1585393527033741392),(631,103670001262959567227592760),(635,127008023134231),(640,8966144560948835704986),(644,63144090313623758366343919647932497937),(646,436943330768375441550184389349291197915186),(652,8523422700977024843921),(653,1589839392301080632),(654,133606166683807),(659,1751936541212622854),(660,8597025012095827361942),(661,37782289463144991978414102),(662,284361177655804617240852458975203837999482091549876258),(663,14315123789751604543522),(664,282280554242613596177798856738),(665,1823994135250550790),(666,1842008533760032774),(667,15089887040847405711394),(668,3449143),(669,3514655),(670,3547451),(671,37782916774058281973399612),(672,133605160050847),(673,14161477815),(675,96217871909007),(679,12618469225971206258775),(681,3449113),(682,3514649),(683,3547417),(684,15704457263),(685,4612172457769041354800),(686,3416349),(687,3514653),(688,3547421),(689,3383583),(693,12214599737),(694,15637995687),(695,529893347551166240492519604253),(696,1032515441575152628765896966170),(698,14499591248083033849922),(699,96218407903247),(700,37783396492990289057349692),(702,2398346971400487780369),(704,37783396411919996394340381),(705,215511393419310),(706,3383599),(707,122407096840658888262115334),(708,32040223946949318993838090),(709,3186995),(710,127008023134391),(712,34456821090472030252384262),(713,128658297241686),(714,1585333595798167632),(716,3209985700644520189966),(718,3547447),(719,37783396492990288788676637),(721,3383611),(722,3416379),(725,13872496542762679066649),(726,648586519216644111),(727,16443482301),(732,3547457),(733,3187043),(734,2028471240184721324206693374050310),(737,3187015),(738,14942313105852063088706),(740,127005942538415),(742,3579078226249758760989),(743,11806974655895244832814),(744,1441218405574451217),(745,3187027),(747,3318099),(749,4464580488581832212536),(751,85766202433595),(752,3514711),(754,2842945),(755,3394610782210705539094),(757,3514715),(759,1044962122311065775),(760,133605428519069),(764,16443408569),(765,11585118278274758623261),(767,1418702609883955260),(768,1441187618846343197),(771,69521278119894779873943599),(772,11437787561850562945079),(773,8707921672960638042284),(777,3357676757270472679438),(778,117570471175457090184601610),(779,1819514179955556396),(781,16376553698),(782,2454431560583041301546289728946210),(783,129361814882671981649944602),(784,1053945129088696474),(785,4464634540575601393744),(786,8634121175972521050284),(787,3383667),(788,3416435),(789,3449203),(793,960738189015586725194300145681),(794,117657945710681),(797,37783396443450693088903193),(798,85768417288256),(801,12550840477),(802,37783396492990289057341500),(804,34458075451054643992690728),(805,133605831123122),(810,173179591688272),(825,4464359791307088150553),(827,12618090910408166268950),(828,100065759207481),(832,12765583798204147130397),(835,125904752975896),(858,12618090910408166268998),(869,128653464035358),(873,7859258829188887683222),(878,133605428519071),(886,114362498277535),(887,37783396492985339442855992),(890,86444690144583331139248159),(891,37783396492987538466078749),(892,133603280773274),(893,27808651550416138681237526),(894,309512818472836928721450778650),(895,2066283061724846432270),(898,15237960912789815353375),(899,3911169165216524091398),(903,1414224301640867890),(915,963872582959571002),(944,12215058489),(946,15975443353523980722193),(947,11843327642267988451354),(948,120409074098346),(952,117656066662489),(977,517286689366230118061172669833153459150879),(988,571996609764109550677863374870),(989,129207314751630),(990,2629919),(991,2398346976348290105366),(992,126454038577241),(993,11437373169657520209951),(994,96768433053742),(995,1288079525166702614),(996,12617998487),(997,157784281120816),(998,3449209),(999,129206576586894),(1000,36573216069575573567225887),(1001,8596979942010934272056),(1002,837722313356206107),(1003,1094503917638443206),(1004,1026940026482163865),(1005,34760196396652087829258262),(1006,4464634536726975152184),(1008,4464634536726706651192),(1009,2892063),(1010,3088695),(1011,104881067035475740862144538),(1012,71946777714159531832689697108019986472),(1013,3579064711049407315982),(1014,2892091),(1015,11437526317883373985814),(1016,12617998506),(1018,4464634531777360625712),(1019,3579064711049407315990),(1020,129207382008018),(1021,1032515439619671655611281924127),(1022,1094495670428688586),(1023,1040456872677785742),(1024,1026940026280788110),(1026,8929246551607455588502),(1027,3547423),(1028,1950108670390165518),(1029,129758144512043),(1030,1058448728514674830),(1031,14020088509750865256508),(1032,133606368010423),(1033,10551947485560669921311),(1034,455617246170867498827846647839),(1035,601676641603635984366515249166),(1036,1288079525166702606),(1037,1040440377856114857),(1038,15772377239),(1039,968374535870169230),(1040,11437526296992653131814),(1041,1022612225890252600466699935773),(1042,11806479192865622130736),(1043,1414215499172503594),(1044,1585335794821455960),(1045,29319845736440269612998687),(1046,1288059732078305294),(1047,2629947),(1048,936857585822449808),(1050,2398346971950243561486),(1051,128657491804302),(1052,4612172460518827057181),(1054,3514721),(1055,8523229028602338467990),(1056,176478126571600),(1057,10588683330128273858582),(1058,3579082725447916797974),(1059,37783211944481458322112560),(1060,262474119626695491017844785186),(1061,3383643),(1062,1414228693312036906),(1063,2842939),(1064,2580767),(1065,66196141946244982651985978),(1066,37783211917454912755327005),(1067,29319845686888028321480733),(1068,127008023118026),(1069,3579082729848245289008),(1070,87420771762222),(1071,3383607),(1072,4464634531777360658488),(1073,2629943),(1074,2398324453952576495638),(1075,2066283055127776673814),(1076,2810167),(1077,2398342472748662759446),(1078,3449175),(1079,1292580927314640918),(1081,3383639),(1082,309521584070549423609117614102),(1083,10588822942266880737311),(1084,14942159963120948469775),(1085,1040432131183337622),(1086,117659958714422),(1087,2892119),(1088,3416445),(1089,10671480878),(1091,963869287847886934),(1092,14315123807345938333762),(1093,98967590600828),(1094,1292583126337929242),(1095,12282405017),(1096,16309330098),(1097,945838393240854617),(1098,1441251946517766192),(1099,96217939001494),(1100,1094504467595583658),(1101,3416411),(1102,2842967),(1103,1094503917571162290),(1104,118211460276366),(1105,12765664863547799822362),(1106,127006881996969),(1107,711654507394080798),(1109,1040432130981970062),(1110,85766269542459),(1112,36574286124867380446683161),(1113,1053928081825734717),(1114,2398328957551734079502),(1115,123617277192009961460531234),(1116,981870487116439579),(1117,15369650290),(1119,102816686727321),(1120,4612122915974116999197),(1121,15704260655),(1122,15704899680),(1123,14631010397),(1124,129206173802669),(1125,1441187618644942865),(1126,73450656103665879947215002),(1127,3039553),(1128,4612208495362153349176),(1129,37783211917445566571151389),(1130,3039543),(1131,129206173704365),(1133,10201276503),(1134,15772377181),(1135,102816753819802),(1136,37783396497499936803749944),(1137,226503757889592),(1138,571983612963129057768741756954),(1139,4464634536726975143992),(1140,12617969311018801094687),(1141,1693481561117065272),(1142,13872496542212319518776),(1143,309521584070553912365539541018),(1144,86869271273502),(1145,128649974456375),(1146,828762947891413043),(1147,13651153631026661179442),(1148,4464580488031405129753),(1149,126458200146062),(1151,1053944579131490446),(1152,986400482137440410),(1153,83567246254135),(1154,2398346977998698528794),(1155,87421510402094),(1156,15302557905),(1157,14020088509751603503133),(1158,11806461178466844139537),(1159,127008022642771),(1160,96216797241383),(1161,1058448728581857422),(1162,981872140209569820),(1163,819742001720664094),(1164,13651108582383788974135),(1165,120410953302203),(1166,120960977617083),(1167,103915594293390),(1168,96218677321870),(1169,11585073225236054728730),(1170,1040432130981806131),(1171,122105197422654854925770786),(1172,1693488158186602552),(1173,87421577265242),(1175,1040455769877454919),(1176,1396207697464320022),(1177,15772434637),(1178,133605495578802),(1179,37782510941183410327478320),(1180,118761685852310),(1181,134702590918808),(1182,1094495120404332698),(1183,127558852731046),(1185,8412710711340798935190),(1186,114362766712991),(1187,14430060745),(1188,120410617782426),(1189,133603213525146),(1190,12416557208),(1191,13872496542762007986201),(1193,127008761061542),(1194,1094503364862263450),(1195,1094477526070509718),(1196,259998238514953939953316651042),(1197,1562782060006227994),(1199,1040455770481934478),(1200,1094495120471548054),(1201,1288077325875011598),(1203,12765709902292852555850),(1204,34759975017706603835285526),(1205,4612122915974116933661),(1206,3579078226246335963158),(1207,1288077324264357913),(1208,47757034401222688613269534),(1210,13909236880482469601311),(1211,3394610777814538117142),(1212,1099011915513651410),(1213,1292566082363932698),(1215,986391685037965471),(1216,3579064714900986707990),(1217,1288061931101593622),(1218,702614324535320603),(1219,127008023134358),(1220,12765709902292852490266),(1221,1058473470949195949),(1222,3579082731499056414746),(1223,133603280773277),(1224,4464548965583463874585),(1225,1099011914909311159),(1227,1396214294534086678),(1229,2066283061724846440470),(1230,126456051449903),(1231,819723859510845494),(1232,3247018815222519611406),(1233,3247018808627060531226),(1234,127008761110697),(1235,1040434330542137494),(1236,2398324453952576544793),(1237,4612208495364301086808),(1238,133605160050871),(1239,13557268573),(1240,11584825526706189361181),(1241,128655074705455),(1242,123615100291544634567647238),(1243,1058448728716075162),(1244,6530440166308080459798),(1245,37783396492986988307603485),(1246,127000640020519),(1247,118209782366374),(1248,157239759593498),(1249,96768432914478),(1250,1589839395187032124),(1252,127008090284242),(1253,1288077325875011610),(1254,2515308503280075497729613917339700),(1255,100066161795102),(1257,27808651491857247890653213),(1258,1040455771153162409),(1259,124829265238709666251997271),(1260,3579082731499056414794),(1261,824254950284402785),(1263,1441220608355999797),(1264,12765561280205473407007),(1265,7708093146764150929878369727389722),(1267,8597218666330316988586),(1268,130872714015405558066536474),(1269,117269494144196338226946082),(1270,8043618171432042995739),(1271,386275075653531635507761176635),(1272,10552519497145680912406),(1273,37783396492986988710199325),(1274,12618009843415447429145),(1276,4464503924087350042638),(1277,32947139672586426409041964),(1278,63140865388218089759925032312006836290),(1279,1765468785135386664),(1281,13651113095330674655303),(1282,14020088512500852293692),(1284,118761685926043),(1285,7626953570371634206016490371997718),(1286,534850550051423518200377278608),(1287,4021867630863151349766),(1288,52174511276858908223245567086349860904),(1289,103916131229862),(1290,4611978784841981575194),(1291,120410079993883),(1292,1288114711418036255),(1293,118207567044691),(1295,3039579),(1297,113652309244507546731610184),(1298,968389381022015641),(1299,94909605356646480700850202),(1301,14564376781),(1302,118761685827735),(1303,126456319918127),(1304,9530122315),(1305,1067457027952148576),(1306,1040451924875935949),(1307,8966176092744169717970),(1309,846853145309220565352855535686),(1310,13288743054),(1311,129207784661197),(1312,113652309244507546731610189),(1313,129206173687981),(1314,297140974714950986839901093940),(1315,4612208489316651565116),(1316,2535600811265774694448609651712017),(1318,1441218405574606903),(1319,819740898450939932),(1320,66196141802114400809312278),(1321,29319845722916825340444701),(1322,16443408573),(1323,1585335794821431325),(1324,102816485294234),(1325,7748434238013682426006),(1326,128658296979510),(1328,1099011915446182062),(1329,6715425585332478287929),(1330,1094477526137757862),(1332,37782289463144991978414094),(1333,1026942225773822109),(1334,5829855740962542395422),(1335,13651153631026661310546),(1336,14765744330),(1337,1441220604597854264),(1339,1441220604597854256),(1341,102816619479190),(1342,8043600154838469697559),(1343,96218878656654),(1344,4612208486566060326968),(1345,37783396492990288990240824),(1346,1288059732078313497),(1347,8412701700842472407194),(1348,1693453525650997364),(1350,837753097937174585),(1352,1058449279075868826),(1353,127558852821207),(1355,129207314882773),(1356,14765744333),(1357,120407194804366),(1358,14362542169),(1359,8412701696994047139994),(1361,133605361270971),(1362,124807925784691),(1363,15503917271),(1364,119854821285981),(1369,129206576586950),(1370,15772262598),(1372,8634116677871190278348),(1373,8523422703179604828302),(1374,103371201321300479883870230),(1375,13557637318),(1376,571996609764109550677930729494),(1378,1053962172861112479),(1379,1094498968963571890),(1380,1040432681274695830),(1381,1040455772025569454),(1382,126456118911040),(1383,127008761372838),(1384,1040455773166420142),(1385,544759813427198308464242081834),(1386,123314123386405015691821122),(1387,11437499272096421175334),(1388,15369691238),(1389,15436021867),(1391,8486322015906839584791),(1392,87421442850832),(1393,16376553623),(1394,11585118260682304167978),(1395,4464634536726974890009),(1396,85770296361021),(1398,129207784399021),(1400,810742502202261534),(1401,68725718605888),(1402,6899893027719043416128),(1403,98967590600768),(1404,15436021807),(1405,102815008759950),(1406,120410080772283),(1407,87421442588700),(1408,1094503917571063974),(1409,1094503917638443174),(1410,15704457319),(1411,101716571013289),(1412,127008760971335),(1413,842269349196808334),(1415,87421577068602),(1417,981868288160776281),(1418,981886983817895994),(1419,34760011924706101771714630),(1420,4612122917624928157722),(1421,119857237205085),(1423,1058470170803527855),(1424,96218610188430),(1425,134156727582907),(1427,4612208486566060294173),(1428,129207784300717),(1429,188022327369750),(1430,1053944579802652841),(1431,96768164479022),(1432,1040455772025577647),(1433,990912328639144093),(1434,981871586695684126),(1435,8043618172539943247899),(1436,96768433111086),(1437,12349530278),(1438,1058472916629209118),(1439,128657491828878),(1441,103366643630231),(1442,115459191160925),(1443,109412682432649),(1444,120406858768467),(1445,1058471271455735950),(1446,188030850195478),(1447,133602945056927),(1448,515043205641529215043431448602),(1449,1040432130981437511),(1450,1094475326912929942),(1451,98967590600824),(1452,101167352111263),(1453,34759827313132582266462237),(1454,1058442681200779430),(1455,968375087236792473),(1456,1094498966815842487),(1458,1089970077414260853),(1459,124806650757288),(1460,8412557571359201657000),(1461,981870489063325789),(1462,129205234262191),(1463,1099011914909573335),(1465,11879653422),(1466,118209849516210),(1467,1040432681274720431),(1468,69823878640316744065187990),(1469,11437499272096421175318),(1470,8375664084311025746090),(1471,15705358383),(1472,1441235451695824951),(1473,3039519),(1474,128658297012282),(1475,96768767647783),(1476,8670996634326321660046),(1477,8043618185727237677083),(1478,1418681715068755994),(1479,55011954395986316409323546),(1480,1035926881885814886),(1481,8966144560948835467414),(1482,133605831139515),(1483,11437373169657520111647),(1484,102266795671609),(1486,711652309981650974),(1487,129207784317098),(1488,777516413555760094553181634604),(1489,16443449524),(1490,2398328957001978265617),(1491,1099011913835569335),(1492,14497276083),(1494,93469830922286),(1496,133605428519099),(1497,1425515),(1498,3209985700644520189978),(1499,819738700904136727),(1500,15436054575),(1501,122408351372412926619615298),(1502,842268248410013742),(1503,123315045737123898500644930),(1504,1414190210337841178),(1505,11806479223652350386231),(1507,14020507366508322521148),(1508,1585333595798208599),(1509,15703998511),(1510,37783175050993312446734358),(1511,1044962122311065646),(1512,1040432130646196270),(1513,1441187618644942863),(1514,824255500577480846),(1516,819734301381173264),(1517,13023946287331674546193),(1518,11806735941475494232111),(1519,15705358456),(1520,981863890114289680),(1522,123314123386407213708361757),(1523,10588723865274370351130),(1524,36573585126071831024336951),(1525,8486322025807343845518),(1526,127005942538409),(1527,4612095881731566329887),(1528,206716307021912),(1529,8043744286519219970071),(1530,11843201539279130247199),(1531,26296534905579585715617823),(1532,20771215915288153484462613428554760226),(1534,111829881506892948957519927),(1535,1053962166686457949),(1536,122407096840672632358789126),(1537,1026919682966642856),(1538,1288061931101593614),(1539,10552519497145815891982),(1540,126454440779806),(1541,981883686357368922),(1542,837753100084912186),(1543,83571206004825),(1544,85769960824925),(1545,1058470171944370350),(1547,981886981669904411),(1548,119310770569368),(1549,6862995025523213344799),(1551,102265050898493),(1552,1012665177679242374300435759121),(1553,126454038126616),(1554,11806974655902626881592),(1555,15705358432),(1556,15705358460),(1559,14020511895396717264956),(1560,128658296766492),(1561,128658297274458),(1562,8633724803119682150415),(1564,11806974655895244832785),(1565,963869287847886937),(1566,129207314825370),(1567,129207313866835),(1568,117660227149882),(1569,981850695974756381),(1570,52174349017582079009859655311515041832),(1571,118210050850999),(1572,133605092688055),(1573,120411020517559),(1574,1035946124346056878),(1575,8486322025807343861928),(1576,4612208489316584456252),(1577,116010759012502),(1578,103366643867802),(1580,1058448729051619482),(1581,282280554353321082217820389410),(1583,114362498146449),(1584,940939006552453628518105317402),(1585,1026924631440031901),(1586,1058448728514576535),(1587,128655075106870),(1588,117269494288329120636485649),(1589,4464503917490280275982),(1590,1288112510515535901),(1591,125356406612143),(1593,127005338452137),(1594,284752808613717738307371589654),(1595,37783174906860530037088278),(1598,1000285777286429109445917474850),(1600,15503802569),(1601,2398324453952106733582),(1603,1058448728514699406),(1604,2398324455051618361358),(1605,8043613682685285965914),(1606,129205167022126),(1608,3210102802481504575502),(1609,1040432681274695833),(1611,119857371389982),(1612,1062978719843836079),(1613,9039449585005080805432),(1614,1288116362899832854),(1615,10552375366564443029518),(1616,12987070844371909402653),(1617,8412557572458243481754),(1619,12618009843414642122777),(1621,309519770017737200168606097422),(1623,1058470171004854375),(1625,133606166683831),(1626,118209245339802),(1627,711652308370792478),(1629,47688082829932397457944366957449158682),(1630,133606435250331),(1631,1094492921246458006),(1633,16617236411973846406574649498386112518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa141448b430a51 0x17bc0a2803502fa 0xd63788031088a 0x15657a8a130f91) (w 0x1540c580991299 0xd443d8b7713aa 0x1bc40a28031088a 0x19f463586ba806b)) (q (w 0x29c04c80a30e7a 0x111459882dd0e9a 0xd4455803b0062 0x88c63740558de2) (w 0x73c02a8ac910f6 0x1bc40a28745006a 0x145c5a983b8806b 0x1f34436874d07b6))) (q (q (w 0x93c33e81010ace 0x2ddc39e80830132 0x1aec106881110f6 0xd401886f1009a) (w 0x1cf41b189f880ab 0x28c4df8ba70d76 0x21ec3a6867d11fe 0x2bdc100822d04de)) (q (w 0x74c0d185c903ce 0x1bc40a280551156 0x237a02ac0350062 0x29944ab82d700c2) (w 0xc401d874511fe 0x1bc40a28055006a 0x15649d84f48063 0x2dda02bc0c90d39)))) (q (q (q (w 0x2c04002405983de 0x1f620586fc80ef 0x7d456b81b504f9 0x2b656380048157) (w 0x1dfa05ac7fb0009 0xeec1b4868307b6 0x115411340b78772 0x3ee043867a8173)) (q (w 0xfd20afc4f90009 0x2c7c3db830f16d6 0x110c16085e50efe 0x7440a381d70e9a) (w 0x1fc414a85470932 0x36c0618b0508ae 0x1e320b4c0e101ce 0x5e61b485e7081a))) (q (q (w 0x13ec3db8295178d 0x5e400284f50fe2 0x2444e585651102 0xdc443d876f0e3e) (w 0x1abc3bf81690f52 0x38406d80e70d9e 0x30c034806100ce 0x5e6554878c82d3)) (q (w 0xec02681010d9d 0x8940b4829282ff 0x12820c9c91f16ae 0x5a441a853903ae) (w 0x1340bf86cf0ace 0xa5438f81930076 0x9e43d741938e9a 0x5a441a8c5903ae))))) (q (q (q (q (w 0x65601d804d0d9e 0x26dc06180e11939 0x130c2d887af0ac6 0x75c3d48b690582) (w 0x6540e888ab123e 0x1e7c14a874d0326 0x73a0c9c1690522 0x32bc582419583ce)) (q (w 0x1dbc34780c10fb2 0x1743cf8091010e 0x166c29d817e80bb 0x7bc031805d0482) (w 0x1343678b070526 0x110c3d481630266 0x24840b4894b0282 0x1760ca813f0e3e))) (q (q (w 0x261c3b780910325 0x225c0d586cf189e 0x18c0358b570e3e 0x1fc41498a590412) (w 0x295202ec05d02d2 0x60c02e41638746 0x64e4a5800482d3 0xf2c27a81630f91)) (q (w 0x65610783810782 0x11a452a82d90c49 0x1be20cdc4f90882 0x3a4279864b14aa) (w 0x13b40cd41a3841e 0x66c0a484f48337 0x1c7c16e805d02fa 0x242a0cdc76f028e)))) (q (q (q (w 0x136c3c687b7095e 0x13ec07f85651102 0x263c59180c30d5e 0x1104234819b0df2) (w 0x66e10786cf0346 0x66c17384411729 0x1340b4803b068a 0x29120cdc05d0392)) (q (w 0x148c1e783d306a6 0x17cc52b82ab0862 0x158c3578c111102 0x258c10886430aca) (w 0x1d343c687b70262 0x1c7c26187a9114a 0x1b3c3cf875d028e 0x1dbc26e805d02fa))) (q (q (w 0x12c337819b032a 0xec0b487af009a 0x9c41378130832b 0x1c7c34782090486) (w 0x20c3cf80910112 0x1dbc5678ada8337 0x13436787af0336 0x111402e81cd02fa)) (q (w 0x1ea20cdc169032a 0x11e20d2c4c3084e 0x318c08841a7868e 0x2c241dd41a995fa) (w 0x2b3c3b7877f06d2 0x1ea40d380050352 0x13402581a50986 0x654222879f0f5e)))))) (q (q (q (q (q (w 0x21b40b4805d039a 0x5fe0cd817f0ace 0x31820cac893085d 0x1ba0cdc89b1102) (w 0x6641b541a5936e 0x33c14e827e834f 0x6ae1598b668353 0x6b651b850b12f1)) (q (w 0x55c0fa82511889 0x6d60f28b5c835f 0x1b3a0e4c8990009 0xdf400241ff94da) (w 0x8061008004843f 0x12102c2050009 0x13d4002422589e6 0x8d621f8004844f))) (q (q (w 0x1112107c20f0009 0xdcc002426b89ba 0xace1bd800484f3 0x1216bc3830009) (w 0x83400242fb8702 0xc3649e8004841b 0x12189c4dd0885 0x1f5c002431992ae)) (q (w 0xcee3258004865f 0x121b9c61b0009 0x2a8c002437b935a 0xe062f8800486fb) (w 0x121c1c6f90009 0x2d8400243859646 0xe3e5b780048717 0x121c9c4dd16c9)))) (q (q (q (w 0x2e9c00243979326 0xf065c980048743 0x1221fca610009 0x15c4002444395c6) (w 0x11ae5d88004888b 0x121afc35f0009 0x1244002447592f2 0x128662480048923)) (q (w 0x1225bc5010009 0x263c00240e981d2 0x135e3fe80048977 0x1226cc8230009) (w 0x150400244ed919a 0x13ce4aa800489e3 0x1227ac6dd0009 0x51c00244f99606))) (q (q (w 0x14064488004828f 0x12281ccb30009 0x137451341898312 0x142e40880048a0f) (w 0x12291cb950009 0x32f40024541902e 0xc2618480048a8b 0x1228ec51d0009)) (q (w 0x137421640d181a2 0x151e26e8804885b 0x12158c2b10009 0x32fc002454d92c2) (w 0x15c65a780048ad3 0xd210ac2150009 0x154002403589ba 0x137644f800480ab))))) (q (q (q (q (w 0x122b9c9350009 0x2d5400241a38346 0x160d680048b43 0x1e320d6c04d0ffd) (w 0x8bc04045bf9886 0x1b405d83a501e6 0x96437b406d878a 0x2ee0708cb48103)) (q (w 0x83c1c182fb00d9 0x124c140406d814a 0x3ce0648413054a 0x8be3a280a50359) (w 0x10bc0eb89e90bf9 0x217c5bd42a590b6 0xf543bf43a58b62 0x17fc13e44938ee6))) (q (q (w 0x1ee03d80f68b83 0xf545e4887f0d69 0x1a0435740f7881a 0xb5460c440d8f1a) (w 0x281420f85208b8f 0x19c113441f89fa 0x11b426084da8bab 0x11b602583610696)) (q (w 0x1cdc3958b9911cd 0x17960f2806e8983 0x17c6092817d189d 0x1dca02bc0570e7d) (w 0x3243bf45ff930a 0x9641d585128193 0x32606486ae8757 0x10ee11e843b0475)))) (q (q (q (w 0x2b407480630781 0x1102308c7170783 0x184410f89c9103a 0x288a308c0850a9a) (w 0x1c545dd899f0c1a 0x18663e6871f0e1a 0x2ff21d8c4fd0761 0x27d230dcad711aa)) (q (w 0xda41d8463186d2 0x293439f867d0e9e 0xb7405b85e30b72 0x1344af464b958a) (w 0xa544bf465984d6 0x17842d880b7057e 0x1d8411f859b10be 0x41c1018afb0106))) (q (q (w 0x1c7c3a680e116ae 0x50409982dd009a 0x134c37640b78cb2 0x2de13580b708e2) (w 0x2e7c5b380e114b1 0x2dc0c18913190e 0x28c4d340b7809a 0x16c4526831c89a7)) (q (w 0x8fc14a885f0c96 0x1964099805102c2 0x31940418afb0ec2 0x2dc02680e1020e) (w 0x23aa05bc4d3023a 0x2dc03744d389fa 0x177e60f85de8c97 0x1e5c32ccc9900dd))))))) (q (q (q (q (q (q (w 0x114c22784c3098e 0x2b5a336cb910cc7 0x2ecc3cb468190be 0xc6c252460b8c16) (w 0x1e4a346c453089e 0xecc33182dd08e2 0x1144227859b0bc2 0x1a1e34386c68d2f)) (q (w 0x1a5c11e87c30116 0x298c61d88c10d4e 0x14040f7878515ee 0xe3c44388bb06c6) (w 0x1c5c094812f025a 0xe3e2278455072e 0xe5e5d9868d0f2d 0xe5c336c5ef0cd9))) (q (q (w 0x4b40948451089e 0x25d428a468d825e 0x2dc4438c3b15e2 0x113c33187931526) (w 0xe4c3cf871708a2 0x2bdc531888b071e 0x4b43468129025e 0x4cc5cb438f872e)) (q (w 0x217c239888715e2 0x16c43c98a93016e 0x11440eb82c30cc6 0x4b4097812915ee) (w 0x2b6461d40b7889e 0x4bc09487e10cc6 0x1e7c1a88785025a 0x114405b84db0726)))) (q (q (q (w 0x114c097812d0252 0x4a457b823314c6 0x1c5a05bc12d025e 0x114422780b70cda) (w 0x2de097812d0252 0xc3c4438c3b162d 0x2ecc3cb820b15b2 0x4bc3c9847105ba)) (q (w 0x11440968129089e 0x1ddc26387850816 0x4b4094888b071e 0xdcc05b806f025e) (w 0x1a9a05bc455089e 0x274c4c880cf0d0e 0xc6c3bb840b00fa 0x129c105816f061e))) (q (q (w 0x114c22784c30f2e 0x4a457b829d0f0a 0x2dc397812d025e 0x4bc09681291116) (w 0x114c305407d8f3e 0x82e227812d016e 0xdce280806b1175 0x16943cb880b04f9)) (q (w 0x7d456b859709a2 0x1c5c53183730726 0x11cc099820b0bde 0x1144227807d0f26) (w 0x2dc397829d08a6 0x4b4094888b15ee 0x33c446407d825e 0x2ecc3bd40b78f8e))))) (q (q (q (q (w 0x1bc5d98c348253 0x4be3b887b6825b 0x82e2ef8c1f0e45 0xdce3338be10861) (w 0xed2069c0d30d75 0x20021c7c43310fe 0xe4e03e83bf07ce 0x144c28b84fd025d)) (q (w 0xb6e03e82da872f 0xf0a1dac07d0fb1 0x1f409843bf80fa 0xf0e03e8a6a8263) (w 0x2a1a227c07d0ffd 0x1f417f445180fa 0xef603e83bc85ff 0xcd2229c07d1211))) (q (q (w 0x1f44a1433580fa 0x140603e8b7888ab 0x1e22cbc07d153d 0x1f425b407980fa) (w 0x86e03e821a896f 0x2e22276c07d09d9 0x1f463145df80fa 0x198e03e8c028c17)) (q (w 0x7f21adc07d06b5 0x1f465141fd80fa 0x19b603e8c6e8ccf 0x2d2a343c07d1575) (w 0x1f4184468d80fa 0x146603e85188613 0xc021abc07d06ad 0x1f4002430180fa)))) (q (q (q (w 0x6b603e81ac800b 0x41203ec07d0781 0x24443541058116 0x2c466180b28783) (w 0x131c0b24327864e 0x1d420b2c06f1766 0xb2c53746979922 0x24405b46a18592)) (q (w 0x6b2353c7530ea2 0x2a9c3a841ad814a 0x18403481948d5b 0xe0c14a8a4c8d8f) (w 0x16e42f9873b0d8e 0x102c1f885ed1096 0x1b1e16482c70ea6 0xe0c2d7c5af044d))) (q (q (w 0x1b1c073846b05ae 0x83c3af875d0eaa 0xf341ea86ac8d8f 0x1a8431386370a2a) (w 0x1d543af825909fa 0x1b1c366c73b0eba 0x248c14d869e8d8f 0x19fc44b80c30212)) (q (w 0x20c048808b0d7a 0x18b429e85e11656 0xb2c0fa84eb0c5e 0xf543ae46dd8592) (w 0x1a7c3aa87530b9a 0x225c33f810901c6 0x1c9416480830116 0x1a7a2e6c6c71766)))))) (q (q (q (q (q (w 0x1d7408482590c02 0x24c2373c7250e76 0x1b9c33f88ff04ae 0x2cac2f185b90b3a) (w 0x1cec244804d0b9a 0x1f0a2e6c6c71766 0x9dc15f46e784ee 0x9de39d87c31396)) (q (w 0x167413b82590eb9 0x2cac2f185b9100e 0x173435e82778122 0x173636387250e76) (w 0x28d401d86130ea5 0xb1c1da83590666 0xcce55382e70592 0x7b43e685170eb9))) (q (q (w 0x19840f881df0ace 0x12c6448c83105a 0x115c16686db0076 0x95c55383cd1766) (w 0x17343a883330cfe 0xb3639d86c70e4a 0xb341a683610225 0x1d4419980f905ce)) (q (w 0x44e36387250b9a 0x1d4408981ad0d79 0x2f4a089cbb30b9a 0x2db2166c06f04ae) (w 0x109c05c45cd8c16 0x8d423a84dd1652 0x29cc39240b9843e 0x259c3a9460b984a)))) (q (q (q (w 0x212c31386a10172 0x1d7c12c860b0b62 0xb24163873b0eba 0x2e63aa81130eb2) (w 0x1b1e16482cb1231 0x1cec55382770ea1 0x8d4499830884ef 0x1b6e54b80788613)) (q (w 0x1d443a982e70636 0xc240fa86dd0322 0x1d6416482cb04ee 0x64639d81b30226) (w 0x1c940c18c730b99 0x173608987590322 0xec64880b90ea1 0x1d6416482c51226))) (q (q (w 0xccc3a840b98226 0xcac1e6867f1346 0x1c9406282770536 0x1cec2e6869f0172) (w 0x233c30540b9858a 0x1d7c0e482590d42 0x1d640c184cf0eba 0x2e605c873b0226)) (q (w 0x2e605c81910e49 0xc246098aa70d4d 0x9d405c82c9058e 0x6460898759046a) (w 0x2be16482c7015d 0x40c18080910d59 0xa0c0b781c106da 0x18bc29e880703ea))))) (q (q (q (q (w 0x2bc3a980b90de6 0x644363862d0bd6 0x1e2081c1130eb2 0x1a7c1ce83c305c6) (w 0x30c0628c3d0802 0x2bc3a9831b0206 0x644363862d0bd6 0x1a5a081c1130eb2)) (q (w 0xec1ce845310b2 0xc6c3468c3d0802 0x44c3ac82c9058a 0x2a9c17386da8323) (w 0x39c0c842778636 0x19fa081c1030e4a 0x198439d82cd021e 0x31c34f8c910082))) (q (q (w 0x17742dc889b07ee 0xeb40488b4d0bc6 0x1bcc16482c7058a 0x2e608187530172) (w 0x1d540c8c40b13b1 0xf3416482c70ebe 0x2e43a882cd954e 0x198205cc1030ea6)) (q (w 0x1a7c2dc810b1872 0xf541d988c10bc6 0x1d7c3ae875504b2 0x1d6416482c50e76) (w 0x2e605c86bd0226 0x13ec27c86090449 0x18dc0d8851508f6 0xecc2f188730b3a)))) (q (q (q (w 0x1d743aa825907aa 0x8d416482c50e76 0x1d42081c1130eb2 0xc2455340b98172) (w 0x44c3ac80b90667 0x17b42dc8bc28173 0x1d543af840b07e2 0xb24163873b0eba)) (q (w 0x1d6411a807d0ea6 0x2e605c87250226 0x2e605c81030ea1 0x2e2081c60b0de5) (w 0x40c3ac40b98d9a 0x40e2dc84c3098e 0x44e12c86a10c5e 0xeb616482c712cd))) (q (q (w 0xeb43a9881d0a99 0x1bcc30585b11096 0x1d7c3aa873b098e 0x251c1e144cf879a) (w 0x173610f831b0ff2 0x1a7c2e681910ea5 0xb2416384cf1182 0x133e3af87550e76)) (q (w 0x1d5c26784c30eb1 0xecc08185e2899f 0x44c267875107aa 0x1d743aa875f04b2) (w 0x1d5c16482c50e76 0x1c3c25640b98172 0x10d2081c31b08a2 0x2b42089c2c9058a)))))))) (q (q (q (q (q (q (q (w 0x13ec2214435846a 0x19403184dc8887 0x2ecc3ac4451912e 0x142c18d84d6899f) (w 0x1c3226ec0b90e1a 0x1d7a304c0b90a16 0x125c14d816f0972 0x30c392869f09f6)) (q (w 0x374304822708aa 0x83405384b701ce 0x1c3439d84dd080a 0x2f2225bc21f0172) (w 0x1d7a26ec11310fe 0x13741ea873b09de 0x5c38646098226 0x93c2e4860b8172))) (q (q (w 0x1d5425b87510c12 0x133a304c0b90e1a 0x137420286090992 0x1d743aa84b70ea2) (w 0xeb444e8112896f 0x12dc3a9875f0eaa 0x182655387510eba 0x8a428046978612)) (q (w 0x4ac43d81870312 0x6240c342298402 0xe8c2fc8a550b92 0x8041148065044e) (w 0x2fc139412b8256 0x1941d04187965a 0x5142e481870632 0x1c340958ba31766)))) (q (q (q (w 0x1a5c3ac86090172 0x61e5be838a8257 0x16c442583ad0ea9 0x7940c38725104a) (w 0x17240e7824f03ae 0x2e4386873b028a 0x2ecc3af84b70ea6 0x4ae34b87590256)) (q (w 0x1d54095860b0eb9 0x1d7c1e681908257 0x1d5c13b8aa70ea6 0x1bcc5d984c70eb2) (w 0x61e16482c7009a 0x2e438680d5103e 0x4ac350875e8313 0xecc2ee86290eba))) (q (q (w 0xb14084867f07ae 0x1d540c487510592 0x2a40c3844e8313 0x1d720c3c0b90e1a) (w 0x1d443af841d09ba 0x1d540c4869f030e 0x90c13780148323 0x544ed875c802b)) (q (w 0x28c02681890eaa 0x2e438684c70de6 0x177c0f38bd4802b 0x1d64379804d002a) (w 0x2e438684c3098e 0x540c88756802b 0x1d44089875c802b 0x1c920c3c1870227))))) (q (q (q (q (w 0x3943dd833f0206 0x225c06183f70ea6 0x1d6437980a3009a 0x1d5c18984c3098e) (w 0x14f42f085eb030e 0x7bc275862f0c5a 0xb2416582c7002a 0x1d5409580b90e1a)) (q (w 0x13614d89b0802b 0x1c343aa80170eb9 0x20743a941038172 0x21b42278112830f) (w 0x184c04185e90076 0xb2416380b7015e 0x40c3aa80150d7a 0xcfc1b08660815f))) (q (q (w 0x5435e803b0082 0x3f40618c3c816f 0x165a0c4c08300ca 0x1a7c06181919902) (w 0x201c05b8c0501fe 0xc6c13b81130bc6 0x5435e80af0ea6 0x2be39281030eaa)) (q (w 0x29ec2a188c90ccd 0x2e43868c3d18aa 0x2be05780e70636 0x2de3a982cd0205) (w 0x1d7c1d6889d0225 0x1d540578753016e 0xf441e686ac815f 0xb1c162840b13b2)))) (q (q (q (w 0x40c3aa812b0592 0x61c3af80af0106 0x2be0d984cf015e 0x29c28b824f1591) (w 0x2a9c49f83cd08f6 0x18dc089875d028a 0x13ac31686270bc2 0x4ac16482cb03de)) (q (w 0x40c05786f30eaa 0x40205bc0b90e1a 0x16e440382c30aee 0x178c05381128257) (w 0x2ddc041824f0256 0x5435e80b710f6 0x1c340a287550e76 0x40c05786f30172))) (q (q (w 0x2be0418924802b 0xb6a05bc0e718b1 0xc5c16d40b985c6 0x2c82089c2e30207) (w 0x6ac27641418282 0x6ae3e580fe830f 0x52a0e7c3f908a9 0x4c20a5c80d190e)) (q (w 0x60c6438b0b14b2 0x8a618d830c8307 0x1152137c3750da5 0x3f2162c425073a) (w 0x8c10942c792f6 0x272c4b18241172e 0x84e00a88070b3a 0xa543c784bb15d1)))))) (q (q (q (q (q (w 0xb2e06782c68593 0x5420484071399 0xc36053815a859b 0xc663a08b190e7d) (w 0x4741c5c083089d 0x40442188b4873b 0xe8e1eb84328743 0x79e09281e70c49)) (q (w 0x272c01d80c30305 0x6043f843ad92c6 0x14cc30b43d1856a 0x241928027033e) (w 0x3f41fa80f10a4a 0x158c425855d1102 0x5420985b10b66 0x67e43d806e81e3))) (q (q (w 0xc043fc8339067d 0x184056854d0882 0x2842056c06900ce 0x14f416082bf02ae) (w 0x9ec63441578b72 0x1f8c5e443f7802a 0x104e307848087f3 0x10963e187e50a29)) (q (w 0x2cc40a2834711fd 0x260c428804c8903 0xe961d28600809b 0x29ca03dc1eb00f5) (w 0x258a25bc40b1082 0x1ba267ca4d0f7a 0x66c2b244dd875a 0x85c17a82cc8a03)))) (q (q (q (w 0x145428b842f1052 0x159c2b187cd0be6 0x153607e87f71336 0x22aec09b0789) (w 0x542994001802a 0x14d600a85348a67 0x1712169c01505a5 0x544444577802a)) (q (w 0x15d600a85748b8b 0x2912293c0150a4d 0x542c345e1802a 0xb3e00a82ce8b0f) (w 0xba304c0151369 0x5430e402f802a 0x185e00a89fa8c17 0x2efa30ec0151775))) (q (q (w 0x5443c4625802a 0x185600a86148cc3 0xaf208dc0150235 0x545f242bd802a) (w 0x14b600a852c8cff 0x164234bc01513f9 0x546004591802a 0x16f600a85bc8d3f)) (q (w 0x31a2350c01515a9 0x5402346a7802a 0x65e00a8196808f 0x7da356c0151975) (w 0x5413d41f7802a 0x1af600a8bf884f7 0xc9a20fc015083d 0x16744cb4015802a))))) (q (q (q (q (w 0xc9e27d85fd044e 0x17cc05880ed085d 0x2a142b385630aa6 0x3b612b80870656) (w 0x2cda2a9c0eb13d9 0x2f9c60246c781f2 0x121e24384bc8d9b 0x12f6048886f1395)) (q (w 0x1b3a369c41d1501 0x1eba36dc9cf12e2 0x1c6c3a487331786 0x87c1ff46dd8f62) (w 0x23b429385c48de3 0x49446b84868de7 0xd641b68859030a 0x282a092c31705aa))) (q (q (w 0x12c1f5448784b2 0x93c47a43eb828a 0x16942d882bf04fe 0x1bde07f85650ac6) (w 0x1be613e802904fd 0x46237ec7670581 0x2f042924701804a 0x2d2421747038546)) (q (w 0x16dc439883d076e 0x10242de470d8b62 0x10bc21982f70006 0x155441e80b30162) (w 0x8f44cd80230b36 0x52011c0870dfe 0x10bc2198003019a 0x20f405980fd105a)))) (q (q (q (w 0xe04385550a76 0x33420484e11319 0x162c29382d303f6 0xe6403985490a96) (w 0x2cc05882fd000e 0x1bcc2c84007842e 0x334005840905ea 0x3f4416842f0866)) (q (w 0x15442ab85630bfa 0x145c11f8217000e 0xc31f859b0b56 0xe1f180870046) (w 0x228a003c1bd00dd 0x55a00ac281109e 0x11ec54940238332 0x9ac42f86370a2e))) (q (q (w 0x55e22d84e680e7 0xa0a0ccc83f1591 0x19ca0fdc8211222 0x20bc526421783ea) (w 0x2e1c14142d39246 0xbf62cd85a91042 0x1cdc60688b10cf5 0x1cfc06787228733)) (q (w 0x10861bf842087c7 0x88e1168223044d 0x4d609a884909cd 0x8b62278393154d) (w 0x23da1c9c2fb0ba9 0x1ba227c3f3143e 0x59c331445b91fe 0x2a9a0eac1d303aa))))))) (q (q (q (q (q (q (w 0x54c13644e1879a 0x11e09d804682a7 0x4ee1278b5f0ad5 0xb6a0f4c1e900dd) (w 0xef41e5426d85c2 0x142414043bd8792 0x2f2414f81528793 0x17cc49187030482)) (q (w 0x158c2d288810a72 0x272c5da85650ace 0x31d20a9c1f50122 0xd44215834d05ba) (w 0xee417684328857 0x142620c86250d42 0x217c4b1800b0481 0x239a2a4c0910ac6))) (q (q (w 0x265c113454b89fa 0x10bc19388e68aa3 0x162e2ce823c864f 0x1ec221ec60d0879) (w 0x1f3428a85ab89fa 0x7bc24d45bd8b6a 0x145414783630c6e 0x1b7427e80df1666)) (q (w 0xa543d88bff1166 0x101411985bd149a 0x7d4120449b8e92 0x1e044b587728b7b) (w 0x1ba2eac6a30e7e 0x2e0c185417d82fa 0x19dc3bf430b9026 0x34e06987408c1b)))) (q (q (q (w 0x23e228dc51b1051 0xb32232c45d08ca 0x2fc44a7822105ee 0x2c4059842f1052) (w 0x21cc2ab85f30c6e 0x22c65389810bc6 0x60e0c1806e8163 0x61e0c382b509d9)) (q (w 0x1ad2110cc250d71 0xda427e82cf1406 0x17cc31388730816 0x121c1db45579052) (w 0x121e3e6853910da 0x198e3948bcd0e71 0x19ce51d85d30b89 0x1ba331c6630e55))) (q (q (w 0x1f543b94677963e 0x6be15d81ae8d6b 0x198a15dc7bd1849 0x121c30646639882) (w 0x18364368abd10da 0xeb2379c27116ad 0x1f9456b42bb8576 0x16f21d6c47b0a2e)) (q (w 0xa7436c45bd8122 0xf5427e855718a2 0x1c3e04889688dff 0x7c56f809118cd) (w 0x7960f285f08e2f 0x2b22110cbc30441 0x26ac39c41d583aa 0x17c639587291882))))) (q (q (q (q (w 0xc9e19387050be5 0x1c1604882590a99 0x102c1fcc3f91025 0xbb400984488e3b) (w 0xee4474823f0866 0x1064065885f107a 0x1efc2d885b709de 0x96414e8bc317d2)) (q (w 0x1c964e28bc88027 0x258a009c3d50025 0x6640ea472f90ee 0xa7449141d5828a) (w 0x1cd63a6871f0f6e 0x27c439dc08311c9 0x93c02c473d8d8e 0x15942d2852b0352))) (q (q (w 0xa7416940598f8e 0xa7439d80588e8b 0x21c2a64059819e 0x1cee3d08c0f0d22) (w 0x1e3c2a683330ee1 0xccc08e454d8f42 0x14ac2a6474b8122 0x153612c80cf0e96)) (q (w 0x1a0c58982670ddd 0x322c2e4474b8efe 0x107c075873c8ea3 0xf941ef85631102) (w 0x29cc43085b10b66 0x1d44341874b04ce 0x6d43c084fd053a 0x1dfc3948775028a)))) (q (q (q (w 0xec51e812c81d7 0x21b42a78348825b 0x1fac2b3830f06a2 0xda406788190c26) (w 0x7d412c8b8e87bf 0xd321f2c87d07aa 0xa6463e441f96a2 0x149c29986330ba2)) (q (w 0x196c2fe803d0b72 0x107c1a883610b2a 0x1b5404783df0076 0x1c3c4b487130e2a) (w 0xda406780f907ca 0xed418f836a87cb 0x1f741538a8d04ca 0x26ac2058c51033a))) (q (q (w 0x1b5c55383cd0e56 0xb3a0cec4890e6e 0x1b5c3958c410816 0x115c244819d023a) (w 0x2c5a0cec73709fa 0xb7408e840b091a 0x2b3c3958c410be2 0x1ccc5d981451662)) (q (w 0x1ce427e819d04d6 0x1ba0cec7230e6e 0x1edc18fcbef00b2 0x16b43f5448d8e9a) (w 0x222a293c35106c2 0x1640da80a70332 0x29e1738145114a 0x184c0ccc3630b19)))))) (q (q (q (q (q (w 0x21641a6830f0076 0x29c0378bef0a4e 0x2a9c1e682e7019e 0x153e18f878e814f) (w 0x66418c40a7814e 0xf3406780a70e9e 0x149c03740a7954e 0xec041841f03aa)) (q (w 0xf541ef86ff12d2 0x1d020ccc369019e 0x29c08e81990a9e 0xc7c3d840a78912) (w 0xec1ef41998e92 0x1e3c097811d03a6 0x1642f78acf09aa 0x13145d98035028a))) (q (q (w 0x1234053826b0332 0x1fc39540a7833a 0x1fe39b8aa7079a 0x1fc08e80910cc5) (w 0x1c245cc873909fa 0xe7203fc0a70e6e 0x20643e388130076 0x1c7c39a85a90a76)) (q (w 0x114c559419d819e 0x1a440e9c3e7076a 0x1d140e9867c863f 0xb9c0428217063e) (w 0xc2c3a7439d954e 0xc2e08e83e50e16 0x1ce12c80731041 0x144401d88090c81)))) (q (q (q (w 0x1d3c33e84fd045a 0x2a4c099847b00e6 0x9ac0fa8217159e 0x2a9c1ce83cd010a) (w 0x1fc067819d0616 0xf544d14073814e 0x1fe3d7871b0f12 0xb6c1718483065d)) (q (w 0x8d4499820d0676 0x6760398502814f 0x4ac041820d10f5 0x3104414412b828a) (w 0x4ac2fe82178e56 0x2ecc39c85c9049e 0x29c3918733033a 0x4844ff430b80e6))) (q (q (w 0x10241aa82cd0aea 0x145c2178595080e 0x1edc097878f0a2a 0x19c42fe86410f42) (w 0xc412780590256 0x115c0d983eb0b92 0x2ecc0cc4059823a 0x29c185819d00b2)) (q (w 0xcdc26d405980e6 0x75c23d845300f2 0xb0c28b83e7076a 0xc2dc87cd0cf6) (w 0x20a446085fd0bee 0x1cac36b872d079a 0x1cdc39c87091732 0x26c4c341218e46))))) (q (q (q (q (w 0xc3c01d861306c6 0x2ae442c834d0b8e 0x1e3a0ccc2e7154e 0x261c04187f70a56) (w 0x114c1da82790ec2 0xf340cc835106b2 0x6760678aa70612 0xd8c1a884f71089)) (q (w 0x1d0418c81990816 0x1d3c0678aa7079a 0xb9c1848121033a 0x48602c8073154e) (w 0x1f0c0d881590a61 0x16743e682a90586 0x17dc5f485050b72 0x85c20588e70bfa))) (q (q (w 0x1b5c396811d0e56 0x1c245cc81998e6e 0x16403987230e72 0x1edc2a68720833b) (w 0x73426581c884f3 0x1de03b832f069a 0xacc00284270261 0x1dc17182db000b)) (q (w 0x1de11a89331652 0x2ca403b800508a5 0x1c143904005846a 0x1de3d0812f0f1e) (w 0x1dc53489890ad5 0x159444d89e102f2 0xd2401d830f1032 0x1eda0e4c0cf069a)))) (q (q (q (w 0x1404409407780ee 0xb36067871f02f2 0x102c414819b0be9 0x66e067887d0e26) (w 0x964185c0910a55 0x1dc14e82cd0336 0x33c0e482dd00fe 0x1d3438e874080ff)) (q (w 0x1fc0e4c70b0e9e 0x67402c811d00ff 0xb360398121000a 0x15aa0cdc19b0e35) (w 0x66c048852b01de 0x66e0678077053a 0x1d0404883d50fed 0xd440cd870b0e9a))) (q (q (w 0x6740678005059a 0x1640398121023a 0x7245f78278800b 0xd440cd8bca8393) (w 0x4740ce81c900fe 0x1cc002806f0242 0x93c377400580b2 0x2b3c08e84930b92)) (q (w 0xa740a280eb04d6 0x1663bf87290f02 0xb9c3b981d30e95 0x43c4184073954e) (w 0x223c4c58c0a80ff 0x2fb459d8aa50ada 0x167c351874b00fe 0x124c377824f0ee6))))))))) (q (q (q (q (q (q (q (q (w 0xa743bf8073023a 0x1d942fe407f8e52 0xd441b085950cca 0x1bc3bf877300fe) (w 0x1ca414e8073023a 0x1e0402c812901f2 0x174c1b7801080b3 0xd5420a85c50b86)) (q (w 0x124c2ca8bc906a6 0x4743bf87750ee6 0x4ac2f185fd0a06 0xfac2e48665049e) (w 0x2ecc02c878108ae 0x1cfc02c80a70ef6 0x4cc1d64059800a 0x2a9c5678a93079a))) (q (q (w 0x1bbc2708bf280e7 0x1ca43c0829d18ee 0x1dfc02c871104b2 0x136a03fc0050e7e) (w 0x21641a683370396 0x10cc49f83511572 0x1dec3b9847b1766 0xb9c1e683090a2e)) (q (w 0x4c3b940eb954e 0x20f4075811d17e6 0x2f0c2da85b70f9a 0x1c4412c807f0f02) (w 0x1ca439f877f00b2 0x1600286df0eea 0x1661e68aa71881 0xf341ea8aa70239)))) (q (q (q (w 0x3ae1c3811280ff 0x1a82089c1d500dd 0x26443d41218a6e 0x404057827c8253) (w 0xafc2d885630b46 0x4ae299857e815f 0x9220cdc5350c49 0x2a9440e83c31836)) (q (w 0xd841a484c905c6 0x6762e48c130636 0x15f4061804f0d19 0x13e03780f90cde) (w 0xa743c685c9033a 0x30f20cec7370f6e 0x51443d8c5300ce 0x30141e186ae8393))) (q (q (w 0xd24264803b05c6 0x7240278361067e 0x29cc2d885630312 0x1edc14e819d049e) (w 0x15e2027c31b0e6e 0x132420283c30416 0x72e1e184c8833b 0x62407f81c9000d)) (q (w 0x3142028a530d5a 0x1e840e586b114e2 0xf540ce87390dd6 0xc6c6408277023a) (w 0x62640e81c8800f 0x101425c81c10d99 0xa743528a71018a 0x1bc0e584fd0e56))))) (q (q (q (q (w 0x3204003878f0312 0x1e002831b009e 0x165c0618b8d0e69 0x474048804d0d5e) (w 0x1cdc38f827703ea 0x1418d8c81000e 0x29442b38a18809f 0x9dc08e8091090e)) (q (w 0x62618d80590e12 0x7d412c80c31769 0xa7410587210b2e 0x15e45f487208383) (w 0x10140e081d387aa 0x62413b811d14e2 0x1418d8c81000e 0x24463b404f809e))) (q (q (w 0x9dc08e81898f1e 0x13c39587130ad6 0x121a003c007000a 0x151461e404f8122) (w 0x1400381c185ae 0x1d3c1ea819c800f 0xc6c13b8c81023a 0x143a0874d033b)) (q (w 0x151417f41d5800e 0x1c18d81d501a2 0x1ab46364007800a 0xa74062841d11ca) (w 0x1e54372819a83ab 0x21412c80728337 0x174435e4249954e 0x239c32083550b72)))) (q (q (q (w 0x93c28886230dde 0x11ec39c8b3b09fa 0xfac2f781450cba 0x1cac39980591766) (w 0x9ac39686d70e6e 0xb361e18a7084f3 0xb8c3db81d50d5e 0x1ebc5d98b310902)) (q (w 0x9e43ce86e90f1a 0x756135830d023a 0x3fc080808f0579 0x10f217fc9eb037a) (w 0x165428882f50c3a 0xc261ea85fd0c82 0x16e440382ff14ed 0xa7427e85790612))) (q (q (w 0x17240378bb30f62 0xf54127826504c2 0x327a184c30d023a 0x190401d8807059a) (w 0xb8c23d839711fe 0x2cc42f781450902 0xb3613580f9061a 0x12741668bb30f61)) (q (w 0x4741ea82790612 0x1272166c1d5061a 0x17243d08309849e 0x1baa18cc7951766) (w 0x1b945d985c90612 0x9e41ea8319059a 0xb360ea830d023a 0xec470848f015d)))))) (q (q (q (q (q (w 0x23fc127829d09fa 0x5142e4847b0f1e 0xb343c488c50bde 0xc3408e827903aa) (w 0x31dc3db40af84d6 0x56c041809b0ec2 0x5b42de41d58e3e 0x32c42f85490a66)) (q (w 0x7d416086fd0b62 0xca4259812082db 0x194c2fe84310a4a 0x77c236866e8243) (w 0x10ba13cc1d7031a 0x21b42f985090242 0x9ec2b38563100e 0x9e429b852f03c6))) (q (q (w 0x2443d786e90f3a 0x94412a87b7053a 0x9540b682798e3e 0x1edc14e871f0dd2) (w 0x47404887b718ee 0x1c7c2628bb303aa 0x115c39b878d0f5e 0x5b60028007015e)) (q (w 0xb9c1da80fb1581 0x142207dca35154e 0x4740488b97060e 0x167441e82c301f6) (w 0x18fc1a884ef0b72 0x14543f087dd0c82 0x2e6439c84fd0dde 0x1b5c39580590e12)))) (q (q (q (w 0x1c057826b0e5a 0x301207dc16d000a 0x48c29989830012 0x16c40b981770ac6) (w 0x2606282c1120a 0xec5e4842b0b29 0x24402785990bee 0xc141a6404f83ea)) (q (w 0x268406082db0076 0xffc1b1806506f2 0x17dc178861883ab 0xd442ca89810c46) (w 0x101427e808503aa 0x167c34c807501ba 0x2d1c23841d587aa 0x5ae0b5826b03ce))) (q (q (w 0x5ac1ae835708a5 0x75404180c1021e 0x74c042845700ea 0x1c842cf8699053a) (w 0x74c2028a9907aa 0x1c6c3908bb3053a 0x93c33c856b04b2 0x2bc07d8249023a)) (q (w 0x1c135816d000a 0x127402787208183 0x624389404f87aa 0x92408e80c1009e) (w 0x2bc135816d01f6 0xd2057c005000e 0x28d201ac749098a 0x1d82060c3b506a2))))) (q (q (q (q (w 0x1d34039815b0136 0x122c33f40738e16 0x17cc4918bc90542 0x15942b182ed0b4a) (w 0x2d6c4c189a30fee 0x3ee04883d5018a 0x54c2f985490579 0xb6a087c1f5085e)) (q (w 0x43c31282eb06ae 0xf54151848b0a5e 0x1a7412e825304b6 0x43e36c874301f6) (w 0x32c00682f506c9 0x258c2ca88e90772 0x177420c85111396 0x15e431c85650bea))) (q (q (w 0x2441ea81f509a2 0xec0a4400d89fa 0x1e41a583fd05ba 0xb6418a83590846) (w 0x3ec34e80dd021e 0x1c2c36c87430e9a 0x1d3c27e800d084a 0x7d4039811d07aa)) (q (w 0x1413580350e16 0x1d3439187430db2 0x2bc3a080070e92 0x8340948054801b) (w 0xd62e48b2d05ae 0x1ebc00280559766 0x1a3a039c00d000e 0x31407687f70182)))) (q (q (q (w 0x2e02057caa7079a 0x10bc1f485fd0b72 0xe041e684050786 0x2bc35787b7053a) (w 0x2a9c10f89870106 0x2be38f80050e6e 0x175c350836f1341 0x46c0918537007e)) (q (w 0x2420d841703c6 0x1ab412a817302ee 0xf0416384c503e2 0x31414d804d1306) (w 0x9e441a40098122 0xd34099803b0e5e 0xb8c241835d08ee 0x1edc14e871f0122))) (q (q (w 0x1341e18380809b 0x2435784c51766 0x1e741f780af023a 0x1c3d787370dd2) (w 0x1e3403980050e3e 0x1543994009801a 0x141440382fe809b 0x2f24523885b0bfa)) (q (w 0x1aaa02ac29d07aa 0x154202841d0702 0x2ecc3ca86e50f62 0x1c026803500de) (w 0x136002830d023a 0x1402680351189 0x136004800d000e 0x216c2fe848f0045))))))) (q (q (q (q (q (q (w 0x8e14e8bc90e4a 0x101420e83810d31 0x21f4390811d0046 0x184438487150e36) (w 0x101422187dc8047 0xf344c383710de2 0x2f22039caa7043e 0x2be04883d5064e)) (q (w 0x2443df83810415 0x30c16b83fe8183 0x2bc20282590182 0x8c12c8073023a) (w 0x34004804d000e 0x13ec2a84023800a 0xf344c385150106 0x145a057caa7043e))) (q (q (w 0x4f416f815507b2 0x172c2ec857b0712 0x2c06586090a66 0x24426789cb172e) (w 0x21cc3e680af023a 0x16c42da856310be 0x13143c7829d1786 0x1cac37087130ad6)) (q (w 0xfbc22b80230f12 0x34004804d000e 0x13140184009800a 0x2e00480070e92) (w 0xf2c04d876100e5 0x1d0400582e7043e 0x24002800d0e9a 0xd341ae83c28047)))) (q (q (q (w 0xee401d869d05ba 0x201c43981011306 0x10145e485fd0be6 0xe0431e404d87aa) (w 0x272c2b185f3085e 0xb5c02683ff0186 0x8c08e83d50122 0x1d043a68723001a)) (q (w 0x14004800b0e16 0x14ec0eb82fc800b 0x1c02004c8190356 0x168c4108283026e) (w 0x964004400b90be 0x168c0fd4009819e 0x69c290400d90be 0x13662284df0047))) (q (q (w 0x19c00a8b750239 0x75c0e880bd02de 0xa745398a77049e 0x22043d181a880e7) (w 0x16c42d985a31096 0xc841c640af853a 0x10c4407802705e6 0x20f432389e11052)) (q (w 0x1cd42d485a30bd6 0x32ac01d80af00e6 0x143bf8aa9019e 0x9e39b87b7053a) (w 0x194c121853d1099 0x101447d8525039a 0x93c538881d1896 0x5bc18d829d14e6))))) (q (q (q (q (w 0xa0450b852480e7 0x16c42d985a31102 0x168c3238c2e8183 0x29dc039871f035e) (w 0x12bc0b780c114e6 0xc6c18084a5095a 0xa740378027147e 0x1ea439b87b7098e)) (q (w 0x122400283130f3a 0x4746208556804f 0x20c44940dd8dae 0x144c1b1845f047e) (w 0x167442587cd07e2 0xc942fe85f30bee 0x147c34b86170862 0x102c3ee83e107ba))) (q (q (w 0x182c1a981e281f7 0x1f34218851308fe 0x3ec328864d107a 0x102c3ee83dd098e) (w 0x20f434b843081f7 0xb0c2d985b71102 0xaa41ee83e101f6 0x2e6454087dd054e)) (q (w 0x1cb420580170e12 0x3ee39884fd0dae 0x13042778c3f076d 0x1c2408e8c410122) (w 0x20434d410f9732 0x1c24087842110a6 0x3ec394831b002e 0x1224002873909fa)))) (q (q (q (w 0x6e4410410f804e 0x141c2d385390012 0x260fa84ad02de 0x208428381510e01) (w 0x201c2ce853d1032 0xb4c14c829703ea 0x278418780088237 0x1bc244811b0bda)) (q (w 0xb0c00585b08013 0x2faa005c2590356 0x53c0f086710096 0x145c1f085770246) (w 0x190420484070c16 0x2c0eb811b0012 0x96416982970532 0x1bc00b872103ea))) (q (q (w 0x305c3d086eb098e 0x1418987810f56 0x2608780270912 0x63c4ef82650231) (w 0x2bc5408715004a 0x32ac42387450972 0xa7427e80cf0816 0x16c422f86808017)) (q (w 0x1c4412c8bc30756 0x12e14e84fd0ef2 0x5c0258bef0015 0x9c24480050012) (w 0x30c1694009821e 0xdfc2108c3d0416 0x2e12c804f023a 0x165c39289470239)))))) (q (q (q (q (q (w 0x30c2008901080a 0x1484329853d0502 0x2c390899f053a 0x12b4257801702de) (w 0x2451f831b094a 0x141898027021e 0x201c0eb86f48013 0x12e4329816f0032)) (q (w 0x1bc14e84fd140a 0x168c32380228017 0x4ec0f788150352 0x984127829d0dc2) (w 0x1e34133868504ca 0x212c1a084ac8047 0x29dc50a85b102de 0xec0e686f6804f))) (q (q (w 0x1392025c4ad069e 0x14f43158647009a 0x1362f685e91096 0x13411b830f0095) (w 0x9c04c80750142 0x1a14011811d06d2 0x93c130826704ca 0x13f43c186e10626)) (q (w 0x2c4638411053a 0x1ad403787450e26 0x143c384c70ee6 0x24395878d0f1e) (w 0x11f430b40238912 0x1f3429085131782 0x16cc2da85a31102 0x103c0118a730b62)))) (q (q (q (w 0x1dcc35a800b0822 0xa743c684fd0912 0x1e1c263872b0f1e 0x15aa005c0050012) (w 0x5bc0608a7300e6 0x12942568301095e 0x1bc0058a3f0636 0x1e1c3c784c7053a)) (q (w 0x1418980090e56 0x2e0028c290013 0x8e002800917bd 0xbe404684d10335) (w 0x31dc54085b30196 0x2f0c3a283ab093a 0x5c52e81f504b2 0x2c14e802309fa))) (q (q (w 0x309c0028009170a 0x1d3c004c0050012 0x8e20a860a8017 0x1c2c16e8c910239) (w 0x165c5668abf128e 0xc6c34e83630076 0xf8c0628c3d0d1a 0x1411587230186)) (q (w 0x9450740278012 0xa0c4c4851f011a 0x17ac32380fd01fe 0x18b431388070a7a) (w 0x462012c40b0c5e 0x144c016c02d04b6 0x226c3e682831312 0x12e2b285670b4a))))) (q (q (q (q (w 0x14f4141816f0931 0x136205851f0ca6 0x2b5c141802d1311 0x17cc2ce853d1096) (w 0x23bc151829f0bfa 0x185a016c40b03ea 0x10c4217832905e6 0x3fc01d804d005a)) (q (w 0x139c23184590096 0xa7c1518367004a 0x1c2c0fa88ef089e 0x1d0c36c840b002e) (w 0x1bc26184fd0e46 0x147a012c747098e 0xa0c20285a30c8e 0x5c38581f515a6))) (q (q (w 0x12b4252816f095e 0x9c012873f0636 0x2c27e87230626 0x14004822b0e9a) (w 0x2082004c0090e82 0x3b4001400b826e 0x1b5c396867b181a 0x228416d40258e6e)) (q (w 0x23745e4402786b6 0x159405a878c805b 0xdea025c29d0f8e 0x2d42fa8829079a) (w 0x1cdc14e877f0f1a 0x26c5d48a5a809b 0x316c11e404f85f6 0x2c29740738fde)))) (q (q (q (w 0x1cc04686150b22 0x249c160400b819a 0x1134225852080eb 0x2be00b872a8143) (w 0x20f441483cd009d 0x277c154800a8183 0x2e2db859b057e 0x1cb400180c10cf5)) (q (w 0x1cac05787090dae 0x2c41e82170e6e 0x1cb439486c70aa6 0x1cc405787090dae) (w 0x30f2005c0c30e6e 0x30c00580c185ae 0x14e4039400b970a 0x3f43df85670552))) (q (q (w 0xfcc50d882880e7 0x15942b1889b0be6 0xb8408140c58816 0xec1de834b01db) (w 0x15a422980c501fe 0x1cb401280730106 0x66439587370dae 0x2bc5cc800b0e12)) (q (w 0x1ce439b8b850e62 0xe4a012c0050012 0x214c039ca8109f6 0x1ce42e682290416) (w 0x1f8c01641038636 0x1cac081811d1396 0x2e6400580250e52 0x2e1439c80af0e12)))))))) (q (q (q (q (q (q (w 0x2e00480050e6e 0x9b2012c0170f1d 0xec04183bd0ad2 0x305c07c8c0701fa) (w 0x1fbc22f8390815f 0x40e29c87cd10ce 0xbec11388931251 0xbf40f781030106)) (q (w 0x1f342d882c303ae 0x1e842b385630a76 0x131c03782590dd6 0x40e14c82970f56) (w 0xec18b83590695 0x2be07c8c07015e 0x2bc2b1810311c5 0x943908259182e))) (q (q (w 0x1dc08e40af9852 0x305c3c7873b015e 0x9439082590f02 0x14004800b0f6e) (w 0x2be061870c804b 0x1e3c01d86ad01fd 0x1ac40618405015a 0x1e842e6822909ae)) (q (w 0x272a081c31b0dd6 0x1c8412c8a4d0dce 0x16e4403859d002e 0x4743c7802d0bfa) (w 0x1edc0128c290206 0x960058009000a 0xd44081c7cf05b5 0x2e0421882e10ad2)))) (q (q (q (w 0x16cc2fa803b077a 0x2d42a0871f0106 0x9414e804d0096 0x12e3bf80090016) (w 0x25bc127835f0d1d 0x2d42d9856514e6 0x1363bf80cf053a 0x63c190836b0a49)) (q (w 0x220412a82510032 0x14ac165884512ee 0x1c7c40980910aca 0x33c025811d009a) (w 0x1dfc3c68179098e 0x2400286e90f52 0x12240058025053a 0x29fc11181308033))) (q (q (w 0xa040b782fb012a 0x29a42d8803b0b46 0x1ad4250824f14e6 0x12e14e80170ee6) (w 0x14c25c818f03c5 0x29dc41484310a1e 0x150405a85b30bea 0x1c4438a86d50816)) (q (w 0x99412c82611716 0xfdc218404d853a 0x176c1f083dd0c4a 0x8fc01f845f0c12) (w 0x16c442f85630202 0x220405085b7107a 0x14e14e8a730b66 0x33e1da893905b5))))) (q (q (q (q (w 0x40411f8053008d 0x29cc2d8885f0ac6 0x11f42ed40478196 0xbec0ca88930c4a) (w 0x11c041808d0c12 0x220405085b7107a 0x2d438886df0ef2 0x181c0268a730b66)) (q (w 0x9b2023c29d01f2 0x5bc2b483bd06da 0xa040418a7d0076 0x2d402387bf01fe) (w 0x16c42d985630b46 0x181c14e804d14e6 0x114c081404781f2 0xef4026c56905c2))) (q (q (w 0xcac01d80830d0a 0x1c4c2b58a690a56 0x12c02387730d6a 0x181c037829d0032) (w 0x3e4002800b004a 0x2d42d940478012 0x309c00b8a5d1786 0x140238bdf1866)) (q (w 0x2c012829d0012 0x99c1af8684808f 0x2542ef404b849e 0x1a1414085a102de) (w 0xec04180890b46 0x29cc534852b0b62 0x5c3b986b50096 0xc940d3404b853a)))) (q (q (q (w 0x102c49b87251056 0x96413087110daa 0x14e1ea829d04ca 0x1dd43888bf30025) (w 0xf54029851b0dbe 0x1c4c2b5830a8027 0x6402580130ee6 0x181c03780090912)) (q (w 0x3e4002800b004a 0x2972009c047023a 0x309c205801717d2 0x4740098bdf1866) (w 0x9414e8005008e 0x17e45ba40138016 0x135c03383930ae6 0x187a00cc31b0452))) (q (q (w 0x30c07e853b00c2 0x80409f8130808f 0x1bca025c2470496 0x224347804b0b42) (w 0x6408e80470106 0x14e060831b1486 0x304435689c10159 0x1ba43ce85cd0d5e)) (q (w 0x14dc28440ad8186 0x29dc257818f0a4a 0x21b42d885f30956 0x954128816f1102) (w 0xb1c2b285670ac6 0x47404889cb0f7e 0x30c029871f015a 0x131c18d806f0182)))))) (q (q (q (w 0x1ba43d48bdf0f1a 0x1efa029c29d0f3a 0x11c61e40ad815e 0x1a32057c08300ca) (w 0x11c08080b58076 0x16841388130808f 0x158c02380890d0a 0x12c1278a730b62)) (q (w 0x5c00c811d015e 0x6618d8a43053a 0x135c12c840500e5 0x11e18d82290c22) (w 0x12e07e80c314a1 0x63c00080cb0501 0x23c0fc86490b1e 0x14f453b8c450096))) (q (q (w 0xb42fe85b9100e 0x15ac38a86d510fa 0xa74132825904c2 0x2d2000c31b0912) (w 0x1c4c4e589630186 0x16dc2b1883d005a 0x4740008a730b62 0xa740d98019008e)) (w 0x2c012801300a6 0xc0050012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058448178758033439),(1,164713282907300581937537245383196120678425),(2,15503671327),(3,129208119935007),(4,12483190815),(5,102258943934495),(6,8377068488243220769338017951662106),(8,103375185313602399407587400),(9,119859250208799),(10,284754017687187867269845041178),(11,126456119107681),(13,129757942775889),(14,109962371203209),(15,128658296782878),(16,69288159443515199456957111334787563537),(17,20771641865699894035115444214281109538),(18,102262903414815),(19,968390481808597134),(21,32040223946949318993838107),(22,12987566294208600612951),(23,247603725368623709387250311174),(24,127005874454574),(25,12618117929805699014681),(26,70730683829608445791035506),(33,1712192),(35,4766908539581827528333639811604540),(37,708167898612782921516478357526),(38,71032324898611607674929266),(39,7969961800084409753714),(40,12215115830),(41,569518611372125340460110012447),(42,170161290062386627125557257337437411360799),(43,981870484969185307),(44,127006075985978),(45,7674638264414590042248),(46,102816082641016),(54,968376734893424754),(55,1425454),(56,7159938205905548295122350609023005),(58,1000352269497798014158997151778),(59,4340886302836664024722484458938394),(60,14228734150),(61,66497672402373436857565324),(62,124259512541298),(63,127001713975385),(64,37783396492987538466070557),(66,14564114486),(74,100617059385513),(75,10589070662788589477910),(80,208915598712892),(83,129208119910514),(85,6369444173129812637842476311650351),(86,53339715418759916315509633704402346006),(88,20106885871129542798877226544669319193),(91,1058466321506164911),(92,127007821758663),(93,118210050777247),(94,1035947773344825441),(98,86748360332910008484978714),(100,981870488727281691),(103,968390481808662678),(104,1058466318552809536),(105,8670789456647290773568),(107,64683139704580399499280409),(110,4340896206659468125182211444662330),(116,15167873138),(117,1058472919649804373),(118,1058464124160794823),(119,37782510941179011878084630),(120,53337808894540999463727531069351870479),(121,940939013525403961419945697309),(123,36574249231378683204780061),(125,38219077716524194627300290275234553914),(130,11437526309087280939033),(137,1040432129304018990),(142,1753174),(144,4817131121846527992575238000453777203944292386),(145,14905419600110310195234),(146,1058464123690893486),(149,164379270135814),(150,1053951176133042191),(151,14362312793),(152,12081004712),(154,276895188119542529707702894009510433681369394770706466),(160,127005338443918),(163,12550856818),(165,8671005645374336917646),(166,129207314866330),(171,111829918476949987696984103),(175,124258908258418),(176,846779544954421390),(177,16443449533),(178,95668115750942),(180,129205167054968),(186,8633913962000344662043),(188,14630715485),(189,10994736881380184383498),(190,102815948431406),(191,102816082419832),(193,1058448727105191982),(195,68613440133636077340803186),(200,1040451924003102874),(201,102815746965618),(203,386577386038335467288713041540026365878298),(206,581901642010723114381073981504),(207,1040432131183132718),(208,128452353101016640017219596),(209,15168135282),(210,1058448728715903022),(213,2398328957551734112270),(214,127008022847647),(215,52174531574135881825906638357912756270),(216,113643491624268673533354039),(218,129204361732262),(224,129208120205426),(228,8671010166566217441430),(229,129207314743453),(231,8154447287109207810198),(233,450646748549109799296241770556),(242,1035930730847658157),(243,8634121175972521042089),(244,11879456814),(245,103916131229846),(246,31738066224962816346259490),(251,17531416866987304116371462),(254,6899906540717217235110),(255,711652310518538270),(258,102816485367922),(259,1277980),(261,12483526717),(262,12282388594),(263,12550824050),(265,8782565635006407006921443971874822),(266,8671005660764881961024),(269,1058466322378703002),(270,14020966716625669070901),(272,53173886630980263990690773802546552862),(273,115461137539186),(274,134155586650226),(275,134154512908402),(276,1058466323384975474),(277,15705358400),(278,127008022667406),(279,1040449723167924288),(282,129208120270962),(292,571996610391573586907226447931),(303,1441187618846318617),(305,215421213946507966182945185807),(308,2028399433919380983149711151349784),(309,15705333875),(311,7933059316282608001174),(315,129208120205527),(325,842273747243450525),(338,3549773284930045095105665733976090),(344,1058448728514576498),(345,14295916658),(347,15435563055),(349,581888342202947987820316647455),(354,995415378846384278),(356,102811988394045),(359,2332739578539458082276755523690530),(360,36573585072016539659739153),(361,36574249087246450819522586),(363,14698569842),(365,14228750536),(370,127008761372873),(381,14430134386),(385,3394610782210705539086),(390,127008291610807),(392,12765628834200420605963),(393,15436898419),(398,120408268595264),(399,8670947113973417213976),(401,1040432681274720302),(408,120960977658043),(409,129208120172658),(410,121510599155912),(413,124259109585010),(414,127558181560496),(415,129207314808974),(437,32947139636544433371283490),(438,15772262570),(440,15503909019),(441,1585386925266173968),(443,1589803657770450986),(446,120410080764018),(448,120960977182834),(449,103366643630194),(450,134153036587122),(453,127008022577175),(455,29319698144469983294963734),(457,134154848264306),(460,56220658944749553590943799),(463,134705946779861),(464,19647110851797799667941390),(465,1585320400987488281),(466,34759015656393339046174742),(468,1035913683047817277),(472,37783396492984790827851801),(474,119311441690777),(478,118210788769934),(479,968389382297403545),(484,517281375679174862666744349356132724326417),(488,129205167038621),(508,299610809352798466244438581279),(509,55917431388194360284160059),(518,12765849526525684760635),(521,1837526379173314600),(531,127008761045161),(533,23596129642475155042909435547246583830),(534,1666451723256750181),(538,8671010164367127068786),(540,194620672491619),(541,767611684168065468537604784168),(543,1099006964489633906),(544,15705358563),(546,1032495794575179479632694444058),(548,247616118444883924500302872582),(552,8671010142375350845554),(553,1736913),(554,995413729243398294),(557,1053944578527313966),(560,11585253399457786454071),(562,4464575984432851640345),(563,97318255845422),(565,120960977428594),(566,8633895978397020291217),(570,1099007517198532722),(579,1042382087327481035551121268758),(581,123617129618052973334986786),(584,995410978652020850),(585,119852807954519),(587,129207314784426),(588,1035927981598785678),(589,4746383463504526401794694638403639),(590,37783396492985339442847800),(596,309521584070576447957808717883),(603,37782510941179012280967224),(605,103366643654770),(606,3210102802481504575514),(607,14430150809),(612,15772385499),(615,36573216069578322816000014),(617,13873000950870357991480),(619,990912328974811250),(620,1022612221130992629449635618845),(622,86446866914381592246206495),(625,963870386419859479),(628,1585393527033741392),(630,6936818041063652671602),(631,103670001262959567227592760),(632,118761685508210),(633,1053945128820097138),(634,120960977199218),(636,1058473471284396146),(641,127008022913138),(645,128657290354802),(646,436943330768375441550184389349291197915186),(652,1040449722094108817),(653,37782510941183410327478328),(654,127008022716530),(657,124259243876466),(660,8597025012095827361942),(662,34712057819312087065533747433459632737751801389090),(663,14315123789751604543522),(665,222653386407942),(667,15089887040847405711394),(670,3547451),(671,37782916774058281973399612),(673,14161477815),(674,129208119681138),(675,8375664083211111284851),(677,37783396492990289057341496),(682,3514649),(683,2535600816706494325583344736854050),(684,15704457263),(685,4612172457769041354800),(686,118761685926041),(687,3514653),(688,3547421),(689,3383583),(692,968391028141899890),(693,12214599737),(695,529893347551166240492519604253),(696,100616455315570),(698,1769969634775760968),(699,1824012830304206920),(700,37783396492990289057349692),(704,37783396411919996394340381),(705,215511393419310),(706,3383599),(707,14942272545964605792262),(708,32040223946949318993838090),(709,1950089428668399638),(713,128658297241686),(714,1585333595798167632),(715,986399382491603098),(718,3547447),(719,37783396492990288788676637),(721,3383611),(725,1053908841110855786),(727,995410979054829682),(732,3547457),(733,3187043),(735,119854821253149),(736,37783211994004011390222378),(737,3187015),(740,127005942538415),(742,1058466323385000050),(743,11806974655895244832814),(746,981870486714253360),(749,4464580488581832212536),(751,1058444880223993998),(752,36272091640008665385730100),(754,11879686190),(755,3394610782210705539094),(765,11585118278274758623261),(767,981870487116668955),(768,1441187618846343197),(773,299613227610234533879222730786),(774,1042411407431183614644270325782),(778,14351814606019314769930),(779,4021867635813772754988),(781,284755831075917288663650066470),(784,1053945129088696474),(787,3383667),(788,3416435),(792,103367400765086945107173401),(794,117657945710681),(797,37783396443450693088903193),(798,85768417288256),(801,12550840477),(802,37783396492990289057341500),(805,69823362131476081516896302),(810,173179591688272),(812,1062978719843835950),(816,1823983689890258959),(819,842274846687944858),(822,12081045679),(825,56826809262115181792102282274938617926),(827,1058470170803527726),(835,1040451924674093198),(838,129207314366606),(847,14942272559708702466054),(848,15052993577442018517068),(851,14315123814493300858897),(869,128653464035358),(873,37783211944467164335374365),(877,6715326462154775167006),(878,1441280536102748266),(886,114362498277535),(887,37783396492985339442855992),(892,1414163272303001611),(893,27808651550416138681237526),(894,34759015660898587941142554),(895,309521584070616983103435628603),(897,114859537981668596111482906),(899,3911169165216524091398),(907,8634112154476527411223),(914,37783396461465091665748028),(915,963872582959571002),(919,3209985700643714883598),(922,11585374999400195514394),(933,539787800921775141481546784828),(944,12215058489),(948,120409074098346),(988,571996609764109550677863374870),(991,2398346976348290105366),(992,126454038577241),(994,96768433053742),(996,12617998487),(998,3449209),(1000,36573216069575573567225887),(1001,8596979942010934272056),(1005,34760196396652087829258262),(1006,4464634536726975152184),(1008,4464634536726706651192),(1009,2892063),(1011,104881067035475740862144538),(1012,71946777714159531832689697108019986472),(1014,2892091),(1016,12617998506),(1018,4464634531777360625712),(1027,3547423),(1031,14020088509750865256508),(1037,1040440377856114857),(1038,15772377239),(1039,968374535870169230),(1040,11437526296992653131814),(1042,11806479192865622130736),(1043,1414215499172503594),(1044,1585335794821455960),(1051,128657491804302),(1052,4612172460518827057181),(1054,3514721),(1061,3383643),(1066,37783211917454912755327005),(1067,29319845686888028321480733),(1070,87420771762222),(1071,3383607),(1072,4464634531777360658488),(1073,2629943),(1074,2398324453952576495638),(1076,2810167),(1081,3383639),(1082,309521584070549423609117614102),(1086,117659958714422),(1088,3416445),(1089,10671480878),(1095,12282405017),(1097,945838393240854617),(1098,1441251946517766192),(1101,3416411),(1105,12765664863547799822362),(1106,127006881996969),(1107,711654507394080798),(1110,85766269542459),(1114,2398328957551734079502),(1115,123617277192009961460531234),(1116,981870487116439579),(1119,102816686727321),(1120,4612122915974116999197),(1121,15704260655),(1123,14631010397),(1124,129206173802669),(1125,1441187618644942865),(1128,4612208495362153349176),(1129,37783211917445566571151389),(1131,129206173704365),(1133,10201276503),(1134,15772377181),(1135,102816753819802),(1139,4464634536726975143992),(1144,86869271273502),(1145,128649974456375),(1147,13651153631026661179442),(1148,4464580488031405129753),(1149,126458200146062),(1152,986400482137440410),(1153,83567246254135),(1155,87421510402094),(1158,11806461178466844139537),(1159,127008022642771),(1162,981872140209569820),(1163,819742001720664094),(1165,120410953302203),(1166,120960977617083),(1167,103915594293390),(1169,11585073225236054728730),(1173,87421577265242),(1175,1040455769877454919),(1177,15772434637),(1179,37782510941183410327478320),(1186,114362766712991),(1188,120410617782426),(1190,12416557208),(1193,127008761061542),(1196,259998238514953939953316651042),(1197,1562782060006227994),(1201,1288077325875011598),(1206,3579078226246335963158),(1211,3394610777814538117142),(1219,127008023134358),(1220,12765709902292852490266),(1224,4464548965583463874585),(1230,126456051449903),(1231,819723859510845494),(1232,3247018815222519611406),(1234,127008761110697),(1236,2398324453952576544793),(1237,4612208495364301086808),(1239,13557268573),(1241,128655074705455),(1244,6530440166308080459798),(1245,37783396492986988307603485),(1246,127000640020519),(1248,157239759593498),(1249,96768432914478),(1253,1288077325875011610),(1255,100066161795102),(1259,124829265238709666251997271),(1260,3579082731499056414794),(1263,1441220608355999797),(1265,7708093146764150929878369727389722),(1267,8597218666330316988586),(1269,117269494144196338226946082),(1271,386275075653531635507761176635),(1273,37783396492986988710199325),(1282,14020088512500852293692),(1284,118761685926043),(1286,534850550051423518200377278608),(1289,103916131229862),(1298,968389381022015641),(1301,14564376781),(1302,118761685827735),(1303,126456319918127),(1304,9530122315),(1305,1067457027952148576),(1306,1040451924875935949),(1312,113652309244507546731610189),(1316,2535600811265774694448609651712017),(1318,1441218405574606903),(1319,819740898450939932),(1322,16443408573),(1324,102816485294234),(1326,128658296979510),(1336,14765744330),(1337,1441220604597854264),(1339,1441220604597854256),(1341,102816619479190),(1342,8043600154838469697559),(1344,4612208486566060326968),(1345,37783396492990288990240824),(1348,1693453525650997364),(1352,1058449279075868826),(1353,127558852821207),(1357,120407194804366),(1358,14362542169),(1363,15503917271),(1364,119854821285981),(1369,129206576586950),(1370,15772262598),(1381,1040455772025569454),(1383,127008761372838),(1384,1040455773166420142),(1387,11437499272096421175334),(1392,87421442850832),(1394,11585118260682304167978),(1395,4464634536726974890009),(1398,129207784399021),(1401,68725718605888),(1404,15436021807),(1406,120410080772283),(1407,87421442588700),(1415,87421577068602),(1418,981886983817895994),(1421,119857237205085),(1427,4612208486566060294173),(1428,129207784300717),(1431,96768164479022),(1434,981871586695684126),(1436,96768433111086),(1438,1058472916629209118),(1439,128657491828878),(1442,115459191160925),(1452,101167352111263),(1465,11879653422),(1466,118209849516210),(1469,11437499272096421175318),(1470,8375664084311025746090),(1471,15705358383),(1474,128658297012282),(1480,1035926881885814886),(1483,11437373169657520111647),(1484,102266795671609),(1486,711652309981650974),(1487,129207784317098),(1488,777516413555760094553181634604),(1490,2398328957001978265617),(1492,14497276083),(1494,93469830922286),(1499,819738700904136727),(1500,15436054575),(1502,842268248410013742),(1504,1414190210337841178),(1505,11806479223652350386231),(1508,1585333595798208599),(1509,15703998511),(1511,1044962122311065646),(1512,1040432130646196270),(1516,819734301381173264),(1517,13023946287331674546193),(1518,11806735941475494232111),(1519,15705358456),(1520,981863890114289680),(1524,36573585126071831024336951),(1530,11843201539279130247199),(1531,26296534905579585715617823),(1534,111829881506892948957519927),(1535,1053962166686457949),(1540,126454440779806),(1543,83571206004825),(1544,85769960824925),(1545,1058470171944370350),(1552,1012665177679242374300435759121),(1553,126454038126616),(1555,15705358432),(1556,15705358460),(1560,128658296766492),(1561,128658297274458),(1566,129207314825370),(1567,129207313866835),(1571,118210050850999),(1574,1035946124346056878),(1576,4612208489316584456252),(1577,116010759012502),(1578,103366643867802),(1580,1058448729051619482),(1583,114362498146449),(1593,127005338452137),(1595,37783174906860530037088278),(1600,15503802569),(1606,129205167022126),(1608,3210102802481504575502),(1609,1040432681274695833),(1611,119857371389982),(1613,9039449585005080805432),(1616,12987070844371909402653),(1619,12618009843414642122777),(1627,711652308370792478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207408e812508a9 0x1324202805505ae 0x131c3c886e30f0e 0x4c029800100de) (w 0x14004800b004a 0xf5438b80ac8003 0x1f45e18259023a 0x1104613801714ba)) (q (w 0x1407c80530002 0x4c0058025053a 0x2e3a780018012 0x102c0778a3112ed) (w 0xef4026867c8027 0x8540098083010e 0x4c1fc811c8027 0x1c8c20580170e16))) (q (q (w 0x1d3400587410e7e 0x8ac0048001000a 0x23ea005c0050002 0x1a3418d839f0726) (w 0x34419f845301a2 0x2c00280010012 0x600280010456 0x10ba002c7e30095)) (q (w 0x12004c9a1187e 0x1618d802d07aa 0x139c3c084fd0efd 0xed451680ce8017) (w 0x412009c2db05c2 0x1c1c5fe40198266 0xe9c11340258126 0x13608286828097)))) (q (q (q (w 0x28d418a833909ad 0x1561ea855680a7 0x2a039c3d50b3d 0x1572005c1f517fa) (w 0x2a9c3e040ad86fe 0x1a5416740af879a 0x251403740b58d46 0x32e1a886548183)) (q (w 0x97428b845f15ad 0x167434887ab0f6e 0x33e2fb87cd0bfa 0x34634886310f01) (w 0x144a057c0af1539 0x7d427e8ad702ae 0x3e609f806e81df 0x1ba081c1b30309))) (q (q (w 0x734037410f828a 0x46e0e3806e8233 0x1ba094c91f00dd 0x12640374137914a) (w 0x4f60d98aca8277 0x1ba09fc1b315a1 0x2d6403741459652 0x546376806e8293)) (q (w 0x1ba02dc05b00dd 0x6cc21f415396fa 0x55e213806e82ab 0x304a0adc1b31899) (w 0x254037416b8366 0x5b662c806e812b 0x18820b9c4ed00dd 0x6cc27941778366))))) (q (q (q (q (w 0x6262ef806e830b 0x1ba0c7c9e700dd 0x31cc03741959522 0x66e0fe806e8333) (w 0x1ba0d3c31d00dd 0x19b403741a99926 0x71e158806e8373 0x1ba0b4c16900dd)) (q (w 0x174037417f82fe 0x7362e4806e80bb 0x1ba0dac1b500dd 0x79403741d1854a) (w 0x786236806e83ab 0x1ba0f1c22f00dd 0x6cc0b240bb8176 0x6b60d6806e82cb))) (q (q (w 0x1ba0f2c1b30869 0x2dc03741f188a2 0x5060a0806e816f 0x1ba0c3c18700dd) (w 0x79c037414b8296 0x4960d9812483cf 0x1ba0fcc22100dd 0x72403741fb8576)) (q (w 0x4b60d9812c8393 0x1ba01ac03500dd 0x2ff411a400d801a 0x26f4082406f886e) (w 0x20f401641b38066 0x80634f812283fb 0x12940b784af0b81 0x2a0210ac31b095a)))) (q (q (q (w 0x85e368829d192e 0x7d418988f1042a 0x1aec35c86d1053a 0x87e0008233139e) (w 0x20f4023802d0239 0x273c3678a730b6e 0x435d86b9053a 0x13a023c0010d86)) (q (w 0x185c3498bc10186 0x220429284d90652 0xf8427d86bf0b46 0x16c42d983cd07ba) (w 0x12dc28d8a810db6 0x1b044e7848914e6 0xa7436789910cea 0x11c64b86bb0d86))) (q (q (w 0x87c00086b90da2 0x42448140478466 0x20c0618906809f 0x8865bd800d043f) (w 0x2b9a009c5690025 0x1a74084867d0ec2 0x102c11984fd1376 0x30425180e8845f)) (q (w 0x29448380430276 0x82c01040439106 0x42432f869d00ae 0x117c082867d021a) (w 0x69c39f87230a2e 0xf2432f40e9898e 0x43434e80570416 0x1f3407487610212)))))) (q (q (q (q (q (w 0x15842ce853d1102 0x2f242fe85f50bee 0x8bc021811d07aa 0x131c0d3873f0816) (w 0x1d1c02384890466 0x10e391874f0e82 0x182a02bc1090ec1 0x13fc219851706a6)) (q (w 0x42c5448c0f0ce2 0xa5c2f986370212 0xb4c006820b0532 0x8cc05289070186) (w 0x7d4375888304b2 0x87c169400d8e72 0x96435888ad074a 0xe8c2158bc881d3))) (q (q (w 0x42434880cf0116 0x3408e812f01d2 0x1eac39c888304b2 0x231c1e681d0801b) (w 0x35407184f1115a 0x220c05289070186 0x16dc0fe88c6819f 0x1ac4456860117d2)) (q (w 0x36434641fd84b2 0x1194058421f9106 0x424348821f0f02 0x33c08e812f03fa) (w 0x96439c87ab001a 0x1a32006c0470086 0x122407d872901c6 0x35410340fb9106)))) (q (q (q (w 0x2941e689071182 0x1174058422f89e2 0x87c33d87290c76 0x1c9c460869b0212) (w 0x1cc407d822f023a 0x34023804304b2 0x854407877881f7 0xc4c0fa84fd01de)) (q (w 0x42422f804c81df 0xb428d88c70ef2 0x4741ea8be90362 0x1f3441e80ef045e) (w 0x16dc42f86271102 0xa742d885b30b6a 0x11c00680fb1786 0x278a006c04304b2))) (q (q (w 0x135c35480c3080a 0x13618d85cd0452 0x20a43e0809f0025 0x474092804d0ef2) (w 0xb428d8778809b 0x131c077804d07aa 0x189c44087cd107a 0x16d42db885f0b46)) (q (w 0x2f0c14e85b10b66 0x11c0068bb9145e 0x19ca006c04304b2 0x21842d8839510e6) (w 0x13612c8a4d17d2 0x241c04fc16f104d 0x4ea077c0a50276 0x2b8204fc68d013e))))) (q (q (q (q (w 0x1a9446385ff0042 0x1dcc39584890212 0x41422f85da81f7 0x27c07d86850c6a) (w 0x131c42e80ef023a 0x16c42d9885f0b46 0x1e1c3c78bc3053a 0x10c12c800d0e56)) (q (w 0x1cd2006c0470466 0x168c483822f0186 0x1edc14e82bf0b62 0x472021c0a50e9a) (w 0x65c21840ef89e2 0x1bf42d4855f107a 0x30c3578c110e6a 0xf3407789070212))) (q (q (w 0x1edc14e879d0dd2 0x4740218903014a 0x8cc02387370f1a 0x74207dc00d0e9a) (w 0x241c08480c31822 0x10c48180fb1106 0x1cdc14e811d014a 0x343a6878d0f6e)) (q (w 0x1c0a021c233008e 0xca408486170192 0x149417983cf11b6 0x1dfc0bc84b71052) (w 0x220441e8883013e 0x16c42d985b70b46 0xa743c68489057e 0x133425240fb8f6e)))) (q (q (q (w 0x496441833f0636 0x27e19f80cb013d 0xd4c53b8c210d41 0x1c401084310b66) (w 0x19bc04f877f0192 0x4243578c11021a 0x1e3424482331106 0x1edc14e879d0dd2)) (q (w 0x74404f80c88043 0x8444181091822 0x3ec481825504a2 0x1e3402382330086) (w 0x1d343db8737053a 0x343d484c7001a 0x113422384e6801b 0x168c23089068043))) (q (q (w 0x29cc63b85b10106 0x3342c44043853a 0x1c60098690808f 0x27e16e830f069d) (w 0x4041dd83f10076 0x17cc40388731096 0x12bc29f40cb8bfa 0x3ee25684a7061e)) (q (w 0x22c2c5419782de 0x34434885e304ae 0x2edc1eb87da842b 0x8a634e81090cfa) (w 0x85a0d3c1a70d75 0x1274368422f91e2 0xf3405681fe846f 0x245c368822f093a))))))) (q (q (q (q (q (q (w 0x1b0c35d82330d9e 0x7fe1ea8236815b 0x245c0ff80ad0239 0x1b0c35d82330d9e) (w 0x10ec08f8ba0815b 0x7fe299857b0afe 0x3400380ad0d71 0x102c2648728815b)) (q (w 0x4241cc822f880a 0x1b4c34d42378e56 0x1ce427e82370416 0x1cac39b87231732) (w 0x4245db42378466 0x1454320859d16f6 0x1d3c08e84fd07aa 0x8cc02b823303c6))) (q (q (w 0x1cc08e40578e9a 0x15c34e81e30e9e 0x8dc006874d0e82 0x87c10a4057815a) (w 0x7d41ea849d0212 0x143424e407384b2 0x474039878f1786 0x1ce12c81f5035a)) (q (w 0x1be408b800f03fd 0x217c2d18ad716f6 0x1cc1058a4d0b62 0x3422b848904b2) (w 0x15c056823703ea 0x13c02187b6801f 0x10c43f681ae809f 0x3ac2ba407390ae)))) (q (q (q (w 0xd542c180c102a2 0x19bc039835106a6 0x30440218903021a 0x1e3402786af0f6e) (w 0x8dc02b800f0f3a 0x2b400684570912 0x6c4099892e801f 0x1f3441083b300de)) (q (w 0x16d442f88730c4e 0x6ec30d404f8b62 0xa5c4f585bb0872 0xda40278a4d0586) (w 0x9640fa84570912 0x14f40558824809f 0x15e14e85b90b3a 0x17cc2ce86270269))) (q (q (w 0x20a414f82a30bfa 0x1d3c39f84fd18a2 0x1b6422b848904ee 0x642037c1f50e86) (w 0x1a74039c31b01b2 0x1d3c37f859f0e7e 0x1d0403f806f023a 0x1d34391800f0912)) (q (w 0x1be00680070d76 0x1ce427e822f0fb9 0x1cdc5cc872b00b2 0x13ac052890e8157) (w 0x30648685b10c4e 0x304338836118bd 0x9241e68437093a 0x7d41198aa705ce))))) (q (q (q (q (w 0x1cc3c040c184b2 0x1e8409781fd009e 0x13e08e878f0dd6 0x15c1d7862f11ed) (w 0x474027849d18ee 0x7d400682590182 0xdda027c00f015a 0x1dfc49b8829036e)) (q (w 0xa745538277079a 0x30606c859680e7 0x125c19e88d70205 0x24ac10d890108d2) (w 0x5ac64080c114e2 0x92060c3ef0636 0x16c431785a30df2 0x7d45398c7700ae))) (q (q (w 0x12d42ad4025853a 0x16ec2bb853713d6 0x10c202bc6030c0a 0x191c53b80d98a5a) (w 0x18b431385b9107a 0x15c21c800b0c5e 0xf4c012825504a2 0x1dfc0bc82cf079e)) (q (w 0x1edc039811d0182 0x13c374879d0f1a 0x8cc05581f5015a 0x1bc00684570912) (w 0x4e4120400b801e 0x15140f8400f8126 0x11d40358224804b 0x13e11a88e709f6)))) (q (q (q (w 0xcec0f785fb15fd 0xb6c171813c80af 0x13c3b0805700df 0x102c41485fd0a7a) (w 0x1d3c39f83d51266 0x47411a87230e82 0x1c59e80250666 0x102c02740578382)) (q (w 0x47439587390e52 0x11d2027c1c10666 0x1454039c4fb0566 0xccc08e83d504b2) (w 0x8ea055c00b001a 0x16e42ce82c30376 0xcec0f780ab0c82 0x1c59e8025046a))) (q (q (w 0x2ae12c800d0016 0x2ac037c93300dd 0x2cf41198025046a 0x2ae006800b000e) (w 0x168c13e81bf0475 0xcec2d881ef10be 0x1e3c037829d1786 0x15c12c804f0156)) (q (w 0x1c59e8025046a 0x13e119800d0016 0x15e14e80731501 0x17cc32380d90581) (w 0x5c410040738b62 0x168c007827d04fe 0xf4c414400f90be 0x94400785f300e6)))))) (q (q (q (q (q (w 0xcec0f7805704aa 0x1edc14e806f070e 0x1d34374879d0f1a 0x13c3bf81790e6e) (w 0xccc08e82350382 0x2c0038b3d004a 0x13e2003c233001a 0x8fa005c13308f6)) (q (w 0x38c483400d90d2 0x965798228801f 0x13e34581090d55 0x116a02bc00111e1) (w 0x220c54d406f9106 0x3dc04f89d88157 0x2ac3948b1506d2 0x424116869b023a))) (q (q (w 0x270a04fc8830e56 0x116c0c581331372 0xa640f640ad800e 0x7d442f82208183) (w 0x228a06cc88304b2 0x1dfc064829b12b6 0x42405586af0b7e 0x22c0068ca681d7)) (q (w 0x10a006c72b0cf6 0x45ef801f04b2 0x2e145bf822b1852 0x11f40264043800e) (w 0x6c41ea841908ba 0xfbc03e811d17d2 0x1f3461380430882 0x16cc44080a10b6a)))) (q (q (q (w 0x2e1414e8bdf1786 0x3de0038c290456 0x20a45e483cd01dd 0x1e9407b8c3317fe) (w 0x16dc41e8c270086 0x30a4000801f1786 0x1c5ef8b850456 0x3de16e815081df)) (q (w 0xd4420c82f5009a 0x13a45f481b107aa 0x11041f7807d023a 0x16d43e68c270086) (w 0x220405085b7107a 0x400f8bc30b66 0x2e1414e8bdf16fe 0x130c0038c290456))) (q (q (w 0x424618404381de 0x30cc41480f3015e 0x20f407784c30086 0x16dc2d1884b1102) (w 0x309c5e185b10b66 0x30a40008bdf003e 0x7e0038b850456 0x472021c8b70825)) (q (w 0x78c2cf873f004a 0x1d04262807f034e 0x1d243a7874d0d76 0x7c00382330e46) (w 0x3dc01940258002 0x47433d84ef06a2 0x27c27e87dd0fc2 0x1ae42628059035a))))) (q (q (q (q (w 0x1ce439b8b990e56 0x400f82330e66 0x10aa019c025000e 0x16545e486910116) (w 0x36408e81090be6 0x6b4074888304b2 0x1363c787b70da2 0x4cc0ba84d308e5)) (q (w 0x1f3456b892304fa 0x16c42da885f0b46 0x9ac000801f14e6 0x1f614e81f5000e) (w 0x8cc03e81ad139d 0x112203ec001003e 0x23dc468832d07b2 0x5d427e8a05093a))) (q (q (w 0x9f437c8021022e 0x189c4408ad71246 0x16cc049885f0b46 0x1c5398c770b62) (w 0x8614e81f50002 0x273c12c80eb1205 0x13403e811d0042 0x94000801f0466)) (q (w 0x1272010c03303ea 0x1ec43d788f300fe 0xcc01084c51186 0x8600f8007004a) (w 0x42433e801908b5 0x212c44080f30d3a 0x17cc2fa859d0a7a 0x1cfc08e88290bfa)))) (q (q (q (w 0x1fc0d3888303c6 0x1d3c3a686bb0e82 0x7c00387230e92 0x6b400f40198002) (w 0x16c44ef81ec804b 0x23e4432885f05e2 0x4cc0c68105001a 0x474045845b015a)) (q (w 0x1a6c084867b004a 0x1ae402c88831182 0x1ce439b8b990e56 0x115c00382330dae) (w 0x3600c8001003e 0x231a012c0cf0f1d 0x4241058be90156 0xbdc06040338f1e))) (q (q (w 0x2cc2ca8a4d04be 0x217c2aa883d0b62 0x41447c88650b36 0x1ba026c08b04b2) (w 0xcc348804d0266 0x1b4403f8025023a 0x1c375878f0f6e 0x84000801f08ae)) (q (w 0xe02012c00d0032 0x1a4c2178033880a 0x146c460883d0d82 0x1b0c539807f0b6e) (w 0x7c11989cf0d9e 0x3401280210002 0x123c572404d8032 0x2a0429283530bc2)))))))) (q (q (q (q (q (q (q (w 0x1ebc3378c110862 0xa741ea83cf07a6 0x16cc44085b10b46 0x16653985b7107a) (w 0x16602c88c1040d 0x1f625883531071 0x16e429b81df14ed 0x22e14e81210d42)) (q (w 0x22c0e88a9b0191 0x1e743748c1100fa 0x9544798a4f17b2 0x43402c825904a2) (w 0x220c14e82330212 0x20c007868280b3 0x54416e83b9194e 0x21cc41e843306a2))) (q (q (w 0x29cc28d85b10b6e 0x47402c8761153a 0x640068025035a 0x8cc003801f0042) (w 0x2a6c3b94059809a 0x220c08486a501e6 0x6cc28b407d8f12 0x1f3403e8a9d0d0a)) (q (w 0x168c439884b1102 0x16c42d985b510be 0x1642b5878d14e6 0x9402681ad023a) (w 0x1c00f8019001a 0xcc355400d8466 0x146c460842f0ef6 0x23cc2db807f107a)))) (q (q (q (w 0x1ccc3d886dd0f5e 0x3426288c30e92 0x7c01080070466 0x93c0d48cb6800f) (w 0x660518112801b 0xba2007c0a3001d 0x6200fc837167e 0x65c00a40199106)) (q (w 0x1c00086b6802b 0x5c010c00700a2 0x436180010d9e 0x7a41b0805a804b) (w 0x744a681150072 0x19c25f80d5049a 0xb8416d89070292 0x7644180a3077a))) (q (q (w 0x1cac39480dd0e71 0x27bc3b940338e6e 0x5201cc78d0f1e 0x5c3db877f06d2) (w 0x35410588c70072 0x47405189070186 0xc4c01281250066 0xf1200ac0210912)) (q (w 0x1a416c8a2507da 0xef400e814905c2 0x28c4838883002a 0x309a00ac021004a) (w 0x82c46383cd03a2 0x2e1403480d5078a 0x2a440f822b0186 0x8400a800f003e))))) (q (q (q (q (w 0x7a00ac0251106 0x3e40c4401d8a16 0x52403485710446 0x13644180a3120e) (w 0x220c026800f0039 0x3e0108015004a 0x84007881d0391 0x540068216802b)) (q (w 0x401886b900ae 0x8400c8021001e 0xfec0e6400d801e 0x11ec01886d100ae) (w 0x84006826b179e 0x435c86cf001e 0x43c006845b1106 0x2cf2006c021001e))) (q (q (w 0x20a43614015809a 0x8340cf8099173a 0x16dc41e86d10d82 0xc435c86d114e6) (w 0x140c08e81cd049e 0x340008015006a 0x54037800f0042 0x3c006810f0002)) (q (w 0x1c64263800d8042 0x5c3c3400f800e 0x3426380158f52 0x2cd4254400f801e) (w 0x6659e82770da2 0x155c2bc88dd0d81 0x6408e86d1053a 0x122459e86c300fe)))) (q (q (q (w 0x1b3c35c86b30d76 0x343658001001e 0x93c2a140018002 0x4743ee80a9130e) (w 0x13f439f85570816 0x122436c874f033a 0x66007807f0002 0x86c61e846f18a5)) (q (w 0xc6c0518c8101c6 0x4007800d02d6 0x9cc01b807a803b 0x2fc1628115129a) (w 0x1a422981431566 0xe6c28c8c530a86 0xb9c55380a9130e 0x9600e8001001e))) (q (q (w 0x16c42e188730021 0xb4416183550d4e 0x2f8434881dd04ce 0x101c463810b0212) (w 0x1e843c082cf06d2 0x122422b800d0dd6 0x9408e801d0002 0x8400c800f00fe)) (q (w 0x1bfc48a874a8023 0x474008829d0b3e 0x122400080250066 0x64007807f003a) (w 0x35c34240118042 0x1e3c14e84fd0212 0x47400887410072 0x122400080250066)))))) (q (q (q (q (q (w 0x1f9a008c021003a 0x274084840d0192 0xda414e82cf015e 0x1ba43c687b71552) (w 0xcc008877f0e9a 0x115c00e8025023a 0x3c01080010912 0x44053800e8023)) (q (w 0x2f2c00640118042 0x99c02740198022 0x1ccc3d8849d0b3e 0x3403f8019098a) (w 0x1564000800f0022 0x344618011001a 0x124427a40198022 0x64010800105ae))) (q (q (w 0x76c0db87e88003 0x24dc28d85fd03b2 0x2ffc3d8842f053a 0x1c3ca87330ef6) (w 0x1314006807f1796 0x640078011001a 0x3446185590002 0x32843a740018022)) (q (w 0x2003c74d0e82 0xc6c1be400d84ea 0x19dc189800f8002 0x2008c0010636) (w 0x81400040198406 0x860c08000803b 0x2012cc8d0001 0x39c0004033841e)))) (q (q (q (w 0xde06f8000806b 0x201cc0e50001 0x384000404d8512 0x15e06d8000809f) (w 0x202cc28d0001 0xa3c000405b8522 0x1be149800080cf 0x203dc00d02f5)) (q (w 0xa14000407d82fa 0x22e15a800080ff 0x2049c2870001 0x2474000409d917e) (w 0x2860c98000813f 0x2c3a053c7f10001 0xe1400040a9801a 0x2b65de80008157))) (q (q (w 0x2059ca7b0001 0x1f2400040bf91be 0x32657e80008183 0x2067c1530001) (w 0x190c00040d582aa 0x366235800081af 0x206dc15b0001 0x5b400040dd988e)) (q (w 0x38662a800081bf 0x2071c4bb0001 0x5dc00040e582e6 0x3a60c2800081cf) (w 0x2075c1950001 0xa2c00040ef834a 0x3de32c800081e7 0x207cc3310001))))) (q (q (q (q (w 0x66c0004103828e 0x45e33380008227 0x2092c1610001 0x173c000413595da) (w 0x5262918000828f 0x20a8c5290001 0x71c00041538a8e 0x56e3b4800082ab)) (q (w 0x20b0c00d03ed 0x68c000416982d2 0x5b652c800082d7 0x20b8c17f0001) (w 0x754000405d80ba 0x5d61c1800082e7 0x2036c06d0001 0x192c00040bb8176))) (q (q (w 0x2de05b800082ef 0x20bdc2090001 0x246c000417d830e 0x52e0a5800082ff) (w 0x84a0c0c1830001 0xb240004183801a 0x61e26e8000830b 0xa0c4c3d10001)) (q (w 0x7ec0004003801a 0x365d681308003 0x164a056c16d015a 0x2a041ea840501f2) (w 0x30a412c84fd0dde 0x9452e822b17be 0x946138067052a 0x107412c8b268317)))) (q (q (q (w 0x30a4618822b09fa 0x309c0c6ca5d17be 0x62e012818b006e 0x11040c582d702bd) (w 0x9642a5415f804a 0x101452e8bdf1852 0x309c08e806b013e 0x27c4a481cf0456)) (q (w 0x134031806b0192 0xcc012815f00fe 0xd0c0f3407f82be 0x342018949031e) (w 0x1bc03581b90262 0x632006c17302da 0x309c03f800d006e 0xd4037400d8022))) (q (q (w 0x4603f800d0066 0x309a01bc1e903c1 0x2dc03fcbdf002e 0x2ea4033409f8022) (w 0x3144e0814a816f 0x30c01d8180818b 0x8a07ec0fd0202 0x1f3428f85130832)) (q (w 0x16d415482a71102 0x9640a388d10b66 0x1de43c0873f09fa 0x602011c7110dbe) (w 0xd8c06183c7068e 0x52e18783f107ea 0x3bc1a3806b077d 0x52c46380570302))))))) (q (q (q (q (q (q (w 0x20c0438691076a 0x4742b1884b01fa 0x9640a380010b62 0x57e012836d0e9e) (w 0x212c07e80830295 0x194c323811d100e 0x26ac28f83cd07aa 0x1c820a5c4fd0816)) (q (w 0x12bc011814b02be 0x17418984a7095a 0x4c53e4023804a 0x4742b180fd0106) (w 0x9640a380010b62 0x941b687110e7e 0x20c04380708297 0x51c2d8856301fa))) (q (q (w 0x312038c74f04b2 0x174038806180c2 0x1c601280a10186 0x17cc41480770e9d) (w 0x4741ea81870ac6 0x284061836d00e2 0x9402e80230296 0x30c0304071813e)) (q (w 0x4ea030c0250142 0x17f440380ff0076 0x102c030811d1792 0x30c0a580710e42) (w 0x17404f80230142 0x16e40fc4023804a 0x147c32989cf0d76 0xc4c25388f1095e)))) (q (q (q (w 0x1b4435b802500ba 0xf34504811c80c3 0xfcc4148bc906c6 0x16c42db884b107a) (w 0x30c4e786bb03f2 0x2cd436880610142 0x17401186b70d82 0x182a011c09f004a)) (q (w 0x147c2898411081e 0xaa415388810f9a 0x51c46885b30b6a 0x13f4257856b0e82) (w 0x1b843c38313094e 0x9402e87730f1e 0x21c009868480c3 0x4742b180fd0106))) (q (q (w 0x1d040a380010b62 0x941b680610ad6 0x27c01186c30e26 0xf3402b80b68003) (w 0x1f746188593052a 0x96404088e71502 0x30a427e840b0456 0x4009cbdf1866)) (q (w 0x8e0008a5d013e 0x11041ea81490b25 0xa54071406197be 0x17f461885b9149a) (w 0x96461988291182 0x2f7c614822b00c2 0x29740118001013e 0x60008c270002))))) (q (q (q (q (w 0x8e012801700b9 0x2dd407d83690ec5 0x254519878f118e 0x5ec02b8059052a) (w 0x3dc012800101be 0x8c04f87730626 0x16600081030002 0x1fa00bc01717bd)) (q (w 0x13aa000c00100b2 0xc441f88161092a 0x189c440808f043a 0x17d406585b91096) (w 0x1661b485fd0be6 0xc4c0128b9f0f89 0x184009805080c3 0x1846138001001a))) (q (q (w 0x13c0aa400d8002 0x7a006c001001a 0x4400680bb1106 0x8c00b400d8002) (w 0x2a40c08c268023 0x3400088830022 0x3645386ba8003 0x4606c82d70b5d)) (q (w 0xb940bf833501f1 0x17cc6504013954e 0x158c3a7869d0e82 0x1b6a00bc963099e) (w 0x5c41a38017135e 0x7e59784790076 0x1d3c3a0863d0c89 0x293412c8bf48047)))) (q (q (q (w 0x48404b40618046 0x1cbc4b18255100e 0x2fd415f40718122 0x14940d0864e80ef) (w 0xbc09184b303be 0xf4299807704aa 0x30443378071007e 0x1e343a687b70f5e)) (q (w 0xbe030879d0dd2 0x273c36785810da1 0x46401786c30d76 0x5bc103801f0266) (w 0x4c406b8211006e 0x1f4012826b02ae 0x15bc34c401f852a 0x254a017c71f0e42))) (q (q (w 0xba01ec0010236 0x55c09880d7003e 0xa5403e802504d6 0x4c01e801f823a) (w 0xf6000802504d6 0xb9c5678119106d 0x22e43df403f804a 0x231c01181d304b2)) (q (w 0x31c25e40618122 0x1843bf86af06d2 0x1b6c233883705ba 0x35c463802f003e) (w 0xa5403e81570262 0x94135803f023a 0x7e0008067007a 0x7a01ec4930ba9)))))) (q (q (q (q (q (w 0x40ab81310032 0x66012826b00fa 0x47401184cf0db5 0x11bc1e58b45005e) (w 0x4c40c481b5028a 0xec0358063052a 0x60407780eb02da 0x64000819902d2)) (q (w 0x474030802e803f 0x23c446986928047 0x1aec4e786c10da2 0x19e00c806e80c3) (w 0x101401780170db5 0x4c1ff808b023a 0xa5403581310076 0x16c0b680ad00ba))) (q (q (w 0x8a009c26b0332 0x18c0458061130e 0xa54035813102e2 0x66402d816d015a) (w 0x96439740138026 0x20a42058058802f 0x1b5408e887d0e26 0x4009806680b3)) (q (w 0x89a009c01f0032 0x6617d8aa702c6 0x5ac00fc17d0221 0x1c4c205872480c7) (w 0xd8c64887210e22 0xb642578a55044e 0xb741a281e709b6 0x12145b981370076)))) (q (q (q (w 0x9401b80630282 0x6408e829500fa 0x50400f40638022 0x9401b806302e2) (w 0x1b6a00fc16b00fa 0x474008801f192e 0x5d401982950032 0x4c05080010026)) (q (w 0x124a009c0350023 0x159c306889b1146 0x664e580910aca 0x1c8438880590e15) (w 0x47446380190e36 0x6400686da8033 0xfc08e8057118e 0x9ac00880c30002))) (q (q (w 0x2932006c013004a 0x17cc0038bc9030a 0x4e4e585630b62 0x21f438982ab18a1) (w 0x6639087110e16 0x1edc3bf82ab0889 0x272c00985650e9a 0x273c59386d08027)) (q (w 0x13ec00c80130d76 0x2ac10388c7023a 0x30c071803506e2 0x34008804d0126) (w 0x8c030400d8002 0x231c451401f852a 0x7c0534023807a 0xdc402b805d006a))))) (q (q (q (q (w 0x7e0088001001a 0x1b6c00984fb0031 0x47410388c7044e 0xdc402b8069052a) (w 0x30c01a8033014e 0x44006801f0002 0x54450980c0801b 0x9ac4d284730262)) (q (w 0x34087802500fa 0x23c43e940118002 0x93c06788b508e6 0x17940cf83230106) (w 0x44c01d817103ae 0xc40088bd11672 0x40c000800d021e 0x4a402d400d801a))) (q (q (w 0x19448340119106 0x740728231044e 0x44027800c8027 0x3405d817700fa) (w 0x220c0a040118002 0x34000807d0262 0x402780a08003 0x4a000c011001a)) (q (w 0x340088001024e 0xadc000c00d009e 0x7cc128823a801b 0x4e17c80428023) (w 0x30f430185870ef1 0x23dc27383630872 0x6ac2d882390c4e 0x4e40dd82c3116a)))) (q (q (q (w 0x13f426386e30912 0x4c28a401984b2 0x16c431b8a4d0a26 0xaa4540401384b2) (w 0x1e1c30a840b0a5e 0x3fc0808011019a 0x5c08e814d0ef2 0x217c2b182590032)) (q (w 0x1e443d584fd0026 0x4600084c70dc6 0x200bc26f004d 0xd841b9401d898e) (w 0x640e2401f86a2 0x96416185b10b0a 0x20c00b811c8033 0x2e5c334868903de))) (q (q (w 0x1044d48821047e 0x4364803b0386 0x96416185b110be 0xa4095807a802f) (w 0x6ac00c811f011a 0x158c00b80110202 0x416185b11266 0x1b2437184890626)) (q (w 0x1eac3a387a904b2 0x76c0de8010802f 0x1d1c3648001002e 0x267400084c70f52) (w 0x460008b7f0002 0x144c00981590585 0x16c43d484fd04b2 0x3fc2b385630f9a))))))))) (q (q (q (q (q (q (q (w 0x1d1c3d587910dc6 0x1d200bc0110186 0x1aa41d4866101e2 0xd8419f877900ae) (w 0x5c01d80410cd2 0x1e4437184890422 0x30c00087470f56 0x13f400940178022)) (q (w 0x3fc2b187a90027 0x1d1c3d587910dc6 0x1e1a00cc14f0186 0x212c3bc830f1312) (w 0xd84009833f0696 0xec02086690f52 0x5c5c8814f0032 0x1b8c3c887ab0e8e))) (q (q (w 0x30c0008313026a 0x302400084c70022 0x2dfc000899d0002 0x218c44a40118002) (w 0x240c0e181bd047e 0xfc402384308027 0x5e20583cf0bce 0x4116801301a5)) (q (w 0xa009c03b0022 0x1edc12b808712da 0xc7c3a787810f1e 0xe1e686eb0f42) (w 0x29f43428a830d1d 0x34c48183a1010e 0xf340018ab5076a 0x413b82e7154e)))) (q (q (q (w 0x121c3db40038022 0x44200cc74f025e 0x32040e5833f06c2 0x1c34e40258636) (w 0xf4c1e78072800f 0x1e740048c110556 0x9642b58a4f0dd2 0x72c00c80070742)) (q (w 0x244000831b1902 0x258c2b185f30ace 0x15ac1d04007823a 0x324417780170e82) (w 0x226c00c849306d2 0x18a421685630be6 0x159c048860d0aca 0xc003811d12c6))) (q (q (w 0xe00884890002 0xec008838b0025 0xec0128010800f 0x1d3c3e887b68013) (w 0x1d0402a874c8027 0x1dfa00bc6d90e7e 0xb7437d40198fa2 0x7c1a5834d061e)) (q (w 0x7e020803b0196 0xda400f87d102f1 0x24400980170032 0x6f4003811d0012) (w 0x122400080030386 0x1e0ae85108007 0x13143a488f30741 0x1d244798bf68013))))) (q (q (q (q (w 0x2426281c3037a 0x4fc009c11d0122 0x44001800104d6 0xdac3078a408007) (w 0x864157815d0916 0x15e43ee851f0a22 0x17dc20e88810f9a 0xf5401686930bea)) (q (w 0x1b0c47886cf0396 0xc6c13b8c810d7e 0x1b4436286b308ae 0x6624480030022) (w 0x23c436789cf0fb9 0x2a9c3618c97079a 0x7e00c80030022 0x1acc36180550d9d))) (q (q (w 0x7c35f84890da2 0x1b2c00180190d82 0x9a2001c0010006 0xab43e688e7000e) (w 0x17dc20e82ab055e 0xb434c802f0112 0x267c43e81cb000a 0x1b5418d8c810e3e)) (q (w 0x2a9c08e87210e2a 0x1c7a002c713010a 0x1c4c002871100aa 0x2a9c08e87210daa) (w 0x1adc4d98489010a 0xe00080110006 0x16000817b01cd 0x9ca003c0db0001)))) (q (q (q (w 0x206c06e8371017e 0x2a9c55a83b502f6 0xc003800305ce 0x20f441488c2800f) (w 0x11ec1e685110c7e 0x2a4c55384fd0ef6 0x2dfc3d787b1061a 0x1314001800704d6)) (q (w 0x45c12340078002 0x8401a881d0166 0xc0a008c17b02b6 0x30c10382bf01e2) (w 0x29c03780f3052a 0x93c13881310042 0x1ba40bd809d111e 0xb3c1b480af0e9a))) (q (q (w 0x1edc3c681790efe 0x426284c70dd2 0xc0038011023a 0x5e00b874e8033) (w 0x20c0b3801b071d 0x2cc122849f05ba 0x50c24289a51036 0x35c037808b0262)) (q (w 0xb3c463805701c2 0x1e04097878f06d2 0x6e0bd811d0dd6 0x1bbc3a5824f0139) (w 0x81a00fc4fd18a2 0xa5415580e100ae 0x1a1200fc3d5003e 0x20c04c824f10ea)))))) (q (q (q (q (q (w 0x4c40a180b3048a 0x15c06b80e10116 0x1dcc1b488550d4a 0x5ec00d84fd003e) (w 0x4400c811d002e 0x1c00084c5098e 0x426380150006 0xd400240158006)) (q (w 0x1dec02a88c28033 0x1b943b587b10032 0x131400380150f5e 0x1f72003c0030002) (w 0xf3464b83b5196e 0xb9c5538277156a 0x1b0200ac6c30d9e 0x5435f80550022))) (q (q (w 0x1b3c36888f10d86 0xc00386bb0d66 0x1c0008c090912 0xe00080070d96) (w 0x28ac09380bf1419 0x45421482b905aa 0xde402f88c901ea 0x1324064804906fe)) (q (w 0x1a3461e881d0636 0x460518002800f 0x1ac03c84a300dd 0x4fc173898706ea) (w 0x42405740158002 0x7744f987dd0d52 0x19a412c84fd0816 0x1d1c3c387a90f56)))) (q (q (q (w 0x12400a87790e32 0xc00380a5020e 0x2dfa00ac001098e 0x400a826b027e) (w 0xfc40158430802b 0x16dc425883d0046 0xaac0ee8bdd0b62 0x1e74357866f06d2)) (q (w 0xf3c249812f021a 0x5c1e980af07aa 0x1e0200ccb1b023a 0x4944eb82950e96) (w 0x17cc0248361021a 0xb3c3c0401b885e 0x6c5ee82ab0dd6 0x10bc05a85fd0b72))) (q (q (w 0x47400b8b1b0032 0x21cc06887208033 0x232c3fa85b109fa 0x6e0bc8be103ba) (w 0x196c33781050cad 0x167444a88cb0376 0x6c21785fd0b72 0x42c0848a9d0ec2)) (q (w 0x131400b84c70032 0x2043524019823a 0xec43428109118e 0x1dcc3c6878f06d2) (w 0xc00b80190e26 0x1c08e8001098a 0x239a00bc0150006 0x1ebc1ea849b0b56))))) (q (q (q (q (w 0x5c461871b11e6 0x42628015023a 0x269405e8786802b 0x7ac010813102a6) (w 0x5ec070800700de 0x426380030022 0x1600a8005002a 0xe002804f0005)) (q (w 0x18dc11f800b0a2d 0x329c2f188730b3a 0xf5c11a87b905ba 0xd2c076834c800b) (w 0x2e5e58000800f 0x2192008c1bd04c5 0x561d081bd0386 0x40c00081e50015))) (q (q (w 0x143a040178006 0x5c08e84c50e92 0x21c3a687610002 0x19f400181030e16) (w 0x1600082b70d76 0x2e2007c003001d 0x4019813d0676 0x5e49980030206)) (q (w 0x1c6c09680870741 0x40c0f282e70d16 0x6600084c50006 0x131434580150e35) (w 0x5e11a80168037 0x400c84e30036 0xc00281030ec2 0x66001800102ca)))) (q (q (q (w 0x1c6434480870029 0x143b08001098e 0x1600181030032 0x5600181650001) (w 0xc00b4005800a 0x1fd427d80d4802f 0x1aac085866b03ba 0x1ec405788c31182)) (q (w 0x5c26287490f5e 0x40c00084570ec2 0xadc00cc0050006 0x2be4000401b8002) (w 0xc027806c803f 0x2252002c0050043 0xbc428285b912b2 0x20a405888e70bfa))) (q (q (w 0x1eac3bc840b0c76 0xf6c00180010dc6 0x47400084c70f0e 0x6c00f8005001e) (w 0xc08180190ec2 0x267400c80011846 0xc08180190002 0x16000801916fe)) (q (w 0xec1b084bf000d 0x145d283a10cd2 0x426387a904b2 0x89c4498c9a800f) (w 0x1c041803305f6 0x1de43d582590816 0x426387a90f0e 0x4006899d0006))))))) (q (q (q (q (w 0x60a003c017001e 0xe842fe80450386 0x1eac12c83d51052 0x743d487870ef2) (w 0x267400180010122 0x5c003811d001a 0x40c00a800f0002 0x14c1da40078006)) (q (w 0x560028003154e 0xcc16b804b01b1 0x66001866f0d0e 0x6412c80110001) (w 0x2401d80410016 0x400a811d0122 0x1c00089b3000e 0x1dec5ff89d88013))) (q (q (w 0x261c1b188c3098a 0xf9c03c830f0136 0x455382e7079a 0x4c0038009000a) (w 0x44d980070002 0x1c0008b7f000e 0x40c001800102ca 0x43400240078006)) (q (w 0x2f2a004c007000b 0x1472005c001002e 0xe407440118006 0x2f22009c0030002) (w 0x1ebc5ff866b17b6 0x1400984c51186 0x5c0058011023a 0x16003800100a2)))) (q (w 0xf54524400b801a 0x1e1c3d586690ef2 0x3c26387190f52 0x40058021023a) (w 0x2dfc0048005000e 0xc08180050002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h73 h80 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1265,(R (R Z2326 u111 111) u125 125),Z3769⟩,⟨(R Z511 u66 66),(R (R Z1471 u31 31) u61 61),(R Z2670 u56 56),Z3929⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1827 98),Z2969,Z4029⟩,⟨Z1058,(R u73 Z2106 73),Z3525,(R Z4132 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1308 18),Z2362,Z3823⟩,⟨Z548,Z1508,Z2736,Z3950⟩,⟨(R u18 Z891 18),(R u34 Z1906 34),(R (R Z3199 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨Z1100,(R u98 Z2154 98),Z3585,(R Z4151 u126 126)⟩⟩,⟨⟨Z308,(R (R Z1367 u31 31) u59 59),(R (R Z2537 u81 81) u97 97),Z3864⟩,⟨Z615,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2804 u126 126),Z3971⟩,⟨Z950,(R u103 Z1985 103),Z3352,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u55 Z1145 55),(R (R Z2217 u111 111) u123 123),Z3635,(R u55 Z1145 55)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1407,(R u55 Z2606 55),Z3904⟩,⟨(R u73 Z656 73),(R u103 Z1777 103),Z2922,(R Z3999 u112 112)⟩,⟨(R u82 Z998 82),(R u120 (R u103 Z2047 103) 120),Z3458,Z4114⟩,⟨Z1199,Z2240,Z3722,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u73 Z1273 73),Z2331,Z3793⟩,⟨Z519,Z1490,Z2700,Z3934⟩,⟨(R u80 Z804 80),(R u98 Z1839 98),Z2990,Z4034⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2119 34),Z3546,(R Z4136 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R (R Z2381 u112 112) u126 126),Z3835⟩,⟨Z557,Z1515,(R Z2749 u119 119),Z3955⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),Z3318,Z4055⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3595,(R Z4156 u124 124)⟩⟩,⟨⟨(R u103 Z335 103),(R Z1391 u123 123),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3975⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3412,(R Z4074 u96 96)⟩,⟨Z1158,(R (R Z2221 u111 111) u123 123),Z3642,Z1158⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1415,Z2623,Z3912⟩,⟨(R Z668 u69 69),(R (R Z1796 u67 67) u97 97),(R (R Z2935 u59 59) u61 61),(R Z4013 u124 124)⟩,⟨(R u82 Z1011 82),Z2076,Z3464,Z4118⟩,⟨(R u120 Z1218 120),Z2258,Z3737,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1288,Z2337,Z3801⟩,⟨Z531,(R (R Z1497 u95 95) u125 125),Z2706,(R Z3939 u126 126)⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1872,(R (R Z3092 u59 59) u64 64),Z4040⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3560,Z4141⟩⟩,⟨⟨Z261,(R u82 Z1332 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3848⟩,⟨(R Z588 u16 16),Z1526,Z2761,(R Z3960 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1924 34),Z3324,Z4059⟩,⟨Z1126,Z2179,Z3614,(R Z4161 u126 126)⟩⟩,⟨⟨Z353,Z1395,(R u98 (R u82 Z2583 82) 98),Z3878⟩,⟨Z638,(R u34 Z1720 34),(R u120 Z2901 120),(R Z3980 u126 126)⟩,⟨(R u18 Z971 18),Z2011,Z3432,Z4081⟩,⟨(R (R Z1179 u95 95) u119 119),Z2226,Z3691,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1428,(R (R Z2641 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨(R Z695 u16 16),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),(R Z4019 u96 96)⟩,⟨Z1025,Z2091,Z3489,(R Z4123 u126 126)⟩,⟨Z1236,(R (R Z2297 u47 47) u61 61),Z3756,Z1236⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1299 18),Z2343,Z3817⟩,⟨(R u73 Z541 73),Z1502,(R u55 Z2716 55),Z3944⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,Z3194,Z4044⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),Z3575,Z4147⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1355,Z2511,Z3859⟩,⟨(R u80 Z598 80),(R (R Z1552 u96 96) u126 126),(R u120 Z2782 120),Z3965⟩,⟨Z934,(R u98 Z1942 98),Z3333,(R Z4064 u126 126)⟩,⟨Z1135,(R (R Z2195 u47 47) u59 59),Z3619,Z1135⟩⟩,⟨⟨(R Z378 u16 16),Z1401,(R u55 Z2595 55),Z3896⟩,⟨Z648,(R u98 Z1739 98),(R u128 (R u120 Z2905 120) 128),(R Z3987 u96 96)⟩,⟨(R u18 Z983 18),(R u120 (R u103 Z2040 103) 120),Z3445,Z4093⟩,⟨Z1184,Z2231,Z3706,Z1184⟩⟩,⟨⟨(R u73 Z489 73),Z1455,(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨Z724,(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨Z1046,(R u73 Z2097 73),Z3496,Z4127⟩,⟨(R Z1259 u9 9),Z2307,Z3762,(R Z1259 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u73 Z1267 73),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R u120 Z2679 120),Z3930⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),Z2977,Z4031⟩,⟨Z1064,(R u73 Z2109 73),Z3531,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),Z2364,Z3825⟩,⟨(R u73 Z550 73),Z1509,Z2745,Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R (R Z3200 u61 61) u64 64),(R Z4050 u96 96)⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3589,(R Z4152 u126 126)⟩⟩,⟨⟨Z314,(R Z1388 u95 95),(R (R Z2538 u81 81) u97 97),Z3866⟩,⟨Z618,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 (R u55 Z2817 55) 63),(R Z3972 u112 112)⟩,⟨Z952,(R u103 Z1988 103),Z3385,(R Z4071 u96 96)⟩,⟨(R u55 Z1148 55),(R Z2218 u111 111),Z3637,(R u55 Z1148 55)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1411,(R u55 Z2607 55),Z3907⟩,⟨(R u73 Z657 73),(R u103 Z1778 103),Z2932,Z4005⟩,⟨(R u82 Z999 82),Z2064,Z3460,(R Z4115 u112 112)⟩,⟨(R Z1205 u56 56),Z2242,Z3724,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1274,Z2332,Z3794⟩,⟨Z522,(R Z1494 u95 95),(R u55 Z2701 55),Z3935⟩,⟨(R u80 Z805 80),(R u98 Z1841 98),Z3001,(R Z4035 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2122 34),Z3553,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1328 82),Z2446,Z3837⟩,⟨Z565,Z1516,(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3319,(R Z4056 u112 112)⟩,⟨(R u82 Z1113 82),Z2166,Z3596,(R Z4157 u126 126)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),(R u128 (R u120 Z2896 120) 128),Z3976⟩,⟨(R (R Z967 u67 67) u81 81),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3417,(R Z4076 u96 96)⟩,⟨Z1161,(R (R Z2222 u111 111) u123 123),Z3651,Z1161⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1418,Z2624,Z3913⟩,⟨Z671,Z1799,(R (R Z2938 u59 59) u61 61),(R Z4015 u126 126)⟩,⟨(R u82 Z1012 82),(R Z2086 u9 9),Z3465,Z4119⟩,⟨(R u120 Z1224 120),(R (R Z2270 u112 112) u124 124),Z3739,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1290 18),Z2339,Z3810⟩,⟨Z532,(R (R Z1499 u95 95) u125 125),Z2710,Z3940⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R Z1875 u39 39),(R (R Z3093 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨(R u18 Z1082 18),(R u34 Z2132 34),Z3561,Z4142⟩⟩,⟨⟨Z262,Z1341,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3849⟩,⟨(R Z590 u16 16),Z1532,Z2762,Z3961⟩,⟨Z917,(R u98 Z1932 98),Z3325,Z4060⟩,⟨Z1129,(R (R Z2191 u47 47) u59 59),Z3615,(R Z4165 u124 124)⟩⟩,⟨⟨Z363,Z1398,(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨(R Z643 u9 9),(R u34 (R Z1729 u2 2) 34),(R u128 (R u120 Z2902 120) 128),Z3981⟩,⟨(R u18 Z972 18),Z2026,Z3434,Z4083⟩,⟨(R (R Z1180 u95 95) u119 119),Z2228,Z3697,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z1446 u96 96) u124 124),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R u80 Z709 80),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4020⟩,⟨Z1032,Z2093,Z3491,(R Z4124 u112 112)⟩,⟨Z1239,(R (R Z2299 u47 47) u61 61),Z3758,Z1239⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1302 18),Z2344,Z3818⟩,⟨(R u73 Z542 73),Z1503,(R Z2725 u61 61),Z3945⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1892 103),Z3196,Z4045⟩,⟨(R u18 Z1093 18),(R u98 Z2145 98),Z3578,Z4148⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),Z2512,Z3860⟩,⟨(R u80 Z604 80),Z1617,(R u120 Z2783 120),(R Z3966 u96 96)⟩,⟨Z937,(R u98 Z1943 98),Z3337,(R Z4065 u96 96)⟩,⟨(R u55 Z1136 55),(R (R Z2196 u47 47) u59 59),Z3620,(R u55 Z1136 55)⟩⟩,⟨⟨Z402,Z1403,Z2598,Z3901⟩,⟨(R u73 Z650 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 (R Z2908 u119 119) 120),Z3989⟩,⟨(R u18 Z984 18),(R u103 Z2041 103),Z3451,Z4097⟩,⟨Z1187,Z2233,Z3716,Z1187⟩⟩,⟨⟨(R u73 Z491 73),Z1464,Z2647,Z3924⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z1814 34),Z2965,Z4026⟩,⟨Z1048,(R u73 Z2100 73),Z3505,Z4128⟩,⟨(R Z1260 u9 9),(R (R Z2323 u111 111) u125 125),Z3763,(R Z1260 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z1268,Z2329,Z3774⟩,⟨Z517,Z1478,(R u120 Z2680 120),(R Z3931 u112 112)⟩,⟨(R u80 Z752 80),(R u98 Z1829 98),Z2978,(R Z4032 u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2111 u97 97),Z3536,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R (R Z2376 u112 112) u126 126),Z3830⟩,⟨(R u73 Z551 73),Z1510,(R (R Z2747 u119 119) u125 125),(R Z3952 u112 112)⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R (R Z3201 u61 61) u64 64),Z4051⟩,⟨(R u82 Z1107 82),(R u98 Z2158 98),Z3591,Z4153⟩⟩,⟨⟨Z317,(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3868⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2821 55) 63),Z3973⟩,⟨Z961,(R u103 Z1991 103),Z3395,(R Z4072 u96 96)⟩,⟨(R Z1150 u31 31),(R (R Z2219 u111 111) u123 123),Z3639,(R Z1150 u31 31)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1412,(R u55 Z2613 55),Z3908⟩,⟨Z660,Z1780,(R (R Z2933 u59 59) u61 61),Z4007⟩,⟨(R u82 Z1000 82),Z2067,Z3462,Z4116⟩,⟨(R u120 Z1212 120),Z2243,Z3733,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u73 Z1277 73),Z2333,Z3799⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),(R u55 Z2703 55),Z3937⟩,⟨(R u80 Z808 80),Z1850,(R (R Z3017 u124 124) u126 126),Z4036⟩,⟨Z1076,(R u34 Z2125 34),Z3555,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1329 82),(R (R Z2456 u47 47) u64 64),Z3840⟩,⟨Z575,Z1519,(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),Z3321,Z4057⟩,⟨(R u82 Z1115 82),Z2170,Z3603,Z4159⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨Z633,(R u34 Z1714 34),(R u128 (R u120 Z2899 120) 128),Z3978⟩,⟨(R (R Z969 u67 67) u81 81),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3420,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1167,Z2223,Z3661,Z1167⟩⟩,⟨⟨(R u73 Z455 73),Z1420,Z2630,Z3915⟩,⟨Z690,(R u34 Z1800 34),Z2946,Z4017⟩,⟨Z1021,(R Z2088 u9 9),Z3467,Z4121⟩,⟨(R u120 Z1227 120),(R (R Z2275 u112 112) u124 124),Z3741,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨Z158,(R u18 Z1293 18),Z2341,Z3813⟩,⟨(R Z536 u9 9),Z1500,(R u55 Z2712 55),Z3941⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u103 Z1880 103),(R (R Z3094 u59 59) u64 64),Z4042⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3572,Z4143⟩⟩,⟨⟨Z287,Z1344,(R (R Z2461 u16 16) u64 64),Z3854⟩,⟨(R Z591 u16 16),Z1534,Z2773,Z3963⟩,⟨Z922,(R u98 Z1936 98),Z3327,Z4062⟩,⟨Z1130,(R Z2192 u47 47),Z3616,(R Z4166 u126 126)⟩⟩,⟨⟨Z372,Z1399,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u73 Z645 73),(R u98 Z1735 98),(R u128 (R u120 Z2903 120) 128),Z3983⟩,⟨(R u18 Z974 18),Z2029,Z3437,(R Z4085 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2229,Z3703,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z486 73),Z1447,(R Z2643 u119 119),Z3919⟩,⟨(R u80 Z713 80),(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨Z1038,(R u73 Z2094 73),Z3493,Z4125⟩,⟨Z1248,(R (R Z2300 u47 47) u61 61),Z3759,Z1248⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1303 18),Z2345,Z3820⟩,⟨Z544,Z1504,Z2732,(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1903 u69 69) u97 97),Z3197,Z4047⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3579,(R Z4149 u124 124)⟩⟩,⟨⟨Z302,(R (R Z1364 u31 31) u59 59),Z2513,Z3861⟩,⟨Z607,(R (R Z1628 u31 31) u64 64),Z2789,Z3967⟩,⟨Z940,(R u98 Z1948 98),Z3339,(R Z4068 u96 96)⟩,⟨(R u55 Z1139 55),Z2198,Z3632,(R u55 Z1139 55)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1404,(R u55 Z2600 55),Z3902⟩,⟨(R u73 Z651 73),Z1746,Z2912,Z3995⟩,⟨(R u18 Z985 18),(R u120 (R u103 Z2043 103) 120),Z3452,(R Z4099 u124 124)⟩,⟨Z1190,Z2235,Z3718,Z1190⟩⟩,⟨⟨Z497,(R (R Z1469 u31 31) u61 61),Z2655,(R Z3925 u96 96)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1815 34),Z2966,Z4027⟩,⟨Z1051,Z2102,Z3521,Z4130⟩,⟨Z1262,(R Z2324 u111 111),Z3764,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u73 Z1271 73),Z2330,Z3784⟩,⟨Z518,Z1481,(R Z2697 u124 124),Z3933⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),Z2989,(R Z4033 u126 126)⟩,⟨(R Z1071 u81 81),Z2117,Z3543,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),(R (R Z2379 u112 112) u126 126),Z3833⟩,⟨(R u73 Z554 73),Z1513,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3317,Z4054⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3593,Z4155⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2824 55) 63),Z3974⟩,⟨(R (R Z964 u67 67) u81 81),(R u103 Z1997 103),Z3399,(R Z4073 u96 96)⟩,⟨Z1156,(R Z2220 u123 123),Z3641,Z1156⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1413,(R Z2618 u59 59),(R Z3909 u112 112)⟩,⟨(R u73 Z663 73),(R u103 Z1789 103),(R (R Z2934 u59 59) u61 61),Z4011⟩,⟨(R u82 Z1007 82),Z2070,Z3463,Z4117⟩,⟨(R u120 Z1215 120),Z2253,Z3735,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u73 Z1280 73),Z2335,Z3800⟩,⟨Z530,(R (R Z1496 u95 95) u125 125),(R u55 Z2704 55),(R Z3938 u124 124)⟩,⟨(R u80 Z814 80),Z1852,Z3087,Z4039⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3559,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨Z249,(R u82 Z1331 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3841⟩,⟨Z581,Z1520,Z2753,(R Z3959 u124 124)⟩,⟨(R u82 Z914 82),(R u34 Z1923 34),Z3323,Z4058⟩,⟨(R u82 Z1120 82),Z2174,Z3613,(R Z4160 u124 124)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1394,(R u98 (R u82 Z2577 82) 98),Z3877⟩,⟨Z634,(R u34 Z1719 34),(R u128 (R u120 Z2900 120) 128),(R Z3979 u124 124)⟩,⟨Z970,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3424,(R (R Z4078 u96 96) u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2224,Z3670,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z459,Z1423,Z2636,(R Z3916 u124 124)⟩,⟨(R Z694 u16 16),(R u34 Z1801 34),Z2958,Z4018⟩,⟨Z1023,(R Z2089 u9 9),Z3488,(R Z4122 u124 124)⟩,⟨Z1235,Z2276,Z3745,Z1235⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u18 Z1297 18),Z2342,Z3816⟩,⟨(R u73 Z539 73),Z1501,(R u55 Z2713 55),Z3943⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1881 103),(R (R Z3096 u59 59) u64 64),Z4043⟩,⟨(R u18 Z1088 18),(R u34 Z2135 34),Z3574,Z4144⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1349,Z2488,Z3858⟩,⟨(R u80 Z596 80),(R (R Z1548 u96 96) u126 126),(R Z2776 u56 56),Z3964⟩,⟨Z926,(R u98 Z1937 98),Z3328,(R Z4063 u124 124)⟩,⟨(R u55 Z1133 55),(R (R Z2193 u47 47) u59 59),Z3618,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R Z377 u16 16),Z1400,Z2594,Z3895⟩,⟨Z647,(R u98 Z1736 98),(R u120 Z2904 120),Z3985⟩,⟨(R u18 Z981 18),(R (R Z2034 u39 39) u56 56),Z3439,Z4091⟩,⟨Z1182,Z2230,Z3704,Z1182⟩⟩,⟨⟨(R u73 Z488 73),Z1453,(R (R Z2645 u119 119) u123 123),Z3922⟩,⟨Z722,(R u34 Z1812 34),(R Z2962 u123 123),Z4024⟩,⟨Z1043,Z2096,Z3495,Z4126⟩,⟨(R Z1256 u9 9),(R (R Z2302 u47 47) u61 61),Z3760,(R Z1256 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u18 Z1306 18),Z2351,Z3821⟩,⟨Z545,Z1507,Z2733,Z3947⟩,⟨(R u18 Z890 18),Z1905,(R (R Z3198 u61 61) u64 64),(R Z4048 u124 124)⟩,⟨(R u18 Z1095 18),(R u98 Z2151 98),Z3582,(R Z4150 u124 124)⟩⟩,⟨⟨Z305,(R (R Z1366 u31 31) u59 59),Z2525,Z3863⟩,⟨(R u80 Z610 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u120 Z2795 120),Z3970⟩,⟨Z948,(R u98 Z1950 98),Z3341,(R Z4069 u96 96)⟩,⟨(R u55 Z1142 55),Z2205,Z3633,(R u55 Z1142 55)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1406,(R u55 Z2601 55),(R Z3903 u96 96)⟩,⟨Z654,(R Z1769 u39 39),Z2921,Z3997⟩,⟨(R u82 Z997 82),(R u103 Z2044 103),Z3456,(R Z4101 u126 126)⟩,⟨Z1196,Z2239,Z3719,Z1196⟩⟩,⟨⟨Z498,(R (R Z1470 u31 31) u61 61),Z2656,Z3926⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1826 98),Z2968,Z4028⟩,⟨Z1053,(R u73 Z2103 73),Z3524,(R Z4131 u124 124)⟩,⟨(R u73 Z1264 73),(R (R Z2325 u111 111) u125 125),Z3765,(R u73 Z1264 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
