import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s1966326 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107462768) (lf 90119) (lf 90119)) (lf 1400875) (lf 7047028807) (lf 1711436585662906428)) (node (node (lf 24740957921293) (lf 1597530) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688721) (lf 63228026200147) (lf 3408175)) (node (lf 10268893331) (lf 31339772698647) (lf 138553297895580) (lf 3309923)) (node (lf 10537345169) (lf 35738221977629) (lf 132507057627309) (lf 10201186328))) (node (node (node (lf 2617319431) (lf 15369355310) (lf 2617319431) (lf 2617319431)) (lf 6862972516324592599178) (lf 58829979639883) (lf 3350935)) (node (node (lf 25840603750407) (lf 1876046) (lf 25840603750407) (lf 25840603750407)) (lf 106114751766673) (lf 14295916693) (lf 3522875)) (node (lf 10268893333) (lf 31339772813337) (lf 958565) (lf 3457393)) (node (lf 368675) (lf 139101174472885) (lf 132506990739664) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 131953610063926) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 14027432139) (lf 3522833)) (node (node (lf 11879456905) (lf 15704342624) (lf 11879456905) (lf 11879456905)) (lf 100617462112403) (lf 53332287332377) (lf 3342661)) (node (lf 32437673615379) (lf 101717107875993) (lf 13282160193960214593576) (lf 3391869)) (node (lf 1368103) (lf 12953559217) (lf 134156727894194) (lf 12482723870))) (node (node (node (lf 2885804043) (lf 138550948364346) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 53331750412361) (lf 3440927)) (node (node (lf 14161240211) (lf 133056611369066) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 53332555817045) (lf 3359067)) (node (lf 33537051025421) (lf 103916399648923) (lf 129758144315562) (lf 9664413712)) (node (lf 3825541159) (lf 1679555) (lf 991347) (lf 12214255651)))) (node (node (node (node (lf 9518817198302440800262) (lf 1335416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 5973286921) (lf 139104664395965)) (node (node (lf 95118293049483) (lf 15705071722) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446929) (lf 16309182611) (lf 3178801)) (node (lf 12282159251) (lf 3691307031) (lf 193520556802136) (lf 3342697)) (node (lf 10470228112) (lf 68723839311901) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 2617434119) (lf 11677925422) (lf 2617434119) (lf 2617434119)) (lf 8633913991695749628042) (lf 99739700883462732043010058) (lf 3547567)) (node (node (lf 96216999387271) (lf 983118) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 16443482325) (lf 3375425)) (node (lf 12416393365) (lf 31339772715033) (lf 2007269) (lf 3391859)) (node (lf 434221) (lf 139100905971869) (lf 132506722107568) (lf 10469769244))) (node (node (node (lf 9740205152083657170950) (lf 105565599039546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686285) (lf 15906513101) (lf 3326229)) (node (node (lf 5570207763) (lf 16912449632) (lf 5570207763) (lf 5570207763)) (lf 102816619585683) (lf 12691900403601361141784) (lf 3162443)) (node (lf 50031738740763) (lf 864792845495992472) (lf 15638012073) (lf 3539325)) (node (lf 100617059377319) (lf 614467) (lf 68727597867123) (lf 639006))) (node (node (node (lf 80396297311661228071944203) (lf 12885639232) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96218744414351) (lf 62127843434513) (lf 3178789)) (node (node (lf 10182981059645553156114) (lf 16107110512) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058227) (lf 68725718605909) (lf 3539291)) (node (lf 10478164998020038606860) (lf 103366643761306) (lf 68726792478797) (lf 131951059927056)) (node (lf 3825541129) (lf 1876169) (lf 8121131113) (lf 12885426211)))) (node (node (node (node (lf 1597575) (lf 102266258800686) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 13490512009) (lf 139104060407996)) (node (node (lf 918828892453732493) (lf 16241942642) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524526737) (lf 5704933397) (lf 3326259)) (node (lf 48929945346069) (lf 101717107859607) (lf 1859683) (lf 3506539)) (node (lf 319523) (lf 106115557187741) (lf 1657386792527921232) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 112163810721930) (lf 3227913)) (node (node (lf 1187857) (lf 1876058) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 1777863) (lf 3506497)) (node (lf 14564139161) (lf 35737953443865) (lf 15235342503) (lf 3252619)) (node (lf 1482915) (lf 9298023808193998979228) (lf 7718330451) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 12482986042) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 43435743043599) (lf 3244315)) (node (node (lf 5570453523) (lf 16108003440) (lf 5570453523) (lf 5570453523)) (lf 6863008549520194945170) (lf 51133398278219) (lf 3490127)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 1630362445917470794) (lf 9663922192)) (node (lf 11342766215) (lf 1663171) (lf 112434676557187076642734132) (lf 1875998))) (node (node (node (lf 10403045515) (lf 128655746220096) (lf 10403045515) (lf 10403045515)) (lf 96768768655502) (lf 62128917192721) (lf 3309861)) (node (node (lf 1237015) (lf 16912449656) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 68725987057741) (lf 3408225)) (node (lf 12684861581) (lf 35738222026805) (lf 110016824881924623227781164) (lf 85772107743256)) (node (lf 15637749927) (lf 1026937276964864194) (lf 8121032761) (lf 1335374)))) (node (node (node (node (lf 1335443) (lf 11677581358) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 15638012041) (lf 3227907)) (node (node (lf 43432789811215) (lf 16913031292) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849705) (lf 6241820693) (lf 3359035)) (node (lf 48932092846101) (lf 101167352037526) (lf 8929278099347788546210) (lf 3342701)) (node (lf 1368227) (lf 103916399599773) (lf 1657386792259289136) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 12214599734) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 5436448781) (lf 3293453)) (node (node (lf 9731956873) (lf 983130) (lf 9731956873) (lf 9731956873)) (lf 32439284424723) (lf 1630359) (lf 3195205)) (node (lf 17044376608779) (lf 106115288719541) (lf 15168225446) (lf 3449251)) (node (lf 1482925) (lf 175926223011896) (lf 134706483716275) (lf 286750))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 11142049619144025096206) (lf 1504245711217672206) (lf 3490077)) (node (node (lf 10403111059) (lf 1876088) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 1558296054712647706) (lf 3293523)) (node (lf 102265051635858) (lf 1414163272303001626) (lf 130307900334283) (lf 102264245534736)) (node (lf 12282290311) (lf 696393) (lf 139104664330421) (lf 983070))) (node (node (node (lf 13624369291) (lf 138551351017536) (lf 13624369291) (lf 13624369291)) (lf 35737416622121) (lf 114912656949392) (lf 3162411)) (node (lf 30238650327059) (lf 16443154581) (lf 139103053717661) (lf 3514795)) (node (lf 157232243359766) (lf 33539064504349) (lf 139104127639757) (lf 100065759117336)) (node (lf 12416524425) (lf 13490512007) (lf 13872496542763149099064) (lf 1335392))))) (node (node (node (node (node (lf 155655) (lf 16241279011) (lf 155655) (lf 155655)) (lf 32438747504683) (lf 4899528713) (lf 1711436585126035516)) (node (node (lf 9887797121270329483274) (lf 786499) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 35737416605713) (lf 63228026183699) (lf 3457327)) (node (lf 100615582834823) (lf 3825655847) (lf 138553297830044) (lf 3342691)) (node (lf 12953297049) (lf 68723839311925) (lf 139104127393965) (lf 10201284632))) (node (node (node (lf 4764803079) (lf 128654538260526) (lf 4764803079) (lf 4764803079)) (lf 8633913991695816810658) (lf 50033081278475) (lf 3449251)) (node (node (lf 43432789794823) (lf 15704342606) (lf 43432789794823) (lf 43432789794823)) (lf 132504104607917) (lf 14832836821) (lf 3277117)) (node (lf 84122774184073) (lf 35737953558569) (lf 1876195) (lf 3482023)) (node (lf 434211) (lf 106115557073053) (lf 132506990739632) (lf 13087506460))) (node (node (node (lf 22541666164743) (lf 133053121708086) (lf 22541666164743) (lf 22541666164743)) (lf 11611234445) (lf 14832738507) (lf 3424531)) (node (node (lf 14026940553) (lf 16107044960) (lf 14026940553) (lf 14026940553)) (lf 133602945179827) (lf 66526963769417) (lf 3162439)) (node (lf 50029859659795) (lf 106115288703129) (lf 13282196222757233557544) (lf 3416479)) (node (lf 30239724216359) (lf 12953526449) (lf 134156727763122) (lf 12885426206))) (node (node (node (lf 2885902347) (lf 12885450816) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 62127843434569) (lf 3473695)) (node (node (lf 14161436819) (lf 15704457322) (lf 14161436819) (lf 14161436819)) (lf 4094074901) (lf 53332555817037) (lf 3391835)) (node (lf 51131384569883) (lf 102816351084699) (lf 129207784521898) (lf 9664462864)) (node (lf 2751782921) (lf 1745091) (lf 991287) (lf 12215148598)))) (node (node (node (node (lf 1138823) (lf 16912449571) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 14027399367) (lf 139104597410012)) (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 91882494582086001678942224) (lf 1744981) (lf 3244337)) (node (lf 12282159239) (lf 11437233557518980268054) (lf 193520556802128) (lf 3359083)) (node (lf 12886179992) (lf 95509714816837451367415836) (lf 9298240007367613317292) (lf 131951596797976))) (node (node (node (lf 4764917767) (lf 138550143057966) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 99740291179273090748661770) (lf 3383707)) (node (node (lf 79174434898054) (lf 16912449614) (lf 79174434898054) (lf 79174434898054)) (lf 132503030800529) (lf 16443416725) (lf 3408193)) (node (lf 14563877013) (lf 66524279136281) (lf 15638225095) (lf 3277173)) (node (lf 10773348927599370633250) (lf 139100905906333) (lf 1990771) (lf 10469810204))) (node (node (node (lf 84122371432583) (lf 12482797626) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 15906611405) (lf 3277079)) (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 14564368537) (lf 3359055)) (node (lf 50031738707987) (lf 833265998702641304) (lf 1080992018976014504) (lf 3383707)) (node (lf 11745435815) (lf 680003) (lf 68727597867093) (lf 737310))) (node (node (node (lf 9597722763) (lf 12885688384) (lf 9597722763) (lf 9597722763)) (lf 792729753094504590) (lf 53331750395921) (lf 3195173)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 68725718605853) (lf 3244381)) (node (lf 10537361557) (lf 846779546229620890) (lf 68726792478765) (lf 133050571571216)) (node (lf 7046897705) (lf 1745101) (lf 8121131097) (lf 12886237248)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 14564335817) (lf 3162371)) (node (node (lf 1171471) (lf 983107) (lf 1171471) (lf 1171471)) (lf 132503030849709) (lf 6241853525) (lf 3359031)) (node (lf 31337759301641) (lf 100617327796375) (lf 13060772240729089523746) (lf 3539307)) (node (lf 352291) (lf 139101174472891) (lf 1657386792527921200) (lf 10469228572))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 6241755211) (lf 3457291)) (node (node (lf 10035389073414974177288) (lf 15704342618) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 8855301943827363070096) (lf 1728711) (lf 3522881)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 15571108038) (lf 3277175)) (node (lf 1417385) (lf 1581121) (lf 7718199347) (lf 133051376877596))) (node (node (node (lf 110511187435657) (lf 12483035194) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 1504246261309063238) (lf 3277083)) (node (node (lf 82814444134824463330082835) (lf 16241279077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8929043885775664726162) (lf 51133398212635) (lf 3539279)) (node (lf 102814874558611) (lf 33539064422427) (lf 1630362445917470762) (lf 10939924496)) (node (lf 100617059360903) (lf 1728707) (lf 139104664576213) (lf 15704342558))) (node (node (node (lf 11476787339) (lf 131954281152576) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 132505178579089) (lf 3326245)) (node (lf 17044108140563) (lf 16443187381) (lf 53332555702301) (lf 3440993)) (node (lf 14832607389) (lf 35738222026797) (lf 139104396091627) (lf 10200793112)) (node (lf 12416589993) (lf 1630279) (lf 8120901689) (lf 737315)))) (node (node (node (node (lf 1597587) (lf 11677679662) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 8560262142083443769480) (lf 3260675)) (node (node (lf 43433863553039) (lf 737358) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783057) (lf 7852433429) (lf 3391803)) (node (lf 10330428896601853558792) (lf 100617260679318) (lf 827491) (lf 3285391)) (node (lf 1400995) (lf 139100906021037) (lf 132507057856721) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 7315628109) (lf 3326221)) (node (node (lf 14026940559) (lf 16912449626) (lf 14026940559) (lf 14026940559)) (lf 63225878470707) (lf 118761350283414) (lf 3227973)) (node (lf 32437673631771) (lf 101717107974297) (lf 1908841) (lf 3187075)) (node (lf 1876141) (lf 175926223011888) (lf 134706483585203) (lf 1335326))) (node (node (node (lf 1006739467) (lf 131953878499386) (lf 1006739467) (lf 1006739467)) (lf 1360113478899417126) (lf 1712209) (lf 3522845)) (node (node (lf 12013723795) (lf 16912449637) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 1558296054712582170) (lf 3342675)) (node (lf 102265051635850) (lf 1414163272302936090) (lf 130307900334251) (lf 105562780467216)) (node (lf 6715398561535624495238) (lf 696397) (lf 1135041812513980596) (lf 16912449566))) (node (node (node (lf 13624500363) (lf 639043) (lf 13624500363) (lf 13624500363)) (lf 26941189333009) (lf 131955422757008) (lf 3309867)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 139103053652125) (lf 3539297)) (node (lf 157232243359758) (lf 68723570860085) (lf 139104127639725) (lf 102264782405656)) (node (lf 15637881001) (lf 1630343) (lf 2072701) (lf 15704342563))))) (node (node (node (node (node (lf 286727) (lf 16241680498) (lf 286727) (lf 286727)) (lf 32438747488267) (lf 5973352521) (lf 139104664527069)) (node (node (lf 9887797121271134789642) (lf 1597536) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62126769446957) (lf 12470512450370236071954) (lf 3506479)) (node (lf 10268893319) (lf 3825655831) (lf 53332555800657) (lf 3211625)) (node (lf 12953297041) (lf 35738221912093) (lf 9298240007368016167116) (lf 10201333784))) (node (node (node (lf 1543626759) (lf 131953073193006) (lf 1543626759) (lf 1543626759)) (lf 8633859947400709554314) (lf 58829174300683) (lf 3482023)) (node (node (lf 43433863667727) (lf 16107044942) (lf 43433863667727) (lf 43433863667727)) (lf 132503030833297) (lf 16443449557) (lf 3326269)) (node (lf 10268893321) (lf 35737953558553) (lf 1908965) (lf 3506545)) (node (lf 368681) (lf 139101174472877) (lf 1085497268139327664) (lf 10469621788))) (node (node (node (lf 40133852274697) (lf 12214796342) (lf 40133852274697) (lf 40133852274697)) (lf 15906218155) (lf 15906480331) (lf 3178773)) (node (node (lf 7674638247921714299016) (lf 16241279072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213615283) (lf 53332287234073) (lf 3211591)) (node (lf 32437673615371) (lf 106115288604825) (lf 16175145161) (lf 3473789)) (node (lf 30239724199943) (lf 106115490054320) (lf 133605831098546) (lf 548894))) (node (node (node (lf 5033385995) (lf 13087801408) (lf 5033385995) (lf 5033385995)) (lf 97318524510351) (lf 62128917192783) (lf 3490079)) (node (node (lf 1220629) (lf 138554169589866) (lf 1220629) (lf 1220629)) (lf 7852236853) (lf 68725987057755) (lf 3473755)) (node (lf 10478164980977407000588) (lf 103366643826858) (lf 1941613) (lf 15369109520)) (node (lf 3825606697) (lf 1679561) (lf 942135) (lf 12482723875)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 14564270279) (lf 139104597409980)) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (lf 91882494649641645356941328) (lf 5973385299) (lf 3326257)) (node (lf 819738705199775878) (lf 101717107957927) (lf 193520556769360) (lf 3391851)) (node (lf 12886179984) (lf 106115557187765) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 129206375243915) (lf 3178761)) (node (node (lf 95667176464522) (lf 786522) (lf 95667176464522) (lf 95667176464522)) (lf 132504104607889) (lf 9003002018649834406036) (lf 3440961)) (node (lf 119309428007061) (lf 35737953542169) (lf 15638225063) (lf 3309941)) (node (lf 1384611) (lf 7084401006900703232156) (lf 7852679251) (lf 15369207836))) (node (node (node (lf 92919001325703) (lf 13087752250) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 14832738445) (lf 3424537)) (node (node (lf 5570224147) (lf 15705350250) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 14564270233) (lf 3408207)) (node (lf 50031738707979) (lf 864792845495894168) (lf 1925227) (lf 83572547584016)) (node (lf 100616656707719) (lf 811075) (lf 68727597867061) (lf 786462))) (node (node (node (lf 11476770955) (lf 12885729344) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 62128917192777) (lf 3227941)) (node (node (lf 954862087250813074) (lf 16241328242) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154611) (lf 68725987057749) (lf 3318163)) (node (lf 14832345243) (lf 102816283967642) (lf 110016382146554406048989228) (lf 9664659472)) (node (lf 11879653543) (lf 1876173) (lf 8121131065) (lf 1597603)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 15638077641) (lf 3187075)) (node (node (lf 43431850270727) (lf 1597560) (lf 43431850270727) (lf 43431850270727)) (lf 106114751783081) (lf 7852466261) (lf 3424567)) (node (lf 48929945346057) (lf 101167352135846) (lf 13060808269526108487714) (lf 3244397)) (node (lf 417827) (lf 103916399665309) (lf 13577312604388730732592) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 12214452278) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 5167996941) (lf 3178765)) (node (node (lf 10035389090457605750796) (lf 16107044954) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1466419) (lf 1728663) (lf 3547567)) (node (lf 1269787) (lf 66524816023577) (lf 15571108006) (lf 3309943)) (node (lf 1482921) (lf 35738222010417) (lf 13651113095330339110962) (lf 10469965852))) (node (node (node (lf 900812294115631238) (lf 12483076154) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 1504246261309063182) (lf 3375389)) (node (node (lf 10134659219) (lf 16242221170) (lf 10134659219) (lf 10134659219)) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3162451)) (node (lf 102814874558603) (lf 11584825526706189451290) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 12282355879) (lf 1859779) (lf 139104664576181) (lf 16107044894))) (node (node (node (lf 13624270987) (lf 133053792796736) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 132505178546321) (lf 3162407)) (node (lf 17044108140551) (lf 12685058197) (lf 68725987057693) (lf 3473761)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 132507057873101) (lf 10939990040)) (node (lf 11879653513) (lf 1468213065706651654) (lf 66528306077785) (lf 1335386)))) (node (node (node (node (lf 873787397950750854) (lf 11677728814) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361715851) (lf 1663051) (lf 3293443)) (node (node (lf 25840603750411) (lf 786510) (lf 25840603750411) (lf 25840603750411)) (lf 132504104607919) (lf 14832804051) (lf 3473723)) (node (lf 10330573028832560988180) (lf 1515577) (lf 860261) (lf 3375473)) (node (lf 1466531) (lf 139100906021021) (lf 132507057856689) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234829) (lf 6241755149) (lf 3457297)) (node (node (lf 11879456909) (lf 827488) (lf 11879456909) (lf 11879456909)) (lf 92487031301390908245950482) (lf 1777753) (lf 3260741)) (node (lf 50029859676187) (lf 106115288719529) (lf 66528037642313) (lf 3219847)) (node (lf 1876149) (lf 175926222979120) (lf 133605898215603) (lf 11677319198))) (node (node (node (lf 2885787659) (lf 133053390143546) (lf 2885787659) (lf 2885787659)) (lf 1360113478899417102) (lf 53331750412365) (lf 3359007)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 1558295504352788506) (lf 3211609)) (node (lf 102264984453258) (lf 1414162721943142426) (lf 129758144512202) (lf 13087408144)) (node (lf 1384489) (lf 11953940565911115726914) (lf 1103514964915290292) (lf 11677319203))) (node (node (node (lf 7453250302387237781643) (lf 1597518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622097) (lf 131955422724240) (lf 3326251)) (node (lf 10256632912558071889926) (lf 1499191) (lf 138553297895628) (lf 3162467)) (node (lf 157232243326990) (lf 68723570860077) (lf 139104396091597) (lf 105563317338136)) (node (lf 15637749897) (lf 1646665) (lf 1711436585663037532) (lf 15704809578))))) (node (node (node (node (node (lf 155659) (lf 983075) (lf 155659) (lf 155659)) (lf 58827831894059) (lf 7047159881) (lf 139104664527037)) (node (node (lf 86321394720907) (lf 1876163) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446953) (lf 16309199059) (lf 3522863)) (node (lf 12282175639) (lf 3691405335) (lf 1585320401323098192) (lf 3309929)) (node (lf 12953264273) (lf 68723839311917) (lf 8855504637150434525356) (lf 15369175064))) (node (node (node (lf 4764852231) (lf 133052584837166) (lf 4764852231) (lf 4764852231)) (lf 8633913990596238000266) (lf 58829979607051) (lf 3514795)) (node (node (lf 96216999387275) (lf 16241279054) (lf 96216999387275) (lf 96216999387275)) (lf 106114751733905) (lf 14564368533) (lf 3350935)) (node (lf 12416393367) (lf 66524816023607) (lf 1941733) (lf 3539313)) (node (lf 434217) (lf 139101174472861) (lf 132506990543024) (lf 10469720092))) (node (node (node (lf 9740205152083120300038) (lf 138550679928886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12685025453) (lf 14832771277) (lf 3277077)) (node (node (lf 1543675923) (lf 983136) (lf 1543675923) (lf 1543675923)) (lf 133602810945683) (lf 66526963769369) (lf 3342663)) (node (lf 50029859659787) (lf 864792845495992488) (lf 16175145129) (lf 3506557)) (node (lf 10846928731713944436742) (lf 581699) (lf 2007157) (lf 1597470))) (node (node (node (lf 5033517067) (lf 12885540928) (lf 5033517067) (lf 5033517067)) (lf 97318524477583) (lf 53331750412305) (lf 3522847)) (node (node (lf 10182981059645284720658) (lf 133057014022256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622771) (lf 53332555816989) (lf 3490139)) (node (lf 10478164998020038606868) (lf 103366643826842) (lf 68727060930667) (lf 128652524994576)) (node (lf 7046832169) (lf 1745097) (lf 205616728391734) (lf 12483584058)))) (node (node (node (node (lf 1335431) (lf 100067235512366) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 15638012103) (lf 139104597278908)) (node (node (lf 112711552966797) (lf 16241279043) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 7852433491) (lf 3162419)) (node (lf 1253401) (lf 101717107957911) (lf 1585320401323098192) (lf 3457387)) (node (lf 12886147216) (lf 106115557187757) (lf 62129722695729) (lf 10201530392))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 128656552321218) (lf 3211529)) (node (node (lf 95667176464518) (lf 827482) (lf 95667176464518) (lf 95667176464518)) (lf 7084346957107568115856) (lf 1777875) (lf 3473729)) (node (lf 12416393353) (lf 66524816023605) (lf 15637995687) (lf 3342709)) (node (lf 1417379) (lf 9298010295745849426076) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 110512261111943) (lf 12482887738) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 15906480269) (lf 3522841)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 119311240331416) (lf 3457359)) (node (lf 85231410240267290920763402) (lf 864792845361676440) (lf 59930564976683) (lf 85771570872336)) (node (lf 12282306727) (lf 1630403) (lf 112434528969722038816768052) (lf 827422))) (node (node (node (lf 13624254603) (lf 15369502784) (lf 13624254603) (lf 13624254603)) (lf 96768768688270) (lf 53331750363153) (lf 3260709)) (node (node (lf 954862087519248530) (lf 138554706460786) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685090997) (lf 53332555767837) (lf 3375457)) (node (lf 12684861589) (lf 1548349) (lf 110016824868412175078228012) (lf 138548129792016)) (node (lf 12416524455) (lf 1876181) (lf 8121032793) (lf 639011)))) (node (node (node (node (lf 1597579) (lf 13087653934) (lf 1597579) (lf 1597579)) (lf 129204227498123) (lf 15638143177) (lf 3195139)) (node (node (lf 25840603766799) (lf 16912449603) (lf 25840603766799) (lf 25840603766799)) (lf 97318524493969) (lf 5973385237) (lf 3211577)) (node (lf 48932092846103) (lf 101167352135830) (lf 16309379299) (lf 3309933)) (node (lf 811043) (lf 139100906021045) (lf 1657386792527724592) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 12214550582) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 7315529805) (lf 3244301)) (node (node (lf 10035389090457605750792) (lf 16241279066) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 32439284441139) (lf 14161600663) (lf 3178821)) (node (lf 17044376608787) (lf 94300641405253634983526424) (lf 15570878630) (lf 3424633)) (node (lf 1876137) (lf 1441187618913452080) (lf 134706483716307) (lf 138548935098396))) (node (node (node (lf 900812294652502150) (lf 15369453626) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189349391) (lf 1504246261309030414) (lf 3391773)) (node (node (lf 12013707411) (lf 983141) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 12765561280206010400794) (lf 3277139)) (node (lf 85772310036618) (lf 1414163272303001642) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 11745419399) (lf 630857) (lf 134706483601589) (lf 16241279006))) (node (node (node (lf 11476885643) (lf 12885884992) (lf 11476885643) (lf 11476885643)) (lf 35737416622125) (lf 131955422757064) (lf 3211559)) (node (lf 30238650343447) (lf 16443220149) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 17044242358287) (lf 68723839311931) (lf 132507057873069) (lf 95667712540696)) (node (lf 15637815465) (lf 1646791) (lf 66527500640313) (lf 786467)))) (node (node (node (node (lf 1105927) (lf 11677769774) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 50033081294923) (lf 3326211)) (node (node (lf 43432789794827) (lf 827470) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849681) (lf 16443416787) (lf 3506491)) (node (lf 10330573028832560971784) (lf 35737953558581) (lf 893029) (lf 3408241)) (node (lf 1859747) (lf 106115557138589) (lf 132506789224625) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 128655075131446) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 7315496973) (lf 3490065)) (node (node (lf 14026940557) (lf 1876064) (lf 14026940557) (lf 14026940557)) (lf 102816619602099) (lf 66526963769429) (lf 3293509)) (node (lf 50031738724379) (lf 106115288719513) (lf 66528037642281) (lf 3375485)) (node (lf 1026919682631073954) (lf 106115557171377) (lf 134156727894226) (lf 12214255646))) (node (node (node (lf 1812062219) (lf 12483231802) (lf 1812062219) (lf 1812062219)) (lf 1360113478899384334) (lf 62127843434573) (lf 3408159)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 3825639445) (lf 1810525) (lf 3277145)) (node (lf 1286173) (lf 103916399648939) (lf 129758144512170) (lf 9664315408)) (node (lf 3288670247) (lf 1646787) (lf 1135041811574325428) (lf 11678277678))) (node (node (node (lf 15944059559947) (lf 737347) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446959) (lf 1728595) (lf 3359023)) (node (lf 100615582834835) (lf 3825655859) (lf 121510263619740) (lf 3195235)) (node (lf 1288046537603203086) (lf 68723570860061) (lf 139104396091565) (lf 13087473688)) (node (lf 8560118009301034123400) (lf 5973286983) (lf 1711436585663037500) (lf 16107044899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ce3b182811039 0x23d614082891025 0x23d43aa827f0eb5 0x23de232845291eb) (w 0x197247cc41307e1 0x23f635488fb8e96 0x1e2a47fc74b0d51 0x240647488c3098e)) (q (w 0xd9a481c14902f1 0x18a4359490581b2 0x1ac2484c3bd120f 0x242e33283bd0c4e) (w 0x1cda486c13506cd 0x145c29947378e72 0x244626683f0921f 0x1bba489c74b0cfd))) (q (q (w 0x245e0be891591f6 0x1a6248cc9150a19 0x1bb433846998e96 0xf7448dc1ab0d7e) (w 0x247e47f867e923b 0x24861e883d50ab9 0x152a491c31d062d 0x1d2c38e492583e2)) (q (w 0x24a628b855c924f 0x1c52333c6290ccd 0xf742b786bb0e62 0x18fe37c863e8adf) (w 0xda2495c21b04e5 0x97409a892d8402 0x197433f892f82f6 0x74c18c49318c56)))) (q (q (q (w 0x16dc2ae49338206 0x24de489871c926b 0x1ec249cc27f0779 0x198a49dc8b509ce) (w 0x157a49ec6830e46 0x11c4286493f8a2e 0x250e0a4817a9283 0x1f044a2c20704b9)) (q (w 0x17dc2cc49478f7a 0x1bbc38e83bd0a1a 0xb3c00e45f78d52 0x145c45b4949833a) (w 0x1cec347494b8bc2 0x1a3e0d582bd0cd2 0x168a4a6c2f30bbd 0x15942b388b50526))) (q (q (w 0x9bc03a8560929f 0x5ec1b7890c92a3 0x189435486630772 0x19fe33f86830c56) (w 0xb424a9c0f702f9 0x914306495585ce 0x1a6435449578482 0xddc1dc835712b3)) (q (w 0x25762b985a092b7 0x257e312868304bd 0x258e0be89618cc6 0x5f24b2c1d50a69) (w 0x21824b3c3bb11fa 0x6fa4b4c8790722 0xe74424496b8686 0x142a4b4c969074e))))) (q (q (q (q (w 0x1d0c378496d922e 0x1be437b496f8e82 0x142c4b9c6b112e3 0x1b3a4bbc3bb12eb) (w 0x1be436846cf8e46 0x1a524bcc6850da3 0x245428546238c46 0x1d043a186aa8d2b)) (q (w 0x189c35883ba92f7 0x1d2c370497d8dee 0x1a7a4c0c6ef12ff 0x1d0c34d49838c4e) (w 0x1b9a4c3c65f130b 0x1fd400e49839306 0x25fc39f47f59102 0x203444c801c9313))) (q (q (w 0x21943f5801c9133 0x1fe4442801c8fd7 0x21343f3801c8ff3 0x191c38d866e8fcf) (w 0x1f4a323c0e70356 0xd144b54865840e 0x2446265891092d7 0x1a0a4c5c1d504d9)) (q (w 0x257c35746838c4a 0x56c009815892bf 0x1aa43a5869282b3 0x1a4e15a835882b7) (w 0x263629385290c15 0x1c9a32ec9270cb9 0x1acc4c7c5990c52 0x22a42f188348d67)))) (q (q (q (w 0x20cc3f1801c9323 0x264e31486868fc7 0xc6a4cac20f04dd 0x1d0c3a0499783aa) (w 0x199631386649333 0x25de3e189770f99 0x6ac34b873d0cd5 0x2374406896a9337)) (q (w 0x6fa4cec38f0726 0x1adc1ee499f851e 0x66c0ce83649343 0x149c294860c9347) (w 0x25ae4d1896b134b 0x203646e880d037d 0x23761a1834512d6 0x25ae3df85e30fb1))) (q (q (w 0x18860d586210ce5 0x19ce1ee82df1235 0xc3400e807104e5 0x8341b4836501be) (w 0x267e14a899e9237 0xe3c1e2823f06c9 0x148c29485c09347 0xd9c03b8364934f)) (q (w 0x26ae48986ee9353 0x26b640e82190ff1 0x115a4d7c21b04d9 0x1bbc4d8c62b0d96) (w 0x178443a49b38a16 0x21da4dbc877136b 0x231a4dcc82f0bc6 0x26f641c89bb8bc6)))))) (q (q (q (q (q (w 0x189e31386f70a16 0x143a4dfc29d0789 0x257c1dd49c192de 0x27160ea82709387) (w 0x1d2c36549c7853a 0x1b8a4e5c6ef1393 0x145c2e249cd8e86 0x27463678662939f)) (q (w 0x15f42d349d388ae 0x72c2a3853693ab 0x6640ce831493af 0x267c174831493b3) (w 0x14da4cfc9d903aa 0x75413949d983aa 0xddc1ba87b693b7 0x1ecc1ba885c93bb))) (q (q (w 0x1ebc1c488e493bf 0xf3c1ea853893c3 0x2796485817c93c7 0x266e46b899b066d) (w 0x279e3ef88170039 0x1fc643e87f10039 0x22b24f4c2eb01dd 0x16fa4f5c7a9027a)) (q (w 0x5d24f6c5230a52 0xd924f7c4fb0756 0xc5a4f8c38d057e 0x16a207fc0ff0592) (w 0x1c82209c413082e 0x13ac45649f38c4a 0x15824fac7a91192 0x1c2a4fbc241049a)))) (q (q (q (w 0x81c1ad49f98e96 0x6d41a449fb86fe 0x6e41a54349869a 0x9f41de434d8366) (w 0x27fe49b859293fb 0xee4500c8ff0e15 0xabe0f982ae9407 0x1622502c97b0771)) (q (w 0x1aa41dc4a078a4e 0xee44ac83589413 0x283639d86129417 0x283e0d580090cd2) (w 0x169a394c7430e51 0x247c1dd4a1184ea 0x9f41bb8a1384ba 0x18543098008942b))) (q (q (w 0x18ac38585528c27 0x1c2e4cc871e8c2b 0x1a0238fc23f044d 0x1a6e34d8a178e86) (w 0x286619283270f1d 0x20a24acc95906b5 0x204a50dc85f040e 0x1a8250ec80f064e)) (q (w 0x159430146298c52 0x287e1bf86008d43 0x17f2510c6990e7d 0x1e42b14a2389ea) (w 0x105423c4a2580ee 0x158a513c5a30b4e 0xef2514c07300ea 0x249c3654a2b864e))))) (q (q (q (q (w 0x189631286ae8d97 0x1c82493c4a909fd 0x28b61de86258c4a 0x1772517c5730c15) (w 0x280c2a84a31894a 0x28ce391870e9407 0xbdc3054a358d3a 0x91c1374a378c22)) (q (w 0xe843074a398482 0x28f615d83589477 0xd6a51fc2070aa9 0x1d0c3864a35946a) (w 0x290e19e83c49483 0x1842522c29704e1 0x18a41ab4a478aca 0x292e2a285a09493))) (q (q (w 0x1c3249bc93704b9 0x12a4308470d942e 0x1b5639d86d4942f 0x1cec3644a4d8d6e) (w 0xf7421486b70d93 0x293e1c9860e8853 0x1da2528c5a910e5 0x9fc529c82504fa)) (q (w 0x23d45294a5584a6 0x295e2b3860294a7 0x165a195c32b10ed 0x27fc12f4a598ace) (w 0x28462b28a1093ff 0x7fa52dc1b3069d 0x8741394a5d8a76 0x298649b859694bf)))) (q (q (q (w 0x72343c98f0d0d 0x180a3bac77f0eea 0x1ada315c62b0e7e 0x1ade1ee8009141a) (w 0x1dfe15b82b9141d 0x263e30482f70bbd 0xc6a0d6c1ad0039 0xb2c1b64a0d8596)) (q (w 0x29961c7836894c7 0x140a4bec97d0a11 0x1c92280c50107d6 0x7bc0df45038df2) (w 0xc5c18d82ef042a 0x1c96165836706da 0x312533c4a90b7d 0x9ba226c447089a))) (q (q (w 0x8f448e4a698536 0xcbc199849b087e 0x59c0b486010c06 0x1aa432a873f0772) (w 0x245648a85088cab 0xb2c2e24a6b82f2 0x29be3a1865e94db 0x29c620f84230d6d)) (q (w 0x19561c4813d0ca9 0xd6a539c5170b7d 0xe241dc4a75930e 0xbb42dd85dc94ef) (w 0x1626225858894f3 0x18ae26a862b0dc1 0x141a53dc2a90b45 0x119453ec4551396))))))) (q (q (q (q (q (q (w 0x2a062b3855094ff 0xc6018841100ad 0x240c208ca6f0dc5 0x136a371c14909b6) (w 0x1622537c421027a 0x16262d485a10496 0x1c3c541c7230dc9 0x10842ab84d50e1f)) (q (w 0x7410781be950b 0xfc2543c1d70396 0x2a2620985a30b02 0x2a2e17682f706c9) (w 0x119c48cc91902f5 0x4ec0bc4a8d8132 0x2a4627284da951f 0x1364549c9810a11))) (q (q (w 0x140e28186f6952b 0x170237bc2870b25 0x14fc37b4a978596 0x2a662bd85de8def) (w 0x2a6e0df85770a95 0xb0c54d4a9d8bae 0x7c41f88a9d0b82 0x1c8454184dc9537)) (q (w 0x119440885910292 0x12d43de881d0e4a 0x206c41087df08fe 0xbb454c81be9507) (w 0x209454185bf0b8a 0x76c54d83e70a8a 0x14cc29c853b03e2 0x145c40b88210fbe)))) (q (q (q (w 0x28741dc4a838aca 0xda41c8836f1026 0x4f440887990e4a 0x1aac3708a910292) (w 0x1d0439f87430e96 0x20a441584e50bfa 0x20741f885c70ba6 0xfdc25c87bd0b7e)) (q (w 0x206440d8a830966 0x107421680790aca 0x20843ef85630abe 0xb42392c517102e) (w 0x16fc2e2821f0bae 0x4c3ef85170e4a 0x14344e584528e97 0x2a6623285909507))) (q (q (w 0x73c54dc5470a69 0x174c0df858b153f 0x1c942df82170bae 0xfac41087df0a2e) (w 0x2a86230850c8e4b 0x1d2a551c4c70a11 0x1bc428447258e4a 0x1d063a087430e97)) (q (w 0x158c4a482450441 0x205c39285170b8a 0x178c4074aa58fbe 0x20a43ef801d059a) (w 0x2a9440b85590b8a 0xe743cc45598e4a 0x2a961a083188e4b 0x140c2c84aa7839a))))) (q (q (q (q (w 0x1b041ee4aa98a12 0x2aae0c087548d83 0x6fc2c581d11535 0x14cc01d85349537) (w 0x174c54d81b3153a 0xfac28b85bf0bae 0x156641087df0ab2 0x180a54dc1070eed)) (q (w 0x25ee1bb83b912f6 0x2a76377845b0a15 0x2522556c6ef0a15 0x241c53b4aaf843e) (w 0xd62558c5090df6 0x11942854ab386fe 0x2ade2328596956b 0x16fc2e282ed0bbd))) (q (q (w 0x15e455dc5171573 0x205c410855907e2 0x2af64c0850a8ab3 0x1c8439186f50a15) (w 0x1bd42864abf8b22 0x1c862c887210e46 0x14d2560c1f30631 0x121c1f84ac3839e)) (q (w 0x1aee35d83dc958b 0x17f2563ca9309a9 0x1c2c2fe4ac98bd2 0x1c2e2f785eb0b22) (w 0x249629989250a71 0x1562565c53b0b21 0x208428b89250966 0x2b342ba8ac4959b)))) (q (q (q (w 0x15662ac88171042 0x2b16100841d0ac1 0x12ea566c14906b9 0x3c40be4acf8076) (w 0x2b4e0a484da95a3 0xee235fc6bf07b9 0x272c2854ad5866a 0x119c04c8ad788aa)) (q (w 0x4f4392881095b3 0x29341ee47258292 0x1b9e37c86e69023 0x1b82526c4df0a15) (w 0x1ec21846e191fe 0x2a6a47fc55f0aba 0x28764098a1d066a 0x137c272860b1055))) (q (q (w 0xd7c12082209537 0x1ec40b843095b7 0x145c2ae893f07d6 0x28843004add8ab2) (w 0x2b6c3088ab89443 0x1f7c49f85c500f6 0x205c56e83f10886 0x156428b855d1042)) (q (w 0x2b6e04c817a8fbf 0xef256ec3f308ad 0xe418a4adf864a 0x274c0bd4ae1862e) (w 0x27a2571c09913a7 0x67416a49e981ae 0x76e0cc81da85ab 0x14622eec5290bb9)))))) (q (q (q (q (q (w 0x6741694519833e 0x8860cd822085a7 0x89a111c19b0445 0x66c11242278336) (w 0x10c61e88430844b 0xb422edc5290bb5 0x14a44a642d1833a 0x177e29485de929b)) (q (w 0x161a114c19b0451 0xf4421745878a4e 0x152e292854a885f 0x16122c5c5270b15) (w 0x6744aa45858a4e 0x294e1d98a5292ab 0x1c7a518c5291461 0x14a453c471f8336))) (q (q (w 0x263e254898e94f3 0xfd22a0c51d0a81 0xf2421543f5878e 0x82e0c9820a8857) (w 0x17422a1c51d0a85 0x14842e745d18a42 0xaf60ca82bc8b9f 0x15b22b8c51f0ae1)) (q (w 0xf2c242456d8a3e 0x8260c98208890b 0x14520e3c191038d 0x65c2894515832e) (w 0x27be04789ee8a27 0x2372553c103154d 0x65434748dd933a 0x26761df899e8d1f)))) (q (q (q (w 0x2a1a4cdc8071335 0xf24538499f8336 0x246e0d7891a94e3 0x2230ec61d0011) (w 0x185c004461f8c3e 0x186630c80088c2f 0x1a2004c61b0011 0x190c06940698c66)) (q (w 0x186e33481aa81a7 0x6aa319c66b0355 0x19bc0d546438cda 0x6ae33881aa8cd3) (w 0xf72335c6b907b9 0x1ccc2f343dd8d7a 0x179e39a85e68cdb 0x193232bc7430cad))) (q (q (w 0x1ce4069464d8e72 0x18f6391863c81a7 0x1962034c72300d1 0x1ad432046598df2) (w 0x193e35a864e8c83 0x1bf232dc6b50cb5 0x1cec361466f8e76 0x19d639d86748ce3)) (q (w 0x1bfa33cc73b0cf1 0x1cf430b46b58e7a 0x18ce39e86328c2f 0x18c2335c73d0cd5) (w 0x1cc430c46318e62 0x190e39886428c33 0x2235cc7310d75 0x1c6c33440098e36))))) (q (q (q (q (w 0xf7638d83dc8cd3 0x1b6231cc6ed0c71 0x1bb430e46bb8dda 0x1af637686be8c3b) (w 0x192231dc6a70c75 0x1a9c33e46498d4e 0x1a36353868c8cfb 0x1a92348c6a70d21)) (q (w 0x1a9c30f46a58d4e 0x6660cc801c8c3f 0x720d8c1b10039 0x66c00e419f833e) (w 0x6760ce801c8337 0x720d7c1af0039 0x201400e46a78f76 0x1b0e400801c8d7f))) (q (q (w 0x7236cc7970039 0x1ff400e46ed9012 0x763a9801c8df3 0x6fa007c00f037d) (w 0x640df4015802a 0x6fe3f681be8033 0x144a28ac3cd0a29 0x146c28a43cd879a)) (q (w 0xf3628d83cc8a27 0x29e228ac5230a31 0x14a44c74519893e 0x67e1ea819e8dfb) (w 0x1a9a0dfc887037d 0x224435f46a78f8e 0x1b0e44686c28d7f 0x1bb236cc7a30db1)))) (q (q (q (w 0x222437c46ed912a 0x763ae801c8df3 0x1b3237fc1d905a1 0x26141ac471b939a) (w 0x1cc609f8ab28e47 0x2552399c6671205 0x3c0ce4735861e 0x112c2d34739802a)) (q (w 0x1cf603b82248e77 0x1d0e1b3807702ad 0xdb41b382410449 0x1d7600980e10ea7) (w 0x5ea3cbc3530aa9 0x70418c47a38822 0x1c8e391865e8f77 0x17123f6c49d14cd))) (q (q (w 0x5ea24fc5c1093e 0x200622c87fd93a2 0x16842d4824b140d 0x202620884dc900b) (w 0x221e307824d0b0d 0x136a4c7c3870c41 0x13ac09f86031312 0xfcc4924a6786fe)) (q (w 0x2a1e2758a6e94f3 0x1542559c9f30b2d 0x177c2e14ae58a22 0x144c30f870295cf) (w 0x2bae13a83ba95d3 0x5400c800f13cd 0x2bbe23f85c295db 0x8045454af1856a)))))))) (q (q (q (q (q (q (q (w 0xc5c0e7834e95e7 0x1ff422a4af5941a 0x1ff257bc0990ffb 0x5ea57cc09908d2) (w 0xad44914afb8126 0x2bf652085509247 0x29c257fc3930c21 0x241c1dc4b018906)) (q (w 0x2c162f088289607 0x18aa57ecafd0d99 0x169a315c5670842 0xee2583c6030aca) (w 0x1b2c2294b0991fa 0x15dc2d34b0b8b22 0x2c3e1ce860e961b 0x2c462b182450b15))) (q (q (w 0x1c5a589c0350331 0x8ec38bc56d0d7a 0x4cc0e78054962b 0x2c6609d8ada962f) (w 0x164258dc2750b31 0x28843984b1d8ace 0x288627585b30b5a 0x2b6a443c8870c15)) (q (w 0x1acc1de4b1f8292 0x4f427584d88d67 0x2c8e17b86109643 0x182c30882f70bb9) (w 0xfd41ec8484964b 0x33c30f86c70db6 0x135426d802700be 0x2bac2d14b2791ee)))) (q (q (q (w 0x1544119857095d7 0x15945724b298aae 0x2cae4b8850c95cb 0x2bb2575caeb0d62) (w 0x116c5754aed9042 0x204c57685470b42 0x17541b783a70756 0x137c2be8a9b0c22)) (q (w 0x2c0a575c4e70f32 0x204c3bb8713066a 0xe9c28880eb0aa2 0x16fc256856506de) (w 0x174c2438a9b0c1e 0x139c3cc8aeb07e2 0x2c0e410881709be 0x1352408c8110909))) (q (q (w 0x9c1fa4b2d8842 0x119422a88f7165f 0x9c30f86c69663 0x13e427d83f09667) (w 0x1e6459bc611166b 0x208440b813d0e4a 0x1352392c4db0f7a 0x145c23f855d083a)) (q (w 0x10843924b398fbe 0x1842392cb391046 0x33c30f4b3b848e 0x18c0138b3d8d8e) (w 0x23dc26a84db167f 0x10842aa8a7f1662 0x156455488230a7a 0x11943ee88150aca))))) (q (q (q (q (w 0x2cc42898afc9683 0x19ac35e86c50e02 0x2a0e2108a8295fb 0x1ddc28883351405) (w 0x208440b89110b7e 0x114c3628b2e9407 0x130c282866b08aa 0x2d0e25989249663)) (q (w 0x178441387df0a2e 0x2d1641488211046 0x60440988f50bed 0x131c3cc87770306) (w 0x2d1e285850d09ce 0x14ca2b6c7150ad9 0x13625a4c3f70a8a 0x2afa5a5c13508fe))) (q (q (w 0x2afe23285650bde 0x209c4158abd0e49 0x145c47f4b4d960a 0x25fc26a84211046) (w 0x12ec23f850b0dde 0x41c5a683e507ee 0x205c55f85e3101e 0x1ddc5828827097a)) (q (w 0x20942328829098e 0x2d3e1f288fe957f 0x159c4118517168a 0x205c55f870b0aca) (w 0x119458288271052 0x145c5a44abf904a 0x2d460678484968b 0x2d4e207840b0b41)))) (q (q (q (w 0x2d562d384150b45 0x2bb25abcb450ab1 0x12ec1618531154a 0x174c24385bf0b86) (w 0x205c2be857f07e2 0x1c02552c1071042 0x33c28984850d76 0x27e454884d50aa2)) (q (w 0x1aee2fe873f12fe 0x16f4576833b062d 0xfdc29b84bb039e 0x15fc55285451692) (w 0x208c21086bb1056 0x41c413856516ae 0xfec0ec8538954b 0x1f7c216848913ce))) (q (q (w 0x145c5a2855d11fe 0xef4409442d902e 0x241c3efc275055a 0x119c37485a70eaa) (w 0x20ac5a6872508b6 0x203c55285f3104e 0x1ddc55f85eb0bc6 0x12f441484bf098e)) (q (w 0x2d4426a4725960a 0x2cbc2294b4d9522 0x1f7c3aa4b2f88aa 0x2cbc22d84670b4e) (w 0x1ba437289070d9e 0xf7436286d7169a 0x207c35d85690cd6 0x13fa2b4c421102a)))))) (q (q (q (q (q (w 0x183419f82af0756 0x16dc23a83170c16 0x2d2425d85a10b7a 0xf9c5a98b550a8a) (w 0x15a4415872507ca 0x41c552842d1046 0x178c2f985eb101e 0x209c25f84c3097a)) (q (w 0x20a42638777160a 0x9d41de42af957e 0x23dc59f8b2e8ad3 0x155453f84d509b6) (w 0x14ec48788230842 0x2d0455483fd07ee 0x11943ee88150aca 0x145c5a78b388d77))) (q (q (w 0x2c9c53f4725902e 0x1aec39288230842 0x1bbc4e4897f13f2 0x1f7440a84650a0e) (w 0xabc58288271052 0x1c9615685a88d77 0xfc42fe857d1055 0x208440b848b091e)) (q (w 0x2d5c21647df8aca 0x9c0678ae8885b 0x136c26a855100be 0x25fc4fc845308aa) (w 0x108428386ef1392 0x2afe4b88508954b 0x33c40887410fbd 0x205440f84db09aa)))) (q (q (q (w 0x2afc38847df9526 0x2d24288855115d3 0x2a94230845d0fbe 0xabc3ee88150aca) (w 0x203c21688230842 0x1aec41288290bc6 0x2cba3efcb05104e 0x1b5c362848507b2)) (q (w 0x9c06780090c2e 0x115426d84d500be 0x1bbc4e4897f08a6 0xb0c18b43d98a0e) (w 0x2bb418e8a1d154b 0x151c15282ad0bf2 0x20a42d085a70a76 0x123c28486f30e6e))) (q (q (w 0x136c26a80cf1022 0x208c2108815103e 0x25fc413880f085a 0x119c3aa85090dde) (w 0xf6422d846108ba 0x10b441184210fbe 0x1aec41285e3101e 0x20a43ee8815055e)) (q (w 0x208a157cb05104e 0x2cc420e84211252 0x13842718815103e 0x134c56d8aaa87b3) (w 0x199c4e48b310f7a 0x15942c887270e3a 0x1ddc28284e70f32 0x138c40a881f098e))))) (q (q (q (q (w 0x1bd45a346bb89c2 0x1aec1ec86cf1392 0xf664138505104a 0x2cc43668a411651) (w 0x163421688230842 0x17bc289880f07b2 0x1af438a87010bc6 0x205440f84c30d72)) (q (w 0x138c58288271052 0xf6615784e109ca 0x129435dc4870b7d 0x2d2458183f10d9b) (w 0x208c21085510a22 0x208440b856516ae 0x1c06272882b15d6 0xfdc38ac1cf0a6d))) (q (q (w 0x1aee2e986ba8fbb 0x1dde19a81810eed 0xab440983bd1026 0x1f7e2a285a904ea) (w 0x183c409836f1405 0xfc42e98487030a 0x119c3aa87df1606 0x137c410881708b6)) (q (w 0x20ac57584e70f32 0x10b4411842109ca 0x241c2b285e3101e 0xabc1ec87010e26) (w 0x14344148b05104e 0xf64380871112e2 0x2c144138829055e 0xfc42a387dc885b)))) (q (q (q (w 0xeac1d485d315da 0x2bac21686111536 0x1e6426f8821102e 0xabc272882b09ce) (w 0x203c1ec8b05104e 0x2b2a216c8290bc6 0x208c4e4890f0e3a 0x11944138afd165e)) (q (w 0x205440f866b0d8a 0x1d562ea85c08e03 0x152457687dd8586 0x208c28b890f0af6) (w 0xff41fb87010842 0x1c82380c565104e 0x208c2108afd0a7a 0x207c2b287010ab2))) (q (q (w 0x138c5828827102a 0xabc272882b09c2 0x20a42f1880f07b2 0x14f6216882508ca) (w 0xeec1dc877711e9 0x143440986fb120e 0x20a4308836f074e 0x1e64272882b09be)) (q (w 0x73c18c455989ce 0x119429e85588e03 0xabc1ec842d104a 0x1ae437584f6855f) (w 0x10b6232850c87b3 0x1c2227bcb4907e1 0x1d04300453d8c42 0xee44b985088ab3))))))) (q (q (q (q (q (q (w 0xabe157881a8d73 0x14d2375c9e90265 0x2832207c539081e 0xe4c1b4470983b2) (w 0x15cc49a8a2e8e83 0x24a422188fe8eef 0x1a540bc47998a2e 0x204e16285c08fbf)) (q (w 0x87c40ac15506d1 0x19562758654902f 0x162a3aec0e30eb9 0x207e2b1855d042a) (w 0xe3c410c21506d1 0xf942a288049047 0x197c4e68b20904b 0xabe157881c9057))) (q (q (w 0xc5247fc54512b9 0x188439749358596 0x280e27a850a93d3 0x1b2e22a86cb0b2d) (w 0x76a50ec2ad0b4d 0x15f43054a9b8076 0x14d454d85329557 0xc6417382d49537)) (q (w 0x111c47c4acb8636 0x27dc30848f98946 0x15e41f84aeb8af6 0x2dc08a817c95fb) (w 0x2c0e1bb83b8822b 0x1842582c3770775 0xb4a593c57b0736 0xb4e1b2836901be)))) (q (q (q (w 0xc6a594c53b0a65 0x2ce60848b318592 0x2cfe1ca82bf06cd 0x15ec5a0c3ab0c21) (w 0x2d364fc8a80968f 0x2c025a7c5830c21 0xddc4be44818902 0x2d464c084da9603)) (q (w 0x18025a9c45b0b4d 0x8541b24a05940a 0x105c4874b578596 0x159c5544b59881a) (w 0x9343074b5b88ca 0x2436165890c96bb 0xc625afc0f702f1 0x1c42081c10303b2))) (q (q (w 0xb2c1b34b6192e2 0x2c762328b1c96c7 0xda25b2c3830771 0x18325b3c21513ee) (w 0xe3c1e24b698afe 0x2db6122822096d7 0x10ae4d086c90855 0x169a364c57b0c19)) (q (w 0x165a5b7c577054a 0x17243004b718a06 0x2dd61f384fe96e7 0x2dde14282870c41) (w 0x173a5bcc13502f5 0x173a396c6bd0e5a 0x125439649e993d2 0xb9630185fd05ca))))) (q (q (q (q (w 0x169a484c9090df5 0x151c53d4b7b8546 0x2dfe208817e96fb 0x155a5c0c2c70b85) (w 0xad42e04b838402 0x14cc20b8924970b 0xabe1578818970f 0xd9a40cc5030b31)) (q (w 0x260c1ad4b899292 0x2e2e15a83149307 0x18325c6c0f70dc5 0x9d41e24b8f8496) (w 0x11c45b889409723 0x2e4e40c850c9283 0x152a5cac5170b81 0x13625cbc41703ee))) (q (q (w 0x145c4924b99827e 0xe406e81989737 0x2e760eb827081bb 0x2112580c4e51601) (w 0x3243234b9f866a 0x8dc08c849705be 0x5a40b384d903ca 0x196c4bf83b90776)) (q (w 0xdd437d86ef120e 0x10e424b86728c8f 0x5a40b381e5046e 0x19ce27a8ab0846f) (w 0x2ac61c484f512f9 0x26ca5d0c6fb0a15 0x25d458249b387e6 0x145c2b14ba389ca)))) (q (q (q (w 0x2e9e14d8270974b 0x39e309864501cd 0x17e2322c62514b1 0xcd435c45418a82) (w 0x247c12e4ba9898e 0x2eb625f891c9757 0x2ebe0a081450c3d 0x18025b2c32f16c9)) (q (w 0xb861c183b905c2 0x2ec613b82790c35 0x25661bb89591609 0x2ece0a181470c39) (w 0x135e285898109ad 0xee22b8c4370ae1 0x27525dac371065a 0x9e40d549d588e6))) (q (q (w 0xba41b64bb784ee 0x543f14bb986d2 0x18825ddc83d0032 0x139c54a4bbd8666) (w 0x2eee0078bba977f 0x9c2594c5111651 0x5245464bc18152 0x2f1610d83689787)) (q (w 0x2f1e296859f04e1 0x183a5e4c29304dd 0x1c7c1394bcb85d2 0x72c29a471f84e2) (w 0x2f3e1628364979b 0x158c2af84450861 0x2f4e4e5845497a3 0xd9a5ddc83d1775)))))) (q (q (q (q (q (w 0x92c3084bd5859e 0x145c5884bd7848e 0x17d42fe4b119252 0x2f660e5826c8beb) (w 0x2f6e1b480df06c9 0x27ea5eec2470b4d 0xd145dd49fb827e 0x4f40bd4bdf8686)) (q (w 0x2f8e1b7835a97c3 0x155a5f2c5650b2d 0x264c12e4a35946a 0x97a5f4c20117cf) (w 0x81c49b46878d0e 0x110423c493794b2 0x91c17483b097d7 0x2fbe06d819c97db))) (q (q (w 0x17142df82ed05a1 0x2fce1178a0e97e3 0x191614486451609 0x9ca5fac1d50631) (w 0x168a5fbc19b0332 0x7c40ed4bf9848a 0xfdc5fdc5330a72 0x1a6e34d835697fb)) (q (w 0x2db62b18b6d0ab9 0x143e52c85030a1d 0x183c306844b09fd 0x3006140875897ff) (w 0x96a56fc27f15bd 0xa8c5b5491f923e 0x186431b80829807 0x301e126858a980b)))) (q (q (q (w 0x14e234dc69b04c1 0x216a604c035006e 0x9f45824c0b8b4e 0x2e2e0e08b8a981b) (w 0x71a607c5611165 0x283a608c6170cee 0x158a03fc07f0102 0x2b8a040c55f088a)) (q (w 0x213c3ac87c108d2 0x26c0528750888b 0x1f2404b875e941f 0x11a42cc4c13941e) (w 0x1c862328720982b 0x11945e9cbd30a19 0x306613f89e4982f 0x306e3e4813b0f49))) (q (q (w 0x4ec3d84c1d909e 0x279260fc85b0faa 0x15dc2af4c2181ee 0x28b613f8a2c9847) (w 0x219a612c46508a9 0x16442c9846504fe 0x157c60383688b27 0x2943e14c078102)) (q (w 0x187433d4c2790ce 0xa6c43a467b8412 0x3c35f4c298ed6 0x3a615c8d5002a) (w 0x30aa616c295051e 0x1ce2617c295051e 0x1f9a618c295051e 0x30ce42b8015001e))))) (q (q (q (q (w 0x136c61ac71b08a9 0x66c0cc826c986f 0x30e60df8015001e 0x9bc13680711625) (w 0x30ce00c8c329627 0x30e261dcbdb1625 0x30ec1b44c398032 0x30e461ec20d1877)) (q (w 0x1a9a61fc7c70fa2 0x643e8800f002a 0x12a42ee4c418fa2 0x643f54c438c1a) (w 0x3116437800f002a 0x311e2e0849f1299 0x168c2d48449140d 0xdb412083669893))) (q (q (w 0xb9c18683469897 0x108456b4c4d83de 0x145c29a4ad788ce 0x31461778364989f) (w 0x314e0f981ef04d9 0xe6c2bd8c43164d 0x285e50b85dc964f 0x310e13982110e3d)) (q (w 0x84462ac57b0abd 0x31461738c5098af 0x9ae0f981ef04d5 0x22922edca170bb5) (w 0x1eda50bc46708e2 0x1dc262cc4e509ce 0x1e0a62dc7b5098e 0x1e7262ec8b9098e)))) (q (q (q (w 0x115262fc85309ce 0x15cc2d14c619392 0x1884381851298c7 0x114e210845298cb) (w 0xc6a633c42108a9 0x13d445d4c6983a6 0x1a82635cc590f4e 0x112c2c346a19332)) (q (w 0x31be10d8bd098db 0x27d2577c5c715dd 0x3842e149f598d6 0x159c3e94c6b97aa) (w 0x1834636860e98e3 0x31ce263894098db 0x11da5cecc091739 0x166e22484150b36))) (q (q (w 0x31d6019803904e1 0x111c27f4c7797de 0x31ee2548b3518f3 0x904122861112ae) (w 0x6cc0dc8c3e98fb 0x308a63fc24d0496 0x840244c818422 0xf9423e4c838812)) (q (w 0xfac23c447b88f6 0x2a2c03b836688fb 0x9b2642c2ed05ee 0x89a643c2450496) (w 0x314c644c27100e6 0x322e0f981ef0366 0x323615282ab1881 0x3102647c3930789))))))))) (q (q (q (q (q (q (q (q (w 0x16842d4857f03da 0xb74338861a9923 0xeec0f4802307ea 0x1aa405b8457077a) (w 0x1a14489863f0da2 0x116c3e48c1304be 0x1ee41fe85451922 0x7a63a881c10f9e)) (q (w 0x115c20480230091 0x12623380b70a1a 0x10262b98b23145d 0x1f0a30dc57f1495) (w 0xa4c15187bd03d2 0x11d429b8b5504ea 0x6e430d84150816 0x18420f4c57f0456))) (q (q (w 0x1a3a30dc60d18f6 0xb7c06482ff0b66 0xee40b3835903ca 0x241c32d8629152a) (w 0x142c4bb86fb0c8e 0x1f3c3dc84e7027e 0x1f62064c7c30f9a 0x3243e546478bc2)) (q (w 0xeac1d287c10f26 0x116c30d836f0736 0x15fc11587d10f8e 0x25de2bf8bdc8193) (w 0x304c56b4a2f8192 0x1ef42b087d30f92 0x3234149823f0ea2 0x1f343e584430b4e)))) (q (q (q (w 0x184426f84a907e2 0x1f1c0648a2f0c1a 0x7a42bf81b90fa2 0x7a621084da8193) (w 0x183a517c47507e1 0x105c2a54ad78752 0x97402f835a9647 0x2f7610389130d32)) (q (w 0x1f2a63dc2070aa5 0x4c5b64c8d89ca 0x14d40e781cb05a2 0x9145578c410a8e) (w 0x1f1c49485631622 0x5d43c94c918a2e 0x162c533824f049a 0x25aa649c7db0aca))) (q (q (w 0x7ec18c4c95859a 0x32541fd86a6992f 0x12243534c9580f6 0x32542e28c9987f6) (w 0x2a6a64ac51700f6 0x324c3e08c7f0596 0x157c6208c230a96 0x2041f8849f0fda)) (q (w 0x324e28b87c70fa2 0x151c29a81cf12d5 0x12ac64981b30b16 0x121c35d85bf0bae) (w 0xfc43e5843100f2 0x32542af808107ee 0x145c3e887c7083a 0x16fc2eb8c909927))))) (q (q (q (q (w 0xfac24f84870d76 0x311c18b4c918a2e 0x6d42a58a9b0586 0x73c64b8534992b) (w 0x177c62085c105a2 0x15e455c84b7192a 0x87c64883f10aea 0x1f1c0058013043a)) (q (w 0x158c49482450fa2 0x2ae225bc5171926 0xfec64c8c9115fa 0x24a428b87d10f8e) (w 0x12de1fb84b71926 0x2bf62ba854507e1 0x2bf42a583e51621 0xb0c2e0849f0baa))) (q (q (w 0x85c4948bfb1882 0x1f1c005807b043a 0x145c29c81f10fa2 0x882648c4b7121e) (w 0x38c16286a703ae 0x25aa649c5bf0b82 0x175455c80dd062e 0x324c2eb82ed05e6)) (q (w 0x14e43e887c70372 0x37664884b70a2e 0x177a37fc6ff0d4d 0x2fea649c5c1093e) (w 0x14e437f800d059a 0x325626f86108dff 0x1bfc64bc4890b89 0x310410a8c910422)))) (q (q (q (w 0x145c29c81f101ba 0x25aa06ec4b7121e 0x324406e86a703b2 0x37625b85170a72) (w 0x1704648c2c312d5 0x7c42bd8c410baa 0x157c25b890f0a72 0xb4264cc51701ba)) (q (w 0x31fe0dc81d518fe 0x1d44609828113fd 0x14ec37f8a29018a 0x12dc29c81c1121e) (w 0x145c06e855f0aca 0xb2c4b546ff8f7a 0x177c2e08c7f0dfe 0x152c1f384150832))) (q (q (w 0x12dc487853903e2 0x93c12581b90faa 0x157c64c80810b16 0x127a20ac51701ba) (w 0x308c57e8c411922 0x7c43e887c7082a 0x157c25b890f0a72 0x127a20ac51701ba)) (q (w 0x308c57e8c41058e 0x14e40f887d10f8e 0x3742af84b7121e 0x2e6a37fc4150a2e) (w 0x31042bd8ab907ce 0x7c43e880e3058e 0x157c25b890f0a72 0x1bfc20a851701ba)))))) (q (q (q (q (q (w 0x31042bd85de882b 0x6e42ea858a93ff 0x10542e0849f13fe 0x3742af80810dfe) (w 0x12dc487853903e2 0x38c16a40dd8a2e 0x239220ac2ed0b76 0xe941e244b78842)) (q (w 0x1cc13646ff851e 0xc5406d82d480e7 0x11c450142d58632 0x61c0c187510f26) (w 0xe8c1cf8c4093ff 0x254610e89509407 0x1f4a039c07304e1 0x251c12e8455158a))) (q (q (w 0x1d443e48c1308ce 0xa8c62047bd8f7a 0x3743eb4ac58552 0x9c263fc5e11737) (w 0x30e2648c1f703e2 0x165a64cc5230396 0xa8c5dd4a47948e 0x171c17d4c9b8552)) (q (w 0xd6430080e5056a 0x195c4c2899902ce 0x119448c40e586fe 0x32762ec83f085f7) (w 0x2f7a28ac3d50a29 0x78c6414bdf867e 0x1ce600c87389907 0x2c9a634c10b18d1)))) (q (q (q (w 0x149c57e4b278372 0x2ae64f68ab895fb 0x1cb2408c3cb1021 0xf24215472d8a42) (w 0x19ee0c9867a8857 0x2ba544c1bb1511 0x10c2056c0ad0016 0x2be2ae855f00f6)) (q (w 0x31aa39cc1bf0e71 0xdfc5104c6b859e 0x161e12285869443 0x30ca64fc34d16d5) (w 0x74c5654c3390ae 0x328e1c48a049943 0x1dba652c5731081 0x1e92653c8ab08ce))) (q (q (w 0x89a3a7c74f08ce 0x32a61368073048a 0x30e4655c3390789 0x32be29380ae995b) (w 0x32ce2918cb187da 0x2bb619e833915d9 0x32d629285270b45 0x154a65bc0330631)) (q (w 0x11945414cb98ace 0x32ee03b8b129507 0x32f629a840f0a95 0x88265fc4650f99) (w 0x33062af855d00f6 0x24a403d823f0441 0x14f42a1407b927e 0x1d8c234889c8a7b))))) (q (q (q (q (w 0x33160ea83149987 0x2042c54cc78586 0x645fb4cc98abe 0x6fc61680151997) (w 0x1bb2616c28f052a 0x236400780150032 0x333e21084dc999b 0x55a668c4210aad)) (q (w 0x84413640d981b2 0x15e20c805699a7 0x33561c7838d1871 0x27c439ec73d06cd) (w 0x290a66bc38d0372 0x41c18b4a438552 0x1d74109815699b3 0x311a3aec36706ca))) (q (q (w 0x1c3c2ab4c478596 0x336e2108c608e1f 0x1d76165875d0b85 0x2da266ec57f0c21) (w 0xd9266fc57f0bb6 0x640cf4ce1848a 0x338e291800f002a 0x662672c2bf0e71)) (q (w 0xa3c5b54ce78032 0x1ed427588b899d3 0x1a8e33486a289d7 0x55a675c2950789) (w 0x33b65ed836900f2 0xf541e883e1103d 0x4e409b861e87c3 0x33be07a861e903f)))) (q (q (q (w 0x335a678c65b02cd 0xa7c1374cf399ca 0xda41cc8ce499eb 0xa9c6724cf786da) (w 0x6143a84cf98542 0x33f6165836499f7 0xb2c49a8039062d 0x34062ed860c99ff)) (q (w 0xe3c10a8cfd164d 0xbcc2c3860c964f 0x7ec2a5834b07ca 0x340e1fd85368b0f) (w 0x28e265bc035196d 0x9ca682c36d00e2 0x34141b24d0783a6 0x3324125855e9a0b))) (q (q (w 0x342e14087509a13 0x3392686c109062d 0x343e18b8319039e 0x3102688c71d14b1) (w 0x344e1c7838d039e 0x2bbe26c8aef0c01 0x25be284896f16e5 0x310419e8d130629)) (q (w 0xc62689c38f071a 0x191c3eb4d158216 0x344e4b58d130596 0x1f4a68bc5cd0355) (w 0x314c6714d1981ba 0x1b4422c4d1b98a2 0xede4af83b69a3b 0x1e1c00a80190ee9))))))) (q (q (q (q (q (q (w 0x1be23bac787001e 0x233400c8015001e 0xd040e483188f0f 0x64007819a9a3f) (w 0x348e6718c929a43 0x6400a800f0fe1 0x15f423c4d259142 0x29f2693c5a30b52)) (q (w 0xc5253ec09b0842 0x4ec3d34d298582 0x34b60bd89431a57 0x1c362a8870d04bd) (w 0xd64103813b0f5d 0x34b432f898506ae 0x213c2738a7c9a5f 0x1e7442988510eb2))) (q (q (w 0x10844564a7d90b2 0x5246954d31913a 0x1b8e21086e29a57 0x1832699c39306c9) (w 0x1cc3f34d358726 0x1fe427387f49a6f 0x5400c800f0db2 0x23142f288389a73)) (q (w 0x6400787f89a77 0x17944224d3d802a 0x210a6a0c8ed1a7f 0x35066a085e10bc6) (w 0x23146a1c5e1118d 0x4fc0a487929a8b 0x20d42f288a69a8f 0x22dc2f088b89a93)))) (q (q (q (w 0x353609e879c9a97 0x353e41f8c671069 0x354612e893d1285 0x34f26a9c0150039) (w 0x26ac12e4d3d917e 0x35562f088c49357 0x1152615c0191855 0x35424bcc25d12f2)) (q (w 0x2afc3424d57812e 0x356e2f087b29ab3 0x1d64427846714f9 0x357604b894294fb) (w 0x1f5c6abc2071aad 0x245a6afc8e10ed6 0x116248bcab5014a 0x1845f94d61814a))) (q (q (w 0x1d52030c25f04b6 0x85462a4d63858a 0x3596123826c98ab 0xee26b3c27f0775) (w 0x113c2c54d69864a 0x404082819a889f 0x321448281989ad7 0xc5418b803905ee)) (q (w 0x2aea6b6c2ed05e6 0x178446285d50bae 0x98410388c1118e 0x12d444e87cd014a) (w 0xc540e0881d117e 0x214c17982ed062e 0x35be34288851ada 0x258a6b8c0a51139))))) (q (q (q (q (w 0x2940be4d73814a 0x199444e87cd1aeb 0xbb418b80f11ade 0x20764de881d05e6) (w 0x35be13e809713c9 0xaf42e786910e5d 0x23d443942bd85b6 0x4c16842db94aa)) (q (w 0xd94186826c8b9f 0xf4c1f18ab88d23 0xb2c2e1472f87aa 0x29560dc8a5a91eb) (w 0x136a52dc5731439 0x7546434d779306 0x35ee27686bc9af3 0x1b024c7c383131d))) (q (q (w 0x1cb26bec4f109da 0x171c5c24495892a 0x2a862618aa0970b 0xb526bdc4f11af5) (w 0x17346324d7f8b56 0x101c2864c658b92 0x141a236c46d0b22 0x12fc35e45f58bea)) (q (w 0x13b423284289b03 0x3412214c4e509e2 0x11b42144d058432 0x27cc4b88a5714b2) (w 0x1aac35786b11332 0xfc2214c5670776 0x8041ae446d881e 0x36165bb86c69b07)))) (q (q (q (w 0x154a21dc43b0add 0x1b1c1fa456f8b1e 0x17cc55f458f8c3e 0x18045028747157f) (w 0x17fc55087169b0f 0x1aac358899912e2 0x17b42f586b88bff 0x190c2b645ed9b0e)) (q (w 0x180c50883ba8adb 0x80413a826e8d73 0x169c350865e9423 0x361e20288108d43) (w 0x2bba534c20114d1 0x9c2577c999139a 0x32245ec4d898126 0xd6c4c3817e9b17))) (q (q (w 0x261e20286b682ff 0x16c24d80c7004a 0x142428586010872 0x5a40b3817b02f2) (w 0x196433289710e7e 0x13d41ac869f0d32 0x1f7a012c37f0276 0x26fa24dc14909ca)) (q (w 0x2cd26c6c2e905ce 0x363e2bf861116aa 0x165c28585651929 0x1abc35889f312e2) (w 0x364625f86c0992b 0x2b6c6c9c41114dd 0x365e47d817a9b2b 0x2d7c47d86a91ad1)))))) (q (q (q (q (q (w 0x366e2738b989b33 0xd626cec09304dd 0x318c6454d9f8276 0x112c1f84c8b83f6) (w 0x2a6a6d0c5a70826 0x145c03d8da38b3a 0x3696180817c80f7 0x1a74184868304c1)) (q (w 0x1dfa0bfc35b02fe 0x80c10281c50386 0x1a7627286008387 0xb426d3c57d07e1) (w 0x15cc2d34da981c6 0x145c2e9846c9b57 0x36862518da088db 0xede13e8097076d))) (q (q (w 0x36b6272814915dd 0x36b26d7cd7b176d 0x1a64349c1490d26 0x2b4a6d8c6a90d56) (w 0xa7c2d34db38842 0x19b61ee866c9b6b 0x1b7633586dd0991 0x36de11f824b0ac1)) (q (w 0x159c5ee84290aa9 0xeec35489f9040e 0x28ba214c37704fe 0x117424a4a2f88e6) (w 0x1424170860108c2 0x3c448144958a16 0xc540398c7697bb 0x36e60ea8c7797ea)))) (q (q (q (w 0x322a6ddc2ef0c19 0x8444c54c8b8532 0x36ea6dfc2931b7b 0x7ec5614dbb85e6) (w 0x370628b87dc9587 0x1422236c57908d9 0x10844bc45798be6 0x151423a85a89b87)) (q (w 0x371e52085569b8b 0x28fa6e4c0a51285 0x72416a4a3f8842 0x70407883189b97) (w 0x30126e7c17d1b9b 0x3d421f805d047a 0x5a41ad860301e6 0x196c3148999151e))) (q (q (w 0xdfc37d86f10cce 0x17243db405d8276 0xc9c1dc423d8f66 0x22e221fc879108e) (w 0x28aa602c8f109ca 0x70412c4a2b84fa 0x3c41b483190402 0x5ec0be836f026a)) (q (w 0x241c4c986670776 0x205610c881484b3 0x115c6e8c3f30a6d 0x540cc831a9ba7) (w 0x33940df8019001e 0x375e12181749bab 0xec26ecc39919ee 0xec61b3836d0482))))) (q (q (q (q (w 0x376e30c865102a1 0x24f60be893d04c1 0xdb40e080f10402 0xda26eec315062e) (w 0x37861268ddf848a 0x70413e809712c5 0xc5c18a89ad01e2 0x34f41a08aa701fe)) (q (w 0xdb41b383950732 0x172c02d80e681ff 0x28140b481670b9a 0x29dc35586570712) (w 0x39e6eb836880b7 0x259a2e5c6a30715 0xe243d246a3812e 0x26b627a879292c7))) (q (q (w 0x1da2351c27d0d45 0x285e50b875f08ca 0x14e2553c41d1749 0x8fc5324dd783e2) (w 0x4f45354de396d6 0x379623586b694d7 0x379e0b9816d06cd 0x143427284671135)) (q (w 0xa441374de98a12 0x2e7c3bc4deb841a 0xcac3be4b9f9432 0x1fcc6ed432b9432) (w 0x15a618e85689433 0x37b614b81c904e1 0x34826f7c5e111b1 0x55a690c1bf002a)))) (q (q (q (w 0x526f8c019002a 0x97a6f9c9a90736 0x1ce26fac9fd0606 0x27f26fbc2a50556) (w 0x9f44838259063a 0x23a42b988e29bf3 0x1da42b987669bf7 0x37fe5d98bb69bfb)) (q (w 0x38061a0833b1ba9 0x1832670c39b19c1 0xc5a6b6c3971ada 0x139c5354e019c02) (w 0x380e4f688d494d7 0x51c25f84c31bc9 0x25c40bd85090a16 0x1ac407d80f911f6))) (q (q (w 0x25c5158d6f0d52 0x37961c485ec9adf 0x30aa39ec73d06c9 0x34842af4c2b91aa) (w 0xe6c4104e0599c6 0x377e1cd8dde9043 0x137c10089ab0a15 0x284a4d5c61106d2)) (q (w 0x3372703c27d0136 0x2acc3314e098736 0x119464a89389567 0x9fc55b4e0b84fe) (w 0x38360cc8314956f 0x3402707c00f002a 0xd9c39c82cb1bbe 0x13fc4c64ddf934a)))))))) (q (q (q (q (q (q (q (w 0x384e1f683ef1c23 0x2ad26eec0a51bb9 0x2ad2281cab70a06 0x1d8240cc4651032) (w 0x206270ac76f09ca 0x111c23c4e1784fe 0x1f6a70ccb550b4e 0xc2412f4c8d991a)) (q (w 0x25d270dc6a91226 0xe24475497588ce 0x1c40ab4e1d8f62 0x4f445a4e1f818a) (w 0x25cc49c4e218f62 0x97a711cab512e7 0x264c33389fd1b4a 0x35ba6d2c27d120e))) (q (q (w 0x227c3af84e5064e 0x219c454887b0fde 0x226c45587c9106a 0x38962f1876c9adf) (w 0x36947124e2788ce 0x389e713850b0df6 0x11546a78201154d 0x210c4c989c904ba)) (q (w 0x142c2f086fb0dde 0x20dc422846704fa 0x304c4b58e270eae 0x22e42f18836954f) (w 0x211a715c4e51c53 0x38ac716c8f10bc6 0x35bc4dc8aa71c57 0x117435b4aa7937a)))) (q (q (q (w 0x142c09b813901f6 0x23ec4b8817b02fa 0x1aa435884bf0986 0x28407c805a826f) (w 0x1aa447d817b02f2 0x1e94193813d14ee 0x219c454887b0fde 0x226c45587c9106a)) (q (w 0x19cc09b8a7680b7 0x1fcc43f87a7064e 0x125209bc8b9115e 0x23ec4cc86a90dde) (w 0xe245f085e50cbe 0x178c05288930f6a 0x211209bc0a5026e 0x4de09b879b1bca))) (q (q (w 0x130e1c0845d1759 0x142c284827704f2 0x1bbc1de843f1542 0xc9c5f088fb0d52) (w 0x23c445d88470f6e 0x4dc44b88db1016 0x37943c94137814a 0x4dc21fc7db0fb2)) (q (w 0x16e4fa805b1372 0x43c5538181137a 0x36945d04137855e 0x7842e5467388ce) (w 0x97412f82dd045e 0x241c4c989fd0776 0x119c13e850b0df6 0x1ade41d87e10eae))))) (q (q (q (q (w 0x1ada405c22f0b95 0x57c2fd83511c4e 0x28aa35bc2af1372 0x1efc3ec875112ea) (w 0x264460986b70f86 0x22bc1ec46b7855e 0x10842f18dfa87b3 0x10cc24983ff07b2)) (q (w 0x115c2868ab70792 0x1b4c37d872708aa 0x15942fd84671b4a 0x124e26f86111c4a) (w 0x1c9c6a78ab71949 0x202a44bc5650da6 0xeec12e8333065e 0x202e483899313fa))) (q (q (w 0x2114233827d112e 0x20ec3f08757106e 0x137c30885fb0926 0x264435b896b1372) (w 0x634609815f073a 0x124e09b82af06a2 0x28ac35bc9310d51 0x6343e6839d118e)) (q (w 0x20e43b1809b04fa 0xabc249886b113a 0x264c0304493826e 0x1bec07c80fb0602) (w 0x186232850b122e 0x18440bd85651565 0xeec03084df02c6 0x382c64a831f0646)))) (q (q (q (w 0x18613f8465014a 0x2940bd84e71b25 0x1f5471088b511be 0x11cc27f40f98f62) (w 0x364c5f040fb8b4e 0xdb2191c4e70603 0xef244bcd211be2 0x11746c846b78d6e)) (q (w 0x142c284881f11b7 0x23ec4b8817b1542 0x1b0240fc6a90d62 0x1422277c4f309de) (w 0x1ed2279c50b11b6 0x224c46b880700c2 0x17da030ce0b064e 0x1e6c4228be111f6))) (q (q (w 0x119413f8061106e 0x130c2844061814a 0x9e41dc8aa10a16 0x1adc35486ef04ee) (w 0x5ec273832711f6 0x22d43ff88cf11d2 0x1ec4420888b1c42 0x12a407d44c3814a)) (q (w 0x3ee5b4857f1c12 0x18443068473124d 0x1ed2239c5731b56 0xa9407d45f78bc6) (w 0x9745798ccc81f7 0x11cc30682750556 0x1a0c53788e31bf6 0x2f8432f8663139a)))))) (q (q (q (q (q (w 0x3ec05288b909ce 0x236e15785f70bc6 0x183415585d51775 0x29bc41f857308e6) (w 0x178432f8843139a 0x1e6c42284e717c2 0x130c07d88db106e 0x25ac15780a500c2)) (q (w 0x153c60740619372 0x2ad420e84d30aca 0x25c40bd8c25156e 0x80447d89c913e6) (w 0x284c35486af0d62 0x130e052827f0776 0x23a40bd83271611 0x24722a7c8411c42))) (q (q (w 0x9dc23086af88ba 0x142c28482df092e 0x1bbc0b383b90776 0x197c47d86570d52) (w 0x139c09e8be103ba 0x201c3da88b9199a 0x236e052889311ae 0xb7c24b82770d5d)) (q (w 0xeec550850b0a12 0x1aa437781670772 0x77432f88fb0cae 0x2eec2738be1027a) (w 0x1f8441888370f36 0x29446d85e31076 0xe6c1cb89b912d6 0x26f4157806106de)))) (q (q (q (w 0x4dc24981811322 0x1bec55084f280c3 0xc7419982590c42 0xdbc1c083850d6e) (w 0xa412f4137814a 0x259c354881f1226 0x4de05281370776 0x18843778aa109dd)) (q (w 0x1adc0bd833311f6 0xdbc1c0838502c6 0x187c2774163814a 0x2a8406581390052) (w 0x244c4b8817b04be 0x259c35486b111f6 0x4e605281630776 0x17b41b785f30d6d))) (q (q (w 0x13946fc86fb1bd2 0x226c3e488ab04fa 0x58e60988a90ebe 0x119c6fc84e51741) (w 0x23c43b687d91172 0x96437d857885bf 0x17b46534259863a 0xdbc35889710a16)) (q (w 0x304c12c86b7077a 0x8040e08260870b 0xb2c67e8a0d0cfe 0x13ce2f0876a8927) (w 0x17b41b783b50926 0x41c1c2827d0ede 0x28621c2c2af1826 0x19c0bd80cb09a6))))) (q (q (q (q (w 0x1aa40158a1311f6 0x1adc1de89e506de 0x115428683c70be6 0x37e436986fb08ae) (w 0xe1470a846704fa 0xe161578c1306a2 0x31fc3778cdb0fa5 0x1d4464684670a16)) (q (w 0x58c16f83850f96 0x6620b1c2af1826 0x3fc0ec815502a6 0x178446282cb141a) (w 0x22143b187cd118e 0x3fe0af810702c6 0xc7445382cb19b1 0x1f2413e86b70bc2))) (q (q (w 0xabc60988a90ebe 0x10cc27086dc82c7 0x1154285850d07fe 0x37e436986fb08ae) (w 0x1db43ec88b908ce 0x66644988d7118e 0x336212cc2590d6d 0x41c1658493063a)) (q (w 0x96413e84f285bf 0x9661578c1305be 0xf9c075803b162d 0x146451885dd0976) (w 0x41c66c8319057e 0x37542bf8a528077 0xc741a0833b0d6e 0x137c308860f0076)))) (q (q (q (w 0x304c08382df04b2 0xee157839d134a 0x1f4a075c27d1015 0x1154210825998fe) (w 0x1d4423380eb0da6 0xec3dc87cf0f96 0x17ec0af8c1306a2 0xee157839d02c6)) (q (w 0xec3e682df1aa9 0x3fc1ce81630332 0x304c0c68061021e 0x4d46ec403b855e) (w 0x3364700817b0252 0x283433381cf1bce 0x142c4db86fb0596 0x1f0c437810709ca))) (q (q (w 0x243443a40ff90d2 0x1bec33385e102f6 0x6666708e0082c7 0x18440cc82cb1369) (w 0x25a40b1850b09be 0x1f0c23380ff10f2 0x21ac43388770eb6 0x634609803b10de)) (q (w 0x18408382af06a2 0x3fe3338be08077 0xe163d28de51155 0xffe4fa889d1152) (w 0x2c8430085ad0929 0x27344cc86a90dde 0xe245f0865f11f6 0x231c47888b90f6a))))))) (q (q (q (q (q (q (w 0x365a249c9f51126 0xee41d886a9026a 0x33641b7831d0676 0x356a1d8c2cb05be) (w 0x23ba24ac5ed0712 0xec46aa84950bc2 0xec64fa80a50926 0xffc1d8843f0f99)) (q (w 0x113449343b193ea 0x18443068093047e 0x4bc1cd82df19fa 0xb2c66c81991c02) (w 0x22a43e485e1114e 0x6047098107055e 0xa941558ccc825f 0x23a46fd85a71ada))) (q (q (w 0x29bc2858ab508b6 0x197c47d89cd0dde 0x22e43da84e717c2 0xabc0528895118e) (w 0xb7c1cd8e008333 0x22da16fc1070596 0x9d423943ff8bc2 0x234c47388e1026e)) (q (w 0x29bc55a8803111e 0x23ec4e686ef0bc2 0x2946ad8be10cbe 0x239c63188e0826f) (w 0x197c4e685e114de 0x7c40f68d5b17c2 0x380467283410632 0x4dc1b7839b0986)))) (q (q (q (w 0x4de0528e1307fe 0x380467283411a1d 0x4e413f88b51c12 0x22bc3f9887f0f4e) (w 0x29416f813709be 0x356a09cc1071c26 0x41c09b813909ce 0x355470980a505be)) (q (w 0x384c052819905be 0x3ec07c4137855e 0xc741cd8b571c16 0x41c1658cd91c02) (w 0x17843eb41399c26 0x1f343ec81390333 0xabc1d8812f026e 0x4be01d818100c2))) (q (q (w 0x116c43982751619 0x142c55a825f10e2 0x1bbc70081c114de 0xb2c50689cd0d06) (w 0x21d432f866311f6 0x21a42f08be109ce 0x21dc3cf87c3184e 0x4bc437886b10ce)) (q (w 0xabc083803b0302 0x73c16a403b80c2 0x5f418e8dcc80c3 0x264c33389fd04be) (w 0x119c28686fb120e 0x2ac43ce81810eb2 0x3ac37d412f814a 0x634233815f0a1a))))) (q (q (q (q (w 0x29442a87e50eb2 0x4e60f685a2826f 0x15846d58b5517d5 0x17cc48442d58ae6) (w 0x4be272812f0a16 0x17bc3bb859910b5 0x108426f84bb10b2 0x142c42e83f3083a)) (q (w 0x1c9c2f0845708aa 0x3ac25e86d30df6 0x41c0978861026e 0x119c42f85e3105a) (w 0x213c428875904fa 0x57c60987e510aa 0x1aa46fa40eb831a 0xddc261412f8d06))) (q (q (w 0xeda09bc8bb116a 0xddc35183050612 0x211a16fc8371176 0x2e8c33188fb025e) (w 0x119c13e82df1b92 0x28ac47e8942825f 0x20d4454889b0ebe 0x12fc1ec42df9826)) (q (w 0x2a8428684330613 0x369436986fb08aa 0x22e441b887f0ce6 0x18c431b43b188ce) (w 0x142c21e80851906 0x1bbc05b80b504be 0x814101863d0d06 0x3544546866311f6)))) (q (q (q (w 0x17ec1d881491b92 0x4be13e8467025e 0x4bc1d8ce250ead 0xc62097cc1305be) (w 0x27f416fc1c1063a 0x23ec34186a904be 0x250c13e83b78cc6 0xf66609889b0ebe)) (q (w 0x25c42ff85eb0a19 0x80c10384ed09e2 0x28542c685ed0d62 0x22ec09b8377181a) (w 0x4de43f88af08ce 0x142c286843d0611 0x1bbc101c0b51542 0x119c33188fb0c7a))) (q (q (w 0x25c4101430990fe 0x80e43f84670c7e 0x1a141dd835304b9 0xc240bd82030d62) (w 0x9f445c81370bf6 0x4dc1db8dc8826f 0xb7c1de413784fa 0xddc349420384be)) (q (w 0x28fc6fe42df930a 0x10843b343098aca 0x116c5f584551252 0x1dbc1848b550b4e) (w 0x9d413f8a5305be 0x1aa42f0876b0406 0x23ec52086830d9e 0x1db46e4865f0cc6)))))) (q (q (q (q (q (w 0x41c1ec81370ec2 0x304c08780eb025e 0x6340af803b055e 0x20e4083820281d7) (w 0x1a0c35488c70bc6 0x372413e866311f6 0x214c44e88ad0ec6 0xec1578c1301d6)) (q (w 0x8bc16e8bbc81d7 0x9d412e83bd0776 0x195436088611b56 0x118442d885f097e) (w 0x2ad442c845b08ba 0x1bbc537850b0a12 0x23ec4e686830d52 0x317c5f0865f0cc6))) (q (q (w 0x213c428879d014a 0x4be3f2884b10aa 0x1a7c1dd825706b5 0x10e44c341378d62) (w 0x142c2848497018e 0x25c40b381691206 0x139c09b86590cca 0x226c60d87a506ea)) (q (w 0x27443d87ef113e 0x361a063c0a1014a 0x123406884390b66 0x5a41ac850b0a12) (w 0x1e941ba84e71b36 0x4de44f889b1836 0x5a4102845d0105 0x18e427783550a16)))) (q (q (q (w 0x33645db8621056a 0x9dc13c831d065e 0x178c1dd83b9106e 0x1e9c55083750276) (w 0x226c45787f310fe 0x197c4c286571172 0x34b447d86ef0d52 0x195c09b4167818e)) (q (w 0x1bbc32f89cd130a 0x4de0638d2d11f6 0x20fa0b4c5f70f35 0x9d417f845b1b56) (w 0xd642858a6f0a9e 0x139c26183bb0772 0x261402d816906ea 0x1bbc354865f139a))) (q (q (w 0x16e696814911f6 0x2b4c284841f1b01 0x138435e42059542 0x816550820509c6) (w 0x2edc19783710771 0x1eac3ca87b5040a 0xad466c42058f42 0xdd41dc8359063a)) (q (w 0x16c0838203040a 0x1bbc0b38149026e 0x26144e686830d52 0x34b432f866311f6) (w 0xabc087812f018e 0x3ac0c080b10076 0xbfc66c883880b7 0xd6415a83b9063a))))) (q (q (q (q (w 0x197c47d89850d52 0x1ea44f58dc906ea 0x16c429889d115a 0xec15780eb0302) (w 0x25c4317804880b7 0x1a14319863f0da2 0x80c16e833306e6 0x12613e89fd0776)) (q (w 0x1aa4489894704b1 0x178c3df81070092 0x1d44609827d0fb2 0x1f343e787b9021e) (w 0x16c3e082af0f92 0x2afc34f40498076 0xc7466c82b506b2 0xd6c63f8864818f))) (q (q (w 0x31c1dc86a90d32 0xdd427387d912d6 0x1240c087931a8e 0x16c3e687c10f96) (w 0x3112024c03b055e 0x370428b890f1bae 0x21e45a389b9136e 0xfcc28584df09ca)) (q (w 0x1084438846715c6 0x1d6c0c6846708aa 0x21a443387c310d6 0x3446c18ba480b7) (w 0x13242f089b71022 0x118424683dd0dbe 0x218c436850b0a12 0x107420f84e70292)))) (q (q (q (w 0x366c5378ad310e2 0x16c0c0879f09ce 0x26144e686cf0dde 0x52432f866311f6) (w 0x219c61388691286 0x12443588490f86 0xee087803b055e 0x17f430084371629)) (q (w 0xd946708d208093 0xf541e7853280b7 0x36ac1528e04818f 0xb1439e40eb8ae6) (w 0x4de1098368825f 0x59e005800d02ad 0x4da102c739112d 0x646a941378732))) (q (q (w 0xbb439c4257801e 0x2d545f585a684b3 0x2c006815c8613 0xeac27d8b4e86ab) (w 0xf6639c8e0e876f 0x183a1ffc19d1c19 0x286c471443784b2 0xc0c1828d728873)) (w 0x10fe2f088a6887b 0x3362226c2cb1c01 0x19dc33b0586 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(18,2535548817783202240660741470543901),(24,109412682498185),(29,12886327449),(36,517249969260297448407461202620828797698114),(43,1049431082355728518),(45,626469297145776663035477639336),(46,58654720843010786032086032033536745488),(48,8929061902373466046633),(52,128451098641342737766514699),(57,96768768655499),(61,601711705544134079250368413864),(63,16616688715103144019930474951534026758),(64,129207784546474),(86,11678122127),(87,129758144512204),(99,1900739),(100,139104395567134),(105,127242468005662085500534803),(108,85772310077578),(110,16309379102),(114,8458230325794783856397525666996250),(115,66497856896844568011686036),(117,626470506330030850226552897681),(124,72544182955727367583686703),(125,76473450268048369198006417),(127,1950108668511100942),(129,101167351931015),(138,5801442612927300169785577878724622),(151,73450877464594764864536748),(155,842268248611438731),(156,1085497268139008167),(172,12483526811),(173,2629943),(177,7160166015890538674075336108662798),(179,10470252679),(180,12215091228),(191,148570638399438489150583685134),(204,16241336350),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(225,2028404386284037923464322595741730),(227,1324087979945549830),(237,819750800968704134),(244,12765628834750780792858),(257,792372905794208187097280798734),(258,8412557569709464420508),(260,10994520702001000833034),(261,10994736881380184383498),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(283,25942769225122153660684405521167855167062856146970),(286,9298248970029465772060),(299,8412526040113757683728),(300,1103507265045233832),(309,833262149740863630),(343,1425454),(350,36272091640008663909163026),(360,837769598330101906),(361,8929070911221921120426),(362,9335137998011658223760),(365,8855301942176215605295),(367,1032515439619671655611617468447),(368,14020966716625669070901),(370,517249969341432039186687935647780430217282),(381,34155733468823773836951566),(384,32342160285471891861512206),(388,1085497266192908432),(401,32342344752912628957028366),(405,105563317280823),(413,133602945179801),(420,105565532897432),(422,101717040799896),(426,12483518599),(450,76168082564861522787024961),(472,12214992912),(475,139101979648157),(486,23757406307),(492,564559297605610791693488291986),(494,14794739153262386675778),(496,1135039063264878779),(506,179225227747334),(511,7158165463545855164550),(516,1139543212648267957),(519,15168250022),(520,2842911),(521,132505715417264),(522,134704335896755),(532,2535581007247792759327058047754287),(533,262473514573395310948597170186),(534,1585329197751664719),(535,15705145547),(536,13691871370),(539,76472970796818190984118440),(540,1053944579064004651),(541,2515288693821595332952751874785324),(542,2914842299064660647967),(543,16241336398),(546,6862837375893399617562),(550,73450656099160081095139478),(551,1135039063398908045),(553,12322906976431257542726),(566,626471715551038917278355177638),(573,16107839632),(574,117112015749264),(576,2332724719933924086383570313297926),(578,1522279351851835410),(589,37782510941179011878084630),(591,133605831123122),(603,9298212923638247186507),(619,29319845736436971480891418),(629,85770296557661),(631,123314123386407213708361757),(635,8892357588502087041218),(640,16913244316),(641,34156139337732942140547119),(647,309519165923789313520106602544),(649,23757471843),(650,16242262243),(652,16443400371),(670,297137347420929252496962289698),(672,7627077364375599745621268613234728),(673,1621361843598065704),(677,131957033337000),(684,4612208489316651565116),(692,175934277034049),(694,2271899778577775211286597128749090),(695,109411956121227489735745578),(696,13429788193594314203180),(706,1135039063399416012),(707,5132043911673487076763208512790680),(708,76171219020335037466517712),(709,1135039063399170220),(711,21763284487978060213207046),(713,111228259463236327041671215),(717,15906709713),(741,2515266397298923014271456770277404),(743,837769598330101899),(744,13724936103172250435636),(749,1103514965451964596),(751,138554908508340),(755,222109402808374),(758,4612231007314788229180),(762,7708187196958688130282974519984208),(777,14351864145614343323654),(778,1860046026913366058),(779,14499438098204019736582),(780,14647012050793696149510),(781,76473265980763713637466300),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,3449143),(786,3023169),(787,235857458724944),(788,3547451),(789,309519165923766794971811274812),(793,14499591230488700059682),(796,3318029),(797,3350797),(798,3481873),(799,3514641),(800,3547409),(801,14647165183078376472610),(802,37783101309046965024546833),(803,942110),(804,3350805),(806,3449113),(807,3547417),(811,3416349),(813,3547421),(814,3023135),(818,3514655),(819,3547423),(820,14794739135668052885538),(821,14499591248083033849922),(822,297140067504077441804152619062),(823,3187043),(824,3187015),(826,3186983),(828,3186987),(829,163425616307353245215308726278),(830,3350827),(833,3481903),(835,34155991687194967395319822),(838,3350833),(839,282280554095039643588122443794),(840,56826413437437686773571754),(841,8458542304514273450104985848602655),(842,157786428899408),(844,3383611),(845,18136064235225958058344462),(846,14020088509750865256508),(848,86749319824838659194716220),(850,3350845),(851,80273610948638),(857,4169432579004432842800),(858,3219811),(860,940931152814725640233459130428),(861,139104530219221),(862,14942313105852063088706),(863,1089951383434608754),(864,15052993570294320398402),(865,1080944184179867760),(868,1139544861915447469),(869,34156139261164601313984526),(870,133605831155925),(871,3481935),(872,3514703),(874,3187027),(876,702641815480746012),(880,2842945),(881,32342160285471893740576790),(883,3514715),(885,534854176828931903333271257224),(886,80273610948728),(891,13577348635934797078569),(892,1053922586415644778),(894,16443482301),(895,1139516820946280621),(896,101167352062102),(900,1094477526070378631),(901,37783396483989137116569680),(902,267427390867211961919565250574),(903,1562807901146923050),(906,127556637876393),(907,2271899778577775247328590166507564),(909,2842959),(911,8633913992245169733770),(912,4169450606599229603919),(913,1292566082363998234),(914,1085495067505336465),(916,3416435),(918,297140974714950986839901093940),(919,16913424579),(920,11585118278274758623261),(921,1950108670390165526),(922,837771247530205330),(923,3449209),(924,1026919683100868776),(925,1085489020191482032),(926,8633923006042299809964),(928,1139516821147566234),(929,6936818042713121456274),(933,228704928890968),(935,702640713217220636),(937,8633918497494601515146),(938,1139544311555596466),(942,4949509652879197543757999110463644),(954,810742502202212376),(959,16616688732438838669006218255830958086),(963,1053941280395296874),(971,109411771653769707727052827),(972,1094504467595501762),(977,190767348006926),(989,101167351906343),(990,6775072594736872621048468771045406),(1006,1139544311555612853),(1007,3579082725447916797974),(1009,819735405792378934),(1011,837749804301860922),(1013,864771402066083904),(1014,133605831188693),(1016,80273610948686),(1018,80273610948698),(1020,80273610948704),(1022,2951834876848101343246),(1024,2914918868503522131982),(1026,9298244509318241714380),(1028,1292583126337929242),(1030,1135006073687965820),(1032,34458075586179676921987090),(1033,1099011914909311157),(1034,846779546028187787),(1035,1058449279075721355),(1036,4169432588352093806640),(1038,134702322532448),(1040,1139539910891774106),(1041,1058452027854921882),(1042,1135039612953690313),(1045,10588994098295986184221),(1091,9335151511563212128460),(1100,1134987379708313724),(1134,7121285487298574753916),(1145,783705507583754289),(1146,1099011913835569335),(1147,12322934001327489499206),(1148,1026942225639678146),(1149,3383583),(1150,2629919),(1151,1139543212648169673),(1152,131951596798041),(1153,1288079525166702614),(1154,846779546229465235),(1155,3547457),(1157,157784281120816),(1159,133606435258566),(1160,1026940025743884441),(1161,3383599),(1162,157786428899416),(1163,34155733486838173420216342),(1164,3579064711049407315982),(1165,480377561656164984347566645382),(1167,1445681871819456550),(1168,15839617219),(1169,100615380738099),(1170,1080989270062727366),(1171,134705007132828),(1172,133606502392010),(1173,1058448728514674830),(1174,103366643630123),(1175,747802228861290103261605650446),(1177,828762948495417479),(1178,1094477526137757862),(1179,309519165923712734181814820878),(1180,1441214007528063023),(1181,1080949679992873053),(1182,1734183115005848895502),(1183,133606502391978),(1184,4169450602750334599185),(1185,1288079525166702606),(1186,11142315338119512449038),(1187,91280762353385084899541006),(1188,8965991420966902775942),(1189,129207850967130),(1190,138554908508345),(1191,70124154677265752803598426),(1192,1062978716488294539),(1193,1288059732078305294),(1194,837771247731761298),(1195,139104596893867),(1196,4611978784841981575194),(1197,4611978784842518511658),(1198,1139543212648366288),(1199,1445681871819423758),(1200,1292559484488826894),(1201,702630266581557309),(1202,127558516924591),(1203,2398346971950243561486),(1204,851266649557827642),(1205,1490974),(1206,3579082725447916765198),(1207,37783396492990289057349692),(1208,3514721),(1209,1589832795231289391),(1211,1139543210836074669),(1212,24181431311148993462222862),(1213,4612172457769041354808),(1214,3579082729848245289008),(1215,3383643),(1216,2892123),(1217,1562782060006162458),(1218,3416379),(1220,3121499),(1221,100617126535338),(1222,16980418780),(1223,123617277192009961460531234),(1224,1491022),(1225,3547439),(1226,792729753295634571),(1227,100617260753046),(1228,3416445),(1229,36269877760486248263516184),(1230,8412584596255769239727),(1231,68915929865478613935382674),(1232,14315123807345938333762),(1233,869297544769192109),(1234,16980418748),(1235,16309330098),(1236,103366643826827),(1237,42041622480886404010206984958741176334),(1238,702630267856855070),(1239,1058448728581857446),(1240,1860030631871299598),(1241,7342241041083160715278),(1243,16241918016),(1244,12886392896),(1245,786487),(1246,1491040),(1247,1085473625686343855),(1248,1715924790516842576),(1249,2398346971951317434382),(1250,100617126535310),(1251,1085473625350725774),(1252,3383631),(1253,2892111),(1254,3416411),(1255,133606435078322),(1256,2744607),(1257,2951834874649078087694),(1258,1139543210634641553),(1259,132504440135849),(1260,127556637876399),(1261,100617059385486),(1262,1134992872366907451),(1263,8929061886975671803965),(1264,9298212941231439749181),(1265,1597606),(1266,2398328957551734079502),(1267,783706608773414958),(1268,2434178864865468816020628893401122),(1269,85768349671451),(1270,16309330130),(1271,9334975834338937225364),(1272,869297544702107818),(1273,3481969),(1274,16912711773),(1275,129206173802669),(1276,3383659),(1277,94905289007702009469853725),(1279,106392593258419289309585438),(1280,2974017),(1281,869298643206905886),(1282,4612208486566060326968),(1283,1135037413930401964),(1284,226503757889592),(1285,2398346977999235465242),(1286,1094477526070509718),(1287,79170139185167),(1288,96216797290539),(1291,131951059804241),(1294,1085497266528592017),(1295,14020088509750529450013),(1296,4612203982417885093917),(1297,14020088509751603503133),(1298,129207784136843),(1299,1085497266260017296),(1300,129207784038539),(1302,1661890389269217327),(1303,8892357580805304238225),(1305,3481963),(1306,32342381569829139229523994),(1307,139104060407989),(1308,103915594293390),(1309,1139544860908855477),(1310,11585073225236054728730),(1311,109411771653779054783848495),(1312,3416427),(1313,1085473625686335657),(1314,788222854663643278),(1315,111230510447942460804562992),(1316,1950091627960090666),(1317,132506990543049),(1318,193528878342224),(1319,1139544860908855483),(1320,8560226104488653357120),(1322,105565532823704),(1323,14020088508102268911676),(1324,13577366650333239574576),(1325,9335137998013805895825),(1326,6789194545579405934697),(1327,1058442130840731787),(1328,34156139261147557071765518),(1329,1094477526070542490),(1330,869297544030929050),(1331,4612172457219889520669),(1332,869290945081884715),(1333,3579078226246335963158),(1334,1094498968359362743),(1335,104576031414278396255133725),(1336,2028466290842674116885172300431366),(1337,134156727967954),(1338,1292566082363932698),(1339,1441220604597829661),(1340,1080989270062727239),(1341,1085497268139204777),(1342,579412159192202771585355431983),(1343,34155733486843123370377230),(1344,13356005721448725102666),(1345,34156102444244245569724486),(1346,32342381650910976496230442),(1347,104576695564619044209549341),(1348,72846340898429289400500397),(1349,134702725243050),(1350,3579064710499651502097),(1351,1288061931101593622),(1352,12765709902292852490266),(1353,190771777732696),(1354,3579082731499056414746),(1355,1099011914909311159),(1356,13577312604388730871887),(1357,1044959370579132584),(1358,226513421869148),(1359,132506319249577),(1361,1585333595798208537),(1362,1094475876803190934),(1364,34156139369260889183813712),(1365,1139544862318362829),(1366,226505905635408),(1367,73450914385104509913620614),(1368,4612122915974116933661),(1370,1585329197751697487),(1371,111225344855148633803726895),(1372,1135040711928479954),(1373,9298253517066983866578),(1374,190771777732688),(1376,824256049930616982),(1377,124257230577833),(1378,1085473625149415454),(1379,3579082731499056414794),(1380,14020088512500382638172),(1381,8929061901822569136274),(1382,11584965138294637936671),(1383,972892979441352839),(1384,157240296464398),(1385,12765561280205473407007),(1386,1441218405574606873),(1387,1139544860908757149),(1388,3579082724901046706193),(1389,1288072926217846801),(1390,1504311682318065678),(1391,11806425149669825175577),(1392,101167352135815),(1393,2951834874649078087697),(1394,1630433372470599754),(1395,9298253504421391925426),(1396,199567870754904),(1397,1139539913106604205),(1398,7121276478999942758446),(1399,1032515441575152628765896966170),(1400,134156726722611),(1401,134702725242923),(1402,601696894431942857068534497430),(1403,2951834876848101343249),(1404,4169319985712931749905),(1405,157239759593498),(1406,8892398125847945052354),(1407,1139540462862344379),(1408,37782510941183410327478320),(1409,1441220604597854264),(1410,1441220604597854256),(1411,114856845130878787506634812),(1413,34156139369251542462447686),(1415,1139544860908806301),(1416,9298253519816232632522),(1417,7158129430352400441490),(1420,10551893426970099425297),(1421,1657421977235554384),(1422,111225787599529900205940815),(1423,10551947481162623213585),(1424,12765709898993713274909),(1425,131957033476264),(1426,1139543762471190740),(1427,9335110953324888121517),(1428,13288415331),(1429,235851754438736),(1430,12765628834750780817487),(1431,12323893258702270578760),(1432,842273746773524627),(1433,98832305488410670100766730),(1434,9335079443521531822237),(1435,76473265980758765432438941),(1436,102816619479187),(1437,1139540462862213293),(1438,98832748210268439733944326),(1439,842273747780214938),(1440,1139540462862180509),(1441,1080989270062817480),(1442,133606837936329),(1444,16175087817),(1445,1558361479949549659),(1446,15237573616967099367498),(1448,1589821252104175642),(1449,132506990280785),(1450,132506990485680),(1451,8966176069101918019757),(1452,133606435135689),(1453,309519165923820841466545766479),(1454,1139544862049927341),(1455,1288059732078313497),(1456,2974049),(1457,1094478076094898330),(1458,1441220608355999797),(1459,1058456975657246874),(1461,869297544769175725),(1462,8670987639222433071242),(1463,1085496716772614289),(1464,1589832798117167152),(1465,14020088512500852293692),(1466,121509726724252),(1467,123616834470152191827386402),(1468,157240564899854),(1469,1085497266528592045),(1470,132506990420137),(1471,1562766114872803342),(1472,1099011913835520147),(1473,1630397080533745738),(1474,133605830336563),(1475,1080989270062866630),(1476,73449401725068866288173190),(1477,101167351095335),(1478,27808651491856697866313753),(1479,1139544858761240749),(1480,106115490054193),(1481,4169432588351825379376),(1482,134156727967922),(1483,131957033476273),(1484,12765561280206010277917),(1485,15771516958),(1486,124256626532487),(1487,100065759207481),(1489,37782510941179012280967216),(1490,133606435012778),(1491,869290946491195534),(1492,4464548965583463874585),(1493,1445681871819456526),(1495,123615100291544634567647238),(1496,117269494144196338226946082),(1497,122407096840658888262115334),(1498,1441187618846318617),(1499,122105197422654854925770786),(1500,102816485294234),(1501,819754099772031030),(1503,3579078226249758515226),(1504,792729752825897095),(1505,29319808829436374502596625),(1506,1058449279075868826),(1507,8892380107049778143374),(1508,1085463729074946190),(1509,1139544860908757171),(1510,127558516859049),(1511,1094478076094881962),(1512,129207784259722),(1513,3579064711052628934670),(1514,1094478076094660755),(1515,139102986313901),(1516,96768768688297),(1517,103366643761299),(1518,1288112512663248927),(1519,869296444452053046),(1520,1288079523287638030),(1521,1414234190802927642),(1522,1657454962584191024),(1523,1950085030084952078),(1524,1950152650117210126),(1526,9298023808193931911324),(1527,873796744135131270),(1528,8966135548799832473746),(1529,16616688737389691836617105506075492358),(1530,101167352111254),(1531,7158124910807975280774),(1532,1085495065357689003),(1533,1017922379652120710),(1534,1017924028919562374),(1535,1139544860371943580),(1536,6862837375892594237487),(1537,1085473625619234989),(1538,138546518958173),(1539,76171182131347188388020378),(1540,15167774855),(1541,8707800053779794886714),(1544,163424407160150178755680223238),(1545,9664061455),(1546,13577312602188029493265),(1547,4169401058206027431950),(1548,34154552733070276163715086),(1550,102265051004955),(1551,1080966175620202523),(1552,19647110851798349423779854),(1553,1085496717980573866),(1554,12322934001327489499150),(1555,105557411618831),(1556,8929021365024385925136),(1557,1089970077414260850),(1558,8412584591307564245134),(1559,73147133340642768407642226),(1560,564559297937638673671957897362),(1561,837768498281513018),(1562,1562793056464879630),(1563,27808651518889292021841934),(1564,8412526042313250930856),(1565,7158183480145401471146),(1566,7158183480145401471149),(1567,56826413414915840278855710),(1568,98967590600734),(1569,6862977020473640075402),(1570,864790096045736000),(1571,9298253512116429856951),(1572,9298244509318241452204),(1573,102816283992218),(1574,105565532872871),(1575,133606435258534),(1576,102816753819818),(1577,101716571013289),(1578,1139539913509134509),(1579,1139539913509036205),(1580,1134992874514653275),(1581,702645111263797276),(1582,83569394008153),(1583,837755298839748666),(1584,1860030631871332366),(1585,1139543212648366256),(1586,309521584144376938896866738210),(1587,12322906976431257542670),(1588,100617260753031),(1589,1099011912359174291),(1590,9335151511563211866284),(1591,1058470169796796554),(1592,1053911039865626654),(1593,36574175493945280184918033),(1594,96768768532615),(1595,7158165463547868733606),(1596,121510263660700),(1597,13355929156955920621615),(1598,76472970747285193159450795),(1599,15771574302),(1600,1085496717980590253),(1602,134702725243019),(1603,130303873360038),(1604,70729023428980979902275750),(1605,9335137971074227364009),(1606,138544975421470),(1607,1139516821147680944),(1608,128104850071694),(1609,1135040711928217778),(1610,97025631923314147166126128),(1611,133605830836371),(1612,8375632554165831827623),(1613,8892199938323725557814),(1614,76473598022154291630325941),(1615,7121285485649575911576),(1616,73146875099735434166681735),(1617,4612208486566060294173),(1619,1134986279256858705),(1620,8744810635517526139046),(1621,869298094457921712),(1622,564558995521729838427049132200),(1623,129207986045132),(1624,15772459234),(1625,1925349),(1626,16175112368),(1627,101167351849095),(1628,13356005721448725102634),(1629,7158129430351393734795),(1630,131956563312806),(1631,62127843434526),(1632,8707921672960638042284),(1633,79172421288017),(1634,101167352135855),(1635,1094475876803190959),(1636,9298240006267967209642),(1637,4624869764775942602002249773301894),(1638,98967590600824),(1639,12765628834200420999194),(1640,13355924648408021327914),(1641,1058442681200779430),(1642,68915893012529460567990440),(1643,70729281732942006387622062),(1644,101167352135833),(1646,1139543211641372845),(1647,9335142504910625865901),(1648,1139541010403442861),(1649,124806650757288),(1650,8412557571359201657000),(1651,564559297457987292910505246854),(1652,869297544769167533),(1653,869298094524981417),(1654,914334090999971996),(1655,1012654900665982928595003260938),(1656,15975294731985484988436),(1657,4746648406249975715556685142917288),(1658,1085463728873414798),(1659,68915671624569631903293594),(1660,68915893003520062491336849),(1661,106113408417808),(1662,1094478076094898346),(1663,1094477526137757831),(1664,1139543762470928564),(1665,15570616455),(1666,842270998598623371),(1667,824254950485901447),(1668,9298240006267967250602),(1669,648580472037040158),(1670,101167352135827),(1671,8412557571909225906326),(1672,15200680128819680116784),(1673,106115557187614),(1674,101167352037511),(1675,1000293335139089261252850286626),(1676,16308322334),(1677,8375664084311025746090),(1678,1932087675817869326),(1679,824254950418882710),(1680,1026919682631098536),(1681,9298253486827058331816),(1682,98967590600782),(1683,9335137996364001443984),(1684,828762948898177171),(1685,85765866643483),(1686,1288115259294605326),(1687,579403088706397967904709795854),(1688,7181434955),(1689,1139516821147631786),(1690,1139544861982597307),(1691,56221544654215406439940154),(1692,8412526040113757782109),(1693,16241836128),(1694,98967590600800),(1695,12214796403),(1696,1982646),(1697,942176),(1698,1982560),(1699,85768014356507),(1700,16241836110),(1701,1982554),(1702,6862891406993494630427),(1703,100953939833753197487767566),(1706,16241336416),(1707,32342123247851515010080785),(1708,166582521921624),(1709,133051376934940),(1710,10551947470166701629457),(1711,599233706487747262475506417711),(1712,12322780866295170981919),(1713,1139544311555645621),(1714,851276548451680422),(1715,1441214007528095791),(1716,1441187618913443865),(1717,873792346222944394),(1718,9335115457474271305909),(1720,52779712503823),(1721,2914801762269296582678),(1722,1288072927291629590),(1723,27808651491857247890653210),(1724,130304410247341),(1725,122408351372412926619615298),(1726,123315045737123898500644930),(1727,6863017558368784269427),(1730,98833855168052293745909794),(1732,96768768655375),(1733,70729023428980979902259366),(1734,1085473625216540847),(1735,626470506071623299811903905949),(1738,264946977058585738129508089873),(1740,2398346975798534291481),(1741,12765583798204147130397),(1742,96768768688143),(1743,11584825526706189361181),(1744,72846193342493847952310448),(1745,72846525406385929327067304),(1747,76473450488747293545136322),(1748,950361788171845811),(1749,1139543212648169648),(1750,8458366497383650357368226083987487),(1751,170157800778040553344717729201773397532706),(1752,794830952076878642830650073119),(1753,104576031414278396255363103),(1754,1085497266528444561),(1755,129206173704365),(1756,873799495061995695),(1757,139104060121269),(1758,1058446529558601901),(1759,1085496715094909101),(1761,264946674421302474197661204494),(1762,132504641470609),(1763,1878059875062857770),(1764,10551947481162623344671),(1765,73146875104243433854066857),(1767,10552366373101231136782),(1768,15570616391),(1769,12323469967616364896270),(1770,68915671624575129729958038),(1773,1825580289944514897476308764278790),(1774,463045192032744552133374107679),(1775,76471494908670757804769434),(1776,130304678666394),(1777,869297544769151130),(1778,4612231007314788229149),(1779,121508585685149),(1780,1585335794821431313),(1781,842269349196734606),(1782,824254950418817166),(1783,1876083),(1784,8412526040113757782171),(1785,76472970648195005167239307),(1787,8892357563211104788625),(1789,1139541005906608234),(1791,136128068075627420567365118791552516448262),(1793,15369650290),(1794,8707921674059747000488),(1795,2914878330610391531537),(1796,1139543211641364653),(1800,1139536614034866332),(1801,16980418716),(1802,1134986277444886544),(1803,34155991763780352464134191),(1804,1085497267400867984),(1805,11843057419692470886414),(1806,9298239962829606625341),(1807,515036254834863527255426039944),(1808,1080949679992332315),(1809,34155733486838174628380719),(1810,9664126992),(1812,1491034),(1813,138550679707741),(1814,16912924796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1966326,get4 s1966326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1966326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66a239c3410e01 0x124e1b289a915c2 0x176a24ac2d7176d 0x10744944497903a) (w 0xd5c5c58260897f 0x13261fd84ba8987 0x8542bd84310ac1 0x7bc29a44ed876e)) (q (w 0x12c45c344f183f6 0x153e3cc861089e7 0x53a2bccd311181 0x33e06786190ca2) (w 0x53e3d284210f5d 0x2e6a226cb570899 0x120426c45dd8bca 0x371c340448189b6))) (q (q (w 0x17de0e0825b0a22 0x17fe45185671149 0xc9e41a83271151 0x1b62317cab511d1) (w 0x18c600a800f0032 0x5400780190d85 0x239427288b28ca3 0x157c1208cc08cab)) (q (w 0x170407189548cb3 0x2cd427f46738b7e 0x18343088b550952 0x5c1e88b6c8cff) (w 0x110c30846a387aa 0x125c30646af8aba 0x1abe32c86ae892f 0x1ade1b285b90c19)))) (q (q (q (w 0x155c2a882010aca 0x125a36cc5110a2a 0x2ba24bc8850a9e 0xa943ad454f8d5e) (w 0x1abe22d84670b4e 0x2b3236ecaaf0101 0x139c3cf46df840e 0x21cc2bf86ae8eef)) (q (w 0x139c537479588ca 0x81c3878ad28f43 0x51c21384dc8e1f 0x1eae11f8d20884f) (w 0x7a43e9480b83ee 0x20c61d28cde903f 0xd9c1b6838f1a41 0x225e09d817a90cb))) (q (q (w 0x1ba246dc5e11a7d 0x29419140ff81fe 0x1ecc3eb88b71213 0x236c45388e10306) (w 0x2f82486c2af0076 0x243469d491d814a 0x108409e8af8921b 0x1f4c6ae87669263)) (q (w 0x35743af495590b2 0x29444b49758f92 0x216445187d30f5e 0x1f2c0528d2c930f) (w 0x338a4dac8511136 0x33324fec3a50742 0x285664d8a138bc6 0xd0c1a28a1317bd))))) (q (q (q (q (w 0x81c09d817e9427 0x151c3c38c331776 0xe941d083c11a4e 0x175450a417f86de) (w 0xa8c54d859d0c1a 0x31e42d34a158552 0xf14509857f0c22 0x1aec5a4817f142a)) (q (w 0x61c609896b02d2 0xec48682af0306 0x286624484ba942b 0x1f40e8819f0202) (w 0xfdc048842f0a6e 0x88c2a383e5099a 0x61c1d289fd02fe 0x5fe01d818302d2))) (q (q (w 0xb1c0cf81050991 0x244403e84870b86 0x112c04884ff085e 0x88c2ea860f0c1a) (w 0xf5415482a319c6 0x4160c381830a46 0x18442d384470cfd 0x4141e28a130afe)) (q (w 0x2b44b5815902fe 0x148c0c181871826 0xabc01d8a1507aa 0x1a545f04105921a) (w 0x5a4714817f89ce 0x1336609896b0993 0x19fe0c18187142e 0x416157803b020a)))) (q (q (q (w 0x28560fb81ed0a69 0x286e1d283a11999 0x28ae0dc83a118d9 0xaa415187390e79) (w 0x4be151812f1463 0x23742bf8e191c11 0x26942fd812f191e 0x16e450a4a538726)) (q (w 0x285639e8c6d0562 0x16e40b381db1979 0x268c6f1824b1a6a 0xe4c6478a150366) (w 0x4140c38a530306 0x1f5250ac03b121a 0x16dc25d4aa19a16 0x152c22b8a9b07e6))) (q (q (w 0x13fc37783e51392 0x34d426f85d30a16 0x137c4d94aa795fe 0x16e42de860f0976) (w 0x37840b381db197a 0xe4c4d28aa700b6 0x1f240bf87a49367 0x2a824d9c9b31136)) (q (w 0x264c333825f02f6 0x49c4d988dc954f 0x28541a283430262 0x61c6098a53142e) (w 0x17ec48682af0306 0x294a082c03b020a 0xbdc2e048dd830e 0x27ec45c49b385d2)))))) (q (q (q (q (q (w 0x238c4fdc8f10f6a 0x27ec42f4a1590be 0x294e5f089b493f7 0x178c2f58a1f1059) (w 0x26643778a150a12 0x294c32f88fb130a 0x329c3a7896b09ea 0x60c0c38c13099a)) (q (w 0x133608282af0076 0x285642789451145 0x1d9c3b789370ed1 0x250c3ed47698eb2) (w 0x11e44024a1f90c2 0x20161f483ed0a4a 0x4be0de838d025d 0xf12557c7391a45))) (q (q (w 0x4be1c68343025e 0x32d46248547155d 0x12b441283f09567 0x2c84511847f0b8e) (w 0x27344cc85650b02 0x2f8422d865f0b4e 0x5a47168e2902fe 0x4c4094850112d6)) (q (w 0x32d43978ab316d6 0x201451841298306 0x304c09781290782 0x2434157803b030e) (w 0xec33f84cd020a 0x10940344105855e 0x9ec0e2807f0efe 0x98411a83790572)))) (q (q (q (w 0x1a0c1ad835d04ba 0x5ec32f8663130a 0x1d8c3e68c130276 0x22f40c181870f52) (w 0x81c44e88830fee 0x2304157803b10a6 0x22b2034c1051072 0x2374461807f9262)) (q (w 0x1a4460889d121a 0x1f343b181830f52 0x1a601d8187020a 0x232445680ff150d) (w 0x1ea43e68c1300d2 0x22744608183030e 0x1a6157803b020a 0x22ca07fce130e71))) (q (q (w 0x1d9c3d7846702fe 0xf62082c8a30fa6 0x3362094c1bf0032 0x7fa097c1070dd6) (w 0x73c2398547024a 0xf141d283a10252 0x1a401d833f196a 0x127456781b0824b)) (q (w 0x13fc03e83e30946 0x18342258091085e 0xc6416082ed0c1e 0x3fc0838cd902b2) (w 0xa8c154822319b2 0xcfc0c181250782 0xec0348187015a 0x1bec1038a4880fb))))) (q (q (q (q (w 0x4a2048c50d14fa 0x384c18c80ff839e 0x1a419f8183020e 0x49601d83a1074a) (w 0x25c40acca4d0c21 0x97c15886850496 0x41c18c81c103da 0x61c03e8a171826)) (q (w 0x4941e28275055e 0x1f601d8069067e 0x4ba082cc130209 0x15404883eb097a) (w 0x2d54081845b08f2 0xebc0d9824d0b4e 0x41466c82b505d2 0xf141b7818300fa))) (q (q (w 0xec034833f030e 0x357c42e4091855e 0x1a044c289fb0bc2 0xc646a581c104be) (w 0x304c08281070676 0x20140948183055e 0x24413a82a30552 0xec034833f030e)) (q (w 0x2943e0409180fa 0x119452c4103909e 0xea092cc1d183e 0x24dc3ea412f830e) (w 0x130a0e2c7c10fb6 0x1a0c32f8985040e 0x81c34d42238cc6 0x9ec600885a84f7)))) (q (q (q (w 0xc5c18c82b50382 0x216a15ccc13020e 0x9ec48988611a22 0xc6415a81c104be) (w 0x285c15c8107062e 0x41c034427b9826 0x4940b087b68573 0x199438e80b502f6)) (q (w 0x97c34289130c7e 0x71415c83190382 0xdbc1e282750ed2 0x60c609810504f6) (w 0x1f4048812f142e 0xec034833f055e 0x28c415f873c80fb 0xe4c64789a50546))) (q (q (w 0x7c408383188123 0x31241c68129020b 0x61c4028b6b078a 0x335c0944125867e) (w 0x49415182a919ca 0xcfc0c38091100a 0x49603e803b00d2 0x137c3e48ab50fa9)) (q (w 0x25c409a8aff02f6 0x1a146f1824b0cca 0x7040f6825f19ca 0x304c08383170632) (w 0x323c4d28275030e 0x1a419f82af0726 0x586092807d0076 0x3e414087651a1d))))))) (q (q (q (q (q (q (w 0x2294140875e838b 0x27d428541c5838a 0x71412f868512e2 0x2dac08383190382) (w 0x60c0c38c13142e 0x26b43ed41c5867e 0x25c409a850b02f6 0xac43428de30cca)) (q (w 0xc640e081ed04be 0x304c0e28275020e 0x4940b08187142e 0xcfc157807d0306) (w 0x251203ec03b00d2 0x88c341836f1722 0x2c643e641258cc6 0x4940b0c1830f52))) (q (q (w 0xcfc0c387630136 0xe340828d3c838b 0xcfc5b583c51892 0xaa46798d3c820b) (w 0x214c04881050546 0xec19f82af038a 0x1d8a048c8c1117e 0x1ea43e6818700fe)) (q (w 0x230404888c30306 0xec034807d113a 0x1f6293865880d3 0x9415d807b114d) (w 0x20d445587c90f4a 0x213c43d87ef113e 0x1fe28b89b280f7 0x318c1e2854713f9)))) (q (q (q (w 0x119c5f087508123 0x304c6a4850b0e9e 0x1a143328971136a 0x110c2b0820104ba) (w 0x137c2ec85d509fe 0xa8c308860d19c6 0x24413a83c10552 0xabc60985730a9e)) (q (w 0x15dc18489f68123 0x2f8422d86a0820b 0x25ac714816902fe 0xdbc1e089f51c5a) (w 0x7160c38c130306 0xec2111c5dd0f7d 0x1bbc285827b88ce 0x5fa15ccd2d11f6))) (q (q (w 0x1d643ce885108ce 0x1ec4fa82230572 0x304c0e283c50552 0x60c0c38091055e) (w 0x1e7203dc03b00d2 0x716696809194a6 0x1a4111c4c90445 0x285c1578c130306)) (q (w 0x1ee03d803b030e 0x142c26f8a471275 0x198c47d89f30dde 0x4ec20e8af88573) (w 0xf141008be28577 0xf0424b430985aa 0xc2642985730612 0xf14082807f075d))))) (q (q (q (q (w 0x70c462825f04ea 0xdfc1ad8359147a 0x1fdc45e83091192 0x1ea442988391106) (w 0x14dc29d859480ff 0x7041f985610aca 0x97c571841d0402 0x23cc6618af904ba)) (q (w 0x27cc341807f1186 0x4ec32f8663130a 0x1ea43b187cd02c2 0x304c03d889d10a6) (w 0xabc0348183030e 0x2d5463e407b8076 0x148c67182d51b56 0x15cc2a781870786))) (q (q (w 0x1fe3518343068a 0x25ac4fa86951a59 0x70e2f1885e82c3 0x116c0b082d5905a) (w 0x304c50985770b4e 0x1fc15781870306 0x1fe01d806900f6 0xa8c6718da31981)) (q (w 0x1ec1a1834500fe 0x1ee4de803b00d2 0x158c36182bb0039 0x3c00c80150c62) (w 0x338c66085271a42 0x766198d251882 0x26f450b8c130445 0xabc034812f0306)))) (q (q (q (w 0x249a03dc03b00f6 0x16a203fc60d0886 0x38a42a3817f08b6 0x344c0c38c1302d2) (w 0x60c1e2838d040a 0x4be4de8cb516d6 0x5861698ced1749 0x32d4102838f042a)) (q (w 0x60c09783450686 0x2f9c37d8508825f 0x241402a8133097a 0x59c27f815707ca) (w 0xbe4176820106ce 0x20745458c850bb2 0x18344d28e0509be 0x9d41c985730c22))) (q (q (w 0x4bc15482a31826 0xabc03d8183030e 0x812111c03b00d2 0x5fa15dcce31962) (w 0x9ee0b48e2904f6 0x1c2e486d50909 0x123421580491342 0x1bbc54884d90a12)) (q (w 0x197c47d89cd1332 0x2f8409e846b08de 0x1e943af889b02fe 0x21ec44f88a91156) (w 0x26f4609896b04f6 0x15340c1822313ea 0xabc03481870b1a 0x32c469040078076)))))) (q (q (q (q (q (w 0x205c111cce317a2 0x1c1a183bf0576 0x1a409782a90546 0x1e03d803b055e) (w 0x4be1c6838f0575 0xb4e10a8ced1b6d 0x4bc1e281870562 0x1ec01d80690306)) (q (w 0xe440974309800e 0xf660c1803a86f3 0x582212c3430575 0xf6421282150686) (w 0xec034830906f2 0x9ec3af416180f6 0xfc0e08a5c84f7 0xa0405b825f0b32))) (q (q (w 0x5ec71083c104f6 0x264c333864113e6 0x285c28586fb0dea 0x61c60983450306) (w 0x60c00389f5137a 0x344c1c982af02c2 0x298201fc07b0076 0x1d044d582010aca)) (q (w 0xae40bd81351c42 0x264c333892e84f7 0x9ec4fa850b0df6 0x9ee6098a1712d6) (w 0x27ac6618dd115c5 0x22743e688c30ec6 0xf1413a818304f6 0xfc1e281f703da)))) (q (q (q (w 0x1c0b08345030e 0x1e01d82af00f6 0xfe65a81050251 0x91c671807d0e71) (w 0x61c66c82e9007e 0xec0348007067e 0x11544e589fe807f 0x285c3e487db0faa)) (q (w 0xd64427407b830e 0x197c369898508aa 0x1f6609817b154e 0x1f43778c611839) (w 0x60c50b807b0a16 0x2be203dc1871826 0x1f34461876313d6 0x10744fa807b113a))) (q (q (w 0x70400e89f7074a 0x336418c82b505d2 0xfc0c18187020e 0x1c157833f06de) (w 0x183200ec03b00d2 0xfe2b98e1304b2 0x1d3c52987310f81 0x25c44da8a1f0a16)) (q (w 0x1a0434289850cca 0x1ee609825f1826 0x1ea41bf87231a59 0x214c3e689eb1192) (w 0x1ee60989f500f6 0x184201fc2a3007d 0xac41258db700fe 0xad40e0807b007e))))) (q (q (q (q (w 0xabc0838cd90632 0x9d40c3818300d2 0x1c19f801d078a 0xb4c15d401d8076) (w 0x4bc1e28cd9057e 0xcfc034801d0306 0x11ca00ec03b000e 0x1c00e803b820e)) (q (w 0x6e42ea8c6c800f 0xe941d08128803b 0xd9c4d48156807f 0x2694704843680d3) (w 0x1dec6e4877280f7 0x13da03ec7810f06 0x1fe2ea85d90a2a 0x1e1c6198a3f1a49))) (q (q (w 0x15cc2bf857d00fe 0x2634308860f0aca 0x21042f188e880ff 0x5400787f4820b) (w 0x29ac3da412f8032 0x1c0401f41619172 0x1244041816484b3 0x18dc36b848507b6)) (q (w 0x20e04e86190012 0xd9c4d480d9062d 0x5961e2818919f2 0x9ee1e282ad0311) (w 0x194215dc9a50251 0x4ec48c42d391a2 0x1e043bd80a508ca 0x16a209dc7710f16)))) (q (q (q (w 0x15bc12d43098a8e 0x27e439b85110bf2 0x8042e381c11326 0x1bbc379847f0b8a) (w 0x33f43ae8a0d0df6 0x3c42848a950596 0x178453584e7114e 0x1e9445488a31136)) (q (w 0x3e21bcc253114a 0x3e61bc80a505f6 0x22a207dc0fb0311 0x317217dc781098e) (w 0x294232837982fe 0xf0662d890105f6 0x2c9c09a80fb01f2 0x94c0038ddf040a))) (q (q (w 0xcf419c831d1c26 0x2f846ae808281f3 0x2a5437d86670cb6 0x178407980f50a12) (w 0x226c1158a6b09ce 0x1e944548c1d1a4a 0x20e42787ef10f6 0x142428684651275)) (q (w 0x2940e288fb0dde 0x94c003813b0106 0x1c041878081f7 0x337469c408384a6) (w 0x23ec377850909be 0x3ec04180a5038a 0x37ec5bd40fb9c26 0x296c3a6413b999a)))))))) (q (q (q (q (q (q (q (w 0x240409d84c70f12 0x5fc55a845b08ce 0x1bbc62e84e70f42 0x71432f88fb139a) (w 0x3ec62d82fb014a 0xce4129800701f2 0xc8c3fa40f9867a 0x3c05282230df2)) (q (w 0x34943188019002a 0xce419e80f9074a 0x3c455240199c26 0x226c2f08a6b114e) (w 0x142207cc7a51152 0xae437784651276 0x3e405281c511f6 0xa8415381290782))) (q (q (w 0xf140b2818904ea 0x384c129800704f6 0x3c412c40f98032 0x384c3d2889b14d6) (w 0x24ec154830881f7 0x1424286845b08ca 0x2940e288fb0dde 0x3e401f839301f6)) (q (w 0x1e2207dce130032 0x169c6d58dfb098e 0x116c23289010552 0x3174052832302fe) (w 0xfc07d8c5b05f6 0x94c003801901f2 0x4d440f40199c26 0x31041d28ddf164e)))) (q (q (q (w 0x4fc63f881e807f 0x1bbc4bf803f0f82 0x131c3e584e70a12 0x1f2419c833d0fb2) (w 0x17540cc403f8ee6 0x27cc2cb85650c1a 0x1dcc263850d0dea 0xa9c62087d9000e)) (q (w 0x62413a8cbf0542 0x1c13d83c50faa 0x31fc4bf881e81f3 0x139c09f85090dde) (w 0x1dcc3ec84c70f96 0xfc07c8d130f82 0x1c00c87c90f26 0x1c24453401984a6))) (q (q (w 0x22a43f8810b0bc2 0x3e60c28a16807f 0x137c308805b00f6 0x23ec37785090a1a) (w 0x269401f80a502f6 0x377c0a98155026a 0x146425d403f874e 0x1844307805b061e)) (q (w 0x2ad422b84df07e6 0x382202dc9a508ca 0x34841b2407b82da 0x16c480807b0e72) (w 0x198c47d86cf0dde 0x12f417d80a502f6 0x26946ef8135007e 0xce41d38253000e))))) (q (q (q (q (w 0x3e4286403f867a 0x16c1518d8e80b7 0x304c0bd88fb0dde 0x213c44d8149030a) (w 0xe9c450887d1a4a 0x1d646e4876080f7 0x14fc0c88c1081f3 0x3ee140859904be)) (q (w 0x4ee42d8dc91169 0x3ec45c814910bd 0x1941e480f90276 0x5ec22a80f301ea) (w 0x27244f9807d02fa 0x1bbc37a89930cce 0x61402d8a170df6 0x16e0528253000e))) (q (q (w 0x1ea07dc8b1025d 0xa8c513405b80b6 0x4be1db81850afe 0x1bbc28484df00fd) (w 0x250c32f88fb1482 0x4bc0df8c3301f6 0xe9c03d80a500b6 0x1ee263885e80b7)) (q (w 0x317417d807d1b92 0x1e2426388e280ff 0x108426f8aeb0277 0x240422a8ab5083a) (w 0xbec0c2812f142e 0x1dd42638ccc8333 0x23ec36786ef0332 0x3174052807f0cc6)))) (q (q (q (w 0xcf401f805b05f6 0x94c00382fd0672 0x5b4308403f8032 0x2694094824b1bc6) (w 0x97a02dc3a7078a 0x6664c986671b9e 0x4bc1258a1702b1 0xe9c15d4159874e)) (q (w 0x145425c8532838b 0x167417685d5062e 0x966308860f0812 0x119c3b684c70e99) (w 0xae6284850b05f6 0x71415c84df04b1 0x56412980070562 0xe9c1e281850df6))) (q (q (w 0x18445f28900838b 0x285c286850b09be 0x1bec39381c50552 0x61413a8c130332) (w 0x94c003803f078a 0x176a01fc019074e 0x1594210860d1a32 0x2a843ea8941182e)) (q (w 0x131c3e58c130ea2 0x31043ec8185025e 0x641d38339067a 0x1f2412980070ee6) (w 0x27243de412f807e 0x56437d86ef1326 0x1f44094805b0496 0xe9c1e28275030a)))))) (q (q (q (q (q (w 0xc6425c853680b7 0x16c0acc1ed03ee 0x6aa02dc3a7078a 0x78c21a80850c72) (w 0x2d422a80670462 0x272412f825d016e 0x1bec37789930c82 0xb5c3ec84c70a1a)) (q (w 0x304c3a8846700b6 0x4bc1e2818504ea 0x1dcc00c83a702be 0x1f3c3dc8253000e) (w 0x45200cc03f0f92 0x21c201fc6670c82 0x250c21088491042 0x5ec22a813510d2))) (q (q (w 0x1bec37786671392 0x19e003834e80b7 0x283442440b584a6 0x5f44a1887501e2) (w 0x45637d86670bc2 0x4be22d846514a1 0x4bc286811510d1 0x7bc0fd8877098e)) (q (w 0x94c003877d03e6 0x7164a18848822b 0x21a437d81630cce 0x21dc26f84c70a12) (w 0x2d417782f30c1e 0x309c3be8867022a 0x94c00380190f86 0x58e2638876816b)))) (q (q (q (w 0x219c3ca805b0a1a 0x643e18c270efa 0x21a202dc253000e 0x5ec09a8b3f038a) (w 0x183c2ea89b6838b 0x1bbc0b1850909be 0x1df41d481c511f6 0x1c00c87c3184e)) (q (w 0x25a449641e384a6 0x7044a182611092 0x3c409a831910d2 0x264c333817d02f6) (w 0xaac2a3812e83df 0x119423388730eb6 0x1bec0b188670a1a 0x16c0f18c4503de))) (q (q (w 0x309c3be85fb016a 0x94c00380190f86 0x94c00380190316 0x16e3b282568033) (w 0x31fc6098c670fa5 0x24a205ac7d9030a 0x2ca097cba5048a 0x1b1c04283f5008a)) (q (w 0x184c30f87590c6a 0x51c1158185083e 0x115422b80f301ea 0x5ec61987e51096) (w 0x2d46e480a502fa 0x1bec320866702be 0x3e20f1c6ef1392 0x78c2338cfb030a))))) (q (q (q (q (w 0x38520f1c6fb0cce 0x14342848467030a 0x78c333807c83df 0x1c0f781e38df6) (w 0x1394455423184a6 0x23ec377850904af 0x8c4427818512ea 0x94c00381e28463)) (q (w 0x1e4426388f083c7 0x6140f182b884b3 0x8c417d825909ca 0x78e19c8253000e) (w 0x8c63ec8c7f130d 0x199c6a38dc903d2 0xaee377897f0df6 0x2463e081030121))) (q (q (w 0x24415d80830f91 0x27d428486fb0cce 0xaec33380908107 0x1fc11842bb8df6) (w 0x180c21087490cce 0xbec62d837f14ce 0x1ee03d877a80ff 0x159422d8a1d1201)) (q (w 0x1fc15c850b156a 0x1c03d82fb0576 0x94c003825904a6 0x20e041807f93ea) (w 0x2ca0f1c33903c6 0xfd41eb8045010a 0x184c22b86c70c6a 0x51407a8467175e)))) (q (q (q (w 0x5ec0be80f90282 0x3ec052822b030a 0x1f2c3f9878310fe 0x199c0af8253000e) (w 0x1bbc4e486fb0c82 0x3e60c28760808b 0x119c286804510a1 0x1db2022c89b01f2)) (q (w 0xce402240f9830a 0x199c4da404583c6 0x27d428482318df6 0x94c0038c5d076f) (w 0x317402283b68783 0x116129800703c6 0x1f644a38c7f12a9 0x264c1298a0f0332))) (q (q (w 0x213a0f1c6fb0cce 0x1bec33381e312ea 0x14242728ca683c7 0xf5e0f183b78a1a) (w 0x9640f184e50571 0x78e129800707ae 0x6643e543d784ea 0xf6613a86fb1826)) (q (w 0xf6e44d84670ec1 0x1c62e850d030a 0x6141eb83d904a6 0x1ec21ebc045078a) (w 0x307c42d82d301ca 0x226c55a865f11d6 0x8c611889f5136a 0x1fe62c807f0a11))))))) (q (q (q (q (q (q (w 0x1e9445587ef00b9 0x17637d86671b92 0x1f6c3c980e51881 0x351c26c83cb00ba) (w 0x1bc462c807d0122 0x1bbc4bf86fb0cce 0x2c4150823100fe 0xf141eb827b0312)) (q (w 0x1161298007008a 0x94c00381e318b9 0x8c650b850c80bb 0x1f543de85651281) (w 0x94c60981990ea2 0x1bec37789c91326 0xa9c154805d0462 0x11419e83c504ea))) (q (q (w 0xf6c62e850c808b 0x142202ec253000e 0x17462e818513ea 0x96202ec253000e) (w 0x8c61db82b909ca 0x234213dc253000e 0x31640b288a1156a 0x17413d8185055a)) (q (w 0xf140228253000e 0xa8415682d284f7 0x13940f788aa8543 0x387a0f7c50918b2) (w 0x93c0b38bdb00ae 0x169c1028de1048a 0xa8422d8725196a 0x316455a850b1202)))) (q (q (q (w 0x8c40f7818505f6 0x114129800700ba 0x59202ec27b0672 0x6620b2c185000e) (w 0x5943e888a1014a 0x5961e2827504a6 0x2b120b3cbe913e1 0x6720f7c2750332)) (q (w 0x5543e381c11a2a 0x378c0cc825f0592 0x59c0f782b11346 0x1c0b28c130312) (w 0xf1413a899304a6 0x4d40bd87ca82cb 0xd9c1658d4a82cf 0x1bec33381670333))) (q (q (w 0x37520b3c04500ba 0x311c07885e111aa 0x31046718ccd02fa 0x9ee21f88a883df) (w 0x169c22d8add0a71 0x8fc28a827b197a 0x3784411830d0596 0xa864e4836706d2)) (q (w 0x1d443e484670169 0x7bc150813502f6 0x1bbc4e4866702ce 0x17437d81650672) (w 0x1c0c48c13008a 0x226a05ac18504a6 0x7be0bd8167814a 0x199c0cc81350f96))))) (q (q (q (q (w 0x666022805d0df6 0x1ed41b382cb1ab5 0xa860bd8be1026a 0x23d4242848b1299) (w 0x11fc454827b0bc2 0x2c84079861f0db6 0x1fbc43d82fb14d6 0x2843d288ab0f02)) (q (w 0x1c15080a5013a 0x1444668409d84a6 0x33f462387d30402 0x1f642f087d718fe) (w 0x2d40cc809d0f92 0x1bbc4fc897f0cce 0x11402e86fb02ca 0xcf40ac83c4808b))) (q (q (w 0x1fc1e04045808a 0x240c15d87c880bb 0xf043338c590122 0xc5c078805d0df6) (w 0x176022839f05d2 0x1e1c092894301f5 0x349429380a50cb2 0x4a46208ce31866)) (q (w 0x20c1e0407f84a6 0x17403f83a30107 0x25bc46a405d808a 0x236454b84f5098e) (w 0x1dd467185290f5a 0xe441c78129101a 0x94c003805d071a 0x372202ec04506de)))) (q (q (q (w 0x131c07d84e5122a 0x1dd46198ccd1a4a 0x1c1d18a03101a 0x30aa03fc08304a6) (w 0x333462380838bc2 0xce403f838f19c6 0x287a02ec04500ba 0x1bc433389990d3a)) (q (w 0x3c4380407f8df6 0x37a437d866702fa 0x31743e588bb0ec2 0x6146098253000e) (w 0x345a048c05d067a 0x1f94425885f1766 0x5f40bd894301ea 0x107c2b6409d8a42))) (q (q (w 0x119c22a85cd0842 0x1d443e487d90502 0x180c11c809d0f72 0x148450f807d09ca) (w 0x1fc33389c91332 0x8c437d86ef0de2 0x1c609809103c6 0xe440ee836f04a6)) (q (w 0x17419e8185008a 0x1fe0788d0e80fb 0x2463db891d1155 0x142c12c845b160d) (w 0x23ec4cc86ef0a12 0xb2c6ee409d8cbe 0x7bc5b98135116e 0x28645c889b1176)))))) (q (q (q (q (q (w 0x3c40b08a6b0479 0x29ec0f88319126a 0xcf430086030aca 0x27d428486f11332) (w 0x1bc44cc80a10122 0xebc689833d0a12 0xaa404e81b3036a 0xdbc03e89f500ba)) (q (w 0x2d61298007008a 0x317417d891d18b5 0x1c154809d016a 0xebc689836f04a6) (w 0x11402e81b3036a 0x240204ec07d13ea 0x142c17d80b588ca 0xb2c57741598a12))) (q (q (w 0x5863d2827b027a 0x1ed418b82cb0479 0x2940be8be101e2 0x284048860102c2) (w 0x1bec37886671332 0x1c4fa809d02b2 0x344c19e836f04a6 0x6cc0da807d075e)) (q (w 0x2162022c04500ba 0x1394434405d8a2e 0x23ec377850900fb 0x1f0c43c8c27038a) (w 0x1df40b18019008a 0x94c0038019008a 0x1bc46d683c08123 0x131c2f0850910ea)))) (q (q (q (w 0x13d401282b510ee 0x21e4048879f06fe 0x21b443187e90efa 0x6402287c31092) (w 0x1d6a048c253000e 0x116c233887316de 0x7a42858ab510e2 0x197c47d89cd0dde)) (q (w 0x219c0a484e51b92 0x1f0c43c884910d2 0x2740488c44813b 0x21c2048c019008a) (w 0x27620e8421025e 0x2860e28be10f3d 0x23ec37781630a11 0x21a461380a102c3))) (q (q (w 0x1f0c3be887900fa 0x94c0038019008a 0x1f603e88788143 0x97413081df038d) (w 0xe641b486770402 0x1e7c09a81470c2e 0x2f840bd80cb01ea 0x1bec4c9866702fa)) (q (w 0x218c3f482fd0a12 0x1c3be807d10d2 0x59600c804504a6 0x5ec0ccc41103d1) (w 0x37844388135038b 0x21cc3ad86af16de 0x142c55a845b08ce 0x1b0422e845483c7))))) (q (q (q (q (w 0x3d40a3861f14e2 0x27240be817b0196 0x78c37d86ef0cce 0x309c0b284c1098a) (w 0x311403e886910ce 0x1c3be87c30142 0x21b443187e904a6 0x1f60488019008a)) (q (w 0x219c27281611b91 0x1df443c87c310d2 0x1144248253000e 0x1fc0be40918032) (w 0x21bc28486fb0cce 0x58c43c886909ca 0x1f0c4338c27022a 0x1c00c80450efa))) (q (q (w 0x24403e81b304a6 0x182022c3b30033 0x6e44184061836a 0x1fe2b98cc080fb) (w 0xe8c1e2824902e9 0x22ec62e8de88123 0x28615c82311c2a 0x22ea08aca1f1175)) (q (w 0x13f20b0c8610292 0x5243ac4163888e 0x424085819e82cb 0x7be1cf8caa83c7) (w 0x1db2118c0831999 0x119c3b5423d8bc2 0x943da4249914e 0x224c40388d711e2)))) (q (q (q (w 0x1784473428190be 0xac60528c168543 0xaee430820711c9 0x14ca030c33d00c1) (w 0xa8447443b78a4a 0xf062f088e88543 0xf5e377846718c1 0x540df800f19cd)) (q (w 0xac621082b087b3 0x226a1edc3a50e71 0x5e405281030292 0x2e3c636442582fa) (w 0x10be1d286c88857 0x312221acc5f10a1 0x6cc15484378a8e 0x110e6a38358887f))) (q (q (w 0x34b43ce813d10a1 0x17843c7446b82f6 0x2a3c48187a688df 0x125e3d686308923) (w 0x22d2261c21f07fd 0x28fc3d244c994ae 0x15a266c7a70f5e 0x93c227405783fa)) (q (w 0xb6e12982da889f 0x31f209bc155026d 0x36c48244f58376 0x13b609b84ec89ef) (w 0x337a28cc51d0a79 0x147c38b451d8372 0x65e0cb8c648a7b 0x11b221dc51f0875))))))))) (q (q (q (q (q (q (q (q (w 0x6ec6c7446d8a52 0x153e2a686d88a7f 0x36820cbc521032d 0xeac29f456d996a) (w 0x15be23384548a7f 0x348223ec3e708f9 0x4fc5df4581848a 0x16762b388c08b2b)) (q (w 0x2f822e4c3d30b7d 0x10845a64097812e 0x17760e489ae8bb3 0x30ea2fcc1d51979) (w 0x1f621f0c21b07c2 0x36e230cc8c70502 0xabc318c1d513c6 0x18de27285088c6b))) (q (q (w 0x2e6231ccc5b0f51 0x1a644bf835915e2 0x19460da8dca8c7f 0xe8c32dc28f0789) (w 0x1a061bf8d9e8cff 0x1a6e19e82951b71 0x2f72350c07303c5 0x25c3ac46a38cce)) (q (w 0x2ae204bc8510f3a 0xc0e346af8fda 0x654319868f0cee 0x146c28f8c7a8007) (w 0x8d416c81df0006 0x251436f835b04c2 0x29043418003840e 0x52432f8663130a)))) (q (q (q (w 0x77e15a86de832b 0x338c29387390b81 0x32aa16cc42f0c1a 0x3224136442f8742) (w 0x147e37f87388a37 0x139c55a898103d1 0xc4469b468f827e 0x7a2363c10b0212)) (q (w 0x25c3e046c9827e 0x2940ca8dc8812f 0x1f2c2348dc28dab 0x1f543e487511542) (w 0x65469646d99826 0x1bae1648d0c8db7 0x98e18a826306c9 0x98a379c20d1a41))) (q (q (w 0xafc618426399ca 0x75418a8db90592 0x1c064a888588dff 0x3432384c1c900e5) (w 0x5c40624717859a 0x1c8e25485c282e3 0x1cbc0cf8c4707fd 0xc6c0718aca8e4b)) (q (w 0x1cc6232845281c7 0x37c40e4826b1269 0xdb41cb839b00e2 0x1d3e165821919fa) (w 0x24e23aec91f0775 0x2e4c37d85f1120e 0x16623b2c27f0a1a 0x9fc2f785f3145a))))) (q (q (q (q (w 0xef42f885988ed3 0x1dfe24385c28be3 0x2ea23bbc77710d1 0x18fc354479586ea) (w 0x1c6e38d84528f5b 0x33d23dec1810f19 0xddc2f647e9814e 0x1c22402c4e50fdf)) (q (w 0x72413647098532 0x36ba410c299103f 0xbb45e5482396ca 0x37c07085c4904b) (w 0x1f4c0f487c89063 0x21e63f684fc90df 0x1a7c1dc892306b1 0x7cc37948dd8d62))) (q (q (w 0x1e72379c27104e6 0x174c3bf49058712 0x30b44ca80148eff 0x24561668c96921b) (w 0x247629285270b41 0x247e49c827f12bd 0x24921dbc3b7170d 0x213a491c3df079e)) (q (w 0x1a063e487a50d02 0xf541e9801b17e1 0x5a41bf8e2c924f 0x1c6e38d81e8925b) (w 0x22ea195c32b105d 0x24be47288ab03d2 0x169a264c4c91165 0x79433449419952)))) (q (q (q (w 0xb8411685210dae 0x18042478485160a 0x372445144858772 0x1aa410388fb1166) (w 0x1fd2290c3bb12b2 0x1a9c37c87f10dc6 0xaba334c0f10216 0x1b5e04980a5174e)) (q (w 0x136237cc5e311c5 0x240c20887f18292 0x25361bb8ba8928f 0x21c43b384671745) (w 0x11f40b149519182 0x1be637c883e82c7 0x1f324aac47d09f9 0x23043c28d31171a))) (q (q (w 0x2b4c4b549599072 0x2c7c3b3495f8842 0x199c4bf895f0fa6 0x256415c86fb0dde) (w 0x25343b9495f9c52 0x1f344a6c7c30fb2 0x226c6ab875e92d3 0x1b8a4b7c7c91146)) (q (w 0x52438d497581ee 0x2b4c4c48a568e37 0x230469887cd06ee 0x261e43588c3115a) (w 0x263607886e711b9 0x15540498a69055d 0x28cc3b189431b92 0x1ba43728af90cce)))))) (q (q (q (q (q (w 0x1f342b38ad30292 0x230c45688c11a62 0x26ae4bf81e8932b 0x26b62108d471aed) (w 0x108409f837f1aed 0x21cc232850e935f 0x15ac4f4450f9602 0x7943ff88cf091e)) (q (w 0x2c0c52b869d0c06 0x1e5a2b5c37705c2 0x15ac4398a570ace 0x7a421084d50a1e) (w 0x27e44bf86fb120e 0x142437889990dde 0x21a41bb84c88a1f 0x132423289c08993))) (q (q (w 0x20143e1456b916a 0x25fc210850f15a6 0x1212287c5090dde 0x1fc41bb835b019a) (w 0x1fec43881491206 0x25fc4cc850f0fa6 0x1bc448386670c52 0x15ac28486fb0dde)) (q (w 0x22d46d987d4890b 0x1e5e04c89528a1f 0x26ba4dac5e30fc5 0xddc70349af840e) (w 0x22cc4348761040e 0x27a610389ac9383 0x35dc70381490ea1 0x27c6103842106ee)))) (q (q (q (w 0x1f0c4a1841115a5 0x1482208c42113e2 0x1d9c0a4837704fa 0x304c20887d310e2) (w 0x148c65744119382 0xf941f384fc8a43 0x1d841038e069383 0x26c1eb850a93e3)) (q (w 0x9f44b743d788ce 0x104620888670ebe 0x1d7e44e85ed1151 0x17b432f8adb0ed9) (w 0xddc3af89bd05be 0x25ac4dc8e290292 0xb7c2bc8ad293ef 0x1aa4355896b12fe))) (q (q (w 0x137c4fb4579960a 0x27ee1bb875e93ef 0xcec4bf8ad312d1 0x254455786a90842) (w 0x250413a8293160a 0x137c0ea854713f6 0x58c48e858906a2 0x27dc26f8411055e)) (q (w 0x5240cc8ada8823 0x219c3e188710eb6 0x1ae20ccc4df0822 0x1bec37889071332) (w 0x1d841bb84670a16 0x104644d88ad10d2 0xc9c16f86ab1605 0x6642084327913a))))) (q (q (q (q (w 0x238a0ccc4df02c6 0x26f42f6873f1356 0x169c0a485650c06 0x15e44b5832704ea) (w 0x1a7a193c37709be 0xad40a483590c4e 0x127425485c312d6 0xc9c22d844709fa)) (q (w 0x1f62193c37709be 0x197a208c7cd100a 0x1b546e488c105be 0xddc2d584110ebe) (w 0xa7c0ea89408823 0xd4426f8411055e 0xdc0cd457985fa 0x9c413680730976))) (q (q (w 0xa7c6dc81d5061e 0x170c20882cd055e 0x111c27e849d0952 0xc9c17e84df0af2) (w 0x17b445c43278332 0x137c1bb8327115a 0x17f42f582e4864f 0x118414f85a70aca)) (q (w 0x1424157845b08ba 0x1bbc39f8dc90a16 0x7a4374897f0cce 0x21ac3e188710292) (w 0x21b4434886710c6 0x6642d584df064e 0x2a4166819a8333 0xc1c00142e58636)))) (q (q (q (w 0x145c22588788007 0x1a5456d43278f32 0xa9407d441188ce 0x111c39d44fd8556) (w 0x66619381988af3 0x26f4371898d03d1 0x1fc2313c1491182 0x22e235cc1491306)) (q (w 0x1cee45688690fde 0x15e44a0818512a9 0xabc14e850103aa 0x1f344b5875f808a) (w 0x1444357480586a2 0x201640281988d5f 0x26f41578093138d 0x1ba43338dc91286))) (q (q (w 0x52444e88c103d2 0x178c3af883490c7 0x137c1a888631152 0x1d7c0c2875690f3) (w 0x21e420880f90bc6 0x14041a884df10c6 0x25bc15740f98292 0x218e13a82ad053a)) (q (w 0xc9c0cc80f91009 0xd443af8e2881f3 0x66407c8327115a 0xa7c4e28e2c81f3) (w 0x4546e48093055e 0xd4449786e90cce 0x22ec0a484110ede 0x137c46488ab0fb6))))))) (q (q (q (q (q (q (w 0x180207cc0f9064e 0x1c2a0ccc359170a 0x1f543ec856708ca 0x1bc4317475f8fa6) (w 0x12143af82df0bda 0x16ac1bb89fb130e 0x1c2c242462f89be 0x21dc43884650ace)) (q (w 0x18bc433886b10e6 0x2c72242c5ab09be 0x15ac3a289f30bde 0x22d426488b91166) (w 0x137c24288ad1136 0x2664564448581f2 0x28417d86f11552 0x22a40c28183142e))) (q (q (w 0x15ae44e85ff114a 0x25fc377818302b1 0x18be461850f0bff 0x25c4569875f0a0d) (w 0x1c2e39f874712fe 0x17f42f485eb16b5 0x159c4ca84650e16 0x17a62b584210c5e)) (q (w 0x29640f384010a31 0x27cc1bd837d163a 0x1c6c38586e514ae 0x201c474846515a6) (w 0x10842f488c70fb2 0x10443b341e78ad6 0x23043e98149030a 0x137c280856b03ce)))) (q (q (q (w 0x26c20f3c48501f2 0x1d841f986ef0132 0x152c0c289d9156a 0x114157869b0f96) (w 0x270445684651c52 0x79c44d88b50a02 0xc9c07c84df090a 0x2c741f98b2883cf)) (q (w 0x27e44f984530aa2 0x119439f87451392 0xdee2108a570ace 0x7a2200c0db0e69) (w 0x2ad2242ca571312 0x2614349456b92e2 0x17022f5c65f0bd3 0x1ba4288862903be))) (q (q (w 0x52421081e90e1e 0x18be07b891683bf 0x2b4a349cc710fa9 0x1c6e210870b957a) (w 0xc9c3ed846511ca 0x22ec45584df1192 0x3e607c81e711d6 0x1f320f3c9fb10cd)) (q (w 0x1cd61bb85ed0c4e 0x10843a2ca9315a5 0x1cd443588710f86 0xb7c3a54735897a) (w 0x1cd443b88c70fb2 0xc9c26f81e7097a 0x79e26f873b01f2 0x1f4a2cec59d1185))))) (q (q (q (q (w 0x60c2674735965a 0x3e425189c10a02 0x119445a41e783ce 0x143c46f473b9136) (w 0x1d1e2108a808a1f 0x1d2e4568dc90f99 0x239421087450fb5 0xc9c45d88c91156)) (q (w 0x79c07c84bd09be 0x5a436486f881f3 0x2a6a0f3c97f1c52 0x1b2629181b70a4a) (w 0x5a437c868f1379 0xdd46bb475f820a 0x21e63b48764900b 0x21c43cf868f10e5))) (q (q (w 0x2e7c1ba8a0892a3 0x25560b489b903ce 0x1ea43e683750c4d 0x1e543c4462790d6) (w 0x25fc0f487af11c6 0x1f323cac1590dde 0x25a64608d3115a6 0x1cd24b7c6d5055d)) (q (w 0x189c44e47358fe2 0xa4c6c48d2c8c4f 0x347c46e8d250cca 0x1c19d810703aa) (w 0x26441ba8ba90f02 0x219c45487a50f92 0x1dcc08388dc9307 0xdd40f48ba90dce)))) (q (q (q (w 0x1f0c3ec87d312d6 0xeea46ecd470f26 0x1c4d680931422 0x25541ba83230d52) (w 0x5a44dc86f903ce 0x30e46e284f483cf 0x347c27ac94104da 0xcec08381d5053e)) (q (w 0xdd45d48789000e 0xd443d788e30ece 0x7542b4894092ab 0xabc22d8bf5120e) (w 0x1b5438580f10dd2 0x255421086e303d2 0x351c20883510b56 0xa7c138456985fa))) (q (q (w 0xc8c157809303aa 0x21c43cf875b0032 0x237420881e70ad2 0x384c26f86271306) (w 0xee20f3cd4701f2 0xc6c18e85b90f5a 0x347c0ea8bf50bf2 0x2ea43c08007020e)) (q (w 0x22a43d2899106ea 0x18322b4cd4710ce 0x16e46bc89571aca 0x7542fc8ce30636) (w 0x1c19d81071a3e 0x1eb43ca89508f5b 0x79c31385690ebe 0x79e6a380f909be)))))) (q (q (q (q (q (w 0x11fc37d86a30975 0x15a60a48a950a12 0x1c3d6854513b1 0x2cd41fb856905f6) (w 0x227445087c91322 0x16f429c462789be 0xfdc25d81d50636 0x1b8c36a80f1055e)) (q (w 0x23043e68b350bc6 0x137c45f88c7137a 0x131c57446a38b56 0x1c10387730aae) (w 0x2d244ec8511055e 0x2cd421083f70a8a 0x1f443ec87d312d6 0x2b94525479589be))) (q (q (w 0x28cc48e8b351692 0x7a438586e508b6 0x52426f86f90842 0x1c36a813a8e17) (w 0x15142b489d9055e 0x4ee17e85ab07ee 0x14944f684b30a65 0x4ec38547d18a46)) (q (w 0x4ee35184df0f2a 0x2ed42f88d85165d 0x1dcc48389c913e6 0x1eb437d86ef0dea) (w 0x25ac2108465156a 0x1f3c3dc87d30faa 0x1c6a2f8c7c30fb2 0x1c2e08286f908ca)))) (q (q (q (w 0x3343fd88cb14e1 0x7a456980a3091a 0x25fc3ef89430fe2 0x1bec37784650cce) (w 0x1c2c3d681591202 0x4ec2f881490ad2 0x1f4459a83fd07ee 0x79c31386a309be)) (q (w 0x13f427a40cd81f2 0xcec45887ad03aa 0x38a400381071a3e 0x10445d487610f06) (w 0xd443d38d2b06ea 0x4ee3e588ad1172 0x29462e8d5904c1 0xabc00381c1040e))) (q (q (w 0xd3a27ac9d90a6e 0xdbc1578db9003a 0x20645d4876504ea 0x22d462e878308ca) (w 0x14ec2a285490f5a 0x2cd471483f709ea 0x22b445987cb0276 0x22c444d88b910d2)) (q (w 0x33607c84df019a 0x13fa27ec57316a9 0x1e6428b844b0d76 0x26f2385c0f90be3) (w 0x243c0f88d3d0fba 0x145c1fb857b081e 0x2cd438dc0f90f32 0x33407c88bf0e16))))) (q (q (q (q (w 0x1f761f28b748f2b 0x1fee3e484650fa9 0x1fc444d8a991169 0x1bbc37a897f13e6) (w 0x1ce4175813302b2 0x14ec20c847f096a 0x29cc2e081f1189a 0x15ec302840f121e)) (q (w 0x3745a283f70aca 0xfc426f87990a2e 0x1c2c27d852109f2 0x33607c80cd0f2a) (w 0x41c3ef80b50ad1 0x2d60a480f10972 0x1f3220cc5d519c5 0x2304456889d03be))) (q (q (w 0x24e4312859283bf 0x15a61038a8489f3 0x3ec3c383231a79 0xa8c5628c13092e) (w 0x2df42bc82ad10c6 0x164e3af8e28892f 0x5245bf47879322 0x14a416c47958e6a)) (q (w 0x168a16cc1bd036e 0x12ec29585311952 0x1dfc6c682d101b6 0xa742bc84ff0fda) (w 0x2644484896a9033 0x232e4de86f902d2 0x18142ea849709fd 0x232c71444978ba6)))) (q (q (q (w 0x20661a88819055e 0x218c14e800712bd 0x127427f8579055a 0x3e406684df1032) (w 0x1e1a40cc0f90be2 0x206640c80f90be2 0x11fc4bf87350c4d 0x256415c85c30dde)) (q (w 0x6140c185d51b1a 0x32d429f8c8b1872 0xe9c26f829d137e 0xd4407c80cd1032) (w 0x2df430285c28573 0xe408681db01b6 0x15141fb84bb0a6e 0x27b459a8863800e))) (q (q (w 0x294001879491bb 0x1be44b586df0292 0x1b944c986291466 0x11fc4c887350dd2) (w 0x137c15c82af11ba 0x206406680f90b56 0x17fc56940039c52 0x1be44c8896b0842)) (q (w 0x137c0018e29137a 0x1062001c0cd1032 0x2bc30682a90546 0x2a6215cc57309fa) (w 0x159429989f30a76 0x1e6428b83f70dea 0x26f44c8810502b2 0x2cd415c818309be)))))))) (q (q (q (q (q (w 0x3e427d83a70a42 0xe06688190006 0x1ce4643861b1281 0x1dfc34d81d513fa) (w 0x10bc2bc84ff0fda 0x10663ee8e13053a 0xabc24b804503bd 0x3e41a884df0832)) (q (w 0x106602288ac83bf 0x77e07c85f103bd 0x199c0ea86d71a59 0x24c43748763092f) (w 0x1ea446187cd12d2 0x271227ec8c1113a 0x34b404985ff985a 0x1bbc333897f10de))) (q (q (w 0x7427e81590df6 0x136a30dcd471c26 0x1bbc4bf863f029e 0xdbc30484fd02b2) (w 0x53e26f8d470c36 0xcec68f851f062d 0x1d8227ec107067e 0x34ac54686fb092e)) (q (w 0x22b43e58c5d02b2 0x137c27e814f1136 0x29436d414f9c26 0x2304456889d0f9a) (w 0x16ac0a782af0032 0x77c2f882fd0766 0x53e00180cd01f2 0x10bc65a853f1871)))) (q (q (q (w 0x77e1d38a43053a 0xecc00c86a31139 0x53c00181df055e 0x2cd224bc0f9019a) (w 0xe9c27d85210572 0xae424b84188573 0x33407c81df055e 0x2cba0efc14f0006)) (q (w 0x5340a58c251666 0x1f4c437842108a6 0x119439a83cb0f72 0x2d41fb84ba8833) (w 0x27b459a83fd0832 0x25fc39a850f08fe 0x1a8c0ac86ef1392 0xc0c184df0c4e))) (q (q (w 0x3e40ef80cd029e 0x145c34d85f8816b 0xabc00c871a892f 0x2d42908b35092e) (w 0xc0a784fb0766 0xe0ef80cd01f2 0x5140a080f50b1d 0x26456d817d08ae)) (q (w 0x61433389c90ec2 0x141c1fe86fb0dde 0x31743c18b3508ca 0x226c45688b50f96) (w 0xc43f87f31162 0x137c0a7818303be 0x14da001c0f9019a 0x10345a482750bee))))) (q (q (q (q (w 0x23e459a856d082e 0x264410384210d92 0x155a05ac2af0df2 0x1ad430b85130326) (w 0x9c362814d0296 0x23dc59781e9078e 0x1bbc4e4897f13f2 0x10842328a7f0a0e)) (q (w 0x9e37c8991020a 0x27642848973055d 0x22a44528781066a 0x276471440cd90ce) (w 0x79a0a0ce23055e 0x4ea0a2c0f90be2 0x51444d88690e16 0xaba09dc0f909be))) (q (q (w 0xbf436a814593b2 0x1f3444e88c1137a 0x105c2d58b59029b 0x77e5cf83bc829f) (w 0x7b467182c31372 0x92c2df85c30a6e 0x15b42d082750c0a 0x5120f3c9ed11f2)) (q (w 0x33428784191b92 0xff42d581e7004e 0x1bec3338907082e 0x1424377897f1392) (w 0x13ec488814f097a 0x12bc4f6813b166a 0x137c07c80030962 0x3e409d8b3516b2)))) (q (q (q (w 0x33600184af13da 0x9d42b681411169 0xcd437d8907077a 0x21a445687830a12) (w 0x105c066889b1172 0x4ec27d8b351222 0x12bc25889ed11f2 0xc25e80f909be)) (q (w 0x26f427e8006819b 0x22fc25187dd099e 0x4ee07c8003019a 0x2cd420b840d0299) (w 0xc2d588bf0276 0x3e42f8813b81f2 0x5365ac8b348283 0xc09d88bf0282))) (q (q (w 0xa742b6413b81f2 0x1f7426780cd000e 0xc25184ff088e 0x1c27e87868283) (w 0x13fc26783ed0282 0xc25180f90fba 0x6405a4141819a 0xecc209829d055e)) (w 0xe9c4d28b350276 0xc0a080f9019a 0x9e2d58026816b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1094496219983003707),(3,1425561),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,100611824025647),(14,9335147007963584495797),(18,2535548817783202240660741470543901),(19,40380168729682644129788052575619711035),(24,109412682498185),(29,12282306713),(31,1072082975572320985181528924174),(34,106115153797167),(36,517249969260297448407461202620828797698114),(43,128103306305670),(45,810742502202146832),(46,1094499516503900218),(48,1089977225179488425),(51,864792845361725608),(52,846779546229506194),(57,96768768655499),(61,837753100084912186),(62,1139543762806513837),(63,76473450479738993033724076),(64,129207784546474),(65,1089970077414260857),(72,66498041350774506225090708),(75,10552375365464125554735),(78,73449327870485795447595072),(80,1585405617501241441),(86,11678122127),(87,129758144512204),(90,73451135926196072226709563),(99,1900739),(100,139104395567134),(102,1094496218506592315),(103,1683603422718953213516427619811334),(105,127242468005662085500534803),(108,85772310077578),(110,16309379102),(113,8929174493463661822102),(114,8458230325794783856397525666996250),(115,66497856896844568011686036),(117,626470506330030850226552897681),(124,1135040711592788027),(125,98967590600794),(127,8412544060560386654375),(129,102258474082319),(130,16107618416),(138,1288168044376326158),(146,710635920009830720334532567054),(148,8412544060560386654376),(151,133606435012781),(155,102815948316811),(156,1085497268139008167),(157,8966113021999562055739),(160,8966171583644702048315),(162,127556637876270),(166,626471110792940664690449072285),(172,1585399020431089756),(173,2629943),(176,1135009369000501275),(177,138553297870992),(178,6862837363796154212368),(179,49481177620495),(180,12215091228),(184,62871116281940435107168392),(191,3579078221848289452046),(202,5821333838919109726230351664373774),(203,4612231018310374096936),(204,7708093149182888012823166202634266),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(225,12482723895),(226,32342160285471891861487630),(227,1324087979945549830),(237,819750800968704134),(239,1441251946517766192),(241,124806851911818),(244,12765628834750780792858),(247,869295345544593565),(257,792372905794208187097280798734),(258,8412557569709464420508),(260,10994520702001000833034),(261,10994736881380184383498),(272,837765199746654346),(273,1058444880022667402),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(280,133052987965608),(283,25942769225122153660684405521167855167062856146970),(286,9664618512),(292,1089950282312065105),(299,1134960438653182030),(300,1134990677303369817),(305,4624854911611423452702424729747624),(309,833262149740863630),(317,1982542),(320,76169189527144577037123615),(336,16242311280),(343,1425454),(344,279806791223248859707182800927),(348,626471111014333118770811773085),(349,9298212957725321977899),(350,36272091640008663909163026),(360,837769598330101906),(361,1080962878159519856),(362,12483739706),(364,9335147005214469923004),(365,1080969473349263407),(367,1032515439619671655611617468447),(368,14020966716625669070901),(370,40379235612568879256106859082152009866),(381,83569393999950),(384,32342160285471891861512206),(388,132505111232681),(401,32342344752912628957028366),(403,1135040712532533442),(405,864791194214334521),(413,133602945179801),(420,105565532897432),(422,101717040799896),(426,12483518599),(444,45942760214570557673545742),(445,309519165923789313520307920956),(450,76168082564861522787024961),(472,12214992912),(475,131956563714246),(480,16107069552),(486,23757406307),(491,3579082724901046837265),(492,1026919682631073959),(493,76472970675221550868095144),(494,14794739153262386675778),(496,76171182131326297667141807),(506,179225227747334),(511,7158165463545855164550),(512,102266997989527),(516,1139543212648267957),(519,15168250022),(520,3579082724898160984081),(521,132505715417264),(522,134704335896755),(530,1288131751163715606),(531,12765628834200420605963),(532,2535581007247792759327058047754287),(533,9335151511563211866289),(534,1585329197751664719),(535,1139516820879220912),(536,13691871370),(538,102265051127866),(539,9298244509314483323049),(540,1053944579064004651),(541,307042076882487431396084695084),(542,2914842299064660647967),(543,1135039612953567401),(545,11585257889863274291250),(546,6862837375893399617562),(550,601709891897159250223108923542),(551,138554573168781),(553,12322906976431257542726),(565,1288131758478581774),(566,76473598089726430331551910),(567,10201489432),(569,100616656593046),(573,16107839632),(574,14295900304),(576,57491443542417847953778846112267059206),(578,309519165923766794971609792538),(584,1288115259294605334),(585,58639839069355527435075730),(586,122108185952827929656680482),(587,73451099037196680961646767),(589,37782510941179011878084630),(591,133605831123122),(603,9298212923638247186507),(607,133606502391883),(609,581890458266291085233160863878),(612,940906974040006873023993561147),(614,109416420453971355838570524),(619,29319845736436971480891418),(629,85770296557661),(630,1139539910891774109),(631,123314123386407213708361757),(632,15168118953),(633,131956698005721),(634,38551628247982480068160949196083912735),(635,103366643605651),(636,475403131224955286448635314223),(638,76473524235171948337160345),(640,16913244316),(641,34156139337732942140547119),(649,23757471843),(650,16242262243),(652,36271648728982117673140258),(653,8633913992795529773222),(654,1139543762806472877),(656,15772459212),(670,277331515939597768003812868140),(672,7627077364375599745621268613234728),(673,1621361843598065704),(677,131957033337000),(679,109417121750045719400374346),(684,4612208489316651565116),(692,264948790484262719457119920175),(693,1932106369059225679),(695,12322861933837510909966),(696,13429788193594314203180),(700,132505983885488),(704,1067478468093370536),(706,1135039063399416012),(707,5132043911673487076763208512790680),(708,76171219020335037466517712),(709,1135039063399170220),(713,8855491097759417229371),(714,3579078226249758760989),(717,15906709713),(718,1080992561818869856),(740,134156727894211),(741,2515266397298923014271456770277404),(743,837769598330101899),(744,13724936103172250435636),(748,124826203070194478018682959),(749,1103514965451964596),(750,8670811988390934077609),(751,138554908508340),(755,222109402808374),(756,1032515439619671655611281924127),(757,710651029405472784137509625887),(758,4612231007314788229180),(760,9335147005213933060252),(762,7708187196958688130282974519984208),(764,1080988167665213608),(767,8412584592957033013390),(777,14351864145614343323654),(778,1860046026913366058),(779,14499438098204019736582),(780,1135009371148714034),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,3449143),(786,3023169),(788,3547451),(789,309519165923766794971811274812),(791,279803768724178321057532600345),(792,101167352119471),(793,14499591230488700059682),(794,101167352119342),(795,1585335794821455960),(796,85772108242972),(797,3350797),(798,3481873),(800,3547409),(801,14647165183078376472610),(802,37783101309046965024546833),(803,942110),(804,3350805),(806,3449113),(807,3547417),(808,8929061902373466005673),(810,1135035756072149085),(811,3416349),(812,8707921672960839467182),(813,869298094524981421),(814,3023135),(818,3514655),(819,3547423),(820,70728912635910601759752251),(821,14499591248083033849922),(822,297140067504077441804152619062),(823,3187043),(824,3187015),(825,9003105606937009922230),(826,3186983),(828,3186987),(829,163425616307353245215308726278),(830,3350827),(831,869295894897729693),(832,11585393033590585540658),(833,3481903),(835,34155991687194967395319822),(838,3350833),(839,34156102444244244965580829),(840,56826413437437686773571754),(841,1080992561818869790),(842,157786428899408),(844,3383611),(845,873804442864312489),(846,14020088509750865256508),(848,8375646064964713889943),(850,3350845),(851,80273610948638),(855,1135040711592919139),(857,4169432579004432842800),(859,76473524271219437389439146),(860,27808651527886044909617183),(861,139104530219221),(862,14942313105852063088706),(863,1089951383434608754),(864,15052993570294320398402),(865,1080944184179867760),(867,56221876731643029735268410),(868,15369420974),(869,34156139261164601313984526),(870,133605831155925),(871,3481935),(872,3514703),(874,282282671080404632232341659679),(876,8855085732553952673822),(878,601709891823448838970495361158),(880,2842945),(881,32342160285471893740576790),(883,3514715),(885,102816686727315),(886,80273610948728),(889,68915671633582329186009230),(891,13577348635934797078569),(892,15704965226),(894,16443482301),(895,68915929924032007033512111),(896,71333486338788292274503738),(900,1085468127255666827),(901,8966176087244329418811),(902,267427390867211961919565250574),(903,264948790484262715057731133471),(906,127556637876393),(907,133603012305043),(911,8633913992245169733770),(912,4169450606599229603919),(913,1094496219781808306),(914,76171292595615206279823494),(916,3416435),(918,297140974714950986839901093940),(919,16913424579),(920,100949475383920686996774982),(921,1950108670390165526),(923,3449209),(924,1026919683100868776),(925,131947905630289),(926,8633923006042299809964),(928,1139516821147566234),(929,6936818042713121456274),(930,29319845736440269612998687),(931,109412398870107956041179215),(933,1288082275288178735),(935,626471110534501579180253347979),(937,8633918497494601515146),(938,1139544311555596466),(942,2398346971951317467174),(943,72544183072845146748477499),(946,36574175444400738629328943),(948,4464621021529241034799),(954,810742502202212376),(955,864776896872423488),(959,139104530112690),(963,1080992565644460091),(971,10551893424771076136977),(972,1094504467595501762),(976,104576031436796394391986205),(977,190767348006926),(981,1026919682966642856),(982,1139544312495136921),(989,101167351906343),(990,1089957431218159640),(1000,1990885),(1006,14832705692),(1007,3579082725447916797974),(1009,819735405792378934),(1011,837749804301860922),(1012,1085463728873414795),(1013,864771402066083904),(1014,133605831188693),(1015,4612231007314788229179),(1016,12765561280206010277919),(1018,80273610948698),(1020,80273610948704),(1021,131947905556510),(1022,2951834876848101343246),(1024,2914918868503522131982),(1026,227808473021317092718367973402),(1028,1292583126337929242),(1029,1049464069583937707),(1030,1135006073687965820),(1032,34458075586179676921987090),(1033,1099011914909311157),(1034,846779546028187787),(1035,1058449279075721355),(1038,134702322532448),(1039,824255500577489065),(1040,1085468127255675049),(1041,3568289393054962089273142158938163622671933474),(1042,139102986346675),(1045,10588994098295986184221),(1048,133605830647955),(1073,42041764588985551893522224504854986926),(1074,68915893003518413156712602),(1079,12766200791903456444442),(1084,4464621025927287545903),(1091,9335151511563212128460),(1099,1288061931101593614),(1100,1134987379708313724),(1125,1053942378832551983),(1133,1491059),(1145,783705507583754289),(1146,1099011913835569335),(1149,3383583),(1150,2629919),(1151,1139543212648169673),(1152,131951596798041),(1153,1288079525166702614),(1154,6862891425685662310458),(1155,3547457),(1157,157784281120816),(1158,68915892971990466314748043),(1159,133606435258566),(1160,1026940025743884441),(1161,3383599),(1162,133605830877331),(1163,34155733486838173420216342),(1164,3579064711049407315982),(1165,480377561656164984347566645382),(1166,16175112400),(1167,4169256925423617753102),(1168,15839617219),(1169,131956698005699),(1170,1080989270062727366),(1171,133603750527158),(1172,133606502392010),(1173,1058448728514674830),(1174,1135007172124975163),(1175,12766281934764289785882),(1177,828762948495417479),(1178,1094477526137757862),(1179,309519165923712734181814820878),(1180,1441214007528063023),(1181,1080949679992873053),(1182,1734183115005848895502),(1183,133606502391978),(1185,1288079525166702606),(1186,11142315338119512449038),(1187,3394610782212584628246),(1188,8965991420966902775942),(1189,129207850967130),(1190,58034047714703893999345694),(1191,70124154677265752803598426),(1193,1288059732078305294),(1196,70728875746898563090309179),(1197,4611978784842518511658),(1198,1139543212648366288),(1200,1292559484488826894),(1201,702630266581557309),(1202,127558516924591),(1203,2398346971950243561486),(1205,1490974),(1206,3579082725447916765198),(1207,430837592005184455370978279455),(1208,3514721),(1210,264946977058585753524415750169),(1211,1139543210836074669),(1212,24181431311148993462222862),(1213,4612172457769041354808),(1214,3579082729848245289008),(1215,3383643),(1216,2892123),(1218,3416379),(1220,3121499),(1221,100617126535338),(1223,123617277192009961460531234),(1224,1491022),(1225,3547439),(1227,100617260753046),(1228,3416445),(1229,36269877760486248263516184),(1230,8412584596255769239727),(1231,68915929865478613935382674),(1232,14315123807345938333762),(1233,869297544769192109),(1234,16980418748),(1235,16309330098),(1236,103366643826827),(1239,309517351981630540618521763869),(1241,133605830926517),(1242,819735405792379001),(1243,16241918016),(1244,12886392896),(1245,786487),(1246,1491040),(1247,1085473625686343855),(1248,16913244361),(1249,2398346971951317434382),(1250,100617126535310),(1252,3383631),(1253,2892111),(1254,3416411),(1255,133606435078322),(1256,2744607),(1257,2951834874649078087694),(1258,1139543210634641553),(1259,132504440135849),(1260,127556637876399),(1261,100617059385486),(1262,1134992872366907451),(1263,8929061886975671803965),(1264,9298212941231439749181),(1265,1597606),(1266,2398328957551734079502),(1267,783706608773414958),(1268,386269634417324117662334672943),(1269,85768349671451),(1271,9334975834338937225364),(1272,356559073400633963877807644719),(1273,3481969),(1274,16912711773),(1276,3383659),(1280,2974017),(1282,4612208486566060326968),(1283,1135037413930401964),(1285,2398346977999235465242),(1286,1094477526070509718),(1290,91282533294843413626478606),(1291,131951059804241),(1292,1094493469995614355),(1293,1139516821281767544),(1296,4612203982417885093917),(1298,129207784136843),(1300,129207784038539),(1301,9335151511563211907253),(1303,8892357580805304238225),(1305,3481963),(1306,32342381569829139229523994),(1307,139104060407989),(1308,103915594293390),(1309,1139544860908855477),(1312,3416427),(1314,788222854663643278),(1317,132506990543049),(1319,1139544860908855483),(1322,105565532823704),(1327,1058442130840731787),(1329,1094477526070542490),(1330,869297544030929050),(1331,4612172457219889520669),(1334,1094498968359362743),(1335,104576031414278396255133725),(1337,134156727967954),(1338,1292566082363932698),(1339,1441220604597829661),(1340,1080989270062727239),(1344,13356005721448725102666),(1345,34156102444244245569724486),(1346,32342381650910976496230442),(1347,104576695564619044209549341),(1348,72846340898429289400500397),(1350,3579064710499651502097),(1351,1288061931101593622),(1355,1099011914909311159),(1356,13577312604388730871887),(1357,1044959370579132584),(1358,226513421869148),(1359,132506319249577),(1361,1585333595798208537),(1365,1139544862318362829),(1366,226505905635408),(1367,9298253513215471616168),(1368,4612122915974116933661),(1370,1585329197751697487),(1371,111225344855148633803726895),(1372,1135040711928479954),(1373,9298253517066983866578),(1376,824256049930616982),(1377,124257230577833),(1379,3579082731499056414794),(1381,8929061901822569136274),(1384,157240296464398),(1385,12765561280205473407007),(1386,1441218405574606873),(1387,1139544860908757149),(1388,3579082724901046706193),(1389,1288072926217846801),(1391,11806425149669825175577),(1392,101167352135815),(1395,9298253504421391925426),(1396,199567870754904),(1398,7121276478999942758446),(1399,1032515441575152628765896966170),(1401,134702725242923),(1402,601696894431942857068534497430),(1403,2951834876848101343249),(1404,4169319985712931749905),(1405,157239759593498),(1406,8892398125847945052354),(1409,1441220604597854264),(1410,1441220604597854256),(1413,34156139369251542462447686),(1415,1139544860908806301),(1416,9298253519816232632522),(1417,7158129430352400441490),(1421,1657421977235554384),(1422,111225787599529900205940815),(1424,12765709898993713274909),(1425,131957033476264),(1426,1139543762471190740),(1429,235851754438736),(1431,12323893258702270578760),(1432,842273746773524627),(1434,9335079443521531822237),(1435,76473265980758765432438941),(1436,102816619479187),(1437,1139540462862213293),(1438,98832748210268439733944326),(1439,842273747780214938),(1440,1139540462862180509),(1441,1080989270062817480),(1442,133606837936329),(1444,16175087817),(1445,1558361479949549659),(1448,1589821252104175642),(1449,132506990280785),(1454,1139544862049927341),(1455,1288059732078313497),(1456,2974049),(1457,1094478076094898330),(1459,1058456975657246874),(1461,869297544769175725),(1462,8670987639222433071242),(1463,1085496716772614289),(1464,1589832798117167152),(1467,123616834470152191827386402),(1468,157240564899854),(1472,1099011913835520147),(1473,1630397080533745738),(1476,73449401725068866288173190),(1482,134156727967922),(1483,131957033476273),(1486,124256626532487),(1487,100065759207481),(1489,37782510941179012280967216),(1490,133606435012778),(1492,4464548965583463874585),(1493,1445681871819456526),(1496,117269494144196338226946082),(1497,122407096840658888262115334),(1498,1441187618846318617),(1499,122105197422654854925770786),(1500,102816485294234),(1504,792729752825897095),(1505,29319808829436374502596625),(1506,1058449279075868826),(1507,8892380107049778143374),(1508,1085463729074946190),(1510,127558516859049),(1511,1094478076094881962),(1512,129207784259722),(1513,3579064711052628934670),(1514,1094478076094660755),(1515,139102986313901),(1516,96768768688297),(1520,1288079523287638030),(1526,9298023808193931911324),(1527,873796744135131270),(1528,8966135548799832473746),(1529,16616688737389691836617105506075492358),(1530,101167352111254),(1531,7158124910807975280774),(1532,1085495065357689003),(1533,1017922379652120710),(1534,1017924028919562374),(1535,1139544860371943580),(1537,1085473625619234989),(1538,138546518958173),(1539,76171182131347188388020378),(1540,15167774855),(1541,8707800053779794886714),(1545,9664061455),(1546,13577312602188029493265),(1547,4169401058206027431950),(1548,34154552733070276163715086),(1552,19647110851798349423779854),(1553,1085496717980573866),(1554,12322934001327489499150),(1555,105557411618831),(1556,8929021365024385925136),(1557,1089970077414260850),(1558,8412584591307564245134),(1559,73147133340642768407642226),(1560,564559297937638673671957897362),(1561,837768498281513018),(1562,1562793056464879630),(1563,27808651518889292021841934),(1564,8412526042313250930856),(1565,7158183480145401471146),(1566,7158183480145401471149),(1567,56826413414915840278855710),(1568,98967590600734),(1569,6862977020473640075402),(1570,864790096045736000),(1571,9298253512116429856951),(1572,9298244509318241452204),(1573,102816283992218),(1574,105565532872871),(1575,133606435258534),(1576,102816753819818),(1577,101716571013289),(1578,1139539913509134509),(1579,1139539913509036205),(1581,702645111263797276),(1582,83569394008153),(1587,12322906976431257542670),(1588,100617260753031),(1589,1099011912359174291),(1590,9335151511563211866284),(1591,1058470169796796554),(1593,36574175493945280184918033),(1594,96768768532615),(1595,7158165463547868733606),(1597,13355929156955920621615),(1599,15771574302),(1600,1085496717980590253),(1603,130303873360038),(1606,138544975421470),(1607,1139516821147680944),(1608,128104850071694),(1609,1135040711928217778),(1610,97025631923314147166126128),(1612,8375632554165831827623),(1614,76473598022154291630325941),(1615,7121285485649575911576),(1616,73146875099735434166681735),(1617,4612208486566060294173),(1619,1134986279256858705),(1620,8744810635517526139046),(1622,564558995521729838427049132200),(1625,1925349),(1626,16175112368),(1627,101167351849095),(1628,13356005721448725102634),(1629,7158129430351393734795),(1630,131956563312806),(1632,8707921672960638042284),(1633,79172421288017),(1634,101167352135855),(1635,1094475876803190959),(1636,9298240006267967209642),(1637,4624869764775942602002249773301894),(1638,98967590600824),(1639,12765628834200420999194),(1640,13355924648408021327914),(1641,1058442681200779430),(1642,68915893012529460567990440),(1648,1139541010403442861),(1649,124806650757288),(1650,8412557571359201657000),(1652,869297544769167533),(1653,869298094524981417),(1655,1012654900665982928595003260938),(1656,15975294731985484988436),(1658,1085463728873414798),(1659,68915671624569631903293594),(1662,1094478076094898346),(1663,1094477526137757831),(1664,1139543762470928564),(1665,15570616455),(1666,842270998598623371),(1667,824254950485901447),(1668,9298240006267967250602),(1670,101167352135827),(1671,8412557571909225906326),(1676,16308322334),(1677,8375664084311025746090),(1678,1932087675817869326),(1680,1026919682631098536),(1682,98967590600782),(1684,828762948898177171),(1685,85765866643483),(1686,1288115259294605326),(1687,579403088706397967904709795854),(1688,7181434955),(1689,1139516821147631786),(1690,1139544861982597307),(1694,98967590600800),(1696,1982646),(1697,942176),(1698,1982560),(1699,85768014356507),(1702,6862891406993494630427),(1703,100953939833753197487767566),(1706,16241336416),(1707,32342123247851515010080785),(1712,12322780866295170981919),(1713,1139544311555645621),(1715,1441214007528095791),(1716,1441187618913443865),(1717,873792346222944394),(1718,9335115457474271305909),(1720,52779712503823),(1721,2914801762269296582678),(1722,1288072927291629590),(1724,130304410247341),(1725,122408351372412926619615298),(1726,123315045737123898500644930),(1727,6863017558368784269427),(1732,96768768655375),(1733,70729023428980979902259366),(1738,264946977058585738129508089873),(1740,2398346975798534291481),(1741,12765583798204147130397),(1742,96768768688143),(1743,11584825526706189361181),(1747,76473450488747293545136322),(1748,950361788171845811),(1749,1139543212648169648),(1752,794830952076878642830650073119),(1754,1085497266528444561),(1756,873799495061995695),(1757,139104060121269),(1758,1058446529558601901),(1759,1085496715094909101),(1762,132504641470609),(1764,10551947481162623344671),(1769,12323469967616364896270),(1770,68915671624575129729958038),(1773,1825580289944514897476308764278790),(1776,130304678666394),(1777,869297544769151130),(1778,4612231007314788229149),(1779,121508585685149),(1781,842269349196734606),(1782,824254950418817166),(1783,1876083),(1785,76472970648195005167239307),(1787,8892357563211104788625),(1791,136128068075627420567365118791552516448262),(1793,15369650290),(1796,1139543211641364653),(1800,1139536614034866332),(1801,16980418716),(1802,1134986277444886544),(1803,34155991763780352464134191),(1805,11843057419692470886414),(1806,9298239962829606625341),(1809,34155733486838174628380719),(1810,9664126992),(1812,1491034),(1813,138550679707741),(1814,16912924796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1966326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d401380190289 0x2cd41fe8417081a 0x137c0a083a7134a 0x3341d98003097a) (w 0x1c2c013c13b01f2 0xe9c16c814c816b 0xc07c8027016a 0x13f47144027819a)) (q (w 0x128c3ee84cf000e 0x3e400188b1019a 0x13d471440b5804e 0x2cd420b840d0f96) (w 0x226c26f88b3016a 0x3e400188b1115a 0x5342f840b5804e 0x3e401388b1016a))) (q (q (w 0x36e415740038006 0x12ec25e8744804f 0x5c1e783d30cd2 0x108444287c70036) (w 0x157443e88811112 0x249c2df872f0c0a 0xc1ea83d307a2 0x3652001c4df06a2)) (q (w 0x1f043ac80b5827a 0x33642788590f3a 0x5a207cc9631155 0x2e7c1dc413b827a) (w 0x51619a87828283 0x1f6a0a6c5e31059 0x22ac3db88e514de 0x79e09e8b5e829f)))) (q (q (q (w 0x1e743e0882b012d 0x1f2204bc85110c2 0x1f4a16cc7a51642 0xb6421087af1642) (w 0xc9460c42d989aa 0x83439c440d81ee 0x379c1b48417858a 0x2b6220cc16d02e6)) (q (w 0x1d6442984a38842 0x106442788590f82 0x58c48e85890a8e 0x6cc21b416389be) (w 0x36e4161834e886f 0x170c21b841905aa 0x15e41f8849d0952 0x58c0c0829f196a))) (q (q (w 0x20545c444f59382 0x140400184f48a0f 0xfec4eb800e89eb 0xd9c283820d058a) (w 0x13d4458885106d2 0x14040b681730006 0x143e003818e89eb 0x5ec5db80f51765)) (q (w 0x241c33383bd084a 0xcd41c185090df6 0x1dec42f85ed00f6 0x21243e0810310a6) (w 0x147e3f288551096 0x9744c880a512d5 0x9d40ef86a91226 0xfc424e87228a7f))))) (q (q (q (q (w 0xdac100853f0af2 0x23ec55689bc86d7 0x3c44c8896b1aea 0x30c05d852d007a) (w 0x169c2d183fb08b6 0x1fb409b8de11292 0x15e421b83f10e72 0x26e41b582c51bee)) (q (w 0x5b40b984df0d92 0x147c5b18181055e 0xc26f850f0302 0x14044e0816d02e6) (w 0x38a2061c4f5055e 0xc061885116c6 0x30e280816d02e6 0x30c4308b631c59))) (q (q (w 0x1404001817302da 0x17c04a80ce8187 0x25fc22a84d503d2 0x119c28586ef1392) (w 0x1b1c172405f8842 0x36e4136827100e6 0x1d4204ac29f03aa 0x1f143dc805f80be)) (q (w 0x108437c40cf8fa6 0x264406783b115b2 0x105c1b340cf937a 0x86468d417386d2) (w 0x41c623872514aa 0x31a418d89350212 0x2f02172c2cb03aa 0x12242e1436b83ae)))) (q (q (q (w 0x2f64039835f0336 0x25243a944178396 0x7640858a0c89eb 0x1dc0a9819a8a1f) (w 0x17b228fccfd16c6 0x38a4287851f06de 0x58a29fc8511172 0x5320b1c003030a)) (q (w 0x58c1578853008a 0x217c00185010186 0xb14557414d8006 0x2d8c1a645578e7a) (w 0x155c1518b6b02da 0xe4421f80070fa2 0x30c0b1814d0aaf 0x27444a9414d8a02))) (q (q (w 0x10fc20c855682c7 0xc0a688511162 0x65a061c5010186 0x1cfc3a385fd0dee) (w 0x1b944bf89f31466 0x108431584d5070e 0x17d458e414d8ace 0x27e44b8871d0e7e)) (q (w 0x65e23285670e22 0x214c0cb86af0e8d 0x216c42f814d08fe 0x213c42c88611092) (w 0xe4207414d89be 0x1bf428f438797f6 0x264220cc50f152e 0x32442a5455785ca)))))) (q (q (q (q (q (w 0x75c25d8d030066 0x54c0cf456d87f6 0x163e40a85070b13 0xd941008a850df1) (w 0x163c2b6847f0b7a 0xdac20b456d8a22 0x1bf455780cf052e 0x137c2b683950732)) (q (w 0x155c3e882e502be 0x2e5c1b54557829a 0x105a2b6c1d71a06 0xe6437e8aaf052e) (w 0x155c2b6858f072a 0x53417280cf0fa2 0x2ae2067c4df02be 0x1f4406787ed1686))) (q (q (w 0x4142108c16819f 0x388c08242e58df2 0x26444de89b9173e 0x283220bc2af000e) (w 0x155e47a81cf096a 0xe541cc86fd155e 0x148c20b850f0a3e 0x5344e080cf09be)) (q (w 0x15b600185010186 0x105a2c7c46511bd 0x2704067856d0832 0x140400184df029a) (w 0x15ac38840cf8186 0xfec0eb8538829b 0x54c0cd8364882f 0x205428384199292)))) (q (q (q (w 0x5360a687468ad7 0x163a2b6c1550b11 0x162622c84570842 0x2322281c6930a05) (w 0x143c28f458f8b3a 0x10660aa84188b3b 0x35d209bc1370029 0x1f543c585f581ee)) (q (w 0x14fc45645f79082 0x33c43488bb09be 0x822067c5010006 0x122433e87e700b2) (w 0x1fb455c84170e06 0x15542888513045e 0x159c1bd81971502 0x216c42f88530842))) (q (q (w 0x137c427885910c2 0xf12104c2530b56 0x14dc2a5829503f6 0xe442b583fb03ae) (w 0x11416a42098412 0x1d3229fc853055e 0xf5c48b875701ee 0x108436c89bd020a)) (q (w 0xabc0c286f91322 0x10641b48201000e 0x82429f83910a3e 0x137c00180c31382) (w 0x378a1ebc501019e 0x5b41b48225069a 0xf5c005850f000e 0x2704104853f0722))))) (q (q (q (q (w 0x33c06185010006 0xa541008c3a8413 0x340c288854b0aa6 0xe442b581d7082e) (w 0x206c0228e28869b 0x27044568197069a 0x22cc45a88b90ace 0x82444d88bb10a2)) (q (w 0x30c280800309be 0x24e2061c327019e 0x12a447a40cf8d52 0xc16a4209893a) (w 0x1f040818322864f 0x2940e2434d909e 0x1e7c18088708723 0x10662f188d887af))) (q (q (w 0x15e44a4877f09fd 0x33d414f836b0432 0x2b64049876d093b 0x25ac21088290646) (w 0x1be446581690bc6 0xc9c06184df137a 0x1cc4a444a99322 0x12a62548e288a03)) (q (w 0x1e8229fc5e31171 0x5a44b58ab51302 0x14fc4de86f9020a 0x12a626f84a91322) (w 0x2943ab849d101d 0x1efc1918ad90126 0x108441c879b09be 0x29bc3df449d906e)))) (q (q (q (w 0x210455a86ef12fe 0x1e6c41c883f093a 0x137c2548837106a 0x30a24ec3270186) (w 0x14fe24e84a98be2 0x3c1068c870d6d 0x340c2a28549003a 0x26942b581d7082e)) (q (w 0x199c389401d873a 0x1e3c052854f12a6 0x1be42f1896b0842 0x17da30dcb491c52) (w 0x56471186fb0cce 0x186e5cf861b1376 0x2d2437789f90a9d 0x108426388410a12))) (q (q (w 0x20e441f87791c46 0x264430d8837108a 0x741578007173e 0xe744d28b35073a) (w 0x137c06183270a7e 0x358c2a482228a9f 0x13b41fb8517121e 0x269459a854f102e)) (q (w 0x30c29f8327073a 0x10ac64f45499372 0x34ca215c39318da 0x16ec2a7c3930e86) (w 0x7459a461b8912 0x15241c989a5093a 0x104a313c0c3064e 0x34d443185810552))))))) (q (q (q (q (q (q (w 0x1d0416285b90b7a 0xe4c4d2816d1bce 0x127459a86271692 0xc9c2a48393134a) (w 0xe1c25d46278186 0x16e400e83f709e6 0x189c2158de70b76 0xe4c4d2849d166a)) (q (w 0x60c06183270a92 0x34d200ec549093a 0x1ce21c3c5b90ab6 0x34cc61d82c5052a) (w 0x10ae1c989a50436 0x12766b1855b1b75 0x12d420d81f10079 0x2bc30285bf095e))) (q (q (w 0x1d0423d80ad070e 0xfe4027816d030a 0x379c16289490e72 0xae44d28b3509f6) (w 0x13b42158393102e 0xc9c2a4801d0a7e 0x25442d401d8186 0xabc4bf86ef156a)) (q (w 0x1f04066834d14de 0x214c3ce884f10b2 0xc428801d09be 0x9d4052870c807b) (w 0x144415785650382 0x25452585371b8a 0x11d41fb8b490a8a 0x21643e08ad90eb2)))) (q (q (q (w 0x28c59e404f90a6 0x2cbc0f484d5013e 0x1bbc4e4897f184a 0x13c42d8465156a) (w 0x108442587e50f82 0x2cd41fe885310b2 0x215c428884f007a 0x74061800309be)) (q (w 0x108461a84d4807b 0x2d8c03b8cfc809f 0x33146dd8204812b 0x1c5c0d740ad8526) (w 0x35b41028df3069e 0x143c2a380ad000e 0x111c16585790b42 0x78c49240ad8896))) (q (q (w 0x7543a78a0d0972 0x37cc3048556819b 0x2bd20b6c2cb1352 0x4240ab42058596) (w 0x35b40b684f5040a 0x384c28787ad019a 0x82427f844b0fba 0x30c70984ff015a)) (q (w 0x2b600e803d0412 0x33fc112800714a9 0x147c67e809518d2 0xf416580ad073a) (w 0x12a401ec01d0186 0x1ec29d8720812b 0x1eb4487856510b6 0x30c1fb8799168a))))) (q (q (q (q (w 0xc429884f003a 0xc42b8095166a 0xd3a04ac03d0186 0x283422681cd093a) (w 0x147c67e810b19fe 0x12a427d839d0a42 0x74061803d012a 0x1e840c2879c807b)) (q (w 0x1ec28486ef12fe 0x2b64157875909fa 0x108442987c10032 0x213c42b83b309be) (w 0x2542f88858812b 0x7401e80c310a2 0xae424b40ad8006 0x214c00c82af015a))) (q (q (w 0xc428809510b2 0x7401e80c30766 0x2b626784ba812b 0x2454598833f0a62) (w 0x153c30d86eb0212 0x8241658bff0fba 0x30c01e8de70726 0x7600e80950596)) (q (w 0x5c00d8a6d1369 0x22541ea83d30022 0xe001801d109a 0x462f185e511d9) (w 0xc6c63481090335 0xc7415a8a0a803b 0xf60ea8bf50636 0xc4c0ce803304e5)))) (q (q (q (w 0xcc68340958592 0x30e0f98c2a8067 0x26c066c26f055d 0xf542e4409b8126) (w 0x33341c782d082db 0x1f020e6c3c505d2 0x1f243e587d313d2 0x2164180879c840b)) (q (w 0x3532104c851109e 0x5f215cc1791206 0x8ec28c43018132 0x2792193c5990b2e) (w 0x10f413f89391c36 0x1b021a6c0a504fe 0x25e21c3c4c1098a 0x2c0a1fcc421040e))) (q (q (w 0x10ae4a183fd91fa 0xee418e8275004d 0xc02013c3bb1ace 0x704333831901e2) (w 0x29460a86870e4e 0x111e0e0875c887b 0x7cc56185dd0a29 0x2fd418d8a5519ca)) (q (w 0xb04686444b83aa 0x314045818a8583 0x113624688108317 0x1e3223ac36f06d1) (w 0x94c47684c7000e 0x29422b4497918a 0x1174271850a893b 0x9b4148876a8953)))))) (q (q (q (q (q (w 0x30ac359821108e2 0xc6c19f82e710ea 0x14543c681070632 0x75426385f30bde) (w 0x210c46288ed0bf2 0x21745e188e70022 0x36e437f82751852 0xabc34d858d11aa)) (q (w 0x229c44888c5008a 0x210c43a87d7116e 0xa3c66944ed8022 0x145427683391856) (w 0x16340ea869b197a 0x21d402282af1122 0x13b646280111086 0x217427281490389))) (q (q (w 0x84410688ef11c2 0x1f5c0498c2b00fa 0x9c419c88a7116e 0x75434d8db904da) (w 0x13b4473829d1122 0x444218045055e 0x1afa03ec875118a 0x274461244ed8212)) (q (w 0x13b608584ec89e7 0x187a27acc950779 0x7cc32844fb81e6 0x1e3419a89e489fb) (w 0x2fd407881070fae 0x276c04988ed00fa 0x210c0ea826d04ea 0x27943eb44ff8022)))) (q (q (q (w 0x2caa28fc07d01e2 0xef435986b10bde 0xa44473876b08e2 0x7cc1738c2b0526) (w 0x13fc18e851f0636 0x276c136809304ea 0x754476807d118a 0x30a27fc0111086)) (q (w 0x2cd447740c3847e 0x277c1bb852182ea 0xd5c06b80df081e 0x90442e8acb0a2a) (w 0x235410682110486 0x13fc100807d1122 0x210c0ea831b056a 0x1694473453f8022))) (q (q (w 0x1434453845b08ca 0x1e3428a84c70ab6 0x30ac1a08ac303f6 0x1ac434c89710a7e) (w 0x30c47688c50d52 0x75418c831b05ce 0x30e27f80111086 0xfdc5818b3711dd)) (q (w 0x276442e89df0ab6 0x2b0c0fd844b0a2a 0xecc44888d50682 0x30c1dc836f09fe) (w 0x210c0ea8319063a 0x14821a0c07d0022 0x2c0c06b80df081e 0x217456589df0a2a))))) (q (q (q (q (w 0x30ac10682110486 0x30c1dc836f0682 0x13fc03e889111aa 0xc6418d82e7063a) (w 0x30e008884303aa 0x229c04c829f0ed5 0x9d419a89e50bf2 0x1f5c3c684fd0a2a)) (q (w 0x41c10c821d00e6 0x13fc06180f109da 0x4442188ed03aa 0x125c41340c380fa) (w 0xda442e43418186 0x125e05288a68897 0x13b63eb80c3104e 0x131427fc4c10cd9))) (q (q (w 0x14342858433098e 0x131c27f443388aa 0x4741718bb689ff 0x179c19a8ad50a3e) (w 0x30c413807d1006 0x13fc35486610c9a 0x1bbc219846108ba 0x5f433186cf11f6)) (q (w 0x229c27687d701e2 0x231442181070f1a 0x147e469888f0022 0x126408e833511d9) (w 0x13fc284851f0d7a 0x229c219846108ba 0x1f4462888f11a6 0x4442181070f1a)))) (q (q (q (w 0x198c36786610c9a 0x13b40be88fb0dde 0x2fca08ec7d701e2 0x32c031802903c2) (w 0x5f40bd825f04ba 0x78616e86671326 0x234c1de83bb092e 0x209c03e8803111e)) (q (w 0x143437d89070186 0x100c0234433918a 0xcb41dc82e3023e 0x18b45d8864b01fa) (w 0xac03286130012 0x127422a817b0196 0x9e445380a51aea 0x193c4e4843304fa))) (q (q (w 0x1bec37789070cce 0x200c44788d30a1a 0x209c03e88c50022 0x2ba42aa402b8186) (w 0x1b04210857109c2 0x118430f8ddb0e32 0x1474112404788ba 0x984014804700b2)) (q (w 0x36ac1b488e10402 0xe0c1c0885d11de 0x200c44788d306e2 0xac22d858d118a) (w 0x1f413b8275014a 0x35d40658993026a 0xdbc06188270cce 0x18c0e38260808f)))))))) (q (q (q (q (q (q (q (w 0x32c4c980a50c3a 0x19633a86671aea 0x98410083530895 0x2edc5d880650052) (w 0x234c1dc836f008e 0x2940088803111e 0x264c09a807d04f2 0x30c41386671aea)) (q (w 0x35f42f64047914e 0x169c6e28da680cb 0x224446a806511de 0x1f4462888f11a6) (w 0x18c3dd826080cb 0x19419b80f50c3a 0x18cc35e86970916 0x223c4698bb70c42))) (q (q (w 0x47400888431006 0x209c13b827904ea 0xed418e80cb0186 0xcbc476406580fa) (w 0x199c6ba804700ca 0x92422d807d1326 0x11840618827014a 0x231401588a708ba)) (q (w 0x30ac35e8494808f 0x15f41f885470916 0x169c6e285a90afe 0x23b441188ef00cb) (w 0x235402386fb0a12 0x200c44788d31122 0x116c061882700fa 0x229c22e84610492)))) (q (q (q (w 0x11e13a88c50056 0x234c44888d500c9 0x209c03e8803111e 0x1502032c2750186) (w 0x1884383832f0b9a 0x1944778d7d1af6 0x200c44788d311da 0x9dc13c858d118a)) (q (w 0x142403e80c3104e 0x1ac439b897100cb 0x92422d80470d5a 0xac453845d08c2) (w 0x1bbc0324047918a 0x5ec33088fb0e6e 0x294124845b008e 0x117423080c3104e))) (q (q (w 0x11e462802b114e 0x13bc2e5851318f5 0x17ec46286210e06 0xeec0f0871305ba) (w 0x30c413807d077a 0x196469888f1006 0x1f407ec33311d9 0xdcc687885c823f)) (q (w 0xeec18e811f00ca 0x4442188d5077a 0x209c052811d00fa 0x13840a840118186) (w 0x187c32986c109de 0x32c01480630012 0x5ec12f825d128a 0x1aa447d89131aea))))) (q (q (q (q (w 0x15cc2bf88e10022 0x2314401888f11a6 0x15940618827014a 0xa4031861e8013) (w 0x5ec12f825d0196 0x29447d89131aea 0xeec07e898e8023 0x35f400886a9077a)) (q (w 0x223c469800911de 0x30c413807d1006 0xac453845d08c2 0x1ef2004c047118a) (w 0x2ac44c787b30662 0xeec462880311a6 0x23bc6be807d077a 0x234c1dd836f0c22))) (q (q (w 0x137c03e88c5111e 0x122c59288ee80c7 0x1aa400886c11afa 0x234c26f800900c6) (w 0x209c1248803111e 0x229c22e84610186 0x2602388c50056 0x1bec48381e10779)) (q (w 0x11c004850912fa 0x223c46988a7014a 0x209c03e88c51006 0x261a087d70186) (w 0x229a008c1eb0a31 0x23b43b2802b88ca 0x24473807d118a 0x1da2023c0c3104e)))) (q (q (q (w 0x209c03e88c50056 0x11c00488e70186 0x7841dd400991da 0x80a015c907077a) (w 0x32ea023c9071326 0x29c6f540638026 0x3f62888a8480cb 0x21aa08ec1d50a71)) (q (w 0x3c66540198032 0x2fe45e4400f802a 0x355c3e6411f8526 0xd6a0a8c7631182) (w 0xcaa0f0c23b0466 0x15fc5a041eb973e 0x52440489428407 0x8ce049871e844b))) (q (q (w 0x92624882b910a1 0x20e43c289eb1b31 0x1104057427990d6 0xa4c61e42b98aba) (w 0xcbe61682708657 0x170a013c907004d 0x33aa199c2f705d2 0x98c1e24337867a)) (q (w 0xe34131cce9066e 0x14b41364341837a 0x10d410443538b3e 0x1f2c34787d286e3) (w 0x1f243e087cd0faa 0xc0c12d43738f26 0xc0e4838993077a 0xdbc0bc813502e5)))))) (q (q (q (q (q (w 0x199c1de83bb060a 0xa3c61d4381920e 0x2eaa1dac20d071e 0x100e13f8939014a) (w 0x93462a824b07c1 0x10ce238850a87c3 0x26fa220c4e709b5 0xe5461c43438686)) (q (w 0x4fc220444b8732 0x11c628b8bd08883 0x9b4629824705a5 0x2834150448b85de) (w 0x1c41b6449183aa 0x314a135c21904d6 0xc3c135888d003a 0x9ae16984910622))) (q (q (w 0x1cc13980a70565 0x125610c8c508567 0x9ac24a801d18a1 0x12441878311111a) (w 0x834245836484d7 0x1244188830f04d6 0xa82135c1d5062a 0x252135c26b0596)) (q (w 0x256189827300e2 0xa86084810b0d85 0x1e4c3d38ad30f39 0x22d40a4885a861f) (w 0x96e13f825a8623 0x32b20f3c82b03cd 0xce41a0448b99aa 0x8341c786908683)))) (q (q (q (w 0x2c0a248cce9051e 0x189455b415b82b6 0x272c28644959ace 0x36ac0fb895c892f) (w 0x127603d842c8933 0x24aa276c3251841 0x13be10d826f03da 0x142a05cc0b90265)) (q (w 0xa4c39c44ff96e2 0x144e15f882104da 0x129c07645198432 0x147e25c85388a3b) (w 0x1f243e68e170f85 0x14863e68c8d0faa 0x358229fcc8d0f99 0x230a2a0cd7513a2))) (q (q (w 0x140a2a2ca171986 0x1f343e187db0a7e 0x301a281c7d50f92 0x351210fc21f144a) (w 0x155e1578549808a 0x15222adc4910596 0x37bc61745498596 0xb2c2a482af04c6)) (q (w 0x98e1e282bf0592 0xb2c1188295103d 0x98c1af8557057e 0x157a131c55b0596) (w 0xcf411842c98436 0x156c15f82cb04c6 0xd040e481288463 0x1fe402289e684c7))))) (q (q (q (q (w 0x2b8418b89a909ee 0xe3407f43418462 0xc544d182630682 0x2a5c04140ff8462) (w 0x6f429485230107 0x3fc4d188d9036e 0x20c46c40ff8462 0xce429185290376)) (q (w 0xd92041c0ff067a 0x12442458d21077e 0x2bb2131c33d0672 0xcf419c8d3d008a) (w 0x199c6b8817a8683 0x324c28885530e26 0x4d42c785e1118a 0x11446087cd0402))) (q (q (w 0x85419e833910ca 0x98c1a0838f06ca 0x122e07f82310106 0x20c450685310975) (w 0x153c06c84cf01c2 0x18442e98de70fba 0x9144d4860d1a02 0xcf419c8865067e)) (q (w 0x98c1a0838f06ca 0x38607f82310106 0x324c29681e31419 0x38424585a31aaa) (w 0x8fc12289a9008a 0x98c1a0838f06ca 0x3fc11883390106 0x38402288c681c3)))) (q (q (q (w 0x3fc0418263055e 0xbb466240838462 0x176a070c60d1b76 0x184407080ff8006) (w 0x248411340e18c1a 0xcf4039826d18ee 0x4a2118c2950392 0x384c11fcc39077e)) (q (w 0xe941d383a10462 0x31da070c08301c2 0x72419e865102da 0x181c1d0823f052a) (w 0x1dd211fc527074a 0xcfc169805b18e6 0x4a413a829d0536 0x285c27f42639872))) (q (q (w 0x10bc14d82750aca 0x20c070823f137e 0xce418a882509be 0x24c50b896c85a7) (w 0xb4c3ea82a114be 0xc64078842f0536 0x8fc4df82ed1456 0x209426f808301c2)) (q (w 0x98c0ea8339062a 0x8fc19b85650a4e 0x3846bc808301c2 0x6e407f860c81c3) (w 0x3fe1d28d790c22 0x2fd407881790fb1 0x1db421986fb0cce 0x10bc4df829b11d2))))))) (q (q (q (q (q (q (w 0x38419b8ccd0672 0x8fc118426381fe 0x2094662423f9436 0x333419c826309be) (w 0x20c07f823f066e 0x5243ec40ff81c2 0x384041885f01fe 0x22a2070c0e11172)) (q (w 0x1f640a480ff8822 0x22e427281850eda 0x384478808310be 0x4fc27280fe847f) (w 0x23c445c823f0f6a 0x1db4041885f01c2 0x16bc15e40ff8fb2 0x16542ac80d1091e))) (q (q (w 0x12a2131c37f09ca 0x23b42268aef0de2 0x139446b80d11442 0x34615a813f06fe) (w 0x251c374811119e1 0x131445480d11b36 0x1f6430c878f04c6 0x139417e80ff030e)) (q (w 0x8fc3da813f06fe 0x217c07088f11172 0x104469240d18106 0x16e02d8c410292) (w 0xcf4328872f18ed 0x271207fc2950392 0x16c4a1829b0126 0x142437d86671882)))) (q (q (q (w 0x259202dc775098e 0xcfc09481118a4a 0x203467184e500b6 0x1f202dc0ff1866) (w 0x3441d985e1198e 0xa6c6dc407d8672 0x34403e805a8253 0x16e04182af01c2)) (q (w 0x1d6405584a30e01 0x1f040c3824d1472 0x213c19f8933078a 0x2184272828f00f6) (w 0x158203ec0e10106 0x216420e82111af2 0x4fe09e87a109b6 0x1d642518dbd10b1))) (q (q (w 0x1f0409f879d030a 0x1bbc4bf828f109e 0x2184272807d0a12 0x20c15780e100b6) (w 0x6ec0dc85fe80fb 0x11542638496827f 0x1f24210877308b6 0x35e43e9833f0b4e)) (q (w 0x8fe1478c7f1b72 0x142c22d8d790b4d 0x8fc4a188fb0dde 0x1784061872f051e) (w 0x98e1008cb8847f 0x144448082590f12 0x17e4097833f04da 0x10742638db903aa))))) (q (q (q (q (w 0x29043778ad30a12 0x250c32f88fb139a 0x30c397828f01fe 0x4fc049823f0bc2) (w 0xa8607080d10106 0x14443e4819704c5 0x7542fc87d304da 0xa843ed87d518fe)) (q (w 0x20c07f80d1047e 0x4fc049828f01c2 0x23ec37780a0832f 0x27d408a81850306) (w 0x384041819709ca 0x16c03e813f0126 0x129c25d405b855e 0x5d41fd80ed0942))) (q (q (w 0x10041668135035e 0xc00e8d2d02f6 0x1cbc6dc81b90f96 0x9b4121824100e6) (w 0x1bec333885103aa 0x4fc62e80930a12 0x30c3978db9067e 0x384068828f0bc2)) (q (w 0x169c50b407d8106 0x14740ba419788b6 0x16f400683550976 0x31d460480370636) (w 0x30c4fa81850156 0x904121833f0bc2 0xcbc039826d18ee 0x6ec0dc81d513c6)))) (q (q (q (w 0x16c03e84df051e 0x94c04180e101a2 0x22ac23288ea80fb 0x2904668889c8187) (w 0x230445689430cbe 0x24c10082110f9a 0x17e4197826d0a22 0x6ec0d981b903aa)) (q (w 0x20c03e8853051e 0x6be21087fc81a3 0x84411fc89d1182 0x7542d3826d08b6) (w 0x34409f8093051e 0x20c03e88530292 0x1f44568d790f9a 0x34648188ac80fb))) (q (q (w 0x1d428f85610a29 0x804139803317de 0x2614456814906ba 0x3c43e680d10cbe) (w 0x7546628bf5056a 0x8c469e8339198e 0x20c429888500fa 0x164429d89d88067)) (q (w 0x7bc69e40759986 0x4fe03e829d0e12 0x1fe409f80751185 0x12e4083810b0312) (w 0x27cc01985650212 0x1f3407880d10cc6 0x17e2019c08310a6 0x331452f82c30a2a)))))) (q (q (q (q (q (w 0xca03ac33903aa 0x1a6c69e83390252 0xce45fa807d110a 0x1f4442869b1a7a) (w 0x34619c8bf48067 0x342084c4e50945 0x1ac0ba4129820e 0x152c03a80711382)) (q (w 0x42c4ec81b101c2 0xbac09481890972 0x2674694829d0536 0x7544f18db9198a) (w 0x6f40da803301a2 0x3fc07d40758672 0x94c04180e100b6 0xce03a803300fa))) (q (q (w 0x1f3202dcdc91139 0x15ec3084075808a 0x107456989f5074a 0xc36a88c1025e) (w 0x273445685e1118a 0x214c3d488970cbe 0x1f644e80a5118e 0x178420e812f1189)) (q (w 0x22b40a8814915f2 0x1f40c288f30ec6 0xabc4638853113a 0x261415a844280fb) (w 0x1d2c0e7865f062a 0xf141b7889d115a 0xd0442982a7030a 0x1d4461807d1a7a)))) (q (q (q (w 0x20c157804505fa 0x14ec62740d18066 0x22b40e7843d02a2 0x1784462889d1986) (w 0x3444798763118e 0x230c03e83411a7a 0x1d417e804510a6 0x1f60418033055e)) (q (w 0x1860308517153d 0xa8c2bb82b90b4d 0x230403085171a7a 0x231444e88ad0daa) (w 0xbf442988c70bc2 0x20c01982af00ea 0xcc157804500fa 0xcc02282ae80c3))) (q (q (w 0x294092805a808b 0x1f3445688c1113a 0x20c157804510a6 0x16e03083390066) (w 0x232444e89af0f51 0x27d442988ad1182 0x1f60228d4480eb 0x207403e82c31729)) (q (w 0x16c0308033008a 0x1f0c61383d68067 0x6540bd404590ce 0x341406c405b8292) (w 0x37ac3ab4061932e 0x24c0528099055e 0x30e40e4851a80fb 0xc3c1bf88ba8107))))) (q (q (q (q (w 0x26144e6835909b6 0x3466958d2d0cbe 0x169c049845b02fd 0x9142d340e18f4a) (w 0x67c1e98a6c81f7 0x149c2c040ff8336 0x4a610a8c22824b 0xb22031c01700c5)) (q (w 0x1264075413f87c2 0x3e0df800e81d7 0x13e204ac3630129 0x256445641518766) (w 0x4a6094813e8313 0x338a09fc4e506f5 0x5f20cac39b072e 0x65430741bf89e6))) (q (q (w 0x72613a8d88832b 0x1ed445c8a8711c5 0x2d447141ef91e2 0x1ed43b688b909d6) (w 0x32cc00a40b591e2 0x52457b40158446 0x2142111c8ad1a62 0x88c3b142318842)) (q (w 0x98e51780aa8447 0x81c0cc86551181 0x26144cc835b0576 0x21a20ccc17b0cbe) (w 0xa86459889b13e2 0xfe20ccc1490331 0x1f0c3e4875104fa 0x304c15081990fa6)))) (q (q (q (w 0x11641e486168333 0xa40e38a150cee 0x32c48f827f0322 0x2724212817b0622) (w 0x1f02014c8fb1226 0x17b421c40cb8412 0x26144e6835b125e 0x8146958d2d0cbe)) (q (w 0x27d403a80cb13ba 0x64601982af0032 0x81c47183350f11 0xcc00c835b0772) (w 0x18442b284cc838f 0x1aa40e3836f06ea 0x197c47d89851482 0xc1b88d2b1a5a))) (q (q (w 0x20120e3c0330032 0x351c103842109ce 0x1f343e987930f82 0x642104c7c90f96) (w 0xabc00c8209038e 0x1ddc1eb41918066 0x21a44358867038f 0x2bbc0a288b88413)) (q (w 0xd6449783b9056a 0x23ec4c289cd0d52 0x27746958d2d0cbe 0x1cb430041458196) (w 0x1304012837f056e 0x1e9c41b845d098e 0x21fc457889b0f06 0x1e92150c4050fe6))))))))) (q (q (q (q (q (q (q (q (w 0x17a41bf87af038a 0x24bc28585090542 0x6244e689990dde 0x34b4019865f11f6) (w 0x34ac4fa85ab0412 0x514065c0cb0313 0x36d43a8414593ea 0x116c2338565055e)) (q (w 0xdfc61b8a67040a 0x1e4c3e08d470842 0x1f2c3e687d30fb6 0x5164fa81450f92) (w 0x8163e68aa30fb1 0x1084220897f0dde 0x1e4c27387c90fa6 0x298a150c7cb0f9a))) (q (q (w 0x155409a896b0402 0x21bc1b98421054f 0x139c3e480dd1a32 0x25fc3e587cd0f26) (w 0xcc3df42b793f2 0xdbc56a85e30f86 0xa9c3e042bd8c22 0x1f4c150886f0842)) (q (w 0xaf42b282b70ae6 0x241c4bf89f90fb2 0x1f2410286fb0dde 0x1f2c3e6879309ce) (w 0xcc6f287c2840b 0x1f6c27387d912d6 0x1f2c3e68793040a 0x13ba102c0030ee6)))) (q (q (q (w 0x209439c42a19452 0x9bc57e824b1a12 0x72c10e8a29127e 0x105c4878539033a) (w 0x122425984870b82 0x32cc0018a730a2e 0xa8463742a782da 0x24fc57e8cc88543)) (q (w 0x12cc0d8890f043a 0x175455d872f0912 0x105c65981b90bae 0x151c5e642b78a2e) (w 0x324a15ecc81002a 0x4a462b84710b9e 0xaf400a85f90422 0x1dfc1f841298a2e))) (q (q (w 0x32a4039857d1292 0x168c21b83f707f6 0x151c14c89d70396 0xb263d184d88533) (w 0xb4e1bb8db11609 0x24c22d80fb04dd 0x197c37889430a16 0x93407040fb8526)) (q (w 0x83461e826f0732 0x250a070c29310fa 0x1682188c3770bd6 0x15d415c85a71016) (w 0x50414640818102 0xdbc10586790d12 0x28945f8836906a2 0x8b4238801300b2))))) (q (q (q (q (w 0x264c130825f0402 0x29422b86d3120e 0x116c23c80b11322 0x7040f683f30612) (w 0x151c54f8c4f121e 0x1c157801503ba 0xf9c2c682bd0aee 0xfac057854d090e)) (q (w 0x1bec24e414181ba 0x11c07c8e1d10a6 0xb6c60989c301a2 0xcc00c80310316) (w 0x70400382af13ea 0x32f4094817505a2 0x4c5148a25043e 0x10c40d9824b049a))) (q (q (w 0x11dc22784b9083a 0x5044928b110b16 0xfbc1f3800301ba 0x12ac35d849f056a) (w 0xfac05784870b7e 0x1e0c07b88368063 0x2be08684ba808f 0x1cc65e8293155d)) (q (w 0x41c0ea819d08e6 0x1aec1f183ef122a 0x5060038417093e 0x2ac05c81fb068d) (w 0x24120c5c5350e3e 0x87e71685ed13ba 0x27d4116c6191372 0x313409980550302)))) (q (q (q (w 0x4c06d818b0396 0x1c20b814117e2 0x127c15a86cd07ce 0xc424385bf0956) (w 0x1cc408240558d76 0x1bbc4e489910df2 0x5d20c5ce2902b2 0x328c1b781690116)) (q (w 0x2abc4dc8e2d140a 0x38ac0f58df7086e 0xfcc715818b031e 0x2fc441880db0976) (w 0x127c36683ef0006 0x121c2df84ab0b8e 0xae602a86bb0062 0xaf63ed8161125d))) (q (q (w 0x64216dc055031d 0x2fd40c8c2af014a 0x92415e80f10d02 0x1bbc333862912fe) (w 0xc742f985090df6 0x6441024337840a 0x29c648834e8323 0x1e9219cc96517ea)) (q (w 0xabc0c880191946 0x67428f8338867b 0x22aa19cc41703aa 0x186419b8191067a) (w 0x22ec36a8860866f 0xcf645587db11ca 0x2fc7118a071815 0x5d442780bd0116)))))) (q (q (q (q (q (w 0xcfe502836f06ee 0xd063bd833510bd 0x238c02d80a51151 0xddc2f687d91172) (w 0x71409a833e86b7 0x214442c81030682 0xcdc1ad884f0f82 0xabc19e80190006)) (q (w 0xb6c19c85ab05fa 0x127c15a83eb07c6 0x121c2df84ab0b8e 0x245402a86bb0062) (w 0x81c4ad42db8572 0x13943c18851066a 0x195417e8019067a 0x2fd40fb834e866f))) (q (q (w 0x7540ce851f00e6 0xcdc157841712ca 0xae448a82db180a 0x1aec1f185ab00aa) (w 0x156018849f056a 0xae6616829b0155 0x62c2d4852f065d 0xfcc019847d0156)) (q (w 0xf1216dc3ef0572 0x72c11382410696 0xce6019832f04de 0x32e1d980cb0409) (w 0xb6c19c8093030a 0x62a16dc3ef0572 0xbea19cc033087e 0x5141b78559014a)))) (q (q (q (w 0x2441e282051c5a 0xd2c0ed8cbd0546 0xb6c1578339155e 0x171c1f780031c56) (w 0x1aec01885bf0956 0xfcc4188013001a 0xcc5f880db0976 0x1b34243849f00aa)) (q (w 0x178c3af882c828b 0x4942d18e291322 0x1864197826f0a5e 0xae401981870156) (w 0xa8e0c181b3000e 0xa8c557822717b1 0x12ec0a280070572 0x2fc4006801301b6))) (q (q (w 0x1b341f780550066 0x121c24f82b50d76 0xcc4de40558062 0x1aa456a8784828b) (w 0xd644de86990282 0x5240a2886b06ee 0x23244568853118e 0x127c15a80550f9a)) (q (w 0xb2c4de40558d76 0x5a20a0c49f00aa 0x25fc14c8a87026e 0x1a7409f873f020a) (w 0xa8e37c896b1322 0x5a415cc3891371 0xdbc61d856b1862 0xb3c1658e2d0546))))) (q (q (q (q (w 0x105c71489490432 0x16fc2e383e307de 0x1541658031090e 0xa8e0a086bb093e) (w 0x1e443c785ed0ef9 0xcfe5d489b885b7 0xcfc4788a0510ed 0xce219fc1eb05b6)) (q (w 0x2abc19cc43f14f2 0xd7c1b0833f14ca 0xd061658e2b06de 0xd2c54d8c030a95) (w 0xce60038339155e 0x4d405281c513c1 0x84c022836901f2 0xe425d4045826e))) (q (q (w 0x10da01cc3fb0a72 0xcfa109c1db03da 0x38ac7148341008a 0x4dc1028aaf0596) (w 0x62c10985350a8e 0xe44a48bfb07e6 0x1c1578e2b0672 0x15416581410546)) (q (w 0x127c2df85c70062 0xf8c24386cd0d76 0xf5a018c3e707de 0x2d404982db1752) (w 0x3843f48bc906de 0x53a01cc3b50656 0x564377897f05b2 0x27d41028e290072)))) (q (q (q (w 0x267c1538aaf026e 0x12cc29c8bfb0396 0x2ae42ef894908fe 0xb3c3e880310e5e) (w 0x2bec61f40398596 0x92c09a866704de 0x56430881730df6 0x1ce41068e090736)) (q (w 0x7dc4f18500808b 0x11402ac1cb179a 0x151c09c8534808b 0x2d6704857d0e72) (w 0xfdc1f886dd0316 0x1145fd83f3079e 0xb2c3e880310006 0xa845fe40458072))) (q (q (w 0x315436e801507e2 0x5616587d10062 0x16ec1fb83b70975 0x1f44001888707e2) (w 0x20dc158884081c3 0x178c41a87bf107e 0x10842a04141898e 0x22a445c88e301ee)) (q (w 0x5060a088450fb2 0x5ce3c785e30ef1 0x20fc41b8a831081 0x84e26385e3106a) (w 0x1ed4150c39d0ad5 0xabc10988b909ce 0x24941f981730282 0x4343e880e107ca))))))) (q (q (q (q (q (q (w 0xfc2151c2cf0596 0x541518b49016a 0xe43e880310006 0xf3c0564015808a) (w 0xc400a83df07a6 0x5616782cb021a 0xed409b80650319 0x5e39c8007002e)) (q (w 0xf3c3978e091249 0x1ce400b894907be 0x15400a87d10006 0x2f6200ac015000e) (w 0x26f200bcbcd03ee 0x1e1200ac2cb002a 0x21aa01cc7cd0bea 0xc74192827516d6))) (q (q (w 0x188c341830b04be 0x3dc01c86610cc6 0x227441c8785014a 0x15bc14640398f9a) (w 0x190c04e868b184a 0xca40e6886910da 0x178c18e83250642 0x64c31186cf0616)) (q (w 0x24f4330866304ea 0xad40528d751ae6 0xb2c4c880f70456 0x11629c81c1059e) (w 0x1e6c02ac08b0189 0x116c23387a10eae 0x8042388d4f107e 0x1b3c12f826104ea)))) (q (q (q (w 0x197c33189cd0d06 0x39a045c837106a 0x5ec3cd81350732 0x20dc03e808b17c2) (w 0xb2c0018045106a 0xda2022c5390382 0x1f61cc824316f2 0xe6403e8b7902e9)) (q (w 0x1f45f0877080fb 0x116c02a874c80fb 0x1e8422a856f0ee2 0x80423887890842) (w 0x1b3c12f826104ea 0x197c33189cd0d06 0x1e0c3c080a500fa 0x30240058003008a))) (q (q (w 0xbc167803101da 0x1f440e887390072 0xabc1fd85390382 0xb2c00a8417000e) (w 0x56165896b056a 0xbe1cd8ce10c21 0x14e40f883d90bbe 0x17142e084b30a66)) (q (w 0x1f440188003002a 0x1dbc5d18760802b 0x1f0a01cc7590eb6 0x1f2c3e087db1746) (w 0x226c0a4884e808b 0x19c18b40558f92 0x333a033c033132e 0x116c26b407d8292))))) (q (q (q (q (w 0x1844273813d12ee 0x22e101857f02d2 0x27cc4cf8b1b04dd 0x24c05286e5055e) (w 0x13e210804f09aa 0x28c05281430cf5 0x109c03e84dd0aaa 0x27244bf89f9184a)) (q (w 0x2a64585871d078e 0x5a41d586110aca 0x414232804f09ce 0x1be44c884210116) (w 0xf4c4de896b1c52 0xf64115853b08fe 0x14cc29c81f100ce 0x1842027c4b50966))) (q (q (w 0x13c094857b0cb2 0x14e40f883d91926 0x171424484b30a66 0x13e00a87d10006) (w 0x27d404b8c1301a1 0x92c2cd8175018a 0x1bc49f857b049a 0x28945148217083a)) (q (w 0x63a033c0dd025e 0x1be0ba8071018a 0x186407c89f50bd9 0xcf403780750322) (w 0x16ac125824f0b36 0x6400382fd0006 0xa02037c033055e 0x1d40c88205070a)))) (q (q (q (w 0xabc00c800713ea 0xb4c42740758066 0x5ea03ec89b113a 0x148403e80a512c2) (w 0x94419e8275054a 0x5d409a8077031e 0xbf400185ab00de 0xabc00c80070a76)) (q (w 0x1be03a80890066 0x22d446f86d510b5 0x28bc0cc875880eb 0x9f403a85a708b6) (w 0x16ac05289c304fe 0x1e042728ba880ef 0x1dc44d889d1152 0x1dca03bc5ab067a))) (q (q (w 0x1f3429f87d91752 0xdbc123824d00ee 0x640e082fd00de 0xc4076805700ce) (w 0xf4c0ec830d07fe 0xabc3e881cf0e72 0xcc29c81d5000e 0x12cc299848905a2)) (q (w 0x5402782b508fe 0x2d7430540578006 0x14e40e7873900ae 0x1224259841505a2) (w 0x13c00a87d10006 0xc4c49180e080af 0x15fc2c1857b197a 0x2ea2033c1b30fa2)))))) (q (q (q (q (q (w 0x22a43d2878109ce 0x64400c889b113a 0x1be0198007055e 0x904123893f1316) (w 0x19c308836f0756 0x147c18c40678006 0x19c39c84f1039e 0x543e880310bbe)) (q (w 0x19e02b85bf009e 0xabc4de814102e5 0x34b200bc227002e 0x305a03bcd2b14ea) (w 0x226427885b00f6 0x1a7c33289431c51 0x224429408b86ae 0x107410080930116))) (q (q (w 0x3304494893f1922 0x3742a3861106de 0x7f4099801708da 0x249c15a87390a8e) (w 0x22e29c83f30a6a 0xabc6098d2f06e1 0x91c0648a2f04da 0x2044bb836f0482)) (q (w 0x27bc2c18cbd0c22 0xfc415a808b0366 0x1842040c927081e 0x1ce41a38583074a) (w 0xfc4258808103f6 0xc20785350a72 0x4c49387d10062 0x2fc406d80d71062)))) (q (q (q (w 0x16fc027801500ce 0xf6c626408180ae 0x98c51c408b89e2 0x25e39c81db12ee) (w 0x184404b85470271 0x25e5a483f10afa 0x8841f98471002d 0x7c40e58533000e)) (q (w 0x23f469640178366 0xdc405c8b9f0772 0x24c05583730412 0xdbc04583a51472) (w 0x160c49286110962 0x315c07083e513de 0x25c00b873903b6 0x1f4401880030102))) (q (q (w 0x20c4009800d124e 0x19c5f880db01ae 0x56027801500ae 0xe8c04989f50195) (w 0x5455c40179472 0x21ca00ac03100ae 0x23ac45a885b0622 0x122416785c48063)) (q (w 0x15e4ee8076809f 0x2292033c1ed1581 0x227445188ab0852 0x294081887b113e) (w 0x1f9c043818e8103 0x45409a8b0502ea 0x244c33286a902f6 0x230a045c25f0d0a))))) (q (q (q (q (w 0x1c40ae40978062 0x1c7c1078272813b 0x23942108224816b 0x22ac3ed88bb10c2) (w 0x21641888870818b 0x1f9a064c7d31166 0x1fd435387eb0622 0x24c05387f91132)) (q (w 0x2304111885281a3 0x2aa06ec7cd113a 0x22ea070c00d0026 0x5ac28340e7896e) (w 0x11943fe40ed82de 0x1f3411f88ac821b 0x28bc2058478822b 0xf3c2d185a90afa))) (q (q (w 0x1d8c6618af68253 0x4de3e6889d1186 0x264437c84e50721 0x25ac09cce291c5a) (w 0xb2c15789bd0283 0x5320aec369026a 0x38b44c886f909ca 0x14440a6c1051c52)) (q (w 0x108409b41938a2e 0x4de456889d1182 0x30f419582910326 0x338c1ea851702ba) (w 0x542dc81950596 0x5761b481350006 0x64e29f8af71c29 0x10840c98b510a15)))) (q (q (q (w 0x66628b80148327 0x13946688b610a15 0x38b471489910df2 0x7362d389bd08b6) (w 0x7340fec14d1379 0x80410a82450f56 0x338c291851102ba 0x542dc81950596)) (q (w 0x53413c415d8006 0x73600a8511040a 0x83e3e689eb026d 0xd40cf8065029a) (w 0x7340038a3904da 0xdbc16582cf0a22 0x16e40ca8bed06be 0x5741c783990006))) (q (q (w 0x4e201ac01519c6 0x81413c8e290276 0x168c1a98007055e 0xdbc16580350b4e) (w 0x6541268bed06be 0xe3c1cc80030b72 0x145c00a8ce302ba 0x12942ef4035802a)) (q (w 0x122429885c30976 0x91c0ab80d904da 0x83468283650732 0x312c001802f002a) (w 0x1940a082ae80cb 0xd40178c4b026a 0x540cc800319c6 0xe444604065937a)))))))) (q (q (q (q (w 0x18e206cc8ad113a 0x24bc28481ef1bca 0x197c47d89cd0dde 0x27d406c80a502f6) (w 0x3e45d488a88273 0x6406c81390f02 0x18400382af040a 0xcc287856d13ea)) (q (w 0xbc625813500ca 0x6640018ce3006a 0xd2c32d402f802a 0x338c0178033002e) (w 0x164c1b84017802a 0x28e42d18093006b 0xa3c019865b049a 0x2fdc0938a1880c3))) (q (q (w 0x5429183d5121a 0x23ec54e85a880cb 0x194049846b006a 0x14b429881d700c2) (w 0x27d4147802f0066 0x1da030c01519c6 0x24c1008371125a 0x2b9a032c27104da)) (q (w 0x264203bc4af0996 0xbc019806500c2 0x25ac00a8ce3051e 0x5e019801700ee) (w 0x15bc66882010135 0x142c37789c913f2 0x14fc3a8842108ce 0x1863e487cb1a32)))) (q (q (q (w 0x1d343b389750eb1 0x52442c409b8eae 0x26e04d84110946 0x1084653816115ed) (w 0x26c32a84e51c2a 0x60c1a5867e81b3 0x546718033002e 0xcc00a8517137a)) (q (w 0x197c5208cd0802f 0x214c460874b040e 0x264209cc8ad113a 0x4ee103803319a2) (w 0x20d43c080f70849 0x101422641418f92 0x15a428584a90296 0x1f6c29f886f0c6e))) (q (q (w 0x25c40a08dc90f9e 0x1c4c38886670dce 0x4ee09c80330276 0x40c1b8818501b1) (w 0x40e01987c1109e 0x29404d81850311 0x4ec3e988a30caa 0xcc1d985ab0206)) (w 0xcc2888e290272 0x1c15785170137 0xbc00a80170207 0x2f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1990877),(3,1425561),(4,1982578),(7,8412526041763293757582),(8,36271648728984866989113378),(10,16309305524),(11,9298253493974018179240),(12,105565397712943),(14,58639654561377445085495434),(18,2535548817783202240660741470543901),(19,15975754166773079351356),(20,37727687421562956659739621514123383086524393439242),(21,8782530966338704686193726175043598),(23,133603213607080),(24,5111768931521947205981473100521486),(25,1581239),(26,594281947880438524077643390990),(28,623979815102010527847522107408),(29,12282306713),(30,55314813283370765346365466),(31,1072082975572320985181528924174),(34,76169411023168804848271390),(35,819738701105192983),(36,517249969260297448407461202620828797698114),(39,133605830910099),(42,12482887707),(43,76168082312639049577521166),(45,282282671080314557490545287182),(46,1094499516503900218),(47,196020423738525718232121682459517912334364),(48,76171292546054166680444958),(49,96768768565387),(50,5111746632280372524456199840825375),(51,100617193595030),(52,846779546229506194),(55,73450877455585366116630588),(57,96768768655499),(58,4868357717034043433891648099442719),(59,9298253507168157712537),(61,837753100084912186),(62,73449106293376981053866015),(63,76473450479738993033724076),(64,623994323982922468063684321295),(65,579424854020289055635369484460),(68,72542412050273645076365326),(69,12655985838304142076687051451062854430681550942106427395923982),(72,66498041350774506225090708),(74,58639802157850232190361751),(75,623995230898675196042659749902),(77,623995230677471896998360842287),(78,102264984453263),(80,1585405617501241441),(86,7822365353139049267350),(87,65289742783513725425041542),(90,8633913992245639692430),(92,65288783350142316842197135),(97,1135039055814991953),(98,9298212957725322264590),(99,1900739),(100,601709588337529731969444487182),(101,5111768929708595370071869704863758),(102,96768432914478),(103,1855545173246148655),(104,5111768917014615960156137508167814),(105,127242468005662085500534803),(108,41875428411640810834761824032021667871),(110,1053944577050542160),(112,9866182799),(113,8929174493463661822102),(114,8458230325794783856397525666996250),(115,1135035757279961163),(117,76473450479740094021795985),(118,73449401720558669792452742),(124,1134992873239355453),(125,8438079135114918068143835308318751),(126,68610488280743178509344810),(127,73449143448125039587704966),(129,9298253512666588332206),(130,16107618416),(132,37782879903088132489469969),(134,34155733428288628411547662),(136,125909249482927),(138,1053895094731751438),(142,124258102993071),(143,1085495065290580110),(146,130304208887976),(148,76473450466229295408275632),(151,133606435012781),(155,1080992563093831706),(156,1053944573963534383),(159,37783101309056312618377276),(160,10552375379758313750575),(162,1581152),(166,9298240005715257999457),(167,104581381609606656260014171),(168,34156139369260887371612207),(172,1585399020431089756),(173,1400688207951519800),(176,1135009369000501275),(177,1508736113819459598),(178,6862837363796154212368),(179,49481177620495),(180,12215091228),(182,16376553667),(184,62871116281940435107168392),(185,12215058456),(191,3579078221848289452046),(197,72544183072842948127981638),(200,601709588116155319227438530639),(201,623965305077377916170295435290),(203,1062946278747152465),(204,16309379252),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,32342123342444148541308942),(216,873797843311214726),(223,34155733428288628411514894),(225,12482723895),(226,32342160285471891861487630),(227,4746559263381262508421056626417678),(228,96218407903247),(237,819750800968704134),(239,1441251946517766192),(240,1414190210337841178),(241,124806851911818),(243,37782289539703984942719001),(244,12765628834750780792858),(245,105565331324985),(254,1135039063197663330),(257,1139543211641249949),(258,133601133002782),(260,8633941003390727479310),(261,10994736881380184383498),(263,1080992563899531360),(265,72544183072825905697570841),(271,623978001565761209704892825665),(272,837765199746654346),(275,1053944578930204810),(276,1053944579064422538),(278,623979815102181697070096416818),(280,837728359865212986),(281,8633913992245169700879),(283,25942769225122153660684405521167855167062856146970),(286,9664618512),(292,1288131758478581782),(299,1134960438653182030),(300,1134990677303369817),(301,11142342363015744405542),(309,1080966727188471920),(316,58035154658990141859135519),(317,1982542),(320,76169189527144577037123615),(332,73451135926199920518095017),(336,76473524082046261934661766),(339,134156727967919),(343,1425454),(345,594269253753459172555980325003),(347,1103515515140612271),(348,864791192402370589),(349,9298212957725321977899),(350,12766281934768450797660),(352,101167352160403),(356,3394610782210705539086),(360,837769598330101906),(361,601676641603635984366515388447),(362,12483739706),(367,1032515439619671655611617468447),(368,14020966716625669070901),(370,594281947732481729786116956174),(381,83569393999950),(384,1288072926217814033),(385,15975173132048042156074),(388,132505111232681),(391,12765984654305782218780),(392,601676641603635984366515249166),(401,32342344752912628957028366),(403,61146921975057198405520127935715278882),(407,8412584591307429953678),(409,133604757184693),(411,2810212431215541394391560405596539369772433455),(413,133602945179801),(414,76170960549685842139332655),(415,623979814954472614501366333500),(417,8892199941622327533721),(420,105565532897432),(422,4169319980766740209695),(426,12483518599),(437,96768768483463),(440,8633913981792560603150),(441,1080992565912895518),(444,45942760214570557673545742),(448,71949394461949440630149031861214904351),(451,123314123386405014953541657),(472,12214992912),(480,16107069552),(486,23757406307),(492,1026919682631073959),(494,14794739153262386675778),(506,179225227747334),(510,1292601816894627896),(513,34155069282441685553725471),(516,1139543212648267957),(518,34154552728566676536369166),(521,132505715417264),(523,15168036999),(524,1876023),(530,1288131751163715606),(533,37782289463144991978414094),(534,1585329197751664719),(536,13691871370),(538,102265051127866),(539,1135039612953428137),(540,1053944579064004651),(541,307042076882487431396084695084),(546,6862837375893399617562),(547,6161505287583339765802),(549,68915745429563624255717533),(553,12322906976431257542726),(565,1288131758478581774),(567,10201489432),(568,133606434750602),(570,102815746965565),(573,16107839632),(574,14295900304),(576,57491443542417847953778846112267059206),(578,309519165923766794971609792538),(585,58639839069355527435075730),(586,34156139337725794375401519),(589,37782510941179011878084630),(593,32342344757422828875407377),(596,1585320401255915597),(607,133606502391883),(609,581890458266291085233160863878),(612,940906974040006873023993561147),(630,2398324453952106733582),(634,626454483561325360477209296944),(637,1012654900665982928595003195398),(638,8929061901823307538601),(641,9298240005715928670238),(649,596756014607177867081553363110),(650,16242262243),(652,596756014607177867081553330315),(655,15167963287),(670,277331515939597768003812868140),(671,16912195614),(673,1621361843598065704),(674,16107307089),(684,4612208489316651565116),(693,73449401725068867697614982),(695,12322861933837510909966),(706,1135039063399416012),(707,5132043911673487076763208512790680),(708,827016490425324027076103684110),(711,1135039063197065312),(718,8965991421517195829405),(744,13724936103172250435636),(748,124826203070194478018682959),(749,1103514965451964596),(756,1032515439619671655611281924127),(757,710651029405472784137509625887),(758,4612231007314788229180),(763,86447051359340069158248495),(777,14351864145614343323654),(778,1860046026913366058),(783,15089733908562725388294),(785,3449143),(788,3547451),(791,279803768724178321057532600345),(792,101167352119471),(794,101167352119342),(795,1585335794821455960),(796,85772108242972),(797,3350797),(798,3481873),(800,3547409),(802,37783101309046965024546833),(803,942110),(804,3350805),(806,3449113),(810,1135035756072149085),(811,3416349),(813,869298094524981421),(814,3023135),(819,3547423),(821,14499591248083033849922),(823,3187043),(824,3187015),(825,9003105606937009922230),(828,3186987),(830,3350827),(833,3481903),(838,3350833),(841,1080992561818869790),(842,157786428899408),(846,14020088509750865256508),(848,8375646064964713889943),(850,3350845),(857,4169432579004432842800),(860,27808651527886044909617183),(862,14942313105852063088706),(864,15052993570294320398402),(868,15369420974),(869,34156139261164601313984526),(871,3481935),(872,3514703),(874,282282671080404632232341659679),(880,2842945),(881,32342160285471893740576790),(883,3514715),(886,80273610948728),(889,68915671633582329186009230),(892,15704965226),(903,264948790484262715057731133471),(906,127556637876393),(907,133603012305043),(911,8633913992245169733770),(916,3416435),(919,16913424579),(920,100949475383920686996774982),(921,1950108670390165526),(924,1026919683100868776),(925,131947905630289),(926,8633923006042299809964),(930,29319845736440269612998687),(931,109412398870107956041179215),(938,1139544311555596466),(955,864776896872423488),(959,139104530112690),(963,1080992565644460091),(971,10551893424771076136977),(976,104576031436796394391986205),(981,1026919682966642856),(1007,3579082725447916797974),(1009,819735405792378934),(1015,4612231007314788229179),(1016,12765561280206010277919),(1021,131947905556510),(1024,2914918868503522131982),(1030,1135006073687965820),(1033,1099011914909311157),(1038,134702322532448),(1042,139102986346675),(1084,4464621025927287545903),(1091,9335151511563212128460),(1133,1491059),(1149,3383583),(1150,2629919),(1151,1139543212648169673),(1153,1288079525166702614),(1155,3547457),(1157,157784281120816),(1158,68915892971990466314748043),(1160,1026940025743884441),(1164,3579064711049407315982),(1165,480377561656164984347566645382),(1171,133603750527158),(1173,1058448728514674830),(1174,1135007172124975163),(1178,1094477526137757862),(1179,309519165923712734181814820878),(1181,1080949679992873053),(1185,1288079525166702606),(1189,129207850967130),(1190,58034047714703893999345694),(1191,70124154677265752803598426),(1193,1288059732078305294),(1202,127558516924591),(1203,2398346971950243561486),(1205,1490974),(1207,430837592005184455370978279455),(1210,264946977058585753524415750169),(1213,4612172457769041354808),(1215,3383643),(1220,3121499),(1221,100617126535338),(1223,123617277192009961460531234),(1224,1491022),(1225,3547439),(1227,100617260753046),(1228,3416445),(1229,36269877760486248263516184),(1232,14315123807345938333762),(1234,16980418748),(1235,16309330098),(1236,103366643826827),(1241,133605830926517),(1243,16241918016),(1244,12886392896),(1246,1491040),(1247,1085473625686343855),(1250,100617126535310),(1252,3383631),(1254,3416411),(1255,133606435078322),(1256,2744607),(1257,2951834874649078087694),(1258,1139543210634641553),(1259,132504440135849),(1260,127556637876399),(1261,100617059385486),(1262,1134992872366907451),(1265,1597606),(1273,3481969),(1274,16912711773),(1276,3383659),(1280,2974017),(1283,1135037413930401964),(1286,1094477526070509718),(1291,131951059804241),(1303,8892357580805304238225),(1305,3481963),(1306,32342381569829139229523994),(1307,139104060407989),(1308,103915594293390),(1309,1139544860908855477),(1312,3416427),(1314,788222854663643278),(1319,1139544860908855483),(1322,105565532823704),(1329,1094477526070542490),(1337,134156727967954),(1339,1441220604597829661),(1346,32342381650910976496230442),(1347,104576695564619044209549341),(1348,72846340898429289400500397),(1350,3579064710499651502097),(1351,1288061931101593622),(1355,1099011914909311159),(1356,13577312604388730871887),(1359,132506319249577),(1365,1139544862318362829),(1370,1585329197751697487),(1372,1135040711928479954),(1379,3579082731499056414794),(1381,8929061901822569136274),(1384,157240296464398),(1386,1441218405574606873),(1387,1139544860908757149),(1388,3579082724901046706193),(1389,1288072926217846801),(1391,11806425149669825175577),(1395,9298253504421391925426),(1401,134702725242923),(1409,1441220604597854264),(1410,1441220604597854256),(1415,1139544860908806301),(1417,7158129430352400441490),(1425,131957033476264),(1434,9335079443521531822237),(1436,102816619479187),(1437,1139540462862213293),(1439,842273747780214938),(1444,16175087817),(1445,1558361479949549659),(1449,132506990280785),(1459,1058456975657246874),(1462,8670987639222433071242),(1463,1085496716772614289),(1467,123616834470152191827386402),(1472,1099011913835520147),(1473,1630397080533745738),(1486,124256626532487),(1490,133606435012778),(1498,1441187618846318617),(1499,122105197422654854925770786),(1500,102816485294234),(1506,1058449279075868826),(1507,8892380107049778143374),(1511,1094478076094881962),(1513,3579064711052628934670),(1514,1094478076094660755),(1515,139102986313901),(1516,96768768688297),(1520,1288079523287638030),(1530,101167352111254),(1533,1017922379652120710),(1538,138546518958173),(1545,9664061455),(1546,13577312602188029493265),(1547,4169401058206027431950),(1555,105557411618831),(1569,6862977020473640075402),(1570,864790096045736000),(1572,9298244509318241452204),(1581,702645111263797276),(1582,83569394008153),(1587,12322906976431257542670),(1588,100617260753031),(1589,1099011912359174291),(1594,96768768532615),(1597,13355929156955920621615),(1603,130303873360038),(1607,1139516821147680944),(1612,8375632554165831827623),(1614,76473598022154291630325941),(1616,73146875099735434166681735),(1617,4612208486566060294173),(1626,16175112368),(1627,101167351849095),(1632,8707921672960638042284),(1634,101167352135855),(1638,98967590600824),(1640,13355924648408021327914),(1649,124806650757288),(1650,8412557571359201657000),(1655,1012654900665982928595003260938),(1659,68915671624569631903293594),(1665,15570616455),(1671,8412557571909225906326),(1676,16308322334),(1678,1932087675817869326),(1680,1026919682631098536),(1696,1982646),(1697,942176),(1703,100953939833753197487767566),(1716,1441187618913443865),(1717,873792346222944394),(1720,52779712503823),(1724,130304410247341),(1727,6863017558368784269427),(1732,96768768655375),(1733,70729023428980979902259366),(1740,2398346975798534291481),(1742,96768768688143),(1743,11584825526706189361181),(1748,950361788171845811),(1757,139104060121269),(1759,1085496715094909101),(1762,132504641470609),(1769,12323469967616364896270),(1770,68915671624575129729958038),(1781,842269349196734606),(1782,824254950418817166),(1783,1876083),(1791,136128068075627420567365118791552516448262),(1793,15369650290),(1800,1139536614034866332),(1802,1134986277444886544),(1810,9664126992),(1812,1491034),(1813,138550679707741),(1814,16912924796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1966326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c07081870195 0x4c41a540cb93ea 0xcbc32d85310976 0x148c28b80cb1472) (w 0x36c00a85bd19c6 0x5c019802f05a2 0x32e01780150206 0x10c415785610135)) (q (w 0x90c127808f04de 0x24407081830786 0x32c1d1818502ea 0xb4400980df01ae) (w 0x546718003002e 0x12ea00bc033005e 0xd2c09883f7024e 0x16dc2e983c507e2))) (q (q (w 0x184430785830496 0xc0198017074a 0x54671852307aa 0xdcc01a8990802f) (w 0x24c29685a3011f 0x9041268a3904da 0x5d404740918756 0x29c23d841b0246)) (q (w 0x24c080819f1626 0x14b429881d70976 0x174c48883f104de 0x4941278c870b6e) (w 0x1844307857f0b06 0x1c29183d50122 0xc00a8ce3005e 0x54671800317ae)))) (q (q (q (w 0x22ac03e8866811f 0x1914118407d8f92 0x25c06485670d96 0x1f450b80390132) (w 0x214c0a481368073 0x5240c94091915a 0x26e424886910e2 0x22ec0b0819311c9)) (q (w 0x285c04d80390197 0x11201cc07d0122 0xa4401c87cd0ff6 0x1f3201cc2750526) (w 0xb7c433404580c2 0x5940c94061909e 0xb7c42c40d78946 0x1bc4030809b01ae))) (q (q (w 0x26e71484e50a16 0x65c04d80cb1155 0x3745a980908137 0x2dda048c0450136) (w 0x1b045828b03063e 0x121438984e9120e 0x230c2a8846308be 0x22f422d85a70b1e)) (q (w 0x230421087f71106 0x28d204dc8c906ee 0x454049826f0402 0x10841bb81490136) (w 0x20e442988c110d6 0x26e456889d1192 0x2a1c2108181061d 0x216416f88708197))))) (q (q (q (q (w 0x1bc44bf80610196 0x38a4272850b0dde 0x142c377897f057a 0x1b8c18380248197) (w 0x233c3ff88df0f62 0x119442d88411116 0x2a3c1828b02804b 0x1843d286ab0cbe)) (q (w 0x9441a884f10ce 0x116c2d3873b0186 0xe4048809b0196 0x2440c0896b13ea) (w 0x22aa012c0390a22 0x197c44d889d00c2 0x2a241b9846b006a 0x122408084bb0996))) (q (q (w 0x14b41ea80d10302 0x9464381d70a62 0xd604980070072 0x27344cc86030579) (w 0x11ac1b889dd0cbe 0x1542048c9f50412 0x38a44c886f90842 0x42418887588187)) (q (w 0x38a44c889b90df2 0x12ec23f80c5137a 0x2440ba81210256 0xd402280e11626) (w 0x321c13785310126 0x942b28125049e 0xe428883d50006 0xbc00b8007011e)))) (q (q (q (w 0x7f2012c01519c6 0x934136852d0b46 0x23c01c80250482 0xbc00a8ce30a22) (w 0x1f52012c007002e 0x145c0124035812e 0x5c0c74025802a 0x354056408f804a)) (q (w 0x37c57340ad8912 0xf941f580ad02ea 0x24405d85a90b0a 0x9342b280250006) (w 0x321c298852d049e 0x49413780d10912 0x145c1b5802f002e 0x23c00a8ce30522))) (q (q (w 0x1dcc192897a8123 0x1f6c29f87c10f86 0x13b43c240ad8f7e 0x32e41c886b018b) (w 0xbc2b280910159 0x2f1a048c025002e 0xa442d185a70176 0x1f6c34980ac8177)) (q (w 0x584073810c815b 0xc941fe40d19156 0x11c3c1886902fa 0x18206ac83710a2) (w 0x1bbc37889f90e8e 0x213c188886680c3 0x3542728061156a 0x2b404d80d10192)))))) (q (q (q (q (q (w 0x144404880bb006a 0x145c0128017005e 0x540478ce30522 0x1e041bb8d98806b) (w 0x20d402a884f10ce 0x22cc4a7861480ab 0x3dc1dc849b0d52 0x1e0a048c377064a)) (q (w 0x20fa05dc789027e 0x2ec0488837027e 0x2ad2048c46506ee 0x214442c84e500c2) (w 0x1df407b849a80c3 0x184048882f10d2 0x1c4a048c05508ca 0x1e4466880f70e66))) (q (q (w 0x22ec423886111ca 0x139437140bb9156 0x1e2c45a88df01ee 0x154048885b1082) (w 0x47c056809b0176 0x9bc2968201048a 0x144401a809304e2 0x145c0178025002e)) (q (w 0x540478ce30522 0x144428b8138806b 0x24615d80ba811f 0x1394210870f05a9) (w 0x15405280d50192 0x23c28885170122 0x5401a82af12d6 0xd600b8025005e)))) (q (q (q (w 0x1be42f1843919a1 0x254c32f8a411c52 0x1e3a02ac2af014a 0x15602a808f8bc6) (w 0x20dc416805b107d 0x24615780a500aa 0x16ac28b809b92d6 0x30a056c9910a22)) (q (w 0x197c3088a410aca 0x3dc6cc890306de 0x38a442f88450292 0x305c0928d9c8177) (w 0x80c1d581050c22 0x139c3ab81690522 0x20b40a48745151a 0x108405d84c70bc6))) (q (q (w 0x5cc71486f91372 0x2b44c885110a2e 0xd400a8ce312d6 0xc0178017004a) (w 0x35e459d4025937a 0x4e415780358c62 0x2b652a85110a2e 0x237c23288790031)) (q (w 0xabc0c886d50406 0x295417e85ab006a 0x1e92068c003015a 0x33a06bc06f06ea) (w 0x159463d89f9066a 0x80c1d588a50c22 0x228c43382af01ae 0x144428b80d1006a))))) (q (q (q (q (w 0x25ba067c00314aa 0x145c17e88e3006a 0x29542d580cf1152 0x80c04440cf8006) (w 0xabc0c88421014a 0x213c28b803510b2 0xc0568a55019e 0x80c20180748113)) (q (w 0x22cc1578191040e 0x22e419a894b006a 0x22444d885110d2 0xc52a82fd0b56) (w 0x1f5443c82ae8113 0x1f6410180350ff6 0x295404487c3040a 0x334201ac003015a))) (q (q (w 0x1f2c3e08d19040e 0x145c06840898f92 0x1e043c1877b0f1e 0xaa01ac0350ee6) (w 0x29407a817b1bfe 0x1f02056c667084a 0x1f343ed853f129a 0x1b5407d82ae819f)) (q (w 0x22e445488e30bd2 0xaba068c3770b56 0x9d40498081138a 0x1d2206bc2d30622) (w 0x35c26488b5004e 0x9e17e837701a2 0x75401c8d890389 0x219c43882af0292)))) (q (q (q (w 0x3014013801910d2 0x23c428b83d510be 0x34601c8630804f 0x1f4232893700c1) (w 0x204064809704fe 0xc5c47d8ad080c3 0xcdc56a82b50d52 0xddc02d85ed0f06)) (q (w 0x16e17e833d0032 0x17b437d83830159 0x1dec03d84e50c6e 0x213c3f2884b10aa) (w 0x59c02d408190a2 0xddc2f6865509ca 0xabc00c833d0102 0x16ac0138a5501a2))) (q (q (w 0x9e067851705fa 0xf40ea80390d41 0x4e40a48377055e 0x22b4464885310d6) (w 0xd428b80cf004e 0x15c1b840278a22 0x11409681750412 0x9041fd80a90976)) (q (w 0x9b40ce82010486 0x274305803900e6 0x16e42de82cd0126 0x7544cb8bf5016a) (w 0xf5400185171af2 0x9c08380070a22 0x338c0178017004a 0x31441c4017802a))))))) (q (q (q (q (q (q (w 0x21ac461827f004b 0x35c43e640278f9a 0x140c030833c805f 0x304a01ac1390b56) (w 0x224014809302e2 0xeb41dc86a913f2 0x182c307844906de 0xeb2014c035110e)) (q (w 0x4a430784ad02de 0x6b402c8029086e 0x14dc1f984b107f6 0xc740fd81f90032) (w 0x16f41668083055e 0xc6c50683190b72 0x14441ea800300ce 0xbf40ee81b30a46))) (q (q (w 0x5c00a8199039e 0x1f5403a88a48053 0x1e0419a88a88073 0xdbc01c849502a2) (w 0xd4305860f0aca 0xabc2dc81390032 0x7ec0398315126a 0x14dc29d854703ee)) (q (w 0x73c01484b903c6 0xc2d582fd0076 0x540cc80170a22 0x20fc36a882c8053) (w 0xe641a87bf106e 0x94c01485ab0121 0x11600a85110332 0x81c13f83030e25)))) (q (q (q (w 0x34643ea87c10112 0xa401c8511008a 0x1162d58199002a 0x1e040a088fd15bd) (w 0xa401c8045114a 0x6fa022c5ab0332 0x21cc3be80f70842 0x219c4388c2700af)) (q (w 0xe402287c310d2 0x66428885ab0272 0x532022c029002a 0x23c4de85e30176) (w 0x24c522875680b3 0x10840a48c17151a 0x1de4420882d098e 0x211441c8837107e))) (q (q (w 0x25ac0e589b900b2 0xc02282af1322 0x540cc80170a22 0xa5c1d840458052) (w 0x166049809904e2 0x41437c8465035d 0xb547148149137a 0x72c4b5899100b2)) (q (w 0x66400b8045000e 0x71c43440458052 0x38a202cc7c310d6 0x1864c889bd05ca) (w 0x122429584bb097a 0xdac028819b03fe 0x1cc5ec8d6b0052 0x72c138809307aa))))) (q (q (q (q (w 0x14600a8199002e 0x5ac2de816f06cd 0x18425e84bb0266 0x2ac1fd804d031a) (w 0x9c46b5809300a2 0x114014807317b2 0xf5400b81990396 0x3b40c64051802a)) (q (w 0x340c25c84b10266 0x7dc0fa82970a6e 0x72c02283d500a2 0x114a028c015002e) (w 0x264437c8e291392 0x62c3bb81df0d52 0xfcc0fe82a1041e 0x9d40fb85371a06))) (q (q (w 0x72c02280290a22 0x541ea80170332 0x9e203ac54500a2 0x1a431c836f06f2) (w 0x2c3c0fe4083840a 0x16f42db80610106 0x3841fd8c750976 0x1cc13880930156)) (q (w 0x1444001854500ea 0x6640e580450052 0x20e0288015002e 0x14441ea82a103f9) (w 0x5a41918e288113 0x25e4c8808f8df2 0x22410280ad937a 0xa5c1b582710126)))) (q (q (q (w 0x5c0cc81cb008a 0x1460148051002a 0x9c425e809300c1 0xa402880750106) (w 0x1460cc80170396 0x2ac0c080ad12d5 0x1bcc0398d030126 0x1440f981fb0692)) (q (w 0x72c02280290a46 0x14600a8199002e 0x115c369890703bd 0x1622030c27f08ca) (w 0x1d645a85f713a2 0x1f0c41781630ef9 0x1d4232806108ae 0x21a402b887080c3))) (q (q (w 0x1b4a02bc7c3105e 0x1f8441d8d4f0056 0xae13f834d106e 0x140c192839d09e9) (w 0x1d63df82050ee6 0x15c232827f0056 0xad439e402b804e 0x35a412a836f0616)) (q (w 0x290431186a919a2 0xc9432f866111f6 0x21042fb80f709da 0x1f5445a88df0f16) (w 0x1841e380570056 0x66400b81b30a22 0xabc0138045002a 0x9e0148051000e)))))) (q (q (q (q (q (w 0x219c452840d0f01 0xa401387c9106a 0x9e02882af000e 0x2644052846500e9) (w 0xae0178c2704fe 0xac3ea80a51149 0x14400382af004e 0x9e0148199008a)) (q (w 0x16a458785d3145d 0x2941558205086e 0x1c2a380031826 0x148c0138299055e) (w 0x5c0cc801507aa 0x1162dc873c8057 0x17a028c39d161e 0x14421b853f0556))) (q (q (w 0x1f3468c820502be 0xc3e287b90f96 0x9c14c80070366 0x66400a83d50a46) (w 0x26e202fc351002e 0x18637d8907077a 0x7ac03080a10195 0x18621b82750556)) (q (w 0x14413a80970049 0x6cc014800700c2 0x148c01382990006 0x5c0cc801507aa) (w 0x16f416780ae804b 0x25c1b7827880eb 0x104c0e880750e7a 0x15f409483f10a6e)))) (q (q (q (w 0x942d485a308fa 0x1c03080510a8e 0x148c01382990052 0x5c0d9819907aa) (w 0x9e2012c003002a 0x174c307836f011e 0xaac6e289d507e2 0x1840288059004a)) (q (w 0x6cc001802b00be 0x9c14c80070052 0x66400a83d50a46 0x1544b54025802e) (w 0x1c01280390a22 0x148c0138299055e 0x54014801707aa 0xa44c885ab0332))) (q (q (w 0x293c1c98044804b 0xcc0488990804f 0xa64003802712d6 0x144400185ab086e) (w 0xaa401981b30a46 0x9400a83d5002e 0x3ba014c0150a2e 0x13409984bb090e)) (q (w 0x2ac070807707f6 0x1cc1388d6b06be 0xf541d78c9917b2 0x540c181870366) (w 0x1c14a8345078a 0x362a015c017004a 0x145c022c1b31932 0xa541a2802b191e))))) (q (q (q (q (w 0x9400a8017000e 0x1b3c23284568057 0x84c331893b1152 0x26f40bd818b02e6) (w 0x14dc2b583f3040a 0x161c09a80931a06 0x2f641b383c504e2 0x9c2dc82951932)) (q (w 0xf540018a4f0726 0x9401980170366 0x540cc802b0052 0x11614a8044804f) (w 0xcc2d5809b1321 0x14440cc8027008a 0xac0128017002a 0x4142b386f8802f))) (q (q (w 0x25fc4fc814f0186 0x27d40ac8e290dde 0x38b42ec8e28804f 0x264437781050df2) (w 0x51401381850142 0xcc01580290a22 0x145c00b8015004a 0x12d42e14015802a)) (q (w 0xb0c662899705e6 0xbbc39e4017802a 0x145c25a8853062e 0xbc2e085c30856) (w 0xcd400b82af103a 0xb0c19d886b0f0a 0x6e446489bd0066 0x231c45687cd002a)))) (q (q (q (w 0x12d418b89bc804b 0x209430785c305de 0x5400180250baa 0xc51d8e2c804b) (w 0x17547164027802a 0x11aa013c015004e 0x264c333825d15e6 0x27d405281590df6)) (q (w 0xa6c0c282ad055e 0xbcc17b83c504ea 0x159425f883e8053 0x1d5c2fe84a315b2) (w 0x38a42f1899909ca 0x17ec01480a10de2 0x20fa015c9910b8e 0x178c0b482b70f42))) (q (q (w 0x1bbc4bf89911c52 0x26fc4fa85450a16 0xac0038183030e 0xbdc01385fb004a) (w 0xae4b5801505e6 0x1db42a2809902fd 0x60c0c389bf0f6a 0x1e5a017c8a9000e)) (q (w 0x2843b686fb0cce 0xbc3c78029008b 0x1f6445c88451152 0x5417982f70056) (w 0xa601385fb004a 0xae3c780451151 0xab4157862f11d1 0x79a017c7d90536)))))))) (q (q (q (q (q (q (q (w 0xb9c3da85c308fe 0x217a022c3c5030a 0xe341cf82490bd6 0xac017804506de) (w 0x22a4602878f01ee 0x17ec3ec88b9108a 0x20b2017c5e30057 0x1161b7838d0bd2)) (q (w 0x17ec2f481851259 0xd9c5a585c2809b 0x114026882d058a 0x18dc37786f112fe) (w 0x20dc3bc84e5098e 0x20b2017c02b005e 0x20fc4a185171026 0x178c3ab81090132))) (q (q (w 0x1e0c3cb8760808b 0x1bec3338045106e 0xac2fd802f0142 0x9c014896b1322) (w 0x1a2015c015004a 0xbe162838d18d6 0x16a44d9852d00c9 0x116c0828343053a)) (q (w 0x25fc377850b156a 0x5a415386f9150e 0x944c88e2912d6 0xbc01385fb13ea) (w 0xa401580070306 0x145c0fe4027802a 0xbd409940298a22 0x12d4244806905de)))) (q (q (q (w 0x5416285c3095e 0x12bc25a81328057 0x1163078028805f 0x5400183330b7e) (w 0x183c01485c0809b 0x13401782f505d6 0x19ca026c0150006 0xac02682ef008a)) (q (w 0x2ae2015c0150006 0xbe42ea802f0052 0x30401585d705e6 0x6340038015053e) (w 0xe242ac402b804e 0x11671689b902d2 0x30a026c0270319 0x14628586ef13f2))) (q (q (w 0x1ae44278a8510b1 0x10d2028c0510e76 0x2aac1b980510f0e 0xfc40d88201043a) (w 0x2e4029804b04de 0x12bc25a8489005e 0xbbc17a851108fe 0x170c2b2836f072e)) (q (w 0x28dc30787550efe 0x540de8003104a 0x1340158007004a 0x3124014402f82da) (w 0xdac0d880730a5a 0xa9c00340298372 0x542448b808097 0x54025802880a3))))) (q (q (q (q (w 0x5b4026802b000e 0x8b2014c051005e 0xa42e082b5058a 0x27d40138025002a) (w 0xbfc6514029805e 0x87c42287b50502 0xbe4dc896b1c5a 0x12ec05c853104e1)) (q (w 0x1a4244804f0202 0xbb4026802b005e 0x12f417b82f905e6 0x171c00389f5008a) (w 0x9c00a80290baa 0xae462d4029804a 0xae19f804504b2 0xabc23f80a50591))) (q (q (w 0x5a41538a73027a 0x38a401585c71322 0xa41028027004a 0x1b84543402b93ea) (w 0x26e40b486f914ee 0xac71489911c5a 0xa401381eb040a 0xee450080c28057)) (q (w 0x7ac28889b90a2e 0x183c3aa856506de 0xac2ea8825146e 0xa401380150006) (w 0xae2ea8ad68053 0x29cc017c4b30a71 0xbc2df40458a2e 0xbc2888054805f)))) (q (q (q (w 0xbb42d580450072 0x541628253000e 0x15c1a68030805f 0x2fc01c8a070b4e) (w 0x11c40c780bd011a 0x2c1aa822102ea 0x294003802f03b6 0x6e40da85ab04a6)) (q (w 0xa40158027004a 0xba417582c50006 0xc4442f402f802a 0xc62f18e2d1372) (w 0x20b201cc0d51175 0xc471689b90622 0xb4c41640318072 0xb4c0e14039905e))) (q (q (w 0x21244ba8870808b 0x139401c80450efa 0x5d403182751c5a 0xac01280d9010e) (w 0xbac16280030052 0xbc157801505d2 0x56c1854045804e 0x11c45d8851064a)) (q (w 0x11e41b88690f06 0x1140d881d70e3d 0x940188093008e 0xad400180290056) (w 0xa9c0b682c7058a 0xbb4013802f055e 0x4247124047802a 0xe671680c90072)))))) (q (q (q (q (q (w 0x9b4049804b84ea 0x6c40eb81810e3e 0xb1c16281b9044e 0x5d2026c2ed02da) (w 0x9ba028c06b013a 0x5d40c0806d0096 0x9d40c080388097 0xe6028804b00c6)) (q (w 0x1db43b78e150fdd 0x2640c0875b0eb2 0xbac162804d0072 0x38a401cc2c705d2) (w 0xac01282a7008e 0x5417680030052 0x11e013802f055e 0x9401880450465))) (q (q (w 0xb1400180290056 0xabc15380470382 0x541768027005e 0xac01282a70072) (w 0x5417680030052 0x38a4013802f055e 0x226a017c96b1322 0x273c37c403184ae)) (q (w 0xe626c81e908fe 0x105c23f80fd0df1 0x12f415784bb0436 0x5ec31b80f1014a) (w 0x25fc33386ef02f2 0xfec27280390dd2 0x6c44c88e291c5a 0xc015896b0e5e)))) (q (q (q (w 0x54c09a89a9004a 0xe541b2820106ce 0x1160178029002a 0x1fc426a842100b9) (w 0xc1408b899a808f 0x2c0c16985ed03ca 0x38b44dc81e106ee 0xb5c28b81490186)) (q (w 0x142416a89030a22 0x199c3148a330dde 0x11c37486e512fe 0x11fc4c880470dc2) (w 0xbc4b585c10b86 0x9c01480030056 0x11e0228015004a 0xddc01c89890d39))) (q (q (w 0x38b44dc82d50292 0x25ac02385c71322 0xa4001802b005e 0x11400a8025004e) (w 0xac0128e2b1c52 0x9e00180150052 0xc5c17783d30b39 0x5401382c3096a)) (q (w 0x1f4052808a8053 0xd451785a904ea 0x76429682af0032 0xbf40de80170a2e) (w 0x12241e980330676 0xc6c0e082f1090e 0x144400182ef0c1e 0x12d418b82f30b82))))) (q (q (q (q (w 0xa400a80270586 0xcc01480cf031e 0xbcc177860f0676 0x9c16184b5062e) (w 0x62014c003002a 0xabc037819101f2 0xcc19d80170a2e 0xc179860f0b82)) (q (w 0xc5c177802900d2 0x5401382c3096a 0x4f407240298912 0x316c62e807b04b2) (w 0x197c47d86ef0a12 0x14f2015c9f50492 0x17f41e5848d06fa 0x136434e84a90dc6))) (q (q (w 0x1ec17d82590b1a 0x14240ac840518ba 0x197c4cc89cd0fbe 0xbe0bc88fb0dde) (w 0xcf4052805b0101 0x145c15786550032 0xbc0188c05002e 0xac0438175026a)) (q (w 0x3c40f180cf031e 0x1cbc38b83170926 0x171c17982f90baa 0xa419985c30b8a) (w 0xbf401982c30676 0xc00a8025004e 0x4942b140038b56 0x87415940158aba)))) (q (q (q (w 0x662028236802f 0x9604980a50199 0xee428580190a11 0x195c35486ef0776) (w 0x661ba865f11f6 0x2f3a013c3f31a39 0x346504029871a 0x834149826c801b)) (q (w 0xc004402b83a6 0x1352018c5e5005f 0x99c6e940358dce 0xb9c4cb40398126) (w 0x11e27d8386808b 0x12e0fb81ed0a6d 0xe660a853b0071 0x1360018033136d))) (q (q (w 0x2682028c5e10011 0x22029c4e109c6 0xa448640558b8a 0x22e43d089bc8053) (w 0x1ba202bc8e30f6a 0xa443b80570702 0x350413a81cb174a 0x276c0318273108a)) (q (w 0x55403888a911b2 0x1aca014c7d900f2 0x144c29d88e90a8a 0x31a40548537063a) (w 0x2ce43768037196e 0x754026826d04ea 0xa601488d913b6 0xa401bc0031a81))))))) (q (q (q (q (q (q (w 0x33941238bc48053 0x42c634851500ce 0x9b459c86ed082e 0x236401b8a6303aa) (w 0x91c48d40578052 0x22540338bf5199a 0x27cc367803880b3 0x164078817d0cc6)) (q (w 0x146415f88e908d2 0x24c0ea800b11b2 0x1f64053876d04ea 0x276c0ea826d06da) (w 0xdc02b80291152 0x1bb2014c21b0017 0x2e7201bc0a9014e 0x2c10c819b04ca))) (q (q (w 0xc0148515112a 0x3502001c0b101c2 0x9c4eb40399672 0x4fc66888e90e22) (w 0xdbc225851111e2 0xe45ea804f0542 0x2c100826504d2 0x2a4210889511b2)) (q (w 0x22a419187b502a6 0x238c04988b90fb2 0xc3b680370052 0xa440074003918e) (w 0x1a54180400b852e 0xb14004400f88ce 0xa62d58514804f 0x176a01bc5ab1595)))) (q (q (q (w 0x2a5c00440398b56 0x15e0978008809f 0x38a02cc5ab04f5 0x249c004405b8b56) (w 0x17e2d584fc80bb 0x22030c0ff0011 0x16ac0064009934e 0x1462d58050801b)) (q (w 0x1844307857d1939 0x37bc0274063837a 0x20f2032c5230a52 0x259441e40678832) (w 0x1a629285230bca 0x37bc027c04f00cd 0x1a7a035c5290a46 0xd5c2728421006a))) (q (q (w 0xad423f88b11142 0x81c2f080091c06 0x149c1578cc1119a 0x1ac42b8377117e) (w 0x6ec0db880d188a 0xd629188d9037a 0x6f40048da91c05 0xd44b280668013)) (q (w 0x11e201ac5250a46 0x1ae2d08cb5053e 0x32d413a84470a69 0xabc03f88cd040e) (w 0x6dc62285250a46 0xd4401a81bb037a 0x14941f683e900d6 0xdbc4d2406b8a4e))))) (q (q (q (q (w 0x3842035c03500d6 0x1ac42b89a5073a 0xd601a83ef07da 0x1b4445087311161) (w 0x7041f9825b0d0a 0x149429185350a66 0x6f40db8c45117e 0x81c01a88d10376)) (q (w 0x149c2918cc1119a 0xd60dd82af10ae 0xd400485230221 0x1b2403280099bde) (w 0xd4034804e806b 0x2600485290a46 0x26004803300cd 0x2439c4035966a))) (q (q (w 0x1960048cf6809f 0x3752033c0091a1d 0x2407540698012 0x1b60048d2080d7) (w 0x1eaa037c0090de5 0x241ec40718012 0x26004800a80eb 0x2e01785e11125)) (q (w 0x5f203bc3751b3d 0x241c33383bd0392 0xc4026882e80f3 0x27c0a3817a8063) (w 0x2c0798cee80fb 0x945dc800880ff 0x242c0bd40258126 0x20e135885a8103)))) (q (q (q (w 0xc641dd809508e9 0x23ec18e86a9062a 0x24c13a817b0102 0x13410d892b04da) (w 0x1b2043c1d513c6 0xabc0128deb1bda 0x1fa012c093014a 0x187a036c17900fa)) (q (w 0x2c1ee40898016 0x23600586bc8117 0x19aa047c00b1341 0x2c30940918016) (w 0x25e005843a812b 0xe1a024c00b0091 0x2c00c409b8016 0x14e00580528033))) (q (q (w 0x26a005c00b008d 0x11e286850b09c6 0x27607381611001 0x66a00acce30029) (w 0x2db4114405d80ba 0x67c2f28833023a 0x2860cd83d1079e 0x47411480570441)) (q (w 0xf3c0cf80a100ba 0x225202bc19b07a2 0x66c02b806100a2 0x8340f8807480a3) (w 0xf3c5fd80c70a72 0x1794013805480bb 0x66c1e9819f00ba 0x6c02887e300ae)))))) (q (q (q (q (q (w 0xba00dc01d18d2 0x101c008401d8c8e 0xeec1de842d05ba 0x6a008c6a90dde) (w 0x754318821d05ce 0x1145fa401b9316 0x1160ea851f004f 0xc744ed80930101)) (q (w 0x17c13a8d7f00e2 0xd4031405183aa 0x12c00b40558752 0x18c45fa84b903c6) (w 0xbc0ea80290066 0x12e02c802e802f 0x2d2202bc1430129 0x102402a80598052))) (q (q (w 0xaac1844055805e 0x80c02a805d999a 0xbc2f088950f6a 0x15601785e111e2) (w 0x8f202fc3c1005d 0x137c273805f00aa 0x18601785090c6e 0x137c27284e700a9)) (q (w 0x1c6051848080c7 0x16203ac13d17c2 0x23c402a803511fe 0xbc2f087b5112a) (w 0x16c45c18064806b 0x1d14563813510be 0x238c54f842103d2 0x217a02ac5e10052)))) (q (q (q (w 0x16609a8149167e 0x172032c07102f5 0x1545b7806500b2 0x1db403180750f6a) (w 0x1784025801d100e 0x25fc4fc805f005e 0x18437d86ef0cce 0x156025845b08c2)) (q (w 0x754013800904e1 0x24c05280f1055e 0x1bec333891902f2 0x151c38a405d8a1a) (w 0x10744718b67002a 0x115c22a8c6707e6 0x12c02c885f004a 0x8f400e8149026a))) (q (q (w 0x8f2012c02f0bc2 0x12c00e802500ba 0x143437789c9005e 0x17409e87b480b3) (w 0xbc00e804b0bc2 0x15402f8059047a 0x1dc2224055805e 0x16cc22882af010e)) (q (w 0x136426d80a50ece 0x4f45f087a100ba 0x18a4333846509ce 0x10b4377897f0df6) (w 0x73c0fd853680b3 0x2cfc5b3806900ce 0x10741f988e310be 0x305c22b8c6701e2))))) (q (q (q (q (w 0x119401785e102fa 0x1bec33386ef1392 0x52409a804b085a 0x5c0224061803a) (w 0x9c418e82910012 0x5dc15781d500f2 0x1740308093014a 0x16340198031003a)) (q (w 0x12c21686fb08ca 0x178402c87b5047a 0xcc018802f003a 0x2da004c0550096) (w 0xd3a00bc3bd0226 0x20c4eb8bf5004e 0x5c13e8289055e 0x3c22b80f107e6))) (q (q (w 0x134c48386411392 0x2f4c0a486fb0dde 0x119c04c8a8d0a1a 0x43c025801d0012) (w 0x338a004c0330062 0x105c006802b13ae 0x9c403980ab07f6 0xabc04181d5004e)) (q (w 0x250c13a827d01e2 0xbc333803f0602 0x26405880330062 0x212006c01d0096) (w 0x18f405b80b30506 0x2b6c1fa86630082 0x23c269863b0ce2 0x12a428580470846)))) (q (q (q (w 0x1b4c37d856f08ae 0x3e233809902fe 0x3c01f82890019 0x12c00e84670132) (w 0x131426080330062 0x68c1c5400d8012 0x138c04d800b0d4a 0x23a007c0f509ca)) (q (w 0x11541fa841f0ce2 0x142c37789c908ae 0xef41dc8285001e 0x250c0be80f5022e) (w 0x1304483866700fa 0x3e232817f098a 0xa142a180971531 0x8ec0084017850e))) (q (q (w 0x5c1dd85990b2e 0xfd447d80050d52 0x134c338870502f6 0x142c047809109ca) (w 0x115c22a8c670952 0x3c36986fb0e4e 0x1623284c50982 0x1c9c22980970b2d)) (q (w 0x240c1c5400f8da6 0xeec1de832d022e 0x3e00789070cce 0x50c2cc865d02f1) (w 0x69403f80890a86 0x1c141fa800f0342 0x26c04886710d4a 0x139427384e300a6))))))))) (q (q (q (q (q (w 0x27c23284c50982 0xc9a007c0050146 0xef41968331100e 0x1bd448389f30776) (w 0x1314007850b0df6 0x9d44e2400f88ca 0x24c05282af001e 0x34a002c5e1000a)) (q (w 0xc7408c8cc5056a 0x7541388275077a 0x120c33088fb0d52 0xabc005809502f2) (w 0x138c04980a5013e 0x2e4e984c500a6 0xfd4005814700ad 0x2e26280530ce2))) (q (q (w 0x33142e882b50b69 0x204157831d065a 0x6c00a400f84be 0x262c0fd80290422) (w 0xbc4ec811d0c62 0x2edc5da820a8023 0x44157827704c2 0x134c1e6800f04ea)) (q (w 0xfcc016841d09a2 0x1aa422b845518ce 0x23ec39486830d9e 0x3d40be865f0cc6) (w 0x178400580010146 0x7402580330062 0x19bc04684e5005e 0x22c39580530cf2)))) (q (q (q (w 0x2426084c509c6 0x601785e1100e 0x1d402f80250f69 0x3426285e100ca) (w 0xcc0188009000a 0x199c017801d0096 0x1bbc4bf89c90df6 0x178440380010a16)) (q (w 0x130c03d4001805e 0x642b08dbb0582 0x96401a857300d6 0x43c44a876d11c6) (w 0xcc018802f0bc2 0x16b420e804911d2 0x13640f484db003e 0x197c4e689990902))) (q (q (w 0x116c00685e100da 0x4282845d0136 0x13140198031000a 0x7402580090982) (w 0x984145400b805e 0x69c196820b077a 0xa7c3b6400f8352 0x180a008c6310106)) (q (w 0x263c0d589670472 0x266447d86a905c2 0x46a00ac17d0cbe 0x3a400a83310086) (w 0x197c4cc864905c2 0x23ec35486610c9a 0x1084007401582fa 0x46c011802108b2))))) (q (q (q (q (w 0xee411a838b05c6 0x2edc31a400f877a 0x44157401784ea 0x5c1dd822f04ba) (w 0xc7419683310356 0x1b3c3548015001e 0x198c47d864d0d06 0x224051817d0cc2)) (q (w 0x51c0a1813d00fe 0x342f0800b0292 0x740198031000a 0x13040468505005e) (w 0x1a94346867d098a 0x12c000845d0136 0xbc2f088070012 0x178445c802f11b6))) (q (q (w 0xbc2f088d7005e 0xe4306809c8003 0x262c1b783770422 0x310c028803d0126) (w 0x12ec009814907e6 0x7402d803710be 0x35e40ea804d0096 0x9c01d8997009e)) (q (w 0x178445c8007020e 0xc0374005805e 0x2fd401385e1000a 0x41c003802f03aa) (w 0x2c8c6df80288007 0x9c4ec811d009e 0xec00184b1132e 0x11bc0178007020e)))) (w 0xbc46d8001005e 0x46a1802e8003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h80 h95 h107 h111 h115 h119 h124 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1966326 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4010,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R u34 Z1802 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z261,(R Z4084 u109 109),Z261,Z261⟩,Z1192,Z2070,Z3538⟩,⟨(R u107 Z542 107),Z1349,(R (R Z2378 u109 109) u112 112),Z3773⟩,⟨(R u80 Z814 80),Z1512,Z2795,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1070,Z1866,Z3328⟩,⟨⟨Z317,(R Z4107 u103 103),Z317,Z317⟩,Z1222,(R u98 Z2152 98),Z3596⟩,⟨(R u80 Z592 80),Z1397,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u18 Z886 18),Z1539,(R (R Z2906 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨Z146,Z4046,Z146,Z146⟩,(R u82 Z1107 82),(R u98 Z1932 98),Z3399⟩,⟨⟨(R u80 Z396 80),(R Z4136 u112 112),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1264,Z2236,Z3641⟩,⟨Z630,Z1428,(R Z2670 u51 51),Z3874⟩,⟨Z917,(R u80 Z1646 80),(R (R Z2960 u123 123) u125 125),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),Z2016,Z3463⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),Z2330,Z3733⟩,⟨Z679,Z1479,(R (R Z2750 u119 119) u125 125),(R Z3908 u109 109)⟩,⟨(R u18 Z972 18),(R u98 Z1731 98),(R u63 (R u59 Z3019 59) 63),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4014 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,(R u34 Z1814 34),Z3222⟩,⟨⟨Z281,Z4094,Z281,Z281⟩,Z1202,(R u107 Z2106 107),Z3545⟩,⟨(R u107 Z554 107),(R u59 Z1361 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3800⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1516,Z2804,Z3935⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4032 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1075,Z1874,Z3339⟩,⟨⟨Z332,(R (R Z4112 u103 103) u124 124),Z332,Z332⟩,Z1226,(R u98 Z2160 98),Z3614⟩,⟨(R u80 Z603 80),Z1402,(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u18 Z894 18),Z1545,(R (R Z2910 u119 119) u128 128),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4050,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1114 82),(R u98 Z1943 98),Z3420⟩,⟨⟨(R u1 Z415 1),(R Z4140 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1273,(R Z2247 u43 43),Z3661⟩,⟨Z634,(R Z1443 u124 124),(R u115 Z2683 115),Z3879⟩,⟨Z948,(R u34 (R u1 Z1666 1) 34),Z2966,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z218,(R Z4069 u109 109),Z218,Z218⟩,Z1167,Z2021,Z3488⟩,⟨⟨(R Z484 u2 2),(R Z4163 u124 124),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1319 82),Z2335,Z3741⟩,⟨(R Z695 u16 16),(R (R Z1497 u95 95) u125 125),Z2761,Z3914⟩,⟨(R u18 Z984 18),(R u98 Z1737 98),(R u59 Z3073 59),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,(R u98 Z1829 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z299 u66 66),Z4098,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1211,(R u34 Z2126 34),Z3561⟩,⟨Z569,Z1375,Z2488,Z3808⟩,⟨(R u18 (R u1 Z833 1) 18),Z1529,(R (R Z2880 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),(R (R Z1900 u103 103) u109 109),Z3353⟩,⟨⟨Z353,(R Z4126 u109 109),Z353,Z353⟩,Z1231,(R u111 (R u107 Z2201 107) 111),Z3618⟩,⟨(R u80 Z610 80),Z1411,(R u115 Z2636 115),Z3854⟩,⟨(R u82 Z903 82),Z1552,(R u59 Z2926 59),Z3957⟩⟩,⟨⟨⟨Z184,(R Z4055 u109 109),Z184,Z184⟩,Z1126,Z1971,Z3445⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1282,Z2281,Z3686⟩,⟨Z643,Z1447,(R (R Z2721 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u115 Z953 115),(R u98 (R u65 Z1692 65) 98),Z2991,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4074,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1180 u95 95) u119 119),Z2031,Z3495⟩,⟨⟨Z512,(R Z4167 u124 124),Z512,Z512⟩,(R u82 Z1328 82),Z2343,Z3759⟩,⟨(R u80 Z711 80),Z1501,Z2779,Z3918⟩,⟨(R u82 Z1000 82),(R u98 (R Z1745 u66 66) 98),(R u59 Z3080 59),(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4022 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R u98 Z1841 98),Z3321⟩,⟨⟨Z309,Z4102,Z309,Z309⟩,Z1215,(R u34 Z2135 34),Z3589⟩,⟨Z581,(R (R Z1392 u95 95) u123 123),Z2539,Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),Z1534,(R (R Z2884 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),(R u34 Z1918 34),Z3378⟩,⟨⟨(R u80 Z384 80),(R (R Z4131 u109 109) u124 124),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1247,(R u111 (R u107 Z2214 107) 111),Z3633⟩,⟨Z620,Z1421,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3861⟩,⟨(R u82 Z910 82),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2947,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,(R Z1150 u31 31),(R (R Z1984 u47 47) u55 55),Z3456⟩,⟨⟨(R u65 Z443 65),(R Z4150 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),(R (R Z2299 u47 47) u61 61),Z3704⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1470 u31 31) u61 61),Z2732,Z3902⟩,⟨(R u115 Z963 115),(R u34 Z1720 34),Z3010,(R (R Z3979 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4078,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1187,(R (R Z2059 u103 103) u112 112),Z3517⟩,⟨Z524,(R u82 Z1334 82),Z2374,Z3763⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1506,Z2787,Z3923⟩,⟨(R u82 Z1010 82),(R u107 Z1781 107),(R Z3097 u64 64),(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4011,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1025,(R u34 Z1803 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z270 u2 2),(R Z4085 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1196,Z2083,Z3540⟩,⟨Z546,(R u59 Z1350 59),(R (R Z2379 u109 109) u112 112),Z3774⟩,⟨(R u80 Z815 80),Z1513,Z2799,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1071,Z1867,Z3333⟩,⟨⟨Z318,(R Z4109 u103 103),Z318,Z318⟩,Z1223,(R u98 Z2154 98),Z3602⟩,⟨Z593,Z1399,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨(R u18 Z887 18),Z1540,(R (R Z2907 u119 119) u128 128),Z3948⟩⟩,⟨⟨⟨Z149,Z4047,Z149,Z149⟩,(R u82 Z1108 82),(R u98 Z1936 98),Z3405⟩,⟨⟨(R u80 Z397 80),(R Z4137 u112 112),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1265,Z2240,Z3642⟩,⟨Z631,Z1432,(R Z2671 u51 51),Z3875⟩,⟨Z922,(R u80 Z1649 80),(R (R Z2961 u123 123) u125 125),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4065,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2017,Z3464⟩,⟨⟨(R u65 Z452 65),(R Z4160 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1305 18),Z2331,Z3735⟩,⟨Z681,Z1490,(R (R Z2752 u119 119) u125 125),(R Z3909 u112 112)⟩,⟨(R u18 Z973 18),(R u98 Z1732 98),(R u63 (R u59 Z3025 59) 63),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4015,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,Z1205,Z2117,Z3547⟩,⟨(R u107 Z558 107),(R Z1362 u31 31),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3801⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1525,Z2805,Z3936⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z1875,Z3341⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4113 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1227,(R u98 Z2163 98),Z3615⟩,⟨(R u80 Z604 80),Z1404,(R u115 Z2623 115),Z3847⟩,⟨(R u18 (R Z900 u2 2) 18),Z1546,Z2912,Z3953⟩⟩,⟨⟨⟨Z172,Z4051,Z172,Z172⟩,(R u82 Z1115 82),(R u98 Z1948 98),Z3427⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R u107 Z2253 107),Z3680⟩,⟨Z637,(R Z1444 u124 124),(R Z2699 u124 124),Z3881⟩,⟨(R u115 Z950 115),(R u34 (R u1 Z1668 1) 34),Z2977,(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4070 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1176 u95 95),Z2026,Z3489⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,(R u82 Z1322 82),Z2339,Z3745⟩,⟨(R u80 Z698 80),(R Z1498 u125 125),Z2762,Z3915⟩,⟨(R u18 Z985 18),(R u98 Z1739 98),(R u59 Z3074 59),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,(R u98 Z1836 98),Z3317⟩,⟨⟨Z300,(R Z4099 u124 124),Z300,Z300⟩,Z1212,(R u34 Z2128 34),Z3572⟩,⟨Z573,Z1381,(R Z2511 u51 51),Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),Z1530,(R (R Z2881 u55 55) u64 64),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),(R u34 Z1910 34),Z3366⟩,⟨⟨(R Z375 u16 16),(R Z4128 u109 109),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1234,(R u111 (R u107 Z2207 107) 111),Z3619⟩,⟨Z615,Z1412,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3855⟩,⟨(R u82 Z906 82),Z1606,(R u59 Z2928 59),Z3958⟩⟩,⟨⟨⟨Z185,(R Z4056 u112 112),Z185,Z185⟩,Z1129,(R (R Z1979 u47 47) u55 55),Z3446⟩,⟨⟨Z429,Z4147,Z429,Z429⟩,Z1285,Z2285,Z3688⟩,⟨Z650,Z1455,(R (R Z2722 u55 55) u61 61),Z3899⟩,⟨Z960,(R u98 (R u65 Z1694 65) 98),Z2997,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4075,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1181 u95 95) u119 119),Z2053,Z3496⟩,⟨Z513,(R u82 Z1329 82),Z2344,Z3760⟩,⟨(R u80 Z713 80),Z1502,Z2781,(R Z3919 u79 79)⟩,⟨(R u82 Z1007 82),Z1746,(R u59 Z3081 59),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4024 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,Z1850,Z3323⟩,⟨⟨Z310,(R (R Z4104 u103 103) u109 109),Z310,Z310⟩,Z1216,(R u34 Z2137 34),Z3591⟩,⟨(R Z586 u16 16),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),Z1535,Z2897,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R u34 Z1922 34),Z3380⟩,⟨⟨(R u80 Z388 80),(R Z4132 u109 109),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1248,(R (R u107 Z2220 107) u123 123),Z3635⟩,⟨Z621,Z1423,Z2647,Z3866⟩,⟨(R u82 Z912 82),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2948,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4061,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1151 u31 31) u55 55),Z2011,Z3458⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3706⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1471 u31 31) u61 61),Z2733,Z3903⟩,⟨Z964,(R u34 Z1723 34),(R Z3013 u124 124),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4079 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1188,(R (R Z2061 u103 103) u112 112),Z3524⟩,⟨Z529,Z1337,Z2375,Z3764⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1507,Z2788,Z3924⟩,⟨(R u82 Z1011 82),(R u115 (R u107 Z1792 107) 115),Z3177,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4012,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1037,(R u34 Z1810 34),Z3220⟩,⟨⟨(R Z272 u2 2),(R Z4086 u112 112),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1197,(R Z2088 u43 43),Z3542⟩,⟨(R u107 Z547 107),(R u59 Z1351 59),Z2446,Z3794⟩,⟨(R u80 Z817 80),Z1514,Z2800,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1072,Z1868,Z3335⟩,⟨⟨Z320,(R Z4110 u103 103),Z320,Z320⟩,Z1224,(R u98 Z2157 98),Z3604⟩,⟨(R u80 Z596 80),Z1400,(R u98 (R u82 Z2583 82) 98),Z3831⟩,⟨(R u18 Z890 18),Z1541,(R Z2908 u119 119),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z159,(R Z4048 u124 124),Z159,Z159⟩,(R u82 Z1109 82),(R u98 Z1937 98),Z3412⟩,⟨⟨Z402,(R Z4138 u112 112),Z402,Z402⟩,Z1268,Z2241,Z3644⟩,⟨Z632,Z1437,(R u115 Z2679 115),Z3877⟩,⟨Z934,(R (R Z1654 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4066,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1158,Z2019,Z3465⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R u18 Z1306 18),Z2332,Z3738⟩,⟨(R Z693 u16 16),(R (R Z1495 u95 95) u125 125),Z2753,Z3911⟩,⟨(R u18 Z981 18),(R u98 Z1735 98),(R u63 (R u59 Z3031 59) 63),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z288,Z4096,Z288,Z288⟩,Z1208,(R u34 Z2119 34),Z3551⟩,⟨(R Z559 u79 79),Z1369,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3803⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z1527,Z2859,Z3937⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),Z1888,Z3351⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4124 u109 109) u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1228,Z2166,Z3616⟩,⟨Z607,Z1406,(R u115 Z2624 115),Z3848⟩,⟨(R u82 Z901 82),Z1547,(R u59 Z2915 59),Z3954⟩⟩,⟨⟨⟨Z175,Z4052,Z175,Z175⟩,(R u82 Z1120 82),(R u98 Z1949 98),Z3434⟩,⟨⟨(R u1 Z421 1),Z4144,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,(R u107 Z2258 107),Z3682⟩,⟨Z638,(R Z1445 u124 124),Z2700,Z3895⟩,⟨Z951,(R u34 (R u1 Z1669 1) 34),Z2978,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4071,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),Z2028,Z3491⟩,⟨⟨(R Z509 u66 66),(R Z4165 u124 124),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1323 82),Z2341,Z3756⟩,⟨(R u80 Z701 80),(R (R Z1499 u95 95) u125 125),Z2776,(R Z3916 u124 124)⟩,⟨(R u82 Z997 82),(R u98 Z1740 98),(R u59 Z3075 59),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,(R u98 Z1837 98),Z3318⟩,⟨⟨Z307,(R Z4100 u124 124),Z307,Z307⟩,Z1213,(R u34 Z2131 34),Z3575⟩,⟨Z574,(R (R Z1389 u95 95) u123 123),(R Z2512 u51 51),Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),Z1532,(R Z2882 u55 55),Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4038 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),(R u34 Z1912 34),Z3372⟩,⟨⟨(R Z377 u16 16),(R Z4129 u109 109),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1235,(R u111 (R u107 Z2209 107) 111),Z3620⟩,⟨Z618,Z1413,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3856⟩,⟨(R u82 Z907 82),Z1617,(R Z2937 u61 61),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4057,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,(R (R Z1982 u47 47) u55 55),Z3451⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1286,(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨Z652,(R Z1468 u31 31),(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨(R u115 Z961 115),(R u98 (R u65 Z1695 65) 98),Z2998,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,Z2056,Z3498⟩,⟨Z517,(R u82 Z1331 82),Z2345,Z3761⟩,⟨Z722,Z1503,Z2782,Z3921⟩,⟨(R u82 Z1008 82),(R (R Z1770 u43 43) u51 51),Z3085,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4025 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1065,Z1852,Z3325⟩,⟨⟨Z314,(R (R Z4105 u103 103) u112 112),Z314,Z314⟩,Z1217,(R u98 Z2148 98),Z3594⟩,⟨(R Z588 u16 16),Z1394,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),Z1536,Z2898,Z3945⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u18 Z1095 18),(R u34 Z1923 34),Z3395⟩,⟨⟨(R u80 Z393 80),(R Z4133 u112 112),(R u80 Z393 80),(R u80 Z393 80)⟩,Z1259,Z2223,Z3637⟩,⟨Z622,Z1425,Z2664,Z3868⟩,⟨(R u82 Z914 82),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2958,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4062,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1153 u31 31) u55 55),Z2013,Z3460⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),(R (R Z2302 u47 47) u61 61),Z3726⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1473 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3905⟩,⟨Z970,(R u34 (R Z1729 u2 2) 34),(R Z3015 u124 124),Z3981⟩⟩,⟨⟨⟨Z244,(R Z4080 u103 103),Z244,Z244⟩,Z1190,(R (R Z2062 u103 103) u112 112),Z3525⟩,⟨(R Z536 u43 43),Z1341,(R (R Z2376 u109 109) u112 112),Z3765⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1509,Z2793,Z3925⟩,⟨(R u82 Z1012 82),Z1799,(R (R Z3198 u61 61) u64 64),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4013 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1038,(R u34 Z1813 34),Z3221⟩,⟨⟨Z275,Z4090,Z275,Z275⟩,Z1200,(R u107 Z2093 107),Z3543⟩,⟨(R u107 Z548 107),(R u59 Z1357 59),(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨(R u80 Z820 80),Z1515,Z2802,Z3933⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1074,Z1872,Z3337⟩,⟨⟨Z329,(R Z4111 u103 103),Z329,Z329⟩,Z1225,(R u98 Z2158 98),Z3613⟩,⟨(R u80 Z597 80),Z1401,(R u98 (R u82 Z2586 82) 98),Z3832⟩,⟨(R u18 Z891 18),Z1542,(R (R Z2909 u119 119) u128 128),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4049,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1113 82),(R u98 Z1942 98),Z3417⟩,⟨⟨(R u1 Z408 1),(R (R Z4139 u112 112) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1271,Z2242,Z3651⟩,⟨Z633,(R Z1442 u124 124),(R u115 Z2680 115),Z3878⟩,⟨(R Z941 u51 51),(R u34 (R u1 Z1663 1) 34),Z2965,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4067 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1161,Z2020,Z3467⟩,⟨⟨(R Z483 u2 2),Z4162,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1316 82),Z2333,Z3739⟩,⟨(R Z694 u16 16),(R (R Z1496 u95 95) u125 125),Z2755,Z3913⟩,⟨(R u18 Z983 18),(R u98 Z1736 98),(R u59 (R (R Z3042 u43 43) u51 51) 59),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z293,Z4097,Z293,Z293⟩,Z1210,(R u34 Z2125 34),Z3553⟩,⟨Z565,Z1370,(R (R Z2461 u16 16) u64 64),Z3806⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1528,Z2872,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),(R (R Z1899 u103 103) u109 109),Z3352⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4125 u109 109),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1229,(R u111 (R u107 Z2197 107) 111),Z3617⟩,⟨(R u80 Z608 80),Z1407,(R u115 Z2630 115),Z3849⟩,⟨(R u82 Z902 82),Z1551,Z2922,Z3956⟩⟩,⟨⟨⟨Z177,(R Z4053 u103 103),Z177,Z177⟩,(R u82 Z1121 82),(R u98 Z1950 98),Z3439⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,(R (R Z2275 u112 112) u124 124),Z3684⟩,⟨Z639,(R Z1446 u124 124),Z2710,Z3896⟩,⟨(R u115 Z952 115),(R u98 (R u65 Z1689 65) 98),Z2989,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1179 u95 95) u119 119),Z2029,Z3493⟩,⟨⟨(R Z510 u66 66),Z4166,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1325 82),Z2342,Z3758⟩,⟨(R u80 Z709 80),Z1500,Z2778,Z3917⟩,⟨(R u82 Z998 82),(R u98 Z1742 98),(R u59 Z3079 59),(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4021,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1059,(R u98 Z1839 98),Z3319⟩,⟨⟨Z308,Z4101,Z308,Z308⟩,Z1214,(R u34 Z2132 34),Z3582⟩,⟨Z575,(R (R Z1390 u95 95) u123 123),(R u115 Z2525 115),Z3816⟩,⟨(R u18 (R u1 Z840 1) 18),Z1533,(R (R Z2883 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),(R u34 Z1917 34),Z3375⟩,⟨⟨(R Z378 u16 16),(R Z4130 u109 109),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1236,(R u107 Z2211 107),Z3632⟩,⟨Z619,Z1418,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3860⟩,⟨(R u82 Z909 82),(R (R Z1628 u31 31) u64 64),Z2946,Z3960⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4058,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1132,(R (R Z1983 u47 47) u55 55),Z3452⟩,⟨⟨(R u65 Z440 65),(R Z4149 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R Z2298 u47 47),Z3703⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨(R u115 Z962 115),(R u34 Z1719 34),Z3001,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4077 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1184,(R (R Z2058 u103 103) u112 112),Z3500⟩,⟨Z518,(R u82 Z1332 82),Z2354,Z3762⟩,⟨Z735,Z1504,Z2783,Z3922⟩,⟨(R u82 Z1009 82),(R u115 (R u107 Z1780 107) 115),Z3091,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1069,Z1854,Z3327⟩,⟨⟨Z315,(R Z4106 u103 103),Z315,Z315⟩,Z1218,(R u98 Z2151 98),Z3595⟩,⟨(R Z591 u16 16),Z1395,(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R u82 (R u65 Z866 65) 82),Z1538,Z2904,Z3946⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R u82 Z1103 82),(R u34 Z1924 34),Z3397⟩,⟨⟨(R u80 Z394 80),(R Z4134 u112 112),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1262,Z2235,Z3639⟩,⟨Z628,Z1426,Z2665,Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),Z1643,(R (R Z2959 u123 123) u125 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4063 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1154 u31 31) u55 55),Z2014,Z3462⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1302 18),Z2329,Z3729⟩,⟨Z671,Z1478,(R (R Z2748 u119 119) u125 125),(R Z3906 u103 103)⟩,⟨(R u18 Z971 18),(R u98 Z1730 98),(R Z3017 u124 124),Z3982⟩⟩,⟨⟨⟨Z249,(R Z4083 u109 109),Z249,Z249⟩,Z1191,Z2064,Z3536⟩,⟨Z541,(R u59 Z1345 59),(R (R Z2377 u109 109) u112 112),Z3767⟩,⟨(R (R Z750 u31 31) u47 47),Z1510,Z2794,Z3927⟩,⟨Z1021,(R u34 Z1801 34),(R (R Z3199 u61 61) u64 64),Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
