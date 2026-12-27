import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416622771) (lf 139104127639757) (lf 155655)) (node (lf 7674638247921714299016) (lf 13893165191) (lf 1711436585662906428) (lf 7674638247921714299016)) (node (lf 6862900449933387776138) (lf 132505178595473) (lf 3228003) (lf 6862900449933387776138)) (node (lf 12416524455) (lf 123709890977949) (lf 2031736) (lf 12416524455))) (node (node (lf 92919001391241) (lf 101167016493206) (lf 16040943791) (lf 92919001391241)) (node (lf 99516339658901) (lf 113813212455051) (lf 3514795) (lf 99516339658901)) (node (lf 1302559) (lf 16309182611) (lf 3187075) (lf 1302559)) (node (lf 129205167055019) (lf 9298167940976811278492) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 9887797121271134789642) (lf 855787295844221098) (lf 7852679219) (lf 9887797121271134789642)) (node (lf 10671546503) (lf 15906480331) (lf 3408175) (lf 10671546503)) (node (lf 53328528793625) (lf 2040021) (lf 86871887822876) (lf 53328528793625)) (node (lf 15906349229) (lf 15235342503) (lf 15906349229) (lf 15906349229))) (node (node (lf 113809185431687) (lf 12819325103) (lf 139104664576213) (lf 113809185431687)) (node (lf 50031738740763) (lf 1071971074416656526) (lf 3490127) (lf 50031738740763)) (node (lf 1008894837687255184) (lf 120960977617098) (lf 131951999451166) (lf 1008894837687255184)) (node (lf 132503030849681) (lf 1630362445917470794) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 139104396091565) (lf 1204363)) (node (lf 1812127763) (lf 1646791) (lf 139104597409980) (lf 1812127763)) (node (lf 8043618171440365453450) (lf 132506252353737) (lf 3391851) (lf 8043618171440365453450)) (node (lf 11879653513) (lf 121510733389981) (lf 131955220676686) (lf 11879653513))) (node (node (lf 5033287691) (lf 16711622837) (lf 1974385) (lf 5033287691)) (node (lf 17044108140563) (lf 129207314800843) (lf 3457297) (lf 17044108140563)) (node (lf 1288047087694561294) (lf 1745107) (lf 3416479) (lf 1288047087694561294)) (node (lf 1053944579064430763) (lf 193520556802080) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 112710479126669) (lf 1548349) (lf 134706483716275) (lf 112710479126669)) (node (lf 1253401) (lf 14027432077) (lf 3162419) (lf 1253401)) (node (lf 53328528777233) (lf 1843353) (lf 119857237147676) (lf 53328528777233)) (node (lf 1360113478899417102) (lf 130857454583974) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 113811198697611) (lf 12819226783) (lf 139104933028021) (lf 113811198697611)) (node (lf 120407194837147) (lf 53331750412361) (lf 3359067) (lf 120407194837147)) (node (lf 1482925) (lf 120410617757850) (lf 1523770) (lf 1482925)) (node (lf 1080961229026328744) (lf 1071986469458690250) (lf 1080961229026328744) (lf 1080961229026328744)))) (node (node (node (lf 4764917767) (lf 12416606375) (lf 1135037413930401964) (lf 4764917767)) (node (lf 12013707411) (lf 14027399305) (lf 1958079) (lf 12013707411)) (node (lf 121508719730843) (lf 8265082710607389065360) (lf 3244397) (lf 121508719730843)) (node (lf 15637749897) (lf 139103322218701) (lf 138553095848026) (lf 15637749897))) (node (node (lf 13624254603) (lf 1531963) (lf 132507192074449) (lf 13624254603)) (node (lf 10671562903) (lf 1053962173398221003) (lf 3473695) (lf 10671562903)) (node (lf 855771900802187406) (lf 2007253) (lf 86871082516496) (lf 855771900802187406)) (node (lf 4094042157) (lf 15101304993) (lf 4094042157) (lf 4094042157))) (node (node (lf 43433863553039) (lf 103916399599773) (lf 134156727894194) (lf 43433863553039)) (node (lf 12416458905) (lf 8707854109071898132620) (lf 3506491) (lf 12416458905)) (node (lf 123705863954589) (lf 15101239449) (lf 138548935098396) (lf 123705863954589)) (node (lf 8781505959783715618958) (lf 16712081641) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 113811198828687) (lf 1745101) (lf 991347) (lf 113811198828687)) (node (lf 120407060603019) (lf 62128917192721) (lf 3539291) (lf 120407060603019)) (node (lf 11342766215) (lf 51133398294557) (lf 128655343566906) (lf 11342766215)) (node (lf 16308936883) (lf 1941613) (lf 16308936883) (lf 16308936883)))) (node (node (node (lf 13355835527) (lf 12819259543) (lf 16175194319) (lf 13355835527)) (node (lf 14161240211) (lf 1663051) (lf 3260675) (lf 14161240211)) (node (lf 8117414157133615939732) (lf 16309199059) (lf 3457393) (lf 8117414157133615939732)) (node (lf 102815948431499) (lf 139103053652125) (lf 131957099724906) (lf 102815948431499))) (node (node (lf 11476885643) (lf 1414163272302936090) (lf 1085498367919390896) (lf 11476885643)) (node (lf 1253527) (lf 1053962173398212746) (lf 3195173) (lf 1253527)) (node (lf 18144022470681) (lf 1630359) (lf 128652524994576) (lf 18144022470681)) (node (lf 15906218155) (lf 16309379299) (lf 15906218155) (lf 15906218155))) (node (node (lf 96216999387275) (lf 139100905906333) (lf 2007157) (lf 96216999387275)) (node (lf 50029859676187) (lf 1504246261309030414) (lf 3342663) (lf 50029859676187)) (node (lf 123705863938193) (lf 1558296054712647754) (lf 113260301500446) (lf 123705863938193)) (node (lf 62125695688745) (lf 16712016041) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 82209907429036952849072140) (lf 13893181639) (lf 136905574121656) (lf 82209907429036952849072140)) (node (lf 102815008776331) (lf 132505178595529) (lf 3473761) (lf 102815008776331)) (node (lf 1433767) (lf 68725987057693) (lf 1835104) (lf 1433767)) (node (lf 133603213598867) (lf 13429788193594314162220) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 141838208024582) (lf 12685058227) (lf 139104127639725) (lf 141838208024582)) (node (lf 7674638256168252850316) (lf 1630343) (lf 1711436585126035516) (lf 7674638256168252850316)) (node (lf 8043492070650799079562) (lf 132506252353741) (lf 3309923) (lf 8043492070650799079562)) (node (lf 11342766217) (lf 139103053766869) (lf 2064508) (lf 11342766217))) (node (node (lf 110511187435657) (lf 104465954029718) (lf 1958095) (lf 110511187435657)) (node (lf 117108525703317) (lf 129207314784459) (lf 3547567) (lf 117108525703317)) (node (lf 10551681742394114621454) (lf 133605361344659) (lf 3219847) (lf 10551681742394114621454)) (node (lf 129204361715851) (lf 9298154428528259072156) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 86321394720907) (lf 855787295844221082) (lf 7718330451) (lf 86321394720907)) (node (lf 10671546503) (lf 13758980237) (lf 3457327) (lf 10671546503)) (node (lf 53328528793617) (lf 1745049) (lf 102265050841116) (lf 53328528793617)) (node (lf 15906218125) (lf 130857454813382) (lf 15906218125) (lf 15906218125))) (node (node (lf 113810124972175) (lf 12819325087) (lf 139104664576181) (lf 113810124972175)) (node (lf 87421711769747) (lf 1071971074416623758) (lf 3539279) (lf 87421711769747)) (node (lf 160532187676712) (lf 990912328639266970) (lf 133051511095326) (lf 160532187676712)) (node (lf 132503030833297) (lf 1630362445917470762) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 9799024774) (lf 12685058197) (lf 139104127393965) (lf 9799024774)) (node (lf 5570224147) (lf 15638012103) (lf 139104597278908) (lf 5570224147)) (node (lf 8043618172539877081226) (lf 123709085524113) (lf 3457387) (lf 8043618172539877081226)) (node (lf 15637815465) (lf 139103053766813) (lf 138552290541646) (lf 15637815465))) (node (node (lf 5033385995) (lf 12416524441) (lf 1657386792527921232) (lf 5033385995)) (node (lf 17044108140551) (lf 120410416439435) (lf 3277079) (lf 17044108140551)) (node (lf 1288046537603203086) (lf 14832804051) (lf 3383707) (lf 1288046537603203086)) (node (lf 1053937981860438154) (lf 1585320401323032608) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 1171471) (lf 68723570860061) (lf 134706483585203) (lf 1171471)) (node (lf 10268893321) (lf 15906611405) (lf 3359035) (lf 10268893321)) (node (lf 53328528744465) (lf 2040009) (lf 123155772080156) (lf 53328528744465)) (node (lf 1360113478899384334) (lf 130857051930790) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 96217938911367) (lf 178126521466952) (lf 1117027414004367540) (lf 96217938911367)) (node (lf 102814874558611) (lf 62128917192783) (lf 3391835) (lf 102814874558611)) (node (lf 12081004712) (lf 1810525) (lf 113262180548666) (lf 12081004712)) (node (lf 1466419) (lf 1071986469458690218) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 12416606359) (lf 1135039063399170220) (lf 9597689991)) (node (lf 10403111059) (lf 1908937) (lf 1949886) (lf 10403111059)) (node (lf 121508719763613) (lf 1728595) (lf 3285391) (lf 121508719763613)) (node (lf 8560118009301034123400) (lf 123709890863261) (lf 128657893703776) (lf 8560118009301034123400))) (node (node (lf 10403045515) (lf 33539064422427) (lf 132507057856721) (lf 10403045515)) (node (lf 10671562903) (lf 981897982156300426) (lf 3490079) (lf 10671562903)) (node (lf 855771900802154638) (lf 16443482325) (lf 1179664) (lf 855771900802154638)) (node (lf 11879686315) (lf 123709823778976) (lf 11879686315) (lf 11879686315))) (node (node (lf 43432789794823) (lf 139100906021037) (lf 134156727763122) (lf 43432789794823)) (node (lf 6789122479188201341064) (lf 1695823) (lf 3522875) (lf 6789122479188201341064)) (node (lf 123705863954577) (lf 15101141145) (lf 95668115193886) (lf 123705863954577)) (node (lf 8781505959233624260750) (lf 16175145161) (lf 8781505959233624260750) (lf 8781505959233624260750))) (node (node (lf 6420178585566483398790) (lf 14228750536) (lf 2039929) (lf 6420178585566483398790)) (node (lf 120409073885339) (lf 123709085573325) (lf 3318163) (lf 120409073885339)) (node (lf 1384615) (lf 68725718605853) (lf 131953878499386) (lf 1384615)) (node (lf 12550824083) (lf 68727060930667) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 11208417415) (lf 12819161239) (lf 16175194287) (lf 11208417415)) (node (lf 14161436819) (lf 58829979639883) (lf 3326211) (lf 14161436819)) (node (lf 8117414157133615939724) (lf 133605361361107) (lf 3482023) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 9298167940976811344076) (lf 138554169589866) (lf 129205167038635))) (node (node (lf 13624369291) (lf 1414162721943142426) (lf 1085498367650955440) (lf 13624369291)) (node (lf 10671546515) (lf 7315628109) (lf 3326245) (lf 10671546515)) (node (lf 18144022470673) (lf 14161600663) (lf 131951059927056) (lf 18144022470673)) (node (lf 12685025453) (lf 16242262243) (lf 12685025453) (lf 12685025453))) (node (node (lf 113809185431691) (lf 851282596235411612) (lf 139104933028083) (lf 113809185431691)) (node (lf 50031738724379) (lf 1504245711217672206) (lf 3359055) (lf 50031738724379)) (node (lf 123705863905425) (lf 1558296054712647706) (lf 119857371365406) (lf 123705863905425)) (node (lf 62125695688721) (lf 15638012073) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 97317584773263) (lf 1646791) (lf 2072701) (lf 97317584773263)) (node (lf 120407194820747) (lf 114912858284177) (lf 3490145) (lf 120407194820747)) (node (lf 1368199) (lf 123709890978005) (lf 1917034) (lf 1368199)) (node (lf 1089973376486105234) (lf 139104396091627) (lf 1089973376486105234) (lf 1089973376486105234))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 130307900154029) (lf 1138823)) (node (lf 7674638256168252850312) (lf 5436416071) (lf 139104664395965) (lf 7674638256168252850312)) (node (lf 8043618172539944263826) (lf 123709085556881) (lf 3342697) (lf 8043618172539944263826)) (node (lf 15637749927) (lf 121510733455517) (lf 119860592590926) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 104465551376534) (lf 1958063) (lf 900812294652502150)) (node (lf 954862087250813074) (lf 120410282221707) (lf 3383707) (lf 954862087250813074)) (node (lf 1288047087694594070) (lf 1089990970819895442) (lf 3375485) (lf 1288047087694594070)) (node (lf 129205167022219) (lf 1843297) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 112710479093899) (lf 855787295844155546) (lf 7718199347) (lf 112710479093899)) (node (lf 1302679) (lf 14832771277) (lf 3506479) (lf 1302679)) (node (lf 18143888220177) (lf 1843401) (lf 1277980) (lf 18143888220177)) (node (lf 1433647) (lf 130857454813350) (lf 1433647) (lf 1433647))) (node (node (lf 96217938911371) (lf 1564847) (lf 134706483601589) (lf 96217938911371)) (node (lf 87421711769739) (lf 1071970524325265550) (lf 3293523) (lf 87421711769739)) (node (lf 1417385) (lf 120960977617050) (lf 138549069316126) (lf 1417385)) (node (lf 132503030800529) (lf 1630362445917274154) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 1543626759) (lf 16443220149) (lf 1135039063399415980) (lf 1543626759)) (node (lf 10134659219) (lf 1712329) (lf 139104060407996) (lf 10134659219)) (node (lf 51131384602653) (lf 132505178546321) (lf 3506539) (lf 51131384602653)) (node (lf 12416524425) (lf 139103322218709) (lf 123159932829786) (lf 12416524425))) (node (node (lf 10403029131) (lf 16711622825) (lf 1657386792527921200) (lf 10403029131)) (node (lf 1252013892092182534) (lf 129206509461643) (lf 3359007) (lf 1252013892092182534)) (node (lf 720663361889681550) (lf 16443416787) (lf 83572547584016) (lf 720663361889681550)) (node (lf 1053944578930204810) (lf 193520556703776) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 25840603766799) (lf 103916399665309) (lf 133605898215603) (lf 25840603766799)) (node (lf 10268876937) (lf 14832738445) (lf 3391803) (lf 10268876937)) (node (lf 88521357631641) (lf 1646745) (lf 128653330300956) (lf 88521357631641)) (node (lf 1360112928808026126) (lf 1908841) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 113810124955783) (lf 1679561) (lf 1135041812513849524) (lf 113810124955783)) (node (lf 120407060603027) (lf 53331750412305) (lf 3473755) (lf 120407060603027)) (node (lf 1368103) (lf 68725987057755) (lf 119859250413626) (lf 1368103)) (node (lf 1378164161628233746) (lf 1071986469458493610) (lf 1378164161628233746) (lf 1378164161628233746)))) (node (node (node (lf 10134610055) (lf 12819308695) (lf 16175194347) (lf 10134610055)) (node (lf 12013723795) (lf 1646729) (lf 3162371) (lf 12013723795)) (node (lf 6936696433977169445004) (lf 1522279351851835410) (lf 3375473) (lf 6936696433977169445004)) (node (lf 1400875) (lf 139103322218653) (lf 131956428636256) (lf 1400875))) (node (node (lf 11476787339) (lf 1414163272303001642) (lf 1085498367919587536) (lf 11476787339)) (node (lf 10268893319) (lf 1053955576194228362) (lf 3522847) (lf 10268893319)) (node (lf 855771350710796430) (lf 16443416725) (lf 113259361976336) (lf 855771350710796430)) (node (lf 12684992683) (lf 1859683) (lf 12684992683) (lf 12684992683))) (node (node (lf 43433863667727) (lf 139100906021021) (lf 1099011914909499570) (lf 43433863667727)) (node (lf 1269787) (lf 1504246261309063238) (lf 3350935) (lf 1269787)) (node (lf 88521223381137) (lf 1117015867118911640) (lf 102265185058846) (lf 88521223381137)) (node (lf 1450033) (lf 16175145129) (lf 1450033) (lf 1450033))) (node (node (lf 7600842263877932630150) (lf 1630279) (lf 16712114409) (lf 7600842263877932630150)) (node (lf 102815008776339) (lf 132505178595533) (lf 3375457) (lf 102815008776339)) (node (lf 11342766215) (lf 68725987057749) (lf 1687630) (lf 11342766215)) (node (lf 16308986035) (lf 68727060930637) (lf 16308986035) (lf 16308986035)))) (node (node (node (lf 13356032135) (lf 104465954128038) (lf 1958123) (lf 13356032135)) (node (lf 7748434236364146507923) (lf 120410416455883) (lf 3350935) (lf 7748434236364146507923)) (node (lf 8117414155484147122316) (lf 16309248211) (lf 3506545) (lf 8117414155484147122316)) (node (lf 129204227498123) (lf 8265136760400524181660) (lf 136355548954736) (lf 129204227498123))) (node (node (lf 13624500363) (lf 103916399648939) (lf 1990771) (lf 13624500363)) (node (lf 10671546515) (lf 14027432139) (lf 3211559) (lf 10671546515)) (node (lf 53328528793629) (lf 14094483606) (lf 85772107743256) (lf 53328528793629)) (node (lf 15906250925) (lf 16040878279) (lf 15906250925) (lf 15906250925))) (node (node (lf 87420906365063) (lf 1135011022429913260) (lf 136905641320661) (lf 87420906365063)) (node (lf 32437673615379) (lf 1071971074416656582) (lf 3408207) (lf 32437673615379)) (node (lf 1008894837821505688) (lf 1558296054712582170) (lf 123155906297886) (lf 1008894837821505688)) (node (lf 97318524526737) (lf 1117024664621220008) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 6493974569610265067656) (lf 1695943) (lf 1711436585663037532) (lf 6493974569610265067656)) (node (lf 120409073901723) (lf 132506252353743) (lf 3514795) (lf 120409073901723)) (node (lf 3288670247) (lf 123709890977997) (lf 1966192) (lf 3288670247)) (node (lf 1482805) (lf 132507057873101) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 139104396091597) (lf 1204359)) (node (lf 7674638256168252833928) (lf 7047028807) (lf 139104597410012) (lf 7674638256168252833928)) (node (lf 8043618172539944263818) (lf 132505178579089) (lf 3359083) (lf 8043618172539944263818)) (node (lf 12416589993) (lf 139103053766861) (lf 123159127523406) (lf 12416589993))) (node (node (lf 1812045835) (lf 12416622745) (lf 16040714415) (lf 1812045835)) (node (lf 1237015) (lf 129206375243915) (lf 3178765) (lf 1237015)) (node (lf 1288047087694594062) (lf 1744981) (lf 3391869) (lf 1288047087694594062)) (node (lf 837765199746654346) (lf 193520556802128) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 95118293082253) (lf 855786745484361882) (lf 134706483716307) (lf 95118293082253)) (node (lf 1237127) (lf 15906513101) (lf 3522863) (lf 1237127)) (node (lf 53328528777241) (lf 2040033) (lf 113260167282716) (lf 53328528777241)) (node (lf 1360113478899417126) (lf 127558517047462) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 113810124955787) (lf 1564831) (lf 139104933028053) (lf 113810124955787)) (node (lf 102815008792731) (lf 1712209) (lf 3342675) (lf 102815008792731)) (node (lf 1482921) (lf 120960977551514) (lf 1425454) (lf 1482921)) (node (lf 797232803100295312) (lf 1630361895557480490) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 2617434119) (lf 16443154581) (lf 1080994218401956012) (lf 2617434119)) (node (lf 10403094675) (lf 15638077641) (lf 1139544861982818492) (lf 10403094675)) (node (lf 121506840682651) (lf 132506252353681) (lf 3539307) (lf 121506840682651)) (node (lf 15637881001) (lf 123709890928797) (lf 131956025983066) (lf 15637881001))) (node (node (lf 11476770955) (lf 1116994424494424216) (lf 1657386792527724592) (lf 11476770955)) (node (lf 10268893331) (lf 129207314768011) (lf 3408159) (lf 10268893331)) (node (lf 855771900802187414) (lf 1810645) (lf 85771570872336) (lf 855771900802187414)) (node (lf 1417261) (lf 15101305041) (lf 1417261) (lf 1417261))) (node (node (lf 43432789811215) (lf 139100906021045) (lf 134156727894226) (lf 43432789811215)) (node (lf 12416393365) (lf 15906480269) (lf 3473723) (lf 12416393365)) (node (lf 88521357631633) (lf 2039961) (lf 131951865233436) (lf 88521357631633)) (node (lf 96218744414351) (lf 1621361843598065704) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 113811198697607) (lf 1745097) (lf 1135043461982617780) (lf 113811198697607)) (node (lf 102814874558603) (lf 62127843434513) (lf 3490139) (lf 102814874558603)) (node (lf 161630893957126) (lf 53332555816989) (lf 123157785346106) (lf 161630893957126)) (node (lf 12550840499) (lf 1071985919098699946) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 11208351879) (lf 12819259559) (lf 1974511) (lf 11208351879)) (node (lf 12013756563) (lf 15638012041) (lf 3187075) (lf 12013756563)) (node (lf 8117288054694580748428) (lf 14698586323) (lf 3408241) (lf 8117288054694580748428)) (node (lf 58827831894059) (lf 139103053717661) (lf 138553498501216) (lf 58827831894059))) (node (node (lf 13624270987) (lf 1414163272303001626) (lf 1085498367919587504) (lf 13624270987)) (node (lf 10268893319) (lf 1053962173263995018) (lf 3178789) (lf 10268893319)) (node (lf 1318945) (lf 1728711) (lf 123154966773776) (lf 1318945)) (node (lf 11611234445) (lf 23757471843) (lf 11611234445) (lf 11611234445))) (node (node (lf 87420906365067) (lf 139100905971869) (lf 133605831098546) (lf 87420906365067)) (node (lf 32437673631771) (lf 1504246261309063182) (lf 3342661) (lf 32437673631771)) (node (lf 123705863938201) (lf 1794139) (lf 1294366) (lf 123705863938201)) (node (lf 62125695688749) (lf 16712016073) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 1187857) (lf 179225227747334) (lf 16712016057) (lf 1187857)) (node (lf 120407194820755) (lf 114912858316945) (lf 3408225) (lf 120407194820755)) (node (lf 11745419399) (lf 68725987057741) (lf 1785946) (lf 11745419399)) (node (lf 16308920467) (lf 68727060930605) (lf 16308920467) (lf 16308920467)))) (node (node (node (lf 84122371432583) (lf 104465954128022) (lf 16040943823) (lf 84122371432583)) (node (lf 86321931657363) (lf 129206509478091) (lf 3482023) (lf 86321931657363)) (node (lf 8117414157133615890572) (lf 14698569875) (lf 3252619) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 9298167940976811344028) (lf 138554572243056) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 103916399648923) (lf 7852679251) (lf 7453250302387237781643)) (node (lf 1237139) (lf 14832738507) (lf 3359023) (lf 1237139)) (node (lf 18144022437905) (lf 1843413) (lf 1245208) (lf 18144022437905)) (node (lf 12684992653) (lf 16040878247) (lf 12684992653) (lf 12684992653))) (node (node (lf 96216999387271) (lf 1564859) (lf 136905641320629) (lf 96216999387271)) (node (lf 32437673615371) (lf 936862535504150670) (lf 3457359) (lf 32437673615371)) (node (lf 1008894837821472912) (lf 1558295504352788506) (lf 128653464518686) (lf 1008894837821472912)) (node (lf 97318524493969) (lf 1925227) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 7674566190327676371080) (lf 13893165191) (lf 1711436585663037500) (lf 7674566190327676371080)) (node (lf 120409073868947) (lf 123709085573265) (lf 3539297) (lf 120409073868947)) (node (lf 11879653543) (lf 139103322218715) (lf 1982578) (lf 11879653543)) (node (lf 4094074931) (lf 132507057873069) (lf 4094074931) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168629981db0acd 0x12b22d1c28d04e5 0x38409244ad8a56 0x169e01a80728b4b) (w 0x9ca2d4c3b90785 0x14ac25f45ab869a 0x16b625684f4897f 0xd82265c52b0995)) (q (w 0x6141ee45af8552 0x168e15e85a28b63 0xbec13945b385c6 0x128c25a42fb85ee) (w 0x145625f8514896b 0x16d6261851b0961 0xb922dbc0e1024d 0x65c0e445b38b66))) (q (q (w 0x7e60fc800a8b73 0x7b425b85210991 0x31409a41ed82c6 0x826104846e896f) (w 0x1222264c5b5024d 0x160a290c1b50372 0x16ee2bb857906fe 0x168a2dec3fb0869)) (q (w 0xd941d985bf8652 0x5e41e245c186ce 0x171622d84528b87 0x171e293852909ed) (w 0x13ea2e4c0b3025d 0x146c26f45cb89fa 0x129426d82d889bf 0x13f427044a589ea)))) (q (q (q (w 0xeaa2e6c4c509c3 0x14ac27445cf8b5a 0x13422e8c4f509d3 0x14a426645d38942) (w 0x13ba2eac4af099b 0x13a429245d38ba6 0x176613e82dc8baf 0x176e1c8838d04e5)) (q (w 0x130a2d5c3430b55 0x2408244c3893e 0x128c2634105820e 0x131e0bc8224820f) (w 0x9ca2eec4250925 0x14a429345df870e 0x128625084b28a4f 0x12760b1849d0975))) (q (q (w 0x13d2259c035048d 0x2a25dc1cb097e 0xfaa25fc57500ce 0x14ac26d45e18772) (w 0x13aa2f1c4f509b7 0x137c25845e58a52 0xb7401b80728bcf 0xaac1b045e985c6)) (q (w 0x5e421283c88bd7 0x17be0bc81d28bdb 0x12440bf81850875 0xa34149843a8be3) (w 0x127e24f85188be7 0x146601d83ed0775 0x152c2cb83730b19 0x6d40e083ec8b2f))))) (q (q (q (q (w 0x17de16384128beb 0x8e2283c52b0a0d 0x10b2295c24b032e 0xaf415b442d8a2a) (w 0xbc01a807c8bf3 0x17f60a6812e8bf7 0xafc15a45ff8166 0x1c4300c36506d2)) (q (w 0x804103824280e3 0x18160cb81cc8c07 0xa303c0f70015 0x145a24ac497092a) (w 0x6cc0d644978a4e 0x145e29484c0835b 0x134a17cc2f904e5 0x132c29244a38946))) (q (q (w 0x1826036813289a7 0xfba305c2a905c9 0xfaa306c035006e 0xfec243460f87f6) (w 0x177e1c185de8c23 0x146c285461386c2 0x121a30bc4cf0c2b 0xf9230cc48d041a)) (q (w 0x185c11c461b832e 0x14a4284461787ca 0x145628a81c88c3b 0x120a284c5170a11) (w 0xc741b4451787e6 0x18861f9842e8c3f 0xb92216c42d0395 0x1762311c42304fa)))) (q (q (q (w 0xdf413945d98846 0x189e12585448c4b 0xa34314c32f04e5 0x1b425f462b858a) (w 0xcc413944bf8aea 0xcfc1a282728c5b 0x9fe13f833c8c5f 0x8ba318c28904e5)) (q (w 0x65c2b4463382ca 0xdee1bd86248c6b 0x11ba312c515085d 0x18e62428637841a) (w 0x4c2184c30904e5 0x7d4112463b80ae 0x18fe0fa82468c7b 0xe82320c331090d))) (q (q (w 0xeb21cfc39f04e2 0x13f428e43a185e2 0xe1c15183668a3b 0x1916199844e8c87) (w 0x191e20f82a905b9 0x1782324c2890679 0x16b41d445e1883a 0xda415f83648c97)) (q (w 0x25c11f81008c9b 0x14a629484ae8c9f 0x8e2328c3b9089d 0xec15a46538baa) (w 0x104215ac36506c2 0x178c1d346558596 0xf8232bc2eb05ae 0xf4421d465987e6)))))) (q (q (q (q (q (w 0x13ae29484ea8cb7 0x14a61a9835104e5 0xd72184c3030611 0x195232ec29b01b2) (w 0x195621d8435037a 0x13b6285851b09d9 0x49c285c5ad0759 0x197e12f84928b5b)) (q (w 0x17a2330c27d0679 0xea2331c2e3002e 0xfa2332c35b0ba2 0x147427d46678802) (w 0x14760fa845089f7 0xf12334c50b0249 0x88a335c17307aa 0x9aa0b8c1710456))) (q (q (w 0x112410e426b89ae 0x135e12582368893 0x19b61ec81730789 0x1142337c3370785) (w 0xf2a338c45f03e2 0x16c41e546738502 0x116c24345b18786 0x18f612f863c8ceb)) (q (w 0xd7233bc0e10475 0x2e41aa467981c2 0x814237467b867a 0xeaa33ec44f08ae) (w 0xeb22f1c2d70bc6 0x13f427744a5894a 0xfa401e82b289df 0xe3424344fd87d6)))) (q (q (q (w 0x6d40d3438d88c2 0x134c240467f847a 0x1a0e1e884348d03 0x18e2342c04f024d) (w 0x2d40b846398666 0x5c624d8002816b 0x58a001c4990005 0x146c25441638972)) (q (w 0x58e29181628933 0xa24dc51f0a01 0x13cc27240038a26 0x5c626a81708953) (w 0x9ca25cc0390a31 0x5ec1e544d58652 0x13ce2f284dc89cb 0x6aa26bc0db09ad))) (q (q (w 0x14061238243036a 0xf92289c0090132 0xcac32242338466 0x114419684568a33) (w 0x146e2f38126865b 0x105c24942db85b6 0xb7401b82b68a3f 0x6f420842b785c6)) (q (w 0xd7a291c4350876 0x704207464589d6 0x175c1ae46878916 0x92c1b980db0906) (w 0x1a2e062812e8d13 0x292346c3b508ad 0x45c08d808d0416 0x5641d9408d825e))))) (q (q (q (q (w 0x6aa0acc393060a 0xc4c229420b806a 0x146c16b468f83d6 0x1a4602782ef0a37) (w 0x1a360f583130d19 0x1952349c13f0d21 0xc741b0465587a2 0xf540dd81e68d2b)) (q (w 0x101c21a8439091a 0x31c0054407882e 0xcf234cc0bf0d2f 0xa0c19e469b8642) (w 0x12042eb835a8d3b 0x104a240c24b01b6 0x13f234fc3ef0372 0x99c28f46a187f6))) (q (q (w 0x1a9602e81328d47 0x181a240c3730901 0x1074249460781f6 0x10fc34084d68d4f) (w 0x121a21fc373088a 0x1232222c4670d0e 0x6419e4467841a 0x1a1e15f83e88d03)) (q (w 0x9ca354c29b06b1 0x19021cbc3970732 0xfcc23e4641865e 0x105c1e983c28d57) (w 0x9ec1e146ad84f6 0x139614184e48d5f 0x19f22d4c41d0b51 0x99c2e446b18772)))) (q (q (q (w 0x1ace1dc83e88b93 0xc6422746b5883a 0xf2235cc3310d6f 0x118435b46bb82e6) (w 0x7c423184508d6f 0x2a35fc16b0d7b 0x124411146c181da 0xff415183e88d87)) (q (w 0xc7c078800a8d8b 0x1fa363c36106ce 0x10542de46c98586 0x1b2e063869c8b7b) (w 0xf2224ec49d0a09 0x9ec1e986490436 0xa4c2d44505882e 0x97c12346cd84f6))) (q (q (w 0x5ec11246cf83ea 0x1b4e15783668da3 0xa2e1e5828b0789 0x1b5612382530355) (w 0xee435982bf09f9 0x4962e781248daf 0x1b6614682930b79 0xeca36dc097043d)) (q (w 0x26c28946dd8612 0x144e19f86dc8137 0x9b420b83d30a45 0x1b7e0fa821c8a47) (w 0x179c16b46e184be 0xe241c282728bcf 0x1b8e3658606870b 0x1b9620e82670925))))))) (q (q (q (q (q (q (w 0x92c1d585c70905 0x8040fd45c786f2 0x5ec100c2250446 0x13e41d646e78182) (w 0x1952374c2d709be 0xa8c1394655882e 0x1bb61fe83e88dd7 0x1bbe1a5834104e5)) (q (w 0xd92357c3d70d5d 0x8a423c46f181da 0xa8c33346f388d2 0x1bd60f982248ccf) (w 0x5aa37bc5d306b5 0x123237cc25704b2 0xc8c22b440b8816 0xb2c16083608df7))) (q (q (w 0x1bfe16282728dfb 0x1c060fa825f0485 0xf0a381c3fd04e5 0x2a382c42304fa) (w 0x1114139470780b6 0x1c2627d842e888b 0x4aa385c38506cd 0xd4170470d81c2)) (q (w 0x1c3e20f82ad07de 0x1bb620f829f0dd9 0x18a2388c26f0739 0xa4c2d84713857e) (w 0xc6422e844e8e2b 0x176416084348e2f 0x1bbc17a841907a2 0x1c6e14f82dc8e33)))) (q (q (q (w 0x9ca17cc2f505f1 0x1c761fd86d90c82 0xeb238fc27d056d 0x9ca27dc42b09f6) (w 0x5ec3394721862e 0x1bc619186f08ce7 0x1c8e0bd82810791 0x1982392c3290649)) (q (w 0xf0a393c0990126 0x8b423c47158e2a 0xb9c334472987b2 0x1cb605d812e8e57) (w 0x174c11c472f84ce 0xa2436c82b68ba7 0x138428646d984da 0x9cc165843489c3))) (q (q (w 0x1b6620c86d88e63 0x11b623c833108d9 0x1c2617887090741 0x1cce149818b07b9) (w 0xfba2d8c3b90b61 0x92c24147358772 0x37406f81708907 0xe4c1c782728e6f)) (q (w 0x1cee1dc86b88e73 0x74a39ec2030915 0xd820d6c1d1035a 0x47a0e8c3670132) (w 0x1a7a047c11b011e 0x14aa0e9c6b30772 0x364093469f81b6 0x1cfe13c82728d67))))) (q (q (q (q (w 0x145a3a0c1490a81 0x134e125852b09a6 0x72a295c5df06c9 0x54005474382da) (w 0x65c28a4745812a 0xaf418845158c42 0x9cc19783648e8f 0x2f407b81348e93)) (q (w 0x1d3604a800a8e97 0xda41b3832b0dfd 0x17e62fc82e28dff 0x115a2dfc5bf05c5) (w 0x19343a4474f863a 0x1d460bc82228e93 0xf923a9c32904fd 0xa4c1e445098a12))) (q (q (w 0x1d2632487488eab 0xe723abc27d0795 0x1d6624584890596 0x198225bc267096d) (w 0x16fe13e86230b7e 0x90a3adc27d0791 0x3043a646d58daa 0x1d361338223043a)) (q (w 0x1c0a3aec3d10789 0xb041f747038be6 0x154298475f87d6 0x13429a476180a2) (w 0x13ea3b1c7610ab2 0xbac37444fb85d6 0x155c0a185328dd3 0xde41d447658af2)))) (q (q (q (w 0x10541ff83ea8ecf 0x1c5e38b827287ff 0x1da62ba80550aad 0x8223b5c0f90489) (w 0x2a3b6c451065a 0xb1c208476f80d6 0x1dba208c4370876 0x3e4005406580ca)) (q (w 0xee41e5476f81ea 0x1dce1dc83c48ee3 0xeea3bac0970449 0x1dde1e483c7083a) (w 0x1de617682f10b11 0x1dee1b6836f0aa1 0x8ba3bec31d0211 0x150a0b0c161068e))) (q (q (w 0xb5a117c56f06de 0xfec21b456f89b6 0xb5614d82d48eff 0x1cb23c0c29b05ad) (w 0x3d4396478381c6 0x30c03581348e5b 0xc7c038874a8f0b 0x67c07e87850016)) (q (w 0x5dc11240718342 0x1c1623b87048343 0x1d2e02b805d0015 0xf223c2c0fd0489) (w 0x1d409a4787883a 0x15241bc85908f13 0xd412245918ef6 0x90a3bdc0f90262)))))) (q (q (q (q (q (w 0x1d163bd81310e8a 0x165a207c2cb081d 0x103c24545918b22 0xc2c139440f8912) (w 0x177c1ce4305860a 0xccc1cb82c50bb6 0x165e17583aa8617 0xc2613783090a45)) (q (w 0x119e1fd84670c21 0xc2e244830b0919 0x12261e88417086d 0x10e2291c0db0ded) (w 0xec0804611882e 0x1dee20b843a8def 0x9ca3c5c29b06b9 0x95c245478d861a))) (q (q (w 0x1e3e16086ee84af 0xf721c3c387090d 0x11de23b818f0526 0x156a1f1c19707c5) (w 0x19ac0b5479186da 0x1ad41f781d30372 0x15023c9c3b9083a 0x1a240e181c1023a)) (q (w 0x1e562b283f10826 0x7dc3cbc2830015 0xc840054799807a 0x1e6422b879b8506) (w 0x1d223ccc3b9007a 0xc6c3cb8097012a 0x9ec139832d055e 0xee420e87990ebe)))) (q (q (q (w 0x1e540fa85548f2f 0x14641f5816b07fe 0x10743af8273065a 0x19ac20945558772) (w 0x119419a855502ca 0xec18c86b7089e 0x9cc3cb855b0566 0x1e641f5875f04f6)) (q (w 0x9f41dc841d0532 0x113c23287928567 0xee413883190d6e 0x100419b867c866b) (w 0xacc35a833504e6 0x75404042b38772 0x71e0e681c70ec6 0xb64177843b0ac1))) (q (q (w 0xcd604085310ec2 0x2a13dc27b0565 0x11d41e2801d03ee 0xee422b827b083a) (w 0x1e6c227401d8f36 0x178200ec3b9003a 0x19b40b584030a42 0x107422d845103e2)) (q (w 0x1e3c1f742b38772 0x740ce841d07d6 0x19b40b583b904f6 0xee420e827b03e2) (w 0x14863af8630889f 0x60c19a85cd038d 0x5ac2fb855302fe 0x6540dc81a3005e))))) (q (q (q (q (w 0x14820c1c16d0ab2 0xee4227832d083a 0x9f413a8182838f 0xf1401e86b50c1a) (w 0x71c0ce816b07b2 0x114422f82b3003a 0x10741dc827b089e 0xf641e2817f0e06)) (q (w 0xf40ce86b502d6 0x1144196845f038e 0x107413d801d089e 0xf4c139401d8772) (w 0x9b40e9418387fa 0x117c231818307ba 0x5ac0f88451065a 0x61401e819d0d6a))) (q (q (w 0x16a41dc841d0796 0x97c0d341c7803a 0x2a13dc179043e 0xf2c0fb82b382f6) (w 0x113e1908456866b 0xee420e81c7066a 0xf2c0e382b3003a 0x71e00e83b9083a)) (q (w 0xf2c0c284030d7d 0x71c1f5801d0b52 0x10b2201c41d0772 0x204298876303b6) (w 0xf3419a860d055a 0x741e5816d0b52 0x71c1f583f107de 0x5e42a9841d0772)))) (q (q (q (w 0xa3c14b846f08a2 0xf2c0c283dd04de 0x5a42b0801d0b52 0x1d7c20981c3037a) (w 0xee40e383eb0806 0xf5c38b4179883a 0x71c3af801d0b52 0x5e60bc83b9083a)) (q (w 0x60c0b581f10659 0xf2c0c2817907fe 0x71c1f5801d0b52 0x124a00ec41d0772) (w 0x1dd439741798846 0xa941b141c78176 0x1084249428f86fa 0xcd61368528855b))) (q (q (w 0x1c0a00ec01d0ac5 0xd8e20884790662 0x17021bec76f096d 0xbac1d643818702) (w 0x122c163862c8797 0xc2e146862b0616 0xeca1ffc34506f5 0x1054362440382a6)) (q (w 0x108620b86828823 0x1cb2216c2630f09 0x107c38d445f84c6 0x1c613480708917) (w 0x1bd2290c4150efd 0x108c3ab455384be 0x68606381a08aab 0x1b9a2adc28d0db1)))))))) (q (q (q (q (q (q (q (w 0x9ec1104563800e 0x586068816084f7 0x1c7a0d0c2650341 0x108c2df45c18846) (w 0x74e20e81d28b7f 0x1b5a21fc24b087d 0x10742d845f7883a 0xcb423784508b63)) (q (w 0x18c600a86808c5b 0x40600280070201 0x17be21282650bdd 0x1cba336c29b0d11) (w 0x3a42bb467d81c6 0x1a0e0a385448d03 0x1a261e2828b07b9 0x1afe05d86db0e5d))) (q (q (w 0xfac1f4803d034d 0xf3e24e83ce87d7 0x11e224ec3bf08a1 0xbbc2c346c5841a) (w 0xa6c1af46d78a6e 0x1b6614d83e686bf 0x48c2f3c29b0bcd 0x1b6e04982428247)) (q (w 0x1232276c4ed07cd 0xe4c31744098812 0x1bd60f7816a8dcf 0x5c2381c4270925) (w 0x3cc1b340ab8156 0x145c24b86208e2f 0x91412886f4892f 0x10741f64621848e)))) (q (q (q (w 0x1c6e0fa824087db 0x7d436f801b043d 0xcf414486288037 0x5c00a82228c53) (w 0x1c7e17784968dbf 0x1bd2396c0bf043d 0x1d5e10f822302e6 0x5aa3b0c0c70445)) (q (w 0x90a3bac229045a 0xf430f477f849e 0x35c2a447858072 0x1e3e09385b70a93) (w 0x14260cb85090b71 0x163230bc1970c2d 0x15223c9c5870536 0x1054307454981c2))) (q (q (w 0x5240a3852c8c1f 0x36c0708540828f 0x7242e682d68a5b 0x1e5618e87488b9b) (w 0xd9430f82930e25 0xcc41044797863a 0x104e16784128663 0x15f23ccc0550e19)) (q (w 0x61c0f445a18b42 0xf8e1f983e28f37 0x18ca3cec1f508a5 0x174c1ae463382d2) (w 0x38402681268ba7 0x1d163a2812e8f3f 0x9ae1bb837504d5 0x9da145c28b04e5))))) (q (q (q (q (w 0x18ea13bc17109b2 0x37c24a437581ca 0x8e42ea812a86ef 0xbce1798528892b) (w 0x197226cc2690bb9 0xd4418244eb89d6 0xb9c21045298766 0x17cc16582728bab)) (q (w 0x3741bb45f38872 0xfec20a843881bb 0xee4230828a86ef 0xcbc2f9428b883a) (w 0x18ee2da81c88be7 0x1e323d0c2650bb9 0x65c11a4307860e 0x1e8e05385a48f1b))) (q (q (w 0xa2a3d2c3b90d79 0xc3421d428b8802 0x11a4207430d87a6 0x3e00780dc87a7) (w 0x1bea06ec0550b6d 0xa6c30d440f83ee 0x56e0ad85288877 0x11a61b6864b0f3d)) (q (w 0x4721b1c363086d 0x6ec2444437805e 0xbac29d44898382 0x4a2294c7790a6a) (w 0x144299453580aa 0xb14188453b8aea 0x186e3c885648623 0xeaa37dc4eb0d65)))) (q (q (q (w 0x12d4359477986d6 0x102612c84088f23 0x151e2c280db0a8d 0x40e00280070205) (w 0x5fe0bf818b0791 0x16160b586f50efd 0x1caa069c0a101a5 0xa0c3c3472b814e)) (q (w 0x1e1e021807e8eff 0x45a3cfc62b022d 0x15120dfc25d037e 0x65c33b47a7827a) (w 0x1ea61b785448cef 0x19e232ec36f0cb9 0x5aa276c19709da 0x1eae0c581b38366))) (q (q (w 0x197409e879109e1 0xa6c06c86908f23 0x4f40a1852e8d23 0x4f43a08530827b) (w 0x6541f88624827b 0x189609d854a8a63 0x11a23a0c5250a2d 0x50429f41438286)) (q (w 0x11a6175850a8283 0x51c29e814b0a5d 0x162c02a86b2828f 0x1124394450b8aa2) (w 0x14f600a863c8893 0xfa359c41d0cbd 0xf0419e4729857e 0x1ba602a86e88f5b)))))) (q (q (q (q (q (w 0x16723d7c27d0e29 0xbb42b7459d88e2 0xa241aa456f89ea 0x8bc2b647b1867a) (w 0x1ece13a867a845f 0x176430882c1056d 0x15b215bc27d0832 0xf1220cc54301b2)) (q (w 0x7220c5c1730316 0xbc42a741c98992 0x3ec09844c98a5e 0x5ec3a6413180ae) (w 0x30435246118016 0x1d2c06281328d4b 0x1ed622683c68e9b 0xcc03a87270015))) (q (q (w 0x1ee607b872e8f6f 0x1f404182910049 0x4bc3db81328523 0x70c20947b7818a) (w 0x1d4613287508827 0x168238dc25f0e35 0x105c33545a1838a 0x1cd620e87348cd7)) (q (w 0x6a2b1c2670ac5 0x10942e1401b84be 0xc3620b830c884b 0x1a921bac14f06e9) (w 0x99c0e345c384ce 0x1afe13386be838f 0x1d5a04ac0950db5 0x98c3a246db84be)))) (q (q (q (w 0x188612f86208e8b 0x182a348c13b0d21 0x99c3a6441f883e 0x1d3639286308c17) (w 0x2a3abc1b902d5 0x4cc01986bf0dbe 0x2a35fc0c5025e 0xd4436e437586ea)) (q (w 0x1456177851486a3 0x4f429b86250ab9 0x48e06c8122827b 0x1452312c4230f5d) (w 0x1df4318451583b6 0x11523bec033000e 0x7dc19e83c10662 0x1df40058321038e))) (q (q (w 0x31409781330066 0x11dc3da82248663 0x2c318817b0506 0x19f409780e50266) (w 0x1afc19880c50d7e 0x115625a87a28663 0x7b425e800102dd 0x6c40ff817d02c6)) (q (w 0x16e433b8239039a 0x13342618001832e 0x58e07084af0962 0x1e2a0b7c1eb0ced) (w 0xdbc2cb817d8ba2 0x1442dc41b181b6 0x1540b180dc83db 0x12f60f9872c83ff))))) (q (q (q (q (w 0x14ca33bc1410aad 0x53c397414b8296 0x1cb615481d08d7f 0x1612397c36d0a2d) (w 0x16123bec24504a6 0x14fa2c2c77d0332 0x1e9c2ab414b8296 0x1e8e13381328efb)) (q (w 0x2b419380c90f61 0xc27384ab062a 0x16dc006808b02e2 0x13fc18984b50b4a) (w 0x3841d283a90cca 0x3621382e48007 0x91a056c0bf0aa5 0x1ea42bb40c983e6))) (q (q (w 0xc9e1c5836482e3 0x15ec2bb835f0ae9 0x12ae011807e86bf 0xb52273c2650e05) (w 0x99415644f389e6 0x99420d8492855b 0x169613385fe8837 0xea4001845509fd)) (q (w 0x816102873c8007 0x115604b809908ad 0x15662af878b0ab1 0x14ca332c5190735) (w 0x12da0a4c5450292 0x5e2216c42d006a 0x1bfc323470384be 0x109c0d6473d8552)))) (q (q (q (w 0x5de132817700de 0x1c3a9832504fd 0x9fe003874c835b 0x11341e484770441) (w 0x113a3a6c5550846 0x7cc36a444f83ee 0x1d4e15283608dab 0xeec00586990d35)) (q (w 0x1d4e3a982b48d37 0xdf40fa80f90965 0x182c3db437d84ce 0xafc2e044b384ce) (w 0x14428a47a78bb2 0x1d1607e87448a2b 0x1ea6138831b0569 0x1b4a033c0670259))) (q (q (w 0x13cc3c540fb81f6 0xa6c0cb85cc89e7 0x160c1f9866c8da7 0x15142bb857b0aea) (w 0x3841ad466d8afa 0x13ce07084f28f5f 0x1a142b381e10a65 0x14b42a285570d3e)) (q (w 0x13c425a84a30b06 0x15dc2bd852d0f16 0xebc1a285f30e72 0x4e42ab43af86d6) (w 0x1ce409cc5450a7e 0x1a162bc8349068a 0xa6c06d824b0ba5 0x17943c585768d3f))))))) (q (q (q (q (q (q (w 0xe9a3d8c5b90982 0x155c17586790ba2 0x15dc2bd829b0afa 0xa6c119878a8ba3) (w 0xe8a119c50709d2 0x17dc1dc82cb0a32 0x9b4137839a8747 0xf9c34683588a33)) (q (w 0x132c14d81970f1a 0xeaa265c50709d2 0x14617680510ade 0x17dc1dc82cb0cc9) (w 0xcc613383308adf 0xe9a332c7a10acd 0xfcc11982eb09ea 0x15d42be857b0af2))) (q (q (w 0x145c2eb878a8467 0x128c0b784508a2f 0x1e2c27684f1076a 0xcc20b7c0e10536) (w 0x8c41a383b10d46 0x105c34283ae89db 0x13b433683a50aea 0x1ec21d2c6e70746)) (q (w 0x1da42bd855701c2 0xdac133841b0ace 0x75428f85750ade 0xe6c16284170be6) (w 0xcc21d7c32f074a 0x15e20a6c231029a 0xebc0a683318ba2 0x15bc1cf836b0aea)))) (q (q (q (w 0xe9428c832f06aa 0x1d042be414d8aee 0x8ce119857b0996 0x8cc1d7c4d90acd) (w 0x19542ba83310aee 0xb141b5856f029a 0x5361d2832f0736 0x4ca119c6a90abd)) (q (w 0x31413384b7021e 0xcc614d8658821f 0x15e20a6c14d0b05 0x1ebc119439b8efa) (w 0xb2c35b839c8467 0x1c421d2c5f70772 0x52c2bc44ed84da 0x161c0b7855c8297))) (q (q (w 0x8da0b7c5930b1a 0xd142ed42378a5a 0x1e3c01480028a33 0x12d4274855906ba) (w 0x14b41d484ff09ea 0xdac2bc86a30736 0x15dc0a68519087a 0xe0a68519074a)) (q (w 0x1414133844702dd 0x106c2b3851f0d5a 0xc1ca836b072e 0x141428f4029829a) (w 0x13a42ba82330626 0x16ac33b83a909ea 0x1a8c1cc836b072e 0x15dc001814d0052))))) (q (q (q (q (w 0x53400183990e3a 0x53428c85788007 0x14bc227874a8053 0x35406d83b5096e) (w 0x1e2c0cb83e700a2 0x13d427485070536 0x195c2be416f8752 0x5bc09b87a30096)) (q (w 0xea205cc29b0172 0x2e41cd852d02fa 0x15d43d085670af6 0xd54001836b0052) (w 0x53428c832f09da 0x15dc0a68519074a 0xa41ca85788053 0x43c3b440b9829a))) (q (q (w 0x15f414d86570096 0x15d42f685670af6 0xdac1aa82930512 0xe5400185ab065e) (w 0x2e40a680290732 0xcbc36683548007 0xe641ca80030b56 0xe2bb814d0052)) (q (w 0x174c014c1970cc9 0x164c2a5879301b6 0xb1421040b9868e 0xd1c197839d0596) (w 0x151c11c410f8006 0x13fc27a84a30996 0xbac2be416f832e 0x8ce1d3817d8aea)))) (q (q (q (w 0xd6a0b7c16f0af5 0x128c29682370d1e 0x136427a84e909fe 0x43c119816f0ace) (w 0xcbc3ac82490172 0x534001834708b6 0x5341cb857706d6 0x5341d280030696)) (q (w 0xd2c1cb8003068e 0x197a001c14d0006 0xc2b480b9882e 0x53613085dc821f) (w 0x166c2b284eb0a15 0x145a0b7c58b0aa2 0x15ec2a2855701b2 0x5be0b785750afa))) (q (q (w 0x117c25980c50da1 0x6ac31984bc8467 0x90c08180390016 0x8cc0b782490e36) (w 0x159c32f849103ea 0xdac0018569029a 0x40e1cf810f0762 0x97c0fa82330271)) (q (w 0xe7c0a683b10206 0xe7c1a480030ad2 0x6540e441038746 0x40e081857682df) (w 0x40a11bc37d0015 0x142081c39f068e 0xc2413942438536 0x15a2130c38f0726)))))) (q (q (q (q (q (w 0x3ac00542938006 0x15ec12185328613 0x31c31e42438aea 0xe4184435582f6) (w 0x17fa184c71b0e02 0xc22073c0e704c6 0xe3e1aa851d0c72 0x15e20a6c14d0ad1)) (q (w 0x17ec2b387650486 0x5ac119879b031a 0x44c34d86e10d9e 0xefc088824d04a2) (w 0xd5432f8309077a 0x5341b5825f03ea 0x40c08785690dce 0xc2b4838f0006))) (q (q (w 0xd54184410f8206 0x44600181030ad2 0x7d43ba81730439 0x934089c16b04be) (w 0x40c2b4811104a2 0x15bc2bb810f0006 0xc37381028007 0xcac199879c8007)) (q (w 0xc36683968207 0x4463668272821f 0x165429b86910ab9 0x5362c6854b0b26) (w 0x5340a382430aed 0xc4c33d4147810e 0x87628c8002829b 0x8ce38080390e35)))) (q (q (q (w 0x8ac0ae81470ae9 0x5ac3708187031a 0x12141278253093a 0x8dc00585670466) (w 0xc1b587a106aa 0xb34162865f03ea 0x87405c8103073a 0xef434d41038526)) (q (w 0x40c0038009089e 0x18ca081c2930cbe 0x68400d81ab0b56 0x954184871b0466) (w 0xa4c0fa81030732 0x8741d241038006 0x40c08781030006 0x93c12981128207))) (q (q (w 0xc841aa800b0466 0x40c149845b0f3a 0x5442a240038006 0x43e14d85088207) (w 0x15ac2b886fb0a85 0x10cc27e41138ada 0xbdc37741478606 0x10c08b41518bb2)) (q (w 0xbac27f83ac8343 0x7540168290843b 0x90e2738566846f 0xb8a148c2ab0c45) (w 0x15416c429380b6 0xb3606b8126858b 0x4a2181c0f30c41 0x11a429a43098c76))))) (q (q (q (q (w 0xe3e18f86608657 0x10840de84170cb5 0xe4e1338178837b 0x21a1ccc2c707d9) (w 0xe760248117019a 0x12921cfc40107d9 0x97c36a43a385d6 0xe7e14f839e874b)) (q (w 0x14fa1d8c0fd06cd 0x17e400643bd827e 0x15e41b98102877f 0xc141d9410386da) (w 0x9a403a43e782a6 0x35416d4075825a 0x9a61b0852b0532 0x10ce07086450b6d))) (q (q (w 0x802223c0f90b09 0x111a060c0070182 0xaf427e444784ce 0x94c205445b87d2) (w 0xcd439c835088d3 0xd461b683a8866b 0x44a242c3d50ef5 0x81c3624113845e)) (q (w 0x59c0b481e8840f 0xb8c14e873e845f 0xeaa14ec2fb05c2 0xdbc1ae43ab85e2) (w 0xf4e0b483d2893b 0x125219ac1570669 0x36c24e449581ae 0xeb424c84f8893b)))) (q (q (q (w 0x1bdc1b2407980f2 0x994263449986c2 0x93c129816a894b 0xb8621182e084a7) (w 0x131e2c780e10ae5 0x1b220a0c1410af1 0x26c30044cb857a 0x1daa04dc00901fe)) (q (w 0x157207fc263034a 0x11a20a0c6770282 0xaf41cc43918722 0x11a620b875c8733) (w 0x68226cc61b0ab9 0x4dc1cd876501de 0x14a436b859489cf 0x4dc03e876489d7))) (q (q (w 0x13f614d851a89db 0x49a284c1530c15 0x1b82285c0e102c6 0xb6228bc22d02e6) (w 0x180c0b542d985de 0xa1c21541818302 0x25c0054285850a 0xb9415e82e28857)) (q (w 0xc8405f833c85cb 0x5c29e451984fa 0x18fc0da81808a3b 0x25400541b584be) (w 0x6d4380409584be 0x97c0fa821f044a 0x197c2118574836b 0x1b6c19c87768a5f))))))))) (q (q (q (q (q (q (q (q (w 0x8b40b283d902e6 0x1d3c18e87ac8a6f 0xa4e14985e88a7b 0x14ca193c3270735) (w 0x4ee2a285570276 0x1dca25ec25f0979 0x38c35f4547883a 0x25611980948a97)) (q (w 0x1d4a2acc25f0b09 0x141be455d8bd6 0x157e1b9869e86fb 0x3022b2c26d0b55) (w 0x241d240c184ce 0xefe21383be874b 0x10b2149c0050525 0x10c40a3442781f2))) (q (q (w 0xe760aa839c828f 0x14da216c74d0cc1 0x18c17044318a2e 0xce41e342e185fe) (w 0x5cc1e2822d0d86 0x1054350433987b2 0x51e17e8146878b 0x2216c27d0859)) (q (w 0xf441b1400181c2 0x3a607485fc86c7 0x145e1ea85f10791 0x14de16680d70ca5) (w 0xd8a2b5c3f30b8d 0xac21b1c4170912 0x1eac21a42b1857a 0x1d7c1fe845b0872)))) (q (q (q (w 0x414016811e857b 0x6fc08c41058216 0x1e3c20c8126837f 0x10d6019810a8833) (w 0x10e609b811b0735 0x72222dc2bd0789 0xb5a244c7630b42 0x162216bc3e109c2)) (q (w 0x2721f0c56100aa 0x118c12b409d815e 0x416082811884af 0xfba0a7c14f0b85) (w 0x1cc2270c3e90eae 0x15e2197c32f0c56 0x135422941498292 0x8160b58463040a))) (q (q (w 0xea41d682e904d5 0x8cc0d5871a84d7 0x5660ac862e8467 0xba61e88417065d) (w 0x15b406c852d0a85 0x24408b40d98a92 0x18ba048c1fb012e 0x187c00141fb8722)) (q (w 0xe4624886ba865f 0xbc427a87670b3d 0x35c16685ad095a 0x129a166c557009a) (w 0x1040e58129001e 0x16b408384b5004e 0x13fc1fb83f500f2 0xe840ed8709009a))))) (q (q (q (q (w 0x153c26485410aa2 0x1dc09e8579059a 0x7dc04984a4801f 0x1061dc8454804f) (w 0x60203bc4110579 0x1c1431940798336 0x110c36c413d81a2 0xa6c2f2861d06b2)) (q (w 0x73408185750982 0xe940d58583027a 0x159c03c857b0776 0x12f4056816d039e) (w 0x4bc0ca80350016 0xd5c21e827f0096 0x322056c263026a 0x84412340c984c6))) (q (q (w 0x4f62388580826b 0x1442bc8181868e 0x15fc2bb829b0206 0x1c7a028c57b026e) (w 0x16041b1857d0b42 0xdac12481bb08e2 0x4d402883b1084e 0x4bc0b285590b06)) (q (w 0x3140da857f04c6 0x5c00580370af6 0x14cc0328567097e 0x32625b80c90e96) (w 0x31412382110db5 0x326064810384c6 0x111c09ac22d0279 0x9fc028800b0b06)))) (q (q (q (w 0x12fc03285670afe 0x582028c74b0a66 0x14409a80658606 0x894111874b03de) (w 0x4bc25b80c90aa6 0x3140da857f04c6 0x32601b800a80a3 0x7bc37a819b00c9)) (q (w 0x31409a822280cb 0x15fc097806504c6 0x98c1118225036a 0x12dc06285530e96) (w 0x17d409a86f480cb 0x2c20e8245006e 0x1942bb827f015a 0x12dc2a982250446))) (q (q (w 0x3140da857f04c6 0x3fc0e083ec80cb 0x12dc01a80370206 0x1e412340ff80ca) (w 0x3fc00584bd03e6 0x12dc1318065002e 0x1bbc1c4811c80cb 0x5841948633014a)) (q (w 0x2c31886df01a2 0x8f40b281b70e96 0x140410581f303de 0xd4056857700e2) (w 0x4bc2bf806500a2 0x98c06284b7036a 0x19620e877080a3 0xdea038c31d0c61)))))) (q (q (q (q (q (w 0x1a1c1e2407986a6 0xfba052c41507f6 0xef2056c3e90a62 0x442068c533066a) (w 0x142c2bd40ff8e76 0x108c39141038aee 0x4d621186728223 0x114a0b0c3d10221)) (q (w 0xb94139831b08ba 0xa0421180150432 0x124c2df811107ae 0x2420cdc0710846) (w 0xb2411081a702d2 0x11dc1a7815f0732 0x16bc18b834704e6 0x1bc00a8101070a))) (q (q (w 0x1c0c323806100da 0x66c1dd841f0e7a 0x4d4140817b000a 0x1be088816107ae) (w 0x1434c842d0359 0x1be0b0806f02f6 0x123a048c22701a5 0x34e12c811f0386)) (q (w 0x4e2080c00502ed 0xf72088c39b0692 0xeca0afc2970322 0xb94139416185e6) (w 0x1e9c366871282ef 0x18ac001827d05ba 0x35c092419b882e 0x5de13e8176824b)))) (q (q (q (w 0x69e0ed84bb0755 0xd9414c836b0bc5 0x1de41b041ad86d2 0x146c256829909ea) (w 0x6b60d680d5024e 0x36006803d077d 0x159a0dbc76f00a1 0x179c29a41c3855a)) (q (w 0x14bc2ab87690aee 0xb9c06287850c46 0x29c2fd8081026e 0x72e01e802f0cca) (w 0xc240e7c51f0b41 0x188c2ab8769027e 0x199410a80a7018a 0x82c01e81cb0a66))) (q (q (w 0x7140ca81a90356 0x15ec0c681650a7e 0x19940b9818f0a8e 0x15d417787808353) (w 0x15dc20b84230afa 0x15ec19d831d0792 0x2e42be41ab8a8e 0x14bc06a829b0d26)) (q (w 0x10f40b185690d9e 0x16e20e5c665009a 0x18e404a8569039e 0x114c0e585770aba) (w 0x12c426184df0356 0x14cc09f804d0252 0x5cc2a3857b014e 0x1406285570cca))))) (q (q (q (q (w 0x5e40be81248357 0x16ec2a28139061a 0x15a423d838b0bbe 0x18e4199809508de) (w 0xc742ae845306d6 0x142ab80a706ae 0x58e0b1870c824b 0x151409c82e70245)) (q (w 0xcc077802d0102 0x58c2b486cf0a5e 0xb62ab843d0cca 0x15da091c4230eb5) (w 0x2c0d58125005a 0x48c06380bf0ed2 0x151c2bd81a9018a 0x854109818f031a))) (q (q (w 0x59c29f80a70cca 0x92c24a402d82e6 0x177c1c285830a8a 0x15dc18e855d052a) (w 0x64c2bd819702c6 0x15a421e80a70a8e 0x19942ab81730dc2 0x49606380bf0016)) (q (w 0xdac2bd84d30b05 0x151424c87350c26 0xc7406a80f10076 0x2c2b487970f0a) (w 0xa2c209808082f3 0xb14328853305ce 0xcec26f857505b2 0xfac306855504ea)))) (q (q (q (w 0x10741dc80650962 0x58c070857b0256 0xf6c2be81790aee 0x2c09283d502be) (w 0x19940e280c7017e 0x15a40b2843d014e 0x155c0b9802d0dc2 0x114c19983648257)) (q (w 0x24e18d81f70126 0xa7404982910d2d 0x50433440938846 0xa4c17382ff0af2) (w 0x108c2ab80a704fa 0x57c28c869682bf 0x14cc049857701c2 0x4ac0258769009a))) (q (q (w 0x15a433281c50aae 0x3140b9802d0dc2 0x8b41338448805b 0x136016833902e6) (w 0x13409187690249 0xb411683d90cca 0x36c2a2402d82e6 0x14ec2d085b8809b)) (q (w 0x196032857e8127 0xd9206dc74f0afd 0x115c2bf412386fe 0x4ae2fb857e824b) (w 0x19420afc5c50afd 0x15fa0b1c6b108ca 0xee433841798bc2 0x63e18e857e831b))))))) (q (q (q (q (q (q (w 0x15fa0c9c1f10afd 0x11442bf41a988c6 0x72e229857e8357 0x11aa0e7c3b90afd) (w 0x7e42bf41ef887a 0x7ce21e83ba83e3 0xc920fcc44d0afd 0x11842bf420b887a)) (q (w 0x84e18c857e8423 0x15fa10ac3230afd 0x112c2bf42198642 0x7d60fa857e844f) (w 0x12e20fbc1f70afd 0x187c2bf423d887a 0x92e33a857e848f 0x15fa140c63d0afd))) (q (q (w 0x1ac42bf428b871a 0xa5e2d4857e852b 0x15fa14ec32d0afd 0x10f42b142bd8d6a) (w 0xb662d8857e859b 0x15fa16ec6b90afd 0x1bc42bf42e58e76 0x80621e820085e3)) (q (w 0x15fa0e9c1d30afd 0x18b42bf42f38eda 0x6e00d857e8607 0x15fa184c6e10afd) (w 0x1e542bf430d8f0a 0xc6e3d2857e8633 0x15fa18ec6bd0afd 0x1cd42bf43218ce2)))) (q (q (q (w 0xc96328857e8647 0x15fa194c44f0afd 0x10f413f432d881e 0xcce1be857e84ff) (w 0x15fa001c0030afd 0x1ea42bf433586aa 0xd5634a857e8677 0x1dda060c43d0181)) (q (w 0x151c2bf4359887a 0xd8e21e846c86c3 0x15fa0dac1b50afd 0x10f43924095812a) (w 0xdee29e857e86d3 0x15fa1bec51d0afd 0xcbc2bf438d8a32 0x95e12b857e865f))) (q (q (w 0x15fa119c2330afd 0x66c2bf4205840a 0x106020857e8337 0x15fa07fc0ff0afd) (w 0x1c42bf4027804e 0xb6016857e80e3 0x15fa0b1c1630afd 0x1e40ad418d831a)) (q (w 0x77c0ee816a80f3 0x3dc18f874882b7 0x77629184d681ef 0x15120efc039086d) (w 0xe862bd85750abe 0x23e047810b0235 0x72a1d4c0cd00fd 0x9721d5c099012e))))) (q (q (q (q (w 0x1342bb43b18376 0x78c0238086809b 0xa26144875483c7 0xee629f86830af1) (w 0xa0402880fd04fd 0x560db8015002e 0x160a028c123064d 0x160a091c57706da)) (q (w 0x11ec34083278c4e 0xef638387648777 0xb7e02d82fb05bd 0xee018803b022d) (w 0x15a20aac1550341 0x3641ad41a1864e 0xec1cd43278b22 0x12ac139403b826e))) (q (q (w 0x16c16f82a10062 0x15ac2c1403185f6 0x15e42bd857d0ad2 0x82c001405b8a8a) (w 0x114394811a8543 0x9c41c482a085bf 0x105437680768713 0x73c37680fe80ef)) (q (w 0xe0e1c18444877f 0xc6c30781b306ed 0x9ea0d9c1cf0cd6 0x5a60b4819305e6) (w 0x176213dc17b00c9 0xcfc2d942f38c56 0x3fa18dc42304fa 0x73c20e83778ebe)))) (q (q (q (w 0xf7413681d2878b 0xc8418e829d0306 0xf415e84e10326 0x6140e7841d078a) (w 0x1c520c1c065052e 0x6aa0c2c1cf083a 0x1074249821708ea 0x5a418141d3839e)) (q (w 0x51c10d82170366 0x73c0e981850a3e 0xddc0c1829700ca 0x3fa032c1cf083a) (w 0xcdc03241478802 0x9e414f827282d3 0x494132867e8307 0x60c0958169091a))) (q (q (w 0x51c14582bd007a 0xf1403281cf0d4e 0xcdc1a38294828f 0x1382032c14700ca) (w 0x10741b0819302e6 0xb940324147839e 0x2a605480aa80cb 0x152c133814f06e9)) (q (w 0xe8424685828157 0x53e16983df032e 0x1e6404985090aad 0xc541fc808b0852) (w 0x96c2548511035e 0x186419485030936 0x1b641af83b5076e 0x185425084ef0af2)))))) (q (q (q (q (q (w 0xaec0b883710986 0x185c2e984cf09a2 0x8c40a782490472 0x160c14d804d0a8a) (w 0xd5c1ef81970742 0xb4c1ab800305a6 0xf9c28f80928117 0x374108855704ce)) (q (w 0xc4c1b5810d0396 0xd7c1ae81eb0af2 0x128c277823b093a 0x143c2868107096a) (w 0x22c1f8843b0c2e 0xd5c02685450536 0xf7c0cb83a10b06 0x1004377404d85a6))) (q (q (w 0xf6411683628117 0x24e1ec817306c2 0x24c0b584050ddd 0x170c25940938116) (w 0xee40a0814b0cfa 0xa14162410d826e 0xdb41dd83cf0aae 0x11fc08e81d703b2)) (q (w 0x1164107842f08fa 0x11e426d849f0a4e 0x13d427c84f7040e 0x171c1d683cd0a8a) (w 0x15d40be810d09f6 0xb1c167857d0bb2 0x15e41fe82cb0582 0x8a41a386ef069e)))) (q (q (q (w 0x1acc2b4809303fa 0x70c0e2847307e2 0x9da045c08b0b06 0x22400882870056) (w 0x1ba419583a30b5a 0x1c2a008c2eb00aa 0x5ec14483170dd6 0x155a015c41d0d96)) (q (w 0x22629f8533027e 0x1e22049c0bf071d 0x38c00480070a96 0x3fa05dc0bb04ce) (w 0x9ea086c1cf0cce 0xca4005411d8506 0x100415e82a7027f 0x53e08e81cf01fe))) (q (q (w 0x8640b4c2dd0529 0x2b42634171839e 0x13ac2d084890ec6 0x62c0c884390102) (w 0xc0c0b5825d028e 0x73c20e860d00ca 0x1062040c01d0ace 0x15d402a81cd0b6a)) (q (w 0x18dc107843903be 0x64c34481ab02da 0x12dc00e808102ce 0xbc197856707fa) (w 0xaf4163870f0c1a 0xf40d1819d034a 0x4740b8800b0072 0x3fc3af819504e2))))) (q (q (q (q (w 0x76032841d039e 0x73c19c832102d5 0x73c07f875f033a 0x4fc0a7801d083a) (w 0x36a00ec1cf023a 0x7418683190856 0x107408e80ff0ebe 0x294233401d839e)) (q (w 0x58c0d48324807b 0xf601e845a8103 0x8d2052c0af0c51 0xd4c39c40ad8492) (w 0x27206dc15702c2 0x48406c411d8432 0x4fe211817681b3 0x8020a3c1210911))) (q (q (w 0x34409d414f8922 0xcc14840d18eca 0xaac179836682af 0x1cb4005415782ae) (w 0x63c1b2416182ae 0x59e00f84ca82c7 0x10ca0b8c1f90d95 0x25410f41778626)) (q (w 0x6e12f81f50036 0x47a04ac6350af5 0x6b2023c04704b2 0x173c2db418385d6) (w 0x2f407b418586da 0x3de0f28484817b 0x3862bb80e10ad1 0x2320c5c34f0279)))) (q (q (q (w 0x5aa046c33f0dce 0x1c2a023c09f008e 0x147c2944191854a 0xd6c27484f5074e) (w 0x15e418985770246 0x1b409780d50c62 0x52406180e9026e 0xa84069412380ba)) (q (w 0x33c0b582270426 0x2d411286cb0182 0x3a407381230446 0x17400383490292) (w 0x4dc061806d002e 0xd24048814880db 0x174061813700da 0xcf2009c2670026))) (q (q (w 0x4c3d1405d86d2 0x1f2009c1370186 0x1d12036c0850592 0xb340978225047e) (w 0x4dc02e817b04ce 0x17614180c3000e 0x4dc13180150265 0xbbc36940158186)) (q (w 0x14cc2be85770af6 0x168402584bf0ad2 0xc03585130ace 0x1a9430481330296) (w 0x4c0618007026e 0x63c00e8267002a 0x1740618283067a 0x14cc0a285448027)))))))) (q (q (q (q (q (q (q (w 0x1760ac8088802b 0x1ae00981110692 0x5043b281670b55 0x4c09b835500d6) (w 0xd340a0407180e2 0x44403886e7070a 0x15941c240718026 0x4c0a0839b00fb)) (q (w 0x4dc1d9408587fe 0x62c0384085810a 0x1c600980850282 0x46c0c381bb02d5) (w 0x2440b54085810e 0x21c05b81e303ca 0x16ac0248137003e 0x4c1a487650736))) (q (q (w 0x1b7c1c881e88123 0x42c04780850376 0x64003800506fa 0x1fc02f8087045e) (w 0x1d941cd8049026e 0x9fc1c480910e66 0xd3c03880070c62 0x7c03f8061010e)) (q (w 0xe6c2d58049026e 0x17e00983490eca 0x1c60a0805d0271 0x1d9202fc01300be) (w 0x4c04480858692 0x2d619f83048123 0x4c048801f0282 0x2dc19e401f80be)))) (q (q (q (w 0x246009806b0282 0xed416b829b0aed 0x12c00b83dd078e 0xec412e806d02ca) (w 0x45c2bd80a107e6 0x4dc105810b003a 0xa341cd801f05ce 0xbec2ba82c9069e)) (q (w 0x1d941a183070afa 0xb1c24380050b06 0x244003805f0c56 0x50405b85ab0506) (w 0xd5200bc01300d6 0x18ac00b801f88e2 0xd0c2d1834f0b02 0x4c035805f0282))) (q (q (w 0x2dc0ba8220802f 0x89c009806b0282 0x45c0678283067a 0x9641aa816b0216) (w 0x5c106863703de 0xe6c0038005026e 0x168c1a7862b016e 0x5041a185ab0592)) (q (w 0x5e009805f00d6 0xda434e406d866a 0x5c38b806d0123 0x18ac05b839b000e) (w 0x1ac0a083430b46 0x6a00bc01300be 0x1c5c141833d0416 0xd0c2d180b7000e))))) (q (q (q (q (w 0x18ac00b811f019e 0x17c2d582c9026e 0x4c03581410736 0x6c00f808e8037) (w 0x16042d182c9002e 0x18ac1a783430b56 0x17c03581410736 0x4e09b80050026)) (q (w 0x50403e839b0d8e 0x1442c140178736 0x6e1cd831f01da 0x2c00fc2a50b55) (w 0x5c0a080130036 0x7e00f81408037 0x1f408c8203037d 0x2c04f831f013a))) (q (q (w 0x5040098137003e 0x1b0200fc47b0736 0x5c00d801f01e2 0xd2400bc0130736) (w 0x4ea00dc01700ba 0x5c00d813900f2 0x18bc147800a802f 0x4c30380bd0026)) (q (w 0x7e00986068037 0x14cc18283ff0805 0x15141a4853f028a 0x6c18b801f0702) (w 0x182c0a5401b826e 0x6c09b80bd0b4a 0x15c005401f802e 0xee40a480b3025a)))) (q (q (q (w 0x4dc05e8013003e 0x5c30380170036 0x62c1dc40178026 0x71c1e081248037) (w 0x2cc09b801b067a 0x42404c80970772 0x1342bd401b802e 0x4dc00d85c8803f)) (q (w 0x24305401b8772 0x6e09b81490036 0x1fc04181890049 0x146055801a804b) (w 0x2a02bc0e500cd 0x15c00981370cfa 0x15e0a580b3026e 0x4dc3c180e300e9))) (q (q (w 0x2cc009800b0026 0x3942e4405d8296 0x52c09b805700ba 0x14fa00dc01b00a2) (w 0x11c40014015802a 0x394022808c80a3 0x4dc3c1800b0692 0xd2400a40458026)) (q (w 0x54022862e802b 0xeca00ac01b04ce 0x1160c081370006 0xd1431782c30049) (w 0x18c1708013026e 0x5c05a8349008a 0x44200ac0150036 0x22200dc01502b2)))))) (q (q (q (q (q (w 0x6e00a801b0692 0xc2c0f581970159 0x5cc3a882210ace 0x5e42bd40458456) (w 0x114106804680af 0x138c1d585830946 0x15ec27982d506da 0xb9c13a813d0082)) (q (w 0x15d42bb85690eca 0x2bc2ab80170af2 0x18ac08f8117069e 0x27c09b85ab0592) (w 0x5400d839b0282 0xb2408b8099067a 0x2bc04f85ab0c56 0x6c1cd8141026e))) (q (q (w 0x62c0a04045802a 0x15a02ec015008f 0x56c2b387690da6 0x10d401c84ed03aa) (w 0x41421c80a1019a 0x15dc2b48141026e 0x1d941cd80430aea 0x128c01482388073)) (q (w 0x15ec1af84f10053 0xe4124814d05b2 0x3842b482e700ba 0x2c1838557002e) (w 0xd343b28013008a 0x16ac163834f0c56 0x15e00a801b0282 0x15ec16a802909c5)))) (q (q (q (w 0x15a401c82bd0492 0x155c07085750aee 0xb1c02b8275027a 0xd3c2d185ab0c56) (w 0x2c00b814105ce 0x4c00a801b008a 0x5400d81410686 0x1d9417b85aa8037)) (q (w 0xa600a801b0282 0xbfc04480db0275 0x6e00a801b0052 0xafc179818b0005) (w 0xa61a1801704e6 0xfc430b80270acd 0x15ec15c829b05a2 0x15dc06a80090082))) (q (q (w 0x15a42c084710aea 0x47c1a787270492 0x9cc0148049022e 0x6c00b8137069a) (w 0x54042809f0686 0x159a013c0150222 0xea2014c61703c2 0x4dc21c811f086a)) (q (w 0x14201cc7650736 0x6c01c871305e6 0xd3c2c08017069a 0x4c013800b0086) (w 0x541a487650736 0xfc40ea810e8073 0xc8c168839d0af6 0x15d42b384710006))))) (q (q (q (q (w 0xdc01a8059086a 0x15a400d804b077a 0xd3413980170aee 0x10c1a785810686) (w 0xe6c00980270016 0x10600a83490eca 0xa6c1f880290819 0xec2bd80d505a2)) (q (w 0x15dc001801d02aa 0x15d43b2839b0086 0x3340dd86f908e2 0x1fc04180210196) (w 0xe41248041027e 0x2c13985810086 0xd3c1cd87650ad2 0x9c1a48343069a))) (q (q (w 0x5400b8013026e 0x5600a80710036 0x8c14680370f0d 0x193405283850016) (w 0x3cc0c78163048e 0xe6c0a08013026e 0x47200bc0150eca 0x2c0f880eb013e)) (q (w 0xe6c0a080150026 0x8e2d581408037 0x69401182a70645 0x16aa011c0150036) (w 0xfc1de800305a2 0x3bc00b80090026 0x541cd801b0086 0x15e2013c7650282)))) (q (q (q (w 0x1e0426e85270e5e 0x15f4206802705ce 0x12c011857b0aee 0x160c12882490aea) (w 0xef4001843904aa 0x5c0048013007e 0x1d9400d804301de 0x21a013c39b002a)) (q (w 0x84013830703ca 0x94412680a302d6 0xef4001843909ce 0x5040098137007e) (w 0x540778009002e 0x1d941cd801b0086 0x28412681148013 0x136424b8582804f))) (q (q (w 0x10e402a824904aa 0x15d4001829b0b9a 0x15f43cf80a305f6 0x1fc0ea81e505ce) (w 0x159c0b580210bf6 0x6540cc819f006a 0x8c2bd80170aee 0x3bc3b28043004e)) (q (w 0x540a0839b0036 0x28c3cf4029826e 0x8403f82b105f6 0x28c39f80308043) (w 0x46c08a82df0006 0xdc010816b04a2 0x8c01380290012 0x5c00d80ef0086))))))) (q (q (q (q (q (q (w 0xe6c0a08015026e 0x1c41a480470eca 0x98c07c868a8013 0x5e0048137002a) (w 0x54004845f0015 0x2600b8013026e 0xf2009c4010495 0x192a00ac417039e)) (q (w 0x42a6859306de 0x130c25784cd0226 0x4841cd84190962 0xa6404084e08003) (w 0xc9c1ae83130cd6 0x40e780150b22 0x17942b380d9082e 0x4841cd8419095e))) (q (q (w 0x106c2b380550aee 0x145a000c13d05a6 0xb6c173816b04ea 0xa6c3c082570812) (w 0xb4c00a85710006 0x12c426f84170926 0x79429c4017824e 0xb1417382ed090a)) (q (w 0x5ac1ea839104ea 0x164c00182570812 0x12c426f801703fe 0x5424980e1024e) (w 0x4f400082d3082e 0x620d856700aa 0x15e427a83510b05 0x560ff857a8007)))) (q (q (q (w 0x38409384ad0005 0x106c2b380550002 0x159a000c5770012 0x1942b4841b002a) (w 0x982001c001027a 0x44418783b3072a 0x194001813701a2 0x15dc0008121027a)) (q (w 0xadc03d86628003 0x105c18d855504fa 0x1e9c36e400385fa 0xe17e833f0006) (w 0xe42000c0010ae9 0x704320401587aa 0xbd417c830b040a 0x101c030800a802f))) (q (q (w 0x5c2e0829305c6 0x156c00a819b077e 0x105c249827d071a 0x409e81210836) (w 0x1a400685ee802b 0x19ea006c1010016 0x9c414c804b02ee 0x17042ec82e304da)) (q (w 0x5c4110401784fa 0x79c03986990c66 0xa4c159817f00f6 0xc1a48513056e) (w 0xefc20b82fd0636 0xe0cd838d04fa 0x160c29981430af1 0x159c00180170602))))) (q (q (q (q (w 0x48413e838d001a 0x5400083bf082e 0x242bb8569027a 0x13d41e585788003) (w 0x3742bd84ad00ca 0x15a42bb866503fe 0x42be813d0aea 0xb8c39585788007)) (q (w 0x142c025831b0b7e 0x9f431281cf0af6 0x15dc09e86650846 0xc000856901c2) (w 0x107408680018012 0x73c0c781688007 0xe09e80010006 0x3c41b281910e41))) (q (q (w 0x56049800a801b 0x40ab81f3026a 0x55c00a40178006 0x1ecc1344015826a) (w 0x159c2ef80550676 0x105c249841b0a0a 0x1a64330401b831e 0x2a010c157031e)) (q (w 0x9e17880238aba 0x1924053864b0a69 0x1b2c013836b070a 0xe2c0134029831e) (w 0x14dc2a24031831e 0x4f400d80290342 0x15a40cb85790002 0x1da42ba80030af6)))) (q (q (q (w 0x6b200dc6650242 0x4f400d817d031e 0x1da42ba85790002 0x8400486650242) (w 0x88200dc001027a 0x96c05f837b0c66 0x12341a484990c9e 0x157437e80310c32)) (q (w 0x63c0b182b50d96 0x4f400d800306fe 0x882014c1210002 0x7dc1d5837b0412) (w 0x157401384990d32 0x1b2c1ff833b02c6 0x6c0018029031e 0xe0908001027a))) (q (q (w 0x40018021002e 0x3541b380e08003 0x5e1a083068007 0x6f407b86f302d5) (w 0x3fa00bc01707a2 0x6e0c681cf00ee 0x8615681f30849 0x1cdc05480530251)) (q (w 0x4c377402781be 0xa61a582e88027 0xd9c018c2a30ddd 0x5ec3bf40378052) (w 0x177c19b82688073 0xf0c20b86af04ea 0x11d420083868077 0xc40e8403d8dde)))))) (q (q (q (q (q (w 0x1bf42ea81ac8063 0x106c2b386ef00aa 0xa8c07f403f831e 0x73c19c832109c2) (w 0x199c3774041883a 0x11040ee4043883a 0x4fa022c48106e6 0x120a023c34b0682)) (q (w 0x169a024c3f306f2 0x7142804051838a 0x15e0e283a480a7 0x8ca02cc1c50135) (w 0x71405d405d838a 0x86010856680bf 0x11a022c43f0089 0x9bc1c140618096))) (q (q (w 0x19e0ed81ec80c7 0x155a031c27100c5 0x1ae1c980698002 0xa7c1cf815100a1) (w 0x1bc12186ef008e 0xbcc0b0405180d6 0x1b6035806f0552 0x12c24582e70309)) (q (w 0x15dc377804704fa 0x15a42ab85790b06 0x146036805100d6 0x144036c34700d5) (w 0x16d430240518012 0x12c070816d024e 0x7cc02380150aaa 0x15ec2b4806b0486)))) (q (q (q (w 0x15141b582f0802b 0x141c29280490d56 0x72c2c1845907c6 0xcb410a83b502be) (w 0x1bc0ab800b03ee 0x15dc030850a808f 0x15ec2bc8015008e 0x14403585690afa)) (q (w 0x2403685570486 0x5438c806a802b 0x190c37740158726 0xf401c800b047a) (w 0x1074045831f0086 0x400a8575035a 0xf407085ac807b 0x94299403d8af2))) (q (q (w 0x1c2c37f800f02ba 0x8f401a802f04da 0x22c1f483ed0dde 0x2c157841d069e) (w 0x35c0158544801f 0xc7c00785ad01aa 0x160c0c28577035a 0x5f43b48001007a)) (q (w 0x15a42ab85750af2 0x4aa007c0150386 0x54009808b0082 0x960c781828027) (w 0x4c2c181850aee 0x15e40be87690002 0x15a42be85570aea 0x3e00780150386))))) (q (q (q (q (w 0x7240a38033046d 0xa940ae800306ce 0xc7c04a800b001a 0x15e43b4857d0306) (w 0x9cc2ef80150aea 0x155c000800f00c6 0x1394063814e801b 0x60c18f800d02f6)) (q (w 0xd3c19c87690aea 0x15e4332857d0696 0x7cc2ab8001002a 0x13f42bb4001801e) (w 0x3600a857501c2 0x461f9801109f5 0x1da400680010b06 0x15e42bd817d0cca))) (q (q (w 0x3c2be85570aea 0x940064001802a 0x15e42bd817d0ed2 0x54007857d0aea) (w 0x62ab86650002 0xc7c064400f875e 0x177c25b852b06ce 0x14ec2e640138c0e)) (q (w 0xa6c2a280ab0b42 0x25400985770362 0x15a413386a70af6 0xd2c00a817d0aea) (w 0x14cc1b581a68027 0x1d2c02580fb02da 0x2f425b800b0402 0xb3406282670c0e)))) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1080987068354773024),(1,990902981178417179),(4,33),(6,65893319839721852716179470),(7,1080987068353855520),(8,309519165923789306370529165343),(9,42041886280956713520781233273761554464),(10,1695930),(11,139104932995217),(13,136905372819570),(14,15771811954),(15,70727916345067194701799471),(16,15570198574),(17,8634067138824708964486),(18,4766908530816266740859792194396192),(19,1012721393246394804471865761817),(20,16712081629),(22,792726453351538802),(24,1121525514597261459),(27,1121528814138777754),(28,15772483719),(29,344407132434008574596268099199400300240910),(31,616566985424938526281459564575),(34,563013181447299101),(38,47152313304554536801099823),(41,70729171052474813538975791),(43,9335106446424510980143),(44,70730241049206080897441839),(45,623994323983093671377293148192),(46,8633923006041896665135),(47,927828944950026287),(50,129207717544050),(51,91278068826993755846729745),(52,16644522142),(69,16712048875),(72,981867191937851507),(74,128655343083563),(85,10671595665),(92,1974459),(129,579421829048850352967275241486),(131,3547439),(152,8080529676185585721483),(158,2031731),(160,123155906756641),(183,51683349887643250088689678),(190,131955220553809),(194,309514329630138465305336471566),(199,14698569842),(213,134155586650226),(214,542281209391555010140188172302),(218,102814673191026),(219,12550660230),(249,15705333875),(250,12550824050),(253,139103321940141),(256,7010600508809853157491),(270,1945617167941230624),(286,8781713153402778771571),(297,139100906021032),(309,15054128499941815476256),(320,102815478497394),(334,124259109585010),(345,11208376458),(358,102265252798579),(388,102816686588018),(392,8265136755452319170704),(396,120406859235442),(408,109412398870107956041179215),(409,102815008645234),(410,12550463602),(428,127556637737075),(459,139103053611165),(460,129206643695786),(485,1585329197751590944),(489,9335174029561348718773),(496,8855364983772758269967),(511,15101305051),(517,1139531665762648237),(528,136905372827856),(536,16711639209),(564,136905372745894),(571,16108036281),(592,3514655),(598,3383583),(602,3547423),(603,10671571086),(650,37783101309046414865981457),(655,1974462),(656,1139543212648366256),(663,1531982),(666,10551893420373096783894),(669,113259361722383),(684,1139513521337483403),(715,12987016787981905813536),(718,136355548913776),(720,131951059410991),(734,1139543212648366288),(737,87971601719431),(741,3514721),(751,139103053766856),(776,101165741260938),(782,3416427),(795,1135043461982617789),(814,104576031436796394391986205),(815,1949883),(818,46),(823,130857454813395),(849,1974431),(857,1925307),(873,264946674421302480245042307086),(881,120410617405595),(882,1925279),(887,2040012),(929,1360178899908419598),(931,8265082710607321956496),(944,104465954029703),(948,113260301246479),(968,32342344752912628957028366),(988,120407261962387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x8042d0853b0e85 0x13fc02f80ab020e 0xdb402285970a8a 0x542ba856904ce) (w 0x145405585328057 0x15dc012857b00b6 0xb3400985830056 0x3c2b4857502fa)) (q (w 0x4f400080c5002a 0xc62009c5790afa 0x15dc012c18f0dc6 0x19c29980ab009a) (w 0x15ec1e584ff020e 0x15a42ba80c5003a 0x3c0098001002a 0x3e06280248003))) (q (q (w 0x2ac2d0853b0da5 0x542ba8569009a 0x15e4000857c8027 0x15ec027800c8003) (w 0x542ab85750a66 0x4c42e1800a801b 0x7613381530f72 0x742bb8065003d)) (q (w 0x4c2bd401d8156 0xbbc007857700ca 0x15d409e801d0a66 0x199403480150ad2) (w 0x41a3857d0002 0x155c3b481028003 0x2007c0150ad2 0xf4401040018012)))) (q (q (q (w 0xc0b740138002 0x1bbc3a383110732 0x16f429081d50696 0x400a801707a2) (w 0x7cc01d800c8007 0x5c29982ed0006 0x15d4000841707a2 0x4c00a87690af2)) (q (w 0x8f4337400380d2 0xc401b81ad0016 0x108417381850aee 0x105c1e8808b0072) (w 0xa42c180150aea 0x9c135400d8002 0x131425085cb024e 0x254234816d039a))) (q (q (w 0xd3c29f800d03e6 0x15e43b480030b06 0x4c2b480010aea 0x3a001c01500d2) (w 0x15e401f80010036 0x5400186650aea 0x1a41a380690002 0x435180090aae)) (q (w 0x2001c24f0003 0x3e4000400d81fa 0x4e07a8000801f 0x200ac2410001) (w 0x97c0004017848a 0x7613180008037 0x200fc1f50001 0xa0400040218cbe))))) (q (q (q (q (w 0x9e1848000804b 0x2014c6b30001 0xcd4000402b8ab2 0xc60298000805f) (w 0x2019c0b90001 0x164000403580ae 0xe62978000806f 0x201dc4310001)) (q (w 0x7ec000403d836a 0x10602e8000807f 0x2021c3330001 0x94c0004045836e) (w 0x5431b81aa8003 0x11dc1ac4015853a 0x5ec1418761008f 0x35401a802b0016))) (q (q (w 0x6c10e84b5024e 0xac01d813c8057 0xae2ba87690af2 0x177c01ac40b0ddd) (w 0xa401586648093 0xf4c024816a8057 0xe5c01a40498002 0x1624278865d0a9e)) (q (w 0x5a01ac58f0b32 0xe5c06a848d0372 0x1e4425a854f024e 0xd2c024858f006a) (w 0x5ac2cc85890036 0xa401d800107a6 0xac2ca866507c2 0x15e2000c02b0b3a)))) (q (q (q (w 0x15d42c1857b0022 0x15f400080290cca 0xcc2ab813d068e 0x4621180208003) (w 0x11a000c0090002 0x5ec30884b70032 0x40228005000e 0x314048800a800b)) (q (w 0x3c00680130002 0x60198001000a 0x49c05380d50079 0x401c86650a6a) (w 0x1601c866500aa 0x13d41d6803302f9 0x1e2bc8005095a 0xb2005c5570282))) (q (q (w 0x5cc0128027030e 0xfc020800302d6 0x8a001c0010cca 0x19941ff818f006e) (w 0x65400a400d8002 0xfcc19883e5076a 0x147c2be40158536 0xbc0068577002a)) (q (w 0x15ec0018583068e 0x401c801f0036 0x14257861d0016 0xe2ab80290012) (w 0x4c15940058dca 0x31401880250017 0xc00e86650086 0x440028001003e)))))) (q (w 0xe416980068007 0xa002c0090aae 0x2a002c0050692 0x2c4012803d001e) (w 0x18001000a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h59 h91 h96 h97 h107 h108 h111 h115 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1316 82),Z2787,(R u1 Z9 1)⟩,⟨Z402,(R u115 Z1791 115),(R (R Z3200 u61 61) u64 64),Z402⟩,⟨Z665,Z2047,Z3769,Z665⟩,⟨(R u82 Z998 82),Z2359,(R (R Z4077 u32 32) u96 96),(R u82 Z998 82)⟩⟩,⟨⟨Z184,(R (R u91 Z1391 91) u123 123),(R u127 Z2847 127),Z184⟩,⟨Z497,Z1882,Z3337,Z497⟩,⟨Z724,(R u107 Z2106 107),Z3866,Z724⟩,⟨Z1064,Z2379,Z1064,Z1064⟩⟩,⟨⟨(R Z272 u2 2),(R Z1495 u125 125),(R u59 Z2916 59),(R Z272 u2 2)⟩,⟨(R u91 Z555 91),(R u98 Z1937 98),Z3538,(R u91 Z555 91)⟩,⟨Z784,(R u108 (R u107 Z2252 107) 108),Z3940,Z784⟩,⟨(R u82 Z1120 82),(R u115 Z2636 115),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z333,(R u127 Z1594 127),Z2997,Z333⟩,⟨Z634,(R Z2008 u111 111),Z3686,Z634⟩,⟨(R Z829 u96 96),(R (R Z2323 u111 111) u125 125),Z3977,(R Z829 u96 96)⟩,⟨Z1218,(R (R Z2721 u55 55) u61 61),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),Z2794,(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R u108 (R u98 Z1827 98) 108),(R (R Z3225 u125 125) u128 128),(R u1 Z417 1)⟩,⟨Z669,Z2054,Z3803,Z669⟩,⟨(R u82 Z1008 82),Z2364,Z4110,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u91 Z1424 91),Z2859,(R u1 Z207 1)⟩,⟨Z513,Z1892,Z3395,Z513⟩,⟨(R (R Z749 u31 31) u47 47),(R u108 (R u98 Z2145 98) 108),Z3875,(R (R Z749 u31 31) u47 47)⟩,⟨(R Z1071 u81 81),(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨Z288,Z1500,Z2947,Z288⟩,⟨Z565,(R u98 Z1944 98),Z3553,Z565⟩,⟨Z792,(R u108 (R u107 Z2256 107) 108),Z3951,Z792⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u115 Z2645 115) u123 123),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z342,(R u127 Z1599 127),Z3004,Z342⟩,⟨Z648,Z2016,Z3733,Z648⟩,⟨(R u82 Z910 82),(R (R Z2328 u111 111) u125 125),(R (R Z4050 u32 32) u96 96),(R u82 Z910 82)⟩,⟨(R Z1230 u96 96),(R Z2747 u125 125),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u91 Z1369 91),(R Z2804 u114 114),(R u1 Z103 1)⟩,⟨(R u65 Z440 65),(R u98 Z1838 98),(R u127 Z3261 127),(R u65 Z440 65)⟩,⟨Z707,Z2059,Z3813,Z707⟩,⟨(R u82 Z1012 82),Z2369,Z4132,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1447,Z2891,(R u65 Z227 65)⟩,⟨(R u91 Z544 91),(R Z1899 u97 97),Z3464,(R u91 Z544 91)⟩,⟨(R Z774 u111 111),(R u108 (R u98 Z2157 98) 108),Z3897,(R Z774 u111 111)⟩,⟨(R u18 Z1087 18),(R u108 Z2474 108),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z310,Z1534,(R (R Z2960 u123 123) u125 125),Z310⟩,⟨(R u108 Z610 108),Z1955,Z3595,(R u108 Z610 108)⟩,⟨Z807,(R u108 Z2262 108),Z3960,Z807⟩,⟨Z1180,(R u115 Z2678 115),Z1180,Z1180⟩⟩,⟨⟨Z346,(R u98 Z1739 98),(R u63 (R u59 Z3019 59) 63),Z346⟩,⟨Z653,Z2031,Z3741,Z653⟩,⟨(R u91 Z951 91),Z2336,Z4060,(R u91 Z951 91)⟩,⟨(R u91 Z1265 91),Z2753,(R u91 Z1265 91),(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u91 Z1379 91),(R u127 Z2840 127),(R u65 Z127 65)⟩,⟨(R u65 Z450 65),Z1852,Z3323,(R u65 Z450 65)⟩,⟨Z720,(R u107 Z2093 107),Z3829,Z720⟩,⟨Z1057,Z2375,Z4158,Z1057⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u31 31) u61 61),(R Z2909 u128 128),(R u65 Z237 65)⟩,⟨(R u107 (R u91 Z548 91) 107),(R Z1904 u97 97),Z3489,(R u107 (R u91 Z548 91) 107)⟩,⟨Z778,(R u108 (R u107 Z2205 107) 108),Z3913,Z778⟩,⟨(R u82 Z1109 82),(R u115 Z2525 115),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z329,Z1546,Z2965,Z329⟩,⟨Z622,(R (R Z1983 u47 47) u55 55),Z3651,Z622⟩,⟨Z818,(R (R Z2297 u47 47) u61 61),Z3969,Z818⟩,⟨Z1189,(R u115 Z2682 115),Z1189,Z1189⟩⟩,⟨⟨Z377,(R u115 Z1778 115),(R (R Z3119 u123 123) u128 128),Z377⟩,⟨Z658,Z2043,Z3761,Z658⟩,⟨(R u115 (R u91 Z961 91) 115),Z2345,(R (R Z4070 u32 32) u96 96),(R u115 (R u91 Z961 91) 115)⟩,⟨Z1280,(R Z2779 u50 50),Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1319 82),Z2788,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z403,(R u115 (R u107 Z1792 107) 115),(R (R Z3201 u61 61) u64 64),Z403⟩,⟨Z666,Z2051,Z3773,Z666⟩,⟨(R u82 Z999 82),Z2361,(R (R Z4078 u32 32) u96 96),(R u82 Z999 82)⟩⟩,⟨⟨Z185,(R (R u91 Z1392 91) u123 123),(R u127 (R u115 Z2849 115) 127),Z185⟩,⟨Z498,Z1886,Z3339,Z498⟩,⟨(R Z746 u47 47),Z2109,Z3868,(R Z746 u47 47)⟩,⟨Z1065,Z2380,Z1065,Z1065⟩⟩,⟨⟨Z275,(R Z1496 u125 125),(R u59 Z2926 59),Z275⟩,⟨(R u107 Z556 107),(R u98 Z1938 98),Z3540,(R u107 Z556 107)⟩,⟨Z786,(R u108 (R u107 Z2253 107) 108),Z3945,Z786⟩,⟨(R u82 Z1121 82),(R (R u115 Z2641 115) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z335,(R u127 Z1595 127),Z2998,Z335⟩,⟨Z645,(R Z2009 u111 111),Z3688,Z645⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2324 u111 111),Z3978,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,(R (R Z2722 u55 55) u61 61),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1331 82),Z2799,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z421 1),(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),(R u1 Z421 1)⟩,⟨Z670,Z2055,Z3806,Z670⟩,⟨(R u82 Z1009 82),Z2365,Z4113,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u91 Z1428 91),(R (R Z2880 u55 55) u64 64),(R u1 Z212 1)⟩,⟨Z517,Z1893,Z3427,Z517⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z2148 98),Z3881,(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1072 u81 81),(R (R Z2459 u47 47) u64 64),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z300,Z1510,Z2948,Z300⟩,⟨(R u108 Z600 108),(R u98 Z1948 98),Z3589,(R u108 Z600 108)⟩,⟨Z795,(R u108 (R u107 Z2257 107) 108),Z3952,Z795⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u115 Z2646 115) u123 123),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z343,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3015 u114 114),Z343⟩,⟨Z650,Z2019,Z3735,Z650⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2329,Z4053,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R Z2748 u125 125),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u91 Z1370 91),(R Z2805 u114 114),(R u65 Z115 65)⟩,⟨(R u65 Z443 65),(R u108 (R u98 Z1839 98) 108),(R (R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127) u128 128),(R u65 Z443 65)⟩,⟨Z713,Z2064,Z3823,Z713⟩,⟨Z1021,Z2370,Z4136,Z1021⟩⟩,⟨⟨(R u65 Z231 65),Z1455,Z2897,(R u65 Z231 65)⟩,⟨(R u107 Z545 107),(R Z1900 u97 97),Z3465,(R u107 Z545 107)⟩,⟨(R Z775 u111 111),(R u98 Z2160 98),(R (R Z3903 u32 32) u96 96),(R Z775 u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2485 u111 111) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z318,Z1535,(R (R Z2961 u123 123) u125 125),Z318⟩,⟨Z612,Z1958,Z3596,Z612⟩,⟨Z812,(R u108 Z2267 108),Z3963,Z812⟩,⟨Z1181,(R u115 Z2679 115),Z1181,Z1181⟩⟩,⟨⟨Z347,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,Z347⟩,⟨Z654,Z2039,Z3756,Z654⟩,⟨(R u115 (R u91 Z952 91) 115),Z2339,Z4061,(R u115 (R u91 Z952 91) 115)⟩,⟨(R u91 Z1273 91),Z2755,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u91 Z1384 91),(R u127 Z2841 127),(R u65 Z128 65)⟩,⟨(R u65 Z452 65),Z1866,Z3327,(R u65 Z452 65)⟩,⟨Z721,Z2096,Z3830,Z721⟩,⟨Z1058,Z2376,Z4161,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1473 u31 31) u61 61),(R Z2910 u128 128),(R u65 Z238 65)⟩,⟨(R u91 Z550 91),(R u34 Z1922 34),Z3496,(R u91 Z550 91)⟩,⟨Z779,(R u107 Z2211 107),Z3914,Z779⟩,⟨(R u82 Z1113 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z330,(R Z1547 u96 96),Z2992,Z330⟩,⟨Z628,(R (R Z1984 u47 47) u55 55),Z3680,Z628⟩,⟨Z821,(R (R Z2299 u47 47) u61 61),Z3971,Z821⟩,⟨Z1192,(R u115 Z2683 115),Z1192,Z1192⟩⟩,⟨⟨Z387,(R u115 (R u107 Z1780 107) 115),Z3177,Z387⟩,⟨Z659,Z2044,Z3762,Z659⟩,⟨(R u115 (R u91 Z963 91) 115),Z2356,(R (R Z4074 u32 32) u96 96),(R u115 (R u91 Z963 91) 115)⟩,⟨(R Z1286 u81 81),Z2781,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2789,(R u65 Z24 65)⟩,⟨Z404,(R u34 Z1800 34),Z3222,Z404⟩,⟨Z667,Z2052,Z3800,Z667⟩,⟨(R u82 Z1000 82),Z2362,Z4104,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R u91 Z1393 91) u123 123),(R u127 (R u115 Z2850 115) 127),(R Z191 u66 66)⟩,⟨(R Z509 u66 66),Z1887,Z3341,(R Z509 u66 66)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z2115 u97 97),Z3873,(R (R Z747 u31 31) u47 47)⟩,⟨Z1069,Z2435,Z1069,Z1069⟩⟩,⟨⟨Z282,(R Z1497 u125 125),(R u59 Z2928 59),Z282⟩,⟨(R u107 (R u91 Z557 91) 107),(R u98 Z1942 98),Z3542,(R u107 (R u91 Z557 91) 107)⟩,⟨Z788,(R u108 (R u107 Z2254 107) 108),(R (R Z3946 u32 32) u96 96),Z788⟩,⟨Z1129,(R (R u115 Z2642 115) u123 123),Z1129,Z1129⟩⟩,⟨⟨Z340,(R u127 (R u91 Z1597 91) 127),Z3001,Z340⟩,⟨Z646,(R Z2010 u111 111),Z3704,Z646⟩,⟨(R u82 Z906 82),(R (R Z2325 u111 111) u125 125),Z3980,(R u82 Z906 82)⟩,⟨Z1227,(R (R Z2724 u55 55) u61 61),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1332 82),(R Z2801 u114 114),(R u1 Z99 1)⟩,⟨(R u65 Z434 65),(R u108 (R u98 Z1836 98) 108),(R (R Z3227 u125 125) u128 128),(R u65 Z434 65)⟩,⟨Z687,Z2056,Z3808,Z687⟩,⟨(R u82 Z1010 82),Z2367,Z4124,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1429 91),(R (R Z2881 u55 55) u64 64),(R u65 Z225 65)⟩,⟨(R (R Z536 u27 27) u43 43),Z1894,Z3460,(R (R Z536 u27 27) u43 43)⟩,⟨(R Z772 u111 111),(R u98 Z2151 98),Z3895,(R Z772 u111 111)⟩,⟨(R Z1074 u81 81),(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z308,Z1532,Z2958,Z308⟩,⟨(R u108 Z606 108),(R u98 Z1949 98),Z3591,(R u108 Z606 108)⟩,⟨Z804,(R u108 (R u107 Z2258 107) 108),Z3956,Z804⟩,⟨(R (R Z1155 u31 31) u55 55),Z2647,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z344,(R u98 Z1735 98),(R Z3016 u114 114),Z344⟩,⟨Z651,Z2020,Z3738,Z651⟩,⟨Z917,Z2332,Z4055,Z917⟩,⟨(R (R Z1259 u17 17) u27 27),(R Z2750 u125 125),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u91 Z1373 91),(R u127 Z2834 127),(R u65 Z125 65)⟩,⟨(R u65 Z446 65),(R u108 (R u98 Z1840 98) 108),Z3317,(R u65 Z446 65)⟩,⟨Z718,(R (R Z2088 u33 33) u43 43),Z3826,Z718⟩,⟨Z1023,Z2371,Z4137,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u61 61),(R Z2906 u128 128),(R u65 Z232 65)⟩,⟨(R u91 Z546 91),(R Z1901 u97 97),Z3467,(R u91 Z546 91)⟩,⟨(R Z776 u111 111),(R u98 Z2163 98),Z3906,(R Z776 u111 111)⟩,⟨(R u82 Z1107 82),Z2488,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z320,Z1536,(R Z2962 u123 123),Z320⟩,⟨Z618,(R (R Z1979 u47 47) u55 55),Z3613,Z618⟩,⟨Z814,(R u108 Z2275 108),Z3965,Z814⟩,⟨Z1182,(R u115 Z2680 115),Z1182,Z1182⟩⟩,⟨⟨Z349,Z1746,(R u108 Z3111 108),Z349⟩,⟨Z656,Z2040,Z3758,Z656⟩,⟨(R u115 Z953 115),Z2341,(R (R Z4067 u32 32) u96 96),(R u115 Z953 115)⟩,⟨(R u91 Z1274 91),Z2767,(R u91 Z1274 91),(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u91 Z1389 91) u123 123),(R u127 (R u115 Z2843 115) 127),(R u65 Z130 65)⟩,⟨Z455,Z1880,Z3328,Z455⟩,⟨Z722,(R u107 Z2102 107),Z3831,Z722⟩,⟨Z1059,Z2377,Z4163,Z1059⟩⟩,⟨⟨(R u65 Z239 65),Z1478,Z2912,(R u65 Z239 65)⟩,⟨(R u107 Z551 107),(R u98 Z1932 98),Z3500,(R u107 Z551 107)⟩,⟨Z781,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3918,Z781⟩,⟨(R u82 Z1115 82),(R u115 Z2632 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z331,(R Z1548 u96 96),Z2994,Z331⟩,⟨Z630,(R Z2005 u111 111),Z3682,Z630⟩,⟨(R Z826 u96 96),(R (R Z2300 u47 47) u61 61),Z3972,(R Z826 u96 96)⟩,⟨Z1211,(R Z2699 u114 114),Z1211,Z1211⟩⟩,⟨⟨Z400,(R u115 (R u107 Z1789 107) 115),(R (R Z3198 u61 61) u64 64),Z400⟩,⟨Z660,Z2045,Z3763,Z660⟩,⟨(R u18 Z971 18),Z2357,(R (R Z4075 u32 32) u96 96),(R u18 Z971 18)⟩,⟨Z1288,Z2782,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),Z2793,(R u65 Z25 65)⟩,⟨Z405,(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),Z405⟩,⟨Z668,Z2053,Z3801,Z668⟩,⟨(R u82 Z1007 82),Z2363,Z4105,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z199 1),(R u91 Z1423 91),(R u127 Z2852 127),(R u1 Z199 1)⟩,⟨Z512,Z1888,Z3372,Z512⟩,⟨(R (R Z748 u31 31) u47 47),Z2117,Z3874,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1070 u81 81),(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z287,(R Z1499 u125 125),Z2946,Z287⟩,⟨(R u107 (R u91 Z558 91) 107),(R u98 Z1943 98),Z3543,(R u107 (R u91 Z558 91) 107)⟩,⟨Z790,(R u108 (R u107 Z2255 107) 108),Z3949,Z790⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u115 Z2644 115) u123 123),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z341,(R u127 (R u91 Z1598 91) 127),Z3003,Z341⟩,⟨Z647,Z2011,Z3706,Z647⟩,⟨(R u82 Z907 82),(R (R Z2326 u111 111) u125 125),(R (R Z4019 u32 32) u96 96),(R u82 Z907 82)⟩,⟨(R Z1229 u96 96),(R (R Z2726 u55 55) u61 61),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1334 82),(R Z2802 u114 114),(R u1 Z102 1)⟩,⟨(R u65 Z437 65),(R u98 Z1837 98),(R Z3229 u128 128),(R u65 Z437 65)⟩,⟨Z701,Z2057,Z3809,Z701⟩,⟨(R u82 Z1011 82),Z2368,Z4129,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1446 u96 96),(R (R Z2883 u55 55) u64 64),(R u65 Z226 65)⟩,⟨(R u107 Z542 107),Z1898,Z3462,(R u107 Z542 107)⟩,⟨(R Z773 u111 111),(R u108 (R u98 Z2154 98) 108),Z3896,(R Z773 u111 111)⟩,⟨Z1076,(R u108 Z2472 108),Z1076,Z1076⟩⟩,⟨⟨Z309,Z1533,(R (R Z2959 u123 123) u125 125),Z309⟩,⟨(R u108 Z607 108),(R u98 Z1950 98),Z3594,(R u108 Z607 108)⟩,⟨Z805,(R u108 (R u107 Z2259 107) 108),Z3957,Z805⟩,⟨Z1167,(R (R Z2671 u50 50) u51 51),Z1167,Z1167⟩⟩,⟨⟨Z345,(R u98 Z1736 98),(R Z3017 u114 114),Z345⟩,⟨Z652,Z2021,Z3739,Z652⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),Z2333,Z4056,(R (R (R Z941 u17 17) u27 27) u51 51)⟩,⟨(R u91 Z1262 91),(R Z2752 u125 125),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u91 Z1378 91),(R u127 (R u115 Z2837 115) 127),(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R u98 Z1841 98),Z3318,(R u65 Z449 65)⟩,⟨Z719,(R u107 Z2091 107),Z3827,Z719⟩,⟨Z1038,Z2374,Z4140,Z1038⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u31 31) u61 61),(R Z2907 u128 128),(R u65 Z233 65)⟩,⟨(R u107 Z547 107),(R Z1903 u97 97),Z3488,(R u107 Z547 107)⟩,⟨Z777,(R u108 (R u107 Z2198 107) 108),Z3909,Z777⟩,⟨(R u82 Z1108 82),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z328,Z1545,(R (R Z2964 u123 123) u125 125),Z328⟩,⟨Z621,(R (R Z1982 u47 47) u55 55),Z3641,Z621⟩,⟨Z816,Z2276,(R (R Z3966 u32 32) u96 96),Z816⟩,⟨Z1186,(R u115 Z2681 115),Z1186,Z1186⟩⟩,⟨⟨Z353,(R (R (R Z1770 u33 33) u43 43) u51 51),(R u108 Z3117 108),Z353⟩,⟨Z657,Z2041,Z3759,Z657⟩,⟨(R u91 Z960 91),Z2343,(R (R Z4069 u32 32) u96 96),(R u91 Z960 91)⟩,⟨(R u91 Z1277 91),Z2768,(R u91 Z1277 91),(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨Z172,(R (R u91 Z1390 91) u123 123),(R u127 Z2846 127),Z172⟩,⟨Z486,Z1881,Z3335,Z486⟩,⟨Z723,(R u107 Z2103 107),Z3854,Z723⟩,⟨Z1063,Z2378,Z4164,Z1063⟩⟩,⟨⟨Z244,Z1479,(R u59 Z2915 59),Z244⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1936 98),Z3536,(R u107 (R u91 Z554 91) 107)⟩,⟨Z782,(R u108 (R u107 Z2250 107) 108),(R (R Z3925 u32 32) u96 96),Z782⟩,⟨(R u82 Z1119 82),(R u115 Z2633 115),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z332,(R u127 (R u91 Z1592 91) 127),Z2995,Z332⟩,⟨Z632,(R Z2006 u111 111),Z3684,Z632⟩,⟨(R Z828 u96 96),(R (R Z2302 u47 47) u61 61),Z3976,(R Z828 u96 96)⟩,⟨Z1214,Z2700,Z1214,Z1214⟩⟩,⟨⟨Z401,(R u107 Z1790 107),(R (R Z3199 u61 61) u64 64),Z401⟩,⟨Z663,Z2046,Z3764,Z663⟩,⟨(R u82 Z997 82),Z2358,(R (R Z4076 u32 32) u96 96),(R u82 Z997 82)⟩,⟨(R u18 Z1293 18),Z2783,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
