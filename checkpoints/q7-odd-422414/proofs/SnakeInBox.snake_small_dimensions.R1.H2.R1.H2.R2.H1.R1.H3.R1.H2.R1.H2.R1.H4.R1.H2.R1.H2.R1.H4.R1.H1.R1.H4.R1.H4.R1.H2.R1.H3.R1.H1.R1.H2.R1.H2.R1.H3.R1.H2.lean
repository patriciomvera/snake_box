import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2568892 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369207836) (lf 155655) (lf 155655)) (lf 12416524425) (lf 15906513101) (lf 134706483716307)) (node (node (lf 114910844559503) (lf 119859653066816) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688721) (lf 16443416787) (lf 3514795)) (node (node (lf 10404224882845128286226) (lf 15704457322) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526441) (lf 139103053766861) (lf 3408193)) (node (lf 53330676293657) (lf 680003) (lf 108807456308923179341512744) (lf 3178869))) (node (node (node (lf 110512261177481) (lf 15369224222) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 113813011087502) (lf 139104664576213)) (node (node (lf 5570224147) (lf 16241279043) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 14497136790) (lf 3293463)) (node (lf 85837127663781805736280076) (lf 103366643826858) (lf 1843297) (lf 3342667)) (node (lf 123705863938193) (lf 15503794375) (lf 130307900137643) (lf 3539325))) (node (node (node (lf 1207006484530069517) (lf 16107044899) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 90673421238059478307651596) (lf 114912858316945) (lf 66527500640313)) (node (node (lf 10671562903) (lf 126458467762266) (lf 10671562903) (lf 10671562903)) (lf 4094107701) (lf 1008925627771322520) (lf 3178789)) (node (lf 17044242358287) (lf 106115557187765) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 139104396091627) (lf 128652524994576))) (node (node (node (lf 43433863536647) (lf 138550143057966) (lf 43433863536647) (lf 43433863536647)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 2072801)) (node (node (lf 119309428007049) (lf 15705350250) (lf 119309428007049) (lf 119309428007049)) (lf 12416508055) (lf 53332555817037) (lf 3408175)) (node (lf 35736342749213) (lf 1581121) (lf 7047274535) (lf 3342697)) (node (lf 1384489) (lf 129207314800843) (lf 1657386792527921200) (lf 15369175064)))) (node (node (node (node (lf 1543577607) (lf 133051376877596) (lf 1543577607) (lf 1543577607)) (lf 1400875) (lf 15906480269) (lf 134156727894226)) (node (node (lf 114910844690577) (lf 128655746220096) (lf 114910844690577) (lf 114910844690577)) (lf 62125695639569) (lf 14564368533) (lf 3211529)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 123709890928797) (lf 3522881)) (node (lf 106113677910173) (lf 696397) (lf 128108608430249) (lf 3277175))) (node (node (node (lf 1171597) (lf 133051511095326) (lf 1171597) (lf 1171597)) (lf 15772016811) (lf 53331750412361) (lf 1135041811574325428)) (node (node (lf 1220629) (lf 123159127523406) (lf 1220629) (lf 1220629)) (lf 8855301943827363070096) (lf 53332287332377) (lf 3522841)) (node (lf 121508719763613) (lf 1548349) (lf 1585320401323098144) (lf 3490127)) (node (lf 8264866511433774596240) (lf 4899528713) (lf 1062978719843958954) (lf 86871082516496))) (node (node (node (lf 13758505101) (lf 105564793733166) (lf 13758505101) (lf 13758505101)) (lf 15906218155) (lf 132506252353743) (lf 1711436585663037500)) (node (node (lf 31337759301653) (lf 14630715482) (lf 31337759301653) (lf 31337759301653)) (lf 12416622771) (lf 1558296054712647706) (lf 3309861)) (node (lf 1288046537603203086) (lf 103916399665309) (lf 133056612303075) (lf 3408225)) (node (lf 1482925) (lf 8560262142083443769480) (lf 139104127639725) (lf 138548129792016))) (node (node (node (lf 11745239183) (lf 119859250413626) (lf 11745239183) (lf 11745239183)) (lf 792729753094504590) (lf 16309248211) (lf 1843393)) (node (node (lf 7969822186296669536392) (lf 16242221170) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167016493206) (lf 68725987057749) (lf 3162419)) (node (lf 53328528793625) (lf 1441187618913452064) (lf 128108608413863) (lf 3506539)) (node (lf 7046766631) (lf 1679437) (lf 16175177937) (lf 133051108442136)))) (node (node (node (node (lf 4764852231) (lf 95668115193886) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 1504246261309063182) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 138551351017536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 9003002018649834406036) (lf 3457297)) (node (lf 12550660251) (lf 1414163272303001642) (lf 139103053717661) (lf 3227973)) (node (lf 123705863954585) (lf 1876169) (lf 1925227) (lf 3449251))) (node (node (node (lf 1269903) (lf 12482723875) (lf 1269903) (lf 1269903)) (lf 3288703019) (lf 62127843434513) (lf 205616728391782)) (node (node (lf 117108525703317) (lf 128656685744206) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 12691900403601361141784) (lf 3490077)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 15101305049) (lf 3293523)) (node (lf 319523) (lf 7047159881) (lf 62129722712141) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 123156980039726) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 132505178579089) (lf 16980549853)) (node (node (lf 84628054252200188107210772) (lf 128657893703776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 121510733439131) (lf 3309863)) (node (lf 720663361889681550) (lf 139100906021021) (lf 893029) (lf 3514795)) (node (lf 1368103) (lf 12175256455500821782594) (lf 132507057627309) (lf 95667712540696))) (node (node (node (lf 113811198713999) (lf 126456320278586) (lf 113811198713999) (lf 113811198713999)) (lf 96218677297294) (lf 7852433491) (lf 3195139)) (node (node (lf 17044376608787) (lf 16913309820) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 68725987057693) (lf 3359035)) (node (lf 18143888220177) (lf 12953559217) (lf 127558852591782) (lf 3285391)) (node (lf 7046897705) (lf 6241787981) (lf 1085497268139327664) (lf 10469269532)))) (node (node (node (node (lf 9740205152083120300038) (lf 113260301500446) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082665643) (lf 114363102478534) (lf 68727597867093)) (node (node (lf 1812111379) (lf 1876035) (lf 1812111379) (lf 1812111379)) (lf 106114751783057) (lf 14161600663) (lf 3293461)) (node (lf 981886983952629915) (lf 103916399648923) (lf 9298167940976811344028) (lf 3162439)) (node (lf 88521223381137) (lf 1630279) (lf 1630362445917470762) (lf 3391869))) (node (node (node (lf 1663131) (lf 15033172003) (lf 1663131) (lf 1663131)) (lf 3288702989) (lf 53331750363153) (lf 8121032793)) (node (node (lf 17044108140563) (lf 138552290541646) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 15101272217) (lf 3440927)) (node (lf 8117414155484147122316) (lf 68723839311925) (lf 15101272225) (lf 3359067)) (node (lf 434211) (lf 15638012103) (lf 68727060930605) (lf 123154966773776))) (node (node (node (lf 43432789811215) (lf 128654538260526) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 8855446076609906966728) (lf 16980353213)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 16443220149) (lf 120960977551514) (lf 3309867)) (node (lf 87421510402190) (lf 139100905906333) (lf 1941733) (lf 3342691)) (node (lf 127005338443943) (lf 13893214411) (lf 9298240007367613317292) (lf 113259898847256))) (node (node (node (lf 113811198828687) (lf 12483231802) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 6241820693) (lf 3293443)) (node (node (lf 32437673615379) (lf 15436021862) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023577) (lf 139103322218715) (lf 3522875)) (node (lf 53328528777233) (lf 12953460897) (lf 62129454243913) (lf 3482023)) (node (lf 15637749927) (lf 14027432139) (lf 64329148424243) (lf 10469531676))))) (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (lf 15637881001) (lf 14027432077) (lf 134706483716275)) (node (node (lf 97316510998665) (lf 123158187999296) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446957) (lf 14295916693) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 138554169589866) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12953526425) (lf 121510733389981) (lf 3440961)) (node (lf 53330676293649) (lf 811075) (lf 108807751456828358694338600) (lf 3309941))) (node (node (node (lf 109961364504713) (lf 126454441230366) (lf 109961364504713) (lf 109961364504713)) (lf 15772000427) (lf 1712209) (lf 139104664576181)) (node (node (lf 3422773267) (lf 983107) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 14094483606) (lf 3375385)) (node (lf 85837127663781805736230924) (lf 103366643826842) (lf 53332555800657) (lf 3359055)) (node (lf 123708011454621) (lf 15503843527) (lf 129758144512202) (lf 3383707))) (node (node (node (lf 1207006484530167821) (lf 16241279011) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 11879686315) (lf 123709085573321) (lf 13872496542763149099064)) (node (node (lf 1253527) (lf 128657491050586) (lf 1253527) (lf 1253527)) (lf 3825639445) (lf 1794139) (lf 3195173)) (node (lf 1288047087694594070) (lf 106115557187757) (lf 133606435250403) (lf 3244381)) (node (lf 1417385) (lf 15638143177) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 43433863667727) (lf 105565599039546) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 14698586323) (lf 2072769)) (node (node (lf 6789122479188201341064) (lf 16107044965) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12013854871) (lf 68725987057755) (lf 3457327)) (node (lf 53328528793629) (lf 35738222010417) (lf 6913024039) (lf 3359083)) (node (lf 3288670247) (lf 14698537163) (lf 1657386792527724592) (lf 126454038577176)))) (node (node (node (node (lf 2617319431) (lf 10469965852) (lf 2617319431) (lf 2617319431)) (lf 32438747504683) (lf 8707854109071898132620) (lf 134156727894194)) (node (node (lf 6493974569610265067656) (lf 131954281152576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 16443482325) (lf 3293453)) (node (node (lf 12550643867) (lf 16241328242) (lf 12550643867) (lf 12550643867)) (lf 864792845361676440) (lf 139103322218701) (lf 3547567)) (node (lf 123705863954589) (lf 11953940565911115726914) (lf 1080992019110461640) (lf 3309943))) (node (node (node (lf 1269901) (lf 10604183582) (lf 1269901) (lf 1269901)) (lf 15772115115) (lf 62127843434569) (lf 991347)) (node (node (lf 10182981059645284720658) (lf 13825253454) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1466419) (lf 66526963769417) (lf 3244315)) (node (lf 121506572181645) (lf 35738222026805) (lf 1585320401323032608) (lf 3539279)) (node (lf 8265006124671624773784) (lf 5973352521) (lf 129207784521898) (lf 9663963152))) (node (node (node (lf 11611119757) (lf 11677491246) (lf 11611119757) (lf 11611119757)) (lf 12685025453) (lf 123709085573265) (lf 1711436585662906428)) (node (node (lf 48929945346057) (lf 138553095848026) (lf 48929945346057) (lf 48929945346057)) (lf 12685058227) (lf 1558296054712582170) (lf 3326245)) (node (lf 88521357615247) (lf 139100906021045) (lf 1876069) (lf 3440993)) (node (lf 1876141) (lf 1663051) (lf 130307900154029) (lf 85772107743256))) (node (node (node (lf 13892722831) (lf 123157785346106) (lf 13892722831) (lf 13892722831)) (lf 96768768688294) (lf 133055538430163) (lf 138554573062336)) (node (node (lf 7969822190145161576584) (lf 983141) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12349390998) (lf 53332555767837) (lf 3277107)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 127008828350631) (lf 3539307)) (node (lf 3825606697) (lf 5436448843) (lf 16175177905) (lf 10201530392)))) (node (node (node (node (lf 2617434119) (lf 102265185058846) (lf 2617434119) (lf 2617434119)) (lf 10994520702001000833058) (lf 1504246261309030414) (lf 68727597867123)) (node (node (lf 7674638256168252850312) (lf 13825065027) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 14564352199) (lf 3490065)) (node (lf 14698143899) (lf 1414163272303001626) (lf 139103053652125) (lf 3260741)) (node (lf 106113677910161) (lf 1745101) (lf 59930564976683) (lf 3187075))) (node (node (node (lf 1400975) (lf 12885426211) (lf 1400975) (lf 1400975)) (lf 4094009387) (lf 62128917192781) (lf 8121131113)) (node (node (lf 116560313385109) (lf 131955220676686) (lf 116560313385109) (lf 116560313385109)) (lf 16308936883) (lf 15101272277) (lf 3522845)) (node (lf 8117288054694580748428) (lf 68723570860085) (lf 15101305041) (lf 3342675)) (node (lf 352291) (lf 5973286921) (lf 62129722712109) (lf 9664225296))) (node (node (node (lf 1171471) (lf 11677769774) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 123709085524113) (lf 16980549821)) (node (node (lf 84628054252200188107210760) (lf 131956428636256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 120960977617098) (lf 3326247)) (node (lf 87971601793174) (lf 106115557138589) (lf 958565) (lf 3539297)) (node (lf 56628003282983) (lf 12175328519691929477186) (lf 9298240007368016167116) (lf 102264782405656))) (node (node (node (lf 11745353871) (lf 128655343566906) (lf 11745353871) (lf 11745353871)) (lf 1450033) (lf 6241853525) (lf 3219847)) (node (node (lf 32437673631771) (lf 128658296356966) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 35736342732825) (lf 12953559201) (lf 127008761233574) (lf 3375473)) (node (lf 11879653543) (lf 7315529805) (lf 1990771) (lf 95667980976156)))) (node (node (node (node (lf 9740205152083657170950) (lf 119857371365406) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11745468587) (lf 936862535504150670) (lf 68727597867061)) (node (node (lf 5570207763) (lf 15435874371) (lf 5570207763) (lf 5570207763)) (lf 132503030849681) (lf 14497235142) (lf 3162391)) (node (lf 1286173) (lf 103916399583387) (lf 9298167940976811278492) (lf 3211591)) (node (lf 106113677893785) (lf 12027736542807803314182) (lf 1630362445917274154) (lf 3416479))) (node (node (node (lf 1663147) (lf 1876003) (lf 1663147) (lf 1663147)) (lf 7315267629) (lf 62128917192721) (lf 8121032761)) (node (node (lf 17044108140551) (lf 123159932829786) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 14564270233) (lf 3473695)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 15101206689) (lf 3391835)) (node (lf 368681) (lf 13490512009) (lf 110016382146554406048989228) (lf 9664503824))) (node (node (node (lf 43433863553039) (lf 131953073193006) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417126) (lf 8855378520966094717072) (lf 139104664395965)) (node (node (lf 119307280490633) (lf 15435874405) (lf 119307280490633) (lf 119307280490633)) (lf 16443154581) (lf 120410617757850) (lf 3326251)) (node (lf 1318945) (lf 9298023808194401697964) (lf 2007269) (lf 3178857)) (node (lf 15503532199) (lf 129207314784459) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 7852433429) (lf 3326211)) (node (node (lf 50029859659795) (lf 138553901154406) (lf 50029859659795) (lf 50029859659795)) (lf 11511308765289616048152) (lf 123709890977949) (lf 3326269)) (node (lf 53330676293661) (lf 869298094524989600) (lf 62129454243881) (lf 3506545)) (node (lf 12416589993) (lf 14832738507) (lf 7718330419) (lf 113260167282716))))) (node (node (node (node (node (lf 548871) (lf 128653330300956) (lf 548871) (lf 548871)) (lf 15637749897) (lf 15906611405) (lf 134706483585203)) (node (node (lf 114908697043081) (lf 15369502784) (lf 114908697043081) (lf 114908697043081)) (lf 62125695672337) (lf 14832836821) (lf 3383707)) (node (node (lf 10671595675) (lf 133057014022256) (lf 10671595675) (lf 10671595675)) (lf 12416524441) (lf 139103053766813) (lf 3473729)) (node (lf 88521357631641) (lf 630857) (lf 132506789404873) (lf 3162487))) (node (node (node (lf 109962438246537) (lf 128653464518686) (lf 109962438246537) (lf 109962438246537)) (lf 12550791339) (lf 53331750412365) (lf 134706483601589)) (node (node (lf 5570256915) (lf 16912449603) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497320616) (lf 1777753) (lf 3424537)) (node (lf 121506840682651) (lf 103366643761306) (lf 53332555800609) (lf 3408207)) (node (lf 106113677861009) (lf 126457663258823) (lf 129758144512170) (lf 83572547584016))) (node (node (node (lf 10537279629) (lf 983075) (lf 10537279629) (lf 10537279629)) (lf 12684992683) (lf 132505178595529) (lf 2072701)) (node (node (lf 1302679) (lf 131956025983066) (lf 1302679) (lf 1302679)) (lf 7852204085) (lf 51133398212635) (lf 3227941)) (node (lf 1288047087694594062) (lf 106115557187741) (lf 128658297356515) (lf 3318163)) (node (lf 1482921) (lf 14564270217) (lf 132507057873069) (lf 133050571571216))) (node (node (node (lf 9961593105863934074886) (lf 12482797626) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524510351) (lf 16309199059) (lf 1974497)) (node (node (lf 7969714099905612644488) (lf 16108003440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12349489318) (lf 53332555816989) (lf 3506479)) (node (lf 18144022437905) (lf 35737953509409) (lf 6912794663) (lf 3391851)) (node (lf 3825541159) (lf 15772278987) (lf 1657386792259289136) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 138548935098396) (lf 1543626759) (lf 1543626759)) (lf 58827026571307) (lf 1695823) (lf 134156727763122)) (node (node (lf 7674566190327676371080) (lf 133053792796736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783085) (lf 14832803989) (lf 3326221)) (node (node (lf 14698127515) (lf 138554706460786) (lf 14698127515) (lf 14698127515)) (lf 1531963) (lf 123709890863261) (lf 3178821)) (node (lf 88521357598865) (lf 1679561) (lf 8855486620552901755048) (lf 3342711))) (node (node (node (lf 1400973) (lf 138549069316126) (lf 1400973) (lf 1400973)) (lf 1053944579064430763) (lf 62128917192783) (lf 991335)) (node (node (lf 10182981059645553156114) (lf 15369617486) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 63225878454323) (lf 53332287234073) (lf 3293467)) (node (lf 121508719730837) (lf 35738222026797) (lf 1585320401054597152) (lf 3162451)) (node (lf 8265006124671624741008) (lf 7047094345) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 13758603405) (lf 113261375242286) (lf 13758603405) (lf 13758603405)) (lf 15906250925) (lf 132505178595473) (lf 1711436585126035516)) (node (node (lf 48932092846103) (lf 15369764960) (lf 48932092846103) (lf 48932092846103)) (lf 12148170901) (lf 1558295504352788506) (lf 3162407)) (node (lf 88521357582479) (lf 103916399599773) (lf 827491) (lf 3473761)) (node (lf 1876149) (lf 50033081294923) (lf 139104396091597) (lf 86871619387416))) (node (node (node (lf 96217938927759) (lf 12483076154) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688270) (lf 1744981) (lf 3162371)) (node (node (lf 7969822190145161560200) (lf 1876088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11946737814) (lf 68725987057741) (lf 3309875)) (node (lf 53328528793617) (lf 1441187618644951072) (lf 127558852821190) (lf 3244397)) (node (lf 3288670217) (lf 6241755211) (lf 132507057660081) (lf 138548666662936)))) (node (node (node (node (lf 4764917767) (lf 105563719991326) (lf 4764917767) (lf 4764917767)) (lf 10994736874783114616866) (lf 1504245711217672206) (lf 68727329415253)) (node (node (lf 7674638256168252833928) (lf 14630469699) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 14564352151) (lf 3522833)) (node (lf 120409073901723) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3293509)) (node (lf 123705863954577) (lf 1876181) (lf 58830516477995) (lf 3219847))) (node (node (node (lf 1663119) (lf 13825064995) (lf 1663119) (lf 1663119)) (lf 7315234859) (lf 53331750395921) (lf 8121131097)) (node (node (lf 116560313417877) (lf 133054732320846) (lf 116560313417877) (lf 116560313417877)) (lf 16308986035) (lf 14564368537) (lf 3359007)) (node (lf 8117414157133615939732) (lf 68723570860077) (lf 15101304993) (lf 3211609)) (node (lf 417827) (lf 14027399367) (lf 68726792478765) (lf 113259361976336))) (node (node (node (lf 43431850270727) (lf 15369355310) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 132505178546321) (lf 16980484317)) (node (node (lf 84628054252200188107194376) (lf 133055940280416) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16443187381) (lf 990912328639266970) (lf 3162411)) (node (lf 87971601793166) (lf 106115557073053) (lf 1876195) (lf 3162467)) (node (lf 10847144904496058220550) (lf 120410416455883) (lf 9298240007368016167084) (lf 105563317338136))) (node (node (node (lf 13892837519) (lf 131953878499386) (lf 13892837519) (lf 13892837519)) (lf 35737416622125) (lf 7852466261) (lf 3227907)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 35737953443865) (lf 123709890978005) (lf 3473723)) (node (lf 53328528777241) (lf 12953526449) (lf 1908841) (lf 3408241)) (node (lf 12416524455) (lf 5436448781) (lf 7852679251) (lf 102265050841116)))) (node (node (node (node (lf 92919001391241) (lf 123155906297886) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 114363102478478) (lf 112434528969722038816768052)) (node (node (lf 1812127763) (lf 15704342595) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 14497235094) (lf 3211543)) (node (lf 51129237069837) (lf 102816351084699) (lf 9298154428528259072156) (lf 3342663)) (node (lf 123705863938201) (lf 13893181639) (lf 1630361895557480490) (lf 3473789))) (node (node (node (lf 909820593553129612) (lf 15435874339) (lf 909820593553129612) (lf 909820593553129612)) (lf 4094009357) (lf 123709085573325) (lf 8120901689)) (node (node (lf 1252013892092182534) (lf 14630559834) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 4094074931) (lf 123709622493337) (lf 3490079)) (node (lf 1302559) (lf 68723839311901) (lf 1013430876934635680) (lf 3473755)) (node (lf 434217) (lf 14564335817) (lf 110016824868412175078228012) (lf 15369109520))) (node (node (node (lf 25840603750407) (lf 133052584837166) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417102) (lf 8855446076609772716176) (lf 1139544861982818492)) (node (node (lf 119309428007061) (lf 15436914790) (lf 119309428007061) (lf 119309428007061)) (lf 12416606375) (lf 1810525) (lf 3391789)) (node (lf 18144022470681) (lf 9298010295745849426076) (lf 1892455) (lf 3211625)) (node (lf 15503581351) (lf 14698520779) (lf 62129454063665) (lf 123155503644696))) (node (node (node (lf 82209907429036952849072140) (lf 12885450816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622097) (lf 14564368595) (lf 3350935)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 12953526453) (lf 139103053766869) (lf 3350935)) (node (lf 35736342700049) (lf 581699) (lf 66528037642313) (lf 3539313)) (node (lf 11879653513) (lf 15906480331) (lf 7718199347) (lf 119857237147676))))) (node (node (node (node (node (lf 1161964990027153414) (lf 131951865233436) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8560118009301034123400) (lf 14832738445) (lf 133605898215603)) (node (node (lf 114910844559497) (lf 126456722931776) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446953) (lf 16443449557) (lf 3178761)) (node (node (lf 102815008792731) (lf 16107110512) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703129) (lf 139103322218709) (lf 3506497)) (node (lf 88521357631633) (lf 696393) (lf 132506789404841) (lf 3252619))) (node (node (node (lf 109962438312073) (lf 131951999451166) (lf 109962438312073) (lf 109962438312073)) (lf 129205167055019) (lf 62127843434573) (lf 1103514964915290292)) (node (node (lf 5570453523) (lf 119860592590926) (lf 5570453523) (lf 5570453523)) (lf 8855234388183685070992) (lf 66526963769429) (lf 3490073)) (node (lf 121508719730843) (lf 102816283967642) (lf 1585320401323098192) (lf 3457359)) (node (lf 123705863905425) (lf 1646665) (lf 129758144315562) (lf 85771570872336))) (node (node (node (lf 11611021453) (lf 102266258800686) (lf 11611021453) (lf 11611021453)) (lf 11611234445) (lf 114912858284177) (lf 1711436585663037532)) (node (node (lf 1253401) (lf 133055537627226) (lf 1253401) (lf 1253401)) (lf 4094074901) (lf 1558296054712647754) (lf 3260709)) (node (lf 1288047087694561294) (lf 139101174472891) (lf 133056343867619) (lf 3375457)) (node (lf 1876137) (lf 15638012041) (lf 139104127639757) (lf 9664659472))) (node (node (node (lf 10671497359) (lf 113262180548666) (lf 10671497359) (lf 10671497359)) (lf 97318524477583) (lf 133605361361107) (lf 1974465)) (node (node (lf 7969822190145161576596) (lf 16241279077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12349489302) (lf 68725718605853) (lf 3522863)) (node (lf 35736342749209) (lf 1441187618913452080) (lf 128108608643271) (lf 3457387)) (node (lf 2751782921) (lf 15772377291) (lf 132507057856721) (lf 131951596797976)))) (node (node (node (node (lf 2617368583) (lf 10603487262) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 1504246261309063238) (lf 133605831098546)) (node (node (lf 7674638247921714299016) (lf 12885884992) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 16443416725) (lf 3162383)) (node (node (lf 120409073885339) (lf 16912449656) (lf 120409073885339) (lf 120409073885339)) (lf 33539064422427) (lf 139103322218653) (lf 3195205)) (node (lf 106113677910169) (lf 1745097) (lf 1080992018976014504) (lf 3424633))) (node (node (node (lf 1663117) (lf 11677319203) (lf 1663117) (lf 1663117)) (lf 1417261) (lf 53331750412305) (lf 942183)) (node (node (lf 99516339658901) (lf 126457662455886) (lf 99516339658901) (lf 99516339658901)) (lf 11289920812058490978322) (lf 66526963769369) (lf 3391773)) (node (lf 121508719730829) (lf 35738222026781) (lf 12986944727638820388896) (lf 3277139)) (node (lf 8265006124671490523280) (lf 5436416009) (lf 68727060930667) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 119858445107246) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 123709085556881) (lf 16980549869)) (node (node (lf 84628054144109948558278664) (lf 126458870415456) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16443154611) (lf 121510733439179) (lf 3211559)) (node (lf 720663361889681550) (lf 139100906021037) (lf 860261) (lf 3490145)) (node (lf 125356406571176) (lf 58829979639883) (lf 139104396091565) (lf 10200834072))) (node (node (node (lf 113810124972175) (lf 15369453626) (lf 113810124972175) (lf 113810124972175)) (lf 96768768655502) (lf 5973385299) (lf 3187075)) (node (node (lf 1269787) (lf 16912449637) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 53332555702301) (lf 3211577)) (node (lf 53330676293663) (lf 12953559225) (lf 127558852821158) (lf 3309933)) (node (lf 3825541129) (lf 5167996941) (lf 16175145137) (lf 86871887822876)))) (node (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (lf 10994736881380184383522) (lf 114912858300615) (lf 68727329415221)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 14564253847) (lf 3277077)) (node (lf 14698373275) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3342661)) (node (lf 123708011454623) (lf 125358554317000) (lf 1630362445917470794) (lf 3375485))) (node (node (node (lf 1400987) (lf 14630469667) (lf 1400987) (lf 1400987)) (lf 4094042157) (lf 62128917192777) (lf 8121131065)) (node (node (lf 1237015) (lf 13825409102) (lf 1237015) (lf 1237015)) (lf 133053390684339) (lf 15101272265) (lf 3408159)) (node (lf 8117414157133615939724) (lf 68723570860061) (lf 15101272273) (lf 3293529)) (node (lf 811043) (lf 14564270279) (lf 68727060930637) (lf 119856431841296))) (node (node (node (lf 25840603766799) (lf 126455514972206) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 132506252353681) (lf 16980484285)) (node (node (lf 101715094462601) (lf 15033368672) (lf 101715094462601) (lf 101715094462601)) (lf 12685058197) (lf 120960977617050) (lf 3244331)) (node (lf 87971601760398) (lf 139100905971869) (lf 1908965) (lf 3309923)) (node (lf 11745435815) (lf 129206509478091) (lf 8855504637150434525356) (lf 10201096216))) (node (node (node (lf 13892968591) (lf 133053390143546) (lf 13892968591) (lf 13892968591)) (lf 62125695688749) (lf 5973385237) (lf 3260675)) (node (node (lf 50031738724379) (lf 133056342933606) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 123709890977997) (lf 3506491)) (node (lf 35736342732817) (lf 12953526433) (lf 66528037642343) (lf 3457393)) (node (lf 11342766217) (lf 7315628109) (lf 7852679219) (lf 105563585773596)))) (node (node (node (node (lf 110511187435657) (lf 10604027934) (lf 110511187435657) (lf 110511187435657)) (lf 12550774955) (lf 114363102445710) (lf 112434676543674628493180980)) (node (node (lf 3422740499) (lf 16107044931) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 118761350283414) (lf 3277079)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3162443)) (node (lf 106113677893777) (lf 127007486189767) (lf 130307900334251) (lf 3506557))) (node (node (node (lf 1207006483456327693) (lf 15704342563) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 7315365933) (lf 132505178595533) (lf 66528306077785)) (node (node (lf 10671562903) (lf 15369715802) (lf 10671562903) (lf 10671562903)) (lf 7852171315) (lf 123709622395033) (lf 3522847)) (node (lf 18144022454287) (lf 95509714816837451367415836) (lf 1859683) (lf 3490139)) (node (lf 434221) (lf 15638077641) (lf 110016824881924623227781164) (lf 126453501706256))) (node (node (node (lf 43432789794823) (lf 11677925422) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899384334) (lf 1728595) (lf 2072817)) (node (node (lf 119309428072601) (lf 15704342629) (lf 119309428072601) (lf 119309428072601)) (lf 12416606359) (lf 53332555817045) (lf 3359023)) (node (lf 18144022470673) (lf 9298023808193998979228) (lf 7047274567) (lf 3309929)) (node (lf 126455515512999) (lf 15772262603) (lf 1657386792527921232) (lf 10201374744))) (node (node (node (lf 82209907429036952849072136) (lf 113262583201856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446959) (lf 14832804051) (lf 3482023)) (node (node (lf 50031738707987) (lf 133056611369066) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 121510733455517) (lf 3375425)) (node (lf 53328528744465) (lf 614467) (lf 66528037642281) (lf 3359091)) (node (lf 15637815465) (lf 14832771277) (lf 13651113095330339110962) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2142488c4690935 0x16f2489c7b90502 0xa2c42449158aa2 0x9fc3d849178502) (w 0x103a48bc9170f5a 0x235c45b8919885a 0x181424e491b920e 0x18b447a491d85ce)) (q (w 0xe5a490c907123f 0x107c1eb8923877a 0xed420e49258842 0x245c2f249278842) (w 0x1ddc31688f51253 0x24ac49489069257 0x1e8c35a492b8eee 0x50c497c6ff125b))) (q (q (w 0x24ce061849c9263 0xe5c1eb85a30c02 0x193c2ad8621073a 0x15dc46b4935894a) (w 0x12bc3f14937919e 0x1bfa49dc5771273 0x24bc1b5493d8f46 0xcbc4a0c143127f)) (q (w 0x21e4405816f01fa 0x24dc49d88c91056 0x12bc3f34937922e 0x24da49dc90711a6) (w 0xb420e81390882 0x2cc01980370456 0x2dc1eb85a7018a 0x3f40a149379276)))) (q (q (q (w 0x20ac43c816f1287 0x18b43f149459192 0x25264a284af128f 0x252e467862d11ad) (w 0x24ac33f86bb1292 0xcc20e84230456 0x197c33080b70cc6 0x2526019841c9257)) (q (w 0x197c49b892b0882 0x198c1eb85a7018a 0x110420e492b8cc2 0x1c224a6c071126f) (w 0x24e446747098d06 0x1a04383493991f2 0x24aa4a7c6bd06da 0x127426989350452))) (q (q (w 0xf5c2d385a30c02 0x156c1d1839d072e 0x188432986510c9e 0x1e3a495c4a50c46) (w 0xf942d1478f8f22 0x126c4a8c601126b 0x24ae32784a51256 0x13024a9c0fd10d5)) (q (w 0x180424d8955877a 0x193c33085a30832 0x150c2b649578c42 0xf5c01985a692b3) (w 0x126c25d8925072e 0x256e25d8396924b 0x193c2ad89511249 0x1e8c36f49258c42))))) (q (q (q (q (w 0x25760b7852c92a3 0x51c4afc92d0e8d 0x6044b1c95d12c3 0x241a4b2c7e31046) (w 0x18b441549678c5a 0x24941f2895692d3 0x25144af895c924b 0x1e8c37849579056)) (q (w 0x1efa4b6c74712d7 0x1ea24b7c8f50876 0x1b224b8c8270876 0x25ce0e087150e8a) (w 0x7d417349758716 0x73c10e81de92ef 0x25e617682e703ea 0x208c4b280570f7d))) (q (q (w 0x11044ab862d10ae 0xcc114841d0846 0x25e405b80c3018a 0x193c2d383a30456) (w 0xe5c1eb865109a6 0x233a4abc55b073a 0x255c4a549658c5a 0xf5c2d186010c06)) (q (w 0x24941d1839d072e 0x193c330855b1256 0x1b7a492c6230c42 0xf8426946df927a) (w 0x255e17782e69257 0x10640ed83bf0b1d 0x23cc1d185730ada 0x240432f855b0c5a)))) (q (q (q (w 0x25ee0fc858e92f3 0x134a4bcc92512f1 0xfe4491497d88d2 0xd44c0c41f12ff) (w 0x18b447949838936 0xe741ec8396930b 0x26263d18772930f 0x107c1df856d1309)) (q (w 0x261c1ec8397006a 0x2404310855b12f2 0xd420f4979924a 0x20940c18962930f) (w 0x130422080c10f82 0x14c21183bd072e 0x2dc4c184210832 0xe8c24d84a3094a))) (q (q (w 0x23444bc85450c02 0x1884330855b124a 0x11042238396924b 0x1afe34186be92c7) (w 0x16f438887870ed9 0x1d4434945bd8716 0xc924bcc77b0d27 0xad417349838412)) (q (w 0x26364a887729317 0xdb24c7c2b50641 0x1394403499184fe 0x1de435d4993918a) (w 0xcbc40349958dc6 0xda419787fc932f 0x266e05b82e69333 0x24d24cec62d110d)))))) (q (q (q (q (q (w 0x198c49288890c9e 0x24d42a1899c926b 0x198c4928889111e 0x24d607e8144924b) (w 0x2604210499f82de 0x26860ed88f49303 0x76c2b8820305c9 0x24a62bb89289347)) (q (w 0x1ee24d2c21104b9 0x17924d3c16f02d6 0x1dcc1b6852d0c82 0x107a320c6ff0e8e) (w 0x6540ab49a98896 0x231c2a188c09357 0x1ba24d6c62b0c5a 0x70415786c10f26))) (q (q (w 0x26be06281588dd3 0x119424e84870c11 0x26ce19883669363 0x26ca4dac2d50c51) (w 0x26de13f825b0dbe 0xcce30d83330c91 0x9ee13d857f0bc1 0x26e61da83bd0941)) (q (w 0x169a4ddc43f072d 0x26fe13689bd806a 0x270610e82910b8a 0x1bfa4e1c9950289) (w 0x17042d349c592d6 0x19fc371825e938f 0x272e0a386bb1393 0x1fb24e6c1dd0add)))) (q (q (q (w 0x24bc0a349cf8cc2 0xc1c0e749d186d6 0x274e332888a860f 0x275634286b5028d) (w 0x1d224ebc9610a55 0x12c24ecc7990f36 0x54a339c6730e6a 0x3040ab49db8182)) (q (w 0x277e4ed881093bb 0x276a4f0c07902a9 0x1cc43049e38322 0x279e3a8874e93cb) (w 0x27ae29589e98e0e 0x1de439349ed86d6 0x1ca63a887288e4f 0x27c620989ef8dca))) (q (q (w 0x257c29549f384be 0x1e643cd870093eb 0x1a04383836a93ef 0x1e8c39c49f98e9e) (w 0x1bda4fec74713f7 0x1e6c37949ff8d02 0x1cfa501c6b71403 0x43443449ff93fe)) (q (w 0x6144ed4a058216 0x28264fd8796940f 0x1062505c443072d 0x19844164a0d8746) (w 0x282e27b8a0a941f 0x141e2858507072d 0x1362183c309060d 0x256a184c50107aa))))) (q (q (q (q (w 0x19a4448495b896a 0x1b8e33f86e29423 0xe5a4e4c9c90e09 0xaac1894a13887a) (w 0x1ad64c486b4942b 0x9b2373c6830dcd 0x7741764a178436 0x286e28083969433)) (q (w 0x1af250ec79b0f31 0x1e5436146818d02 0xe2a35ec1c10dde 0x23c40e74a1f8e1a) (w 0x70433e86ca9443 0xe2c16189728cfb 0x25ce03b82708d97 0xb74511c03104e1))) (q (q (w 0x289610c83250642 0x182a513c07302a9 0x28ae2aa8a298ab6 0xc8c516c0370641) (w 0x28c60198326945f 0x1d1a519c11102aa 0x28de12f8a3592a2 0x28e603a80731099)) (q (w 0x56251dc22704d5 0x28fe0888a3d80e6 0x104a520c07510fd 0x1bfc521c6850e46) (w 0x291e11385a6948b 0x2232521ca430e8d 0x14ba524c88f0c56 0x150c2d24a4b93b2)))) (q (q (q (w 0x293e4e4836a949b 0x1c8a528c1dd04dd 0x29563a38a538f46 0x183a52bc79b0e75) (w 0xe8c20f4a598a86 0x297639386ba94b7 0x19ce1c586730e1d 0xb5c246812d0169)) (q (w 0x107c01a8418825b 0x29861f184d294bf 0x9c2531c1dd0ae1 0xcbc4064a6583ba) (w 0xcbc4014a678662 0xcbc43b4a6990e2 0xcf44304a6b9012 0x253c0a34a6d8fe6))) (q (q (w 0x23ac35e82fa94df 0x29c616680b48d7b 0x29ce3ff80f51175 0x29d62aa855b0c11) (w 0x21c441180f31005 0xef41fc845c94ef 0x1dda53cc41f0842 0x169c2a44a7b8cfe)) (q (w 0x139c45d4a7d8072 0x169a53fc7ff11b2 0x1762540c24504a2 0x1172541c5590802) (w 0x1d8a542c38f0726 0x84418a4a878f46 0x9f41b64a89866e 0x2a364e4836c9517))))))) (q (q (q (q (q (q (w 0x22a547c98d0bc1 0x1dfa548c02d0066 0x24f43b1477f8f46 0x24f6094835e8ec7) (w 0x1e5a549c9f706d1 0xb441914a95950e 0x27141894a978592 0x1e4c3364a9986d2)) (q (w 0x70400386c11537 0x982106c20d153b 0x1b7c1b54a9f8422 0x19b40034aa184ba) (w 0x28743ba466d8cde 0x2a8e3cd86e08cdf 0x27141b44aa58de6 0x27164e28314954f))) (q (q (w 0x2aa643c821110bd 0x1be2555c445072d 0x16b432646838d06 0x151e2aa85468df3) (w 0x16aa556c96b0f2d 0x1692557c0370072 0x1082558c2090b5a 0xd42d54ab387c2)) (q (w 0x26243914ab58066 0x19fe33f87048e47 0x1dda4c4c22704d9 0x178c1b6867f8cfe) (w 0x2ade140825a8eef 0x134c50dc4fd1435 0x2aee3bc87669573 0x92c1364abd8dea)))) (q (q (q (w 0x7cc1364abf848a 0x2b0e01b82709583 0xc52562c2110b35 0x1d9255ec59b157a) (w 0x17b42eb4ac78f36 0x17b64c6825c8baf 0x1cb23b2caa30ec9 0x1c7a396c70d0f26)) (q (w 0xe2c1e8870d0f26 0x1c7e27a8a0a87a3 0x282e42d827d0f85 0x282a551c25704fe) (w 0x16bc3264a0b922e 0xe7425983969593 0x1282565c4a3093a 0x2b3e25b8acd873a))) (q (q (w 0x178a568c46909b5 0x2a3c12f4ad38b5e 0x25de4bb81de951f 0x107256ac3a30841) (w 0x13dc1cb4ad78062 0x2b6e27a84d295b3 0x1fda56ec4f709a5 0xdc0aa4adf866e)) (q (w 0x12141cb4ae184da 0xffc4dc849d15c7 0x2b9e03c841c95cb 0x1272574c39d0831) (w 0xfec26b4aeb876e 0x2bbe0e482a895db 0x2bc624383c5072d 0x2bce25984b7072d))))) (q (q (q (q (w 0xc2a57ac2ab05d9 0x11fc1cb4af78386 0x2b6627a8ad895f3 0x1bce379879b0e49) (w 0x284a57dc22904e1 0x17b42f14a138886 0x1126224841895fb 0xbb257fc1f503bd)) (q (w 0x1e5c3264b0192ee 0x2a6c38646858d0a 0x18a2386c38b000e 0x55232dc65b05b2) (w 0xad41764a9b80ce 0x2c1615a83269607 0x552583c3430649 0x1512584c067032a))) (q (q (w 0x841cb45458aaa 0x27e42944b0b838e 0x14641c9851a93f3 0x146e21d852c8a33) (w 0x1dea586c46909ad 0x11a424e4b0f8ea2 0x14041ed84d89623 0x2c5624586089627)) (q (w 0x106258bc46709ae 0x2bac2514b1987c2 0x9cc1368a0a95d7 0x2c764af85289637) (w 0x3bc26e8b1f8286 0x2c862348ad109a6 0x183a576caed09b5 0x15ac2a34b23856a)))) (q (q (q (w 0x2c9e3cd86b6964b 0x2ca61df83b50ae1 0x135c595c03909a5 0x2cbe19e8368965b) (w 0x181616786050c4d 0x131c313c6850e71 0x126424b84908d0b 0x104452a85268e73)) (q (w 0x16bc2cb4b31885a 0x2cd61dd80269667 0x2c9c39d4b378402 0x3f426589430e77) (w 0x12fc25e8396964f 0xf3c07a84ca897b 0x136c01d8324897f 0x1de439e4b39821e))) (q (q (w 0x167426387678ece 0xb3c16c83209677 0x2cfe4af852c967b 0x1642178b41828a) (w 0x2d1607981429687 0x128a5a3c0270129 0x138c2654b498746 0x2b0656082709697)) (q (w 0x2d36334866106bd 0x14a256bc03915ad 0x2d462648b4f93fa 0x168a5a9c2b5108d) (w 0x6340ab4b558b8e 0x2c3e587874e96af 0x182a5acc2870bc1 0x15fc5ac4b5b856a)))))) (q (q (q (q (q (w 0x2d76234884e96b3 0x18940e785c50b1d 0x19c0c6814e96bf 0x14b452a840e829f) (w 0x2d8e59f814296c3 0x1fca5b2c42d0bbd 0x5d45b3c811020a 0x8ac5824b6982d2)) (q (w 0x76c2c3856e96d7 0x2dbe214852c96db 0x77a5b8c4af0a51 0x1d242944b7383e6) (w 0x2dde18282ea96eb 0x215a38bc7170715 0x2dee42f8b798c5a 0x5625bec0c30fa1))) (q (q (w 0x27dc3264b7f80ea 0x2e0e211852a9703 0x21825c2c41d0e8e 0x1c245974b878cc2) (w 0xcdc1894b898ea6 0x177c58785269717 0x2e3e39185de971b 0x17645c8cb6d039d)) (q (w 0x15ba5c9c5430492 0x17145c84b9583b6 0x1e6c392891910b6 0x215427186470f32) (w 0xb8c2b74b918b5a 0x17625afc54316be 0x21445af81c30cca 0x2e4c2d583cb1722)))) (q (q (q (w 0x12741cc83a3109a 0x184442a83930936 0x218430784870c4a 0x2dec2a186090c42) (w 0x2cac58b4b5f909e 0x150c304848b16be 0xe9424d4b2b96f6 0x2e4607e8b6296bf)) (q (w 0x149c21d806b0f59 0x2e5e21685e29727 0xb925ccc4a50939 0x7140ef4b9b83be) (w 0xb3c3144b9d85ca 0x150c5cfc6090c1e 0xe5c2e38b7b1743 0x14aa595c8551656))) (q (q (w 0x5bc4084ba393fa 0x170c2328396974b 0x2ea60d387d0974f 0xb925d5c1fb05d5) (w 0xcc0ab4bad8602 0x16ac01b84d8975f 0x119c1cb83fd080a 0x1c46388838a88cf)) (q (w 0x1e7c5d8c6330c8d 0x2e34293874f0ea2 0x217c506884d085a 0x39a3a7c86109c6) (w 0x1d2424c852b02b6 0x1e642c7879b0ada 0x18a416d8647038a 0x191a3ccc611136a))))) (q (q (q (q (w 0x18e431a85df0cde 0x2ed615981ce9767 0xbaa5dbc5431729 0x2edc0fc85730932) (w 0x182c5da866b060e 0x1f44426842d0f32 0x1d3c25284af141a 0x10042e5886109c6)) (q (w 0x21541cb83fd0b8e 0x2dec2a18b2b0b5a 0x1194290885f10b6 0x25ec2b943079656) (w 0x15d42ef474f8ada 0x2cac1838b5c8f33 0x25ee31b8648860f 0x1e8c37f879706d2))) (q (q (w 0xcc407e83150de2 0x211c0ac88491022 0x8ac01b866902b6 0x218429e82090066) (w 0x171c20284010b56 0x124c24c839707fa 0x2cac2d6885508ca 0x150c3a7885f0a86)) (q (w 0xc1c428885516f6 0xc1c233884e860f 0x2dec2a18b2b10aa 0xc1e5958855174e) (w 0x169a233c3df0b51 0xc5a2d4c2090796 0xf6c56e46f181fa 0x16360fc858c8f47)))) (q (q (q (w 0x132a56ec1a10f59 0x30c2604b2b81fa 0xe2a5aec49b0946 0x14fc30447158e2a) (w 0x21225dac611174f 0x5cc1b44bb78cc6 0xc0c1734bb985f2 0x277a5ddc2b50186)) (q (w 0x56c0b7817b16ce 0x2ef632f886096cf 0x10445dfca550a55 0xe2a5e1c0591783) (w 0x290c296472d8e5a 0x1cfe3a8873e978b 0x136a5e3c48509a5 0x2cbc3f94bc9822e))) (q (q (w 0x124605884909797 0x14a25e6c4b316bd 0xec2d14b899712 0x2df25e8c5a5179f) (w 0x17925e9c84905f2 0xe8c24d4bd58846 0x2f66556864a97af 0x2f3e5268543179d)) (q (w 0x5125edc30716f6 0xe642094bdd80b2 0x26d62ad89b497bf 0x162a314c55b0c51) (w 0x155c2c7458b8aae 0x17662ac85d88b1f 0x17522e9c5590ba5 0xd8450545d58ab2)))))))) (q (q (q (q (q (q (q (w 0x2bc62ad8af09417 0x196a302c55b0c09 0x6cc10a465b8916 0x16062a78580842b) (w 0xe6a30fc5530c3d 0xdfc1e9439b86fa 0x85e0d9821687a7 0x18722c1c54f0b05)) (q (w 0x6d4157461d8aa6 0x16fe2a885be855f 0x11822ddc5510b75 0x6cc10944618702) (w 0x7560d881d48427 0x175a2a0c1b70a81 0x1cc57d45d78ab2 0x2c6e1b08b1a97c3))) (q (q (w 0x1af2374c1b50dd1 0x6cc10646bd908a 0x19e633c8006841b 0x1a33dc67b000d) (w 0x19d400346718ce2 0x1e33b80068ceb 0x70233bc6c10381 0x1b140e046c18d86)) (q (w 0x1b1636381c08d87 0x9020e0c6c90381 0x1c3c1c542418dba 0xe2e389838a8d8f) (w 0x18c2364c7890c61 0x1e3431846dd8f16 0x18c63c286308e1f 0x902357c79b0d5d)))) (q (q (q (w 0x1e4435242418f36 0x1a463bc86908d4b 0x1ac2353c7510d4d 0x1c2c34a46b18ea2) (w 0x1aa638586a88d2b 0x1d52359c70b0d65 0x1e4c38c470b8f26 0x1a3e3c9868e8e27)) (q (w 0x1b3234dc7930d35 0x1e4c36a46cd8f26 0x18c63c986308dab 0x1b02338c7950ce1) (w 0x1e5436346c18f2a 0x19d63c386748d8f 0x1c42361c7870d85 0x1dc400347118f0e))) (q (q (w 0x1b163b886c4800f 0x1a2a1c5c7710715 0x1d1434c468b8e8a 0x1a863a286a08d33) (w 0x1cc2356c7450d59 0x1d1439b47198e8a 0x19e63a286788e63 0x1a3238ac7450e29)) (q (w 0x1bf4369468d8dfa 0x1b6e37e86da8da7 0x19ea37dc6fd0df5 0xe0c2a0467b8dfa) (w 0x15542a445418a9a 0x181624086048a93 0x175a32dc55b0cb5 0x118c56d45d78802))))) (q (q (q (q (w 0x1cde01b8a7c8dfb 0x1c923a2c16d1685 0x2804189475194ae 0x1dc607b8b8a8eab) (w 0xc4c3bccaad0c91 0x1e1e19783688f0b 0x178a3c4c2f906d9 0x2dc24e478b8cfe)) (q (w 0xabc33c86ec8f1b 0x1e4e0e882ea8f23 0x2c523aac7550d6d 0x1204307479588fe) (w 0x29740a2479b8c16 0x2f5a56dc41514fb 0x2cca58ac4650966 0x14fc1e7864d152a))) (q (q (w 0x14243ca884f14da 0x21842d784dd09ea 0x59c0d08bca9687 0x20443e8853d0f5a) (w 0x31406184230862 0x1da43848729081e 0x199442d8b330ed6 0x212442c866110c2)) (q (w 0x2e2e42f866917a6 0x204407e83310f09 0x184459180c5108e 0x14fc3cd86090556) (w 0x126c24e83991716 0x16bc596884f079e 0x216c4268b4310c2 0x198433488490cca)))) (q (q (q (w 0x2f6c42c8855072e 0x21541cb84650966 0x2d0e19d867c8f0b 0x2e2e48b8a6d06d5) (w 0xe5c5bd8b150f09 0x2824265478590aa 0xcdc27380f70c9a 0x2e9e22f8ba6962b)) (q (w 0x165c1cc853f0e9d 0x1dcc5298a87081e 0x108c22789170bc6 0x2a1c29f85969797) (w 0x193422f8797173e 0x13742868a6d0d0a 0x2f8e322839310aa 0x29b42738627097d))) (q (q (w 0x1dda313c6450fe6 0x1eb448b82f90862 0x21240ce81a10fa2 0x245c1b5477782b6) (w 0x20443d081950e12 0x29b431384e70c9a 0x14f40ad87770fe6 0x217c2d78bcb17c6)) (q (w 0x19a4332884910b6 0x1e145bd8855079e 0x189e3228bdb10b2 0x10f43bbc3a314bd) (w 0x1e145bd8627109a 0x2f2e314860c8c4f 0x2ca5f1c53f0c1d 0x4cc5f2c13705ae)))))) (q (q (q (q (q (w 0x1e2e3c5836a97cf 0x1f4417c8173165d 0x19343d087090972 0x19a442484e7067a) (w 0x28344264be990be 0x2d6a5f5c3cb079e 0x2ccc324853f0c22 0x1bfc3808a87143a)) (q (w 0x28ba5f6c5af06d2 0x2fc61948bef856a 0x1e425f6c85917da 0xc4c199800d0172) (w 0x25ac50e8143028a 0xda437f8701125a 0x2fb442380fd0662 0x17cc417884b02ce))) (q (q (w 0x217c17c885b0b5e 0x2f9a3c8c85917d6 0x14c429c8393009a 0x4da5f3c1050972) (w 0x20425f6c32901de 0x12e43e88be70f22 0x14dc4248be90fe6 0x189c3c28b7b0cd2)) (q (w 0x2f6c42c885b0b5e 0x117c30646278cca 0x10425f3c2ab0f23 0x1642188a7d94fa) (w 0xaac22f8be297d3 0x189e3138b8697c7 0x165a4abc2ab12ad 0x43c4234b87958e)))) (q (q (q (w 0x2cbc1b487f30662 0x1fcc084881097e7 0xbe45f9817302ce 0x1f4425c893297e7) (w 0x165c3b5870917e6 0x134c5cf83cb0a7e 0x216c2d7846915da 0x1984332884910c2)) (q (w 0x216442a885f0cd2 0x213c27b839317b6 0x2172313c7850c4e 0xda23c2c6270c56) (w 0x28242644bf38e12 0x1e163c2885e97eb 0x21745fbc62b10bd 0x2e1e5c3872497f3))) (q (q (w 0x2fee2d783cf0d09 0xcdc07b8bf50c95 0x2ff6393841497eb 0x192c3b885f90991) (w 0x300612485d897ff 0x30162d18c038b56 0x266a603c0b70941 0x1c543b7499b8556)) (q (w 0x118c596476f8b76 0x302e0c889dc9813 0x25d25fac4e717e9 0x177a606c5b90b6e) (w 0x2f643b84c0f8b5e 0x17d627385fd0bea 0x12722fec3e11809 0x3dc5ff4c0588be))))) (q (q (q (q (w 0x19fc2f24bff89ce 0x139c2644c1186da 0x1e243e84c1381ea 0x68c0ce8849122e) (w 0x11823c4c1a102b6 0x1c74399839b070e 0x132c00880a50cf6 0x16fa60ac919098e)) (q (w 0x305e2ce8597046a 0x27e260cc855039d 0x1cb42304c1b82f6 0x30761e784c68e5b) (w 0x441cd4c1f88be 0x10b420889191843 0x4433d871c9847 0x309e060849c984b))) (q (q (w 0x30a62888513072d 0x18b431c8b8f1845 0x16b41838859079e 0x11942484b8f8956) (w 0x29433d44918c42 0x132c615c0110e3a 0x2cc46118919098e 0x2e3442c857d079e)) (q (w 0x20bc42585ad060e 0x15045c34c2d885a 0x1c5438d87571846 0x76c5bb4b878d8e) (w 0x103c38d8c209847 0x12ac29186c70822 0x30c60c08368985f 0x30ce0c08b670fa1)))) (q (q (q (w 0x245c3204c358a5a 0x1f440cd81991092 0x14b427284af0fe6 0x126a61bc15b0a56) (w 0x2464263839908be 0x198c61a88489873 0x30ee235849a986b 0x15b22ddc76d0b75)) (q (w 0x132261ec3a10b0a 0x138c5de4c3f88be 0x150c1d0856c977b 0x2f6c1e788589883) (w 0x12841cc83a1081e 0x294c31688570186 0x2162621c4a50e8e 0x215c2d685af179e))) (q (q (w 0x198c430862d1766 0x310c2958b671092 0x2fdc42e885b085a 0x2d9e42f84af0fa2) (w 0xc1c5d9c5431879 0x15ac5bb8c189887 0x1824306849f0566 0x173c1cb862108ca)) (q (w 0x173606188550b9a 0x150423087190ead 0x2d2c2638597014a 0x191c3cb89fb150e) (w 0x2dde17f82e68e33 0x127c0ed86071832 0x161461e83a10ae2 0x1c6443085cf0b9a))))))) (q (q (q (q (q (q (w 0x16b46218859079e 0x127e061885710ba 0x17362088c21081d 0xda42ce83310425) (w 0x1d5c3848abb0a82 0x1d0439e85b50dae 0x131c38c87110e2a 0x21641cb83cf07d2)) (q (w 0x2f3c1d0845f08ca 0x30c24f84a1093a 0x18b431e863510ae 0x197c42488611866) (w 0x12bc3e88b670cce 0x215425284ab094e 0x217442f884b10a6 0x30ac2e6449f97ee))) (q (q (w 0x2cc426384cb1232 0x15d44ac8859079e 0x30b45c683a70742 0x10b4417884b0b5a) (w 0x305459845b590ae 0x16d45e78859079e 0x1d1c42b8a5313f6 0x212c21685270c5a)) (q (w 0x2fdc42e885f105e 0x30cc42445b5893e 0x2f3a38cc6670b9f 0x18643234b679886) (w 0x308638c8528982b 0x1c6c23083870b99 0x29400386710e5e 0x104426584c70022)))) (q (q (q (w 0x1d1c52989fb081e 0x260c42340118a4e 0x192c198859d0652 0x2e7c42488610a7e) (w 0x2a1c50e86670cbe 0x11c461087470e92 0x29422f872d08da 0x215426584c701de)) (q (w 0x21641e7884b10a6 0x1d1c4fd885d16ce 0x10a421287190a52 0x2d9c42c83cf0022) (w 0x16d442d862d10ae 0x217c417884b093e 0x168a008cbf710ba 0xf3c42c83878a86))) (q (q (w 0x215c617849f8796 0x137c270884b10a6 0x20be1d084a08b6b 0x1c6c29184a5171e) (w 0x212c42984ab0d8e 0x260e42b84df09c2 0xda40288bed0999 0x1274424891708be)) (q (w 0x149442a83970cc6 0x218425787d10922 0x1fcc42e84dd09c6 0x20bc42d84a509ca) (w 0x179411d8915079e 0x1d343b98c370bbe 0x1c9c529870914ae 0x260c2da872b0e4a))))) (q (q (q (q (w 0x148c25284e310b6 0x12ac388876d10ba 0x137c270884b10a6 0x2b1c60b423b90ae) (w 0x21641e78c2f0e4a 0x30c11d85db16ce 0x18f431c88570a82 0x1f443b687570c5a)) (q (w 0x12ac25787110e2a 0x217442f884b10a6 0x137c27184e117ee 0x3104183423b8022) (w 0x1c6c2e683cf10b2 0x177c2ba857d0d8e 0x215c42588530b5a 0x16d633185ce8a4b))) (q (q (w 0x215c292849f0b99 0x1c6c42d842d10be 0x127e42588530d8e 0x1822292c9e71869) (w 0x245624385cf88ca 0x12824c1c6210b9d 0x2ef40084b678186 0x25643b98798971f)) (q (w 0x2e1c2e6885914a6 0x1c6c216885710ba 0x1c6e42588530d8e 0x1e6615986230c15) (w 0x25642e485891832 0x1c6c1e788590a86 0x215c42e83a70742 0x14943bd471b8b5a)))) (q (q (q (w 0xf3c5c3857d0bbe 0x16b438d830710b2 0x2fdc42e884b10a6 0x138c43084df09c2) (w 0x217c316823b0022 0x14965c7885b085a 0x1d345298a7b093d 0xe9c2da852d0e8e)) (q (w 0xbaa24fc85b085a 0x30641778bd303b6 0xca41ac835706d2 0x18045ae471b9092) (w 0x1c6c32e862110a7 0xf3c5b083990e9e 0x1d4c3848bcf10b2 0x127c33185b50a5a))) (q (q (w 0x2e3c42d842d0a4a 0x1fcc11d862d10ae 0x138c26f84e510c2 0x217400884dd09c2) (w 0x148442f885517ee 0x8ee01a84d88023 0x5ec5db449f82aa 0x1c443a184f28a4b)) (q (w 0x170c1ed85a289e7 0x1d0e08684d88e23 0x2cb25c3c353039d 0x18ac42e8b8f88d2) (w 0x4442784dd10be 0x2fb633e8760977b 0x14a260bc3a10935 0x211a610c64b13b2)))))) (q (q (q (q (q (w 0xca41988a6d1672 0x14a43a48a1d0c96 0x11a433387191092 0x27a42944b398c8a) (w 0x2fcc3a94c2b86d2 0x21242948bf38662 0xad442386670e32 0x2ce430886370c1a)) (q (w 0x1c66315885d08d2 0x21545d0838f17b5 0x16bc5d885de9673 0x29ec50e8b3910b2) (w 0x10b4293874d0e92 0x2ef4322871910b6 0x2174234862d10ae 0x44427885f0c56))) (q (q (w 0x211c01d8b048e33 0x50c5a28b2101de 0x3143e8881102d2 0x126c251895b016e) (w 0x140428283a10fe6 0x1d4c35f8b2d1436 0x197c42d842d0a4e 0x2174234871910c2)) (q (w 0x2154316862b10ae 0x2ef4008884f10be 0x2ce60868ad08e33 0x18ac42e80c31621) (w 0x1c6425284af0fa2 0x4642f8011109e 0x45c38cc3e709b1 0x2ef600e82069763)))) (q (q (q (w 0x1042616ca7101d1 0xe342ec4c2f8796 0xe1c2d583070492 0xee42b74c338a86) (w 0x26d45ce4c358ae6 0xcbc60d4b9d8c52 0x30de16c86289837 0xc92620c9f50285)) (q (w 0x31161158c438216 0x311e2ba83990ad9 0x135c30680ef1429 0xa1c17b89b29893) (w 0x2e2e5c588489897 0x29b63f98a6d1771 0x1fcc42481771715 0x29b45d44b8b8f5a))) (q (q (w 0x2162536c8491716 0x215c2f189590b5e 0xefc1da8929122e 0x2e2e313842308a6) (w 0x303417b828706cd 0x1934325861b0c32 0x1e263c48a6c9753 0x29b61a182210649)) (q (w 0x30ea2dbc5b70bbd 0x2df25dcc38f0742 0x2f4c384836d02fa 0x26e43be87ad122e) (w 0x189c4248b8b08a6 0x1fcc02c8adc96fb 0x3144088c13028e 0x126c250845f016e))))) (q (q (q (q (w 0x27ec31688570742 0x56c3c486ff125a 0x213c42d8b7d0a7a 0x218442f8b8f0cca) (w 0x21445fc8627096e 0xe845bc47898022 0x189c25b885f1222 0x2c9c5b5884695bb)) (q (w 0x2df661983cb0072 0x2c9c3428bf1108d 0x2df442c83cf0b5e 0x3143e8881102ce) (w 0x128422f80b70186 0x18b442b83a10936 0x199442d8add109e 0x12dc424886110be))) (q (q (w 0x444288bf90c4e 0x2144334878909ba 0xad417247898022 0x2144330878895bb) (w 0x13fc1cb40118022 0x101460047898a06 0x8525bec5a30b56 0x1c6210ac6c30dae)) (q (w 0x5fc3d646d78226 0x277c0aa87d100ce 0x178a38cc15b1022 0x127a4efc4110e46) (w 0x19325c5c109030e 0x13c419b852b13b2 0xbac16482b697a7 0x14c5ef4bf185da)))) (q (q (q (w 0x25fa5efc1590942 0x170c2d1497f88fa 0x30362d68bd29803 0x248e24283ff1245) (w 0x32e03f80cb028d 0x1d0a619c33106d1 0xcc41b54c4d87ba 0x2d561ed8b54989f)) (q (w 0x169a628c5750ad9 0x740754c538456 0x1e161c7878498ab 0x306262bc9ff0991) (w 0xb9a60cc35706b2 0xcc44fc4c598562 0x2a4e549864a98b7 0x317615a82210641))) (q (q (w 0x30e652989fb1871 0xc8a62fc3ff072d 0x10b46074c61856a 0x319615a8b9a98c7) (w 0x19da633c1410991 0xcdc5ff4c698e16 0x1bc0c3815497ff 0x31ae1d1856c80df)) (q (w 0x1c660b48b690e31 0x10825b4c47d1255 0x12044954c6d80d6 0x261c50644818916) (w 0x31c616c832298df 0x1362639cb0f0bc5 0xf945064c758f12 0xf944a485aa98ef))))))))) (q (q (q (q (q (q (q (q (w 0x2da62428b689293 0x31e600887771099 0x1362600c3d71801 0xf8c5064c7b95ae) (w 0x31fe1df874e98fb 0x145a640c45f0945 0xa1c33e4c83871e 0x321e1b68c858506)) (q (w 0xbaa644c2bb0dd1 0xf2c20e4c8b83be 0x2e965d28848991b 0x2e9e5998ba7098d) (w 0x1872647c0c516fd 0x2b8a30ec7150f06 0x108c5f5478387f6 0x31fc63c4b8d971a))) (q (q (w 0xe8c42a854312b2 0x2e9a5f5c011109a 0x191c3088633171a 0x1d244fd8a87143a) (w 0x107a5c6c5af0e8e 0x2e3429384231726 0x216c5f588590746 0x21445fc885f10c2)) (q (w 0x2c8242cc011109a 0x1f441f188110e32 0x4442680c3018a 0x11a45a48b21816e) (w 0x214442c8b8d909e 0x2dec008884d17f2 0x250c5a9860c90b3 0x1f4440886210e32)))) (q (q (q (w 0x2dc06180c516ba 0x21445eb8b49077a 0x18ec5ea4b538746 0x1084035891706da) (w 0x198c2da83cb1092 0x1ddc5a9845f098e 0x1c2435f89fb14f6 0x21443a987470e9a)) (q (w 0x4442683a317f2 0x2dec2da852896f7 0x216c4288b8d10a2 0x21345fc885910be) (w 0x16d642f8b790022 0x107242cc6bf1285 0x2e360358b7b87ca 0x25de15a89771605))) (q (q (w 0x18b442b83a316cd 0x2e4e25284af0fa2 0x21442da8011109a 0xf5c49b45b590be) (w 0x2e9e1eb8418926f 0x31aa555c43f1555 0x2ba25eacbd70c02 0xf645064ae9888a)) (q (w 0x21343bb8b7897d7 0x204263cc85f0022 0x2d2405b8943018a 0x31fc590884e98ff) (w 0x15145a482b5108e 0x1afc38c86090c1a 0x1d4c3e88465090e 0x149c4ad839717b6))))) (q (q (q (q (w 0x31e4211843f088a 0x16d45fc885110aa 0x11162528011109a 0x2f5c3bb84651555) (w 0x297a423c8550e33 0x211c5bc4b21873a 0x2fe42228011109a 0xe5a222c85f0b6a)) (q (w 0x2be22dac5451306 0xaac305484787f6 0x2f6e587852c95f3 0xe5a63cc3e10e85) (w 0x30243bb83bf189a 0x1524317885718d6 0x1fcc26e885518f2 0x2184271884f09e2))) (q (q (w 0x444268851088a 0x13745c7485790ba 0x138c4278857189b 0x215e428844510c2) (w 0x11aa63cc447122d 0xf0c3a74c7f88fa 0xff45064c918ada 0x268c60c865d0802)) (q (w 0xe4c3a78b5d0c0e 0xe8c32f8855071a 0xe5c63c85e296bb 0x2d4c32e84650b5a) (w 0x1c2435f8a7b0e36 0x108c29687530e9a 0x137442a8b5d0eee 0x111442784e50fe6)))) (q (q (q (w 0x216c42f866310a2 0x197c008884d17f2 0x214c3a7471b90ae 0xef41df8bd490a7) (w 0x1c6c31088530eee 0x2fe432f83a310aa 0x2e4c008884d10ae 0x217c4288011109a)) (q (w 0x2d8a310c85f16f2 0x3134222471b8846 0x1792310c62117f2 0x10ec28d8853961e) (w 0x2d4e1f1841c90b7 0x1eb63d68183176d 0x5bc408810500dd 0x13943f986631092))) (q (q (w 0x21443108857088a 0x18843d68011109a 0x1be428884f10ae 0x1fcc3318b8b1749) (w 0x188442b806f0a4a 0x1eb4428844509ba 0x1be42b862110a2 0x2fdc42e8b210c4d)) (q (w 0x4442687851426 0xc52008c06f10aa 0x133c24d406f93fe 0x133e1ce8910888b) (w 0xb92292c39d0935 0x31cc28d46218556 0x3dc26447858876 0x21362ba85e48f5b)))))) (q (q (q (q (q (w 0x1762428c5430e9d 0x215632786290392 0x9b242bc10502a9 0x316a5aec5a70bd6) (w 0x11343bb4b7989c6 0x2e4e11283249717 0x1b2a5d2c4dd0c95 0x7ac11c83f508ee)) (q (w 0x215a11cc121023e 0x12e4250447780ce 0x2e262788b888d97 0x128c25283991789) (w 0x27ac6274bb7893a 0x150c2d549eb89c6 0x2fde19b864c97ab 0x190a5fcc67f15a5))) (q (q (w 0xbe461545818b02 0x1b7c12e4c19895e 0xd341a481ce989b 0x31ce07c867a98b7) (w 0xbcc63cc33906d1 0xda4162864a9927 0x9e433b42c58672 0x27146274c9584ea)) (q (w 0x3ec33c4c978662 0x143428483969933 0x32762728c1a9937 0x327e19582f106d1) (w 0x328613a82790381 0x328e19282cb064d 0x9b2628c53f18a1 0x9f44f54ca58536)))) (q (q (q (w 0x150c48a4ca78306 0x32ae03b84209953 0x32b629489fd098d 0x2cd252aca550821) (w 0x32be046809103fa 0x25410283c7168d 0xe1c2a18c029963 0x18fe31f86469807)) (q (w 0x2a22659c1d904d5 0x3d40a24cb581ee 0x32e620285a6996f 0x1fba65dc65f104d) (w 0x2ab45644cbd82f2 0x1072556c3371512 0x286c26b4cbf80d6 0x248c01884d49983))) (q (q (w 0x330e1f184190842 0x292e21d8a4b1591 0x303a662c33d1525 0x2ba44dd4c0f8846) (w 0x8442f649bb8832 0x27141b545ed95a6 0x1282664c32f198f 0x11fc62f4ccb98fe)) (q (w 0xed462fc4db09b2 0x107c4bf84a0999b 0x12741db83a492ff 0x11a43074ccf8946) (w 0x1824167860e99a3 0x8cc54e4cd388d2 0xa2c5fc8c4e953b 0x33560ee82ea97f3))))) (q (q (q (q (w 0x96a66bc1810fb5 0x5dc1b54cd98422 0x11343dc4cdb865e 0x337613f827d11a6) (w 0x166a66fcaa50621 0xf0c2b84ce18eca 0x33961d1857299c7 0x33362108ccd0839)) (q (w 0xe5a673c11302a9 0xadc1734ce98742 0x2fc40ef81c503ea 0x2b4c587852e99d7) (w 0x2c3e2788aac8a5f 0x19da676c5ad0b4d 0xffc22e4cef8daa 0x33c6210841d073a))) (q (q (w 0x2372679c6e704b5 0x33d62aa855718d6 0xe8c56a897f1691 0x11f4249898092ff) (w 0x1b7e36f825a9303 0x167267bc3d90839 0xe8c2b84cf98796 0x33f619b880699f7)) (q (w 0x98267fc2510bb1 0x15d42f04cdf99be 0x340e25284a09a03 0x2c82682c4c10939) (w 0x141426c4d079372 0x108c6464d098212 0xc440e886209a17 0x1886373868304b6)))) (q (q (q (w 0x2bd21cfc39f19c5 0x9540e74d0d83a2 0x344616582b69a1f 0x344e33886cf03a9) (w 0xff62d283fd0b55 0x345602d80630f51 0x345440c80570f69 0x345e21885e49a2b)) (q (w 0x29562168a550a59 0x220c40a816d0f61 0x346e23486089a33 0x1fea68ec11102a5) (w 0x347e433881901e6 0x21d441380f3100d 0x348e27885289a43 0x3462692c5c50b49))) (q (q (w 0x349e0ad8095134e 0xc92694c42d0821 0x33fe1fe85a519fe 0x34ae43f80631029) (w 0x73a696c8e9039d 0x73a697c293051a 0x1d442084d3190de 0x34d6018826c9a67)) (q (w 0x289269bc1110649 0x11fc2354a258496 0x1b2c33544d189a2 0x34ee41081ce9a73) (w 0x26d269ec885039d 0x55a69fc60b0f36 0x15ca06fcc2701be 0x150c2b74d418a86))))))) (q (q (q (q (q (q (w 0x351616883209a87 0x9aa6a3c65f1115 0xc926a4c1fb03ea 0x35126a5c219157e) (w 0x7d41344d458592 0x10ec459426983f6 0x13944064d4d885e 0x2fc06f4d4f89c6)) (q (w 0x202c25787ca81bf 0x232425787da9aa3 0x21ac27287f49aa7 0x355e52984109aab) (w 0x356633e87590a81 0x1042207c3cf081d 0x2ff439e4d5b879e 0x2d425fec4c70732))) (q (q (w 0x4541924d5d89c6 0xe4c2358d049abf 0x13c44654d05871a 0x23fa6a7cd4f0ffa) (w 0xcc1924d618c26 0x2b426b1c11102aa 0x18443c84d65806a 0xe341c7851c8f23)) (q (w 0x29fe6a78a7e9acf 0x1e126b4c5af1049 0x9b26b5c4af02fe 0xe5a6b6c22500d2) (w 0x11626b7c44f08a6 0x179e20083bf0bce 0x6a6b8c3e70e85 0x14aa005c3b30016)))) (q (q (q (w 0xcc137401b885a 0x35ce0fd81f51a92 0x35d614f82a31a75 0x206a6bbc05304d9) (w 0xf3c2654d79879e 0x115622a83969af7 0x163a6bec10f09ad 0x36061018d7f8786)) (q (w 0x1bb40ea81bd055d 0x3c05186790da2 0x96c12e8311062a 0xd9c37f895112d6) (w 0x8442cc41bd8422 0x3616271881a9b07 0x361e1e183b712b1 0x300c1248b6d1a75))) (q (q (w 0x36262a183870b56 0x94c12881390fdd 0x20b42d685d9162a 0x362c15a88129b17) (w 0x1e542d28d3b1a4a 0x20841fe83970f36 0x2db42ec4d8b8a86 0x18942478d8b0386)) (q (w 0xe423289830c12 0xe841cb83e71036 0xf2c01d85a507fa 0x36226c5c5431042) (w 0x11944c186090c4a 0xb9a6c4c5430726 0x363e1598d8d9a7e 0x76c2b7820305d5))))) (q (q (q (q (w 0x2e7c24c8d8f1a76 0x20846c483970b8e 0x362c2d583870492 0x199440e4d898a86) (w 0x36261d08d889b17 0x363e2e18585072d 0x363c2c7838d1805 0xacc305879b0c46)) (q (w 0xec11183871a76 0x150c2b981f91042 0x34ea6c8cd8912b2 0x15cc0fc85c90f32) (w 0x36442d28d8912b2 0xa045474d938a86 0xf9404787a91a2a 0x7444ac8575156a))) (q (q (w 0x16b42d58d890ae6 0x20442a18d910b4a 0x163c1df83c703ba 0x36244ac857303f2) (w 0x1764129824d104e 0x36442d28d9307fa 0x18942e748118a86 0x20446928d8f1a76)) (q (w 0x25642b981f91042 0x150c6c885a51b12 0x20461f0841c8b9f 0x2a3e22580710839) (w 0x1f326c4c3bf0b1d 0xe4c22d4d91895e 0xf3c4814d93871e 0x126c1dc8b5e9b2b)))) (q (q (q (w 0x366603989ae9b2f 0xb926cdc03304d5 0x30c1754d9d856e 0xd541a98d3a9b3f) (w 0x26fe11489be9b43 0x20a26cdcd9b04dd 0x18ac4118da38b9e 0x4444d74da58c5a)) (q (w 0x137426b8a7e9b4f 0x1b1c00281d49b53 0x160c3ad875d0d9a 0x92002c54f03d2) (w 0x1d6e25080eb0776 0x269c3d481831039 0x36ae27b8af2934f 0x27b26d6c0af01d9))) (q (q (w 0x175a4f6c32f02f6 0x155c2c645d7849a 0x269e4d38d188b1b 0x1cda005c1e70015) (w 0x12d424847378aaa 0x34662ac8d8e8923 0x1cb25cfca75173d 0x154c30e472d8702)) (q (w 0x349e09e8d268c3b 0x17d2248c5110921 0x60460c45f5866e 0x1e6c314860a9833) (w 0x36be6b7853c9b1f 0x25d26d8c0b71621 0xf846664db3847e 0x36de4f385289b6b)))))) (q (q (q (q (q (w 0x36e645c842f0f91 0x36ee3d3842f0ff5 0xc046dec2fd039d 0x2c561e78b149b7f) (w 0xb9a6e0c6651105 0xe942504dc38596 0x1d2450e8ac89b8b 0x372601b8d349b8f)) (q (w 0x372e2b78c350b1d 0x37362ba839914c5 0x373e47d8577121d 0x2b8242bc07310ad) (w 0x181c2a34ae180e6 0x2fb65f685829ba3 0x22a26e9c0c519d5 0x26aa6eac7b90862))) (q (q (w 0x30c3e649ab80da 0x16941fe85d89baf 0x376e47681ce9bb3 0x1e126eec0c519a9) (w 0xf3c2664ddf8b5e 0x378e1e7859c9bc3 0x37966098a090c95 0xb9a6f3c341145d)) (q (w 0xad469f4de98186 0x1d9e3b3859c9bd7 0x37b66c781db0a89 0x2bca6f7c2b515ba) (w 0x7cc56e4df18a1a 0x15546df4df398ca 0x25e64bc807e9b7f 0x73a6fac555039d)))) (q (q (q (w 0x10c445a4df78562 0x139c4644df98f8a 0xf545794dfb9016 0x37fe01c83249bfb) (w 0x19ea700c0f10cf5 0x381638b8e038176 0x2f22703c10f09b1 0x19bc5694e0987ce)) (q (w 0xd346fb466f9592 0x37da705c327064a 0x1c5a706c29d0542 0xedc5714e0f990a) (w 0x2b4a571c49d0946 0xca41904e118862 0xc9c0188abe9c27 0xd0c6ec4e158642))) (q (q (w 0x376412685a49c2f 0x386e14087a89c33 0x107270ec1dd05c9 0x37da70fc0330076) (w 0x388617382eb03b6 0x76c4b4c9691045 0x388e1a183411a76 0x1e4626487910c95)) (q (w 0xb92712c62d1045 0xd0469d83011c46 0x18ac4154e238686 0xad4714c8291c4f) (w 0x173c4124e239c46 0x35246fa4e2b9052 0x31c45ad4e2d9a8a 0xdc01d8ad098e3))))) (q (q (q (q (w 0x38c64e483669c5f 0x73a719c7e1039d 0x37d46c74e3591c2 0x22b40e74e378602) (w 0x38ee07987fc9c73 0x269271ec145126a 0x2012670c21119c2 0xc44189821101e6)) (q (w 0x38fe71e86b71402 0x22ea55ec2111579 0x38ea720c8a9079e 0xf3c5934e3b81fa) (w 0x3916104826a9c87 0x1e92723c05b1169 0x1fba724c17902ea 0x1fd2725c0f701fa))) (q (q (w 0x5a43dc4e4d81ea 0x265449a4e4f82ca 0x3140ab4e5184ba 0x97272ac0531ca7) (w 0x23740e74a35946a 0x9744f784109caf 0x396602b8e5093df 0x11a45768ae309ad)) (q (w 0xee41e189109cb7 0xed41de89109cbb 0x159c1f18d969cbf 0xe5c3c187951222) (w 0x135c5768ad11cba 0x18c4b0456788d2 0x19542694aed8036 0x11a471783e70b4e)))) (q (q (q (w 0x169c32a84d89b2f 0x39761f380330062 0x8ac2d58dd1064d 0xdaa6e8cbc9022e) (w 0x17ac70c4e6184fe 0x10242ec4e198b4a 0x15840f485828813 0x399603188a89cc7)) (q (w 0x1452733c0631395 0x39a609a813100a2 0x39ae13e805714dd 0x343e01980291a1d) (w 0x39b655189171115 0xa925c0cb811365 0x16bc6c14e6f83f6 0x2340fe82a49ce3))) (q (q (w 0x59c41142a58122 0xb741354e738fc6 0x87c4c74e758642 0x139c6f24e778686) (w 0xad43064de5867a 0x2bde0e48af69cf3 0x6f273dc06f0995 0x18ac316832b05e6)) (q (w 0x94c12680909cfb 0x3a0626e81369cff 0x3f4741c0570289 0x3a1e1088e589d0b) (w 0x30c2744c4e90e29 0xce45a14e8b85f2 0x17842198db29687 0x10cc2db4db38bca)))))))) (q (q (q (q (q (q (q (w 0x3a3601b8b3c8b6f 0x3a3e27684e90e2d 0x2cf257cc61115f1 0x2d6c15a8d8f0456) (w 0x2dbe2558b6e9d23 0x1502744c4ed1d11 0x186c6ac4e938eae 0x3c0ea4e958c26)) (q (w 0x14b274bc25b04ba 0x3a6621b85df0762 0x3a2431fc63f0a4d 0x3a7674486469d37) (w 0x13b4274842d07a1 0x89470a43d189c6 0x372c0ff8d9a9c2b 0xf4274fc9cd03ba))) (q (q (w 0x279c5648ad31d32 0x1c143838a1d14f6 0xf462d7836b0e02 0x3a6633b86cd1d2d) (w 0x16f24b9c22912e5 0x8a413645bd87ee 0x285e0348a169d43 0x9b2751c4e30a55)) (q (w 0x3a9e1148ea580ee 0xe6a754c67b1d1d 0x37342094eab8e3a 0x1c547448c149b9b) (w 0x1dcc2ef85b7086e 0x15f474d45b78f2e 0x16de3cb85b70bba 0x1e5c2db83330381)))) (q (q (q (w 0x39c43b48a8713ce 0x37422dbc2770b5e 0x18f46db45dd87ce 0x30563258a930f3e) (w 0x305431b86351855 0x30ae0358b52982b 0x16ea6dbc4fb09b1 0xf5c2d345bb8d86)) (q (w 0xa2c68b43d78b86 0x287452b87909ba3 0x3a6e029826e8f23 0x1c32756c43b1d45) (w 0x11ec04b800d0756 0x14a4295864b07ea 0x48408f81450286 0x1ac434089e70f2e))) (q (q (w 0x13c418986f712d6 0x310204bc33701e6 0x12fa090c0fd09c6 0x11ee5ee83f58e76) (w 0x24d2386c4e50f59 0x10ec2f14d779aee 0x3ac635f89349d5f 0x3402759c0f90cd9)) (q (w 0xdea680c56f0b5a 0x265412e4eb5834a 0x138c07e87909d6f 0x2ad401b8ccc9d73) (w 0x3a246504ebb8b56 0x3f450a8eb89d7b 0x3afe1e78b2a9d73 0x169a760c38b0d91))))) (q (q (q (q (w 0x166a761c243049a 0x2a1c10885af07a2 0xcc413f836b0dfe 0x1146228845487a3) (w 0x1dbc22ac2110621 0x11d430e81bf057e 0x2874326864b07e6 0x1bfc38083ab12d6)) (q (w 0xcc41b589eb16f2 0x28c64441bf89c6 0x250a051c3150622 0x13c04843f3816e) (w 0x1dbe0ee8d9a8c3b 0x25ac4a1899b0625 0x3f41b586ff125a 0x27ae1018b949337))) (q (q (w 0xb925bcc63b0bc1 0x24d2165c2cb05a2 0xf3c5624b9580c6 0x3b160eb8d9c958b) (w 0xc52763c56104bd 0x2a9610889a5154a 0x3a126d6c2ff1b59 0x2032764c4e3163a)) (q (w 0x2322309c8090c26 0x14b2765c90f09c6 0x8946214ecd92c2 0x3b3e0858e0a9887) (w 0x40a768c3990ae1 0x982769c6750d56 0x1ada76ac147132a 0x1c34b4ed78f22)))) (q (q (q (w 0x3b6613780108d2f 0x242276dc27d1541 0x1dc5604edd8876 0x3b8601681389dbf) (w 0x2742771c4e30c95 0x172c2d34ee580ae 0x3b9613e8ee48b97 0x35343da842d0f85)) (q (w 0x2c7e07a8b1e9a9b 0x14b4271842f114d 0xa3c1364ee78a52 0x3bae0e88ed09dd3) (w 0x9ba776c063028d 0x3282777c29503ae 0x139458f4ef19932 0x3bce53a88e8963f))) (q (q (w 0x3bd613e805b1541 0x1ec25cbc27f172d 0x6a77bc87f00b6 0x2d2a429c42d10a6) (w 0x138c3db4b4b879e 0x36144164ef98f92 0x3bee26e81389b0b 0x3bf640380f51189)) (q (w 0x6c77fc9e91321 0x3c0e1fa8cb69e03 0x1afc65b4f0589ca 0x329e2178ca69e0f) (w 0x3c2645380f70ff5 0xbaa785c1db1b39 0xdb40e88f0d85de 0x96418a4f0f84be)))))) (q (q (q (q (q (w 0x3c4638386f706d6 0x2b72789c2ab1bd1 0x7bc33b4f1583b6 0x29ec2f041ef8cda) (w 0x187614f861c9e2f 0x4da78cc4231881 0x108c04a4f1b809e 0x3c7e27888089e3b)) (q (w 0x952167c2cf039d 0x9cc0484f218652 0x3c9602881329e47 0x102a78dc3591e35) (w 0x2c40994f278072 0x38a795c4ff1e53 0x7dc1754f2d815e 0x3cc655489009e5f))) (q (q (w 0x22d2799cc731d1d 0xc1462a4f358c56 0x1a7634e80bc98ab 0x3cde17f82b31bd1) (w 0x73c17f80af01cd 0x23279cc8ed18aa 0x171412a4f3b808a 0x4da79ec04f0442)) (q (w 0x1aac0804f279e4e 0x1e9a052c0a50cea 0x23ea080c17b0306 0x16bc459467589c6) (w 0xd2471c46ab9162 0x4140a74f3f8ff6 0x3d060bd87fa829f 0x22f441b889512e9)))) (q (q (q (w 0x238c44f89749e87 0x137c38b4f459082 0x3d260fb81de9e8f 0x3d2e48184e31185) (w 0xc14797cf2f01d5 0x3d3e07f86789e9b 0x1fda7a8c38d10a1 0x8443784f5382c6)) (q (w 0x3d5627287f68de3 0x12fa34dc69b143d 0x1d9c5954f5789ca 0x90c0e747678422) (w 0x3d6e03182609eb3 0x58c7aec0f30289 0x58c78387409ebf 0x3a143e04f079eae))) (q (q (w 0x3d7a7abc873104a 0x22c4412880500c6 0x58c71e4f5f90e6 0x229c40d87fd00c6) (w 0x8444804f6190d2 0x27d465b4f6390f2 0x5b43d34f6589ca 0x386c4134f6782c6)) (q (w 0x1afc12f81451c37 0x32d44644f698dce 0x21e4480890f1016 0x3dae65b8f60996b) (w 0x21e04380830815 0x3db643a821111f9 0x3dbe43d89351059 0x1ee46ea805b0bd9))))) (q (q (q (q (w 0x30b46f44f719152 0x7241534c2d8186 0x32f43d44f73838a 0x18c4094cbd9ece) (w 0x17b44134f7590ce 0x337a7bbc813105a 0x18bc4794cdf8422 0x22cc14087b49ef3)) (q (w 0x3df62ac81ce9ef7 0x2d127bfc42d1ec9 0x3dac3fa4f8182c6 0x1ef27c2ce3d1f07) (w 0x16b457e4f8782da 0x57c3ff4afd8412 0x3dac3b888129f13 0x3d847b7852b1b76))) (q (q (w 0x1b94500868113ce 0x345412f8d150dc2 0xcdc3aa8e3c9b77 0x207453988d90ffe) (w 0x345453f8dbb10d6 0x1e9c7b287b68eab 0x201c7b288c494e7 0x3d5e7ab88c29b77)) (q (w 0x2cac77c816d1d09 0x3b227b5c73f0d02 0x6044454ec982da 0x5a43ea4f8b8fce) (w 0x6043e64f8d82de 0x2e543e64f8f82de 0x3e463ec87db0fa6 0x3e4e4648b1f1015)))) (q (q (q (w 0x3e560b481630f95 0x3e543e681750fdd 0x3e6647281ce9f2f 0x3e6e3ec84af116d) (w 0x1eda7bfc0631efd 0x344a7cec7af172a 0x179412f857f0362 0x2e54462457f8502)) (q (w 0x18b42bf4d1390ea 0x3e7e45f81ce8aff 0x2e547d0c4af10f1 0x3e466a98f9b1f22) (w 0x10bc3e384af0f49 0x3e8e294852b1f36 0x32e35f86950195 0x39243e5817f0f4d))) (q (q (w 0x2f5412483869c93 0x1fb4257890e9f4b 0x204c7ba8f829f4f 0x3e867d087d29f07) (w 0x22e27d4c4f11015 0x36e27d5c7fb09e2 0x3eb6296852909c6 0x3ebe7d184e31f4d)) (q (w 0x3eb27d4cfa9121d 0x18c65b4fad9f5e 0x24ea7d7c80d1172 0x14a42958f9b085a) (w 0x5fc3e64fb18a42 0x5a43d24fb382da 0x24027dacfb30f52 0x292e3e389071496))))))) (q (q (q (q (q (q (w 0x3ede483852f1201 0x3ee6453805b0f6d 0x1edc7dc828104bd 0xb746e54fb9918a) (w 0x3ef63158d2c9f77 0x3efe45b862d115d 0x3f0645c86ab0c99 0xf2c1e78fa51111)) (q (w 0x4dc24680b29f87 0x2c744a14fc58262 0x2dac2a24fc789c6 0x3f2e14e837a9f93) (w 0x33644124fcd833e 0x2e6c17285cf03a2 0x229a66cc2570566 0x3b327e3c8671f8e))) (q (q (w 0x377a766cd151a9a 0x3be47a588c50502 0x1eda6efc64509c6 0x150c7484fcf80ae) (w 0x3f461a18c5c9d23 0x136426d860716f9 0x26c41718cd09fa7 0x29d42a18dcb1742)) (q (w 0x257c7d84fd588d2 0x134c07784dd0286 0x2dc1f38fd31faf 0x11a47ea8b9b199e) (w 0x95c06381690cce 0x3f5e7eb84da9fa7 0x3b340cf84850a3d 0x25540468521094a)))) (q (q (q (w 0x121c5968af11d9a 0xf7401a802f094a 0x2dc2b58fd71222 0xb9c172860f0c1a) (w 0x347a578c4690a42 0x1afc0a3814300c6 0x3ec41d087530f12 0x159c26e82e30ae2)) (q (w 0x3f5c01c8b2d1cb6 0x2e7a2b3c46914ea 0x2c44251856b122a 0x2bc42b380b705d6) (w 0x121c5af456788d2 0x346c5cf8af1871e 0x11a47ecc5670a8a 0x31c0b486671fa6))) (q (q (w 0x3f6e48a84c09fa7 0x333a578caf11369 0x2bc6578860d05be 0x122c5964fdd88d2) (w 0x3f547ee4fdf936a 0xe45e384c09fbb 0x396c251849d0742 0x1824306854505be)) (q (w 0x11a453a8fdd1fbe 0x31c2908fd30cce 0x150c7178dd8978f 0xf9c7eb4fd38386) (w 0x3f4c66780b71faf 0x11a47ec8fd388d2 0x31c5e383010cce 0xa042f64bc782d2))))) (q (q (q (q (w 0x2b5a7ecc0570876 0x77c17580b71e32 0x12044da4f1981de 0xb7c5728ad69fbb) (w 0x137478c8fdd0c1a 0xf844958ad11faa 0x3c662348a750cce 0x3f761d18cc317ad)) (q (w 0x15145cf879514c1 0x29d478c8fdd1fbf 0x2a0c2d34f1988d2 0x2b447178ad71fc3) (w 0x70c7ee8fdf07c2 0x199c2348a751e32 0x2f1e0b48257178e 0x1afc7c189431ec1))) (q (q (w 0x138c5934f838ea6 0x3f7e7cf8a211a62 0x148453f8f831f61 0x3e741408d129f07) (w 0x1b9c35f825f1fc7 0x35347df852d0ea6 0x319c7b04fe59a2a 0x1d1c35f89fb1f0a)) (q (w 0x29fc7c18fb10ea6 0x3eb46a94c678a42 0x51449687470a5a 0x3bc0cf8d151a9a) (w 0x119a7b0c1390276 0x88c7b08515080a 0x119e1aa85210096 0x3e847d381211aa5)))) (q (q (q (w 0x38d41e78fde9f0b 0x3b9a7f3cf9f1c72 0x3eb477c88cb1aa6 0x2dc465a4ee79f46) (w 0x1adc4968a010e8e 0x2d425b8c52114fe 0x376c27180fd095e 0x5a47cf8a211a62)) (q (w 0x3dbe7b788ca9f47 0x2d1a7d6c4131ef5 0x126a5a3c29d033e 0x3d4442a4fe9890e) (w 0x1194173860b0932 0x119a7a8c5590a86 0x3d4415981cf0166 0x199c2a18bd10ab2))) (q (q (w 0x25847734feb88ca 0x3e6c7e34fed9a2a 0xd4c7f34fc79172 0x399c139837b06aa) (w 0x7447f6819f1f8e 0x3f9e17382e5016e 0x34546a68fad04bd 0x294c1cc8b471f5b)) (q (w 0x1d4c3a3874f0dce 0x14541ff8fb1071a 0x7440258f6109ba 0x2cc6e581cb06aa) (w 0x3f9c15986071f46 0x319c23285211fd6 0x5a45e3866708be 0x36246584b47818e)))))) (q (q (q (q (q (w 0x12647f68571009e 0x14527f5c2ed016e 0x12c2608f61071a 0x3fac170856b0942) (w 0xbf405985211a7e 0x181c7dd4f6188ca 0xdd41b78fa31ec2 0x319c5a382fd06ee)) (q (w 0x5a45e380c708be 0x3f9c7c14b478cce 0xb9c30780b70a86 0x3fae1718dca9ec3) (w 0x3fbe5d085431362 0x128a7e6c3551f99 0x3fce1758ff18ad6 0x199c7c18fcd1fd9))) (q (q (w 0x3fcc1d08fda9feb 0x3fd405b84a3093a 0x14847b082b3039e 0x3fb27b0ca750cce) (w 0x127405b8d0f0126 0x121c01385d308b2 0x150c4da838f0726 0x29d42908d3f0c1a)) (q (w 0x219c75888a6936b 0x35347738bb70ea6 0x116468780931a2a 0x2cd426083930ba6) (w 0x3fbc251849d0742 0xdd41b789b505be 0x29d47b082fd06ee 0x2f1c0638521168e)))) (q (q (q (w 0x21e2049c66702d2 0x3f924dac8710c5a 0xbac35f81d11f22 0x3fd477380b70ea6) (w 0x31c6338fa31f9a 0x3fd25a3c66702d2 0x29d466781cf016e 0x2e6c1598b4708be)) (q (w 0x5a45e380c704ae 0x172c28a4b478126 0x39a4111813b0072 0x148405b8fed009e) (w 0x95c69f85451602 0x3eda758c2fd0166 0x377c140837d0afe 0x3dbc6898f9d0826))) (q (q (w 0x1afc5298a7b1f22 0x1d3405c80bb0dce 0x3fb47df87530e8e 0x31c68a8d4d1dce) (w 0x39fc12a457f82d2 0xdc018851507fe 0x15fc0278e690276 0x2cc758860708ce)) (q (w 0x117c2328c671f46 0x5a45e380c70a42 0xddc17e80930cce 0x2bc45a3836f06ea) (w 0x15ca049c093168e 0x32c2233c6070932 0x125c29685710846 0x3ae443a4497894a))))) (q (q (q (q (w 0x104c2168909118a 0x119c24b849b0732 0xca450087270e8e 0xdec35b86bb125a) (w 0x114031819f028e 0x3fb47e38f830542 0xbac05b8bad0cce 0x26f224bc30103b6)) (q (w 0x11404a808b1506 0x8247c1819f0aff 0x7dc2a282610cce 0x7145d68d8f03a2) (w 0x1b8c7f682a10386 0x3f1c03181470d76 0x21ec2718a04937b 0x2d7a578c0ef0626))) (q (q (w 0x2cc1c784650912 0xdec1948af10266 0x3e0c26e819f008a 0x26f415586671f62) (w 0x1adc4968a010e8e 0x3f1c1508063028e 0xc040e280b71fda 0x3f8c7bd49bd892e)) (q (w 0x1d4c37386bf04be 0x3712578cd151dce 0x11404a89b912aa 0x199c6338af1033e) (w 0x7dc0f9845f08ca 0x26f41758ccf03a2 0x125e24b83010a42 0x2f1c0b480c70126)))) (q (q (q (w 0x3be46ef8edc8127 0x1f024dec52d0a52 0x15c3db87af0de2 0x1d4c35f8683028e) (w 0x3f44654af1937a 0x3f643e34b4790f6 0x3e9c257893b1202 0x31c2908af11f42)) (q (w 0x3e046a84af182d2 0x18b47c94c679f42 0x50c53b8c6798ce 0x4844814d1396e2) (w 0x3be2734c8731186 0x1d1c130852b00ae 0x3ac635d892d0dc6 0x3ac40a389431f9d))) (q (q (w 0xa042974eb18422 0x3e8443a87af1bbe 0x25647348eb110f6 0x74452f84231b12) (w 0x95c5cd82e50746 0x15c46c48a5e8a5f 0x181c24d4eb18746 0x10845428ab512aa)) (q (w 0x25ba76ec3e514be 0x259e296851b12ce 0x354c49d8ead0f8d 0x31c2908fa7095e) (w 0x14a44b38ef89ec3 0x3dee49687471ec2 0x2dec7c0c053028e 0x73c11185cb08ba)))))))))) (q (q (q (q (w 0x3b741ce849914ea 0xb8c7588af107ca 0x148429782ab0566 0x24c05b8169018e) (w 0x2f5a297c667178e 0xe5c232860d090e 0x2b5420f83f9088e 0x157467a83a300d6)) (q (w 0x15c46bf8bd69f07 0xe8c7c182e308ce 0x9541b9808a9aff 0x3f7c2e98027053a) (w 0xfe401d802f088e 0x108420f83cb07ca 0x32d27c1c06b0cce 0x29dc11186830c5a))) (q (q (w 0x14ac620803d0ea6 0x4640478423082e 0xa747e6804714fe 0x126459a8a75039e) (w 0x2e6c159806b1f06 0x2dc333852f1afe 0x5a4063852104ae 0x1282297cbc70126)) (q (w 0x33d43038cb59922 0x3e462ae8b490746 0xb9c175866703be 0x77e04982570a5e) (w 0x14be0b480c71a25 0x97446282810f6d 0x1a0c18b814101fa 0x3d844de4d138dce)))) (q (q (q (w 0x26d41088d12937b 0x26f43a986bf1eae 0x5a46c682ab15e2 0x29d24dec545178e) (w 0x344e0e78fa308be 0x9c59b83c50941 0x3d8453f8528878b 0x123c24587470272)) (q (w 0x51c1cb860d125a 0x2b5c029839d0932 0x5a42908b7b14be 0x29fc4eb4b37816e) (w 0x1454493813b00a6 0x108c542845d0166 0x172c2d38253166e 0x3ac42a283e50446))) (q (q (w 0x2dc0b480c70a42 0x2cd404549d78aaa 0x275c7c1806b008e 0xb7c1708d3f1c6e) (w 0xbf40b480c7016e 0xdbc1ba83770cce 0x36342a18b0093af 0x1afc71e89b4966b)) (q (w 0x14c53f85290ea6 0x12245bd84a50276 0xe5c22e849d15c6 0x169c1ce860704a6) (w 0x88c76e85cb0b56 0x2cd47c8852107ca 0x5a40638d130396 0xb97))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(3,1805979736741134342),(5,1188999232510689289),(8,1425454),(13,12987016787981905813536),(55,1562782060006162458),(67,71334740848004539675189385),(73,41875611002848171071656438187558166553),(75,20771215915279992755492794126762762269),(81,6368958896100940945220405467365416),(82,205517995937372218446829543430),(101,8782503735888453515113983645982734),(111,945857637244936334),(128,702640713217089569),(144,309514329630138465305336471574),(150,14832607381),(167,716158662683574417),(222,155186539809360769894013406616960666820642),(223,11419319741546961422224856298497859665496098856992),(224,14905419600110310195234),(234,1324114368224616454),(239,343045005071643560806894130618539383709721),(247,2028404385679464301660219855937542),(262,2170465435547780508135207559380998),(265,1342104577880981547),(266,262473513392659557448776220706),(267,1342130966965354539),(284,212523165492200682788326650029407069528578917757329434),(285,120960977158287),(288,126034501461787381667807244),(308,833262149740863630),(317,13577348635934796931113),(338,4868293345967603203088656224075916),(343,1378164161628233746),(354,114859759342597481028821024),(357,12685058214),(359,1103507265045233832),(387,8966185102140568354862),(388,1139531116141191322),(409,14020088512500382261301),(451,1094504467595583690),(453,14794739153262386675778),(461,1468229558448218118),(463,1040450824827379878),(482,833258300242051209),(488,20771479611373918284407259527203119136),(489,1486246157188956235),(491,1085496716705767594),(505,10552217703737335218207),(506,86744375574962615928217629),(510,129207784546474),(516,1135039063398908045),(519,12322906976431257542726),(546,995415928669298886),(548,1085491219147604166),(552,1085492868750647441),(554,11585037196439035723823),(560,1522279351851835410),(563,8966158067347255246999),(571,87971601817745),(573,2170445636063934371261629612638225),(576,1103511116020621519),(584,1139544310682984601),(587,23021360625263797923335152711173802777737664135199),(591,990912325283471514),(606,1026944424662892697),(607,104576031414278396255133725),(615,1094495120471482569),(616,133055739748507),(633,2515266406971510306941989988876316),(643,1139536065151606984),(652,1135030266232520860),(653,12987016787981636993041),(658,118761350357193),(663,2810212437530023418906682570980389285353693206),(672,194621209362531),(674,15705358563),(675,16242229475),(676,16242262243),(691,1544937361305626724998244051646957145808139155077494734879),(703,41875550227414743944009103889621196936),(704,62481017768964913116192491671568973864),(705,13282196222757367775272),(709,131957033582792),(710,1080992019110232231),(711,131957033337000),(724,129758143275051),(730,76473524262213890086633672),(731,11419330890557600452357785333550205835935274565666),(733,2271899778577775211286597128749090),(734,2515288693821595332952751874785324),(735,13429788193594314162220),(741,103678991268381159386693105223731517673455684824153862941020774425),(742,100957333674368742474727496),(743,1094503917570736158),(745,1135039063399416012),(746,1135039063399415980),(747,130307833077937),(748,1135039063399170220),(750,129208053096635),(755,1067481219825541326),(758,309519165923712734181814820878),(762,4612203982417885093917),(766,76171182131347190535807180),(770,16443400371),(777,9298248970029465772060),(782,72845455256526777952116878),(783,13724936101522781667380),(784,130873008645351149733797930),(787,1094498417932353582),(788,138554908508340),(792,213863065600102),(799,7708187196958688130282974519984208),(800,1020099166546597742856454406176),(813,16443482301),(822,1751936541212688390),(823,37783101309053563100954672),(824,1769950939722170374),(825,297135835857880420980431011864),(826,9298194897145512566875),(827,14315123789751604543522),(828,1823994135250616326),(829,1842008533760098310),(830,15089887040847405711394),(831,3023169),(832,3514655),(833,3547451),(834,37782916774058281973399612),(837,3318029),(838,3350797),(839,3186959),(840,3481873),(841,3514641),(842,3547409),(843,1247533382947192838),(844,3318037),(845,10293733599277256081474),(846,1765424249612419078),(848,3318039),(850,3449113),(851,3514649),(852,3547417),(853,8855491110951476633678),(854,3318043),(855,3416349),(856,3514653),(857,3547421),(858,3023135),(862,4427475311459307946008),(863,3547423),(864,14499591230488700059682),(865,14647165183078376472610),(866,14794739135668052885538),(867,14499591248083033849922),(868,219910379552870),(869,123708346933398),(870,3186983),(873,3350823),(874,3186987),(875,129207382007967),(877,3350827),(878,222109402808422),(879,1445681871819456550),(881,3481903),(883,3547439),(884,34458075442046894512341010),(888,94904624852840169098043423),(889,2744635),(892,1711498158918041660),(893,3350845),(894,123709756711114),(900,3547457),(901,3187043),(902,12765583798204147130397),(903,224308426063974),(904,1085496717980950733),(905,3187015),(906,14942313105852063088706),(907,15052993570294320398402),(908,8966203114341933973711),(909,63169953139549035506647062),(911,8412728729038447321295),(913,3023183),(915,3481935),(916,3514703),(918,34458075586179676921987090),(920,3318105),(923,133056746512539),(924,9003002016999626956948),(925,2842911),(927,3514715),(929,120960977551517),(930,3579064710499651502097),(935,8855477612254001168582),(936,2842959),(938,23021148768184411740369112324562656379569535500320),(941,65288783417701809146478736),(945,2974017),(946,2973999),(947,264948790484262715057731133471),(951,15503589551),(952,11585118278274758623261),(955,15503851727),(956,1418702609883955260),(959,3383667),(961,1026942225639629000),(962,34156139337730741036646417),(963,11806208973589243494429),(964,1026942225773822109),(965,34156139261156903793066016),(966,14497234967),(967,3449209),(968,1032515441575152628765896966170),(969,12349259815),(970,133605831188693),(972,139104530219189),(973,133605831123122),(977,1058469622188753101),(982,12765561280206010277917),(1032,1058466322915647630),(1047,127008090169494),(1059,1026942225236975816),(1062,1657452763560935472),(1064,73451099037217024275710150),(1065,34155991763780352463994912),(1066,1103513866007642316),(1067,96218006151325),(1068,15975290227836303171606),(1069,34155991763778151360233489),(1160,133605361385670),(1161,8264925050529462878257),(1162,133605831155925),(1163,864786795631353905),(1164,12322934001327489499206),(1165,100954161383896490955063366),(1166,1103515513865568406),(1167,131956831363184),(1168,16108011632),(1169,125359158403281),(1170,1139545412208287850),(1171,113813011112078),(1172,911181903773496907051444265040),(1173,1058466873409683663),(1174,3383583),(1175,2629919),(1176,1445673074652561430),(1177,14497235097),(1178,10551947470165694996494),(1179,1058459725644046478),(1180,1035951069798907993),(1181,1080987066072694873),(1182,76170480961397262013268129),(1183,1292568831210160160),(1184,19647258394216945615585302),(1185,10551947470165694996502),(1186,708167595791306944670606041110),(1187,126454038732824),(1188,129207784571087),(1189,15436873824),(1190,932357836364963985),(1191,1292568830941724704),(1192,3383599),(1193,8264979067335235330075),(1194,1008925627771396248),(1195,10066796595),(1196,1094503917638443206),(1197,125358889861273),(1198,12986944725439260139551),(1199,2892063),(1200,1589788262728384526),(1201,1026937277300465809),(1202,126458870571104),(1203,871582331692235436864420708369),(1204,15436333086),(1205,3383611),(1206,2892091),(1207,8855473062466563088465),(1208,8855148803293056737310),(1209,129206509232294),(1210,2028448957264014187371642338213922),(1211,1094501165839007894),(1212,111526358554691710335696904),(1213,14020088512500382269497),(1214,133605428519114),(1215,1040456872140914830),(1216,1026940026213752974),(1217,139104530219221),(1218,128658296479850),(1219,114363102486726),(1220,1058448728581857422),(1221,133603213639830),(1222,3023151),(1223,133603280773290),(1224,11806425149669892284448),(1225,8855419025868775497821),(1226,2482463),(1227,8855139778499468304443),(1228,792347517355601883927392223264),(1229,455589439917763151975300726815),(1230,126456723087424),(1231,86441775180659589822799886),(1232,1080956830509564006),(1233,127006882021545),(1234,11142315338119512449038),(1235,1008911880251637793),(1236,1013423728900579470),(1237,1013406134097330321),(1238,1058470721632542810),(1239,10671571086),(1240,133605831123094),(1241,11806479192865622130736),(1242,15436562490),(1243,309519164374091654748703113254),(1244,14027399318),(1245,8892357580805170086086),(1246,188590986487507347544715070137159327311116286772371481),(1247,129758144102575),(1248,132506923163821),(1249,1364608281359892494),(1250,1445688469694529562),(1251,1139543212648120490),(1252,1445681871819423758),(1253,14508844000472858901004302),(1254,127558852821167),(1255,123705259687960),(1256,19647258394216945615552526),(1257,123707943944256),(1258,1860004240370614286),(1259,2810224685701167489847977375699478099366502425),(1260,3121505),(1261,87971601793177),(1262,87971601784974),(1263,34156139261164601313984526),(1264,932341340871843994),(1265,123705729695897),(1266,1134994526869356590),(1267,3514721),(1268,2892097),(1269,127008761127081),(1270,29319845686888028321480733),(1271,24181431311148993462222862),(1272,1364634672860545038),(1273,24181431293134594952708110),(1274,1292586425543950368),(1275,3121473),(1276,29319845722916825407553568),(1277,3383643),(1278,2892123),(1279,2842939),(1280,3416379),(1281,2580767),(1282,86322065391674),(1283,87421711761561),(1284,3121499),(1285,1080959577744744497),(1286,127007553347786),(1287,123705662341150),(1288,138553565610048),(1289,1026944424327389391),(1290,1414228693312036890),(1291,96768768712849),(1292,127005539819670),(1293,1139536064883155144),(1294,3416445),(1295,14315123807345938333762),(1296,1135006073687965820),(1297,96218677297307),(1298,842274847023554733),(1299,96218006151322),(1300,133606032556210),(1301,16309330098),(1302,103366643826843),(1303,12617998514),(1304,102816283836559),(1305,102816283885727),(1306,1589797059895312398),(1307,1589797059895279630),(1308,87420771614766),(1309,1058448728581857446),(1310,96217939001494),(1311,102816082550934),(1312,864778549226750016),(1313,1589814654229069838),(1314,1445699466153213966),(1315,1062978718233223343),(1316,16241918016),(1317,39881586313959245351701369235456884768),(1318,1094504467595583658),(1319,19647258394225192422604814),(1320,127005405601934),(1321,3383631),(1322,34155733468823776722681870),(1323,3416411),(1324,1094503917571162290),(1325,127007553347726),(1326,2744607),(1327,13960339654),(1328,120960977617103),(1329,127558852591791),(1330,127005338452110),(1331,1134992872366907451),(1332,8486340029205837258813),(1333,8929061886975671803965),(1334,1058452027854921882),(1335,19647110820264355939139598),(1336,116560246309013),(1337,4421951574413229725848783705735182),(1338,16309330130),(1339,8486340030308973068315),(1340,72543814295617704243101838),(1341,3481969),(1342,24181431311140196295327758),(1343,1135030266030686301),(1344,129206173802669),(1345,1135039063399211180),(1346,1080987070167130256),(1347,3383659),(1348,94905289007684416478355482),(1349,11806208971939372072977),(1350,19647110820272602746191886),(1351,1013423729169260689),(1352,792727553399988360),(1353,37783211921949166198521888),(1354,3121515),(1355,102816753819802),(1356,19647258443769736931311642),(1357,87971601793169),(1358,2028404386888390116774549011972102),(1359,11142315338119445266446),(1360,19647258394225192691040270),(1361,1080943079768596527),(1362,32340979549718945017839630),(1363,1418669620776599584),(1364,837765196256469035),(1365,1085492868750647503),(1366,309519165923766777377276010522),(1367,15772434587),(1368,129207783759915),(1369,1058466322848465038),(1370,15772434575),(1371,11142342353119804178449),(1372,9335079442422691348680),(1373,3481963),(1374,32644945066126123295170586),(1375,103915594293390),(1376,96218677321870),(1377,96218408771726),(1378,109411771653779054783848495),(1379,3416427),(1380,14020088508102268911676),(1381,8412728722990328021142),(1382,118761148981398),(1383,123708951306390),(1384,133605361270938),(1385,13577366650333239574576),(1386,127007486197902),(1387,13960339611),(1388,1026944424931451080),(1389,23879015370781403396653070),(1390,133603213639846),(1391,7084252354570109820987),(1392,96768768606367),(1393,1026942225169875094),(1394,1026942225169916054),(1395,936862535503962271),(1396,132505044336841),(1397,14094508182),(1398,279803768724178316658479456278),(1399,8855301946026721869968),(1400,2810220604971443519318030211126750095605964822),(1401,125359426838732),(1402,11141300275),(1403,105565532823704),(1404,133605830336563),(1405,129204361674894),(1406,71635164107590728847581198),(1407,126456253759655),(1408,126455783997590),(1409,133603213492374),(1410,133603213525146),(1411,869297544030929050),(1412,123705729695889),(1413,954875282531164297),(1414,133605428519066),(1415,309519165923789295375412863002),(1416,133605361385622),(1417,1139539913039519898),(1418,37782916841612276182507549),(1419,1094498968963555482),(1420,1058466322915647686),(1421,8855202846491604951089),(1422,1292586425544015904),(1423,29319808829410534100279318),(1424,13960339657),(1425,133605831098555),(1426,133056142303399),(1427,27808651491856696322809878),(1428,127007620407462),(1429,12765561280205473407007),(1430,14765744338),(1431,11806479192865420607517),(1432,34155733486843123370377230),(1433,13356005721448725102666),(1436,133605361270941),(1437,32342381650910976496189482),(1438,134702725243050),(1439,1292586425275514912),(1440,29319698112917294823981070),(1441,123617277192009961460531234),(1442,10551803340134145040406),(1443,9298140900131283918875),(1444,127007687565462),(1445,104576695564622343550132250),(1446,1013413832088191132),(1447,1562802403186245664),(1448,29319845736440270149648410),(1449,120410483581070),(1450,1139539913509396685),(1451,716156463458951310),(1452,13577348635934797078569),(1453,134156727894203),(1454,8892389100502855794830),(1455,1035946675645563080),(1456,29319698112943136233275424),(1457,29319698112917294823981078),(1458,13577312604388730871887),(1459,14497136793),(1460,1058466323519676623),(1461,133606434889882),(1462,132506655146153),(1463,12987052816778052313120),(1464,47691166095425808866989289228984385561),(1465,126455716888743),(1466,1873550777474809888),(1467,99517748945046),(1468,13577348635934797013040),(1469,129206576603278),(1470,9298240006267967611082),(1471,113810125045910),(1472,309517654212968340240143417392),(1473,1585381974309830688),(1474,124526997282158517313830944),(1475,8412584596255030968477),(1476,37782510927659966457446429),(1477,132506654990481),(1478,129206576603281),(1479,16309256411),(1480,240187873930747283524966146070),(1481,103366643802266),(1482,86441553765684210439553055),(1483,111225344855148633803726895),(1484,14094090329),(1485,1035929081311772840),(1486,9298262521516385517742),(1487,1135040711928479954),(1488,76171292811814382176207058),(1489,1562802403186180128),(1490,1711489362825216060),(1491,1058460275534569670),(1492,4237577169922119083631047376055497164277121058),(1493,97318121816214),(1494,106114818842790),(1495,94018982895766),(1496,129207382007995),(1497,1094507216374653129),(1498,133604756594787),(1499,63474139989883294159470606),(1500,1089998118048170185),(1501,133603616317593),(1502,70124486732194071539032209),(1503,1508759207657734176),(1504,29319845686895725909377038),(1505,240188175867049786649616834577),(1506,29319698112943135964528654),(1507,41875611035034612093076325334935396377),(1508,120410617757883),(1509,9298253504421391925426),(1510,8486515700934635012296),(1511,133606502392039),(1512,15839617250),(1513,37782916796570231252451357),(1514,1094503917571096746),(1515,127008090243279),(1516,1418702609883824188),(1517,1661881594719895584),(1518,10551893412126692425745),(1519,100953275647418391828496463),(1520,129204361674911),(1521,133597307232307),(1522,544757696257672149703024877708),(1523,134156726722611),(1524,34155069322960886986653713),(1525,127007553347789),(1526,2434149150677748454006948261855266),(1527,16308994235),(1528,133053390569622),(1529,13023964301730452537376),(1530,4612208486017445355549),(1531,14020088505352482938909),(1532,309519165923712737481087778833),(1533,309519165923766794971811274812),(1534,60147454136610015368790030),(1535,940939013525403965817992208413),(1536,1085496717980852429),(1537,76171292834334579537576138),(1538,14496743507),(1539,14497136663),(1540,14765744341),(1541,123705729687694),(1542,71633466935078354268979229),(1543,13577744959299411337320),(1544,34155991687204313848217632),(1545,12765709898993713274909),(1546,37783396411922745173442592),(1547,127008090243273),(1548,4464548965583463874585),(1549,29319845722916825340444701),(1550,12765628834750780817487),(1551,12766097217358431739983),(1552,37783211944482009621430304),(1553,127004935659670),(1554,12064490416065755627535),(1555,118761349963929),(1556,1139536064882999453),(1557,120410483581073),(1558,7969948304129068834952),(1559,1504313881341321230),(1560,11806353092076122865689),(1561,11806479192865622130720),(1562,127008761258150),(1563,138554908508349),(1564,1022603758613384357447966777418),(1565,1089990971088339142),(1566,132506655146185),(1567,1558361475721682970),(1568,29319845686869884500394006),(1569,103366643802269),(1570,129205234262173),(1571,127008760471623),(1572,777500098112323837167787278395),(1573,96718677800186443045756969),(1574,1445681871819456526),(1575,11806479192865622065184),(1576,127006881423459),(1577,129758144315579),(1578,7969754636150751019153),(1579,1418684466264162330),(1580,102816686710934),(1581,1026924631440031901),(1582,1094503914685292717),(1583,8412701700842472407194),(1584,133603280773274),(1585,111225787599529900205940815),(1586,8966153550553823953064),(1587,47524322875165186849864078203874959382),(1588,13097638680886774136866),(1589,127558852821199),(1590,113813011087505),(1591,127007553347782),(1592,8966135536155113177242),(1593,123615100291544634567647238),(1594,8412701696994047139994),(1595,129208120115407),(1596,11806479192865420779552),(1597,990912328505090250),(1598,127008291553487),(1599,133055538471123),(1600,13288783955),(1601,8265136760399987286172),(1602,123616834470152191827386402),(1603,8296297843674519892463142905856032),(1604,34458075464564892649193490),(1605,1035929081043288214),(1606,114363101986891),(1607,13892837530),(1608,8855477612254001307846),(1609,11806479223652350337056),(1610,117269494144196338226946082),(1611,37781330205425513064038426),(1612,122407096840658888262115334),(1613,1026944424931295389),(1614,29319808829428677921341469),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,102816485294234),(1618,1085463728873414798),(1619,309514329630133965006056054801),(1620,1094503917571219669),(1621,113813011087535),(1622,29319845736440270149992480),(1623,62871485144761566481203340),(1624,70427603630808318149271692),(1625,1040428282691272873),(1626,8855477612254001152150),(1627,10551947455322220896270),(1628,1058467422225907882),(1629,139098825031710),(1630,711654512695975969),(1631,114363102478481),(1632,9335079442422691332250),(1633,8412701705241055846598),(1634,37783211921949165929889821),(1635,19647258443765338347929626),(1636,19647221500734295821754394),(1637,1089990970752680086),(1638,8412701699742960402574),(1639,126457931743382),(1640,133605831172274),(1641,133605831172277),(1642,127005942472854),(1643,8043465016613079097377),(1644,50183285922030906107206848787027189790),(1645,11806208973588706598929),(1646,67707557569739948162424879),(1647,32340979549720044529565710),(1648,32644945066125572801159182),(1649,1040450824424702118),(1650,127008761307302),(1651,120407261962382),(1652,1040456872476901575),(1653,1089997566144528534),(1654,129206173646957),(1655,11031603344631304355874),(1656,72543814313632103021019278),(1657,1950085030084952102),(1658,15369625702),(1659,114363102503054),(1660,1630414672719790122),(1661,127558852665510),(1662,8855139785649448001595),(1663,76171182131347188388020378),(1664,111229920201692592277954608),(1665,13288783961),(1666,8929233057852479963286),(1667,13893181590),(1668,1139531115805270173),(1669,113808983597131),(1670,10066747431),(1671,71335035919336430667890831),(1672,133053592060083),(1673,41875611032556616173023399730368208921),(1674,927828394320977935),(1675,13577312602188029493265),(1676,8892398125847945208020),(1677,134156727894235),(1678,102815075917974),(1679,7600896314770914394139),(1680,8855274911783164182555),(1681,12987070831177165439005),(1682,1085496717980573866),(1683,554660008826812758685718421535),(1684,12322934001327489499150),(1685,7600923336362504347663),(1686,1089970077414260850),(1687,1026926829993599151),(1688,837768498281513018),(1689,1562793056464879630),(1690,96768768688283),(1691,103366643761311),(1692,9298239985924720238742),(1693,810742502202261534),(1694,864790096045736000),(1695,1135040711928258738),(1696,1094503917571063974),(1697,1094503917638443174),(1698,102816753819818),(1699,139101106733120),(1700,101716571013289),(1701,842269349196808334),(1702,1080977169931051089),(1703,1135026963334570077),(1704,702645111263797276),(1705,981868288160776281),(1706,8264979100320718872634),(1707,1860030631871332366),(1708,282281160255261575416230772770),(1709,12322906976431257542670),(1710,37782510941183411468107802),(1711,986391685037899935),(1712,8929278042715825545322),(1713,103366643679391),(1714,133605360877711),(1715,1135028616763613340),(1716,8633787863964255625246),(1717,36574175493945280184918033),(1718,102816149790865),(1719,1026944424327389329),(1720,129207382007965),(1721,12416573609),(1722,8892141388778314014750),(1723,708154901664426648692720926751),(1724,8043492043707663343646),(1725,12765628834750780792858),(1726,990912328639144093),(1727,73451099019189427599761553),(1728,131957033476281),(1729,13355929156955920621615),(1730,9298140884736309698590),(1731,1094503917571219657),(1732,131957033410728),(1733,132501755133982),(1734,1135040711928201366),(1735,1135040711928217778),(1736,5829855740962542395422),(1737,1080981022584717456),(1738,9298212923638247186507),(1739,139104530292955),(1740,11745353882),(1741,11812593830),(1742,1089973376754548902),(1743,12349391001),(1744,7121294485151041167390),(1745,1058472916629209118),(1746,129203220455454),(1747,12550660238),(1748,9298167934925336166493),(1749,1026944424931451097),(1750,7969808679346547925128),(1751,68917073743777711762178193),(1752,133605361385495),(1753,33615797792288566055551687413644021402669643268130),(1754,8670996655768945770638),(1755,1013430326238879898),(1756,9298086833846011830353),(1757,4868318093885768800083391547695118),(1758,1026926830329102504),(1759,124807523279020),(1760,132504036835392),(1761,103916198338710),(1762,1035946675377078422),(1763,13023964328121953124412),(1764,11812593819),(1765,1080990919329906854),(1766,100953829121771254420463630),(1767,1135033558256984169),(1768,13577312602188029632529),(1769,1089997566144528543),(1770,8265069165717538734161),(1771,86871552278552),(1772,9298240006267967209642),(1773,98967590600824),(1774,127005942472863),(1775,39881586497180113748048260695958347808),(1776,12765628834200420999194),(1777,13355924648408021327914),(1778,37783211917454912755327005),(1779,106115422920882),(1780,12349489305),(1781,1135040711928275129),(1782,76171292807282741646532775),(1783,76171292807286590339973289),(1784,1026944424931434653),(1785,8966153550553823977646),(1786,124806650757288),(1787,1026923531391565992),(1788,8929151952371149840465),(1789,981870489063325789),(1790,8412728727938801459403),(1791,111613048217770),(1792,123615100178952994481725446),(1793,123615100178952994213257234),(1794,16617053857906804222867422093523476498),(1795,990912328102273181),(1796,129207314825403),(1797,8412557564211637756058),(1798,8412584595155989176465),(1799,18777373889419200718953653516160606242),(1800,111225787599529898527817745),(1801,102816283967549),(1802,102816284008621),(1803,623994324019996170574473158826),(1804,1135036313881682090),(1805,8855148803289835233310),(1806,127005942497455),(1807,13960339627),(1808,8523422685585539956886),(1809,869298644481982494),(1810,126454441386014),(1811,10604142622),(1812,16241639454),(1813,1040418382992457758),(1814,8375664084311025746090),(1815,16309248171),(1816,19647258430254539801411598),(1817,810742502202212376),(1818,1053941280395296874),(1819,76171292622637905837703340),(1820,927840490828922958),(1821,981870484633411611),(1822,86446239585456102966550542),(1823,38884340828257813667862648739894386702),(1824,8265123242997524987979),(1825,264946977058585753522872246294),(1826,96768768655403),(1827,8929151935873978343439),(1828,702645114417979425),(1829,711654509138894875),(1830,6862891406993494630427),(1831,1008885483583037465),(1832,225322920576877649162462814222),(1833,10738720910),(1834,10738720783),(1835,1035926881885814886),(1836,225322920576877649162462814225),(1837,1094500068474699926),(1838,139103993290895),(1839,133605361328329),(1840,11806425149670160719904),(1841,1621361843598065703),(1842,8265069139324829949967),(1843,23878056036510077672480790),(1844,41875428490870180577533642941166510102),(1845,19647110815760756311769105),(1846,8855301942176215605295),(1847,8855301948225745174700),(1848,109412398870107956040917039),(1849,8486213926217247629345),(1850,6936818046561747853482),(1851,133603616317613),(1852,134156727763131),(1853,27808651491857247890653210),(1854,2454436501159933558788927737159714),(1855,8744693534779314937998),(1856,6936696433977169379421),(1857,10551749296938616569873),(1858,86441553675605619815735313),(1859,264946673646399610962649014289),(1860,122408351372412926619615298),(1861,11806461196059701379097),(1862,134702725243035),(1863,123315045737123898500644930),(1864,1135040712532615355),(1865,222109000056931),(1866,2535600817310809674953263623241762),(1867,91284746525813397331984424),(1868,50180425894263872336332128754988285986),(1869,96768768655375),(1870,8215316761691995404733564278341698),(1871,131956899332271),(1872,129204428857486),(1873,12987070831177367158816),(1874,113811266068650),(1875,129206509240495),(1876,2535548817784198423396313035063302),(1877,1837524727892598790),(1878,106390084321065885076029457),(1879,13577312604388260708369),(1881,117570471193471488694116358),(1882,7121289990348714746001),(1883,1292559484488859662),(1884,8458542304514273450104985848602655),(1885,8670996659618042208458),(1886,170157800778040553344717729201773397532706),(1887,104576031414278396255363103),(1888,297140067577936480091343749186),(1889,129206173704365),(1890,8929061902373264679081),(1891,11142306355109513519118),(1892,309514329630174494103362068497),(1893,1135026960918650973),(1894,39881018441158405753972531368120541206),(1895,1026923530787553437),(1896,127558852329543),(1897,222849156487367541195838472198),(1898,14206428078128464511811598),(1899,710651031360953757292124667930),(1900,96768164479022),(1901,19647258389718843613388814),(1902,4929219815938869871609606065815696),(1903,113811198918825),(1904,8117414163180929892500),(1905,14020088509750865256508),(1906,19647258389713345988182033),(1907,871585958027251676400140951584),(1908,788225053955334286),(1909,127558851551271),(1910,10551893420373096783894),(1911,96218610016398),(1912,136128068075627420567365118791552516448262),(1913,15369650290),(1914,23878683284360327426474001),(1915,7600923328665922953231),(1916,9298140877039728304144),(1917,6936682921528617173085),(1918,8855419025868774957083),(1919,13023910258534722691104),(1920,279803768724178326555694850080),(1921,264946977058585738679398146062),(1922,264948488215860256965866528782),(1923,32342344752912628957028366),(1924,8043708243427744768027),(1925,8929264565456276455593),(1926,11141300281),(1927,792372904576340262918207832078),(1928,1059696320886729280101571313679),(1929,12349284403),(1930,1094501715594903721),(1931,1914091971288039472),(1932,41875611035038843591771490199036755999),(1933,76472675437228434505547921),(1934,6493974569610130817105),(1935,8928926761944420720733),(1936,8707655931444491026493),(1937,7674566190327676370993),(1938,66498483964537087903039633),(1939,584374197137547170308611612812),(1940,66498779112442267255906444),(1941,66196547657538609962229900),(1942,55617266144289887205113992),(1943,7969822195093433688214),(1944,1053944579064004651),(1945,170157800778040553344717702170278820536326),(1946,133054732378190),(1947,16308936857),(1948,534842086685192960662194757752),(1949,7674566196924947480712),(1950,596758130264273693579135918225),(1951,62266653421680964301078556),(1952,7600761173241754034209),(1953,539769061058762446553242501160),(1954,594245071879327059109264850984),(1955,1010189298781447905144931418178),(1956,126455515504777),(1957,9298212975316300472413),(1958,972870438983245974),(1959,122407096840672632358789126),(1960,601711403386686855209970761906),(1961,7084252339176946802719),(1962,7084252339178893434944),(1964,1026919682966642856),(1965,11142189230732473581599),(1966,10551803340134145040398),(1967,5801348564849305909820899254345775),(1968,7140032174808780426753548086411289),(1969,1053944575439527979),(1970,29319808793381737081315342),(1971,702640713216827423),(1972,8782877617357913024862267493269518),(1973,71284962980971615942423633372798902303),(1974,8855491099955487432747),(1975,708177872841491411418101317646),(1976,37222562414920511100912505753277169711),(1977,1080963428250927248),(1978,7600896314764337471503),(1979,41875550106091177529371455989481717774),(1980,128658296430698),(1981,5821675550571864904346957267599385),(1982,130304208896168),(1983,279803768687284828511060353053),(1984,343044507361673512870887053609243924176918),(1986,41875103893078083434998375719826087958),(1987,1031403486014873631),(1988,8264843959342521901073),(1989,8855301930079440609313),(1990,864774697848676383),(1991,711652310518341665),(1992,8966198610740897013910),(1994,702645111263338527),(1995,711654513232846881),(1996,1080962878159519856),(1997,927825092632322126),(1999,981883686357368922),(2000,837753100084912186),(2002,1094503917571096749),(2003,1134990677303369817),(2004,1134992876058189917),(2005,9298086840441269624910),(2006,55501394705994024864714361160241373222),(2007,5801393130689613225708247631265823),(2008,106394327491067840591265824),(2009,711652310518079505),(2010,711652313672720417),(2012,747788327321254800621033611302),(2013,8855477611151737905320),(2014,1089970077414260857),(2015,15436726350),(2016,940910601039015841510602686524),(2017,601708681643106455508897849408),(2018,56826155070416369027842188),(2019,41875103942605962905058186869334073366),(2020,1094501168523468954),(2021,7121289990348513476753),(2022,869295894763380881),(2024,1094503915020837037),(2025,343045006025038140881875531558443339218975),(2026,76171292834334579537698984),(2027,39881606782085547742933326690108301334),(2028,309519165923789295375412879377),(2030,1040456872946712783),(2032,76171182131337843545833642),(2035,12656071677511584630046182698347326248080284247963448465686559),(2036,134704470311110),(2037,8855477611151335162007),(2040,1040456322586566806),(2041,1040456322586706070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568892,get4 s2568892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c23284c10941 0x172c68389bd1692 0x199c17e80c70a42 0x77c4eb836f06ee) (w 0x172e12b8bc70126 0xf1403580470115 0x25fa1e2c0c71a26 0xf142e54b3580d6)) (q (w 0xbf41bb837513ae 0x77e0498bc703be 0x1eba1e2c05312c1 0x50c02b87b701fa) (w 0x12645e545cb828e 0xf945bd8421150a 0x2eb40ed8f8112c3 0x199c0e281690a42))) (q (q (w 0x158412d49d7816e 0x29dc3738a7b0bca 0x31043a9874d1dfa 0x4ec1048a7f0a56) (w 0x2a0c05984030b4e 0x33c42118a8508ba 0x3e041f2852116f6 0x81c139837906e2)) (q (w 0xe741d180230b16 0x14844eb82e31dba 0x24c5e38169018e 0x199c18081c3038a) (w 0x319a011c1df016e 0x31043a98a770d7e 0x81e2908a7f0a56 0x2b441888650d2d)))) (q (q (q (w 0xc4402e80990586 0x1a0c0a380d3019e 0x2d8c3a986bf0d52 0x2eb41558f850a5a) (w 0x22c194801703ee 0x81c08d819f06f6 0x169c2368209005a 0x249c2118a83072e)) (q (w 0x1ac56a8b7b126e 0x2dc1f280230542 0x24c5e38169018e 0x77c18081c70386) (w 0x181c24e40178cce 0x2a1454184c117a2 0x17641c984c08047 0xcc30385a7093a))) (q (q (w 0xe740118b7b1292 0x26d2011c3e51dba 0x1a0c1308141062e 0x81c29687530dce) (w 0x2a4424e819f094a 0xe5c2d384650412 0x24dc49384231506 0xf94011806b16f6)) (q (w 0xaac0e881f703e6 0x5c17382eb1f22 0x2f1c0b480c70a42 0xc040e381c30126) (w 0x2eb200bc66703be 0x1672011c1c51bda 0x29ec2f2814704b2 0x1d3477e8b71150e))))) (q (q (q (q (w 0x2d8c734819f0e8e 0x1294211808b0a5a 0xf2c0178575040a 0x15c424d841f0a7e) (w 0xe8c2338ce515aa 0x2bc403582a102d2 0xf204cc0b70556 0x2d8c24d80ef082e)) (q (w 0x2c2c7c28465122a 0x24404584230882 0x1514297819f008a 0x2bc4150806b0132) (w 0x5a406380b705c6 0x70c1168093178e 0x8c15582570cce 0x33da04cc1df002e))) (q (q (w 0x26c403583970882 0x3e446838545137a 0x199c00b80230132 0x5e04981df038e) (w 0x3532049c2fd1c6d 0x29fc620808b12c2 0x3bc08b802b0062 0x7140fb8373068a)) (q (w 0x2e6c6f98a2f16d6 0x2b7417380b71d22 0x14843338fd10126 0x39dc6fa4099856a) (w 0xad4056cde71b1e 0x33c1808dee819f 0xad404c81419bce 0x5e0b48257002e)))) (q (q (q (w 0x26627880f31559 0x2cfa0efc06b15a9 0x14c21181471f0a 0x81e1f28ad5141a) (w 0x23da116cfbd1bb5 0x2e1a12cc62b0c5a 0x3c7c48642c386aa 0x162e31687c68a5f)) (q (w 0x1d1c296896712de 0x43426a4697925a 0x23de31587c689ab 0x51c02b89158f8a) (w 0x1f124b0c7530d7e 0x202a4dec8b5085e 0x2114475890f012e 0x24124ebc8791146))) (q (q (w 0x10b47d54af18c56 0x2952585c5290a5a 0x33d465a4b3780c6 0x3f644834b718746) (w 0x21e448787c71202 0x21ec1088902970f 0x2acc1e2852c975b 0xe8c52f82070846)) (q (w 0x1d0c7d443c59d9a 0x3d8429583e709ba 0x24ec3e389610876 0x31c29083c5095e) (w 0x35c446443c582d2 0x243c26e84e31f52 0x22dc1f281de92c3 0x77e483896115da)))))) (q (q (q (q (q (w 0x2f1e578842d1e69 0xe8c5e5c06b083d 0x319e2968423178e 0x3cd41d18ab3040d) (w 0x1afc0a3805300c6 0x12bc63342078ea6 0x31c1e281df040e 0x362420f41df82d2)) (q (w 0x18c45b83a318d6 0x95c7988ed500a6 0xf165e3852c840f 0x1afc0a380631e69) (w 0x2ee21e2c3c50ea6 0x32443a78d8918fa 0x15741d18cf518d6 0x1d3c25783c48e9f))) (q (q (w 0x15246e581d1040e 0x77e05b816903be 0x964485862f11f1 0x199c00b81df040f) (w 0x1e241d3839a83bf 0x31cc26c880b0e3a 0x2ec46480ef01e6 0x51c5ca81450826)) (q (w 0x1d4c3a386bf14a6 0x10b459b852d0796 0x23b4451816900c6 0x3f46ae4ab3908a) (w 0x11f44aa8b191192 0x2d241d1845f0942 0x31c2908ab3116e 0x3cca5e3c55d02d2)))) (q (q (q (w 0x51c0a28fb10176 0x1cac52986bf0e8e 0x3e6c031842d0826 0x12b425083990746) (w 0x243c4838bc7094a 0x21e4451884511d6 0x287a5e3c169018e 0x22cc274866d0852)) (q (w 0x242444f884111c6 0x3aa445c43f187e2 0x10dc45588351126 0x14a429683f1085a) (w 0x319e315890c87e3 0x1c841cd838507a5 0x2cdc5ca84130e3a 0x22d433d8063085a))) (q (q (w 0x18ac45088771086 0x1d1c35f8a5315e2 0x2ec1e9c3f10ea6 0x15740b483c50172) (w 0x77c5e384af0b22 0x11aa390c0170cce 0x128423e89551632 0x14843908b490746)) (q (w 0x1c860ef8017018e 0x21e44838ab3116d 0x22d41088f5a92ab 0x1d4c373862b10ee) (w 0x2e405d83f107a6 0x15740b48955078a 0x1c842a48dcb03a2 0x2dc21e2c667002e))))) (q (q (q (q (w 0x27c413043d38aba 0x3cc4031842d0732 0x12bc49d8f9b0942 0x7441e983c5094a) (w 0x95c39085491b96 0x199c00b80c70a42 0x5c10341df83be 0x3c2a0efc1df078b)) (q (w 0xc0410383f1838a 0x32020efc01703be 0x18c78247218732 0x27c61588de692ab) (w 0x22da559c21f0649 0x29fc58e4b719e6a 0x29b407781170286 0x2dc2908df51f9a))) (q (q (w 0x28bc1158e16978f 0x27c45e38dcb05c6 0x8b41a18a2e978f 0x15244f88dcb05c6) (w 0x2f1e05b8ecd178e 0x2f1c1b782df145d 0x29b46fa8cfe978f 0x2c946658ff294db)) (q (w 0x29b408b80390b56 0xb9c17582b10456 0x31f62ab856c964b 0x82458383991c42) (w 0x294c13080ef1f5a 0x1d4c3a386e71ed2 0x74468a8d4d0a5a 0x34142e94c8185d6)))) (q (q (q (w 0x11c5838255022e 0x8b41a1829d043e 0xac459285491902 0x241a640c52105ce) (w 0x3bc5594af195e2 0x14b43a986bf028a 0x2dc40318af1085a 0x320417e836f045a)) (q (w 0x5c0ef8667178e 0x29b2559c0c702d2 0xf941158ad50062 0x29b63a7854913e2) (w 0x199c0ef80171566 0x18ac48343c5878a 0x2dc435f8eec9567 0x2f1e5788b0b0ea6))) (q (q (w 0x2414640c62f11e9 0x13c46e38528996b 0xd140cf837a9997 0x3b341508bc719ff) (w 0x8ac7f08a0c978f 0x3416672854907ca 0x76c71080b7178e 0x81c18081c70386)) (q (w 0x5a40ef83c50cce 0x10bc6ab43c5802e 0x30bc26c4bc78e8e 0x1aec6a98a050e4e) (w 0x51c26e84e31f52 0x18c7d3830d15da 0x138c7694c2f885a 0x1d1c0a28fb109e2))))))) (q (q (q (q (q (q (w 0x104c3958a530d7e 0x2e405d84a10732 0x18c2168c2f016e 0x228c42289071f36) (w 0xc340b480c71f4e 0xf1425784a503be 0xe8c2504d078cce 0x5c5368d069a27)) (q (w 0x5c103866703be 0x30bc68288b694db 0x76c7108907016e 0x30be18081c70386) (w 0x81a682c62f11f5 0x12bc5368667185e 0x31c00b81df078a 0x18c66f401782d2))) (q (q (w 0x21e448088b703bf 0x23cc0ef88ae878b 0x3f44534a6d90e2 0x51c0a180631eea) (w 0x200c58f88c0985f 0x23247bf880a963f 0x1302683c8b7120e 0x355e24e84a3076e)) (q (w 0x21a26aec3a1180d 0x198c00b4d559aaa 0x17942af8412802f 0x150413b8c689b13) (w 0x39c4569833304f6 0x18ac6d288250b5e 0x29ec50e882b0c5a 0x1d1c3a68749150e)))) (q (q (q (w 0x199c413842d0a5a 0x204c416881f101e 0x2b4a634c0171032 0xdec1398cd9131a) (w 0x192266ccda11a76 0x29ec3cb8c630c66 0xca422a86f512d6 0xa84011837b0556)) (q (w 0x173c41285af19b2 0x199c413842d105a 0x18b44118fcd1056 0x336600b88131056) (w 0x16da6e3cfbb1a7d 0x2a1c3b98ad304f6 0xc046e3853f1b06 0x173c41285af19b2))) (q (q (w 0x10b440f880f102e 0x209c415862d1046 0x5c41688130cce 0x379e315882899b3) (w 0x3ecc3d4882b19b2 0x31c634815b1f2e 0x20aa634c0171032 0x31a600b8c69095e)) (q (w 0x2b2432383351d29 0x29ec50e8e7104f6 0x1d1c3a68749150e 0x3f7266cc5af0a52) (w 0x33646c28ded88d2 0x203c41085cf104a 0x209c415882d103e 0x389c4148e250aba))))) (q (q (q (q (w 0xb9a70bc82b095e 0x36ca71bcd7f1f22 0x10dc2db86190c66 0x9ec56486470666) (w 0x279c3b987970a4e 0x16bc6c18769150e 0xf4c0ed8d7e8c33 0x361430c853f19ca)) (q (w 0x203c40b88211bda 0x209c415882d103e 0x12bc6f385cf104a 0x385c7d987a91056) (w 0x5c4098c690cce 0x5c4158e25018e 0x388c51746198cc6 0x186440fce29056a))) (q (q (w 0x15146f54017802e 0xd4c7cb461998ba 0x76c6cf4c699c66 0x146c1408a369aff) (w 0x3d443074a3780ae 0x150c7198bd10566 0x36ce15580969b3f 0x7247e68d8f0f96)) (q (w 0x74451b87a51b3e 0x1f3c3ef85431b96 0x1f9c3f687d30fae 0x3c642b34de78cce) (w 0x1f9466c84e30fb6 0x1f7c2ae82571bce 0x1fac3f687d30f9e 0x379e00b86670fce)))) (q (q (q (w 0x150c6728fd3092d 0x37b42b3449783b6 0x1f9466c84e30fb6 0x1f7c2ae8de7092e) (w 0x1f9c3f587e10f9e 0x5c3e987ed0cce 0x38dc21687d89bcf 0x96c4a8877315a6)) (q (w 0x9cc172821103a2 0x367c1bd82b30fca 0x1f4c3f68c691c66 0x56c00b86670fce) (w 0x32c2634cf971f9a 0x15bc5e8802d0bce 0x76c2a18dd919ca 0x19242338bb48bcf))) (q (q (w 0x25ac55d87971ce2 0x1f942d784550dea 0xdec15583290bce 0x76c15082eb05ca) (w 0x3e5c3d28fcd18d2 0x1f9c6f3815b02da 0x5c29087d30fda 0x93415344678cce)) (q (w 0x66c161837a976b 0x156479b81ce8587 0x29cc1408dba9963 0xb0c6a68d150eaa) (w 0x15642908257176a 0x1d5414e8eb48eab 0x363c1f283e70556 0x32c40e482511f4a)))))) (q (q (q (q (q (w 0x150c6e581d117a2 0x3f643de47558cce 0x34c45108e35039e 0x43472d4a739f32) (w 0x242443a8ec9118a 0x30c17581d1146e 0x377c0868136976b 0x1eac3e18cd909ba)) (q (w 0x1f043e487af0f76 0x66c1aa804b176a 0x12e0e586670aba 0x21044718097100d) (w 0x242443a87ab913e 0xbac15581d1146e 0x1f0a3ddc0c305ce 0x1e9c3e487af0132))) (q (q (w 0x29cc02587bb0f82 0x1d543338b871e6e 0x346c45f404b88ce 0x152c41d8cd909c6) (w 0x288471a81cf0ab6 0x376c6fa8f991a62 0x1eee333855d1e6e 0x241c48080991015)) (q (w 0x119c3aa87ba94e7 0x1a0c22a8f5e8f77 0x1eac58587530d7e 0x199c6f48e370556) (w 0xdec1948fcd0eaa 0x12c0d287bb053a 0x332c3fa47ab88ce 0x199c3d5887510e6)))) (q (q (q (w 0xdec1948fcd0eaa 0x12c0d287bb053a 0x279c58547ab88ce 0x3cc18a86f71c6e) (w 0x240c484880d0422 0xdec19487ab10f6 0x6943dd8fcd053a 0x119c33387550096)) (q (w 0x944126837a8097 0x1eae2a18bd11962 0x3e446a68d150bd9 0xb0c13980c31bd2) (w 0x1f243d787c30f7a 0x199c0b68f670f82 0x3e62161c15b0f56 0x2b122f6c6671e6e))) (q (q (w 0x9847cf86e1158e 0x8442d780631a36 0x38d471c81d10ab6 0x38dc17581cf1bea) (w 0x199c2f680c31e6e 0x34c22f6c7ab1f9a 0x17b67e685ed1e6e 0x3f342f68f371441)) (q (w 0x1fec0e881de8bdb 0x37a471b82eb0556 0xa741bd83290186 0x1fd44008f37039e) (w 0x1eac16185ed100a 0x199c025815b02c6 0xd741bd404b88ce 0x119c6bf804a83bf))))) (q (q (q (q (w 0x1fd407a88688097 0x21dc6d98808853b 0x37a4450884311ce 0x18ac3f542c38c56) (w 0x28dc3e3435d8fd2 0x28dc3e24467920e 0x744233862b15e2 0x17b612b8f731b3a)) (q (w 0x4ec1ef80371971 0x38c4ad80830262 0x2bc47680c31e72 0x3fca3ddc3f11bb6) (w 0x4c409d8b7d09a2 0x38c4ad808307be 0x23a469682cd01ce 0x1eec31580c31bd2))) (q (q (w 0xdec2f680839f9a 0x38e0cd866707e2 0x17b66fa8f7d17a1 0x38c3ddc35306aa) (w 0x5c025835d07e2 0x5b4041891481c7 0x66c3dd837b01c6 0xfc4333801706ba)) (q (w 0x18ac3e240838096 0x18ac161890c81c7 0x1ef631588088587 0x275a585c1631016) (w 0xb0e1618de90556 0x5c025835d1616 0x311c2f240838106 0x254439487730826)))) (q (q (q (w 0x18c216825f0dca 0x2bc406183d316e2 0x372c0e8837b04e6 0x2ed60cd83f10a92) (w 0x2ed41a983550459 0x5c025835d07e2 0xb0c041c6670106 0x2c2c00b804b06ba)) (q (w 0x1d6a025c04b0106 0xf2c7b540838186 0x3f543bd8fa50fb6 0xa0424b85e31b3e) (w 0x1f4c3d2816d0876 0x2f442d686670fce 0x179a116c543002e 0x3f340cf8d9f0542))) (q (q (w 0x199c00b8521045a 0x31da116c01706ba 0x2bb462087d90846 0x25c15582e7016e) (w 0x3e543e584f101e6 0x1f4c3f687e7045a 0x5c3ef87cf0fae 0x35fc3d5422d8cce)) (q (w 0x39c05782b68587 0xb0c24bc0c31bd2 0x1d522f3c4a50336 0x8b4161815b1afe) (w 0x9416680e88eab 0x37a425083a1056e 0x8b425280e98186 0xade3aa83f10096)))))))) (q (q (q (q (q (q (q (w 0x1274073848314e1 0x6943aac0c31bd2 0x129411685e7056e 0x3f643d2422d8096) (w 0x1f4c3f687e70fca 0x66c0128c2c856f 0x11940ed80830742 0x30c24e82eb0942)) (q (w 0x3f9a2f3c4a5056e 0x38cc63485670566 0x2646a88fcd1c6e 0x1fb43f287d30fce) (w 0x199c116804b0bce 0x18d43bc4567802e 0xdec155832908aa 0x67c2b382a10046))) (q (q (w 0x1fac04c85af1aa2 0x1f4c3f687e70fca 0x12c333822d0bce 0x1bcc3784567802e) (w 0x3e7c03183cf082a 0x38d46988e390732 0x38dc2508b110556 0x12940618de91e6e)) (q (w 0x30c62a46f39f9a 0x1bce0d284a50de6 0x1d6e4878a7310f1 0x159c0d286f30ea9) (w 0x12c25280170bce 0xada2b3c22d0cce 0x3a61f884a501d2 0x125a15bc62b0fd1)))) (q (q (q (w 0x6943aa81a5094a 0x8b42b380e906ba 0x5c02584a50cce 0x97c2b284128097) (w 0x1df43b986e714a6 0x1faa074c2811a2e 0x125e00b822d928e 0x95c2b3c0c31915)) (q (w 0x23d451b87be8bcf 0xbac0e884670c5a 0xf9c59c44678186 0x162e2c587be8de7) (w 0x125c333846702da 0x30c79744678096 0x66c23384a50bce 0x30b22f3c04b092e))) (q (q (w 0x1274175846503ee 0x119c25285670186 0x12c24b82570bce 0xa9c1218e1888cf) (w 0x81a153c7bb06f6 0x125a233c04b08ce 0xacc2f644978096 0x2a442bf45e79736)) (q (w 0x6942f3801d0542 0x15fe12b86671f9a 0x179e405816313ad 0x7140e182a103bd) (w 0x12c12b857f0ace 0x81c2338497034a 0x3f643df41df8096 0x23d443888fb11e6))))) (q (q (q (q (w 0x119e3338b870c5a 0x73c2b3c62d11b9 0xacc2f6cddb0aff 0xf123bcc2571736) (w 0xbac0e88a6d0c5a 0xca4045806b0186 0x8c1bd82ab008a 0x3f343bc801d0542)) (q (w 0x77c025819b08ce 0x25c4014023892e 0x23ec41e889b11b6 0x25c40042a190e2) (w 0x28842a5883b1132 0xf1615581cf1a62 0x23ec47980991005 0x1d6c31688f510e2))) (q (q (w 0x77c02580230cce 0x2662d78d608047 0x8e011804b040d 0x14c68a80c312fd) (w 0x386c3d4843b1eee 0x73a025c8271042 0x30c79b82eb03b6 0x199c0258fcd03bf)) (q (w 0x209400b87cd1042 0x1152025c0230b9e 0x2b243d086831e26 0x13c419b8667104e) (w 0x173c412804b0fde 0x204c41680170f9a 0x8c714404b8046 0x8e01189690096)))) (q (q (q (w 0x9ec19985b71d31 0x2a1c37387730f2e 0x8442d78e710ed6 0x371c29f85430fca) (w 0x1f5c3e787df0aba 0xbf4719822f0fd6 0x1f9c3e987ed0602 0x5c01183030cce)) (q (w 0x8c18187eb128e 0xc0c3f582b7002e 0x8e33180170046 0x1ff2025c3d31a0d) (w 0x1faa117cb451286 0x39dc0e74467802e 0x2b740ed88ed13e2 0x45c085804a892f))) (q (q (w 0x87c5928b070a92 0x125c0618e210386 0x119c18188ed0cce 0x2eec103404b8046) (w 0x8c233804b092f 0x33fc7068a2e8097 0x23b440587c7068a 0x58c0b687eb0606)) (q (w 0x12e01180170096 0x18ac3f48f15019d 0x251c00b804b0046 0x8a233c0170096) (w 0xadc2338301019e 0x50200bc0170096 0x50615a80cf9d22 0x388410f810b160d)))))) (q (q (q (q (q (w 0xc0c31588e90186 0x76c0ff856e856f 0x231c4aa8b7088cf 0x152447f811707a6) (w 0x76c10f8b25160e 0x202406182eb1c42 0x504333862b11d2 0x5c0a082b70606)) (q (w 0x38822a5c0230096 0x270c12e45b78186 0x1de640081ce8eb7 0x1eae1a2819b06f5) (w 0x152c0118497002d 0x152e1a18fca892f 0x3d9c01580310115 0x15140fb87ab16d6))) (q (q (w 0x5046c78c651be6 0xc0c15a8add13e2 0x5b4071414182b6 0x12c00b84970282) (w 0x16da071c2570046 0x5040b182b71002 0x38c2a582570096 0x5c181849702b6)) (q (w 0x125c0a082070046 0x5e0118257002e 0x12e3e38eaf120d 0x8a00bc663002d) (w 0x54a00bc017103e 0x18ac2974023818a 0x16bc6b540e39f52 0x18845698cfc8283)))) (q (q (q (w 0x10ec40341f78422 0x2b2446242b78f4e 0xcdc3168a4a892f 0x14be4b782b709e2) (w 0x2014403828103ed 0x11544c241f78f4e 0x7dc27883371496 0x1d4c3a6868314f6)) (q (w 0x23ea297c52f0a5a 0x16de487854b8c5a 0x21d443c82810281 0x18863e987af10e6) (w 0x354c38689ff0ee1 0x7de15b81f68f57 0x192c52580990c99 0x29ec50e81f7066e))) (q (q (w 0x14a43a9874d0e92 0x39243108af101c6 0x264633890e8133 0x1eee08281528133) (w 0x62600b8189018a 0x26bc0e780391f49 0x76c5e88ab50ab2 0x31417382eb0566)) (q (w 0x1f7e00b87cf8a86 0x355c542807516f5 0x96a40fc0c5199e 0x255614087851562) (w 0x1ebc3d387ad0f6d 0x1d1c37389fb12aa 0x181c53f85290ea6 0x74440f845f08d2))))) (q (q (q (q (w 0x248406282e705d6 0x62472480170a42 0x1eaa4c2c6670fbe 0xb9c588845f0556) (w 0x35447d080c5103e 0x1f7c4c284a51f4e 0x62400b86670a42 0x3bc4708e5a8f57)) (q (w 0x1dc418984551186 0xaac31081f7066e 0x24220fbc68305ce 0x7dc3e48bad156e) (w 0x1d4c3a686e714f6 0x3e440e88d4d0a5a 0x5c06282e705d6 0x199c3d581891c92))) (q (q (w 0x3b9c4b6877083ef 0x2c441558f911aa6 0x35447d080c505ce 0x5c0fb84a51f4e) (w 0x7de0c48e490cce 0x1f7e3b889ff0f59 0x18842978d511aa6 0x117c23485b714fe)) (q (w 0x26c41738b9f0556 0x1eac0fb8545018a 0x5c29081891c92 0x1cdc4d741f78cce) (w 0x1e1412f85ad00a6 0x1b9c48a89550502 0x14a4175875303a2 0x5c57880e3018a)))) (q (q (q (w 0x353460640e38cce 0x12842b583a317a2 0x35447d080c505d6 0x199c07184a51f4e) (w 0x624724801703ee 0x245402d8a4281c7 0xe646a68f9b1f62 0x13c406284a107a6)) (q (w 0x2642528fa71aa2 0x62472480e30a92 0x81c0fb8667002e 0x19c673409983ee) (w 0x174c2008e7e81c7 0x19c72941898baa 0x26400b819303ef 0x3ac79780248133))) (q (q (w 0x54c0188156804b 0x2640c780bf0a5f 0x150c6e34099802e 0x230431688c8831f) (w 0x188603a897e8ba7 0x11a40898a751cb5 0x1eae31689008e6f 0x202c40fc62d1005)) (q (w 0x2661bb809892ab 0x5c4b6c0c50a5d 0xf0401340998132 0x22da1e0c08b0122) (w 0x1f124c2c7c700b6 0x94c20449c39c8e 0x102612b8e6c84a7 0x34ba4ffc28f142d))))))) (q (q (q (q (q (q (w 0x61c23b4a1791ba 0x28de1588c7088ef 0x370a521c29f1e79 0x153c5f64a4b85a2) (w 0x6de0db8e948a9f 0x16f22ddc5510b75 0x5ac77245bd8aa2 0x29c60b58e6a94db)) (q (w 0x25a539c1b91cf9 0x7146f7409782c6 0x32e0b280ca950b 0x290a558c5430c11) (w 0x154c0db4a43869a 0x2ade1988b80836f 0x3d92576c17b1711 0xdcc1924af182c6))) (q (q (w 0x369a583c9af0066 0x26400b8b070296 0x5c06280991a3a 0x1edc27287a6802f) (w 0x52e12481ce8133 0x1f4a124c57710b5 0x5a583c7af02fe 0x3dc4064b0b8cc6)) (q (w 0x2ce631588d4964b 0x15346ac4b8191ae 0x16bc738827b0666 0x9ee46b883911a2) (w 0x230241cc2511bb1 0x28ea5c3c80301ee 0x7746e54a3b83ae 0x179e2f3882a9713)))) (q (q (q (w 0x32f43dc8f891039 0x21ac28d87ae9737 0x65c48988d2976b 0x27c46c74bbb8326) (w 0x301a4f8c2b50a8a 0x15e44ba4bed8732 0x74c4ba4c078af6 0x23043088d1a83a7)) (q (w 0xcdc5fb84e70c92 0x1efc6b588ce92eb 0x66c0cf81a30fc6 0x25d44ec8d228347) (w 0x15f474e81c092eb 0x28742ef83330c66 0xa243a6874914f6 0x1efc4b78967050a))) (q (q (w 0x25d440181a3033e 0x226c41e88cf1272 0x68e0ad862d11b6 0x3d82142c9d711ad) (w 0x376c3bd8cd313ce 0xa341498ad30f0a 0x10ec48785af04e6 0x1eb2144c9070f8e)) (q (w 0x25ac4fd831317ce 0x1e8c5798b5e8667 0x714762477b88d2 0x33940fc874e8f0b) (w 0x18847b8474f98d6 0x234c466886b11a2 0x65c0c98bbb11b2 0xf2c4be4197818a))))) (q (q (q (q (w 0x2ab455e84dd14fe 0x234419b80f30b5e 0x1e8e3ff886b103a 0xcdc4b3c0f30625) (w 0x23643d188d292eb 0x3a1c6f688ba8f47 0x21ac7b888d093af 0x2eee60b839693b3)) (q (w 0x1d1c4298a531b99 0x2ce47738d4d1f8e 0x23146a68b9090a7 0x214c43a88d31276) (w 0x12e43aa48539b4a 0x2e462528c049673 0x21864308b0b11b1 0x2e7a5f3c6bf07e5))) (q (q (w 0x11a45968c0d8f2a 0x1b3c00081d4982f 0x60da86c10dd2 0x42a685511b05) (w 0x98411b82bd03c6 0x8444d286f1062a 0x280456386e30003 0x6d607e86b70d76)) (q (w 0x21c20f1c2ab0de1 0x92643c88750492 0x35ea15ecbb510e9 0x139400d854d93fa) (w 0x16c4d249fd81ee 0x18c0da8b94976b 0x319e1e789ee988f 0x2e02634c62b11ad)))) (q (q (q (w 0x31c600886691616 0x252a63bc16d0a35 0xe341838c8b9616 0x2dac01c85a70bb2) (w 0x198c4f88fd10456 0x33c63886690cce 0x33e3318c71056a 0xc1e3348c8b0021)) (q (w 0x199c33187cf032d 0x16b45fb419786ee 0x8bc35b8bd1143a 0x280c5ca47cf816e) (w 0xf4c15588a912ea 0x29fc1e9c7cf05ce 0x1ffc2a18c171176 0x218443586670f46))) (q (q (w 0x20741bb815b0cc6 0x19a46388307032e 0x1f3e06780111616 0x234c46889d713b1) (w 0x275e3dc886b119a 0x7445e88a7b1a01 0x2dc0a389cb0d76 0x22ec3408e8493b3)) (q (w 0x76c12f8fd50dca 0x150c4ec82eb03a2 0x1ee4489805713ae 0x65c40e87cf033e) (w 0x198c430815b06ee 0x2c2c435866711a6 0x31c433480cf0022 0x5741e94197860e)))))) (q (q (q (q (q (w 0x305c3ee88bb14fe 0x1e8c3ff85430586 0x25b440e886110d6 0x199c1838c71032e) (w 0x4458586690cc6 0x393c4eb43d3819e 0x22a23e7c8d31226 0x51c45d80631bda)) (q (w 0xfa4ebc8cd1286 0x9043ab83ef0d16 0x9ec2a0833504ee 0x287453d8e710b36) (w 0x16bc35b86bb158e 0x2af201fc8d10422 0xf2c01c8fc50652 0x22a471b8ad5038a))) (q (q (w 0x1140a4805300c6 0x338472f8f228483 0x135c1e580350f12 0x3f445d846915a2) (w 0x275c12080ef027e 0x1f3c03d8045007e 0x4405b80c30fba 0x15742f9886b119a)) (q (w 0x234c46885af0236 0x3f344898f70807f 0x76c7c882b3039e 0x234401f82eb05ce) (w 0x21ac46688d30022 0x393c02b89d8807f 0x214203dc7b91226 0x1764541838d195e)))) (q (q (q (w 0x2f44129807b1f9a 0x199c4698663156a 0x19a43ee8543119a 0x3f34153407b9616) (w 0xb9c0ed82b3039e 0x150c161807b05d6 0x233443083d3007e 0x31c40cb896d103a)) (q (w 0x19a43318667060e 0xfe06780111616 0xbf41e080311f89 0x1f3c02783010606) (w 0x63c1b787dd0f46 0xdd418183011b7a 0x65c4b6881d007e 0x2c2c4668c71060e))) (q (q (w 0x198c43080cf0022 0x73a01fc6690cce 0x75c056407b8432 0x2b633182b515ba) (w 0x2b41b786190125 0xfc1038663056a 0x1dbc1588d2e815b 0x39d2067c1dd05ca)) (q (w 0xdd41b78dbf0432 0x2b474f8555019e 0x376a056c03f0cce 0xa34067ca170c5a) (w 0x2c1c124413f8526 0x1f8a0c7c7af1f42 0x23cc47a87bf0282 0xa64139862d11f6))))) (q (q (q (q (w 0x1fac7d982888283 0x3cdc0a089010f8e 0x198c2a2896d027e 0x199c01f829906f2) (w 0xacc067413f840e 0x3532067c293051a 0x216a0a0c42316f6 0x24243e48fa71b9e)) (q (w 0xf947f08b7a832f 0x9262348fd68483 0x48412489ad1191 0x9040c7819712d2) (w 0x98c6ec81411f6a 0x37a417280b704ce 0x4fc4b680cf05ce 0xde41468299040e))) (q (q (w 0xfc333866304e6 0x16b468740cf815a 0x86c53d826d0bbe 0x34c42bb843b0e9a) (w 0x21d443887af057a 0xeec616413f90de 0x66c03b83a508ca 0x3e8413684a1093a)) (q (w 0x34c409f821b094a 0x199c171815b0cd2 0x81c1598d9b03ae 0xfc05680cf06f6) (w 0x50601d826c827f 0x108c6a68077083a 0x181c0cd81a2831f 0x25a42d68ccf0542)))) (q (q (q (w 0x9b40398d0f00ee 0x237447a8e570436 0x19a409f862d11f6 0x75c17182ab02b6) (w 0x2b41bd82b31b36 0xfc0678663040e 0x257c49a413f8cce 0x396c41588c91d5a)) (q (w 0x9b469a805300e6 0x21e43e38ddb0436 0x4fc476890f120e 0xacc6cd81d705c6) (w 0x56c01f80ad0cce 0x198c10380cf06f6 0x33441f38544827f 0x48407788c115a2))) (q (q (w 0x25a447d893916c6 0x2b420cbc9b50c5a 0x3344086854507ce 0x21e441581211192) (w 0x6a40c78197121e 0xb9c05b8de9018a 0x2b43348667027e 0x33c1bd815b007e)) (q (w 0x34ea090c663040e 0x4fe15989ff078a 0x1afc4da822f12d1 0x12642108fb10ea6) (w 0xec2a28d4f0c1e 0x1a413682291c5e 0x75c09f82e7016e 0x67c0c981a51b36))))))))) (q (q (q (q (q (q (q (q (w 0xdec0ad82070242 0xfc3338663019e 0x75c6cd40cf815a 0x36847c381ce8243) (w 0x34d46b2413f83ae 0x3ae20c9ce2f04da 0x23ec46081978d06 0x18b44b487530e92)) (q (w 0x251a0cdc9b50a5a 0x66c25284af0106 0x25b419480ad0cc6 0x75c333818f06e6) (w 0xdc410381931b36 0x1d22041c03f019e 0x20ac7568753032e 0x243c48388790f8e))) (q (q (w 0x81c0c980831192 0xca405686670cc6 0xdcc4b6803f06e2 0x4fc1754083819e) (w 0x3ed41aa83530186 0x19a44b680831736 0x20e0678373007e 0x37a209fc0691d41)) (q (w 0x9b401683c11a22 0x366c0eb837300d2 0x3cdc2f6419786e2 0x1a4136802d0782) (w 0x366c0eb819713fe 0x33c1b883730106 0x252a041c0ad007e 0x179a041c0830cd2)))) (q (q (q (w 0x13646a780c310a6 0x169c5cd85d9080a 0xa401880350262 0x2f84114897300a6) (w 0x2b4334866315f6 0xde413982ab016e 0xb341b88299051a 0x155469782b30a92)) (q (w 0x3a7c172876f19aa 0x20c333803f03ba 0x155469782b31702 0x7741728e9f0ede) (w 0xfc33486670106 0x26b457889548107 0x94c0298fc512d2 0x26fc0c7826d1a6a))) (q (q (w 0x24c2a289ff0436 0x64c57082dd1a7e 0xfc33386631b36 0xc0c1bb837505fa) (w 0x24e103808306de 0x86c4648d771055 0xddc1ba819315c2 0x3dec18082fd1bb6)) (q (w 0x64c3f587c702fe 0xdd418186670cc6 0x21e46ed820713fe 0xbf4056803f0126) (w 0x1dba049c0830602 0x20c01f809306ea 0xdd43b786691296 0x205201fc03f0106))))) (q (q (q (q (w 0x1ec2041cf8d1f1e 0x6043e9409382fe 0x28dc6c740ad90c6 0xad45b58545019f) (w 0x10741268a82831f 0xf9403b826d0b4e 0x1cc0ab41978452 0x2d5a0cdc15b017e)) (q (w 0xcc443b406d80da 0x68e0868c74833f 0x19aa0d2c42d081d 0x92629081a9807e) (w 0x73c0eb826915b9 0xc9c1a5834f0062 0x98e15a8225131e 0x126450d84470835))) (q (q (w 0x1ac1f184db09b2 0x9de033815884d3 0x81a13dc03f1339 0xa36062828992ee) (w 0x1efc41182f914e1 0x1902149c62d0fc6 0x9fc216806313aa 0x2a60548efa8533)) (q (w 0x3442948351008a 0x9a435289e7163e 0x264445787030e0e 0x1f8c41182f90532) (w 0x2dc149862d11ba 0x924008828d0512 0x2c7c411428d84f6 0x25dc12c42a18c5a)))) (q (q (q (w 0x42c08b82a1016e 0xe5a146c28d0222 0x24e2150c39d0612 0xa36290828d0c5a) (w 0x20c3e583511ac5 0xa340ad817b0302 0x9ee13d8249007e 0xc8c10483291541)) (q (w 0x30c13d428d864e 0x3c344c8427b8512 0x1fba153c1d10513 0xdaa15ec1110216) (w 0x9ec48f42c38dbe 0x250c497899084f7 0x25a43f188c105f2 0x22ba166c9b50c5a))) (q (q (w 0x237441182690532 0x267416682930c5a 0x44124803f018a 0x9a606180b704f6) (w 0x29043d8857701d1 0x2642149c053110e 0xbe477f42998e12 0x24e43f1852d05bb)) (q (w 0xa22180c5210c5a 0x44494877d0e12 0x200c27289ec8513 0x61414488711182) (w 0x254412f81d10602 0x14c00882930c82 0x29a41b54289922e 0x1c2453d8929110e)))))) (q (q (q (q (q (w 0x137429587530e9a 0x35341448d0909b2 0x19c03a8035122e 0x56601f815302b2) (w 0x14a433d84371e8d 0xa2625780b90a5a 0xa22149c5f319d5 0x1c1c4f3895d0866)) (q (w 0x230417c80bb1322 0x236c49c87e31046 0xb34316883d1136 0x1792166c0110a42) (w 0x30a478d430197b6 0xc0e04682a5003e 0x25bc0358199008a 0xa62183c8dd0846))) (q (q (w 0x14b418087530c76 0xc1c457429984fe 0x32744018299085a 0x2a92180c01104fe) (w 0x29a4479873f1e22 0x25bc1838b8d0992 0xc1e43884230a46 0x18f42f2867f1321)) (q (w 0x22ba184c27f0c72 0x117c184842d060e 0x3f418084a5093a 0x18b443888231182) (w 0xfc4ce827f059a 0x9ec13481590022 0x29a44fc43018492 0x22ba183c4dd0a0a)))) (q (q (q (w 0x13641e583e3166e 0xc221a9c27f060e 0x118c15088af085a 0xd4c252849d0942) (w 0x267431688dd1046 0xfc13481590602 0x56613d80110492 0x11046148f29072d)) (q (w 0x1140358303088e 0x276c54d87a484d3 0x60c0b781811c4a 0x1f52180c15b133a) (w 0x276c54d80938126 0xc040ac430382b6 0x5d43ea4159807e 0x4140ab87f7017e))) (q (q (w 0x20521a9c03102b6 0x93404343559ea6 0x2341528c29072e 0x66420d839d0122) (w 0x108c216896f115e 0xb3412c82990922 0x230464e8803020a 0xc4015803904fe)) (q (w 0x2674316887111ba 0x924008803f02b2 0x11a412c408784f6 0x9fc043830709a6) (w 0x5644ce862d0072 0x924008803f04f6 0xc5c62b88c0810f 0x84415586051a36))))) (q (q (q (q (w 0x15144798b0119d6 0x1274457845f171a 0x108c216896f0a46 0x129449c83090186) (w 0x14843168871010e 0x5644ce80ef0022 0x1f2a043c03f04f6 0x20a13dc105017e)) (q (w 0x25a2152c27b0186 0x5ec0ad82a502ae 0x2674043818102de 0x21e0ac8031007e) (w 0x247a0acc19904d1 0x9a66cc8087810e 0x81a152c0c30f49 0x894166c327056a))) (q (q (w 0xdbe3478a1e860f 0x34429483290151 0x1bfc3a3804506d2 0x24b434b82f90d4a) (w 0x2c7c0a187e30d72 0x355a054c0b70186 0x118405e846d018e 0x19ec00387330d3e)) (q (w 0x250c49a800d0142 0x2d443a9845f0d7e 0xdc607e85210a52 0x1bfc38b8c9f190d) (w 0x50c5b1892d086e 0x327c30f864286e7 0x287c384878f0afa 0x19b43a9874b0f02)))) (q (q (q (w 0xdcc05c80bb0512 0x73a144c0fd05f2 0x3c6c0468373803a 0x108c03480450332) (w 0xdd60a18b630d2e 0x1efc72b81991e35 0x18ec175885b03ae 0x3cdc316836d05de)) (q (w 0xdcc045437784b2 0x1efc02281991e36 0xdce46e82730516 0x10b421b836f00c9) (w 0x1c1c4f3852d0a36 0x14c006837306ee 0x18b446d889b04ae 0xdda1b7c2591e6e))) (q (q (w 0x1a5c37f806906e6 0xdd41b78935125a 0x200c14487e31e6e 0x137427084e509be) (w 0x230407e80a906e2 0x20f431582590c8a 0x18b446e88db1136 0x1f8c5348c188153)) (q (w 0x135c06184dd0a0a 0xa2646e84691cb6 0x34032868f0ced 0xa2c14382830656) (w 0xda44a189350036 0x1c2435f874706da 0x3f4264874113f6 0xdcc03487be80cb))))))) (q (q (q (q (q (q (w 0x13944018c110516 0x117c03284dd0a46 0x24e40618f371732 0x230405486390c7a) (w 0x25a441e88db0512 0x267412c89b50c5a 0xc1c12b8521007e 0x2a6043824904d2)) (q (w 0x108c2168ad7115d 0xdb431d85e48493 0xa261398d3484d3 0x1d343848a7b04d2) (w 0x30421b7c52d0ea6 0xdbc31c863d0512 0xfc4ce862d0492 0x2a60548037010e))) (q (q (w 0x1fba124cf551101 0xd561aa817b02de 0xdbe43f816f1031 0x366a1b9c50509ad) (w 0x5bc411437584e6 0xde63168377910e 0x21c01f815b144e 0x6043e5437b8152)) (q (w 0x66c1a9810502f6 0x22046f0887e8337 0x66c1bc43c59112 0xfc04380a906f6) (w 0x66e1978c18810f 0x81a043c087123d 0x13945c1437b831e 0x202c4648d070836)))) (q (q (q (w 0xdac38389e715a2 0xec19483510932 0xc8c4158b2300a6 0x3142a2828d064e) (w 0x81c4bb8b6b056a 0x241c42f827f06f6 0x10ec5c687c68647 0x6c29588b70846)) (q (w 0x1c1c48089e712c2 0x228c4878c4f07a2 0xc521bdc27f11d6 0x22dc4b58b8d1e62) (w 0x10ec21686ff0f8e 0x3dc4f6836b0846 0x217c13f832f09ca 0x15844f943d390f2))) (q (q (w 0x10ec45b80e90abe 0x26bc3e3805300ea 0xfc447827f08ee 0x158c679874087df) (w 0x106c1e587670996 0x1374614839d088e 0x1140ac80b30272 0x3a1c72887c700a6)) (q (w 0x240479889830f32 0x9fc47c88ed0a8a 0x81c447890710be 0x12a0acc87901fa) (w 0x82453d85a70b5a 0x1f1c7428e590d76 0x19742cf89828097 0xf44938c29072e))))) (q (q (q (q (w 0x12c022806b126e 0x5642c883e5124a 0x20ac103827f11da 0xdec1e9880b07de) (w 0x217c01f888f10f2 0x3622025c90711f2 0x18c35d8a7b0e4e 0x2c020acc42d172a)) (q (w 0x251418980b70556 0xdac37f892d12d6 0x56445b804b0652 0x9fc1f7882b01fa) (w 0x202c47c885f10f2 0x223c19188c907a6 0x12e0438907007e 0x20ac216806313dd))) (q (q (w 0xf9c06288b71e62 0x2b4472d83cb07c6 0x9fc47682070096 0x223c191890710be) (w 0xc1c025c087007e 0x11bc050872c82b3 0x10dc4968065128a 0x27b437f82ef0866)) (q (w 0x21141b58c9d1336 0x21e4197882b11d6 0xf02050c8c909ca 0xb46ed8f370356) (w 0x9b43e381d70436 0x284139828b1b36 0x95c44785211016 0x1d4c35f89448143)))) (q (q (q (w 0x21141b88529016e 0x20ac46488791146 0x27ec1ec8b84860f 0x11941ce84c9072e) (w 0xc8e24e84a108be 0x2dc5938d0b1881 0x23b418384a50646 0x232443c882b01fa)) (q (w 0xcb41958c06860f 0xc8e53d836b0bca 0x14b43a9874d0e12 0xe741ec85b486f7) (w 0xfbe20f841d16f6 0x73c0eb8d7305d5 0x86c11485450f32 0x105c1cb804d007a))) (q (q (w 0x26e424e84a108ca 0x19f2026c07707de 0xdac64f857b065a 0x29ec37f87170bca) (w 0x1fac35d892d095a 0x13405b80c3128a 0x228c422837b094a 0x23e401f888f11d6)) (q (w 0xfbc21189af10f2 0x376a026c8ed00ee 0x75c10d85450f32 0x9cc6cd826d1d4e) (w 0x138426f890f009a 0x26bc050830709c6 0xfc447890700ee 0x18bc10381590096)))))) (q (q (q (q (q (w 0x13604388c911f2 0x2dc4fd8c3f199d 0x10b400d8c410e8e 0xf411489008143) (w 0x117c26683cb079e 0x1f1c4fd8ccf008a 0x2d8c3a28747016e 0x1aea1f7c8b70a5a)) (q (w 0xc8e49686ff0646 0x105e2568c9f1c1d 0x128404883b50749 0x105c3f580c30332) (w 0x9cc14587c7008a 0x211449686ff0646 0x10b447c88eb1146 0x12c220bc4a5116e))) (q (q (w 0x1c5c39a867b0172 0x12841d283a70d8e 0x251449a80b700be 0x21141f784a5082e) (w 0xfc44788eb1146 0x202c26f84e1085a 0x22dc07e80a109ca 0x12c6cc882b009a)) (q (w 0x2324483815910f2 0xa2c19143ef810e 0x14c03489350f8e 0x28427084df07de) (w 0x13445b842d01fa 0x23ac45188451192 0xfc44788f9120e 0x3664415815910f2)))) (q (q (q (w 0x202a026c0870096 0x310431480f30a0a 0x10b46698d1b162e 0xf9c26e88b70a8a) (w 0x2b4426b80b707c6 0x20ac02684691cb6 0x241c47682071b32 0x21c0ac88790096)) (q (w 0x217c3848e608097 0x363c26482630e82 0x2d6c5918b3d08be 0x263c19482b511da) (w 0x169c32b866a809b 0x28605088b682b3 0x263c02681590a89 0x202c46484e5040e))) (q (q (w 0x223c290810b022e 0x3bc0438907007e 0x13602580370072 0x108c136827313d9) (w 0xf4c4fe88b715ce 0xfc44781051016 0x21e401b80310072 0x20ac18380a082b3)) (q (w 0xc448081590143 0x223c464862f040e 0x12c077804d007e 0x56604388f9120e) (w 0x193c1b583330dfd 0x9b42d3866b04e6 0x414405832f07a6 0xfc44789070a42))))) (q (q (q (q (w 0xdc018803901de 0x18bc0ac80a110f2 0xc407788f9040e 0xfc447804b009a) (w 0x28604388c9120e 0x96c196832b03a5 0xc8c3718f11086e 0x56613f86bb0d02)) (q (w 0x1b8c37f82a704b5 0xaac37886f512d6 0x251405b827f1602 0x3cc413f8e5102b2) (w 0x23ac451884510be 0x137c43c80ef11f2 0x202c082882b09c2 0x2324050890109ca))) (q (q (w 0xfc447804b009a 0x19ca0acc087120e 0x2bdc60880c70af2 0x129405b891d05de) (w 0x1974191837b128a 0x9cc2eb842306b2 0x3b7c1368ad71bb6 0x223c47588a3108a)) (q (w 0x21e401b8031007e 0x1d4420741d3820a 0x117c1cc84cd054f 0x129405b849d0942) (w 0x2114191837b128a 0x10b443c88eb1146 0x2d8a199c8c9079e 0x20ac43c8945082e)))) (q (q (q (w 0xcca1e9c8b7085a 0x5640e988b70512 0x23e42a289010f32 0x223c026803701de) (w 0x137c26e8907007e 0x1394405810509c2 0x138c48782070096 0x56604388c90142)) (q (w 0x11944a284a50f19 0x108c1cb832306f6 0x169c56b89270b8e 0x23b447588a3108a) (w 0x21e401b80310072 0x10b41918b9483a7 0x211413f81d3116e 0x232443c88eb1146))) (q (q (w 0x2e470243239056 0x10b43f5837b095a 0x37d445b83d31e6e 0x9cc76181d703a6) (w 0x217c2d5826d04e2 0x20ac10381590646 0x138c405890f020a 0x28426f84e509c2)) (q (w 0x23ac45188451192 0xc401c80ef11f2 0x12c0268879006e 0x21c483803f111e) (w 0x305c3288b2c809b 0x151410384691a36 0x151c6cb866a8143 0xdc02680a10b56)))))))) (q (q (q (q (q (w 0x12c01f85210072 0x1f1c23b882a8097 0x5ec0c1816f1016 0xfc043888f0096) (w 0xe3c23e8dc48097 0x25dc026cccf08d6 0x26bc6cc80c500ea 0x28632f890c810f)) (q (w 0x32920acc65f11f5 0xa440e741d380d2 0xcce32f818e8647 0x9b21bdc04b040e) (w 0x23021e9cab51c32 0x18bc44643ef8c5a 0x197c0674417910e 0xad419382270a8a))) (q (q (w 0x111e1988c14819f 0x221c0ac849189c6 0x12c01f89b50c5a 0x1d4a1bdc37b02b3) (w 0x148e294837117ce 0xf4a2afc2970241 0x197c02543d38452 0xa5c0eb826a8aef)) (q (w 0xdee1bd83ee8af3 0x81a2bdcc931d79 0x23ea1bdc37b161a 0x15f63168887088e) (w 0x81c0c7859f936a 0x197c01f837b09ba 0x197c6c7437b8096 0xad45ad8037167a)))) (q (q (q (w 0x1514103837b0096 0x16d40ac83ee8b6b 0x167c33a88c082b3 0x197c60b459f8c5a) (w 0x81c2a281590096 0x7146a28c6482b3 0x42c5178a8106be 0xad432f8039006e)) (q (w 0x169c2e0859e8b6b 0x12c2da8039006e 0xfc1bd820702b2 0xc401b8b5c8b6b) (w 0xdec2da85d78072 0x20422dac1590096 0xe3c2428b5f0bd2 0x170c23484d30a3e))) (q (q (w 0xdc08685a70b82 0xdec29080390062 0x16d410381590096 0x60c0c087a482b3) (w 0xc0c05f8a9b06f7 0x35ec40c430382b6 0xc0c0a9451f904a 0x60413d430382b6)) (q (w 0xc41a9815702f6 0xd5213dc03f02b6 0x113456b43538216 0x17062268b8c8b6b) (w 0xc0601f830102b1 0x9ec01f837902b1 0x2e7a0acc1590602 0x136c28283e70a8a))))) (w 0x1e5428a427b89ae 0x1fdc0bc87b08603 0x1798202 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(2,36271648864107700828045351),(3,1805979736741134342),(5,1188999232510689289),(8,1425454),(11,138551417905199),(13,12987016787981905813536),(17,10738720922),(18,65289373785569761890058384),(31,193),(37,16108011617),(38,1089997568292274326),(50,10322970482954274724148567019266470418689934229535),(54,788217356233130129),(55,1562782060006162458),(61,8412557569709665771688),(65,864778000075071521),(67,1035947773613301914),(73,7084234350619175419937),(75,2535548817783202240660741470543901),(76,8043483056850581823504),(80,133057081213042),(81,6368958896100940945220405467365416),(82,205517995937372218446829543430),(84,8855473049822917566496),(86,7084387477404552478753),(101,1072082975572320985181528924174),(103,8966203113789426360474),(111,945857637244936334),(113,120407261962385),(116,279805884750195533073965260814),(128,702640713217089569),(144,11812593833),(150,14832607381),(159,129204428857489),(160,111612242813070),(165,1067478468093370536),(167,716158662683574417),(172,15436030049),(188,864776900026572833),(196,76171182140358783877128334),(199,1135040712196710554),(201,133605361057967),(203,1135039063264977071),(205,36573585126059735993524249),(207,8929061869933241573437),(209,1026941125121343645),(210,100949475383920686996774982),(212,16913400032),(218,5821333838919515698717910129434638),(219,37783396502000237560561704),(222,155186539809360769894013406616960666820642),(223,11419319741546961422224856298497859665496098856992),(224,14905419600110310195234),(233,132502896590993),(234,1324114368224616454),(239,8966158076693439676569),(241,94907281256061970101428255),(247,2028404385679464301660219855937542),(251,10738720913),(259,1982694),(262,2170465435547780508135207559380998),(265,1342104577880981547),(266,262473513392659557448776220706),(267,1342130966965354539),(278,15436283928),(279,86446239585456102966550550),(284,212523165492200682788326650029407069528578917757329434),(285,120960977158287),(288,76171182131336742020923534),(292,8043645193034236928064),(297,138554573168781),(300,16242229369),(305,1139544311689863343),(308,911220587444230069240163860512),(315,87421510402193),(317,73450730030267509477974170),(322,623989486508621500718818525215),(324,96218677207089),(326,463043377573595008880301309966),(329,1035930180554768499),(332,299615645240530850851462701088),(334,8043618171433854951451),(336,76472970792327787375550618),(338,83022791770128),(339,12802522322347705884742),(343,1378164161628233746),(347,8855139796093801996316),(350,102814739316764),(353,19647258394225192691089440),(354,114859759342597481028821024),(357,12685058214),(358,126456387944602),(359,1103507265045233832),(366,106692168201999357554458649),(384,76171292771278136769462476),(385,864778549965103137),(387,2709837302242973080389680963377845882476568608),(388,36574175408367542557073440),(401,8892357563210970554536),(409,1094507216038748314),(425,7084391984306607366177),(426,864778000343506977),(430,16241590296),(439,7600923336364719194145),(440,204188363619124553156963505262934622470175),(441,1139531116342124698),(442,11745411121),(443,8486367051903113371681),(444,8486367051904388440097),(445,684626314707607585),(451,1094504467595583690),(453,14794739153262386675778),(461,1468229558448218118),(463,1040450824827379878),(480,53198934889711963091353740),(482,856725237389638869256136818714),(488,20771479611373918284407259527203119136),(489,138554237534383),(491,1085496716705767594),(503,126458467917914),(504,1089998115900424361),(505,10552217703737335218207),(506,86744375574962615928217629),(510,129207784546474),(516,1080969473349263407),(519,12322906976431257542726),(523,133056343572544),(546,995415928669298886),(547,37783396411922745173434400),(548,1085491219147604166),(552,1085492868750647441),(554,11585037196439035723823),(560,1522279351851835410),(563,127008761061545),(571,10671595665),(573,2170445636063934371261629612638225),(576,1103511116020621519),(584,37783396411922195417620512),(587,940906973449409311594649436220),(591,990912325283471514),(606,1026944424662892697),(607,104576031414278396255133725),(615,1094495120471482569),(616,133055739748507),(618,990912328639266973),(633,2515266406971510306941989988876316),(643,1139536065151606984),(652,1135030266232520860),(653,12987016787981636993041),(655,856725236946700783730016108570),(657,18943466561475078938740803873695596575),(658,118761350357193),(663,10738720918),(672,194621209362531),(674,15705358563),(675,16242229475),(676,16242262243),(677,138553901154425),(678,13023883251782714515482),(679,297137347494716228791800496162),(687,16174669993),(691,15436914809),(699,16980426849),(700,132502896591017),(701,29231426707906249435325580566021436396928479019040),(702,623991300118554212918572310560),(703,1035926881885814905),(704,62481017768964913116192491671568973864),(705,13282196222757367775272),(709,15436218384),(710,1080992019110232231),(711,131957033337000),(719,623991301078104709255226204192),(724,129758143275051),(730,132505043951761),(731,16913318012),(733,277331515939561726010775109666),(734,307042076882487431396084695084),(735,13429788193594314162220),(736,132506923425937),(741,708167595791243854139286085654),(742,100957333674368742474727496),(743,1094503917570736158),(745,15436824666),(746,1135039063399415980),(747,132506923163803),(748,1135039063399170220),(750,129208053096635),(762,4612203982417885093917),(766,76171182131347190535807180),(777,9298248970029465772060),(782,72845455256526777952116878),(784,1040456872140988566),(787,1094498417932353582),(788,138554908508340),(792,213863065600102),(799,7708187196958688130282974519984208),(800,1020099166546597742856454406176),(813,16443482301),(822,1751936541212688390),(823,37783101309053563100954672),(824,1769950939722170374),(825,297135835857880420980431011864),(827,14315123789751604543522),(828,1823994135250616326),(829,1842008533760098310),(830,15089887040847405711394),(831,3023169),(832,3514655),(833,3547451),(834,37782916774058281973399612),(837,3318029),(838,3350797),(840,3481873),(841,3514641),(842,3547409),(844,3318037),(845,10293733599277256081474),(846,1765424249612419078),(848,3318039),(850,3449113),(851,3514649),(852,3547417),(853,8855491110951476633678),(854,3318043),(855,3416349),(856,3514653),(857,3547421),(858,3023135),(862,4427475311459307946008),(863,3547423),(864,14499591230488700059682),(865,14647165183078376472610),(866,14794739135668052885538),(867,14499591248083033849922),(868,219910379552870),(869,123708346933398),(870,3186983),(873,3350823),(874,3186987),(875,129207382007967),(877,3350827),(878,222109402808422),(881,3481903),(883,3547439),(884,34458075442046894512341010),(888,94904624852840169098043423),(889,133606435152029),(892,1711498158918041660),(893,3350845),(894,123709756711114),(900,3547457),(901,3187043),(902,12765583798204147130397),(903,224308426063974),(904,1085496717980950733),(905,3187015),(906,14942313105852063088706),(907,15052993570294320398402),(908,8966203114341933973711),(909,63169953139549035506647062),(911,8412728729038447321295),(912,10067009607),(913,3023183),(915,3481935),(916,3514703),(918,34458075586179676921987090),(920,3318105),(923,133605360918678),(924,9003002016999626956948),(925,2842911),(927,3514715),(929,120960977551517),(930,3579064710499651502097),(935,1090003066722992335),(936,2842959),(938,972878685320478873),(941,14508844018487257410519054),(945,2974017),(946,2973999),(947,264948790484262715057731133471),(951,15503589551),(952,11585118278274758623261),(955,15503851727),(956,810742502202245148),(957,601709891971126391396179230920),(959,3383667),(961,1026942225639629000),(962,1089973376754507945),(963,11806208973589243494429),(964,1026942225773822109),(965,34156139261156903793066016),(967,3449209),(968,1032515441575152628765896966170),(969,12349259815),(970,133605831188693),(972,139104530219189),(973,133605831123122),(981,15704342631),(982,12765561280206010277917),(989,87971601817750),(990,133051376934940),(1007,37782326473739374294351901),(1032,1058466322915647630),(1039,126454307168284),(1047,127008090169494),(1052,76171182140359338062487722),(1059,1026942225236975816),(1062,1657452763560935472),(1064,73451099037217024275710150),(1066,1103513866007642316),(1067,96218006151325),(1068,15975290227836303171606),(1147,9664618512),(1160,133605361385670),(1161,8264925050529462878257),(1162,16241524752),(1164,12322934001327489499206),(1165,100954161383896490955063366),(1168,16108011632),(1169,125359158403281),(1171,113813011112078),(1173,1058466873409683663),(1174,3383583),(1175,2629919),(1176,1445673074652561430),(1177,14497235097),(1178,10551947470165694996494),(1181,1080987066072694873),(1182,76170480961397262013268129),(1183,1292568831210160160),(1184,19647258394216945615585302),(1185,10551947470165694996502),(1186,708167595791306944670606041110),(1188,129207784571087),(1189,15436873824),(1190,932357836364963985),(1191,1292568830941724704),(1192,3383599),(1193,8264979067335235330075),(1194,15436316700),(1195,10066796595),(1196,1094503917638443206),(1197,125358889861273),(1201,1026937277300465809),(1202,126458870571104),(1203,11584825526706189361181),(1204,15436333086),(1205,3383611),(1206,1310879),(1208,8855148803293056737310),(1210,11585118260681968443421),(1211,1094501165839007894),(1212,111526358554691710335696904),(1213,14020088512500382269497),(1214,133605428519114),(1215,1040456872140914830),(1216,1026940026213752974),(1217,139104530219221),(1218,927820696128970767),(1219,114363102486726),(1220,1058448728581857422),(1221,133603213639830),(1222,3023151),(1223,133603280773290),(1224,11806425149669892284448),(1225,8855419025868775497821),(1226,2482463),(1227,8855139778499468304443),(1228,792347517355601883927392223264),(1229,455589439917763151975300726815),(1230,126456723087424),(1231,86441775180659589822799886),(1232,1080956830509564006),(1233,127006882021545),(1234,11142315338119512449038),(1235,1008911880251637793),(1236,1013423728900579470),(1237,1013406134097330321),(1238,1058470721632542810),(1239,10671571086),(1240,133605831123094),(1241,11806479192865622130736),(1242,15436562490),(1243,309519164374091654748703113254),(1244,14027399318),(1245,8892357580805170086086),(1246,8929151952371149709393),(1248,132506923163821),(1249,8929151952371149299727),(1250,1445688469694529562),(1251,1139543212648120490),(1252,1445681871819423758),(1253,14508844000472858901004302),(1254,127558852821167),(1255,123705259687960),(1256,19647258394216945615552526),(1257,123707943944256),(1261,87971601793177),(1262,87971601784974),(1263,34156139261164601313984526),(1264,932341340871843994),(1265,123705729695897),(1266,1134994526869356590),(1267,3514721),(1268,2892097),(1269,127008761127081),(1270,29319845686888028321480733),(1271,24181431311148993462222862),(1273,24181431293134594952708110),(1274,1292586425543950368),(1275,3121473),(1276,29319845722916825407553568),(1277,3383643),(1278,279806791223248854758038175773),(1279,11745468561),(1280,3416379),(1281,2580767),(1282,86322065391674),(1283,87421711761561),(1284,3121499),(1285,1080959577744744497),(1286,127007553347786),(1287,123705662341150),(1288,138553565610048),(1289,1026944424327389391),(1290,1414228693312036890),(1292,127005539819670),(1293,1139536064883155144),(1294,3416445),(1295,14315123807345938333762),(1296,1135006073687965820),(1297,96218677297307),(1298,842274847023554733),(1300,133606032556210),(1301,16309330098),(1302,103366643826843),(1303,12617998514),(1304,102816283836559),(1305,102816283885727),(1306,1589797059895312398),(1307,1094498966815809690),(1308,87420771614766),(1309,1058448728581857449),(1310,96217939001494),(1311,102816082550934),(1313,8892389092256384262289),(1314,1445699466153213966),(1315,1062978718233223343),(1316,16241918016),(1317,12685058198),(1318,1094504467595583658),(1319,19647258394225192422604814),(1320,127005405601934),(1321,3383631),(1322,34155733468823776722681870),(1323,3416411),(1324,1094503917571162290),(1325,127007553347726),(1326,2744607),(1327,13960339654),(1328,120960977617103),(1329,127558852591791),(1330,127005338452110),(1331,1134992872366907451),(1332,8486340029205837258813),(1333,8929061886975671803965),(1334,2398346971400487747601),(1335,19647110820264355939139598),(1336,2398328957001978265617),(1337,299613830707999702000601530415),(1338,16309330130),(1339,8486340030308973068315),(1340,72543814295617704243101838),(1341,3481969),(1342,24181431311140196295327758),(1343,1135030266030686301),(1344,129206173802669),(1346,9298253516514476359849),(1347,3383659),(1348,94905289007684416478355482),(1349,11806208971939372072977),(1350,19647110820272602746191886),(1351,1013423729169260689),(1352,792727553399988360),(1353,37783211921949166198521888),(1354,3121515),(1355,102816753819802),(1356,19647258443769736931311642),(1357,87971601793169),(1358,2028404386888390116774549011972102),(1359,11142315338119445266446),(1360,19647258394225192691040270),(1361,1080943079768596527),(1363,1418669620776599584),(1364,837765196256469035),(1365,1085492868750647503),(1366,309519165923766777377276010522),(1367,15772434587),(1368,1099011915513651410),(1369,16107069552),(1370,15772434575),(1371,37782916774043986778587184),(1372,9335079442422691348680),(1373,3481963),(1374,32644945066126123295170586),(1375,103915594293390),(1376,96218677321870),(1377,96218408771726),(1378,109411771653779054783848495),(1379,3416427),(1380,14020088508102268911676),(1381,8412728722990328021142),(1382,118761148981398),(1383,123708951306390),(1384,133605361270938),(1385,13577366650333239574576),(1386,127007486197902),(1387,13960339611),(1388,1026944424931451080),(1389,23879015370781403396653070),(1390,133603213639846),(1391,7084252354570109820987),(1393,1026942225169875094),(1394,1026942225169916054),(1396,132505044336841),(1397,14094508182),(1398,4612122915974116999197),(1399,8855301946026721869968),(1400,3579078221848289452046),(1401,125359426838732),(1402,11141300275),(1403,105565532823704),(1404,133605830336563),(1406,71635164107590728847581198),(1407,126456253759655),(1408,126455783997590),(1409,133603213492374),(1410,133603213525146),(1412,123705729695889),(1413,12952805423),(1415,309519165923789295375412863002),(1416,133605361385622),(1417,1139539913039519898),(1418,37782916841612276182507549),(1419,1094498968963555482),(1420,1058466322915647686),(1421,8855202846491604951089),(1422,1292586425544015904),(1424,13960339657),(1425,133605831098555),(1426,9297861642867312123931),(1427,27808651491856696322809878),(1428,127007620407462),(1429,12765561280205473407007),(1430,14765744338),(1431,11806479192865420607517),(1432,34155733486843123370377230),(1433,13356005721448725102666),(1434,1040456872140914833),(1435,279803768576604378913216659487),(1436,1013411081966813337),(1437,32342381650910976496189482),(1439,1292586425275514912),(1440,29319698112917294823981070),(1441,123617277192009961460531234),(1442,10551803340134145040406),(1443,9298140900131283918875),(1444,127007687565462),(1445,104576695564622343550132250),(1446,1013413832088191132),(1447,1562802403186245664),(1448,29319845736440270149648410),(1449,120410483581070),(1450,1139539913509396685),(1452,13577348635934797078569),(1453,134156727894203),(1455,1035946675645563080),(1456,29319698112943136233275424),(1457,29319698112917294823981078),(1458,13577312604388730871887),(1459,14497136793),(1460,1058466323519676623),(1461,133606434889882),(1462,132506655146153),(1463,12987052816778052313120),(1464,16242032718),(1465,126455716888743),(1466,1873550777474809888),(1467,99517748945046),(1468,13577348635934797013040),(1469,129206576603278),(1470,9298240006267967611082),(1471,113810125045910),(1475,8486484144393913065499),(1476,1080990919329964200),(1477,132506654990481),(1479,16309256411),(1480,10067058771),(1481,103366643802266),(1482,86441553765684210439553055),(1483,111225344855148633803726895),(1484,14094090329),(1486,9298262521516385517742),(1487,1135040711928479954),(1488,76171292811814382176207058),(1489,1562802403186180128),(1490,1711489362825216060),(1491,1058460275534569670),(1492,4237577169922119083631047376055497164277121058),(1493,97318121816214),(1494,9298212957725321977899),(1495,94018982895766),(1496,129207382007995),(1497,1094507216374653129),(1498,91277847339953085911261201),(1499,63474139989883294159470606),(1500,1089998118048170185),(1501,8523422701530337919180),(1502,70124486732194071539032209),(1503,1508759207657734176),(1504,29319845686895725909377038),(1505,240188175867049786649616834577),(1506,29319698112943135964528654),(1507,13023838208638473871374),(1508,120410617757883),(1509,114363102445713),(1510,8486515700934635012296),(1511,133606502392039),(1512,15839617250),(1513,37782916796570231252451357),(1514,1094503917571096746),(1515,127008090243279),(1516,1418702609883824188),(1518,10551893412126692425745),(1519,100953275647418391828496463),(1520,129204361674911),(1521,133597307232307),(1522,544757696257672149703024877708),(1524,34155069322960886986653713),(1525,127007553347789),(1526,14496096279),(1527,16308994235),(1528,133053390569622),(1529,13023964301730452537376),(1530,4612208486017445355549),(1531,14020088505352482938909),(1532,309519165923712737481087778833),(1533,309519165923766794971811274812),(1534,60147454136610015368790030),(1535,940939013525403965817992208413),(1536,1085496717980852429),(1537,76171292834334579537576138),(1538,14496743507),(1540,14765744341),(1541,123705729687694),(1542,1135040711928553682),(1543,13577744959299411337320),(1544,34155991687204313848217632),(1545,12765709898993713274909),(1546,37783396411922745173442592),(1548,4464548965583463874585),(1549,29319845722916825340444701),(1550,12765628834750780817487),(1551,12766097217358431739983),(1552,37783211944482009621430304),(1553,127004935659670),(1554,12064490416065755627535),(1555,118761349963929),(1556,1139536064882999453),(1557,120410483581073),(1559,5801308950768048777592174132060182),(1560,11806353092076122865689),(1561,11806479192865622130720),(1562,127008761258150),(1563,138554908508349),(1564,1022603758613384357447966777418),(1565,1089990971088339142),(1566,132506655146185),(1568,29319845686869884500394006),(1569,103366643802269),(1570,129205234262173),(1571,2312459644815663563120083462258719),(1572,777500098112323837167787278395),(1573,96718677800186443045756969),(1574,1445681871819456526),(1575,11806479192865622065184),(1576,127006881423459),(1577,129758144315579),(1578,7969754636150751019153),(1580,102816686710934),(1581,1026924631440031901),(1582,1094503914685292717),(1583,8412701700842472407194),(1584,133603280773274),(1585,111225787599529900205940815),(1586,8966153550553823953064),(1587,264946674421302474197661204494),(1588,15033327712),(1589,127558852821199),(1590,113813011087505),(1591,127007553347782),(1593,123615100291544634567647238),(1594,8412701696994047139994),(1595,12987016787981636984849),(1596,11806479192865420779552),(1597,990912328505090250),(1598,127008962789574),(1599,133055538471123),(1600,131956831314032),(1601,8265136760399987286172),(1602,123616834470152191827386402),(1604,34458075464564892649193490),(1606,114363101986891),(1607,13892837530),(1608,8855477612254001307846),(1609,11806479223652350337056),(1610,117269494144196338226946082),(1611,37781330205425513064038426),(1612,122407096840658888262115334),(1613,1026944424931295389),(1614,29319808829428677921341469),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,102816485294234),(1618,1085463728873414798),(1619,309514329630133965006056054801),(1620,1094503917571219669),(1621,113813011087535),(1622,29319845736440270149992480),(1623,62871485144761566481203340),(1625,1040428282691272873),(1626,133057014972528),(1627,10551947455322220896270),(1629,139098825031710),(1631,114363102478481),(1632,9335079442422691332250),(1633,8412701705241055846598),(1634,37783211921949165929889821),(1635,19647258443765338347929626),(1636,19647221500734295821754394),(1638,8412701699742960402574),(1639,126457931743382),(1640,133605831172274),(1641,133605831172277),(1642,127005942472854),(1643,8043465016613079097377),(1645,11806208973588706598929),(1646,67707557569739948162424879),(1647,32340979549720044529565710),(1648,32644945066125572801159182),(1649,1040450824424702118),(1650,127008761307302),(1652,1040456872476901575),(1654,129206173646957),(1655,11031603344631304355874),(1656,72543814313632103021019278),(1658,15369625702),(1659,114363102503054),(1660,1630414672719790122),(1661,127558852665510),(1665,13288783961),(1666,138553901154419),(1670,10066747431),(1671,71335035919336430667890831),(1673,127008090218646),(1674,927828394320977935),(1675,13577312602188029493265),(1676,8892398125847945208020),(1677,134156727894235),(1678,102815075917974),(1679,7600896314770914394139),(1680,8855274911783164182555),(1681,12987070831177165439005),(1682,1085496717980573866),(1683,554660008826812758685718421535),(1684,12322934001327489499150),(1685,7600923336362504347663),(1686,1089970077414260850),(1687,1026926829993599151),(1688,837768498281513018),(1689,1562793056464879630),(1690,96768768688283),(1691,103366643761311),(1692,9298239985924720238742),(1693,810742502202261534),(1694,864790096045736000),(1695,1135040711928258738),(1696,1094503917571063974),(1697,1094503917638443174),(1699,139101106733120),(1700,101716571013289),(1701,842269349196808334),(1702,1080977169931051089),(1703,1135026963334570077),(1705,981868288160776281),(1706,8265123232005697019962),(1709,12322906976431257542670),(1710,127008090169367),(1711,986391685037899935),(1715,1135028616763613340),(1716,8633787863964255625246),(1718,102816149790865),(1719,1026944424327389329),(1720,129207382007965),(1721,12416573609),(1722,8892141388778314014750),(1724,8043492043707663343646),(1725,12765628834750780792858),(1726,990912328639144093),(1728,131957033476281),(1729,13355929156955920621615),(1730,9298140884736309698590),(1731,1094503917571219657),(1733,132501755133982),(1734,1135040711928201366),(1735,1135040711928217778),(1736,5829855740962542395422),(1737,1080981022584717456),(1738,9298212923638247186507),(1740,11745353882),(1741,11812593830),(1745,1058472916629209118),(1746,129203220455454),(1747,12550660238),(1748,9298167934925336166493),(1749,1026944424931451097),(1750,7969808679346547925128),(1751,68917073743777711762178193),(1752,133605361385495),(1754,8670996655768945770638),(1755,1013430326238879898),(1756,9298086833846011830353),(1760,132504036835392),(1762,1035946675377078422),(1764,11812593819),(1765,1080990919329906854),(1768,13577312602188029632529),(1769,1089997566144528543),(1770,8265069165717538734161),(1771,86871552278552),(1773,98967590600824),(1774,127005942472863),(1776,12765628834200420999194),(1777,13355924648408021327914),(1778,37783211917454912755327005),(1780,12349489305),(1781,1135040711928275129),(1784,1026944424931434653),(1786,124806650757288),(1787,1026923531391565992),(1788,8929151952371149840465),(1789,981870489063325789),(1790,8412728727938801459403),(1791,111613048217770),(1792,123615100178952994481725446),(1793,123615100178952994213257234),(1795,990912328102273181),(1796,129207314825403),(1797,8412557564211637756058),(1800,111225787599529898527817745),(1801,102816283967549),(1802,102816284008621),(1806,127005942497455),(1807,13960339627),(1808,8523422685585539956886),(1811,10604142622),(1812,16241639454),(1813,1040418382992457758),(1814,8375664084311025746090),(1815,16309248171),(1816,19647258430254539801411598),(1820,927840490828922958),(1821,981870484633411611),(1822,86446239585456102966550542),(1823,38884340828257813667862648739894386702),(1824,8265123242997524987979),(1825,264946977058585753522872246294),(1826,96768768655403),(1829,711654509138894875),(1830,6862891406993494630427),(1832,225322920576877649162462814222),(1834,10738720783),(1837,1094500068474699926),(1838,139103993290895),(1839,133605361328329),(1840,11806425149670160719904),(1841,1621361843598065703),(1842,8265069139324829949967),(1843,23878056036510077672480790),(1847,8855301948225745174700),(1849,8486213926217247629345),(1852,134156727763131),(1853,27808651491857247890653210),(1856,6936696433977169379421),(1857,10551749296938616569873),(1859,264946673646399610962649014289),(1860,122408351372412926619615298),(1861,11806461196059701379097),(1862,134702725243035),(1863,123315045737123898500644930),(1864,1135040712532615355),(1865,222109000056931),(1867,91284746525813397331984424),(1868,50180425894263872336332128754988285986),(1869,96768768655375),(1871,131956899332271),(1873,12987070831177367158816),(1874,113811266068650),(1877,1837524727892598790),(1881,117570471193471488694116358),(1883,1292559484488859662),(1884,8458542304514273450104985848602655),(1885,8670996659618042208458),(1887,104576031414278396255363103),(1888,297140067577936480091343749186),(1889,129206173704365),(1891,11142306355109513519118),(1892,309514329630174494103362068497),(1893,1135026960918650973),(1895,1026923530787553437),(1896,127558852329543),(1898,14206428078128464511811598),(1899,710651031360953757292124667930),(1900,96768164479022),(1901,19647258389718843613388814),(1903,113811198918825),(1904,8117414163180929892500),(1905,14020088509750865256508),(1907,871585958027251676400140951584),(1908,788225053955334286),(1909,127558851551271),(1910,10551893420373096783894),(1911,96218610016398),(1912,136128068075627420567365118791552516448262),(1913,15369650290),(1914,23878683284360327426474001),(1915,7600923328665922953231),(1916,9298140877039728304144),(1918,8855419025868774957083),(1919,13023910258534722691104),(1920,279803768724178326555694850080),(1921,264946977058585738679398146062),(1923,32342344752912628957028366),(1924,8043708243427744768027),(1927,792372904576340262918207832078),(1928,1059696320886729280101571313679),(1931,1914091971288039472),(1933,76472675437228434505547921),(1934,6493974569610130817105),(1935,8928926761944420720733),(1936,8707655931444491026493),(1938,66498483964537087903039633),(1939,584374197137547170308611612812),(1940,66498779112442267255906444),(1941,66196547657538609962229900),(1942,55617266144289887205113992),(1944,1053944579064004651),(1947,16308936857),(1949,7674566196924947480712),(1951,62266653421680964301078556),(1952,7600761173241754034209),(1953,539769061058762446553242501160),(1954,594245071879327059109264850984),(1956,126455515504777),(1957,9298212975316300472413),(1958,972870438983245974),(1959,122407096840672632358789126),(1964,1026919682966642856),(1966,10551803340134145040398),(1969,1053944575439527979),(1974,8855491099955487432747),(1975,708177872841491411418101317646),(1978,7600896314764337471503),(1980,128658296430698),(1989,8855301930079440609313),(1990,864774697848676383),(1991,711652310518341665),(1996,1080962878159519856),(1997,927825092632322126),(1999,981883686357368922),(2000,837753100084912186),(2003,1134990677303369817),(2004,1134992876058189917),(2007,5801393130689613225708247631265823),(2008,106394327491067840591265824),(2012,747788327321254800621033611302),(2015,15436726350),(2016,940910601039015841510602686524),(2017,601708681643106455508897849408),(2020,1094501168523468954),(2036,134704470311110),(2037,8855477611151335162007),(2040,1040456322586566806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177e410816f1109 0x243a2f3c0871ba5 0x21e40df85ed8cbe 0x9f42f385f3010e) (w 0x228c02585db0f8e 0x217c464830311d6 0x21e01f8159111e 0x36640438067135d)) (q (w 0x357c01989ae810f 0x81c0628e5a8607 0x21e0ac808711da 0x271a2f3c44d1855) (w 0x2404104890f07ca 0x9f4743875b037e 0x23ac45185db00ae 0x181641580fd02de))) (q (q (w 0x138c1cb8983121d 0xc1c2a283d9073a 0x1ac2e0841d083e 0x23b430287c7089a) (w 0x23242f9882b02de 0xcc475c45c190f2 0x1adc2f686059402 0x21e42e088b7172a)) (q (w 0x5bc02588c90666 0xfc44780871056 0x1706103815910be 0x202c2b280f315b5) (w 0x2c5c031827b1daa 0x2dc2a28f31116e 0x396c1e583e707c6 0x217c476846915a2)))) (q (q (q (w 0x1704199887911f2 0x20ac0b7804b040e 0x56401f888f010e 0x5bc03b830684f7) (w 0x1f1a183c5f31056 0x1afc1048bdd03a6 0x35ec1e787411cf6 0x3cdc773433381fa)) (q (w 0x18140e98ddb0e92 0xccc48082291382 0x23242718307116e 0xcc42af882b02de) (w 0x223c43c865f121e 0x74e0258159007e 0xa442a28cd31bb5 0x74c568819307ce))) (q (q (w 0x9ec2af8207019e 0x21e04381590096 0x1bdc1b489570625 0xaac22a41938e0e) (w 0x9ee0b387d883a7 0x1ea183c537083d 0x1ee137827103f6 0x181c2b88d8105d1)) (q (w 0x44c5bf433399ca 0x159611283268a6f 0x10f450984651595 0x2ad455789ae8b83) (w 0x187e1f18c7a8c33 0x18ee4c8827f1391 0x1782321cc7d1921 0x9445a6464f84fe))))) (q (q (q (q (w 0xad40888a308ca3 0x118c50946759b4e 0xfc64f583f08d1f 0x1a5e1048e130c91) (w 0x1b7e25b88ed072d 0x1d3c50683e10a91 0x2e7c4238b7c8e67 0x10c45fc47358f2a)) (q (w 0x1d5e0bb87a48e97 0x1e064618aad10d1 0x1e9a3c6c0c100d9 0x1f2a3d1c17302fa) (w 0xcf456447578eae 0x214e67489108f9f 0x21cc43a87cf10f5 0xed424d485b8fea))) (q (q (w 0x22be472839690c3 0x2c2233fc67f06cd 0xb4c05a49178222 0x4205ac0e501d6) (w 0x1e8c3ab491d94ca 0x2eb402d8c668eaf 0x240c3e488b91196 0xa9e1538d7a923f)) (q (w 0x240c45c8d7b1195 0x24a659288ca924b 0x132424bc4971185 0x24de50e8a57124a) (w 0x154c39781eb0d89 0x118462782c50462 0x11861b4864b08e2 0x2244238c5af1629)))) (q (q (q (w 0x1fdc440888910fe 0x11c441346c59116 0x206c40c88250fde 0x6cc053846088e3) (w 0x299c18a89370626 0x24b437f8a1d1402 0x5843d344618d6e 0x3f4264472f82d6)) (q (w 0x251e4a1873b1273 0x1f6414582f9156d 0x22cc3da88b710fe 0xcc45d449578d56) (w 0x237c444890111fa 0xf3c50e86ff107e 0x2c9c35b892d0702 0x2b224aec943128e))) (q (q (w 0x1f043e187b10662 0x27ec35f879717ba 0x127422f89390e82 0x257607e895d016e) (w 0x37124afc3311831 0x60c2954961818a 0x1f324b7c8d91122 0x207440a882b12be)) (q (w 0xdbe1b788a892bf 0x25ce468816f1111 0xa9a4dfc16f1101 0x27c37442a781fa) (w 0x2dc39f81929383 0x26fe4df881a938f 0x2caa4e4c9731049 0x392c1988e43138e)))))) (q (q (q (q (q (w 0x27561e786c508e2 0x275e1e78e4b1cf5 0x276640d81610ff9 0x1fdc3ea815d1029) (w 0x27c60b387ca82bb 0xf3c07b83371cf5 0x285e06087ba866f 0x125a513ccd71101)) (q (w 0x27ba518c8810662 0x3afc4134a4180b6 0x53c3d74a83918a 0x218c05681830182) (w 0x10143ca851c954b 0xcda556cbcf0a86 0x8444eb4ab78422 0x2e541558ed693af))) (q (q (w 0x201403181611c7e 0xcc472589d7104a 0x8441988ef493af 0x2b8650a87909597) (w 0x14520dfc491037d 0x285a573c38d071e 0x30643ec8afb830a 0x22a443f8331116e)) (q (w 0x2c1e332851909ba 0x11542ce8be3098d 0x27ec4b583cf0422 0x22740df4b0d950e) (w 0x192c2a98b0d11a2 0x313c37f8701143a 0x14aa0dfc3310be6 0x10bc02d8553978e)))) (q (q (q (w 0x2c560928d98961b 0x25b258fca170a31 0x2c7a58ac519162a 0x2c5258fc519030a) (w 0x12443e34b158cca 0x6fc13e84770f72 0x176c26e8b150022 0x6fe58386650a32)) (q (w 0x6fc45d8c151191 0x6fe198866509ba 0xdec3ee817d0f71 0x285e0ad8a1706f7) (w 0x240479883cf1cf5 0x6fc23b8a16962b 0x1f520dfc6650a32 0x117c65684af15f6))) (q (q (w 0x223c44180c5093a 0x1f5250bc881079e 0x2c7e441817f163e 0x2c7c592c1f70f61) (w 0x6fc4448a1702b6 0x199428c84dd160e 0x10145e783a4837f 0x1274250847f0a2a)) (q (w 0x199450bcae7018a 0x247a0dfc667037e 0xc346dc87c904fa 0x131c0628c04923f) (w 0x1f244b7874713f6 0x22e41e788d91b72 0x25bc3e44b0788ee 0x240a4b7c8d91b72))))) (q (q (q (q (w 0x146426e8b07142e 0x199c0df88cb0cca 0x22a460a88b6837f 0x2c1e39d8d7a942f) (w 0x3c4449a4b1f97ba 0x24e43a0873f0d7e 0x26fc45d4b2781fa 0x150c2028300967b)) (q (w 0x28543064301979e 0x1c044b58ae0942b 0x27d45ee4ae18dfe 0x12444154b57885e) (w 0x271c6bd4b5d903a 0x3f446889c79c86 0x30544e389009703 0x2d7407e8a171702))) (q (q (w 0x187469d49c78662 0xffc393841500a6 0xe6426385150e7a 0x128462a845f08fe) (w 0xf3c0618f37093a 0x56c28c882512be 0x13744e3836f134e 0x2d7614d876e92bf)) (q (w 0x8444678b838022 0xf3c73d88d70c5a 0x257c4b980fd02de 0xcc44e389a706de) (w 0x2e0c3d8495f89ba 0x3f44418b57172a 0x271e031801092e7 0x73c1cc89ff082a)))) (q (q (q (w 0x30c79b84a118aa 0x25cc0ad89a70106 0x1afc393862d110e 0xf3c6bd87410e7a) (w 0x2054444888f01fa 0x257c442887f1106 0x1bc49c495f89ba 0xcc44b4806f81fa)) (q (w 0x26764ce888e92e7 0xfec2d3820912e6 0x117c23f8515080a 0x13744af830116be) (w 0x257e33281bf15ce 0x22044df84471191 0x199426e895f1176 0x14fc606495f837e))) (q (q (w 0x257e333895e92e7 0xa6c4878a510b3d 0x3dbc5ca80530022 0xc3449287410d7e) (w 0x22440b78b570f92 0x22e441688cb01fa 0x16da528c4dd11b2 0x6fc3328a510602)) (q (w 0x3f020dfc66712be 0x255a4afc87f0662 0x20644b68191032a 0x255e29a896c8323) (w 0x25b2528ca751775 0x6544b64b8382b6 0x2fec22f8a50970b 0x2094284850d0662))))))) (q (q (q (q (q (q (w 0x255c2388827102a 0x6460df84dd0322 0x1ba424582b90c51 0xaac053845f0c1a) (w 0xc541898939041e 0x1c2434189fb1896 0x257c19887a10f2e 0x22cc458887f116e)) (q (w 0x3f42f984dd1156 0x2f744ea87c0814f 0x4f42f9872f08c2 0x59c152420f81fa) (w 0xe844ae84a102d6 0x182c2aa8397074e 0xc4c32582ab0c22 0x1d044fd86830f2e))) (q (q (w 0x1434528845f1272 0x6fc26e820f0a12 0x32ba107c33101fa 0x37d40168a631e6e) (w 0x1a414a8a650b1e 0x14cc29a8d9b13fe 0x275c0088e9f03ba 0x2472152c4dd1ace)) (q (w 0x2dc0a4805300c6 0x155464d83a10942 0x192c15586110c16 0x1adc34187970626) (w 0x24dc3a089fb0412 0x294422f893900de 0x83c15285090a1a 0x4f40df84dd0662)))) (q (q (q (w 0x7845c4420f81fa 0xcd429f81b70022 0x2fec2cb8ac50c8e 0x27ec22f8abb0f2e) (w 0x16bc6bd8a510e7a 0x2224284850d079e 0x83c362888b111e 0x15740c880fd014e)) (q (w 0x2582053c1bf09ba 0x62c3dd41919ace 0x6460628191041f 0xa961898af90c95) (w 0x1e5c15283311339 0x24e43a089fb0d06 0x644152c96901fa 0x15143ca8b9f08be))) (q (q (w 0xba2053c4dd014e 0x4417780b703ba 0x5845978b450556 0x38ec3fe83130f02) (w 0x30ca174c331061a 0x30c3ed816705f2 0xba464d83a10942 0x18b446089571036)) (q (w 0x1e8438486bf0d06 0x23144408a311192 0x6fc26e80a7117e 0x29e01f81bf0cd6) (w 0xba622f83cb0d09 0x5846f286371865 0x6443a08da50e12 0x200c443845f0f5a))))) (q (q (q (q (w 0x13746b38aad16be 0xba219ac0a70c5a 0x2e84174cc030b5a 0x222c47a8331179e) (w 0x2942230c4dd11ca 0xba626e8bcf05d2 0x2dc0618e731285 0x27ec264845f093a)) (q (w 0x2ea43d087970d7e 0x3f441e889b11b6 0x369407e8ae1110e 0x237464d8191074e) (w 0x143423084dd05d2 0x29c31683350a12 0xb8c6c74461837e 0x176461a84a10392))) (q (q (w 0x11c65e785430742 0xcc444288871936 0x18b419a850d08c2 0x1af219ac1bf014e) (w 0xb142dc81eb0192 0x8bc619811f189e 0x1acc3cb816117ee 0x1d044fd882b0d7e)) (q (w 0x117c57087ad0322 0x2ab44058b5f01ee 0x241c05384dd1ace 0xcd44478331037e) (w 0x1bdc34089428193 0xaac3f5831302ce 0x127430680b70186 0x7ac4e0446181fa)))) (q (q (q (w 0x1ace6198c4f1286 0x4b4095828f04a9 0x3946d68ddb1602 0x1fac061801f18aa) (w 0x56c0b581670f8e 0xc4c15582bf0d66 0x1d0410486bf0d06 0x118422f893900de)) (q (w 0x326c47585f30c22 0xcc407e8ae111da 0x16a4265406f89ba 0x1e5c34189fb062a) (w 0x16e4037864b0f42 0x3f419884dd0b5a 0x250c0b387ea80df 0x117c24e80b70186))) (q (q (w 0x1e5c35f89fb0992 0x3f4037864d0f42 0x143417481911056 0x223c19880c90a12) (w 0x6fc26e8335120e 0x7dc3df406f814e 0x167c0c1815b06ee 0xc3431688cf110e)) (q (w 0x5bc3a4801a8193 0x223c4b0882b0c0a 0x32446b88b7120e 0x13740378ae70602) (w 0x363a037c0a7037e 0x3ec2064c1cd0aaa 0x22a440c87d902d2 0x1be01f806e825b)))))) (q (q (q (q (q (w 0x44126808f1f71 0xf1c1df86e7006a 0x19342ec89590f42 0x94c1d081d103ba) (w 0x2df461a85ad080a 0x18b44608bcf0e6a 0x22fc26e8331135a 0x19a418041919192)) (q (w 0x23240c8888107de 0x1be0df80a700de 0x165c631839918a1 0x294c5438a7b081e) (w 0x16bc21687970f3a 0x35ea053c3cf1592 0x3ae20c8cac91412 0xba635b82bf9402))) (q (q (w 0x14fc34181e30c15 0xf3c6bd87670e82 0x35a441341e381fa 0x2dc0a4882c866b) (w 0x2994176805313ca 0xc4c00882ab03ba 0x1afc3418209175a 0x24941e787411cf6)) (q (w 0x2ab44948a671206 0x22e4465830d09ba 0x59c4a343bf80de 0x30c06287ed105a) (w 0xe8422f84a1016e 0x14242868c9b14a2 0x232c47884dd077e 0x2e8c59543bf80de)))) (q (q (q (w 0x366400843c782de 0x4140c3891f08c3 0x240c1e783c7105a 0x232c46c88b9085a) (w 0x54406087ec8b2f 0x25bc00d80670302 0x4142cb8c390e8e 0x240c1e783c7105a)) (q (w 0x146446c8301085a 0x232c45c84dd077e 0x6fc03789091122 0xefe334806f0b6e) (w 0x1f2457d817f0fd9 0x2d9c3f643c788ee 0x20b415381690732 0x30e43a3801b078e))) (q (q (w 0xc042168903079e 0x13741df851911b2 0x22e40df89091196 0x1be03785b700de) (w 0x1ba0dfc16113e1 0xdbc60a42a78a62 0x21fc19888a915f6 0x181c17643bf916e)) (q (w 0x30545c0881c878f 0xa6c72245978662 0xf3c0088e7b03ba 0x207446880fd03c6) (w 0x74466f80108b3f 0x37a41758cd50556 0x24404a805301c2 0x167c0b788251aea))))) (q (q (q (q (w 0x269c0618f370c52 0x19ac198859702b6 0xa6c0708d268b2f 0x1d1c008852919aa) (w 0x18a44fd87b103c6 0x30c79b8b2b0e8a 0x222440a83cf01fa 0x19ac25285971106)) (q (w 0x18140b78b7481c3 0x78e44788d71056 0xefc2528afb01c2 0x101c1ff851909ba) (w 0x121426083010a2a 0x38603782a715ce 0xcc457d89bf1829 0x38446488811176))) (q (q (w 0x2b9c28c84dd0982 0x386153806f090a 0xa921dfc1850f75 0x12542e983bf0a8a) (w 0x13042a28b9f08be 0x6145d785a6854b 0xefe24284c10182 0x78c4b283790af9)) (q (w 0x101425284dd077e 0x137415285d307f6 0x121428a8ae70a32 0x38607082a700de) (w 0x55a0f1cc1d1049 0xa9606289af024a 0x2b12070c03f01c1 0x10b446243798b5e)))) (q (q (q (w 0x2a0c47e43bf914e 0x15f61e78b32880f 0x165e0b78b4f1655 0xf3c2cb8afb1059) (w 0x236444888b91206 0xc042a545979196 0x1374260890f0b2e 0x12145738519094a)) (q (w 0xfc15380e100de 0x844553831480df 0x22c4197817305f2 0x22dc78487fb0fb2) (w 0x31424e40e190fe 0xcbc316880a854f 0x251c40c459794d2 0x1eac479459f914e))) (q (q (w 0x20640b587b48b53 0x198403745b990fe 0x1bdc39f870c8c0b 0x844613831508be) (w 0x1fec45880e1065e 0x22a4453887f1e12 0x12840298bfc81c3 0x16a406282a5079e)) (q (w 0x1ba359c5d309ba 0xdc53246c58cbe 0x3840088a391b32 0x7741e38e9e81c3) (w 0x1ffc1978192878f 0x1cfc3a38fb11106 0x26bc07784c913f6 0x25b422f81af00ce)))))))) (q (q (q (q (q (q (q (w 0x39ea374c0c5093a 0x84439ac0f7065e 0x1d1646887ff1c82 0x201c3b3c3090531) (w 0x1d146a689ed1016 0x1fdc4fe888a8f03 0x1e0444187ab9112 0x444b6818d0812)) (q (w 0x1ba461380c1078e 0xf1c008418d81c2 0x1f6c13f8c270182 0xcbc2168c1913da) (w 0x22043fe88bb118a 0x2e0c070818d1192 0x145c1c6896081c3 0x137407085451306))) (q (q (w 0x386362860500de 0x30a41d080c50941 0x2bec3f0418d915a 0x23b44428f0105f2) (w 0xe8461488af119a 0x3141e384a10022 0x144c2888a5109ba 0x1b14302818d1706)) (q (w 0x3efa0c6c06f01c2 0xa9c22f80e10d66 0x18f403240e1831a 0x127422f8371164e) (w 0xcbc60c87d90186 0x1fec40c836f1166 0x224c41a887f116e 0x1962f988a91156)))) (q (q (q (w 0x1ffc40e832f1701 0x66c3f2418d9106 0x27ec6bd88051202 0xda20cdcfb10e8e) (w 0x201c483832f0c7a 0x27ec38487470036 0x117c2648b510e82 0x1eac0cd80c3093a)) (q (w 0x20720c6ce4b031a 0xd5444187ff02c2 0x66c0c680648337 0x279c05b819280cb) (w 0x38ec216801b1882 0x22ec40d88c5065e 0x19445388810ffa 0x181426e86c50336))) (q (q (w 0x3574721406581c2 0x22a4468881d1852 0x30a20c6c4dd119a 0x1374456859f1aba) (w 0x78e49c81e2854f 0x6c061882f115d 0x78c4fd87471f62 0x294422f818d054e)) (q (w 0x137403785130a22 0x233c48c88f4831b 0x1c9c1cc891b0c5a 0x35ec05b873d0942) (w 0x16a407e83cf1c86 0x13740c68fbf12d2 0xe845b387dc831b 0x220c40e8c2902ce))))) (q (q (q (q (w 0xe845b342a7919a 0xa9c2ef80831852 0x26740b7894a854f 0x634153835592d2) (w 0x194070860500de 0x1dbc00840658d8a 0xa9e139827f031b 0x1c2453d88c104d2)) (q (w 0x6c3a9874d0c5a 0x22ec46289bf085a 0x19445388c91102 0x137430280e10d8a) (w 0x1f34061819280cb 0xcbc6bd8c190e7e 0x1fbc40a882b104a 0xa6c13740e19c96))) (q (q (w 0x144632a8bce86e3 0x145a2cbc30d0b2d 0x2f3c2a184051306 0x177e1c68c828b3f) (w 0x181643f842d1a8d 0x195640c842d104d 0x252a2b3c56711d9 0x19403785110cc2)) (q (w 0x1acc28885768d67 0x220a032c06f00ca 0xc5a049c37b0126 0x392c18943178422) (w 0x34a461285cc8aef 0x18b41e7840f01fe 0x20ac40788250a3e 0x3fe21681e30702)))) (q (q (q (w 0x196037866300c9 0x21fa0f1c7451105 0x9cc1b3451f9e82 0x824177826b0e12) (w 0x39ec66a81dd0e82 0x4406188cf1af6 0x18b472080f7065e 0x220c3ff81e30982)) (q (w 0x177c46b88d11152 0x194298848509ba 0x14a44f3819283c7 0x3c243fd851f065e) (w 0x307c667451f90fe 0x1cc06f45cd8b52 0x27ec2e68cd5078e 0x1b46a685270e8e))) (q (q (w 0x148a036c0c3094a 0xe044fd8d7b107e 0x14a45a880e10e8e 0x17cc036819b1c96) (w 0x1b625280c30a3e 0x3dc4d780670f4d 0xf3c6bd8b0d01de 0x23f413f8c9c81bf)) (q (w 0x37a070c889100a 0x37e294874713f6 0x2cc473d89971115 0x55c4ed805301de) (w 0xf3c06180df02b6 0x153429440df8422 0x38406f819b1c96 0x30c28f806d0022)))))) (q (q (q (q (q (w 0x1b1425284dd03c6 0x14c424285df0982 0x12c4a5406d80ca 0x1b14036859f01bf) (w 0x1b6032806f0a62 0xbbc0618cd50151 0x1d4c008870906d2 0xcbc60d852904fe)) (q (w 0x22ec3fe88c502f6 0x130403688c91102 0x129426e85310bbe 0x1b63628065090a) (w 0x14c0338dd513dd 0x311a054c8a9054a 0x844054881d02ce 0x233c531801104fe))) (q (q (w 0x17cc4688e410c5a 0x2a646b87dd1152 0xedc0548d8712c9 0x234c614895b0786) (w 0x19446688d71106 0x1b4289850f0d8a 0x3bfc00840a980de 0x60417c8a630a52)) (q (w 0x22dc45987d91f7e 0x298c02540e190fe 0x27e41878a3483c7 0x35341bd8b510a4e) (w 0x14c033845f0812 0x137406282a515c6 0x2e5407f8406878f 0x1d1c35f8a5313f6)))) (q (q (q (w 0xf1c7c785290ea6 0xa9469540ff89ba 0x222c1e78b3100a6 0x78c00880ff1112) (w 0xe9c1e183b701c2 0x129426e84c10722 0x124c32140e1890a 0x256c2aa8a750ace)) (q (w 0x143c362806501c2 0x2a4037806d0a26 0x13046c3804a81c3 0x2f3c2b340ff890a) (w 0x38407f895b0ab2 0x143c36280650152 0x2a6037806d0a26 0x2304070ca630021))) (q (q (w 0x1f6c17c862d1e02 0x256c1e183b7144e 0x220445d88c51852 0x2a445f88a71192) (w 0x1b14036850f0a26 0x198c032806f09ba 0xad45ce406580de 0x3d423d406d96b6)) (q (w 0x21cc3fa88130f5e 0x199428c406f90ce 0x3fe29f857c8153 0x117c0f1ca87173e) (w 0xcf442d8bfb0f2e 0x21ec3fa886310ea 0x1c02152c86710e6 0xbe459783c78f22))))) (q (q (q (q (w 0x201c3f388271dfa 0x18c1464407920e 0x3f0432680ef066a 0xdac3808a1d0f22) (w 0x3eba203c40704fe 0x2034481882d07ea 0x3d40c843f59172 0x222c44487f7102a)) (q (w 0x6461fa840710fe 0x5cc0bb89170f49 0xaf458487a287eb 0xfd609e83f50f96) (w 0x6fc3e681730fdd 0xb2c5a6415d82ba 0x6fe51781dd1c2a 0xca40df81910c4d))) (q (q (w 0x359c4b682b5145e 0x137403280a9054a 0x363a0c8c5190a6a 0xad40c78b5b1d1a) (w 0x2a415281910a8a 0x2c920c8c4dd00ca 0xfd43ea87f702e2 0x146429a819102ba)) (q (w 0x137403280a9054a 0x6fe0608d1c8323 0x36321fac5350a31 0x30c17684a10ad6) (w 0x101e28c84b9056a 0x101c2a28deb0ea9 0xa940c884b907ea 0x137428c80a900ca)))) (q (q (q (w 0x15f454a87ce8323 0x21ec3fa886310ea 0x14fc73c886710e6 0x64423f848b0f2a) (w 0x64603284dd0152 0x26d2152c47f1799 0x314c0c88aad00ca 0xa9428e840507f6)) (q (w 0x6446b38519155a 0xa96104875a8323 0x101e40681611121 0x189c1b582730edd) (w 0x1c2428c8d671cc2 0x1ff419e84970f42 0x231426e88811196 0x206c0df87da88f7))) (q (q (w 0xfba0b9c16102e6 0x2a41fa817308f6 0x1ff4464806510d2 0xfba054c1911102) (w 0x64446480a9155a 0x240c25f882c8153 0x2a20b9c8b9101a 0x2902054c5190cd2)) (q (w 0x222c3d883cf0862 0x39820c8c4091112 0xf3c58641bf93ee 0x443d7886b07eb) (w 0x19d423dc86710e6 0x19d443444979b32 0x19426e8187092e 0x2a4332812502b6))))))) (q (q (q (q (q (q (w 0x144e2178bc2892f 0x1dbc2af8f370645 0x2d740d68c4310de 0x2a4332812900ca) (w 0x2ec64c4519892e 0xdb461781451942 0x14a43a987090d7e 0x30547d082f90672)) (q (w 0x3dd443587d310f2 0x21b443288631026 0x318423d451d9062 0x4a40ad806509ba) (w 0x147e0548665024a 0x147c0cc8c610a39 0x4a40ad806509ba 0x440548665024a))) (q (q (w 0x21a224bc519092e 0x4a4032849718c2 0x21ea24bc0a9024a 0x4a4092849718c2) (w 0x292092c0a900ca 0x10442638d7b00aa 0x14ac3a38a5313f6 0x1eba02ac3cf085e)) (q (w 0x46c09e805508ee 0x1eba052c8651062 0x294409851316ba 0xf3c332886b09ba) (w 0x1e343d740a590e6 0x2b40b781831026 0x219c431886b014a 0x29603280a90cca)))) (q (q (q (w 0x205c40780550f51 0x8947164055904a 0x2b740618deb15ee 0x125e15a81dd05da) (w 0x125c43440a5814a 0x11ea052c0a500ca 0x2c7a23dc4dd0cca 0x9f415a828d01de)) (q (w 0x234444187b9103a 0xa9228ccd151152 0xca4146898f01de 0x20643da8a1704fa) (w 0x1f02152c2b51a2a 0x147e5ab8145160e 0xca413e8c150f8d 0x147c0778c61051a))) (q (q (w 0xad468a82a500aa 0x22241fa87b080ab 0xfd43e442a590fe 0xa9402a88b91206) (w 0x46c33a80110a32 0x19426e847b0cca 0x51202ac0a50152 0xa8c69842a5960e)) (q (w 0xc140ef429f853e 0x77e79b886f1a62 0xffc2028d0f0c39 0x13c098848d0a2a) (w 0x3cdc14f81df0386 0xca415280ef10de 0x204c7ba851d182a 0x49426e887903ee))))) (q (q (q (q (w 0x21cc052801100aa 0x21ac431887b10ce 0x29603280a90cca 0x1274250845f17f9) (w 0x22a0fbc4a503bf 0xcc54282a30402 0x4bc1a68327039e 0x3245f781270692)) (q (w 0x15409280a9056a 0xca460a4055814a 0x29643488c917de 0x232c44086651176) (w 0x15603284dd00aa 0x21ac0b78aa51025 0x804548412f90c6 0x19d454281fb134e))) (q (q (w 0xd241a68327039e 0xad40648bef024e 0x199402a8125025e 0x33a02ac0650152) (w 0x19405489b50216 0x1b44da40cf80aa 0x15143ca8065019e 0x41c503405580aa)) (q (w 0x1563338054819f 0x15f43238b59036d 0x27ec53d8abb0f2e 0x2fec263833b0e7a) (w 0x2942092c5af079e 0x49e284850d1be2 0x1dcc3cb863f18c5 0x16bc3b48a8713ce)))) (q (q (q (w 0x25cc2be41b7885a 0x117c093886b036e 0x218c43a8879024a 0x21bc433887310f6) (w 0x642092c55d09ba 0x287437f8fc106ce 0x345412e86e112a2 0x39bc1008a910812)) (q (w 0x73c1048a8505de 0xd340948011064e 0x2fbc08583290692 0xe8430384a1018a) (w 0x15546f88c9b024e 0x2fba093c49709ba 0x19ac0938b5b0cb6 0x1940548055024a))) (q (q (w 0x1d6436d8212824b 0x22c43558598824f 0x6fc56441299172 0x1edc01083c88323) (w 0x3e7c21184310b12 0xca41a4834d0cde 0x125c427827f17de 0x13746f88c9b0742)) (q (w 0x230c44088cb117e 0x19d44df4021918a 0x137401088bb014a 0x229c44088691196) (w 0x1540548065024a 0x150411981268043 0x29c0db8b330b36 0x21e443583cf0b5e)))))) (q (q (q (q (q (w 0x219c439887b10ea 0x95c2ae85f309ba 0x29e1a28c42814b 0x42052c669014a) (w 0x2fba092c86b002e 0x19a40528125068a 0x2a4010806500aa 0x29c00b884e80ab)) (q (w 0x15443486691176 0x5e01080a900ca 0x26d2010c16d0a25 0x19405480171886) (w 0x151432d8b5a80ab 0x29402a806c814b 0x5c2a28795136a 0xc044da401780ca))) (q (q (w 0x26d4238801680ab 0x14346f88c9b0cca 0x154032886f0152 0x291a02ac065002e) (w 0x208a036c40507f6 0x63a052c7bf02d6 0x5c0548e910216 0x345412e401780aa)) (q (w 0x11fc2458e7880ab 0x2a61148010814f 0x3c1a092c661002d 0x49e43388131eea) (w 0x22220c7c511002d 0x1c820dbc7f71e06 0x103c26384c10182 0x1d1c52989fb1872)))) (q (q (q (w 0x3061e7842d0036 0x6fe3f781770f51 0x84e403817b11a5 0xa7e46b816f1055) (w 0x2092180c3cf03bd 0x2d7443a43459af2 0x27ec3a3801b136a 0x1bc09384bf0022)) (q (w 0x5ec43388731026 0x30e2037c8630fea 0x6c0608747090a 0x5ec037865f10ea) (w 0x1fd4330886b0bbe 0xf3c431801709ba 0x194439886910ce 0xe845b380ac80df))) (q (q (w 0x30e43a381590a56 0x21c2056c42d10f2 0xbe43168f0101c2 0x12ec1e183b70fa6) (w 0x197c0978875015a 0x1bc2878c2910d6 0x21e44318873079e 0x1374437886910ce)) (q (w 0x4b2037c01700ca 0x22dc45987d905ba 0x196451740ad90fe 0x1be00b806f056a) (w 0x194037818f1369 0x3064978e6080cb 0x2742070c0c512ed 0x9fc03181278652))))) (q (q (q (q (w 0x220c469881d17de 0x2b44bb80b70096 0x25da056c0e10022 0x3840cd80ad0186) (w 0x4942cf851700da 0x5c32f80a709ba 0x2fba036c06500de 0x5c032806d06a2)) (q (w 0x194331801680cb 0x19639781be802f 0x1b664d8df11771 0x2a62037c2851055) (w 0x335417682ef0556 0x9b400840a783ba 0x3860c587f6815b 0x1ec2092c3cf19c1))) (q (q (w 0x3c0c3fa412d82ca 0x4be434886710e6 0x63e0a189431c99 0x51a0dfc059028d) (w 0x2fb4209428580ae 0xf0e022813285bb 0xf261478295039d 0xfd602c828b13a1)) (q (w 0x23a4036c4fb00d9 0x12a4256871687f7 0xf3c10889ee88e3 0x12164f4852c88f7) (w 0x123649a892f1865 0x63224bc2730319 0x125a25fc2730502 0x97a288c36b1cc2)))) (q (q (q (w 0x7440ee885d1386 0x145676884128a27 0x15d428988b51386 0x25445298a7b1ba2) (w 0x37e445a86ff0e0a 0x14ba28bc7c50516 0x81c1d184a10a72 0x28fc5f84519818a)) (q (w 0x145c4a880110a26 0x25b40ad836b0dfe 0x81c3328905170a 0x1464062803f111a) (w 0x146633289048a27 0x147601f888d0516 0x217428fc27f0a31 0x223428e87c51356))) (q (q (w 0x243228ec0c5007e 0x202419e85238cc2 0x144c4b6818b0a4f 0x144e01f888d0a3a) (w 0x147601f85271119 0x2bdc6fb81e103a9 0x19e417582ed0da2 0x2ec4a8825f03a2)) (q (w 0x29c437f80b70172 0x5ac02b827d06da 0x27ac51d85488a4f 0xbb457b8df703f6) (w 0x29ba29ac1dd19aa 0x8941398a6500a6 0x77429a80b71b36 0x1fa417c85270022))))))))) (q (q (q (q (q (q (q (q (w 0x242c42188a111d2 0x22340b582070aba 0x149e2898829007e 0x89412580310649) (w 0xbfc1828d2d00f6 0x23a40ee8cd51b36 0x146203dc2070186 0x217413e836b0a2e)) (q (w 0x1b2c28e83a300f6 0x81c293819d0186 0xfc446891502d6 0x64a28bc5131052) (w 0x22d45ee85198d02 0x202453583a301e6 0x81c0ce80c30d96 0x20a401f888d02d6))) (q (q (w 0x148a0cec8770a26 0x5ac49686ff1866 0xbe443b85131052 0x242c01f888d0fd2) (w 0x14e60ee8bf08a3b 0x97c2a6c1d117e1 0x9f454586ff12a2 0x81c29c885d00ae)) (q (w 0xbe4289882902d6 0x242c01f888d0fd2 0xf8c56a4539922a 0x250c45a8053118e) (w 0x162605b81bf028e 0x21dc0ce851d0a72 0x24540b582070a2e 0x144c414803f111a)))) (q (q (q (w 0x336c4978144833b 0x162443b451781e6 0x81c293851d0a72 0xfc446891502d6) (w 0xdb228ec5131052 0x1641458df9148a 0x9445a890505de 0xe641d083a30cca)) (q (w 0x147406184b90d96 0x81c48a816b033a 0x144c414803f111a 0x202465b88c6833b) (w 0x108c29e83fb15b2 0x23a44968a530826 0x6740d385131052 0x22d41d083990972))) (q (q (w 0x81c06186cb0746 0xfc153888c8a3b 0x149e1038665120a 0xfec29cc10b026d) (w 0x21dc7108755008e 0xdac62782ef0652 0x12e401f888d06da 0x69c330890d0186)) (q (w 0x149c4748207033a 0x77403d8bf08b13 0x1bfa03dc0c3040e 0x217403185890a3a) (w 0x1b2c1d188b500f6 0x144c41482070186 0x15241a68c448a3b 0xbb45f88dcb1bee))))) (q (q (q (q (w 0x74421189f28b13 0x20241fd85890a7a 0x2174031851d02c2 0x199445a852700f6) (w 0x1b2c62a83990746 0x23a40d380c30972 0x20a401f888d040e 0x2a3203dc19d0a26)) (q (w 0x22d4031851d8a3e 0x144c41481670746 0x242c01f888d05f2 0x81c0ee885d03a2) (w 0x18c4d488b48a3f 0x147c28e852780a6 0x81c0e881dd10ba 0x144c4148167033a))) (q (q (w 0x223403d87e905f2 0x2ca28ec90b007e 0x3bc09981370596 0x14e443b451f828a) (w 0x1bfc1b48c330652 0x144486851f125a 0x14f42598af30cc2 0x81c47481a107f6)) (q (w 0x144c4148167033a 0x223403d87e905f2 0xfee28e890b007e 0x231c56c84b7105d) (w 0x23a40a38cb7016e 0x147e2898829040e 0x20a40b38b2f0a45 0xfc44682f90a26)))) (q (q (q (w 0x10ac1cd45239216 0x22d41e58411082a 0x19ec39984d90e3a 0x3bc04e80bb118e) (w 0x5140a38cb70a3e 0x148c37f892d14a6 0x210c45083fb1012 0x1fa40b382070aba)) (q (w 0x2234289882900f6 0xfee3328905007e 0x294c16ec2dd028d 0x366c008451f925a) (w 0x147c37f89910a47 0x112c04084b3116a 0x24141fd84231ade 0x67447480530cca))) (q (q (w 0xbe4289882902ce 0xfc446807b0fd2 0x3b62040c51d1216 0x1bfc1b6899104e6) (w 0x112c25988b50a3e 0xfec48284231ade 0x59c0ce88e90cca 0x1fa417c85131052)) (q (w 0x242c01f888d00f6 0x22d203dc0810a3a 0xfee03185270746 0xa6c6e582290a91) (w 0x447778a6504de 0x1474040807b07f6 0x6742898829040e 0x18c52d88b480f7)))))) (q (q (q (q (q (w 0x9fc446408180a6 0x67603d88d51616 0x2f21fdc46f0e59 0x97c0a28013013a) (w 0xf8c63a446f828e 0xfac34d4513873a 0x18c20a846f0a3e 0x294c1cc83a3116a)) (q (w 0x1bfc250892d12a2 0x18f43f4836d0186 0x239c103890b095e 0x22340b784a51142) (w 0x1ec46a88291616 0x11be031841287d7 0x147621284e10a55 0x2232293c21917e1))) (q (q (w 0x29746944539807e 0x166601d8ad48b13 0x2e433d459f94ca 0x177e0878e0a8b9b) (w 0x29ba313c1fb0f09 0x20a404187e905f2 0x33546ee80b70186 0x14e41b0807b11aa)) (q (w 0x9cc53280531216 0x18fe10381dd04d6 0x30c414808314dd 0x1ec46a80b7018a) (w 0x14b232cc53906c2 0x3044383863913ce 0x1f140c1843b06da 0x34b4148828f120a)))) (q (q (q (w 0x196417681fb0592 0x14c139863f05de 0x1ec46a8a6504d6 0x81c0ee890b0a72) (w 0xc1429a8bf08c7f 0x774175836111d2 0x34b229ac539040e 0xb2431f85350a4e)) (q (w 0x81c0ee82eb05da 0x16414d87c48a4f 0xbe45378b89116a 0x189c2a4827315aa) (w 0xec41487e90106 0xcc11282291b36 0x149c05b80c50186 0x81c48581dd0c7e))) (q (q (w 0x14e41b0807b11aa 0x14d675b81468a4f 0x2fc3f4462780ae 0x23540b781811052) (w 0x20a231fc53900f6 0x10b459f465b818a 0x2d4c463469b9dda 0x79412d40fb81f6)) (q (w 0xf942a4874e8d67 0x18c45a805315aa 0x81c293885d0cb6 0x217403188b5089a) (w 0xfaa362c65b0a4e 0x1ec46a84ad0952 0x21da36dc52710ba 0x20410346e9864a))))) (q (q (q (q (w 0x196c293885d0d8a 0x24140ce86da8d8b 0x107c211844d0a5a 0x1ec46a806b0746) (w 0x1fa409e852710ba 0x51c49687470186 0x196c31f80b70d8a 0x1c862548ec08e3b)) (q (w 0x14ac1f684af095a 0x1c821f6c4110a5a 0xb1c6504721895e 0xbe4745865901a2) (w 0x217429c88430dba 0x1bfc35c86a50a4e 0xfb421484250e42 0x1aec393892d0e8e))) (q (q (w 0x1b1432d80b7028e 0x157438e88b50c7e 0x1ec46a80c30fd2 0x242a32cc8e71142) (w 0x1c5423c80d105f2 0x109439085290cb2 0x1c7445a83ed0852 0x235445088e70aba)) (q (w 0x30c3f4853900f6 0x1aec39386b90d4a 0x1b140a3892d0e8e 0x81c32d863f016e) (w 0x137c15088c687db 0x243452f8ad708da 0x26f421c8e890e2e 0x1b6c29685290846)))) (q (q (q (w 0x228447480c30fd2 0x19f409e807b11aa 0x272c0f282c10382 0x189c119884314e2) (w 0x239c29c8a6d04fa 0x15c0a3892d0e8e 0x149c42e83ed0f8a 0x10e632d863f016e)) (q (w 0xe2421a83eb0a59 0x24b43a38439070a 0x1f1413e8057028e 0x18fc32d813d07da) (w 0x14e403d88d5016e 0x7ba1c2c52710ba 0x51404e823d0012 0x15c0a3807d00fe))) (q (q (w 0x79454e40098582 0x97c12e809d0026 0x1afc3738147028a 0x25fc12c41ef8582) (w 0x19b437780b905f6 0x239c47486770d82 0x9661c288431142 0x2174119879304b5)) (q (w 0x242a119c3850a4e 0x1c241b6838985ee 0x144c20f43ed8a72 0x3bc07888c71012) (w 0x7045b1866d1932 0x8cc1f682590cee 0x17403188b5089a 0x243e281ef00a6))))))) (q (q (q (q (q (q (w 0xdb41b582ef0582 0x210c45088e711d2 0x1c24293885d0a72 0x1d4c34a86bf0dce) (w 0x2603d88d50a5a 0xe144748b35040d 0x2174078c27d0f8a 0x6221ac5390a4e)) (q (w 0xda416380d50752 0x325434f80bd05e2 0x5433680070d0e 0x3bb42378145013a) (w 0x9e421a88b500c6 0x1aa4529800904fa 0x1d4c3a387090d7e 0x210c45088e70a5a))) (q (q (w 0x217429c807b11aa 0xce405040098a4e 0x27433c40198a72 0x1ba206ac6bf1dda) (w 0x4c1308209061e 0xca400c8ca101aa 0x210c45088e706d2 0x1b9c077853900c6)) (q (w 0x149c42e86bf1dda 0x3a3c60a4019916a 0x228447380a101ab 0xea629c807b11aa) (w 0xea417d80bb0cf1 0x328433e86c10dde 0x9e442188a111ce 0x274293885d04ea)))) (q (q (q (w 0x242a17dc53906c6 0x3bb400c82fb05e6 0x149c42e85390d7e 0x235400488b50852) (w 0x15ec050401980f6 0x643a985291216 0x14e442188a111ce 0x22d4214852710ba)) (q (w 0x6603d88d50012 0x1d7c179861b0b01 0x24347478e890cfa 0x81c485855d0cbe) (w 0x235442188a111ce 0x9d413c85db00f6 0x14a429c852710ba 0x1c1c3c789e705f7))) (q (q (w 0x22d421480190e06 0x6603d88d50012 0x24b43c7874705f5 0x18c00c81450d72) (w 0x22d4214852710ba 0x6603d88d50012 0x97c04e80130cf5 0x24b44a88eed028a)) (q (w 0xe245a142fb80c6 0xdb41b5884311ce 0x197c4868e8f0a72 0x1ec46a88a111ce) (w 0xbec74780a086c7 0x228447383630dfe 0x10a4293885d1086 0x1ec46a8009116a))))) (q (q (q (q (w 0x7bc1b642fb8032 0x14a44fc87530e12 0x22d4031801905f6 0x235442188a111ce) (w 0x149c42e853900f6 0x50c07d866c8033 0x1741f682590cee 0xb040f7823300a6)) (q (w 0x10d44fc836d05de 0x1d4c38486e70d7e 0x210c45088e70a52 0x217429c807b11aa) (w 0x6400484230a4e 0x231c27180a080bb 0x12843f4895b07aa 0x242c50683a305f2))) (q (q (w 0xe1403d88d511d2 0x17400c80090846 0x81c29c836d1052 0x15241eb839680bb) (w 0x82423e8ce5073e 0x97c12e84a103a2 0x23a40408b490746 0x81c1c2852710ba)) (q (w 0x108c02e86ff12a2 0x3c441480190012 0x149c42e85390032 0xe8c10340099052) (w 0x2425283850942 0x12ac25383ea8033 0x217403d88d51216 0x138c180405d8a4e)))) (q (q (q (w 0xe5c47f8463118e 0x235447485d10b8a 0x2061c2849d00f6 0x19f4710819f01a9) (w 0x23a469682b905fe 0x235442188a111ce 0x3561c2853900f6 0xca41a68f1f1525)) (q (w 0x2fc410f804704aa 0x18c04085f10ad2 0x1f144148019116a 0x18f429c885d04fa) (w 0x242c25083a10c6a 0x1ec46a805d04e6 0x81c25283850a4e 0xc145de40818012))) (q (q (w 0x282078c1db0b0e 0x12ac13a827901aa 0x242c25787e901e2 0x9f43e2807b11aa) (w 0x9cc29c852710ba 0x176103800900ba 0x17602e80810141 0xdb41b581ef0e55)) (q (w 0x147c1cc86ff08de 0x210c45088e70942 0x18c25283850a72 0x206414852710ba) (w 0x118c3a38ea3118d 0x1ec46a849d0a3e 0x149c42e8063070a 0x1f1422884a51052)))))) (q (q (q (q (q (w 0x22d4211808104fa 0x149c42e80090032 0x284474805d0a72 0x20242788cc48013) (w 0x18f431a87e9030a 0x2354297890b095e 0x241c2853900f6 0x121454540198142)) (q (w 0x9f42a68e3080bb 0x61c3f487c505f2 0x26bc0a98a0700a6 0x231c27881131012) (w 0x23541988491182a 0x149c42e853900f6 0x21dc4858009070a 0x61c0a940818142))) (q (q (w 0x305448540a1820e 0x1ec46a833d09e2 0x18844de40d58a72 0xdb438389e70a5a) (w 0x2354474890b05f2 0x33c3f4801900f6 0x202405087c504fa 0x81c32f890d01aa)) (q (w 0x21741c280090102 0x153a004c5390a4e 0x1acc74c401983e2 0xbe40e88a8c8103) (w 0x11f41cb87e9073e 0x15240298ba712b6 0x25fc5a483a31a26 0x108c21688b50e9e)))) (q (q (q (w 0x2354474890b0532 0x6741c2853900f6 0x149c42e8009120a 0x10b468988b48143) (w 0x14e403d88d50612 0x24141c2852710ba 0x242c05084a50012 0xdb40f7836a8013)) (q (w 0x1b9c78740a18e12 0x2410340d58e12 0x20240a787c48013 0x5ec0c188290fd2) (w 0xe14004816f0302 0x2603d88d50a72 0x1ee099892301d9 0x4ea076c4b90a79))) (q (q (w 0x3ee2ec825304a2 0x14409980db0129 0x53e1138ac0820f 0x2f120c1c42d0909) (w 0xedc58c419d885a 0x45426c419f877a 0x7be27184c6822b 0x223a119c7910e91)) (q (w 0x139c070425382b2 0x154a070c4e31106 0x7742b94255885e 0xa6639d84cc84b3) (w 0x1ee44688e871039 0x387c03b803c85f7 0xc52180c3e315ae 0x2f72184c23f046a))))) (q (q (q (q (w 0x24d21b1c41114ba 0xc521c2c0fd0532 0x63c43443899406 0x1374295418f845e) (w 0xe7e0618cd4845f 0x178a1d4c27f1821 0x139c3c843d58516 0x87610e8ee887af)) (q (w 0x1dac3d086970251 0x5221f5c8b90d56 0xf8426d43ed80c6 0x10e62868f24886b) (w 0x82236c4e30a51 0x253c0a24021879e 0x4be6aa812e890b 0x9fc4c880631899))) (q (q (w 0x12ae4968144894f 0x9c40ff80530a29 0x14b20ecc1d91966 0x2664440450d885a) (w 0xd8e02c83628a27 0xd8a28fc03b0841 0x23f44598d4d079e 0x5843c345278f86)) (q (w 0x14e602588d28a5f 0x3e622a6c1dd0cc2 0xb9a2a7c34b069e 0x23946fb8f9905a2) (w 0x14c55f455383ae 0x2cbc37f892d028a 0x209c0b082e705de 0x242407783190222)))) (q (q (q (w 0x201c1a1888b0a9a 0x32d218cc553069a 0x154c1228319160a 0xd0e5c9831983ba) (w 0xc644c781dd1969 0x37dc516454d8432 0xc640eb88e50a9a 0xd0e17583198686)) (q (w 0x9ac6a4824b1f31 0x89418c854d85a2 0xc45c943438686 0xc64112834304e2) (w 0xd0e08885648633 0xb842a9c1fb1b35 0xaa22b9cf990632 0x8946cd827100d2))) (q (q (w 0xb842b982fd038a 0x24c41b442fd8632 0x8642a683208ae7 0xc6417082df05fa) (w 0x5844a0421985ca 0x73c13983411116 0xca44728abf1a6a 0xc440380ef104e)) (q (w 0xc9c10c81d70216 0x86618c80b70686 0x222c413816b13a1 0x9cc69780730f86) (w 0x9c4135805300d2 0xca410c82b105c6 0x86618c80b711ca 0xc9417ec2e31445)))))))) (q (q (q (q (q (w 0x89418c82190642 0x144c4ec88808433 0x35c24e431990d2 0x14f464d88470eaa) (w 0xf6404684bd003e 0x35e2258035005e 0x35e06b844b197d 0xd0644781611015)) (q (w 0xd0e46280fd10e9 0x96a289cf8d1105 0x280c0a4454d84fe 0x11722bdc97501e6) (w 0x18bc0044581877a 0x174622f84cc8b0f 0x381a1f0c3e11d75 0x3e8428645f18a0a))) (q (q (w 0x18d61158d368c37 0x272a31fc0630829 0x5ac142465980ae 0x196e17f8c58850b) (w 0x19de139827f1db1 0x19ee145893f17b9 0x9aa1fac16b07e9 0x15e615885790646)) (q (w 0x144a02ac40900a9 0x20c3ee881d02ce 0xdac4fb8ee28107 0x1a1e13f8ad28a27) (w 0x57234bc2250af1 0x161c46746a58186 0x242413f88908d53 0x1ae66c2881c8d57)))) (q (q (q (w 0x1b067768a5d0c7d 0x21fc453827f0a25 0x144e45988b91152 0x1b166a68dd511a5) (w 0x1b6e08b810b14fd 0x339456a83e50a91 0x11e02383c08dd3 0x1ffa010c4e30041)) (q (w 0x234446c88a9156e 0x1bbe53f886b1176 0x21fc40a8d2b036d 0x3f40da81448e07) (w 0x26440a188268e3b 0x104a390c7090d7e 0xeb400c472d8862 0x7d454b81ce875b))) (q (q (w 0x37240448ad68e5f 0x48609081ce8113 0x1cce21083f9083d 0xc4c49c85f91dc5) (w 0x1adc5008a57143a 0x17e6271893501fa 0x2fba2b4c5690b19 0x2bb46fa87fb069a)) (q (w 0xfc43f82ef060a 0x229c2348d7c8b1b 0xca460c84dd09c6 0xbe457687fb17de) (w 0x1cee01f887f095e 0xbb42c6856b1a05 0x3cdc6f480c31b1e 0x22dc0ac873b0fb2))))) (q (q (q (q (w 0x199415a88a91172 0x261c4dd458d8cbe 0x8cc295473b9556 0x45c1a984231192) (w 0x3bc56b81110db6 0xcc2cc4233921e 0xe40188ad486a7 0xd4e15a8353064e)) (q (w 0x1d1670f8ad7064d 0x1c6423284871cf1 0x1d14555862d119e 0x197c15a80c911ae) (w 0x8cc7e4879a890f 0x2fbc3a283291556 0x324243835302b2 0x19942c6865f056a))) (q (q (w 0x194c51740c9807e 0x8ce15a860b1bd6 0x73c185834f1a71 0x2d6c2b58bef05a2) (w 0xfc17081f5115a 0x1c2429f83ea86a7 0x94452683671bd6 0x2fbc10f83290ca6)) (q (w 0xbbc01f887f056a 0xd4c16a81cf0c22 0x3efc50c801104fe 0x22b415a82e103ea) (w 0xfc43f80c91166 0x15ac3008fe886a7 0x2fbc3298d8f0c52 0x28ba0e4c2b50392)))) (q (q (w 0xad40e48e3905b2 0x1d9409441c983b6 0x642094c8b30a9a 0x229c40c84e702c2) (w 0xc9c1f5c1170222 0xd2c45c81290412 0x22c44598e391e7e 0xfac3fd41298652)) (q (w 0xd3c1a683271172 0x2fbc1948129043e 0x2d6c29f85431162 0xfc43f88b3056a) (w 0x77400881db03a2 0x94c0c90392 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(2,36271648864107700828045351),(3,1805979736741134342),(4,1982578),(5,1188999232510689289),(8,1425454),(11,133605495619790),(12,297137347494716231541116469282),(13,12987016787981905813536),(16,37782879903088132489469969),(17,10738720922),(18,65289373785569761890058384),(31,193),(35,53199119393185895722131598),(37,16108011617),(38,1089997568292274326),(42,747788326878469900157426458666),(46,240186966941167111731060932625),(50,711654512695713825),(54,8929264588548772438173),(55,623989486508630527713980334112),(61,37887237359087562859652910133361606792),(64,50180425894265383641185104880162127906),(65,1008911880251703329),(67,15436300385),(68,932341340938920081),(73,1008911879848984609),(75,2535548817783202240660741470543901),(76,8043483056850581823504),(80,71946493676246668789299004826024402958),(81,6368958896100940945220405467365416),(82,8486213921819201118241),(83,571981194188769816107741872154),(84,15771983918),(86,96768432914478),(90,65289816399338940839149704),(96,10588940040805330313248),(100,133606837542990),(101,1072082975572320985181528924174),(103,102815008792729),(106,130871754289266088239955982),(107,8412728721337906045073),(111,16108011744),(112,58034379909235001332031552),(113,120407261962385),(116,279805884750195533073965260814),(118,1013430876397371545),(120,8892371071810292359313),(125,623994324093756131316914692244),(127,109416162059945487457017935),(128,702640713217089569),(131,36558171682014199202284711022618157201),(138,990912328102273183),(144,1026919682899566764),(146,267427390608980068933149515790),(147,57124143269711187126960142),(148,8966158064599013056590),(150,7084198277837396107289),(151,38884462676264130927638662805811617806),(159,129204428857489),(160,111612242813070),(165,1067478468093370536),(167,1058448728514699406),(172,15436030049),(174,864778000343957537),(185,7018337715373039016012984512905307),(188,864776900026572833),(193,11843318655411645177888),(196,76171182140358783877128334),(198,15503589422),(199,86446239720617418101612566),(200,309519165923766780676683456544),(201,129360597014754399646646298),(203,1135039063264977071),(205,1008911880251736097),(206,34155733468823776454246414),(207,1058466323519627465),(209,1026941125121343645),(210,100949475383920686996774982),(212,16913400032),(218,5821333838919515698717910129434638),(219,38883813485617791311710777597212483598),(222,155186539809360769894013406616960666820642),(223,10551893412126692392977),(224,14905419600110310195234),(233,11585361481450796834863),(234,1324114368224616454),(236,100953829121806994521063503),(239,65287528696793287098974222),(241,68626507051319342068935786182552019023),(247,12765709902292852555850),(251,45338112846334656269336590),(259,1982694),(262,2170465435547780508135207559380998),(263,123705729720470),(265,8855446047466539458593),(266,262473513392659557448776220706),(267,1342130966965354539),(268,131953946124400),(270,1058442131310518414),(278,15436283928),(279,1585388571379499040),(281,133605830910137),(284,212523165492200682788326650029407069528578917757329434),(285,120960977158287),(288,76171182131336742020923534),(292,8043645193034236928064),(297,126456722890816),(298,29319845682389374684241934),(300,127008761233583),(305,1139544311689863343),(308,911220587444230069240163860512),(315,87421510402193),(317,7600743148397011410975),(322,10551830369978246414353),(324,96218677207089),(326,463043377573595008880301309966),(329,1035930180554768499),(332,1292583126337929242),(334,8043618171433854951451),(335,1008893186003181601),(336,76472970792327787375550618),(338,264946977058585738679398121486),(339,127001176842289),(343,1378164161628233746),(347,8855139796093801996316),(350,102814739316764),(351,1032515439619671655611281924127),(353,19647258394225192691089440),(354,114859759342597481028821024),(357,12685058214),(358,126456387944602),(359,1103507265045233832),(366,827030392408090240864179445774),(372,710651029405472784137509625887),(381,38884462527692584542482336373040078880),(382,806240551976525975),(384,986402681496395916),(385,986391685037809818),(387,1013429227063132302),(388,1414190210337841178),(395,11585037195888675905562),(396,792347518684199853932508037176),(401,8892357563210970554536),(409,4929219814729685815597292544376982),(410,8855491084563197567006),(411,309517351981630540618521722909),(416,864776898415435807),(417,8855419042361449373723),(418,8634058098081557733406),(425,8966045464162834112590),(426,1035951072483721249),(430,16241590296),(433,24181431311140196295327761),(439,8265069192108837552161),(440,1085463728604979342),(441,1139531116342124698),(442,11745411121),(443,8486367051903113371681),(444,896306371543924372040243961903),(445,1008889889078911009),(450,27506087995559712257204238),(451,1094504467595583690),(452,1292566082363932698),(453,14794739153262386675778),(461,1468229558448218118),(463,127005942472857),(468,34155991687204313848209440),(470,297137347494756763937762803746),(479,8855419053355559501905),(480,53198934889711963091353740),(481,8117288054694580748433),(482,856725237389638869256136818714),(483,794830954032359615985265115162),(484,1026919682966675601),(488,20771479611373918284407259527203119136),(489,138554237534383),(490,13577312604387119996945),(491,1032515441575152628214060523546),(496,1058471271926030543),(502,10551893420373029634070),(503,126458467917914),(504,1089998118584795305),(505,10552217703737335218207),(506,34155069282443883503075345),(509,34458075608697675058839570),(510,129207784546474),(515,9298023790048297885727),(516,1080969473349263407),(519,12322906976431257542726),(523,133056343572544),(538,1058466323049865370),(540,68009641239055374371422353),(546,995415928669298886),(547,37783396411922745173434400),(548,1085491219147604166),(552,1085492868750647441),(554,11585037196439035723823),(560,10671570990),(563,127008761061545),(566,12987070831177367224352),(567,12322785372643577421855),(568,123314123386405014953541657),(571,10671595665),(573,264946674421302480245042307086),(576,1103511116020621519),(578,19647110820264355939172366),(582,309512515282083774287235506190),(584,37783396411922195417620512),(587,15502549038),(591,990912325283471514),(595,279798327561762288056119066655),(597,1860004240370647054),(606,1026944424662892697),(607,127001176711185),(615,1094495120471482569),(616,133055739748507),(618,990912328639266973),(633,2515266406971510306941989988876316),(643,1139536065151606984),(646,12987016787981637378080),(648,11806956600814805155872),(649,343044507239979073989135101605219794280480),(650,100953866267494516076961806),(651,160950038533970314825782403086),(652,86745961873338721238253594),(653,12987016787981636993041),(654,12986944727088460570656),(655,113812742430862),(657,11812519982),(658,118761350357193),(659,39881586467469552325583787078661169178),(663,11806208973589243486237),(666,14508844018487257410486286),(667,120410416078998),(668,131956832206960),(672,194621209362531),(674,15705358563),(675,16242229475),(676,16242262243),(677,138553901154425),(678,11142342363015744405542),(679,9335133469124001595504),(681,101716571005094),(687,16174669993),(690,102816284008602),(691,1884389),(692,1080992017096958119),(697,19647258430245742634549270),(699,94906506713487256108621874),(700,72846193189350567685996710),(701,37781108803954885181751310),(702,109412398870107956041179215),(703,1035926881885814905),(704,8855446081008154804368),(705,13282196222757367775272),(707,1982567),(708,10588940058398791647246),(709,15436218384),(711,131957033337000),(715,1035913680564756539),(716,127007485943950),(719,127007485976718),(724,15705358442),(730,132505043951761),(731,16913318012),(732,7600923336367873310753),(733,277331515939561726010775109666),(734,307042076882487431396084695084),(735,13429788193594314162220),(736,8966144564246968131734),(741,708167595791243854139286085654),(742,123615100178952994213257222),(743,1094503917570736158),(744,1558361475654434842),(745,15436824666),(746,1135039063399415980),(747,132506923163803),(748,1135039063399170220),(750,129208053096635),(751,8412701688745696755869),(755,132505849684113),(758,16174252152),(760,1139531115805499549),(762,4612203982417885093917),(764,2535585955985303143781221217329166),(766,76171182131347190535807180),(770,9334980348379897929792),(777,9298248970029465772060),(780,15772434591),(781,871566008315838952282819870752),(782,72845455256526777952116878),(783,120960977600719),(784,1040456872140988566),(787,14508844018487257410486289),(792,213863065600102),(794,129205234262175),(797,34154552733070276633559054),(799,12322780866295170981919),(800,1020099166546597742856454406176),(801,1080990919330308294),(807,13577312604388730609711),(808,1067476819429982364),(810,8855364983771751915550),(812,14508844000472858901004305),(813,102816485154966),(822,1751936541212688390),(823,37783101309053563100954672),(824,1769950939722170374),(825,297135835857880420980431011864),(826,16308986015),(827,747675611052908593),(828,1823994135250616326),(829,279798327561780294207553093649),(830,15089887040847405711394),(831,1661864000654606384),(832,3514655),(833,3547451),(834,37782916774058281973399612),(835,111225787599529898595065903),(837,3318029),(838,3350797),(839,8412728727938398822607),(840,3481873),(841,3514641),(842,3547409),(843,8892357567059395469478),(844,3318037),(845,279803768576604364068803043350),(846,1765424249612419078),(848,3318039),(850,864778000343949345),(851,3514649),(852,133056343834720),(853,9298239982621621100591),(854,3318043),(855,3416349),(856,3514653),(857,11142090152090762821673),(858,3023135),(860,9298167939323516395550),(862,4427475311459307946008),(863,3547423),(864,23879015370789649801011222),(865,14647165183078376472610),(866,1080987069696835665),(867,14499591248083033849922),(868,219910379552870),(869,123708346933398),(870,3186983),(873,3350823),(874,3186987),(875,129207382007967),(877,1135030263950303325),(878,222109402808422),(879,1013429227398725752),(881,3481903),(883,3547439),(884,1089998117309563022),(887,5111746643766496111482519551737903),(888,94904624852840169098043423),(889,133606435152029),(892,1711498158918041660),(893,3350845),(894,123709756711114),(897,38884097528503874937803025255802200096),(900,3547457),(901,3187043),(902,12765583798204147130397),(903,224308426063974),(904,1085496717980950733),(905,3187015),(906,14942313105852063088706),(907,15052993570294320398402),(909,63169953139549035506647062),(910,2312459644815663473041492838440974),(911,8412728729038447321295),(912,8782877617354998479835965832773654),(913,3023183),(915,3481935),(916,3514703),(918,12322933991431280402446),(919,8412557572458243481754),(920,3318105),(921,113813212414094),(922,27808651491859996669722653),(923,133605360918678),(924,9003002016999626956948),(925,1085492868750631110),(927,3514715),(929,120960977551517),(930,114363102355634),(933,309519165923708233881460408337),(935,1090003066722992335),(936,2842959),(939,702645114417717281),(941,14508844018487257410519054),(945,2974017),(947,36574175444396339576037408),(951,15503589551),(952,11585118278274758623261),(955,15503851727),(956,810742502202245148),(957,601709891971126391396179230920),(959,3383667),(961,1026942225639629000),(964,1026942225773822109),(965,34156139261156903793066016),(966,96217938993297),(970,133605831188693),(972,139104530219189),(973,133605831123122),(982,12765561280206010277917),(990,133051376934940),(999,114852565058373786924490781),(1007,37782326473739374294351901),(1032,1058466322915647630),(1039,126454307168284),(1047,127008090169494),(1052,76171182140359338062487722),(1059,1026942225236975816),(1062,1657452763560935472),(1064,73451099037217024275710150),(1065,73450766964291902237212876),(1066,1103513866007642316),(1067,96218006151325),(1068,15975290227836303171606),(1072,118761350373577),(1147,9664618512),(1160,133605361385670),(1161,8264925050529462878257),(1164,12322934001327489499206),(1168,16108011632),(1169,125359158403281),(1171,113813011112078),(1173,1058466873409683663),(1174,3383583),(1175,2629919),(1176,1445673074652561430),(1177,14497235097),(1178,10551947470165694996494),(1181,1080987066072694873),(1182,76170480961397262013268129),(1183,1292568831210160160),(1184,19647258394216945615585302),(1185,10551947470165694996502),(1186,708167595791306944670606041110),(1188,129207784571087),(1189,15436873824),(1190,932357836364963985),(1191,1292568830941724704),(1192,3383599),(1193,8264979067335235330075),(1194,15436316700),(1196,1094503917638443206),(1197,125358889861273),(1201,1026937277300465809),(1202,126458870571104),(1203,11584825526706189361181),(1204,15436333086),(1205,3383611),(1206,1310879),(1208,8855148803293056737310),(1210,11585118260681968443421),(1211,1094501165839007894),(1212,111526358554691710335696904),(1213,14020088512500382269497),(1214,133605428519114),(1215,1040456872140914830),(1216,1026940026213752974),(1217,139104530219221),(1218,927820696128970767),(1219,114363102486726),(1220,1058448728581857422),(1221,133603213639830),(1222,3023151),(1223,133603280773290),(1224,11806425149669892284448),(1225,8855419025868775497821),(1226,2482463),(1229,455589439917763151975300726815),(1230,15436611648),(1231,86441775180659589822799886),(1232,1080956830509564006),(1233,127006882021545),(1234,11142315338119512449038),(1235,1008911880251637793),(1237,1013406134097330321),(1239,10671571086),(1240,133605831123094),(1241,11806479192865622130736),(1242,15436562490),(1243,309519164374091654748703113254),(1244,14027399318),(1245,8892357580805170086086),(1250,1445688469694529562),(1251,95662813470735),(1252,8634085138376321482785),(1253,14508844000472858901004302),(1254,127558852821167),(1255,123705259687960),(1256,19647258394216945615552526),(1257,123707943944256),(1261,87971601793177),(1262,87971601784974),(1263,34156139261164601313984526),(1264,932341340871843994),(1265,123705729695897),(1267,3514721),(1271,24181431311148993462222862),(1274,1292586425543950368),(1277,3383643),(1278,279806791223248854758038175773),(1279,11745468561),(1280,3416379),(1281,2580767),(1282,86322065391674),(1283,87421711761561),(1285,1080959577744744497),(1286,127007553347786),(1287,123705662341150),(1288,138553565610048),(1289,1026944424327389391),(1290,94909679945346522674585626),(1292,127005539819670),(1293,1139536064883155144),(1294,3416445),(1295,14315123807345938333762),(1296,1135006073687965820),(1298,842274847023554733),(1300,133606032556210),(1301,16309330098),(1303,12617998514),(1305,102816283885727),(1307,1094498966815809690),(1309,1058448728581857449),(1310,96217939001494),(1311,102816082550934),(1312,24181431311148993462222865),(1313,8892389092256384262289),(1316,16241918016),(1317,12685058198),(1318,1094504467595583658),(1319,19647258394225192422604814),(1321,3383631),(1322,34155733468823776722681870),(1323,3416411),(1324,1094503917571162290),(1326,2744607),(1327,13960339654),(1328,120960977617103),(1329,127558852591791),(1330,127005338452110),(1331,1134992872366907451),(1334,2398346971400487747601),(1335,19647110820264355939139598),(1336,2398328957001978265617),(1337,299613830707999702000601530415),(1339,8486340030308973068315),(1340,72543814295617704243101838),(1341,3481969),(1342,24181431311140196295327758),(1343,1135030266030686301),(1344,129206173802669),(1346,9298253516514476359849),(1347,3383659),(1348,94905289007684416478355482),(1350,19647110820272602746191886),(1351,1013423729169260689),(1352,792727553399988360),(1353,37783211921949166198521888),(1355,102816753819802),(1357,87971601793169),(1359,11142315338119445266446),(1360,19647258394225192691040270),(1361,1080943079768596527),(1364,837765196256469035),(1365,1085492868750647503),(1367,15772434587),(1368,1099011915513651410),(1369,16107069552),(1370,15772434575),(1372,9335079442422691348680),(1373,3481963),(1374,32644945066126123295170586),(1375,103915594293390),(1377,96218408771726),(1379,3416427),(1380,14020088508102268911676),(1381,309517351501898090115840081937),(1382,118761148981398),(1383,123708951306390),(1384,133605361270938),(1385,13577366650333239574576),(1386,127007486197902),(1387,13960339611),(1388,1026944424931451080),(1389,23879015370781403396653070),(1390,133603213639846),(1391,7084252354570109820987),(1393,1026942225169875094),(1394,1026942225169916054),(1396,132505044336841),(1397,14094508182),(1398,4612122915974116999197),(1399,8855301946026721869968),(1400,3579078221848289452046),(1401,125359426838732),(1402,11141300275),(1403,105565532823704),(1404,133605830336563),(1406,71635164107590728847581198),(1407,126456253759655),(1408,126455783997590),(1409,133603213492374),(1410,133603213525146),(1412,123705729695889),(1414,29319845682389375690997777),(1415,309519165923789295375412863002),(1416,133605361385622),(1417,1139539913039519898),(1418,38883691835734473333646765805460217882),(1419,1094498968963555482),(1421,8855202846491604951089),(1422,1292586425544015904),(1424,13960339657),(1425,133605831098555),(1428,127007620407462),(1430,14765744338),(1431,11806479192865420607517),(1433,13356005721448725102666),(1435,279803768576604378913216659487),(1436,1013411081966813337),(1437,32342381650910976496189482),(1438,8265123235304366096417),(1440,29319698112917294823981070),(1441,123617277192009961460531234),(1442,10551803340134145040406),(1443,9298140900131283918875),(1444,127007687565462),(1445,104576695564622343550132250),(1450,1139539913509396685),(1451,29319845682366284873023505),(1453,134156727894203),(1454,132506654728337),(1455,1035946675645563080),(1456,29319698112943136233275424),(1457,29319698112917294823981078),(1458,13577312604388730871887),(1459,14497136793),(1460,1058466323519676623),(1461,133606434889882),(1462,132506655146153),(1463,12987052816778052313120),(1464,16242032718),(1465,126455716888743),(1467,99517748945046),(1468,13577348635934797013040),(1469,129206576603278),(1471,113810125045910),(1473,1302561),(1474,15100797073),(1475,8486484144393913065499),(1476,1080990919329964200),(1477,132506654990481),(1479,16309256411),(1480,10067058771),(1481,103366643802266),(1482,86441553765684210439553055),(1483,111225344855148633803726895),(1484,14094090329),(1487,1135040711928479954),(1488,76171292811814382176207058),(1490,1711489362825216060),(1491,1058460275534569670),(1493,97318121816214),(1494,9298212957725321977899),(1496,129207382007995),(1497,1094507216374653129),(1498,91277847339953085911261201),(1499,63474139989883294159470606),(1503,1508759207657734176),(1504,29319845686895725909377038),(1508,120410617757883),(1509,114363102445713),(1511,133606502392039),(1512,15839617250),(1513,37782916796570231252451357),(1514,1094503917571096746),(1515,127008090243279),(1516,1418702609883824188),(1519,100953275647418391828496463),(1520,129204361674911),(1522,544757696257672149703024877708),(1524,34155069322960886986653713),(1525,127007553347789),(1527,16308994235),(1528,133053390569622),(1529,13023964301730452537376),(1530,4612208486017445355549),(1532,309519165923712737481087778833),(1533,309519165923766794971811274812),(1535,940939013525403965817992208413),(1536,1085496717980852429),(1537,76171292834334579537576138),(1540,14765744341),(1541,123705729687694),(1543,13577744959299411337320),(1544,34155991687204313848217632),(1545,12765709898993713274909),(1546,37783396411922745173442592),(1548,4464548965583463874585),(1552,37783211944482009621430304),(1553,127004935659670),(1559,5801308950768048777592174132060182),(1560,11806353092076122865689),(1561,11806479192865622130720),(1563,138554908508349),(1565,1089990971088339142),(1566,132506655146185),(1568,29319845686869884500394006),(1570,129205234262173),(1571,2312459644815663563120083462258719),(1572,777500098112323837167787278395),(1575,11806479192865622065184),(1578,7969754636150751019153),(1581,1026924631440031901),(1582,1094503914685292717),(1583,8412701700842472407194),(1584,133603280773274),(1586,8966153550553823953064),(1588,15033327712),(1589,127558852821199),(1590,113813011087505),(1591,127007553347782),(1593,123615100291544634567647238),(1594,8412701696994047139994),(1595,12987016787981636984849),(1596,11806479192865420779552),(1599,133055538471123),(1600,131956831314032),(1602,123616834470152191827386402),(1604,34458075464564892649193490),(1606,114363101986891),(1607,13892837530),(1609,11806479223652350337056),(1610,117269494144196338226946082),(1611,37781330205425513064038426),(1612,122407096840658888262115334),(1613,1026944424931295389),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,102816485294234),(1618,1085463728873414798),(1619,309514329630133965006056054801),(1620,1094503917571219669),(1621,113813011087535),(1629,139098825031710),(1631,114363102478481),(1632,9335079442422691332250),(1633,8412701705241055846598),(1634,37783211921949165929889821),(1635,19647258443765338347929626),(1636,19647221500734295821754394),(1638,8412701699742960402574),(1639,126457931743382),(1640,133605831172274),(1642,127005942472854),(1645,11806208973588706598929),(1646,67707557569739948162424879),(1649,1040450824424702118),(1654,129206173646957),(1655,11031603344631304355874),(1656,72543814313632103021019278),(1658,15369625702),(1659,114363102503054),(1660,1630414672719790122),(1661,127558852665510),(1666,138553901154419),(1670,10066747431),(1673,127008090218646),(1674,927828394320977935),(1675,13577312602188029493265),(1676,8892398125847945208020),(1677,134156727894235),(1679,7600896314770914394139),(1680,8855274911783164182555),(1681,12987070831177165439005),(1682,1085496717980573866),(1685,7600923336362504347663),(1689,1562793056464879630),(1694,864790096045736000),(1695,1135040711928258738),(1696,1094503917571063974),(1697,1094503917638443174),(1700,101716571013289),(1701,842269349196808334),(1703,1135026963334570077),(1705,981868288160776281),(1709,12322906976431257542670),(1718,102816149790865),(1719,1026944424327389329),(1720,129207382007965),(1721,12416573609),(1725,12765628834750780792858),(1726,990912328639144093),(1728,131957033476281),(1729,13355929156955920621615),(1730,9298140884736309698590),(1731,1094503917571219657),(1733,132501755133982),(1734,1135040711928201366),(1735,1135040711928217778),(1736,5829855740962542395422),(1737,1080981022584717456),(1738,9298212923638247186507),(1740,11745353882),(1741,11812593830),(1745,1058472916629209118),(1746,129203220455454),(1747,12550660238),(1748,9298167934925336166493),(1749,1026944424931451097),(1751,68917073743777711762178193),(1752,133605361385495),(1754,8670996655768945770638),(1755,1013430326238879898),(1756,9298086833846011830353),(1760,132504036835392),(1764,11812593819),(1765,1080990919329906854),(1770,8265069165717538734161),(1771,86871552278552),(1773,98967590600824),(1776,12765628834200420999194),(1777,13355924648408021327914),(1780,12349489305),(1781,1135040711928275129),(1784,1026944424931434653),(1786,124806650757288),(1787,1026923531391565992),(1789,981870489063325789),(1790,8412728727938801459403),(1791,111613048217770),(1792,123615100178952994481725446),(1793,123615100178952994213257234),(1796,129207314825403),(1800,111225787599529898527817745),(1802,102816284008621),(1806,127005942497455),(1807,13960339627),(1808,8523422685585539956886),(1811,10604142622),(1812,16241639454),(1813,1040418382992457758),(1814,8375664084311025746090),(1815,16309248171),(1820,927840490828922958),(1821,981870484633411611),(1822,86446239585456102966550542),(1824,8265123242997524987979),(1825,264946977058585753522872246294),(1829,711654509138894875),(1832,225322920576877649162462814222),(1834,10738720783),(1837,1094500068474699926),(1838,139103993290895),(1839,133605361328329),(1840,11806425149670160719904),(1841,1621361843598065703),(1842,8265069139324829949967),(1843,23878056036510077672480790),(1852,134156727763131),(1856,6936696433977169379421),(1857,10551749296938616569873),(1860,122408351372412926619615298),(1861,11806461196059701379097),(1863,123315045737123898500644930),(1865,222109000056931),(1867,91284746525813397331984424),(1869,96768768655375),(1871,131956899332271),(1874,113811266068650),(1877,1837524727892598790),(1881,117570471193471488694116358),(1889,129206173704365),(1891,11142306355109513519118),(1892,309514329630174494103362068497),(1893,1135026960918650973),(1895,1026923530787553437),(1896,127558852329543),(1898,14206428078128464511811598),(1900,96768164479022),(1901,19647258389718843613388814),(1903,113811198918825),(1904,8117414163180929892500),(1907,871585958027251676400140951584),(1909,127558851551271),(1910,10551893420373096783894),(1911,96218610016398),(1912,136128068075627420567365118791552516448262),(1913,15369650290),(1914,23878683284360327426474001),(1915,7600923328665922953231),(1916,9298140877039728304144),(1923,32342344752912628957028366),(1924,8043708243427744768027),(1928,1059696320886729280101571313679),(1931,1914091971288039472),(1933,76472675437228434505547921),(1934,6493974569610130817105),(1936,8707655931444491026493),(1939,584374197137547170308611612812),(1940,66498779112442267255906444),(1941,66196547657538609962229900),(1942,55617266144289887205113992),(1944,1053944579064004651),(1947,16308936857),(1949,7674566196924947480712),(1953,539769061058762446553242501160),(1954,594245071879327059109264850984),(1956,126455515504777),(1957,9298212975316300472413),(1958,972870438983245974),(1959,122407096840672632358789126),(1964,1026919682966642856),(1966,10551803340134145040398),(1969,1053944575439527979),(1974,8855491099955487432747),(1978,7600896314764337471503),(1980,128658296430698),(1989,8855301930079440609313),(1991,711652310518341665),(1997,927825092632322126),(2000,837753100084912186),(2003,1134990677303369817),(2004,1134992876058189917),(2015,15436726350),(2017,601708681643106455508897849408),(2037,8855477611151335162007),(2040,1040456322586566806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39841b582890021 0x5840a1892d0dfe 0x42c08887fb1032 0x21fc15a832701de) (w 0x16e20e4c0b7007e 0x56c0198a9102aa 0x9ee13d88188513 0x2dcc13f82890585)) (q (w 0xc6c11280111e92 0x22cc19481c90412 0xb9c0e8803f10fe 0x32409482b506a6) (w 0x229a094c2b5145e 0x20640a18e2f1932 0x31405b88351126 0x157449681d50da2))) (q (q (w 0x151437f8aa1001e 0x8cc730827f0586 0x154c11582890022 0x38e40f081fb0402) (w 0x724104831b048a 0x2b74517832905a2 0x22cc43f81291606 0x3e06482b5007e)) (q (w 0x4a61198ad50a89 0xec09441c995ba 0x4a656e822b0066 0x198444184e51881) (w 0x50c35b83d71122 0x78640a88810fee 0x178c2d685a70391 0x1c843be803904fe)))) (q (q (q (w 0xca4085811703c2 0x44405b80ef17de 0xc9c01882710022 0x72656e82ef056a) (w 0x7241b48931104d 0x44408b86a503c2 0x4a419380ef0216 0x2fbc1948add05de)) (q (w 0x2dc15a87450846 0x39844c9852a8253 0x3724225801119ba 0x108c1b582731636) (w 0x1d1c37f8031006e 0x8066f4815c8393 0x198440e84e50a55 0x1c1c1eb89e7105a))) (q (q (w 0x372400842338e02 0xdac73082730513 0x209c15e881b0466 0x8040e4892d0286) (w 0x108c5f78329056a 0x45c088810b01de 0x66c22587b08393 0x20543fb81e102be)) (q (w 0x42c08881170392 0x108c5f7832901de 0xb8405b82b50e8a 0x126459141c98252) (w 0x73a0f0c4210a8a 0x15ac3058a370ab6 0xec21081e103b6 0x2c145b582450066))))) (q (q (q (q (w 0x2fbc15a81290392 0x1cbc6fa8a288253 0x7d415a8b05048a 0x194c6f541c985a2) (w 0x2bfa0f0c2b50c16 0x7842b58df51c2a 0x72401c80310842 0xbb417381f505a2)) (q (w 0x4a615a8bef0252 0x206c3f783d71059 0x1bfc380892d028a 0xfc094800e83c3) (w 0x724630400f8192 0x32615a82e705da 0x4a61c784631981 0x52a0e4cc091add))) (q (q (w 0x3fc42a2414b8ab2 0x1ec2100ccd108d2 0x1943fb881502be 0xaf625986de8467) (w 0x10e2078c2a301e1 0x139c19b42e18342 0x35e0d380d68637 0x4a2023c1c3008d)) (q (w 0x4f46174129872a 0xd4e0b68b56866f 0x145a10ac1b30429 0xc7417e439582c2) (w 0xc0e088830285fb 0x3a2083c199020d 0xccc5a440e98862 0x3a602d80e8863b)))) (q (q (q (w 0x218ec3a30639 0x24fc0a2400181fa 0x1432199c05704fa 0x9f431343eb894a) (w 0x121e4f3850c8873 0x145e1a7834b1be9 0x51a2a9c1170ac9 0x9cc74d45658b12)) (q (w 0x163607b87fe8b13 0x189e7ae80f30711 0x3a02314cd330995 0x194e26684c701de) (w 0x1f0a1dcc3b90ad1 0x16bc5e9456980b6 0x1b7e01880468d4b 0x220c43f8249036d))) (q (q (w 0xf1c1b541b79102 0xcc4174899e8493 0x926139824885d3 0xf1e0ad813502b9) (w 0x4ea0b9c1731195 0x21ea08cc1190056 0x20b448188cb188e 0xbe443c47199172)) (q (w 0x3f443347218fa6 0x3782397c819114e 0xa740a2474581fa 0x7cc5d5429d9c7a) (w 0x56c08c83c683e7 0x1d566ca88ca878f 0x66a3acca570e89 0x223a3b2c15b026e)))))) (q (q (q (q (q (w 0x1ad45cb429f853e 0x37541b146b5972a 0x207445488d30f72 0x22ec45488d1079e) (w 0x3454204875a86c7 0x1e1642c876a8f03 0x2ec0a28ef10141 0xce435f833700c6)) (q (w 0x138c2368c150ea6 0x219443687d31f42 0x1e1e43488671062 0x2054413828b0f51) (w 0x207452a88268f1f 0x7ec56e47919032 0x20723c9c1d71476 0x138c45c47a39cca))) (q (q (w 0x209c03188b28f57 0x1f1622f8c128f77 0x21ea3f4c4af0fa9 0x203e53387f5067a) (w 0x20a601480310271 0x229a08cc1190269 0xa5c19141358f56 0x66402881368647)) (q (w 0x20fe6b680108f57 0x52e2d1814b0b55 0x220a0d1c3e30345 0x9fc008425384a6) (w 0x220c0bb87b89087 0x21fa0bbc1790ffe 0x25f20bcc88b085a 0x10a4747484f87ce)))) (q (q (q (w 0x20aa42cc5290a5a 0x31442dc7cd05f2 0x217617782e71bd2 0x8e243bc0c51bad) (w 0x261c57442398756 0x5721d5c39d1556 0xd9a1a3c34706a2 0x1e743848a7b16f2)) (q (w 0x3694415479d8f42 0x269c1088eda911b 0x1dc03580110f52 0x14f2450c81500a6) (w 0x12e42e08acf1936 0x1940be87cd10ee 0x9f44508aa102b6 0x1ac00887a90422))) (q (q (w 0xd84410805300ee 0x11fc5098c6e80cb 0x25a2450c3a317ae 0x203c03245cf8b9e) (w 0xfc00788151026 0x141c2e78825081a 0x208456c80171936 0x248c4238bd680cb)) (q (w 0xe8c56a841f0886 0x2c822e7c82112d2 0x1962e780650886 0x13d425b885312d1) (w 0x19400b8ad909ee 0x2b6400b40659042 0x13de0328e288887 0x173e07a8e4b0fe9))))) (q (q (q (q (w 0x141e28788010a0d 0x143e71d85cf10d1 0x173e3fd832f10fd 0x102a457c2111161) (w 0x5ac33d48b5806a 0x22040b587b68cf7 0x2b741018570918f 0x19fc2f148d583b6)) (q (w 0xf5621883d48cff 0x1fda473c27f0bc5 0x23fe17c88e9807e 0x384213dc27b10fd) (w 0x241644587b10812 0x91e1278247131d 0xda429582390a51 0x1abc37f874706d6))) (q (q (w 0x8e619786b7125a 0x1f2a127cad1002d 0x31411948ff91fe 0x18dc3df8b2f1432) (w 0x1ec408d87c70c5a 0x1e5c3b8864b0556 0x1d044fd87090d06 0x3dc1088d7b0022)) (q (w 0x1ec419e84e70636 0x18e4731411b807e 0xecc4bc85e48ee3 0x158400c43b38762) (w 0xcbc4e2852e921b 0x119425a849c8a5f 0x17ec7a78e92922b 0xc546f180610ac6)))) (q (q (q (w 0x2a1c4d2825b08aa 0x186108895112d6 0x1f2c3ee817b0fa9 0x2da40cf839684b7) (w 0x11565ec8314833f 0x223a2b1cad716fd 0x32452445fb8c56 0xbfc69e4917818a)) (q (w 0x168c57e85aa9237 0x1f0c0b588268b47 0x361c1cb45ab9116 0xb5c09b491d9952) (w 0x24960228be4923f 0x282494c0fd0999 0x206a498c27d00ae 0x59c41548c7918e))) (q (q (w 0x24bc4a149378fd6 0x9cc79049399866 0x3cb249fc36d06d2 0x15c2c5494785fe) (w 0x584400458b92d2 0xd02410c8851042 0x24540048e270c56 0x8cc229844f072e)) (q (w 0x20840ae819b0186 0x18ac0044957807e 0xd0601f834112bb 0x211c1a08cbf002d) (w 0x14f4410823315b2 0x12e44ab80c3093a 0xfc0cd815b02ba 0xd041dd80b48683))))))) (q (q (q (q (q (q (w 0x12e429e849d08fe 0x56c4ab80c30d96 0xfc05ac15d0336 0x12470f803c8683) (w 0xf60358ad707b2 0x42024ca9b02ed 0x13646a743bb80e6 0x11a46d443d989ba)) (q (w 0x9fc05648219a9e 0x18bc401484784e6 0x1e9c0ad874a92bf 0x1ff42bb8b0902aa) (w 0xd842ed866b1a36 0xaac50080350072 0x2b1c599853f0c16 0x192430986110796))) (q (q (w 0x202c40685af143a 0x15dc58287f48aef 0x202c50e86490c26 0x20342d7803b0072) (w 0x200c1a085108aef 0x1e9c58487ef0c5a 0x15dc380877507aa 0x19ac406880b0b5e)) (q (w 0x15de01c83610bb6 0x1444309c3410fdd 0x1c043168803135e 0x55430947759016) (w 0x2e543fa415582b6 0x20244d78b6b0fde 0xdac37f862b125a 0x2994008827f02aa)))) (q (q (q (w 0xd401d80391016 0x200a0aac3e70ffa 0x184e405862d14ca 0x202c31681551005) (w 0x15f20aac577100a 0xd0440285110ec6 0x1ff43f7853f0a86 0x200c5688d991d3e)) (q (w 0x202c315862d1012 0x15de0aa880d0bb6 0xcc18a89af1c95 0x1844028bd50412) (w 0x1ff43fc87f112d6 0x2ce447f406195a2 0x39841b3815b05de 0x202440180610dfe))) (q (q (w 0x19ac405862b0c5a 0x9fc0aa83610bb6 0x25ea030c5770022 0x20142d781bd0f3a) (w 0x18b4404880317aa 0x211c30980110c56 0x1fc403080370062 0x554406880b0ff2)) (q (w 0x3bc08b81e080c3 0x18c1a0828d1cc2 0x202433a82b50fde 0x1843fa880b0c56) (w 0xc4309415584fe 0x442bb81e1844a 0x18603087f502aa 0x28ba0aac1c515dd))))) (q (q (q (q (w 0x53a1a5c34b0562 0x15de11285a7006a 0x98c0ac85491d3d 0xd3c32b87790aee) (w 0x8941a581e1064a 0x1ffc2ed880b1002 0x2b4440441e18cc2 0x1e9c33d862b1c76)) (q (w 0x1cc01a80690fde 0x202c0ac8a650062 0x7843fa86610ffe 0x2b443fe41e180c2) (w 0x3a7c29f85491bc6 0x20143ba8159158e 0xcc01b803b0452 0x1ffc2ed880b0412))) (q (q (w 0x7860f080610cc2 0x29345ea86571bfd 0x1f2c03389dc8697 0x56c0cd818102ee) (w 0xd8440587670aef 0x10b40f080110ffe 0x18603086610ffe 0x202c4078bef0f79)) (q (w 0x15da309c32903c3 0x1d9c2bbc7ff06c2 0x202c30986610ffe 0x19840f0461380c2) (w 0xca4309842d0ffe 0x18e424341e180c2 0x10b41b68c110e0e 0xbbc1cf88fe890f)))) (q (q (q (w 0x366c139880b090e 0x1ffc2bb815903ba 0x7843f9880b0cc2 0xbf4532804c890f) (w 0x28bc5f781170062 0x121c40782251726 0x18419481e10fe6 0x1d9a030c8e9081a)) (q (w 0x1ac0088177056e 0x1fec2ed880b00ee 0x1fdc33087ff00c2 0x29940ac41778cc6) (w 0x1d9c3f980371016 0x107408984230336 0x1ffc3fb8177199a 0x202c40086610cc6))) (q (q (w 0x1e2a0bbc0610ff6 0x211c407844b0466 0x108c2ed87f70cd6 0x44c08b81e1807e) (w 0x2004666841d006e 0x20342d780610ff6 0x11a440442b782ee 0xadc01884db0c56)) (q (w 0x133c40442b79016 0x1014315819f072e 0x10d426c85a708fe 0x202c40080310066) (w 0xadc40280610ff6 0x169c2d681e0833f 0x107401b8113022e 0x1fec400819f199a)))))) (q (q (q (q (q (w 0x5dc15b880500c2 0x1fd438e880482ef 0x18ac4048b0517aa 0x15743f7880b0466) (w 0x1d4008803f103e 0xc4019807700d6 0x1843fd880b00a6 0x207a0bbc1770ffa)) (q (w 0x202c0bb84210746 0x253a0bbc0610ff6 0x255c423818f11fe 0x1fdc05b80c30fde) (w 0x25fc4d78777160a 0x25543158809007e 0xe401d803507c6 0x200403087fb02ee))) (q (q (w 0x2fbc40740619016 0xe44be41778652 0x305426e8d4f1042 0x18ac404857702ee) (w 0x203433287ff1016 0x201c33387f70cbe 0x17142d3406180c2 0xca4192880e831f)) (q (w 0x7862f7856e833f 0x372a15bc28b1821 0x2642101c56f0406 0x20e42d241838306) (w 0x101658a887885fb 0x22243c733072d 0x21845af44cf971e 0xffe1ff8ad68aef)))) (q (q (q (w 0x121e1d18cf5090d 0x1e9a2d2cbd708ca 0x131a08dc7b70236 0x199443545ef8e7e) (w 0x14c13385148c27 0x14563918d1684cf 0x235c5f48665120d 0x232404380fd079e)) (q (w 0x2c14568816b10f2 0x1a401888b70f8e 0x24044478077006a 0x1cc485803f1056) (w 0x824554827304da 0x280437f831506d6 0x223c48086b7125a 0x232232bc30d007e))) (q (q (w 0x1cfc22f84690e8a 0x223c45b8193199e 0x198e480803f1056 0x39842c585b5120d) (w 0x9cc01b8ea510be 0x162e01f888f06d6 0x235c2e08cf715e5 0x25ac37f858b010e)) (q (w 0x127402988ed0626 0xaac30745b5816e 0xc2c17345b58b6a 0xc541048aa91dbe) (w 0xae464f86ff12d6 0x1bac05e82af018e 0xaac04f80070d3e 0xfc44788a3108a))))) (q (q (q (q (w 0x3232003c0b7061a 0x117c46b84cd0b82 0x396c46485b5010e 0x25ac39f86ff0b16) (w 0x23b400383130dee 0x2dc00680530be6 0x5140a180b70cc6 0x20ac2a285f30cae)) (q (w 0x235a003c2071202 0x198432f858b8096 0x223c19885b5921e 0xdcc5cf4657807e) (w 0x202c4648469162e 0x198e07780f301fa 0x12e44ff8c551bb5 0x24dc3e380c31e6e))) (q (q (w 0x223c0ad816b053e 0x1a333c82b007e 0x20ac2a286630cae 0x195e3388688800f) (w 0x281a1fdc42907f5 0x12bc02e41098212 0x2f0202ec18105f2 0x136c26b83cb09ba)) (q (w 0x1d1c11784d28cc7 0x51453e892d0796 0x3d72117c66301de 0x1a264ba86639406) (w 0x11c234fc2c91431 0x7740ac45cd8b9a 0x1c8e21e8ba68dd7 0x1c0a3bac24b1c59)))) (q (q (q (w 0x1c0e01f88150682 0x1de601f8111122d 0x9ac70e87750641 0x17ac154477583ba) (w 0x9ac01f85a71d86 0x1a470e8d4903ba 0x99a2f5ca65006a 0x17aa133cd170aea)) (q (w 0x93452645eb8452 0x1dbc0ff8f591a7a 0xfc4428d430566 0xfc52485eb03ba) (w 0x29222f5c03f1092 0x145439647bd807e 0xfc03b88488a2b 0x20a433281b68fe3))) (q (q (w 0x1f540b2824f15a2 0x73c16582d305fe 0x366c01a80310522 0x20542f588850abe) (w 0x21240ee87bd00e6 0x1fce01f87b10fe2 0x38743b782b30645 0x212444287f31003)) (q (w 0x21223f9c03f0f7a 0x2202404c03f0ede 0xe645298d5b1222 0x360468b85150ee6) (w 0x1ec444584310aea 0x31dc3308882903f 0x2b4c448888f0c72 0x1cb452987470ee6)))))))) (q (q (q (q (q (q (q (w 0x207c53183990a2a 0x20542f5888904e6 0x10c442487bd00e6 0x1fc443f87f31116) (w 0x1456404803f0f62 0x2204404c4f909b1 0x2b4c07e89a71122 0x1afc3b98149037e)) (q (w 0x22240ec872b14a6 0x21fc21888150bd6 0x2dc3f9888b097e 0x1dbc1328cd50062) (w 0x145401a8add10c6 0x1fc40ee87bd00e6 0x76601f88490f62 0x1fdc7e18db71101))) (q (q (w 0x22442d7857b13be 0x218c44588890cc2 0x15ee568888084cb 0x220c4d385651f86) (w 0xd40ec8d3d04ca 0xaac15980b70062 0x387466a8add097e 0x1fcc44584310a2a)) (q (w 0x1fc443f8073102a 0x1ef42f5884903ba 0x15ea0ecc03f0f62 0x1cb43928ac71bc6) (w 0xe8c43f42658732 0x298c01b803b04ca 0xaa423381ff0a7e 0x1ef42f588891116)))) (q (q (q (w 0x299412182090f62 0x21240ee81d904de 0x51c40a4265807e 0x14b43a986bf135e) (w 0xfc21784af02fe 0xdc2cc887f1b82 0xbfc3ea888f0f62 0x286405b88851002)) (q (w 0x99414b8d3d0566 0x7641378a650486 0xfc42487bd03ba 0x76602c887e82ff) (w 0x99601f81fb1235 0x298c40a83a303b1 0xfc0f981ff018a 0x7660ee805304de))) (q (q (w 0x31443f80591029 0x34f41598a190b32 0x2994137824303b2 0x7743d8817f00a6) (w 0x5fe3de803f1092 0x21fc1e387851bc5 0x38bc56a824f1102 0x299410480370076)) (q (w 0x2fbc40a806910c6 0xb2c2f58889018a 0xb4c1328a19016e 0x38740ee82030a7e) (w 0xa5469e87bd0566 0xfc424829b051e 0x21240ee8d9b02fe 0x3f40a4417f807e))))) (q (q (q (q (w 0x3840a94149836a 0x6d607b87f681c3 0x284c5798beb0459 0x76625987e10fb2) (w 0xd7442884931741 0x12cc25b87e10c8a 0x90e4e78665045a 0x1442132c4691891)) (q (w 0x1e843ce870906ca 0x3c5a147c6370c92 0xa5632487050c66 0xa3c153879d1366) (w 0x1f4c19887e50b5e 0x124c46a42978fd6 0xd245ad860d1bea 0xad45f78c37069a))) (q (q (w 0xb2e3f5862b0012 0x1e5c22f81e30011 0xcf43e78bfb0c56 0xb2c3e541e389ce) (w 0x1fac259829703c6 0x1f9c33487d503b2 0x1f9433087ed0cca 0xf744be41d98486)) (q (w 0x1fac3f08af312ba 0x8b40ec87db0a62 0x78e5428c6483b3 0x3872121c38f0755) (w 0x31451f42978556 0xd9608880228597 0x10c406a872b17bd 0x14c0a680750fb2)))) (q (q (q (w 0x56c08887d504fe 0x2c243d283651b4e 0x76416587d10222 0x214a0a6c6650fce) (w 0xd96450801709ea 0x27ec3d684e7139d 0x1f2c1458cdb0dfe 0x4143d2845f0fb6)) (q (w 0x26bc5c2849d0226 0x5343e987d5018a 0x5360ec86650fce 0x2f7c0ad80d50e55) (w 0x282c21880c502a6 0xc43d287d90fa2 0x14c033807500e6 0x19943f381d9029a))) (q (q (w 0x161c3f1414d8faa 0x3f42328a148757 0x99429e87db1ade 0x2b2432484dd0c22) (w 0xd7433287e70b5e 0x1fb419887e102b6 0x1f340b587a50cc2 0x1f543e9814d03b2)) (q (w 0x192457c831284cb 0x2f443ed85ad01fa 0x9943f285430de6 0x1f4c33087ed0662) (w 0x1f343f5862d0fc6 0xd740a6815d0faa 0x9fc147836684cb 0x3a7c5e887d10b5a)))))) (q (q (q (q (q (w 0x1f8c3ea87e70a86 0x14f21b3c7eb0c5a 0x192426e8633181e 0xd9c3f285af1592) (w 0x1bd44b58a7b0dfe 0xcc433287e704ca 0x1fac3e986610fda 0xd740ec815b0faa)) (q (w 0x16bc153879c84cb 0x1e8438483670fca 0x1f9c31687e304ca 0xcc43f5835d0cca) (w 0x1f543e986610fda 0x16bc2a187e484cb 0x9cc0ff85e11712 0x7743828d9b14f6))) (q (q (w 0x1f9c3ea83310a22 0x19944e781ff8aea 0xa9e3e9835d04ca 0x15f41e5897d0fb5) (w 0x2a1c3f287d91666 0x1bfc6a18cfb0a7e 0xcc428881dd139a 0x1f5415386610fda)) (q (w 0x1f9c1ae82650fa6 0xe8422142a78cca 0x7fc0ee8a6319f6 0xd7413286650fc2) (w 0xd920ffc2a70fa6 0xa9c0ff87ed0a16 0x7fe0ec835d0fc2 0x2e547768db10fb5)))) (q (q (q (w 0x11a44a187da854f 0x1f646898bd7016e 0x313c37f892d054e 0x1f4413f86610fda) (w 0x5343e687d503fe 0x1f9c1ae82650fa6 0x7fe11681d90cca 0x28745648e090fc9)) (q (w 0x2dc0ae81430d6e 0x7642348b1109f6 0x5343e686650fce 0x3a116c4dd03fe) (w 0x8b4132c017081a 0x8b61ae87ed03fe 0x9960ff84fb04c9 0x1b0400882b50aa5))) (q (q (w 0xe7405b83cb0fb2 0x2c4456c8ad10732 0x57407a87db1222 0x5343e687e10f96) (w 0x9940ec80ef03fe 0x1f2a07ac22d06ba 0x1f5407a833d04ca 0x1b41d5422d8fda)) (q (w 0x3d419e87cb045a 0x19843ea87e10fda 0x9cc13f883e81eb 0x4407f8e9e845b) (w 0x1dcc03187e3150e 0x8b456989df0c5a 0x1f640e487db079e 0x1f343ea87e10896))))) (q (q (q (q (w 0x1fac07a81ff029a 0x1fb433287e70b5e 0x8b43c540ff8cc2 0x56c0d087cb067a) (w 0x1f542d780ff0a7a 0x1fb433287e703fe 0x3fe0ec80f50cc2 0x9cc13f813f0021)) (q (w 0x1f8c1158a4c8393 0x18ac31685ad0012 0x1f2c19e81c90f16 0x7fc3ea815b0342) (w 0x19843f686650fce 0x99607f87e50fd6 0xad42328a590aed 0x35bc3f5862b0012))) (q (q (w 0x1f94132853d0896 0x7fc0ec87e101fe 0x1f143ed40ff81ea 0x27ec15a884f14b2) (w 0x18b437f80090fc6 0x1f9c0e4836b0c56 0xa520e4c7ed067a 0x8b4132c36b0f3a)) (q (w 0xcf40e487e50b5e 0x14f40ad81a10f96 0x1f343ea80ff0846 0x19943f381ff029a) (w 0x76407a86610fda 0x2f3c3f240f58fd6 0x16b42d780090fc6 0x3fe132862b0c5a)))) (q (q (q (w 0x3fc1948bef06b9 0x1f9c3f5828b02d6 0x19843f680f50f4a 0x1f540a687cd03fe) (w 0x3fe33480f58cca 0x96a0a6cd410011 0x1f747c7836108ee 0x334400441c986f6)) (q (w 0x72401f87d483b3 0x8b615f800883ff 0x22da12dc0ff0fb9 0x104a14ac7c700b2) (w 0x390452042a78e56 0x1ee446988a91226 0xafe00886c511a2 0x20ac3e3816d11ad))) (q (q (w 0xb3e2ad82ce82db 0x3cc0af83891eb9 0x183c004415f80ae 0xd8672f800886bb) (w 0x221b2c06308f5 0x182c00443679b1e 0xe8c01c8caa86f7 0xf1e00785868757)) (q (w 0xeae1d588f9081a 0x110e5828a65040d 0x29921d5c3ab00ee 0x9246e444bf8062) (w 0x223c48783291bf6 0x98c4c782b50cce 0x232425f8207007e 0x23b408b810b0222))))))) (q (q (q (q (q (q (w 0x28946ed424981de 0x99a0f9c1f319aa 0x51c35d8a7b0e4e 0x241c21881f3016e) (w 0x77447686970562 0x1f1c0b5827300a6 0x5fc039882b00d2 0x774135832704ae)) (q (w 0x9241d588b70886 0x223a0f9c249059a 0x20ac0b6816b0cd2 0x8940f9416d8f8e) (w 0x926330890e83e7 0x14f2133c3411029 0x56c03284b912ae 0x1960cd815d0682))) (q (q (w 0xbc6b780391e51 0x1ea40b387a4859b 0x5f40b587cc8683 0xcc4189417d8682) (w 0xcc418a434181fa 0x2e843128ab08757 0x12fe19885f88887 0x6fe21789f5037d)) (q (w 0x23742318ab9032d 0x1a9227ac3e3124e 0x1e2426a416382c6 0x1e3441144d587c6) (w 0x1a940ba816303fe 0x13d447984d51006 0x2f2455c887111f6 0x249c211896308c6)))) (q (q (q (w 0x237454788cf083a 0x179c47a83e300d6 0x208c155809682c7 0x120408985470c1a) (w 0x2c3c4798db50bfa 0x23d446d889b107a 0x23ec5e488710726 0xe3c46e84631572)) (q (w 0x1bf4467409787c6 0x179c1f1806b012e 0x134a04bc1630022 0x58e1f1861f0d1e) (w 0x58c56c871f1641 0x5d62b488b282c7 0x20aa0ffca4d0011 0x11a4004441d9b22))) (q (q (w 0xace159800888d3 0x22240c6230011 0x183400444f58c12 0x14562a180088a17) (w 0x222a1c5f30a91 0x181c00445498c06 0x15a630080088acb 0x22235c5f308d5)) (q (w 0xad4004446588ca 0x15de4d88008856b 0x151a2bdcad10011 0x2e7c00445478be6) (w 0x16665b580088b0f 0x222f5cb030011 0x17cc61d45fd9742 0x180e4c180088c03))))) (q (q (q (q (w 0x22303cbb30011 0x1e54004460992b2 0x18363cd80088c17 0x221c3c3870011) (w 0x3194004460f9222 0x188e42880088c3f 0x22312c5f317e1 0x17cc26846339806)) (q (w 0x199e69f800889a3 0x22347cdeb0011 0x2d6c00446979a36 0x1bf64c780088de7) (w 0x2238fcadd0011 0x39e4004476f950a 0x1e3671780088f0b 0x223cac98b0011))) (q (q (w 0x2c44004479b98ba 0x1e9672d80088f3b 0x223ccc7990011 0x363400447ad97aa) (w 0x1f1679b80088f7b 0x1d3a103c5f3040d 0x17cc5b8474f8be6 0x1f3e55880088f97)) (q (w 0x223bdc77b0011 0x17cc20b47378e6e 0x1f464bb8008882f 0x2218ec31d0011) (w 0x17cc02645c18b82 0x98e1318008809b 0x221f8c5f307e1 0x5c00446758cea)))) (q (q (q (w 0x1f4e4be8008802f 0x223eecbef0011 0x2c1400447e190a6 0x1f966a180088fc7) (w 0x223f8cc610011 0xf5c004400f801e 0x326064800887af 0x1aa23f9c5f318fd)) (q (w 0x80400446a98be6 0x1ba62f986e88403 0x22401ca2b0011 0x93c004481f909e) (w 0x91e1238008849f 0x223c9c7930011 0xd2c00442e985d2 0x5de0bb80088697))) (q (q (w 0x22410c91d0011 0x16940044007800e 0x208e48a80088b4b 0x22036c5f300d9) (w 0x17cc4ae48019002 0x78e0f180088be7 0x22032c0650011 0x41451e40098886)) (q (w 0x20a601b8ee08887 0x222443f831b0fed 0x20e622f87448637 0x178241ec62f10e1) (w 0x7221d6c5e3075a 0x10b45b041818302 0x17862d686488393 0x116241fc0db0119)))))) (q (q (q (q (q (w 0x4ac6d744598cbe 0x92c1ad412b8162 0x21425e853c9093 0x21600f8c9b00a2) (w 0x392427c62b002d 0x39602884bd0256 0x126c63784651425 0x214602d847a8257)) (q (w 0x19220a8c10502a1 0x13ec00b4853943a 0x11a408684d690bf 0x141e283865c90c3) (w 0x220210dc21b1d49 0x163445d41b5836a 0x202c07b88c88b1b 0xede1db8ce2910b))) (q (q (w 0x542450c6610b0d 0x3b2c46b4151830e 0x203c56f8890830f 0x23a631588ec91ab) (w 0x23ce2aa855b0de6 0xcc4197850711e1 0x15642ad83910652 0x16bc14781bc8723)) (q (w 0x288447688e10c56 0x2734008866117a2 0x15642ab85550aba 0x21bc1c888991076) (w 0x72c0e681c71a7a 0x210c33288e511e6 0x199447285671712 0x7340e38d3d0aaa)))) (q (q (q (w 0x8d410b428f8396 0x141e27d8d7c8723 0x1bda41dc62d11d9 0xc4427183cf0bde) (w 0xaac22f88bf115a 0x200c779869719ea 0x2f4447082110c56 0x23342ac855b0022)) (q (w 0x23cc4378331051e 0x72c0e38a211a7a 0x155441d88ed039a 0x155441d88dd139a) (w 0x22fa188c65f0aae 0x31ac34b88ad034a 0xe642a686e50e52 0x15542b7856d03a2))) (q (q (w 0xa3c46685570ab6 0x72c0e681c71a7a 0x8442b3831111ca 0x15642aa8bd111c2) (w 0x15fa0d2c01110de 0x72c2aa8557139a 0x69447681cd038e 0x69601f88f311d2)) (q (w 0x20aa0e3c06b134d 0x17441541cb82b2 0x72c50688770846 0xd43d4803f102a) (w 0x4aa02ec0770022 0x4ae0d283a3092a 0x694509877712d1 0xa3e7138464839b))))) (q (q (q (q (w 0x258c5e541cd839a 0x15560d2873a8623 0x20aa188c1a50621 0x299400885578ece) (w 0xd418889710096 0x20c40e88150076 0x209c061803f039a 0xc4624c828f0aaa)) (q (w 0x73440e805d0841 0x106a02ec4990622 0xc4402e806b12c6 0x1760d28499051e) (w 0x10642d684230bc5 0x26d44d285a90b4e 0x1b8c53d8aa30066 0x73602981470d76))) (q (q (w 0x20c0e6804b1105 0x30c01f80b71426 0x694206800f1376 0x26ec49080110832) (w 0x213467d41cd834a 0x7447b68a7b051f 0x51c4e585350d76 0x1ddc3d680830846)) (q (w 0x2dc00781cd0256 0x102401980530186 0xfc20680770022 0x6944dd805d18da) (w 0x1ddc5948c5e8257 0x8447bc41cd834a 0x151c317887107c2 0x7341034311834a)))) (q (q (q (w 0x269a0e6c9cb03a2 0x18040e681a502c6 0x44204812b0062 0xfc05b89bb00ee) (w 0x14c02e8c6d092a 0x197c0cf412b834a 0x304c48741cd93a2 0x4e440588c90cc2)) (q (w 0x295c22f89d10652 0x2dc02e81470d6e 0x222c147888687c3 0x29ec01f844907c2) (w 0x272c0e881470d76 0xa4315862f0022 0x120c23f8cab0062 0x2dc029805d08c6))) (q (q (w 0x1fda147c12b08ca 0xf86440888315e2 0x6b422e8133039a 0x30c01f8423051e) (w 0x11fc01880330052 0xe3c1c984630906 0x17405b8c6d0256 0x8ca0e6c41900a6)) (q (w 0x14aa147c15b0266 0xf8466e827d0132 0x10640d684230266 0x24b420487470892) (w 0x441478147039a 0x2dc65580310052 0x17463680c3007e 0x11fc241846300a6))))))))) (q (q (q (q (q (q (q (q (w 0xf1c43140998256 0x26604c84208257 0x172c0d6c0fd0531 0xf1c0e6c7b70f5e) (w 0xf2c20687bf07c6 0xa66103800e851f 0x3de431789a510e1 0x1794134890c878f)) (q (w 0xe5c55583a71eda 0x6cc21183c708ca 0x196414c83e5034a 0x29c4160840d0872) (w 0x24b437f86e314f6 0x1aec348807d047a 0x9f42118057050a 0x8f622f828f14da))) (q (q (w 0x15c44083850255 0x8f43d8888707c6 0xf2c01f845f081a 0x5f409680fe8257) (w 0x17ec007412d934e 0x220402b838510c6 0xf2c22f840d0f62 0x30c01f812d07c6)) (q (w 0x169211ec09900ba 0xa162ae86e91652 0x732147c27d0cb1 0x744171828f064e) (w 0xec01c823d050a 0xf2c22f812b07c6 0x1ccc20f803f025a 0x17424a80c30132)))) (q (q (q (w 0x6b44a1412b816e 0xfc096845f136a 0x21c3328c68825b 0x3c18f8abf0552) (w 0xb8c76f85d3025a 0xe4532826d04e2 0x4ac00883e30076 0x2641e5803f0186)) (q (w 0xd420680b700ba 0x21c354405d8132 0x113423285430e9e 0x1ac20f844b12c6) (w 0x26401c83e500ba 0xe4099405d834a 0x6641e14099805e 0x112c0d3853c8257))) (q (q (w 0x17624c805c825b 0x69e46a880f10c5 0xdea0d6c945111d 0x143c26441cd90aa) (w 0x2640cd423d94fe 0x151c55a426d82b6 0x176062805c850b 0x17424d428f8a4a)) (q (w 0xaa623580168533 0x256a18fc1a5072d 0x6945724397834a 0xf1e0d28a1a8787) (w 0x2bca1f0c1a51425 0x69425e441b834a 0x11260d285fc8873 0x248a0e7c1a5039d))))) (q (q (q (q (w 0x6943c4445d834a 0x12f60d2862288ff 0x25fa292c1a51985 0x6946664559834a) (w 0x159e0d28ab88ab7 0x35ba2b6c1a51301 0x694555456f834a 0x16960d287828aff)) (q (w 0x2b8a2e5c1a51bed 0x69471045ef834a 0x18060d287a48bfb 0x1dea310c1a50c41) (w 0x69463a4623834a 0x17060d285c08cb3 0x37f2150c1a50541 0x6943f04691834a))) (q (q (w 0x1ba60d28ad88d53 0x326a394c1a51be1 0x6942284733834a 0x1ee0d2807a88a3) (w 0x316a2efc1a50bbd 0x69406b473b834a 0x1dee0d28f5881af 0x3b3a3c1c1a512c5)) (q (w 0x6940904789834a 0x15e60d285788243 0xc8a0d1c1a50345 0x6944104323834a) (w 0x1b60d2806c8f4b 0x22166c1a50599 0x6941314009834a 0x1f860d2880084c7)))) (q (q (q (w 0x90a26ac1a509a9 0x6940b14243834a 0xf260d283c882c7 0x392042c1a50109) (w 0x6946d540e5834a 0x20065a18368834b 0x1f40a2811d0085 0x97a021c6930d02)) (q (w 0x1d7402186e50ee2 0x16c438b86c70d1a 0x178c2f285510b66 0x10e14083b308e6) (w 0x4c04e86570015 0x51c0a2807f0362 0x1afc34a80cb04be 0x14ac021877d0dce))) (q (q (w 0x752005c2810a36 0x79c33c86d10ac2 0x17940d88013013a 0x97c0a3814500fe) (w 0x1b9c35f869514f6 0xa0400587530e9a 0x10e31588a28017 0x1f65eb805d1a25)) (q (w 0x1fe1c0837f1251 0x1a5c18f848b103d 0x32e28a86070e22 0x4761c0837f03dd) (w 0x79e1e180b71881 0x2464216817b177d 0x13e428288970ff2 0x5ee1bf837d09ba)))))) (q (q (q (q (q (w 0x106a0f7c3e30ab5 0x1ba4596448b8e46 0x1546234860f0742 0x11a42a885311659) (w 0x1fe41088cc88aa3 0x45c086806510ca 0xfc43e80ef0226 0x18b44514561913a)) (q (w 0x181e2a885b39136 0x2cb232bc62d1135 0x227459988a502f6 0x1c94563803f10fa) (w 0xdfc30388971232 0x11a41c1889f06fa 0x1e341f387ac82f7 0x18b444d817b0d03))) (q (q (w 0x108c0f3417b9146 0x1d1c29441e789ba 0x5bc0f38ad68d1b 0x10d40778113102e) (w 0x225c01f887d1256 0x5ec44984690c0e 0x212c13f8560886b 0x205c0cd81e70602)) (q (w 0x3bc089802b021a 0x10d41f18b2d0af6 0x227c234817b1126 0x181c44b803f10fa) (w 0x2b5c0f3881682f7 0x15ec08080ef0226 0x179c1f18a610346 0x225c01f887d0486)))) (q (q (q (w 0x406234817b0c0e 0x18c0d1cca51095 0xc41a987b315b6 0x5ec1bf837d01de) (w 0xfc43e881702de 0x68a0f3c607112e 0xd40df87b30d82 0x79c300857b016e)) (q (w 0xdfc1be881702de 0x181c44b803f10fa 0x404449878d02f6 0x5ee06287368203) (w 0x4040d1c4dd1659 0x225a080c46902f6 0x138c60a41bf8cca 0x225c194816f03cf))) (q (q (w 0x19d433287dd102e 0xfc43e865f114a 0x90e4518101112a 0x6fa21ac2231a49) (w 0x16b4342856189c6 0xdfc452833117a2 0x225401f887d0702 0x145412188650202)) (q (w 0x158459d42438cbe 0x22941c0838306fe 0x90c44e8101112a 0x1a3a2f3c2090ac3) (w 0x4740df46079c5a 0x21944d986ff13f6 0xbbc13982910c0e 0x21f40ee87e104d6))))) (q (q (q (q (w 0x22940808895007e 0x14c6d38816823b 0x1c9c00784150c7e 0x1f8c07784cd0e7a) (w 0x212c2b0821110ca 0xdfc1be85e7023a 0x227408088950702 0x4762d9865f0486)) (q (w 0x2ccc44d85151139 0x133439e8abb0c5a 0xdfc06487bd01de 0x47444f83810706) (w 0x225445288a3056a 0x89453241bf8202 0x18b442580691136 0x59c1fa86c10f66))) (q (q (w 0x1f743eb88170652 0x6fc05b80c3018a 0x21f41bf837d001e 0x228c08e889f007e) (w 0x98c360884a837f 0x3143ee8817068e 0x6fc1bf837d0186 0x1f72121c00f016e)) (q (w 0xad417381f50a2e 0xd3c3ee43478bd6 0x6fc1a38799039e 0x17ac15a82e703ea) (w 0x5ac3d941bf8486 0x2992121c817070a 0x167c44d43478a3e 0x228c44980770c5a)))) (q (q (q (w 0x31403f8816869f 0x226c3b485590e7e 0xdfc108862d0b3a 0x22540df88650706) (w 0x212c45188930202 0xf9456a86568707 0x228c4498383113a 0x1ac121434f869e)) (q (w 0xdfc1a7805300ea 0x225401f887d0702 0x224c0df88650202 0x229410483aa8487) (w 0xfc43e866114ca 0x225c3a0868301fa 0x212c08e889f1232 0x1fc39e87270c7e))) (q (q (w 0x6fc4328101112a 0x16cc1bf837d0486 0xa2c3848cda869f 0x13343fc87b30e82) (w 0x55c077818b032a 0xe041bf80c5135e 0x47444f803f10fa 0x40444a81bf10ca)) (q (w 0x26ba1c1c34f102e 0x1c9452b84cd01de 0xdf41c188971232 0x40444a838106fe) (w 0x205c08e889f0486 0x62c011434f869e 0x133407b87f901de 0x295c03f88170702))))))) (q (q (q (q (q (q (w 0xd3c02984150e4a 0x22541bf837d0486 0x8e0df88650202 0x6040e484af1145) (w 0x8c44b8a070fae 0x3bc07b88170ff2 0x1c9452b84cd00fe 0x90c1a78053082a)) (q (w 0x47444f81bf10ca 0xdfc1be8101112a 0x10c01f887d0702 0x10e19789668047) (w 0x1fe05b80530ab1 0x40603e845d1419 0x1afc1b68589028d 0xc1c03e411d8e12))) (q (q (w 0xe3c22441818746 0xb3c69285c9097a 0x7e428a84f506ba 0x11940ff814d0c12) (w 0x128417181cc837f 0xff43d281bf1a32 0x18240a6851503fe 0x163c1c68632837f)) (q (w 0xacc3cc860d1a32 0x6fc01d83870296 0x53430481f90a2a 0x6fe1d0831e829b) (w 0x7360a6851507fa 0x3fac24e41f988ca 0x7fc33285d90386 0x73430683fd0f4a)))) (q (q (q (w 0x73633081f90a2a 0x7e60e6803b070d 0x19841c986650c65 0x7fe0e681f90b42) (w 0x1f9415981db0295 0x80c17542438a2a 0x1ef428a82430772 0xc7c2e184490932)) (q (w 0x1684330814d0a2a 0x7360ff81cd03f2 0x5360e683a10299 0x2e601180b91c05) (w 0x54602981511ded 0xf3c3a287510c7d 0x131c07780e0839b 0x10543928a57078a))) (q (q (w 0x73440a80c502a2 0x84418d83cf0986 0x3952070c40d0b22 0x27f4314870302b6) (w 0x222c44184e502f2 0x1fdc1e7865f0cc2 0xc6c44884c3036a 0x54620685910422)) (q (w 0x14f20dac4fb0a79 0x118c18f41cd8ade 0x23640b38a1083f3 0xe640e441ff82d2) (w 0x73a0e4c4a31732 0x89c0a78d4b1946 0x89e1c48142829f 0x1f543d881651029))))) (q (q (q (q (w 0x2494170416582fa 0x7fe0ff882c82fb 0xb3e18f87a5105d 0xb3c2e383df070d) (w 0x1272171c5150c06 0xb3e3d282cf08ca 0x1e0468a85a30685 0x1d9404786c50812)) (q (w 0xd6c1218467040a 0x2ad40a68367039e 0x368c01f80110a2a 0x9844ca829c811f) (w 0x20a40d3851300c6 0x184461b82db0eca 0xacc6e5837b03a2 0x26bc6d1808f038a))) (q (q (w 0x93c00885c3007e 0x10044a48ab5005a 0x8a4111822b070e 0x8241c980370076) (w 0x53428a82cf07fa 0xb3c1fe878d05c6 0x12043e7402d8a2a 0x106c2c040098012)) (q (w 0x108420c849b00d6 0x8161d18642811f 0xdac1b481eb0145 0x392051c7090d06) (w 0x12e424e4085810a 0x88e330890881cb 0x19e2106c0230419 0x8c27942438046)))) (q (q (q (w 0xb6e011838a859f 0x287a183c0230e29 0x8c363431b8046 0xdf6011866c869f) (w 0x31ca1bfc0230ce1 0x8c0de43818046 0xe0e0118e00837b 0x29ca1c2c0231d11)) (q (w 0x8c74743878046 0xe2e01183d08713 0x16f21c7c0231d65 0x8c05043ab8046) (w 0xee601184708143 0x21621e2c0230ce5 0x8c11c43d18046 0xf7e01189308473))) (q (q (w 0x2a1fac0230b99 0x42c3f1400b8046 0x222c17c89068047 0x1bfc1b443fd807e) (w 0x1f747768329125a 0xff45808415816e 0xad4445801102ce 0x209c459803f0432)) (q (w 0x1bfc07784aa8843 0x112620a83690192 0x2dc73386311929 0xbc438f82e703a2) (w 0x59c22482ef05f2 0x1eec3ee88270652 0xad444580110cea 0x2104471803f0432)))))) (q (q (q (q (q (w 0x1f8a233c55d1166 0xc2a238c1170f1a 0x1f7417389a11496 0x157401f82b505da) (w 0x1082240c4b91242 0x103400744218cea 0x119a210c4210933 0x12043f3842100fa)) (q (w 0x15ac2a783668843 0x1f1417687dd1342 0x1204250855d056a 0x209a1b3c9210842) (w 0x84c7c5816f019e 0x209a067c8d31116 0x23f43dd8993054a 0x44077810b0222))) (q (q (w 0x248410c80c9005a 0x234c23888c51166 0x126401f8367019e 0x59c1fe84488427) (w 0x1f9c41387bb0652 0x30c06287dd0022 0x84c24c88b30432 0x143a109c03f1116)) (q (w 0x8ac1a54219827a 0x14dc02e84da8697 0x2a1b3c3e30226 0x222440a888300ae) (w 0xc3c12e400b8f62 0xf8c2bd430f86d6 0xc41f1892687fb 0xffc596442187fa)))) (q (q (q (w 0x1b7a1ffc3fd08d2 0x17a41208cf11d86 0x169c2f780c30356 0xc7c30585451022) (w 0xc401b803f07fe 0x108437483e30ace 0xff4234810d165a 0xff40188ad506ce)) (q (w 0x11f4292424187c6 0xff61d1807d0aaa 0xff61fe82070481 0x22443e483331059) (w 0x331c56a831087ff 0xf8c40a88130843 0xc40778241007e 0x10843d744498226))) (q (q (w 0x3bc12083e30666 0xfc20484490062 0x17dc2f085a68843 0x1adc3448889143a) (w 0x57c74180570422 0x108443187b10fee 0xf8c1ff84090892 0xfc0d383fd0482)) (q (w 0x15e089803701de 0x3de43df8bf911f5 0x105c41e8c810c5e 0x299418081970846) (w 0xff412080570022 0xac0188037007e 0x257c317809680af 0x25345328927063e))))) (q (q (q (q (w 0xdc077824107c6 0x9fc64b40978062 0x3204188887111f6 0x3bc1f1862f15aa) (w 0x441fe82410062 0x221a02bc057012e 0xf8c02b862f15aa 0x15e018803f0482)) (q (w 0x66c11980d702b9 0x15e01f811300ae 0x23dc43c83951015 0x90401f85fb0c56) (w 0x1dc00884091c4e 0x904029806b00ea 0x15c0f7803f07fa 0x25e02e829280af))) (q (q (w 0xf8c0afc0770ab5 0x23a0cbc057021a 0xf8c26a838d073a 0x7be4dc8418811f) (w 0x23e1208097011d 0x35c4149c5430e9d 0x15c0cb808f0202 0x15e1fe824107c6)) (q (w 0x1ec4005843b1105 0x2c0c88d048017 0xca47bc8c810022 0x1ac01981c7064a) (w 0xd9c01f855b02c6 0x4042ee83fd09ba 0x45c1f184d90482 0x15c08b815f00ae)))) (q (q (q (w 0x404103400b87c6 0x9041f1811709b2 0xf1c15081ee80af 0x136c26c812900ba) (w 0x126a02ec00b07c6 0xf1c1ce841f077a 0x25c269408f89a2 0x9041f18ad5011e)) (q (w 0x17401880570016 0xdc53282068017 0x90400580770ab6 0x2dc0a3400b87c6) (w 0x17623484d680af 0x5ac39981cd0f91 0x12e43348891080e 0x20b40ad81ff0fda))) (q (q (w 0x243a047c393071a 0x5ac50840978c56 0x57e41681298f92 0x14f406b82a90939) (w 0x19a42b78407036a 0x10e4416815b02be 0x240c1b2801081af 0x2afc43d88cb108e)) (q (w 0x22e42d382d106b6 0x42c08680370846 0x4b407d813b0062 0x26409580e70a7a) (w 0x2c428480851212 0x56c44884070cca 0x35c41686690872 0x1fb2042c82d0252)))))))) (q (q (q (q (q (q (w 0x216047808503fe 0x26614680ef0909 0x35e01f84151121 0x203478382011195) (w 0x35c2f580c90216 0x18b447d85151206 0xad4177868f121e 0x35e43d800f00c6)) (q (w 0xe436d87ad02e5 0x8c4878159022e 0x1adc1048a570fc6 0x2dc0e88eed1daa) (w 0x148406b87950e3e 0x3c031840d027a 0x30c3f640d790f6 0x26417782f90f2a))) (q (q (w 0x236433286ab121e 0xfc44882b501ae 0x26643d800f00c6 0xd341a4876f1441) (w 0x35e01187dd0456 0xc1451082450fb9 0x1fb401180d705fe 0x224409e816700ca)) (q (w 0x26400840d7807e 0x35c15a8a190133 0x14542a5412990f6 0x4b643d868f121e) (w 0x4a20afc2250ee9 0x151401f8af70186 0x21ec33a882d0d1e 0x151415a815e8253)))) (q (q (q (w 0x17ac20a800e82bf 0x1f741688a2103ea 0x20b4094815f0022 0xbbc01f88910cea) (w 0x4a6096887b0d1e 0xd7204cc30d0131 0x26242a287550ba2 0x295c37f836b04e6)) (q (w 0xc435b892d1196 0x1f8c07781430aa6 0x387405b82250652 0x224415a82e70fba) (w 0xc340948099007e 0xc340944099801e 0x243c1ec8c188253 0x1f2423b8b0911b2))) (q (q (w 0x89401d80111dea 0x4443f683270412 0xb9c3ee80bf0652 0x264416800f0252) (w 0x26601f8891056a 0x20b40ad82b51465 0x1d7a04cc09901ae 0x16da06bc583060e)) (q (w 0x1ce01b807314ca 0x4a60f582311911 0xd0c194862b0fe1 0x1c1c0a18c3101de) (w 0x5a435186a7125a 0x4b601f888b0986 0x209c1a1862b0425 0x137c7a2415f8986))))) (q (q (q (q (w 0x14a411b81ed09c2 0xb1c37f874706da 0x50c2b983af125a 0x34c068815f16c6) (w 0x12bc4138169025a 0x204a069c03f1116 0x2242096c86302de 0x1b2a0afc82d02de)) (q (w 0x10b411741638186 0xb041d8801882d3 0x1d1c1b5836d0a1a 0x24b40a140198dfe) (w 0x5ce34f8cd482df 0x30f2093c0b7024d 0x6e419f41918a86 0x13841dc83f50df6))) (q (q (w 0xc6a0cbc0bb09c6 0x10441cd83cd0e26 0x14ac3a38a530826 0xdb41b48283032e) (w 0x24d40a380bb019a 0x12b425487090d7e 0x2d92066c42d15e2 0xa1c14185830756)) (q (w 0x178c11f8018832f 0x1bfc0cb836b0bca 0x5141cd892d0006 0x138c26287130eba) (w 0x1474295831b069e 0x1df420984111ab6 0x12a4066872b0ea6 0x632001c42d095a)))) (q (q (q (w 0x1d4a066c2731942 0x3f4431418d87be 0xdfc34e41979102 0xb54164850a8373) (w 0x7b63158878839b 0x19620f7c2110021 0x1fcc25141f587ba 0x3be43dc42378942)) (q (w 0x9062a28586847f 0x916028891f05c1 0x233a146c62b053d 0x4b443542a186ee) (w 0x9c40fd877a825b 0x1d0c0cd426f84de 0xa3412742c7807e 0xfc0cd800b021a))) (q (q (w 0x57c46c424f858e 0x7ec06180ea82bf 0xc7c0e7801f0116 0x2bc0588f1b072e) (w 0x9b4086803507ba 0x56c0af8505008a 0xfc4d3819b0106 0x2bc42442c7849e)) (q (w 0x1114022812b026e 0x7c046808b076a 0xf747958397063e 0x20c0ad8045006a) (w 0x191401f89a70336 0x66c12782c7021a 0x30c4dc408b807e 0x118c1fc856f08b6)))))) (q (q (q (q (q (w 0x12e429e8b2d09b2 0x13ec0ad8665021a 0x2cb2127c08b0016 0x11409989250906) (w 0x13ec086824f02ca 0x22e045803f02b6 0x19403081611c4d 0x22c133803f02c3)) (q (w 0x38c3ab408b807e 0x1ec2127c15b13b6 0x276c07f817101c6 0x56c01f824f0fee) (w 0x5c427d849e82e3 0x24a0b8c15b0226 0xfc084815b01c6 0xfc024808b02e2))) (q (q (w 0x44c045817102b6 0x54444440498116 0x2440fe80268117 0x18ac49b4027811a) (w 0x2e0c01f84650bf6 0x19fc6d283348127 0x204c413833104fe 0x4260b3885b126e)) (q (w 0x20541f68a5d08dd 0x29941cc80110212 0x12745af849b016e 0x9ec07780370126) (w 0x24e5c181ff007e 0xb5c1ad8849008d 0x56c04981370266 0x2e0c01f815d008a)))) (q (q (q (w 0x17ec0a48888808f 0x157440a88631102 0x2d7c0848a81016e 0xb5c241835b093a) (w 0x1a409b81330022 0x11c0298031006a 0x1984284804503fe 0xfc0ad815d01fe)) (q (w 0x115c2118b830092 0x113c20d856f08a6 0x8444db8ab2808f 0x3fe31589008127) (w 0x4407f809303d9 0x18941778a6503a2 0x21407383a50bf6 0xfc06184a11046))) (q (q (w 0x169c5c1815b0162 0x4ac07d8031006e 0x56c28480b1059a 0x106c2b7845308ae) (w 0x255c0238661089e 0x38444440479706 0x1e3a042c86302fe 0x103c33f87250eb2)) (q (w 0x1f02049c3310b5e 0x204a070ce2b02d6 0x38404987af02d6 0x9404782ef010a) (w 0x117c235814d0cc2 0x127422d8399074a 0x16ac06189b90942 0x16e425c86651b26))))) (q (q (w 0x56c0238165118e 0x108c5c18049007e 0x1d1435c84c6804b 0x103c1e7872514ae) (w 0x2161c9846a808f 0x11c4e4828d0059 0x2cf409684230c8a 0xe941cc836f0092)) (w 0x9404180c3076a 0x11e22f803f1706 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(1,10962522410937311888044401097798999773889823973390),(2,36271648864107700828045351),(3,70730646661364432587153440),(4,1058472920119418994),(5,1794255),(7,12550291534),(8,1425454),(11,121510666289266),(12,4594116865210905763658227894359473756846702624),(13,12987016787981905813536),(16,37782879903088132489469969),(17,102815746990194),(18,1013424828949413921),(19,62871522038249713900306572),(22,129208119640178),(30,114363102503057),(31,193),(33,11584848044704326213661),(35,63778548651545436686884897),(36,14698364961),(37,16108011617),(38,1035947774888296563),(42,747788326878469900157426458666),(43,1288112508703596558),(46,120960977158258),(48,1277980),(50,864778000343646241),(54,1040455223813054579),(55,623989486508630527713980334112),(57,1135003324036374652),(61,4239479217460481894408915371786376),(62,15503917263),(63,127007484731407),(64,50180425894265383641185104880162127906),(65,1008911880251703329),(66,119860929077363),(67,15436300385),(68,932341340938920081),(69,579413972580693492851651600431),(75,16912449651),(76,138551015473266),(80,8782530966035846037480816169443342),(81,8782565638935674197615564604915744),(82,8486213921819201118241),(83,571981194188769816107741872154),(84,15771983918),(86,96768432914478),(90,864778000342982687),(92,1841990941372784663),(96,10588940040805330313248),(100,102814673191026),(101,1085496718316494962),(102,122110030627235300813185058),(103,8855446067262782308385),(105,4868169530502953632828447298625558),(106,130871754289266088239955982),(107,297137347494842347175700660264),(111,16108011744),(113,120407261962385),(114,123709152239766),(116,4169432591649756012561),(118,1013430876397371545),(120,1085494515131949201),(122,123707944271896),(128,127008425763018),(131,4462667441652123926058495919726737),(138,990912328102273183),(140,544759510679549847462653173908),(141,539789010548616072404778049552),(142,1072108970650359255324858507286),(144,98967859093676),(146,267427390608980068933149515790),(147,57127316186261854995341326),(148,34458075464564892984762386),(149,8117274542246364086417),(150,8265006138415519318049),(151,38884462676264130927638662805811617806),(154,9298140911124588765262),(159,129204428857489),(160,111612242813070),(165,1058470170803470504),(166,129208120254578),(167,1058448728514576526),(168,475416127140564098874016751663),(170,1080969475833340048),(172,15436030049),(174,864778000343957537),(175,9298167925029865488417),(176,864778000343244833),(177,15101116569),(178,864778000075456545),(180,542281209981927381692559122446),(182,86871083253793),(183,1860004240370647062),(185,127005741146262),(186,8855364976076176875535),(187,1134992875655274557),(188,8855365002463449587776),(189,14698143858),(190,4564086918519543738016916707672209),(191,15502671918),(192,127008694198414),(193,279803768576604373966018437152),(195,1135030266030391389),(196,76171182140358783877128334),(198,874015893279257257266722889745),(199,1085496716369961130),(200,1085496168560533619),(201,129360597014754399646646298),(203,8043645209524696244251),(205,1008911880251736097),(206,34155733468823776454246414),(207,9297924710858509262909),(209,14698561629),(210,123709890978009),(211,1135012671697158205),(212,16913400032),(214,708167596012793995236951728150),(218,8302021240248908120221),(219,38884462676264131148999594988861120526),(220,153135583013781510),(222,18943669410322057190275958781101072418),(223,127007821758663),(224,14905419600110310195234),(227,8265073695708465455137),(228,63474140061950234046578720),(229,126454441189406),(230,115461137539186),(231,12081004712),(233,11585361481450796834863),(234,1324114368224616454),(236,124259512238194),(239,65287528696793287098974222),(240,1085494518957351078),(241,76170960747878865058513010),(243,37783396411922195417628704),(246,12483190842),(247,95664692748331),(249,12550791288),(250,986401031759044762),(251,45338112846334656269336590),(252,120410684883144),(256,8634062612682207576178),(257,1080990919330046118),(258,1080990919330308303),(259,1884275),(262,264949393471234821048244518918),(263,123705729720470),(265,131953945624688),(266,32040223802814887383883816),(267,1342130966965354539),(268,981886983817388059),(269,113811266068653),(270,1058442131310518414),(273,131956495843440),(275,18136064199188913963876374),(278,1032479775902164654429017956383),(279,542281209391555010140188172302),(281,864778000343892001),(283,119860056211571),(284,47688082829932397421023843468236267546),(285,120960977158287),(286,57494222539580762643956300438370402335),(287,9298167939322576871440),(288,9298212981920484704370),(289,222653386473478),(290,557139516162480238034152538257),(291,102815948185714),(292,15100510328),(297,126458871152704),(298,29319845682389374684241934),(300,127008761233583),(301,10201333784),(305,139100771704946),(306,309521583996838996413585424416),(308,911220587444230069240163860512),(310,67707963380147954063147041),(311,833264898855452814),(315,87421510402193),(322,129208052473971),(324,11812429870),(326,1008911880251400225),(327,118761148981399),(329,1080992568933212275),(330,927820696128839695),(331,127005942472755),(332,118761148956823),(334,86446239720617418101612558),(335,1008911880251441185),(336,8486511185786645037089),(338,264946977058585738679398121486),(339,1945599024791339022),(340,995415378645115086),(343,1378164161628233746),(345,12148170866),(346,12550824050),(347,34155991687204313848086545),(350,123709622419576),(351,4868357728522676066388554661232682),(353,19647258394225192691089440),(354,114859759342597481028821024),(357,12550791327),(359,307039356319764441765379637276),(365,1805998431794724936),(366,827030392408090240864179445774),(369,1139539913844375666),(372,309519467786282299260091490318),(381,38884462527692584542482336373040078880),(382,9298240006267967348906),(385,120409141239967),(387,1824012830304206920),(388,1414190210337841178),(391,6491118808599484406086204083363854),(395,11585037195888675905562),(396,792347518684199853932508037176),(397,1747451636638908488),(398,72544072550034734029389938),(399,14228750536),(401,132503232192687),(409,19647258389713345988214801),(410,8855491084563197567006),(411,708167596529302768272017711126),(416,94905288935630121780789279),(417,8855419042361449373723),(418,8634058098081557733406),(419,1040445326665048206),(421,1139539913844678770),(425,3579082724898160984081),(426,1035951072483721249),(432,120410550640754),(433,39881586512057762335782982190780121114),(439,8265069192108837552161),(440,1085463728604979342),(441,1139531116342124698),(442,11745411121),(444,896306371543924372040243961903),(445,134155586650226),(446,213857293451270),(447,216056316706822),(448,15089702383366206349318),(449,15089589791726120427526),(450,14942425704640249831496),(451,36573953939340721308172335),(452,15053106169082507141192),(453,2535581007247792759326507889188896),(455,14351832620417824284678),(456,1342132619454136363),(459,14564294809),(463,127005942472857),(468,34155991687204313848209440),(469,37480722275694266527842348),(470,61146921975065661993044060364001869858),(473,279801350429790208583092281358),(475,127008157278374),(476,15052993577442018426905),(477,10671480878),(479,8855419053355559501905),(480,53198934889711963091353740),(481,121510129442966),(482,36271464338120168576712728),(483,139103053766856),(484,98967926202513),(488,1010265462141132823407404638240),(489,138554237534383),(490,13577312604387052888081),(491,1032495794575179479080858001434),(495,1072086299564918101250582765585),(496,123709286916303),(501,12987485171139580911648),(503,126458467917914),(504,1040455771220156531),(505,10552217703737335218207),(506,2028481147634191950832189986496518),(509,2312442312143882524328148853162002),(514,4746544413541805826861177466486810),(516,1080969473349263407),(519,12322906976431257542726),(525,15101272268),(526,711652310518538270),(538,132506923581613),(545,96217939026070),(547,37783396411922745173434400),(552,132505379938449),(554,37783211921946417352228890),(556,9335061422526355308744),(558,14832836817),(560,10671570990),(562,14295916658),(564,14698569842),(565,119860996235379),(566,12987070831177367224352),(567,12322785372643577421855),(571,10671595665),(573,264946674421302480245042307086),(575,121510733349021),(578,19647110820264355939172366),(579,8523350638987691802726),(581,1058469622054510790),(582,309512515282083774287235506190),(584,37783396411922195417620512),(587,15502549038),(595,279798327561762288056119066655),(597,1860004240370647054),(607,2535585955985303166299219354181646),(615,14765744242),(635,123709890478110),(643,1013430326775996573),(645,134154512908402),(646,12987016787981637378080),(648,11806956600814805155872),(650,129208120270962),(651,1139535512979595432),(652,86745961873338721238253594),(653,12987016787981636993041),(654,12986944727088460570656),(657,11812519982),(659,39881586467469552325583787078661169178),(663,19647221536763092773609498),(666,14508844018487257410486286),(668,131956832206960),(672,194621209362531),(673,15705333875),(674,15705358563),(675,15436898419),(676,134705409581170),(677,138553901154425),(678,11142342363015744405542),(680,127008694296690),(683,391223208147612954149433638942),(684,127007485771918),(687,16174669993),(689,114363102126230),(690,124808731189362),(692,134705409843314),(694,119311173279886),(695,123709286916241),(697,19647258430245742634549270),(699,124259109355634),(700,8892172915076358291622),(701,120410080493682),(702,109412398870107956041179215),(703,132505379938511),(707,1135031365140103282),(709,131956832206968),(710,8265123215508995792923),(715,1035913680564756539),(716,129205166882930),(722,121510599155912),(724,15705358442),(730,15436054648),(732,7600923336367873310753),(733,277331515939561726010775109666),(735,13429788193594314162220),(736,1013424829016227954),(741,102816351092904),(743,7600923335263932358715),(744,1558361475654434842),(745,15436824666),(746,1135039063399415980),(747,132506923163803),(750,129208053096635),(751,986391134141218973),(757,102815478497394),(758,16174252152),(760,1139531115805499549),(761,991347),(762,4612203982417885093917),(764,2535585955985303143781221217329166),(765,12885844032),(766,1040434330609221782),(768,120406859235442),(769,139103389261938),(770,9334980348379897929792),(774,124259109585010),(775,120411020378226),(777,132503634182202),(780,15772434591),(781,871566008315838952282819870752),(782,72845455256526777952116878),(783,8486344548203460100210),(784,127007485845654),(785,71032878418063696915398770),(786,102265722683507),(787,18136064199188913963900942),(794,129205234262175),(797,34154552733070276633559054),(799,12322780866295170981919),(800,1020099166546597742856454406176),(801,1080990919330308294),(807,13577312604388730609711),(808,1067476819429982364),(809,856711332602670283501880361034),(810,8855364983771751915550),(812,986399382491603098),(813,102816485154966),(817,11621714496409299034126),(819,1135031363327901810),(823,37783101309053563100954672),(826,12550660210),(827,747675611052908593),(829,34155069282443883503108113),(830,15089887040847405711394),(832,129208120205426),(833,3547451),(835,111225787599529898595065903),(837,3318029),(838,1855536378965327904),(839,1135031363462176882),(840,1013430327245922507),(844,3318037),(845,279803768576604364068803043350),(848,3318039),(850,309519165923789306921090285597),(852,8523382169133691535474),(854,3318043),(855,3416349),(856,3514653),(857,11142090152090762821673),(858,18777536180887004683810397234389057567),(860,9298167939323516395550),(862,4427475311459307946008),(863,3547423),(864,23879015370789649801011222),(865,14647165183078376472610),(866,1080987069696835665),(868,219910379552870),(870,3186983),(873,3350823),(874,3186987),(875,129207382007967),(878,222109402808422),(881,3481903),(883,3547439),(884,123709890977992),(885,96218475602017),(887,5111746643766496111482519551737903),(888,94904624852840169098043423),(889,134155586723954),(892,1711498158918041660),(894,103366643761266),(900,3547457),(901,3187043),(902,12765583798204147130397),(903,224308426063974),(908,343043510197258061073494111458076421120032),(909,63169953139549035506647062),(910,2312459644815663473041492838440974),(911,102816686588018),(912,837753097937174585),(913,1058469621383405766),(915,3481935),(916,123709890961565),(918,12322933991431280402446),(919,8043708259925788049435),(920,3318105),(921,123709890822301),(922,27808651491859996669722653),(923,120407194779762),(924,9003002016999626956948),(925,103916399558813),(927,3514715),(933,309519165923708233881460408337),(935,1080990919330226291),(938,9298212975317508284491),(941,14508844018487257410519054),(945,2974017),(946,554663635604325655665584472097),(947,36574175444396339576037408),(951,9298212958279105323122),(954,8523418181985509957802),(955,15503851727),(956,12550660160),(959,3383667),(961,116562259992721),(962,134154512982130),(963,2431061650217814913501919617662676736611188767),(964,102815747080349),(965,34156139261156903793066016),(966,14698242162),(967,8855301933380122583070),(968,4868332964279510029748641118535694),(969,1058448728514699378),(973,1058449279075852402),(974,120411019985010),(977,8265069173412978876431),(978,1058472920589369458),(981,66498484090637877469454481),(982,1058472919582457970),(994,12147957874),(997,13825368142),(1000,1035930730310582386),(1001,120960977551474),(1006,12617998450),(1007,37782326473739374294351901),(1008,1085494516138762354),(1009,102815746965618),(1012,7084234337974791905344),(1017,119861331779699),(1024,8296297847301297351307029624668192),(1028,1139534415481356442),(1039,129207382007922),(1041,117108257243250),(1052,104579868404599722252656671),(1055,537328847096122236276697055372),(1059,765690009562390577),(1060,9298023808194401697969),(1063,121510666289273),(1064,264946674421302480245042307089),(1065,1878069771875745852),(1067,96218006151325),(1069,711652308370792478),(1070,97860897415198),(1071,1013431426018943090),(1072,120960977182834),(1083,10133684248),(1090,981870488727281691),(1094,15771877406),(1104,1017937225072656498),(1111,8634004010904221769771),(1114,8707854109071897649292),(1139,13577312604387119996975),(1147,9664618512),(1154,7464521003396424265348751385165871),(1168,16108011632),(1170,544757696257672149703024877713),(1174,3383583),(1175,2629919),(1177,14497235097),(1178,10551947470165694996494),(1179,711652312061845537),(1180,309512515282083774287235506198),(1181,1080987066072694873),(1182,76170480961397262013268129),(1183,792352958149339777467081490464),(1184,19647258394216945615585302),(1185,10551947470165694996502),(1187,6678442016945168629896),(1189,15436873824),(1192,3383599),(1193,8264979067335235330075),(1202,126458870571104),(1204,15436333086),(1205,3383611),(1206,1310879),(1218,927820696128970767),(1222,3023151),(1224,11806425149669892284448),(1229,455589439917763151975300726815),(1230,15436611648),(1231,86441775180659589822799886),(1233,127006882021545),(1235,1008911880251637793),(1237,1013406134097330321),(1239,10671571086),(1242,15436562490),(1251,95662813470735),(1252,8634085138376321482785),(1256,19647258394216945615552526),(1257,123707943944256),(1264,932341340871843994),(1265,123705729695897),(1267,3514721),(1271,24181431311148993462222862),(1277,3383643),(1279,11745468561),(1280,3416379),(1282,86322065391674),(1286,127007553347786),(1287,123705662341150),(1292,127005539819670),(1294,3416445),(1310,96217939001494),(1313,8892389092256384262289),(1319,19647258394225192422604814),(1321,3383631),(1323,3416411),(1327,13960339654),(1329,127558852591791),(1330,127005338452110),(1335,19647110820264355939139598),(1339,8486340030308973068315),(1340,72543814295617704243101838),(1341,3481969),(1342,24181431311140196295327758),(1343,1135030266030686301),(1344,129206173802669),(1348,94905289007684416478355482),(1350,19647110820272602746191886),(1351,1013423729169260689),(1352,792727553399988360),(1353,37783211921949166198521888),(1355,102816753819802),(1359,11142315338119445266446),(1360,19647258394225192691040270),(1367,15772434587),(1369,16107069552),(1370,15772434575),(1373,3481963),(1374,32644945066126123295170586),(1377,96218408771726),(1379,3416427),(1381,309517351501898090115840081937),(1382,118761148981398),(1383,123708951306390),(1385,13577366650333239574576),(1386,127007486197902),(1387,13960339611),(1389,23879015370781403396653070),(1397,14094508182),(1398,4612122915974116999197),(1400,3579078221848289452046),(1402,11141300275),(1403,105565532823704),(1414,29319845682389375690997777),(1417,1139539913039519898),(1422,1292586425544015904),(1430,14765744338),(1431,11806479192865420607517),(1433,13356005721448725102666),(1435,279803768576604378913216659487),(1438,8265123235304366096417),(1440,29319698112917294823981070),(1441,123617277192009961460531234),(1442,10551803340134145040406),(1443,9298140900131283918875),(1444,127007687565462),(1445,104576695564622343550132250),(1450,1139539913509396685),(1454,132506654728337),(1457,29319698112917294823981078),(1459,14497136793),(1462,132506655146153),(1463,12987052816778052313120),(1467,99517748945046),(1469,129206576603278),(1471,113810125045910),(1473,1302561),(1474,15100797073),(1475,8486484144393913065499),(1476,1080990919329964200),(1477,132506654990481),(1480,10067058771),(1482,86441553765684210439553055),(1484,14094090329),(1490,1711489362825216060),(1494,9298212957725321977899),(1496,129207382007995),(1498,91277847339953085911261201),(1499,63474139989883294159470606),(1509,114363102445713),(1512,15839617250),(1519,100953275647418391828496463),(1520,129204361674911),(1524,34155069322960886986653713),(1529,13023964301730452537376),(1530,4612208486017445355549),(1535,940939013525403965817992208413),(1536,1085496717980852429),(1541,123705729687694),(1545,12765709898993713274909),(1546,37783396411922745173442592),(1548,4464548965583463874585),(1552,37783211944482009621430304),(1553,127004935659670),(1561,11806479192865622130720),(1563,138554908508349),(1566,132506655146185),(1570,129205234262173),(1571,2312459644815663563120083462258719),(1575,11806479192865622065184),(1578,7969754636150751019153),(1588,15033327712),(1596,11806479192865420779552),(1602,123616834470152191827386402),(1607,13892837530),(1609,11806479223652350337056),(1610,117269494144196338226946082),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,102816485294234),(1619,309514329630133965006056054801),(1629,139098825031710),(1634,37783211921949165929889821),(1635,19647258443765338347929626),(1636,19647221500734295821754394),(1639,126457931743382),(1642,127005942472854),(1645,11806208973588706598929),(1646,67707557569739948162424879),(1654,129206173646957),(1655,11031603344631304355874),(1660,1630414672719790122),(1670,10066747431),(1675,13577312602188029493265),(1679,7600896314770914394139),(1680,8855274911783164182555),(1681,12987070831177165439005),(1682,1085496717980573866),(1685,7600923336362504347663),(1705,981868288160776281),(1709,12322906976431257542670),(1720,129207382007965),(1721,12416573609),(1729,13355929156955920621615),(1730,9298140884736309698590),(1733,132501755133982),(1737,1080981022584717456),(1741,11812593830),(1746,129203220455454),(1756,9298086833846011830353),(1773,98967590600824),(1777,13355924648408021327914),(1780,12349489305),(1786,124806650757288),(1806,127005942497455),(1807,13960339627),(1811,10604142622),(1813,1040418382992457758),(1814,8375664084311025746090),(1825,264946977058585753522872246294),(1832,225322920576877649162462814222),(1838,139103993290895),(1840,11806425149670160719904),(1841,1621361843598065703),(1843,23878056036510077672480790),(1861,11806461196059701379097),(1867,91284746525813397331984424),(1871,131956899332271),(1877,1837524727892598790),(1891,11142306355109513519118),(1892,309514329630174494103362068497),(1896,127558852329543),(1898,14206428078128464511811598),(1900,96768164479022),(1907,871585958027251676400140951584),(1909,127558851551271),(1910,10551893420373096783894),(1911,96218610016398),(1914,23878683284360327426474001),(1915,7600923328665922953231),(1916,9298140877039728304144),(1924,8043708243427744768027),(1928,1059696320886729280101571313679),(1934,6493974569610130817105),(1939,584374197137547170308611612812),(1941,66196547657538609962229900),(1944,1053944579064004651),(1949,7674566196924947480712),(1953,539769061058762446553242501160),(1957,9298212975316300472413),(1958,972870438983245974),(1966,10551803340134145040398),(1969,1053944575439527979),(1974,8855491099955487432747),(1978,7600896314764337471503),(1997,927825092632322126),(2000,837753100084912186),(2003,1134990677303369817),(2004,1134992876058189917),(2015,15436726350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4235839308b1 0xd641ab81ce811f 0x1c9452b86530127 0x23c4e4840f079e) (w 0x3154023815f008a 0x108c0ad845f0926 0x12459e89a70336 0xed41d2839906de)) (q (w 0x2e0c01280830186 0xc5c0084047807e 0x3746f48a650556 0x4640778031006e) (w 0x56c61180930eca 0x30c096819b0092 0x2e0c04183970806 0x1cac341866b007e))) (q (q (w 0x12459e8423081e 0x11441e1839906de 0x11c24e89a7096a 0x20c06183b5074a) (w 0x23e5c1803f004a 0xb45e8856b0c49 0xe5c200808f1392 0x20c0618047093a)) (q (w 0xe945c1803f004a 0x24c32e4047876a 0x190c2b285691346 0x37601f8354811f) (w 0x128c04281a9011e 0x269c228845d0336 0x20c1cb8401096a 0x11c02480c3007e)))) (q (q (q (w 0xfc5c180250106 0x23e232849a810b 0x940428b670105 0x96023803f1706) (w 0x208a023c03f0519 0x20c3c180858186 0xfc0128b83134e 0xe5c03e82a10c5e)) (q (w 0x9404189a70882 0x212070c03f1706 0x5ac3df80858c5e 0x5941f084b900fa) (w 0x942258b83007e 0x12e403e896901c2 0x2e0c01f844b02ca 0x1f44ce80e1004a))) (q (q (w 0x38422581650972 0x965c1803f004a 0x1ccc070c28f159d 0x8cc25c80fb8a7a) (w 0xfc0ad8165134e 0x13dc39980b481ff 0xfc0ad853d01c2 0x2e0c1aa8b83004a)) (q (w 0x1c40084109807e 0x42425c83548293 0x3ea084cb83007e 0x20c0ae803d0836) (w 0xfc0ad80ff0212 0x2ca01ec0251706 0x9c0188133048a 0x12cc25b841b00a2))))) (q (q (q (q (w 0x12410380170a7a 0x5940ae815b004a 0xfc5c1803d0106 0x3ee49281328167) (w 0x9e02880270062 0x5c0768b8301b9 0x56c01e80b3040e 0x24201ec0250092)) (q (w 0x46409588490062 0x2d427b4051808a 0x56c29e801700da 0x945c18049007e) (w 0x5a059c03d00fa 0xf4024807d051a 0x3765c1803f0166 0x464168809300a1))) (q (q (w 0x127423580b101ce 0x1240ad80c318aa 0x2cc4d3819b004a 0x14606e803f1706) (w 0x42047c739011d 0x624076cabd0536 0x23c18f840b0b5a 0xf3c16c82d101ce)) (q (w 0x92c4e48093039e 0x2443d6801d003e 0xc401b8329011a 0x4cc136811901de) (w 0x2cf4096802502b6 0xf403e836f0092 0x2cc4d3819b008a 0x14406e803f1706)))) (q (q (q (w 0x2540fd80ea80a3 0x22d4048408f803a 0x24c0e7884904a2 0x12841d0831f011e) (w 0xf4012815b0186 0x2bc06e89a7008a 0x2cc0cd80510162 0x3c9a047cb83007e)) (q (w 0x7c0e7831f049a 0xc40468091003a 0x2bc058808f0eca 0x269c02280dd00a2) (w 0xfc0ad80b30336 0x20fa028c0251706 0x56c3b2813b0062 0x213a047c9a70336))) (q (q (w 0x9404785a50202 0xa7c02484bb007a 0x12e44d3819b008a 0x23e01f8b8300a2) (w 0x27242d682730249 0x5c3d6840b020e 0xc41b780110c56 0x71c01a803300d2)) (q (w 0x4b401e802500a6 0x12ec18f8049167a 0x66c022829f096a 0x2e0c02884b9134e) (w 0x3b42ea4095807e 0x3bc20583cf0b5a 0xb4095826d1392 0x66c0228b3d002e)))))) (q (q (q (q (q (w 0x18ac01f836f134e 0x36406d824b0126 0x121c0468091003a 0x1140478329012a) (w 0x269c096831f053e 0x12e425a84bb0336 0x12401f815b00a2 0xf42ae80251706)) (q (w 0x12dc3948026807b 0x594059841b0966 0x9401e808302ba 0x9601f815b1706) (w 0x7c1b080351e75 0x43c02e857b08fe 0x269c0cd808302b6 0x1662013c025007e))) (q (q (w 0x9401f819b0216 0x94011819a807b 0xd240984049807e 0x19bc0af4051815e) (w 0x18c19483510d72 0x5c1e789ef0eca 0x1ec058878306de 0xa8c0fd8423019e)) (q (w 0x74548808d04e6 0x8940198011039e 0x9c59e8209043e 0x114028803d1392) (w 0x20c0cd810b134e 0x1240ad8025007e 0x1ca407d401d808e 0x15ba013c0450966)))) (q (q (q (w 0xf629e81330906 0x13ec28480e10551 0x5a01ec03d0e66 0x1ccc07083a1040e) (w 0x9c01e85070936 0x940ad810b008a 0xfc063815d02ca 0x17ec3c24047803a)) (q (w 0x14f4099856f091e 0x114013803d008e 0x31c0ae81650216 0xfc00e802502b6) (w 0x11401e8932808f 0x12e4012815b0216 0x205405a8049803a 0x7401f804701ea))) (q (q (w 0x1544c6890480f7 0x89411580111112 0x18ac01140558412 0x22442dc8055111e) (w 0x8cc00e86650cc2 0x156012803f00f6 0x1f41f08085110d 0x12e403d805501fe)) (q (w 0x7401f804701ea 0x5b431680a4808f 0x56c399853d0896 0xfc03e80e102c2) (w 0x59202ac01d008e 0x14c420d815d02fa 0x56c02a84b90966 0x8ca02ac01d007e))))) (q (q (q (q (w 0x1540858ad70896 0x15600e8025007e 0x59425c83b516cd 0x3d3203dc01d007e) (w 0x4dc1a681cf0186 0x1ec18f840300a2 0x1540ad85331b26 0x12e4012810b0cca)) (q (w 0x14600e803f02ca 0x14f400b806d040d 0x59425c8051036a 0x7402a803f02b6) (w 0x1b6315885e80a3 0x15bc247862b0f09 0xf4036853d0266 0x1240138045126e))) (q (q (w 0x940ad810b00a2 0x58400e8055008e 0x765c1803f008e 0x96413893b1681) (w 0x9e250856d0945 0x1aca01ec469045d 0xa44008404583d6 0x1afc7768010808f)) (q (w 0x146196836a8093 0x14740668479060d 0x327c1b680d10a52 0x15637f86a30e8e) (w 0xc2a036cbf308d9 0x1374294407b9ae6 0x2360a78010810b 0x2e22047c9531175)))) (q (q (q (w 0x6c4130409187e2 0x2dc0b740938366 0x9bc66a40958dfe 0x14ac00f8f1c814b) (w 0x2c60cc84dd08fe 0x2e5405b80a70021 0xcbc2728239035a 0x232446b88791016)) (q (w 0x18ac2fd88eb108a 0x2ce10c813d0336 0x2960ee81730149 0x2940538053025d) (w 0xbbc2b980b7005a 0x95c10c817f0fc2 0x197c09e819b034e 0x8e205ac0b3081a))) (q (q (w 0x237c40288d109ca 0x86409781b70002 0x24c35b8ac71402 0x66c14e86bb0dc6) (w 0x240a54001827a 0x132c22f8b6d0796 0x145432f8a7f047a 0x4410c855d0002)) (q (w 0x66c14e86b714ae 0x3341b54001827a 0x10c15d84ef060e 0x8e45b784eb065e) (w 0x220446487fd0632 0x445e88bb10d2 0x1b8c37f87470126 0x1adc35d892d1402))))))) (q (q (q (q (q (q (w 0x2d40088063053a 0x86409e819b081a 0xdc414a40018166 0x12fc487400980a6) (w 0x77400480438cbe 0x18c02140b3881a 0xa7c43c80b30022 0x18ac2fd88c911ae)) (q (w 0x14c0524043827a 0x189205ac0b70167 0xb7c33340c78186 0x366a066c515005a) (w 0x21cc01087af0536 0x2d1c0ee87e1019a 0xdc2067c08f01fa 0x21cc3d782a500a6))) (q (q (w 0x1f8427180cd06a6 0x346435887b03ba 0x1212066c0cd0fc1 0x390a06cc2ef06ea) (w 0xdc405b87c1047e 0x3640298059014a 0x7740bf87e1019a 0x95c32f80cf01a2)) (q (w 0x1eac1cb40cd8086 0xf3c01081df0f5e 0xca4061802d10e6 0x138c60a8787002e) (w 0x65c07e8b4710f2 0x18c20680ef011e 0xb406187868043 0x21ac431887910f6)))) (q (q (q (w 0x223c174890e811f 0x1fb417c8054819f 0x2dbc17488ef1f4e 0x12bc23640558e8e) (w 0x30c02a87d51122 0x1d1c067802d016e 0x30c17c825a80ab 0x235c46c802d091a)) (q (w 0x103404780551106 0x2d2c439405580c6 0x3d2c223408f90d6 0x311c46888891202) (w 0x24c02a8719011e 0x1aec4968a570dc6 0x197c01081450d6e 0x4f4066801100c6))) (q (q (w 0x10c000840d0aba 0xc8c6cd4001803a 0x17c0a380b702e6 0x27c2b9402183ba) (w 0x841c0837d0626 0x279c5b7831b0712 0x1bfc383892d12d6 0x20dc3f082ef06d2)) (q (w 0x21a419888c9117a 0x8646584ed09d2 0x1f6c49686ff1d15 0x15605b80c3066e) (w 0x2a7c009838f0629 0x24b44a8896b066e 0xc6c7a18c930dfe 0x9d4051875316de))))) (q (q (q (q (w 0x230c1088aa104f2 0x440318055005a 0x305427484ed0042 0x103432f88cb0662) (w 0x232443488bd106e 0x445d8b3d1102 0x2742000c13d0086 0x29c00480b706ea)) (q (w 0x2dc053400983ba 0x633280008043 0x24e41a082ef052d 0x844a186b71402) (w 0x1f2a021c0fd0662 0x279c78840558002 0x129400885f908da 0x1f407e80430662))) (q (q (w 0x17ec46b8879121e 0x197c02a805f8c56 0x31c7cd40558cca 0x22e409a8c14811f) (w 0x31c33288a8818f 0x21fc45c8331116e 0x33632f800110ce 0x145460087a500f9)) (q (w 0x1de03b834681a3 0x184a06cc44d1795 0x1ebc1ef875308da 0x129403b801101b2) (w 0x20c4436807d0746 0x197c066887b10c6 0x2d8c66e82fa81b3 0x15fc2328b49016e)))) (q (q (q (w 0x4f43bb8423089a 0x36e03e84a501fa 0x22443d88ec91105 0x19943bb80db089a) (w 0xe8c25280770022 0x197c06680d100fa 0x232202ac0d900aa 0xe8c03b40cd8c56)) (q (w 0x1eda068c8a700ef 0x108c226852d031a 0x199425288bb14be 0x22f441b807d0746) (w 0x229c06880111102 0x600e80550002 0xc27083b30789 0x2d04145835308e6))) (q (q (w 0x23ac14a87c7120e 0x1b1407e855d0c56 0x2d8c05a8b408007 0x1d9c00881dd011e) (w 0x3f400188b3116e 0x2992001cc690d8a 0x150c03480558452 0x8d400c408f8122)) (q (w 0x29ec37185e504ba 0x2114216827f0d6a 0x18ac55986bb125a 0x23c0088063172a) (w 0xc63487cb0aba 0x25e02180968007 0x40f680030199 0x2e5449785108007)))))) (q (q (q (q (q (w 0x25c48780110662 0x25e31589070cc2 0x1f2a068c6611171 0xc00081ed012e) (w 0xcc433088ca8007 0xe00180cc812f 0x336145843b0c81 0x29e421d80531681)) (q (w 0x36625288d70f8e 0xeaa02ac07100a9 0x1df429483ad09be 0x2d0405084370ea6) (w 0xf9456a407184fe 0x1c4195851081b7 0x1214496820b0dfe 0x36c02989351ca2))) (q (q (w 0x36402a801104fe 0x12942a186450b22 0xe8c3a780fd00be 0x211446488d700fa) (w 0x15743158ab311d6 0x1560f680030002 0x14c49683f30149 0x3f41b684850dfe)) (q (w 0xaf4391854280bf 0x18ac03e83a30e9e 0xc000805500e3 0x1f41d1848a8007) (w 0x17ec00e800280ab 0xb406180248007 0x1b143e1852700b2 0x9646988b3027a)))) (q (q (q (w 0x4466a817300f5 0x242417188fd188e 0xbe4069806d016e 0x157409e893b0fce) (w 0x234c46288750006 0x29202cc001120e 0x311c008806d80d2 0x30c01688fd00f7)) (q (w 0x22cc2ae802500b2 0x41a188c510ea 0x10c11140258006 0x23f42ae8c470022) (w 0x21d44628025029a 0x9600180011166 0x186c02cc11d0ea5 0xf3c0e440d38e42))) (q (q (w 0x286443982030aca 0x3660ee802d19aa 0x36405b80c301a5 0x10b43b3801103ba) (w 0x34e433887910d6 0x6621680190bc9 0xcac00c8c850e1d 0x29ec37f8511065a)) (q (w 0x15744a186bb125a 0x29f4059801081b3 0x3f42ae83cf188e 0x37605280108167) (w 0x2dc059802d1201 0x22dc46b842d01b2 0x190206cc8eb108a 0x24b42168767092e))))) (q (q (q (q (w 0x1a453240eb9286 0x23441b18de30412 0x4f474f853f0a2a 0x30c12d40ed81fa) (w 0x264446882f9005a 0x3ac0768011188e 0x1adc4968ac70dfe 0x34c06c855d1286)) (q (w 0x19741268d9a81d7 0x80c6b98549039e 0x5cc50c89030652 0x77402180a719aa) (w 0x10b43b380b30022 0xd8a059c02d01fa 0xb405988d100f6 0x157409e80eb016e))) (q (q (w 0x34c06c801701fa 0xbe4139805e80f7 0x77406187d91b36 0x137c183406d80da) (w 0x18f417b85290382 0x1d9c4c88433086e 0xcb4195806d0022 0x1d1c06685110f6a)) (q (w 0x1b641a88ab0dfe 0x27c15782430dd9 0x4413f86f1070e 0x2dc01688b1014a) (w 0x24d44a18053001a 0x22a4036892d12d6 0x34c06c807b106a 0xbe402c850c801b)))) (q (q (q (w 0x16646487db1aa6 0x14c177837514dd 0x16406180a519aa 0x15945db405983ba) (w 0x335450c80530406 0x77402c80b7014a 0x22ec1df87670022 0x400688a71192)) (q (w 0x106a006c0250006 0x14f425c84b302fa 0x16607782190342 0x2b1c599853f1d3d) (w 0x1ebc02c81430d6e 0x21cc1e784230862 0x1b6330887b029a 0x1ee177839f0e41))) (q (q (w 0x104456980530ced 0x1ec08e872b0efa 0x774330887b00da 0xf3c00b8001004a) (w 0xc006814d10e6 0xe640b1872080db 0x3dd413f86c114de 0x9409e806d0022)) (q (w 0x340a68873079e 0x394185406d8006 0x28641018d730aca 0x1ee0ee8cd502e6) (w 0x1ebc25180590ba1 0x18fc21184310732 0x28439587410822 0x1ec0088f7504fe)))))))) (q (q (q (q (q (q (q (w 0x5c1e7806d016e 0x4f4436883110e6 0x340a68001004a 0x19dc02f40598006) (w 0x30c07a806905f2 0x1d545f4807b0f92 0x7740218661121e 0x340a680250002)) (q (w 0x10e02c80fd0006 0x313c72886611759 0x10c008827f00c6 0x534012892d0dfe) (w 0x10e02c8003001a 0x24d44a180b50021 0x10e02c8043172a 0x4202cc33101a1))) (q (q (w 0xc5405b821100f6 0x1bfc496896b1286 0x1cbc45880590a22 0x409e804310ce) (w 0xc006814d004a 0x366c13982648087 0x198446583310b5e 0x230c464886903ba)) (q (w 0x25c5504059829a 0x4413f80630422 0x229c43488c300b2 0x340a680250086) (w 0x2dc013400d8006 0x108c38e8b6300a6 0x23f403b87770022 0xe8c25286430a2a)))) (q (q (q (w 0x21d41a188d300fa 0x108c52f40258aba 0x10e00880278ece 0x21e443583a300ee) (w 0x17e102807c80b3 0x3400180010a2a 0x9fc040899080d3 0xcac03b80111e62)) (q (w 0x1b8c37f8511065a 0x23ac2ae86bb125a 0x1fc4cf406d908a 0x16446b806d035a) (w 0x4001800d004a 0x1ffa036c069027a 0xcbc01c802f0272 0x14c6638ad50652))) (q (q (w 0x1e0c38e82110912 0x1d9c22e82fb11a2 0x1ddc008842304fe 0x1a4036807d00ee) (w 0x4f4012805901fa 0x3400180010aba 0x14c38e8010804b 0x21d447e818100ee)) (q (w 0xc72017c14d0aba 0x9fc53781d1016e 0x14c00887210c76 0x1f40c080770972) (w 0x16619882488073 0x14c05b80a51e61 0x24d44a18069862a 0x144437f892d12d6))))) (q (q (q (q (w 0x1212036c0fd00b2 0x4407a827f05f2 0x60403b84b900a6 0xe407e806d00fa) (w 0x4012814d005e 0x33e2012c00d0006 0xf840508a0d0ed6 0x22ec0c084b300a6)) (q (w 0x4413f82110086 0x14fc28a88c300ee 0x231403e83a30c86 0x20dc45e88691192) (w 0x340018001004a 0x143406187e8801b 0x5343a3802d1106 0x311c5ca8889125a))) (q (q (w 0x218c440855d02fe 0x222c447800310fe 0x1c6a012c001001a 0x156420f8883016e) (w 0x222438e80530302 0xe8c02f84a50a2a 0xc0bf855d00fa 0x3443181971102)) (q (w 0x600e80250002 0xcbc00483330021 0xf7c008400381e6 0x16141d0875314c6) (w 0x35c426e847f0a56 0x235c21780031016 0x23dc475884510f2 0xe000862b0f96)))) (q (q (q (w 0x1374006c6f90b4d 0x960198d7107ce 0xbe21284ed0a55 0x19f4019c3b907a1) (w 0x114201cc02f05e2 0x664027861d1e56 0x3c415c8ddb0087 0x9401c87eb0d7a)) (q (w 0x9d448783311866 0x1d1c187865f04f2 0x24b450e86e30dfe 0x211447586b70d76) (w 0x293a027c0ef0022 0xbd417881d51942 0xbc1fa83d080bf 0x17c619870713ce))) (q (q (w 0x2e41bf82430d9e 0x2c202fc3310176 0x946b8879f13ce 0xf6c1cb40258052) (w 0x2bc00f80e70cb2 0x10c6ed894705fe 0x4c5278273004a 0x1fac0dc80f10332)) (q (w 0x197c487833100be 0x202c0278147016e 0x157407780f301f2 0x4442288eb0f96) (w 0x1af200fc62b16ba 0x9d415680258072 0x313c619831304f2 0x1d1c32f890f0662)))))) (q (q (q (q (q (w 0x1adc4968a010dfe 0x23ac3e5801f028a 0x18ac5ae8011108a 0x235c5ae801100c6) (w 0x431587cb10f2 0x1dcc00c40038006 0x202c2828d708033 0x3cc184401f865e)) (q (w 0x11cc1fb83ab059e 0x179400d850d0762 0x1c1c4b58a7b13ce 0x14443c586ff0e0a) (w 0x19142c884c3003e 0x7e483842d11d6 0xa2c008808f0f8d 0x18ac483801f04fe))) (q (q (w 0x1f2c0f680030002 0x7c001866a803f 0x7e04880108007 0x2001c00318d1) (w 0x1aa2014c0030196 0x14545aa87a50c06 0xa4001866b0002 0x1bfc02880188007)) (q (w 0xa60778cc68033 0xa027c6810001 0x13c2fd80010016 0x3cc04a85108007) (w 0xe8440581a70942 0x437484fb09f2 0x24b47ae405190f2 0x4428880630dfe)))) (q (q (q (w 0xc44058a65065e 0x14426c8d71006e 0x400183e710f2 0x1bfc03184aa806f) (w 0xcc405385110022 0x134c48780ef092a 0xdc0d2866109b2 0x21e41f38665120e)) (q (w 0x18ac0008003116e 0x17ec0018055009e 0xf1a001c01d009e 0x115201bc543187a) (w 0x3cc2fb80091e62 0x18ac487880b00de 0xdc0d38009827a 0x1374001800103da))) (q (q (w 0x3d7412c89c6806f 0x202c1d080f30472 0x1f2c475884511ae 0x1a94487404f8c56) (w 0x2404405842d078e 0x1f2c559804f11ae 0x150c01b81ed0c56 0xde00084dd0006)) (q (w 0x42027c0030321 0x243c1d0838b04b2 0x2acc47588d71202 0x13c0f685430c56) (w 0x401b850508fe 0xde09e828d0006 0x18ac0048fa911ad 0xc0f6865f034e))))) (q (q (q (q (w 0x135c0fa81f88013 0x401b8009021a 0x260018543187a 0x25ac7ae80691689) (w 0xcbc28886ff125a 0x97201bc87901e6 0x18c13f801912a2 0x21e446b89071e62)) (q (w 0x18ac0088845116e 0xc2a1855d0122 0x262fd801d0012 0x24027c00b0001) (w 0xa54217822e8013 0x14a2028c8b70f8e 0xe1432582db08ea 0x1d4c3d086c90dba))) (q (q (w 0x10a421282750146 0x3cc4031822f1542 0xcc40288b5d0022 0x1574234865f121e) (w 0x22dc46b887911d6 0x4f414f80010012 0x141426740518006 0xdc405866b00bf)) (q (w 0x240008051120e 0x2c001813d053e 0x13c460a40378002 0x197c3fa887b034e) (w 0x1d4a028c86b006e 0x3e842948a650092 0x30c26e878d006a 0x15ec300805d016e)))) (q (q (q (w 0x14443384c3140a 0x12643580010012 0x3dd4008878d14c9 0x4f4234822f00a6) (w 0x12443a842d10ce 0x4004886710d6 0x18407985728093 0x14a2028c7e105de)) (q (w 0x1d1c1b4863d0346 0x44776892d0dfe 0xdc32f81a700a2 0x400484690092) (w 0x89c02881ee80d3 0x1a44588d1f0b9e 0x1240048003027a 0x1d1c04287d280d3))) (q (q (w 0x51456d892d0796 0x69c053801100c6 0x3bc5cc80490cbe 0x2dc25183990c02) (w 0x24000846900d2 0xfa42df8d8280db 0xe5c3b68d230a82 0x1b0c55d89e70e16)) (q (w 0x1bdc13a8c950fb2 0xbdc17c82f30dea 0x8442978315198e 0x1fec2e780a70022) (w 0x1b445588351162 0x1e743008b9901de 0xc2ae8069016e 0x11a42ed8049006e))))))) (q (q (q (q (q (q (w 0x1802034c0090002 0x73418580c3021a 0x1b623487e11ae6 0x2dc2528b1d1dd9) (w 0x13fc2818aeb0d52 0x11a459684dd08fe 0x137422388b880df 0x1bc086805d06e6)) (q (w 0xdc034806d0022 0x2400084690092 0x860108050806f 0x443d186631511) (w 0x4f43ff80f30042 0x74476a40218662 0xe845758571016e 0x11fc3d182110b0a))) (q (q (w 0x840368b2d0022 0xdc468865f11b2 0x4001813d08d2 0x1aa2010c0490012) (w 0x14041e384fd076e 0x77401bc469165a 0x3d7426e823880a3 0x238c4038d21165a)) (q (w 0x18c117842d1082 0x9fc6634069827a 0x347c2e788b30422 0x17c09e80691162) (w 0x4028801108d2 0x124004866b0006 0x3bc300405f8042 0x9fc29a875b016e)))) (q (q (q (w 0x1a609e87a30422 0x1a400880510cd5 0x8402f88d111a6 0x2400180010092) (w 0x15344204021803a 0x2c01040498362 0x189c3fb40218002 0x2432f806f034e)) (q (w 0x218c10888830002 0x34ac43f80031112 0x146010817f027a 0x2402881790079) (w 0x34ac43f88830002 0x74010817f027a 0x2a82004c0010016 0x3cc4031827f00b2))) (q (q (w 0x199448380910022 0x150c31587cb10f2 0xe2fd80030012 0x400185510011) (w 0x1e72000c04f003a 0x1a443e940038972 0x8627287348013 0x38201ec001040d)) (q (w 0x26d2027c7330e52 0x3f42e940518002 0x17e21d82b680b3 0x233a034c0010b69) (w 0x4316866102b2 0xacc5bb406d80d2 0x1a4036854a80df 0xa6c09f40698002))))) (q (q (q (q (w 0x33c03182950022 0x2324322866511ae 0xa1c10a406d881a 0x313c73082bb0506) (w 0x24b450086ff0682 0x24e44a182270d6e 0x46203dc0fd0662 0x202c16882d30342)) (q (w 0x117c4238c131336 0x333c39f82291bb6 0x4410e81931dde 0x14640a28b9500a6) (w 0x19ec3e3807b016e 0x4f403689070b16 0xcc447585910002 0x21e446480fd00d2))) (q (q (w 0x5e01e840d002e 0x30cc627809f0251 0x280437f8341062a 0x3f419886b7125a) (w 0x14ac2118ad680db 0x61c11680870e92 0x1fe464864511ae 0x20643c83310cca)) (q (w 0x1fc042c5c116f5 0x2dc036814500a6 0x22dc040890700f6 0x23ac01e8591002e) (w 0x21e419888c901fa 0xfba00bc00100d2 0x259203fc9b501fa 0xfbc040c33103ce)))) (q (q (q (w 0x2464da8665011f 0x18c49080c10289 0xf2c6768264812b 0x14c11484cd108e) (w 0x333c0a2873f08be 0x1ec05b806d0326 0x1644490862d11b6 0x4431688c10662)) (q (w 0x26d41988091012a 0x1a400b807f081a 0x2dea04ac001007a 0x1b42e0814500a6) (w 0x3efc46d807b016e 0xfbc2c889210c5a 0x2544da8091011e 0x5c034800100fe))) (q (q (w 0x4f40034017807a 0x18dc42986b6800f 0x1b619889391286 0x15dc39f88390b0d) (w 0x16bc03680b70326 0xcc432286651242 0x2a3a036c62d1182 0x1efc008806b0282)) (q (w 0x994139828b04fe 0x3efc33289210b5e 0x18b4460808100da 0xcc42a285a9000e) (w 0x1a4000805100b2 0x902003c03d002e 0x5e40584ff07ce 0x29dc467804f10bd)))))) (q (q (q (q (q (w 0x17400b81590c5a 0x3cc07784690af6 0x1c01e86450002 0x5e0348051027a) (w 0xaec0f582310049 0x1bfc3a38313189e 0x89c35b892d1402 0x23ac19881430ae6)) (q (w 0x2dc667404f908a 0x13e234840d009e 0x13e027800b116d 0x15143088ba5103d) (w 0xc4c15581d90a16 0x1662348a01143a 0x22da02ec40d199d 0x1e740d2805d0012))) (q (q (w 0x16435b8143016e 0x11a4198804f11ae 0x2dc001825a8013 0x1adc619814305f2) (w 0x56446780590e02 0x5c00483310c5a 0x1a401e800100a2 0x2e442364003800e)) (q (w 0x24b452b87470992 0xc7a003c4e30d6e 0x73a004c397159a 0xb9c17582b303ae) (w 0x11a45758622802f 0x4001899c807b 0x24c0504001803a 0x1afc16e40038dce)))) (q (q (q (w 0x13e3a38a530ea6 0x1461e489ff0241 0x1f7a02cc10d03e9 0x1765fa84e70bee) (w 0x12742508463037d 0x15d47684069872e 0x97c68b872d03a2 0xe5c14c800880db)) (q (w 0x3b1a004c31f073a 0x1ee074828100b6 0x21e44878bff1191 0x2060eb801080ff) (w 0x42047c26b0021 0x894008409184e2 0x25e0ee8010812b 0x4203cc0790021))) (q (q (w 0x95c30f409f97c2 0x2964d580108147 0x42053ce2d0021 0x175c00840af9d3e) (w 0x2ce2af80108163 0x4205ac3d30021 0x22400840c193c2 0x32e09080108113)) (q (w 0x42066ce1d0021 0x95c3e840cf8af2 0x34e3c9801081a3 0x4206cc2570809) (w 0x95c15f40e190ae 0x39e3ba801081cb 0x42074c1f30021 0x95c0f140eb84c6))))) (q (q (q (q (w 0x3ce375801081db 0x4207aca3d0021 0xb2c00840f98436 0x3f6221801081f7) (w 0x4207fcac30021 0x5c008407380e6 0x1de03b8010802f 0x356a008c0510021)) (q (w 0x172028c43100b6 0x208c004405d8bea 0x1c1c4f38ee68013 0x41e01f80008203) (w 0x4262d7833b0759 0x2232086c2811769 0x37a087c03f0002 0x3e406540df80ee))) (q (q (w 0xfc00089688197 0x3142e0856281f3 0x46606f820701f2 0x15608c805501bd) (w 0x9cc3c781491db1 0x20b419a833104ca 0x20ac40988270cc2 0x25c06f803f0002)) (q (w 0x15602a811902fe 0x3fc70f853b0181 0x25c02a80790122 0x15600e811901be) (w 0x362c01f80010395 0x24602a803f0002 0x2cc0e780470195 0x2240d740b380aa)))) (q (q (q (w 0x26bc3e2815701fa 0x19940598079018a 0x81c0488055007e 0xfc4ce405580ee) (w 0x252c062808480ef 0x1d410380f90096 0x165c663407981f2 0x3145bf80ef020a)) (q (w 0x24844da827f0422 0x1e403b85a901f2 0x6ba03bc01d00aa 0x55c226843f0012) (w 0x1d42b181050cca 0xfc10380c516fe 0x209a004c0f900ee 0x297a013c3a3004e))) (q (q (w 0x9c40e841b087a 0x9e41583a300fa 0x197c4168d85088d 0x2054013882b0016) (w 0xfc00080091026 0x1540138d8b00aa 0xfc00088150012 0x3143104027803a)) (q (w 0x422004c0270012 0x3145a440278582 0xfc000881480ab 0x97c775841280eb) (w 0x2064216855680ef 0x56203cc827103a 0x440e882b003e 0x155c0878543007e))))))))) (q (q (q (q (q (q (q (q (w 0x2064413881d085a 0x2401f80750002 0x1bc00887a8803f 0x12bc20e805f10ee) (w 0xfc40a863d0c72 0x9a2008c8271056 0x14c3848a7b0cee 0x14343c887530e9a)) (q (w 0x205401b83450022 0x20ac4b480f3007e 0x2064413881d085a 0x41c004810f003e) (w 0x1ae2008c03f0cd6 0x205200fc4dd099e 0xfc008810700f2 0x44c07a40118012))) (q (q (w 0x189404b804d018a 0x4401bc009018a 0x44c72e89ae809b 0x8dc2b5861880bf) (w 0x19ac02f80c50c4a 0x189202fc011007e 0x17c7b1854d03a2 0x211413f801912a2)) (q (w 0x17ec103862f10f2 0x13401f87cb0c56 0x13600880c50012 0x17e00488af10cd) (w 0x3c2402f85cf198d 0x1be004803f10ce 0xa9a03ac3eb17bd 0x102406a407981aa)))) (q (q (q (w 0x216062805300ce 0x136634804d1565 0x372044c0c501f9 0x31402580918776) (w 0x3062348cce8167 0x302059c0b30021 0x6140a840c1818a 0x1e743ea888112da)) (q (w 0xb444484a5095e 0x1cdc44040cb818a 0x4343d8847702a2 0x32c28687530dce) (w 0x223c062802d1112 0x2401f886310fe 0x173c01486008197 0x1d9c362847700de))) (q (q (w 0xfc43388b700be 0x314016827f0012 0x13400880b30196 0x7a41d440298096) (w 0x254474b854d008a 0x1c3c7b180190da6 0x10b43b38879108a 0x9fc062802d0052)) (q (w 0x2cc02680110196 0x11ea00cc04b0aba 0x54423b84091dee 0xfc004887f10c6) (w 0x11606280908053 0x11ea02fc0191241 0x11dc362840902ea 0x3db41e78021100e))))) (q (q (q (q (w 0x5ec01688c511fa 0x21d401f888b018a 0x13402f80091166 0x6605980110032) (w 0x252a02fc11304ed 0x11400840918032 0x163466440b38122 0x84407284770ffe)) (q (w 0x3140bd802d11a2 0xde2065c8d304fe 0x37613f8c4f0ec6 0x7444b581d305c9) (w 0x6f416186ff05de 0x37e108827f1cc2 0x220c04880cb0165 0x44026801910d6))) (q (q (w 0x302008c009007e 0x6607c82070012 0xc2a026c18b01c1 0x20405682e702aa) (w 0x2a405a85651816 0x198466783bb013e 0x3140528009007e 0x2463a5811a8103)) (q (w 0x1184048866100e5 0x29402680810b52 0x267449089b5018a 0x44004803f1f7e) (w 0x13600c80f9040e 0x2282039c19501c5 0x1e7401e84b30a8a 0x25b201ec469018a)))) (q (q (q (w 0x3e400880818316 0x18b403d87c68123 0xc4c6868a4e80f7 0x1ec3df8b8700b6) (w 0x398437f895112d6 0x9fc5c280910b2e 0x24844da80c5007a 0xfc1038fbf133a)) (q (w 0x3e402680090022 0x22040a6808a807b 0x42026c47700e6 0x104203dc03d029a) (w 0x10c402d80d50e56 0x9fc00488670f5e 0xcc419a82648117 0x1984291882d04e6))) (q (q (w 0x204c40a8da5012e 0x4008882b104e 0xf2048c03d007e 0x283a048c091008a) (w 0x1544715881b01ba 0x204c40a88190c56 0x44004882b104e 0x24401f8001007a)) (q (w 0x5340148888813f 0x1ec4218817b1102 0x218c43f85fb009a 0x24404f8009007e) (w 0x202a014c011007a 0x136039847700fe 0x13447b898500d9 0x294c4fd8a1d14f6)))))) (q (q (q (q (q (w 0x1c04382895112d6 0x9fc4878c4f0dfe 0x18ac43c80090f96 0x2e14045404d8cc2) (w 0x21a40a68873079e 0x24433817b018a 0xa4026807a80db 0x4401e8091013e)) (q (w 0x445c2809e80e7 0x74457a831280f7 0x16c37f8a4f12d6 0x230c1978cdb01ee) (w 0xb0a03fc8050f82 0x84413f80df0362 0x1ff421888508117 0x1fc045832f0f4e))) (q (q (w 0x314040827f00de 0xf42ae801102f6 0x134036807300f6 0x24401e80110052) (w 0xcc41114029813e 0x10240ba8f6d1542 0x21d45598b85029a 0x24404f80291116)) (q (w 0xf40088009007e 0xa632f8011803a 0xf601f80011c4d 0x20b4198801f1829) (w 0x207440a88131056 0xf432f803f0002 0x42000c0110cca 0x74000401f8cca)))) (q (q (q (w 0xce01780328003 0x17a01bc0370001 0x17ea01ec001018a 0x314312404d807e) (w 0xcc413e8a4f03a2 0x21e448787c7130a 0x197c02680090c56 0xdc01e80010022)) (q (w 0x202c02e85ec807b 0x4431588791192 0x1760008477007a 0x16c13e842f00f1) (w 0x8dc1cc807880b7 0x2614062827d085e 0x13431587cb11ee 0x401e80370012))) (q (q (w 0x3bd201bcc6900ba 0x199401b403d8422 0x201bc01d0022 0x224000405d88ee) (w 0x23ec24888c080db 0x329c464406f8c5a 0xa403787c7121e 0xfc4ce80091f7e)) (q (w 0x640368477136a 0x26c1fd40738002 0x1c3428e852b08da 0x1ac439f89e7023e) (w 0x202c46488850326 0x29fc03788eb121e 0x252c03985970052 0x3efc4ce89b5018a))))) (q (q (q (q (w 0xdc004803f0032 0x6600886650002 0x5ea014c27d10a1 0x2222037c001006e) (w 0xf3c039c0c5005a 0x1ec477b84e304aa 0x21fc44188811122 0xdc32f8009007e)) (q (w 0x17400080110032 0xb203cc06d00de 0xcc4063402d818a 0x2443388b71172) (w 0xf3c2718b0c80f7 0x21a4439887b0f5e 0x1f246dc802880ff 0x3be2014c8cb1206))) (q (q (w 0x1f1a01ecf4b007a 0xf460a88c9194e 0x1ec03f80290662 0x2b2c46840298012) (w 0x21ac45488d90f72 0x1b403c802d0052 0xdc32f800900ba 0x1bc00080110032)) (q (w 0xf602280008053 0x21fc440815100e5 0x4004803f10c6 0xdc0164045806e) (w 0x305443d40018002 0x2eb4010402d90f2 0x8640688cb0eaa 0x3054464888501b1)))) (q (q (q (w 0x1bbc03d802d0042 0x29fc01e80450002 0x197c0378029034e 0x4400c8009007e) (w 0xc34000c01d003e 0x4610980008013 0x200cc5dd0001 0x884000401f8562)) (q (w 0xa611580008043 0x2016c1170001 0x42c00040378222 0x1161908000807b) (w 0x202ec3250001 0xc9c000406d86a2 0x1ce004821680df 0x203cc0090205))) (q (q (w 0x254000407b856a 0x22610f800080ff 0x2045c5eb0001 0x311400040919762) (w 0x26e0518000812b 0x204fca970001 0x172c00040a38d1e 0x2b63798000814b)) (q (w 0x2059c6fd0001 0x1dbc00040b58e3e 0x31e2fe80008183 0x2065c79b0001) (w 0x290c00040a7814e 0x3763ee800081b3 0x206fc7e30001 0x45400040e18bbe))))))) (q (q (q (q (q (q (w 0x39639d800081c7 0x2079c7890001 0x3c00040f58c6a 0x3de28b8000801f) (w 0x2067c0cf0001 0x196c00040c98192 0x346068800081f3 0x207ec2470001)) (q (w 0xd2c00040d381a6 0x40e33a800081ff 0x2082c7790001 0x328c00040e781ce) (w 0x3a60748000820f 0x2075c0eb0001 0x3b400041098606 0x26004839081db))) (q (q (w 0x207dc0fb0001 0x17c400040238046 0x23604680008217 0x19aa000c0990001) (w 0x2cc55780f70162 0x2a410380df01a6 0x3ac61b4099807e 0x1ec056860d01ba)) (q (w 0x198404c8545040e 0x11461b837a8133 0x23414280de808b 0x25044ce408d8152) (w 0x29c00b80b712d2 0xca414482730496 0x151c01e80b300ca 0x3bc054803f155e)))) (q (q (q (w 0x18340224017811a 0x264103807b008b 0x3ec03f80170a8a 0x196271868c802f) (w 0x39a046c62b01d1 0x2bc046807b00fe 0x29c0f0408d802e 0x23c0678047019a)) (q (w 0x5c046809700fe 0x8d46778008802f 0x6cc02488328013 0x25445298076808f) (w 0x26441d486ff0aea 0x2c4c034404984fe 0x2600483ac80ef 0x1b640ea81bb00e5))) (q (q (w 0x129c31d82430da2 0x236106826080ff 0x13c00d84dd0121 0xe9c755401b885a) (w 0x11c03084c10706 0x3bc373810b00ee 0x2d043a980150796 0x1a6c286819d166e)) (q (w 0x118c00d84a5092a 0xfc00b842d02d2 0x235c00b80630aba 0x6e3158ab30f96) (w 0x2bc4405806d0129 0x18c216862b1192 0x6c63480170f96 0x6e01f866b1566))))) (q (q (q (q (w 0x27c0ed8021039d 0x11e17382ed00de 0xce419d81e50011 0x2744733853514de) (w 0x18c13f80a10efa 0x274009807e8013 0x9fc0318485151a 0x3cc19e8060809f)) (q (w 0xbac0e881db149e 0x2405b804f05de 0x18ac487884511d6 0xa42ae859104fe) (w 0x1343e58ab300c6 0x389c00d8661002e 0xec406b4009840e 0x179423985b103e2))) (q (q (w 0x124296852b11ce 0xc21687530efa 0x18ac48088eb11ae 0x1f2c2ae827f00c6) (w 0x2400b804d040e 0x9c31d40039566 0x3ca00dc27f149e 0x352013c4d90076)) (q (w 0x192201dc6bf00ae 0x143b086151686 0x10ac2138e6303d2 0x16bc343801b0c9e) (w 0x21144758661121e 0x18ac3be87a11202 0x1f2c13f80630076 0x2400b855d009a)))) (q (q (q (w 0x389c55982070006 0x9e401c88008007 0x1bfc3a3803304ea 0x1b340ea808c800b) (w 0x31e2004c279192a 0x1d4c384800905e2 0x27405d80b90066 0x1449681451dda)) (q (w 0x26002895100c6 0x6e04982431941 0x202c16286bd165d 0x376c06c80339f52) (w 0x1fac07880c301f2 0x9f413c800511ee 0x211401f85fb04ea 0x197c315890f11d6))) (q (q (w 0x24b437f86b7143a 0xcec0f280248073 0xdac12f80258582 0x1bfc3a3803906da) (w 0x17ec35d892d0dc6 0x243c4758845007e 0x98201cc65f0c56 0x6c36a801300e6)) (q (w 0x4e13a809d192a 0x6e26e8091030d 0x31c175856b0869 0x2a4c25282ef0942) (w 0x12630b83391842 0x10a432386150961 0xbc29585290b76 0x254450e89e7000a)))))) (q (q (q (q (q (w 0x4c39886e10dca 0x1613a82791942 0x1741e583290019 0x12841cc80290c7e) (w 0x1d4c3d08529094a 0x124002803b0e56 0x51405b80ef0036 0x176c2c880391dda)) (q (w 0xfc2fd801700c6 0x243c46b88eb108a 0x2322002c65f0c56 0x1b041e583cf0cb2) (w 0x129440584a10732 0x19f435e83d1165e 0x1d1c37f88eb108a 0x360318147125a))) (q (q (w 0x3ea40c3823b0085 0xae41628ddb09ba 0x287448788d7001a 0x51c49686ff0d6e) (w 0x363f5801700c6 0x3bc003802d1191 0x23dc3f580c3001a 0x9d413e82790012)) (q (w 0x211401f85fb0aba 0x197c48788d711d6 0x30f45b6862b1202 0x51c00180050a86) (w 0x29ba006c01700c6 0x3473389d1004a 0x18c0a3892d0e8e 0x211401f85fb002e)))) (q (q (q (w 0x18ac48788d711d6 0x1e2006c0030cbe 0x48a009c4e309e2 0x1c0430a86af0156) (w 0x67c5978cc50082 0x1a4070807907d2 0x19200dc0ef0986 0x18fc0ef8a53094a)) (q (w 0x73a012c063079e 0x232400d80f90112 0x2f400a8013004a 0x1a2c34c86a10d5a) (w 0x9d405b8ca10d7a 0x243f5827904fa 0x23ac422890f0aba 0x4e04e80171202))) (q (q (w 0x13747d48027030d 0x165431f401591ae 0x117c1cc82610bfe 0xbac24e84a103a2) (w 0x12943738a530efe 0x1e843cb82ef0576 0x543258a931842 0x3bc00986170672)) (q (w 0x243c46b801700c6 0xca009c0b71202 0x287437f806900b2 0x1c35b892d1192) (w 0x243f58013028a 0x18c2ae827504f2 0x235c4758845002e 0x2605b8901121e))))) (q (q (q (q (w 0xcf455085930c99 0x23241e586591016 0x12841cc80250c7e 0x235c00a8529094a) (w 0x1e843a9872b121e 0x2322009c0630076 0x3bc0168145000e 0x3405b80090026)) (q (w 0x150c4808b6d187a 0x17ec46b890f000a 0xc32f803f0c56 0xc332801700c6) (w 0xe71382070f96 0x1d4c28d806b11ed 0x36c03e803b094a 0x1c42fd88d704fe))) (q (q (w 0xfc00b862b1566 0x14c06d40058006 0xc1498003000a 0x11b44874005840e) (w 0x23da003c8d71192 0x1c3a983df1716 0x211401f85fb0cbe 0x18ac03e84a511d6)) (q (w 0x1400b800b0cca 0xfc12940038006 0x389c0018206800b 0x1e6478003803a) (w 0x1d4c46b842d00e9 0x21431587cb0e56 0xc00b80c5135e 0x1f2004cab3009a)))) (q (q (q (w 0x2c10380550fe6 0xc01b80030012 0x2a0449e4009803a 0x7c08483e70dae) (w 0x640628153008e 0x2e00480030cbe 0xda2006c65f0011 0x29417783050202)) (q (w 0x15ac194818f05d6 0x2ad401480f5006a 0x414023823700ce 0x21c32f80c5135e) (w 0x31a400580090006 0x3543d0864c8013 0x2c3413e8ef50b26 0x1f2c47b890f1202))) (q (q (w 0xca426e8c690c56 0x14c01a810901c6 0x3144d7810500be 0x240018017001a) (w 0x1f2c02d88f68013 0x8dc033839918d2 0x5c4d78105018a 0xdc00380090006)) (q (w 0x2601f801d0006 0xd408386510b4d 0xc4d7802901ea 0x2400180810012) (w 0x240402888c88017 0x17cc47b87cb1566 0x202432f80850e56 0x26bc01a8067020a)))))))) (q (q (q (q (q (w 0x241c2d783d4801b 0x240448788b70f8e 0x4e042877d0be6 0xbb41758af70149) (w 0x293c10381d116da 0x243c405827d067a 0x34009862b11ee 0x414107805300ce)) (q (w 0x2c2a180c5135e 0x1c00b80030012 0x74004800313c6 0xe0018037007e) (w 0x3fa003c65f0021 0x10740c140098006 0x3bc06f400b903a 0x18c25384850412))) (q (q (w 0x9fc001800f0016 0x18c093400d802e 0x3442d80d101ba 0xc007801704fe) (w 0xc041899d0022 0x2dc07780c8801b 0x3c00b8eed028a 0x3c00b80630006)) (q (w 0x198400640138006 0x73a006c65f0012 0x76c16c82fd1a4a 0x28c05a80dd0052) (w 0x560018515015a 0x8a00cc00d133a 0x7441af82610412 0x2d406e81c50386)))) (q (q (q (w 0x6e00b80030136 0xda400fc32901b9 0x1b8c37f801b05de 0x18c00986bb125a) (w 0x5400b8003001e 0x9e00a8968804b 0x340418019004a 0xbbc4c88010804b)) (q (w 0x24b437186ff0036 0x5c03180130d76 0x640138003001e 0x94332800d002a) (w 0x183c440400d803a 0x14b46ad8399094a 0x66001801708de 0x2e42e800b1975))) (q (q (w 0x5c03186050031 0x1aec3938003001e 0x2224009892d0e8e 0x20c00680199106) (w 0xbbc0e880b4804b 0x5c13f899104be 0xc00340278006 0x1bfc0128027000f)) (q (w 0x18c35d892d0dc6 0xc00780170026 0x2c00b40258106 0x20c001800f00f6) (w 0x2182005c025102a 0x14a43fb888109ba 0x223c2578d2308da 0x2c00088830faa))))) (w 0x4c49687470006 0x258106 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16912449650),(1,115),(2,15436873792),(3,2072688),(4,16980467943),(5,9335061420876147966104),(6,129205502460056),(7,933966),(8,16107061360),(9,19193397279),(10,16913359079),(11,46),(12,626468390303919067008206110751),(13,11142968454083390144526),(14,33),(15,933949),(16,15772000427),(17,11409793138),(18,67707446821755602193612831),(19,11807276356388348231694),(22,1794203),(27,1302683),(30,1286299),(31,193),(34,1135031362858074226),(37,16108011617),(48,1277980),(61,1466482),(65,1008911880251703329),(69,11141300338),(81,138553633218674),(90,12349390962),(96,1135035761307230322),(100,10335993970),(101,129205234147442),(110,1540210),(111,11409768562),(114,12684951709),(118,9298212981918604869679),(126,11610988658),(129,1302642),(187,1134992875655274557),(251,45338112846334656269336590),(256,8634062612682207576178),(306,309521583996838996413585424416),(480,53198934889711963091353740),(491,1032495794575179479080858001434),(526,711652310518538270),(566,12987070831177367224352),(668,131956832206960),(674,15705358563),(680,127008694296690),(702,109412398870107956041179215),(810,8855364983771751915550),(819,1135031363327901810),(860,9298167939323516395550),(881,3481903),(947,36574175444396339576037408),(966,14698242162),(1070,97860897415198),(1174,3383583),(1183,792352958149339777467081490464),(1204,15436333086),(1230,15436611648),(1257,123707943944256),(1379,3416427),(1398,4612122915974116999197),(1459,14497136793),(1546,37783396411922745173442592),(1548,4464548965583463874585),(1730,9298140884736309698590),(1780,12349489305),(1786,124806650757288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568892 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xc41eb83c10f6d 0x37c077802d0056 0x9840d580610412 0x2d406081d101ca) (w 0xdac177827304fa 0x1ec06e832906d2 0x24b437f86b70002 0x18c00986bb0dc6)) (q (w 0x20c001800f002e 0x96005800d004a 0x1e3419486b91831 0x2bb43f7802301ba) (w 0x1ec42e882b083a 0x20743e680030002 0x2e0058025102a 0x112011c0030aa1))) (q (q (w 0x15f42cd853f0412 0x22044e983cf0b5e 0x1984000899d0046 0xc007807b1112) (w 0x4c35b8ac70016 0x8e40a800d003a 0x24b437186ff004d 0x5c00980630d76)) (q (w 0x992012c003001e 0x42d7882b003e 0x9fc01288250cc2 0x7433280110046) (w 0x2c0068003002e 0x3a005c0030206 0xfc001800b081a 0x36012899c8017)))) (q (q (q (w 0x14e4006804b1039 0x12004c66b0012 0x3f401085c5127e 0xc1417f80a31bea) (w 0x1b8c37f801b05de 0x4c03186bb125a 0x54007800b002e 0x25a400480030cbe)) (q (w 0x1984004865f002a 0x94449f899c800b 0x37d407e80210196 0xbbc18282ff0146) (w 0x24b437186ff0036 0x2c00980630d76 0x5400b8003001e 0x74002801512d2))) (q (q (w 0x3c2068018800b 0x9400340098006 0x22a003c0050012 0x1ec00580c30402) (w 0x30c0fb40098006 0x220423683cf09c6 0xda2006c8831112 0x324177803d02ee)) (q (w 0x1ec00580c31bd2 0x4004800d0006 0x24b437f8747000e 0x14005801300c6) (w 0x1e00b8003001e 0x197c41386550ecd 0xc007840d1056 0x7c60a400d802e))))) (q (q (w 0x2400680011b0a 0x1c40a881d1056 0x600e80050006 0x2d9c045856b0145) (w 0x12e40618de90cc2 0x4001807b0016 0x198433380ec800f 0x403d80070a8a)) (q (w 0x60018017000a 0x405f80370191 0x1f800b0006 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  intro h55 h59 h69 h91 h95 h107 h123 h124 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568892 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1010 82),(R u98 Z1943 98),Z2946⟩,⟨⟨Z389,Z4069,Z389,Z389⟩,Z1192,(R u98 Z2151 98),Z3337⟩,⟨⟨(R Z639 u5 5),(R Z4160 u124 124),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u91 Z1425 91),Z2363,Z3615⟩,⟨Z796,(R u34 (R u1 Z1668 1) 34),Z2670,Z3842⟩⟩,⟨⟨⟨Z186,Z3974,Z186,Z186⟩,Z1058,(R (R Z2010 u111 111) u119 119),Z2997⟩,⟨⟨(R u1 Z421 1),Z4097,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3428⟩,⟨Z695,(R (R Z1495 u95 95) u125 125),Z2435,Z3670⟩,⟨Z818,(R u107 Z1780 107),Z2736,Z3879⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4009,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1100,Z2041,Z3091⟩,⟨⟨(R u107 Z545 107),Z4127,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u18 Z1299 18),(R Z2275 u124 124),Z3488⟩,⟨Z735,Z1527,Z2512,Z3741⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2781,Z3913⟩⟩,⟨⟨⟨Z319,Z4033,Z319,Z319⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z611,Z4144,Z611,Z611⟩,(R u91 Z1375 91),Z2331,Z3538⟩,⟨Z780,Z1606,(R u59 Z2603 59),Z3800⟩,⟨Z970,Z1892,(R (R Z2881 u55 55) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3958,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1023,(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z399,Z4074,Z399,Z399⟩,Z1201,(R u98 Z2158 98),Z3352⟩,⟨⟨Z648,Z4164,Z648,Z648⟩,Z1437,Z2368,Z3619⟩,⟨Z806,(R u34 Z1723 34),Z2683,Z3855⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3978,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u69 Z1065 69),Z2016,(R Z3017 u124 124)⟩,⟨⟨Z459,Z4105,Z459,Z459⟩,Z1234,Z2236,Z3439⟩,⟨Z713,Z1500,(R (R Z2458 u47 47) u64 64),Z3686⟩,⟨Z825,(R u34 Z1803 34),(R Z2751 u125 125),Z3897⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4019,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1109 82),Z2045,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z568,(R Z4131 u124 124),Z568,Z568⟩,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3495⟩,⟨(R (R Z750 u31 31) u47 47),Z1532,(R (R Z2539 u81 81) u97 97),Z3759⟩,⟨(R u82 Z910 82),Z1850,Z2788,Z3917⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4055,(R u69 Z329 69),(R u69 Z329 69)⟩,(R Z1176 u95 95),(R u107 Z2102 107),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z615,Z4148,Z615,Z615⟩,(R (R u91 Z1391 91) u123 123),Z2341,Z3553⟩,⟨Z784,(R (R Z1629 u31 31) u64 64),Z2630,Z3808⟩,⟨(R u18 Z974 18),Z1905,(R u128 Z2899 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3963,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R (R Z1982 u47 47) u55 55),Z2965⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,Z1212,Z2166,Z3395⟩,⟨(R u69 Z658 69),(R (R Z1469 u31 31) u61 61),Z2374,Z3635⟩,⟨Z810,(R u98 Z1737 98),Z2700,Z3861⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3985,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1077 18),Z2021,(R u59 (R (R Z3042 u27 27) u43 43) 59)⟩,⟨⟨Z498,Z4109,Z498,Z498⟩,(R u91 Z1262 91),(R Z2247 u43 43),Z3456⟩,⟨Z718,Z1504,(R u128 Z2473 128),Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2756,Z3903⟩⟩,⟨⟨⟨Z288,Z4025,Z288,Z288⟩,(R u82 Z1120 82),Z2053,(R u128 Z3215 128)⟩,⟨⟨Z588,Z4136,Z588,Z588⟩,(R u82 Z1325 82),Z2309,Z3505⟩,⟨(R Z772 u111 111),Z1536,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z917,(R Z1874 u5 5),Z2795,Z3922⟩⟩,⟨⟨⟨Z336,Z4059,Z336,Z336⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3319⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,Z1406,Z2345,Z3589⟩,⟨Z788,(R u128 Z1647 128),(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R Z2908 u119 119),Z3941⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z3969,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1051,(R (R Z2005 u111 111) u119 119),Z2977⟩,⟨⟨(R u1 Z411 1),Z4088,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1216,(R u107 Z2211 107),Z3418⟩,⟨(R Z667 u73 73),Z1479,Z2378,Z3642⟩,⟨Z814,Z1746,(R (R Z2722 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3999,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1088 18),Z2029,(R u59 Z3079 59)⟩,⟨⟨Z513,Z4113,Z513,Z513⟩,Z1288,(R u107 Z2256 107),Z3463⟩,⟨Z722,Z1513,(R u128 Z2480 128),Z3733⟩,⟨(R u18 Z887 18),(R u98 Z1828 98),Z2768,Z3909⟩⟩,⟨⟨⟨Z309,Z4029,Z309,Z309⟩,Z1132,Z2058,(R u128 Z3219 128)⟩,⟨⟨Z600,Z4140,Z600,Z600⟩,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨(R (R Z776 u95 95) u111 111),Z1546,(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨Z950,(R u69 Z1882 69),Z2805,Z3928⟩⟩,⟨⟨⟨Z346,(R Z4063 u124 124),Z346,Z346⟩,Z1187,(R u34 Z2135 34),Z3325⟩,⟨⟨Z630,(R Z4156 u124 124),Z630,Z630⟩,Z1413,Z2358,Z3596⟩,⟨Z792,(R u128 Z1652 128),Z2653,Z3830⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2922,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3955,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1011 82),(R u98 Z1944 98),Z2947⟩,⟨⟨Z391,Z4070,Z391,Z391⟩,Z1197,(R u98 Z2152 98),Z3339⟩,⟨⟨(R Z643 u5 5),Z4161,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1426 91),Z2364,Z3616⟩,⟨Z797,(R u34 (R u1 Z1669 1) 34),Z2671,Z3848⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3975,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u69 Z1059 69),Z2011,Z2998⟩,⟨⟨(R u1 Z423 1),(R Z4099 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3432⟩,⟨Z697,(R (R Z1496 u95 95) u125 125),Z2446,Z3680⟩,⟨Z819,(R u107 Z1789 107),(R (R Z2747 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4011,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u82 Z1103 82),Z2042,(R Z3097 u64 64)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4128,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u18 Z1302 18),Z2276,Z3489⟩,⟨(R (R Z747 u31 31) u47 47),Z1528,Z2525,Z3745⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2782,Z3914⟩⟩,⟨⟨⟨Z320,Z4050,Z320,Z320⟩,Z1156,(R u107 Z2091 107),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,(R u91 Z1381 91),Z2332,Z3540⟩,⟨Z781,Z1617,(R u59 Z2609 59),Z3801⟩,⟨(R u18 Z971 18),(R u69 Z1893 69),(R (R Z2883 u55 55) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3959 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z400,Z4075,Z400,Z400⟩,Z1202,(R u98 Z2160 98),Z3378⟩,⟨⟨(R u69 Z652 69),(R Z4165 u124 124),(R u69 Z652 69),(R u69 Z652 69)⟩,(R Z1446 u124 124),Z2369,Z3620⟩,⟨Z807,(R u34 (R Z1729 u2 2) 34),(R Z2694 u124 124),Z3856⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z3979 u124 124),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u69 Z1069 69),Z2017,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z483 u2 2),Z4106,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1235,Z2240,Z3445⟩,⟨Z715,Z1501,(R (R Z2459 u47 47) u64 64),Z3688⟩,⟨Z826,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4020,(R u69 Z281 69),(R u69 Z281 69)⟩,(R u82 Z1113 82),Z2046,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z574,Z4132,Z574,Z574⟩,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3496⟩,⟨Z752,Z1533,Z2541,Z3760⟩,⟨(R u82 Z912 82),Z1852,Z2789,Z3918⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4056,(R u69 Z330 69),(R u69 Z330 69)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z616,(R Z4149 u124 124),Z616,Z616⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2342,Z3559⟩,⟨Z785,(R (R Z1630 u31 31) u64 64),Z2636,Z3809⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R u128 Z2900 128),(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u5 5),(R (R Z1983 u47 47) u55 55),Z2966⟩,⟨⟨Z404,Z4079,Z404,Z404⟩,Z1213,(R u107 Z2198 107),Z3397⟩,⟨(R u69 Z659 69),(R (R Z1470 u31 31) u61 61),Z2375,Z3637⟩,⟨Z811,(R u98 Z1739 98),Z2710,Z3866⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3987,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1081 18),Z2025,(R u59 Z3073 59)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4110,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u91 Z1265 91),(R u107 Z2250 107),Z3458⟩,⟨Z719,Z1507,(R u128 Z2475 128),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),Z2757,Z3904⟩⟩,⟨⟨⟨Z300,Z4026,Z300,Z300⟩,(R u82 Z1121 82),Z2055,(R u128 Z3216 128)⟩,⟨⟨Z590,Z4137,Z590,Z590⟩,(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3506⟩,⟨(R (R Z773 u95 95) u111 111),Z1538,(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨Z924,(R Z1877 u5 5),Z2800,Z3924⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4060,(R u69 Z340 69),(R u69 Z340 69)⟩,Z1182,(R u34 Z2128 34),Z3320⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,Z1407,Z2354,Z3591⟩,⟨Z789,(R u128 Z1648 128),(R (R Z2646 u119 119) u123 123),Z3826⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z2912,Z3943⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z3971,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u69 Z1052 69),(R Z2006 u111 111),Z2978⟩,⟨⟨(R u1 Z415 1),Z4091,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1218,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3422⟩,⟨Z671,Z1481,Z2379,Z3644⟩,⟨Z815,(R Z1770 u43 43),(R (R Z2724 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4002,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1089 18),Z2031,(R u59 Z3080 59)⟩,⟨⟨Z517,Z4124,Z517,Z517⟩,(R u18 Z1290 18),(R u107 Z2258 107),Z3464⟩,⟨Z723,Z1515,(R u128 Z2481 128),Z3735⟩,⟨(R u18 Z890 18),(R u98 Z1829 98),Z2776,Z3910⟩⟩,⟨⟨⟨Z310,Z4030,Z310,Z310⟩,(R (R Z1151 u31 31) u55 55),Z2060,Z3222⟩,⟨⟨Z606,Z4141,Z606,Z606⟩,(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3525⟩,⟨Z777,Z1548,(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u91 Z952 91),Z1886,Z2859,Z3930⟩⟩,⟨⟨⟨Z353,Z4064,Z353,Z353⟩,Z1189,(R u34 Z2137 34),Z3327⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,(R Z1418 u27 27),Z2359,Z3604⟩,⟨Z793,(R Z1653 u95 95),Z2654,Z3831⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R u59 Z2927 59),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3956,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z2948⟩,⟨⟨Z392,Z4072,Z392,Z392⟩,Z1198,(R u98 Z2154 98),Z3341⟩,⟨⟨(R u69 Z646 69),Z4162,(R u69 Z646 69),(R u69 Z646 69)⟩,(R u91 Z1428 91),Z2365,Z3617⟩,⟨Z804,(R u34 Z1719 34),Z2679,Z3850⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3976,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u69 Z1063 69),Z2013,Z3001⟩,⟨⟨(R u1 Z424 1),Z4101,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1230,Z2223,Z3434⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),Z2448,Z3682⟩,⟨Z820,(R (R Z1795 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨(R u69 Z275 69),(R Z4013 u124 124),(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1107 82),Z2043,Z3177⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4129,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u18 Z1303 18),Z2285,Z3491⟩,⟨(R (R Z748 u31 31) u47 47),Z1529,(R (R Z2537 u81 81) u97 97),Z3756⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2783,Z3915⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4051,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1158,(R u107 Z2093 107),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2333,Z3542⟩,⟨Z782,Z1623,(R u59 Z2614 59),Z3803⟩,⟨(R u18 Z972 18),(R u69 Z1894 69),(R (R Z2884 u55 55) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z401,Z4076,Z401,Z401⟩,Z1210,(R u98 Z2161 98),Z3380⟩,⟨⟨(R u69 Z653 69),Z4166,(R u69 Z653 69),(R u69 Z653 69)⟩,Z1447,Z2370,Z3632⟩,⟨Z808,(R u98 Z1735 98),Z2696,Z3857⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3980,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R Z1071 u81 81),Z2019,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R Z484 u2 2),Z4107,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1242,Z2241,Z3447⟩,⟨Z716,Z1502,(R (R Z2460 u47 47) u64 64),Z3697⟩,⟨Z828,(R u34 Z1811 34),Z2753,Z3900⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4022,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1115 82),Z2047,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z575,Z4134,Z575,Z575⟩,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3498⟩,⟨Z755,Z1534,(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨(R u82 Z914 82),Z1854,Z2793,Z3919⟩⟩,⟨⟨⟨Z334,Z4057,Z334,Z334⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3317⟩,⟨⟨Z617,(R Z4150 u124 124),Z617,Z617⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2343,Z3560⟩,⟨Z786,(R (R Z1631 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),Z2901,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3966,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u5 5),(R (R Z1984 u47 47) u55 55),Z2971⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,Z1214,(R u107 Z2200 107),Z3399⟩,⟨Z660,(R (R Z1471 u31 31) u61 61),Z2376,Z3639⟩,⟨Z812,(R u98 Z1742 98),Z2719,Z3868⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3993,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1083 18),Z2026,(R u59 Z3074 59)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4111,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u91 Z1274 91),(R u107 Z2253 107),Z3460⟩,⟨Z720,Z1509,(R u128 Z2477 128),Z3726⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2762,Z3906⟩⟩,⟨⟨⟨Z307,Z4027,Z307,Z307⟩,Z1126,Z2056,(R u128 Z3217 128)⟩,⟨⟨Z591,Z4138,Z591,Z591⟩,(R u82 Z1329 82),(R Z2324 u111 111),Z3517⟩,⟨(R (R Z774 u95 95) u111 111),Z1540,(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨(R Z941 u27 27),Z1880,Z2801,Z3925⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4061,(R u69 Z341 69),(R u69 Z341 69)⟩,Z1184,(R u34 Z2131 34),Z3321⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,Z1411,Z2356,Z3594⟩,⟨Z790,(R u128 Z1650 128),Z2647,Z3827⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R u59 Z2915 59),Z3945⟩⟩⟩,⟨⟨⟨⟨Z184,Z3972,Z184,Z184⟩,Z1053,(R (R Z2008 u111 111) u119 119),Z2989⟩,⟨⟨(R u1 Z417 1),Z4093,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3424⟩,⟨Z680,Z1490,Z2380,Z3651⟩,⟨Z816,(R u107 Z1777 107),(R (R Z2726 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4005,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u18 Z1093 18),Z2039,(R u59 Z3081 59)⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z4125,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u18 Z1293 18),Z2262,Z3465⟩,⟨Z724,Z1516,(R Z2483 u111 111),Z3738⟩,⟨(R u18 Z891 18),(R u98 Z1836 98),Z2778,Z3911⟩⟩,⟨⟨⟨Z317,Z4031,Z317,Z317⟩,(R (R Z1153 u31 31) u55 55),Z2063,(R Z3228 u125 125)⟩,⟨⟨Z607,Z4142,Z607,Z607⟩,(R u91 Z1369 91),Z2329,Z3528⟩,⟨Z778,Z1551,Z2594,Z3794⟩,⟨(R u91 Z961 91),(R u69 Z1887 69),Z2878,Z3931⟩⟩,⟨⟨⟨Z377,Z4065,Z377,Z377⟩,Z1190,(R u98 Z2145 98),Z3328⟩,⟨⟨Z634,Z4158,Z634,Z634⟩,(R u91 Z1421 91),Z2361,Z3613⟩,⟨Z794,(R u34 (R u1 Z1663 1) 34),Z2664,Z3832⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R u59 Z2928 59),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3957,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1021,(R u98 Z1949 98),Z2958⟩,⟨⟨Z398,Z4073,Z398,Z398⟩,Z1200,(R u98 Z2157 98),Z3351⟩,⟨⟨Z647,(R Z4163 u124 124),Z647,Z647⟩,Z1432,Z2367,Z3618⟩,⟨Z805,(R u34 Z1720 34),Z2680,Z3854⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3977,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1064,Z2014,(R Z3015 u124 124)⟩,⟨⟨(R u1 Z426 1),Z4104,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1231,Z2235,Z3437⟩,⟨Z707,(R (R Z1499 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3684⟩,⟨Z821,Z1799,(R (R Z2750 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4018,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1108 82),Z2044,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3493⟩,⟨(R (R Z749 u31 31) u47 47),Z1530,(R (R Z2538 u81 81) u97 97),Z3758⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z2787,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4053,(R u69 Z328 69),(R u69 Z328 69)⟩,Z1161,Z2096,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z614,Z4147,Z614,Z614⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2339,Z3543⟩,⟨Z783,(R (R Z1628 u31 31) u64 64),Z2623,Z3806⟩,⟨(R u18 Z973 18),(R u69 Z1898 69),Z2897,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3961,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,(R (R Z1979 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z402,(R Z4077 u124 124),Z402,Z402⟩,Z1211,(R u98 Z2163 98),Z3382⟩,⟨⟨Z654,(R Z4167 u124 124),Z654,Z654⟩,Z1455,Z2371,Z3633⟩,⟨Z809,(R u98 Z1736 98),(R Z2699 u124 124),Z3860⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3981,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1076,Z2020,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,(R Z1259 u27 27),Z2242,Z3452⟩,⟨Z717,Z1503,(R Z2461 u64 64),Z3703⟩,⟨Z829,(R u34 Z1812 34),Z2755,Z3902⟩⟩,⟨⟨⟨Z287,Z4024,Z287,Z287⟩,(R u82 Z1119 82),Z2052,(R u128 Z3214 128)⟩,⟨⟨Z587,Z4135,Z587,Z587⟩,(R u82 Z1323 82),Z2307,Z3500⟩,⟨(R Z771 u95 95),Z1535,(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1866,Z2794,Z3920⟩⟩,⟨⟨⟨Z335,Z4058,Z335,Z335⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3318⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,Z1394,Z2344,Z3582⟩,⟨Z787,(R u128 Z1645 128),(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R u18 Z984 18),(R u34 Z1912 34),(R u128 Z2903 128),Z3940⟩⟩⟩,⟨⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R Z1048 u5 5),Z1985,Z2972⟩,⟨⟨(R u1 Z408 1),Z4085,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,(R u107 Z2205 107),Z3417⟩,⟨(R u69 Z664 69),(R (R Z1473 u31 31) u61 61),Z2377,Z3641⟩,⟨Z813,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z3997,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1087 18),Z2028,(R u59 Z3075 59)⟩,⟨⟨Z512,(R Z4112 u124 124),Z512,Z512⟩,(R (R Z1286 u73 73) u81 81),(R u107 Z2254 107),Z3462⟩,⟨Z721,Z1510,(R u128 Z2478 128),Z3730⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z2767,Z3908⟩⟩,⟨⟨⟨Z308,Z4028,Z308,Z308⟩,Z1129,Z2057,(R u128 Z3218 128)⟩,⟨⟨Z599,(R Z4139 u124 124),Z599,Z599⟩,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3521⟩,⟨(R (R Z775 u95 95) u111 111),Z1545,(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨(R u91 Z948 91),Z1881,Z2802,Z3926⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4062,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1186,(R u34 Z2132 34),Z3323⟩,⟨⟨Z628,Z4155,Z628,Z628⟩,Z1412,Z2357,Z3595⟩,⟨Z791,(R u128 Z1651 128),Z2652,Z3829⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R u59 Z2916 59),Z3946⟩⟩⟩,⟨⟨⟨⟨Z185,Z3973,Z185,Z185⟩,(R u69 Z1057 69),(R (R Z2009 u111 111) u119 119),Z2990⟩,⟨⟨(R u1 Z420 1),Z4095,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,(R (R u107 Z2220 107) u123 123),Z3427⟩,⟨Z694,(R Z1494 u95 95),Z2381,Z3661⟩,⟨Z817,Z1778,Z2733,Z3878⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4007,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u18 Z1094 18),Z2040,Z3085⟩,⟨⟨(R u91 Z544 91),Z4126,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u18 Z1297 18),Z2267,Z3467⟩,⟨Z726,Z1525,Z2488,Z3739⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z2779,Z3912⟩⟩,⟨⟨⟨Z318,(R Z4032 u124 124),Z318,Z318⟩,(R (R Z1154 u31 31) u55 55),Z2064,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z610,Z4143,Z610,Z610⟩,(R u91 Z1370 91),Z2330,Z3536⟩,⟨Z779,Z1552,(R u59 Z2602 59),Z3799⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1888 69),(R (R Z2880 u55 55) u64 64),Z3932⟩⟩,⟨⟨⟨Z378,Z4067,Z378,Z378⟩,Z1191,(R u98 Z2148 98),Z3335⟩,⟨⟨Z637,Z4159,Z637,Z637⟩,(R u91 Z1423 91),Z2362,Z3614⟩,⟨Z795,(R u34 (R u1 Z1666 1) 34),Z2665,Z3833⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),(R Z2937 u61 61),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
