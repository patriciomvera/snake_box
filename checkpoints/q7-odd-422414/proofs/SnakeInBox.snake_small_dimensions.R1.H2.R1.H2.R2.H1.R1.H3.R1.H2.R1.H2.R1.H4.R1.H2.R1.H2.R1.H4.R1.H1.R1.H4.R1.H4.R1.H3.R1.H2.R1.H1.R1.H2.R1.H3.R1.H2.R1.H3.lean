import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2394622 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524477583) (lf 14027399313) (lf 3178789)) (node (lf 96217938911371) (lf 4353710855362368126998) (lf 423388948615282762) (lf 10201022488)) (node (lf 252215324504653832) (lf 864795044384964764) (lf 136905372803273) (lf 933923)) (node (lf 30239724216359) (lf 15638012103) (lf 13724918087123332661300) (lf 13825294414))) (node (node (lf 10134560903) (lf 106114751783085) (lf 6241820755) (lf 3293509)) (node (lf 9731956873) (lf 66524816023607) (lf 6376087631) (lf 100066027552796)) (node (lf 50031738740763) (lf 576496490592534576) (lf 495454789460115498) (lf 11677876270)) (node (lf 8486322024707362447522) (lf 13826089098) (lf 2039929) (lf 933978))) (node (node (lf 9597722763) (lf 8855234388183685070992) (lf 4353854988144777674774) (lf 3178869)) (node (lf 14161240211) (lf 136902151184567) (lf 860261) (lf 100066161770526)) (node (lf 1302685) (lf 1876181) (lf 7449927759) (lf 548922)) (node (lf 1400875) (lf 61028197556295) (lf 136905574121656) (lf 16107044970))) (node (node (lf 918820095555379338) (lf 4094074931) (lf 14564384981) (lf 105562780467216)) (node (lf 100615985504407) (lf 279256166205571098) (lf 127558852821190) (lf 12215148598)) (node (lf 811043) (lf 127007486173319) (lf 132507057660081) (lf 12885770304)) (node (lf 7315365933) (lf 44535523123217) (lf 1056831) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 96768768688270) (lf 50033618231379) (lf 3309861)) (node (lf 113810124955783) (lf 101717107859607) (lf 1810525) (lf 10201284632)) (node (lf 12416393367) (lf 4362592287) (lf 9150666052579048063144) (lf 100067235512366)) (node (lf 56628540203047) (lf 15638012041) (lf 1117027413064843444) (lf 14362034262))) (node (node (lf 11208417415) (lf 97318524493969) (lf 14832804051) (lf 3342663)) (node (lf 14026940557) (lf 35737953542169) (lf 6375989279) (lf 113260167282716)) (node (lf 85772310036618) (lf 12953526449) (lf 16175177933) (lf 12214362166)) (node (lf 1384489) (lf 7315497035) (lf 66528305946681) (lf 868453))) (node (node (lf 13624270987) (lf 1466419) (lf 118211661586583) (lf 3342711)) (node (lf 46731190542357) (lf 136902151184565) (lf 1908965) (lf 113260301500446)) (node (lf 1581215) (lf 56630687899719) (lf 1974385) (lf 827450)) (node (lf 32438747488267) (lf 4058707078016750108686) (lf 2007277) (lf 136355548954736))) (node (node (lf 43431850270727) (lf 12416622771) (lf 16711885015) (lf 15369109520)) (node (lf 100615985488019) (lf 35738222026797) (lf 127558852591782) (lf 13825064995)) (node (lf 1859747) (lf 1035941177416278150) (lf 132506990543024) (lf 13825065027)) (node (lf 12685025453) (lf 12396716465226540220488) (lf 909407) (lf 12685025453)))) (node (node (node (lf 89070240874630) (lf 26941189365777) (lf 50033618214931) (lf 3162419)) (node (lf 7600770206283894702214) (lf 101167352135830) (lf 1810645) (lf 10201415704)) (node (lf 14564139161) (lf 4228309039) (lf 59930564976683) (lf 113261375242286)) (node (lf 100617059377319) (lf 58829979623499) (lf 8121147447) (lf 14362165334))) (node (node (lf 13745036271623) (lf 132503030849681) (lf 16443449557) (lf 3244381)) (node (lf 3025491222364862709779) (lf 66524279021593) (lf 1777873) (lf 15369207836)) (node (lf 270231922305826828) (lf 680003) (lf 1080994217999302828) (lf 12214640694)) (node (lf 11879653543) (lf 14832738507) (lf 4722911483303528431672) (lf 933989))) (node (node (lf 7453250302387237781643) (lf 32439284424723) (lf 118761685827734) (lf 3309953)) (node (lf 17044108140563) (lf 136901614182553) (lf 65427989127207) (lf 126454441230366)) (node (lf 1581213) (lf 56630687883271) (lf 70926084153425) (lf 16107044922)) (node (lf 90068884478223274941366282) (lf 114363102478534) (lf 1941693) (lf 90068884478223274941366282))) (node (node (lf 43433863667727) (lf 12685090997) (lf 16711885013) (lf 9664610320)) (node (lf 118208171532423) (lf 35738221912093) (lf 62129454243913) (lf 1335386)) (node (lf 1417385) (lf 5436416071) (lf 65428660052019) (lf 16107044931)) (node (lf 8707709976289488486540) (lf 14027448521) (lf 8658034801) (lf 8707709976289488486540)))) (node (node (node (lf 2617368583) (lf 62125695688721) (lf 117661972979858) (lf 3178821)) (node (lf 216182128902242312) (lf 1515577) (lf 1810589) (lf 86871887822876)) (node (lf 32437673631771) (lf 70922862567473) (lf 58830516477995) (lf 15369355310)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 7986798679) (lf 1876058))) (node (node (lf 900812294115631238) (lf 132504104607913) (lf 48934106587207) (lf 3342697)) (node (lf 10403111059) (lf 106115288719541) (lf 106993846205060452603936802) (lf 10469916700)) (node (lf 1302559) (lf 1745097) (lf 7584210991) (lf 131953610063926)) (node (lf 15637815465) (lf 15906611405) (lf 136905641238713) (lf 15435907174))) (node (node (lf 9887797121270329483274) (lf 92487031301390908245950482) (lf 48934106505241) (lf 10939924496)) (node (lf 47832447000599) (lf 9150449853405299277976) (lf 4353927054535982366758) (lf 136350046027806)) (node (lf 864778000343957648) (lf 113812943986823) (lf 4169459615997977296944) (lf 117660629778496)) (node (lf 95668988559498) (lf 113813011087502) (lf 134156258083004) (lf 95668988559498))) (node (node (lf 113809185431687) (lf 1499191) (lf 14564270233) (lf 10200834072)) (node (lf 7895918115861830975622) (lf 12953559213) (lf 132506789404873) (lf 868387)) (node (lf 1876141) (lf 5973352521) (lf 531488535422320690) (lf 13825163342)) (node (lf 4058562945784431853582) (lf 132505178595473) (lf 3162371) (lf 4058562945784431853582))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 16174948497) (lf 3195173)) (node (lf 113810124955787) (lf 4353710855362368028694) (lf 423388948615282714) (lf 105563317338136)) (node (lf 396330512580509704) (lf 4362592315) (lf 136905372803241) (lf 1335410)) (node (lf 56628003282983) (lf 14564335817) (lf 16712114389) (lf 131955220676686))) (node (node (lf 10134610055) (lf 97318524526737) (lf 7852433491) (lf 3342661)) (node (lf 11879456911) (lf 31339772715033) (lf 6376087583) (lf 10469457948)) (node (lf 87421711769739) (lf 106115557171377) (lf 1941613) (lf 136351119769646)) (node (lf 8486285992611741450374) (lf 1679437) (lf 70926621122665) (lf 16643981402))) (node (node (lf 13624254603) (lf 8855301943827497320592) (lf 4353854987594686316566) (lf 3277173)) (node (lf 14161436819) (lf 136901614297257) (lf 893029) (lf 10603675678)) (node (lf 1302681) (lf 125358554317000) (lf 7449927727) (lf 13825065018)) (node (lf 32438747504683) (lf 4058707078566841499718) (lf 136905573990584) (lf 933994))) (node (node (lf 1171471) (lf 7852171315) (lf 136903762043093) (lf 113259361976336)) (node (lf 118208171548823) (lf 279255615845777434) (lf 127558852821158) (lf 475171)) (node (lf 1368227) (lf 127008023044231) (lf 132506789224625) (lf 131954281152576)) (node (lf 11879686315) (lf 62127843434513) (lf 974959) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 96768768655502) (lf 63227757764691) (lf 3326245)) (node (lf 113811198697607) (lf 100617327796375) (lf 51133398294557) (lf 10201374744)) (node (lf 14563877015) (lf 4228341815) (lf 8855486620552901755048) (lf 11677417518)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 8121147507) (lf 14362124374))) (node (node (lf 13355901063) (lf 132503030849705) (lf 16443416787) (lf 3342667)) (node (lf 14027202705) (lf 35737953443865) (lf 14832836817) (lf 117658213859356)) (node (lf 86871821664394) (lf 106115490054320) (lf 16175177901) (lf 113261912113206)) (node (lf 3825541159) (lf 7315529805) (lf 70926621024345) (lf 1876074))) (node (node (lf 11476885643) (lf 32439284441139) (lf 118761685926086) (lf 3187075)) (node (lf 810733705035423890) (lf 136901614280857) (lf 1941733) (lf 117658348077086)) (node (lf 12953297049) (lf 47833655336967) (lf 70926084186217) (lf 1876026)) (node (lf 58827831894059) (lf 114912858300615) (lf 2007261) (lf 16643981426))) (node (node (lf 25840603766799) (lf 12685058227) (lf 14564384921) (lf 126453501706256)) (node (lf 118208171532435) (lf 35738222026781) (lf 127008761233574) (lf 13825761358)) (node (lf 10773348927599370633250) (lf 1035945575462789254) (lf 132506722107568) (lf 14362001475)) (node (lf 11879686285) (lf 14027448525) (lf 909375) (lf 11879686285)))) (node (node (node (lf 2617319431) (lf 26941189333009) (lf 63228026183699) (lf 3211577)) (node (lf 7600842263877932630150) (lf 828762948696850582) (lf 14832803997) (lf 131951596797976)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 61030076801099) (lf 117659421818926)) (node (lf 127005338443943) (lf 58829979639883) (lf 7986896999) (lf 131955757547606))) (node (node (lf 22541666230281) (lf 106114751766673) (lf 16443482325) (lf 3318163)) (node (lf 10134659219) (lf 94300641436780481776877608) (lf 14765719760) (lf 126454307012636)) (node (lf 414347110381682700) (lf 811075) (lf 7584211051) (lf 15369420854)) (node (lf 12416524455) (lf 15906480331) (lf 4464643554372395663416) (lf 1876082))) (node (node (lf 15944059559947) (lf 63225878470707) (lf 118211594469526) (lf 83572547584016)) (node (lf 17044108140551) (lf 7084382990303170461848) (lf 61029808365639) (lf 10604068894)) (node (lf 1253521) (lf 98531217821732469624815622) (lf 70926084153393) (lf 933946)) (node (lf 96218878664843) (lf 936862535504150670) (lf 1810621) (lf 96218878664843))) (node (node (lf 96216999387275) (lf 16443187381) (lf 14564368537) (lf 136349106503696)) (node (lf 118209782210711) (lf 11658630518499585720364) (lf 62129454243881) (lf 1876131)) (node (lf 1482921) (lf 5973286983) (lf 63228563054643) (lf 933955)) (node (lf 1433647) (lf 132505178595529) (lf 8658034753) (lf 1433647)))) (node (node (node (lf 4765048839) (lf 35737416572945) (lf 14228807826) (lf 3195205)) (node (lf 360297316978098184) (lf 31339772813337) (lf 14832803997) (lf 10469269532)) (node (lf 50029859676187) (lf 292768064666533936) (lf 495455339820105802) (lf 126455514972206)) (node (lf 127005338427527) (lf 113813212455051) (lf 7986798647) (lf 15435874394))) (node (node (lf 1138699) (lf 132503030800529) (lf 4353854988144777773126) (lf 3342701)) (node (lf 12013723795) (lf 136901614297269) (lf 126459139874978) (lf 136349911810076)) (node (lf 10671579279) (lf 1876169) (lf 7449960551) (lf 12214747190)) (node (lf 12416524425) (lf 8707854109071898132620) (lf 136905641107641) (lf 131956831289446))) (node (node (lf 9887797121271134789642) (lf 100617462112403) (lf 66526426882073) (lf 95667175669776)) (node (lf 47832447049751) (lf 33539064487979) (lf 4353927053985891008550) (lf 11677319203)) (node (lf 319523) (lf 127008023060679) (lf 4722875450107657584688) (lf 12885639232)) (node (lf 1417261) (lf 1712209) (lf 1056887) (lf 1417261))) (node (node (lf 96217938927759) (lf 31339772796967) (lf 16711884953) (lf 10939990040)) (node (lf 7896026202252887867526) (lf 12953559197) (lf 132506789404841) (lf 1335402)) (node (lf 1876149) (lf 5436416009) (lf 531487984525656114) (lf 13825253454)) (node (lf 4058562945784431820814) (lf 16174948557) (lf 3187075) (lf 4058562945784431820814))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 8855378520966094717072) (lf 3227941)) (node (lf 113811198697611) (lf 4353710854812276670486) (lf 423388948615217178) (lf 113259898847256)) (node (lf 396347555212083220) (lf 4362592311) (lf 132506789159081) (lf 16643981347)) (node (lf 56628540153895) (lf 15638077641) (lf 16712114357) (lf 13825359950))) (node (node (lf 11208351879) (lf 132503030849709) (lf 5973385237) (lf 3162439)) (node (lf 14026940559) (lf 66524279136297) (lf 6376054863) (lf 105563585773596)) (node (lf 86871888846994) (lf 12953559225) (lf 62129722712141) (lf 12214288438)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 70926621122617) (lf 15435874405))) (node (node (lf 10403045515) (lf 8855301943827497287824) (lf 119311441748119) (lf 3342709)) (node (lf 15944596496403) (lf 136901614297241) (lf 958565) (lf 105563719991326)) (node (lf 12953313425) (lf 1630279) (lf 7449731119) (lf 14362001466)) (node (lf 58827026571307) (lf 4058707078566841499662) (lf 136904768684216) (lf 16643981418))) (node (node (lf 17043571204107) (lf 4094107701) (lf 119311441764505) (lf 117657408552976)) (node (lf 100615582834823) (lf 1548349) (lf 1044962122311188646) (lf 1335354)) (node (lf 1400995) (lf 1035945575865450695) (lf 132506990739664) (lf 12885835840)) (node (lf 12684992683) (lf 62127843418129) (lf 974943) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 96218677297294) (lf 63228026200147) (lf 3162407)) (node (lf 113811198828687) (lf 828762948696850582) (lf 51133398229021) (lf 15369175064)) (node (lf 12416393365) (lf 4228341807) (lf 9150634525732254580904) (lf 105564793733166)) (node (lf 56628540137479) (lf 1663051) (lf 8121147495) (lf 15369683030))) (node (node (lf 13356032135) (lf 106114751783057) (lf 14295916693) (lf 3293521)) (node (lf 1204243) (lf 66524816023593) (lf 1810649) (lf 10469720092)) (node (lf 1286173) (lf 581699) (lf 132507057627309) (lf 117659958689846)) (node (lf 2751782921) (lf 6241755149) (lf 70926621024313) (lf 16107044965))) (node (node (lf 13624369291) (lf 63225610018867) (lf 972895731106496662) (lf 3219847)) (node (lf 954862087519248530) (lf 136902151184553) (lf 2007269) (lf 10603937822)) (node (lf 1286297) (lf 56630687948871) (lf 70926084186193) (lf 15435874362)) (node (lf 58827026554891) (lf 114912858267791) (lf 2007229) (lf 58827026554891))) (node (node (lf 43432789811215) (lf 12148170901) (lf 136903762043081) (lf 9664544784)) (node (lf 118209782145171) (lf 33539064504349) (lf 1908841) (lf 14362001443)) (node (lf 1417379) (lf 1035945575865442438) (lf 1085497268139327664) (lf 737347)) (node (lf 15906250925) (lf 132505178595533) (lf 778303) (lf 15906250925)))) (node (node (node (lf 4764803079) (lf 35737416622097) (lf 118211795902611) (lf 3244349)) (node (lf 1187857) (lf 101167352037526) (lf 1810637) (lf 10201481240)) (node (lf 1269787) (lf 4228243487) (lf 61030076801067) (lf 11677679662)) (node (lf 127005875314855) (lf 50033081278475) (lf 7986896983) (lf 14362230870))) (node (node (lf 40133852274697) (lf 132504104607917) (lf 9003002018649834406036) (lf 3162467)) (node (lf 10403094675) (lf 94300641405253634983526424) (lf 1859683) (lf 10469851164)) (node (lf 414364153013288980) (lf 11953940565911115726914) (lf 7584211047) (lf 126456051843126)) (node (lf 15637749927) (lf 14832771277) (lf 4722911483302723125304) (lf 16643981413))) (node (node (lf 24740957921293) (lf 63225610002451) (lf 1777753) (lf 85771570872336)) (node (lf 30238650343447) (lf 9150449853405433594024) (lf 4353927054535982596166) (lf 131951999451166)) (node (lf 1581209) (lf 118211393167559) (lf 4722875450107926216784) (lf 16643981370)) (node (lf 95669055742114) (lf 114363102478478) (lf 16443613405) (lf 95669055742114))) (node (node (lf 113809185431691) (lf 16443220149) (lf 136903762026649) (lf 85772107743256)) (node (lf 118209782145159) (lf 11658630518499183001628) (lf 108807751456828358694338600) (lf 15435874339)) (node (lf 1876137) (lf 7047028807) (lf 531488535422451794) (lf 16643981379)) (node (lf 61026184060971) (lf 16174948559) (lf 8657969217) (lf 61026184060971)))) (node (node (node (lf 2582715319200744800263) (lf 62125695639569) (lf 14363025554) (lf 3227973)) (node (lf 360314359609671692) (lf 35737953558569) (lf 14832738461) (lf 10940022812)) (node (lf 50031738724379) (lf 576496490592567352) (lf 495455339820105770) (lf 11677810734)) (node (lf 127005875298439) (lf 13826097355) (lf 7986667575) (lf 868442))) (node (node (lf 5033517067) (lf 132504104607889) (lf 3468384250458863616022) (lf 3285391)) (node (lf 14161207443) (lf 106115288719529) (lf 15302680738) (lf 10940039198)) (node (lf 10671546511) (lf 1745101) (lf 7449960527) (lf 136351656640566)) (node (lf 15637881001) (lf 1695823) (lf 136904835801273) (lf 15435972710))) (node (node (lf 112711552966797) (lf 98968060313746) (lf 66526426767385) (lf 100065222246416)) (node (lf 100615582834835) (lf 279256166205636650) (lf 128108608413863) (lf 11678277678)) (node (lf 352291) (lf 127008023109831) (lf 132507057856721) (lf 15369502784)) (node (lf 3288703019) (lf 62127843434573) (lf 1056879) (lf 3288703019))) (node (node (lf 113810124972175) (lf 65424767508531) (lf 136903761928345) (lf 95667712540696)) (node (lf 7896026205551422750854) (lf 12685058205) (lf 136904835915977) (lf 16107044899)) (node (lf 1026919682631073954) (lf 14027399367) (lf 2007157) (lf 15369617486)) (node (lf 4058562945234340462606) (lf 14027432081) (lf 3350935) (lf 4058562945234340462606))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 1728595) (lf 3260709)) (node (lf 96217938911367) (lf 101717107957927) (lf 423388398255423514) (lf 117657945423896)) (node (lf 396347555212083208) (lf 4362592303) (lf 136904835670185) (lf 16644333688)) (node (lf 30239724199943) (lf 15638143177) (lf 16443416757) (lf 136353267253326))) (node (node (lf 13355835527) (lf 106114751783081) (lf 14564368595) (lf 3211591)) (node (lf 11879456909) (lf 66524279136281) (lf 6376054815) (lf 10469531676)) (node (lf 86871888846986) (lf 12953559217) (lf 13429734148748914294828) (lf 105565330604086)) (node (lf 8486322024707295297670) (lf 6241755211) (lf 66528306077753) (lf 15436914790))) (node (node (lf 11476787339) (lf 8855301943827363070096) (lf 119311441649815) (lf 3252619)) (node (lf 29139004497941) (lf 106115288703129) (lf 1876195) (lf 10603749406)) (node (lf 1302673) (lf 47834058006599) (lf 110620845065368920025317422) (lf 737338)) (node (lf 58827831877675) (lf 4058707078566841466894) (lf 1121530463204868280) (lf 16107061360))) (node (node (lf 17043571204103) (lf 4279914871868140961812) (lf 14564384969) (lf 9664413712)) (node (lf 118209782161559) (lf 35738222026805) (lf 1044962122311188646) (lf 12886237248)) (node (lf 1466531) (lf 963883583378350214) (lf 132506990739632) (lf 136352327729216)) (node (lf 15906218155) (lf 62127843385361) (lf 974911) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 1450033) (lf 63228026216531) (lf 3244331)) (node (lf 6420178585566483398790) (lf 101167352135846) (lf 1567303803253391388) (lf 126454038577176)) (node (lf 12416393353) (lf 4228341791) (lf 9150666052578913616040) (lf 11677491246)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 8121147479) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 132504104607919) (lf 14832836821) (lf 3211609)) (node (lf 3422724115) (lf 66524816023577) (lf 1810641) (lf 10469810204)) (node (lf 51131384569869) (lf 614467) (lf 15906480301) (lf 12214550582)) (node (lf 7046897705) (lf 14027432139) (lf 4722911483303528562744) (lf 16108003440))) (node (node (lf 13624500363) (lf 63225878454323) (lf 118761685926038) (lf 3277185)) (node (lf 1237015) (lf 136902151184537) (lf 1892455) (lf 15369224222)) (node (lf 1286289) (lf 47834057990151) (lf 70926084186161) (lf 868410)) (node (lf 58827831861259) (lf 113813078204559) (lf 1941725) (lf 58827831861259))) (node (node (lf 43433863553039) (lf 16443154611) (lf 136903762043033) (lf 131951059927056)) (node (lf 100615985488007) (lf 33539064438813) (lf 66528037642343) (lf 14362632278)) (node (lf 1482915) (lf 1646665) (lf 65428660183091) (lf 868419)) (node (lf 15906349229) (lf 114912858316945) (lf 576525630872207422) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 62126769446959) (lf 14363033811) (lf 3277117)) (node (lf 44531361882121) (lf 100617260679318) (lf 14832738461) (lf 136349643374616)) (node (lf 17044376608787) (lf 1581121) (lf 61030076604459) (lf 11677769774)) (node (lf 100617059360903) (lf 58829979607051) (lf 7986896951) (lf 136353804124246))) (node (node (lf 756688309946753158) (lf 132503030833297) (lf 1761367) (lf 3178857)) (node (lf 12013707411) (lf 94300641436780481642561560) (lf 63229100089443) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 1679561) (lf 7584211023) (lf 12214681654)) (node (lf 12416589993) (lf 15906513101) (lf 136905641238745) (lf 16644874360))) (node (node (lf 42333143965709) (lf 63225878437907) (lf 48934106603545) (lf 86871082516496)) (node (lf 47830836387863) (lf 9150418326558640242840) (lf 4353927054535982596134) (lf 10604134430)) (node (lf 1581201) (lf 127007486189767) (lf 4722875450107926216752) (lf 113262583201856)) (node (lf 94569476931722) (lf 114363102445710) (lf 16443482301) (lf 94569476931722))) (node (node (lf 96216999387271) (lf 9002857885867424759956) (lf 16711885001) (lf 86871619387416)) (node (lf 6715326495144419672198) (lf 12953559221) (lf 136905372803303) (lf 15436374118)) (node (lf 1482925) (lf 4899528713) (lf 531488535422451762) (lf 117661569302606)) (node (lf 4058562945784431853606) (lf 14027448465) (lf 1729453183464243264) (lf 4058562945784431853606)))) (node (node (node (lf 9597689991) (lf 62126769446929) (lf 1744981) (lf 3260741)) (node (lf 360314359609671688) (lf 35737953558553) (lf 6376087639) (lf 95667980976156)) (node (lf 50029859659795) (lf 576496490592567344) (lf 495455339819909162) (lf 131953073193006)) (node (lf 6715398561535624495238) (lf 13691871370) (lf 113038991888536552793096246) (lf 16107044954))) (node (node (lf 2730307288387953983499) (lf 7084346957107568115856) (lf 4353854988144777773078) (lf 3309935)) (node (lf 12013756563) (lf 106115288719513) (lf 827491) (lf 95668115193886)) (node (lf 87421510402190) (lf 1876173) (lf 7449960495) (lf 12885426234)) (node (lf 15637749897) (lf 44535523139655) (lf 136905574121688) (lf 136354877866086))) (node (node (lf 774704907479523466) (lf 1482805) (lf 12691900403601361141784) (lf 9664151568)) (node (lf 118207768879251) (lf 279256166205636634) (lf 127008828350631) (lf 12214255651)) (node (lf 417827) (lf 118211393151111) (lf 132507057856689) (lf 126456722931776)) (node (lf 4094009387) (lf 62127843434569) (lf 1056863) (lf 4094009387))) (node (node (lf 113811198713999) (lf 4353710855362368127014) (lf 9150562459341049888920) (lf 100065759117336)) (node (lf 1253401) (lf 12684992669) (lf 136904835915945) (lf 16107462768)) (node (lf 1368103) (lf 14564270279) (lf 64329148440629) (lf 126457662455886)) (node (lf 97318524510351) (lf 16174948553) (lf 3293453) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3610c821f0e19 0x1f3432d82170cc1 0x14d429b877e8f9b 0x1f461c183428f9f) (w 0x1f4e1ec837d07a9 0x13523eac3450895 0x1f342ad47d78b1a 0x1eec29c871a8fb3)) (q (w 0x14d42a1871e8fb7 0x1ac0fc47db8fb6 0x1f7e10a83208fbb 0xf523f0c2eb063d) (w 0xc821f7c07f07de 0x1f9614f87e3843e 0x1f9e18383050e11 0x1d323f4c2af0641))) (q (q (w 0x19aa3f5c79b0242 0xa8413f47ed80d6 0x5fc26b47ef860a 0x1fce14c82908fe3) (w 0xf5a3fac1b50a1d 0xebc3e847f78046 0x423fdc3d70ff3 0xd541af83430736)) (q (w 0x1ffe0c481f68ffb 0xc82400c3db0ab5 0xbac35b4803842e 0xc0c1828724900b) (w 0x16342c7878e900f 0x14cc29d87ba9013 0x1efc2cc87969017 0x1fec1ec48099012)))) (q (q (q (w 0x16342c887348ff7 0x1cf42cd87be901b 0x13bc3ec480d901a 0x203e0e581f88fb3) (w 0x204618383030e15 0x204e332835d0cd5 0x184240ac3f707ad 0x5ac12c86010c96)) (q (w 0x1846079813e84b3 0x205e1c084dd0a19 0x7da40cc39b07a1 0xedc2b3481b842e) (w 0x13bc26c481d8ad6 0x208627785b4903f 0xdf41b483ed0685 0x209627b85669047))) (q (q (w 0x1fe2413c3f50ac9 0x191c30e4829884e 0x138a415c3350c62 0x1d7c27b882d8332) (w 0x1d9c3b1870d0e4e 0x20c623785c4905f 0x42419c309063d 0xc0c18f48358dde)) (q (w 0xb3c23d85c6906f 0x20e626484cd0f6e 0x1b0a41dc49f0d99 0x1bc4008483d8616) (w 0x20fe37380108de3 0x188a372c6e50021 0x210630583350bfa 0xd0a421c35d07a1))))) (q (q (q (q (w 0x211e24a88458922 0x81a424c2530d81 0x2343bc484b8332 0x12943c4484d8e2a) (w 0x2c092484f8942 0xa0c3934125824e 0x21461f58342824f 0x1cba429c75d0eae)) (q (w 0x1e6242ac72d093e 0x4242bc78d093e 0x1b12379c3430de6 0x4242cc303061e) (w 0x66414b46e18dc2 0x217623785c290b7 0x5ac309864d0c05 0x2186110817c90bf))) (q (q (w 0x5f2431c08d0411 0xcd2377c78d0dde 0x163c3aa48658c32 0x163c36c48678e8a) (w 0x17f430548698d96 0x89c43045fd82d6 0x2186041883e8c17 0x21ae0b18167052d)) (q (w 0x1d5a436c081027d 0xc44386486190c2 0x21c6046813e90df 0x21ce3b3858b0ec9) (w 0x21d63ac85950ec9 0x1b6243bc22f0655 0x12ca43cc6c50be6 0x1404423834307f6)))) (q (q (q (w 0x21ee2e185c50b06 0x120a43ec35d07ad 0x17cc3cb487f881e 0xffc3be88469103) (w 0x17d43b3488387ea 0x13dc3c748858be2 0x14a42b448878f26 0xf44024808e9113)) (q (w 0xc3c385488b87ae 0xc34361488d8d7e 0x2236446888f862a 0x224638884a90d7d) (w 0x1e2241dc83b0d95 0x20ee41d84a70946 0x2141cd83eb07a9 0x1b4a449c0110686))) (q (q (w 0x13a244ac6d50a66 0x66410648978332 0xf541b5804f1133 0x1e6a44dc08507ae) (w 0x1b4a44ec7bd081e 0x1aca44fc6c90a7a 0x1d4a450c74d05d6 0x81a451c6b905d6)) (q (w 0xfd4112856903ce 0x1b6425187a2914b 0x1b4440f86d4914f 0x22a61848320903f) (w 0x1b4436a8535103d 0xad642f82b4903f 0x4236ec6dd0021 0x1bac008486b90d6)))))) (q (q (q (q (q (w 0x1b5c25b86d28dd7 0x9b613680cc9157 0x207e36c858d103d 0x113a456c31503f5) (w 0x119623288af882a 0x1432458c1630345 0x22ce2b48567070a 0x22d629d85350f81)) (q (w 0x82a45bc26f04b9 0x1e5245cc191044e 0x1aca45dc5990b26 0x22f63a686d10232) (w 0x22fe26484cd0b81 0x23063e0853f0e3d 0x230429c85330e39 0x230e06c82829183))) (q (q (w 0xb5a462c36107ad 0x1f7a463c17102ee 0x682464c5ed0bbe 0x6243cd41a18366) (w 0x101c2ba48cb8e5e 0x233e10781f8919b 0x234607880eb0021 0x17b42f481cb03f9)) (q (w 0x235632585f891a7 0x235e0b580030c02 0x136a0e6c1c5039a 0xa843b048d982fe) (w 0x17e400148db8f8a 0xdf41b545f98bf6 0x237601583d68bf7 0xf5246fc2a70505)))) (q (q (q (w 0x75a2fdc3d90bf6 0xb9418e48e183c6 0x2396107832091c7 0x239e14f82a10d2d) (w 0x23a63aa81cb0e45 0x16c2475c1890505 0xfcc1a145b1854e 0x17b412982e291db)) (q (w 0x5a426384ba91df 0x23c615083208977 0xc72479c2190ab5 0x17b42ef88f585d6) (w 0x9fe129827e91ef 0x7e247cc2a10d89 0x10c42c448fb8432 0x23fe06a828091fb))) (q (q (w 0x94c1404901854e 0x241611786d49207 0xa0a469c18911a5 0x7a41044907819e) (w 0x6c4104490983ca 0x832486c1a51217 0xaf4195490f8096 0x244e2b085309223)) (q (w 0x12ca48ac4f90ac9 0x13b42da491787ea 0x17b42ef87e29233 0x1c7c10a866e9237) (w 0x247e0f98217123b 0x208248ec7cd1239 0x16fa490c5e50bbe 0x1f642ad876709da))))) (q (q (q (q (w 0x24963e681fa9247 0x1d8a493c2a70ecd 0xa409f4925924a 0x127c3ad49298112) (w 0x11841a1492b8eb2 0x24b6229844f06aa 0x1b14497c4a30eb5 0x24c2499c13f1263)) (q (w 0xdfc1b4493581e6 0x24e6229844f126f 0x1d5c49dc4a10eb5 0x24cc1e78452927b) (w 0x114249fc0bf0186 0x11424a0c46706aa 0x109c21484b30796 0x250e4a0892d0686))) (q (q (w 0x9c44a2c2730bb1 0x24fc14881b305b2 0x12cc008846b08d2 0xfac1d883b30736) (w 0x24d4373875d1286 0xf5a49ac92b127a 0x114c21387f9004a 0xa4495802d08a2)) (q (w 0x24ec3ab875d126a 0xb401283d90ff3 0x20744924935927a 0x1c3445881b1036a) (w 0x4fc031808d00fa 0x24d40bf85ed0bd2 0x114c1ae875d125a 0x24ac079893b0eae)))) (q (q (q (w 0x22c40d98290903b 0x218404680bf124b 0x20741ea80f30eae 0x114c496835d07d6) (w 0x1d5c49a87f90eba 0x207649580f31276 0x6cc4a3c25d0521 0x30437388b102e6)) (q (w 0x24ac0798935103a 0x5dc16c89469293 0xfd428582470b7e 0x8241ea84610856) (w 0x1d744a481911126 0x1b9c3ab89410ff2 0x50c0a3883f0096 0x24d440e80c110c2))) (q (q (w 0x224e49580f31276 0x224c4a3c35d07b1 0x1fe449580c110c2 0x207449d8757126a) (w 0x6cc42181a29127 0x105406188530522 0x224c09f8861011a 0x1b9c0798941103a)) (q (w 0x1d5c49a87f91256 0xfc442941a39276 0x68c49847f98eae 0xa9c27785ae8347) (w 0x171421a87670afa 0x5cc0d981b50196 0xd74341875f034a 0x112c0a1814101d6))))))) (q (q (q (q (q (q (w 0x1d742f285df125a 0x11840d187270dce 0x12c485481d9256 0x1d8c257881c90a7) (w 0x1d6c25186c507ea 0x20761f583bd0ff2 0x2074014802d0899 0xef449587f908c2)) (q (w 0xa40168452903b 0x24d621783429127 0x24c44a4c08d07a9 0x210c0d186e7034e) (w 0xf4a4a5c92b103a 0x20744a58025005a 0xd541e8481d927a 0x252404481a69297))) (q (q (w 0x1fe436283d51086 0x1d6c25084a30eae 0x25360d1892b0dce 0x21863ab808910c1) (w 0x69c0d28853027d 0xb41ae8449107e 0x1d5c362886107b2 0x10543ad84a10946)) (q (w 0x68c49586e7129a 0x23bc3b2481d903a 0x82402781d690a7 0x5c40d8881d0dce) (w 0x1b9c1ae81a7034a 0x23be01681a31256 0x24f2486c90d034d 0xf3c49e48ef91de)))) (q (q (q (w 0x1382477c81d11de 0x2340cf81b5097a 0x128425187570d8a 0x23bc0d1875d0eb6) (w 0x23449e494d8dce 0x25340d3892f0d8a 0x11320d3c1a30dce 0xf5c3fc841508c2)) (q (w 0x23443ad84a10eae 0x440d388ef1256 0xf5a226c9310dce 0x23bc49d875707e2) (w 0x5dc123492f834e 0x170c10482d3129b 0x13840da850f033e 0x112c071842b097a))) (q (q (w 0x128c362890d027e 0xfd41fb875b08c2 0x1d741de83d70ff2 0x23bc0d1892b0dce) (w 0x24bc026804f034e 0x24ec3ab881d089a 0x69e41484508347 0x2074495875d1126)) (q (w 0xf5c0d1802911de 0x24f40d1802511de 0x1136106870c8347 0x15942b481b90a19) (w 0xa5c4298726903b 0x4540d18129017e 0xd0a414c73f009a 0x1132429c46108ce))))) (q (q (q (q (w 0x68c41481c10396 0x114a226c73f0ec2 0x504362482986be 0x1136226875b0946) (w 0x224e2f685e511bd 0x24ca46fc4770685 0x234c39f444d889a 0x12f439384eb0ebe)) (q (w 0x1d743b0893f052e 0xf3c03181a30dce 0xef4430849f0eb2 0x128c362808d0e1a) (w 0xb62226c75b089a 0x113449e48ef82e2 0x24364298450889b 0x218420a87f907a1))) (q (q (w 0x113424f875907b2 0x128c36284a10eae 0x127c3ac84530eb6 0x924171492f8eb6) (w 0x72c4698727052e 0x18c39f8761023a 0x1b144a4870d0bda 0x1d5c421875f0946)) (q (w 0x113424f87590942 0x5041ea81a30d4a 0x12843ab84a30d8a 0x90a226c44d0eb6) (w 0x248a121c24502e2 0xf6c3e685e90bbe 0x12c106875f0ec6 0x24bc1e686e70022)))) (q (q (q (w 0x11341fa83f70346 0x24b420a842b027e 0x1d741ae835f08c2 0xfac49783cd0ff2) (w 0x24ec495844d0eae 0x94c2bc42459262 0x234e0db82d2889b 0x62412280cf1125)) (q (w 0x16fc27684d89247 0x1c340c489230ece 0x13c3fe820d0866 0x68c2f485e507aa) (w 0x38c34180f30e4e 0x1b9c46880eb10c2 0xd1425186c5048a 0x12843ab835d0ebe))) (q (q (w 0x1ff63ad84b30eba 0x248e14c84ed0b89 0xf5a449c1891125 0x128443087570ffa) (w 0x1d6c25186c501d6 0xe6c1e947fd848a 0x1d743fe844710a6 0x218437388d10eae)) (q (w 0x128c36280eb0942 0x142a3fec2450eb6 0x24be2df85c3037a 0x13ac3af88930ece) (w 0x13c10684bd0e1a 0x33c0d186e70eba 0xf641fa83f1048a 0x1b9c468844b0856)))))) (q (q (q (q (q (w 0x3cc39380eb10c2 0x128c36280e30d06 0x1ff43fc8461048a 0x24c63ad84a10eae) (w 0x24ce2f485df0ab5 0x13b449dc5830b7d 0x6e42e249339266 0x8340e98247036e)) (q (w 0x1f34499493d8416 0x24ce3b181a3127a 0x1c34105820f0ab5 0x24cc3b384ef1126) (w 0x33c0d185e90bbe 0x128c3628861048a 0xfdc3fc83db0d06 0x12843ab83f50ec6))) (q (q (w 0x1184498835d0ebe 0x38c39387fd0ff2 0x1b1407988d101d6 0x1d6c25084a30eae) (w 0x68e49582450dce 0xf62122c3f110a1 0xfd41e846e7811a 0x1bc424f88348ffb)) (q (w 0x2186492829690a3 0x1e6233dc67b0021 0x1862449c77d0942 0xe19a800311aa) (w 0x32406280350062 0x235a30cc105020e 0x1e8a468c24b04a2 0xd0a46ac7870942)))) (q (q (q (w 0x1284395492587fe 0x1284344492b8e5e 0x127c3bb49318d0a 0x156a499c84f0ef2) (w 0x177c2da493f89de 0x253e27782990bca 0x24fa420c84102d5 0x13cc26b495187c6)) (q (w 0x1d1424f874692a7 0x1e2408e86aa92ab 0x1e3c24f879a92af 0x1c4c24f871492b3) (w 0x1a1c24f868892b7 0x1e4c24f879e92bb 0x25861bf836692bf 0x170a4b1c2eb106d))) (q (q (w 0x19724b2c5bf037a 0x12ea4b3c70900d6 0xae430544df89be 0x25a412d829092d3) (w 0x162c2f7460b8c16 0xcc158810692d3 0xe3c1ca800292d7 0x25be08c82e092db)) (q (w 0x10124b8c469089d 0xcf419c84b3029e 0x25d62fa85ee92e7 0x12124bbc4f70ad5) (w 0x102400149798242 0x11cc1a140038822 0x13b42b5447988f2 0xabc19085b5041e))))) (q (q (q (q (w 0x237e23888de92f7 0x1212492c3fb1249 0x14824bec3930236 0x74c0be497f8726) (w 0x26060cd81930022 0x8324c1c35d08a5 0x94445490b9216 0x1141ea498587ae)) (q (w 0x15142f74987809a 0x262e3e683209313 0xf224c6c0cf0881 0xf0a4c7c65b00da) (w 0x36c220499187b6 0x65427d84e29327 0x265e27684d4932b 0x11024ccc1b11161))) (q (q (w 0x188c19a499b869a 0x267627787d68c47 0x4fa47fc31311fd 0x15742df499f8106) (w 0x268e1a683c29343 0x2696225802b089d 0x269e1ea802707a1 0x269a2d8c45b0b61)) (q (w 0x8e419549a987ea 0x26941b4844a9357 0xf444d3836a935b 0x26c6234892e935f) (w 0x1c324d9c4690965 0x26d644688110292 0xa3c14880291161 0x26e606b8440936f)))) (q (q (q (w 0x24ba4ddc1210905 0xd3421d49bd8856 0xee41db84b2937f 0x270e4d084b29383) (w 0x1c344e2c1490d7d 0x2f414849c78626 0x138c0d985c49393 0x65427149cb89fe)) (q (w 0xcd24e7c4ff139b 0xb41b3461d8c3a 0x13aa4e8c4e109c6 0x1fd427549d386c2) (w 0x48417047f589c2 0x275e27b85be93ab 0xb8a4ecc2c10529 0x6d428549db8242))) (q (q (w 0xb14072829093bb 0x1886310833481cb 0xf124efc4691359 0x1b41e349e180da) (w 0x27961a684d493c7 0xcaa4f3c4611359 0xd7422549e985ca 0x27b627b856493d7)) (q (w 0xa5a4f7c11b0905 0xd141e349f1805a 0x27d614f832093e7 0x170a4fbc06d0cb5) (w 0xfdc3ec49f98582 0x2dc13647d987b6 0x9760b3825c816f 0x16220cfc163033d)))))))) (q (q (q (q (q (q (q (w 0x5a425e426d899a 0x7560b281d4897b 0x6920ebc16503ad 0x132440b41a582c6) (w 0x7660b281d88b13 0x1422298c4cb0a61 0x132428545098992 0x143e264850e8a17)) (q (w 0x22da286c4c90a19 0xc5c48e481782ce 0x6860b181a0916f 0x238247ec4cd11f9) (w 0x5740e848e182ca 0xd4e196835283a3 0x13d21ccc32f0731 0x13142c044f58982))) (q (q (w 0x149e26185268b03 0x12e20c7c15b031d 0x37c23244b982c2 0x1196265891281bf) (w 0x182a12cc15f04b1 0x124c4b9460b801e 0x244e0b289808927 0x73248ec3131201)) (q (w 0xc4c14041cd82ba 0x25b6197896c92e7 0xa4b7c30f12dd 0x14d42aa40038662) (w 0x264e2ce89929303 0x1b424f1c4a913c5 0x22fc43d481f903e 0x24f6040893c90f7)))) (q (q (q (w 0x5aa300c60102d5 0x18140b546038c06 0x181e303816a8c0b 0xcd20b5c60902d5) (w 0x187c19a46098c36 0x151e31f8546866b 0x17da2cfc6490b3d 0x19442fb461b8c9e)) (q (w 0x187e32586348bef 0x1832312c64b0c49 0x1934301460d8c96 0x182632686088c07) (w 0x1872302c6470c09 0x18f4303461d8c8e 0xcd631e83348c0f 0x18b22ffc6330bfd))) (q (q (w 0x18cc310462d8c66 0x58e0b180108c43 0x420b7c16f0021 0x594008416982d2) (w 0x59e0b3801082cb 0x420b6c16d0021 0x1bdc00846338d7a 0x18f638180108c6b)) (q (w 0x4231fc6ff0021 0x1c1c00846478d3a 0x192e37d80108c93 0x5f2008c6590021) (w 0x340be40098012 0x3e007817c801b 0x5f625f83330971 0x162225cc4c70979))))) (q (q (q (q (w 0xedc23244bd836a 0x11962c887ee876f 0x226a2c4c4a312f1 0x129c4c9464d800a) (w 0x194624f887e8c9f 0x196638487e7138d 0xf4234ec3b10965 0xe4c4d146bd868a)) (q (w 0x240b346f78a76 0x14ec2f746fb801a 0x1c0e1c984808dff 0x2182383c6f70e25) (w 0x121a3f7c007017a 0x14a440e487f8726 0x25e606d89729137 0x17ba4c7c157131d))) (q (q (w 0x23042f749938a7a 0x271e024839e9347 0xf0a4fdc3d707a2 0x264c38e49fd868a) (w 0x100c4fb83c493ff 0x2f420c49f787b6 0x280e1f189e09403 0x23942b44a058cb6)) (q (w 0x3c00486dc940f 0x1c0944a09801a 0xc94471870c9417 0x283612487f291c7) (w 0xa3a4f4c29913d1 0x12dc2ba4a0f8362 0x27be4f786be9423 0x1c2638485970bdd)))) (q (q (q (w 0x27ba509c4b713c9 0x47424149ef8292 0x285e1b583d6942b 0xe7c50cc049000a) (w 0x211250ec9af1437 0x35c21f48458e32 0x1afa510c45b143f 0x288e0a48a1f943e)) (q (w 0x1afc2c5840f1441 0x28960aa867d0292 0x17ba513c02502c5 0xabc4104a298a6e) (w 0x26fe20789be9457 0xc82516c4b70a35 0x5243ec4a2f8532 0x128c35f85e90966))) (q (q (w 0x128438889170e3e 0x28c6157891a8fb3 0xf0a519c3930e39 0x268a1e1c53d0726) (w 0x245c51ac58b136a 0x162c4da89fe946f 0x28dc38887210e46 0x28de42287210e46)) (q (w 0x287a51cc9690e45 0x25ec51a4a1f828e 0x26d42c58a250e1a 0x1c4c33e84b10e2a) (w 0x28dc22a846108e6 0x1c8439187190686 0xd7425c87f488e7 0x1c443ec89170e36)))))) (q (q (q (q (q (w 0x1c544ad84a108c2 0x1c8c42287190686 0x28bc2e1447388e6 0x23d438647d98856) (w 0x101424981570d3e 0x1c2c42284b3136a 0x11c42c185c30532 0x124e23987190686)) (q (w 0x124c4d088e30bb1 0x26d42c185c30532 0x1c641a184710966 0x1c22249c473108a) (w 0x262c38647098582 0x23042e182990e12 0xfdc38f89b50b06 0x12cc3908493122e))) (q (q (w 0x1c641a18471108a 0x128438a449388e6 0x1f8438547098e22 0x52434f870d0f9a) (w 0x1c5425186bf0282 0x1c7c25983f70bda 0x1712385c471122e 0x1c2c38447e18582)) (q (w 0xd0c42284730926 0x30c3f744738e32 0x1c2601384528927 0x1c84391858b13fd) (w 0x1fbe38c8a088e17 0xd0a422c0e3089d 0x120224dc49b093a 0x17f431d449d880e)))) (q (q (q (w 0xd14203844a8c77 0x112c05e841a91c7 0x13e427048f588a2 0x28261ad84e09317) (w 0x28d61c0837d0ac9 0x28de2b483850acd 0xd3c22080170791 0x28ee2fe8638802f)) (q (w 0x28f6275838109c5 0x114251fc2990639 0x2fc1484a4186c6 0xce41be88f49487) (w 0xce41ad88f4948b 0x29261c983c4948f 0x742525c8b70641 0x29020e8c6050c1e))) (q (q (w 0x3c4228460f81e2 0x1c6c2c985ee949b 0x2946160832a949f 0x138c270802d033d) (w 0xa54134825c94a7 0x3bc0ce8a55852e 0x2966280834294af 0x296e23684630685)) (q (w 0x282252ec4fd09c1 0x3d45204a0989fa 0x13841bf89d094bf 0x11f423a834294c3) (w 0x10bc1da87d088eb 0x114426e8294876b 0x1f4616280e70b8a 0xa40d98289033d))))) (q (q (q (q (w 0x1702273c45109ce 0x265a531c5850576 0x16544ff4997896e 0x1712532c4690e26) (w 0x29a627f8a678586 0x29ae19c833d08e5 0x26cc47a83db13f9 0x211c4ff85950e26)) (q (w 0x14f4390871909fa 0x29ac38a871d0726 0x26444d949fd8e16 0x291c2738847068a) (w 0x17144ff85950e26 0x12e4390871913fa 0x1c5438e83930a7a 0x1c7429e8a4f0e16))) (q (q (w 0x164c4df44e78e42 0x1c8453284e69323 0xf6c2b444e78e16 0x26fe50286be8e17) (w 0x1c6a35ec38d0d79 0x1c7429d88c109ee 0x27fe1ae84e093fb 0x26ba502c40f0875)) (q (w 0x1352527c3d106fe 0x1fdc2284a65896e 0x160c49747f786be 0x1d436e4a6d8672) (w 0x98c2c0407980f2 0xd0a131c5750af6 0x1bfc38d46dd8b06 0x29c61aa88f494df)))) (q (q (q (w 0xbdc3f74a738672 0xd1426a4a7585f2 0x29e6012819e94ef 0xec449a4a7b8582) (w 0x29f61c083d0926b 0x23b253fc0ed089d 0xfcc4a548ed87da 0x210c4e383d69297)) (q (w 0xd544fd49c786ba 0x2a0e1a284409503 0x274a542c4fd0b7d 0x109c20d4a87833a) (w 0x114405e89ea9513 0xe1c3fa4a8b86ba 0xb442e24a8d89c2 0xd5c52e4a8f89fe))) (q (q (w 0x2a460d8819e94bb 0x35c549c40f087d 0xdfc4fd4a958b2a 0x29cc3894a97866e) (w 0x1fdc4454a998b2a 0x16545024a9b86aa 0x1c4c2ca89a2953b 0x1c844608a3908d2)) (q (w 0x28e6124828e9347 0x15942ca89fd0bdd 0x237c23485290e26 0x1c4438c8a6b048a) (w 0xabc50349fd89ce 0x28c4c281490e1a 0xd7433e83d709d6 0x29ac122856908d6))))))) (q (q (q (q (q (q (w 0x9b42ec4a9f8e32 0x54c11f817703d2 0x2a7c389847f144a 0x15a42b2881d0372) (w 0x11cc42385290972 0x1c4438c8a6b048a 0x1c844fe872309ce 0x29ac12289a3152e)) (q (w 0x1c5438c84e70e22 0x268e2ea85be88e7 0x211c4fec5010aca 0xd5c5374a9f8966) (w 0x125454c871d13f6 0x1c8423984b3108e 0x139c3888a6b048a 0x16142e144738e32))) (q (q (w 0x29be2c285d889cf 0x26fa4f7c40f13dd 0x1c342ee814902ae 0x1c5451984730bea) (w 0x264438d49bf8e22 0x26fe4df871e9533 0x1c842b284f71531 0x237c23485290e26)) (q (w 0x120254cc71908aa 0x2a6454f4aa1881e 0x2a6638887150e32 0xd4c02a80150131) (w 0x188c15886270bfa 0x122c1f085b30c12 0x12141e2825f0afa 0x133c4c787ef0bb2)))) (q (q (q (w 0x83c0dc8235064e 0x1c742b4881d0726 0x1b408d83a30a52 0x1afc34f865b10a6) (w 0x5440ab87130cfa 0x1c8451281550292 0x1c642768387108e 0x176c36d870f0e2e)) (q (w 0x1c8c2f9870d0bba 0x1c82158c45508e6 0x11cc2f9870d144a 0x159429488530e26) (w 0xac639187190562 0x1afc34f897d0e39 0x12cc0a481510912 0x1c8c2f9870d0562))) (q (q (w 0x11cc38887151532 0x27c41b442b1937e 0x3cc20a845104ba 0x50c1698707135a) (w 0x9c41c989e10d7e 0x176453a887b0e3a 0x1c442ee855d0a06 0xffc201865b07b6)) (q (w 0x275c38d84730922 0x16fc38c89250b06 0x189e38c89250b06 0x52435f8a3313ed) (w 0x189c39185f30e1a 0x17744df82b10962 0xac623987110e2a 0xee61a183b90ac9))))) (q (q (q (q (w 0x1a7a313c0cf0501 0x288a36dc15113de 0x8fa383c4730bb6 0x16dc2ec81e9143e) (w 0x14a42b485650372 0x1c1c38685f50e3e 0x1c4c33e8721081e 0x11a423d884707d6)) (q (w 0x176c38c847711be 0x1154158871508e6 0x1c6e4c284ea8e23 0x14a425c881d06ba) (w 0x1c84512871310a6 0x55c0a487150e32 0xac42f8871f07ea 0x1c4439185f30e1a))) (q (q (w 0x1c7c1fa8a9708e6 0x11cc38887230be2 0x1b6c38947118562 0x1c4438a872114e6) (w 0x1c6442384890562 0x1c7a38ec7110966 0x1c7438685f513fa 0x1c442598719108e)) (q (w 0x1af4220471d88e6 0x1c4c22d80d7090a 0x19f435f811b1536 0x1c340aa814902ae) (w 0x1a7c38e87230be6 0x12cc24488470932 0x1c4438a84730bb6 0x3da38ec2b10e32)))) (q (q (q (w 0x12e422884eb0052 0x170c545835d0582 0x263e2c1871914da 0x170c4b28a7b09d5) (w 0x98c25a858314da 0xe341a2864307b2 0x11642438443066a 0x35c207848d0e0e)) (q (w 0x1c5c4c787130db6 0x1c8420f85db0e1e 0x19f412285f10e46 0x52435f811b02aa) (w 0x1c340a8869f0e2a 0x1c741fa871f0bea 0xac438c871108e6 0xac62038a1084c7))) (q (q (w 0x1712239c3eb11bd 0x16dc2b24643859a 0x1b6e0e0851c8d3f 0x1c1e1c381b90a1d) (w 0x1c3e01480bd02c5 0x1caa388c35f08a1 0x114238bc7370a7a 0xabc39e471988d6)) (q (w 0x114421387fa8e3b 0x7e24c7c82906be 0x2141ea49bf80e2 0x27be10b831e93c3) (w 0x1b824f8c49b0965 0x27de399800f001a 0x27f601282011521 0x27ea50fc22f040d)))))) (q (q (q (q (q (w 0x13ac4fe85690766 0x1cd429987390972 0x1cac1eb83d10a76 0x27da511c7370a7a) (w 0x1dc10549f78012 0x2896118820880ef 0x822519c5630415 0xfd43954a75844a)) (q (w 0x1cdc29987390a7a 0x2141ec4a239446 0x2a461fa83d494f7 0x2a6639c85330e6d) (w 0x1cea54dc4270831 0x6941064a9f940a 0x2a7c3964aa39216 0x1cdc29d873506ba))) (q (q (w 0x17a42f184550e5e 0x832511ca23068a 0x81a54fc20b11c2 0x14a446f4aa583ae) (w 0x2aa6118820a954f 0x1c5a555c19309c5 0x2341eb4a239446 0x28062138a00955b)) (q (w 0x27da557c3af073d 0x6d40d249f78e66 0x2ace0c982069563 0x2a4a55ac1e90ad1) (w 0xe4c2424a938b2a 0x884119808e956f 0x9b255cc00b000e 0x5fc1064abb8856)))) (q (q (q (w 0x2afe0e5851c957b 0x1482560c17f03f5 0x87c2ad4ac3896a 0x112c3878450958b) (w 0x2b2625c84ea958f 0x22ca565c1cb0a41 0x2322566c171044a 0xa7c18e4acf853e)) (q (w 0x2b4617585ed0bbe 0x59a569ca8908a1 0x5c40eb4ad58176 0x2a7c55181a515af) (w 0xf5a56ccaa30096 0x2b6e3738aaf955e 0x2a7a56ec4b709b5 0xf5a56fc20d0096))) (q (q (w 0x65c54f41a7834e 0x2b8e0cc829495c3 0x832572c17f0509 0x1b9a573c16502c6) (w 0x6cc02781a506ba 0x2ba6046820b0412 0xf541ae804f1545 0x177c4fa4aeb87ae)) (q (w 0x6d40cf49f58bda 0xf520cfc4e109d6 0x208e411881d0766 0x1142576c21512c5) (w 0x2bbe1af8829084e 0x13aa578c38d0a41 0xd1426d4af386ba 0x2bde1ae819e95eb))))) (q (q (q (q (w 0x5cc0d9825d0521 0x235a57cca551162 0x197a57dc18b0306 0x22fc3db4afd8432) (w 0x2c0627684d695ff 0x131c26489ff0f4d 0x251c0d389829607 0xe6c1ea41a786ba)) (q (w 0xccc25f88d69307 0x2c1625b84d68667 0x1eba583c35d09d1 0x2c2626484cb0aca) (w 0x159451a838708a1 0xe1c1c084509617 0x9c419282d2961b 0xb72587c5c312ca))) (q (q (w 0x9c49b4b118396 0x295249bc453089e 0x13aa589caf9004a 0x113a58ac025004e) (w 0x3a441a4b178186 0x2c07d483581de 0x20d409f4b19800a 0x2c6e2ef8836906b)) (q (w 0x2b5251cc17f1471 0x2c7614a828f01de 0xdaa58fc4f709c5 0x2b3c4ae4b2187e6) (w 0x51c0a181a30cce 0x2b3e24f883b0292 0xbac591c215063d 0x52433386ad0346)))) (q (q (q (w 0x255409f807d0282 0x177c0748291017e 0x2c9641d89330bda 0x24a4593c1410251) (w 0x1cbc58e8b250de2 0x127c499883b159e 0x2b3e3f487a29253 0x1472592c2af1191)) (q (w 0x1f7c3334b29896e 0x3bc07488509657 0xd5c42348519076 0x2cbe1cf83d8965b) (w 0x68a598c3b1073d 0xa640a481471656 0x20ec2f685df1252 0xdac1e94929893e))) (q (q (w 0x215c46f84770736 0x24cc41d8083000a 0x17b42ef8a2e9657 0x127c0a38667042a) (w 0x2cce41d81490346 0x285e1fa8501142d 0x127c0a388c90ccd 0x232641d81490346)) (q (w 0x3259ac38106d5 0x17542eb858503e2 0x13c02183430a0e 0x170c21983d30736) (w 0x20c42b8b2b0966 0x1459a89331076 0x285c4af82431002 0x20c00285e90bbe))))))))) (q (q (q (q (q (q (q (q (w 0x20ec0a481471266 0x177c400404389da 0x10cc25948018bd2 0xe6c1a188df0b86) (w 0x13f44af880107aa 0xabc3d1804309ee 0x7cc42b84ed1192 0x257449989290106)) (q (w 0x51c33382150286 0x20ec0a481a3093e 0x260c46f40439666 0x20c42b85c50962) (w 0x2ccc499883b1252 0x257410a8acf0086 0x51c0a181a30cce 0x127c2f685df0292))) (q (q (w 0xdfc1b540439076 0x1ab456889548867 0x5240d1849f0282 0x200641d814312ba) (w 0xc72428c85110aa 0xbac2f685df0fe6 0x2fc35681a312aa 0x524400872f0252)) (q (w 0x2134428813f0282 0x20ec021884f093e 0x116c515895e8fe7 0x17142e787a3146a) (w 0x256459a837f0966 0x2c6414481990c9a 0x134027813f041a 0xf541eb87f3000a)))) (q (q (q (w 0x213c42685e50bbe 0x127c499804312b6 0x50c4ae81490346 0x177c3f447f39076) (w 0x28bc2e248018bda 0x142c40087a310a3 0x27d439781910332 0x10c4ad85ed0bbe)) (q (w 0x12c41f8814312ba 0x1fcc1fa895f043e 0x127c0a386671266 0x215641d81490346) (w 0x6dc42bc4b10b89 0x8340f182470372 0x1fcc1fa8149028e 0x24cc4ad88550416))) (q (q (w 0x127c41d8043109a 0x257c10f8acf109e 0x199c4ae87f307ea 0x5240a381430346) (w 0x20ec2f685df093e 0x15446b40439266 0x12dc2bb47f380a6 0x21562808564909f)) (q (w 0x17d4464c3e31589 0xf8c4f148d78a6e 0x1bc03886569253 0x1b24035866292ab) (w 0x2244131495992aa 0x256e1a683c69123 0x1c9a4aec3e30ab5 0x10fa3f3c7e710de))))) (q (q (q (q (w 0x1aa2437c0db0b3a 0x257e3a186c90232 0x1d4436a81190d6d 0x27d60db85c09307) (w 0x285e3ab80710d89 0x28be338822d0ec9 0x1ecc00680090c79 0x89c1108008958b)) (q (w 0x89c11086fa959f 0x240b282069657 0x340048163001a 0x3400486e49667) (w 0x20f43604b378e96 0x2ce62f68484907b 0x2ce259dc3930e6d 0x1145134b3d8726))) (q (q (w 0x1c92513c209040e 0x2cda59fc313061e 0x2cfc41e4b41801e 0x2cce0078b329687) (w 0x18ca5a2c4290835 0x3c3678009001a 0x21643614b478d9e 0x3c41f4b4982aa)) (q (w 0x2d2e3ae8009001a 0x21645a483090e7d 0x21c41f4b4982aa 0x2d260a18b48969b) (w 0x25fa5a7c3930eb5 0x2045a64b51896e 0x74c0438164969b 0x2d4e11282070416)))) (q (q (q (w 0x1cfa5aac5e70ae9 0x6645abc70d061a 0x1c9c185873e96b3 0xd9a5accb5916b7) (w 0x6cc1034b5d947a 0x2d745644b5f836e 0x10625b0c75f16bb 0x1bdc3ad4b638852)) (q (w 0x14ac5664b658eb2 0x2da60cb820c96cf 0xd342f685eb078d 0x1d4427788c896d7) (w 0x2db63a5800e9193 0x2d625b7c0870415 0xb625b8c8610292 0x6cc0a48b7388d2))) (q (q (w 0x75c0bb80f3052e 0x21ac05f80c1089e 0x208a5bac0f31692 0x1d44411c92d08c2) (w 0x2db415d87551456 0xc0c3a586810e9a 0x6cc5a485e70bc2 0xa5c0cc836908aa)) (q (w 0x114c227837f017e 0xda2515c0f30182 0x114c227837f1046 0x2db641087629047) (w 0x2d2c15d87671046 0x1784515875f0eba 0x11540d982990bce 0xa5c0cc80c1089e)))))) (q (q (q (q (q (w 0x208e0798329017e 0xca4411817716e5 0xa5c0d98b490412 0x21ac060844f017e) (w 0x2dc2411c0f316ea 0x2fc14b88231022 0x24a411c0f310d6 0x2dc649b8a2b8332)) (q (w 0x218209dc13b1045 0x208e079881116b2 0x11441b483390835 0x4ec0058b759512) (w 0xa1c41181991272 0x26f41224b7781e6 0x91c0bb817905b2 0x2ac25883f5089e))) (q (q (w 0x2ddc4c387d3144e 0x2c5a488230332 0x4ec022804d0096 0x52414381b301e6) (w 0x26f64088b569047 0x208c1068b578292 0x4ee09d80450096 0x12cc411c5cb0b7d)) (q (w 0x11441b48a45161a 0x2d240a482d916e6 0x24dc06182970366 0x3cc040886b011a) (w 0x14325bbc13b0c22 0x24942b54b0d961a 0x1d5458688c916f3 0x2ddc15c82bb0e7e)))) (q (q (q (w 0x1d0c3a585eb0bc2 0x10543a6807b0cbe 0x30c14b82010366 0x204435808d126e) (w 0x232609d861101e6 0x17ac5bbc3e3078d 0x2dee32f87430bda 0xb640db81bd16f1)) (q (w 0x1d425bec14908c2 0xd142348b7d16f6 0x9a4061844f08a6 0x18c5a48199052e) (w 0x1ec046874b01e6 0x20443588c90c22 0x2326079813b0c22 0x5c40db81d71565))) (q (q (w 0x66414b826905b2 0x2c345bc8b6c96f7 0x30c14b81b30402 0x1d9c5bd89370ebe) (w 0x178422a846108d2 0x2045a482990bce 0x524308808d0eba 0x120a49bc30301e6)) (q (w 0x4742f684b30912 0xa5c0cc8369148a 0x114420380c30eb6 0x5243528937089e) (w 0x21ac46483030282 0x4ec308808d0102 0xa5a09dcb5701e6 0x26f416c819704d2))))) (q (q (q (q (w 0x3cc0a488c99692 0x2dbc4de49378276 0x24dc15e81b70366 0xc0c5a549378276) (w 0x21c54f4b37966e 0x24dc16089bd032e 0x4fa09dc13b000a 0x2d6a487c081121e)) (q (w 0x1fca403c149100e 0x4ec40349378062 0x21c0d981a4900f 0x19825adc209040e) (w 0x25941694b6d8292 0x2dee0cb829696df 0x2df654585bd13fd 0x113a5bfc4150685))) (q (q (w 0x24c09f4b7396e6 0x2e0e25b87349703 0x2e162f585e10ab5 0xa5c3c035013d) (w 0x27da1cac395071e 0x27425c4cb4b060a 0xcee263833b0992 0x3da5b2c5ed16c9)) (q (w 0x82a5c5c44f134a 0x138a5c6cb150336 0x10041a14b8f8972 0xa41054b9187fa) (w 0xe1c4ee4b938046 0x156a5cac5c10b86 0x11c0eb4b978a72 0x5c45af8b998416)))) (q (q (q (w 0x25a25cdc1b70366 0x24942594b9d8942 0x2e864558576973f 0x138c36086d104a6) (w 0x171425c81b30586 0x1b0c36b857d0a06 0x171416186c09747 0x140c36b8ba30b2e)) (q (w 0x16142df4ba392ca 0x211c4e185d8974b 0x161436782711387 0x16145d285c30a02) (w 0x2bc25d1cba3168e 0x29c35f83bb0396 0x14ec2b481590462 0x1b4c45582fd05ee))) (q (q (w 0x211c1fd85290bb2 0x29e36788df08f6 0x21da578c40f0af5 0x2e9e446885905ee) (w 0x16dc5a380a70da1 0x1b0c281850109ee 0x1b3c55340a79746 0x2e8c36783b50aca)) (q (w 0x17244fa4ba9814e 0x7e24fac5650ad6 0x160c4924bab92b2 0x1b3c0db85c1175b) (w 0x2a9c2b349f593ea 0x2e8c5a386cf13ea 0x9c42e049f5814e 0x2a9c5d7c5850bb2))))))) (q (q (q (q (q (q (w 0x2e8c0538ba913ea 0xae45d340a78d9e 0x2b5241ec6c3107a 0xa3c14a80850116) (w 0x10ac12249f58416 0x2e8e37b86d2954f 0x2ea636785830489 0xda25d1c4a11745)) (q (w 0x2ec620d88f5000e 0x1b2a5d9c9df0856 0xe141ed8bb31746 0x2ea436486d10b6e) (w 0x2ea61c3850e9747 0x138a5d9c5bd037a 0xcc4204bb589fe 0xec44fd4bb7806a))) (q (q (w 0x17621d8c9af06d6 0xa3a5dcc49b05fe 0x116c3404bbb8582 0xf6c1e34bbd8eaa) (w 0xc0c0a48726977f 0x143a185c30b1686 0x65c0174bc1870a 0x972017c08701de)) (q (w 0x2f161378bc38186 0x13663ab834d09b1 0x205c05f813f011a 0xa540bf81990ebe) (w 0xc0c2f585e70522 0xa2c1064bc790b2 0x3bc074883f03a6 0x1d825e4c30310b2)))) (q (q (q (w 0x172c2e14b6596ca 0x142c2b182089797 0x2f2c2594bcd870a 0xa3c0cc8bcd1797) (w 0x4f45a581d31792 0x2f1c07780e9107e 0x1d642e185c509da 0x170c2c2830310b2)) (q (w 0x140c49e8b1c978f 0x51c2e28bc70322 0x2d4c49e4bc790b2 0x2d2c07480ef107e) (w 0x20fa5e4c2c30576 0xe041c4802f121e 0x4fc05f8b530a16 0xaec5a58bc9052e))) (q (q (w 0x265c3b0402f8586 0x2343ab834d0eca 0x17ac2f3875f005e 0xc0c42c81470eb2) (w 0xd9c564402f978e 0x24f454f8087011a 0x51c01784f709fa 0x15f45aa402f90b2)) (q (w 0x1d6a487c3030eca 0x12dc487893d881e 0x2e3c3af87650ec2 0x1012487c3030b7e) (w 0x1bda4cbc339067a 0x243c3ac4b538bda 0x1fe2017c02f0606 0x1d843ad83db16a6))))) (q (q (q (q (w 0x1d642e585830966 0x1d5a487c3030ebe 0x2c143b24b558dce 0xc0c2f585e70ec2) (w 0xe141fa850a960b 0x2cd426c808d07ae 0x179c48785bf09da 0x21643b387590bd6)) (q (w 0x1366181875f02fe 0xb0c0178199032e 0x1d6422d8767178e 0xc0c341830b08aa) (w 0x91c48b8368805f 0x97420d81770672 0x12c0a38a27168a 0x65c5a6886b0c22))) (q (q (w 0xa5406181910332 0x4ec228844f0522 0x115442c802f01e6 0xa3a017c30b0606) (w 0x3b4319413b84de 0x269622789a5121f 0x2f2622583811359 0xcaa5e7c149005d)) (q (w 0x81a5e8c22105f2 0x2ec12e4bd3808e 0x2d1a5eac295051e 0x16145ea819117a2) (w 0xbc185845513f2 0x2d1a5ebcbcf061e 0x12ca5eccbd50322 0x66440f4bdb87b6)))) (q (q (q (w 0x23d4147834502fe 0x2f645d3858704de 0x2f6240fcbd1061e 0x17625eccbd1061e) (w 0xcf42488bdd8a62 0x12cc1db85d897bf 0x1b444a886c897c3 0x2f84423835b06aa)) (q (w 0x1b543678bdf11ea 0x2e9c17b832b041e 0x17845e8881f17b2 0x1b2c18786d90bd6) (w 0x11545eb86d908b6 0xc2c0ab86570cee 0x207e1878bcf005e 0x81c45281d30121))) (q (q (w 0x2d9c52f81990416 0x269455d85d892a3 0xda24d2c1d303ce 0x941448451079a) (w 0x29144d28209040e 0x2cf436449a58966 0x2694244884714e6 0x1b4c366811d0d9e)) (q (w 0x143c27149a5861e 0x12e44d28199148e 0x1b2c4a8830f168e 0xaf436c8b4708b6) (w 0xb0419483250572 0x55c0a88699103e 0xbc5e786cf0cee 0xbe185830f08aa)))))) (q (q (q (q (q (w 0x26f440fc1491119 0x25460a1802f805e 0xc3c3628155005d 0x2baa017c9510606) (w 0x2f4c1054951810a 0xfd42018958934b 0x15a40f485d89577 0x6e40da820a95d7)) (q (w 0x2cd45e683d6967b 0x24240f685d8974f 0x524496842b048e 0xfd41f584af048a) (w 0x1f4a5e7c08d0156 0x136a5e9c337073e 0x21fa5ebc5eb0bce 0x179c56e4bd98bda))) (q (q (w 0x8d44fb4add8bd6 0x2e441204be38472 0x46416f4be5924a 0x2fa629f85ee97cf) (w 0x10a5f5c53f101d 0x7b41db4043886e 0x28062228a00876f 0x27725a2c0c11689)) (q (w 0x1fc03c49dd8992 0x1bee00786fa80f3 0x21ba5f6c3f310a9 0x127c549486f894e) (w 0x2d9e0bc8b669527 0x25f25bdc0f516f5 0x128437b497d8942 0x29161c18a448def)))) (q (q (q (w 0x2a5a4c8c4a11321 0x184441a4a978706 0x5860b08332906b 0x29b2199c53712b9) (w 0x1c52b4a6d8682 0x2ba60028ae894af 0x2e524a8c00512a1 0x5e45dc4b95917e)) (q (w 0x16c62ce85b09773 0x280a00bc4a5002d 0x129c5104a038952 0x2fbe24f84869443) (w 0x2a52240c49f0901 0xc1c0fc4a958946 0x56e0ad8afa97e3 0x2e72253c4a71371))) (q (q (w 0x129421d49b98a7a 0x2bee18388028877 0x281a5b8c02516e1 0x17cc4bd4a078be6) (w 0x2a7624f8a9c92f7 0x2afa236c46d14e5 0x5e45664abf8a7e 0x25fe29e897e959b)) (q (w 0x280a5cec4a11325 0x163c5104a038a6e 0x281624f8a0497e7 0x2a8256dc08d15b5) (w 0x17d457d4aa1893e 0x2e9e4858ba695f7 0x2d025fac1e70a61 0x8c3844b418e96))))) (q (q (q (q (w 0x2fde0cb8a548e13 0x14d44ce4bf99686 0x28562458a14933b 0x2ac2505c0051415) (w 0x1fba5fdc02d09ba 0x15a426481ef1666 0xbdc1954bfd8ad6 0x30065998bff8572)) (q (w 0x81c4d281e703ad 0x301615c832a9807 0x301e15e82b91665 0x2cca604c8df13f1) (w 0x14ac41e8c030322 0x52444686cf0ad2 0xf6c605c30b061e 0x1d7c0bf8b04981b))) (q (q (w 0xc0c4de830b0332 0x15a4601856b09da 0x2c1660689bd07b6 0x1d7c2f585e71601) (w 0x5fc3b084b70ace 0x79c3b2875f0416 0x82c104819903ae 0xc2c00589bd0606)) (q (w 0x17ac4ad875e9603 0x1d5c0318b050bda 0x26f442c8b01011a 0x12e451e4c0d8606) (w 0x664607cac906ce 0x10dc580808d181a 0xc2c42c8007137a 0x4fc04689389603)))) (q (q (q (w 0x2c7406180bf0332 0x2c043ac88070522 0xc0c003800b01d2 0x2c064de88590616) (w 0xd344c6813f10b1 0x1d7c01785ed0bce 0x12c30887590332 0x8241058197107e)) (q (w 0x26f45808b4d0616 0x1b9a606c30310b2 0x1d5a590c9491642 0x13c3088b21181a) (w 0x6640cb883f0096 0x2c045a6820b0412 0xc2c1818859137a 0x17b42f384409603))) (q (q (w 0xcac1358290981b 0x22ca608cc071666 0x5e40f3890914a2 0x82c0cc88b90412) (w 0x304e0a48b009213 0xa4443580c31271 0xae43f74c15900e 0x1c4584c17857a)) (q (w 0x132c2b34c1984ba 0x4f414a4c1b8992 0x18c5828b6a983b 0xc3c3678c071212) (w 0xc2c5808c13111a 0x2440528568960b 0x66410389a503ce 0x1b2458286d116d7)))))))) (q (q (q (q (q (q (q (w 0xc3c3678c071212 0xc2c5808c13111a 0x12e41e684ea960b 0x66410381e70ad2) (w 0x1b2c5828b67183f 0xc3c3678c071212 0xc2c5808c13111a 0x114c2138ac6960b)) (q (w 0x15ac60183cd11da 0x21460f88b3161a 0xda42284c218d9e 0x2c342b5885307fe) (w 0x2c1461088b30a5a 0xaf43678c071212 0xc2c5808c13111a 0x2c146108b6b061e))) (q (q (w 0x1b3c6038909057a 0x2c04609888d061e 0x24642b34b058616 0x65c48cc20703ce) (w 0xbc2f385e1160a 0x1b3c60382990db2 0x2c04609888d061e 0xa2448c4b058616)) (q (w 0x178414c8c07160a 0x2c04185802f0bce 0xc3c36c888d0d9e 0x212c56649199826) (w 0x22ca425c1ef03ca 0x242582c1990322 0x2c364d2820b13ea 0x2c345b5c0230529)))) (q (q (q (w 0x15a4582820b014a 0x223448c8c030d9e 0x2c36187830b1826 0x2c340c8883d1665) (w 0xc2c48c832b1096 0x223418786cf1602 0x2e8c366483d9826 0x12c42e285c309ee)) (q (w 0x20f41608c13061e 0x2c0241ecb010616 0x18ca41ec83d1816 0xa541478b6b0176) (w 0x1d6248cc20b134a 0x201c3af895b92b6 0x2c360cc8b949603 0x2e8e5868c1d0415))) (q (q (w 0x1d5c330834d16ed 0x17ac031808d00f6 0x6645804b778bda 0x17b42f582970522) (w 0xc2c5a680e900c6 0x1d5c03d866107c6 0xc0c4de8859011a 0x26f45bb88589603)) (q (w 0x12e45b08b778606 0x201c1438b618eb2 0xc2c043808d1746 0x26f441e87631602) (w 0x2d92143c8590606 0x2040cc875f16e2 0x1ec33083e301d2 0x30c185808d0eae))))) (q (q (q (q (w 0x26f45a687631602 0x1d7a5b2c8590606 0x1d6425c84e316ee 0x96c5ea88070b72) (w 0x20f43b18b010616 0x216418189bd169a 0xa1e41e8b65050e 0x1d6c2078bd90ec1)) (q (w 0xc0c42c813f022a 0x17b42f3834d131a 0x6643af8765005e 0x26f418582870416) (w 0x12c60a498d8606 0x26343ac80f30c22 0x82442c8303077a 0xa1c10581970332))) (q (q (w 0xdaa4c6c9bd0616 0x2d9656d8b0197a6 0x2fc5b8c291100e 0x216409f804b107e) (w 0x26f418581970332 0x13c2fd4b778606 0x3a4079883f1747 0xc0c4c6875716ee)) (q (w 0x65c0cc820910b2 0x26f418582870416 0xc3618689b4850f 0x64413a82f9168d) (w 0xc340a48919161a 0xc3c14382c114a2 0xa52143c30b107a 0x266c3ac4919961a)))) (q (q (q (w 0x59a4c6c0cf01e6 0x82c10481970096 0x1d7a5bbc0bf169a 0xa445ac82991042) (w 0xbc2f385e1052e 0x20f43b18b770ece 0xc2c42c89bd050e 0xe345f74b598606)) (q (w 0x12c5134b7787aa 0x3bc074883f1817 0x26f442c830b16b2 0xd345aa4b598606) (w 0x13c3af8c0d068a 0x20fc10582090332 0x3cc0748759169a 0xc2c01780cf01de))) (q (q (w 0x2d5618189bd10b2 0x304e42c8b59027e 0xb640de89f3112d 0xa5414b8b4904d2) (w 0x18c18585ed0bd6 0x304c03d866107c6 0x2d645aa88710eae 0x20f4181876310b2)) (q (w 0x256a4f9c9bd050e 0x17b42f5875f182a 0x21c43ab83e30616 0x256e42c8303137a) (w 0x19844ad819913e5 0x18c03d80870102 0x26f45ac8b551826 0xc2c18188590ec6)))))) (q (q (q (q (q (w 0x28f4287407b907a 0x27ce25c895b89c6 0x20f414a8b55857a 0x2d66185807b050e) (w 0x8c56a8b55051d 0xc2c10589a516b2 0x2d5603d8287107a 0x1b5436c88210da1)) (q (w 0xbc18785e70bc2 0x2d6614c8287107a 0x2d62609c14900f5 0x2d565aa807b0292) (w 0x8c05d813d0c65 0xc3c5aa8295051e 0x2d564d2820b0616 0x266e2f685e71335))) (q (q (w 0xf8c5acc1570cad 0x1f4c308836a983b 0x3086027804b07b2 0x65c0798ad31271) (w 0xbdc5a34c238332 0x12ca612cbd10656 0xce419e8429080a 0xc2c0c88c24984f)) (q (w 0x1ec1878c1316aa 0x1b4427785b50532 0x66460986d50db2 0xc3c2f385e116aa) (w 0xa1c41e830b005e 0x1ec609888c80f7 0x1a6034809e80f7 0x93c17680c704cd)))) (q (q (q (w 0xa1e51d84f484cf 0x20f603d820f1709 0x28ee58e819702c5 0x23225aac2890419) (w 0x232642c830b01de 0x2e1607480ef15cd 0x1362570cae1107d 0x5dc1bf82d90b42)) (q (w 0x201c0cc824706d6 0x2fc14882970366 0x21c40a18ae1000e 0x1d5c0468aad170a) (w 0xc0c5b683e30292 0x1524186807b0616 0x1d6226cc14707b6 0x21c430880cf181a))) (q (q (w 0x1d5c5568987068a 0xbc0a3866107c6 0x2041ed830b0606 0x136626c8149061a) (w 0x18ca5b6c40f17dd 0x2314609c08b010a 0xa5412d815501f2 0x2d1c15c8199051e)) (q (w 0x2372462c2270442 0x172c13b4c258116 0x3e4193825b0166 0xdac1bf81550966) (w 0x89c1108b470572 0xc2c187807b061a 0x2b54147427790b2 0x9dc1eb8201010a))))) (q (q (q (q (w 0x8845a382b9184a 0xc3442c88c5044e 0x9de187830b00f6 0xf5c1a288ab17ad) (w 0x9dc14a817f0402 0xf6c21b88c50da2 0x89c1108b470572 0x195c1f186c90616)) (q (w 0xc3403d8859045a 0x250a13bc30f09b2 0x65c31983d50736 0x1b3c14a860b0402) (w 0x89c1108b470572 0xd0c24884b28c17 0xf541cd8355088e 0x3094609863307ae))) (q (q (w 0x9dc365860b01da 0x8b432b83e30d92 0xf6c26c88590d9e 0xc3403d830b061e) (w 0x136612d828e84ef 0xc34305c199171d 0x298c36c48ab8616 0x2d1c45586d109de)) (q (w 0x1ec18682270442 0x13b442c830f0616 0x83c2f585e10ab6 0x2f82455c07b04ee) (w 0x231617b84b1095e 0x250e3af893f0ecd 0x345ebc00f15cd 0x2f861108227159e)))) (q (q (q (w 0x18d241ec2771079 0x884567800d001e 0x1e9c3af82b9044e 0x30a615c800e9827) (w 0x24006800f0c91 0xae416086498f6e 0xc2a615c1b70442 0xc0c1868b4d15c2)) (q (w 0x2d5409f4ae19156 0x2d56455830d0616 0x1d842078bd90ead 0x454026875b0bf6) (w 0x2264570800516aa 0x2d340f188070eb2 0x2d2c3b2830d1156 0x1ec0db830b0576))) (q (q (w 0x2345b04ae18606 0x201c18188ab061a 0x2b840058a9f000e 0x1bda5aac8ab061a) (w 0xc0c5b0c76104ee 0x2f645b2875697b3 0x8040cc8c130eb6 0x2b84003800b16aa)) (q (w 0x201c61587670eb2 0xc3403d830b0606 0x3a45214ae19156 0x28ec5c288711487) (w 0x2f3c4c34b55811a 0x308448580f30c22 0x2d965aa808d000a 0x27ec50c837f0b89))))))) (q (q (q (q (q (q (w 0x17ec5d3839b10ae 0x2d540028c2116ca 0x1ec1858757011a 0xc0c3ae88ab061a) (w 0x24e45e28b0c90af 0x3cc1488295032e 0x22ac2a4830d0616 0x2d945b0875896cb)) (q (w 0x1d6c2678857077a 0x2b0c5ae48578606 0x6642f583bd0726 0xc0c3b0830d0616) (w 0x12c45e34ac38382 0x13c56187571292 0x3bc07980811132 0x1d7c0cc8ae3163a))) (q (q (w 0xc2c181875b10ae 0x91a42bc8ab061a 0x215c3b34ac3939e 0x22aa42bcae10606) (w 0x215e42b8ae18292 0x2b8c49fc93f0ebd 0xc2c18185eb0bc2 0x9dc186807b041e)) (q (w 0x1d7a5b0c85715c2 0x9a427782970332 0x2d240db82d9107a 0xc2c1818ae116c2) (w 0x215c2d0830d00f6 0x6e45418896907b 0xbc2f685e713e6 0x1d64067854900f6)))) (q (q (q (w 0x20f442b85a101e6 0xc0c186830b1156 0x83c2f585e1127e 0xc0c42b827700f6) (w 0x20f40cc893e907b 0x83c18185eb0bc2 0x215c13b830d00f6 0x9de45581490616)) (q (w 0x2d744fc84731291 0x184413784b912b6 0xae4027804b051e 0x14040800d041a) (w 0xae4567483d8332 0x8bc3d7863f1476 0x215c6148b1c90af 0x88411387af107a))) (q (q (w 0x5ba41ec199045e 0xaec14b88c901d2 0x2d2c1858b1d04d2 0x9dc3b1822b044a) (w 0x215e181807b061a 0x138c5ae85631291 0x12c30884b9112f 0x14040820d009e)) (q (w 0x66441e876310ae 0xc3403d830b0606 0xbc606483d84ee 0xc2c3088759069a) (w 0x22ae181883d0ebe 0x22ae45580cf027d 0x1d8c1868b210eae 0xc2c308883d04ee))))) (q (q (q (q (w 0xfd43b148c98606 0x1d9249fc2770606 0x2ab251dc30315ba 0x1d5c51d834507ea) (w 0x1d84106817f1156 0x232409f8b85009e 0x1d8c41e875f0616 0x22ae181830d04ee)) (q (w 0x2dc2464c8070521 0x261c5738b8504b6 0x20f41858757127e 0x1d8c11582251696) (w 0xc0c03d830d04ee 0x179c502493f9156 0xd343b28a3b805e 0xc2c60a87590eb6))) (q (q (w 0xef4181883d0ebe 0xce41b44a83927e 0xc2c20e841b1846 0xd3451d4acf861a) (w 0x28ec49c87589477 0x8343ad8765159e 0xc34541800b0096 0x22ac181883d0ebe)) (q (w 0x24fc4c6893f077a 0xc2c01785ed0bce 0xbe181883d0ebe 0x804074825b052d) (w 0x2d2c185802f169a 0x9dc3b1822b044a 0xbe181807b061a 0xbc002819710ad)))) (q (q (q (w 0xbe0a4830d0616 0x2162181c34d1409 0xc3413b802f120a 0x113a017c30f00f6) (w 0xe4c28f407b8856 0x2694011809084ef 0xbc361430b8416 0xc3e6018568861b)) (q (w 0xbdc5fe451f845e 0x147c0c8828910ee 0x21da28fc22f03e6 0x22e46038b4104ea) (w 0x249404884351212 0xbc1fa84af0962 0x147c0ab822f1836 0x2f4005822f1726))) (q (q (w 0x1b9228fcb430166 0xbc41ec289134a 0x2f2242bc22f1726 0x249407c8c090856) (w 0x6640aa83fb0962 0x1b941038567010a 0x212c0f281ef17fa 0xbc0bb81711212)) (q (w 0x8bc5c98c1b03e6 0x216628f885710ee 0x26940c882f71681 0x21641178b930dca) (w 0xbc28f885710ee 0x215c0aa80f690af 0x147e1178b930a3e 0x147c1178c1b1821)))))) (q (w 0x205a42bcb430322 0x12c404885c30016 0x2ff4052829107ea 0x215c0bb89091096) (w 0x147c11781f310ee 0x212e5a181970322 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2028466291749516060052333485178886),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,35667370358692378021806087),(23,516155),(33,778327),(52,2951834862553510510599),(59,792729752825897095),(60,932325396946477102),(61,1103500670391722134),(83,1121528809910419486),(91,116560246309013),(111,118211795427475),(114,1121496924475826311),(146,10604478619),(147,475423985564098357048937594902),(157,1103483076057931942),(173,2089335797133173826439968242941962),(176,29922832695026112912244742),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,95117554827398),(183,99515601338502),(190,194620672491619),(199,10847144912192706764806),(207,8523413684433464967302),(208,1035929631336022183),(209,12885680192),(210,1035927981128999046),(211,8523422700980246069390),(230,2170465435547780508135207559380998),(232,2150183021712667094620374800023562),(234,11678351531),(235,11544125578),(236,11678343306),(289,1080969475564880016),(290,125358554357967),(300,282280554095039643588122443794),(302,12081062034),(305,95663820357678),(307,35063091785704367160795161),(310,136355885252788),(315,4058770143805837008938),(319,35667554709024130099240998),(323,2434149150677748454006948261855266),(344,7785057487640853307495),(346,2434136757675242939008448914014232),(385,35667554893689309155221583),(389,62266173752288553118916752),(390,10603716638),(391,1085481871218172070),(409,4722875446807444717585),(410,14794739153262386675778),(413,127008962691278),(425,12027736550504451858438),(458,2028466291749516073564784185065478),(460,12175328519691929477130),(472,69521389052606440527167622),(474,125359158403281),(475,15906513073),(476,72846340947973834312122568),(481,3948026620171965292614),(503,932357836364963985),(537,1035947225669755014),(541,4353827965996922167366),(550,4353954082179651166263),(562,544971292731129894),(566,136903627759817),(569,1121521666105155791),(570,1121521666105114777),(572,125358889861273),(576,414381199336292426),(585,1035943925054292115),(589,125359158263965),(590,950311204596441162),(595,4353827965996116467737),(604,227),(605,1884387),(606,136355079839911),(620,828762948898177171),(623,15235342503),(627,136903694680245),(634,13282196222757367775272),(644,1117024664621465768),(645,1080992019110232232),(646,1117020816129196200),(647,1117024664621220008),(655,8892199934473958252607),(659,1639371844329504812),(664,131957301805228),(675,122105640351707897185026094),(704,1675405039931916340),(708,414381198463688735),(719,123314861355260900778098742),(728,4722911482202070376473),(763,1819525176011653184),(764,14351864145614343323654),(765,8486466158039661658246),(766,15089887040847405711394),(767,3318029),(768,14315123789751604543522),(769,14499591230488700059682),(770,14647165183078376472610),(771,14794739135668052885538),(772,14499591248083033849922),(773,127558852468911),(774,3186983),(775,1040450275608092807),(776,968374535870169230),(780,136127569817955574348880391086603411529738),(781,1801510777502171200),(782,14647165200672710262850),(783,3187043),(784,14942313105852063088706),(785,15052993570294320398402),(786,3187015),(787,5571448169104933314610),(790,3318097),(793,711649014735487006),(794,1035908187906162790),(797,13466573562360965169186),(798,80273610948722),(799,1080944184179867760),(801,1121523865061171369),(803,702641815480746012),(804,1116991675178483832),(805,80273610948714),(806,64685206127272410331078795),(807,396364600662482975),(808,517964540790104090),(812,100067235586094),(829,684627416971264024),(846,118761216123083),(847,9187582063123053093072),(862,114363101438023),(877,770176016668516450),(878,1121531012692148424),(880,819735405792378934),(882,80273610948666),(883,932356186829086879),(885,927821796849270862),(887,963869287847886934),(888,80273610948698),(889,7822338331537795268742),(891,3948067152569081397327),(893,1026919683100868776),(895,4722897966456460001342),(897,3948026620722459328591),(899,1117024664621359281),(900,118211594018951),(901,132506990280785),(903,116009685147786),(904,972895730904776839),(907,113261912383542),(908,118210788794518),(909,571996610133431802201134842000),(910,9150404751430072582169),(998,864786795631353905),(999,126457662546031),(1000,9187518998982964994201),(1001,113813011112078),(1002,118761685925959),(1003,4464607518978239905862),(1004,616559429417641872169948921904),(1005,131956831797359),(1006,33247747651866065744683025),(1007,4722659250934043238417),(1008,1121523865061171383),(1009,4722875425365827190801),(1010,38689795484596856279998481),(1011,105565331505215),(1012,4722911454162846089241),(1013,126450682552347),(1014,8486150848330982481935),(1015,810743601982406702),(1016,6161744005855139651682),(1017,16616688715103144019930474951534026758),(1018,74962256293719262832951494),(1019,972895730972352647),(1020,954878032853188672),(1021,8412692695292820635790),(1022,132505044336838),(1023,33249260347934903160397866),(1024,544987786076618777),(1025,4722875425365827190831),(1026,8855139778499468304443),(1027,118209916428351),(1028,136354878636151),(1029,131956831281259),(1030,136354878374007),(1031,33249407921889691860066318),(1032,11677474879),(1033,7637848342013284106256),(1034,113812742217870),(1035,16443138194),(1036,936862535705477259),(1037,34156212980577554080808998),(1038,74962293209726508034818248),(1039,12953436223),(1040,38690090871220856651710520),(1041,136904768725208),(1042,1121528814205984944),(1043,132506990739663),(1044,968389382498336903),(1045,12876277769596593307714),(1046,1044962122311065775),(1047,559606930624056423382736355374),(1048,1121523864993988761),(1049,576496490458251295),(1050,6752224487990373728342),(1051,576496490458341424),(1052,125907034644600),(1053,14362591327),(1054,458093129385880197900897665082),(1055,864771402066083904),(1056,2028448957264014187371642338213922),(1057,1040449725382910154),(1058,972895731106177177),(1059,15302631624),(1060,6715326474797279764510),(1061,72844901903752409575047231),(1062,716150961873731630),(1063,4353954082181329248306),(1064,75264192533108759976198192),(1065,125358889951436),(1066,1121528814205796553),(1069,1040432131183337622),(1070,1121530462063755417),(1071,11548112178695171801122),(1072,8486326530506415587462),(1073,932341891634380959),(1074,14315123807345938333762),(1075,136353804116026),(1076,1117010365936230430),(1077,824241204979908742),(1078,788217356300238987),(1079,396364601467789343),(1080,932341340804694166),(1081,136352327721024),(1082,117660630048832),(1083,1085473625686343855),(1084,1116998271308406814),(1085,136905372663992),(1086,1040449725382910094),(1087,3948026620172099510298),(1088,1117010363989803073),(1089,132505983918158),(1090,136352327802993),(1091,9187528005075795230806),(1092,132505111470256),(1093,62871780463815627174445190),(1094,11678236735),(1095,10603716655),(1096,927837191353647150),(1097,15369617503),(1098,131951999442974),(1099,40047679169252616948718225552355614854),(1100,1040432130981970062),(1101,74962293182703809416765640),(1102,126450683011155),(1103,113260301770782),(1104,1035913683047817277),(1105,85769557909565),(1106,1085481321395232934),(1107,136350046027871),(1108,576496490189815839),(1110,4058499894839288782862),(1111,972895731307430035),(1112,1035923583082487942),(1113,74962293209726508034556072),(1114,16107036775),(1115,1080959577744744497),(1116,869295345141883022),(1117,14362271847),(1118,1035914786183626779),(1119,16711983288),(1120,16107552879),(1121,35666521691354353029660697),(1122,9002952466407401857196),(1123,1116994424628682904),(1124,7932924208294122405951),(1125,1035927975893524519),(1126,950324400346783842),(1127,6530642832140206948366),(1128,16616688732438838669006218255830958086),(1129,7084382990303170535576),(1130,136353267253343),(1131,508963937799643153),(1132,6161744005855072501830),(1133,1116998267818156087),(1134,936862532081139847),(1135,136904500256972),(1136,11879669898),(1137,118761684885575),(1138,797207507151339576),(1139,1116976274834137143),(1140,1116988373153439787),(1141,35667111987164711735386134),(1142,1085492868750647503),(1143,9150449853405299318936),(1144,4722911454162846146608),(1145,38689795687281930933755921),(1146,118761685942470),(1147,427877702687981597),(1148,7084261359569871495198),(1149,34156212967058508525740046),(1150,136355885293748),(1151,4353683833214512390169),(1152,36574359754197344811474969),(1153,35667554709024130099240982),(1155,5571448169104933314598),(1157,96218677321870),(1158,1026938926232289430),(1159,64986515024269059350904862),(1160,869298094457880745),(1161,69823878608786598065922194),(1162,1085497268072218825),(1163,132505916866767),(1164,75264635363083714307678358),(1165,508958989057720337),(1166,4464643520833666670617),(1167,1080943079768596527),(1168,4464621029226829250616),(1169,136903694032953),(1170,132506453704913),(1171,9150449786876590481433),(1172,4169459600052776591377),(1173,113261912252470),(1174,8412683686994054316182),(1175,75264635363109006095352008),(1176,113259898986520),(1177,14362984543),(1178,1026942225639629000),(1179,136123913954124955811270482328714163101705),(1180,8486470663288824971398),(1181,136904768684245),(1182,864754356212883520),(1184,118211393167510),(1185,5030607092156847757017678348812336),(1186,1062970470956474549),(1187,1040449725315760270),(1188,936862535503962271),(1189,1085485721589465289),(1190,8855301946026721869968),(1191,6825840304956765888600),(1192,7933036814229268979851),(1193,35667481138244809449087014),(1194,711647911263723535),(1195,963856087936098331),(1196,927828394320977935),(1197,9150666051479267508390),(1198,38689795687281930866655249),(1199,927828395126538267),(1200,977398780709625990),(1201,576496490391142429),(1202,136905573990569),(1203,6715398548333900587023),(1204,4722911481653858385982),(1205,4464508405146586365969),(1206,2028466290842674116885172300431366),(1207,270248416054075421),(1208,136903627784342),(1209,4353683833214512390166),(1210,4353940568632795340862),(1211,1121528813870252208),(1212,4353823445353052389407),(1213,596749967542816792195078012953),(1214,3948017612972643049501),(1215,481939042305957930),(1216,4722875449008146145360),(1217,1080950782457413659),(1218,62871780463815627778539664),(1219,114363102093451),(1220,4722897959308023545903),(1221,1085494518957547718),(1223,8412683685340961161351),(1224,4243215057748501389391),(1225,4722897966455855898686),(1226,1085494518957400233),(1227,1080981022584717456),(1228,1035925232752582790),(1229,3800425643785434161174),(1230,544997684231815238),(1231,932332544376094859),(1232,9187577559523492823249),(1233,1121526614914212056),(1234,96768768655499),(1235,114363102478471),(1236,132505044336775),(1237,1085473625686343849),(1238,8486475169637500305608),(1239,8486466158589753508040),(1240,75264635363109006095343816),(1241,136903963369680),(1242,11677458478),(1243,8486331036855090659496),(1244,38690090857706758429335614),(1245,3468402267056396263455),(1246,12886327359),(1247,33248374904215516744073247),(1248,15906570445),(1249,75264635367611505405657276),(1250,106114549399582),(1251,1040449725382910156),(1252,950360688727310483),(1253,1121523315976634537),(1254,1044962122311065769),(1255,1121523315976364201),(1256,8560329705974331457736),(1257,1040455772629418119),(1258,3357586677581343965215),(1259,1121530463808970968),(1260,1121502422369616022),(1261,3357586677030984171551),(1262,1080992019110232231),(1263,9187514494833246453960),(1264,936862535503962251),(1265,4058644027621698166801),(1266,35667370430758769427931215),(1267,8486470664938361307336),(1268,106114683740217),(1269,1040450275608510671),(1270,1121528814205984976),(1271,4722875425365827223599),(1272,1026939476256555165),(1273,1117024664486740134),(1274,7637780809464317075622),(1275,819754099772031030),(1276,1121530462130938039),(1277,114363102494918),(1278,100067437764751),(1279,1044962122311327951),(1280,14564352151),(1281,508950193568473105),(1283,72846488431799445993537592),(1284,1121523315976626377),(1285,10470252679),(1286,100615380738099),(1287,828762948696940713),(1288,4353954082181329248338),(1289,292188609947429304022713688143),(1290,3468397760158234009629),(1291,7600923336362504347663),(1292,69521130771167260804972683),(1293,69521130771167260872106184),(1294,8486466158589753524424),(1295,1085473624813813926),(1296,4464643538428000198681),(1297,119309226336310),(1298,1085463728873414798),(1299,792729753094414482),(1300,4722897969754390782014),(1301,571990564581816351695794421894),(1302,4243246592293017018442),(1303,797233348962942992),(1304,4464621024826768957457),(1305,8892380097151891718286),(1306,132506990485703),(1307,132506990485680),(1308,101167351095335),(1310,127008761258150),(1311,833236304170303548),(1312,1040450275608019079),(1313,828762947421692051),(1314,14430118089),(1315,127008090284233),(1316,33249408066022474269712398),(1317,72541969292404120854446136),(1318,972895730300870791),(1319,8486479672687237652682),(1320,1121502422705299632),(1321,8560329705972183711912),(1322,100616455241874),(1323,127005875232903),(1324,9187564044325960188108),(1325,1121521666105204940),(1326,1121523315976560841),(1327,1040450275608289415),(1328,8560329705974532849870),(1329,136904768413877),(1330,35667554925223303713710150),(1331,1121523865061089449),(1332,1121523315305275561),(1333,117109666349102),(1334,1121528264047395029),(1335,1121526064352821429),(1336,972895731240788169),(1337,118761685901513),(1338,1085463729074946190),(1339,7342335626572550955106),(1340,819750800968704143),(1341,932356186829086859),(1342,1049453076279804105),(1343,972895731106373779),(1344,968388282987151561),(1346,1121530463137759433),(1347,1040455772629557383),(1348,14564352146),(1349,1040450275608486035),(1350,74962256293719262833090758),(1351,1121523315305160857),(1352,132505044336782),(1353,517963990832963606),(1354,4243161012903637934105),(1355,14564319433),(1356,131953610055734),(1357,119311374639250),(1358,517963990832963654),(1359,96218408665226),(1360,517964540790104138),(1361,8486322025257252274310),(1362,792729753228722314),(1363,1103507267193020623),(1364,1085463728604979342),(1365,1044962122311000233),(1366,936862535235526815),(1367,932356736584630410),(1368,1049465169229701254),(1369,1040428282691272873),(1370,1085497266528559277),(1371,3948026620722459303962),(1372,7121240444704291709071),(1373,1085482419764977679),(1374,96218677100583),(1375,486447590205251631),(1376,6161707950666083065870),(1377,5050914272351927793952714355212432),(1378,810742502202163314),(1379,972895730300936330),(1380,15503769766),(1381,4058765635257266298927),(1382,9150670557827942441133),(1384,3505174140419878133785),(1385,968389931650171026),(1386,98416425255046),(1387,11477000330),(1388,8486322025256245641350),(1389,932353986262196362),(1391,96218408771726),(1393,1040432681274695830),(1394,6161743979463571816470),(1395,788210208669253766),(1396,532376785629993634439898587275),(1397,9003096605237595209901),(1398,4722659249284171669521),(1399,968391031765778567),(1400,4353949569234779168818),(1401,1040455773166624934),(1402,7342335626572483805222),(1403,69823804979453883109982342),(1404,8486326528305781686406),(1405,62126769504303),(1406,648580472641036335),(1407,15369437304),(1408,69521130766659259036942470),(1409,125908511481958),(1410,614091105974070521880817033383),(1411,1044962121573064870),(1412,15369633904),(1413,8892393611251523592342),(1414,75264635363083714307678375),(1415,9187577545776375971992),(1416,3947882487940049682479),(1417,8486326528305781686415),(1418,127008760782983),(1419,972895729025728659),(1420,963870386017198219),(1421,427877702755115056),(1423,1121528813870399654),(1425,4722659250934311673873),(1426,4464539943539593912337),(1427,87421577478282),(1428,4243246592293017018410),(1429,68915892971992665942253714),(1430,1040456873080905927),(1431,932357286340444298),(1432,14832722058),(1433,8412526042313250930856),(1434,1049465171377447046),(1435,7084360466806669983807),(1436,414381198463721498),(1437,819705165262708790),(1438,128104850071694),(1439,12214329375),(1440,98967590600762),(1441,12215107647),(1442,14832787611),(1443,810742502202261534),(1445,864790096045736000),(1447,864749957629435968),(1448,34760676079558595959185450),(1449,32342566113845914806902847),(1450,7637780809464249835658),(1451,11678244927),(1452,106113475526672),(1453,69520060742900351029821599),(1454,8523413693231168536710),(1455,101716571013289),(1457,121510397894802),(1459,1117025214175502509),(1460,824254950485901447),(1461,828762947891355783),(1462,517963990765748250),(1463,616567892008974101967443230872),(1465,532377692582626275441148887190),(1466,69521167678165653793161350),(1467,62871780211568413543907354),(1468,1085495068847669424),(1469,968374537145409671),(1470,75264155684704447117074579),(1471,8412683687543608770707),(1472,510083890325488161882828259462),(1473,8486321992267675230262),(1474,6752296548333794738314),(1475,2951807840956283232270),(1476,7084369478404239851583),(1477,65289927304997658451706002),(1478,1040455770549117063),(1479,15571148966),(1480,125358554357905),(1481,96768768532615),(1482,9187577558973266985127),(1483,4722875446807511826479),(1484,792729753228763302),(1485,12416573609),(1486,4722897966455654572094),(1487,1085492869287575764),(1488,47756923828860033461272606),(1489,69521130766643865874161798),(1490,136904768684213),(1491,576949579437753854169768378502),(1492,1117024664621359272),(1493,510079054068609174386283765802),(1494,1121531013564760273),(1495,1121526065158389941),(1496,69521204589671502350762184),(1497,131957033476281),(1498,1121523315976249510),(1499,16617053857904990317674203731435069449),(1500,1099008064873668765),(1501,1121502422369714342),(1502,1116976276444995642),(1503,7711234470451952009230),(1504,1117024664621293736),(1505,14161445043),(1508,8597218685024632193230),(1509,136903694876856),(1510,70428415436174596618125454),(1512,106115221545133),(1513,113812943519882),(1514,101167352152230),(1515,564555066033151200969620537478),(1517,14765719633),(1518,9003092092840800911532),(1519,1099010264769462444),(1520,8412584591307564245134),(1521,8892199938323725557814),(1522,68916594078870756385980584),(1523,2287666513556575346717),(1524,4722897966455855759407),(1525,3947882487389555646478),(1526,1121528814205788361),(1527,409875400350056474),(1528,4058576456583313965070),(1529,544983389170819097),(1530,131957301805227),(1531,824254949143756935),(1532,6457072077012638687295),(1533,128106460790951),(1535,106115154485424),(1536,68915892985501815422681256),(1537,130303940485286),(1538,869298094457921712),(1539,68915892994512863035252908),(1541,792729752087707787),(1543,1040449175492542598),(1547,7121276478999942758446),(1548,8486313020257289437351),(1549,16175112368),(1550,7121154843320854896670),(1551,596756922039412339352549040271),(1554,936862533691826311),(1555,8855410050012246818960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394622,get4 s2394622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c60382c116cd 0x2d0c1178c1b0332 0x307c0f38acc9097 0xa541178c1b180e) (w 0x215e117820b040e 0x147c5a1884b0529 0x2440038bf890b3 0x301c0f38569014a)) (q (w 0x147c60d885710b2 0x269410582071686 0x212c4ec822f1096 0x244228fc51f1686) (w 0x147c446484b8472 0x125e24b88528a3f 0x2f5242bc1570481 0x1840f84859836a))) (q (q (w 0x34007816880c3 0x256a0f8c4c70012 0x3c0b148ab8332 0x1e12484c00d120b) (w 0x15ea488c67107c6 0x89c195493f896e 0xe1453e498d859a 0x111c07c49d98a16)) (q (w 0x28ee2768332940b 0x243a53ec45b1525 0x2e84368490f96f6 0x2b3e0128b6a9507) (w 0x2b761c283830b89 0x2b86234847b01f1 0x256a58ec2190cad 0x3b41484b218372)))) (q (q (q (w 0x2d360cc828e9693 0x11e023804f07a9 0x230a5b0ca930d99 0x3cc57148c3854e) (w 0x2a7c027889696cb 0x2d7404688990416 0x225e25c8a570332 0x119c1eb813d08a1)) (q (w 0x3c33d4b6b86aa 0x1a34004868d001a 0x34004864a96e3 0x5925d0c7ab001e) (w 0x1baa5e2c00f0012 0x1df4007800d0012 0x1dfc0c4872a8dd7 0x2f3e01782e0978f))) (q (q (w 0x170a5ecc55f0b81 0x1ee25fcc5d9095a 0x98a5fec5430a7e 0x46435649b5936a) (w 0x2fac2a187b89813 0xbc5f54c0d83f6 0xcac5ec8bf89823 0x2fe625b8abe97b3)) (q (w 0x294a5f1c28f17c5 0x213c31a4c1389ee 0x9e42cb82531826 0x8d40b181f117c6) (w 0x245628ba10dca 0x161437d800f001a 0x21dc5ec857d099a 0x26ae19582351356))))) (q (q (q (q (w 0x2c46129802f1621 0x2e845888a1f0fdd 0x2b140b28b4105ca 0x3c006800902c6) (w 0xbdc17c85a115fe 0xa3c4fb47ef9356 0x3c00481630fde 0x168457f800d0df6)) (q (w 0x1fbe4d582f705f2 0x1d3250fc06b1159 0x17342e04b119322 0x1fbc4d5850317b3) (w 0x26ae2e885668fdf 0x2f8e01783110e49 0x1fba604c1211811 0x16f44e14c15864a))) (q (q (w 0x307e26485b90a02 0x16fc2ec84ab0ac9 0x308e19485669843 0x30563f78c15183e) (w 0x16fc2c185d5173d 0x3054265852911be 0x140419289c2983f 0x14a446f8c1f0b72)) (q (w 0x1fbe3f78c150996 0xc442cd818904fd 0x305660d8b329387 0x307e0bf81c1040d) (w 0x1ef2030c1d900c1 0x35434341d98b36 0x165c1404c2981b6 0x72c39b4c2b84a6)))) (q (q (q (w 0x1e6a617c725185b 0x1e743d0874717f2 0xbc2cb827e9863 0x30ce0eb820884ff) (w 0x1a6261ac005004a 0x1b2261bc11d0242 0x1e1261cc4a10946 0xf0c395874304fe)) (q (w 0x14f41e34c3b9872 0x1b343bc806d0952 0x1cda61dcc3b0cce 0x30ec3e1874f04fe) (w 0x13840bf8c3b868a 0x30f614c84b909c6 0x6cc0d08c350349 0xa0c61681fc8343))) (q (q (w 0x1b5c5fc86d0985b 0x30b65fe8c2c97f3 0x30b661682830e49 0x1a0436180d70e89) (w 0x19fc06b872c987f 0x2fe43694c419852 0x1142621cc3f1882 0x30b40678c431876)) (q (w 0x2fe43614c2d901a 0x3543474bf98da6 0x278c32e4c3b8312 0xd1461d8c458e56) (w 0x2ff40678c4308a2 0x29243954c3b97f2 0x94c3de4c438e6e 0x310c0c489730e9a)))))) (q (q (q (q (q (w 0x30e46168bf91876 0x224455d8bfd1862 0x30f440681a11806 0xfd41ed85230532) (w 0x72c13b41a18806 0x1bac37882778a7e 0x3c0048ba11682 0xaf415c8c17001a)) (q (w 0x12c428f81a1180e 0x15ac0aa83f50292 0x132c291852b0652 0x7e20d0c7ef1846) (w 0x340084891805e 0x3c00486348023 0xcaa4b9c7a7001a 0x27124d5c1a11356))) (q (q (w 0x27164da87150946 0x72c5fcc1550d01 0x301e0c482a703ee 0x62460388e903ed) (w 0x305e0aa8690980f 0x1a3a611c7c5054e 0x30b63df82a702aa 0x30b2562c00f1589)) (q (w 0x301e5fe8c23180e 0x52436089671121 0x83c39287370396 0x19aa611c22f047a) (w 0x224403586711386 0x30b43ff86d0985b 0x1ac0c488ac985b 0x197c3a686c31863)))) (q (q (q (w 0x30ec0e58c2c9877 0x301c5fe823d0292 0x26ac107822f138a 0x23fc3694c2d8fde) (w 0x94c0aa81490d22 0x301c61687c30e9e 0x27145f18bfd1846 0x12e43f78a53101a)) (q (w 0x26ac1178239041e 0x95c20980b0980f 0x56c068c0c501a2 0x224460681c30392) (w 0x1b4c61b86b500d6 0x5540a481510d22 0x1f0c3dc866d04be 0x30365d087a90ede))) (q (q (w 0x30340e58c3705c5 0x271411a823d041e 0x30364d58239045e 0x104c0c581830399) (w 0x1ac2bd81fb03f2 0x1b0c2c584b704be 0x1d5432f874d1682 0x1d3c3a987490e82)) (q (w 0x9240a48151181a 0x8f410787ef136e 0x8e411789c5046a 0x7ea0c1c1a11356) (w 0x197c0a486c300d6 0x19b403586d28317 0x7ec0fb81a18396 0x12e4271817f0316))))) (q (q (q (q (w 0x83c11e822f138a 0x60e0c181491356 0x1e440c5c45b1529 0x5541ae86d30d22) (w 0x1f143c084e10292 0x151429f8bfd0f86 0x271425c87ef0306 0x147a0c1c9ab045e)) (q (w 0x1ac5f54c0d8292 0x1d1c33381490d9a 0x271460681830f3a 0x26ac117823d041e) (w 0x8f603588908307 0x8f20c1c183180d 0x1b5c448c53f0396 0xf224d5c7c30ce2))) (q (q (w 0x1c41e449c58952 0xa0a603c543069a 0xbc16f4c0d81b6 0x190e27f86429847) (w 0x30b62a280711159 0x113261ec2151151 0xc24186444d881e 0x165c2ce87949887)) (q (w 0x133426485be988f 0xd341c987b89893 0x1d8a625c3c7078a 0x1ee248fc91f0f9a) (w 0x7ec5f587370312 0x151429f8780989b 0x17d42f987c8989f 0xd342a083c698a3)))) (q (q (q (w 0x23be0bb88ee98a7 0xbc3968c411855 0x315e299879298ab 0x274a62cc06b0d95) (w 0x66459049d38336 0x640c74b21905a 0x180430681f703f2 0x3176042820898b7)) (q (w 0xd4a62fcb1516b9 0x6c452946298c52 0x275601789d498c3 0x1702631c02f0bdd) (w 0xfec2b44c6589ee 0x31a623d85c298cf 0xc725dac1931769 0x100c2b44c6b805e))) (q (q (w 0x8ac11286ee98db 0x31c6244891698df 0x27213ec27d05bd 0x2e6455942df8fe6) (w 0x5fc1034b998326 0x31d61298c2298e7 0x14cc3c84c778e5a 0x31ee16485c298f3)) (q (w 0x1bba63ec53b110d 0x2ac263fc2fd05fe 0x17d41904c81804a 0x321612284b29907) (w 0x315a211c4230b01 0x17642e087910abe 0x1e442998c7c8b03 0x14ec3c74c578b82))))))) (q (q (q (q (q (q (w 0x1e4c2e48791104a 0x1bba62bcc5718f2 0xbac5f34c798a56 0x1d64017814d0d56) (w 0x1cb43ca82530d96 0x311c4814be78e8a 0x1a1c620829f0f2a 0x1cb43a2802f17ce)) (q (w 0x2f9e0a086cb0eb2 0x308a63ec21f106d 0x321e3ca825312ae 0x2f9c35582eb0e5a) (w 0x15a25f3c7590e8a 0xc725d6c5d9175a 0x31f43c9427d84fa 0xa9c0aa86869913))) (q (q (w 0x323662a87949917 0x1cb43658c8b02aa 0x2f9c3a281490f2e 0x323614c8c8c9917) (w 0x285263ccb9b18f1 0xf9c2fe8623081a 0xa8c63a855905de 0x30dc34386ab18aa)) (q (w 0x5540a886cb1076 0x14c427683a30292 0x1e5429187890b82 0x161416485d90b02) (w 0x1994377825f05ee 0x83c113822d0442 0x1cb4376878b0ed6 0x1d122c0c7ef0f26)))) (q (q (q (w 0x544172872d190e 0x554646476b97ce 0x1604365876b0656 0x5245f387451916) (w 0x141c2e3458197ce 0xbe42eb86ef059a 0x1e34423847705ee 0x28562c28c7a8ed7)) (q (w 0x31563c6884708ee 0x31543778c8d17a1 0x1b2c3b5898d02aa 0x16046458be70e8a) (w 0x1e422c0cbe70292 0x12d455f476b8a7e 0xb7601782dc98ab 0x6044684c7b84a6))) (q (q (w 0x321e0e181c9030e 0x23b25f4c02f17d1 0x108c2bd4c8d8b06 0x19140be84238aee) (w 0x5f630085fd0c3e 0x1e2230fcc410d95 0xfd42b54c8f8242 0xbac0a086aa9923)) (q (w 0x1b2c6478c769927 0xbbc5f5817c98ef 0x1994355806b0432 0x1bb43c5815702a2) (w 0x9941518189005e 0x1a1c6208903050a 0xbc3658c7702aa 0x94c3f787930b42))))) (q (q (q (q (w 0x1e5462381490e5a 0x1cb43a28c8b17ce 0x23ea2c0c5810e26 0xb0c377490380d6) (w 0x14b452c4be78576 0x2b52296c5690ad6 0x2b8c14789a51726 0x22ec5f44a598332)) (q (w 0x31de01789689727 0x1e52552c9a51549 0x6644f94c8b8b16 0x170a4f9c5811736) (w 0x298c2c2850b070e 0x27360de89cc991f 0x3152293c63b0a4d 0x6542b384e30a46))) (q (q (w 0x2e4c3a2463b89f6 0x14ac31d86ee9727 0x1d1441b820f104a 0x1e442c084f714c6) (w 0x13f423e85c48c77 0x9c4147447d858a 0x50c41d4c5584d6 0x1e3c40486fe992b)) (q (w 0x1d643cb85f3005e 0x9bc2ec46ff8e8a 0xa3c5ea8b210abe 0xc84172829914b2) (w 0x20b40cc802f106e 0x15a41fa8b5c9643 0x82c60189f3162a 0x211c590820f14b2)))) (q (q (q (w 0x1bfc25c8199147a 0x16043a2878d0f22 0x1bfe3ac87970be6 0x27ce29f85f318ed) (w 0x1e52282c5050685 0x1c4c3c8874513e6 0x1bfe3ac87970dfe 0x31bc377852b0acd)) (q (w 0x12dc26b84ed14c6 0x5fc0cc81910f1e 0x17bc45d878e93e7 0x83c14c8a5918ae) (w 0x1d14017831f063a 0x221c4164b218b02 0x315e299853b0f1e 0x16043c884b918c6))) (q (q (w 0x29bc5ea4c778e8a 0xc842ab82990a46 0x300c2dc85d894df 0x221c537820f14b2) (w 0x1e3c0cc882d09da 0x1aac24c8c771176 0xbc59082e505d6 0x12e462b87450eb2)) (q (w 0x221e2c086ff0f22 0x16dc0ac8c7f0bb1 0x15a42b282310456 0x11ec24a852907f6) (w 0x562537c78d11be 0x28dc2dc84031772 0x31bc29585670ad2 0x21ec15d82c517ce)))))) (q (q (q (q (q (w 0x27cc62a4a3794de 0x159463785b70bb2 0x237c29483fb0ad2 0x16043ca829910f6) (w 0x81a537c78d0f26 0x31e45d681e513e6 0x16043c682bb17ce 0x237c2948c6693e7)) (q (w 0xc6c10789f310f6 0x315c017878d14de 0x1d143ac8c930972 0x1bfc3c88793146e) (w 0x30824f9c5810f2a 0x174e2e585d30a02 0x1e4c4f988470b9e 0x1e3444385db0bea))) (q (q (w 0x1e3a443c6ff0eb2 0x85c3c98b930c76 0x1e443a2802f063e 0x1bbc02e83ba8c77) (w 0x160c2c28343048a 0x297424c878d0bb2 0xe341c985230eee 0x1e3c2438abf139e)) (q (w 0xb8c45d85710ade 0x1aac36581210bde 0x18ec17282eb1926 0x160401787950972) (w 0x72c3b587890eb2 0x1e443a288870e26 0x72c4ea405d8dfe 0x5044ab82e08ae3)))) (q (q (q (w 0x1e2401785710d96 0x1e443a287130396 0x237c5f3887a8ae3 0x18ee3c685290a56) (w 0x19922e9c5d3108d 0x1aac365823d029e 0x15c417583191926 0x1c4c3b581cb00ba)) (q (w 0x1e443ac8745110e 0x8f60c88bd480bb 0xc660fd817f17a9 0x1a1c1578c930639) (w 0x1d14017883b192a 0x1743cb85df0eb2 0x15a41078b1a8ae3 0x1d64649863b07ea))) (q (q (w 0x16042b8883b0e8a 0x1994644805d1266 0x1d1441d8c93028e 0x17602e85df0eb2) (w 0x1ee22b8c06f17e1 0x1e1231dc80b116a 0x1f2a37fc7c30a7a 0x2392389c58f0b2a)) (q (w 0x140c39c476b8532 0x86c190477793ee 0x221e042890a8437 0x20924abc59d12f1) (w 0x8324f9c1ef03d2 0x14cc3cf4a378116 0x14f4299878294df 0xe261c48038957f))))) (q (q (q (q (w 0x151458dc5430efd 0x2e4e27f84e89643 0x1cd25d6c5d70b85 0x2c6a5f3c59d0b32) (w 0x19fa4c4c5ef1312 0x1a0a38ec8e70e3a 0x19da473c8e7124e 0x249e21b8c4101b2)) (q (w 0x2f1258dc0f90529 0x3340894bc5801a 0x308606d8a92819b 0x15a262bcbfd0bdd) (w 0xd1454e4c678a56 0x31de150880298df 0x15c2562c7b31589 0x14e43c14571842a))) (q (q (w 0xa8432e4c798a8a 0x58c1474c7f8ce6 0x1d5c03786609913 0x1d7a64ac1fb1927) (w 0x1d5c3ad87610dee 0x32661c989c4992f 0x326e35b811b0f3d 0x7d617081f5106d)) (q (w 0x2f52170c345177d 0x13dc2e24bbf832a 0x1e2406d872e993b 0x240078010993f) (w 0x14003812a8023 0x328609087248257 0x3222651c5830b85 0x23a43e24c8982ce)))) (q (q (q (w 0x3296002836891d3 0x1952653c58b0f09 0xcbc4e24ca985d6 0x17cc63b432d865a) (w 0x7d62ee81f498ef 0x1c4e3898c8b0f2d 0x1e1a3cbc1890da1 0x1922645c72b0542)) (q (w 0x1cb2655c9f70542 0x1cb65f3878f0b36 0x34004800f0c8d 0xbfc17e8b408c8f) (w 0x1e3c2ca87bc97cf 0x1634368478f9176 0x3c31f4cad8db2 0x2bc2657c00d0012))) (q (q (w 0x1dc44204af184a6 0x24fa420c6fd0f5a 0x217c15b493f8b2a 0x217e2ed857a856f) (w 0x30b24edc1cb13b5 0x14a44f64cb1841e 0x32d60f18bc49967 0x32de36b85970d81)) (q (w 0x32e62cb85930e69 0x76665c81d90e75 0xcaa65dc95903f5 0x233e5e782e5119e) (w 0x32f63e087ef0f89 0x1f1265fc3931405 0x1cba660c7550396 0x1b52661c7a30b22)))))))) (q (q (q (q (q (q (q (w 0x2fac3c04b1d963a 0x72c3e04beb8e86 0x5dc1204cc58ea2 0x26ac3a94cc782e6) (w 0x1d0c03886c29357 0x2bf657e87509993 0x198a665c5930f71 0x199a666c7830432)) (q (w 0x15a2667c77913c6 0xe5c01f4cd187da 0x335611a832a99a7 0x3c00680090de1) (w 0x32be3d78cae99af 0x139a66bc79919ad 0x19a40084cd98576 0x1aec2c786aa8023))) (q (q (w 0x1e4c2c787c899b7 0x337e62a8bd499bb 0x1c6a670caff0df5 0x1c6e0f984a7068a) (w 0x24e2671c88f0bdd 0x339614a8453005a 0x339e144844909d5 0x271c42183b30ad1)) (q (w 0x162c2c687bc99d3 0x33b62c987ca99d7 0x33be338858b0ce5 0x2c0c5468a470fe9) (w 0x21aa678c4cf06ba 0x2efa679ca55033a 0x33b43df4bbf82e6 0x13242704ceb99d6)))) (q (q (q (w 0x33d615e8bbe99db 0x1f1c67bc58b0f91 0x329e653878699f3 0x1f1c67dc5930f75) (w 0x1dfc2c9878499fb 0x27ac21588f499ff 0xd742284d0186ba 0x335617c8cd49a07)) (q (w 0x241600680091209 0xcaa682c55f0305 0x341e14789b70362 0x2f72684c35d0ff5) (w 0x9b25eec17705ee 0x2bca03dc8fd00f6 0x111c4b04d0b930a 0x7b412049618056))) (q (q (w 0x343e08d87469a1b 0x344656289690c91 0x2942689c4f70fc1 0x22c213accc704ea) (w 0x30645ea4d15805a 0x1ac43234c19936e 0x1ac621681128c8f 0x69a68bc58d0f4d)) (q (w 0x3045c04d198106 0x113c52b8cf31516 0x1bc3c34b8181e6 0x3cc4644cf38ce6) (w 0x247e0f9891e9193 0xb8a493c279124d 0x129462942e3805e 0xf0e25083c298a7))))) (q (q (q (q (w 0x3032252c4a5180d 0x17d44014c078b3a 0x243e079890e9007 0x22ca3efc3070fbd) (w 0x130414348b39836 0x13062138c26850f 0x321a461c5911185 0x15142b84c0d82be)) (q (w 0x309e1888c768ae3 0x2312261c4c30a4d 0x15140fc452782ee 0x31360178c4c918b) (w 0x23c224fc49f1895 0x57c4684c4b860a 0x14b60bc852c82bf 0x301a468c4a91451))) (q (q (w 0xbc6154a298626 0x2ade2508ab6980f 0x2bc2226c59d0899 0xbc4ed4af18b3a) (w 0x30ae5fe8c4c93b7 0x7d2625c5f31895 0x9c56941f58bd6 0x79c5e247098e12)) (q (w 0xbdc6638c0483cf 0x301610c8c1095a7 0x2f0e1488bc319c9 0x313c34883f50e35) (w 0x313629f84b917fa 0x338a63bc53f0f85 0x14fc3694c878292 0x1c6a663c149190e)))) (q (q (q (w 0x1a443c883f508b6 0x12e45fe8c4f0f8a 0x55429f81f31182 0x331c0a48c8702ae) (w 0x1154689471b8e26 0x23043698791189a 0x2ff429f815503e6 0x52438d8157190e)) (q (w 0x1b2c2ca86d6989b 0x331e10c88ac990f 0x165433887c700d6 0x8644074ce38bc6) (w 0x1e443c9874500d6 0x2f540bf8ce30cca 0x7cc64387ef15a6 0x223c38d81570582))) (q (q (w 0x1c6e62685e30292 0x19b2407c06b1809 0x30160e58cc50432 0x1d12626cc630ea1) (w 0xf8c6294bbd977a 0x1e4422d8690990f 0x1acc08e879a99c7 0x1eec2a0878299cb)) (q (w 0x318c3aa4d138f9e 0x1f0c29d87bc9a37 0xbc31d85ee9a3b 0xf9c3104d1f8e9a) (w 0x34860da8aa487cf 0x348e3a7853b0e99 0x3496359853b0d69 0x349e3cd853b0f39)))))) (q (q (q (q (q (w 0x3132694cc630e99 0xf9a626c7bb0b1a 0x5cc11e43e787ca 0x34ae2c588d0847b) (w 0x33ac28f8c571369 0x21f44ac4c578292 0x342a43ec0631576 0x313c685c35d07ea)) (q (w 0x14f43bf4d2d8972 0x34c615e823c9a5f 0x17ba699c1490121 0x207e67588c1103e) (w 0x1d1a4dbca0f136d 0x1a0461f875314fa 0xbc3aa874502aa 0x202431d85ef0292))) (q (q (w 0x149c2c382449013 0x283e53988470966 0x83c507895d0e85 0xa645e88b4117fe) (w 0x1d2c2778d311042 0x14be29785d89043 0x2d0447e895d85f2 0x111c40c8c88987f)) (q (w 0xa5269ac0f501da 0xccc3a18d350fe2 0x30fc15c8bff041e 0x208425884ad10a6) (w 0x1d4c3a7865f096e 0x13bc69881570e96 0x33ac31d8d2918c6 0x33ac68d881f1012)))) (q (q (q (w 0x302436648218c76 0x3b441e4c3f986e 0x148c4c0483d81ea 0x88441e807b0bb2) (w 0x34c45a082f917a2 0x20f45078bfe907b 0x29cc42384b307b6 0x2ffc41e49818e96)) (q (w 0xccc59c820f0912 0x1d3c3a3811b0726 0x52436181510d46 0x11544c0874307c6) (w 0x197c40f88091042 0x26043a188d102ae 0x208422a81490d86 0x318c40f880919d6))) (q (q (w 0x346c675863b09de 0x202631d8ceb1a3e 0x18ec4048c4d0f91 0x2cca40fcc571013) (w 0x306c410cbff1a62 0x202440f822f16ce 0x207e0378c109013 0x197c3a18cbf0e8d)) (q (w 0x20f63a8874f0d86 0x17bc67c88fb19dd 0x26d44ac888d0396 0x1e0469586d291a3) (w 0x23443e087c50f86 0x202425c8cf1107a 0x52444681571182 0x22aa41ec9b50e36))))) (q (q (q (q (w 0x202441e84b91a62 0x1d544b48752907b 0x13ac1708c6691a3 0x7f45ff817f1a22) (w 0x17bc65381f9041e 0xb8628f88d10396 0xb843e289690f85 0x147c43e8d2d1a16)) (q (w 0x12e467a814902ae 0x202441e89b50e36 0x2941e68d3285c3 0x26941058c67004e) (w 0x6645ff8b3309d6 0x12e426482e1045e 0x202441e818319ea 0x1c6e1a2899c85c3))) (q (q (w 0x2692404c04f0411 0x30c52a483d8322 0x21fc3ab487d852e 0x21c243fc7610eb6) (w 0xd343c248d181d2 0x1d7c29d876091f7 0x18d429d864a9303 0x110447d87bc933b)) (q (w 0x2dd449c48fb9526 0x86e156821a941f 0x20f2156c89b0685 0xecc40e483d8456) (w 0x27ec1e88337067e 0xcf41f682ac9137 0x9bc13585d89673 0x6441034b7584ba)))) (q (q (q (w 0x28443b04c4d8456 0x28443a74c578ebe 0x272606189c899f3 0x1ee2688c49315f1) (w 0x8fc60d4d1b9a5e 0x15043c04d1f82f2 0x176268dcd1b0a76 0x14ec3694d2985fa)) (q (w 0x28346114d2b8da2 0xf62696c31d141b 0x52402e4d2f955e 0x34d6021883b1a67) (w 0x1409481410255 0x22441a412b800e 0x4ac002883b1266 0x12a43bc4d378086))) (q (q (w 0x2bb2254cc390d9a 0x20043404aed8bbe 0x258c35d4c398eaa 0x2bb433a4d398bbe) (w 0x30e469c88010ca6 0x1c8c400867c95db 0x2a7a391c8b715da 0x1b420cbc1970116)) (q (w 0x2fc2400c79b0946 0x106c4144aed998a 0x12a4414caef000e 0x1e62577cd3701ea) (w 0x18425f8c6cf0946 0x1c22095cd370256 0x3d40958709800e 0x1e0a095caef1a6e))))))) (q (q (q (q (q (q (w 0x199a577c79f0942 0x2345734c398942 0x18cc25186f09a6f 0x1e7c25186d49a77) (w 0x1d1c40786669a7b 0x34fe251879d0e2a 0x1afe38a84a30d7d 0x19da38ac04907ad)) (q (w 0x30426a0c6890946 0x34fc36986c3163a 0x12ca35fc6bf1a7a 0x34e43aa4d3f908e) (w 0x246c654865e9a73 0x2dfc4964ca9863a 0x128c3694b7f9282 0xdc1c54d438f3a))) (q (q (w 0x31226a3c5091a8b 0x5fc4d24d4988d2 0x35362338a729a97 0x353e3d084a30dad) (w 0x354653682451a7d 0x106c061894f0521 0x253e23084551402 0x206422980ed1a75)) (q (w 0x1c6c254883b0256 0x2fc42548853048a 0x350c25b894f08c2 0x206641d88011a9e) (w 0x17942f487f117a9 0x20046a78d43096e 0x17a62f4851a929f 0x253e5ee8325129d)))) (q (q (q (w 0xc841078209116d 0x17644a781a3055e 0x12402785e90a46 0x13bc2f685df071a) (w 0x350c25b83eb07ee 0x112c21588011a9e 0x2fc425484b3048a 0x350409580ed1a76)) (q (w 0x34f440c845101ce 0x18c35f44ef9076 0x34ec2778a7b07b2 0xfdc41d845101da) (w 0x206409584a90966 0x350c25b871b1a7a 0x211c69e88011a9e 0x20ec2548d4d17e2))) (q (q (w 0x229c2348d5089df 0x12a45f88d4d09de 0x10c69984ef9076 0x13bc03e87228bd3) (w 0x184446881430282 0x13bc2f481490346 0x23bc1238c3280fb 0x11ac04681470322)) (q (w 0x290c2278861052e 0x52403e80c1017e 0x17a4079812b10d6 0x31246a8407d89de) (w 0x17a46a6807d08d2 0x7b421585d880fb 0x113c12381e90836 0x242c25884af144e))))) (q (q (q (q (w 0x12c57c81471292 0x20c3088149009a 0x17a4079807d0016 0x32a203ec4ef0256) (w 0x5040d185ed0bbe 0x27240a382990292 0x2bbc0798939141e 0x4ac277807d1266)) (q (w 0x118423382ac80fb 0x13be1fa84690107 0xfd42778a731a7d 0x17a65f8883b00fa) (w 0x17a209bc13702b1 0x159235fc0431a66 0x34fa391c4c90996 0x20661fa872309de))) (q (q (w 0x1afc2f480f31282 0x1afe49985e980fa 0x12a205bc0b70525 0x12843a342938bd2) (w 0x118415648d18e86 0x12cc23389b31126 0x253e2f486bf00fa 0x280642385cf1615)) (q (w 0xa4c0798893129e 0x253e35f85e900fa 0xa4c07984b108a1 0x1afc4a783ff06d2) (w 0x1f6095807d0bd2 0x34ca149cced1519 0x5a457945e98086 0x5a61ae8a8b158e)))) (q (q (q (w 0x114c11f88ef1391 0x58c68580e90292 0x26540cc8ce90146 0x119c25c87f515e6) (w 0x1240b4846908d6 0x2c0c421835d07ae 0x34d403e84cf0256 0x253e61c86628d7f)) (q (w 0x24c40d182af1236 0x12cc23581470292 0x26cc46a84a915de 0xa5a513c6bf1a6a) (w 0x184400580c31456 0x113c5a284290836 0x1f40958147095a 0x34d435f84a901e6))) (q (q (w 0x1284356412b944e 0x14a450344a18d52 0x235449882af144f 0x50c4d986bf0bda) (w 0x5240d184b310a6 0x280409587231a6a 0x4ac3918d3501e6 0x12a2095c6bf0952)) (q (w 0x2b8a35fc12b07ea 0x339c2e14a019766 0x12e4515c9eb19e2 0xd744298d0108a2) (w 0x1f435f84cf1606 0x20ec09584a907d6 0x290e258812a8d7f 0x275c10a8b251a71)))))) (q (q (q (q (q (w 0x106c260842b14d6 0x21f40cc8b810016 0x50c49881410bbe 0x5240d18147129e) (w 0x3cc03e8a43089e 0xd744864a438d7e 0x3cc52183eb1606 0x1afc095807d099e)) (q (w 0x4ae4e68bbe80fb 0x1f635f807d0bd1 0x68a35fc0d50d31 0xa64603490d82aa) (w 0xecc4fe8568939b 0x210c5798d09138e 0x1b04251872e9487 0x128c3614a6b80fa))) (q (q (w 0x24346a044a38e8e 0x243653582a70542 0x170c014810901ed 0x34045458af308a2) (w 0x11a4254807d06ba 0x290c6784a8d9076 0x248469e4a438972 0x2434521880109de)) (q (w 0x1f4259845508c2 0x229c2548bf11076 0x34f2490c83b1366 0x1c6e25483f50e36) (w 0x94c38d862708a1 0x29ac2f285ed0946 0x20ec1f58853121a 0x350c25b84a917e2)))) (q (q (q (w 0x20ec67888011a9e 0x24841fa88a70972 0x2a346a844a38952 0xfc41f588530946) (w 0x20ec25c892107ea 0x187a251cbf10952 0xd5442345e5924e 0x211c24a8a808c3f)) (q (w 0x12a441d84a30c4f 0x128e25184af17e2 0x5240d185ed144d 0x246c57744a98946) (w 0x23540d184a90e37 0x24ac4738147129e 0x128c0a4846b00fa 0x128a254c89310a6))) (q (q (w 0x50c38e48018292 0x20040d184a300fa 0x224c2548d3e9077 0x229e0318c108953) (w 0x21c2254c4a91265 0x2ab41af844715b2 0x292c251807d011a 0x290c0d188190e3a)) (q (w 0x11ac23081470292 0x1f42f685df1a7e 0x68a46ac4a90946 0x52434686691462) (w 0x1ebc2518143028e 0xcfc3db89c71032 0xe7a19fc4a911aa 0xcfc69a44a9800a))))) (q (q (q (q (w 0x23d451a871a867f 0x24cc23383390b9e 0x128c2598147129e 0x119c41d88010346) (w 0x128c5b58933067e 0xcfe25185e9067e 0xc822f4cad10ea1 0x31c082471b8e3a)) (q (w 0x41c0638bb69033 0xd7c52640c7820a 0xb4c45f435f8946 0x208a41dc17b02ea) (w 0x211c46ac8f50702 0x224c499890d8922 0x235c39c4893895a 0xcfa48dc72b0cba))) (q (q (w 0x13dc53048939126 0x224c4d989329243 0x11b469f4893867e 0x50c0a4883b1126) (w 0x12b403e833f0946 0x224e03e80430b02 0xcfc44989b31a69 0x24ac56888d0867f)) (q (w 0x128449881a300fa 0x128c0a081430292 0x224e0bf827e8943 0x1762468c1430945) (w 0x5240d149279342 0x1ce42f486b69257 0xcfc25083f500fa 0x197a2f4c4a30282)))) (q (q (q (w 0xc8410f865515a2 0x12841fb85ed0bbe 0x17a42518141067e 0x1cf4518865c9263) (w 0xfdc03e85e91262 0x19d22f4c33f0942 0x1c742f4868111ee 0x128c0a0807d11a2)) (q (w 0x2ba22f4c4a31256 0x340457b85c30ed6 0x17b42ef81690972 0x68c1af84a300fa) (w 0x17a423484a11002 0x11a4624824514da 0x17a419f84a107ea 0x10e03e80430b02))) (q (q (w 0x4fa03ec7af0685 0x10c2f740898112 0xcfe47387268347 0xd7e55f85370f81) (w 0x1142250c1cb1189 0x1a8a251c0270046 0x1d1c3a1874f12fa 0x26ea2f4c6c30bbf)) (q (w 0x10c38145ed8086 0x114425183688bdf 0x198a1b4c0f30c22 0x1c0e36487811122) (w 0x15c23b5c04318c5 0x14f43b048018396 0x14f43bc48d18eae 0x127422748e78f3a))))))))) (q (q (q (q (q (q (q (q (w 0x23de2818a66893b 0xd7e55f835f0f01 0x120a495cc49125d 0x30dc241492f8086) (w 0x17cc3c344838086 0x17cc3ad49318eae 0x31443b149338f46 0x32942284885910a)) (q (w 0x4a61b480f30252 0x131c0ba84c914a5 0x253e51f8ae286d3 0x278a4ddc2eb18d5) (w 0x345c3db4a27868a 0x1e1c2f887829463 0x1f142f887c0947f 0x1e8c2f8879e9487))) (q (q (w 0x1b642f886d4949b 0x1efc2f887ba94d7 0x16b42d586189503 0x2afe61b8c22951b) (w 0x281a563c467108d 0x20143b14ad18542 0x279e21489e6900b 0x2b664ac891f03f1)) (q (w 0x197a4f7c30713dd 0x1d3c3a886c3197e 0x66c03b4ae98e86 0x1276021849c80ef) (w 0x13aa577c1931725 0xb5a57cc3630336 0x10c4c4414b8296 0x1a944be87609313)))) (q (q (q (w 0x2c9610f88a89617 0x26b64d689e71761 0x279e2c885970f95 0x279c39d858b0e79) (w 0x1e1c29e87c4968b 0x126c24b8a4696d7 0x2dec0768164892f 0x10c2424b7b852e)) (q (w 0x11060218440890b 0x10fa221c0430885 0x10c243443f8086 0x10f6021843c890f) (w 0xf1a1e2c0430789 0x10c1e443c78086 0x25a602189688793 0x26d2131c04304c5))) (q (q (w 0x10c5f449b58086 0x264e02189929703 0x29224bac04312e9 0x10c1704a498086) (w 0x21fe021887e85c3 0x2da2021c04311f5 0x29144ef48fb8046 0x121c24484071366)) (q (w 0x1e141c9811b12fa 0x33ac3de88bb0f42 0xecc50d4b698346 0x2e4e1fa8569135e) (w 0x211a5dbc11b0909 0x52436b4bbf8f66 0x28940e5872097bb 0x1b5c0ac896f0146))))) (q (q (q (q (w 0x2fec1064a258d72 0x2b6c0468be996aa 0xbf45128147047e 0x7a43a988e1158a) (w 0x1f0c3f785d905ca 0x16dc2de8a4f1432 0x15942b489ed0a06 0x26cc46f847b0a52)) (q (w 0xfd43d98bbf122e 0x14044d18916944b 0xfd4512847710aa 0x140423b89a2944b) (w 0x2b6e23b88550966 0x129a5f8c7b31a7d 0xa4439d4c338bb6 0x9ac02180cf01b2))) (q (q (w 0x16f42ec81e9158a 0x27b43d085030b6e 0x14a434a85650ad2 0x2fc422a88df08f6) (w 0x2b6c42389b30f2a 0x9ae51287b30bb6 0x2ee42ec82fd1589 0x98a56dc9651342)) (q (w 0x30e6031806f0412 0xe4c56281e5078a 0x158c2ec87a104e2 0x16fc4b285c31342) (w 0x177442385830f86 0xf6c51287850bc2 0x11c4201867107fe 0x9ae13587b3124a)))) (q (q (q (w 0xd342ee83930791 0x28962ed843e9343 0x179662085e50d81 0x1a0c39380d9087d) (w 0x30ec3924c418bb6 0x314626389249877 0x1cfa631c0d90881 0x17942204c6b9822)) (q (w 0x32a66248924994b 0x2cc2469c8d30ad9 0xec61d889af000a 0x3cc077836d1a89) (w 0x339e06c8a2486db 0x692676c34d12e5 0x2441054025804a 0x2f3a685c1a5134a))) (q (q (w 0x32041044d179812 0x2eb42594c81840e 0x34ce2078442975b 0x120262ccc590cc9) (w 0x1b32240c40f0726 0x314a69ac66700d6 0x1e143de891100da 0x1b5c33887950f8e)) (q (w 0x13b40bf84e89a73 0x1c2601187089a77 0xd744148023155d 0x1413c81d9188e) (w 0x2abe59286709053 0x34f6623846913cd 0x176c2ad820f0411 0x67c024804f0bc6)))))) (q (q (q (q (q (w 0x1f1c25c89ff09da 0xf6c4f38d0113ae 0xcf4414816913f6 0x311c1ae8d3d11ea) (w 0x2bda0cfc27903b2 0x67c1ae8a7b0972 0x9e40ec8c47000a 0x350625181689053)) (q (w 0x35026a1c17f1159 0x67c4a38d3d1052 0x67e13c81d9188e 0x23ca414c345078d) (w 0x178c2ed86711222 0x176c13e48f3833e 0x1ae445181190bce 0x5543b2827d8ea6))) (q (q (w 0x34f40a186d69a7b 0xd141e14d3d829a 0x353e3d984969a8b 0x2e7c21587d5078d) (w 0x1b459287c713ae 0x12cc0a783db0ce2 0x178c2ed87b31a9e 0x67c3c2827903b2)) (q (w 0x11a469e8695053e 0x9f613e8c4713ce 0x32da3eac27305a5 0x279a13ec27904fa) (w 0x55c3b24d518fde 0x2be26a9c67104fa 0x114405e80f70972 0x311c4f384690896)))) (q (q (q (w 0x34f41e3834503b2 0x1f1c6a983e300da 0x32dc13e87651aa2 0x67c3c285e304f2) (w 0x23cc69d8c2c9aab 0xd146aa87210432 0x25403683e3078e 0x1d946a887c71aa6)) (q (w 0x1e140ec85e304fa 0x67e13c8cb7033e 0x9f62f385db0fc9 0x67a3f2c149033d) (w 0x9f433848f3828e 0x1a543f2876511e6 0x6dc5bc427d9a7a 0x9cc3f7858305a6))) (q (q (w 0x13dc23489d7193a 0x76469e827d0f8e 0x1ecc13c89e7188e 0x1f961fd8cb284fb) (w 0x2494479c52b13d9 0x275c47b8583158a 0x13dc53187e511be 0x279e13e873b0f66)) (q (w 0x8dc36b836d0939 0x1f0c2b6839316d2 0x2fb428087a10f0a 0x122424c88470d72) (w 0x179c2ed87b31366 0x2b1429582c50bc6 0x11a447b887b0576 0x9f439d89e70f1e))))) (q (q (q (q (w 0x2b6c0948158846f 0x12bc4ef8583082a 0xfd420183ff124a 0x1fbc43d82c5046e) (w 0x279c3c784690f66 0x33211bc27d0e76 0x142c2158173037e 0x25042278c691062)) (q (w 0x23c07382c50016 0x33623484a302b2 0x26cc076849516fd 0x1ecc03a83f70c7a) (w 0x11a4251827d0e76 0xb044ee8bd486db 0x27e413a846d0fc2 0x26ca066c469019a))) (q (q (w 0x11b41f589b10b96 0x21431e80ed16fe 0x1cec3d9836d019a 0x11a4251823704fa) (w 0x91421589f8819b 0x1d4073884302b2 0x27ac6a084510092 0x1cec3d980cd06ba)) (q (w 0x562066c46904fa 0x39c1fb8d0113f2 0x1ecc1ae81a707ae 0x334234827d0e76) (w 0x1ecc5368244819b 0x3341b6c469046e 0x26cc2368bbe819b 0x11b44f840cd819a)))) (q (q (q (w 0x27aa24ec4690f66 0x1274122836d0fb2 0x53c3b28671043e 0x176c3d980cd02a2) (w 0x11a411b87c70bce 0xdb652c8262819b 0xdb224ec299041e 0x1c821b6c20f0432)) (q (w 0x294452c8cdf1582 0x1cec16085e30bce 0x5fc58d44a384fa 0x1c8412081fb1572) (w 0x1e3c338836d0bc6 0x2b3c03185e70f8e 0x2eea2b6c27d0e76 0x214571819915aa))) (q (q (w 0x18c56784a30ada 0x1e3c160867106da 0x179c13e873b0f8e 0x19342c285268947) (w 0x6641058a9f17aa 0x128c52e889104c6 0x1d4c67a84b90f86 0xb040ab867106da)) (q (w 0x9f439d85e702aa 0x3343c782370f8e 0x127418e436d8dae 0x228c24ec31f13de) (w 0x179c2ed836d0eca 0x8dc3e3827d0e76 0x2b0a1b6c0cd0f1e 0x2f52251c1e30972))))))) (q (q (q (q (q (q (w 0x18f414c856d89b2 0x28dc44c80851152 0x9f439d81990bb6 0x2ecc1e684b28fb3) (w 0x2964105849b13cf 0x128c52e882d09d6 0x1ecc0cc87d90972 0x1d9433887c7043e)) (q (w 0x1f6613e873b046e 0x27c04c83e500b5 0x17fc0c780010062 0x77c300816b0c1a) (w 0x22b413282ab03f2 0x1f64390806b187a 0x1a54338821f1066 0x5440a6814f0eca))) (q (q (w 0x22ec3c7836d025a 0x176c38087b1019a 0x1f1c13e85e30bce 0x235a02dc6d7046e) (w 0x10241cc40cd89da 0x155c22b8511087a 0xf7c1ee84f50c46 0x41a783c70792)) (q (w 0x18ac31c860d031e 0x7e40ef85fd0c02 0x20cc45481ab04ca 0x85c03880d7185a) (w 0x6ac13282b48003 0x7ec18f832103c2 0x63e27682170aae 0x1a54162847b0b8a)))) (q (q (q (w 0x1c043b987b10002 0x1cec2f185e70bb6 0x8dc3e385a104fa 0x1b5c02d878500e2) (w 0x17f2000c4cf0f2a 0x22a413282f10556 0x20c20efc5db1066 0x77c34a82c5031e)) (q (w 0x1c043d88d4f0d72 0x1cec2f185e70bb6 0x85c02d878500e2 0x10dc2cf82370f8e) (w 0x4267827d0b42 0x2dc089418f8dae 0x114401c899709ba 0x39c16281531062))) (q (q (w 0x1ae40ef869508fa 0x85c02d87010f62 0x10dc2cf82370f8e 0x29a452f84cf0b42) (w 0x1b5c234827d0e76 0xe6000818f1366 0x19c446b84ed10a1 0x42348039029e)) (q (w 0x1f1c2f385db042e 0x602d8785046e 0x1cec33880cd0c15 0x1e1411b87c704fa) (w 0x179c000826300b6 0xa3c07688168073 0x2de0cc8ae30b86 0x18f45bd80ed162d))))) (q (q (q (q (w 0x9f439d89a5040e 0x88c15d8ac4819b 0x29a40668039016e 0x98c0cc846914be) (w 0x9f439d85e70002 0xaec09d85c28073 0x88c03b8c0e816f 0x1447088fa80ef)) (q (w 0x2b8c52c847b01f2 0x66415d84d9016e 0x1cec2f3800104c6 0x2962066c03904fa) (w 0x1dc56282c30452 0x1de13e873b0332 0x11dc571802b06cd 0x44e53482c315de))) (q (q (w 0x29640f188fb181d 0x2c920c7c19915c6 0x44c562818f0532 0xe406680770ce2) (w 0x1f1c13e873b0bb6 0x98c02d86d7046e 0x1702000c5e70002 0x83c517826f1476)) (q (w 0x66452c8bd51776 0x1cec3b282c10bb6 0x29243d0403984fa 0x55c48880710f86) (w 0x16c3c280390e42 0x1d942f182370f8e 0x106a000c6d70002 0x27e421582c11392)))) (q (q (q (w 0x9f439d878f08d2 0x9f439d87e11792 0x43c7846900b6 0x27742c28bd48073) (w 0x170c13e873b15ba 0xe0447a40778b8a 0x1dc4d98bbf019b 0x170c2e28bc90856)) (q (w 0x1e3c234805b046e 0xce406640778002 0x43c78469177e 0x43c784691046) (w 0x176c2008aae819b 0x2e443f1867083bf 0x77c4ef89b10856 0x1dc14c80cd1366))) (q (q (w 0x43c780390eca 0x176c3d986d700b6 0x611b87c70bce 0x201cc1470ce1) (w 0x5243b2405b828e 0x33625c8a6080ef 0x77e0ce83611591 0x6644d284a31131)) (q (w 0x504451831e83c3 0x1d9402d8671043e 0x8dc3e380010292 0x2cca000c5e70bb6) (w 0x2e3c477826909f6 0x6645b28143052e 0x87c10a87c704c6 0x1d9467585e70f66)))))) (q (q (q (q (q (w 0x1cec07985db05c2 0x83c000871304fa 0x1fa434a40398072 0x1f2c2f380390286) (w 0x176c00082e10eca 0x34b201cc27d0e76 0x39c35c88a30232 0xb843b285e7029a)) (q (w 0x1cec2ed80010e26 0x1d4c01c86d704fa 0x6644778aa48073 0x1f7c107826314b2) (w 0xabc67585e70642 0x176c17087650d2a 0x43e5827d0e76 0x16e0008cef0072))) (q (q (w 0xc72114c07507ad 0xabc2f385db1146 0x1cec2ed82e10eca 0x53c00087cb04fa) (w 0x601c869500b6 0x22ba01cc25b1691 0x3d4388405b81da 0x9f60db823c846f)) (q (w 0xad615d813b18c9 0xbc6002800b01f1 0x2ad21b0c1ab03ed 0x160c4eb436d8a56) (w 0x1c24989388733 0x6be0d7828687bb 0x68a143c36118b5 0x17c40d143618002)))) (q (q (q (w 0xf963f082e087bf 0x302a21ecc0d03f5 0xc1c4ba447d8016 0x144601783608947) (w 0x240a251c5390945 0x155e09c888f0a72 0x3e22cfc06d190d 0x116c220460d91f6)) (q (w 0xf8c1e3462b81ae 0x1c46017873e8c73 0x198464983e30789 0x1f860cc84ea8fb3) (w 0x1d823f1c3f511e5 0x12242f747e98bde 0x20ce12989569063 0x98a428ca950d89))) (q (q (w 0x177449444a5894a 0x22be1c98b6c911f 0xa45dc0a70db1 0x121a477c487039e) (w 0xe4c3e048fb8726 0x129a49cc4871253 0x2f5a4bac7fd068a 0xf0a4d8c00d0012)) (q (w 0x270c13149c987b6 0x28de2ee89e29387 0x28ee1cd85cb0775 0xfd448b87230c4d) (w 0x245c6a688468c4f 0x17d441f4a699892 0xf5c1e880490c7e 0x112c22880bd0fee))))) (q (q (q (q (w 0x187c4428c49048a 0x221462482450966 0x5dc5ef461f8c4e 0x28ac557c2d3161e) (w 0x170c08489650972 0x22145368d030b06 0x8fa30fc61f0c4e 0x11a430f462786da)) (q (w 0x2ad61008ac89457 0x5dc1b688fd0bb1 0x13ec55a8ab9847e 0x342429485690aca) (w 0xab4423834306ba 0xfd423084670e46 0x187e30f8a2b110a 0x28ae3aa85f30e7d))) (q (q (w 0x211c51a89151135 0x221448b83f50e46 0x1f2c51687be9583 0x1f2a516c5dd0f8a) (w 0x2b02561c7650be6 0x2b0644289170b9e 0x1fe63fc85f500f9 0x2b6e0f1804703ad)) (q (w 0x6dc2e385830ff1 0xfc41f581ff167a 0x2b6c1fa8243048e 0x2b6e56083bd03c6) (w 0x9c44b281e51789 0x2bbe5fa85d90b86 0x1fe41a085830922 0x2c6e1de83f107d6)))) (q (q (q (w 0x75c00280851745 0x7942ec41d583aa 0xfd458d4b3d8a56 0xe7c4d74b1b9582) (w 0x15ac02385290a02 0x1d925a4c9770ad2 0x2b025b4c7c70bea 0x36c6994b7f8b7e)) (q (w 0x24f649e8758971f 0x17d43c9840f0f3d 0x28443dd493d927a 0x315a508c5db0f82) (w 0x15f449e8a110bea 0x269c59a8b6916fe 0x176c02389fb073e 0x2c6c5a484b3092a))) (q (q (w 0x269e30f8ac115b6 0x3124508cb2d13f5 0x2c6c2598495134e 0xfd439149a79582) (w 0x1d94419872695b7 0x2cb663984d69637 0x15ac29485011439 0x176250ec56912ee)) (q (w 0x13dc2af85b90762 0x2fb21d8ca1d0a02 0x2b6c48b88470b9e 0x1a741cf4b359582) (w 0x2d265e58ac08d3b 0x2dfe65785f51695 0x2ab4475c8eb04c5 0x16fc27e83810f76)))))))) (q (q (q (q (q (q (q (w 0x1a4c0ac873901b2 0x176c2c282cb0576 0x2d2414c8ac10bc2 0x125403e861f0f26) (w 0x12cc24c85f50922 0x24f42214ba3966a 0xe2c06c834516d2 0x6f439c8693127b)) (q (w 0x32bc16182d10376 0x17d43c9807d1746 0x1244560861f0bb6 0x2d2459a84b3092a) (w 0x6f449e86829747 0x2b042ed82d10376 0x211c30f87591692 0x6ee59a84b30eba))) (q (q (w 0x176c3af8b5b11d5 0x2d2414c89a70bc2 0x1a0c06c8a850e4e 0x91c2c282cb02b2) (w 0x2b0439381bb16fe 0x187c3ac8b490932 0x12cc5d1875d108e 0xb0c5a541bb966a)) (q (w 0x2b045d181bb0576 0xe044fd41bb9692 0x172c25984950b7e 0x6ec0bc88eb908e) (w 0x22da0ddcac10966 0xbac18d820f10c6 0xa6416281590ea2 0x160c4d385e10b86)))) (q (q (q (w 0xfc41f587f91582 0x17d435b83bd0376 0x2abc2e1493d966a 0x2b045a4c58312ca) (w 0xfc41f587f90286 0x2d6e59a83bd0376 0x2da45d1c2530ea1 0x1ce42e1829912ae)) (q (w 0xe345b64bbf8b06 0x2d6c5df86d4978b 0xfac3fc8ac1127a 0x1e4c1de81bb07e2) (w 0x24f659a85f50c3e 0x123a5adc14d1691 0xe9c415c4591056 0x4842f684871526))) (q (q (w 0x35c5b48751081e 0x5040a686d50d26 0x1eb43cf893d025a 0x187c2fa87930ee2) (w 0xfc41f587f9083e 0x24f659a83bd0376 0x15641a287e10f99 0x148c5b4840f0886)) (q (w 0xaec5bf8bb90972 0x170c2df8b5b09da 0x17742ed8a6d12ca 0x1d8c560858307b6) (w 0x50436280d70eb6 0x534341861f0eb2 0x6ec1f883eb0ff2 0x2d6e49e8b35077a))))) (q (q (q (q (w 0x4fa5dfc40f16d1 0x229e13187cd114e 0x32c43180e9016a 0x17840868159161e) (w 0x1cfc3b08763134e 0x24f4138830103d2 0x1fe456085830b86 0x6ec1f883bd07d6)) (q (w 0x229a086cb5b166a 0xb1443e81590332 0x50c36248a78bc2 0x229a4d3cb491636) (w 0x187c20e80c1017a 0x21c43e68558914f 0x176405980b50a46 0x229c21a810d0196))) (q (q (w 0x269c15d82c502b2 0xf6c2ee87610e7e 0xa645ad87630922 0x29b42df84ed0b86) (w 0x160c30f893d0eb2 0xef41f887f91582 0x2ce59a81bb07d6 0x2d63e285f30ec1)) (q (w 0x43632485f31695 0x1a0a0ddca970165 0x339a453c6970be6 0x2a743b2493d881e) (w 0x17cc54e87ca934f 0x24cc0598455134e 0x187c02e87fd068a 0x26bc3f28342934f)))) (q (q (q (w 0x6ec56d83f508e2 0x269e4d3861f0166 0xef43fcc3eb0ff1 0x17d43ae83429583) (w 0x31ac3b04b1b80fa 0x1b144a482630f9a 0xf541a28063094e 0x17d43ac868307a2)) (q (w 0x115430f85e10bb6 0x2cc2388ac108f6 0x2cd64d381bb110a 0x22dc3e08c110ea1) (w 0x129c36a894904c6 0xf441ea834500c6 0x2cd43b187930d26 0x2214238847b1582))) (q (q (w 0x187c2f085db134e 0x269e0dd80b308aa 0x2da425b8acb0e7d 0x2b064d3838d0bba) (w 0x16dc28186270bb1 0xfb42948a1d0aca 0x237c313c0b30c3e 0x1d7449a875f1582)) (q (w 0x7cc0dd80b3134e 0x2ce41fa8a1a9583 0x2b04565c8851437 0x1d744d381bb0c3e) (w 0xac08a88709583 0x2cd6556843317de 0x1a0c5b4840f10a2 0xe3422a847b08e6)))))) (q (q (q (q (q (w 0x269c3ad861f0eb2 0x1d8456082630166 0x34a2428c5e10eba 0x15945a581590b6e) (w 0x14a4112822b166a 0x11ec46f8b93081e 0x1d641c683f504d6 0x269c49a875b0c3e)) (q (w 0x2b0413181bb0166 0x21442f0875d0ec2 0x6ec30f875d1596 0x1edc50d4851934e) (w 0x269c0dd861f110a 0x2dc250dc8510be6 0x29c0ac82fd152a 0xe3422a840f166a))) (q (q (w 0x2874112822b00ba 0x187c50d80b3134e 0x21345f48aac9583 0x2b0466b82fd02b2) (w 0x16dc2de88e10bb2 0x1594112822b03e6 0xef41358a1d0c4e 0x24d430f8a1908f6)) (q (w 0x2cc46f83b30376 0x1482313c9a71436 0x21363e08263198a 0x213459a8a950da9) (w 0x1f045b4840f096e 0x1e4c3cf87bb0d26 0x187c2f085dd0c4e 0x17d44d3838d08aa)))) (q (q (q (w 0x286c059847b10a2 0x189e42885f51612 0x189c3fcc3f50ff1 0x6ec05983bd08e2) (w 0x17cc35246279436 0x48443c81410d76 0x103c5f7884d823a 0x2b0c02e88519456)) (q (w 0x187c23888e19266 0x24d64d3838d0166 0x159427d8ab90ad1 0x187c4704a1b910a) (w 0x1cfa470c9a7071a 0x1a9255cc7510bea 0x2fba560c6b70bea 0x1e7a565c40f023a))) (q (q (w 0x1b12584c75b0bea 0x50459ac6d50bea 0x2b2c5f78ac10242 0x2da455c8b09081e) (w 0xe3405988df0fca 0x1744708627134e 0x1c8c5bf40b38c3e 0x2cc0bd817502f2)) (q (w 0x6ec1de87f88167 0x1a0a059c0b3126a 0x1e4a0ddc6930bea 0x2da230fc7590bea) (w 0x6ec30f8b09152a 0x11a446f87e5166a 0x54c0a384b308aa 0x28c68446278166))))) (q (q (q (q (w 0xcf4294856908fe 0x30cc45347f9866e 0x2efc58448a7868a 0x54c0dd80d7087e) (w 0x187c0598147166a 0x238622a85db08d2 0xf5a49ac3f70165 0x269e2b48a350146)) (q (w 0x2212440c8810eb1 0x312447548e191c2 0x24d444288e10966 0x173c4d3884691c3) (w 0x238456d89350166 0x293a475c9350966 0x27ec52d84330952 0xac52a8ca48953))) (q (q (w 0xd142198d15000e 0x8ec11880a307ae 0x176c277805d1726 0x54c4758a9708aa) (w 0x24d4470814715b6 0x229c02e423b8166 0x1fe44e3887913f6 0x54c0a3823b0c4e)) (q (w 0x238456d89350166 0x2a5c42388eb08aa 0x2ce4708adb11d6 0x176c20982570af5) (w 0x82403183c48477 0x17745a844138bba 0x1fe646f80b48c4f 0x229e05988df1261)))) (q (q (q (w 0xe4c31381c10825 0x189e1358ac28827 0x1d7c2f988df0f7d 0x104c46f893291c3) (w 0x229c1ed87f90c4e 0x1a5a475c3fb1836 0x31042f9873d19ce 0x10ec1a284eb160a)) (q (w 0x214c23c805d081e 0x189c47084f71266 0x159c45388eb0972 0xfec22a85db1836) (w 0x10ec1a688e091d7 0x189c25c840f14c2 0x5ec429805d1266 0x2cc2ed8931021a))) (q (q (w 0x25ca21dc3fb08aa 0x1bac4908cd70606 0x11c45d7805d18a2 0x8ac21d826b08d2) (w 0x176c4758563044a 0xc0e25584550166 0xfec18184cb11bd 0x157405980cc8877)) (q (w 0xfec18184cb10a6 0x12ae4c88880819b 0x24cc06688e10c4e 0x132c453843b10a6) (w 0x3361fd84550606 0x17742f98cf30789 0xc0c64983c48607 0x229c3fc89330726))))))) (q (q (q (q (w 0x2cc2ee834108e2 0x98c20183fb07b6 0x347a181c5e1019a 0xc0c492443b82ea) (w 0x33620180cd0876 0xc0e34180d90e4d 0x24cc1c988510c4d 0x11c445388810ff2)) (q (w 0xd061a0833d08c2 0x286c0a389bf10f1 0x17842ee81f30396 0x2d451580b31262) (w 0x10ee0668569041e 0x31542ec82730275 0x312c339413b8332 0x123a3fcc65d0cc2))) (q (q (w 0x11ac3188159025a 0x103c1b8805d0c3a 0xcb424383c5081a 0x4e403689c5156e) (w 0xcfa196c3930bba 0xbac63a433f8e3a 0x17cc35d873d081b 0x17642be85b28e3b)) (q (w 0x1c9c2ed8c7505ca 0xcfc51584550ece 0x504196887890a3 0x21442f9871d0f6a) (w 0x2d451580b31262 0x24541a183a309da 0x1fe42b287230682 0x3342b4820f0462)))) (q (w 0x11ac5b68880865b 0x894086813b065a 0x15940dc843b04c6 0x24cc1c985e10ad2) (w 0x33405a80b31262 0x21b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,974962),(1,2028466291749516060052333485178886),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(11,35667370358692378021806087),(18,1035927981128999055),(23,516155),(28,968375087236817043),(33,69520835217874335595946006),(35,114363102224523),(45,972895731307700371),(46,14362869846),(48,4787153802823830214726680507973770),(52,2951834862553510510599),(59,10671243328),(60,932325396946477102),(61,1117027412192166038),(62,1080980472493310064),(65,74962293182703810020827344),(68,932332544376094855),(83,1121528809910419486),(89,13893107841),(90,136352327802986),(91,1121515066753458342),(99,1115157053278122909712430984547846095248736273),(102,1085486821235228801),(104,284753714274889124271362351123),(111,118211795427475),(114,1121496924475826311),(134,41210956514424394238917203856592887834),(137,75264155630656302175609001),(146,10604478619),(147,475423985564098357048937594902),(148,4665489063924219245451852152799378),(149,127008761110697),(155,4462605538603796465946735408185484),(165,74960522092585459421347997),(173,2089335797133173826439968242941962),(175,2028404386284037923462673126735878),(176,29922832695026112912244742),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,8523368657784717525126),(181,14905419600110310195234),(182,95117554827398),(183,99515601338502),(190,163355144567727868511113725296057621217314),(193,16175136961),(197,4464630029828476887065),(199,69823362217051073117806765),(203,932345739924816007),(207,86869405483063),(208,5829819678077307150351),(209,70376663924798),(210,1035927981128999046),(211,8523422700980246069390),(215,297137347494716231541116469282),(221,1080969473886789656),(230,2170465435547780508135207559380998),(232,2150183021712667094620374800023562),(234,1035945575932330155),(235,11544125578),(236,15436529783),(239,127007486042247),(240,5050914272350673374818905198018699),(243,1067478468093370536),(248,124806650757288),(250,4095469951328608182298),(269,4722911454162846031889),(276,936862535235281035),(283,972895730905047175),(285,4759777938856389074963),(286,101167352111273),(289,1080969475564880016),(290,125358554357967),(300,282280554095039643588122443794),(302,12081062034),(305,11677450286),(307,35063091785704367160795161),(309,136905371951218),(310,136355885252788),(314,616568195125877223662843969680),(315,3984978655114472939567),(318,100617193644201),(319,517946396499173414),(323,1226679837741495613525919272475096149085470754),(329,9150666051479267909830),(342,74962293182703809685225672),(344,7785057487640853307495),(346,9187564043223428407462),(347,2434136759790973803798492227059736),(366,32989308665898),(367,1115146161251131626764374315927113725758259206),(368,136352395354240),(369,32438948806682),(376,963857191877664907),(385,7084369463005371957271),(389,62266173752288553118916752),(390,10603716638),(391,1085481871218172070),(396,455617249454590607030151929870),(409,4722875446807444717585),(410,14794739153262386675778),(413,127008962691278),(415,1116998272919207993),(416,1085486821503664257),(425,12027736550504451858438),(431,16107815023),(432,70376395489342),(436,127008962429102),(438,132505111339181),(452,1049431081818857606),(458,2028466291749516073564784185065478),(460,1121528813870317781),(472,616566985941897781339550613689),(474,125359158403281),(475,15906513073),(476,72846340947973834312122568),(481,481935193277063238),(482,495439944778072078),(483,495439944778039310),(484,495439394686681102),(494,69521167655635012883234963),(495,545000433682071614),(498,1044953873759264896),(499,122407908650548009959440401),(503,932357836364963985),(518,4243043903368260198426),(521,3570137408248544793361466085998671),(529,112434528974226188065472562),(537,1035947225669755014),(542,149740858133952791611862970866698400653326),(543,531473140380483606),(544,531473140380385302),(545,531472590289027094),(550,4280162589091381600311),(562,544971292731129894),(566,136903627759817),(569,1121521666105155791),(570,1121521666105114777),(572,125358889861273),(574,96768768565387),(576,4243233072696968011855),(577,5829873739417730564155),(578,50583642390554),(579,50033282596890),(585,1035943925054292115),(587,1040456873080971421),(589,125359158263965),(590,69822218167598691608150076),(591,69517293321412793862840334),(592,32341680539510592244146190),(593,64878769872943),(594,52592073574372156524445727),(595,4353827965996116467737),(596,75264118800224598531629260),(597,5030567478075627527340380698378319),(604,227),(605,1884387),(606,136355079839911),(608,1080981022718935184),(609,33853944681719847509622818),(620,828762948898177171),(623,15235342503),(627,136903694680245),(631,8892366596801189044431),(634,13282196222757367775272),(642,8892380107599735521449),(644,1117024664621465768),(645,1080992019110232232),(646,1117020816129196200),(647,1117024664621220008),(648,70376395489339),(655,132504104452159),(659,1098993220996997297),(662,9187564032779745624237),(663,1098999269116313773),(664,131957301805228),(675,122105640351707897185026094),(683,508932599234945041),(694,101167352037523),(696,355820107844632593),(704,14362787926),(708,414381198463688735),(719,4169428079254035488785),(728,4722911482202070376473),(745,1121528814205960413),(751,927827291319779359),(754,963870386419859479),(756,927828395126652986),(758,414381199000559647),(759,481935743771099215),(763,1819525176011653184),(764,14351864145614343323654),(765,8486466158039661658246),(766,15089887040847405711394),(767,3318029),(768,14315123789751604543522),(769,14499591230488700059682),(770,14647165183078376472610),(771,14794739135668052885538),(772,14499591248083033849922),(773,127558852468911),(774,529893651627516251548184404114),(775,1040450275608092807),(776,968374535870169230),(780,136127569817955574348880391086603411529738),(781,1801510777502171200),(782,14647165200672710262850),(783,1080981571199049814),(784,14942313105852063088706),(785,15052993570294320398402),(786,3187015),(787,132504037105778),(788,15053002578592818323462),(789,4464643538427194892313),(790,3318097),(793,711649014735487006),(794,1035908187906162790),(796,4169459600052776476686),(797,16108011631),(798,80273610948722),(799,1080944184179867760),(801,1121523315305357481),(803,810742502202245148),(804,1116991675178483832),(805,80273610948714),(806,64685206127272410331078795),(807,396364600662482975),(808,517964540790104090),(812,100067235586094),(829,684627416971264024),(846,118761216106634),(847,9187582063123053093072),(856,65289853522526062416937096),(862,114363101438023),(863,5829873719072537124887),(877,770176016668516450),(878,1121531012692148424),(880,819735405792378934),(882,80273610948666),(883,932356186829086879),(885,927840490828922958),(887,963869287847886934),(888,80273610948698),(889,7822338331537795268742),(891,3948067152569081397327),(893,1026919683100868776),(895,13825359983),(897,62265509529841925970329647),(899,1117024664621359281),(900,14429577351),(901,132506990280785),(903,116009685147786),(904,12885426239),(905,16644751479),(906,936862535571259531),(907,113261912383542),(908,118210788794518),(909,74960116115567355575648304),(913,16175112400),(918,126458199982199),(949,70376663924795),(955,75264229273503114548084790),(967,15436791927),(971,8486213872887242481694),(998,864786795631353905),(999,126457662546031),(1000,9187518998982964994201),(1001,113813011112078),(1002,9039769388963176186008),(1003,4464607518978239905862),(1004,4178651790852828659085398363340847),(1005,131956831797359),(1006,33247747651866065744683025),(1007,576496490189807633),(1008,1040455772025577647),(1009,1121528813870244013),(1010,136905372786893),(1011,105565331505215),(1012,7083964105503468544064),(1013,126450682552347),(1014,8486150848330982481935),(1015,16712081601),(1016,6161744005855139651682),(1017,16616688715103144019930474951534026758),(1018,74962256293719262832951494),(1019,972895730972352647),(1021,8412692695292820635790),(1022,132505044336838),(1023,33249260347934903160397866),(1024,3947959051882494025745),(1025,508942496181977135),(1026,8855301932278463569979),(1027,118209916428351),(1028,914327493124669579),(1029,131956831281259),(1030,136354878374007),(1031,4169446078257234698257),(1032,11677474879),(1033,7637848342013284106256),(1034,113812742217870),(1035,16443138194),(1036,3246879187691018330134),(1037,34156212980577554080808998),(1038,74962293209726508034818248),(1039,3947959048583220944913),(1040,8412584592956764577964),(1041,136904768725208),(1042,1121528814205984944),(1043,132506990739663),(1044,896276804355612686),(1045,2028471244114283721364335535292441),(1046,1044962122311065775),(1047,559606930624056423382736355374),(1048,995354347628544079),(1049,4243142982560129671199),(1050,6752224487990373728342),(1051,576496490458341424),(1052,125907034644600),(1053,1121522214183026840),(1054,1085468127255666827),(1055,864771402066083904),(1056,594245071879327059109264850984),(1057,1040449725382910154),(1058,972895731106177177),(1059,15302631624),(1060,6715326474797279764510),(1061,1085473625686335657),(1062,9150449822613000118299),(1063,4353954082181329248306),(1065,125358889951436),(1066,1121528814205796553),(1067,8855306447427124691112),(1068,1049439880529477801),(1069,1040432131183337622),(1070,1121530462063755417),(1071,581027580426731570),(1072,8486326530506415587462),(1073,932341891634380959),(1074,14315123807345938333762),(1075,136353804116026),(1076,1117010365936230430),(1077,824241204979908742),(1078,788217356300238987),(1079,396364601467789343),(1080,932341340804694166),(1081,136352327721024),(1082,117660630048832),(1083,1085473625686343855),(1084,1116998271308406814),(1085,136905372663992),(1086,116010759012502),(1087,927847081858039834),(1089,132505983918158),(1090,136355549544577),(1091,932341341543014539),(1092,132505111470256),(1093,62871780463815627174445190),(1094,11678236735),(1095,4759768921210364354577),(1096,3947868970543292342289),(1097,752164363649351735),(1098,131951999442974),(1099,8892371092701952991391),(1100,1040432130981970062),(1101,9150670554527931424966),(1102,126450683011155),(1103,113260301770782),(1104,1035913683047817277),(1105,85769557909565),(1106,1085481321395232934),(1108,576496490189815839),(1109,74962256293718160435437736),(1110,4058499894839288782862),(1111,4243233072146943696922),(1112,1035923583082487942),(1113,9150670557827942449320),(1114,16107036775),(1115,1080959577744744497),(1116,869295345141883022),(1117,1085462078800461854),(1118,1035914786183626779),(1119,16711983288),(1120,16107552879),(1121,4464503913093844484121),(1122,2914864813214439653390),(1123,1116994424628682904),(1124,968374537145278527),(1125,1035927975893524519),(1126,950324400346783842),(1127,3914960648686977113168644021633038),(1128,113262583472192),(1129,4888645092303967519637040748986520),(1130,9187473962986691526857),(1131,508963937799643153),(1132,6161744005855072501830),(1133,1116998267818156087),(1134,936862532081139847),(1135,136904500256972),(1136,69521647320532071312531558),(1137,118761684885575),(1138,797207507151339576),(1139,13825335386),(1140,136351119769643),(1142,1085492868750647503),(1143,1193225996189889923335735782674903827776487430),(1144,4722911454162846146608),(1145,1121528813870252205),(1146,118761685942470),(1147,1121528812863414441),(1148,7084261359569871495198),(1149,481935193411280922),(1150,136355885293748),(1151,4353683833214512390169),(1152,36574359754197344811474969),(1153,34156212967058508525854737),(1154,1026919682631073959),(1155,5571448169104933314598),(1156,8412526040113757872262),(1157,96218677321870),(1158,1121521666373648599),(1159,64986515114354246910296094),(1160,927820695726858321),(1161,69823878608786598065922194),(1162,1085497268072218825),(1163,132505916866767),(1164,75264635363083714307678358),(1165,72543150055170422816120886),(1166,4464643520833666670617),(1167,1080969473349263407),(1168,75264524642109967430238414),(1169,136903694032953),(1170,132506453704913),(1171,75264635367607107359219900),(1172,1080925489327628363),(1173,9187577558973267247304),(1174,8412683686994054316182),(1175,50583642456090),(1176,1117005970171502670),(1177,136352327802970),(1179,136123913954124955811270482328714163101705),(1180,8854941608572132909082),(1181,136904768684245),(1182,38992100843584694522404889),(1183,4243233078744013488178),(1184,118211393167510),(1185,5030607092156847757017678348812336),(1186,1062970470956474549),(1187,1040449725315760270),(1188,936862535503962271),(1189,1085485721589465289),(1190,8855301946026721869968),(1191,571983612963129092403693600828),(1192,7933036814229268979851),(1193,35667481138244809449087014),(1194,711647911263723535),(1195,391843957598208031),(1196,927828394320977935),(1197,9150666051479267508390),(1198,1098999269116354733),(1199,927828395126538267),(1200,119310837670039),(1201,576496490391142429),(1202,136905573990569),(1203,6715398548333900587023),(1204,576527280475324478),(1205,4464508405146586365969),(1206,2028466290842674116885172300431366),(1207,270248416054075421),(1208,136903627784342),(1209,1035926881885814886),(1210,596749668299734428480207839257),(1211,1121528813870252208),(1212,4353823445353052389407),(1213,596749967542816792195078012953),(1214,3948017612972643049501),(1215,481939042305957930),(1216,126456723005504),(1217,1080950782457413659),(1218,62871780463815627778539664),(1219,114363102093451),(1220,8486430085806295597103),(1221,1085494518957547718),(1222,1121502422705234089),(1223,8412683685340961161351),(1224,4243215057748501389391),(1225,576525630670757950),(1226,1085494518957400233),(1227,1080981022584717456),(1228,1035925232752582790),(1229,3800425643785434161174),(1230,1035908187906162799),(1231,932332544376094859),(1232,38991805749724359965663246),(1233,1121526614914212056),(1234,96768768655499),(1236,132505044336775),(1237,711647913612541999),(1238,8486497688185728516296),(1239,8486466158589753508040),(1240,8412526041763293757582),(1241,136903963369680),(1242,1425454),(1243,8486331036855090684078),(1244,38690090857706758429335614),(1245,576496490391207965),(1246,12886327359),(1248,15906570445),(1249,52592516368278172736094263),(1250,4058639521273291726862),(1251,1040449725382910156),(1252,941311152100073542),(1253,1121523315976634537),(1254,833229156942012438),(1255,1121523315976364201),(1256,8560329705974331457736),(1257,1040455772629491847),(1258,409860555399315487),(1259,1121530463808970968),(1260,8855486620551492485288),(1261,3948013091778883608607),(1262,1080992019110232231),(1263,9187514494833246453960),(1264,936862535503962251),(1265,4058644027621698166801),(1266,35667370430758769427931215),(1267,72544146350521829964587151),(1268,106114683740217),(1269,1040450275608510671),(1270,1121528814205984976),(1271,576522879072960559),(1272,1026939476256555165),(1273,1121528813870096557),(1274,7637780809464317075622),(1275,819754099772031030),(1276,1121530462130938039),(1277,114363102494918),(1278,100067437764751),(1279,1044962122311327951),(1280,72544146400066922349977750),(1281,508950193568473105),(1282,65591568229887283272237190),(1283,72846488431799445993537592),(1284,1121523315976626377),(1285,10470252679),(1286,6752183903911110189082),(1287,8486470661086043586694),(1288,8523422704278848528588),(1289,292188609947429304022713688143),(1290,136903694753973),(1291,7600923336362504347663),(1292,69521130771167260804972683),(1294,9187564033879257505968),(1295,4058499894839288782865),(1296,4464643538428000198681),(1297,119309226336310),(1298,581012736281559062),(1299,7342299581281179262993),(1300,391843957598109727),(1301,136352327802938),(1302,9150620959400786755658),(1303,797233348962942992),(1304,136354878759031),(1305,8892380097151891718286),(1306,132506990485703),(1307,4759620302422661128209),(1308,101167351095335),(1309,74055414251461363564118155),(1310,127008761258150),(1311,1117024662808698958),(1312,1040450275608019079),(1313,136355549028458),(1314,14430118089),(1315,127008090284233),(1316,4058765631409378418702),(1317,72541969292404120854446136),(1318,136355549028442),(1320,1121502422705299632),(1321,8560329705972183711912),(1322,100616455241874),(1323,127005875232903),(1324,1040432681274704047),(1325,1121521666105204940),(1326,1121523315976560841),(1327,1040450275608289415),(1328,8560329705974532849870),(1329,136904768413877),(1330,35667554925223303713710150),(1331,1121523865061089449),(1332,1121528812863676623),(1333,1117024659587473438),(1334,1121528264047395029),(1335,131948845293658),(1336,972895731240788169),(1337,118761685901513),(1338,1085463729074946190),(1339,7342335626572550955106),(1340,819750800968704143),(1341,932356186829086859),(1342,4464630029828476837910),(1343,972895731106373779),(1344,1117024664419311718),(1345,69519064330457005185974302),(1346,1121530463137759433),(1347,1040455772629557383),(1348,14564352146),(1349,1040450275608486035),(1350,1438562779418960800669590602711336997122875402),(1351,1121523315305160857),(1352,132505044336782),(1353,517963990832963606),(1354,4243161012903637934105),(1355,14564319433),(1356,131953610055734),(1357,119311374639250),(1358,517963990832963654),(1359,96218408665226),(1360,517964540790104138),(1361,8486322025257252274310),(1362,96768768704678),(1363,1103507267193020623),(1364,1085463728604979342),(1365,1044962122311000233),(1366,936862535235526815),(1367,41377170871025306262133928053318156440),(1368,1049465169229701254),(1369,1040428282691272873),(1370,1040440377453437071),(1371,481935743771074586),(1372,131954281291834),(1373,1085482419764977679),(1374,96218677100583),(1375,5829873738865894187058),(1376,1080969474155225116),(1378,98967590600818),(1379,125359158403287),(1380,15503769766),(1382,9150670557827942441133),(1383,101167351849095),(1384,72846488431799445993537591),(1385,8855306450726129352848),(1386,98416425255046),(1387,11477000330),(1388,4868288394206855639628914994044970),(1389,16175112399),(1390,136903225057464),(1391,96218408771726),(1392,9187455916698049331334),(1393,1040432681274695830),(1394,6161743979463571816470),(1395,788210208669253766),(1396,8855364983774906114106),(1397,9003096605237595209901),(1398,72539681742981957782200334),(1399,616567892894579966335822430379),(1400,4243192539750297198647),(1401,1040455773166624934),(1402,7342335626572483805222),(1403,69823804979453883109982342),(1404,1040455773166362759),(1405,62126769504303),(1406,1080943079298834479),(1407,15369437304),(1408,69521130766659259036942470),(1409,125908511481958),(1410,614091105974070521880817033383),(1411,1044962121573064870),(1412,131954281291866),(1413,58034195140034396565274655),(1414,75264635363083714307678375),(1415,9187577545776375971992),(1416,69517477788854081183932474),(1417,8486326528305781686415),(1418,127008760782983),(1419,972895729025728659),(1420,963870386017198219),(1421,8855392030665196699777),(1422,8855148803289835233310),(1423,1121528813870399654),(1424,126457662529583),(1425,4722659250934311673873),(1426,4722875425365424332817),(1427,87421577478282),(1428,4243246592293017018410),(1429,68915892971992665942253714),(1430,435807790605486467088282083426),(1431,932357286340444298),(1432,14832722058),(1433,8412526042313250930856),(1434,1080969474289442846),(1435,7084360466806669983807),(1437,819705165262708790),(1438,1099010814994915499),(1439,12214329375),(1440,98967590600762),(1441,12215107647),(1442,16644489335),(1443,810742502202261534),(1444,75264487681060677097013400),(1445,864790096045736000),(1446,1040432681274720431),(1447,864749957629435968),(1449,32342566113845914806902847),(1450,7637780809464249835658),(1451,11678244927),(1452,106113475526672),(1454,8523413693231168536710),(1455,101716571013289),(1456,5829689089633716256790),(1457,121510397894802),(1458,8523364137141049614495),(1459,1117025214175502509),(1460,131954281291890),(1461,136353267253359),(1462,517963990765748250),(1463,616567892008974101967443230872),(1464,810742502202212376),(1465,532377692582626275441148887190),(1466,129757137494162),(1467,62871780211568413543907354),(1468,1085495068847669424),(1469,64986515114354248252702858),(1470,75264155684704447117074579),(1472,576525630670594095),(1473,8486321992267675230262),(1474,6752296548333794738314),(1475,2951807840956283232270),(1476,7084369478404239851583),(1477,65289927304997658451706002),(1478,1040455770549117063),(1479,35667554839643913395298335),(1480,125358554357905),(1482,9187577558973266985127),(1483,4722875446807511826479),(1484,1040428282691289257),(1485,12416573609),(1486,4722897966455654572094),(1487,1085492869287575764),(1488,98967590600810),(1489,1080927140004159539),(1490,136904768684213),(1491,576949579437753854169768378502),(1492,1117024664621359272),(1493,510079054068609174386283765802),(1494,1121515068431245496),(1495,1121526065158389941),(1496,69521204589671502350762184),(1497,131957033476281),(1498,1121523315976298665),(1499,414381198463459357),(1500,1099008064873668765),(1501,1121502422369714342),(1502,1117010365533331514),(1503,8855301917433647521875),(1504,1117024664621293736),(1505,69521167655635563243274390),(1506,914293952382427162),(1507,8486430115490425069607),(1508,8597218685024632193230),(1510,70428415436174596618125454),(1511,32989308600346),(1512,106115221545133),(1513,113812943519882),(1514,101167352152230),(1516,136904768463032),(1517,14765719633),(1518,12952944670),(1519,1099010264769462444),(1520,8412584591307564245134),(1521,12214329391),(1522,68916594078870756385980584),(1523,103915124400186),(1525,7600409873227352236046),(1528,118761216082034),(1529,544983389170819097),(1531,824254949143756935),(1532,12952485912),(1533,128106460790951),(1534,15435948079),(1535,106115154485424),(1536,68915892985501815422681256),(1537,130303940485286),(1538,8855085706165807865899),(1539,517946396499173398),(1540,85765866643483),(1542,247607957310063223079140941863),(1544,481917598943272974),(1545,75264524642109965081100456),(1546,8892141388229699272872),(1547,12952879128),(1548,8486331036855224877224),(1549,16175112368),(1550,7121154843320854896670),(1551,96768767647783),(1552,4243161012903638130719),(1553,32989308665882),(1554,936862533691826311),(1555,544997681681326127),(1556,963853886832238615),(1557,8486321961477389803534),(1559,100059182391339),(1560,33249260316405857410867217),(1561,4759656335617726603289),(1562,792729753228730503),(1563,711654509138894875),(1564,6494019569317285339151),(1565,569507430025887098196638171183),(1566,4722659247634904244241),(1567,86871888060443),(1569,10603733055),(1570,510086307623526872058413105183),(1572,16711983320),(1574,1085468127255675049),(1575,13825335343),(1577,463918595744325646),(1578,103916131229862),(1580,7895918111459421577231),(1582,932341891634380939),(1583,8523413693231168536719),(1584,70126220951324129169359015),(1585,4353827965996116664345),(1587,132505111232685),(1588,136905573728409),(1590,132506990280849),(1591,896279553872953431),(1592,132505648357469),(1594,517946946456313882),(1595,7651319855),(1596,131955220668463),(1597,517946946456313898),(1598,4722875425365692997649),(1599,9150404794861318774800),(1600,8597218666330316988586),(1601,508942496181977136),(1602,1026941675816779983),(1604,828762946549137542),(1605,9150512902143969075257),(1606,9187582063122516156623),(1607,75264487744095128357609640),(1608,132506722099376),(1610,4178651790852717771446025653182502),(1611,8486430120988587458624),(1612,33249408052505077646352398),(1613,1080949679992332315),(1614,1121528813870317752),(1615,963870381855465495),(1616,819705163584626715),(1617,136903694917816),(1619,136353267245134),(1620,1121528812863652049),(1621,74960116241692341310070841),(1622,1117019162029252638),(1623,1080962878159519856),(1624,797180567908302879),(1626,1026919682966642856),(1627,100066162303006),(1628,126456051982451),(1629,510079054068609174386283765798),(1630,106110926061674),(1631,4169446095851568226321),(1632,136347495292971),(1633,136351656632410),(1634,131948911910955),(1635,34156212899499565574660110),(1636,927828388549615631),(1637,126451824091242),(1638,8855364976073895190575),(1639,62264992867892073251520543),(1640,1085497266461581488),(1641,32342123171278224502128651),(1642,132504104665261),(1643,98967590600794),(1644,136903694672053),(1645,1117010365802012700),(1646,1117024663345487984),(1647,103916198355110),(1648,6789212565475876470904),(1649,963853891262038105),(1650,1035913683047768091),(1651,4759656335618532106265),(1652,8892371093253386789040),(1653,16644882551),(1654,69519876230419213707763783),(1656,9150666051479267893455),(1658,127006546518185),(1659,1117024656970113136),(1660,4353954082181060640826),(1661,1080990362393010288),(1662,131956831346800),(1663,126457662595150),(1665,1040450275608486038),(1666,132507057529009),(1667,69520355917831526730317998),(1668,69823878775441777262977166),(1669,4665464295148688608783003817214086),(1670,8855504605810728960144),(1671,31887917817883),(1672,8486452634044761030790),(1673,131956832059503),(1675,702594531178397727),(1676,69823878766430176404488331),(1677,15436726383),(1678,15435972719),(1680,1049435481946030249),(1681,15435948090),(1682,126454307086364),(1683,15435948122),(1685,126454441304094),(1686,453131393819343980141442719770),(1687,113812742193290),(1688,106115154436265),(1690,711647912001921039),(1691,7637740263871517638790),(1692,72544035643035237435441266),(1694,84120626413623),(1695,125358822785224),(1696,8523368657784717566090),(1697,6161707942969434431502),(1698,896275155826376783),(1699,337599989490933565040269309454190415839366),(1700,16711983319),(1701,96768768434215),(1702,14430101705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394622 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c429838714c1 0x14a4426810c8277 0xd04059813b092a 0x24cc51580cd0e46) (w 0x119c25588e0821b 0x24cc08682ad066e 0x33422a87230972 0x2cc49886270682)) (q (w 0x1cf42f98726821b 0xab646f810c8277 0xe4c17e8ce5090d 0x1e6c3dc874d113a) (w 0xcb6059877f12e6 0xd344c88a650f39 0x31521a0c5dd0bb6 0x339c395443b8fe2))) (q (q (w 0x1a1420784b70876 0x176c1a087790f02 0x335a1a0c0b30bba 0xcb41a086eb1322) (w 0x6e42db85d906da 0x14a42b4856509da 0x12e41568921092a 0x11a423d872300ba)) (q (w 0x11540598627021a 0x16f441640cd819a 0x4363dd873915c6 0x2892156c5f50f75) (w 0x187c5b4840f08aa 0xcb6066888508d2 0x2982156c2ad0ebd 0xab42fa83031402)))) (q (q (q (w 0x33c06c8991021a 0x2cc5b484b9065a 0x6ec234861f08aa 0x436066888508f6) (w 0x2cc2ee87d90ec5 0x178408682630726 0x187c06b8b35028e 0x221423d81bb08d2)) (q (w 0x1784462432d819a 0x1bc0668147123e 0xcb42fa866f198a 0x6ec06b8b35028e) (w 0x1784086826308f6 0x33444284690c3e 0x11542ed840f087e 0x33444284690c3e))) (q (q (w 0x33458480cd16d2 0x1d5c2fa8782821b 0x17d43e0432d8166 0xd06066832d021a) (w 0x334196810d0ec1 0xe541e240cd8682 0x28dc1a78347087e 0x43603685dd0bb6)) (q (w 0xd063b18cbf0ec1 0x46c0598bbf10fd 0x198221dc14f1582 0x10ee21d83418682) (w 0x47c318848f125d 0xf141c7896d0c3a 0x1d74066890c823f 0x221421d861f071f))))) (q (q (q (q (w 0x12ae1e18760891f 0x10ec30f844b068a 0x33424784b307b6 0x101c059887e8877) (w 0xd0221dc11b0876 0xd0621d8ac1029e 0x2c2221dc06d0789 0x177464a43418682)) (q (w 0x1d6a247c0b30bc2 0x23d41a283db0956 0xd0459a8147132e 0x12ae06684b30166) (w 0xe3e255838f1109 0xdf41b38a5706c9 0x98c3e6848e86cb 0x1784564817f0332))) (q (q (w 0xab437b8760891f 0x187c3b1866107c6 0x123a156c75b071e 0x33405984b306ca) (w 0x20c41a08b350ec6 0x187c5b4840f0ec2 0x12243f443658eb6 0x2ae2247c75b081e)) (q (w 0x2da4393857d089a 0x2c3c2ec44ab8eb6 0xd9424781430956 0x2cd444280cd055a) (w 0x2da41c7861f0682 0xd962e485be855b 0x2cc259840509fa 0xe3e06689c1110a)))) (q (q (q (w 0xe3c42385d51509 0xe3e3ae8885019a 0x16fc1c285cf0965 0xe3c5368b1b0b92) (w 0x221406682ad1382 0xab61a08b35028e 0xd3c1a383951271 0xd141e288f50c3e)) (q (w 0x265c64d806d13c6 0x54c0a68b350cde 0x1bf405985dd0286 0xf6c15685f50f5a) (w 0xd0658480cd0966 0x43421c8457023d 0x56406b806d025a 0x1dc437e85dd166a))) (q (q (w 0x33425983db0f5a 0xd3c1a081bb1612 0xab42fa866f068e 0xab42fa8928821b) (w 0x2db45b4411f9612 0xd1e03783c48377 0x47e584811f0375 0x2b0408f811d1571)) (q (w 0x436584810d0282 0x2cd464d8bbf1271 0x17d40868147029e 0x1f02086cb09055a) (w 0x17d4086811f8786 0x33425983db055a 0xf6c08f410d9612 0x17d458480cd0966)))))) (q (q (q (q (q (w 0x14431f411f855a 0xe74577805b14be 0x160c53681251692 0x2a405283fd1722) (w 0x22140598147029e 0x29606684b30f5e 0x47c054c34511e9 0x4343c980a5132e)) (q (w 0xab42fa80b30682 0x2f52052c0cd0966 0x12043e0410d8b72 0x187c584848916d2) (w 0x235415685f5014a 0x1ebc05288470922 0x33444282ad0bea 0x47e2ea88d2814b))) (q (q (w 0x4964eb8bc90b7d 0x4942c185cb173d 0x6ee06680b31892 0x4ec515833f180d) (w 0x113c06780f30376 0x294066805d108a 0x47a09dc40f080e 0x21ec4928b9f0b72)) (q (w 0x160c2c280cd1892 0x33443d8b6f023f 0x29409d86268377 0x1e24509879c8277) (w 0x16fc092879b09da 0x31245cf85830732 0x211c2808822855b 0x176c62482ad0683)))) (q (q (q (w 0x9ac06680b30bba 0x294203813b1266 0xab65d884168277 0x157469f434f8b06) (w 0x2e7a1c7c4cb0a02 0x294265838f1346 0x2941c7893b019a 0x13345cf438f819a)) (q (w 0x2942e5893b0b7e 0xe5606685bf019a 0xe764f684cd1249 0x10d21fec5b910f5) (w 0x32e09480cb083a 0x4a62ee85db1425 0x19ac3cd8c39093d 0x10162f085dd0252))) (q (q (w 0x1ee43368c3918a5 0x32c02d805d080a 0x9c40dd8301167a 0x17640a183db0ac6) (w 0x51c42384b3173e 0x50405985e10b86 0x13dc28084c909da 0x9ac1c7839507fa)) (q (w 0x23ea0ddc0cd014a 0x28ac05a8933109a 0x1d6a09dc13b0376 0x4ec43c84891616) (w 0xf141c980b48377 0x17cc08d86ba871f 0x24cc05a81bb156e 0x4ec43c84890932))))) (q (q (q (q (w 0xf6c2ee838e816b 0x6ee05a80cd0966 0xe3e33985f30cc1 0xe3c03681bb1265) (w 0x21e405a84b30806 0x2d606680a50276 0x2f320ddc5cf0ad1 0x160c1cc893b167a)) (q (w 0x1b3c45d834302e2 0xe3e1ff83fb0b42 0x98c1c7806d0cd9 0x18c25984031576) (w 0xff66248340872b 0x16fc33585630825 0x199c49285830732 0x98c1c7806d0cd2))) (q (q (w 0xe541ed84031576 0x178413583fd0966 0x2d409d80a5019a 0xd3451b438f80c6) (w 0xff625c89ca872b 0x25942e282d1023d 0x29405a88f70a06 0xffc2b2411f819a)) (q (w 0x29429580b50a02 0x12cc1ed83c485a3 0xe3c06685dd080b 0x5e416888470726) (w 0x14ac2e980b485a3 0x1cda209c0a502f2 0x46c3a782c518ea 0x1b4c35a82e518d2)))) (q (q (q (w 0x100c5dc85d902b2 0x2e7c25983390b06 0x5e429582d10826 0x2d4135813b019a) (w 0x9c443d42d1814a 0x160c2ec8ba10827 0x2e945d04417973e 0x312420b44358aba)) (q (w 0xd0a20bc4b3086a 0x124465487ab10aa 0x16fa21ac417092a 0x17541a184398a02) (w 0x124424a84350996 0x4843514417882e 0x122424c8ab70236 0x101221ac4cb173e))) (q (q (w 0x105c1c985dd0922 0x2d41c7811f05a2 0x105c21a80cd014a 0x47c168813b014e) (w 0x10d606680a5016a 0xe72240c121090d 0x1721cec9d70732 0x1204203840f024a)) (q (w 0xe744b9874d0b0a 0x2cc13584170726 0x47c168813b014e 0x33405280b5086a) (w 0x17447189c4824b 0x26841c985dd0902 0x4ec0538417024a 0xe3c052811f05a2))))))) (q (q (q (q (q (q (w 0x1012247c0cd016a 0x10161c98ab70912 0x12cc02e83ff13bd 0x10d409289a1073a) (w 0x2cc08f82d1082e 0x33405a838f014a 0x17641ff834e824b 0x12645f384b3024a)) (q (w 0x123c202811b0d46 0x29c20b8435073a 0x33405985dd05a2 0x2d408f838f0276) (w 0x104c4934125814a 0x211a168c5850966 0x2d42c282d10872 0x33405281250f32))) (q (q (w 0x14ac3cc85d2869f 0x2d408f834f19ae 0x11421c7c125014a 0x31a40848789144e) (w 0x13b40ac879d0252 0x160c49d86671772 0x2e7c1ed840307fe 0xe743cd838f0966)) (q (w 0x1b341a78cd70a56 0x47c13581250f32 0x1774052813b016a 0x32044e140a5819a) (w 0x4fa05ac77f0e56 0x1c0498861017e 0x32c59680e90016 0xa6405a82c502b2)))) (q (q (q (w 0x21ec3a18bb9167a 0x13b428185630dd6 0x17842ee85db1276 0x12cc20183ff05a2) (w 0x1dfc2c18781096e 0x3343be8b9f0732 0xcb4059893104d6 0x85418d40b5814a)) (q (w 0x98c36d8b5e8197 0x1bac2e382990196 0x2d4291852b0aba 0x1dfc3c082e5096e) (w 0x160c1cc8663124e 0x12cc5cf82d10806 0x9ac3ab85e10bba 0xcb4059877d1262))) (q (q (w 0x3341a080cd014a 0xcb405989310efa 0x14ac1ce40a5814a 0x275c2c283fd0dd6) (w 0x14a452e86f28167 0x7c4007800d0012 0x2cc47688f313da 0xe641fe84cd0b0a)) (q (w 0xd942b240b393ae 0x135435e851a816b 0x26745628593096e 0x340048ba112e6) (w 0x1c8c291852b001e 0x32e05a850309da 0x135c2bb827b0641 0x15f464487771712))))) (q (q (q (q (w 0x2d2c27680a50b86 0x192c56284b70b26 0x140c006800f0012 0xc82066c5490e46) (w 0x26740668299166e 0x340048b4b12e6 0x140c39180a5001e 0x32c2b4820f016a)) (q (w 0x16e442385d8819b 0x7640d1411f8a02 0x26f41318bfd014a 0x32c0668569044a) (w 0x160c51d8342824b 0x4a408f85c28253 0xdb40b6856903d6 0x2d428080cb019a))) (q (q (w 0x29fc1d8411f8e46 0x15a44cc8bd50926 0x7645fe81a28253 0x47c09487e704c6) (w 0x3341b680b5044a 0x47e05280cb0ad2 0x26da094c7ed0da1 0x1fdc112836d0762)) (q (w 0x1c092825d0ad2 0x2d406580cd023e 0xc843b5873e8197 0x9c453483b0819b) (w 0x2d406585850b86 0x1d4c5508746816b 0x2d605980b48197 0x68a08fcc430e21)))) (q (q (q (w 0xfd405a4125814a 0x4ee2668c8c816b 0x2cba168c7e704c5 0x3bc52a431b800a) (w 0x346c3b5432d800e 0x2d40528cff0e86 0x39c0c740b38166 0x6e4284418f95c6)) (q (w 0xd3e64587568683 0x68a1b2c489125d 0x2421b6c0a5023e 0xe3e45c8191134a) (w 0xec62df87d50b89 0x81a209c5330345 0x1392012c209004a 0x105e105856b079a))) (q (q (w 0x211c24884f916f1 0x10e64fe83d6886b 0x1ffa247c53f0345 0xb1c43b44938a86) (w 0x127e48d8726858f 0x1b3436988af0dad 0x28d442344ab8d92 0x7f46028afc899b)) (q (w 0x87c4b144e583f6 0x142618b81248a07 0xf161c9853d0789 0x1e7a2e3c1490149) (w 0x1b5424487510b12 0x12dc46c45c9871a 0xe6c3e087c7153e 0x1e4c1ae88530f76)))))) (q (q (q (q (q (w 0x172425984551866 0x1e0c1ea83d7068a 0x1a4c035806d0e3e 0x1b540ab81550cde) (w 0x176c1ed87af0b8e 0x172603180a50bba 0x17e22e9c3451865 0x326c24245d586a2)) (q (w 0x23fa30ec4890f3e 0x334a30fc2a71746 0x25c4208619038e 0x41c1d180c906f6) (w 0x1154429896b020a 0x1ebc3d686fd0ee2 0x211c5388782820b 0x1ebc25984050922))) (q (q (w 0x2064082437b8f3e 0x28e426b410588aa 0xa642d285ad0aee 0x12dc3c9837b020a) (w 0x260c3cf87c114fa 0x187c39c83db0ea2 0x1b5435b87c90f8e 0x4162ed85dd0b92)) (q (w 0xaf447e852f195d 0x135a2d2c3250572 0x9240bf85770b46 0x214c2d28291052a) (w 0x1f0425b837b095a 0x33c06b87931306 0x1ebc30f8739020a 0x1f2434986d50bba)))) (q (q (q (w 0x5540ab866f0f8e 0x1724052814902a2 0x3262082c3db0bb6 0xa4c3c185ad868a) (w 0x12e43cf837b19e2 0xdee36a89830f82 0x1e4c06b8a7d0f3d 0x1f1c08287bb06f6)) (q (w 0x1b542e485dd07b6 0x55434981510292 0x12ca082c7c9014a 0x1084099437b90a6) (w 0xdc425341338192 0x237c259437186f2 0xde61ed87af0746 0x40c21f80970265))) (q (q (w 0xde431080c908ae 0x26cc3c980d706e2 0x1eb43b885f70c3a 0x19bc18b85db07b6) (w 0x1a4c0a886b702ae 0x1b5408285a102aa 0x1b5464d80a50292 0x25e05281510292)) (q (w 0x1adc3cf897d1979 0x141c4ec87830912 0x208c27e838d0b42 0x52436a809702a2) (w 0x11dc1ed84b3014a 0x63400e4103820a 0xcd430d401d8062 0x1dc4099cc3308ae))))) (q (q (q (q (w 0x1b5405283170f5a 0x26cc23489ac866b 0xefc2d083350f26 0x19bc1ed83bd07c2) (w 0x4140aa869302ae 0x2940a48097074a 0x18b42fb43358206 0xc5c2ed837107d2)) (q (w 0x211c4d94379814a 0xcd41bc879307d3 0x55434983db0f5e 0x25c1d281050b42) (w 0x40c05281490daa 0x1e0c4218792866b 0xdc61ed83e106e2 0x1e0c42183790f25))) (q (q (w 0x16840aa869307b6 0x25c1d2838d020a 0xcd405281490daa 0x1dc4099879286f3) (w 0x1b5405283170f5a 0xdc41bc83bf07d2 0xf6c3d78103066a 0x1a4c0ab866f0bb6)) (q (w 0xe3408285a102aa 0x52436a8097074a 0x43c01b4097814a 0xf5c0d980a1003e) (w 0xd5c2e2838b09d2 0x226200fc47709fa 0x3d431f4037962a 0xe8c54640a181da)))) (q (q (q (w 0x284225803b10a6 0x1a4c35b8793080e 0x5540a88a930aea 0x298c3e485ab0b46) (w 0x135c26d84ed068a 0x32bc5ff822d0cde 0x1dc4067828917a2 0x5fc3d787ad0dfa)) (q (w 0xe543c141038322 0x2bd422983d70f26 0x2f7c293866f0836 0x2ffc13781570402) (w 0x2f44657825b05ee 0x40c0c8817f0522 0x33f43e084b70f3e 0x25c3dd863b0f8e))) (q (q (w 0x33f431d84da821f 0x1f043dd87c7096e 0x214c56385a48267 0x28820d9c7af08a2) (w 0xd140d98793081e 0x43c15f86930266 0x1e7c081817f0f92 0x1f1c67e87c1096e)) (q (w 0x32ba087c7bb0c76 0x2c341488bd104de 0x33f4081810f0582 0x6443dd87c7096e) (w 0x40e3e0863b0f3e 0x2c345e88585195d 0x64408182e10582 0x1d54150873e8207)))))))) (q (q (q (q (q (q (q (w 0x1b5c327873a821f 0x29419086c48267 0x4843a841b3823e 0x158c40442bf8f3e) (w 0x3cc4a889ff128e 0x14ac45943358102 0x116c631437182e2 0x261c0258bcc86f3)) (q (w 0x7545d34395811a 0x2d5400283950c22 0x5dc0b9808d0576 0x11c5588a32872b) (w 0xefe0eb808d000a 0x8345e68bfb1559 0x23427b8395077e 0x21cac17702e6))) (q (q (w 0x11d464e43bf8b26 0xa7c15086950f96 0xc841f4c7b30532 0x13a606d844288a7) (w 0x23fa283c3130619 0xae466b45a3853e 0x31a407c45a5857a 0x89437d45ab88d2)) (q (w 0x18665b086ca8b93 0x230fc11f15b1 0x18b60d186278b2a 0x18c6122847314d9) (w 0x192e3d0884f0f39 0x1c422d5c5ab0b85 0xf5a36dc1a3060e 0x29436d46f38962)))) (q (q (q (w 0x15e4207864a8db7 0x1c76215841a8c97 0x328a38fca890b86 0x12e4579477788e2) (w 0x1f5654186d68f9b 0x2f523eccd1b0345 0x103c49f47e78362 0x1fb64ac88ac8fd3)) (q (w 0x17123f8cb3b1405 0x2a7a3fcc2c508f6 0x6645ae8005162a 0x4e428381a28fff) (w 0xc140a487109013 0x2d5c1864819861a 0x210601787249063 0x2fc0b248199032))) (q (q (w 0x23444c81df10b6 0x524186484590e2 0x5045058870909b 0x1745e285fa909f) (w 0x2b9c05f87471192 0xbc3a98845109e 0x21164388115011a 0x91c464817704b9)) (q (w 0x242c44c83f506d6 0x12c4c386e70fa6 0x14005804d08fa 0x12e0468871108a) (w 0x66409581e112b5 0x78646f85c4809b 0x1d1c1448a7d0eaa 0x13c1cd820d174e))))) (q (q (q (q (w 0x3bc067804d0bf6 0x1a043a5808d170a 0x1d4c079805d01c2 0x32a026c4b9005e) (w 0x19341c68a9718e2 0x17402683f51292 0x12c5c280f3005e 0xc3440c884d011a)) (q (w 0x1d0c18681471062 0x2814379404b805e 0x2eec170404d8216 0x12c09c811f0bc2) (w 0x2b842398c2484bb 0x27d405d8b2b016e 0xbc3a1874b04ba 0x178417082c1111a))) (q (q (w 0x9760258139023e 0x147c16085851619 0x22342f0811f05c2 0x11ce22384328513) (w 0xa2440ccbd11681 0xb84160825d0322 0x178408f888d005e 0x1b8212ec04b0272)) (q (w 0x1c92144c023010a 0x12c189802f04ba 0x20c659f804a84bb 0xa4413781911031) (w 0xb841608919052a 0x147c12e8831111a 0x17840258139023e 0x2f44670404b805e)))) (q (q (q (w 0xa4448c819104de 0xb8416085a1052a 0x147e02581a284bb 0x1f3c3bf8819877e) (w 0x142a3e7c7830332 0x17041c388319592 0x2cac05b826f12c2 0x2ec16088bf044e)) (q (w 0xcaa422c2e11776 0xb043e7884519be 0x2a923e7c25d05c2 0x2c32422cb330322) (w 0xb041958cdf0b9a 0x524026484d85c2 0x3e2026c6f30056 0x2bcc026802b011a))) (q (q (w 0x42c1c3850b09d6 0x2f5405d80b714c6 0x12e417082c11776 0x8042c28be0909f) (w 0xb0445f884f161a 0x1f3c426822705c2 0xebc1eb425d84ba 0x137437943af87b2)) (q (w 0xb8416089f90b82 0x316445686ca8de7 0x23040a487cf8c5a 0x213613184311a12) (w 0x27ac13188c10f9d 0xebc1a1842b0292 0x21341f284fd09ba 0x6c448482330de6)))))) (q (q (q (q (q (w 0xb0445f820f136e 0xa2c014817f05c2 0x65417c890887cb 0xf941958029117e) (w 0x2e523e7c2e10582 0xcac3e785cd8b9a 0xf9617082c107ca 0x55c17082750de5)) (q (w 0xa41f281731162 0xb042e68d0684eb 0x2a9c4f5428b8516 0x2b842d582f11086) (w 0x23c005804902aa 0xa416088bf027a 0xb8413a81570516 0x2b3c01587fa84eb))) (q (q (w 0x205c4fc85ab08e2 0x2ec16088bf0292 0x9d613a82e11776 0xa2e57e8c0505b9) (w 0x6860fb81a109c9 0x7de32f8a1f0d85 0x52414581a18342 0x9240bf82e502ae)) (q (w 0x6860a481a08517 0xa2c528820f02ae 0xa4414a817f04c6 0x230413a82e10582) (w 0x7e40e5878084eb 0x1d0c63c814912b2 0x9741318275199a 0x1fb4364425d8096)))) (q (q (q (w 0x55c12e42758292 0x32bc2f8864884bb 0xbe41198a508517 0x6542e6832a85bb) (w 0x333413a41b18362 0x2f5415e81b084eb 0x155a0d8c2bd02e6 0x240a178c26311d2)) (q (w 0x1b64698826311d2 0x17742f886730292 0x5444c188ce87cb 0x72c0a48a6b00d6) (w 0x19bc6988a4304c6 0xaf40d883e50ea2 0x55c12e85dd0096 0xec0ad8a808363))) (q (q (w 0x1dc43d680a119e2 0x14841d4851c82b7 0x2fcc2058573018e 0x95c0ad879308b6) (w 0xa5c06787c70972 0xa64130824902fe 0xcac5e782e303fa 0x1adc4c181f9041e)) (q (w 0x4e452185dd02a2 0x1dc43d687510dfa 0x1a4c0358cc50f92 0x19bc0ed82f902aa) (w 0x31e5698263195e 0x31c2f882f10ce5 0x135c0d68936818f 0x15342a5809f013a))))) (q (q (q (q (w 0x147413082570a9e 0x17742ed8bcf05c6 0x15fc133415b896e 0xc42fc87f310ca) (w 0x28b404f809d0722 0x152c27984f10aa2 0x58c26b80ad0aa6 0x81c042808b02fe)) (q (w 0x2f4411082990412 0x1c143da85dd0bb6 0x17c43e584b70eea 0x40421283e6835b) (w 0xc4159809f020e 0x180c2fc861301a6 0x28b2069c60102d6 0x15341a283d1071a))) (q (q (w 0x13cc04f84d507b6 0x17c42ee85db0066 0x40406880d28203 0x192412f8bff041e) (w 0x7040e781ad038e 0x1ed418b827902b6 0x12dc09087750e0a 0x2afa069c5f10f96)) (q (w 0x4062ed842305da 0xe342a58a7707b1 0x17742ed85210a3a 0x18040bf8952820f) (w 0x41c0e081c7041a 0x17742ed8101049e 0x17e432084b70be2 0x18c03280670476)))) (q (q (q (w 0x12dc34b86bb01a6 0x1dd433987cb02aa 0x17c43aa87b50e0a 0x22ac5408a4d1486) (w 0x4e406381510972 0x1ec563895c80cb 0xae4227892d001e 0xa5443e8a550f26)) (q (w 0x55434980cf01ae 0x28403d40678f5e 0x88460189a50bb2 0x2782069c17705f2) (w 0x2841db85310766 0xe4147829516ea 0x34c65782b917fe 0x29f43c98d4d108e))) (q (q (w 0x1f1c0aa869300ce 0x1943d787c90206 0x31c52684b91156 0x1940a48a6a80cb) (w 0x55c12e804b147e 0x7fc30640658362 0x142c0268af3011a 0x2c341c3810b09b2)) (q (w 0x298c5ff84e71232 0x12e41608ad30b0a 0x19e25685d8809b 0xbe4528820f0341) (w 0x30640bf819d1212 0x2b4c13188bf17aa 0x55c2ee804b0582 0x31e12e80650362))))))) (q (q (q (q (q (q (w 0x2c341c389611061 0x161453184e71232 0xb045e886eb01a7 0x6640268bd48207) (w 0x24245ea404d8582 0x13464781078012 0x55c0638bd10206 0x19416088bf0362)) (q (w 0x3e4223888a809b 0x31e58a808e80cb 0x40e0b988590305 0x222a085c39f07a9) (w 0x56e1e781570292 0xa5c0ab813d018d 0x56c3fe83810a1a 0x2400689090216))) (q (q (w 0x15a429585290df6 0x1c8c25c87ef1922 0xca415e82b907ea 0xe407a8064818f) (w 0x23f4137847f0522 0x60c2af85d90862 0x15a2032c7ef064e 0x245c032832b0ba2)) (q (w 0xfd43918155108e 0x1960a48157018e 0x1a24366845b12e9 0x1e42085c7a30f12) (w 0x56e36586651122 0x56e0ad840f0905 0x1b0c3a28bbd1529 0x56e131815b0d02)))) (q (q (q (w 0x98c024810b1356 0x1b4c2c4879c8217 0x30dc242419d9822 0x1d120cec19d1a6a) (w 0xf541c6819d0196 0x3e414681670216 0x2f4a065c3f504c6 0x83c065800b011e)) (q (w 0xd641aa856b1332 0x12244fd838106ae 0x19419b8a97122e 0x55406381570292) (w 0xb842ed83f502a2 0x196026804b0fde 0x117404d80570c41 0x15f42fc85b30062))) (q (q (w 0x1842ec84ed0076 0xfec4418183083e 0x319c12b83db124a 0x1da43be877b0f0a) (w 0x198c3f787870dd2 0x2fac10781550d0a 0x25643a181510d52 0x12c13181570292)) (q (w 0x5ac37582990a56 0x984425832b0c02 0x84c5e78bff05ca 0x72c4ed820f0422) (w 0x1ba43bd878117d6 0x1343f782e10bb6 0x544364895f0cc6 0x55c0a489590e86))))) (q (q (q (q (w 0x1943bc804b04c6 0x22e4567838e80cb 0x5245e88bff1666 0x1941178c1b02ae) (w 0x2c54048409b809a 0x82c4d284b9018f 0xdc458281570292 0xb0415e8b330a56)) (q (w 0x8bc60d809b0572 0x226a04dc04d00ca 0x324445284bd0332 0xaf459982c107ea) (w 0x32e1178c1b0572 0x2112085cbd11801 0x42c1178c1b02e6 0x21dc1fa856903de))) (q (q (w 0x8bc60d809b0196 0x2772026c04d00ca 0x14145bc406589ba 0x32e47887c48137) (w 0x42e1de8a5b0169 0x222a0cec4cb03cd 0x165c0cf41a18452 0x6b62cb8d3c833f)) (q (w 0x2ca0d8c65904c5 0x1fbc05240b38fde 0x7e1f8801e83cf 0x124a0f7c5f513dd) (w 0x14dc31c42138622 0x8ee238893a8453 0x86a12bc3071035 0x1c8c40e421b8be6)))) (q (q (q (w 0x98650c89ae84bb 0x12a133cb530095 0xc540fc428d9336 0xace18a81fc8523) (w 0xa0a021c6270085 0x17d459242bd8626 0xc1e01784a085e3 0x1f72188c5950345)) (q (w 0x5740e84313862a 0xc56017850883a3 0x187a1abc5950881 0x140d0435998f2) (w 0xe3e2fa849c8343 0x34b213acc7904e9 0xbc4a743a9805e 0xf9629e8404879f))) (q (q (w 0xc7e18b80a5063d 0xac23943098612 0x95e29c8256880b 0x323a1bcc58b06f1) (w 0x3b41ee440b8576 0x107e47c86c087bb 0x1d52212c15712a9 0x260c2f886bb0232)) (q (w 0x17c433744318272 0x207c131445d8ce6 0x14a42b4820f045e 0xc345ac86cf0686) (w 0x12c4361804d0da6 0x11c60a48183070e 0x11c423084ab0d95 0x1b0c08e804d077a)))))) (q (q (q (q (q (w 0x5240a886990d9a 0x121c2b9897e88e3 0xe4c2ee834688e7 0x2694063820a8907) (w 0x26d46988b051166 0xf6c2ae85630906 0x12e436984710966 0x55c02683bd0306)) (q (w 0xb845ac86cd0d9e 0x2d9c41040c78292 0x23d40ad4471845e 0x8bc2e78a350dae) (w 0x55c0a88155041e 0x12b4244830d0d9a 0x52424886cf108e 0x26c459430d818e))) (q (q (w 0x10d424a84910b9e 0x1b3c063830d0137 0x29ac17040c78292 0x1882063c149018e) (w 0xfa186c48d0916 0xc3a98053039e 0x10ec00b848d07c2 0x1ec41c98ab708b6)) (q (w 0x1f0c3ca86950e02 0x17742ed804d0ce2 0x2fcc34840178236 0x5c24383930f22) (w 0x1ae43d0804d0236 0x31c0aa815102ae 0x8bc4488262802f 0x19c43e18753041e)))) (q (q (q (w 0x178406381570ad2 0xdee2e7837a80a7 0x1ae408d885307c9 0x14a41bd44838f86) (w 0x120a029c01700a6 0x31c0a8805307f6 0x13400b87b30f42 0x41452487c0802f)) (q (w 0x1774026801700a7 0x2dc200bc5f10f42 0x4163778cd70316 0x177c0ad8c110f39) (w 0x11fa0adc5e104c6 0x12cc2ec83870b0e 0xa3a0adc15b0912 0x133447a437b9a86))) (q (q (w 0xdec5ba84ad0922 0x1341de815b0072 0x55c0a8814902aa 0x132400b85dd018e) (w 0x158c10785e104c6 0x41c0c1832b0abe 0x212c0c184c919aa 0x12c429483ba820f)) (q (w 0x214c04d83a100be 0x345a08c3707ca 0xef42d281051742 0x5440a48155009a) (w 0x60c26480c702ae 0x13aa02fc3290572 0x26e1ed85dd1052 0x7f467181cb1779))))) (q (q (q (q (w 0x5fc25e844b0b66 0x15f4005809b0e3a 0x12bc1fd85d900c2 0x14ac1b88c670962) (w 0x41c14c832900be 0x5440aa804d04c6 0x17842ee85db02ae 0x60c27680170972)) (q (w 0x1c2404840179096 0x6644d2820b0ffe 0xef400b822f08e2 0x12e40ab8149009a) (w 0x241200bc1830992 0xbe41928bd50206 0x60c264801705ee 0x5c0298a4c802f))) (q (q (w 0x5e2ee804d0be2 0x1343e48cbf1485 0x1e8c06381570ce6 0xf841864053802e) (w 0x46c1c98ab70876 0x14c2a485f70f8a 0x1ed435d86730f46 0xc5c2ee80170eea)) (q (w 0x31c0ab8151009a 0x6641b8401785c2 0x22e45ff8b330416 0x19a4170845d045e) (w 0x18c038806d0cb6 0x1340ab80c7002e 0x440368b46802f 0x1aec2f886b680a7)))) (q (q (q (w 0x1866048d0e80bf 0x26e3a885f10ea9 0xb04063cbd11831 0x133c0b88177002e) (w 0x171442c80108207 0x194c253845519b2 0xb0402683e3183a 0x52400b81550bb6)) (q (w 0xb043f3401182ae 0x314a082c173002e 0x46026834d0022 0xb045ea41038206) (w 0x98a0adc017020f 0x24140fd82b98322 0x2f542f085dd02fe 0x5c16085a115fe))) (q (q (w 0x56c10c82b885c3 0x178467a866b05c2 0x3384482828e82b7 0x5c16085a115fe) (w 0x56e0ab815b051f 0x2c34170c9611591 0x102c0ab8ad31232 0x56c0b9858509ce)) (q (w 0x5c160804d077a 0xc62081c10302b7 0x2f441958263041e 0x5dc2f085dd05f2) (w 0x40e00b82c10206 0x2f5447a838100c9 0x1ddc23485c519b2 0x98a032c0170582))))))))) (q (q (q (q (q (q (q (q (w 0xb040bb8bd10632 0x83c2f085dd002e 0x17f426786288633 0x414377825f0816) (w 0xddc01980550632 0x223c04f809d002a 0x1b2c343866507c6 0x83c032878b0dda)) (q (w 0x5c0aa8103009a 0x41a00ac1570292 0x1b2a083c01717fe 0x299c2348665198e) (w 0x5fc0c881b504c6 0x2ffc17c828f020e 0x17842ee801514a2 0x55c0a480170206))) (q (q (w 0x98c0a48954802b 0xb040268bd105ba 0x256415c4103802e 0xef40a48157020e) (w 0x98a15cc105009a 0xae44ac805301a6 0x1341de814902ae 0xa3a029c0170582)) (q (w 0xae61168bff1a62 0x542f0810300a5 0x40e037866e802b 0x2f4469880d3195d) (w 0x1341de806f04c6 0x98a069c0170582 0xb7436a80710572 0x134069866f028a)))) (q (q (q (w 0x181a069c5e1002e 0x27412f803300aa 0xc64107828f013e 0x15600b82c10656) (w 0x15417c82f7051d 0x1e4c2348a6680ab 0x1eec0838c53036a 0x19bc02a8cf5020a)) (q (w 0x55c30d80970d26 0x1684026831702aa 0x34c37e87ad002e 0x2c345694015802a) (w 0x15600b82c10b0a 0x299c00884690d55 0xa3c0ca81b50d66 0x13432a806d002e))) (q (q (w 0x54402a81490d32 0x98a008c157002a 0xbe45e8832b1962 0x5240a886990022) (w 0x178400b82c1009a 0x1ada008c17f002a 0x4600a801102a2 0x5c160817717a9)) (q (w 0x139c170840a80ab 0xa5402683bd02e6 0x56a04bc0170582 0x19451b86ab069a) (w 0x14c1f181490d32 0x1540ab86b70caa 0x542f0804d02a2 0x2b3c54f40118022))))) (q (q (q (q (w 0x2ec40b85ab000a 0x22340cc8b4d15c6 0x68a00ac0170582 0x5244468d130022) (w 0x6d453384690f1e 0x294417c828f0322 0xef400b810717fe 0x31c1474053809a)) (q (w 0x5c16081050816 0x5465d405380a6 0x14c1de814902ae 0x1344da8545041e) (w 0x15442b401582fe 0xa3a00ac105002a 0x545e88199012e 0x14c00b82c1020a))) (q (q (w 0xbe467a828e802b 0x14c00a8a5117fe 0x5600b87ef002e 0x5e2bc864b1139) (w 0x13607a80ed02d9 0x14e08f80151685 0x15634480d50e5d 0x1965f0822d0121)) (q (w 0x2aca04bc5910345 0x1d0a04ecaab0372 0x2ee36487790242 0x31e48f89590521) (w 0x246003800b0121 0x1c92069c41f0db1 0xa843e44105821e 0x1d8a083c7390ec6)))) (q (q (q (w 0x87c32b410f8a12 0x56e36281458daa 0xc0a0cac22b0b91 0x27fc3ac82850286) (w 0xb45fd84df034a 0xf64106890b02fe 0x165c1298711011a 0x216a016c7650e4e)) (q (w 0x12d425d857b0492 0x121c35e8a9c834b 0x14d43af41b5881e 0xed41dc428f8ec6) (w 0x542c042b9885e 0x7740e8405d80ba 0x19dc15786d883bb 0x23b438a894a8583))) (q (q (w 0x179430c42dd86aa 0xc0e2a186da85c3 0x159218cc69f0bb1 0x2df45c543778b9e) (w 0x101c207858108d2 0xe86367884686f7 0x1e9a1dcc2c518d1 0x1244423807d0a6a)) (q (w 0x2edc359407d892a 0x1b521ddc6d10f36 0xeee1dd85350c3a 0x211c1f0c5cf1469) (w 0x346c31d83f50e46 0x346c1fa89fa87f7 0xeea205c3fb092a 0x1f6c55684990912)))))) (q (q (q (q (q (w 0x1f41f883d1071a 0x1f62058d1307f6 0xeee1c285630a15 0xc021fdc9c10a61) (w 0xc8c1388247029e 0x9c60dc85b90bb2 0x2f94123814900c9 0x240068b91048a)) (q (w 0x1ddc25981b90992 0x1324423827109ce 0x1c0a006c4fd09ee 0xd7c5748959078e) (w 0x19466786cc80cb 0x83c0a482210362 0xd7c25980ab07b6 0x1d6c2cb850880cb))) (q (q (w 0x9c602987a10e5e 0xc0639c87f10cb9 0xc040d6c1ad0345 0xc8e02980a506be) (w 0x29465b876b0d85 0xc8c0d6872a8817 0x2941af82710816 0x63c1dd41ad80a6)) (q (w 0x5640d687f9058a 0x63e055824302e2 0x277c14c878f0199 0x83c1dd82ad0b8a) (w 0x33602980a506be 0x3340cc810d1059 0xfac19b84b902e2 0x90c0bb833d04da)))) (q (q (q (w 0x24438e8b8a819b 0x13ac106802706ce 0x189c2ad810e804f 0x9c5fd88f50b02) (w 0x3341d884ed0776 0x83c029818f029a 0xf6c25c81e302e2 0x5dc19e826d066e)) (q (w 0x90c05283eb06be 0xc543a840278156 0x336052855b0ec6 0x3340008597093d) (w 0x1ffa066c3b109da 0x5c41dd85b916ca 0x1d1c133874c821b 0x325a087c02f0e9e))) (q (q (w 0x43e02e810f0642 0x20b414c82ad13be 0x50c066810d0b8a 0x83c0528243004e) (w 0x2ac1ed84b902e2 0x176419e826d066e 0x12cc1f5835f02ee 0x1b4a013c1e903da)) (q (w 0x9d445681f7060e 0xeec4ac84eb02fe 0x1942e281b1068a 0x5419481490442) (w 0xfac136835f004e 0x5c40bb820f067a 0x12cc05584b90bb2 0x2f02013c1e903da))))) (q (q (q (q (w 0x5e40b883850dba 0x1c6c2f2812680cb 0x1cfa066c0a5067e 0x12c0a1871b005a) (w 0x492016c0a5077a 0x5c4529810d8442 0x19411d8b450972 0xef402585d9004e)) (q (w 0x7b425980ab132e 0x2d14086412783d2 0x176401380650476 0x2ac4cb83bd0096) (w 0x4360f481ed0966 0x30ac535806b08b9 0x52461d818f8346 0x49c08681b10486))) (q (q (w 0x19411d8b45041e 0xef402585d9004e 0x7b425980ab132e 0x14cc3a7410d83d2) (w 0x32c39b41278ea2 0x26ec3b140cb8ec2 0x32c29986b7020e 0x49c2ee80cd029a)) (q (w 0x8841e5817f005a 0x23043fa84e313d6 0x2d14025810d0c76 0x10ac4cb823b077a) (w 0x78c0bc820f0672 0x9c03280ab0972 0x7a40f685d90966 0xb4c0a181ac805b)))) (q (q (q (w 0x9b412281e10652 0x5e40b88177005a 0x12cc01380650156 0xb60f481ed0bb2) (w 0x7845228299021d 0x5dc1368343048a 0x32e05283db02f2 0x33605289430ec5)) (q (w 0x8ec1de8ceb0a3d 0x20b431d80cb132e 0xb400a80a50486 0x1764107802700ca) (w 0x7b425980ab0972 0x33ac0d1402783d2 0x313c05289bd005b 0x3cc65d4065936a))) (q (q (w 0x2744529817f00f6 0x26d4627806509c6 0xffc1fa823b137a 0x2e7c2b18225046a) (w 0x5c40bb820f004e 0x2ac25c85d902f2 0x9e0f481ed0966 0x12440bc84fd0685)) (q (w 0xc42032c027092a 0x212442f407b8096 0x8840d88c3b0bda 0x294008814902ae) (w 0x1ee207820f00f6 0x1ec25b89fb0efd 0x9c03e84950912 0xe0428083bb0bde))))))) (q (q (q (q (q (q (w 0x5c42448065108e 0x1ee2078179004e 0x1ad4497811d0e9d 0x122424c840f00f6) (w 0x30c4131407b804e 0x8cc110872f0cce 0x1b3410780a50022 0x1de2065c6270346)) (q (w 0x2941218aad0666 0x32c0a386670292 0xeec03e84ed041e 0x211c280879f0702) (w 0x1943cd817902e2 0x12a065c02700f6 0x1e6c25b80cb13ca 0x1f4276807b0f3a))) (q (q (w 0x1ee313802700ca 0x1b5a065c02f0ea5 0x24440a38223094a 0x1f1c1de83930dee) (w 0x27ec3c2410d8f42 0x1f0c0138495021a 0xeec03d80cb0f7a 0x19442383810a02)) (q (w 0x1960bc802702e2 0xe0403288f500b9 0x9c2488179108e 0x1cbc41986cc80cb) (w 0x43667c874c80f7 0x208a087c807023d 0x17a2032c02700ca 0x31e45a28a47031e)))) (q (q (q (w 0x63e13180150912 0xd041c580211a8d 0x63c4e383551282 0x5e40b8820f108e) (w 0x88411984950932 0x8d40aa8149095e 0xb2010c02700ca 0x5e44238a4700fa)) (q (w 0x9c0328021014a 0x46c61b86a28043 0xb66048747004f 0x63e35482eb0ead) (w 0x31d20d6c2eb071d 0x4920d8cc0713d2 0x328439741e1802a 0x7a603683c483c7))) (q (q (w 0x2bc20f6c1490a0d 0x103c17184870a32 0x1ad434c86ad005a 0x108a0fbc6a304a6) (w 0xbd415085090a2a 0x17f430286450c2a 0xa1413281c70356 0x1abc55f82e3180e)) (q (w 0x1ab40cf802f0d36 0x94c35a8699005a 0x5a20cfc6a30d72 0x1fdc42183d70092) (w 0xd440c684da8467 0x6d211ac5dd0bb6 0xeac28d41b58242 0xeb402c4243874a))))) (q (q (q (q (w 0x1d3c25b874c84cf 0x9d65c1873684e3 0x68a169c987133d 0xfd448f42f591a2) (w 0x2944b4431587ee 0xe22191c7670e22 0x2c1410541bf837e 0xd9e1de851e8683)) (q (w 0x1b6a044c0ef0111 0x14ec34743858a7e 0x5436d43898d22 0xe9614c8c828717) (w 0xb14634881701c9 0x77c68e40e5800e 0xf6404587da8757 0x110c1c683451352))) (q (q (w 0x1741d5840f16da 0x1e3c00a80a50346 0xeae1de804b03be 0x2db4349838d1351) (w 0x35c34786950a6a 0xef402581a30756 0x1e3c02e8015014a 0x1c5fb43ab83be)) (q (w 0xeae09083aa875b 0xe2a0cbc005032d 0x65c13181df0f1e 0x1e6a1c5c3bd0096) (w 0x3940ef86d10756 0x3942a1838a81cb 0xef4025819704c6 0x394181874c81cb)))) (q (q (q (w 0x98c0ef878f002a 0x3961de804b032e 0x2220efc469046d 0x1c00280e5164e) (w 0x8c46e408983be 0x2941de881881cb 0x23b444d41df802a 0xe2e0b9894c8607)) (q (w 0x256a1d5c0e715c5 0x1ad21ddc4e3037a 0x103c51243cb8a66 0x102e2cb800087ff) (w 0x2c7a20fc3db1365 0x138a211c90503e2 0x158c21c442f98c2 0x10e61ae89ff15e6))) (q (q (w 0x2bdc53c8029131d 0xebc1a1402995e6 0x11761fa8ce88877 0x10ee1ae8b030875) (w 0x11c60cc8a5716b9 0xef4238810f16c9 0x2ef2238c4b90096 0x2f8c4da44838286)) (q (w 0x7944f98c808927 0xc6018806883cb 0x492034c5330ed5 0x12760a8853d0002) (w 0x18f2250c53306c1 0xd82252c0870102 0x414043618196 0x5439d80d50196)))))) (q (q (q (q (q (w 0x463b81a2896b 0x12f639084bb8196 0x8440af8cd30f85 0x60460681f90fe6) (w 0x94412582bd030e 0x1ae425a806b01aa 0xa9c33886d7186e 0x1a540ab814902a2)) (q (w 0x1ec43b9870102aa 0x5439d80cb0002 0x1f2c2ee87a10ea6 0x604261421184d6) (w 0xbb4177827703fa 0x1c455b8d17091a 0x60a125c11d0396 0x84439041bd837a))) (q (q (w 0x19c440786d68423 0x1f1c3e181570292 0x12ec3a987210422 0x10f43ee42118e42) (w 0x10f6052836084ef 0x84610880a50979 0x13ec0c9822b082d 0x105c1128ac4882f)) (q (w 0x1f0c37f85330f8e 0x2b1220bc2110972 0x12d6192821117a2 0x27ea25dc3f50dfd) (w 0x1bfc68e852909ba 0x12ec2b4856b061e 0x161c2ec44bb8422 0xfce1f988ed0936)))) (q (q (q (w 0x1bfa229c4530e75 0x2b143d9856107e6 0xfce108822b044a 0x2d343e58ad10e75) (w 0x3474139858504de 0x9be10880cb0bb2 0x9bc24d89151a39 0x2b1411787650f66)) (q (w 0x9be108822b044a 0x12e468e882d08a5 0xfcc137855f0a52 0x83c11787651146) (w 0x32c5e782e50976 0x3482137c5110422 0x5fc55243f382e2 0xa6436b80d5057a))) (q (q (w 0xb1c43b81490d2a 0x8bc0008ac505ee 0xb1e00a873b0422 0xb1c5e88155118d) (w 0x1fbc117818307e6 0x84413780a5002a 0x14cc052851084df 0xb1e13787c70f86)) (q (w 0xd144d98c330f29 0x1e142f883d10f96 0x11541d98cbf0ed6 0xfec29883b70dae) (w 0x42ec87a10292 0x14cc17b8317145e 0x1a5413787c70f86 0x89c1108ac502aa))))) (q (q (q (q (w 0x1daa229c2c70422 0x161425ec7cb0be2 0x1f1c3e185330002 0x89c1108ac504de) (w 0x12f2261c2c70422 0x419484ad09ce 0x8441138221158a 0x14cc16384c308a6)) (q (w 0xb1e13787c70f86 0x1f1c3de853506c1 0xe5c3d0445384de 0x57c3f98063007e) (w 0x6340c287c30416 0xcac14c828302fe 0xb9417782ed04a2 0x1a5406a8bcf05c6))) (q (q (w 0x55433886b90dae 0x55c39d81510292 0x1c0422980a50022 0x32c00087b10ee6) (w 0x1ef4163826f0422 0xfe134885a8023 0x57e1ec804f1a5d 0x15ac1058bfb07ad)) (q (w 0x1cec1d58694830b 0xa6410882a1055e 0x1f2c2348c9c831b 0x1d941908299031a) (w 0x844065822f014a 0x320c6c20f0f2a 0x11a41eb8065076e 0xd744ff8cf1156a)))) (q (q (q (w 0x3428742518972 0x360108a4707f6 0x3600684690e0d 0x41d5c4690979) (w 0x52465f86d687f7 0x2b1405586710716 0x211c1fd80210966 0x27400684e106b6)) (q (w 0x1ae408e82c70382 0x1e841288785093a 0x12e43e187530a66 0x32c3d9818d0f8e) (w 0xf0a006c7950422 0x211c1d5818d97b6 0x13843c2834506b6 0x12e400087b313fe))) (q (q (w 0x14cc3ca87a10ea6 0x2ea21d5c7c30f8e 0x51c07b43fb88d2 0x2f43bb84c10212) (w 0x1f84228844b11ea 0x1f0c3c2818d068a 0x143c3d084b9171a 0xfec3d98a47108e)) (q (w 0xeac108800d07e6 0x13c53d418d8f2a 0x6341ae816918ba 0x1e541d583f307f6) (w 0x3410884b9171a 0xbf408e86b8831b 0x1ecc0e0891304de 0x120436b42fd8422)))))))) (q (q (q (q (q (w 0x176417e8209094a 0x157420380bd0e3a 0x138427584510896 0x1e141c987530972) (w 0x1e543d087c3122e 0x3421a84b30422 0xf6c6a2818d0f66 0x1f0c48b84b30f0a)) (q (w 0x1ecc00684350f42 0x12c44444209831a 0x1ecc0c6820910a6 0x1f0a006c00d0f2a) (w 0xc5c05280cb0942 0xfa43f287ca831b 0x12ec3b542098542 0x1f1c18b80a50002))) (q (q (w 0x14220c6c753031a 0x1da17ec0cb0002 0xbdc25a4077831a 0xa6451443ab8656) (w 0x8440bf81930756 0x1cec00680770dae 0x64e0c68765002a 0xfa60c681510ec9)) (q (w 0x138c5ae884713cd 0x9bc5c68a3d09d6 0x1ecc1d587530232 0x1d9425c800d086e) (w 0x82c03b86d7031a 0x8440c982070382 0x81a03bc3e90d72 0x8440c989a515ae)))) (q (q (q (w 0xd2c2fc407780ee 0x5ac20484110c42 0x1e8443783a30c02 0x237c0e381cf1866) (w 0x139c16381a308aa 0xa8c35c87cb0232 0x55434a8151054e 0x1ecc3d887730e02)) (q (w 0x1cec00680cb0002 0x8bc3e38533002a 0x884562825f0f86 0xa641088077044e) (w 0x6360a486d70ea6 0x139c27584550ba5 0x8040d185f10f96 0x2b1425c80cb0002))) (q (q (w 0x1f1c29982270442 0x343e18211045e 0x55434a80770652 0xaf40e08abc8327) (w 0x8440008119058e 0x3406d818d00ee 0x54435c80150e76 0x6365ee87530326)) (q (w 0x1dc10789630ea5 0x1ae40c68765014a 0x63421e41938282 0x83c10488a884df) (w 0x1f1c0c68765014a 0x1b5c03b87c30a66 0x281a0c9c26f0326 0x193431e84d90532))))) (q (q (q (q (w 0xad451e855f0f96 0x1cec0cc882d150e 0x1bfc3e383f50326 0x32c1378533082e) (w 0x12e400684370422 0x6343b280770f86 0x2ebc25e8752801b 0x1f1c2858ac5108e)) (q (w 0x1d9411782270442 0x43d983b705fa 0x1e8203bc00d0422 0x63636b806d078a) (w 0x81c3e589dd0475 0x443e381c10be2 0x6343c2824507ea 0x19c41b087530232))) (q (q (w 0x5240ab86b90dae 0x3410887b302a2 0x49403b83db0f86 0x143203bc0cb0002) (w 0x341b0826b07e6 0xbf43b2822f0ad6 0x2fc20c9c0770422 0xd44477420980ee)) (q (w 0x4cc008838d0692 0x1d4c3d08061135e 0x237c3ca8d390746 0xd842f887cb08d2) (w 0x55c0a886d70d72 0x1ecc3d887010292 0x1f0c13c800d0f7a 0x82422a81930f8e)))) (q (q (w 0x32c000812500ee 0x1e5400e80028023 0x1f4c1a2835500c6 0xe341cb839107a2) (w 0x24bc4be84850f0a 0x1b5c33880d50236 0x1ec4380814902ae 0xe1b7800d0f7a)) (q (w 0xdfc3ca89fb0085 0x1224259845508ce 0x1ae43e1800d0006 0x52436b80d502a2) (w 0x1e8419b81550d2a 0x3814a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,974962),(1,936859232069632055),(4,1026919682631073927),(6,1892466),(7,1026919682631073939),(8,109958814089271),(10,1581239),(11,8486033762441816105010),(15,136904701501641),(16,972895728891699262),(18,8486322025807343861928),(19,711654509138665499),(20,571997215260460429914624344232),(22,86871887831067),(23,516155),(24,2951834862554047455239),(27,8523413676186657964167),(28,968375087236817043),(31,8523229028602338467990),(35,114363102224523),(37,639039),(38,968374536809668746),(41,1294399),(42,819738701105192983),(45,972895731307700371),(46,1753174),(47,1117024659453255708),(50,136903694622893),(51,134156258058428),(52,576525631073640507),(60,932325396946477102),(61,55011954481556360677253176),(62,15436849263),(65,74962293182703810020827344),(68,136903090692231),(72,927828394523099279),(75,576527280139386935),(77,136355549028410),(78,1040455770481967273),(80,8855405529915917942896),(82,1572993),(83,1121528809910419486),(84,118761685942343),(89,136905372663886),(90,9187564034978701901902),(91,1121515066753458342),(93,113260301500443),(99,4868288394206855639628913987371039),(101,933951),(102,614090803521092519613805625392),(104,284753714274889124271362351123),(105,9150449851754554531870),(111,118211795427475),(114,114363102060679),(128,506366417395648508693805261273230469382173),(129,8855085735304879267855),(130,1116998272918437945),(131,9150666030035837517881),(133,75264524628593120563003584),(134,8486033762441816064058),(135,118210386403391),(137,75264155630656302175609001),(143,12886196287),(147,16107036730),(148,8486213921819200970767),(149,127008761110697),(155,4462605538603796465946735408185484),(157,1121531013564604623),(162,8855148803290908991518),(165,74960522092585459421347997),(173,8855301933380122583070),(175,113812742430862),(176,29922832695026112912244742),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,8523368657784717525126),(181,14905419600110310195234),(182,95117554827398),(183,99515601338502),(190,163355144567727868511113725296057621217314),(193,16175136961),(194,72845455409661261185933454),(197,4464630029828476887065),(198,5829684596478979989521),(199,7600923335263932358715),(202,8892357563211104788655),(203,113811735830663),(206,130304208887976),(207,711654506722721814),(208,7674777888649368551563),(209,70376663924798),(210,68613292559673589442175058),(211,8523422700980246069390),(214,69822218100018308717174813),(215,297137347494716231541116469282),(216,58337164568266199873568790),(217,864777993632219166),(218,515045622497044264321464885279),(221,132505983910064),(222,132504104673449),(223,128102769434758),(230,2170465435547780508135207559380998),(232,262473513392659557448776220682),(234,1035945575932330155),(235,11544125578),(236,15436529783),(238,262473513392673069347169959946),(239,113811735298151),(240,100613233688638),(241,100059182260251),(242,616566985941785177053134708909),(243,16712081537),(244,3948013103325701726225),(246,12952526903),(247,62126769537071),(248,124806650757288),(250,4095469951328608182298),(251,5829873752061845626908),(265,463901001410535466),(269,544971293200818193),(276,508950193299922958),(281,8523368657784785199302),(282,4759723895660592160775),(283,972895730905047175),(286,101167352111273),(289,495454789460172877),(290,125358554357967),(293,14250889955449442882933287491928209653203114123293),(296,8855477605105900331183),(299,508942495175229478),(300,282280554095039643588122443794),(302,9150670557827942711496),(304,8486466158589753491595),(305,11677450286),(307,9887873682463994781706),(310,136355885252788),(312,126451555524666),(314,1035927977571672118),(315,1226677109833341268884381457339993297346764814),(318,100617193644201),(319,517946396499173414),(323,1226679837741495613525919272475096149085470754),(324,62568626568112847784632374),(325,9150666023438097121409),(326,463919145969770518),(327,1080990367291924544),(328,4058499894839557218318),(329,9150666051479267909830),(342,8486475167988299972808),(344,7785057487640853307495),(345,4058495388490882342926),(347,2434136759790973803798492227059736),(348,8892375604000712237256),(350,4353683833213707083798),(351,131948911779867),(352,9150296712868308394014),(360,105565331505198),(361,936862532618076299),(366,72846193315469501341966475),(367,1115146161251131626764374315927113725758259206),(368,64684246675877802850058270),(369,32438948806682),(376,508942495779119121),(378,7600923319873453948990),(384,72542264440288960181616671),(385,74962293182703809685217478),(387,3947959048583220944910),(388,35738154827807),(389,62266173752288553118916752),(390,122407429003680743806222365),(391,1085481871218172070),(392,576523981604708414),(393,4058499894839557218321),(394,941366134459211823),(396,75264524664624667032158396),(397,932357286340444295),(399,35738289143856),(401,1116998268422570048),(406,100616455315591),(409,4722875446807444717585),(410,4888632711090444258377875238084747),(413,127008962691278),(415,1116998272919207993),(416,614091105974070521880817033358),(419,4058644027621966733329),(423,9150512907648506642489),(425,12027736550504451858438),(427,517962341498273814),(428,72543150100214118355427370),(431,16107815023),(432,8590868590),(434,121502142447642),(435,113808044376174),(436,127008962429102),(438,105563720433774),(440,1117025214175510701),(443,132506722214096),(444,4464630027628312977433),(445,338959623495970132576427353348535095091283),(450,105561035989039),(452,126454038650904),(453,1080969475833340048),(455,8523219982912391200828),(458,75264524651106718908276895),(460,1121528813870317781),(462,1121528814205984984),(464,121509457936414),(466,833228057833095216),(468,55313890847087888066633754),(470,100617059221639),(471,113813212414094),(472,75264192533143952200892568),(474,125359158403281),(476,136905573720217),(477,9150666051479267647654),(479,974951),(481,481935193277063238),(483,495439944778039310),(484,495439394686681102),(485,85769491177500),(487,571983612963129092403693584443),(494,8486470661088258408595),(495,545000433682071614),(496,132505983852743),(498,7969475375035735818254),(499,122407908650548009959440401),(503,932357836364963985),(505,128104917229737),(510,136904701575337),(511,4759777935007897280534),(514,126458401448087),(517,974903),(518,4243043903368260198426),(521,576525631073640510),(527,136903963369553),(529,75264524642111064458494120),(530,869281594803085327),(535,8560329705972183736494),(536,9150666010241070784539),(537,1035947225669755014),(538,1085494519091929264),(540,72846304045475188767637681),(541,69823399137573463825432678),(543,531473140380483606),(544,531473140380385302),(545,531472590289027094),(550,4280162589091381600311),(558,1085494518219399344),(562,544971292731129894),(566,136903627759817),(568,8523260553799327277119),(569,284758551158975401028275748890),(570,1121521666105114777),(572,125358889861273),(574,96768768565387),(576,409872651033993247),(577,1117010366003093562),(579,50033282596890),(583,576525630670618671),(585,12215238719),(587,1040456873080971421),(589,125359158263965),(591,72543150100227312495427638),(593,64878769872943),(595,4353827965996116467737),(596,75264118800224598531629260),(597,927828390495633434),(604,227),(608,1080981022718935184),(620,828762948898177171),(627,136903694680245),(628,4353823459647710224415),(631,8892366596801189044431),(634,13282196222757367775272),(641,4722875425365625643025),(644,64878568546366),(645,1080992019110232232),(646,1117020816129196200),(655,70376663924814),(659,1098993220996997297),(662,9187564032779745624237),(663,1098999269116313773),(675,122105640351707897185026094),(683,508932599234945041),(694,101167352037523),(696,355820107844632593),(704,14362787926),(708,414381198463688735),(719,4169428079254035488785),(721,4353724365611158724633),(725,75264635110867839376048262),(726,60148118291459210752548878),(728,4722911482202070376473),(739,1302657),(746,963148483613934191257938182154),(754,963870386419859479),(758,414381199000559647),(764,14351864145614343323654),(765,8486466158039661658246),(766,15089887040847405711394),(767,3318029),(768,14315123789751604543522),(771,14794739135668052885538),(772,14499591248083033849922),(773,127558852468911),(775,1040450275608092807),(776,968374535870169230),(784,14942313105852063088706),(785,15052993570294320398402),(786,3187015),(789,4464643538427194892313),(790,70376126865470),(792,9187559539077065351375),(793,711649014735487006),(794,1035908187906162790),(797,16108011631),(799,1080944184179867760),(801,1121523315305357481),(803,810742502202245148),(806,64685206127272410331078795),(807,396364600662482975),(808,517964540790104090),(829,684627416971264024),(846,118761216106634),(856,65289853522526062416937096),(863,5829873719072537124887),(877,105561036013615),(880,819735405792378934),(882,80273610948666),(883,932356186829086879),(887,963869287847886934),(888,80273610948698),(901,132506990280785),(903,116009685147786),(904,12885426239),(905,16644751479),(907,113261912383542),(908,118210788794518),(909,74960116115567355575648304),(911,136903359135890),(913,16175112400),(918,126458199982199),(949,70376663924795),(955,16711852216),(967,15436791927),(971,8486213872887242481694),(998,127008023109798),(1000,9187518998982964994201),(1002,8486213907526489358366),(1003,4464607518978239905862),(1004,1035941172583776318),(1005,131956831797359),(1007,576496490189807633),(1008,1040455772025577647),(1009,1121528813870244013),(1010,136905372786893),(1012,4243233078744281964594),(1013,126450682552347),(1015,16712081601),(1018,74962256293719262832951494),(1021,8412692695292820635790),(1022,132505044336838),(1024,3947959051882494025745),(1025,508942496181977135),(1026,8855301932278463569979),(1028,576525630871887903),(1029,131956831281259),(1030,136354878374007),(1032,11677474879),(1033,7637848342013284106256),(1034,113812742217870),(1039,3947959048583220944913),(1042,1121528814205984944),(1043,132506990739663),(1045,2028471244114283721364335535292441),(1046,1044962122311065775),(1047,559606930624056423382736355374),(1049,4243142982560129671199),(1050,6752224487990373728342),(1051,576496490458341424),(1052,125907034644600),(1053,1121522214183026840),(1054,1085468127255666827),(1055,864771402066083904),(1056,12214329398),(1059,15302631624),(1065,125358889951436),(1069,1040432131183337622),(1070,1121530462063755417),(1073,932341891634380959),(1075,136353804116026),(1076,1117010365936230430),(1077,824241204979908742),(1078,788217356300238987),(1080,932341340804694166),(1081,136352327721024),(1082,117660630048832),(1085,136905372663992),(1086,116010759012502),(1089,132505983918158),(1091,932341341543014539),(1093,62871780463815627174445190),(1096,3947868970543292342289),(1097,752164363649351735),(1098,131951999442974),(1099,8892371092701952991391),(1100,1040432130981970062),(1101,9150670554527931424966),(1103,113260301770782),(1104,1035913683047817277),(1108,576496490189815839),(1109,74962256293718160435437736),(1110,4058499894839288782862),(1114,16107036775),(1115,1080959577744744497),(1118,1035914786183626779),(1119,16711983288),(1120,16107552879),(1121,4464503913093844484121),(1124,968374537145278527),(1125,1035927975893524519),(1126,950324400346783842),(1128,113262583472192),(1131,508963937799643153),(1132,6161744005855072501830),(1133,1116998267818156087),(1135,136904500256972),(1138,797207507151339576),(1139,13825335386),(1140,136351119769643),(1145,1121528813870252205),(1146,118761685942470),(1147,1121528812863414441),(1150,136355885293748),(1151,4353683833214512390169),(1152,36574359754197344811474969),(1154,1026919682631073959),(1155,5571448169104933314598),(1157,96218677321870),(1159,64986515114354246910296094),(1163,132505916866767),(1166,4464643520833666670617),(1167,1080969473349263407),(1169,136903694032953),(1170,132506453704913),(1173,9187577558973267247304),(1175,50583642456090),(1182,38992100843584694522404889),(1186,1062970470956474549),(1187,1040449725315760270),(1195,391843957598208031),(1196,927828394320977935),(1197,9150666051479267508390),(1200,119310837670039),(1201,576496490391142429),(1202,136905573990569),(1203,6715398548333900587023),(1204,576527280475324478),(1207,270248416054075421),(1208,136903627784342),(1209,1035926881885814886),(1211,1121528813870252208),(1212,4353823445353052389407),(1213,596749967542816792195078012953),(1216,126456723005504),(1217,1080950782457413659),(1218,62871780463815627778539664),(1220,8486430085806295597103),(1221,1085494518957547718),(1222,1121502422705234089),(1225,576525630670757950),(1226,1085494518957400233),(1227,1080981022584717456),(1230,1035908187906162799),(1234,96768768655499),(1240,8412526041763293757582),(1241,136903963369680),(1242,1425454),(1244,38690090857706758429335614),(1245,576496490391207965),(1252,941311152100073542),(1254,833229156942012438),(1255,1121523315976364201),(1257,1040455772629491847),(1258,409860555399315487),(1259,1121530463808970968),(1260,8855486620551492485288),(1261,3948013091778883608607),(1263,9187514494833246453960),(1265,4058644027621698166801),(1269,1040450275608510671),(1272,1026939476256555165),(1273,1121528813870096557),(1275,819754099772031030),(1277,114363102494918),(1278,100067437764751),(1279,1044962122311327951),(1281,508950193568473105),(1283,72846488431799445993537592),(1284,1121523315976626377),(1286,6752183903911110189082),(1287,8486470661086043586694),(1288,8523422704278848528588),(1290,136903694753973),(1291,7600923336362504347663),(1294,9187564033879257505968),(1297,119309226336310),(1300,391843957598109727),(1304,136354878759031),(1306,132506990485703),(1310,127008761258150),(1312,1040450275608019079),(1313,136355549028458),(1315,127008090284233),(1317,72541969292404120854446136),(1318,136355549028442),(1322,100616455241874),(1324,1040432681274704047),(1326,1121523315976560841),(1329,136904768413877),(1333,1117024659587473438),(1334,1121528264047395029),(1335,131948845293658),(1337,118761685901513),(1338,1085463729074946190),(1341,932356186829086859),(1344,1117024664419311718),(1349,1040450275608486035),(1351,1121523315305160857),(1352,132505044336782),(1353,517963990832963606),(1354,4243161012903637934105),(1355,14564319433),(1356,131953610055734),(1357,119311374639250),(1358,517963990832963654),(1359,96218408665226),(1361,8486322025257252274310),(1362,96768768704678),(1364,1085463728604979342),(1366,936862535235526815),(1367,41377170871025306262133928053318156440),(1369,1040428282691272873),(1382,9150670557827942441133),(1386,98416425255046),(1389,16175112399),(1390,136903225057464),(1391,96218408771726),(1393,1040432681274695830),(1394,6161743979463571816470),(1395,788210208669253766),(1397,9003096605237595209901),(1398,72539681742981957782200334),(1400,4243192539750297198647),(1401,1040455773166624934),(1403,69823804979453883109982342),(1404,1040455773166362759),(1405,62126769504303),(1406,1080943079298834479),(1408,69521130766659259036942470),(1409,125908511481958),(1411,1044962121573064870),(1415,9187577545776375971992),(1416,69517477788854081183932474),(1417,8486326528305781686415),(1419,972895729025728659),(1420,963870386017198219),(1422,8855148803289835233310),(1423,1121528813870399654),(1424,126457662529583),(1425,4722659250934311673873),(1428,4243246592293017018410),(1432,14832722058),(1433,8412526042313250930856),(1440,98967590600762),(1442,16644489335),(1443,810742502202261534),(1445,864790096045736000),(1446,1040432681274720431),(1447,864749957629435968),(1454,8523413693231168536710),(1457,121510397894802),(1458,8523364137141049614495),(1459,1117025214175502509),(1461,136353267253359),(1462,517963990765748250),(1465,532377692582626275441148887190),(1466,129757137494162),(1467,62871780211568413543907354),(1469,64986515114354248252702858),(1470,75264155684704447117074579),(1472,576525630670594095),(1475,2951807840956283232270),(1477,65289927304997658451706002),(1478,1040455770549117063),(1479,35667554839643913395298335),(1480,125358554357905),(1483,4722875446807511826479),(1484,1040428282691289257),(1485,12416573609),(1486,4722897966455654572094),(1487,1085492869287575764),(1488,98967590600810),(1491,576949579437753854169768378502),(1493,510079054068609174386283765802),(1494,1121515068431245496),(1497,131957033476281),(1498,1121523315976298665),(1500,1099008064873668765),(1502,1117010365533331514),(1505,69521167655635563243274390),(1507,8486430115490425069607),(1508,8597218685024632193230),(1511,32989308600346),(1512,106115221545133),(1514,101167352152230),(1516,136904768463032),(1532,12952485912),(1533,128106460790951),(1534,15435948079),(1537,130303940485286),(1538,8855085706165807865899),(1539,517946396499173398),(1542,247607957310063223079140941863),(1544,481917598943272974),(1545,75264524642109965081100456),(1546,8892141388229699272872),(1547,12952879128),(1551,96768767647783),(1552,4243161012903638130719),(1553,32989308665882),(1555,544997681681326127),(1556,963853886832238615),(1559,100059182391339),(1562,792729753228730503),(1566,4722659247634904244241),(1567,86871888060443),(1570,510086307623526872058413105183),(1572,16711983320),(1574,1085468127255675049),(1575,13825335343),(1582,932341891634380939),(1583,8523413693231168536719),(1590,132506990280849),(1591,896279553872953431),(1594,517946946456313882),(1596,131955220668463),(1597,517946946456313898),(1598,4722875425365692997649),(1599,9150404794861318774800),(1600,8597218666330316988586),(1601,508942496181977136),(1602,1026941675816779983),(1604,828762946549137542),(1608,132506722099376),(1613,1080949679992332315),(1614,1121528813870317752),(1615,963870381855465495),(1619,136353267245134),(1621,74960116241692341310070841),(1622,1117019162029252638),(1626,1026919682966642856),(1628,126456051982451),(1631,4169446095851568226321),(1632,136347495292971),(1633,136351656632410),(1634,131948911910955),(1636,927828388549615631),(1637,126451824091242),(1640,1085497266461581488),(1642,132504104665261),(1643,98967590600794),(1644,136903694672053),(1645,1117010365802012700),(1646,1117024663345487984),(1650,1035913683047768091),(1652,8892371093253386789040),(1653,16644882551),(1654,69519876230419213707763783),(1656,9150666051479267893455),(1659,1117024656970113136),(1661,1080990362393010288),(1663,126457662595150),(1665,1040450275608486038),(1666,132507057529009),(1668,69823878775441777262977166),(1669,4665464295148688608783003817214086),(1670,8855504605810728960144),(1672,8486452634044761030790),(1673,131956832059503),(1675,702594531178397727),(1676,69823878766430176404488331),(1677,15436726383),(1678,15435972719),(1681,15435948090),(1682,126454307086364),(1683,15435948122),(1685,126454441304094),(1687,113812742193290),(1691,7637740263871517638790),(1696,8523368657784717566090),(1698,896275155826376783),(1700,16711983319),(1701,96768768434215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394622 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c3e181490319 0x100433883f10f0a 0xd8405280110006 0x1cea001c00d1a3a) (w 0x32c000800303c2 0xcdc294825c8003 0x40068d1c8007 0x1f841e685688003)) (q (w 0x3652c81990776 0x23443ab870b078d 0xd140cc83bb001a 0x296425c80630fc2) (w 0xf22006c0150e1a 0xd143b08757169e 0x4600a870d0fc2 0x342d08413105d))) (q (q (w 0x133c38880a504f2 0x3600a84b90ec2 0x178c43a8af30021 0x18c0ff8c03001a) (w 0x5438684b90332 0x6644b080b6801b 0x18b43ac40118fc2 0x44021caf3003b)) (q (w 0x9e42d0882f0a66 0x1d842678711014a 0x5438681990972 0x158c1ea82f48023) (w 0x2954008895b10e6 0x2a7c65a800b009e 0x294095800d0416 0x20b40cc875d0e22)))) (q (q (q (w 0x3600a870d0972 0x29404289930ead 0x21cc44c87610e22 0x4600a870d001a) (w 0x1d64341862b0d89 0x5bc07680dd01d2 0x21cc1128b4b0022 0x1f841a2876712b6)) (q (w 0xdc04e8199040e 0x54386800d0972 0x294076801c8023 0x198200ec0150e22) (w 0x21403987570452 0x20bc299801d107e 0x133c13c80110b42 0xdc3f083450ec2))) (q (q (w 0x3444c80630972 0x1d5a008c0150e1a 0x198429982290086 0x2d2c0ca82230ec6) (w 0x44571885b04d2 0x2264103809d00c6 0x12e43f08345001a 0x6643ae8711014a)) (q (w 0x3600a87610e1a 0x462a48539051e 0x2bcc29f820104c5 0x133c21d84b90d22) (w 0x1a4429d851e803b 0x13bc34985f10b1a 0x11a434b868d0d0a 0x740f040378d1e))))) (q (q (q (q (w 0x33c45798ce913fa 0x1a5c233858b0972 0xdc684804b08d2 0x1a343428461048a) (w 0xbc340401d8002 0x10e1f18346806f 0x68a030c9690001 0x27629e8077806e)) (q (w 0x15241f18d450fe9 0x19dc125867c8197 0x5440a4822f0cea 0x1a4c49285290ad2) (w 0x19fc32984b90196 0x214c33c801502ae 0x1a4429e846908c2 0x1a243408037003a))) (q (q (w 0x1762065c4670d1a 0x1a5a092c2e50afa 0xdc29e846900c2 0x32c0528691003a) (w 0x163404e801c80c3 0x11a434b86930be2 0x7634880610d1e 0x249423480610105)) (q (w 0x763468461003a 0x8ca041c33905b9 0x32e1fa809d86ba 0x4ce03683e50d21) (w 0x211c47a838106ed 0x1a3400e8b9f124a 0xf94090868082df 0x19dc03686890d22)))) (q (q (q (w 0x1a1425984030ca6 0x740b78491122e 0x1a4401b8b9c831b 0x6340a480a50d12) (w 0x5bc24889170d0a 0x5be00e868f077e 0x1a5c05289b90001 0x211c5cf83990d22)) (q (w 0x32c342868d148e 0x4ca0c6c01d02de 0x5440a48677004e 0x194c34480cb0d0a) (w 0x291c42384b30806 0x63400e868d02de 0x19d2099c0370d12 0x51c0a086530a06))) (q (q (w 0x1a0c05281330d26 0x14cc348416f8d02 0x6340528076831b 0x19f203bc1330d26) (w 0x156c276882d1122 0x87c0b78677014a 0x12e434181330d26 0x194c25983db0d22)) (q (w 0x64e00e814f0932 0x1a3c0c981ad0ce9 0x178c2cb85930cfe 0xdc099869300ee) (w 0x1de34080010d06 0xf7a0c9c41b1715 0xdc0998693031a 0x278a01bc6970b22)))))) (q (q (q (q (q (w 0x194c4cb86770152 0x14dc00e81570292 0xf6c09986930d0a 0x17b4344419580ee) (w 0x278c1a2844b080e 0x524329867707c6 0x654259848902ae 0x1a4c00e86850a6e)) (q (w 0x65634080770266 0x12cc0ca8a73108d 0x654318868d003a 0x20d6c68d0266) (w 0x27ac067871f139a 0x6540d68a8b1a06 0x1dc00a867f003a 0x5433f80370d02))) (q (q (w 0x14ec594401d80ee 0x1974036872a806f 0x19cc0368786832b 0x1a2422d87a2835b) (w 0xd142208443081e 0x7fe207836483c3 0x82603581570cd9 0x16842ed817d0001)) (q (w 0x5740e181810312 0x72c3b787a9181a 0x542f08263185e 0x79c3e04189814a) (w 0x52448086d28387 0x5439b85e10bb6 0x24f42c04211814a 0x1cdc12982108447)))) (q (q (q (w 0x305c00080a5002a 0x2943a781c311d2 0xa6c0c441c383e6 0x82413b88ad11fe) (w 0x1a443368c050da6 0x176c0aa81570292 0x1cdc0f985e10bba 0x1d3c3b787a9002a)) (q (w 0x2940e185491486 0x70e12980008313 0x61c12a824d0399 0x176c14182810302) (w 0x17c439e42098bc2 0x84605280150e72 0x10841f38b870c41 0xbcc098813500ae))) (q (q (w 0x185c06281170162 0xa6c0b58607039a 0x29418b85db11fe 0x6040e281cb02ba) (w 0x3542ee88ad030e 0x824000405780d6 0x22b402b827b0163 0x2bf436180d500d6)) (q (w 0x52434086a30cbe 0x33140aa815102ae 0x177461787490e82 0x6240e580a5002a) (w 0x23a415380b080af 0x1d040aa81e70d02 0x72c0f980a50e92 0x1c9202bc0570312))))) (q (q (q (q (w 0x2fe2058c0a5002a 0x2c4052805701aa 0x1b0a02bc1890396 0x6240e580a50292) (w 0x14a42ec405780ae 0x35400e40b1892a 0x45e21882e2818b 0xb8a0c0c02d05c5)) (q (w 0x55c05241878232 0x1b0c06a86808313 0x17842ed827f0506 0x211c1f089fa838b) (w 0x10d45e341cd892a 0x1b2414882b3041e 0x17740ab814912b2 0x15c0e680a5002a))) (q (q (w 0x73644187231106 0x79e05284c90305 0x1d0a104c1830149 0x1a1415388ff0386) (w 0x1cac2e386c902aa 0x1fbc00a85db0f0e 0x12e40144229814a 0x79c00a84ef09f6)) (q (w 0x20f3c917014a 0x1fbc2ed89fb03c2 0x179423f833d014a 0x5241c381e70b02) (w 0x8a40aa83f5122e 0x7cc00a81cd0412 0x33520e6c0a50fde 0x540bb81710296)))) (q (q (q (w 0x1744195414b8fde 0xe0418141e1814a 0xb5a0f3c50d0672 0x54195820982aa) (w 0x2a542c04229814a 0x1d1c34086c310a6 0x8ce22a80a5002a 0x16042f283ff00f5)) (q (w 0x214c03dc0a5002a 0x12cc22a82330477 0x7840aa855d0532 0x2942e381830b9e) (w 0x78629484cb0002 0x15c2f085dd1755 0x782119c1cd077a 0x25120f0c0a51a0a))) (q (q (w 0x158c1958229095e 0x78405287ef0306 0x6240a482328497 0x92c0528569041e) (w 0x5245a341e183c2 0x191c5a080a512de 0xb9417d82f905ee 0x786052805703c2)) (q (w 0x1d3a119c4250149 0x92e0168d1707ca 0x232c12587970d81 0x524258823303fa) (w 0x60c2e8856909f6 0x15c00a85e10bba 0xb940f08239039a 0xcaa0e6c0a505f6))))))) (q (q (q (q (q (q (w 0x2940f08239037a 0x94c0c041bd839a 0x15c2ee829115fa 0x8641484181837a) (w 0x542ee87390cba 0x7360de8057014a 0x90403285b700cd 0x5421784ff1a1a)) (q (w 0x84c0944067814a 0x83c02b80a50292 0x7cc0de84b900ce 0x15c2f085dd03f2) (w 0x19e0528157041e 0x6042c0802912b1 0xda412984b912ae 0xa6052801503e6))) (q (q (w 0xa4366811d05c5 0x67a014c25300ae 0xa6401486750d7e 0xa605282cf059a) (w 0x15c3688b1d0425 0x8641094129837a 0x61c35b86b30caa 0x15c12980290252)) (q (w 0x55c2e3832b037a 0xa6052806702a2 0x1b0c033cafd0625 0x6f402b85dd0cbe) (w 0x2940ab85c70052 0x19c32f40298002 0x544b381cc80cf 0x155a0c0c1f3014a)))) (q (q (q (w 0x55c32e873900ae 0xa40528015037a 0x67e0a486c0830f 0x29400a8029030e) (w 0x55c0c0819e8053 0x2f620c0c0a5002a 0xc945a3812909fe 0xa417b82f90292)) (q (w 0x31ea094c181014a 0x40c082e500ae 0x177403340298052 0x4a401481bd00ae) (w 0x15c08b40298312 0x844000809b04a6 0xa2a02bc1bd0052 0x19e05282f905ee))) (q (q (w 0x5440a4805714d5 0xa60de80a50052 0x176c26284bf0aed 0x12242f6405784a6) (w 0x12b42eb8b0e822f 0x342094c0a5002a 0x93c61140d18232 0x17c4349418185da)) (q (w 0x4640d841878d2e 0xcac5cd82288313 0x2942f0802904c6 0x84413f809a837b) (w 0x30a406a8132839b 0x8ec3924133857a 0x29400a85db0266 0x714360413388aa))))) (q (q (q (q (w 0x60c2ae84b30266 0x40bf81cd0162 0x5ec13985d91806 0xa642e38015037a) (w 0xa413181550656 0x6ea058c0a50bc2 0x26a058c0b1095e 0xa642ed82810386)) (q (w 0x5540c380d50656 0x29ac10880a50bc2 0x402058c5c70162 0x2a0402f8645096e) (w 0x1ed44ad81510bfa 0x71c0d582a702fe 0xb8c603828502ba 0x171c53580d50242))) (q (q (w 0x425c8a4d04a6 0x5540c3809b1486 0x884108828b04be 0x176c058822f044e) (w 0x2942f0802904c6 0x112c40986628163 0x101c1e4809908d2 0x4c00d812f0b02)) (q (w 0x16245b684870032 0x40425b851902c2 0x15c06885fd0c8a 0x168405280150bba) (w 0x31d417781810272 0x46c17181cf02ba 0x4b41428c070356 0x4e12985e10bb6)))) (q (q (q (w 0x6ac009868b056d 0x301c14282ef02ba 0x176c63a82e30302 0x168405283170bc2) (w 0x30a2009c2530236 0x2a4c2c04019818a 0x2d0200dc45508d2 0x54009801b142a)) (q (w 0x8b4110820f131a 0x2c40aa80190002 0x2942f0802904c6 0x28540a886468027) (w 0xa413180b1131a 0x4c00d80a50bc2 0x411080150032 0xa413180b102aa))) (q (q (w 0x1caa009c0a50bc2 0x1c942c08301036a 0x2854293845508d2 0x263400a89f70b0a) (w 0x1fbc000822d0442 0x178401482630162 0x6c50a4057814a 0x15c00c80131742)) (q (w 0x8844c6801502aa 0x42f0802904c6 0x3212009c0b1014a 0x276202bc5cb0b06) (w 0x12542578a111662 0x269402b85d90b7e 0x6c65f87431806 0x1d3c3a587510cbe)))))) (q (q (q (q (q (w 0x6415e81b102fe 0xa643f7898d0bb6 0x9c0008157059e 0x54405880150656) (w 0x178401482630026 0x16fa00dc139014a 0x12bc5088b3113b2 0x6742ec8495095a)) (q (w 0x2c43f7898d03a6 0x17840148263014a 0x5ac10e85588133 0x12cc18684ed07b6) (w 0x115422c81810b7e 0x17642c0807b0a46 0x5b4497884716fa 0x940cd837b003e))) (q (q (w 0x177404c820718ba 0x9c25c80010532 0x1ca436f87250272 0x19fc39c87330e62) (w 0x76c350865d059e 0x263419582c913ee 0x5440ab83010e56 0x5405887ef0026)) (q (w 0xa4131801b014a 0x16ec02b40278bc2 0x1cac399832b004e 0x1fbc00981570602) (w 0x6c05280150162 0x1d1c01681b08027 0x29400a872f00aa 0x2b94275401b8272)))) (q (q (q (w 0x1604285864f068a 0x170422a846908ee 0x176c1648585142a 0x15425c87ef131a) (w 0x1cbc3a3800104a6 0x2c40aa8013002a 0x2942f0802904c6 0x8840a8801a804f)) (q (w 0x554000802719ae 0xa413180b1131a 0x4e00980a50bc2 0x12ac00381930b01) (w 0xa413180151a16 0x71200dc0a50bc2 0x6c271802782fe 0x26342c185b900ae))) (q (q (w 0x8840bc80b102aa 0x425c829902ae 0x1b0c61f80150d82 0x524009815117a2) (w 0x2942f0802904c6 0x17640138c0280ab 0xa6411084fd0742 0x54360800102aa)) (q (w 0x98c0a4801317a2 0x16fc05285e10052 0x6a013c0b100aa 0x9c0128a6d0132) (w 0x5543f7898d00aa 0x8840bc81770162 0x1b0c61f801502ae 0x98c0a881490026))))) (q (q (q (q (w 0x6e05285e10052 0x237c2dd84ad0a5d 0x2940bc8bd10036 0x2c42f0802904c6) (w 0x115423482e08037 0x545a38a150002 0x2c40aa8013131a 0x2942f0802904c6)) (q (w 0x4e05281490036 0x8d42a9855105bd 0x6e2ee85db09ae 0x9605283270025) (w 0x88a013c44d0b01 0x312466b845508d2 0x2ccc00088390d1a 0x17840148263002a))) (q (q (w 0x29400982f705f2 0x2f6202ac5a1004a 0x154166801307e6 0x17840148263004a) (w 0x30d40b14055814a 0x98c0ea8207110e 0x4c17c85e10052 0x30540334057814a)) (q (w 0xbe42f0802904c6 0x19e052801305ee 0x98c03dc3f30305 0x15403385e10052) (w 0x622033c0a5004a 0x19c02f8a6b0032 0x55400982fb0292 0x401280a500aa)))) (q (q (q (w 0x27dc113807a804b 0x5400982f705f2 0x17840148263014a 0x277c13a88cc80ab) (w 0x32142be800115ba 0x1ddc4b28bad0c86 0x176c2c084690252 0x84439982cd02aa)) (q (w 0xbdc17c89f700aa 0x2940098015004a 0x18042ea84da80bf 0x2b413a818102fe) (w 0x1cac02b8001040e 0x71c55987350b3e 0x25bc21b81c1039e 0x1974360811900be))) (q (q (w 0x15439c81570292 0x27dc35081a9044e 0x1b7c39487310e6e 0x542ee85db004a) (w 0xb942f0802904c6 0x4c17b82fb05f2 0x93400d4025814a 0x40bf84b7050a)) (q (w 0x242c10380ad00c6 0x167c3a181d500ae 0x1a8c3a785db0e9a 0x1d04371874905f6) (w 0x55c32f87510352 0x5540a486c30032 0x17840148263044e 0x1fbc17b82f91682)))))))) (q (q (q (q (q (q (q (w 0x4c00a80250e4a 0x2e6200dc437014a 0xbe40128b41044e 0x98c052801305ee) (w 0x6c02ac5e10052 0x15f41588bc88037 0x25942e28c850002 0x160423481290eee)) (q (w 0x176c16681550036 0x2d043a5874f002a 0x1543a682f705f2 0x6e0528013004a) (w 0x1b0c0bf80190505 0x159c0a482a71806 0x1d540aa83f30d02 0x2d04113801b0136))) (q (q (w 0xbe417b80250e4a 0x98c00a85db0026 0x4e05285e10052 0x6e3df853b0f89) (w 0x68a012c01306cd 0x4c4c940298026 0x1b140a281b280ab 0x1254508405781a6)) (q (w 0x19e009876a80bf 0x1a203dc0131011 0x40c3c140698026 0x26e00989888133) (w 0xc8204bc013012d 0x4c2da40a58026 0x31600985ae8163 0xc72068c0130aa9)))) (q (q (q (w 0x4c2ad41018026 0x46e00988368207 0x16c2094c0131151 0x4c4b4412f8026) (w 0x51600989628267 0xcca0aec013172d 0x4c5c041618026 0x60e00987de82c7)) (q (w 0xea20c3c0131879 0x4c1e741898026 0x66e009871a8327 0x26ea0cec0130621) (w 0x4c3ec41a38026 0x6ae0098c7c8353 0x23920d9c0131645 0x4c52541b58026))) (q (q (w 0x4e009848e8377 0x1d420decc7f0cc1 0x164c3ea41c1900a 0x72c12b41c38da2) (w 0x7163a3879f0f3a 0x106a0e6c08d034d 0xc1438841d58982 0x7861c9847283b7)) (q (w 0xa20fcc1db0051 0x32e401441fd8b2e 0x18d42cd80288423 0x8660ed80548427) (w 0x5ba091c12310d9 0x13c431416f8286 0x87604689471a6e 0x1d0c111c53d0e9d))))) (q (q (q (q (w 0x11f4483886c844f 0x165c0ed80a5041e 0xcd4128422982fe 0x133c5818d19043a) (w 0x269210ec00b000a 0x6d60ed8229036a 0xc5c0da829f02dd 0x3ac57c829f0cf6)) (q (w 0x301c37240e381c6 0x33c57c80e3036a 0x672071c31701d6 0x2d14014416f9446) (w 0x300c2af84e2836b 0x17ac29f82628453 0x8ce2058028845b 0x1e7211ac11d0819))) (q (q (w 0x7144da423994de 0x5fc00a81990eb6 0x409987a2838b 0x8ee3a3802f0472) (w 0x8ca0dcc1b907e5 0x9063a3802f0472 0x92e00085930051 0x9363a3802f0472)) (q (w 0x2c5a127c0670e8d 0x26945bd86f1009a 0x83c6414251840e 0x2ecc3a3802f04a2) (w 0x93c2ca805d06c6 0x8ec15d8cd709c6 0x543ad82990256 0x1e7c11c82410e5e)))) (q (q (q (w 0x1e6c00084b909d6 0x2bec4da424f849a 0xa643ad879f049e 0x714120872f002a) (w 0x9343cd82410e5e 0x9040e2872e849f 0x1720e2c24d0f36 0x2f5405b8447033a)) (q (w 0x93c0e284eb052a 0x904397824d0f36 0x1d1c11c802f0476 0x13aa0e2c0010972) (w 0x17422a84b918de 0x142a11dc001038a 0x4320dcc3870372 0x9d2086c40f0b2a))) (q (q (w 0x2f542ba801704a6 0x16542be8585021a 0xa200bc001081e 0x1742ca810d8c76) (w 0x2f5424980010483 0xe1c0dc850b02e6 0x71411d80170b82 0x138c120401780ba)) (q (w 0x425c80171766 0xbc588804a82e7 0x2ecc27181730373 0x425c805d002e) (w 0x5e2348455038a 0x16020b9ca230051 0x21040b9423b833a 0x5ba0b9c469168a)))))) (q (q (q (q (q (w 0x5be0b985811082 0x66a0b9c5390051 0x245c3938739043e 0x12c0a7865d02a2) (w 0x90624c8a23077a 0x9061208b450049 0xa4126c151023d 0x94629a8028849f)) (q (w 0x1cda12ac5410051 0x93410882578a76 0x93a12fc7350282 0x7c120424f8282) (w 0x5bc39989f1029a 0x87c1d2424184be 0x321421587390b86 0x9a639989eb0196))) (q (q (w 0x9ae27684f7093d 0x9ac137c3fd0761 0x544393814d04d2 0x16040a784970cba) (w 0x1ccc1278b450b2a 0x97c0b78141049a 0x902127c717049b 0x93454c824f07ea)) (q (w 0x1cb2126c0010483 0x8ca127c80d08d2 0x2ff4014423383b6 0xe0c1bb85d884bf) (w 0x14ac5dc82ff070e 0x2c2134c17711fa 0xc645cf40b189da 0x12642ec8583124a)))) (q (q (q (w 0x9ae17f852b02f2 0x5c441282251825 0x9a6135826884eb 0x126a13bca351315) (w 0x14ac25c827702f2 0x23441508c0684f7 0x7e606789eb03f2 0x1d3c3a189c9140d)) (q (w 0x9e40fc873f020a 0xa20fcc9eb03b6 0x113c4f581f911ce 0x53434041f983b6) (w 0x17642be812f089a 0x4be29582ff04f6 0x1e7448b80550ef1 0x52c0ed840b025e))) (q (q (w 0x7e2097c27b04d2 0x4bc2c0844b068a 0x9a40a5840b04f2 0x9ac0bb826d0856) (w 0x14ac17f827b0bb2 0x27ac5b58028825f 0x1e8c3aa802703b6 0x15f4136842b025e)) (q (w 0x5dc13c827b0bb2 0xbfc0a5852b0816 0xb42013c26904d6 0x76c0138b6704be) (w 0x9ac20582790296 0x82466a40278002 0x5c40bb82790fde 0x52e358844e825f))))) (q (q (q (q (w 0x412981db0501 0x29040df814a83f3 0x197c0f487428297 0x7e43a787470d86) (w 0xf6c492814b019e 0xdc42b485670196 0x5e4235802118da 0xb540ed840b0a56)) (q (w 0x4bc0b8827902ee 0x211c48b40cb8286 0x5e45fe8c4f04ee 0x102c01484b90a56) (w 0x4bc13c82d103b6 0x28a413f86c2837f 0x50c1fa8b5d02fe 0x15a413c85810972))) (q (q (w 0x14ac1128acd171a 0x32e06580010972 0x23f425684b115d5 0x14ac0bb80cb037e) (w 0x1d8428a8af08197 0x31d417182eb0eb6 0x94c0ed81f70052 0x352c14241e9987e)) (q (w 0x37c0a5816d019e 0x15a42b38b8d124a 0x11ac01081bf06e2 0x54c0a181e90b02) (w 0x9c205852b02f2 0x5dc16a84b903b6 0x32c082825302e2 0x860008279025e)))) (q (q (q (w 0x8ca065c16305a1 0x68c354414b825e 0x15a41fa822711a2 0x52c29e822d044a) (w 0x8419f80270a56 0x1d3a0a5c12f04f2 0x5b635a87610346 0x9e4010833f0296)) (q (w 0x32a010c12f004e 0x8d43a7414b844a 0x9c3ce86b50ec2 0x1762013c001025e) (w 0x86405985b7076a 0x4bc205817903ca 0x15a401382790042 0x102c065852b0ace))) (q (q (w 0x52c0138279025e 0x9c13c812f0816 0x32e6918028804f 0x12e40108275004e) (w 0x76c205852b04f2 0x14a46684021825e 0x346c3d388df004f 0x4be3dc853d0166)) (q (w 0x1f42ec82e50235 0x1cd4531855f0e9a 0x25cc2c2820f053e 0x1d7c09782250456) (w 0x1ee4116863b0fde 0x4bc10785eb014a 0x4be31d87ef0ebe 0x2cc097847b0d1d))))))) (q (q (q (q (q (q (w 0x4be3dc853d0c76 0x108a06cc0d906ad 0x89464e89d704e6 0x14cc014414b8456) (w 0x5de0c6869282e3 0x76a0c6c8270ef9 0x1d2a0dfc73303da 0x33b41e141e5805e)) (q (w 0xfd41ed877d0676 0x1bbc26584c90aca 0x7a60ba817b02f2 0x7a43d785330339) (w 0x1ecc377879903ca 0x1eac0bd817502f2 0x20b4128897283d3 0x1324263817304c6))) (q (q (w 0x5e40bd817503ca 0xfd412a877c82e7 0x131c41689730aca 0x5d40f284cb0992) (w 0x1df20f6c17902f6 0xa42a285431606 0x7b413141f783ca 0x7940b987af03ee)) (q (w 0x1edc2c587b282e7 0x5ce0f481731a92 0x28c42cc8d490f19 0x6343d741e992e6) (w 0x132c26485350a82 0xa6445f8caa831b 0x7b60bc817502f6 0x7de41d847b1891)))) (q (q (q (w 0x7dc39980970f6d 0x1e9a04bc1e502e6 0x1324263818d09c6 0x1ecc13f874a831b) (w 0x5ec5a581ed0e66 0x5cc0c6817f02f2 0x7a204bc09702ea 0x5ce0bc817502f6)) (q (w 0xa207ac0f50759 0x1ebc2998015037e 0x1e320bac09715b6 0x131c0b9859d13fe) (w 0x25c00a87330992 0x1eda0b9c7ab02ea 0x16742c8878d1a92 0x5d604b80150e66))) (q (q (w 0x25c00a81bf00a9 0x1eac0ba81730efa 0x25e05e841c80ab 0x15404183a1173d) (w 0x1b5429a824a8107 0x91404e86d10106 0x8dc31983bd0096 0x15405e8097088a)) (q (w 0xa642d582c08107 0xef402580a4813b 0x56c04e80150d8a 0x10a448b84b307ee) (w 0x5436280830856 0x25c222823701ce 0x150c1254083817a 0x1d403c81690c6a))))) (q (q (q (q (w 0x2f41de804b07b2 0x91204bc445046e 0x40a04ec3d100aa 0x1f22081cb0709da) (w 0x4a414c82af0b56 0x14e400e87fd0ec6 0x12c13180e7002a 0xb9409b415b877a)) (q (w 0x20c07380150612 0x1d8c081875e826f 0x5fc00a87fd026e 0xa42c98263115a) (w 0x29ec022804102b6 0x25c216842b0852 0x12c05e8445046e 0x40318083077a))) (q (q (w 0x1061e883db013a 0x98c02087fd123d 0x541de804b14f6 0x83c0944041812e) (w 0x32241038299008b 0x1c3c0b2883f011e 0x5405e8041013b 0x20c04b8445046e)) (q (w 0x120432f404187b2 0x40e1c680978cce 0x332c2c98c110e99 0xef402580290002) (w 0x101c081821500d6 0x120439f410397fa 0x101c08181298eb6 0x4a2081c38d002a)))) (q (q (q (w 0x20c00a838d080e 0xfd446041298082 0x7cc10a806b115a 0x4a43e6817f012e) (w 0xf5c1c684070206 0x1e6a035c0830082 0x25e1de804b0496 0x12041b683bf0e99)) (q (w 0x226404b8407002a 0x111411b8ae7009e 0x12c0358263017a 0xef40418041071a) (w 0x25c1fa863a812f 0x98c573804f1132 0xef402583d700d6 0x2f422282370082))) (q (q (w 0x1ac024809c80d7 0x8dc0418015017a 0x92a020c041088a 0xef4025807917fa) (w 0x200c05040498c6a 0xf5c57383f904c6 0x20fc14c83bd0096 0x2f42228237002a)) (q (w 0x8dc05e81690092 0x2052024c041088a 0x124020c04100ea 0x1ae17581ee8093) (w 0x8dc02480411911 0x92020c0bd088a 0x10420e402597fa 0xbac0fa4041817a)))))) (q (q (q (q (q (w 0x8b43b0874f0d6a 0x442c780288093 0x4600a87630ece 0xe3c175814d19b5) (w 0x3374433805d0886 0xee402e80110886 0x101c1de804b122e 0x10642158b631536)) (q (w 0x1d645b831e8023 0x106419c801106d5 0xac07c8345019e 0x460208449017a) (w 0x3f4011802b0635 0x2f420c833d0022 0x349c284875a8057 0x832020c0cb0902))) (q (q (w 0x2674109407982be 0x1ee2cd807a8107 0x8c6a080830511 0x4405e83bd0096) (w 0x1124697802b088a 0x1a741e940838056 0x251c4608210812f 0xfd41f58001073e)) (q (w 0x25e1de804b012e 0x1b844ce807b0c69 0x25c0118d410c66 0x111400880bd0106) (w 0x1d8a011c02b0892 0x34c401407b830e 0x1ea041c6d50d8a 0xa429c866f020e)))) (q (q (q (w 0xfdc1fa8b450106 0x6841de804b04c6 0x1407b81550892 0xac05e80110046) (w 0x1ec084871e80f7 0x44011800501ee 0x10402b407b817a 0x42442e8b4519e2)) (q (w 0xfd421581550972 0xf5c1c683f7048a 0x3dc03d808514f6 0xac2248023000a) (w 0x101c1de804b0022 0x2a8a002c055017a 0x1b9c02784b9043a 0x2f4078844915ce))) (q (q (w 0x2f420e8005011a 0x24ac0cd80cc8023 0xef402580fb15ee 0x8e25c88c1017a) (w 0x230401180f10475 0xfd41f883db0286 0x109c0a483150856 0x441318005048a)) (q (w 0x15400083bd0096 0x2f40a180fa8023 0x112409e83d68047 0x1400880e50046) (w 0x8e13e82468023 0x2f400880f30839 0x1544f84005800a 0xae02a83428023))))) (q (q (q (q (w 0x214a020c055108d 0x154492405780aa 0x20e02a87fa80f7 0x11e204bc05511bd) (w 0x154007409d80aa 0x2602a8008801f 0x69a05ec05508e9 0x1545c840cb80aa)) (q (w 0x39602a89b0819b 0x32d2078c0550951 0x15448240f780aa 0x3ee02a863081f3) (w 0xae207ec0550215 0x154211410380aa 0x42e02a8c848213 0x79a094c0550681))) (q (q (w 0x15424b413780aa 0x17e02a805e82b7 0x52a0afc0550399 0x14681405580aa) (w 0x12043b6400593d6 0x52e3a08331065e 0x120b2ca3504b9 0x504353417388d2)) (q (w 0x17c2594175823a 0x1d040ba876c82f3 0xcbc243814b0d8e 0x20a0a5c76d0662) (w 0x20e1ae800508c2 0x10ea0bac0cd0965 0x5ee267800508c6 0xa32029c14900a5)))) (q (q (q (w 0x11c408f4187977a 0x20440ed802f0e4a 0x23620c6c0530e22 0x1d1a0cdc5eb0bce) (w 0x283a0d0c1b9005e 0x43c1d68bc304b6 0x12c1de80f31192 0x76c0178725023e)) (q (w 0x43e02987111022 0x14c08f802f0905 0x1b940e98204834f 0x1c9408f80e9027a) (w 0x1c4440881db005e 0x9243f4413d80a6 0x47c196813d052e 0x14c0ed802f0e4a))) (q (q (w 0x11541a680650336 0x2d043a782710096 0x11540d3874719b2 0x1c94087805d0342) (w 0xbc3a6805303b6 0x8f2025c18d0002 0x1c9402580658586 0x14c388881103b6)) (q (w 0x61c02e410f805e 0xa5406780e101e6 0x1c940258191023e 0x14c388881103b6) (w 0x2e6c02540e1805e 0x12e02987111022 0x6343a6810f01c1 0xa4017c02f0096))))))))) (q (q (q (q (q (q (q (q (w 0x14e01782108097 0x2c2070c02f0501 0xd7414940b188aa 0x142378cf0821f) (w 0x4f642d8262823f 0x12a0c3c02f0339 0x31e409e418d8c76 0x1d209ec02f1a26)) (q (w 0xd7c025407590e2 0x5403a87628323 0x64c0494075805e 0x1d440e080751a26) (w 0x540748763027e 0x5040a3800b000e 0x4fe14f81a280eb 0x66e09f81490ec5))) (q (q (w 0x1a4c03a87510e72 0x1d60a086b70286 0x230442d808d0bf5 0x1ce409e8487071a) (w 0x2e405f87510336 0x50435b8075022a 0x1e7c0038793081e 0x1d600081430d26)) (q (w 0x230205cc0cb0c75 0x1d407580b9011a 0x33ec025407586be 0x47450681a28173) (w 0x543b186b70382 0x3ae6628570817f 0x1e7c0a080e9017d 0xa42058738817f)))) (q (q (q (w 0x1d4401780bf00ea 0x2fe01781ba80eb 0x30c12d8b9b16e5 0x1d8c14c80bf10b6) (w 0x3a600580a1002a 0x7242fc841f0061 0x31e406386010f92 0xaac15782e90f06)) (q (w 0x2fc0d9808304ca 0x2b8c13188b7011e 0x1bf4056800701d2 0x1d4400a87630f5a) (w 0x19bc34980750daa 0xbc0a5800b0142 0x33ec31d8066815b 0x1d4424c8001015a))) (q (q (w 0x10fc22b882a815b 0x35c2f68481074e 0x1e7c3d68595081e 0x52c34987510daa) (w 0x1e4c0a780ac817f 0x40968075017e 0x94c07040ad829a 0xa7c05fc5970ea2)) (q (w 0x6434981510ec6 0x40568739029a 0x151a056c0750daa 0x31e1e0851309a6) (w 0x7cc0638af10ea1 0x1e0c1fb83d9011e 0xdcc1e084b30c42 0x12341c68455068a))))) (q (q (q (q (w 0x2a4c22184890916 0x1c207865116da 0x1adc3cf87ad0016 0x2b464d85970052) (w 0x52c01780750daa 0x3a607d8d12818f 0x26cc074816906bd 0x3a6005800708d2)) (q (w 0xbbc28b803d03a1 0x60463a82a505c6 0x1eb43a880bf04a6 0x326c2cb80290d6e) (w 0x122407487c9005e 0xa43cf892f090e 0x1b540568c9b0b2e 0x7cc063879300ea))) (q (q (w 0x554349411d805e 0x168405f82a7020e 0xd6c020412d84f2 0x11a4074844b00fa) (w 0x474203812d0f92 0x31c3c985970052 0x165c01488c1005e 0xd7c01440c7805e)) (q (w 0x432074c02f0b2e 0x5a4086c02f0b2e 0x2c00c846b01d2 0x1b5406380db0f26) (w 0x18ea063c00700ea 0x12c0d982630326 0x543b187510382 0x2b406387390b2a)))) (q (q (q (w 0x1a4c0a9866f019e 0xbc03a86d501ae 0x86c01e81dc81af 0x27540c081451016) (w 0x6943f0845f0382 0x3fc06e81f30ea2 0xf643378159011e 0x18243c183f70c5e)) (q (w 0xd141b983c10966 0x2a4c221838d08aa 0x123406b802916da 0x103c32884890916) (w 0x1eb400580070b2a 0x1b5464d86b70f3e 0x31c39c80150ec6 0x52c0178075015a))) (q (q (w 0xd7c087863a800f 0x11a467b84b90096 0x1e7a014c0070f26 0x1b540568c9b06ca) (w 0x284227840700ea 0x1ce400387930016 0x16c0ba803d818e 0x1e4c06387390052)) (q (w 0x1d40ac4029800e 0x31c39c8015015a 0xf6c4f1408f8052 0x30c2598783027a) (w 0x113c01e83450216 0x23c235871901be 0x1e4c05080290cde 0x2c0638739000e)))))) (q (q (q (q (q (w 0x1e00080750daa 0x292014c02f03f5 0xbc18f403d805e 0x2860178100811f) (w 0x188a052c02f140d 0xbc09940ad8296 0x35e017897a8187 0xa1a06ec02f1185)) (q (w 0xbc1c740df805e 0x3fe017850881d3 0x4a080c02f0351 0xbc04d4013805e) (w 0x43e01781708137 0x6d208ec02f03f9 0x21431f402f805e 0xb609c802c825b))) (q (q (w 0x58a07ec7ef01f9 0xfd407d41338b2e 0x8e00a802281f7 0x12a09ec18700b9) (w 0x33ac025414b8f1e 0x5a65fe805282c7 0xa20b8c5930095 0x282014c15d09a2)) (q (w 0x83c01e41758532 0x165c45a804a8303 0xa7c06a80be830f 0x33c065805c8327) (w 0x1d4412980bf12ae 0x32e0c387ba817f 0x32c08f835f01fd 0x64c34984b90b2e)))) (q (q (q (w 0x1d44129895700ba 0x1de429b879e8197 0xfe01f8ae281ff 0x61e3ab834f0079) (w 0xb8a0c9c2531239 0x1e1c3ab8465183e 0x12a0cdc72b04a6 0x102c025419d994e)) (q (w 0x69654f89b48343 0x82c10681b701ed 0x6a629b80c2834f 0x26d20d9c07f1369) (w 0x4cc34841b58462 0x8944da41338d02 0x12041e084e8836f 0x6e63d18787081e))) (q (q (w 0x1cba0ddc7130095 0x1d6a0dfc6c10316 0x6fa0e4c6c50316 0x12a0dfc1c9002a) (w 0x29d44da41c9913e 0x4ae09588aa839b 0x6e62f181b90ea9 0x3a2004c00916b9)) (q (w 0xf2c35b40e985d6 0x76e0d38ae283a3 0x43e39b810f0e71 0x76e0cc803f03b5) (w 0x6b20eec2af0345 0x1f820d6c0631552 0x79625c87c50b5a 0x1f1447481e113b5))))) (q (q (q (q (w 0x7864da87550242 0x7920f3c0c30ea9 0x162c1de8199035a 0x19c2c581e1168a) (w 0x11455241ad83ce 0x6b60d6800083c3 0x2062c1250189 0x4960d687a30186)) (q (w 0x282048c09114a9 0x13645ba40c5818a 0x6b60cc8b4d17aa 0x1040d682990189) (w 0x20b451e822909da 0x6642f184b916d6 0x26d41de800d018b 0x4920f2c1250a8a))) (q (q (w 0x53434841e98446 0x1c5c46d819302da 0x14f42f183bd16d6 0x40f281e9024a) (w 0x6ea0b6c19d024b 0x26120cec19915e6 0x2bcc1ae8ce90146 0x19a0ddc3f50106)) (q (w 0x6740f381bb0e26 0xbc09c84b902da 0x31462789b482db 0x3160b681250eae) (w 0x4a454f8563008d 0x1a5a094c1991132 0xa6408884a7014a 0x8a41a2805d035a)))) (q (q (q (w 0x6643f0800d15e6 0x115402f84b903e6 0x12202fc3f502f2 0x4840c58691029a) (w 0x6ec3a787c500ba 0x12e402f89b5045a 0x5b42f18139018a 0x66c10781868093)) (q (w 0x1d0c05d8c4f136a 0x117202fc1250272 0x288a05dc4b90872 0xfd40bc84551842) (w 0x12402f80bb00ba 0xc3a024c00102da 0xecc0524045808a 0x17e1fa87fd13f6))) (q (q (w 0x11205dc22d0185 0x214378856d0532 0x20b41148129079a 0x6640cb84b90fc2) (w 0x11405d879c808b 0x1243bc87a30eb6 0x27fa022c001024a 0x172058c0050162)) (q (w 0x1de425c80b112ae 0x1e8c1508cc3024a 0x11439782530eb6 0x11600080490e8e) (w 0x1d42024c0130ec1 0x2ee3a187550352 0x19a062c4b90255 0x4465a287c90a6e))))))) (q (q (q (q (q (q (w 0x6ba092c0450175 0xba417388d706ea 0xf8c4f181ab007a 0x14dc3828673043e) (w 0x53c07486ba8253 0x3a626787c90252 0x3a4094c58b0321 0x3a4094878681d3)) (q (w 0x32a074c045024a 0x3a4065c739020e 0x2ec08881a9008a 0x1a12083c04501d2) (w 0x31d40c9818f029a 0x48408387870e56 0x1140748b450176 0x3fc06187a28177))) (q (q (w 0x79a05dc0450176 0x172074c045024e 0x31446040ff800a 0x33c2083ccf700ce) (w 0x12c088c7130972 0x26d2092c0450176 0x49429c80c5818a 0x3a602280e9020e)) (q (w 0x32e07480450195 0xf2083c25302f9 0xba41738107053a 0x41e267821f011e) (w 0x1c143da8b4500d2 0x382034c73d0eaa 0x54c19f80198032 0x1cf412980690ce6)))) (q (q (q (w 0x172034cb450eaa 0xf5c0418345171e 0xbc432f83f700fe 0x1c940828c27136a) (w 0x3a40658069168a 0x51435040e18176 0x904092c21f020b 0x1a603482a1037a)) (q (w 0x5bc23582530031 0x49432e4019800a 0x25e2094c241024b 0x6402e812904a6) (w 0x2dda00ccb4500d2 0x1fc041805d081e 0xfdc0258539136a 0x32c07081210032))) (q (q (w 0x660748b450176 0x301a034c2f10f3d 0x199c03f8083193e 0xa8461389b500d2) (w 0x1d1c3d1879f0e5e 0x11405d80e90032 0x255c2d4844c8033 0x1fe02e80699842)) (q (w 0x1cfc03385330ec1 0x6443980838ec6 0x26d200cc001008a 0x37c57d404583b6) (w 0x22e045812c8177 0x2460cc809103b5 0x21f2065c7e11369 0x13c54f40df8892))))) (q (q (q (q (w 0x15b464440e19132 0x512094c19901d3 0x14cc3e4412b841e 0x6c025412d8f8a) (w 0x58a0b6c01919d6 0x95c39a41638032 0x61e675818c82fb 0x245c22a83f501ad)) (q (w 0x2741c4807d1a36 0x1f41fa89170006 0x6467581631a36 0x1494068407d82da) (w 0x18ec0b140d18486 0x58a03ec01900fa 0x1f600c807d1302 0xaa0b1c1971369))) (q (q (w 0x69c5ea402b8b06 0x33640cc84b918be 0x113c02681e082db 0x13ac06f829900e6) (w 0x66425c8bd5034e 0x65e0b8874c809b 0x13aa01cc2bb0071 0x14ac4fb40df81be)) (q (w 0x1541d882cb104a 0x13dc0b783fd193a 0xbe00a802e80ab 0x26cc62289970151) (w 0x55c3f78041083e 0x12c2ca805d148e 0xbc00a811d02de 0x1409e402f8002)))) (q (q (q (w 0xbc00a811d02de 0x64c00e402f8002 0x2304017401d82aa 0x245c0ff805c8153) (w 0x288c39781e3000a 0x5540994193802a 0x1d3c3e28253123a 0x64c11689b50bc6)) (q (w 0x4ce000802f0152 0x1740df81550cfd 0xc5c511873d000a 0x94c03f4005802a) (w 0x12e4093812d19e2 0x4e401780050472 0x6c40a8802c80ff 0x117402e412d81b6))) (q (q (w 0x4e40178005025a 0x16099807f045e 0x1a040c58ce900b9 0x1d543a383f502aa) (w 0x4cc03f822f000a 0x1a40dc40058002 0x5438b406984a6 0x239a03fc005005e)) (q (w 0x1fc002802f00d2 0x178c00e8b6a80d3 0x1403f806900ba 0x140178227005e) (w 0x1ddc08540058002 0x139c07c84ea803b 0x115414c8221068a 0x30844ab81b109d2)))))) (q (q (q (q (q (w 0x2ed409080db081e 0x8e425c8a9904a6 0x2a401785e3002a 0x49c002817300ba) (w 0x1fbc017835f005e 0x1cd2002c001000a 0x3202017c17d02e2 0xc3c64881850406)) (q (w 0xfd40028015045e 0x1fe0ec804a80d3 0x2a6002863b002a 0x654033824f07c9) (w 0x1c9439b872f0e56 0x12c3f7880c81b7 0x1403489b517fa 0x36a034c0a9002a))) (q (q (w 0x55c0348d1b0342 0x1400a8151005a 0x5bc2ca80fe800b 0x2a64e9863e80d3) (w 0x26d206dcd2b0095 0x7cc0494087810e 0x3fe10589b48127 0x26d2085c22b1369)) (q (w 0x7cc11f4121845e 0x4ce0cc89b4825b 0x26d209cc1f30fb5 0x8044da40818102) (w 0x21604289b482a3 0x26d2046c08d1369 0x74c4da407380e6 0x5f60f9888a82af)))) (q (q (q (w 0x26d20c2c1f31181 0xfbc4da418b8c9a 0x6560f98b128327 0x26d20cccb671369) (w 0x26944da419b9736 0x6a643889b4833b 0x26d20d6caad1369 0x2e9c4da41af9132)) (q (w 0x6e644b89b48363 0x26d20ddc82d1369 0x243c4da41bd96ca 0x74e0f98d10837f) (w 0x26d20eccc4d1369 0xc3c4da41db907a 0x78e5da89b483c3 0xf72089c1131369))) (q (q (w 0x3944da41e583e6 0x79e42d89b481cb 0x26d20f4c3951369 0x38c4da415f82be) (w 0x7b611489b481c7 0x26d2091c1231369 0x2a944da41f395be 0x8e01189b483eb)) (q (w 0x26d20d3c1a71369 0x182c4da403f807e 0x13602689b483ef 0x26d2048c0911369) (w 0x1944da408b8116 0x5b60b689b480cb 0x26d203cc0791369 0xc2c4da40e181c2))))) (q (q (q (q (w 0x4a609489b483f3 0x26d2054c0a91369 0x1544da40f581ea 0x13f401585c280ab) (w 0x260f880088057 0x2252014c06f0051 0x7c60a481a1000a 0x3741d980570d95)) (q (w 0xe8433b87fd122e 0x13e40aa817f17f6 0x4842b4856b03c2 0x1b4c44f853f07ea) (w 0x68400280151a56 0x52400286d903e2 0x140cf81f10fde 0x148c0b24005802a))) (q (q (w 0x15e58c8122802b 0xae05e802b0b89 0x42206ec0410965 0x2f464e8a8f0596) (w 0x1a4409f86b48243 0x165c00280828247 0x5261c681928107 0x1a4409f814103a1)) (q (w 0x4fc02b81d082ab 0x14cc06386930152 0x33c444a814302aa 0x12e413c80050032) (w 0x49c1af8083021a 0x168c0bb4019823a 0x47c0bd808d112a 0x12e41af8a5d0b2e)))) (q (q (q (w 0x12040a4866c80af 0x165c11c840f020e 0x160444a85a106be 0x49c129801900ae) (w 0x1ea413c810d0106 0x2a608e85330df2 0x2a414f802b0d21 0x160429988330532)) (q (w 0x49c129801900ae 0x225413c810d0106 0x115400e402b823a 0x8e405f8c210532) (w 0xac06380410116 0x12e41af8a5d112a 0x94c00c80570b02 0x434041811d024e))) (q (q (w 0x8d40e8401984f2 0x49c00c8141038a 0x12a00cc083023a 0x165c00c801d830a) (w 0x7cc0d440198002 0xd141bc402b811a 0x2c41fa81ad0b02 0x1a0c0d0898111a2)) (q (w 0x9e425c8143067e 0x1b143b380190816 0xe14000800500fa 0x15e20580050ec2) (w 0x35a041c0e302bd 0x50c0418681177a 0x684691822707ea 0x1403e87550d86)))))))) (q (q (q (q (q (q (w 0x12e400c80570816 0x8444981f48117 0x15c150808b0032 0x2a602b82a10302) (w 0x14a404e80d70ced 0xfd40bc8455014a 0x102c08e889f1a56 0x9e4069801900ae)) (q (w 0x276002807d0db2 0xa840a081a31a49 0x115406c401b8036 0x5e434b8581068a) (w 0xfd40a18083035a 0x68400d80a916d6 0x12e402b801904f2 0x6e000809d0116))) (q (q (w 0x1403e80130da5 0x48a041c01b0816 0x14fc3a781430282 0x20c00d80570342) (w 0x4e00987c48037 0x3542c0846f0d21 0x94c13c8c0712ae 0x42a080b31a46)) (q (w 0x6400d812f0a76 0x5fc067802a80af 0x15c053827f180e 0x346c6918bfd0042) (w 0xae00c801b0002 0x2e8461081e9014d 0xfb408585650f3a 0x2f42c08529004e)))) (q (q (q (w 0xac14f869108de 0x14ec05984550002 0x2ff40978d1b0a82 0x8413c80051302) (w 0x9e0d0801b0032 0x1f9404b812104dd 0x9e4002802709ee 0x6600d80190042)) (q (w 0x8a00dc1b70a59 0x3fc0ab80470156 0x4cc010c1af034a 0x11b407d80dc8047) (w 0x1e3c033402788d2 0x61c31d8197004e 0x11e5808d2e8057 0x43a015c02b0001))) (q (q (w 0x400c802b00d2 0x19e01580c500af 0xb142de801102b1 0x6cc04283cd0252) (w 0x12e401180cb0376 0x7c02b8163000a 0x82008c02b00ce 0x15c0998011011a)) (q (w 0x6401740118056 0x1a82010c001003f 0x5bc05940238346 0x5bc1fa81788057) (w 0x401080190022 0xe3400a851a8043 0x561fa8a9107ae 0xdc16d85a70385))))) (q (q (q (q (w 0x83c291811b007a 0xd1464885650fae 0x75c0ec889b026e 0xfd436286d90332) (w 0x12dc00a80850d86 0x843698d2b0da2 0x56002807d0022 0x7340d88a6301f1)) (q (w 0x11c219804f00f2 0xbe00881630bf6 0x3941cd803910d5 0xebc00d83d5080a) (w 0xbc07e846307da 0x3a2017c1630022 0x14a42b281510b7a 0x3c40178a1d04c2))) (q (q (w 0x2d454b83f5004e 0x440b183bd000a 0x56010801500ca 0x10142b285cf122d) (w 0xe7c0ed82d3026e 0xfd454881ad0006 0x5404680210022 0x19401780b28007)) (q (w 0xef400a808d0006 0x36a001c0210022 0x56002807d195a 0x292001c0030001) (w 0x4cc006801103da 0xf34002807d0db2 0xa6400180210196 0x12e40b181a50252)))) (q (q (q (w 0xbe00180210266 0xde0ce85630315 0xdc0d2808d005d 0x12e40dd8af3147a) (w 0x8400181330022 0xbc25c8b1e805f 0x8400181330022 0x60c0a786568007)) (q (w 0x1f4362814d0582 0x54c32b4011800a 0x7740478677042a 0xc008869905d6) (w 0x1f436286c30db2 0x940014011800a 0xa012cceb0043 0x14024402f803a))) (q (q (w 0xabc02f40378006 0x1e72023c35d00c2 0xd14025853f153a 0x17423f833d13f6) (w 0x5e422a8a97008e 0xbc1fa80370286 0x401280110006 0x2009c0030026)) (q (w 0x11e00980378b16 0x504674812b0d75 0x1d9c08883f50e26 0x1400980470eaa) (w 0x2f3a008c011004a 0x1a841758119185e 0x1c9c39286c1049a 0x4e0018019000a)))))) (q (q (q (q (w 0x4c00281df0ebd 0x128a012c0030272 0xc3a8874d0b26 0xb9c17480ba808f) (w 0x72c37a87a50236 0x33ec6658593042e 0xc0c28019005e 0x4f2012c025008e)) (q (w 0x614008802502e6 0x1762012c0010006 0x14ac47989f30276 0x12e458f89cf01f2) (w 0x2d45318a970206 0x5f2017c4f7077a 0x25c21983af0146 0xef405a8027143a))) (q (q (w 0x4c012808907ea 0xbc00280030022 0x940088013000a 0x3cc0e9844e8027) (w 0xa012c78f08d2 0x94010402782d2 0x4400180270112 0x72010c0010026)) (q (w 0x5cc02e80030b2a 0x1a8200ec0110042 0x2012c24d00d6 0x51c096401d803a) (w 0x1425c802b139e 0x1f8c00980030032 0x841fa8977077a 0xe000801d0022)))) (q (q (w 0x37c2278ad5037d 0x283a008c13301ea 0x3d40798a550266 0x248c0ae40138006) (w 0x63c08d401d95f6 0x8600180050e86 0x59a013c1150311 0x1140f380870102)) (w 0x57 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,114),(1,207),(2,193),(3,16107331696),(4,69823362217048873356296358),(6,127005874454574),(7,98967590600851),(8,571996610428615727928752586782),(9,968374535870103598),(10,16644882590),(11,136905305563302),(12,55),(13,9187564032779745599534),(14,75263601773401251372204079),(15,15436529779),(16,85767141990448),(17,6715317440110234370102),(18,6715123785326257422383),(19,6752206471387672969275),(20,2413886550532687705404740697710609),(21,8523220008206863581230),(22,10469236763),(24,2951834862554047455239),(27,991351),(28,1121514516997644435),(30,4362534960),(31,1040432131384459310),(32,1810632),(33,4169459600053045157905),(37,966766),(38,4685771473527022275555519187238943),(41,126456051949678),(42,616566985868011711553083981870),(45,972895731307700371),(46,1753174),(50,136901479964718),(57,79724190720046),(58,131952066846832),(59,118210386133016),(61,16174973137),(62,16644571167),(63,15436529774),(64,87420772114478),(67,87420772081710),(72,69823066965548806469451822),(73,7600707155339020124207),(75,16711885004),(76,8855364976076176875535),(77,126457662586927),(80,4362567736),(86,1837523629186318408),(91,1121515066753458342),(92,1080990362124550254),(97,8121114734),(98,1117024664486862894),(102,14228791441),(104,4169459615448221630541),(109,126454441361438),(112,8523310093394624233518),(117,8854941601973922029585),(122,118209782013998),(123,98967926169768),(127,96768164479022),(128,15436726390),(130,6715317440110234353712),(132,9187564043223227007144),(137,75264155630656302175559726),(139,995345550931353631),(146,55011880825197097940115510),(153,127005875298350),(162,35738087718941),(165,15436791918),(173,127008425828509),(176,508963937799503889),(181,14905419600110310195234),(182,75264155639667901020430382),(183,119309226369078),(184,7718420583),(186,12415672380),(192,11878801464),(195,16644964582),(196,6752183906659956383770),(198,16108011638),(200,16107815030),(202,8486326515111373692975),(205,12416524334),(206,96768164454446),(209,35738087784477),(211,833264898251276334),(213,508942496047783953),(218,132503030603822),(220,8892371092701952860206),(222,8523364137141049483310),(224,1080969474155085885),(228,113260301828126),(234,1080979922871271568),(241,1121523315976249390),(242,8486470661088258187311),(247,62126769537071),(249,91269868142638),(251,127558852468782),(252,62266173711751757956251694),(294,12215099446),(300,282280554095039643588122443794),(307,9887873682463994781706),(342,8486475167988299972808),(351,131948911779867),(352,9150296712868308394014),(387,3947959048583220944910),(401,1116998268422570048),(415,1116998272919207993),(425,12027736550504451858438),(428,72543150100214118355427370),(453,1080969475833340048),(462,1121528814205984984),(479,974951),(498,7969475375035735818254),(527,136903963369553),(604,227),(634,13282196222757367775272),(645,1080992019110232232),(696,355820107844632593),(766,15089887040847405711394),(767,3318029),(775,1040450275608092807),(776,968374535870169230),(786,3187015),(794,1035908187906162790),(799,1080944184179867760),(877,105561036013615),(905,16644751479),(907,113261912383542),(955,16711852216),(967,15436791927),(1000,9187518998982964994201),(1010,136905372786893),(1013,126450682552347),(1024,3947959051882494025745),(1039,3947959048583220944913),(1050,6752224487990373728342),(1076,1117010365936230430),(1081,136352327721024),(1085,136905372663992),(1086,116010759012502),(1104,1035913683047817277),(1118,1035914786183626779),(1146,118761685942470),(1147,1121528812863414441),(1167,1080969473349263407),(1196,927828394320977935),(1207,270248416054075421),(1208,136903627784342),(1209,1035926881885814886),(1217,1080950782457413659),(1226,1085494518957400233),(1241,136903963369680),(1265,4058644027621698166801),(1281,508950193568473105),(1284,1121523315976626377),(1287,8486470661086043586694),(1291,7600923336362504347663),(1329,136904768413877),(1334,1121528264047395029),(1367,41377170871025306262133928053318156440),(1398,72539681742981957782200334),(1424,126457662529583),(1442,16644489335),(1508,8597218685024632193230),(1511,32989308600346),(1514,101167352152230),(1553,32989308665882),(1567,86871888060443),(1575,13825335343),(1590,132506990280849),(1614,1121528813870317752),(1622,1117019162029252638),(1632,136347495292971),(1634,131948911910955),(1636,927828388549615631),(1644,136903694672053),(1650,1035913683047768091),(1653,16644882551),(1661,1080990362393010288),(1663,126457662595150),(1673,131956832059503),(1677,15436726383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394622 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x67407f80870c7d 0x344c0b8402f80ea 0x32409840458006 0x3441b780ad00b2) (w 0x17fc276850b0ade 0x5ac2fe85c51846 0x71c14c82a90556 0x22843598bcf0142)) (q (w 0x11a404a814f117a 0x1bd43a680050ebe 0xc689804b0f4a 0xdf408b89b2808f) (w 0x11442038415055a 0x11a40018971141e 0x19aa024c79b0e9a 0x1ee41c980471406))) (q (q (w 0x39c31a80770076 0x1dfc3cd804901da 0x1407a80450da2 0xc689805300ca) (w 0xc689814b030e 0xee0018d130172 0x50467288a10311 0x1d34025878f01e6)) (q (w 0x1402287350ebe 0xec0018d130032 0x1f4656403b8002 0xefc3af4045800a) (w 0xab2023c18d000a 0x171447a8bc90702 0x11a401e829914da 0xc67d878f042e)))) (q (q (q (w 0x11402380010076 0xa201ec147031a 0x1d0c3a6865f07c6 0xc1c3dc40298006) (w 0x1448f802900de 0xf43358d130076 0xc0c683bf0efe 0xa60c683bf0f76)) (q (w 0xc0c8403b818a 0x4403981a6807b 0x2dc0b68bd5009a 0x4cc00180170972) (w 0x197a008c029001a 0x10e00187430086 0x1f401e80370db1 0xec5a24037800a))) (q (q (w 0x94392403b807a 0x9600c80050e4e 0x11601e800510e5 0x1d3c1c981470085) (w 0x178c00187430e8e 0x11e0a380368087 0x1952024c1450d69 0x1240f782eb103e)) (q (w 0x11c0a082170042 0xec01e80450086 0x2645764043806e 0x10c3b18147123e) (w 0xc002803b006e 0x2aba01bc03d0bc6 0x26cc06687770b06 0x78c50481530082))))) (q (q (q (q (w 0x5bc2ca805d0972 0xa401b803d000a 0x99c09a403b8032 0x17fc12c80af0262) (w 0xaac154816b1846 0x25bc05081c7039e 0x1cc436f81530cfe 0x464002872705d6)) (q (w 0x1974392824d0d42 0x197401d87370032 0x1b0435082eb0356 0x143938725049a) (w 0xdc008803b8032 0x2440c081f88023 0x3400180110083 0x11a405b8bd50532))) (q (q (w 0xdc01e859500ba 0x4014803b0266 0x1d841f2875a801b 0x1d5c50b86a50232) (w 0xc002873f0d8a 0x53c2ca805d08d2 0x1d3c01683e48023 0xc3618cc90e8e)) (q (w 0x1ab403883e4805b 0x7bc17586990d6a 0x85c010802d187e 0x11a4006814f0022) (w 0xdc01e859500ba 0x18941a989e28023 0xd401984f50c6e 0xf8c04f803102c2)))) (q (q (q (w 0x1436287570cc2 0x107c00e40218006 0x2564010815902b6 0x1f4403b8011123e) (w 0x142ca805d08d2 0x178c01484cf0006 0x9401b85a1007a 0x69a006c001001a)) (q (w 0x2dc1f28bd500c6 0x1e7c15f80170f82 0x1ce401b80290266 0x1b5400187830032) (w 0x7045e74011801a 0x1d44002814f1306 0xd64008800d198a 0x340088005198a))) (q (q (w 0x494392400d8006 0x4600c80050e4e 0x3cc099887d12e1 0xa40a381410022) (w 0xf42ca805d001a 0x4143924011806e 0x5e00c80050e4e 0x20d200ec1470019)) (q (w 0x75400580c10126 0x50400b80f312e2 0x183c008801d123e 0x142ca805d08d2) (w 0xdc01e80290006 0x142005c001001a 0x3dc0f580e103e6 0x18fc08980090102)))))) (q (q (q (q (q (w 0xbc07780f30716 0xc00281330056 0x1ce400380370052 0x7400680190016) (w 0x140758762800f 0x7433780030f06 0x242003c0070016 0x64360800301ce)) (q (w 0x1b1400180408013 0x643608133000a 0x53c362814d0582 0x2e002807d002a) (w 0x1b2436188010da5 0x195c362800b0006 0x2e002807d029e 0x54c00488690391))) (q (q (w 0x1403e80150006 0x2416081a28013 0x2c34c86c50d86 0x2f3a004c00500fa) (w 0xbac36981cb187e 0x1f436186c50d32 0x260058009000a 0x1c03f82c510f5)) (q (w 0xc68d800908f6 0x3600181008017 0x1b4008c3e50f71 0x56234814f0cd6) (w 0x25cc0da852b18d9 0x1fac00a8cd902b2 0x1467f85930f36 0x1fc47b800b0006)))) (q (q (q (w 0x342f1800908d2 0x343c78001000e 0x1e6c3f580108017 0xc67f859300e2) (w 0x24006800108d2 0x1e3c36d400d8016 0xc0058b21000a 0x164c06d400b801a)) (q (w 0x2e00580010da2 0x6400281f700a9 0x3272006c00709ee 0x1a840b782eb02ea) (w 0x1c9c392824d0023 0x560038019000a 0x23dc1ce852b0211 0x13dc53187e5012e))) (q (q (w 0x2c0048015002f 0x51c004c001000e 0x93419f80228017 0x6400287270e4a) (w 0x760028322802b 0x6f401f819b05b1 0x12c675871301e6 0x240a18015000a)) (q (w 0x546608570802b 0x7406187870ce6 0x1c5a005c00b0006 0xb6200ac0030032) (w 0xc68d401d807e 0x6f40a1801c8043 0x12e40dc899501e6 0x1c00280150042))))) (q (q (q (w 0x2c627800b0012 0x504004400b8006 0x76006801e802b 0x16c007807b0035) (w 0x1c00984690072 0x2c004801d00ca 0x340018d1b0296 0xc04d800d8016)) (q (w 0x6540138610801f 0x7943af874d1142 0x3c3c7859301e6 0x3400a8003000a) (w 0x1c92001c009003e 0x6400287270022 0x1c0058017000e 0x8003002a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h80 h95 h97 h112 h117 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2394622 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1161,(R u112 Z2055 112),Z3488⟩,⟨Z340,(R Z1364 u155 155),(R (R Z2297 u61 61) u173 173),(R Z3924 u93 93)⟩,⟨(R (R Z586 u16 16) u140 140),(R Z1547 u93 93),Z2690,(R Z4011 u121 121)⟩,⟨Z922,(R u98 Z1828 98),(R Z2991 u62 62),(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z116 65),Z1210,(R u34 Z2122 34),Z3639⟩,⟨(R u80 Z384 80),Z1401,(R u63 Z2396 63),Z3944⟩,⟨Z634,(R (R Z1631 u16 16) u160 160),(R (R Z2726 u61 61) u181 181),(R Z4031 u121 121)⟩,⟨Z965,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3071,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u65 Z221 65),Z1231,(R Z2195 u171 171),Z3842⟩,⟨(R u65 Z450 65),Z1427,(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1742 98),(R u63 Z2823 63),(R Z4051 u93 93)⟩,⟨Z1023,Z1970,(R (R Z3119 u123 123) u128 128),(R Z4158 u117 117)⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1293 18),(R u112 Z2250 112),Z3903⟩,⟨Z544,(R (R Z1471 u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),Z1791,Z2901,(R Z4074 u117 117)⟩,⟨(R u18 Z1094 18),Z2018,(R u63 Z3236 63),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1179 u95 95) u119 119),Z2065,Z3495⟩,⟨Z344,Z1375,Z2329,(R Z3930 u109 109)⟩,⟨(R u80 Z597 80),(R u63 Z1563 63),Z2695,Z4017⟩,⟨Z935,(R u98 Z1841 98),(R Z3015 u121 121),(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1214,(R u98 Z2148 98),Z3651⟩,⟨(R u80 Z394 80),Z1406,(R u63 Z2402 63),Z3949⟩,⟨(R (R Z669 u93 93) u109 109),(R u80 Z1649 80),(R u126 Z2793 126),Z4036⟩,⟨Z970,(R u34 Z1911 34),Z3087,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1235,Z2211,Z3857⟩,⟨Z472,Z1433,(R u98 (R u82 Z2583 82) 98),Z3969⟩,⟨(R u112 (R u80 Z813 80) 112),Z1754,Z2859,(R Z4057 u93 93)⟩,⟨Z1037,(R Z1984 u167 167),(R u126 (R u125 Z3208 125) 126),Z4163⟩⟩,⟨⟨Z307,(R u82 Z1316 82),(R u112 Z2255 112),Z3911⟩,⟨Z550,Z1502,(R (R Z2645 u119 119) u123 123),Z3993⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),Z4079⟩,⟨(R u82 Z1113 82),(R Z2032 u48 48),(R u63 Z3244 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1185,Z2077,Z3553⟩,⟨Z348,(R (R Z1390 u95 95) u123 123),(R u126 (R u112 Z2367 112) 126),(R Z3935 u117 117)⟩,⟨(R u80 Z610 80),(R u63 Z1571 63),Z2710,Z4022⟩,⟨Z948,Z1860,(R u63 Z3025 63),(R Z4119 u117 117)⟩⟩,⟨⟨Z146,Z1218,(R u98 Z2157 98),Z3745⟩,⟨(R Z429 u137 137),Z1414,(R u112 (R u80 Z2479 80) 112),Z3954⟩,⟨(R (R Z692 u16 16) u142 142),(R u34 (R u1 Z1668 1) 34),(R Z2802 u117 117),Z4042⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R Z3094 u188 188),(R Z4147 u121 121)⟩⟩,⟨⟨Z244,Z1247,(R (R Z2221 u111 111) u123 123),Z3891⟩,⟨Z513,Z1440,Z2603,Z3975⟩,⟨(R u112 (R u80 Z819 80) 112),Z1766,Z2876,(R Z4061 u93 93)⟩,⟨Z1046,(R (R Z2005 u111 111) u119 119),(R u126 (R u125 Z3212 125) 126),Z1046⟩⟩,⟨⟨Z320,(R u82 Z1325 82),(R u112 Z2261 112),(R Z3915 u121 121)⟩,⟨Z556,Z1514,Z2653,(R Z3998 u109 109)⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),Z2928,Z4095⟩,⟨Z1126,(R u112 Z2042 112),(R u63 Z3269 63),Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1192,(R (R Z2112 u97 97) u109 109),Z3632⟩,⟨(R (R Z374 u16 16) u136 136),Z1394,(R u126 (R u112 Z2371 112) 126),Z3940⟩,⟨Z621,Z1621,Z2719,Z4027⟩,⟨Z961,Z1877,(R u63 Z3035 63),(R Z4126 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),Z1226,Z2172,Z3800⟩,⟨(R u65 Z443 65),Z1421,Z2511,(R Z3958 u121 121)⟩,⟨Z724,(R u98 Z1736 98),(R u63 Z2815 63),Z4046⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3112,(R Z4153 u117 117)⟩⟩,⟨⟨(R Z270 u2 2),Z1259,Z2232,Z3899⟩,⟨Z522,Z1446,(R Z2619 u179 179),Z3979⟩,⟨(R u80 Z824 80),Z1779,(R Z2882 u184 184),Z4068⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z2010 u111 111) u119 119),(R (R u126 Z3229 126) u128 128),(R (R Z1075 u93 93) u117 117)⟩⟩,⟨⟨Z333,Z1341,(R u112 Z2267 112),Z3920⟩,⟨Z560,(R u126 Z1541 126),Z2679,(R Z4007 u117 117)⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),(R (R Z2935 u61 61) u185 185),(R Z4104 u109 109)⟩,⟨(R Z1153 u151 151),Z2047,Z3317,(R Z1153 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R u112 Z2057 112),Z3489⟩,⟨Z341,(R Z1366 u155 155),(R (R Z2299 u61 61) u173 173),Z3925⟩,⟨(R (R Z587 u16 16) u140 140),(R u63 Z1557 63),Z2691,(R Z4012 u121 121)⟩,⟨Z924,(R u98 Z1836 98),(R u126 Z3003 126),Z4110⟩⟩,⟨⟨(R u65 Z125 65),Z1211,(R u34 Z2125 34),Z3641⟩,⟨(R u80 Z387 80),Z1402,(R u63 Z2398 63),(R Z3945 u93 93)⟩,⟨Z646,Z1643,Z2753,Z4032⟩,⟨Z966,Z1905,Z3082,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1232,(R Z2196 u171 171),Z3847⟩,⟨(R u65 Z452 65),Z1429,(R u34 (R u18 Z2560 18) 34),(R Z3965 u93 93)⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2824 63),(R Z4053 u93 93)⟩,⟨Z1025,(R Z1979 u167 167),(R (R Z3120 u123 123) u128 128),(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨Z300,(R u18 Z1297 18),Z2252,Z3906⟩,⟨Z545,(R (R Z1473 u61 61) u157 157),(R (R Z2642 u119 119) u123 123),(R Z3985 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z2904,Z4075⟩,⟨(R u82 Z1103 82),Z2021,(R u63 Z3241 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),Z2067,Z3496⟩,⟨Z345,Z1381,Z2336,Z3932⟩,⟨(R u80 Z598 80),(R u63 Z1566 63),Z2696,(R Z4018 u93 93)⟩,⟨Z936,Z1850,(R u63 Z3019 63),Z4116⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R u98 Z2151 98),Z3670⟩,⟨(R u80 Z399 80),Z1411,(R u112 Z2472 112),Z3950⟩,⟨(R (R Z670 u93 93) u109 109),(R (R Z1654 u95 95) u128 128),(R u126 Z2794 126),Z4038⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z3088,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1236,(R (R Z2217 u111 111) u123 123),Z3866⟩,⟨(R Z506 u66 66),Z1436,(R u98 (R u82 Z2586 82) 98),Z3970⟩,⟨(R u80 Z815 80),Z1755,Z2870,(R Z4058 u93 93)⟩,⟨Z1038,Z1985,(R u126 (R u125 Z3209 125) 126),(R Z4165 u121 121)⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R u112 Z2256 112),Z3912⟩,⟨Z551,Z1503,(R (R Z2646 u119 119) u123 123),Z3994⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),Z4081⟩,⟨(R u82 Z1114 82),(R u112 Z2039 112),(R u63 Z3245 63),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1188,Z2083,Z3582⟩,⟨Z349,(R Z1391 u123 123),(R u112 Z2368 112),Z3936⟩,⟨Z615,(R u63 Z1572 63),Z2712,Z4023⟩,⟨Z950,Z1866,(R u63 Z3029 63),Z4120⟩⟩,⟨⟨Z158,Z1222,(R u98 Z2160 98),Z3756⟩,⟨(R u65 Z434 65),Z1416,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3955⟩,⟨(R (R Z693 u16 16) u142 142),(R u34 (R u1 Z1669 1) 34),(R u63 Z2808 63),Z4043⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R Z3095 u188 188),(R Z4148 u121 121)⟩⟩,⟨⟨Z249,Z1248,(R (R Z2222 u111 111) u123 123),Z3895⟩,⟨Z517,Z1441,Z2606,(R Z3976 u117 117)⟩,⟨(R u112 (R u80 Z821 80) 112),Z1770,Z2877,(R (R Z4062 u93 93) u121 121)⟩,⟨Z1052,(R Z2006 u111 111),(R u126 (R u125 Z3213 125) 126),Z1052⟩⟩,⟨⟨Z329,(R u82 Z1329 82),(R u112 Z2262 112),Z3916⟩,⟨Z557,(R Z1522 u62 62),Z2654,Z4004⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),Z2932,(R Z4097 u121 121)⟩,⟨Z1129,Z2043,(R u63 Z3271 63),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1199,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3633⟩,⟨(R (R Z375 u16 16) u136 136),Z1397,(R u126 Z2374 126),Z3941⟩,⟨Z622,(R (R Z1627 u16 16) u160 160),(R (R Z2721 u61 61) u181 181),Z4028⟩,⟨Z962,Z1882,(R u63 Z3036 63),(R Z4127 u109 109)⟩⟩,⟨⟨Z194,Z1227,(R Z2191 u171 171),Z3817⟩,⟨(R u65 Z446 65),Z1424,(R (R Z2538 u97 97) u121 121),Z3959⟩,⟨(R u80 Z752 80),(R u98 Z1737 98),(R u63 Z2817 63),(R Z4047 u121 121)⟩,⟨(R u82 Z1010 82),Z1955,Z3113,Z4154⟩⟩,⟨⟨(R Z272 u2 2),Z1264,Z2233,Z3900⟩,⟨Z531,Z1452,(R Z2620 u179 179),Z3981⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R Z2884 u184 184),(R Z4069 u109 109)⟩,⟨Z1076,Z2011,(R u63 Z3233 63),Z1076⟩⟩,⟨⟨Z334,Z1343,(R u112 Z2268 112),Z3921⟩,⟨Z562,(R u126 Z1542 126),Z2680,(R Z4008 u117 117)⟩,⟨(R u82 Z914 82),(R u34 Z1812 34),(R (R Z2938 u61 61) u185 185),Z4106⟩,⟨(R Z1154 u151 151),(R u112 Z2051 112),Z3318,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),Z2060,Z3491⟩,⟨Z342,(R Z1367 u155 155),(R (R Z2300 u61 61) u173 173),Z3928⟩,⟨(R (R Z588 u16 16) u140 140),(R u63 Z1560 63),Z2692,Z4013⟩,⟨Z926,(R u98 Z1837 98),(R u126 Z3004 126),(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1212,(R u34 Z2132 34),Z3642⟩,⟨(R u80 Z388 80),Z1403,(R u63 Z2399 63),Z3946⟩,⟨(R (R Z667 u93 93) u109 109),(R u80 Z1644 80),Z2756,(R Z4034 u93 93)⟩,⟨Z967,(R u34 Z1906 34),Z3084,Z4141⟩⟩,⟨⟨(R u65 Z231 65),Z1233,Z2200,Z3849⟩,⟨Z460,Z1430,(R u34 (R u18 Z2561 18) 34),Z3966⟩,⟨(R u80 Z811 80),Z1746,(R u63 Z2826 63),(R Z4054 u93 93)⟩,⟨Z1027,(R Z1982 u167 167),(R (R Z3122 u123 123) u128 128),(R Z4160 u117 117)⟩⟩,⟨⟨Z302,(R u18 Z1299 18),Z2253,Z3907⟩,⟨Z546,Z1500,(R Z2643 u119 119),(R Z3986 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1793 u97 97),(R (R Z2906 u119 119) u128 128),(R Z4076 u121 121)⟩,⟨(R u82 Z1107 82),Z2027,(R u63 Z3242 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1181 u95 95) u119 119),Z2070,Z3498⟩,⟨Z346,(R Z1388 u95 95),Z2338,Z3933⟩,⟨(R u80 Z603 80),(R u63 Z1568 63),Z2697,Z4019⟩,⟨Z937,Z1852,(R u63 Z3023 63),Z4117⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R u98 Z2152 98),Z3694⟩,⟨Z406,Z1412,(R u112 (R u80 Z2474 80) 112),(R Z3951 u109 109)⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2795,Z4039⟩,⟨(R u18 Z973 18),(R u34 Z1923 34),Z3089,Z4145⟩⟩,⟨⟨(R u65 Z238 65),Z1239,(R Z2218 u111 111),Z3868⟩,⟨(R Z510 u66 66),Z1438,(R u98 (R u82 Z2587 82) 98),(R Z3971 u109 109)⟩,⟨(R u112 (R u80 Z816 80) 112),Z1763,Z2873,(R Z4059 u93 93)⟩,⟨Z1039,Z1991,(R u126 (R u125 Z3210 125) 126),Z1039⟩⟩,⟨⟨Z309,(R u82 Z1322 82),Z2257,(R Z3913 u117 117)⟩,⟨Z554,Z1506,Z2647,Z3995⟩,⟨(R u82 Z902 82),(R Z1798 u97 97),(R Z2911 u128 128),(R Z4083 u109 109)⟩,⟨(R u82 Z1115 82),Z2040,(R u63 Z3246 63),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1190,Z2094,Z3601⟩,⟨Z353,(R (R Z1392 u95 95) u123 123),(R u126 (R u112 Z2369 112) 126),(R Z3937 u121 121)⟩,⟨Z618,(R u63 Z1573 63),Z2713,(R Z4024 u109 109)⟩,⟨Z952,Z1867,(R u63 Z3030 63),(R Z4121 u121 121)⟩⟩,⟨⟨Z159,Z1223,Z2166,Z3765⟩,⟨(R u65 Z437 65),Z1418,Z2488,(R Z3956 u117 117)⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),Z4044⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R Z3096 u188 188),Z4149⟩⟩,⟨⟨Z261,Z1251,Z2223,Z3896⟩,⟨Z518,Z1442,(R Z2615 u179 179),Z3977⟩,⟨(R u112 (R u80 Z822 80) 112),Z1777,(R Z2880 u184 184),(R Z4063 u93 93)⟩,⟨(R (R Z1071 u93 93) u117 117),(R (R Z2008 u111 111) u119 119),(R u126 Z3220 126),(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨Z330,(R u82 Z1332 82),Z2265,Z3918⟩,⟨Z558,(R Z1526 u62 62),Z2671,Z4005⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),(R (R Z2933 u61 61) u185 185),Z4099⟩,⟨Z1133,(R u112 Z2045 112),(R u63 Z3273 63),Z1133⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1201,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3635⟩,⟨(R (R Z377 u16 16) u136 136),Z1399,(R u126 Z2375 126),Z3942⟩,⟨Z628,(R (R Z1629 u16 16) u160 160),(R (R Z2722 u61 61) u181 181),(R Z4029 u117 117)⟩,⟨Z963,(R (R (R Z1899 u97 97) u109 109) u117 117),(R u63 Z3037 63),(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1228,(R Z2192 u171 171),Z3823⟩,⟨(R u65 Z447 65),Z1425,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3962⟩,⟨(R u80 Z755 80),(R u98 Z1739 98),(R u63 Z2820 63),Z4048⟩,⟨(R u82 Z1011 82),Z1958,Z3117,(R Z4155 u121 121)⟩⟩,⟨⟨Z293,(R (R Z1286 u93 93) u121 121),Z2243,Z3901⟩,⟨Z541,(R (R Z1469 u61 61) u157 157),Z2630,Z3982⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,Z2897,Z4072⟩,⟨(R u18 Z1077 18),Z2014,(R u63 Z3234 63),(R u18 Z1077 18)⟩⟩,⟨⟨Z335,Z1345,Z2269,Z3922⟩,⟨Z564,(R u126 Z1545 126),Z2681,Z4009⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2965,Z4107⟩,⟨(R Z1155 u151 151),(R u112 Z2052 112),Z3328,(R Z1155 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),Z2064,Z3493⟩,⟨Z343,Z1369,(R (R Z2302 u61 61) u173 173),Z3929⟩,⟨(R (R Z590 u16 16) u140 140),(R u63 Z1562 63),Z2693,Z4014⟩,⟨Z934,(R u98 Z1839 98),(R u126 Z3010 126),Z4112⟩⟩,⟨⟨(R u65 Z127 65),Z1213,(R u98 Z2145 98),Z3644⟩,⟨(R u80 Z393 80),Z1404,(R u63 Z2401 63),Z3947⟩,⟨(R (R Z668 u93 93) u109 109),(R u80 Z1646 80),(R Z2779 u62 62),Z4035⟩,⟨Z969,(R u34 Z1910 34),Z3086,Z4142⟩⟩,⟨⟨(R u65 Z232 65),Z1234,Z2205,Z3854⟩,⟨Z471,Z1432,(R u98 (R u82 Z2577 82) 98),Z3967⟩,⟨(R u112 (R u80 Z812 80) 112),Z1751,Z2829,(R (R Z4055 u93 93) u109 109)⟩,⟨Z1032,(R Z1983 u167 167),(R Z3123 u128 128),(R Z4162 u121 121)⟩⟩,⟨⟨Z305,(R Z1311 u154 154),(R u112 Z2254 112),(R Z3908 u109 109)⟩,⟨Z548,Z1501,(R Z2644 u123 123),Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z4077⟩,⟨(R u82 Z1109 82),Z2030,(R u63 Z3243 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2076,Z3521⟩,⟨Z347,(R (R Z1389 u95 95) u123 123),(R (R Z2355 u48 48) u62 62),Z3934⟩,⟨(R u80 Z608 80),(R u63 Z1569 63),Z2699,Z4020⟩,⟨Z941,Z1854,(R u63 Z3024 63),Z4118⟩⟩,⟨⟨Z139,Z1217,(R u98 Z2154 98),Z3726⟩,⟨(R u1 Z414 1),Z1413,(R u112 (R u80 Z2476 80) 112),Z3953⟩,⟨Z691,(R u34 (R u1 Z1666 1) 34),(R u126 Z2799 126),(R Z4040 u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R Z3093 u188 188),Z4146⟩⟩,⟨⟨(R u65 Z239 65),Z1242,(R (R Z2219 u111 111) u123 123),Z3890⟩,⟨Z512,Z1439,Z2594,Z3974⟩,⟨(R u112 (R u80 Z818 80) 112),Z1764,Z2874,(R (R Z4060 u93 93) u117 117)⟩,⟨Z1043,Z1997,(R u126 (R u125 Z3211 125) 126),Z1043⟩⟩,⟨⟨Z310,(R u82 Z1323 82),Z2259,Z3914⟩,⟨Z555,Z1508,Z2652,Z3996⟩,⟨(R u82 Z903 82),Z1799,Z2927,(R Z4093 u117 117)⟩,⟨(R u82 Z1120 82),Z2041,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1191,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3602⟩,⟨Z366,(R (R Z1393 u95 95) u123 123),(R u112 Z2370 112),Z3938⟩,⟨Z619,Z1606,Z2716,Z4026⟩,⟨Z960,Z1872,(R u63 Z3031 63),Z4122⟩⟩,⟨⟨(R Z188 u66 66),Z1224,Z2170,Z3793⟩,⟨(R u65 Z440 65),Z1420,Z2499,Z3957⟩,⟨Z722,(R u98 Z1735 98),(R u63 Z2814 63),(R Z4045 u117 117)⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3111,Z4150⟩⟩,⟨⟨Z262,Z1254,Z2227,Z3897⟩,⟨Z519,Z1444,(R Z2616 u179 179),(R Z3978 u121 121)⟩,⟨(R u112 (R u80 Z823 80) 112),Z1778,(R Z2881 u184 184),Z4067⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z2009 u111 111) u119 119),(R u126 Z3222 126),(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨Z332,Z1337,(R u112 Z2266 112),Z3919⟩,⟨Z559,(R u126 Z1539 126),Z2678,Z4006⟩,⟨(R u82 Z910 82),(R u34 Z1803 34),(R (R Z2934 u61 61) u185 185),Z4103⟩,⟨(R Z1151 u151 151),(R u112 Z2046 112),(R (R Z3290 u48 48) u62 62),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1202,Z2117,Z3637⟩,⟨(R (R Z378 u16 16) u136 136),Z1400,(R u63 Z2394 63),Z3943⟩,⟨Z631,(R (R Z1630 u16 16) u160 160),(R (R Z2724 u61 61) u181 181),Z4030⟩,⟨Z964,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3042,(R Z4129 u109 109)⟩⟩,⟨⟨(R Z218 u133 133),Z1229,(R Z2193 u171 171),Z3824⟩,⟨(R u65 Z449 65),Z1426,(R u34 (R u18 Z2551 18) 34),Z3963⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),(R u63 Z2821 63),(R Z4050 u93 93)⟩,⟨(R u82 Z1012 82),Z1959,(R (R Z3118 u123 123) u128 128),Z4156⟩⟩,⟨⟨(R Z294 u66 66),Z1288,(R Z2249 u48 48),(R Z3902 u93 93)⟩,⟨Z542,(R (R Z1470 u61 61) u157 157),Z2636,Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),Z1790,Z2898,Z4073⟩,⟨(R u18 Z1081 18),Z2017,(R u63 Z3235 63),(R u18 Z1081 18)⟩⟩,⟨⟨Z336,(R Z1363 u155 155),Z2273,Z3923⟩,⟨Z565,(R u126 Z1546 126),Z2682,Z4010⟩,⟨Z917,(R u98 Z1827 98),Z2975,Z4108⟩,⟨Z1158,(R u112 Z2054 112),Z3378,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
