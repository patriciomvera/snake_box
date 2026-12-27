import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 286727) (lf 129204361715851) (lf 5973385237) (lf 3277173)) (node (lf 113810124972175) (lf 16443220149) (lf 893029) (lf 133051511095326)) (node (lf 32437673631771) (lf 1532079) (lf 7584211047) (lf 15033172032)) (node (lf 53330676293649) (lf 5436448781) (lf 136905574121656) (lf 53330676293649))) (node (node (lf 10134610055) (lf 15906218125) (lf 66526426767385) (lf 119856431841296)) (node (lf 7674638256168252833928) (lf 35737953558581) (lf 66528037642343) (lf 15436374118)) (node (lf 120409073901723) (lf 1745101) (lf 132506990739632) (lf 119860592590926)) (node (lf 1368227) (lf 114912858300559) (lf 1056863) (lf 1368227))) (node (node (lf 900812294115631238) (lf 132503030849709) (lf 53332555816989) (lf 126454038577176)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 1117020816129196200) (lf 1425509)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 133605831098546) (lf 128657893703776)) (node (lf 127005338443943) (lf 123709085573321) (lf 3326211) (lf 127005338443943))) (node (node (lf 86321394720907) (lf 133602810945683) (lf 4722803383716452892704) (lf 128653330300956)) (node (lf 12282159251) (lf 12550758555) (lf 129207784521898) (lf 133053121708086)) (node (lf 35736342749213) (lf 120410416455883) (lf 7986896999) (lf 133057014022256)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 3293509) (lf 12416589993)))) (node (node (node (lf 1204359) (lf 1417261) (lf 134154714497172) (lf 3187075)) (node (lf 113810124955783) (lf 531455546046693414) (lf 4353927054535982596166) (lf 12214255651)) (node (lf 32437673615371) (lf 1433759) (lf 7449927759) (lf 16107044928)) (node (lf 88521357598865) (lf 13758980237) (lf 8255266907) (lf 88521357598865))) (node (node (lf 13355901063) (lf 11879702695) (lf 4501428942933745877066) (lf 133050571571216)) (node (lf 14161191059) (lf 66524279136281) (lf 136905372803303) (lf 16107462768)) (node (lf 8043618172539944263826) (lf 12027736542807803314182) (lf 1990771) (lf 128656685744206)) (node (lf 368681) (lf 114363102478478) (lf 974959) (lf 368681))) (node (node (lf 5033517067) (lf 132503030833297) (lf 6510338127) (lf 136349643374616)) (node (lf 17044108140563) (lf 67624059232307) (lf 61030076801067) (lf 16241770610)) (node (lf 846763051944411276) (lf 7047159881) (lf 136905641320661) (lf 15435874405)) (node (lf 127005875298439) (lf 123709085573265) (lf 3227941) (lf 127005875298439))) (node (node (lf 918828891648401546) (lf 6863008549520194945170) (lf 15101198496) (lf 10940039198)) (node (lf 6715326495144419672198) (lf 35738222026797) (lf 13429734148748914294828) (lf 113262180548666)) (node (lf 53328528793625) (lf 120410282221707) (lf 66528440295513) (lf 53328528793625)) (node (lf 15637881001) (lf 16309199059) (lf 3342663) (lf 15637881001)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 1720470) (lf 86871082516496)) (node (lf 1187857) (lf 101717107957911) (lf 128108608643239) (lf 1335360)) (node (lf 120407194837147) (lf 576496490189815840) (lf 62129856716849) (lf 14630469699)) (node (lf 123705863938201) (lf 1695823) (lf 1999084) (lf 123705863938201))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 120410684874907) (lf 10939990040)) (node (lf 12013756563) (lf 136901614297269) (lf 136904835915945) (lf 16644333688)) (node (lf 3394471143134332141588) (lf 15503794375) (lf 4501537042520552914994) (lf 123159932829786)) (node (lf 1482915) (lf 53331750412365) (lf 8658034801) (lf 1482915))) (node (node (lf 10403045515) (lf 1466419) (lf 6375989279) (lf 100066027552796)) (node (lf 87421443301523) (lf 549471593488007194) (lf 130307900334283) (lf 12214362166)) (node (lf 10805829787) (lf 14027399305) (lf 16712114389) (lf 16643981413)) (node (lf 1384489) (lf 132505178579089) (lf 3244331) (lf 1384489))) (node (node (lf 43432789794827) (lf 3825639445) (lf 106993846205060452603936802) (lf 10603724830)) (node (lf 84122774184073) (lf 12685107381) (lf 15906726093) (lf 126456320278586)) (node (lf 35736342732825) (lf 129206509461643) (lf 4722911483303528562744) (lf 35736342732825)) (node (lf 58827831877675) (lf 16309248211) (lf 3309923) (lf 58827831877675)))) (node (node (node (lf 2617434119) (lf 12685025453) (lf 53332287332377) (lf 102264245534736)) (node (lf 7674566190327676371080) (lf 12282388631) (lf 1044962122311188646) (lf 14630469667)) (node (lf 120407060603019) (lf 811075) (lf 4722875450107657584688) (lf 15704342595)) (node (lf 1008894837821505688) (lf 4058707078566841499662) (lf 16376496316) (lf 1008894837821505688))) (node (node (lf 110512261111943) (lf 35737416572945) (lf 14698496154) (lf 10201071640)) (node (lf 29138736029715) (lf 136901614182553) (lf 132506789159081) (lf 1425475)) (node (lf 86322065875085) (lf 127007486173319) (lf 134706483585203) (lf 131956025983066)) (node (lf 98967590600866) (lf 62128917192721) (lf 8657969217) (lf 98967590600866))) (node (node (lf 13624369291) (lf 63225878437907) (lf 53332555735073) (lf 113260167282716)) (node (lf 10671562903) (lf 103916399648939) (lf 129758144512202) (lf 12214640694)) (node (lf 720663361889681550) (lf 50033081294923) (lf 1117027414004367540) (lf 136354877866086)) (node (lf 11879653543) (lf 132506252353681) (lf 3350935) (lf 11879653543))) (node (node (lf 113809185431691) (lf 16443154611) (lf 133056343859362) (lf 123155906297886)) (node (lf 828750302635278484) (lf 12685058205) (lf 132507057627309) (lf 136351925076026)) (node (lf 53330676293661) (lf 1053962173263995018) (lf 16712106216) (lf 53330676293661)) (node (lf 102815948431499) (lf 1089990970819895442) (lf 3342697) (lf 102815948431499))))) (node (node (node (node (lf 548875) (lf 129205167022219) (lf 16443416787) (lf 3309941)) (node (lf 113811198713999) (lf 16443154581) (lf 958565) (lf 136350046027806)) (node (lf 50029859676187) (lf 1532063) (lf 7584211023) (lf 827456)) (node (lf 88521357631641) (lf 7315628109) (lf 8255332459) (lf 88521357631641))) (node (node (lf 11208351879) (lf 8707709976289488486540) (lf 12691900403601361141784) (lf 123154966773776)) (node (lf 3025491222364862709779) (lf 35737953558569) (lf 66528037642313) (lf 15704342563)) (node (lf 120409073868947) (lf 14228750536) (lf 132506990543024) (lf 123159127523406)) (node (lf 1400995) (lf 113813078204559) (lf 1007735) (lf 1400995))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 53332555767837) (lf 128653061865496)) (node (lf 954862087250813074) (lf 1116994424494424216) (lf 1117024664621220008) (lf 15436464230)) (node (lf 720662262378037388) (lf 7047028807) (lf 2007157) (lf 131956428636256)) (node (lf 127005875314855) (lf 132505178595529) (lf 3350935) (lf 127005875314855))) (node (node (lf 95118293049483) (lf 133603213631667) (lf 1843408) (lf 131951865233436)) (node (lf 10671546503) (lf 846779546229620890) (lf 1941613) (lf 136351656640566)) (node (lf 53328528793629) (lf 129206509478091) (lf 7986896951) (lf 136355548954736)) (node (lf 11879653513) (lf 1728595) (lf 3342661) (lf 11879653513)))) (node (node (node (lf 1335431) (lf 3020251149) (lf 14161600663) (lf 3219847)) (node (lf 113811198697607) (lf 531455546046693398) (lf 4353927054535982596134) (lf 12215148598)) (node (lf 50031738740763) (lf 102266796621982) (lf 1974385) (lf 16241279040)) (node (lf 123705863954585) (lf 15906513101) (lf 8255266875) (lf 123705863954585))) (node (node (lf 13356032135) (lf 11879702671) (lf 4501428942933745877018) (lf 136349106503696)) (node (lf 10403111059) (lf 66524816023605) (lf 132506789404873) (lf 16241279011)) (node (lf 8043618172539944263818) (lf 13893181639) (lf 67627817787443) (lf 131955220676686)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 974943) (lf 10773348927599370633250))) (node (node (lf 9597722763) (lf 132503030800529) (lf 6510338079) (lf 86871887822876)) (node (lf 30238650343447) (lf 549472143847866410) (lf 61030076604459) (lf 16644423800)) (node (lf 846764701413179532) (lf 14027399367) (lf 136905641320629) (lf 15704342629)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 3260709) (lf 6715398561535624495238))) (node (node (lf 918828892453707914) (lf 8929043885775664726162) (lf 15101198496) (lf 11678236702)) (node (lf 1253401) (lf 35738222026781) (lf 16175177963) (lf 119859250413626)) (node (lf 35736342749201) (lf 129206375243915) (lf 66528440164409) (lf 35736342749201)) (node (lf 15637749897) (lf 14295916691) (lf 3342667) (lf 15637749897)))) (node (node (node (lf 89070240874630) (lf 11879686315) (lf 1622166) (lf 10939924496)) (node (lf 114908697059469) (lf 12416639143) (lf 127008828350631) (lf 1335363)) (node (lf 102814874558611) (lf 581699) (lf 4722875450107926216784) (lf 15033172035)) (node (lf 123705863938193) (lf 61028331806795) (lf 16376496316) (lf 123705863938193))) (node (node (lf 92918464454791) (lf 1450033) (lf 14698561738) (lf 11678187544)) (node (lf 14161240211) (lf 136901614297257) (lf 128108608430249) (lf 12215238710)) (node (lf 3394471143134332141580) (lf 13490512007) (lf 4501528034770401509426) (lf 14630559834)) (node (lf 1417385) (lf 62128917192783) (lf 8658034785) (lf 1417385))) (node (node (lf 11476787339) (lf 63225610018867) (lf 1843297) (lf 102265050841116)) (node (lf 10268893331) (lf 12685107379) (lf 130307900334251) (lf 113261912113206)) (node (lf 10805829783) (lf 15638012041) (lf 16712114357) (lf 128658296356966)) (node (lf 3288670247) (lf 132506252353737) (lf 3326251) (lf 3288670247))) (node (node (lf 43432789794823) (lf 7852236853) (lf 106994141370980030466244642) (lf 10603749406)) (node (lf 101715631349911) (lf 103916399599773) (lf 15906726061) (lf 128655343566906)) (node (lf 53328528777241) (lf 129207314768011) (lf 4722911483303528431672) (lf 53328528777241)) (node (lf 58827831861259) (lf 14698569875) (lf 3342691) (lf 58827831861259)))) (node (node (node (lf 10134560903) (lf 15906250925) (lf 66526963769417) (lf 9664200720)) (node (lf 7674638247921714299016) (lf 12282290327) (lf 127558852591782) (lf 14631067738)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 132507057856721) (lf 16107044931)) (node (lf 319523) (lf 4058707078566841466894) (lf 1056891) (lf 319523))) (node (node (lf 92919001391241) (lf 62126769446953) (lf 120410617757850) (lf 113259898847256)) (node (lf 86321931657363) (lf 833265998702641304) (lf 136904835670185) (lf 13825851470)) (node (lf 103914386186389) (lf 15503777927) (lf 134156727894226) (lf 133055537627226)) (node (lf 1368103) (lf 123709085573325) (lf 8657838145) (lf 1368103))) (node (node (lf 13624500363) (lf 133602945179827) (lf 4722803383716721393744) (lf 119857237147676)) (node (lf 10268893319) (lf 103916399648923) (lf 129758144512170) (lf 126456051843126)) (node (lf 1318945) (lf 58829979639883) (lf 8121147507) (lf 131957099724906)) (node (lf 12416524455) (lf 8855446076609906966728) (lf 3178821) (lf 12416524455))) (node (node (lf 87420906365063) (lf 12685090997) (lf 133056612294818) (lf 126454441230366)) (node (lf 828746454143238280) (lf 12684992669) (lf 15906480301) (lf 548928)) (node (lf 35736342700049) (lf 1053962173398212746) (lf 136905574121656) (lf 35736342700049)) (node (lf 129205167038635) (lf 1744981) (lf 3178861) (lf 129205167038635))))) (node (node (node (node (lf 9518817198302440800262) (lf 6862972516324592599178) (lf 14295916693) (lf 3342709)) (node (lf 113810124955787) (lf 1499191) (lf 1892455) (lf 1425443)) (node (lf 50031738724379) (lf 1499311) (lf 7449960551) (lf 15435874368)) (node (lf 88521357631633) (lf 14027432139) (lf 8255332443) (lf 88521357631633))) (node (node (lf 13355835527) (lf 11879702699) (lf 1794139) (lf 128652524994576)) (node (lf 10403094675) (lf 35737953558553) (lf 108807456308923179341512744) (lf 15704809578)) (node (lf 120409073868939) (lf 1630279) (lf 132506722107568) (lf 13825253454)) (node (lf 1466531) (lf 114363102478534) (lf 1007727) (lf 1466531))) (node (node (lf 1138699) (lf 132503030849705) (lf 53332555702301) (lf 131951596797976)) (node (lf 954862087519248530) (lf 1531963) (lf 1925227) (lf 15704899690)) (node (lf 846764701413228692) (lf 5973352521) (lf 13724904574675183108148) (lf 133055940280416)) (node (lf 127004935774343) (lf 114912858284177) (lf 3178789) (lf 127004935774343))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 15101198496) (lf 133051376877596)) (node (lf 12282224791) (lf 1548349) (lf 62129722712109) (lf 12482773050)) (node (lf 18144022437905) (lf 113813212455051) (lf 7986798647) (lf 136355683172466)) (node (lf 15637815465) (lf 63228026183699) (lf 3162439) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 3288702989) (lf 1720518) (lf 83572547584016)) (node (lf 113811198828687) (lf 531455546046595094) (lf 4353927054535982366758) (lf 12482723875)) (node (lf 87421711769747) (lf 576496490458316832) (lf 62129856913489) (lf 16643981376)) (node (lf 123705863954577) (lf 14027432077) (lf 8255135803) (lf 123705863954577))) (node (node (lf 7305658333200028598407) (lf 11745452199) (lf 4501428942933745811482) (lf 85772107743256)) (node (lf 12013723795) (lf 66524816023577) (lf 132506789404841) (lf 16241680498)) (node (lf 8043618172539877081226) (lf 127007486189767) (lf 4501537042520553046098) (lf 133054732320846)) (node (lf 1384611) (lf 113813011087502) (lf 909407) (lf 1384611))) (node (node (lf 10403029131) (lf 1080961229026328744) (lf 6376087631) (lf 10940022812)) (node (lf 30238650327059) (lf 549472143847866394) (lf 4501501009324950700106) (lf 102266795671606)) (node (lf 1302559) (lf 15638012103) (lf 16443662549) (lf 16107044965)) (node (lf 8486322021408760414342) (lf 132506252353741) (lf 3326245) (lf 8486322021408760414342))) (node (node (lf 1171471) (lf 7852171315) (lf 1859683) (lf 100066161770526)) (node (lf 3246879176145877778440) (lf 35738221977629) (lf 132507057873101) (lf 123157785346106)) (node (lf 53328528793617) (lf 129207314800843) (lf 66527500640313) (lf 53328528793617)) (node (lf 8560118009301034123400) (lf 133605361361107) (lf 3211609) (lf 8560118009301034123400)))) (node (node (node (lf 1105927) (lf 12684992683) (lf 14094483606) (lf 11678122000)) (node (lf 114910844559503) (lf 12416639127) (lf 127558852821190) (lf 13825064995)) (node (lf 120407060603027) (lf 614467) (lf 4722875450107926216752) (lf 827459)) (node (lf 123705863905425) (lf 4058707078566841499718) (lf 1999036) (lf 123705863905425))) (node (node (lf 92919001325703) (lf 35737416605713) (lf 120410617757850) (lf 100065759117336)) (node (lf 14161436819) (lf 136901614297241) (lf 136905372803273) (lf 12483674170)) (node (lf 88521223397517) (lf 15503843527) (lf 4501537041969656250418) (lf 126458467762266)) (node (lf 1482921) (lf 53331750412305) (lf 8658034753) (lf 1482921))) (node (node (lf 13624270987) (lf 63225878454323) (lf 53332555800657) (lf 10469507100)) (node (lf 87421443301511) (lf 12685107371) (lf 130307900137643) (lf 119858981978166)) (node (lf 10671579279) (lf 1044949476249747592) (lf 136905641074869) (lf 131956831289446)) (node (lf 3825606697) (lf 123709085524113) (lf 3211577) (lf 3825606697))) (node (node (lf 87420906365067) (lf 12416622771) (lf 133606435250403) (lf 113260301500446)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 16175177933) (lf 131953878499386)) (node (lf 35736342732817) (lf 981897982156300426) (lf 4722911483302723125304) (lf 35736342732817)) (node (lf 10994736873683535806474) (lf 16309182611) (lf 3211625) (lf 10994736873683535806474)))) (node (node (node (lf 11208302727) (lf 12684992653) (lf 53332287234073) (lf 9664225296)) (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 127008761233574) (lf 15033720928)) (node (lf 120407194820755) (lf 1679561) (lf 132507057856689) (lf 16241279043)) (node (lf 352291) (lf 4058707078016750108686) (lf 1056887) (lf 352291))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 53332555817045) (lf 119856968712216)) (node (lf 117108257235091) (lf 1116994424628740264) (lf 1117024664621465768) (lf 14631157850)) (node (lf 103914654638229) (lf 1035941177416278150) (lf 134156727894194) (lf 136354072559706)) (node (lf 10847144904496058220550) (lf 132505178595533) (lf 3162371) (lf 10847144904496058220550))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 4722803383716721393696) (lf 123155772080156)) (node (lf 12282175639) (lf 103916399583387) (lf 129758144315562) (lf 128655075131446)) (node (lf 18144022470681) (lf 50033081278475) (lf 8121147495) (lf 133056611369066)) (node (lf 11342766217) (lf 8265082710607389065360) (lf 3195205) (lf 11342766217))) (node (node (lf 96216999387271) (lf 12416622741) (lf 827491) (lf 128653464518686)) (node (lf 828750302635278472) (lf 851282596235411612) (lf 1080994218401956012) (lf 13825065024)) (node (lf 53328528744465) (lf 1679437) (lf 16712106168) (lf 53328528744465)) (node (lf 129204227498123) (lf 6241853525) (lf 3244397) (lf 129204227498123))))) (node (node (node (node (lf 1138823) (lf 8633913990596238000266) (lf 16443416725) (lf 3252619)) (node (lf 113811198697611) (lf 65424767508531) (lf 61029942616103) (lf 1425571)) (node (lf 32437673615379) (lf 1499295) (lf 7449960527) (lf 15704342592)) (node (lf 123705863954589) (lf 15906480331) (lf 8255332411) (lf 123705863954589))) (node (node (lf 11208417415) (lf 97318524510351) (lf 50033349713947) (lf 131951059927056)) (node (lf 12013707411) (lf 66524816023607) (lf 108807751456828358694338600) (lf 16107044899)) (node (lf 6862900449933387776138) (lf 56630151012359) (lf 1085497268139327664) (lf 126457662455886)) (node (lf 1859747) (lf 936862535504150670) (lf 1007711) (lf 1859747))) (node (node (lf 2885787659) (lf 132503030849681) (lf 6510338139) (lf 133051108442136)) (node (lf 1237015) (lf 33539064487979) (lf 59930565173323) (lf 16107552880)) (node (lf 846764701413228684) (lf 7047094345) (lf 16712114419) (lf 136354475212896)) (node (lf 127005338427527) (lf 132506252353743) (lf 3195173) (lf 127005338427527))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 1843360) (lf 136349911810076)) (node (lf 12282159239) (lf 35738222026805) (lf 13429720636300764741676) (lf 12482797626)) (node (lf 35736342749209) (lf 129207314784459) (lf 2039929) (lf 35736342749209)) (node (lf 12416524425) (lf 14698586323) (lf 3211591) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 7315267629) (lf 14094483606) (lf 85771570872336)) (node (lf 6420178585566483398790) (lf 12416639155) (lf 128108608643271) (lf 12483584058)) (node (lf 87421711769739) (lf 576496490458251296) (lf 62129856913457) (lf 13825065027)) (node (lf 88521223381137) (lf 1062963875027697804) (lf 16443613373) (lf 88521223381137))) (node (node (lf 40133852274697) (lf 11745452175) (lf 4501428942383386017818) (lf 86871619387416)) (node (lf 14161207443) (lf 94300641405253634983526424) (lf 136904835915977) (lf 16643981347)) (node (lf 1286173) (lf 113812943986823) (lf 4501537042520553046066) (lf 136353267253326)) (node (lf 1417379) (lf 1712209) (lf 576527830432464990) (lf 1417379))) (node (node (lf 13624254603) (lf 1080961228892078224) (lf 6376087583) (lf 11678220316)) (node (lf 30238650327047) (lf 549472143847800858) (lf 4501501008774590709802) (lf 12214337590)) (node (lf 88521357615255) (lf 15638077641) (lf 16443662517) (lf 16241279077)) (node (lf 8486322024707295297670) (lf 123709085556881) (lf 3162407) (lf 8486322024707295297670))) (node (node (lf 43432789811215) (lf 4094107701) (lf 63229100089443) (lf 102265185058846)) (node (lf 88520954929301) (lf 11658617006051033448476) (lf 132507057873069) (lf 12483076154)) (node (lf 53330676293663) (lf 120410416439435) (lf 4722911483303528562776) (lf 53330676293663)) (node (lf 1400875) (lf 133604958691475) (lf 3318163) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 15906218155) (lf 66526963769429) (lf 100065222246416)) (node (lf 6493974569610265067656) (lf 101717107859607) (lf 127558852821158) (lf 13825761358)) (node (lf 102814874558603) (lf 680003) (lf 4722875450107926020144) (lf 15435874371)) (node (lf 725166411895472272) (lf 3468348217263261270030) (lf 1933500) (lf 725166411895472272))) (node (node (lf 110511187370119) (lf 62126769446957) (lf 14698561690) (lf 102264782405656)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 136905372803241) (lf 1425472)) (node (lf 103914654638235) (lf 13893165191) (lf 134706483716307) (lf 128657491050586)) (node (lf 1482925) (lf 62127843434513) (lf 8657969249) (lf 1482925))) (node (node (lf 11476885643) (lf 63225878470707) (lf 53332555800609) (lf 10469531676)) (node (lf 100615985504407) (lf 12685107355) (lf 129207851638955) (lf 123157516910646)) (node (lf 10671546511) (lf 1663051) (lf 16443416757) (lf 133056342933606)) (node (lf 7046897705) (lf 132505178546321) (lf 3277117) (lf 7046897705))) (node (node (lf 96216999387275) (lf 12685058227) (lf 128658297348258) (lf 119857371365406)) (node (lf 720660063086346376) (lf 12685107357) (lf 16175177901) (lf 133053390143546)) (node (lf 53328528777233) (lf 1053955576194228362) (lf 136905641238713) (lf 53328528777233)) (node (lf 129204361732267) (lf 133605361344659) (lf 3309929) (lf 129204361732267)))) (node (node (node (lf 13355786375) (lf 15906349229) (lf 66526963769369) (lf 113259361976336)) (node (lf 7674638256168252850312) (lf 1515577) (lf 1908841) (lf 15435874339)) (node (lf 120407194820747) (lf 1745097) (lf 132506990739664) (lf 16643981379)) (node (lf 811043) (lf 114912858300615) (lf 1056879) (lf 811043))) (node (node (lf 110512261177481) (lf 97318524526737) (lf 53332555817037) (lf 123155503644696)) (node (lf 99516339658901) (lf 1116994424628740248) (lf 1080992019110232232) (lf 15033811040)) (node (lf 103914654638221) (lf 1646665) (lf 134156727763122) (lf 126458870415456)) (node (lf 96218610196615) (lf 114912858316945) (lf 3187075) (lf 96218610196615))) (node (node (lf 42333143965709) (lf 133603213615283) (lf 4722803383716721328160) (lf 126454307012636)) (node (lf 10671546515) (lf 12550824107) (lf 1062978719843958954) (lf 131953610063926)) (node (lf 18144022470673) (lf 99740291179273090748661770) (lf 8121147447) (lf 136355146301546)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 3227973) (lf 15637749927))) (node (node (lf 113809185431687) (lf 16443187381) (lf 860261) (lf 131951999451166)) (node (lf 1269787) (lf 1532087) (lf 7584211051) (lf 14630469696)) (node (lf 53330676293657) (lf 6241755211) (lf 16712007864) (lf 53330676293657)) (node (lf 129205167055019) (lf 7852466261) (lf 3285391) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ada3b3c3f10819 0xe523b4c615047a 0x1dae1d985030892 0x1db628085030e4d) (w 0x122e0cd819f0915 0x1dbe1d6834b0751 0x12223b8c3250819 0x1da428c47738aba)) (q (w 0x1b0c28086c68eeb 0x1de620f86408eef 0x19123bdc2eb061d 0x1df63b18743083e) (w 0xea23bfc053011d 0x1de439f4781877e 0x8f418847798eb2 0x12523c2c2a50f07))) (q (q (w 0x15742b7478788ea 0xab418847898942 0x1e3622584608f17 0x16342d7478f82de) (w 0x1e4e1b684328f23 0xeaa3cac1df0985 0xd9400947978042 0x1e6619583370646)) (q (w 0x1e6e1df83c50645 0x17f23cec3650645 0xc6c27385df0c0e 0x177e175866289cf) (w 0x1baa2fec0db0825 0x1d523cfc5890b16 0x1b6a3d0c4ff0a0a 0x1d623d1c55d0abe)))) (q (q (q (w 0x1e8e3d186e30aca 0x1dd23d2c0510871 0x112c33b47758942 0x113c33c47a7888e) (w 0x188a3d3c7a70e62 0x14623d4c16f02d6 0x15b618884610ada 0x99e0d282670025)) (q (w 0x12323d5c34b0825 0xef4191448d8942 0x1ebe13a82688f5b 0x1ec610a82170b25) (w 0x13723d9c4eb0a3d 0x151c29f47b589d6 0x1ee627584d88f6f 0x19c23ddc2f70dc9))) (q (q (w 0x18fa3dec6790b76 0x117a3dfc6390b76 0x46400947c18896 0x16ec37647c3822a) (w 0x16ec37f47c58dca 0x1f0c37547c78e62 0x1a6c00947c98d1e 0x46c08981170d37)) (q (w 0x1a4400947c98f92 0x1f3634e80128f97 0x178a347c68f0025 0x1f3e2e6831b0b86) (w 0x1bf23e8c3350749 0xd8421c47d386de 0x4ac00681288fab 0x4ae1dd83228253))))) (q (q (q (q (w 0x47c00947d78dfa 0x157c36947d9823a 0x1a2c00947db8e5e 0x1c0415387468d17) (w 0x176c18d47dd8dae 0x19b42af86828fbf 0x19fc28186748fc3 0x6ac2e185cc8fc7)) (q (w 0xc6c13885e30b87 0x1736057843684e3 0xeb23f2c5470af9 0xfcc20847e78816) (w 0x1fae27a851e8fd3 0x1fb6386855b0e15 0x1fbe367855f0e19 0x1fc636b855f0e8d))) (q (q (w 0x136a3f9c5470a79 0x16d434147f588ea 0xf3423147f78ce2 0x15fc2a884b50646) (w 0x151c2bc47f98afa 0x16c42dc870c8ff7 0x1ffe27a85228ffb 0x200638085b30e19)) (q (w 0x20042dd85b50e8d 0x704256849a9003 0x1b0c25486c69007 0xe9402a808e900b) (w 0x163439b48078756 0x19aa3cfc79f0de6 0x10ca404c6bb08a2 0x13fc33e480b86de)))) (q (q (q (w 0x142433a480d8cfe 0x141c33e480f8cf6 0xbac37b48118cea 0x113c39e48138cca) (w 0x114439748158d06 0x1a1c00948178d06 0x1a5e34b80129033 0x206e39f844b0cf5)) (q (w 0x2076340846f0cf9 0x112c3a2846f0e81 0x112c334481d903a 0xfac208469d8d3a) (w 0x14841a784c0903f 0x14043ad48218a46 0x13fc36248238a0a 0x137423d48258d8e))) (q (q (w 0x87c26e482780b2 0xc841f04829842a 0x6d415f482b863e 0x95c16642bf8582) (w 0x6cc0db82bc8583 0x20be1f1852c905b 0xd52418c41f0ae5 0x37c009483383d2)) (q (w 0x113439840df81c6 0x18242de48358e46 0x6ac00285c5106f 0x1d7c15387069073) (w 0x16fc2de80049077 0x16fe15488308b7b 0x1f32418c0290755 0xa94146483d823a)))))) (q (q (q (q (q (w 0x2106119830e907f 0x1922421c2e50619 0x1ada422c2a5054e 0x1cb2423c6b3054e) (w 0x1b4a424c7450892 0x1c82425c6d70892 0x20d641a84470892 0x11e2426c3c30645)) (q (w 0x1642704479834e 0xdb41d6484f80ae 0x148c1a783dc90a3 0x15427048538a42) (w 0xa9c188485580a6 0x216627584da90af 0x216e224844b0ce9 0x216c39184510cf1))) (q (q (w 0x21763d3836d10b7 0xc3242fc5430b21 0x218e2d0886185d6 0x19c2432c4eb0b21) (w 0x112c3364867854e 0x95c29a48698dae 0x1a7634e801290d7 0xaa4436c0cb0515)) (q (w 0x21c6069840e90df 0x1bb2439c2570515 0x138c42f487590d6 0x112c33548778a5a) (w 0x31c14648798d7e 0x21f6091843690f7 0x21fe3a0844b0cf9 0x22062cb82810b21)))) (q (q (q (w 0x1642441c4e30999 0x112434b488589c6 0x12ac28f48878f9a 0x222e172830e9113) (w 0x2062446c3c708c5 0x10ea044c089011a 0x15442ca488f86da 0x224e3b486c69123)) (q (w 0x15e244ac5430ae1 0x1dd428c870d093e 0x22663b48516912f 0x1c323ecc7d90871) (w 0xcac209489b8552 0x118c1cf8412913b 0x22861f8843a913f 0x1f5a451c3350759))) (q (q (w 0xea23ebc6fd0782 0x12842b848a580a2 0x22a619583a4914f 0x1c02455c0ab0821) (w 0xfcc20648ad88c6 0x1bf43eb83aa915f 0x11243e986fe9163 0x6dc12747d3888e)) (q (w 0x148c0f284c0849f 0x10c420844c18a3e 0x22d602c83791167 0x111c380815108d1) (w 0xe141b086ff0252 0x1bf422488ac916f 0x22b645a8385116e 0xd9c37e844d0dfd))))) (q (q (q (q (w 0x22cc1ba48b586c6 0x227c38048b380b2 0xdb444fc6ff088e 0xbf2459c8b51166) (w 0x22cc45648b58432 0x22de19b8414915b 0x1f0e34884310f86 0x1c04338818708d1)) (q (w 0xde4223844f070a 0x114437e48b98dfe 0x22e408887c30ce2 0x19c23e1c8b300b2) (w 0x1bf41bd84510242 0x22dc3e5437b80b2 0x22e602c84310246 0x1bfc22783030ce1))) (q (q (w 0x1f0c456837b1172 0xd2c191437b9166 0x1f0e2318413070a 0x1bfc21b88ad87ce) (w 0xdec224844d0e02 0xfcc3cc84129167 0xdec21b869107ce 0x1bf444f88b30dfa)) (q (w 0xfcc21b437b9166 0x227e05984328f33 0x1da42d685a1112d 0x22ce0a88466912f) (w 0x1c142018309112d 0x1f5c1d783350822 0xf1c38483c90826 0x10e244bc4630dfa)))) (q (q (q (w 0x225c22686ff1166 0xf9c208489786f6 0x113c22886ff0fae 0x225e23188970ce2) (w 0x112c33883370fb1 0x111c37f837b0d22 0x104c38084490dfa 0x2143f3437b912e)) (q (w 0x19c434880df0fa6 0x1c0422486fd0896 0x1f4c08f843b06f6 0x1c04225867101be) (w 0x103221dc37b0d22 0x1f4e05587cb0052 0x10da3ecc39f0819 0x10ca3f3c37b0fa6))) (q (q (w 0x1f9c21b889780b2 0x1bf43eb83a68fcf 0x47c028867108a2 0x21dc26643a780b2) (w 0x21de0a984668faf 0x1bf422888b38ce2 0x10ec1d3843906de 0x1f9c1f3837b0816)) (q (w 0x8422888b0874f 0xe9c06f87cb0ce2 0x1f9c20580af07ce 0xe9e1bd86910876) (w 0x12fa21dc49f0afd 0x1a462bc857d03d2 0x1c041bd844f1165 0xdee1d386ff088e))))))) (q (q (q (q (q (q (w 0x4aa1d3c46d0999 0x18c4009412b8782 0x1441b85da8c63 0x6b400945db8636) (w 0x1f9e1e98322835b 0xc8a3e7c7cf0355 0x112435f403f807e 0xfc420848378d76)) (q (w 0x22ce1b384389163 0x15e245cc36d0749 0x7a42be48bb8976 0x211c14548bd8af2) (w 0x1d841f88738917f 0x164a460c5870b1a 0xfc421948c385aa 0x16fe2af85be918b))) (q (q (w 0x176a463c55b0b5d 0x126a1aec35906ba 0x14ea2edc34f0696 0x87c2c848c988ea) (w 0x1641bb48cb8b2a 0xc321bbc4370866 0x64c1ef48cd8b6a 0xc7c23188cf88ce)) (q (w 0xecc1cc48d18642 0x42c21648d38a06 0x8cc24f852491ab 0x1f9e1e687e691af) (w 0x15d246cc3b508c1 0xdd246dc4a1083e 0x105246ec32307ce 0x16445248df866a)))) (q (q (q (w 0x23863b48310914b 0xd8c471c4f109b1 0x239e1d9851291cb 0x1b1a474c4ef0371) (w 0x23b62d888eb89d6 0x1dda477c4a111cd 0x18ca478c5af09d6 0x163447848f382d2)) (q (w 0x23d628485ae91e3 0x23c435a48f78d86 0x23e617b864e91e3 0x23f62ca88fb8882) (w 0x18ca2f1c5e30635 0x153429d48ff81f2 0x1042481c4751203 0x152429f89058532))) (q (q (w 0x19ac22788f0920f 0x24263c486c691e3 0x1b0c2ae82ff11e1 0x23c6365841101ca) (w 0x1ddc485c4a10ee5 0x374319490d8d8e 0x23c648388f0921f 0x97c45e88e90d21)) (q (w 0x23a43d7857c91d3 0x152429f8411015a 0x241e48686c291d3 0x1b0c2b288bf0d65) (w 0x104406382510d66 0x24361d7845e917f 0x1b2c2a688bf0a7d 0x1af4478868711d2))))) (q (q (q (q (w 0x23a628d8578917f 0x1ad2477c50911dd 0x80c13348f18f22 0x244e19e840c9223) (w 0x16ba45fc433117d 0x134448049158eee 0x242436148bf917e 0x2426081866a9203)) (q (w 0xa620680290821 0x245e1d480250749 0xeb248cc3af08b5 0x240c45f491b8042) (w 0x11d42758690917f 0x23b436585490a76 0xa448948bf917e 0x1854040866a91db))) (q (q (w 0x244e0b6845e9207 0x22fc48ec4f10645 0x247e0b7866a917f 0xc8a473c5b711cd) (w 0x22fe45f84f107d2 0xc8c490c38b08c5 0xd5c214492387d2 0x17842f78602924b)) (q (w 0x116a301c31b0a8a 0x76c2bf49278766 0x14f2494c4b1092e 0x70c24b428f851e) (w 0x15a4289492b8962 0x24be19c849c925b 0x1e5624a87950939 0xc3a498c10b059d)))) (q (q (q (w 0x12a42bc49338ed2 0x24de2a38590926b 0x34c479c8f30cd5 0x37e343801301be) (w 0x24da49cc1810d6d 0xd9c219493b917e 0xb4249fc6bd127b 0x60430a49418216)) (q (w 0x251649c86149287 0xc6a4a3c0310131 0x1dc43b945e18bc2 0x22fc1b184d908da) (w 0x1e223b9c6cb0646 0x23b23c4c5b110be 0x1b2c25087770ee6 0x1dce36186c71276))) (q (q (w 0x12842ae85b10add 0x83e10784e68adf 0x144c28c841b082e 0x16c436086b90f12) (w 0x5fc35b47898942 0x5bc0c089029293 0x104406986329207 0xf34260494b883e)) (q (w 0xb542d988f0929b 0x1afc41b85970a12 0xe143f386bb09ba 0x1b2c260855d077a) (w 0xc8c36188bf126e 0x1bc1cc47738ee6 0x40c47c86b4929f 0x1bc1cd48f98216)))))) (q (q (q (q (q (w 0xc8c3b9893e92a3 0x24fe0b786b68ee7 0xf2c30a893908bd 0x163446a4953875e) (w 0x1dce2a6877291ab 0x16424aac0c10811 0x1dce3b98957917e 0x136c26c805b06e9)) (q (w 0x211c156890e92b3 0xc94483490f8d6e 0x256e2a68590920f 0x8124aec5090911) (w 0x16c2cb82d9042a 0x1fd423a854109b2 0x1a1e34388bf0ee6 0x1daa3b9c3350819))) (q (q (w 0x12a428f495f864a 0x258e15688cc92c3 0x1b2a480c9010d95 0x1dd24b2c9370b62) (w 0x11da4b3c3af0792 0x6840e54477834e 0x73e0d081ce8397 0x9aa23dc1a708f5)) (q (w 0x68c102426b834a 0x81e0d18206840b 0x9a20e6c1a10399 0x6943d74269834a) (w 0x21604280888f5f 0x1292044c19d03e9 0x120c2a241f588fe 0x12962dd878e8907)))) (q (q (q (w 0xd7a194c3130651 0x11fc253435f862a 0x13a624084e8894f 0x11c20cdc19b0379) (w 0x67c23941bd833e 0x11c6069881e833f 0x1dd2239c5b30b7d 0x69c41345458a02)) (q (w 0xd7618a835c8b7f 0x23623bac5bb08b9 0x16dc477478f88a2 0x209e2288950903f) (w 0x15b246cc5b311b5 0x1704002456d8b6a 0x17062e281aa800b 0x6aa2e2c5c70355))) (q (q (w 0x172c0d545c78b92 0xc6e2ee831a8357 0x173a2e4c6090bc9 0x182c2e245cb8c12) (w 0xc6e305831a8b8b 0x6aa2e3c6070b8d 0x17bc2f041ab8bfe 0x174e2ec85d28b9f)) (q (w 0x4a002c5d90009 0x6c400941a18342 0x69e0d380128363 0x4a0d1c1a30025) (w 0x6bc00941a5834a 0x17663498012835f 0x4a2eec6690025 0x1ab400945e18d42))))) (q (q (q (q (w 0x17be35480128bcb 0x4a2ffc64d0025 0x1a9400946078d62 0x4e30980128c13) (w 0x6e2005c00b0371 0x440dc400f801e 0x6e618c81bc8023 0x6e20cfc319033d)) (q (w 0x11f40cf41b988fa 0x6f622488d2833f 0x151223ec44f11a9 0x15c2df45458b62) (w 0x182e0b6878e8b7f 0x1642309c55d11b1 0x1a1c191864d8806 0xe142314669917e))) (q (q (w 0x22fc29b84d90d27 0x2062334c6870cd2 0x255a350c3a900a6 0xc941d246698cd2) (w 0x1aa644285128d4b 0x153433484770a75 0x16d435b46ad8646 0xc8c1f486ac8d63)) (q (w 0x3c00581a48d5b 0x221628285ae8f1f 0x157433486c50b12 0x23561dd846291a7) (w 0x234e469844d0d76 0x1ab246cc5890b5d 0x1b2c36186bd11a6 0x236e27a859091a7)))) (q (q (q (w 0x11dc29d89230b21 0x13d426048ef8cd2 0x23bc2a388d29247 0x2546183866a91a7) (w 0x25324abc35b085d 0x1b2c2d886c709ea 0x1ab447788d30a8e 0x1adc4b1863291a7)) (q (w 0xb6c09b81270316 0x2c4365859705ca 0x11a42a3815b0a82 0x10cc1b48387070a) (w 0xb6e23b84370a76 0xb6a477c3690871 0x1ab4469866907e2 0xf344b286c685b7))) (q (q (w 0x151c29d46ad8716 0x14f4201854091a7 0x258e28388d8929b 0x16ba4b2c8250b5d) (w 0x1541bc49698a0e 0x3a24b5c3ab074a 0xa4077829910ee 0x29e05384670822)) (q (w 0x1022077c3250729 0xc32053c53f014e 0x29c191496d855a 0x13f2053c3230a9a) (w 0x25c62ca896f843e 0xfa405349738b22 0x54421b40a78646 0x25de4b486c492eb)))))))) (q (q (q (q (q (q (q (w 0x1dca4bcc5491269 0xedc4a7497b87d2 0x25f60c98468929f 0x2366362882511b1) (w 0x20624bfc55f0b5d 0x260600780110016 0x1ada4c1c4e3074d 0xb94233815b1266)) (q (w 0xe2c1e685970d8e 0x165a053c0a7079e 0x29c23149339086 0x26162c585ae814f) (w 0x261e07080e71031 0x10ca4c4c33b1031 0xcec20a498b870a 0x15343348972931b))) (q (q (w 0x1ac436546698646 0xc8c3348979131f 0x1ada334c2db014e 0x264e05389918b72) (w 0x264c36384a90fd5 0x1ab416d86b10d96 0x14b2053c0a70cd2 0x16142d742db88de)) (q (w 0x10b2356c55b0cd3 0x138c29146b19212 0x242618686b68fd7 0x16ba4c9c4e30a25) (w 0x265e35d89958a06 0x265a4ccc4030b29 0x29c36485850ab6 0x32c43949978d8e)))) (q (q (q (w 0x24563b989149337 0x222e201888b0b29 0x156c35b8769122a 0x119c0ad86c70b0a) (w 0xc8c4cb84630792 0x245605386c90d96 0xa7c48782ad11fd 0x231c36548ff8d6e)) (q (w 0x265e4218594918f 0x17da4cec5430a59 0x13ac4ac45f78b9e 0x268618386b2933f) (w 0xc2c10183570f69 0xc9406e8819072e 0x1034208802908e2 0x1bc2d785070d8a))) (q (q (w 0x17da3dac18b0cd6 0x15c41cb81f506b2 0x19ac03783110472 0x23b4192848510ee) (w 0x1ae4360840d0822 0x1b242ad832307f6 0x223435d850b014e 0x118c1ec8615075e)) (q (w 0x21dc09e819683eb 0x7d42a184090b2a 0x1adc156815b0822 0xf6430a87b50c66) (w 0x223435d8463075e 0x29c364855b0b0a 0x31c076413d8646 0x219436240ed8822))))) (q (q (q (q (w 0x1ed420185af0a0e 0x18541d7888d0d76 0x265a0fac46307b2 0x56c09e83598806) (w 0x16140fa8633055a 0x1b2419186b70ab6 0xd64076413d814e 0xab409e802f0842)) (q (w 0x185435b81f50c66 0x156c191846307b2 0x56c05386c90b0a 0xbe365891508ce) (w 0x1332076c0551031 0x160c4b2413d88de 0x2ac40c41f58d8a 0x1641acc4110052))) (q (q (w 0xf9c210c433086e 0x1b1a3dac3230bef 0x1ed435e4915932a 0x259c231402f805e) (w 0x1aec44686c70b5a 0x21dc20947b5889a 0x1aec3da86c3066a 0x1af4227866b089a)) (q (w 0x1b2c191802f0bee 0x141c1ad8394805f 0x259e13d89808f6b 0x15f42c8859509e6) (w 0xbc4cbc551117a 0x23a44b749a38646 0x118c2a885910b2a 0xbe4d18323005e)))) (q (q (q (w 0x16424d1c55112e5 0xf8c20849a58aa2 0x238647086b6934f 0x156c4d4c5851329) (w 0x26b614085969357 0x10a24d7c2810ab1 0x26bc2cb49b18b0a 0x22fc4b749af8b22)) (q (w 0xc8c2a685910b2a 0x26ce252866a92df 0x157c35983070d6e 0x1b2c36383b3132a) (w 0x250c18749b58d76 0x148428f823307a2 0xbec10284da9287 0x165c327853711f6))) (q (q (w 0x1ada4dbc4410b22 0x13d42cb82e51286 0x260425689429373 0x153c17282fb0d6e) (w 0x193c27a85910b2e 0x260c29d49438882 0xc8c2a683e90b22 0x8644c049839286)) (q (w 0xebc28f8523095a 0x153c2cb89bb88b6 0x164a4dec4f511b6 0x11b412d88831376) (w 0x15341f4853b0a7e 0x1acc4c189bd0646 0x25a42ae855f0d86 0x220e364850706b6)))))) (q (q (q (q (q (w 0x26dc29b836b09b1 0x14dc43249b78b22 0x26f649284d89377 0xfa419189b71376) (w 0x1b1445f868707c6 0x26d436486cb1106 0x165a441c6bd0d76 0x26243ca48fb91f6)) (q (w 0x22fc3fa84750406 0x1b1a4c4c68707ea 0x153c4c049b5924e 0x130428f8865095a) (w 0x136426d838503f6 0x26ec0fdc8bf12b2 0x1a1c47d89b51377 0x162435a86c5117e))) (q (q (w 0x1af435d88830b1a 0x92c1ee48838d92 0x26d625685210a3e 0x26fe214839308b5) (w 0x5c19449c18b5e 0x140c1cc876b002f 0x26ac36549c38766 0x231e2c288c69357)) (q (w 0xc8417d89b51301 0x26bc2cb89b58aae 0x1b0c36284eb10ca 0x1b1c46385090a0e) (w 0x1afc220864f1356 0x26fa4e2c5290d76 0x36431949bf8b0a 0x19ac35b817f0822)))) (q (q (q (w 0x26fc1f1845d127e 0x1afc4e289bf918e 0x1af435f88830d76 0xb9447f89089107) (w 0x16444d78597080e 0x1b1c36284eb0d96 0x115c46385030a0e 0x36420849098a52)) (q (w 0x23fc1418592938b 0x1adc187831105ca 0x8cc12582491302 0xebc1da85230c2a) (w 0x25429048ff88be 0x13640ac848f0a3e 0x10a4215835701fe 0xf8c35b81810c2a))) (q (q (w 0x19ac06c89c50826 0x13ac35e8585127e 0x10ae47c8596812b 0xf8c21589c50cd5) (w 0x23fa215c429085a 0x1b1c36284eb012a 0x142428185070d86 0x1af435d89090d5a)) (q (w 0x256365841f0c66 0xecc271892d0b5d 0x11d41f189bc91f3 0xd6c21548ff8d0e) (w 0x1b0c215c8ff0d8a 0x23e447fc5af0aba 0x242620f86330d7a 0x15341f483a70a75))))) (q (q (q (q (w 0x13d4362832306b6 0x1b1c47f84e3117e 0x18cc35e86bb1212 0x1e2436143a7883e) (w 0x1b2c36389890766 0xc8c1be88bf0d76 0x26ec362868707d2 0x162435a86c50d0e)) (q (w 0x1b2c35e83a70b1a 0x165a1d3c0950d92 0x23fe29187898432 0x13641b58385040a) (w 0x22fc4ac81fb09b6 0x1b0c36386c508ea 0x1aec28485030a0e 0x16bc2ae89c29213))) (q (q (w 0x1b142c4892d86b6 0x1a1a4ddc41b117e 0x25be364896f136e 0x16344b7892d0d89) (w 0x1b1c4dd88fb0d6a 0x10fc18d85e70d92 0x106c20b86b90d82 0x15341f48954925b)) (q (w 0x243c0f580fc92ab 0xb94186829f1372 0xbec2c8854f1302 0x193c27a85970d6e) (w 0x24b44aa83230882 0xe9c22b84410c9e 0x18cc04a86c91212 0x1b2c35f8883083e)))) (q (q (q (w 0x270a04ac6bd0d76 0x144a1d3c31b0bce 0x25da1d3c3a70946 0x179c00b44a389d6) (w 0x115418d8399072a 0x5fc31948838836 0x24b61f1840c921f 0x2bc1fc496f864a)) (q (w 0xcc44dbc413081a 0xc7c4ac84791373 0x114c04a84eb063a 0x26f625584949377) (w 0xe444dd49c38662 0x56c22f49bb884a 0x141c36285291376 0x624358864e9377))) (q (q (w 0x18542558095031e 0xebc1c983b50a3e 0x114c1c884eb1376 0x1b0c4d586c7084a) (w 0x231c28386c50a12 0x1ac6365841f0c66 0x9c4ddc0dd0395 0x1ac635889be938f)) (q (w 0x16442cb831f1369 0x1b0c36284eb135e 0x193c46385090a0e 0x26ac36386b10882) (w 0x1ac622983910a52 0x23e2463c3310929 0x10ac31948f98a06 0x1ac436486cb083e))))))) (q (q (q (q (q (q (w 0x26ae19884128857 0x1b0c35980dd0856 0x23e448a855d0abe 0x1b1c365841f0c66) (w 0x26d618e895891f3 0x147a4dfc4751385 0x1b0a4e4c34d0696 0x16bc2848909137e)) (q (w 0x1b1447c84250722 0x242635886c912d2 0x272e291834f0a41 0x22fa4e6c0d90825) (w 0xfa420849cf937e 0x37427a832313a3 0x37436186c91356 0xcec0e4849c93a7))) (q (q (w 0x1a1c1b583f51032 0x11d44df84d912b2 0x274c21586c293ab 0x24242ae855f0d66) (w 0x1b2c20f863311f2 0x5c1ca442b8d62 0x272420940178732 0x1acc06e89d30856)) (q (w 0x1ac4484855d0abe 0x23e4365841f0c66 0x23e619d85fc8857 0xc8a484c42b124d) (w 0x2424475492789ea 0x11d436148eb92ee 0x1a1c18e895911ea 0xf8c36484250722)))) (q (q (q (w 0x1ac447589771382 0x273c4ea48eb8856 0x254649f89509213 0x27062af86b308ba) (w 0x10ae365842b11d6 0x128e4ca84a30d8d 0x1b14475c47509b1 0x1b0c441835706b6)) (q (w 0x10f421f86b90d82 0x12b4420852093a7 0xbe435b898111ee 0x1b1c2cb82e505f6) (w 0x110432784a3132a 0x264a251c42b08ae 0x1b2436389d308aa 0x1b141ad88829083))) (q (q (w 0x1b0c35988411212 0x16a42ae855f0ad2 0xe4435c86c10946 0x1ac436484250d96) (w 0x128e215843d087e 0x260a2b4c3e90a75 0xd6c266846d1386 0x210627189cf0d8a)) (q (w 0x220e19881c30935 0x267a2b4c54d0ad1 0x16bc28386c508ea 0x10941c886c31286) (w 0x1ac44ca86c70d92 0x104a47bc8f50856 0x16a4420490981ba 0x23dc2ae86c30856))))) (q (q (q (q (w 0x210635886c90d96 0x220a4c1c3310935 0x15344c08323095a 0x165c2c882fb05f2) (w 0x110432789431082 0x1b0c35886c90856 0x23dc2af86b30aba 0xecc00b48418d96)) (q (w 0x1ae4360831b0bce 0x220e2a7853c8bcf 0x12cc4c0894384b6 0x1b1423a878709e6) (w 0xcfc19885e706b6 0xe9a2f3c6c30d92 0x179c45f86c506b6 0x1b2435c86c109c6))) (q (q (w 0x10ac21e843f0d62 0x157c359855d0b52 0x1b1c1d986cb11ee 0x12cc24d43a79082) (w 0xbec17c89810386 0x70e2cb86c30662 0x114c04a815b08c1 0xecc1d381c3084a)) (q (w 0x157c35988410d8e 0x193c25188f70aba 0x1b2c1c8842b0882 0x70e0bc86b6812b) (w 0x1a1a1d3c2f91301 0x1362215c3f1137e 0x26ba251c4ed06ce 0x10ac2f3c4eb0bee)))) (q (q (q (w 0x141c36186c70d8a 0x25435e85090a06 0xfcc08c88188857 0x23ca358c4330872) (w 0x37e06f80e301b6 0x2632215c42b0b5d 0xfc4210484181ce 0x10ac2ad86c90843)) (q (w 0x25604a86bd0d96 0x144c28c8383041d 0xdfc266420f8942 0x170c2fc442b8706) (w 0x23ce0b7830c8bf3 0x23de34383310819 0x22824c6c061028d 0xdcc21c48a18232))) (q (q (w 0x1ec0ac49bf824a 0x193c30a80d50222 0x25240bc81810c66 0x273e35b866b02b6) (w 0x274e21c805709c1 0x275624e834d092d 0x118216bc2d70b2d 0xa7c18649d78766)) (q (w 0x14dc4da81fa93b3 0x26ca0fdc4eb10ca 0x1adc2c386b50606 0x1b142f386c70766) (w 0x26ce04a86c90b06 0x206406d80ef081d 0x10dc219812306ae 0x26fc2f386c70766)))))) (q (q (q (q (q (w 0x26d619d8412881f 0x26bc1d985a51325 0x36c4da86c30942 0x103c1f983e71032) (w 0x1b1c4d9841f0c66 0x1ad436289bf0bce 0x1b2c36485870b06 0x103e21080950b4a)) (q (w 0x179e27589c90819 0x26ce22d843d041d 0x1adc42381630619 0x165c17282f70c9e) (w 0x19ac40f84e3108f 0x104431989c501ba 0x1b1c1d989b3083e 0x23dc19f85e70d86))) (q (q (w 0x1af435c86c10d0e 0x116a19fc6c90d8a 0xecc2c686b511f6 0x374423866a8bcf) (w 0x241c209484781b2 0x18cc2f8819f108e 0x106c20b841f0b9e 0x22fc191837d0bce)) (q (w 0xfa435c86c11312 0x169419f81fb0d8e 0x1b242c486c50d96 0x1af42c686b50b0a) (w 0x67e1c88095081e 0x153c20bc25f0a79 0x256425984f31302 0xc7423a83310f0e)))) (q (q (q (w 0x164429b89588967 0x12cc361881f09c6 0x7ec363819f063a 0x16943658391067e) (w 0x1614364858d0d6a 0x103c35e85890d8a 0x34c40c4095812a 0xf34017419f81b6)) (q (w 0x26da0fdc46307a6 0x26e219fc31f0696 0x31c4d3440f863e 0xe2c19089ae8967) (w 0x13c427a81f48b9f 0x1b2c364855b135e 0x13d44d741f58642 0x1afc0fa802e8bcf))) (q (q (w 0x140c44c41f5812a 0xebc18f89af09c6 0x118c1ea81fb0d8e 0x7d604a86bf03ea) (w 0x17c604a81fb0d7d 0x245240fc42103e9 0xd6c1cc48478be2 0x185433586c500de)) (q (w 0xd3c1ea80e50f0e 0xcc42318413075e 0x15742af86c30d66 0x7d405386cb108e) (w 0x1b1c28180950d7e 0x207e40f86bd0be2 0x1b143c385450d85 0xd3c1ea834b0b12))))) (q (q (q (q (w 0x108423186bd075e 0x25435f80a70d96 0x207c2f886c703ea 0x29e18186b4812b) (w 0x7d62e385d10111 0x16ba2e3c0e31369 0x17c636185d18ac2 0x1b1c40fc3b308bd)) (q (w 0x1b0c2b088f4908f 0x23d60f0857e9133 0x14842a982191302 0x13ac43284a90b2e) (w 0x158c48ac915120f 0x25433583070d66 0x26824c4c6c91132 0x1b1428385af0ac6))) (q (q (w 0x26264c486c90cd6 0x1f5a015c02b0395 0x10dc21c83e306ae 0x125c01584948faf) (w 0x26242c380a68057 0xaa053c6c90cd6 0x125c494857f0526 0x268627684d89313)) (q (w 0x12524d3c0570409 0x12bc46349b3895e 0x26e607389b4918f 0x13841f980571031) (w 0xc8c1b384330872 0xcc445749db918e 0xd9c1b983231032 0xb8617089a6915f)))) (q (q (q (w 0x26024d3c4ed0a3d 0x9c24d49dd83c2 0xc8c4da833b095e 0x165a457c367115e) (w 0x278627989df9052 0x104a48ac9150129 0xcc42bf89e3852a 0x16fc2788323095e)) (q (w 0x1ac417f83f3024e 0x26e4219843913b6 0x24542b186b3115e 0x2540a686c9132e) (w 0x278417084e0922b 0x1b2448a889885c3 0x10da44cc6bd014e 0x276e1f98915822a))) (q (q (w 0x1ac635883691032 0x9c0ed82970395 0x25da24cc4130932 0x12a44c449779132) (w 0x10dc1b4835893cb 0x96441c49e78866 0x131c039853304aa 0xecc283876b0736)) (q (w 0x10c04b44c789ca 0xc9420980dd0332 0x1da435a823b098e 0x260410e82f50d6e) (w 0x16442cb85430aa6 0x144c28c84e30466 0x53434286b90d82 0x1afc1d980950a0e))))))))) (q (q (q (q (q (q (q (q (w 0x1141b4843900a2 0x279c1f183f31032 0x12bc25883230d62 0x2544dc85f7093e) (w 0x1acc4f286c71312 0x25dc2b085630d86 0x11ec36280a70d92 0x10e35e80951132)) (q (w 0x29e2a982b10af5 0x165a0ccc36711c5 0x131e279821d85ea 0xbc62a982f10b29) (w 0x26fc21c81231031 0x76c24d88af0676 0xbc44c084b10afe 0x48e04a8997098e))) (q (q (w 0x13c42cb82dd09bd 0x9aa16ec3671166 0x137e21b82e307e6 0x135426f843106b1) (w 0x1ad42c186c5137e 0x10e21acc6c90b0e 0x163c1ac42e185c2 0x165c16a84da86b3)) (q (w 0x161c35a82e106b2 0xacc36485830d8a 0xb7419184bb0afe 0xbc44c085f7117a) (w 0x48c23c8095098e 0x161c35a85830d8a 0x10e02186bd0d92 0x48e45984f105ad)))) (q (q (q (w 0x1acc20980dd032d 0x16bc4138563064a 0x10e409b81510cd6 0xe2c1c286150b2e) (w 0xebc23386c9079e 0x7ec363850308c6 0xb6a16ac0430d7a 0x150c24c86c30ac2)) (q (w 0xd2c1f185790afe 0xb540178377069e 0x118c44c86c508f6 0x10c04a86c90722) (w 0xa7c47042d58d7a 0xbc1a783d50afe 0x118c0ad86c70246 0x1ad4362846703f6))) (q (q (w 0x1b2416a85870b06 0x10e35e8043012a 0x1032091c6690d91 0x7ee1f1842712be) (w 0x117a16ac2b10af9 0xbec2cb42dd927e 0xd5c4d8435989e6 0x12664838094884f)) (q (w 0xe9e2ca88bd074d 0xcc419184f11265 0x1adc319849b02fe 0x15fc14f82b903b6) (w 0xe9c2a989810962 0x11044cb864f06b2 0x1b244d48042874f 0x137e24c84c78d8e))))) (q (q (q (q (w 0xb7618382dd0cd5 0x12c4299c2b30afd 0x158c16e86b28af7 0x1b1c1d983a709be) (w 0x1afc36480430932 0x23d429042dd812a 0x17421d3c4eb096e 0x142436480430b0a)) (q (w 0x260216ec2dd0d86 0x243c35b44998aa6 0xc7c190802e89bf 0x142428188048ba3) (w 0x1b0c24784d88d63 0x13c434985af0ac2 0x1614358834d005e 0x10c21289b70d92))) (q (q (w 0x1ac604a82dd0ba2 0x1ac426387e70f65 0x277a263c2dd0ba2 0xbc4c087c309e2) (w 0x1acc207857b052a 0x131c2b085630d86 0x1ac42bc857f0aa6 0x1b2404a82dd0ba2)) (q (w 0x25a2017c043084a 0x10c36286c90b0a 0xbec4c042dd805e 0x141c4c944c785f2) (w 0x165c36383b30d8a 0x127c220864f098e 0x158436184b10952 0x7ec21446b18d92)))) (q (q (q (w 0x12a436386b1085a 0x161416e85610d86 0xbc362835b0d92 0x7ee04a86bf0086) (w 0x1254077c3af01dd 0x13ec2cb44298a3e 0x260420783230d63 0x15442a9857b098e)) (q (w 0x158c2bc86c30d66 0x110432782dd0ac2 0x1afc02184250d92 0x10a2402c1fb012a) (w 0x154c2bd898109f6 0x211c2bc85510646 0xad431986b702fe 0xb742b186b3081e))) (q (q (w 0x11ec36484250afe 0xbc362835b0a0e 0x7ec04a86bf0086 0x1b242c285f1100a) (w 0x10c01786c50a0e 0x118c07789b683f7 0x1b141ad8507084a 0x7ec2e88043005e)) (q (w 0x11041ac864e805f 0x3be3f389a68087 0x24ea0fdc54b05a9 0x5fc3ba42d5895e) (w 0x13e4124852685bb 0x1654263864e8853 0x70c32744f98882 0xadc26f457b898e)))))) (q (q (q (q (q (w 0x13bc4ee44df9302 0x164a2f8c51f0a4a 0x13d449b477589ee 0xfb61f688058646) (w 0x24dc2ca821f12cd 0xbc2a388bd0afa 0x11d4463402f812a 0x20e61a78462812b)) (q (w 0x1dda352c3570d49 0xd8c3e884791342 0x209425486c2908f 0x125244cc6c50a0a) (w 0xd8c19148af866a 0xeb403c882a91c3 0x127423d8371074a 0x261c2be8935052e))) (q (q (w 0xcd44db84130806 0x158c36186b30ee6 0x81247ac6c90ac2 0x11bc2444907842e) (w 0xe943e883250d86 0x12602482d0921f 0x55c0cf898701d1 0x104c1d583eb0042)) (q (w 0x1dcc20783350646 0xcdc3cb84129267 0x24ee2a886908f2f 0x136427884eb0646) (w 0xe943e8832b08f2 0x24ee18f893a92bf 0x84c2a888c30409 0x148c25a84db0646)))) (q (q (q (w 0x11e43bb87b309d6 0x211c4af83711266 0x141445786c2908f 0x2266362847b1132) (w 0xbc35d8123108e 0x1e41d64847884a 0x24ce20183229187 0x1aec21288f50245)) (q (w 0xe7c4714123805e 0x238e19f89b70646 0x12c420989c70939 0x20624b3c335115e) (w 0xeb24b4c07f00f2 0x24d44158969124a 0xf8c4db840307d6 0x16142128773066a))) (q (q (w 0x254c35d49258d92 0x211c4928777005e 0x1afc01786bb11ea 0x164a091c123084a) (w 0x211e26f857b09e6 0x18cc1d289491219 0x104c40c80dd06de 0x1dcc19a89b907e6)) (q (w 0x15842b186c30d66 0x19aa492c02f0d76 0x25a40ab86151226 0xdb41d283ad075e) (w 0x243a489c02f0d76 0x127c4a48361121a 0x231c45786330646 0x1b1423d889912ce))))) (q (q (q (q (w 0xfcc1f384131226 0x1b244928773066a 0x1e4a44cc02f0d76 0xa4c0e5490f8806) (w 0xeb42bf802303b6 0xa4e19685db095e 0x1afa4b3c9a30645 0x226609186bd1132)) (q (w 0x11724bbc36d05c1 0x11e44bb498981be 0x268e4d283229327 0x1b142c189251109) (w 0x1af436189930d92 0x48c44c802f0d76 0x3b41d541238d7e 0x3b619a87d10f2e))) (q (q (w 0x1b0a334c7770cd1 0x2bc2094899910a 0x3b63b9833501da 0x26ba492c02f0d76) (w 0xeb24c9c32309e2 0x20ac1f58969084e 0x1dcc19a83e3136e 0x1aec49286bd0d92)) (q (w 0x37c2094427805e 0x156c213866881bf 0x1af436481230d96 0x269e2018864884f) (w 0x1aec19a8773136e 0xcac4db49a9805e 0x14c1d449b1863e 0x271e1b884e1137f)))) (q (q (q (w 0xfac208894b1311 0x13b419189c71032 0x1aec36587970982 0x26c44a98479005e) (w 0x109c01786bb1352 0x244a213c1230d7e 0xcd43b9841307e6 0xb82489c02f0d76)) (q (w 0x1aec1b6891308f2 0xb8621386bf005e 0x26dc1f589691055 0x18ca213c3350ee6) (w 0x67e20f8413033e 0x2062489c3631341 0x1afa4a5c9c70f2e 0x249649283af08b6))) (q (q (w 0x104c31980071375 0x24944a9c41f033e 0xcd4457849d03be 0x11ec09186cb0d7e) (w 0x249601786bb05c2 0x37a05ec0bd016d 0x226206fc3a506de 0x1b142c186cb0ab6)) (q (w 0x48c17089250d92 0x8dc11d85c28247 0x2496195868685c3 0x206434383ef0645) (w 0x1ada4c4c339065a 0xd8c475491f923e 0x2542b488bf0646 0x22f4423409588ea))))))) (q (q (q (q (q (q (w 0x211e2a3845d0afa 0xefc1e2897b0645 0x268649c80ed0c2a 0x164c4b482210131) (w 0x137c2bd835307ea 0x15e445e86910a76 0x3b430a84770afa 0x116c0ad83af0772)) (q (w 0x1b1c01786bb08ba 0x48c36588470a8e 0xc0c48f42218d7e 0xd844b8893689bf) (w 0x246406f457b8a8e 0x252a06fc6bd08ba 0x1e1c3ca83f5069e 0x211e19a847511ee))) (q (q (w 0x16242d789c10d7d 0x211c362882501be 0x8842b386bf066a 0x37e01786bb0246) (w 0x19ac0b189150c9d 0x2064b4808107ee 0x1ddc22e84df11e1 0x1b12478c6c30aba)) (q (w 0xea435a836d130a 0xee430a808109be 0x1aec22e845b075e 0x15743bb86c7005e) (w 0x37c47886bd0d86 0x20609186bf0442 0x3b41d789a108bd 0x20641b883a881bf)))) (q (q (q (w 0x384208422192d2 0x88430a445b87ea 0x23c61d783b90f2e 0x88247bc9250819) (w 0x25a41e283ab065e 0xd344f186b28443 0x15f436186910aca 0x105c4c0432f8af2)) (q (w 0x1ad449b84f309a2 0xdb435e85af0b1a 0xcbc1a6834f074a 0x1aec16a87770d22) (w 0x151c2bc88bd005e 0x1aea16ac6cb0246 0x48c35f802f01be 0x1acc148841281bf))) (q (q (w 0x11dc2b2834d0a7a 0x15f406f86c30d22 0x1b2c09185470af2 0x15ec1d2429185aa) (w 0xd3c4b285890d7a 0xa4406f8691069a 0x151c2bc82d50d8a 0x48c01786bb0d96)) (q (w 0x1acc19a890881bf 0xa462ae855f0d86 0x1d9c35e884711b1 0x107c3198291066a) (w 0xb5601786bb0ace 0x25a419183630f01 0xfd447885450442 0xbc35d88f707d2))))) (q (q (q (q (w 0x18cc14885ae8443 0x1ddc01786bb083e 0x108435e858905aa 0xb5436182210d8a) (w 0x1afc363808101be 0x221436240818246 0x8861b183a481bf 0x1a8216ac3bd1099)) (q (w 0xc8c26e83bd0f2e 0x23dc1fa83e9117e 0x105e1e188a8865f 0x17c22bdc3f50821) (w 0x152e2bc857f0a96 0x206425a8371065d 0x23dc1fa87970a96 0xcbe47b83e905aa))) (q (q (w 0x24da2a5c1e10a49 0x164a2f8c54711d2 0x2604350c5230432 0x14f4191827509ea) (w 0x15f419784770ad2 0x15e425a8935117a 0x48c36585f10a8e 0xcbe01786bb0102)) (q (w 0x8e40c80230939 0x1dcc07683e905a9 0xc74195896a8be3 0xfbc01183aa8f03) (w 0x244c4e383231312 0x8e260868708ea 0x1172426c27704d1 0xeac1d28055033e)))) (q (q (q (w 0x236601786bb1153 0x11dc478c5690645 0x130445f88f789ea 0xbc35d88d9066a) (w 0x8a46cc90d0ace 0xfd4438402389d6 0x1302438c3ab12d2 0x8c438833511ee)) (q (w 0x9dc2ca40238796 0x18cc011861491ef 0x159c46c89491272 0x22a2011c02f0d76) (w 0x1aec01183c30656 0x13ac4e548a9805e 0x243648186b691b3 0x22a419583c30756))) (q (q (w 0x1aec040832f0046 0x8e09186bf005e 0x10d2040c4a9115d 0x254a091c4150746) (w 0xcd4457849d095a 0x2452197c0810d96 0x23d436543f787ee 0x1dca454c6c90ab6)) (q (w 0x23d619a8413015e 0x1aec23083af01d9 0x126a48cc6bf005e 0x12b4290891f83b2) (w 0x24962758597098e 0x136426d83710409 0x252e275804311f6 0x1b0c23c866901be)))))) (q (q (q (q (q (w 0x22a436485851232 0x1aec01186bf0d7a 0xdc40cf40df805e 0x109c4cb83ad0d96) (w 0xcd407689b7124a 0x106c107419f8d7e 0xd8c4af420f88aa 0x265c4d8832311c6)) (q (w 0x1b1c3bb820f0d96 0x67c36184791296 0x10f435c86c1098a 0x1afc35e84410c9e) (w 0x67e01786bb0046 0x9c0e582970af9 0x104c201879503be 0x127424a832f136e))) (q (q (w 0x226419a8773081e 0x37c0cf86c508f6 0x161401786bb1152 0x37e35f86bd0d92) (w 0x179a0cfc5430a61 0xae42bf42978642 0x13e2213c4b1065f 0x26d2021c0430932)) (q (w 0xeb402888190042 0x1e4c1b683f30872 0x126601786bb066a 0x1f5440c80510759) (w 0x104c191802706c2 0x3b41a785f711ea 0x126423d88af093a 0xbc35d80df066a)))) (q (q (q (w 0x179e19689b28933 0x17de36285831109 0x37c01789770d75 0xc8a06fc49908f2) (w 0x37c2fb48858716 0x1b2424c86c30ac2 0x25604a884681bf 0xbc35d84751296)) (q (w 0x37c35f86bd0046 0x10c45d88be8933 0x15743658547126e 0x15bc36340438d7a) (w 0x150c2a384eb0d96 0x163435a88fd11f6 0x1b0c06f80230d7e 0x12e41e187b28adf))) (q (q (w 0x165c29b84c70d0e 0x193c4a584eb10ca 0x10c2d744b98882 0x1264361856f0eee) (w 0x8c06f86bd0972 0x10e01786bb0d7e 0x12662a388bd09f1 0x13022b7c55d0d96)) (q (w 0x1e0419184f5126e 0x16ba2fbc4770ad2 0x246436185050ade 0x162435f802301be) (w 0x10e35e80430d8a 0x15be2a185471201 0x72c2c881b309f9 0x176c457829b0a6e))))) (q (q (q (q (w 0xde41918007069e 0x1e52343c3e9070a 0xe2c49b85910a6e 0x25fc35943e187c2) (w 0x176c149829b0d96 0x1a1c1d6896907c2 0x3b43b988f50826 0x1b142c48825066a)) (q (w 0xbc35d80df012a 0x1aec06f85f10d7a 0xaac2e14095805e 0x150c0e886b70ae2) (w 0x13942cb8591098e 0x1284107851309c6 0x193c34286c70eee 0x1b0c2f184550882))) (q (q (w 0x10f436086b90836 0x3b601186bf087e 0x3b425c82d50bed 0x25431989550522) (w 0x1aec24c86cb083e 0x110432780df005e 0x10c35f80230d7a 0x10c21080de8087)) (q (w 0x19ac19a89cc8087 0x10c4a48633127e 0x25601786bb0d7e 0x1af445486690d91) (w 0x25604a802f0d76 0x27404c81e3098d 0x2294030814701bf 0xe2406f859681db)))) (q (q (q (w 0x20642388323070e 0xeac076832b066e 0x255419140df8752 0xcd443883bf078a) (w 0x1afc02189490c66 0x13f2076c02f0d76 0x16442ca88bf05f6 0xefc1e283230a9a)) (q (w 0x1104076864e83c7 0x27a076c0230d7e 0x145c35b82331206 0x164427c84e30076) (w 0x1ddc4a486330ade 0x115c0ad81e301da 0x8c220864f08b2 0xbc35d86bf0086))) (q (q (w 0x10c04a89450d8e 0x37a04ac6bf0d7a 0xf2c4a4863302b6 0x1af4220864f012a) (w 0x10c01786bb0046 0xbc35d890d0d7e 0x24e430a86bf0086 0x2062011c6bf0086)) (q (w 0x10e4068809586de 0x5bc0888159139e 0x25440ad86b70616 0x1aec4a4863309be) (w 0x1afc0218023005e 0x1aec35f8043121a 0x10c0e1864f005e 0xcac20640238d7e)))))))) (q (q (q (q (q (q (q (w 0x37e09584628087 0x8c01786bb0ba2 0xbe2a9857c8047 0x3b635f85bb0d6d) (w 0x1b1a0e1c02308c6 0x164a0f1c0231322 0x146c2c8420f8a9e 0x15e43f385510523)) (q (w 0x263c149c7e70aa2 0x8c07681e30386 0x3b6063828a8047 0x1e520e1c82f0819) (w 0x2bc0d041e388ea 0xcdc20942ab804e 0xf162c486dc877f 0xf8636e85070da5))) (q (q (w 0x9c2210c20109b9 0x75410683810802 0x1a2a098c1330262 0xfcc091410d821a) (w 0x83615686e28247 0xeb2138c47509c1 0xe0645b83370862 0xc3a086c10f0219)) (q (w 0x4240024401847a 0xf443ff4107820e 0x44007868a8213 0x142436944558016) (w 0x1166184866c88af 0x10e224cc0870759 0xbe42ca44b9913e 0x137e0e08496898f)))) (q (q (q (w 0x16ba272c38506f1 0x2940a544f98b76 0x86c2cb456f828e 0x77c0e645f18432) (w 0x185610c85228bef 0x21e2327c35b0859 0x1eac44246698116 0xeb2342c8b909b2)) (q (w 0x19a642d83370cd2 0x169c2d5885f0a59 0x1ad611982308d0f 0xeaa360c3e70865) (w 0x1a7203fc33700fe 0x1f5a361c0e101ce 0x1b162d385ab0b5a 0x103419b88ab0d39))) (q (q (w 0xe2c4e346c7886e 0xcdc195869d0646 0x1b2e42e885b09b2 0xeb401080530d39) (w 0x11e427086cb0d0a 0x1e4c1f983f107ce 0x14e3d3885b10ba 0x1a72342c27904d5)) (q (w 0xeb433487a58f4a 0x1e9c1f9885b0faf 0x20be4ce85788fff 0x6cc10c81cd0461) (w 0xc142a981cd85fa 0xe2c2c889af0b2e 0x49408c8879114a 0xc8c21c805700a2))))) (q (q (q (q (w 0x1ffc19b832b0d3a 0xfc41f9848510b6 0x21fa3ffc7a707ce 0xfc440e86810d8a) (w 0x1ffc218848500a6 0x202c36340538f4e 0x14c362c7a710b6 0x1b1e11e851880a7)) (q (w 0x19a434e808710f1 0x14c33d8335075a 0x1e9c36283f310b6 0xc8c15589d48cd3) (w 0x21741b0836f08f6 0xfc41f384130cd2 0x19ec19a87a70d8a 0x104a029c85b00a6))) (q (q (w 0x2082334c40d0556 0x1eb23ffc1b30482 0x1f523d6c3a5082e 0xeb4010869d00a2) (w 0x1e9c36283f30826 0xf8c343484790b6 0x1e9c36283f10e8a 0x1b2c40e80530896)) (q (w 0x211c19a881b08f2 0xfc41f9885b0716 0x1e9c36283e70646 0x1e5c3d283a88d0f) (w 0x1b141f9885b0d0e 0xcac3eb46878f4e 0x1b141f9885b0d0e 0xc0443c46878f4e)))) (q (q (q (w 0xf8c2d385ab10ea 0x104c36188690e8a 0x19a42ed881b103a 0xf9c1b083230656) (w 0x14c225885b06de 0x21743d386c507e2 0xdbc34e87970d0e 0x1b141f9885b0d0e)) (q (w 0xe141ee40538f4e 0x112e152828a86c3 0x9a2343c0ad0349 0x150429d869d84f2) (w 0x139627283aa8d87 0x1502362c3f10a81 0x1b2e1f8853b04f2 0xfc436582690a81))) (q (q (w 0x112e2d5844a8d97 0x14c08f811d110d 0xc2402947a5906a 0x12740ef81ca8f4f) (w 0xcd420941cb892a 0x206e3d386bc8faf 0x10423bdc1750ef5 0x101407c481d8166)) (q (w 0x111c35f4835938a 0x20f240dc7a71036 0xdb421c483d823e 0x216e3d386be908f) (w 0x10e242ec0250825 0x241c26c486980aa 0x554029487189c2 0xfcc434869682ab)))))) (q (q (q (q (q (w 0x216c22481551036 0x55440d843710ba 0x12720aac05302ae 0x214029485d866a) (w 0x55e0ab8052810b 0x48a042c08502a9 0x55440d8085023a 0x312042c15700a6)) (q (w 0x18c44e280f907ce 0x218a091c29f054a 0x17fc0d8812302f2 0x3f2091c68b0d1e) (w 0xa9431d8413003e 0x19640bc8863053e 0x48c1c0884b0dd2 0xc0c183885b0892))) (q (q (w 0x206c0ac811f0222 0x7e029808506f6 0x20641b7811f0871 0xcc4191412381c6) (w 0x55e1f8843682ab 0x1ba422582571092 0x212c31d830306f6 0x36407181230f4a)) (q (w 0x14c00f80c701ca 0x216c224881b0f4e 0x4742e68158803f 0x206c0298085003e) (w 0x21619a81ca803f 0x14a091c30f06f5 0x14a1c0c01f02a2 0x25200fc01f02a6)))) (q (q (q (w 0x1af421b843907e6 0x7c35f8447077e 0x20da00fc3810f4e 0x1e6200fc01f0f4e) (w 0x9ec15d4053823a 0x10da04ac57d117a 0x12a424b411d9332 0x169c2d582da8703)) (q (w 0x112e25a851e888f 0x164a35fc2d30b29 0x9d43c784f305ea 0x2d42be88bd0f5e) (w 0x1e962a3853d0a76 0x1e9e26d838709c1 0x140c2dc83b70d8d 0x20661db88268d8f))) (q (q (w 0x186a40dc5b713ad 0x20de380867102da 0x198a424c50311cd 0x212e37a867f0202) (w 0x179242dc4ef09b5 0x1a3a431c00f0016 0x21d6008800f0016 0x44005800f0bb9)) (q (w 0x3c00887ca90f3 0x11d424e487f8016 0x226623a8496910f 0x136a44fc4f70ffd) (w 0x22a60fb88a589e6 0x22de333841f0c59 0x194a45fc7e70a49 0x1482471c6ed0882))))) (q (q (q (q (w 0xfac19148e789d6 0x104401480e891f7 0xf3c1ea832291fb 0xd3c28d83da9203) (w 0x90443c451b8716 0x7dc42d4903848a 0x241e08c843890b7 0xc841ee490d86e6)) (q (w 0x92412588789233 0x249601e80f68497 0x219249cc5bb0621 0x148249fc4eb135a) (w 0x13dc30a49458952 0x252e27b85969293 0x49a4a8c44d0d59 0x254e219843700b2))) (q (q (w 0xb76229801f05b9 0x22f24afc7e708c5 0x9ec2ca49658aa2 0x164a4bbc55312e3) (w 0x25dc2be497f89d6 0x154c2c849858aa6 0x263e1eb83229313 0x10da3f0c7e10b5d)) (q (w 0x2419e49918236 0x1e924cbc3f9136e 0x19ea147c475051e 0x19fc3f1850111be) (w 0x177413287e091bf 0x19dc1b5858d089a 0x16c4278819911d6 0x1504488866f0d06)))) (q (q (q (w 0x125a132c4750f4e 0x9941ba436b8962 0x99619a8675084a 0x237c13284370ced) (w 0x70424b84ad0cfe 0x16c23a8879040a 0x1f8610a859684cb 0x98405880ad04ca)) (q (w 0x99626a8009016a 0x16c132833b0bb9 0x99416c859684cb 0xfd42ee426589aa) (w 0x16c13285410676 0xcc4478426588ea 0x99623a82650f4e 0x247416cc4750ad1))) (q (q (w 0x996198826511d6 0x21e427987b10fe9 0x1e9429e825b1256 0x99412dc4750a8e) (w 0x72c4a1887884cb 0x77c003820103fa 0x9943c38475093a 0x17740e3820483fb)) (q (w 0x14ec29e80b504be 0x11d424e81b70a9e 0x19aa0fec1fd04ca 0x77c0fe887903ee) (w 0x9943c38475093a 0xedc04d861083fb 0x1f8c28a85130466 0x21541b8804f0cea))))))) (q (q (q (q (q (q (w 0xd4c33581c70bba 0x19fc26185b1069e 0x127c12d84eb0d06 0x9943c3849d03be) (w 0x7f426d84e309c2 0x13cc43c425b88ea 0x12740ef826104bf 0x7f426d82650f0e)) (q (w 0x97a12dc25b08ea 0x136c12d853d0a9e 0x1e1c24e81df03fa 0x4b20fec47504ca) (w 0xa6c209425b80b2 0x9861b683a884bf 0x130a132c2fb0b31 0xc841ef429b869e))) (q (q (w 0xd344764515863e 0x4ac1d4434d881a 0x2b414c869c8b33 0x25341f484110a76) (w 0x1a760fe86808b63 0x1ec618e83790edd 0x17aa46fc23d0a2d 0x60433c45d38ba6)) (q (w 0x131a2f5c7a90c22 0x13c42cb47a98a9e 0x1b7c1d986d291e3 0x1ae027806a9223) (w 0x165a48ec1ef09b9 0x119c36b492b8716 0x119c00f494382da 0x267608082cc9333)))) (q (q (q (w 0x26861918557098d 0x1a2a4d4c5570645 0x25a2068c0d101aa 0x17ac41b40d58106) (w 0x34606b80d08bd7 0x1e3a06bc3d10851 0xf0c22544298022 0x112e2db881e8787)) (q (w 0x25423c7c451129d 0x16cc230481f8a0e 0x20be2b1882e906f 0x206a225c4490895) (w 0x11344b144498892 0x1e3e281878e9037 0x253e0038009024d 0x81a485c5011215))) (q (q (w 0x254626a805b042e 0x130a4b1c1730ca9 0x812261c49713aa 0x25a626d84d900b6) (w 0x17722fcc5f9094d 0x181a4d6c08b010e 0x26ce005800f0022 0x14824ddc4030821)) (q (w 0x440d349c189a6 0x6824e2c00b001e 0x11bc29a49c78022 0x175e0d585d6939b) (w 0xa24e7c34f097d 0x46c21c49d787e2 0x27761a7857e8237 0x18c24efc5010cf5))))) (q (q (q (q (w 0x278e005800f0022 0x279e21c80ff05a1 0x44007800b0c11 0x4400581a293d3) (w 0x3c005869693d7 0x40432d49ed8022 0xae254802a93df 0x27ba4f8c5870581)) (q (w 0x160c37949ef8216 0x15943ab49f38b0e 0x95c2b1828a93eb 0x27e62d985ae93ef) (w 0x3c008800b0f99 0x414085864a93f7 0x11342278674820b 0x5940b4862293fb))) (q (q (w 0x4400585e093ff 0x444314a01801e 0x280e1a5876690c7 0x118a502c4510739) (w 0x59c1864a078696 0x154c4004a09854a 0x179e2f383229417 0x1d8a126c1e10499)) (q (w 0x1042506c5b90b6a 0xb843024a0f815a 0xdcc2704a118906 0x24be0e3892e9427) (w 0x98200cc0190335 0x12e40d3419b8106 0xe0e1c184e6942b 0x6f2273c36d0971)))) (q (q (q (w 0xdbc15541bd86ae 0x28661b68916942f 0x286e03c836f0751 0xdaa50ec23310ad) (w 0xd8c26e436b8382 0x1332510c4ed143f 0xa1c1664a2386b6 0x289606785bc850f)) (q (w 0xa2a513c4ad11cd 0x151c2ca42c98592 0x28ae47883229453 0x14ba516c5b90621) (w 0x172c2e044c98992 0x28be0c884668b97 0x8c24cec2eb1339 0x150c4324a31838e))) (q (q (w 0xa1e143830c9467 0x11a251ac5030a2d 0x3345124a3787b2 0x23ce2dd88f2944b) (w 0x1e9251cc55105a9 0x13ac2cb4a3b88ea 0x28fe2a68594947b 0x148a520c2e51451)) (q (w 0xf644be4a4389d6 0x29160c5846692fb 0x291e1b689d310e1 0x108e18d85ed0845) (w 0x17b6109821b09b9 0x164a4c7c3d1131d 0x268a2c9c27f04f6 0x8544a54a498946)))))) (q (q (q (q (q (w 0x22261eb88889497 0x15c42ba83ff0905 0x12ac1eb85248907 0x293e1e889a2949b) (w 0x119a528c93b01bd 0x208c3a94a53832a 0xa9c18647a18f42 0x1d74283872c9047)) (q (w 0x295e153865094ab 0xa8e15182390621 0x203433f81fd13bd 0xbbe2eb82ee93bf) (w 0x7f640881fd101d 0x175e10f82191289 0x1caa52cc4ff0e71 0x10252dc50709fe))) (q (q (w 0x12c424d435386a6 0x2114106863494bb 0x211444d8638841b 0x226e00789ea908b) (w 0x27ae2a982b70af9 0x185a50fc4f1143d 0x137252fc62b054e 0x101c0624a6186e6)) (q (w 0x40c39c40a5814a 0x16f42fd40c58cc6 0x111422185e28bf7 0xabe2ea82ae8887) (w 0x1116328855f0ccd 0x51a2eac4a90afd 0x240964a6380ca 0xb941114a65800e)))) (q (q (q (w 0x299e08586cc8447 0x50a534c4f312cd 0x15442be4a6b80ce 0x29be2c3872c94db) (w 0x96a531c2fb14c5 0x51212dc38f0ade 0x14921c7c0bf05f2 0x156c396456f895a)) (q (w 0xc4c18a8a0494e3 0x96e12d814694e7 0x29d60bc81810c1d 0x1cba52bca570ccd) (w 0x26ca53bc6d3054e 0x17fa53cc455054e 0x29ee007800b0022 0x29f617d82f910e9))) (q (q (w 0x3c00580110bdd 0x1d3438d87ce94ff 0x58c32a47cf8d4e 0x2a06220865482c7) (w 0x226a541c5870dc9 0x2a1e0f28a858426 0x3c00885630bc9 0x19b2544c4550016)) (q (w 0x2a363408a8b8ac6 0x2a3e2b185610db5 0x27d654789f50dc1 0x27cc37b858b0eb9) (w 0x1bd445386f89523 0x157c36a4a938de2 0x162c3374a958e7a 0x162439e4a978cfa))))) (q (q (w 0x162c36e4a998ebe 0x161c3404a9b8d9a 0x19bc2c68676953b 0x1b342af86f8953f) (w 0x16142c686f69543 0x5bc0b486388b0b 0x1bac2c3873a9547 0x5fc3174aa58b0a)) (q (w 0x163431b4aa782de 0x157c3b14aa98c7a 0x16343664aab8dbe 0x107c3974aad8daa) (w 0xaaf8c76 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,807170154837666514924022087752),(12,1324114368224616471),(15,1835103),(17,1425502),(20,1720455),(21,75264524642109965081100456),(23,16711614645),(31,954875282531164297),(33,14094557385),(36,4501343356396132057099),(41,14698143891),(53,918845935957803149),(63,114363102011527),(64,1121528813870399695),(66,8523413689381267292294),(68,1342130966025822218),(74,1121530460318908568),(82,1103480875222524053),(83,136904768413877),(94,64383048328715367900954771),(98,8855419025868774957083),(104,716156463526002742),(106,113809252556943),(107,1085495067303846033),(111,15101231311),(118,680108418677530674),(119,8892389116998885998797),(130,711654509138894875),(131,123615100291544634567647238),(132,132504909906065),(134,6715331001493094449206),(141,120410080764061),(142,120410818969754),(145,576512983132667936),(148,981886983952629915),(149,123709286916303),(152,9135411188751258165245873797788206449078548275226),(158,36876480744838482845556810),(170,127007821758663),(171,16309248154),(177,702614872478982175),(204,129207784661197),(205,8670956117324985655441),(207,9039454100151123722290),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,14794739135668052885538),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,194620672491619),(222,914292853273387022),(225,7305460157222493249634),(229,8523413684433464967302),(230,38219138714800128892264596842663231622),(231,1035927981531652230),(241,74962367014719950362837190),(250,262473513392650549699564290058),(253,136905506611381),(254,1094487969752801310),(258,837765199746654346),(259,1053944578930204810),(262,1116992773347090489),(263,133606502006965),(270,15839223981),(272,1058460275534569670),(273,8707655931444491026493),(293,8892141388778314014750),(294,1080965627274182828),(295,1080963428250878096),(301,39216647955993635042601702099306913932),(303,13289054375),(304,1058466322915647630),(306,134156257697949),(307,1094477525801844870),(308,837769598330101906),(309,1089971177462849682),(312,1094503917571096746),(323,2596450522604940927565540666638362),(327,9187577560622870356153),(328,134156593733841),(329,136905372737745),(331,136355684163789),(333,1117024664621293736),(337,4722659247084745785361),(341,116009685147786),(343,118479157797546218477649944),(351,136351858475160),(352,4501523500931586908186),(356,37178822659503259197562902),(362,132505379938511),(363,15839223963),(364,133606435250389),(365,36876591452328371157786706),(366,436899747295928345),(368,123616834470152191827386402),(375,247606446115881701997610811420),(376,16711639221),(397,14499591248083033849922),(404,1468229558448218118),(407,136904768299161),(415,133055538405577),(422,128108541395150),(425,1049431081818857606),(428,15772000413),(430,2028466290842674116885172300431366),(431,12175328513094859710474),(432,8265082710607321956496),(437,1121523315976298665),(443,1053962723422486732),(445,778304),(448,1121528813870399654),(449,269902968788200383292715319340),(455,815239504021635225),(467,136905372819625),(479,13892763783),(481,1121528814205788361),(482,1053942376617959478),(496,1053955574717079606),(502,9187573055922657452232),(507,133605360902291),(512,4722875425365692776465),(519,133056410894537),(523,132505044336841),(528,1062978718233125003),(529,297135835857880420980431011864),(531,136904701190297),(532,98968060395688),(533,4501501008774590865485),(541,16711614569),(545,123314123386407213708361757),(546,1116992773615968284),(547,4280162597888548659282),(548,508960090113040416),(549,508960090381475872),(554,819754099772031030),(555,927841586246377526),(556,100067302621214),(557,16308953235),(568,14295441555),(569,544999333096251417),(571,15705358563),(572,16242229475),(573,16242262243),(574,414381198463688735),(577,921066079319194145931422793780),(581,531485236149411875),(582,36574359983911165934223398),(588,932356186829086859),(593,1085496717980950733),(594,436897547735801887),(595,13282196222757367775272),(601,679959),(604,14698496147),(608,9150670557827942711496),(609,9150666051479267508390),(611,16376045725),(612,302093037177474018723880124459),(623,1044962122311000233),(626,70730204160228680669446282),(627,129207314800787),(628,1639371844329504812),(636,4501537039220810170433),(650,1080981022584717456),(653,1067481219825541326),(665,136904768413865),(674,6420115522525302939728),(677,1085495067505270953),(692,16309305557),(694,2454451369739769748374696365522976),(695,1085494517749383337),(701,16308682899),(706,133053390217307),(713,15839207605),(716,1013426478284095630),(728,133605831123130),(734,14351864145614343323654),(735,1090000867430719627),(736,14315123789751604543522),(737,15089887040847405711394),(738,14499591230488700059682),(739,15503450247),(740,3187015),(741,10884029392041627942946),(742,120406859243667),(743,136355683901645),(744,123709353738368),(745,2711851),(746,136905372786872),(747,1121528813870096557),(748,80273610948675),(749,127007620407462),(750,711649014735487006),(751,8855139778499468304443),(752,1035908187906162790),(753,15052993570294320398402),(754,1089951383434608754),(755,9187519004480322003148),(757,123155906691105),(758,129206173704365),(759,1080944184179867760),(760,1450157),(763,1049465169229701254),(764,2434149150677748454006948261855266),(765,13466420430076284846086),(766,13288808583),(767,702641815480746012),(769,289712427268365160154757873716),(771,1116972981198831736),(772,1053922586415644778),(773,4722803380417313628177),(777,4464621029226963206169),(778,1085497266528559277),(792,684627416971264024),(806,15839437011),(807,36876185524866912287842330),(820,13288923274),(834,1103514961828012178),(835,98416425255046),(837,819735405792378934),(839,837749804301860922),(840,1121530463741853896),(841,15101173963),(843,927821796849270862),(845,981864992377716826),(846,1058472916629209118),(848,1099010816068944045),(850,114363101438023),(852,9002587630852354408528),(854,4722911481653858386011),(856,13758857389),(858,788223404419432497),(863,16376094899),(864,14698586314),(865,8966135548799832473746),(866,133605831172274),(867,508963937799643153),(869,8966135553747634798738),(947,16309248198),(948,95667176218673),(949,508960089509019718),(950,126457662546031),(951,113813011112078),(952,1720391),(953,15503868111),(954,134156593365165),(955,131956831797359),(956,9150621011629736509529),(957,4722659249284238778385),(958,9150666047626010296409),(959,6420237140058287759494),(960,1053962173532463305),(961,4722875425365424341009),(962,38689795484593006445797393),(963,1094503917638443206),(964,15839142061),(965,4722911454161906434073),(966,4722803380417380745247),(967,508950193568473105),(968,4722897968105123438651),(969,129207314825423),(970,9150666051479267770566),(971,13960339591),(972,14698102931),(973,116562259992721),(974,954876934080757899),(975,128657491705979),(976,131957100691567),(977,136354878374007),(978,1121529913650462902),(979,129207784546474),(980,16308936861),(981,14027399318),(982,1085484072322023622),(983,837771247731761298),(984,8634058125027780444298),(985,132506923630800),(986,3948026620171965292614),(987,136905506832562),(988,132506923581642),(989,103914385440826),(990,123155906568222),(991,123155503915032),(992,4722803382616404000799),(993,123709286867094),(994,123157785616442),(995,123159933100122),(996,707150362641645626),(997,80273610948672),(998,1008886590141939808),(999,594245071879327059109264850984),(1000,127007553347786),(1001,945841144033525824),(1002,120410416455834),(1003,15503843478),(1004,115462748365003),(1005,1117005969500332110),(1006,1117015865104793657),(1007,14315123807345938333762),(1008,15839109291),(1009,1080977170870689822),(1010,16712097976),(1011,132506252378321),(1012,14698070163),(1013,132505111232621),(1014,136355683164224),(1015,136351656632384),(1016,1117015865104982112),(1017,136905506963634),(1018,1094504467595583658),(1019,136350046101534),(1020,136905372737720),(1021,16712098024),(1022,16644055153),(1023,9150670557827942441133),(1024,16644833409),(1025,1085494517078286505),(1026,1121529914053001416),(1027,62871780463815627174445190),(1028,113261375897695),(1029,120410617798795),(1030,1080992564033478686),(1031,1035941174596984862),(1032,1053955573106466846),(1033,8929061886975671803965),(1034,1117012564959494239),(1035,1117005967889727583),(1036,4169459600052776591377),(1037,576525630670856271),(1038,10403102867),(1039,4722911481653657034831),(1040,9150670557827942449320),(1041,4722911454162711928864),(1042,131957100232815),(1043,4058644027621698166801),(1044,129206173802669),(1045,1080987070167130256),(1046,136351858475181),(1047,75264192109763250392547383),(1048,936862532081139847),(1049,7674750867052342616200),(1050,7859141725703306944662),(1051,4464548966684519170080),(1052,15638208713),(1053,1117021357562339383),(1054,8265127720761850642528),(1055,4353724365610353369110),(1056,127007687368839),(1057,851250702679736352),(1058,136349642858551),(1059,129207314800794),(1060,508966138500882511),(1061,8855274911783164182555),(1062,851282596369686674),(1063,129207784136843),(1064,1058466322848465038),(1065,72846488503903778604712080),(1066,129207784038539),(1067,4722911454162376327200),(1068,132506923581610),(1069,1085496717980590253),(1070,127008761307302),(1071,1933429),(1072,4722659249284775673885),(1073,1089970077414260850),(1074,16376537323),(1075,711635265403674654),(1076,120406859178123),(1077,36876591447815424003498039),(1078,4353683833214512390169),(1079,4464643520833666670617),(1080,8670987639222433071242),(1081,4353949547791953354774),(1082,837768498281513018),(1083,15100797079),(1084,810742502202261534),(1085,680108418677530662),(1086,120410617634963),(1087,98967590600768),(1088,1933493),(1089,133605830860978),(1090,130306356682952),(1091,1094503917571063974),(1092,1085497268072161425),(1093,7859263305294750810144),(1094,16175079631),(1095,1058466323049865370),(1096,16711852220),(1097,131953073455153),(1098,9039481123398356893752),(1099,120410617372811),(1100,1094503917638443174),(1101,98967590625448),(1102,13893181590),(1103,1117025214175502509),(1104,1094495119531548811),(1105,127007486197902),(1106,129207784284330),(1107,38690090871222506590363704),(1108,129207784300717),(1109,14094131347),(1110,1013430326843236502),(1111,127558852821199),(1112,16309248150),(1113,129207314784410),(1114,851282596235452572),(1115,9150287705671201398812),(1116,1058466322915647686),(1117,136905573867689),(1118,16712106153),(1119,1085495068646342832),(1120,1080979917300957243),(1121,932356186828841099),(1122,16309248202),(1123,136904701657289),(1124,1099011915513651410),(1125,1999021),(1126,544971293066723360),(1127,72543851153076505290539165),(1128,1080987619922919581),(1129,136905506963666),(1130,15101190349),(1131,132505110650929),(1132,132506923376816),(1133,16376537293),(1134,7785453852792479875210),(1135,38689795687284129957158929),(1136,1058462474557808840),(1137,8264979100320718872634),(1138,129207784562893),(1139,132506923630768),(1140,1121530463809020113),(1141,1094504467595583690),(1142,126457931743432),(1143,120410281820299),(1144,15772262588),(1145,436884902009831455),(1146,15503843475),(1147,16376045747),(1148,15503401095),(1149,116012168577171),(1150,945855987910377618),(1151,132506990543021),(1152,123709286916241),(1153,8892141388779454971934),(1154,14094360755),(1155,120410080518283),(1156,13289054361),(1157,544997684231815238),(1158,129207314391179),(1159,1103511116020621519),(1160,8855364996965891448886),(1161,1085496717980852429),(1162,120410617389203),(1163,114363102478471),(1164,8265100726655300206736),(1165,932356186828890247),(1166,129758144315435),(1167,1044962120431968425),(1168,15906644173),(1169,9150670554527931408584),(1170,7416311777694326096017),(1171,132507057684680),(1172,136904701657257),(1173,14027432124),(1174,1622099),(1175,1040455772629491847),(1176,4501415414540529909791),(1177,134704336044232),(1178,136905574195431),(1179,16712098028),(1180,436884901741330464),(1181,136905305669845),(1182,129207314825421),(1183,16175161525),(1184,4501415413990170116127),(1185,6715335448459684864017),(1186,1121528814205984944),(1187,62870046267194771252543623),(1188,132505111339181),(1189,16174776493),(1190,133605831123122),(1191,837756402579759239),(1192,130305752514731),(1193,8080619762471717273746),(1194,133604958249113),(1195,36876185524866361928048666),(1196,8707921672962785788108),(1197,16309387477),(1198,4353900032388126859334),(1199,16175079636),(1200,1121528814205984976),(1201,702614872478982169),(1202,16711852201),(1203,1121528264315732168),(1204,8707921672960638042284),(1205,8634058125577939419334),(1206,4722911454162711740441),(1207,680007),(1208,16376078517),(1209,134156526633164),(1210,120410617421983),(1211,16711622837),(1212,1121529914053157077),(1213,133606166667471),(1214,132506251927697),(1215,134156593750204),(1216,98967724851368),(1217,127558852616358),(1218,2039989),(1219,100616992120970),(1220,16712040629),(1221,120410617815245),(1222,6936696433977169420427),(1223,132505379938449),(1224,120410617634973),(1225,1117025764267163848),(1226,4722915986902954524751),(1227,73148498570860252624437448),(1228,1310815),(1229,35667554695511681882382361),(1230,4501298320399858393117),(1231,8892389113699881304268),(1232,112163609288861),(1233,136905037021384),(1234,16712040661),(1235,132506923475155),(1236,134703866249397),(1237,15503794326),(1238,7637740263321761865758),(1239,136355684122836),(1240,133055538389193),(1241,1116991675178483832),(1242,15503376519),(1243,133055538430150),(1244,15503646855),(1245,16443416726),(1246,1085494518957547718),(1247,936862535503929483),(1248,8892389116999019921579),(1249,132506655146185),(1250,124806650757288),(1251,6641602578041531351174),(1252,132506990485703),(1253,132506990485680),(1254,36876591447820373215297586),(1255,1080992019110305960),(1256,16309198998),(1257,1058470171944501387),(1258,127008761258150),(1259,16309248135),(1260,833236304170287136),(1261,14698127507),(1262,136903225057464),(1263,1094506661450473502),(1264,15772237997),(1265,810742502202212376),(1266,1121528813870399662),(1267,8080583698483681574954),(1268,1053941280395296874),(1269,16711590041),(1270,927840490828922958),(1271,981870484633411611),(1272,517946946456313882),(1273,128655343706227),(1274,133056343490679),(1275,517946396499173398),(1276,4501550554418611232862),(1277,1008905284121591904),(1278,113260301639771),(1279,1008885483583037465),(1280,1035926881885814886),(1281,133605361328329),(1282,4058639521273291726862),(1283,15101141191),(1284,4722659249834464370713),(1285,134705208270977),(1286,136355549028417),(1287,14094327955),(1288,2373324208112046637570627813646370),(1289,1058470171944239243),(1290,1022437525493465222),(1291,8080624277619236724887),(1292,1058466322915647623),(1293,986402681496150155),(1294,6530723929370300702752),(1295,129206509478058),(1296,1085496716705767594),(1297,36876296268389996135407695),(1298,117570471175457090184601610),(1299,1085496718316142761),(1300,16712097980),(1301,129206844981436),(1302,508942495779258400),(1303,15100780697),(1304,8523188491806907154567),(1305,16175161461),(1306,4722875449006535335984),(1307,132506251952273),(1308,1121531013564604623),(1309,1121529913650503862),(1310,16175161532),(1311,16309199036),(1312,16712097853),(1313,132506923434160),(1314,15100797081),(1315,8670987648569691291822),(1316,75264524664632913973436616),(1317,16174653611),(1318,1085494517279621265),(1319,9187564045973952462993),(1320,1121528264047468751),(1321,15100747921),(1322,1089999766509469807),(1323,9150404801458388541468),(1324,1080983764786307162),(1325,131955220668523),(1326,1121523314097201318),(1327,9150404794861318774800),(1328,1062978719373934731),(1329,779210707002671249),(1330,981886983952621703),(1331,6863008500583537827867),(1332,9187559542923745362093),(1333,7563885732483294199953),(1334,16711852216),(1335,1089984367776350267),(1336,1089984367642468430),(1337,495439394216599566),(1338,702640713217089569),(1339,9150512902143969075257),(1340,74960116241692341310070841),(1341,810742502202245148),(1342,851282595429982266),(1343,1080962878159519856),(1344,702614874425614400),(1345,102262836715584),(1346,98967926169768),(1347,128105185681579),(1348,8929043885775195013239),(1349,819742001586921502),(1350,1089971175985963038),(1351,126456051982451),(1352,133056611958907),(1353,5030631862444568640833098671931448),(1354,1117012566570098778),(1355,1053944577990287390),(1356,1117021365079072888),(1357,1053944579600900150),(1358,1089957979497127966),(1359,981886983952359454),(1360,1116994974384054330),(1361,83569393541151),(1362,133055538217083),(1363,711652310518341665),(1364,981886983549706264),(1365,1117024661198004336),(1366,981886985562972214),(1367,9150512885652569923662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be2327c5890c9d 0xac40174ab1883e 0x2ac655886369567 0x5b60b6817d0c5d) (w 0x5b430881690c19 0x5f61b6887082db 0x25a255ac4290fe5 0x18c0a44ab789d6)) (q (w 0x1bc42ae86f880c7 0x156c2ae87569573 0x2af62b087649577 0xed639683b50c51) (w 0x1f42461c3711185 0xa6c3b9840f142e 0x130c19a88af0f2a 0x2aec55e87588f2b))) (q (q (w 0x29c6538872e942f 0x2aee39385610e59 0xcd43b98403136d 0x3c00589c6957b) (w 0x1ba42c68720938f 0x230646086f4957f 0x156427d840306ed 0x1baa560c5950b2e)) (q (w 0xd5419148e391c6 0x26ee4dd85589587 0x55a562c1a309c1 0xa0c0524ac7823e) (w 0x23604689ac814b 0x1ed24d6c2f714f9 0x11fc2fc47b5889a 0xe0e24083828bf3)))) (q (q (q (w 0x15ca53ec18f08cd 0x11444ca45b38b66 0x279e2c389e6932b 0x25ca327c44d0c9d) (w 0xbec4a54ac98a9a 0x246618f89189597 0x1862566c2171135 0x18da567c6290b0e)) (q (w 0x18da568c6470b0e 0x1882569c6430b16 0x1caa56ac6190b1a 0x1db63b687550a12) (w 0x2b5e3ae85050ead 0x2b6637985050de1 0x2b6e32f85050cc1 0x2b7639a85050e6d))) (q (q (w 0xea245bc8b70cb9 0x1e52113c4dd044e 0x22bc42e87d703be 0x2b7e28387268f2b) (w 0x2b86378858d0e69 0x2b8e37a85010de1 0x2b963a185010e7d 0x218a54eca9d0cdd)) (q (w 0x1bc243ac8750b0e 0x161c3a24ae78b0e 0x161c37a4ae98dda 0x1be2576c76115d7) (w 0x2bc63b28aef8b0e 0x19da579c4410e79 0x10ca57ac10513de 0x14043ac4af786e6))))) (q (q (q (q (w 0x3843f44af98ec6 0x2a8c55386708fd3 0x27c09f809a95f7 0x16ce15685b2827f) (w 0x2bf6372817f0c6d 0x2bfe2f785010bc1 0x1bfa580c3b30f69 0x1f5419145898b12)) (q (w 0x29bc37447d58656 0x1a3c2c6869a94df 0x51417c80109607 0x2c1605d803b14c6) (w 0x19c240ec0ab1039 0x804509416382c6 0x2c1e1f4853e9427 0xc42246c3250919))) (q (q (w 0x1bfa288c4610a22 0x1bfa584c6e50b1a 0x14442d74a819502 0x5e40b7864a8a23) (w 0x19d20b1c1631617 0xcf2586c6fd02de 0x5bc33d4b0f8f56 0x255c37e4b118e0a)) (q (w 0x17724abc7070dfe 0x2c22589c7cb02de 0x163439c4b1582de 0xc140114b178dea) (w 0x1c1428287069633 0x26fe02d89be9637 0x2c762f085050c11 0x1e04491c9230645)))) (q (q (q (w 0x292c42c478185aa 0x68c42c4a4b956e 0xe1c2604b1f834e 0x2c864b583a5063a) (w 0x248e19083bd1245 0x1ba2591c4ef0ffd 0x23da592c6f10a12 0x2b7c3a9427984f2)) (q (w 0x141428487288ea7 0x141433e47538ea6 0xc1452548f78cf6 0x2c9e13d82fc95bf) (w 0x2ca605880b30a81 0x2a7a44bc8970349 0x5e42ff4b15962a 0x19540bb861a8bff))) (q (q (w 0xf2c50d417794ea 0x232c17e85949437 0x2cae528801e94eb 0x7c19189210b2d) (w 0xbfc183894e965b 0xccc2338b2d026e 0x39c208841307ce 0xc1c5324b2f803e)) (q (w 0x10e2532cb2f05fe 0xf9c19983230d26 0x7c07384110826 0x11443904a6594ca) (w 0xc1c4fec9fd0cee 0x39c2098337165f 0x4dc2ca4a6594ca 0x19ec22887269663)))))) (q (q (q (q (q (w 0x1cd4227867a9667 0x17742288696966b 0xfc448285408d2f 0x116c57b81a6920b) (w 0x29941f8890508ee 0x1774227869a920b 0x1ce4227867e966f 0x1af4227866a9673)) (q (w 0x2c1e2a68b068cd7 0x7c4fe829901be 0xeaa59dc90501ca 0x15243484b3d80aa) (w 0x2cfe231801e8a93 0xd941d480870cd5 0x116c59b83e90646 0x241459d889d14ca))) (q (q (w 0x4aa1b2cb3b0822 0x7c59d836513a2 0xd964828b2f060e 0xbf2335c305130d) (w 0xb0c2ca84670322 0x19ac14e89bb05fe 0x6940d881a106ca 0x299400f81ad035e)) (q (w 0x7c532869714a2 0x23ec208429d8fd2 0x2cdc07088d5113a 0x299400f829d13fa) (w 0xb0e3ec8432853b 0x1662335c12b07ce 0x202c21c83e700a2 0x2b022ccc01f06de)))) (q (q (q (w 0x26bc27e81b7043e 0x173c27ec37707ce 0x18a2e7c01f08c6 0x30c007811905f6) (w 0x340538533032e 0x10e408c819680c7 0x18c1a7896706d2 0x24ec23184671202)) (q (w 0x166400f80dd0b9e 0x26ba2e7c365053a 0x13f600f84fd1242 0x173c2318b0f0825) (w 0xa74532801f0b32 0x173e1b484328b33 0x1ca23ecc4510e59 0x1a0246ac67d08a2))) (q (q (w 0xf9c47647d98fb2 0xd9423c89d2920b 0xa7614e859906e6 0x118c1d783c90a89) (w 0x27f41828b39166a 0x2cac14e8815003e 0xa76183829d13fa 0xd9614e888d003d)) (q (w 0x10e208fc11f11dd 0x1f9a092c369024a 0xf4c1b289fd120a 0xc1c00f829d167e) (w 0x19a40d3885c853b 0x1541b2c33511ea 0xfcc43e45458756 0x19ba2ccc1250d2e))))) (q (q (q (q (w 0xdda477c6e908a2 0x113435e45cf8b9e 0x2bdc1bb444d8d76 0xf9c3f486970d7b) (w 0xf4c1e689fd0646 0x2cfc532801f078e 0x29461828808930f 0x1dca532c3e70255)) (q (w 0x7c59f812b07ce 0x48a560ca51053a 0xc142ca876905ca 0x2ce42338abd02b6) (w 0x261c14e85a11582 0x7c59f8a510792 0xa744bd812a8247 0x48c00f8b3f14a2))) (q (q (w 0x11443694123860e 0xdda14ec1230cda 0x67c2c844519316 0x16ac46383231242) (w 0x25ee12b801f0b4e 0x13f44bd89cd1665 0x1f642d385ab04ae 0xf8c23d88d5053a)) (q (w 0x7c22883e70fce 0xb5c21c45a7967e 0x231c19183851242 0xd407d42d7803e) (w 0x65c00580db0572 0x10e417b82f5014a 0xe142cc8b2d0d22 0x119c48087e7063a)))) (q (q (q (w 0xd6178801f167e 0xd3c2bc8543088d 0xb5c59980350646 0x1f642d388ef09fa) (w 0x1f9c1f1847b11aa 0x7c59f845107ce 0x1af40558696806b 0xa4208893d086e)) (q (w 0x248448e89e685af 0xdea223c01f070a 0x166614e84fd854e 0x16643d580c713ed) (w 0x1f6414e88171326 0x31c14f89f68b33 0x111c19187ab13ba 0xa743ec82570b32))) (q (q (w 0xd459f82d707ce 0x23bc1808808806b 0x19ac59f4035806a 0xdea01ac01f006a) (w 0x1e0c1bd429d90ae 0x19b422786d4888f 0x1da414e45998246 0x16840108365010e)) (q (w 0x27f419a84130b32 0x13f42cc429d82b6 0x1884227861089fb 0x9c07980e8889f) (w 0x23d442e84130afa 0x27f40918335157a 0xc4435a88928b33 0x8445184d706f6))))))) (q (q (q (q (q (q (w 0xa7c079849101d2 0x1664209857d0af2 0x168419a8abd11ea 0x48e4fe815b0246) (w 0x16ac2d0889512e5 0x2cd425083bb09fa 0x2ce440a847b0f2a 0x27f400f8b3f078e)) (q (w 0x166459545a7806a 0x2cfc1e384670b4e 0xd400f89fd08f6 0x134414e88a28b33) (w 0xf243ca8abd0b22 0x2cfc23383c71672 0x20544fe801f0b32 0x1684354429d806a))) (q (q (w 0xa7459a84a10b5a 0x7c1e38b39102a 0xd44fe8b3f075e 0xa7459a84a1112a) (w 0x16ac2d0881509fa 0x7c59f83c71672 0x2caa14ec03513fa 0xf24233829d0246)) (q (w 0x27f42cc8b3f078e 0x118a01ac01f006a 0xd41f8801f08a2 0x48c16184628247) (w 0x48e00f803507e2 0xd41f8879305ad 0x13f440a41238246 0x4ac1f487730a92)))) (q (q (q (w 0x27f459f83c70782 0xd6091801f006a 0x7c59f83c9089d 0x111a14ec12313fa) (w 0x7c2d0846702b6 0xf1c59c8035053a 0x7c09189fd167e 0x48e07987e4806b)) (q (w 0xd214ec9750069 0x83418842c38612 0x5560aa876685af 0x1b4c30b86c70dbd) (w 0xb0e161844c888f 0x11362a380951451 0x30a227c34b0819 0x22b421c40a98152))) (q (q (w 0x26640a88153053a 0x30e161801f006a 0x21dc0ad888b0821 0xdec233812b1126) (w 0xf1c01a85a10612 0x2cfc00f80c30792 0x18dc0b88652803f 0x30e2af86dc806b)) (q (w 0x1b3a0a8c01f0b5d 0x140c3ad429d908a 0x8420942c394b6 0x5843074025804a) (w 0x1e1430c437b82d6 0x6440c986e50c6e 0x27fc33c445182b6 0x1c8a0b6c16d0c7e))))) (q (q (q (q (w 0x5bc38344fd961a 0x5bc37f45498e82 0x168600f845e8b33 0x19f22ccc5990ced) (w 0x58432d45a78a92 0x57433845ab8cee 0x18b22d6c6550c72 0x7c22e460f82ce)) (q (w 0x30e061875e88bb 0x1c1a310c56502a1 0x1c82335c6fd0a0e 0x1cc233bc7370a0e) (w 0x142438245998b32 0x12dc299467d8dfa 0x1c342ae87048d2f 0x296c16187288d53))) (q (q (w 0x1c9c2b286d28587 0x1c9e01289468d6b 0x190a307c1610c1d 0x1ad42d747299036) (w 0x1bf42da872e8b5f 0x1cf42da86fe8d6b 0x1ff450687088ecf 0x1f6619985fc8f0b)) (q (w 0x1c0432e81610cf1 0x2b42a047fd82c6 0x1d02404c4110d86 0x293240ac7230a0e) (w 0x34c07b4817848e 0x7c3c8481b8176 0x211619288268f23 0xa3a445c0771625)))) (q (q (q (w 0x16ec384428f8a8e 0x177c38445b78b6e 0x18bc0b8864a8bbf 0x23f22d6c5ad0c1e) (w 0x7c2d7460f941e 0x7060e08a5c8b5f 0x224e19d81c70939 0x71619d81c50935)) (q (w 0x184244ac01f13f1 0x1a0a456c64b02ea 0x19b246ac74702de 0x1b52477c6d702de) (w 0x271455a43c5878a 0x247600f8b1891eb 0x22b249ecab91525 0x158c3b2437b86f6))) (q (q (w 0x156c37148ad8abe 0x1d7a4a3c8ad0dc2 0x117a4bac72f0a0e 0x7c216801f0726) (w 0x117e00f84608727 0x10ba216c01f0859 0x7c2b6442f803e 0xe6600f839888c3)) (q (w 0xe5a1cdc01f0735 0x7c1ca4397803e 0xe7600f839c872b 0x1ab200bc01f002d) (w 0x7c011456d803e 0x1ab600f88368047 0x255a27cc01f09f1 0x7c2884837803e)))))) (q (q (q (q (q (w 0x14464748590803f 0xa4c23149578aa2 0xe761ad839c8527 0x17b627785ed0a45) (w 0x10cc4bdc3570731 0x134455e8590930f 0xefc013849d08f6 0x262e14289f5066a)) (q (w 0xdb423d866910b9 0x1c4c58999866a 0x259a4c5c28513ea 0x22b455e89351362) (w 0xc844c5836506e2 0xa144fa8335136e 0x279e1848680939b 0x27d41b2836f1399))) (q (q (w 0x26624c5c98b050a 0x1264364499986de 0xa144fa898b066a 0x27e60128364939b) (w 0x27d44c588a3139a 0x1674143498b850a 0x204c08082878b46 0x108a4e6c6f70cca)) (q (w 0x16841a0837f07fa 0x1bc1cd8399094a 0x1d1431483b5151a 0x1d3c0c8818f0306) (w 0xa142d4859d0e3a 0x3ac4c5872d0abe 0x27320c1c15b0e16 0x279c38583fd8602)))) (q (q (q (w 0x60e364815b0306 0x1bda4f3c3090045 0x1840a149fd8602 0x2836180802293ff) (w 0xc8c27d85d70b2d 0x24d42a985511512 0x283e14289f5115a 0x2a2417d82f51399)) (q (w 0xa142cb85910502 0x27d4213870b0503 0x29a24e6c8ad050a 0x2a2450789cd09f6) (w 0xa144fa842713d6 0x13cc14049cd915a 0x1c2c4e688c708f6 0x27d421389eb1512))) (q (q (w 0x1b22140c8ad050a 0x293634089cd8612 0x1ac44b342818502 0x2a24507835905f6) (w 0x109c209833113d6 0x119c3a281790cca 0xa144fa818301b2 0x60e3858281115a)) (q (w 0x1d143148a7d0cc9 0x2a340b7816b02c2 0xa1438582810306 0x100c3b8839a8307) (w 0x1e0c3b0893512be 0x64c1d7862900de 0x16a42ce846708c6 0x262c396828513ea))))) (q (q (q (q (w 0x60c3238167054a 0x191c0b383fd115a 0x24d2140c6c90306 0x1ac619183fd8aa2) (w 0x91c4a285250716 0x8c45684a9102e 0x178a3b8c28513ea 0x27f240bc419083a)) (q (w 0x283e17089fd85ce 0x29460b3859d0621 0x1aac40b8a0f1411 0x1d1452880230b3a) (w 0x60c32382a50502 0x5a507c74f0e3a 0x16a42f4844b06fe 0x27f450440178766))) (q (q (w 0x5c17080230b3a 0x1d8452886ab02ce 0x191c15282810e8a 0x15944c5872d0306) (w 0x1d1420e8a0f0e9e 0x1d840c186470502 0x1dc43b083b308be 0x59c4c5872d0b3a)) (q (w 0xa043a281830c8e 0xaea00bc285151a 0x17540e0837f84fe 0x1d841cd8325126a) (w 0x18a41da806f0f06 0xa043a28023002e 0x16a42ce82a502ce 0x262c39689f5115a)))) (q (q (q (w 0x60c3238285151a 0x251200bc9cd0e16 0x13dc4b0418389ea 0xed60ad84668503) (w 0x5c225c91d0dc1 0x165c49083de802f 0x1dc603c83aa8bd3 0x15fc2be84b51265)) (q (w 0xec421f85a0915b 0x1606480048763 0x17e2064c5d50ec9 0x263c04c41d783ae) (w 0x24ce0b78a4c8bf3 0x17e24c5c01702a1 0x1c2a2fcc0f10182 0xed43a249339266))) (q (q (w 0x56c23449339266 0x27d62818150939b 0x50a4fec0170e5a 0x1a2507c061021e) (w 0x29360a48145030a 0xb8c17f86850b29 0x2a9408b82f70406 0xc8a101c00d121a)) (q (w 0x1a1621983e70332 0xebc1d984630e89 0x296e56b815094a3 0xe5252ec08b0bc9) (w 0x48421c4a69875e 0x29f60b286388243 0x293a272c4e50759 0x167c40c43d787ae)))))))) (q (q (q (q (q (q (q (w 0x16742cd852c9033 0x2a361ad842e949f 0x209a274c5fb09d1 0x16ec4fd45fb8b3e) (w 0x282c2f88a9390fe 0x1fe42bf857d096e 0x2ad644688008ff3 0x13dc2bc8a0b1525)) (q (w 0x2a4a1e1c3c3096a 0xf0c19184f50b26 0x2ad43fc888d03c2 0x13d428f85770d42) (w 0x22340f083c30646 0xf0e55a87f905aa 0x149429184b5124d 0xf0e55a82d50786))) (q (q (w 0x16dc3a185b90e01 0xf0e1e180df0b27 0x3cc14a80950b29 0x154423387d70afa) (w 0x2563c285931276 0x9ec54984f70b21 0x15442be88bd111a 0xa561e18095156a)) (q (w 0xa5404a88911569 0x16ec38240958786 0x16e438542958e7e 0x16ec38343c38ec2) (w 0x12dc2a545b78e82 0x1b5c2dd86ce8a97 0x22044a48a928d43 0x16e443f47f98b2e)))) (q (q (q (w 0x95c37a492794fe 0x2af613d8926956b 0x1602560c9e10b2a 0x1c2a57bca0b056e) (w 0x1c1a586c7450b76 0x293a587c75f0b6a 0x16e43724a4f88de 0x16e432a4b198dea)) (q (w 0x16e439c46638cc6 0x16e43384b2b8dfe 0x16ec3914b2d8cfe 0x14d2597c0950dfa) (w 0x16742cd83e504b2 0x7cc0f884e89667 0x2a4c15987ae83e3 0x1fcc29d8275016a))) (q (q (w 0x150c16d40b59002 0x10cc2c885b707c6 0xd842ce859b0946 0x201458683dd0716) (w 0x20042c980951232 0x1374112894484eb 0xe62274c47b08f2 0x83414e453b80da)) (q (w 0x1ebe4808468853b 0x25437e85b90e55 0x24660c98466900b 0x2b062be88bd1581) (w 0xe542a8870706ae 0x206430d89010f6a 0x1c242cf840d064a 0x164c23183af0f0a))))) (q (q (q (q (w 0x2b065608784872b 0x21fc4808427032d 0x278456085530aa2 0x164c23384630f0a) (w 0x26dc09184129583 0x65c40c8123864a 0x53438489010c36 0x119c2318785084a)) (q (w 0x2b0240cc12f0b26 0x166c41b842f06ae 0x206449d8425012a 0x4bc081839507c6) (w 0x273a1cac785029a 0x1f943fd828f03d2 0xd6c1928707136e 0x1c242cf878f104e))) (q (q (w 0x118c1d78785084a 0x64c30d809511a2 0x164c23383950cc6 0xe560378398851f) (w 0xebc2cf89010c36 0x10962c9846306ae 0x232c2be88bd1579 0x1e142128551023a)) (q (w 0x4761478b2b0872 0x39c0cb81190f95 0x95c0cf442581ba 0x46c09b8b190b2a) (w 0x164c233859d0b36 0x2c620cfc43307c6 0xc8c092853104ae 0x15f44ee87cb0a86)))) (q (q (q (w 0x67c0cb80f301b6 0xc9420984250d9e 0xf0c480861b104e 0x12e446283e307ce) (w 0x167c2ce859b0866 0xebc595814d0f0a 0x164c147846708c6 0x1f4c2084425823a)) (q (w 0x47421280590862 0x2cb208ec28f1656 0x47608e828f93ce 0x119a183c3071659) (w 0x48c413418d831a 0x294c59686270a2a 0x1e1404a859f0316 0x118c1d7811d0b72))) (q (q (w 0xa3a091c59308ce 0x16e431383af0bf6 0xa3e2c98463023a 0xbc42ca82f5124d) (w 0x13cc49344258f0a 0x16542c8896704f6 0x15442be88bd0f0a 0x1e141ea83cf1202)) (q (w 0x249a1e7c59308c6 0x11340fd82b3043e 0x26dc3f289371452 0xf3c28a828f064a) (w 0x118c3c280950246 0x15dc03141238b26 0x39c49385ef1196 0x24043c280e50562)))))) (q (q (q (q (q (w 0x164c23380f308c6 0xc94413830680c7 0x167c3f480630826 0x118c4808627075e) (w 0x48c2c9811d0b72 0x2cb4422841280c7 0x18c15d818b01e6 0x189c23383af0b3e)) (q (w 0x4742dc84631202 0x18e3c2859312ee 0x39608f85c70bdd 0x3ec06e89f10dbd) (w 0x3940cb894f0082 0xbd407f80a51632 0x10e425c82e505f6 0x249c49083850b2e))) (q (q (w 0xf0c2a983df097e 0x1f942be857f13ba 0x119c3c2809500c6 0x164c23189010246) (w 0x6b2031c11d0b72 0x29409280fb01b6 0x165c21c84b905fa 0x7ac1ef8921070a)) (q (w 0x64415c857f13ba 0x164c2338463012a 0x1e1445e81b3036a 0xbf43d585e8814b) (w 0x25421c8121029e 0x3962c9846708c6 0x65c07288770f85 0x2940d981b508ce)))) (q (q (q (w 0x2962c984631202 0x1b7a072c06f12f5 0xc9420980e7033e 0x12e408c8827035a) (w 0x61c59680e50872 0x119c1d7859f014a 0x118c48086270246 0xf0c08e85b90b26)) (q (w 0x1e1403188bd0a8e 0x22f42128b2680c7 0x15442ca88cb0afa 0x1e1404a806311a2) (w 0x61c23340638b26 0x13d42758376814b 0xa542a18a4e81cb 0x2c342db89c30af2))) (q (q (w 0x13ac40087fb08f6 0x47e1f38322823b 0x149a090c2db0b6d 0x86423c829504ea) (w 0xc7406b85970bae 0x265a06bc8010ff6 0x1f92091c5910aa2 0x2c3205ac801016a)) (q (w 0x154417880b5027a 0xc8c549829508ee 0x166c25a84b70952 0xd6c40080630b3e) (w 0x100c20641258b6e 0x53e587813d90ca 0x209c192839906b6 0x1fdc037859f0ece))))) (q (q (q (q (w 0x118c1d7895f13ce 0x261a0c3c80100c6 0x257c1d7818707ce 0x186c037818788c6) (w 0x6544f387f70b3e 0x62e400806308ce 0x18ac037859f030d 0x119c0ca818b0b6a)) (q (w 0x279c3fb880100c6 0xd6c192814e830f 0x257c2cf83990736 0x18c4008463075e) (w 0x18ac2da861a829f 0x39409b85968317 0x53c3b383e7086e 0xf640cb818b00de))) (q (q (w 0x2540c3846312be 0x200423389e70fee 0x16ec30d414f80c6 0x255c4c741878c46) (w 0x67e031814f0317 0x138c27b84f50249 0x18c29285231486 0x8c0c38247033e)) (q (w 0x18c3de87c700de 0x53c031829313ce 0x100c4b888ac824b 0x13dc07283231526) (w 0x149429184b5096e 0x61c1238109012a 0xa4c3de802300de 0x18c4f3814f024a)))) (q (q (q (w 0x1ef403781870316 0x18c4f3814f0526 0xa5423781c2824b 0x166c46c89450b6e) (w 0xd2c3fd8b0d0b3a 0x18c25a85790a86 0x35c1914187829e 0x15e4549855109ee)) (q (w 0x18c0a78697014e 0x62e2758a4881af 0x86408482750ff1 0x13d42cb88811526) (w 0xf9c1f6832308f2 0x35c254834d052a 0x53c0318697012a 0x8640c3852681af))) (q (q (w 0x29c54984f70b2e 0x18c34b80d7096a 0x22f454940d7829e 0x16542be827b1196) (w 0xe9c23785b68213 0xbd44f28a93052a 0x11b40a780630602 0xa2c2598530830f)) (q (w 0xf8c43e88fc833f 0x61c549852d0572 0x67c12b87c505ea 0x1a842ce859b053e) (w 0x154c2a189e701ae 0x53c0848547161a 0x62c1f1812081af 0x12d41a6829508f2))))))) (q (q (q (q (q (q (w 0x16742cd857f0baa 0x2c342a18063012a 0x4860a781090a8e 0x39419183e30239) (w 0x15dc06b859709ea 0x25408485510242 0xcba06bc14f00c6 0xa4c06b40e5896e)) (q (w 0x11ea06bc14f00c6 0x12dc3fd8929074e 0x1f1c1ce85b68213 0x15444db895f064a) (w 0x4942cf83a7117a 0x18c25b87fb01ae 0x122c0f8411d829e 0x2ccc26684cf0856))) (q (q (w 0x193c502846f064e 0x2d40858b0d14e6 0x16dc23b87c506b6 0x6dc505893f05e2) (w 0x142c2cf859d0b36 0x1f1c4f387bd024a 0x12a414a849f01ae 0x23b205ac14f00c6)) (q (w 0x2a4c27b89370246 0x25425a84a9016a 0x35c08e814f00c6 0x281419289b6816b) (w 0x53c05a87fb0b3e 0x279c3de812501ae 0xd6c4f085b68243 0x15e42a8812106ae)))) (q (q (q (w 0x2d406b87c7029e 0x1f1414f899a81af 0xbc42c087bf0d42 0x2a4c5058af7014e) (w 0x2d43fd8b0d01ae 0x1ef408e814f0b3a 0xebc1cc40a793ce 0x26944af40b588c6)) (q (w 0x476085842e81af 0x18c0a78293014d 0x29e1ad80b480c7 0x25435a80d7165d) (w 0x15444748063100a 0x25435a846312be 0x18e0318805165e 0x13dc4a282410d75))) (q (q (w 0x24d42a9810913da 0x271427a85e6812b 0x25416a828112c2 0x24d41fe81090aa6) (w 0x4c0c08310812b 0x22344fd8981048e 0x44007800b10fe 0x13dc14f854b0aa6)) (q (w 0x147c2bf85790466 0x1332009c0630a4a 0x158423784890d4a 0x2c743f988630b06) (w 0x2c21489e91402 0x13ac4e28011001e 0x12dc24f84e309ee 0x18c0a840b58026))))) (q (q (q (q (w 0x218c2b0858301af 0x18244e284290fe6 0x226c5008859163a 0x2714008800f0016) (w 0x2d447f8013096e 0x2d654881508027 0x4e04a89850025 0x1442090c5650f21)) (q (w 0x1d02009c0131472 0xe144ac41238a0a 0x210c3ba412589b2 0x99431d865902e2) (w 0x13dc2be829f056a 0x53e34b8ab313da 0x61e3a9885b0d75 0x1ba20cfc58702a1))) (q (q (w 0x1cb40c3819f05fe 0x53c2a384791576 0x1bf434b8ab313da 0x53e0098063012a) (w 0x18c00980950b5e 0x70e49b8478833f 0x2540cf875309d6 0x91447341f18026)) (q (w 0x21942a989ed096e 0x1d4c35d81f1030e 0x61e04a8013033e 0x161c37481ff0d75) (w 0x70c3d288590e5a 0x254009814f09d6 0x29dc37e4095830e 0xd7c2e98088829f)))) (q (q (q (w 0xb0c23a876c8113 0x67e1e58522830f 0x15e20e1c0bb0285 0xdfc2bf41f1891e) (w 0x28f423d41fb8af2 0x99615388cc83ff 0xe6213ac4470d9d 0x2182140c35b0a0e)) (q (w 0x16ac37f428f82c2 0x1be415386e4852b 0x18c18886708563 0x1ce408586f48567) (w 0xb6e5518700856b 0xbc60d984f71041 0x5a183c56302a1 0xb9c17043278ac2))) (q (q (w 0xc8c1c389ae869b 0x26fc19585e508e2 0x2d21afc3a90756 0x1e6c23885e50402) (w 0x8cc323823106be 0x24cc00b83110c26 0x1c2c15383010106 0x1b8403181bb0eca)) (q (w 0x184c32340b5860a 0xdfe1df80db06bf 0x23ca1c3c0170519 0xe1c51285c105ce) (w 0x1e6c23885e5008a 0x1c2c355874f0e3a 0xc0437b83050dc2 0xeaa022c3090d02)))))) (q (q (q (q (q (w 0x184c3238045091a 0x8dc0418017016a 0x1b8415383110476 0x18c2808933060a) (w 0x2a42022c70b0eca 0x54405acaa504c2 0x20c00b83c904c3 0x1d121c3c0630602)) (q (w 0xdfc2808387008a 0xa9c28083870e8a 0x1c2c18286e10eca 0x10bc1f18772808b) (w 0xdfe39d8aa50216 0x228c23d835706da 0x20c02287570f2a 0xc2434083010dee))) (q (q (w 0x26641bf40458a16 0x1bdc04188a306ae 0xdfe18486810602 0x1404130893b0f35) (w 0x142c022837f0eae 0xc040318083002e 0x85c26a8206808b 0xcd42fb8231137e)) (q (w 0xea41d585250a46 0xf2c123820780fe 0xc1418080450ec2 0x85426d40458106) (w 0x294428b42178b2e 0x27f2130c59709c6 0x18c4c5437f80c6 0x228c24c8a5c870f)))) (q (q (q (w 0x1d5c1b683350972 0x13fc28086c90eba 0x218a1bfc37f070e 0x1d941ac89eb084e) (w 0xa9415388130c8e 0xc143708311061e 0x1404364875d0eae 0x1e44031893309fe)) (q (w 0x1bdc00b837f0e76 0x211c39d437f80c6 0x279c34080ff0216 0x140c022872c873b) (w 0x8f43648629070e 0x20c103404586fe 0x81e1e58305048e 0x1eca1bfc2e51479))) (q (q (w 0x5f445c8479091e 0x5f650d82070796 0x1143b082070045 0xa7c15380c8870f) (w 0xe9e06387d68193 0x2b5c1e1c0c90621 0x18c499801701ae 0x12a42418764879f)) (q (w 0x6ac24b8601093e 0xc3414682e70376 0x1aac3a783a70192 0x296c0318933002e) (w 0x5c1e78239046a 0x6ae23d876100c6 0xe9e03189330785 0x8c18281ab0dc1))))) (q (q (q (q (w 0xe1c31480450dee 0xdc410084e08357 0x8cc4e08230870f 0x11e4249848f074e) (w 0x10ba1d3c3050dc2 0xeb439d8357125a 0x28221cec39d10a2 0xc8c238864706fe)) (q (w 0xe1c19b832b0bca 0x1b841ce83a71226 0x1143b08063060a 0x279c34086f70356) (w 0xe8426e439d8046 0x8ac11784eb1486 0x1d840d5839d0046 0x32418641ab808a))) (q (q (w 0x216451e847905ca 0x1b840318933045e 0x8cc1e140c9860a 0x8ae031893311ce) (w 0x12a41188a1d0ec9 0x216423c822b0922 0xc1437080631266 0x11e40c581248457)) (q (w 0x290c46c84eb128a 0x62c41187648317 0x8ac1128a3d05ca 0xc1437080631266) (w 0x32601187610192 0x75414482c70619 0x5420e9c06303a6 0x1140d580c914aa)))) (q (q (q (w 0x116385801700c6 0x32616a890f10c9 0x2d448b822f0efd 0xdb426e817d0192) (w 0x2a442758aa513ce 0x220443140b5808a 0x79427586c90482 0x11454887b31486)) (q (w 0x1b411886c882fb 0x218c2018215130e 0x165c432893f135e 0x62c2908a270922) (w 0x6ae1d7872d09d6 0x914120893f10e9 0x7560228a910d92 0x292c42d893f1135))) (q (q (w 0x75451381ab10b2 0x1145488aa50b4a 0x1b820bec17d016a 0x165c18282e51046) (w 0x24cc0c587651496 0x2d4275870b0b36 0x114548817d08f2 0x84c1128ab6816b)) (q (w 0x5f423c8859016a 0x145a05ac0451522 0x29440bec5a50b36 0x136c1b684e30e5a) (w 0x8cc364822509c2 0x2a4455280b50ec2 0x2944396418b808a 0x75649983108357))))))))) (q (q (q (q (q (q (q (q (w 0xbc2bf84bb10e9 0xa7c15387651346 0x138c26d81f703aa 0x2d43b0859b02fa) (w 0x1b845488aa50332 0x11438586c9060a 0x2d43b081ab02fb 0x6b4201891483ab)) (q (w 0x21d409f8033007e 0x165c440859105fa 0x62c0cc84db045e 0x2a444548aa51426) (w 0x4d404f403f808a 0x49c2f280330136 0x2a944f384390972 0x1d5a019c18b008a))) (q (q (w 0xc8c3ec82a706be 0x154c2ab87650986 0x179448c84c70e8a 0x218c21c84b9024e) (w 0x1354116822f0066 0x2d43b0870b13ce 0x1b845528a130332 0x11454888a9060a)) (q (w 0x32c41f4033807e 0xf44d08862807f 0x191c0c7809f03ba 0x5c11881bb007e) (w 0x169429d83050dc2 0x6842388322807f 0x8c404d801d007a 0x2824323839900da)))) (q (q (q (w 0x16942cd881300d6 0x22a4509872d0316 0x6ac01984e106ae 0x2a940cc83050dc2) (w 0x8f431489e7153a 0x75436480451522 0xfc38580b50ec2 0x22a401984e106ae)) (q (w 0x8f431486c90356 0x1c2c4f38a9d03aa 0x2a940cc80b50ec2 0x1cb40c580451522) (w 0xce1d7853a803b 0xd2c01986690461 0x1cb42d2891907b6 0xd2c334403386ae))) (q (q (w 0x1b4529823107b6 0x204c50483990c8e 0x2a742d2859b0066 0x18a4509818b0332) (w 0xebc1ab817d047a 0x2d43b0872d003a 0xa141858a910e16 0xce0228aa513ce)) (q (w 0xd3c1a889d903d9 0x21d417e891907b6 0x8b42cb888105ca 0x8f4314803309aa) (w 0x1c2c2cd893302fa 0x62c0cc80b50ec2 0x22a4552801d075e 0x2a444f382850616))))) (q (q (q (q (w 0xb245044033808a 0x1f640638647054a 0x5c1a58351005a 0x233c1ed403f8b36) (w 0x12e409385e5007e 0x279c54e86f70872 0x2d43858045154a 0xcc270822d045e)) (q (w 0x279c142830b1426 0x1145488aa50332 0x274a00ec44b003a 0x1dbc342403386da) (w 0x13840198871045e 0x2a44552801d06da 0x21c50a401d808a 0x7423c88a30116))) (q (q (w 0x1145528a9106da 0x7dc11840338d92 0x109c2bf88630922 0xa7c1538765005e) (w 0x24cc5048647061a 0xfe11986c908f2 0x4542698a310bc9 0xb944098597121a)) (q (w 0x2a44552859b007e 0xc14370801d08f2 0x279c54e870b0d92 0x10e2035c233008a) (w 0x2a94172859709a2 0xfc00e80451522 0x74548859b00d6 0x1c2c36483050dc2)))) (q (q (q (w 0xfe02289e7153a 0x1f40d387991549 0x8f4314803f00ee 0x1c2c05a87610d92) (w 0x110a035c01d008a 0x168422f839b0682 0xa843a282e10766 0x2824323830d14a6)) (q (w 0x1ac08a86651026 0x1b403b807d034e 0x1aac11e8629007e 0x16942cd874f0e3a) (w 0xc14370801d154a 0x1d84019872d0d92 0x279c54e870b016a 0xc3a00ec0451266))) (q (q (w 0xb94130403f9266 0x1cb42d2859b007e 0x1c2c05a87610066 0x173200ec01d008a) (w 0x63c49240338156 0x11646883da807f 0x1ae52181e50f65 0x26e5688ab10b65)) (q (w 0x2d603e81bf0461 0x100c21b80290f91 0x28ac2ca8aa50b0a 0x4d600e85871522) (w 0x2a9409fc3e7086d 0x5f4218840882fb 0x5f409d86c1154a 0xa20becaa50b1e)))))) (q (q (q (q (q (w 0x5f42c287c90c9a 0x62c32684368317 0x161c09a8aa502fa 0x36c07a417d803a) (w 0x126c56881eb03d2 0x1b3423c8a090676 0x81418281bf0332 0x4ec09b84dd153a)) (q (w 0x22cc1b387c90222 0x26b40be832309e2 0x4d417282fb0f76 0x2a9454885850b36) (w 0x137209ac01d0b0e 0xc1420a82050862 0x2b4450486cd01ce 0x2a942cd87d90666))) (q (q (w 0x2b42073ca9d1522 0x39a0bec6cd1412 0xd642c287c90222 0xb945528a91026a) (w 0x39e00e85870f76 0x166c3ec830502f9 0x5f41f981ac82fb 0x1eec17281350046)) (q (w 0x2a940738437135a 0xcba0bec01d0b0e 0x1f64347418b8976 0x94071802c8343) (w 0x1a3c01c83330cd2 0x10dc0be8a9d07e6 0x161c09a89ad01ce 0x293201ccaa5003a)))) (q (q (q (w 0x63c04d40e38222 0x168c0a4814500d2 0x168c04d406995e2 0xe42cb409b95e2) (w 0xdc06d80fa8073 0xc742c280690f92 0xd645178ae90dca 0x150c00e85871522)) (q (w 0xa0c13f80390b1e 0xde09a831f0ab2 0x1b92034c36d0edd 0x150c00e85870136) (w 0x8f43c5409b806e 0x64c0ad8acf0dca 0x2b4404d8ae908ce 0x1bd42cd8af1006e))) (q (q (w 0x742c38a9109d6 0x114436640378072 0x12ec2cd84670a66 0xbbc129828a8137) (w 0x161c2d1859b1412 0x1b9418882370196 0x4bc2cd857f053e 0x5a40e8868d0dde)) (q (w 0x21d42c385330d9a 0x2a4427586f506b2 0x2ba425d8ad10b0e 0xd642a988750136) (w 0x13ac37a8135006e 0x742c38a910072 0x38c05484368137 0xc7404d8a9d0222))))) (q (q (q (q (w 0x2a4409a831f06b2 0x154c01c858f154a 0x154c43a818b006e 0x2a4409a8359006e) (w 0x16143ec87c8806f 0x10dc1f981a08073 0x161c09a8aa50072 0x25b45784039803a)) (q (w 0x2b440b3859b1176 0x4d417287bb135a 0xe401b801d0b0e 0x2b3a01bc0370b2a) (w 0x279c54e403991be 0x6442344037806e 0x2a61808aa48137 0x8a071c3b908c1))) (q (q (w 0x239c39c40a98152 0x4be152886c81cf 0x39a09ac1130281 0x1002073c49f0942) (w 0xb6a0a0c5b902d6 0x18fc33c817d82ce 0x100c1fc418b95f6 0x6ae2c687308343)) (q (w 0x1a2a0dfc3050d9d 0xeaa0e8c021010e 0x2a420eac3ad070a 0x215c3af41dd941a) (w 0xb942cd882283d3 0x4e1c8801283ef 0x84e2d2859b11bd 0x8ae372858b0e0d)))) (q (q (q (w 0x1954338815f0c35 0x16b4529825386f6 0x3be19080ee84c3 0x2b220bec0eb02f9) (w 0x61450742838642 0x2d612180b4858f 0x1af2164c80b0b9d 0x163408e42db9016)) (q (w 0xc762dc878285df 0x1120cec19d03e9 0xedc1094045863e 0x7e2dd801e83eb) (w 0x17e2109c59f0725 0x141c053432f831e 0xd7e2da8150814f 0xc721bdc063061d))) (q (q (w 0xc84022439382d6 0xe66119837a808b 0x1b9a1cec5890e0d 0x19b21d3c7190b16) (w 0x28343cf43b990ce 0xda405581a68787 0x11dc0aa84370866 0xfc436289d70822)) (q (w 0xf3e1e181dd160e 0x19a21f6c79b00fd 0x21442e8335000e 0x1dbc44283a88803) (w 0x10ae0288868884b 0x10a2217cafd0dd9 0xc04379442984f2 0x19dc2d282130216))))))) (q (q (q (q (q (q (w 0x1982223c0230a0e 0x152422384411596 0x205428386770586 0x148c543851e888f) (w 0x112e3d384ed024a 0x4b4094804d0295 0x18dc15686f8809b 0x1c8408586e88253)) (q (w 0x42c54642ad8cea 0x1b5c09086ec889b 0x4b2090c7310e7e 0x1440964469909e) (w 0x56c0a387fc825b 0x122e46a870c828f 0x1b321dcc3b90d05 0xa9c3b142b18562))) (q (q (w 0x542246c6df0e12 0x112c4cf44979612 0x263c1a583dc8897 0xf76290852509ea) (w 0x87e514821f126d 0x2a543ed8a230185 0x12d62af80d68967 0x12de33f823d0c21)) (q (w 0x24e224bc063092d 0x34c05b44bf847a 0x1360268144816f 0x51639785090eb1) (w 0x257c4b989210b21 0x130e05483cf0a72 0x165c1ce81f71531 0x56c13183c5126e)))) (q (q (q (w 0x2a43cf83cf08ce 0xc8c2a686be83ef 0x98e231840d0696 0xe2c13183e90985) (w 0x1e7c1e7846303ee 0x2b3427041f78152 0x1404382439d89b2 0x161c37043c58e12)) (q (w 0xdc17e44c38d9a 0x165c4408057042a 0xd9c27888b309ba 0xda263c1dd0152) (w 0x15f201bc1dd0406 0x154444884f3164e 0x131c0ee83231346 0x229443a4203806e))) (q (q (w 0x13cc3f0847903ba 0x80c25784bb10ea 0x1f82101c98503ba 0x261443a84bb89e6) (w 0x19a424d44cd83ba 0x1dac5298ae8899f 0x133c1928393159e 0xc2454e81fb0dca)) (q (w 0x2bb400e85870046 0x29bc1b983570406 0x13cc26684dd06da 0x2a40ee898510ea) (w 0x133423c84da899f 0x261443a84f3099e 0x1c2a266c29f03ba 0x1332267c6e50b0e))))) (q (q (q (q (w 0x1336101857f123a 0x15c09383090409 0x135626a84b90872 0x6b453781bd0971) (w 0x2d403680770106 0x2b3c01180a90462 0xebc01c406d897e 0x1b4574846307aa)) (q (w 0xd201cc5a50b36 0xd601b89330b0e 0x165c27184d50071 0x76c14f8aed03ba) (w 0x2c9c448832303c2 0x131c05480370366 0x133415c84cf006a 0x165a01ac2030afe))) (q (q (w 0x13ac4d189cb116a 0x131c01b8985006a 0x5d4311403583ba 0xe60bb865d0e02) (w 0x1502036c3731141 0x10dc34380ab034e 0xfc401483730822 0x62407b4083918a)) (q (w 0x6ac21740b58062 0x5de5848aa902fe 0xd40c4c5471179 0x23d413d87e4837b) (w 0xd410f8a29037a 0x1be42c6873c806b 0xd1409841bd806a 0xb5459e84168263)))) (q (q (q (w 0x2ec09a42038656 0x7742ad8150826b 0x1bd427f86f2868b 0x1c1c0f486dc87ab) (w 0x1c14453870c83d3 0x10be03183110e12 0x9f607e827d01ed 0x194a25fc5070cc1)) (q (w 0x27bc3758103020a 0x41625f86588207 0x12fe32c82eb0df9 0x1b52263c50713d1) (w 0x91451344cd94ce 0x1e5c2a287d0899f 0x136e19588e089ab 0xc342d0813108b9))) (q (q (w 0x1d1a098c2eb061e 0x5e4324862b14a6 0x85a187c17102ea 0x9ec47a421789e6) (w 0x62651487e50312 0x275213dc4751651 0x142e23a83310cd2 0x18e216ec2dd12c5)) (q (w 0x1446316863f02f2 0xb7616e817f1501 0x1c0428fc1710cb9 0x21b216ec51105ba) (w 0x1c2428681510a56 0x11cc2ba849f0f66 0x117c1d7841f00c6 0x114c0be841f00c6)))))) (q (q (q (q (q (w 0xa74367870d0c72 0x34c06d87ca82fb 0x62610f818888e7 0x29f20f5c1eb06a5) (w 0x18321a9c61b145e 0xd4c0b3816b145e 0x14361b8849886a7 0x10ca288c365066a)) (q (w 0x149650183f106c2 0x546031822b02a1 0x28b2293c77701ad 0x84418452b853e) (w 0xc3411982228a5b 0xb5459042238622 0x6ae0d586ec8a63 0x1372210c3710841))) (q (q (w 0x1ff2299c371137e 0x1404310426184c2 0x93e0da824e8a73 0x56229dc58d0cb5) (w 0x1a0a2a0c10f00ea 0x1fea2a2c55f13ce 0x27141c045498952 0x152400b454b938e)) (q (w 0x260c19145578ac6 0x153c44088db0a3a 0x8a421489b3160e 0xa1418585f1048a) (w 0x158c00b89e7058a 0x122a114c55f0aae 0x10a62af815b08ce 0x13d42cb82e5050d)))) (q (q (q (w 0x10a42b483230e1a 0x42c4e18563002e 0x155c3418285152a 0xc8a143c9e70abe) (w 0x2ca421b442983aa 0xa1414383f10d96 0xa1e1628563002e 0xfc421b80ab1161)) (q (w 0x14744eb86068a3b 0x11d42af83f10592 0xe5228ec563002e 0x2b442643958b52) (w 0x10442a68b070b2a 0xebc1ca862b131e 0x1cbc1ad8683058a 0x5c23a875f0ee6))) (q (q (w 0x147454a855f0ac6 0xa142ab89e7050e 0xb143f584b2858b 0x11b42d185a90ee6) (w 0x14742b1801708ea 0xa142ab8229050e 0x1a0c2d1844c8453 0x2a542af84750ebe)) (q (w 0x155c4f382870a3a 0x5c142822907c6 0xd5c17742c58ac6 0xb1439783350f5a) (w 0x2a5411483e307d2 0x5c14282870a3a 0x155c4f386830ac6 0x89c10242298abe))))) (q (q (q (q (w 0xd8c27685ed0a46 0x5a102c3bd1442 0xa143d185630312 0x23b2113c229002f) (w 0x8a63f383d307d2 0x2132143c44f11d9 0x151c469853d07ea 0x6160c28540858b)) (q (w 0x10a2162c2c51451 0x7c42064363866a 0x76180801c83e3 0x1b221cac2f51295) (w 0x17c044401d803a 0xb3c216820b008e 0x1440b40478266 0xcdc04583ac800b))) (q (q (w 0x79448f405f86da 0x4ce0318a088113 0x19120f2c3050d6d 0x264a105c63b0a06) (w 0xd1400e43d38a52 0x22341148462868b 0x80e18f82028453 0xf1c214c33509a9)) (q (w 0x2b414c8268885b 0xfa413c841104c6 0x118c4af83cd160e 0x223418f890484c7) (w 0x267c394429992be 0x18ec03182990c7a 0xc9c4af8321111a 0xa66131864108f2)))) (q (q (q (w 0x1924031881f0039 0x21940a989ba863f 0x54e18f8643127e 0x24fc1ac84cf13c5) (w 0x65c40f80230c86 0x257c1fe864902a6 0x18ec131801d08ce 0x2440318299085a)) (q (w 0xa405586308123 0xf9c09f82db0822 0x54e231895f079a 0xf6430680910c79) (w 0x18ca048c15308c6 0x62400e41538612 0x8c288863a8533 0x140428186430c82))) (q (q (w 0x11b443542db89fe 0x26e444983e30c6a 0xb6c32080230052 0x24432280d70a02) (w 0x247431a431f803a 0x2b4400e831f0ac6 0x11d4449431f8c6e 0xb6c32186410046)) (q (w 0xc7a16dc4ff0a02 0xb6414141898312 0x24041c9860c8507 0x118c182829d0506) (w 0xc7c0a9862f0c72 0x18cc0c480910c8a 0x2b4c0418aa88507 0x191418f82db01ae)))))))) (q (q (q (q (q (q (q (w 0x1904324855d0122 0xb3a048c1890506 0x28340484189833a 0xa0e443801c8123) (w 0xb3e21e843f0fbd 0x2a9a16cca290039 0x720a9c63f02a6 0x1bc36942db8d8a)) (q (w 0x32c048431f8c2e 0x98e131801c864f 0x721c9c7e70a45 0x15ec00e43cd8f6e) (w 0x19c425b82b2889f 0x54c31c42b38772 0x12ce03189f482a7 0x147630881670c19))) (q (q (w 0x14740bd816b0c5d 0x5ee031830682d7 0x1b4a183c7f50039 0xfc400e451d82f6) (w 0x15062a7801c87e3 0x7229ec53d0039 0x11d400e453f8a7e 0x99e133801c88eb)) (q (w 0x7223dc52908f5 0x18c18845378a6e 0x9ae294826a8623 0x117a1fcc52907f1) (w 0x18c22e445f80c6 0x151e2a3801c88bb 0x15ca2a6c54d0039 0x18c2ba454f80c6)))) (q (q (q (w 0x156603185708aaf 0x721f4c3e90039 0xfd400e43ef87de 0x145e031851687eb) (w 0x1682289c0630a25 0x18c186455d80c6 0x14660318518861b 0x1fb22b8c0630f81)) (q (w 0x14a42df45738a52 0x11e629484788aeb 0x722bbc0630c15 0x18c3c6457b926e) (w 0x160e4ad801c8b03 0x26da2c2c529135d 0x25e400e45898a52 0x15a62b4801c8b1f))) (q (q (w 0x722c9c7870039 0x253400e459b92aa 0x15b6031856c8b3b 0x722cfc0630ba1) (w 0x14a420745a191d6 0xcfe294833e881f 0x26c222dc45b0039 0x14a414b45ab8a52)) (q (w 0x78e0f1801c852f 0x721fbc3f70039 0x18c3bd45af8d96 0x16d603187908b67) (w 0x722dbc9d70039 0x220c00e45b18b62 0x16ee361801c8b73 0x720abc1570039))))) (q (q (q (q (w 0x18c24145bf9476 0x9c6138801c8907 0x722e3c0631329 0x277c00e41fd83fa) (w 0xa8e03182a28b9b 0x24f22e7c5291511 0x14a450b45d180c6 0x179629487948ba7)) (q (w 0x29c22f3c5291375 0x232400e45e98a52 0x17de563801c8bdb 0x722fcc52915d1) (w 0x14a454e45fb960e 0x182e594801c8c03 0xb5a306c529128d 0x202400e42d780c6))) (q (q (w 0x1886462801c8c23 0x11420aac1550039 0x14a4274445180c6 0xec603183b089d3) (w 0xa3a311c7fb0039 0x18c430428f80c6 0x18b644c801c8c53 0x7fa317c0631469)) (q (w 0x14a405441ff8a52 0x77629481dc8153 0x720d0c5290341 0x23d400e421f843e) (w 0x20e041801c8c63 0x130a319c7a90039 0x290400e44c38a52 0xde29480368c6f)))) (q (q (q (w 0x482036c06d0039 0x18c098412180c6 0x7a603181e88263 0x72162c2c50039) (w 0x142c00e463f947e 0x9ee13d801c8a17 0x7229cc0630a71 0x274400e46479162)) (q (w 0x1496292801c8c9b 0x72111c0630445 0x18c1a245498a92 0x8a400e40638a52) (w 0x83e107801c8453 0x186a00ec1870039 0xa9c0de418794be 0x177c37a4345955a))) (q (q (w 0x193e3d180d68a53 0x35a32acaf30e8d 0x159406b465b951e 0x35a332c5e10cc7) (w 0xb9418646758ea6 0x90c11f800e8d03 0x1ba428386f2847f 0x165427a89a88487)) (q (w 0x89c06b46858b2e 0x1a8652c87368d2f 0x35a352c56101ad 0x5ec36f46ab8f42) (w 0x1b7c58086d28d6b 0x209406b46b78dba 0x1af60ee80d68d77 0xdda35fca530c2d)))))) (q (q (q (q (q (w 0x18841f883850106 0x5d435f86d6870b 0x34235fc6cf02f2 0x1b060ac809900c2) (w 0x1b0e52988ef0d9d 0x1ec08681c30d15 0x562049c09300ea 0x3f2362c09301b2)) (q (w 0x34418485f1049a 0x3044c786c5021e 0x11540f080f4821f 0xb1c17c82fb01a2) (w 0x24c04b810f0296 0x43409c80b481eb 0x3d403080d102b2 0x34405a40938126))) (q (q (w 0x1b04030810d0272 0x3da049c0930132 0x1ec068868b0176 0x115203ac09300ea) (w 0xec0868a63071e 0x56c36180750062 0x1d435f865080eb 0x19b40c686d680eb)) (q (w 0x18d4328815d02e6 0x246436b407b80ea 0x1d431a86cf02fe 0x250c336407580f6) (w 0x1ee03a861702b6 0x1b3c0c080a50dad 0x1ee03a861700f6 0x1ec32881750d9d)))) (q (q (q (w 0xb5a03ac0750c2e 0x223436786df047a 0x1ee48c861700ea 0x1b4a049c4590d65) (w 0x46c271836d0c5e 0x2a40ee82f70b2e 0xebc11e80d70986 0x246423186170d9e)) (q (w 0x2a3c36d86df0a02 0x257c4d38990816b 0x34626180a903ba 0x1b4c07ac50901ad) (w 0x2a3c36d888d021b 0x145a05ac0b501a2 0x165c18084e30ed2 0x34436f891905ee))) (q (q (w 0x118c1d780d70986 0x15f411e852a81a3 0x10b406f84030dbe 0x9d2087c0750ee6) (w 0x1b7a08dc49f0952 0xa7c188823d0212 0x43c08d857f03f6 0x185c23386cf0322)) (q (w 0x1d4068860d1232 0xdfc18640d1816a 0x1d41fe829d021f 0x1b7405a895f0d9e) (w 0x140c36f8a2f0a0e 0x223405ac6d301a2 0xc4414f8a6c81a3 0x644367807b047a))))) (q (q (q (q (w 0x118c23386170256 0x2d406886df1232 0xb940a040b580ea 0x2d4052866d05b2) (w 0x1b7c36789190c2e 0x257c2c7822881a3 0x1ea068c0d1016a 0x46e068807b945e)) (q (w 0xb9411e8a3d0dbd 0x29c36e830d05ae 0xa7423183850daa 0xc7c30b86d300ea) (w 0x294336811b1232 0x28bc06880b50d9e 0x3461138aa0814f 0x41633b84410209))) (q (q (w 0x87c142839501a1 0x4e606b811b8ac6 0x263c3f383610c41 0x8644e5894905aa) (w 0x52e27b85830b2e 0xc0c0acc03501ad 0x4e009875282bb 0x35a0b9c0ff13e1)) (q (w 0xd423c88590026 0x165c1ca85d7042a 0x5d60a5811b09ee 0x56c23383090ff9) (w 0x100c0b98436831b 0x13dc17288cb0b0a 0x52e0a581751296 0x23320b9c5430ab1)))) (q (q (q (w 0x1b941588023031a 0xb94142814b0df2 0x5d44a582fb05ea 0x1c3418786668297) (w 0x6ac0c08ad482eb 0x5c438041819612 0x54c16e88b7083e 0x3640ad883482e3)) (q (w 0x18540ba8171131e 0xbec27b80390ffa 0x119c0d981b7057a 0x252c0ad814b050a) (w 0x194c0bc86ec82e3 0x279c3fe41758dca 0x1ff20c6c2fb076a 0x67c4a2875302ba))) (q (q (w 0x63401c8249147a 0x2b2c27b811b02e2 0x9040154039876a 0x26f2015c1b3128a) (w 0x7ac07d415d9392 0x1c1c31486f281f7 0x2b6406b41718cc2 0x4e60548138831b)) (q (w 0x8c3ff885b0025 0x52c09c847909ee 0xac2eb81fe8273 0xc34372402b89ee) (w 0x2bd44f841b38562 0xb940d980230612 0x13dc01c821d1296 0x52c56581390056))))))) (q (q (q (q (q (w 0xa9c2ac402b850a 0x199c32a855c8273 0x2a042ae41b3875e 0x52c08d81b30272) (w 0x148424f8acb0072 0xe627b8523075e 0xe43a381390e01 0x46c27b8521093e)) (q (w 0x13dc3c4802b043e 0xe4a01cc4f710be 0x13dc2c185970432 0x1c32015c02b0072) (w 0x6414440398622 0x14142da40198516 0x46e36d86cd0daa 0x1c020a5c17f0a3d))) (q (q (w 0x52e0a9814b12c6 0x5fe2d7860b02ad 0x16dc34580ab0c8d 0xfc4310843700b2) (w 0x160c0ae83228367 0x57623a84a309d6 0x2a3a0f5c4eb0af5 0x140c37a41ff8802)) (q (w 0x87e28186de843b 0x152a113c5ff0f95 0x9262ea893504fe 0x27b2126c2450482) (w 0x9d61618245098e 0x35a13fc50101ad 0x2c4c3e642898ab6 0x2360468022857b)))) (q (q (q (w 0xb1e101879d0f59 0xb5e0ad814304a5 0x1cfa16cc4990045 0x12c16b41238246) (w 0x1640a1404b80a2 0x4743764051809e 0x64402842d78e62 0xbd6215885085bb)) (q (w 0x1c22187c18f13fd 0x140439a431f82de 0x2b8c08e83858e72 0x216431884bc871f) (w 0x6c4191803d06aa 0x68c0d681a7035e 0x10a43b8822101d2 0x2474057879b07da))) (q (q (w 0x2b0a110c3e90816 0x13843d384bd0742 0x68c0d681a7163e 0xe4e043802286ab) (w 0x72a1aac3e906aa 0x13721cac51108ea 0x1dfc1b88351110a 0x1a3a1f6c08f100e)) (q (w 0x2c7c57f83010b6a 0xff605780870d36 0x1e8c1fe83ed06a9 0xe5411083e9015e) (w 0xd5648e840b01b6 0x21c0d681af0c61 0x36c05783550046 0xd541c981b086ab))))) (w 0x1aac0db015e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,136129065463146919049809389030130734678022),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1121528814071758959),(11,15436013623),(12,88860401632674591803850792),(14,1080988718964031599),(15,302093037066712476841127903264),(17,174),(18,1171591),(20,1720455),(21,16174653495),(23,16711614645),(25,14698078355),(26,16711630971),(27,102265118482547),(28,1116958682044039200),(31,7416298266895443984529),(33,14094557385),(34,1080981022584717469),(35,166075409194569132504813759587516560916497),(36,4501343356396132057099),(37,5829837739211504050209),(38,539798683504857145659517730962),(40,914318695823736971),(41,14698143891),(47,1058466322848276615),(49,128650981564526),(52,1058466322848489614),(53,132506923434153),(54,1058466319492538482),(58,12214255649),(61,9150598484287764537398),(63,114363102011527),(64,1121528813870399695),(65,15772377202),(66,8523413689381267292294),(68,127006882013353),(70,113809252540446),(72,15100739608),(73,12214255646),(74,136905372819534),(77,123709018054809),(82,15100797085),(83,123707273224246),(84,14630740083),(90,1013409982253522998),(91,7748434236364347834515),(94,64383048328715367900954771),(97,1117021362663121002),(98,8855419025868774957083),(100,1085496717511106767),(104,9150670530336930062391),(106,113809252556943),(107,8188248174),(111,15101231311),(113,299615645720186720917079195665),(114,136905372278937),(115,71032435475475663296454746),(118,680108418677530674),(119,1085496718383653069),(122,67078128984143),(125,70426718083504490834690182),(129,8043618172539943247899),(130,70730204155699236679983197),(131,123615100291544634567647238),(132,136905372786857),(134,7600878280578645680182),(135,1085496707175088160),(141,69521278246026909078872118),(142,4501415426636164587551),(143,120410684883144),(144,69521499751073184987594848),(145,1053968771675185248),(146,8707921672962785812686),(148,9150422813657874776121),(149,123709286916303),(150,8043618172539877081231),(151,4353724365611158724633),(152,16617317568843919526204783753802522650),(153,292766964819157017),(154,56826413324833400894414988),(156,4464643554372395474999),(158,132506923475142),(159,14698586266),(160,508942496047554577),(162,1117019165250486383),(163,8264988108623579283489),(165,123155772538913),(167,1117005969499996217),(168,1053944575305826368),(169,123155503128600),(170,1040451924674576498),(171,14698102898),(172,136901680873582),(174,1085496718316494962),(177,86871888371745),(181,711652313672458273),(182,1008893188151312417),(184,8633913981795782033440),(185,1103448437078949944),(186,1008908581581832225),(187,8265123232005428830241),(189,67077927714871),(190,5030619468535811528020140518539295),(191,1017933924792713330),(192,8265123232004891959329),(193,1121528813870227632),(194,716158662482206859),(195,1116992772810154000),(196,20272877118744098060168282565647745034),(197,123155906756641),(198,8634112156673135001658),(204,129207784661197),(205,8670956117324985655441),(206,32040223802813787805122570),(207,1085497266461343889),(208,1103501769634365555),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,1008926175781675104),(214,92918531571846),(215,95117554827398),(216,99515601338502),(217,120408737988662),(220,194620672491619),(222,119859250684024),(223,11744575542),(224,1121523314097250473),(225,5903665253401217884300),(226,127558852354183),(229,8523413684433464967302),(230,38219138714800128892264596842663231622),(231,1035927981531652230),(232,62568626568112847784632374),(233,292173496492882008218435657760),(234,113813212414094),(235,297137347494716231541116469282),(238,15704481907),(241,74962256311735308865028210),(242,1499200),(244,9150639002935414358048),(245,136905372819570),(248,1121530463137849554),(250,4538408008269372596241),(251,128657961730171),(253,1121523862779265176),(254,927828392308236318),(255,8338860666506819068019),(257,132505044328587),(258,8892389103253648261258),(259,1085481322133446801),(261,1080977170468036632),(262,1116992773347090489),(263,129754990026866),(265,302090920856209824533436432410),(267,15772434605),(270,1080966172600033338),(271,1080963973576777782),(272,71032177360690563863683186),(273,71333006696401531641987104),(275,5756041752418271895585),(276,132506588029042),(277,128655343706176),(287,810745251450986635),(289,1053955574985515066),(292,1121528813869957288),(293,8892141388778314014750),(294,1121528813869998255),(295,131953543487632),(297,86871888756769),(301,39216647955993635042601702099306913932),(303,13289054375),(304,10604478497),(305,16175079538),(306,544971293066715168),(307,842271545871089778),(308,837769598330101906),(309,819754100241612915),(312,1058472919582457970),(314,70729761316759426506784879),(316,1482931),(317,1058472916428152946),(318,815239503753166984),(319,67078129066087),(320,481935193277063182),(321,1058472919313989746),(323,126457931768014),(324,67078330409070),(327,292766415130451997),(328,134156593733841),(329,16712081633),(330,981871590655082529),(331,136355616759923),(332,2039922),(333,1117024664621293736),(334,136351656902713),(337,292764215100571665),(341,116009685147786),(342,8043708259925788049435),(343,118479157797546218477649944),(344,1116994974383554617),(345,74962256073004392680521758),(346,8855419042361449373723),(350,8264852994036614610977),(351,136351858475160),(352,4501523500931586908186),(353,131957100494959),(354,1121520564512931954),(355,1085484072321990795),(356,128657559011467),(359,117269494288334069109948482),(362,132505379938511),(363,554663030919757647801383206943),(364,113813011087499),(365,124259512238194),(366,8301949150215586087051),(368,123616834470152191827386402),(375,409872651033993247),(376,1117025214175510701),(378,1058466322848465035),(387,1062978720179241074),(390,35738154893344),(391,5792971277609987088523),(392,35737886392352),(397,14499591248083033849922),(398,508942495779127313),(399,1080925489729904671),(403,1013393482733314071),(404,1468229558448218118),(407,596734554919356978718689050764),(415,119860794826867),(418,8043618185731868467257),(422,1012669107979486760398422941730),(425,1013396237485088799),(426,4766906062493745623798528689168498),(428,15772000413),(430,2028466290842674116885172300431366),(431,549505682912428097),(432,8265082710607321956496),(433,1040448076048302222),(434,127007485673606),(437,1121523315976298665),(443,1053962723422486732),(445,35738154827808),(447,16175161405),(448,1121528813870399654),(449,32947139713123221101887532),(450,1080990369036755034),(451,1058470171138973835),(455,4868347823187792083966686818549791),(458,71032915230475504558588018),(459,360331405865566222),(460,97311141625888),(461,495439944778039310),(462,1058470170803470504),(467,128655343706179),(472,436899196936232992),(474,1843233),(476,1116992773749678110),(479,13892763783),(481,15705260155),(482,131956831281216),(486,136903291977842),(487,15704932475),(489,1117021914432864371),(490,1080992565912526906),(491,1121528814205804689),(494,72846340929954487597588656),(496,1053955574717079606),(500,14295916658),(503,117112149532786),(504,14698569842),(506,14161174642),(507,120407060537458),(508,981901281160478835),(519,127008224387187),(523,132505044336841),(528,1062978718568669323),(529,297135835857880420980431011864),(530,1067469673812541582),(531,136904701190297),(532,15503851727),(535,614090803520759256538304348192),(541,16711614569),(545,123314123386407213708361757),(546,1116992773615968284),(547,579423646275164640662382043167),(548,508960090113040416),(549,8892389113699881304244),(550,36876185511350615042121759),(551,10067533938),(552,68008940267284170283630647),(554,819754099772031030),(555,927841586246377526),(557,12282126450),(558,53332488683552),(559,53332220182560),(560,299615645720186729164557385760),(564,71032730812567764683939986),(568,14295441555),(569,84122774093888),(570,129208120270962),(571,15705358563),(572,15436898419),(573,15705333875),(574,414381198463688735),(577,112434565867713786131447860),(581,1117015863494377505),(582,1117024661197946937),(587,981886981267898432),(588,932356186829086859),(593,1085496717980950733),(594,436897547735801887),(595,13282196222757367775272),(601,67078129066063),(602,67078330368055),(603,8855148803290908991518),(604,14698496147),(605,15772000427),(607,927827290380279867),(608,9150670557827942711496),(612,302093037177474018723880124459),(614,8043618185727237677083),(615,1085496718316134569),(618,127007553347782),(621,1058462474557808839),(623,1044962122311000233),(626,8634058125027579117706),(627,129207314800787),(628,75264524664628514315952243),(636,549504033108009025),(638,1008919576832491553),(645,1058472919515086962),(646,1058459725174530187),(649,508967238281003088),(650,1080981022584717456),(651,508967238280806448),(652,508967238012370992),(653,1067481219825541326),(654,7600878280578444410958),(658,8265127748253063970930),(659,1080990366084055158),(660,1080966175620202557),(662,114363102060679),(664,614091105900292572029103235270),(665,1062978718636040331),(667,134705409843314),(668,67077793439799),(669,981870488928608284),(670,134155586650226),(671,134154512908402),(672,16443154546),(674,136347428249630),(675,16712114290),(676,136905372786802),(677,9187564043223227007144),(678,16443416690),(679,545000433883217976),(683,545000433077911608),(684,545000433883349048),(686,53332488618016),(692,15168348274),(694,66528171901019),(695,1085494517749383337),(696,436899746758787103),(697,136347428741184),(698,1062974317032202355),(699,436897547668414481),(704,436897547735531551),(705,15839436914),(706,136355281272947),(708,119860996128883),(713,1058473471284658290),(716,1008926173902356513),(717,117108525703282),(718,124259109585010),(719,15101239470),(720,1062978720179503218),(723,1053965468711075873),(725,119860660609139),(726,86871888822305),(728,124259109650546),(729,292766414593564689),(730,64878568759355),(732,124256962101362),(733,8338874179505261527154),(734,14351864145614343323654),(735,1121525515335155826),(736,14315123789751604543522),(737,15089887040847405711394),(738,14499591230488700059682),(739,549504033309188127),(740,3187015),(741,10884029392041627942946),(742,1080950779638833182),(743,6715425585332478730355),(744,74962256289192566078259256),(745,136354877857907),(746,136905372786872),(748,80273610948675),(749,127007620407462),(750,711649014735487006),(751,1080949679992578107),(752,1035908187906162790),(753,15052993570294320398402),(754,9150666051479267827827),(755,1117027409843110003),(756,1117005965272440910),(757,123155906691105),(758,1099007517198532722),(759,1080944184179867760),(763,120407194689650),(764,1008908579367706720),(765,14295646322),(766,13288808583),(768,837756400364838942),(769,289712427268365160154757873716),(771,1116972981198831736),(772,1053922586415644778),(774,136351656632435),(775,945855989319712920),(776,1017928976990388338),(777,4464621029226963206169),(785,16712007794),(788,292766415130460189),(790,1058473471284396146),(793,12147990642),(795,16711041085),(799,14295728242),(803,14698070130),(806,14295416946),(807,1117019163639890030),(810,9150593986731289845789),(813,1035927978041565294),(817,67077592113207),(818,69518621698681124779049015),(820,13288923274),(821,128656685785152),(826,1053968770467315830),(827,1053962173397459034),(830,126457662529600),(832,103908211359776),(834,132504574460085),(835,98416425255046),(837,819735405792378934),(839,837749804301860922),(840,1121530463741853896),(841,15101173963),(843,1085434587788042295),(845,981864992377716826),(846,1058472916629209118),(848,1080992568060010586),(850,67077927714919),(852,136354877857856),(853,1080992568865407094),(854,544988887132012576),(856,1121528813870219464),(858,8855256877590693937262),(859,594281948618308254591238062134),(861,1080992565107310710),(862,128650780237934),(867,508963937799643153),(915,7674566194725924208775),(937,128658297176175),(949,508960089509019718),(950,131956832059503),(953,15503868111),(955,131956831797359),(956,9150621011629736509529),(958,9150666047626010296409),(960,74962293200719308109021391),(967,508950193568473105),(969,129207314825423),(971,13960339591),(972,14698102931),(973,116562259992721),(975,128657491705979),(976,131957100691567),(977,136354878374007),(979,129207784546474),(982,1085484072322023622),(983,123709286514833),(984,8634058125027780444298),(985,132506923630800),(986,481935193277063238),(988,132506923581642),(993,123709286867094),(997,80273610948672),(999,594245071879327059109264850984),(1002,986404880519848090),(1003,15503843478),(1004,13490135175),(1005,1117005969500332110),(1006,1117015865104793657),(1007,14315123807345938333762),(1009,1080977170870689822),(1011,132506252378321),(1015,136351656632384),(1016,1117015865104982112),(1022,123155906789409),(1023,9150670557827942441133),(1025,1085494517078286505),(1030,1080992564033478686),(1031,1035941174596984862),(1032,1053955573106466846),(1034,1053965471932342368),(1035,123314123386405014953541657),(1037,720662262310920328),(1038,1269907),(1042,131957100232815),(1043,4058644027621698166801),(1044,129206173802669),(1045,1080987070167130256),(1046,136351858475181),(1047,75264192109763250392547383),(1049,7674750867052342616200),(1052,15638208713),(1053,1117021357562339383),(1054,8265127720761850642528),(1056,127007687368839),(1060,508966138500882511),(1061,8855274911783164182555),(1063,129207784136843),(1064,1058466322848465038),(1065,72846488503903778604712080),(1066,129207784038539),(1068,132506923581610),(1070,127008761307302),(1074,16376537323),(1077,36876591447815424003498039),(1079,4464643520833666670617),(1081,4353949547791953354774),(1084,810742502202261534),(1085,680108418677530662),(1087,98967590600768),(1088,1933493),(1092,1085497268072161425),(1093,433326771706860244160326934561),(1094,16175079631),(1095,1058466323049865370),(1096,16711852220),(1097,127008761045127),(1098,549505682912428129),(1099,8080619758623225168006),(1101,98967590625448),(1102,13893181590),(1103,1117025214175502509),(1105,127007486197902),(1108,129207784300717),(1109,14094131347),(1111,127558852821199),(1113,129207314784410),(1114,851282596235452572),(1116,1058466322915647686),(1118,16712106153),(1119,1085495068646342832),(1120,1080979921528905840),(1121,1058459725174284427),(1123,136904701657289),(1125,1999021),(1128,1080987619922919581),(1131,132505110650929),(1132,132506923376816),(1134,7785453852792479875210),(1137,8265123232005697019962),(1138,129207784562893),(1139,132506923630768),(1144,15772262588),(1147,1053968767246000158),(1148,15503401095),(1149,116012168577171),(1152,123709286916241),(1153,8892141388779454971934),(1155,120410080518283),(1156,13289054361),(1157,544997684231815238),(1158,129207314391179),(1159,1103511116020621519),(1160,8855364996965891448886),(1161,1085496717980852429),(1164,15100780689),(1165,932356186828890247),(1166,183),(1169,9150670554527864299720),(1172,136904701657257),(1173,14027432124),(1175,1040455772629491847),(1176,4501415414540529909791),(1178,136905574195431),(1181,136905305669845),(1183,16175161525),(1184,4501415413990170116127),(1186,1121528814205984944),(1191,837756402579759239),(1192,130305752514731),(1193,8080619762471717273746),(1198,4353900032388126859334),(1199,16175079636),(1202,16711852201),(1203,1121528264315732168),(1204,8707921672960638042284),(1205,8634058125577939419334),(1207,680007),(1210,1117021364273741935),(1214,132506251927697),(1215,134156593750204),(1218,2039989),(1220,16712040629),(1222,6936696433977169420427),(1223,132505379938449),(1230,4501298320399858393117),(1231,8892389113699881304268),(1233,136905037021384),(1237,15503794326),(1241,1116991675178483832),(1242,15503376519),(1249,132506655146185),(1250,124806650757288),(1251,98967590600871),(1254,15101198369),(1261,14698127507),(1264,15772237997),(1267,159),(1268,1053941280395296874),(1269,16711590041),(1270,927840490828922958),(1272,517946946456313882),(1273,128655343706227),(1275,517946396499173398),(1276,127007485714570),(1283,15101141191),(1286,187),(1288,2373324208112046637570627813646370),(1289,1058470171944280203),(1292,1058466322915647623),(1295,129206509478058),(1302,508942495779258400),(1303,15100780697),(1305,16175161461),(1307,132506251952273),(1310,16175161532),(1313,132506923434160),(1314,15100797081),(1315,8670987648569691291822),(1317,1085496717980680366),(1321,15100747921),(1323,9150404801458388541468),(1328,1062978719373934731),(1330,1013430326843285711),(1332,941312800562167878),(1333,7563885732483294199953),(1337,495439394216599566),(1338,134152902312092),(1340,74960116241692341310070841),(1341,810742502202245148),(1343,1080962878159519856),(1345,102262836715584),(1346,98967926169768),(1349,819742001586921502),(1351,126456051982451),(1354,1117012566570098778),(1355,1053944577990287390),(1357,1053944579600900150),(1359,981886983952359454),(1360,1116994974384054330),(1364,981886983549706264),(1365,1117024661198004336),(1366,981886985562972214),(1367,9150512885652569923662),(1370,8855274888140710928435),(1372,1117019163908300858),(1375,981897980947685454),(1378,8670987639219748421766),(1381,16174653597),(1388,1053968769125048378),(1389,1053968767111782428),(1390,1053968771272532058),(1391,1085496717980680375),(1392,1035947773545898086),(1393,1080990366889271354),(1394,1080990369439408224),(1395,1035930177131929702),(1397,1080966173405634672),(1399,1116994970424639603),(1404,1117024664419237999),(1407,8855473063568490938479),(1409,8043618165941666365563),(1410,48362825755862776908226697),(1412,119859250683968),(1413,711654509541597217),(1416,1035914782559707169),(1417,5829828728713110102049),(1418,8043618172537729196065),(1419,1080983769819603056),(1421,128658296397888),(1422,8634112134683976319087),(1425,9150670557278186627245),(1426,1035941176476033082),(1427,851282596570955932),(1432,134151224402075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15942da8a0d0d1d 0x1a2c34d85e115fe 0xeb41d5837105aa 0x2bc06d839506aa) (w 0xd561f4840b123a 0x2aa4460861315c1 0x8c411980d70072 0x150c217403989ae)) (q (w 0x8cc12782690a7a 0xe4e14e87a30462 0x226c2dc8277041d 0xe4c4a8822503da) (w 0xa7415f80391152 0x1e5c16a86230f46 0x8840b6812107d2 0xeb401382830036))) (q (q (w 0x840ea8323069e 0xc043cb83e90816 0x24741aa80e90046 0xe3c2e6401b815e) (w 0x8c180801b0b4a 0xa0c1d682d506ae 0x3a401380210f2e 0x2bc1f183e906aa)) (q (w 0xb5a00dc40b123a 0x219441540398ae2 0x68448e80e90f2e 0x102c00d8589015e) (w 0x5b657f80d68243 0x10a41d28a8f06e2 0x48406d88651056 0x2a405781a1123a)))) (q (q (q (w 0x486205801b0b12 0x173c054886502d9 0x6b40d781b106ca 0x2bc0d0891d01b6) (w 0x13442c8416d8036 0x7b649d81d590ba 0xeb428081d50ef1 0x183422f877d01ae)) (q (w 0xb5a107c0a90042 0x7b41078679141a 0xebc1e583ad06ae 0x5b4074807f0042) (w 0x2bc0d0891d07c6 0x102c00d85890152 0xaf200dc2ab0242 0x6c057818b01b6))) (q (q (w 0x6e20581211186 0xbd40d181a709c1 0x6c428836d0042 0x1aaa00dc40b015e) (w 0x2474155885d151e 0x6c1f8847b03ba 0x1fe20583e70f5a 0x126441281ff01ad)) (q (w 0x102c48e87ad00fe 0xfc423d81dd07ce 0x774355407f8036 0xaac42e8a8f0243) (w 0x6c23d807f06de 0x35a0b6c3f1123a 0x5b416a852d163a 0x2a3c0ee83e7015e))))) (q (q (q (q (w 0x1fc1b782ab10ba 0xfc448e801b08f6 0x19b4331867a80ff 0x1fc1e188f7123a) (w 0x176c1b1416d8036 0x102c26a82ab13f2 0x35c2bc854483db 0xd8c1a788af0a6e)) (q (w 0xb54406808d07d2 0x1fc1e180af07d2 0x135400d891d0cda 0x35a046c16d0816) (w 0x83e1e181ff901a 0xc0433783b913ed 0x9c042820f0102 0x23423d8a8b10ba))) (q (q (w 0x2474063866d02da 0x1b32040c07f0036 0x1252046c6d5023a 0x35a0b6c47b0522) (w 0x6360c6811d15ba 0xc0424c8357151e 0x19a41e1816d039e 0x5b62c4832112d6)) (q (w 0x238c06b811d0d41 0xe604680390ac6 0x9c1808085039d 0x2143fe8038810b) (w 0xeb41ab8059061e 0xebc0b6882b00f2 0x19a401380e912d6 0x2041e1891d07c6)))) (q (q (q (w 0x6c23d80af0342 0x102c2c484050642 0x1443fe403980fe 0xd5c0c6405182b6) (w 0xf0c1f180230932 0x2a3c03f840b0102 0x6c23d803910ba 0x11bc4354079923a)) (q (w 0x21630485e10d1e 0x1e41bc891b0d16 0xc8405783c307c6 0x2a3c03f840b0b12) (w 0x6c23d803910ba 0x1a4201cca0d123a 0xa6454a40798a8e 0x23648e807f0072))) (q (q (w 0x5b608e835705b1 0x2340b682991541 0xe450683c307c6 0x102c00d807f0102) (w 0x4741ea408d923a 0x12641ab80d70d42 0xf0c1f482c707c6 0xf0c506808d0d76)) (q (w 0xb1c040801b00fe 0x206205803907d2 0x2363458b1d0cc9 0x2bc046802109c9) (w 0x1fc1e1840b123a 0xfa404081ed0036 0xf3c331401b8072 0x1a1c01ccb1d0bc2)))))) (q (q (q (q (q (w 0x2bc01089f903a2 0x29941d5407f923a 0x102c03f84e50103 0x209432d407f8036) (w 0xeec1f483791146 0x7dc1d5812b078e 0xe4345408d8102 0x23401089f90d0e)) (q (w 0x102c48e80af00fe 0xc0434740398036 0x11ac0ca82ef011e 0x22e41d2869b06ae) (w 0x2474074840b07c6 0x6c01c80210bba 0xe84270407f815e 0x840d181a700fe))) (q (q (w 0x35a010c039015e 0x6c41b28aff0b9e 0x247405781ad035e 0x4ac1f480a9078e) (w 0x84428801b0756 0x1bd203fc0390816 0x1ec4fb86f10a72 0x1a442338197053a)) (q (w 0x100c1e083c70792 0xc0409583e90152 0xaec2be829a80f7 0x135c118824f0112) (w 0x214403d849b10ba 0x100c1e383c9075a 0x149a03dc3ab0256 0x36c03d81d5151e)))) (q (q (q (w 0xfa420180a900fe 0xeac1d6812b078e 0xaac01c802110a2 0x6c205891d018e) (w 0x94c16e83ac8043 0xc040c640398096 0x15f430685e50566 0x11ec01c846701e6)) (q (w 0xf1c1f484050806 0xd5c0fb83c90256 0x21c24c80810756 0x1c07480230a1a) (w 0x2474205801b0042 0x6e4f380af07c6 0x861e7827904d1 0x1f5a01cc01b0085))) (q (q (w 0x1a5a00dc7730036 0x131418086e7074e 0x6c38780230a0e 0x12e18486728087) (w 0x1bc1cb83af08c5 0xc54189897d0c3a 0x8d4150818880f7 0x16cc151828f05d6)) (q (w 0x40453985a50df6 0x1bc0af83010dce 0x290a001c0030e2a 0xc30e83d9048e) (w 0x10c38c807b0cae 0x13ac12689448007 0x1ee1bf826480df 0x148424f8a330271))))) (q (q (q (q (w 0x1ec38f407f89d6 0x10c38c86fb00de 0x1bc0b786fa80df 0x1c3a001c0030e26) (w 0x1b9a001c0030036 0x161c435406f8602 0x472040c3170632 0x1ae2044c317062a)) (q (w 0xc0c33940038006 0xac4b4408d8006 0x1c64184808d08ea 0x13ac00186730086) (w 0x202021c0430e32 0x1b9a021c0430ac6 0xc33980430606 0x10e1f887928007))) (q (q (w 0x1492046c58d0111 0x1ecc12387e705aa 0x1c4447384eb0b06 0x35c18086e70b1a) (w 0x23e00187170aca 0x191a044c0890ce5 0x121c044871110f6 0x159424f808f0b4a)) (q (w 0x1b9c18480030e2e 0x23433940898602 0x2574387408f8dce 0x22404787110086) (w 0xc6418983090602 0x22600187170aca 0x202025c08d0095 0xc04487170aca)))) (q (q (q (w 0x127c0b9408980de 0x22604486b8811b 0x25438f82a70df5 0x10ec244408f8112) (w 0xc6418982a70e3e 0xa7c00187170aca 0x1c5c04785090df6 0xe9a044c0890006)) (q (w 0xe9c331408f8602 0x22438c85050602 0xe35c80030e2e 0x122438f849f0c45) (w 0x20418c83131216 0xc38d87170a02 0x22635c83010dce 0x2be35c858700dd))) (q (q (w 0x1b9c2c6817f0e21 0x1ae414284750602 0x1ae404480af011e 0x223c0258710811f) (w 0x24bc2ec827b07ea 0x1ae40408475070e 0x1c3c27f87190112 0x1c6c04780d70a06)) (q (w 0x12e35c806f0006 0xc4c00d876b0e1d 0x1c5c001871b062a 0x118a001c04b0aca) (w 0x16a418a831314d2 0x159438b801b0e1e 0xe02580030e26 0x1ae400183050da1))))))) (q (q (q (q (q (q (w 0x78c49f89c68007 0x7242df850b042e 0x164c0ef8475000e 0x20e4191404b8506) (w 0xc0411685b10f4e 0x11d40e585930506 0x97c141404b8096 0x281c191404b8096)) (q (w 0x12c23a87a700df 0xe7c46882fc8103 0x165413c846305a6 0x167442c84f30a9a) (w 0x11d418382710102 0x153453a40818096 0xd2c1ef83231232 0x167a044c46304f2))) (q (q (w 0x17b41f781a30402 0xce419683230a9a 0x13ac04082df0112 0x1ba040c04b09e2) (w 0x11d427880810b3a 0x4ac092404b8096 0x11d4025858308c6 0x1be4c785228097)) (q (w 0xaac46e84ab0935 0x206014833b136a 0x22621c84b9024d 0x118c4a983e71201) (w 0xfd40d1408f801a 0x2f61f580bc815f 0x18e430d81650ce1 0x10f430140e982d6)))) (q (q (q (w 0x14f2079c003087e 0xf3c23a862d011a 0xa2c14682510376 0xcec44b408d8abe) (w 0xfc40ab84150162 0xc8a058c3c3079e 0x26d405741019356 0x16843d3805b0822)) (q (w 0x11d42b4810109e2 0x112a057c0b100b7 0xcec14140b1927e 0x3e2013c9b5004e) (w 0x2ec0c8881b03ce 0x40625881c481f3 0x4e638485290265 0x1d0a0afc81d0f31))) (q (q (w 0x4ae1d7812b0aba 0xb0a0b2c0d3089d 0x37c0b5c76d0096 0x18dc31f8aab01ae) (w 0x283458b813305ca 0x1914384891d0dbe 0x19fc0af84670322 0xd44235416d93ce)) (q (w 0x10640d80f90082 0x3e62b188730de9 0x191438482a5141a 0x247436f8a2f064e) (w 0x5b64f3867f02da 0xc0437a85df13e1 0x279c33f816d018a 0x1b7a062c02302be))))) (q (q (q (q (w 0x3160628173923a 0x283409c418982ca 0x191422780e10dbe 0x19fc0b680c50312) (w 0xd1c07940c593ce 0x153c2ab845d04da 0xb32070c5810516 0x99c13986f5162e)) (q (w 0xd1c29f80f304a2 0x153c2ab845f0a86 0xfd43a6800d0012 0x1d0c22d8aab0ec6) (w 0x260af8739018a 0x36062845d0e85 0x1914079c0d30821 0x1b7c00680090552))) (q (q (w 0x2622d876307ea 0x19fc0b481650c89 0x24062874313ce 0x24079877c8013) (w 0xf32004c3f5018a 0x241fa8411015a 0x361fa80b68013 0x178a05bc0030fbd)) (q (w 0xc18d40c58006 0x4e600185bc81e7 0xe0a083c003020d 0xc22141698006) (w 0x626001881682db 0x4c20c6c0030845 0xc16741318006 0xe0018004832b)))) (q (q (q (w 0x81a002c0870bdd 0x53408141a38602 0x34614280d08207 0x111a0bec60d02f9) (w 0x5c04241ad8722 0x17ac1a98252810b 0x6c62e980d6835f 0x109444081cd0b2d)) (q (w 0x464180843307ce 0xdbc451891d00ae 0xdbc21c8087000e 0x2a3c0bf40078046) (w 0x1c2738ac480af 0x46625c8007034e 0x8120e2c3e305dd 0x7261de84ed0a66))) (q (q (w 0xb4417382e90339 0x3e20cec25713e2 0xb420e5c2a50196 0xc143bb41cd8996) (w 0x74609c85c0839f 0x75650c836d0231 0x3ac22983090315 0x279c2f541df8046)) (q (w 0x11d42dd41e388a6 0x7b618f867e83cf 0xc40e380db0059 0x54c19a850d1626) (w 0x78c011845303be 0xb60f180d513ce 0x239a03ec07d1115 0x1f410082310922)))))) (q (q (q (q (q (w 0x7b40f18023048e 0x114c01684fd0a06 0x146c24a40d593ce 0x27406a8a13024a) (w 0x1f40ad816300c2 0x8c28181ed048e 0x279c229802d09fa 0x284c4cf40d583c6)) (q (w 0x2741e880d50926 0x2c4c10080610462 0x91c03e816302b6 0x8c0f1850303da) (w 0x279c229802d09fa 0x58e011889301ab 0x134c290848f0bf9 0x3540e3823102c6))) (q (q (w 0x8c0f6824700fa 0x78c01684fd0a06 0x279c22981df02a6 0x1b940b7866e805b) (w 0x35612388e680fb 0x24d407285550a95 0x54e1008a6081cb 0x75a0b1cab50dbd)) (q (w 0xc44224826f0692 0x1f8c06b416f86f6 0x77e2ad8894838f 0x78e39085030e71) (w 0x1a120fbc25710dd 0x5a4424420585f2 0x81e11d8237094e 0x146428b821102dd)))) (q (q (q (w 0xca4000820706f6 0x2dc07985c90bea 0xe6c14083b10aba 0x61d9841d0832) (w 0x2de3da81690a2d 0x2dc0d484a70a31 0x3cc2e485f50652 0x107420c843f032a)) (q (w 0x2de00080730766 0x9f2051c0b90145 0x35a05cc0db0062 0x161c06b40f3802e) (w 0x6a62a280d682d3 0x81e02d840b0505 0xfc432380d312a5 0x84655c80d6841f))) (q (q (w 0x27e04f838d012d 0xc8c00583331065 0x1c9a110c06700ca 0x11ac2f5422582b6) (w 0x8964f3815b044a 0x894116c46b0315 0x8b2112c9e702b6 0x882116c9e702b6)) (q (w 0x2e407e80f70182 0x36c23285eb0062 0x279c0ad8225045a 0x88423587fc8443) (w 0x1cfa110c9e702b6 0x1f437642259622 0x16b448c80e880fb 0x119c2f5422d8316))))) (q (q (q (q (w 0x16b211ac9e702b6 0x8d4018818b1232 0x864495403193ce 0x2e407e81e10016) (w 0x943ec8323013e 0xc406d80f70182 0x17ac11087fd0316 0x2e4f383b502b6)) (q (w 0x6aa012c79f01ad 0x45421a4031962a 0x276c3fe409f87e6 0x2e448382bc8173) (w 0x8a06dc7fd0016 0xf404b80f7847e 0xda405f80c10646 0xaf4030805100aa))) (q (q (w 0x62c005815b0172 0xed406d85eb0ffa 0x89c41e405193ce 0x58433740978222) (w 0x70c1fc40db8ca6 0xf6a08ac321071a 0xfe40d0832110ca 0x206c0598b0482c3)) (q (w 0x5860b0805a8343 0x86617d82f9001d 0x6840b087b50b4d 0x17ac3fe83af02b6) (w 0xc9427e80510b32 0x3741a5800b067a 0x5864f383b50316 0x10420d0c5030ad9)))) (q (q (q (w 0xed40c580dd02c2 0x13bc072416193ce 0x3961c5832307b6 0x45608a80b307f1) (w 0x157c2b182990915 0x109c4e281248443 0x3964f580e506b2 0x161418580d50089)) (q (w 0x3940928475091e 0xebc19287b50b4e 0x2c19e859909fa 0x62c3fe85eb0696) (w 0x11602889e7076a 0x1141c584eb07b5 0xc940b087b50b4e 0x1442cc84fd075e))) (q (q (w 0x1161da834b13ce 0xfa402682e50581 0xcbc085898f00ea 0x103433c8743060a) (w 0x8c01680770826 0x142428382250b4e 0x1f40c5815b0a06 0x11427e80510b32)) (q (w 0x1ff400582bd00c2 0x35c4f383b50bd6 0x62c48480750442 0xb602289e7076a) (w 0x11401680d30825 0xb64f383b50316 0x158403a80dd0c99 0x9fc0f640458aca)))))))) (q (q (q (q (q (q (q (w 0x62c00d8225008a 0x1d413f874280eb 0x1e6c00d8225008a 0x279c0c585eb0796) (w 0x28bc1294045805a 0xb402283c901d2 0xe444e402d93ce 0x11601689cc8073)) (q (w 0x1d627e80f50449 0x104419180b314d5 0x1de06980bb08e2 0x2ec069815b007e) (w 0x2cc02085ea8167 0x34c4f3800b02b6 0x862020c9e704c2 0x13409680990076))) (q (q (w 0x144016815b0286 0x2c02082bd00c2 0x279c02285eb0ffa 0x3c407b80a08167) (w 0xaf4030802d02b6 0x2fc2f5800b0082 0x279c02287fd0166 0x2840f080fc81ab)) (q (w 0x56c06a82190076 0x10415e8061005a 0x1143fe85eb0016 0x86c12d40a193ce) (w 0xec01e800f0646 0x51c0968099013a 0x2cc05f80c10142 0x1ff42f582bd00c2)))) (q (q (q (w 0x144005815b008a 0x8b4020802d13ce 0xdc0ab402d93ce 0xed40bb814b0222) (w 0x25a01ec02d045a 0x2c02981570bee 0x61429d81748083 0x5e40c081651606)) (q (w 0x2c0208b090356 0x10601e80d9005a 0x10401b858702e9 0xf601e8a45005a) (w 0xdc2c380db1505 0x169c03682bc8083 0x1f4018858b0172 0xf40208261076a))) (q (q (w 0x2632016c00b005a 0xc6016815b022e 0x99c08980bb0019 0x62c016800b057a) (w 0xbdc018400d8ffa 0xb400687fd0bd6 0x45c17b8146801b 0xbfc13582e28063)) (q (w 0x4d415e811703f2 0x56c0db806505e6 0x1ff40c5802d0016 0xb2006c00d0bd6) (w 0x70a018c7fd0062 0x56c01882bd0226 0x1ff40c5802d0016 0x4412e80bc8063))))) (q (q (q (q (w 0x2ec01f803b0646 0xaf440d811301a6 0x34018806100ce 0x56c0c587fd0bd6) (w 0x56c233802d0016 0x1822005c02d0606 0x104420983f3066e 0x235c2ab400d800e)) (q (w 0xebc2b3800b03d2 0x2c00f875b08be 0xa142b181dd0e0e 0x7e0e080228023) (w 0xb6380817d0ce1 0x2c2018c2e906f5 0x18cc082403b88ea 0x152c2818a7e807b))) (q (q (w 0x24fc43c403f93da 0x11622b86da8083 0x1d7a028c60101ad 0x1b72029c7590a0a) (w 0x140436d40658a0a 0x142436d40678dbe 0x150417c897e80db 0x662e5801880fb)) (q (w 0x199c04bc4410261 0x1abc39e87470df2 0x1ff42ad85730ea2 0x2a406b8103029a) (w 0x1b6434480968133 0x1fc43f784451542 0x3440a687fd060a 0x25c18286d4812f)))) (q (q (q (w 0x25e01180d10206 0x961c8803b0049 0x183204bc0970132 0x22044e24099923a) (w 0x26406b409d9596 0x183c2fd40a18152 0x200c1ee83e90b36 0x2b2c22a8245095a)) (q (w 0x5341c883050c66 0x8c06880a1012e 0x25c0508024812f 0x25e48e8a94804b) (w 0x16d2050c56d0df1 0x9413180a10132 0x28605482888133 0xa540b38a2f0c79))) (q (q (w 0x98a059c6ff029a 0x264012873d0142 0x141c03d86f2804b 0x26637286f90d9a) (w 0x133c015893f1365 0x8c1c889750dc6 0x29ec01586508143 0x84c220893f013a)) (q (w 0x81204ec4eb0b4a 0xbac4e2865d081e 0x27436b89f10056 0x8c1c880b1099e) (w 0x714208409d8216 0x334067841b06ba 0x10f41458011018e 0xf841098257054e)))))) (q (q (q (q (q (w 0x27440a86a30e96 0x141c2d485a50722 0x220443f409d8216 0x19ac01584eb099e) (w 0xe44050809d0d9e 0x9448e80990046 0x24fc4e240998016 0x27605884cf0056)) (q (w 0x141c1c886f30d9a 0x28648e80250046 0x2e64ba809d0dc5 0xdd402a84910461) (w 0x22d410a882911ce 0x29c49f859708aa 0x2c42678297013a 0x28bc321405589d6))) (q (q (w 0xf8441d81f702e2 0x16a41c880b900aa 0x28401280230a0e 0x6ba02ac099123a) (w 0x26402a815b146e 0xec3794055829a 0xe4401280550a0e 0xf74340863e8133)) (q (w 0x27a413a84ad1006 0xf84109883b007a 0xec0d688150cd6 0x247401185070b4a) (w 0x42c1c8802500aa 0x31c02d403d8132 0xb9431f88be8133 0x27a413a8133095a)))) (q (q (q (w 0x198451786330c86 0x20ec121802b051e 0xf4025866b07c2 0x8c2838391123a) (w 0xf60058055004a 0x1cf4182807b0da9 0x534059859880ab 0xf437f867700aa)) (q (w 0x961c880250046 0x1cba01ec5b50dd1 0xe6202ac0250ada 0x6c02a409d85ca) (w 0x27604e8a3c80ab 0xb440f981d303a1 0xa2c06780cd0622 0x165410285e68143))) (q (q (w 0x31c51e847b1386 0x27c414582e5097e 0xab4369814f04ae 0x16a4012814d0dd2) (w 0x2e603d86cc8167 0x6c05940bb8df2 0x271202ac055123a 0x35a059cacb0c66)) (q (w 0x9455f891d0fb6 0x2fe1478658817b 0xf7422f859b155d 0x15bc2568803075e) (w 0x2fc319827513da 0xac01d80230e46 0x2474369814f04c6 0x9437e86e9017a))))) (q (q (q (q (w 0x1c8201dc01b00aa 0x2c012803b0036 0x1be40d086f4804b 0x156c259403b8dd2) (w 0x1ba425986f480ab 0x12cc3b140bd8c1a 0x1f3a066c60d017f 0x15dc188841b0472)) (q (w 0xfe4202804c819f 0x63c208840f00ee 0x10fc0678627009b 0x31c2da8213087a) (w 0xb942ef82e905ce 0x72c4f880f90c8a 0x18340a686df091a 0x9405480cd0216))) (q (q (w 0x9405480cd0342 0x13418e861e80ef 0x18ec17284bf018e 0x95c0fb89f10516) (w 0x1cac39786d3029e 0x42c306814d00ee 0x94054891d017a 0x1d0c28185b4809b)) (q (w 0x9405e804d0e46 0x13648e860d0152 0x183402681e301ad 0x1360548025123a) (w 0xb9c363834303ad 0x209c0a0831105d2 0x1abc315823d076e 0x145408a40778a06)))) (q (q (q (w 0x294c207841107be 0x177c063809b0322 0x72c4f880f90c8a 0xec08586df091a) (w 0x684012804d123a 0x94054891d019a 0x12fc517863a8137 0x1cbc36989f103ee)) (q (w 0x183401d810b0136 0xee0268025123a 0xec0f182890e79 0x38a01dc0a9004a) (w 0x6c01d404d847a 0x12cc37e403b8016 0x15cc384801b0152 0x2aaa01dc0250076))) (q (q (w 0x81a04dc025123a 0x2640f3828d0376 0x1b7c24685b50586 0x1ce437a809b123a) (w 0xec01282b50012 0xecc0b785188137 0x80442a805c817b 0x181c234835700c2)) (q (w 0x18441f183f5023a 0x9e0a68475004e 0x1d7c226896f0f69 0x15c42208445004e) (w 0x8c55087f10b46 0x1fc41d9848500ee 0x312013caa10fb6 0x106c230830d069a))))))) (q (q (q (q (q (q (w 0x160421e843f0ad6 0x1b6434485a90ae2 0x2a841d980270abe 0x25c48e87f10fb6) (w 0x1e7c04c808c804f 0x1b3415884b300bb 0x140c2da803b0df2 0xec04d891d004e)) (q (w 0x102c0dd828280c3 0x26402d8611051a 0x53c01e82c3003a 0x247401380610da6) (w 0x76012803b0136 0x1b54153805d01ad 0x247400e81e30e7a 0x26c01d8025004e))) (q (q (w 0xa741478666803b 0x1f6c03b8a531232 0xc34529820c804f 0x29c30b865105d6) (w 0xd6c3c780270abe 0x30c54a87db1542 0x5ac3cf891d01ae 0x121404d801d0096)) (q (w 0x7600d803b004a 0x125a002c08b0009 0x1bf428181e50fde 0x6c012801d0e12) (w 0xcc208401d8016 0x247405d402592a6 0x13ac04e8852804f 0x123c2064033852e)))) (q (q (q (w 0x133c47384551152 0x3fc4f88023048e 0x165c20182e5086e 0x22241918865127e) (w 0xcc013829709d6 0x1be2013c01d123a 0x106c0b6403380aa 0xbb417085710b02)) (q (w 0x194c01dc2650622 0x1b341588033006e 0x1be434686ef123a 0x1bd437486ed0766) (w 0x140c05e4033804e 0x18342c380be807b 0x17cc0dc85348097 0xf8c2f78015020e))) (q (q (w 0x3fc4258437121a 0x1a9c2c384c5029a 0x23e42f7401582be 0x7dc2ef8645121a) (w 0x58c36f801513e2 0x12c306801d02be 0x247430684b3090a 0x560198587004e)) (q (w 0x8dc11d82e70031 0x53c12b831104ca 0x17a401183050da6 0x1cac39286950e5e) (w 0xcc0138485002a 0x6642b48154802b 0x5400cc01d08ea 0x9e018803c802b))))) (q (q (q (q (w 0x75200ac01b0029 0x13ac2c240318192 0x7421983e70067 0x10441f987ca807b) (w 0x79401684730102 0x53401e836706e6 0x740ae8015003a 0x2a0c2b98894805b)) (q (w 0x1c2428187010e1a 0x6400a86fd005a 0x2ac07d40158036 0x254c4a78521105a) (w 0x4dc45a819705fa 0x100c20383d9086e 0x219449f859708c6 0xb623384eb0066))) (q (q (w 0x24740a6801d002a 0x1cbc02586f88067 0xdcc15585da807b 0x10e421b87c307a6) (w 0x171a025c463027e 0x23c271861903ea 0x1560a6884f0aea 0x22409384311155)) (q (w 0x119c228804b00aa 0x1ba437a86cd029a 0xcc306801d002a 0x87c3694055923a) (w 0x17625986de80b7 0x1744f885c70bbd 0x24202ec5870c1a 0x18605a819103ee)))) (q (q (q (w 0x17436984bf13e1 0x12c23380ff00c2 0x7400a80550c1a 0x6448e8033007a) (w 0x2244878b308067 0xdb423380df0872 0x6c019403d800e 0x12e25987088067)) (q (w 0x794025814d0059 0x5400e8a830ae6 0x6c00c80330dfa 0x77c37640158016) (w 0x47c1bb40198df2 0xb623d89c3052e 0x2122019c60d0d79 0xca025c47f0902))) (q (q (w 0xb0a019c015123a 0x5400e8033005a 0xce33580d6805b 0x1922016c01b0059) (w 0x199c1758133041e 0x15637186f9029a 0xfdc16480290c0d 0xb400e805507e2)) (q (w 0x2ca014c91d002a 0x9202ac30b1006 0x69c16d4025829a 0xfc41fb82c9034a) (w 0xfc4420802500bb 0x960168015003a 0x82030c24301ad 0x1841e780af015a)))))) (q (q (q (q (q (w 0xb401280151542 0xa9c31486608043 0xcec02a40618a0e 0xc3202ac17f00ba) (w 0x3b202ec2a7097e 0x12d41e780af04a2 0x15402e806100ef 0x6cc153855f029a)) (q (w 0x5401680250042 0x1da010c029003a 0x740d9855f054e 0xb0c0128029005a) (w 0x6c00580150042 0x541158032803b 0x6c00e80250fde 0x8618286cc803b))) (q (q (w 0x9600e847915bd 0x161c012810d0db5 0x174c23c8a4b0042 0x174c33a4021803a) (w 0x7401081dd004b 0x77400e80248043 0x8403d86f8804b 0x91403f81448053)) (q (w 0x161c49f889b02f6 0x11e452588590052 0x84015801d0ba6 0xa62e986bc8043) (w 0x4f2010c0210049 0x16ac2608323073e 0x244c27587b906da 0x7bc4a0402588f2)))) (q (q (q (w 0x1ee41b680a910b2 0x92016c25708f2 0x18a012c021003a 0x9400e86f915b2) (w 0x1cf402985b48067 0x1b7202ac01d0ba6 0x742e9891d0236 0x11c4304405d804a)) (q (w 0xc42030c0870116 0x106c06285c30472 0x11f4312843f0022 0xfec03083a90796) (w 0xa9c20b89230646 0x1d2c4f882e905ce 0x42c0fb86430d46 0xe8c29840118ba6))) (q (q (w 0x3040a4406380c2 0xde4191804f00b2 0x80c3d8404f9246 0x190c0088063009e) (w 0x27c417285d303ee 0x1a7c05040118216 0x77400885050e92 0x95c15385d30046)) (q (w 0xbac56d82e905ce 0x4656e810b13e2 0xc4411c80490339 0xf2c312810b04ae) (w 0x190c19180610752 0x8c15381dd0e96 0x248c0e68357082e 0x7dc0088357082e))))) (q (q (q (q (w 0x15435e8add0216 0x774010801d0ba6 0xcc02e8257004a 0x1cc409185b48023) (w 0x9400e85d30022 0x14c06b40118066 0x1260ee801d0ba6 0x1b6a014c01d0051)) (q (w 0x22c042404f80ca 0x10dc1d583e307e6 0x3fc09f82d50faa 0x1e011800703ba) (w 0x95c14580c70019 0xb42006c04f054e 0xb942ca85430992 0x34003825713e2))) (q (q (w 0xa40118305009e 0x1240ee801d0ba6 0x8401280330022 0x745718018800f) (w 0x6c2006c0a9000e 0x860548011803a 0x16ac20888fb15fd 0xa2c063876d077e)) (q (w 0xc140338257054e 0x1db44728777070e 0x340108af908f2 0x36003801d0ba6) (w 0x862e98aef01ad 0x247436682b10075 0xecc00c80370ca6 0x1a3437780210dd2)))) (q (q (q (w 0x6600e80070dea 0x144c30c83af0335 0xdb426c84e3009a 0x1bc42508019148e) (w 0x3401084790dea 0x174c0b4801d000e 0x17e406b4019803a 0x6600e85d30032)) (q (w 0xdb43bb805f0231 0x7400680190eda 0x174c0038121000e 0x2be406b4007803a) (w 0x35c4468144801b 0x7457780070ba6 0x742e98aef001a 0x664468752801b))) (q (q (w 0x94003801d0022 0x96517865e8043 0xc1432281cb0dbd 0x1ddc57185df145e) (w 0x7dc0e780668053 0x94320403395c6 0x2b8c17580290a02 0x27c41828066804b)) (q (w 0xe140858033004a 0x1ddc3b6814d007a 0x8400887a115c6 0x34003801d0ba6) (w 0x22d417882fc8023 0x1742010c93f147a 0x16542a185870252 0x294c3638618804b))))))))) (q (q (q (q (q (q (q (w 0xf437482e5004a 0x161c0a680a903ba 0x965738aeb0942 0x94186891d0561) (w 0x7742c380370042 0x1c00e800d0022 0x7454181b0800f 0xb40df400d800e)) (q (w 0x1ee4525836d0dfe 0x11e4006867d1636 0x3600386e5003a 0x34008c3c501ad) (w 0x740038a830ba6 0x16542a185d0800f 0x9600e8210801b 0x257a014c1930f5d))) (q (q (w 0xb94006402d8b06 0x1be448e86cd04ca 0xce3028482801b 0x1be43cf80b90019) (w 0x74012891d0562 0x11dc2b48780801b 0xb9431f80de804b 0x7448e864e806f)) (q (w 0xcac32683228077 0xf601284130392 0xffc1738a11162d 0x155c132807b0ab2) (w 0x168c188823301ce 0x1ccc34c81bd0f3e 0x247455683450b1a 0x3401d801d15c2)))) (q (q (q (w 0x1c041800d800e 0xec23b817e8077 0x1c00e800d123a 0x1be418280b8801b) (w 0x740118ad915c6 0x1954098403b801a 0x1cf408586af0ea2 0xb5403540498e8e)) (q (w 0x1562a68864809b 0x1f44d9806b05aa 0xb4018804880b3 0x8c59180590cce) (w 0x2be4029814509d6 0x14dc143806a8093 0x2c449f8865138a 0x1b40a740538ea6))) (q (q (w 0x1ffc0294059854e 0x14e3a984eb0046 0x11e1758441008d 0x1f42cd804d14f1) (w 0x133436a804714ae 0xa7415387dd030e 0x68c44f83910b4a 0x24740298025098a)) (q (w 0x74003800d0076 0x340298025021e 0x67a012c01d000e 0x941854047848e) (w 0xb2012c91d029a 0x9400c802d89d6 0x660068007003a 0x1d54170850f0065))))) (q (q (q (q (w 0x962d487490d3e 0xce1d484db0755 0x189c20d82a30f9d 0x1e6c356843d087e) (w 0x1401983af0256 0xc4401285010012 0xa9c3d087770eda 0xb9417382e90c7e)) (q (w 0x19c153810b061a 0x74003804915ca 0xc32002c03b001a 0x19c1538005006e) (w 0x247400c876d070a 0x1c006803b0092 0x1640874005803a 0xec0248753123a))) (q (q (w 0x26003801d001a 0x11dc011830502fd 0x1400e80090062 0x10c3d04009800e) (w 0x7400680090eda 0x16d2002c007000a 0x107c07040098cfa 0x31c2398639053a)) (q (w 0x242108703007a 0x1b9438686a90dfe 0x8c18286cf09d6 0x260028007003a) (w 0x1c004802d0e01 0x1aa45848011000a 0x16d2004c01d000a 0x1b9437f80091636)))) (q (q (q (w 0x2600e80050d52 0x1e00480070105 0x1aa40038b1b02a1 0x16005801d000a) (w 0xcfc1b084e90045 0x12a427580b10f66 0xf5c3d94007800a 0x1c00284a909d6)) (q (w 0x271c1208022800f 0x60c27a81d91312 0x141c088c70d62 0x12003c00708f6) (w 0x2442003c0070a92 0x1c01a817b123a 0x158c2594009800a 0x1d0c48e800d8dae))) (q (q (w 0x1401a80090e46 0xd435a4009800e 0x5ec3664011800a 0x760bd84cc8033) (w 0xb841f282590145 0x65406280030272 0x1cc2ae80b7087e 0x1074000841900e2)) (q (w 0xd041ac86b68003 0x10fc220818d0ca2 0x173c001c571087a 0x1a24000863513d6) (w 0x12c424285670ac6 0x96025845f01ae 0x74012817b0da9 0x9648e80350032)))))) (q (q (q (q (q (w 0x6648e80350031 0x173c07580030b01 0x15e42a9856703f6 0x1292001c5630daa) (w 0xc15c86350002 0x159c2b186d50d12 0x35c025857f090a 0xd40128019003a)) (q (w 0x14004891d0022 0x247401a851d000e 0x343914001800a 0x247401a80110002) (w 0x1414c8005000e 0x1401a86a48003 0x1e2b082988007 0x400280350cb5))) (q (q (w 0x60028299123a 0xadc4a284f708a9 0x4242ea824d03f6 0xc2c0bd80098952) (w 0x36002814d006a 0x4623c805701ad 0x40028035001a 0xf8c417400d923a)) (q (w 0x762578331081a 0x2c9a00cc0190009 0x1024279857d0276 0x1544448813f07ce) (w 0x173a012c3231346 0x12e44f081a70202 0x13c41b381531102 0x54a016c47b004a)))) (q (q (q (w 0x154c33489c709e6 0xcc42bc849b0382 0x11ec185802d095e 0x6644638024805b) (w 0x17140c482ae8063 0xc342c0825505c2 0x1944013823b133a 0x13ec2cb82e505f6)) (q (w 0xdf44c285cf0412 0xd41b588c712ce 0x121434486df0db2 0x53401680310ace) (w 0x24440118563000a 0xd406b85630da6 0xf8c0f84027800a 0x11b429785350a86))) (q (q (w 0x24740138018805b 0xd40088001001a 0x4648e8001000a 0x1d0a00cc0050532) (w 0x1ba2013c7230a06 0x20c54f4033843a 0xee2a281c6806f 0x8a01ec03501e5)) (q (w 0x8bc0114043848a 0x12e48180228093 0x8a026c4df0045 0x133c011405382a6) (w 0x26004802280af 0x142011c0470045 0x140444a40478a02 0x5c33f8047006e))))) (q (q (q (q (w 0x1433d86830cf2 0x8c2f5807a806f 0x5ea011c4eb0ce2 0x1a0c3008023101e) (w 0x1fa011c037000a 0x1ba023c07d0096 0x2c2c2f5807d0496 0x15427586710cf2)) (q (w 0x1a0c01b802300f6 0x8e4f380050ce2 0x19fa01bc0830379 0x19c433d807b0a72) (w 0x12dc516404b800a 0x1654325854d0052 0x19fc18682e505d6 0xa402380208053))) (q (q (w 0x8c00b804b0c02 0x141dc86710cde 0xa64f3800b050a 0x3ca010c0a50041) (w 0xda023c02915f2 0x84014804715de 0x1401180290d06 0x1a402484e08043)) (q (w 0x24ec19185ab06da 0x82011c47911ca 0x1db2014c01702b2 0xa6401080290046) (w 0xe4404a40238042 0x8404a80228053 0x2c9400640378722 0x25fa006c6e50cde)))) (q (q (q (w 0x10c54282e50aa6 0x268c0f788d90596 0x95c25184eb10b2 0xdc0108035001a) (w 0x5c03a802308f2 0x2c401b8021006a 0x279c01b802308f2 0xa4c010802303d6)) (q (w 0x19ba006c0210046 0x19c200bc01513ce 0x6c006402193ce 0x3400a803a8047) (w 0x8c00b89e70b0e 0x15c0204017801a 0x5c00680150056 0x279c34e401793ce))) (q (q (w 0x5600b800d002a 0xa2c06589eb0c71 0x1b9412b8563002a 0x5c14f802e802f) (w 0x54494821710fe 0xd40164017801a 0x95c0068563002a 0x123c2c440238dca)) (q (w 0xb62be857f0aa2 0x5e3388023002d 0x27ac12b812f0415 0x6c008803f0066) (w 0x24a42b1800d002a 0x8e10b800d002a 0x19bc0b4801b0fc5 0x3400b85630046))))))) (q (q (q (q (q (w 0xd400e80248047 0x271200ec00d002a 0x27c4f081a70202 0xd9c02988810112) (w 0x54006801d09e2 0xbe011802588da 0xde2b181590029 0x232a01dc9850029)) (q (w 0xfe20783230aa2 0x137401f83890445 0x3400a84f30976 0x10e4b283228083) (w 0x95c09784270415 0x3400f83350066 0xb2023c563002a 0x11c4e28041053e))) (q (q (w 0x3400a80370076 0xb60178023002e 0x7c19a87e302d1 0x1f8c27c401f8ac6) (w 0x271425d803f143e 0x19bc2b18985003e 0x5c011802f005a 0x5e00a800d006a)) (q (w 0x3401b801b004d 0x26242a54017802e 0x5c01584eb00ae 0x7200bc00d002a) (w 0x3400a803108da 0x7e2078042803b 0x5e00589e7002d 0x12741ba839f08c5)))) (q (q (q (w 0x261400789c7073a 0x24a444d400f9252 0x3c27887a71102 0xc8a007c2170062) (w 0x118c0ed85510bb6 0x8e258857f117a 0x23c4012811105f9 0x3c4e280231166)) (q (w 0x540068017130a 0x27841b3801c8047 0x26144e2401d8046 0x5400e801e8047) (w 0x24c43f1401f801a 0x7bc06b81e30066 0x6c34980a509ba 0x3bc00e8563006a))) (q (q (w 0xbf417284f10962 0x8c00f81b511e2 0x3400a8017001e 0x5400e803f001f) (w 0x1a4c4f0401d801a 0x3e00b800f003a 0xa1400685bf0029 0x27cc0bd400d801e)) (q (w 0x158c355400f801a 0xb0a00ac00d13e6 0x3400a800f0036 0x5600281a8801f) (w 0x142a2800d03fd 0x279c54b401793ce 0x5e0068005002e 0x3e00b800f0531))))) (q (q (q (q (w 0x5200bc0050041 0x23da00ac00d13e6 0x34408801d8036 0x564f38015000a) (w 0x7f200fc35f0d05 0x3454b801f003a 0x3c00b80d1000a 0xf400ac9e7002a)) (q (w 0x19bc00d8018802f 0x5c4f386ed0dca 0x5401a800f0d2e 0x3c0068012802f) (w 0x922009c017002a 0xac006847b009a 0xa6400780150952 0x3a006c0150026))) (q (q (w 0x2c00680150526 0x3448e866c801b 0x4e4f3800f800a 0x14001803900f1) (w 0x24c00680670db6 0xe00d891d001a 0xc33680290009 0x196a001c9e7001a)) (q (w 0xb14006804f1536 0x24c0018477000a 0xe48e801b001a 0x19b436b805b0021) (w 0x2474001800d0d9e 0x16c0d98000800b 0xc00686cf0cda 0x1b3a002c005123a)))) (q (q (q (w 0x1200ac00d03ca 0x154453a400593ce 0x29c23189851202 0x185c0028013001a) (w 0x19b432882eb0282 0x3436786cd014e 0x5ca002c91d000a 0x2c4f38005001a)) (q (w 0x1b5c00881b2800b 0xc006891d0002 0xc00680448003 0x540008011923a) (w 0x35c2b082288003 0xd4002800d0db6 0x5640074013801e 0x60098000802b))) (q (w 0x2008c0110029 0x600885a9123a 0x3c001880f02b1 0x433d80070002) (w 0x24740044001801e 0x3c0008005001a 0x50689e70016 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h95 h96 h97 h107 h108 h110 h114 h126 h143
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1065,(R u34 Z2132 34),Z3847⟩,⟨Z335,(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3978⟩,⟨Z621,(R u127 (R u95 Z1594 95) 127),(R u63 Z2811 63),(R Z4070 u96 96)⟩,⟨Z797,(R u34 Z1918 34),(R (R Z3123 u108 108) u128 128),Z797⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1121 82),Z2243,Z3908⟩,⟨Z405,Z1395,Z2652,Z4006⟩,⟨Z660,(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),Z4104⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,(R u63 Z3235 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1212,Z2333,Z3934⟩,⟨Z498,(R Z1445 u96 96),(R Z2697 u114 114),(R Z4026 u23 23)⟩,⟨Z718,(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),Z4136⟩,⟨Z950,Z2042,Z3327,Z950⟩⟩,⟨⟨Z275,Z1271,(R Z2460 u176 176),Z3956⟩,⟨(R u107 Z554 107),(R u95 Z1487 95),(R (R Z2752 u119 119) u125 125),Z4047⟩,⟨Z780,Z1880,(R u63 Z3029 63),Z4162⟩,⟨(R u82 Z1007 82),Z2063,Z3639,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R (R Z2166 u108 108) u110 110),Z3866⟩,⟨Z344,(R (R Z1363 u31 31) u155 155),(R Z2615 u179 179),Z3983⟩,⟨Z632,(R u127 (R u95 Z1599 95) 127),(R u63 Z2823 63),(R Z4075 u96 96)⟩,⟨Z808,(R u98 Z1938 98),(R u63 Z3138 63),Z808⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1160 95),(R Z2297 u173 173),Z3915⟩,⟨(R u65 Z441 65),Z1404,Z2678,Z4010⟩,⟨Z667,(R Z1770 u43 43),Z2912,Z4109⟩,⟨(R u18 Z890 18),(R (R Z2008 u111 111) u119 119),(R u63 Z3241 63),(R u18 Z890 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1224,(R u63 Z2390 63),Z3938⟩,⟨Z513,Z1454,Z2713,(R Z4031 u23 23)⟩,⟨(R Z722 u110 110),(R u34 Z1813 34),Z2994,Z4141⟩,⟨Z963,Z2046,Z3491,Z963⟩⟩,⟨⟨(R Z296 u66 66),Z1282,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3962⟩,⟨Z559,Z1502,(R Z2779 u62 62),Z4053⟩,⟨Z784,Z1887,Z3079,Z784⟩,⟨(R u82 Z1011 82),(R u107 Z2093 107),Z3651,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1094 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3897⟩,⟨Z353,Z1370,Z2624,(R Z3988 u96 96)⟩,⟨Z648,(R (R Z1631 u31 31) u160 160),Z2869,Z4083⟩,⟨Z816,Z1958,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z816⟩⟩,⟨⟨Z172,(R Z1178 u119 119),Z2320,Z3921⟩,⟨(R u65 Z449 65),Z1424,Z2682,Z4014⟩,⟨(R Z694 u142 142),(R u107 Z1780 107),(R Z2935 u185 185),Z4124⟩,⟨(R u82 Z903 82),Z2013,(R u63 Z3269 63),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1235,(R u63 Z2402 63),Z3944⟩,⟨Z539,(R (R Z1473 u31 31) u157 157),Z2732,Z4036⟩,⟨(R u95 Z753 95),(R u98 Z1838 98),(R u126 Z3003 126),Z4149⟩,⟨Z970,Z2053,Z3521,Z970⟩⟩,⟨⟨Z315,(R u18 Z1302 18),Z2511,(R Z3966 u96 96)⟩,⟨Z593,(R u126 Z1533 126),(R u126 Z2787 126),Z4059⟩,⟨Z789,Z1894,(R Z3093 u188 188),Z789⟩,⟨Z1032,(R u107 Z2102 107),Z3773,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1113 82),Z2236,Z3902⟩,⟨Z401,(R u95 Z1379 95),(R Z2644 u123 123),Z3997⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),(R Z2884 u184 184),Z4093⟩,⟨(R Z826 u96 96),(R Z1982 u167 167),(R (R u126 (R Z3229 u110 110) 126) u128 128),(R Z826 u96 96)⟩⟩,⟨⟨Z177,Z1199,(R (R (R Z2326 u110 110) u111 111) u125 125),(R Z3925 u96 96)⟩,⟨Z462,Z1440,Z2692,(R Z4020 u23 23)⟩,⟨Z702,Z1791,Z2948,Z4129⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2031,(R u63 Z3273 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z238 65),Z1254,Z2450,Z3949⟩,⟨(R u107 Z545 107),Z1478,(R (R Z2747 u119 119) u125 125),Z4042⟩,⟨(R Z772 u111 111),Z1854,(R Z3015 u114 114),Z4156⟩,⟨(R u82 Z997 82),Z2057,Z3613,(R u82 Z997 82)⟩⟩,⟨⟨Z330,(R u82 Z1323 82),(R (R Z2538 u97 97) u114 114),Z3972⟩,⟨(R Z614 u108 108),(R u126 Z1545 126),Z2795,Z4063⟩,⟨Z793,(R Z1903 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128),Z793⟩,⟨Z1057,(R Z2115 u97 97),Z3800,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1069,(R u98 Z2151 98),Z3848⟩,⟨Z336,(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3979⟩,⟨Z622,(R u127 (R u95 Z1595 95) 127),(R u63 Z2814 63),(R Z4071 u96 96)⟩,⟨Z804,(R u34 Z1922 34),(R u63 Z3135 63),Z804⟩⟩,⟨⟨(R u65 Z126 65),Z1126,(R Z2247 u43 43),Z3909⟩,⟨(R Z429 u137 137),Z1399,Z2664,Z4007⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2909 u119 119) u128 128),Z4105⟩,⟨(R u82 (R u65 Z862 65) 82),Z1997,(R u63 Z3237 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1214,Z2342,Z3935⟩,⟨(R Z509 u66 66),(R Z1446 u96 96),(R Z2699 u114 114),(R Z4028 u23 23)⟩,⟨(R Z719 u110 110),(R u34 Z1802 34),Z2965,Z4137⟩,⟨Z952,Z2043,Z3328,Z952⟩⟩,⟨⟨Z281,Z1274,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3957⟩,⟨(R u107 Z556 107),(R Z1498 u125 125),Z2753,Z4048⟩,⟨Z781,Z1881,(R u63 Z3031 63),Z4163⟩,⟨(R u82 Z1008 82),Z2064,Z3641,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1082 18),(R u107 Z2211 107),Z3868⟩,⟨Z345,(R (R Z1364 u31 31) u155 155),(R Z2616 u179 179),Z3984⟩,⟨Z634,(R (R u95 Z1600 95) u96 96),Z2859,(R Z4076 u96 96)⟩,⟨Z810,(R u98 Z1943 98),(R u63 Z3139 63),Z810⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1163 95),(R Z2299 u173 173),Z3916⟩,⟨(R u65 Z443 65),Z1407,Z2679,Z4011⟩,⟨Z668,(R u107 Z1777 107),Z2919,Z4110⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3242 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1227,(R u63 Z2392 63),Z3940⟩,⟨Z518,(R (R Z1469 u31 31) u157 157),Z2716,(R Z4032 u23 23)⟩,⟨(R Z723 u110 110),(R u98 Z1826 98),Z2995,Z4143⟩,⟨Z964,Z2047,Z3493,Z964⟩⟩,⟨⟨(R Z298 u66 66),Z1285,(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3963 u23 23)⟩,⟨Z565,Z1503,(R u126 Z2781 126),Z4055⟩,⟨Z785,Z1888,Z3081,Z785⟩,⟨(R u82 Z1012 82),(R u107 Z2094 107),Z3670,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1103 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3899⟩,⟨Z383,(R u95 Z1372 95),Z2636,Z3991⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),(R Z2880 u184 184),Z4085⟩,⟨Z818,Z1961,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z818⟩⟩,⟨⟨Z173,Z1182,(R (R (R Z2323 u110 110) u111 111) u125 125),(R Z3922 u23 23)⟩,⟨(R u65 Z450 65),Z1429,Z2683,(R Z4017 u23 23)⟩,⟨(R Z695 u142 142),(R u107 Z1781 107),(R Z2937 u185 185),Z4125⟩,⟨(R u82 Z906 82),Z2019,(R u63 Z3270 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1239,Z2435,Z3945⟩,⟨(R u107 Z542 107),(R u95 Z1474 95),Z2733,Z4038⟩,⟨(R u95 Z756 95),(R u98 Z1841 98),(R u126 Z3004 126),Z4153⟩,⟨(R u18 Z971 18),Z2054,Z3525,(R u18 Z971 18)⟩⟩,⟨⟨Z318,(R u18 Z1306 18),Z2513,Z3967⟩,⟨Z597,Z1534,(R u126 Z2788 126),Z4060⟩,⟨Z790,Z1898,(R Z3094 u188 188),Z790⟩,⟨Z1043,(R u107 Z2103 107),Z3774,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1115 82),Z2240,(R Z3903 u96 96)⟩,⟨Z402,(R u95 Z1384 95),(R (R Z2645 u119 119) u123 123),Z3998⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2897,Z4095⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1983 u167 167),(R u63 Z3232 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z184,Z1200,(R (R Z2328 u111 111) u125 125),Z3928⟩,⟨Z486,(R Z1441 u96 96),Z2693,(R Z4022 u23 23)⟩,⟨Z703,(R u107 Z1792 107),(R (R Z2959 u123 123) u125 125),Z4130⟩,⟨Z917,Z2039,(R u63 Z3274 63),Z917⟩⟩,⟨⟨(R u65 Z239 65),Z1265,(R Z2456 u176 176),Z3951⟩,⟨(R u107 Z547 107),Z1479,(R (R Z2748 u119 119) u125 125),Z4044⟩,⟨Z777,Z1866,(R u63 Z3019 63),Z4158⟩,⟨(R u82 Z998 82),Z2058,Z3632,(R u82 Z998 82)⟩⟩,⟨⟨Z331,(R u82 Z1325 82),(R (R Z2539 u97 97) u114 114),Z3975⟩,⟨(R Z615 u108 108),(R u126 Z1546 126),(R u126 Z2799 126),(R Z4065 u96 96)⟩,⟨Z794,(R Z1904 u97 97),(R (R Z3119 u123 123) u128 128),Z794⟩,⟨Z1058,Z2117,Z3810,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1070,(R u98 Z2152 98),Z3849⟩,⟨Z341,Z1341,Z2594,(R Z3981 u23 23)⟩,⟨Z628,(R u127 (R u95 Z1597 95) 127),(R u63 Z2817 63),(R Z4073 u96 96)⟩,⟨Z805,(R u98 Z1932 98),(R u63 Z3136 63),Z805⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1157 95),Z2276,Z3913⟩,⟨(R u65 Z437 65),Z1400,Z2670,Z4008⟩,⟨Z664,Z1746,(R (R Z2910 u119 119) u128 128),Z4106⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3238 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z194,Z1215,Z2344,Z3936⟩,⟨(R Z510 u66 66),Z1447,Z2700,(R Z4029 u23 23)⟩,⟨(R Z720 u110 110),(R u34 Z1810 34),(R Z2990 u62 62),Z4138⟩,⟨Z953,Z2044,Z3488,Z953⟩⟩,⟨⟨Z287,Z1277,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3958⟩,⟨(R u107 Z557 107),Z1500,Z2757,(R Z4050 u96 96)⟩,⟨Z782,Z1882,(R u63 Z3036 63),Z4165⟩,⟨(R u82 Z1009 82),Z2083,Z3642,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1088 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3895⟩,⟨Z346,(R (R Z1366 u31 31) u155 155),(R Z2619 u179 179),Z3985⟩,⟨Z645,(R (R Z1629 u31 31) u160 160),Z2865,(R Z4077 u96 96)⟩,⟨Z812,(R u98 Z1944 98),(R u63 Z3140 63),Z812⟩⟩,⟨⟨Z139,(R u95 Z1166 95),(R Z2300 u173 173),Z3918⟩,⟨(R u65 Z446 65),Z1413,Z2680,Z4012⟩,⟨Z670,Z1778,(R Z2933 u185 185),Z4111⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3244 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1230 u96 96),(R u63 Z2396 63),Z3942⟩,⟨Z524,(R (R Z1470 u31 31) u157 157),(R Z2721 u181 181),Z4034⟩,⟨Z724,(R u98 Z1828 98),(R u126 Z2997 126),Z4145⟩,⟨Z967,Z2051,Z3496,Z967⟩⟩,⟨⟨Z300,(R u18 Z1297 18),Z2488,Z3964⟩,⟨(R Z590 u140 140),Z1512,Z2782,Z4056⟩,⟨Z786,Z1892,Z3091,Z786⟩,⟨Z1021,Z2096,Z3726,Z1021⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1107 82),(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z3900 u23 23)⟩,⟨Z389,(R u95 Z1373 95),(R (R Z2641 u119 119) u123 123),Z3993⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),(R Z2881 u184 184),Z4087⟩,⟨Z821,(R Z1979 u167 167),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z821⟩⟩,⟨⟨Z175,Z1196,(R (R Z2324 u110 110) u111 111),Z3923⟩,⟨(R u65 Z452 65),Z1430,Z2690,(R Z4018 u23 23)⟩,⟨Z699,(R u107 Z1789 107),(R Z2938 u185 185),Z4127⟩,⟨(R u82 Z907 82),Z2020,(R u63 Z3271 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1242,Z2446,(R Z3946 u96 96)⟩,⟨Z543,(R u95 Z1475 95),Z2736,Z4040⟩,⟨(R u95 Z764 95),(R Z1850 u108 108),Z3007,Z4154⟩,⟨(R u18 Z981 18),Z2055,Z3582,(R u18 Z981 18)⟩⟩,⟨⟨Z328,(R u82 Z1316 82),Z2525,Z3969⟩,⟨Z612,(R u126 Z1535 126),(R u126 Z2793 126),Z4061⟩,⟨Z791,(R Z1900 u97 97),(R Z3096 u188 188),Z791⟩,⟨(R Z1046 u23 23),(R u107 Z2106 107),Z3794,(R Z1046 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1119 82),Z2241,Z3904⟩,⟨Z403,(R Z1391 u123 123),(R (R Z2646 u119 119) u123 123),Z4000⟩,⟨Z657,(R u98 Z1735 98),Z2898,Z4097⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1984 u167 167),(R u63 Z3233 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z185,Z1202,Z2330,Z3930⟩,⟨Z489,(R Z1442 u96 96),(R Z2695 u114 114),(R Z4024 u23 23)⟩,⟨Z709,(R Z1795 u97 97),(R (R Z2960 u123 123) u125 125),Z4131⟩,⟨(R Z940 u23 23),Z2040,Z3317,(R Z940 u23 23)⟩⟩,⟨⟨Z244,Z1267,(R Z2458 u176 176),Z3952⟩,⟨(R u107 Z548 107),Z1481,(R (R Z2750 u119 119) u125 125),Z4045⟩,⟨Z778,Z1867,(R u63 Z3023 63),Z4159⟩,⟨(R u82 Z999 82),Z2059,Z3633,(R u82 Z999 82)⟩⟩,⟨⟨Z332,(R u82 Z1328 82),(R u34 (R u18 Z2551 18) 34),Z3976⟩,⟨(R Z616 u108 108),(R Z1547 u96 96),(R Z2802 u114 114),(R Z4067 u96 96)⟩,⟨Z795,Z1905,(R (R (R Z3120 u108 108) u123 123) u128 128),Z795⟩,⟨Z1059,(R u34 Z2128 34),Z3813,Z1059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1074,(R u98 Z2163 98),Z3854⟩,⟨Z342,Z1345,Z2601,(R Z3982 u23 23)⟩,⟨Z630,(R u127 (R u95 Z1598 95) 127),(R u63 Z2820 63),(R Z4074 u96 96)⟩,⟨Z807,(R u98 Z1937 98),(R u63 Z3137 63),Z807⟩⟩,⟨⟨(R u65 Z128 65),Z1158,Z2294,Z3914⟩,⟨(R u65 Z440 65),Z1401,Z2671,Z4009⟩,⟨Z665,Z1765,(R Z2911 u128 128),Z4108⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2006 u111 111),(R u63 Z3239 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1218,(R u63 Z2385 63),Z3937⟩,⟨Z512,Z1452,Z2706,(R Z4030 u23 23)⟩,⟨(R Z721 u110 110),(R u34 Z1811 34),(R u126 Z2992 126),Z4139⟩,⟨Z962,Z2045,Z3489,Z962⟩⟩,⟨⟨Z288,Z1280,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3959⟩,⟨(R u107 Z558 107),Z1501,(R Z2778 u62 62),Z4051⟩,⟨Z783,Z1886,Z3071,Z783⟩,⟨(R u82 Z1010 82),(R u107 Z2091 107),Z3644,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1089 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3896⟩,⟨Z347,(R u95 Z1368 95),Z2623,Z3986⟩,⟨Z646,(R (R Z1630 u31 31) u160 160),Z2866,Z4079⟩,⟨Z814,(R Z1955 u110 110),(R u126 Z3221 126),Z814⟩⟩,⟨⟨Z159,(R u95 Z1169 95),(R Z2302 u173 173),Z3919⟩,⟨(R u65 Z447 65),Z1418,Z2681,Z4013⟩,⟨Z671,Z1779,(R Z2934 u185 185),Z4112⟩,⟨(R u82 Z902 82),Z2011,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1234 u96 96),(R u63 Z2398 63),(R Z3943 u23 23)⟩,⟨Z529,(R (R Z1471 u31 31) u157 157),(R Z2726 u181 181),(R Z4035 u96 96)⟩,⟨Z751,(R u98 Z1837 98),(R u126 Z2998 126),Z4147⟩,⟨Z969,Z2052,Z3498,Z969⟩⟩,⟨⟨Z309,(R u18 Z1299 18),Z2499,Z3965⟩,⟨Z592,(R Z1525 u62 62),Z2783,Z4057⟩,⟨Z787,Z1893,(R Z3092 u188 188),Z787⟩,⟨Z1023,Z2100,Z3756,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1109 82),Z2235,Z3901⟩,⟨Z400,Z1375,(R (R Z2642 u119 119) u123 123),Z3994⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),(R Z2883 u184 184),Z4091⟩,⟨(R Z824 u96 96),(R Z1980 u167 167),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),(R Z824 u96 96)⟩⟩,⟨⟨Z176,Z1197,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3924⟩,⟨Z455,Z1436,Z2691,(R (R Z4019 u23 23) u96 96)⟩,⟨Z700,(R u107 Z1790 107),Z2946,Z4128⟩,⟨(R u82 Z910 82),Z2021,(R u63 Z3272 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,Z2448,Z3947⟩,⟨Z544,(R u95 Z1476 95),Z2745,Z4041⟩,⟨(R u95 Z767 95),Z1852,(R u126 Z3010 126),Z4155⟩,⟨(R u18 Z985 18),Z2056,Z3602,(R u18 Z985 18)⟩⟩,⟨⟨Z329,(R u82 Z1319 82),(R (R Z2537 u97 97) u114 114),Z3971⟩,⟨(R Z613 u108 108),(R u126 Z1536 126),(R u126 Z2794 126),Z4062⟩,⟨Z792,(R Z1901 u97 97),Z3112,Z792⟩,⟨Z1053,Z2109,Z3799,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1120 82),Z2242,Z3906⟩,⟨Z404,Z1394,Z2647,Z4005⟩,⟨Z659,(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z4099⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,(R u63 Z3234 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z186,Z1211,Z2331,Z3931⟩,⟨Z497,(R Z1443 u96 96),(R Z2696 u114 114),(R Z4025 u23 23)⟩,⟨Z711,Z1799,(R (R Z2961 u123 123) u125 125),Z4135⟩,⟨Z949,Z2041,Z3318,Z949⟩⟩,⟨⟨Z262,Z1268,(R Z2459 u176 176),Z3955⟩,⟨(R u107 Z551 107),(R u95 Z1484 95),(R Z2751 u125 125),Z4046⟩,⟨Z779,Z1875,(R u63 Z3025 63),Z4160⟩,⟨(R u82 Z1000 82),Z2060,Z3635,(R u82 Z1000 82)⟩⟩,⟨⟨Z333,(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3977⟩,⟨Z618,(R u127 (R u95 Z1592 95) 127),(R u63 Z2808 63),(R Z4069 u96 96)⟩,⟨Z796,(R u34 Z1910 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z796⟩,⟨Z1064,(R u34 Z2131 34),Z3823,Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
