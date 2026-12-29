import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 17314234378) (lf 131956025983066) (lf 17314234378) (lf 17314234378)) (lf 133602945179827) (lf 12617996332616565440534) (lf 16980549869)) (node (lf 30238650343447) (lf 1414164371881812018) (lf 53332555767837) (lf 3211577)) (node (lf 10738720918) (lf 15638143177) (lf 1612345298024710182) (lf 3244397)) (node (lf 32438747488267) (lf 62128917192777) (lf 1657386792259289136) (lf 113260167282716))) (node (node (node (lf 106507) (lf 138554572243056) (lf 106507) (lf 106507)) (lf 12416622741) (lf 66526963769431) (lf 3227907)) (node (lf 14429905047) (lf 139100906021037) (lf 139103053652125) (lf 3162439)) (node (lf 88521357598865) (lf 129207314784459) (lf 132506789404841) (lf 3252619)) (node (lf 7315234859) (lf 132505178546321) (lf 134706483585203) (lf 131951999451166))) (node (node (lf 5301985311) (lf 101717107957911) (lf 123709622509721) (lf 3490077)) (node (lf 7969822190145161576596) (lf 14228750536) (lf 1843297) (lf 3473751)) (node (lf 56628540153895) (lf 15906480331) (lf 129758144512202) (lf 3441023)) (node (lf 11142112670088899674150) (lf 120410953392339) (lf 13724936101522781667380) (lf 119859250413626))) (node (node (lf 936845490254913672) (lf 101717107974297) (lf 1558297154224275530) (lf 3326245)) (node (lf 10478164998020239958036) (lf 15503843527) (lf 15101206689) (lf 3514795)) (node (lf 7046832169) (lf 114363102478534) (lf 132507057873069) (lf 138548129792016)) (node (lf 132503030849681) (lf 14564368595) (lf 1693419988130136120) (lf 2064508)))) (node (node (node (node (lf 1368215) (lf 128657893703776) (lf 1368215) (lf 1368215)) (lf 133053122248883) (lf 118211661586583) (lf 778303)) (node (lf 47830836371475) (lf 12685107371) (lf 123709890978005) (lf 3440955)) (node (lf 53328528793629) (lf 1663051) (lf 127558852591782) (lf 3441009)) (node (lf 10994520702001000833034) (lf 123709085573325) (lf 16175145137) (lf 126454307012636))) (node (node (lf 95118293082253) (lf 31339772796967) (lf 66526426882073) (lf 3326211)) (node (lf 48932092911641) (lf 4228341807) (lf 9298167940976811278492) (lf 3359055)) (node (lf 123705863938193) (lf 128657491853515) (lf 1117020816129196200) (lf 3449251)) (node (lf 90673421238059478307651596) (lf 8855446076609772716176) (lf 134156727763122) (lf 113261375242286))) (node (node (lf 5435957261) (lf 101167352135830) (lf 123709622493337) (lf 3440927)) (node (lf 12550660253) (lf 56630687899719) (lf 53332287299617) (lf 3359067)) (node (lf 11745435815) (lf 14027432077) (lf 1941613) (lf 83572547584016)) (node (lf 11812593830) (lf 119861130461395) (lf 136905641320629) (lf 131953878499386))) (node (node (lf 5570224147) (lf 136901614297241) (lf 120960977617098) (lf 3162411)) (node (lf 12684861589) (lf 5436416071) (lf 194620672491619) (lf 3309923)) (node (lf 15637749927) (lf 13893189830) (lf 139104396091565) (lf 1245208)) (node (lf 1080961229026328720) (lf 14832836821) (lf 16712016089) (lf 126457662455886)))) (node (node (node (node (lf 40133852274697) (lf 128658296356966) (lf 40133852274697) (lf 40133852274697)) (lf 7852171315) (lf 972895731106496662) (lf 2072801)) (node (lf 100615985504407) (lf 68723570860085) (lf 121510733455517) (lf 3350935)) (node (lf 53328528777241) (lf 58829979639883) (lf 62129454243913) (lf 3359091)) (node (lf 129205167055019) (lf 132505178595529) (lf 64329148424243) (lf 95668115193886))) (node (node (lf 2080514059) (lf 30239992635415) (lf 66526963769369) (lf 3514795)) (node (lf 119307280490633) (lf 4228243487) (lf 6510338127) (lf 3490127)) (node (lf 160532187676712) (lf 6241755211) (lf 59930564976683) (lf 3219847)) (node (lf 12685025453) (lf 63228026200147) (lf 68727597867123) (lf 119858981978166))) (node (node (lf 44533509529617) (lf 66524279136309) (lf 9150593986187843240136) (lf 3211553)) (node (lf 12483543196) (lf 1468229559387750471) (lf 12986944728738332016672) (lf 3490139)) (node (lf 15503532199) (lf 8707854109071898132620) (lf 68726792478797) (lf 100065222246416)) (node (lf 62125695688745) (lf 5973385299) (lf 1135043461982617780) (lf 1753174))) (node (node (lf 99516339658901) (lf 1116994424628740264) (lf 68725987057755) (lf 3522863)) (node (lf 14832607389) (lf 7047094345) (lf 15705358563) (lf 3424615)) (node (lf 12416524425) (lf 44535523155985) (lf 1135039063399170220) (lf 123155503644696)) (node (lf 32439284441139) (lf 1761367) (lf 2072701) (lf 138552290541646)))) (node (node (node (node (lf 13490135177) (lf 131957099724906) (lf 13490135177) (lf 13490135177)) (lf 12416622771) (lf 53332287348821) (lf 138555110064352)) (node (lf 118209782161559) (lf 68723570745373) (lf 123709890928797) (lf 3227973)) (node (lf 10625756950164750401552) (lf 12175328513094859710474) (lf 66528037642313) (lf 3178869)) (node (lf 1417261) (lf 132505178595473) (lf 1666395641519685682) (lf 119857371365406))) (node (node (lf 5301985297) (lf 11437233557518980268054) (lf 136903762043093) (lf 3244303)) (node (lf 119309428072601) (lf 178126521466952) (lf 6376087583) (lf 3342675)) (node (lf 12081004712) (lf 5436448781) (lf 13355929156955920744490) (lf 3506557)) (node (lf 15906218125) (lf 63228026183699) (lf 68727329415221) (lf 131953610063926))) (node (node (lf 792721505079361672) (lf 66524279119897) (lf 12765570287955625001034) (lf 3195173)) (node (lf 1286173) (lf 127008023060679) (lf 15101304993) (lf 3375457)) (node (lf 15503646887) (lf 5436465223) (lf 68726792233005) (lf 126453501706256)) (node (lf 97318524526737) (lf 7852466261) (lf 66528305946681) (lf 1917034))) (node (node (lf 116560313417877) (lf 1531963) (lf 68725718605901) (lf 3359031)) (node (lf 2214846487) (lf 14564270279) (lf 57731273482279) (lf 3342697)) (node (lf 1400875) (lf 53331750412305) (lf 62129454063665) (lf 138548666662936)) (node (lf 63225878437907) (lf 47834326425623) (lf 1711436585663037532) (lf 136353804124246))))) (node (node (node (node (node (lf 1237129) (lf 136354072559706) (lf 1237129) (lf 1237129)) (lf 133603213615283) (lf 119311441748167) (lf 16980549853)) (node (lf 47830836387863) (lf 1414164371881812010) (lf 68725987057741) (lf 3277113)) (node (lf 1318945) (lf 14564270217) (lf 128108608643271) (lf 3309933)) (node (lf 58827831894059) (lf 62128917192721) (lf 16175177905) (lf 117658213859356))) (node (node (node (lf 352267) (lf 138555109113976) (lf 352267) (lf 352267)) (lf 16443187381) (lf 53332287348761) (lf 3260675)) (node (lf 1253401) (lf 139100906021021) (lf 9298167940976811344076) (lf 3211591)) (node (lf 123705863954585) (lf 129207314800843) (lf 136904835915977) (lf 3375481)) (node (lf 4094042157) (lf 132506252353681) (lf 133605898215603) (lf 136350046027806))) (node (node (lf 1216014782356914186) (lf 101717107859607) (lf 136903762043081) (lf 3522845)) (node (lf 7969822186296669536392) (lf 1630279) (lf 53332555800657) (lf 3490135)) (node (lf 56628540203047) (lf 13758980237) (lf 129758144512170) (lf 3473791)) (node (lf 97318524510375) (lf 133605092925651) (lf 13724936103172250435636) (lf 123157785346106))) (node (node (lf 1543675923) (lf 136901614297269) (lf 121510733439179) (lf 3162407)) (node (lf 10478164998020239958028) (lf 15503909063) (lf 1013430876934635680) (lf 3539297)) (node (lf 7046897705) (lf 114363102478534) (lf 139104127639757) (lf 85772107743256)) (node (lf 132503030833297) (lf 14832804051) (lf 1693419987324829752) (lf 117661569302606)))) (node (node (node (node (lf 1630359) (lf 131956428636256) (lf 1630359) (lf 1630359)) (lf 133053390684339) (lf 118761685926086) (lf 25636356158)) (node (lf 47832446984211) (lf 12550824107) (lf 123709890977997) (lf 3506491)) (node (lf 18144022437905) (lf 50033081294923) (lf 127008761233574) (lf 3457393)) (node (lf 102816082665643) (lf 132505178595533) (lf 16174948529) (lf 128653330300956))) (node (node (lf 112710479126669) (lf 31339772796951) (lf 66526963769429) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 4228341791) (lf 9298154428528259072156) (lf 3408207)) (node (lf 123705863905425) (lf 128657491869899) (lf 1117024664621220008) (lf 3506553)) (node (lf 11879686315) (lf 1728595) (lf 1099011914909499570) (lf 1490998))) (node (node (lf 3288604689) (lf 101167352037526) (lf 136903762026649) (lf 3490079)) (node (lf 14698143901) (lf 56630687948871) (lf 12986944728738600517712) (lf 3391835)) (node (lf 127005338443943) (lf 15906611405) (lf 68727060930667) (lf 85771570872336)) (node (lf 11745444006) (lf 133055269994707) (lf 139104664576213) (lf 136351925076026))) (node (node (lf 5570453523) (lf 136901614280857) (lf 1810525) (lf 3309867)) (node (lf 14832345237) (lf 5973286983) (lf 194621209362531) (lf 3342691)) (node (lf 12416589993) (lf 1712209) (lf 132507057627309) (lf 113259898847256)) (node (lf 1080961229026295952) (lf 16443449557) (lf 16712016057) (lf 128656685744206)))) (node (node (node (node (lf 10268844169) (lf 131956831289446) (lf 10268844169) (lf 10268844169)) (lf 4094107701) (lf 118761685827734) (lf 2040049)) (node (lf 118208171548823) (lf 68723570860077) (lf 139103053766861) (lf 3547567)) (node (lf 53328528777233) (lf 50033081278475) (lf 62129454243881) (lf 3391859)) (node (lf 102266259734699) (lf 114912858284177) (lf 63228563054643) (lf 1294366))) (node (node (lf 5301739531) (lf 34638307581975) (lf 66526426767385) (lf 3547567)) (node (lf 119309428007061) (lf 11732412989545260630046) (lf 6510338079) (lf 3211601)) (node (lf 1417385) (lf 7315497035) (lf 1630362445917470794) (lf 3375485)) (node (lf 11879686285) (lf 63228026216531) (lf 66528306159701) (lf 123157516910646))) (node (node (lf 97317584773257) (lf 31339772715033) (lf 9150593986187708924056) (lf 3244321)) (node (lf 14631026844) (lf 118211393167559) (lf 12986944727638820388896) (lf 3539291)) (node (lf 12282355879) (lf 1695823) (lf 68726792478765) (lf 1179664)) (node (lf 62125695688721) (lf 6241820755) (lf 2039929) (lf 1785946))) (node (node (lf 117108525703317) (lf 1116994424628740248) (lf 53332555816989) (lf 3211569)) (node (lf 121506572181645) (lf 7047159881) (lf 16242229475) (lf 3457383)) (node (lf 15637881001) (lf 53331750412361) (lf 1974385) (lf 126454038577176)) (node (lf 63225878454323) (lf 48934106587207) (lf 68727329366109) (lf 119861129461846)))) (node (node (node (node (lf 92919001391241) (lf 136355146301546) (lf 92919001391241) (lf 92919001391241)) (lf 12685058227) (lf 66526426882133) (lf 3162371)) (node (lf 12282224791) (lf 103916399665309) (lf 123709890863261) (lf 3260741)) (node (lf 88521357631641) (lf 12175328519691929477130) (lf 66528037642281) (lf 3277173)) (node (lf 3288703019) (lf 123709085556881) (lf 1666395090623021106) (lf 123155906297886))) (node (node (lf 3154370571) (lf 11437260579666835849238) (lf 119311441764505) (lf 3178773)) (node (lf 119309428007049) (lf 1679561) (lf 6376054863) (lf 3359063)) (node (lf 1368103) (lf 7315628109) (lf 1630361895557480490) (lf 3359103)) (node (lf 8707709976289488486540) (lf 12470512453668972429395) (lf 68727597867093) (lf 136351656640566))) (node (node (lf 936836693155217544) (lf 66524279021593) (lf 12765570287955625001034) (lf 3227941)) (node (lf 51131384602653) (lf 14430052551) (lf 15101272273) (lf 3408225)) (node (lf 3825541159) (lf 5302214727) (lf 13429734148749316948012) (lf 128652524994576)) (node (lf 132503030849709) (lf 7852499029) (lf 66527500640313) (lf 1966192))) (node (node (lf 1237015) (lf 33539064487979) (lf 51133398229021) (lf 3424567)) (node (lf 4228112407) (lf 15638012103) (lf 1612345848116297798) (lf 3359083)) (node (lf 32438747504683) (lf 62127843434513) (lf 1657386792527921232) (lf 86871887822876)) (node (lf 11289668611578937106450) (lf 12617996333166656897094) (lf 1711436585663037500) (lf 123159932829786))))) (node (node (node (node (node (lf 1368201) (lf 138553095848026) (lf 1368201) (lf 1368201)) (lf 133603213631667) (lf 119311441748119) (lf 16980484317)) (node (lf 47832447000599) (lf 1414164371814629418) (lf 68725987057693) (lf 3359035)) (node (lf 18144022470681) (lf 15638012041) (lf 127558852821190) (lf 3285391)) (node (lf 58827026554891) (lf 101553901350691461298487368) (lf 132507057660081) (lf 119857237147676))) (node (node (lf 614411) (lf 9002857885867424759956) (lf 66526426882121) (lf 3285391)) (node (lf 48929945346069) (lf 139100905906333) (lf 8265136760400524181660) (lf 3162443)) (node (lf 123705863954577) (lf 119860593524939) (lf 136904835915945) (lf 3408249)) (node (lf 7315267629) (lf 8855446076609906966728) (lf 134156727894226) (lf 138549069316126))) (node (node (lf 1216014783430656010) (lf 828762948696850582) (lf 119311441666201) (lf 3359007)) (node (lf 7969822190145161576584) (lf 47834058006599) (lf 53332555800609) (lf 3539287)) (node (lf 1324114368627277863) (lf 14832771277) (lf 129758144315562) (lf 3506559)) (node (lf 96768768688294) (lf 133605361361107) (lf 139104933028083) (lf 126456320278586))) (node (node (lf 3422724115) (lf 101717107875993) (lf 14832853195) (lf 3211559)) (node (lf 12684894365) (lf 1035945575865450695) (lf 1859683) (lf 3162467)) (node (lf 11879653543) (lf 13960339658) (lf 139104127639725) (lf 86871619387416)) (node (lf 132503030800529) (lf 16443416787) (lf 16712114361) (lf 119860592590926)))) (node (node (node (node (lf 1630375) (lf 136354475212896) (lf 1630375) (lf 1630375)) (lf 1482805) (lf 972895731106496662) (lf 2072825)) (node (lf 47832447049751) (lf 103366643826858) (lf 123709890977949) (lf 3522875)) (node (lf 53328528793625) (lf 58829174317131) (lf 1908841) (lf 3482023)) (node (lf 129204361732267) (lf 114912858316945) (lf 1085497268139327664) (lf 136349911810076))) (node (node (lf 112160656195725) (lf 31339772698647) (lf 66526426865689) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 4228309039) (lf 6510338139) (lf 3440975)) (node (lf 1008894837821505688) (lf 1679437) (lf 1925227) (lf 3539321)) (node (lf 12684992683) (lf 50033618231379) (lf 133605831098546) (lf 113261912113206))) (node (node (lf 5436088337) (lf 100617260679318) (lf 123709622395033) (lf 3522847)) (node (lf 14698373277) (lf 1468220762757857351) (lf 12986944728738600517664) (lf 3440987)) (node (lf 12282306727) (lf 14832738445) (lf 62129722712141) (lf 86871082516496)) (node (lf 1450033) (lf 133055538430163) (lf 139104664576181) (lf 138550948364346))) (node (node (lf 15944596496403) (lf 136901614182553) (lf 53332555817045) (lf 3457325)) (node (lf 12684861581) (lf 7047028807) (lf 194621209395299) (lf 3359079)) (node (lf 11879653513) (lf 53331750412365) (lf 1135039063399416012) (lf 117657945423896)) (node (lf 1080961228892078224) (lf 16443482325) (lf 16711884985) (lf 131955220676686)))) (node (node (node (node (lf 11342585993) (lf 136354877866086) (lf 11342585993) (lf 11342585993)) (lf 7852204085) (lf 118211594469526) (lf 2040033)) (node (lf 12282175639) (lf 68723570860061) (lf 121510733389981) (lf 3178821)) (node (lf 53328528744465) (lf 58829174300683) (lf 66527500755017) (lf 3424627)) (node (lf 128654538801323) (lf 132506252353743) (lf 1666395641519816786) (lf 113260301500446))) (node (node (lf 3154370577) (lf 11437260579666835947558) (lf 103972048106303450790821912) (lf 3383707)) (node (lf 101715631349897) (lf 630857) (lf 6376087639) (lf 3244369)) (node (lf 1482921) (lf 6241787981) (lf 1630362445917470762) (lf 3391869)) (node (lf 15906250925) (lf 50033618214931) (lf 66528306159669) (lf 126456051843126))) (node (node (lf 114910844559497) (lf 66524279136297) (lf 1794139) (lf 3293473)) (node (lf 14631256220) (lf 127007486189767) (lf 15101305049) (lf 3244381)) (node (lf 127005875364007) (lf 44535523139655) (lf 68727060930637) (lf 113259361976336)) (node (lf 62125695639569) (lf 7852433491) (lf 66528306077785) (lf 1835104))) (node (node (lf 117110136316053) (lf 1116994424628641944) (lf 68725718605909) (lf 3244337)) (node (lf 8117414157133615890572) (lf 7047028745) (lf 16242262243) (lf 3506535)) (node (lf 15637749897) (lf 62127843434569) (lf 62129722695761) (lf 131951596797976)) (node (lf 32439284424723) (lf 48934106587159) (lf 68727329366077) (lf 123159664394326)))) (node (node (node (node (lf 110511187435657) (lf 138554169589866) (lf 110511187435657) (lf 110511187435657)) (lf 16443154611) (lf 48934106603545) (lf 3187075)) (node (lf 14429708439) (lf 139100906021045) (lf 139103322218653) (lf 3293509)) (node (lf 88521357631633) (lf 120410416455883) (lf 13282160193960348811304) (lf 3309941)) (node (lf 4094009387) (lf 132505178579089) (lf 134706483716307) (lf 126454441230366))) (node (node (lf 5301854219) (lf 11437260579116744491030) (lf 123709622509769) (lf 3522841)) (node (lf 6789122479188201341064) (lf 1745097) (lf 6376054815) (lf 3408215)) (node (lf 30239724216359) (lf 14027432139) (lf 130307900137643) (lf 3383707)) (node (lf 1433647) (lf 12470512451469814947858) (lf 68727597867061) (lf 138550679928886))) (node (node (lf 936845489248239752) (lf 11511025036863824265240) (lf 1558297154291458130) (lf 3260709)) (node (lf 10478020867438799912972) (lf 127008023109831) (lf 123709622460577) (lf 3440993)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 13429788191944845393964) (lf 131951059927056)) (node (lf 97318524493969) (lf 6241820693) (lf 1693419988130267224) (lf 1982578))) (node (node (lf 17044108140563) (lf 34638576115755) (lf 68725718605853) (lf 3506487)) (node (lf 10551960982613844549654) (lf 14564335817) (lf 1612345848116297766) (lf 3391851)) (node (lf 58827026571307) (lf 62128917192781) (lf 1657386792527921200) (lf 100066027552796)) (node (lf 11289920815357093109778) (lf 12617996333166656897046) (lf 1711436585662906428) (lf 126458467762266))))) (node (node (node (node (node (lf 1630345) (lf 126458870415456) (lf 1630345) (lf 1630345)) (lf 102266796671155) (lf 119311441649815) (lf 1139544861982818492)) (node (lf 30238650327059) (lf 12685107379) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 127558852821158) (lf 3375473)) (node (lf 58827831861259) (lf 101553310987325458780586000) (lf 16175145169) (lf 123155772080156))) (node (node (lf 5033517067) (lf 1499191) (lf 48934106505241) (lf 3293443)) (node (lf 48932092846103) (lf 4228341815) (lf 9298167940976811344028) (lf 3342667)) (node (lf 123705863938201) (lf 128656686547147) (lf 1080992019110232232) (lf 3424633)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 134156727894194) (lf 1425454))) (node (node (lf 1187857) (lf 101167352135846) (lf 136903762043033) (lf 3408159)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 53332555735073) (lf 3211609)) (node (lf 100617059377319) (lf 15906513101) (lf 129207784521898) (lf 3539327)) (node (lf 11812593834) (lf 133605361377491) (lf 136905641320661) (lf 128655343566906))) (node (node (lf 3422740499) (lf 136901614297257) (lf 14698569931) (lf 3326247)) (node (lf 14832378013) (lf 1646665) (lf 63229100089443) (lf 3260771)) (node (lf 12416524455) (lf 13960339654) (lf 130307900154029) (lf 100065759117336)) (node (lf 1080961229026328744) (lf 14295916693) (lf 136905641107641) (lf 123159127523406)))) (node (node (node (node (lf 108862792450184) (lf 138553498501216) (lf 108862792450184) (lf 108862792450184)) (lf 3825639475) (lf 118761685926038) (lf 2072817)) (node (lf 10671562903) (lf 1548349) (lf 139103053766869) (lf 3162431)) (node (lf 53328528793617) (lf 58829979623499) (lf 66528037642343) (lf 3506545)) (node (lf 129205167038635) (lf 123709085573321) (lf 1990771) (lf 138548935098396))) (node (node (lf 112161730035853) (lf 34638307680295) (lf 66526963769417) (lf 3482023)) (node (lf 101715631349911) (lf 4228309023) (lf 6510338135) (lf 3457359)) (node (lf 1008894837687255184) (lf 5436448843) (lf 59930565173323) (lf 3187075)) (node (lf 15906218155) (lf 63227757764691) (lf 2007157) (lf 117659958689846))) (node (node (lf 5436219409) (lf 1515577) (lf 136903761928345) (lf 3178785)) (node (lf 14698373279) (lf 1468229558850879559) (lf 12986944728738600452128) (lf 3473755)) (node (lf 127005875314855) (lf 15906480269) (lf 62129722712109) (lf 95667175669776)) (node (lf 62125695688749) (lf 1744981) (lf 1117027414004367540) (lf 1687630))) (node (node (lf 10182981059645284720658) (lf 833265998702641304) (lf 53332555817037) (lf 3440943)) (node (lf 14832345229) (lf 5973352521) (lf 133606435250403) (lf 3408231)) (node (lf 15637815465) (lf 62127843434573) (lf 1135039063399415980) (lf 119856968712216)) (node (lf 1466419) (lf 9003002018649834406036) (lf 1121530463204868280) (lf 136353267253326)))) (node (node (node (node (lf 13490069641) (lf 138553901154406) (lf 13490069641) (lf 13490069641)) (lf 7852236853) (lf 1777753) (lf 1974497)) (node (lf 14429659287) (lf 68723570810909) (lf 139103053766813) (lf 3195205)) (node (lf 10625473221738958618640) (lf 58829979607051) (lf 66527500754985) (lf 3506547)) (node (lf 128655344107691) (lf 123709085573265) (lf 1666395641519816754) (lf 117658348077086))) (node (node (lf 5301854225) (lf 11437260579666835947542) (lf 123709622509781) (lf 3211535)) (node (lf 119307817394313) (lf 696397) (lf 6376087631) (lf 3162451)) (node (lf 1482925) (lf 7315529805) (lf 1630362445917274154) (lf 3416479)) (node (lf 15906349229) (lf 63227757748243) (lf 68727329415253) (lf 128655075131446))) (node (node (lf 114910844690577) (lf 66524279136281) (lf 51133398278219) (lf 3178789)) (node (lf 14631256222) (lf 13893181639) (lf 15101305041) (lf 3318163)) (node (lf 15503581351) (lf 5436465227) (lf 68727060930605) (lf 119856431841296)) (node (lf 11215841098488869093392) (lf 6241853525) (lf 66528306077753) (lf 1884262))) (node (node (lf 116560313385109) (lf 1116994424494424216) (lf 51133398294557) (lf 3277107)) (node (lf 1302559) (lf 14027399367) (lf 1892455) (lf 3539303)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 62129722695729) (lf 136349643374616)) (node (lf 63225878470707) (lf 48934106488855) (lf 68727329235005) (lf 128657222615126)))) (node (node (node (node (lf 900812294652559497) (lf 136355548954736) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685090997) (lf 53332287348809) (lf 3195139)) (node (lf 118209782210711) (lf 103916399599773) (lf 139103053717661) (lf 3342661)) (node (lf 123705863954589) (lf 129206509478091) (lf 132506789404873) (lf 3342709)) (node (lf 3020251149) (lf 123709085524113) (lf 134706483716275) (lf 128653464518686))) (node (node (lf 5301985291) (lf 101717107957927) (lf 136904298930391) (lf 3375389)) (node (lf 7969714099905612644488) (lf 1745101) (lf 6375989279) (lf 3424599)) (node (lf 56628003282983) (lf 14832738507) (lf 129207851638955) (lf 3408255)) (node (lf 3288719399) (lf 12470512453668838203410) (lf 13724918087124272185396) (lf 1523770))) (node (node (lf 936845490254913676) (lf 11511308765289616048152) (lf 1558297154291458122) (lf 3309861)) (node (lf 10478164982626875768844) (lf 14430101703) (lf 15101272225) (lf 3490145)) (node (lf 3825606697) (lf 114912858300615) (lf 132507057873101) (lf 136349106503696)) (node (lf 132503030849705) (lf 7852433429) (lf 1693419988130267192) (lf 2031736))) (node (node (lf 47830433718291) (lf 11584834534455804051498) (lf 68725987057749) (lf 3522871)) (node (lf 10805829783) (lf 15638077641) (lf 1612345848116068390) (lf 3457387)) (node (lf 58827831877675) (lf 53331750395921) (lf 1657386792527724592) (lf 1277980)) (node (lf 102816619602099) (lf 12617996333166656798742) (lf 1711436585126035516) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9a412c3c70815 0x20a63a9882783a6 0x20ae1bb84b106b9 0xc7c416c2fd0581) (w 0xd92417c36906ce 0xbdc1b2483186d6 0x25c209483386d2 0xc7c16082d3106b)) (q (w 0x13ec161840a906f 0x20dc2a084e50b3a 0x18043ec87690fa2 0x20a42c048398b96) (w 0x20f601a87589077 0x191241fc73d0dd9 0x10c43b946458e7a 0x21061c683648ee7))) (q (q (w 0x1dce40a8773100d 0x1c22421c7290e4d 0x1604422c7270e52 0x21262778504908f) (w 0x102a425c2ff06cd 0x1114160482f905e 0x150418f8837109b 0x172c300882f0b3a)) (q (w 0x20de39486dc905f 0x2146268884f8e4e 0x1b62429c50f0bb9 0x1cec30546458c8a) (w 0x1cf439148558c6a 0x216639e86d890af 0x216e36c873d0e75 0x217e268885d8c16)))) (q (q (q (w 0x214c27d883f0e45 0x1cf434248618a1e 0x197a432c6d910c7 0xae4098869d0dae) (w 0x21a642a872290cf 0x18bc379486b8bc2 0x1e72436c5010de7 0x212c282483d907a)) (q (w 0x21a4429486f85aa 0x215e42b867890d3 0xda2438c32308d1 0x5a429548738586) (w 0x21de1e3846890eb 0xd9c43cc33d1059 0x21f619e836690f7 0x1cec43fc73d0e0d))) (q (q (w 0x143c30585811103 0x22161c982c09107 0x18cc3264887871a 0xd9c18f88848c9b) (w 0x1c84380488586d2 0x157615c855d0d32 0x54c380c1910395 0x222e0a181c09113)) (q (w 0x1502423c84710a5 0x180419184690b3a 0xdac1b3488d8c06 0x2246102828c911f) (w 0x18c4449c7450c15 0xd9a44bc64b112b 0xe4c1b348998586 0x227604781009137))))) (q (q (q (q (w 0x4543c9889f8ed2 0xe0c2688103021e 0x1b7416b88850ea6 0x1f5c42987270c5a) (w 0x12b430787db0b5e 0xc7c160888d0fa6 0x172c3ec86010a82 0x1f5430687df0842)) (q (w 0xc7c160886f0c22 0x172c3ec86010a82 0xe0c08a84d090df 0x228444287529143) (w 0x214c393862d0dba 0x14143b487d70862 0x1f44169884b105e 0x150418f82c110de))) (q (q (w 0x1f6c2e586010b5e 0x12b430687df0c1e 0x1f543ec888d0fa6 0xaa43d346018c22) (w 0x7340e48826905f 0x1d4c1c18581104f 0x1c2427e813b110a 0xb0c31a862d0dda)) (q (w 0x214c43087230e4e 0x1bb628784e50b5e 0x1e4c3a082af0c15 0x264049862d0f56) (w 0x20e43b4840f0de2 0x105c21084310fa2 0x16743eb850f0dda 0x1f4c256860109de)))) (q (q (q (w 0x1f643ed87df111a 0x1844307860d0faa 0xabc3c946018b96 0x26404986ed8f56) (w 0x10c43e88769081e 0x1da241cc4170842 0x108421887d1106a 0x12bc3f9484b882e)) (q (w 0x21ec1b44861895a 0x14240b9824690df 0x143c41d4885829e 0x11cc08d87829077) (w 0x108421887f30eda 0x1e0e08184d1099e 0xd9a446c1570a11 0x49408048a1872e))) (q (q (w 0x229611185d09147 0x229e2de82910bf5 0x22a60e8851b0af9 0x22ae2f188450af9) (w 0x71a456c54b0a1e 0x49c3ea48af83b6 0x21e61f088789163 0x141a459c7210d31)) (q (w 0x1cdc36d48b582aa 0x24c08048b78e6a 0x22ee37086de9173 0x1ac2357c70d0d5d) (w 0x18b433d46b18dc2 0x22f632284ce8cf7 0x1b64364c73d0d91 0x2306318868a917f)))))) (q (q (q (q (q (w 0x1b42461c7370d0d 0x1b2439948c19182 0x231e1c782c0918b 0x231a464c2dd06c1) (w 0x1d0430548c78916 0x213621d884c8e83 0x232e3ea84af0fa1 0x1f3c466c3890581)) (q (w 0x1e4c25e87d0919f 0x234e0f7828091a3 0x192c11d86310cf9 0x235639486be8cfb) (w 0x235e1ff86498c92 0x1c8c35dc73d0d75 0x236e155879291b3 0x1ab2338c6330ce1))) (q (q (w 0x55412648dd91aa 0x124e24982c091bf 0x1ecc3d784210f75 0x238e35d86d891c3) (w 0x192a472c7370e69 0x1cc432c46318c62 0x19da325c1310d02 0x7f632e81fd0c4a)) (q (w 0x1982312c6950571 0x72a315c1310c56 0x1e9a330c28d047e 0x6442a248e7855a) (w 0x23ae04f810091d3 0x150a2e2c5c50b4d 0x5540e448ed89de 0x23c625784ce91df)))) (q (q (q (w 0x1af4479c7370d95 0xd9a47bc45d11eb 0x1bc427f48f985ba 0x1bcc36048fb8c5a) (w 0x23fe39486ac91fb 0x72a480c1550a11 0x143c3ed490382aa 0x241630a86170fbe)) (q (w 0x241e3e983b30fb9 0x24263c982b10f4d 0x1e7a485c50f09fd 0x139c404490d89ce) (w 0xe2c2b5858c921f 0x1d1637087448ad7 0x1fea317c62f0e15 0x1c2e3c3880f08fa))) (q (q (w 0x24460d681b70a89 0x244e15e82bf0751 0x1bee391873d0df5 0x15ec422c8450bc5) (w 0x245e1708366922b 0x246614a81830505 0x9ce13a813504e5 0x1a2413ac7290e29)) (q (w 0x1c4639e87108d13 0x3a38ac2df06cd 0x5cc183473d85be 0x247639185e29237) (w 0x24562a5850f1229 0x71a392c8e50e49 0x1cbc30d491f8316 0x4c400086571243))))) (q (q (q (q (w 0x6160be81851247 0x17822d9c5b30bc1 0x1cdc38949258862 0x3a607480bc8e27) (w 0x186e30e861b0001 0x178a30ec5b10b31 0x65a493c23b10ae 0xc741b449298356)) (q (w 0x24b61c882c09257 0x2492319c6330d19 0x50c280468d84ae 0x24be1918368924b) (w 0x134e269884f0bc5 0x1aa2498c50f0bc5 0x5e40e546a990fe 0x24ce00681c890ff))) (q (q (w 0x1cf249ac191038d 0x160249bc16502da 0x123c2494845908a 0x1bfa249c469091f) (w 0x6c40e346ff8e1a 0x71a0d6c1ad1273 0x60c29b493b82ca 0x1bf639b86fc927b)) (q (w 0x9fa1c8c39106cd 0x1cbc35b493f8c66 0x134a4a0c6950d6f 0x1782269c3830a1e) (w 0x1cbc35249438b5e 0x231e24488c68d4b 0x1f3a4a2c54b0bfd 0x1f4425d894786d2)))) (q (q (q (w 0x252e27083669293 0x232c004800d0202 0x1f4425d87cf11a2 0x253e12b87de929b) (w 0x103c16984370581 0xf8443d4951882a 0x25340068413082a 0x119c3e9487b8012)) (q (w 0x21ec3e74953896e 0x24006841512a6 0x21ee0068369129a 0x4944a9c0390ea5) (w 0x1e4c3ea89558202 0x21ec3e784bf0962 0x255e00481530f4e 0x1bc24acc54b0afd))) (q (q (w 0xb741b447298e52 0x1f3c1c788ce92b7 0xb024afc36512bb 0x122c160496185a6) (w 0x2596245846892c7 0x10524b3c2950efd 0x25ae0048969801a 0x14024b6c3e90581)) (q (w 0x25ac4a6496f89ce 0x25ce270810092e3 0x25d61b283690812 0x1e4a4bbc00d0825) (w 0x12dc25c87cf12ea 0x25c44a683c10fa6 0x25d44af87ce92eb 0x25d630887e092bf))))))) (q (q (q (q (q (q (w 0x18d439185e10b62 0x1efc0fb82350cf2 0x1da43ef8257019e 0x182420b8441087e) (w 0x1e4c4ab87ab0276 0x1f4c1e387dd097e 0x25344b8895f096e 0x2534004800d0826)) (q (w 0x1f3c00683688cf3 0x19e633c87d50962 0xd9a4abc9510fa9 0x7b24afc7cf12ba) (w 0x10dc2094971826e 0x21e643c841292f3 0x19e44a6846712d5 0x21ec3e784b70fa6))) (q (q (w 0x21ee01c87ce8cf3 0xb024a6c1cb0f4d 0x1eaa4bdc437087a 0x25f612782570496) (w 0x23444bfc2df0829 0x252a4c0c467019e 0x1f543c9810105be 0x12d425684b90fa2)) (q (w 0x3524c0c9810fa6 0x1f543c98101023e 0x260e3e984ad0972 0x25f43eb88271159) (w 0xd9c3b482e10852 0x1f7c3ed87e10ea6 0x184445184e10246 0x1f4446586150c2e)))) (q (q (q (w 0x209e33c810112fe 0x1e4c46884b312ad 0xc8c18e87d9104e 0x209e4c0898308ce) (w 0x40426f8467081d 0x1e4c3ea87d30fa2 0x12fc25884b70976 0x9da413c8270f9e)) (q (w 0x4043c949578266 0x136c1b087cf097e 0x2524413841309be 0x12c44a344db904e) (w 0x136e41384db0faa 0x11a24a4c82706c9 0x21fc41d4981904e 0x18b434287090506))) (q (q (w 0x177c39187270c6a 0x16c44be837b052a 0x1f6c3f087530ed2 0x228c48281230fbe) (w 0x1f7430a86170c22 0x260420183c709c6 0x33c3df86790c12 0xb8c3eb80cb0efe)) (q (w 0x136c3e984bf0f26 0x25243e784bb0fa2 0x18d624489628c5b 0x12ec3e882db0c5a) (w 0x1f4c26d89490f9e 0x1a1630a87de8c5b 0xd943e747098b62 0x18b6413862d096e))))) (q (q (q (q (w 0x7a2393c4290bc1 0x18b20f4c1eb0266 0xf044a841eb92e6 0x1f4c3e7895d0712) (w 0x1e4c46884b9097e 0x1f3a0f5c62d03d6 0x232c3ea84b105be 0x1e4a0f5c4db03d6)) (q (w 0x1f5425984db813a 0x139c3ec462d83d6 0xc741b148278fae 0x10f421b897b119e) (w 0x12fc3e7800b0816 0x18b40f5809d0f26 0x1e4c25f895e9077 0x20ec20483c1013a))) (q (q (w 0x1f52204c1eb0c5a 0x12e426d462d8c2a 0x10260f584090fa6 0x143429986fb0bc5) (w 0x1f5c285850909ca 0x10a412b854b122a 0x185430887df0fc2 0xd9c1b583950fb6)) (q (w 0x1f6418488cb0cf2 0x1eac04787690646 0x2c25d87cf0136 0x23443e884b50fa6) (w 0x14da26dc1eb0812 0x2c4a346798dfe 0x10243e884bb09b6 0xe3c46641eb83d6)))) (q (q (q (w 0x449086948813 0x7d449144db8572 0x814126469583e2 0x129c15f84a88df7) (w 0x12a61c184d0894f 0x103a387c6e10e1d 0x213441a483b878e 0x21fe1f685a4906b)) (q (w 0x4c2465c32306c1 0xd3402e41fd83fa 0x20c07e48cd868a 0x8142d648cf897a) (w 0x191e39b864691a3 0x133248ac5b110d5 0x23cc39f492190ba 0x25263058459128f))) (q (q (w 0x136a4a8c4ad08e2 0x14224afc30b0626 0x11a24b9c2ff05ee 0x16842e74327864e) (w 0x152c299497d843a 0xffc47184d09303 0x260e15580fc91c7 0x260c323c6470d95)) (q (w 0x22cc35a46cb88be 0x136a1c3c3870572 0xb0235ac3b5075a 0x117a459c44d0892) (w 0x191426849858622 0x10c442885e28c8b 0xf0419248518a1e 0xb7420a49878582)))))) (q (q (q (q (q (w 0x262e238845e9313 0x182a49dc93b0395 0xc241b2498d8e7e 0x117445f84cc931f) (w 0x225644a86d09323 0xc6431486910d4d 0x158c2a049938002 0x4024cbc31f132b)) (q (w 0x1c3c36f49998242 0x266e10285a68e1f 0x144628883810af5 0x13324cec0931331) (w 0x3f235fc6bf106e 0xddc2bd46458c8a 0x23446b80fc906f 0xdcc26848d7855e))) (q (q (w 0x268621884cc933f 0x1d1630587450d85 0x225c4c149a387fe 0x26962428920912f) (w 0x269e0a682650495 0x1cfa4d4c4711241 0x1cd630587350e6e 0x1a7c15c473f8bf2)) (q (w 0x26ae39985fa8d3f 0xd923a1c7430c15 0x21642654395872a 0x1b84361473b8e76) (w 0x23415789a28d87 0xa14319874690b3 0x1ccc2fc49a38c16 0x19fe349867e935b)))) (q (q (q (w 0x26be30582370e8e 0x103a4d8c08504ae 0xd824d9c40b0016 0x26de16189b586d6) (w 0x17fa4dcc12b09c5 0x1b7e36f86e10e72 0x133a39cc2950501 0xd1c1b249bb917e)) (q (w 0x26fe10a85c0937b 0x182a4e0c08d01f9 0x143c27d48819102 0x27160b5824a9387) (w 0x141a34cc6990571 0x142a4e3c505001a 0x21d428549c985c2 0x1cdc4c648758a0a))) (q (q (w 0x1cde14186878d0e 0xd924e5c36b131d 0x9224e6c409063e 0x9a412545e78bce) (w 0x27364e682c0939f 0x149a4b2c32112c9 0x139427d49d182d2 0x1a7634e82b893a7)) (q (w 0x16924eac4b90c15 0x8742e849d789ca 0x15724ecc5a50b5a 0x10fc4d9455d834a) (w 0x1cee39d860a93b7 0x27761da83ad12bd 0x1b424a0c9410571 0x23411b46d18dc2))))) (q (q (q (q (w 0xfbe03983ee93bf 0x15024f0c4371365 0x24408049e3864a 0x1a1e343828093cb) (w 0x133a378c8ff0de1 0x216e23889d510b6 0x23fe305894708b9 0x20aa4a3c2cb06b9)) (q (w 0xb7420549d58596 0x27a646c83fa93cf 0x269a4f5c4b91305 0x12b44c549a7812a) (w 0x270615789c09317 0x238a3c1c8610f05 0x12b44d44861895e 0x1916259864491c7))) (q (q (w 0x216a4c8c4ad1321 0x189c000485b8966 0x18a631480008c4f 0x230fc61f0001) (w 0x188c00046218c42 0x188e32b81308003 0x4c232bc6590261 0x197409846598cb6)) (q (w 0x4c632f81308cb7 0xaca0d4c66d0351 0x1a5c15c42b38d1e 0xae634d82b88cbb) (w 0x6a2305c7470c15 0x1b8432041a98e1a 0x18f6349863c8c83 0x1b92321c6930c85)))) (q (q (q (w 0x1cbc350465f8e5e 0x198e39786628cdb 0xaca334c72f0cd1 0x1cc430f42b38e5e) (w 0x195e39886568c3f 0x188232ec7310cb9 0x1c8432c46218e42 0x1a3e39086988cb3)) (q (w 0x2349c7050dcd 0x1c1432d40018e0a 0xae638282b88cb7 0x189a32ac6d70ca9) (w 0x1b5c34e46278dae 0x199e34886668d2f 0x25f2314c6910c51 0x12f44e0469187ca))) (q (q (w 0x1a6e15489188d33 0x216234ec4b90d95 0x17cc2bd46a1897a 0x109420d86968d97) (w 0x263447984608daf 0x1b964f488528dc3 0x1aaa373c311128d 0xdc3d4470591e6)) (q (w 0x219a386c7910e9e 0x145c433472185de 0x22042bf472f8a2a 0x1d1e18e83648e63) (w 0x21fa2d5c3ab0b55 0xf942d6474f87c6 0x231422f43e58b4e 0x1e4614a847d0bfe)))))))) (q (q (q (q (q (q (q (w 0x275a3d4c00b0201 0x18a437548598756 0x231604e810090ff 0x1cc248cc3ab0b51) (w 0xb8c20a47318a96 0x224c31880fc928f 0x26a61dc895e92fb 0xff2382c70508b1)) (q (w 0x11724e0c45d11ea 0x11724ebc7170da2 0x16462fe87390b22 0x1aa62bd86a906b9) (w 0x151c4f4c1af0ae1 0xff24f7c54113db 0x15242bd49f1810a 0x27d603d810093e7))) (q (q (w 0x69c2ad86970e05 0x1c0e43f84e88ab7 0x233a4fbc09b0201 0x155443349f98216) (w 0x22042bd49fb8aae 0x27f62a5857a9103 0x103a4f7c32313dd 0x11f42c849ff8756)) (q (w 0x280623e845c8b23 0xef203bc07701e9 0xc444a44a039282 0x1cee1bb873a9293) (w 0x103a28ec1630a39 0x12841604a058126 0x13942cd4a07893e 0x282e2a585f89413)))) (q (q (q (w 0x1412506c3cd0815 0x24c2094a0f85b2 0x284e13082489423 0x2762168c2d106b9) (w 0x13bc2a04a1589de 0x26fe4df85e2942f 0x28662e583c30b49 0x104a4dfc9bf0bb9)) (q (w 0xb642844a1b8132 0x287e2e685a6943b 0xd72510c03d0c51 0x18a2511c3350662) (w 0xefa512c35d004a 0x289e1fd83ff00d2 0x1a41df8a250d71 0x1782514c3fb07fe))) (q (q (w 0x121a28ec5dd0a3a 0x1502243c68f0daa 0xc6a347c55f0642 0x16a36ac35d004a) (w 0x2844a343438686 0x160419d855c9457 0x14ca2aec50f0af6 0x102a516c33b0662)) (q (w 0x16c45054a2f85b2 0x5de00d81769417 0x28c628582fb0a0d 0x13bc50b833f13c5) (w 0x28d617184129467 0x8da45ec8bd01f9 0x80c2d34a3783de 0xf2c4b245cd8b9a))))) (q (q (q (q (w 0x1cd42fe4a39857e 0x28f616583fa9477 0x15ea51fc2ff09c5 0x290e1b78a418aaa) (w 0x91a4ffc07b13fd 0xa8409c4a45840a 0x125424882c0948f 0x151c1a589e89493)) (q (w 0x27451a49e98a82 0x293604e84129497 0x189242ec85d099d 0x133a527c6d50d4a) (w 0x1b7e24282950dbe 0x93412582190415 0x294e04d815914a3 0x100252ac3ab08d1))) (q (q (w 0x150252bc3b70112 0x10e41604a598abe 0x148c5074a5b8886 0x29760508a34941f) (w 0x297e23f84190995 0x113e227844b0581 0x20b61f483451059 0x26521e5c3cb08d1)) (q (w 0x82414649958642 0x43404188608413 0xf431486a694c3 0x298e1658a570daa) (w 0x29963a082750b29 0x402533c50d0a09 0xec44d44a698206 0x29ae081805a9353)))) (q (q (q (w 0x29b626688bf08bd 0x1d1451ec3b31479 0x179e2f385a68e8b 0x29be102818f0519) (w 0x3f2387c70f099d 0xd042344a718102 0xddc4fe4a738696 0x172410185a894eb)) (q (w 0x29e6014805894ef 0x164253dc3c90b49 0xb744374591852a 0x27a415f83ca94fb) (w 0xc8c1b24a7f93de 0x2a0e16e85049503 0x64a542c3e110e1 0x195c3394a87835e))) (q (q (w 0x2a2618483688ce7 0xc6631286a50631 0x16542cd82110b85 0x1a9621189f08b87) (w 0x27c61c18113099d 0x30a53fc32314fd 0xfea545c00b000e 0xb4c50642cf859e)) (q (w 0xfa45424a0d857a 0x296618f8a58950b 0x17f245bc8b70bf9 0x213c2664a8d8b62) (w 0x197435182cc909f 0x263e4c78532951f 0x13f2548c2bd0949 0x20c2549c5170282)))))) (q (q (q (q (q (w 0x1c742df48318646 0x14342844a958d2e 0x224c368845e952f 0x85c1ec8a949533) (w 0x2a762e385a49537 0x2a6c2fc4a9f8786 0xc7c4204a9b8bfe 0x24b61c5892c9083)) (q (w 0x114615d82bf08a1 0x266210dc21b040d 0xe641b34aa1811e 0x7ee33b81fa9547) (w 0x134233bc6970e39 0xb841b44aa58842 0x2aa60c3853a954f 0x1422555c1591391))) (q (q (w 0xf32556c15905c2 0x10bc2ae4aaf87c2 0x141418088749563 0x1c5e36187169567) (w 0x284255ac3b307f9 0xecc1fd4a11909a 0x2ae62878580956f 0x2aee22c88f50801)) (q (w 0x209255ec8c10505 0x1c1437342d385a6 0xe0c36f47058622 0x211e2878846957f) (w 0x2b06180816f0a55 0x2b0e2de85bb13f5 0x13c2562c4ef10e9 0x2b1e0c881c902ae)))) (q (q (q (w 0x104a553c323154d 0x11042094ac985be 0x2b3627785469597 0x2b3e1b4838d0651) (w 0x21ba568c2950bfd 0x25fc16f841307c2 0x146428d89fa95a7 0x2b5e04e8ad295ab)) (q (w 0x17f2498c9310f69 0x22fc22d4215842a 0xb0256cc4cf08b7 0x264256dc49b0932) (w 0xf842d24add88e6 0xdc3d643eb87d6 0x2b860f081c695bf 0x23da571c4ef07d5))) (q (q (w 0x264a47bcab70766 0x340e54ae5804a 0x258e1f4896295cf 0x24a60e489290395) (w 0x72245bc5b1116d 0x52c2834ae983c2 0x2bb61f083c895d7 0xca2577c6bb1239)) (q (w 0x116c2664af1867a 0x118447a83fa88b7 0x150c1a0832491eb 0x26fa57ac54715e7) (w 0x13bc4f646778cee 0xc0416049ed942e 0x2b8e2778ae3138e 0x2bde10185c90b4d))))) (q (q (q (q (w 0x260257cc5d50bf1 0x52c0e2485990b2 0x2bf616a82c095f7 0x2ee05d8171003d) (w 0x142a57fc2df06c5 0x1ca427e4b018276 0x2c16201886e9607 0x104a583c5af0bdd)) (q (w 0x2abc2094b098012 0x169410e82069617 0x2bc41b34b0d8b5a 0x9840614af186d2) (w 0x21e41b3407580ea 0x2c3e2a985fa90f3 0x16b2588c3c70b59 0x2c4e1e385a5043a))) (q (q (w 0x16b258ac19d1245 0x2c4e1e38b13040e 0x104a58bc1531251 0x2c6616f897f07c2) (w 0x2a1e2a38a870a81 0xb0258dc2dd0a15 0x1a242cc4b1d85b2 0xc242a485448d13)) (q (w 0xea61a283a8963f 0x702590c7130b31 0x7dc11a4b238ce2 0x256c43c8988964b) (w 0xf84582487985ba 0xc0417d841292b7 0x2c9e005850a960b 0x17ea594c09b0495)))) (q (q (q (w 0xb5c1c847258e4a 0x7c4148827e8723 0x1acc1c24b2b854e 0xe5c1b243858cba) (w 0x72c145824c8d67 0x2cbe2738596965b 0xd062a183410a8d 0x1d3601c80410e99)) (q (w 0x1d343ca80350ea9 0x1d5647387aa8e9b 0xff2473c0410f35 0x43c3a94b31811a) (w 0x1332599c7d50f26 0x119c1924b35890a 0x2cde14583410a8e 0x1e4a49fc93f0c15))) (q (q (w 0x117a59cc7cf0082 0x26ee30484731376 0x19ae0c486270cd5 0x2642144c289038d) (w 0xc444dd4b3b8842 0x2cfe0a981ca967b 0x177a5a0c65f09d9 0x62c09c47258e4a)) (q (w 0x98413286611687 0x1bb446d87bf1212 0x2d160e589088cc3 0x2d1e0a980950499) (w 0x1c962a5850f0e49 0x22962d383e51149 0x2d0c09c89390cc1 0x1bb413082650f7e))))))) (q (q (q (q (q (q (w 0x722330c8db1212 0x72a49cc16b02ce 0x1efc3aa8b499686 0x1d525a5c7ab054e) (w 0x2fa5a6c16b0392 0x22b40908013082e 0x23c0e687db03da 0x2d4644e8660969f)) (q (w 0x2d4e18883791375 0x23dc4c885ab0fb9 0x1f3c39e87d10842 0x1f5400782c316a6) (w 0x2d440818123016a 0x3243e9877f08fa 0x14b42788609019e 0x7843a9808f0446))) (q (q (w 0x4dc11087df169e 0x9ac0e4824f0fae 0x19845a68b4b0432 0x1d543d582a70f7e) (w 0x2d2e30b87d48b57 0x7225a6c0910499 0x11f44eb4b4f83b6 0x1f743e9877f0b32)) (q (w 0x182437d80cf0192 0x1b242a589ac93af 0x2d3c238845d0fb6 0xaa41e387a70fa6) (w 0xeac4eb87bf14a2 0x105c21087d1140a 0x259a4d6c0910c12 0x1f6c08087250236)))) (q (q (q (w 0x1c9615487a7169e 0x1efc37d8b2f0fb9 0x178439187110e4a 0x1d4a388c091135a) (w 0x46c090877f157e 0x1f6c080854b0206 0x1efc15487a7169e 0x1c442d887dd0df6)) (q (w 0x402388c0910c12 0x1f44392ca050172 0x1f743e983ab0766 0x24437d80cf13ae) (w 0x48c3ea49ad8cc2 0x2d340f787110202 0x99404881390fbe 0x93c2d5826104d2))) (q (q (w 0x22922d5c7d70cc2 0x1f742e985f1047e 0x86445247118b62 0x16c43ee871104e2) (w 0x59c29684f10be2 0x1f3a388c5d30b56 0x1f543e98af116a6 0x48c067877f0ea6)) (q (w 0x2274081811b0242 0x343df89d78a5a 0x198455fc7ab054e 0x213c2f04b2f8b56) (w 0x281423e87d10842 0x48c05c877f0faa 0x93c30481030236 0xa5c433484f8cc2))))) (q (q (q (q (w 0x133c2fe851706fe 0x210c36c87330bbe 0x1b34364842f0856 0xeac23e845d1322) (w 0x213c3bf87530faa 0x40c08d81210246 0x24412786090202 0x98409c81990cc2)) (q (w 0x1c442d58b2f02ce 0x54c3d347118fae 0x33c3df82a9109f 0x198459787110fa6) (w 0x44c5a947118b56 0x1f7c1348abe965f 0x16ae33085ab0e22 0x59c10c823f04e1))) (q (q (w 0x5640ab87548e23 0x1efa5a6c5ab157f 0x2d464948b4f905e 0x1f3c5aac2e1001d) (w 0x1f4c0678b5096af 0x1d4c5ab852d16a6 0x46c3bf81030242 0x2bc05a81230faa)) (q (w 0x22745a685ab0cc2 0x7bc4d640af8cc2 0x1bec3ee85b1049a 0x1f7c3d382a90f7e) (w 0x1f5205ac75504d2 0x1cbc19b86170996 0x17542de85bb0fb6 0x13f42fe85ff0a1e)))) (q (q (q (w 0x1b2437986d90e66 0xc24272845f0d9e 0x1f7c30489110a86 0x1f5c0db828f0332) (w 0x3243e9877f08fa 0x8fc1468abf019e 0x9a433080b50276 0x9941308139031e)) (q (w 0x1d543d382a90f7e 0x142a05ac0af0fb2 0xb2c3e845ab89de 0x13bc28345d58fae) (w 0xa9c13087aa9223 0x5ac4d6c7bf0272 0x72c0e48191031a 0x2d460a980b4969b))) (q (q (w 0xa9c10f828d0f7d 0x70c5a887ab04e2 0x2d463888167016a 0x26b60c8818d1359) (w 0x1f541fc838315b1 0x25ac08181230fa2 0x1bcc11c8501113a 0x117c36986cf0cfe)) (q (w 0x1dfc0f785a308fa 0x139427983090fa6 0x151406780c9051a 0x1efc3ed87530a86) (w 0x6b40ed81d9036a 0x9ac3d58139054e 0x93c3048b5104d2 0x198455f87d70276)))))) (q (q (q (q (q (w 0x2d340b389ad038e 0x23c05a80af0fb2 0x87c14640af8cc2 0x18343888271016b) (w 0x1f843d582a70f7e 0x2d340b389ad015e 0x71211ccb4d02a6 0x1f424d6c16b02ce)) (q (w 0x166c1d583b31456 0x11cc22f86cd04ea 0x1f5427284f30612 0x1f7430885430a8a) (w 0x7bc10287d30efe 0xa8414680cf0192 0x1efc09c818f0aca 0x1d54154826104ca))) (q (q (w 0x198430482390f4e 0x181a11cc0af0fc2 0xca415f833f0b9e 0x1f3c1a4836495b3) (w 0x44c0dd8b53005a 0x2b644cc875303d2 0x33c06487d30efe 0x1f5430782a10fb2)) (q (w 0x1984048828b0c22 0x984132813904d2 0x8e410280af0fc2 0x994130823f1692) (w 0x11cc08184d2805b 0x1dfc080884b0ea6 0x1f5c00689990fa6 0x93455f80cf0192)))) (q (q (q (w 0x183c3ea87db005a 0x1984048824f0c22 0x2bc3f082690fbe 0x7a6161850a805b) (w 0x44c2bf84730e1d 0x1d4c41487d50706 0x1f4c3bf89990c22 0x1f6c06780c9038e)) (q (w 0x15242b481af036a 0x2bc3f08609005a 0x99409c86610122 0x20fc27e402d84c2) (w 0x1a5c0ea8130835f 0x14ec1c183330b02 0x48413e87530a6a 0x16d41d581010b36))) (q (q (w 0x177c41c842f0856 0x1c4c38387230bc6 0x13f4377883f0dfa 0x1f420eac50f09ce) (w 0x134416184210826 0x20fc45d838309fe 0x2e4391872b0ea6 0x4042ef81030242)) (q (w 0x7543ee85a70b5e 0x5543eb84f10a1e 0x93c304824d0276 0x198404882390fb2) (w 0x4e40cc82690fbe 0xaa43d3826104ca 0x183c3ed86110faa 0x24a20eac0af0fc2))))) (q (q (q (q (w 0x1e9c11c81d5047e 0xb601687bf0552 0x1b3a0eac3b31675 0x5ac5a1427d90da) (w 0x9c2269c1cb0392 0x15a626981670c1a 0x7b22dac00d13ad 0x16d40e489990c1e)) (q (w 0x15a409a8137011e 0x1d5411c87d90cc2 0xb43d582a70f7e 0x2fa016c0af0fc2) (w 0x63449440198032 0x15942a140af8396 0x2d610c80b48473 0x15a623884730f1d))) (q (q (w 0x1c922dac1230201 0x54c0e446618122 0x1e3421887628ddf 0x200c218876e8e1f) (w 0x54c10c824c8e27 0x1c960168b4f04ee 0x7245a7472b813e 0x1cac3c7c16b02ce)) (q (w 0x54c05781388e57 0x1e3c3958263169e 0x1e3e15387aa8e57 0x1bac27548398f7e) (w 0xc441ae484b8c56 0x20e6395883893af 0x2c2a56cc0ff1189 0x2cf2585c96b001a)))) (q (q (q (w 0x1f3c3ec8b3b86ee 0x1f543ed87d30efe 0x2d40c886150c26 0x324067810315ae) (w 0xb413988c51072 0x9cc49c826e84e7 0x54c596426f805a 0x9be41c8ad904de)) (q (w 0xc441bd854b0d51 0x18243e987e10fb6 0x1aa60a9824c84e7 0x104c00783030175) (w 0x1f5456e877e8177 0x105c21f83038fa6 0x4041d584130206 0x33c064896b001a))) (q (q (w 0x20e40b380b504ee 0x9bc3aa809f005a 0x241413987d8887f 0x1f3c59b86110c2e) (w 0x93406787530fae 0xb8c27982c305be 0x9ce3aa809f0df6 0x2ec13984df081d)) (q (w 0x27c41c8101024a 0x2ee21f826f0eaa 0x178c22f85151351 0x1b743ef86c91086) (w 0x2b7426685ed0db2 0x1f3c3ee87d708e6 0x105c3e987d50efe 0x18242078a2b12fe))))))))) (q (q (q (q (q (q (q (q (w 0x1f62139c755049e 0x9d42cd84e70a8e 0x1f5c239845d0d9a 0x1f4c3ea877f0fba) (w 0x261c52e84f30c12 0xaf415f83e11632 0x32413983ab079a 0x1bec0808103019e)) (q (w 0x10fc12681ef1072 0x2ec1378755013e 0xa2c4b5824c8177 0x137c1814273813e) (w 0x104c0808103082e 0x324145824d001a 0x2ec13983ab019e 0x9bc41c8755013e))) (q (q (w 0x1e1424288048177 0x18244e0426f8ad2 0xc0e16587ac84e7 0x1ed221fc6bf1569) (w 0x5240e4451589ce 0x15a60ab81ca8a8f 0x2bd22f6c89f0dd9 0x10a434246bf8322)) (q (w 0x1f7236ec5ed0d0b 0x2ad41d587858b5a 0x1f5241cc60904e6 0x139441c84230dba) (w 0x1b3437f88d50a76 0x17b4304845f0d9e 0x1d540e5828b02f2 0x18443ea46dd8622)))) (q (q (q (w 0x11cc49cc7e11073 0x2bc43e786dd08fa 0x14b4080800b0012 0x33c3e985ed010a) (w 0x17b63d588c50fa2 0x1c0436ec0090201 0x1d543bf85ed0fb2 0x2438045ed8192)) (q (w 0x24662d789189353 0x1c2a4e0c5a90fb9 0x152c3cf426f84de 0x17b62f686ec8e17) (w 0xb0256cc1570391 0x72257ac39b073e 0x76c09c4b378012 0xcd43904b3d83be))) (q (q (w 0x15ec0d1815f0426 0x1c862be85fb0bf2 0x15f25a1c377099d 0x79409c4b498a1e) (w 0x23741ae4b4d83c6 0x9d42cd48dd87f6 0x2d4e188879896a3 0x22025abc3a10581)) (q (w 0x60c29a48818a96 0x2d6e238879896b3 0x2d7618082f91091 0x92a5afc5250a0d) (w 0x21b43a14b618bd6 0xecc55d486d89ce 0xaa61548a989577 0x1d9e3dd84290ecd))))) (q (q (q (q (w 0x1dc217fc2ff0a55 0x203254cc4210852 0x1dde54c87770846 0x1db63fa84310ed9) (w 0x82e10e85a10415 0x8763bb876d0ff1 0x9223b6c3111039 0x2742105c40f0416)) (q (w 0x82c0aa85ef05f6 0x184c04f84130496 0x108c3ef87d10176 0x105c3b487d50862) (w 0x1fd60a9824a8417 0x10a43e8809f0e56 0x82c30a87690fbe 0x1e3c15582790f26))) (q (q (w 0x1fd2105c279169e 0x2d3c01687ab0122 0x82e13c82a70416 0x1e4a153c4210f2d) (w 0x166a105c2ab0416 0xaae1d98ab50e2e 0x1cae0b781690391 0x1fe615d83291065)) (q (w 0x11824e8c10514e1 0x182418884e704fa 0x1ee41bb87ac84fb 0x2d8e0bc854494e3) (w 0x1d425b2c071018d 0x9ac5b2475195be 0x10f44b14adf889e 0x10162028aec887b)))) (q (q (q (w 0x2cc24b1c4b908bd 0x12d455a4aed897a 0x2cc605086a8956b 0x1b9a4c2c4b71309) (w 0x12e450046e7896e 0x297e2578a5e9403 0x295a51ec4b71479 0x108c5304a57897a)) (q (w 0x1d1625b874494c3 0x237247ac4b511e9 0x12fc37048dd8976 0x12fe25f8a628dc3) (w 0x2ada352c4af0d49 0x110c5064a63896a 0x28362588b428887 0x252239dc4b10e75))) (q (q (w 0x12d447b4949896e 0x1c1625d870491ef 0x11255bc4b51575 0xca255dc6210c72) (w 0x17442d34b4388ca 0x54c52845d187ca 0x2da619186b296cf 0x2b725b5c00b0a11)) (q (w 0x139c27e4b6d8766 0x1fc41bc876096df 0x1d2c1bc878096e3 0x1e46188879096e7) (w 0x1e3c13c86ef169d 0x1f842a58534969f 0x2dde06587d296eb 0x14aa5bcc1110efd)))))) (q (q (q (q (q (w 0x24025bdc5071462 0xffa5bec50d0586 0x1824165850f15de 0x195c340825c95df) (w 0x1a062d184f284bb 0x1ad25bfc1930a85 0x54c5944b818592 0x29b62398a6c9707)) (q (w 0x20bc46d8b830f1d 0x9e404d8724970b 0x1c9613188db0f1e 0x7740ec8139170a) (w 0x20bc5a7878f0ea6 0xc8c4944b878706 0x9da5c4c0d502a6 0x47c5c44b8b8c2a))) (q (q (w 0x1f541b2809b0202 0x9e43a9837b0f9e 0x2e1c1b5882f0f1e 0x2e3609289f69713) (w 0x2e1c3c78b890faa 0xc8c4194b8791b6 0x150c1a085709713 0x7341058844971f)) (q (w 0x2ba105cb87169e 0x20bc3c7827902a6 0x5ac3c782630272 0x1f82422c7df169e) (w 0x21145c24b878c1a 0x2e461888460908b 0x143c12681550fad 0x5ac13b820b0432)))) (q (q (q (w 0x1e3c5c2824f005a 0x21142e9882f169e 0x82e46d878f0136 0x4e43c787251651) (w 0x82c3ed81df03b6 0x14ea105cb4f105e 0x182453647258622 0x29b605d8248908b)) (q (w 0x1f825a7c60f0fc1 0x54c1054b8588e2 0x82e46d882f0f1e 0x219a3c7c18b115d) (w 0x1d34386425b84b6 0x26604c82488e1b 0x25ea417c2051149 0x7fc09c48678936))) (q (q (w 0x236e2d887ba915f 0x177a3b3c7670f5d 0x19cc0eb47af8a1e 0x2e4e1e389b28ce7) (w 0x9224f8c60913e1 0x29161028a450012 0x240a688af0491 0x182630489a0972b)) (q (w 0x103c20a82f912d9 0x26861bd895892db 0x16625cbc4291569 0xa7452345998e2e) (w 0x2e3c0da85428e2f 0x2e660b78b7a948f 0x91a5cdc1470391 0x1cd45464b9d82aa))))) (q (q (q (q (w 0x117448c85fc8e6b 0x215436887331233 0x143c27e4a8d9126 0x22de45b84cc973f) (w 0x28a25d0c2cb0f29 0x2144934a298596 0x8da493c2570852 0x26b409c4ba383ee)) (q (w 0x99c09c4ba5816a 0x1a241424ba784c6 0x1a2610584690756 0x2ea63f383110ff5) (w 0x2c925d5c07b081d 0x2c8c3054b258416 0xbec18088249647 0xbdc17e882485f7))) (q (q (w 0x2eb6105874285ef 0x2c525d7c08d0475 0x1a1a58ac1c10046 0x64449d46878416) (w 0x8e60c782389763 0x179641785e51335 0x2ece1e3896b0e01 0x291a5dac3210a89)) (q (w 0x8f25dbc5430b06 0xd3c2b84bb983ea 0xac61588792869f 0x79a414c8290fb5) (w 0x152c5ac4bbb82d6 0x16c0b681e6977b 0x8142d4416d80be 0x255e09b8956977f)))) (q (q (q (w 0x17a55ecabd08bd 0x1a5a5e0c1b9036a 0x15642ff4bc388fe 0x29061be8a408ab3) (w 0x1a7a5e2c89909fd 0x267a5e3c48308fe 0x120c5e1499f885e 0x2f2637484ea9787)) (q (w 0x2e624e4c1571391 0x22d647788b502aa 0x2dea5ccc13b0e01 0x132a5e5c5070e56) (w 0x9443154af995f2 0x5543804bcd84aa 0x2f4619a857a979f 0x14d25e9c47310b9))) (q (q (w 0x11c42674bd58dfe 0x27bc4de854097af 0x10bc54749bd8646 0x162c1b34bd98856) (w 0xe56191839497b7 0x2eb25afc14b16bd 0x15125eec54b17aa 0x2ed25efc55f063e)) (q (w 0x345784bb58abe 0xf225f1c1cb17c3 0x21725f2c5ad07ca 0x14c422f4be786f2) (w 0x23cc48c45318bfe 0xe243a3491991ca 0x2f5e1c18bd697d3 0xf7c03182ef09b5))))))) (q (q (q (q (q (q (w 0x133c2fe83390042 0x38c07080fd099a 0x190431888bb0e66 0x1214140868b10c6) (w 0x86259820b052a 0x12cc10584711179 0x386239845c80c7 0x402037c3dd00dd)) (q (w 0xea41b24339823e 0x82c5e943a99066 0x95409e823487bb 0x190610589a287bf) (w 0x13f2345c0870c35 0x60c49f486389da 0x197c274493f8416 0x153c5ac4bd38c46))) (q (q (w 0x2fb601d862697d7 0x11c448c4bef8262 0x10d2469c20b11a6 0x151221ac65d0d8e) (w 0x2d5a32ec1ab036a 0xdcc1ae46c7873a 0x1a9c34f831b058e 0xc6e273859a858f)) (q (w 0x139c4c686fd0a75 0x2fc6105885496af 0x2d9249ec3111279 0x238c3e94b6584c2) (w 0x11c44014bf38fc2 0xdc3e74bf59046 0x2fe601a879297ef 0x133c21083790fdd)))) (q (q (q (w 0x76448f4bfb899a 0x2ff61d58aec923f 0x6fc5ffc1c90f4d 0x26420dfc1cd0276) (w 0x159c2a24c01882e 0x300e0ec81c68acf 0x30a602c2cb1249 0xdcc430401b8036)) (q (w 0x159a430c2c5083e 0x2b843ed4c07831e 0x302e59c87a69813 0x2fec26684210ebd) (w 0x1e345b98aa497f7 0x208c5b88aa4981b 0x2a965fd8c0d090a 0x1da25fdc5250a11))) (q (q (w 0xde43f24c0d8846 0x303e26684d108e2 0x1da251dc4711475 0x21ec3a9494f929e) (w 0x2e6e0ee8b9a90f7 0x1172608c0350ea5 0x1b621fac6d107ea 0xfd44be41af835e)) (q (w 0x1e821fac9211126 0x216c3e94c138082 0x11c43ab485b8f26 0x2d6c3d24c158ec2) (w 0x305e0f7868696b7 0x21ea60cc60f0fb5 0x2343d84c1b8242 0xcdc2ad4c1d8fe6))))) (q (q (q (q (w 0x16a2adc5f90bfa 0xcbc22f4c1f8056 0x11bc4c6885d11e6 0x2540ac8b549843) (w 0x7402d4b558026 0x218e32f88629847 0x262537c2a114dd 0x6ea612c2610402)) (q (w 0x6ee014818f0ac2 0x14022b0c1f70d0d 0x5642784c2789ca 0x1fac2a587ec9853) (w 0x30ae03980c08fdb 0x30b60fb83b30b35 0x30be40e84710ffd 0x299e1618a67106d))) (q (q (w 0x136a325c64b04bd 0x60c4d14c31875e 0x268e0f782050f7e 0x2e061fe8b8107fd) (w 0x1dfa619c1090efd 0x11cc4c24c3588e6 0x30e618b8460986f 0x2dba61dc1ab0271)) (q (w 0x2405f4c3d8286 0x1d8401b87a4987f 0x310636889628ec3 0x25f2621c10d0ed1) (w 0x10c43f74c458106 0x10c43a4476b8ed6 0x133c3b583790ebe 0x10c44114749899a)))) (q (q (q (w 0x11c45b8476b8ef2 0x1daa623c4d1099a 0x311e623874908e2 0x1f3a3f6c7ed0fe1) (w 0xf6c33b4c498082 0x25a64b4824a9897 0x217a626c3eb13b1 0x1c4c6074c4f86ee)) (q (w 0x1d246238c15100a 0x303e17f83668e27 0x114a60acab30825 0xb7460a4c47857e) (w 0x31460048b7a982b 0x104a629c00d14a1 0x215448e4c5585ba 0x312a62bc50f123b))) (q (q (w 0x21a4391837d0702 0x143c42a885f1242 0xe0c0e985809897 0xc8c54341d38a1e) (w 0x316e2a5873e98b3 0x2dc65b8848516e5 0x2ca25b9c9451001 0xd1c5e04c5d82b2)) (q (w 0x1fba2b6c56f0ada 0x2d0a2b7c75f0072 0x6e41a7475f867e 0xd3e04f8a6c8373) (w 0xa02414c1bd1051 0x82c14142818416 0xa1610582848507 0xaca13fc20b04fd)))))) (q (q (q (q (q (w 0x82c39c42b38416 0x12de25b89d68e73 0x30e2070c4ad01c1 0xabc4e849d78972) (w 0x267e258899e93a3 0x6ea536c4ad17ad 0x82c55e41bb83c6 0x12f625e88d683c7)) (q (w 0x82259c4b31179 0x82c39b40218212 0x10fe256843e8e6f 0x2a922c8c20b0b21) (w 0x12d45c044af895e 0x234e25688d2917b 0x2eba46bc4ef0b49 0x82c5d14aa5855e))) (q (q (w 0xf7e15683de957b 0x6ea4efc2af13bd 0x12d415541bb853e 0x12b62568a3a8557) (w 0x268a163c4b1058d 0x12ec51444b18972 0x27c0678b0a896b 0x12ee31982808973)) (q (w 0x1e724d1c54b1011 0xb0c4974a299742 0x22a4453884a9477 0x7ea425c54b177a) (w 0x1c3c3c340018002 0x25944bd89b283f7 0x5a4628470f878e 0x1e1e5418b1b182a)))) (q (q (q (w 0x12a2454ca2f0581 0x310c3c94965821e 0x2c2e08a8752945f 0xd8a5a1cb6d0efd) (w 0x99400d4b818726 0x2c2e58587688037 0x10845d0c40f0fa1 0x30cc3c94ba3882e)) (q (w 0x2f061e185a8975f 0x1f3a5ebcc350fa5 0x2e463ec87d31722 0x305649d865d03d9) (w 0x280a18cc0250631 0x105c5d54a0380d2 0xc6e1d9831a9757 0x1f5c3ee886d0fb1))) (q (q (w 0x30d621887689867 0x1f3a4dac3091369 0x12143bf4c398baa 0x21941414c518fc2) (w 0x1e7c4c2879490cb 0x3186273872498bf 0x1d3c2514c638f9e 0x319e39785dc98cb)) (q (w 0x44e3bf81130ea5 0x132c4c5832f0e5d 0x1b6447985bd0b76 0x21544c6886b123a) (w 0xedc6184c6988e2 0x2a1c17084f29863 0x2912635c323125e 0x18444f7482f905e))))) (q (q (q (q (w 0x31be0508ad298db 0x31c658c83cd12fd 0x2fa5e0c5cb1781 0xf042044c7387ce) (w 0x31de18e897a98eb 0xb0258ccb371631 0xc9a169c97b05a6 0x209263cc2bf078a)) (q (w 0xb7c5264825963a 0x31ee04785b4949b 0x2fc062822100f1 0x31fe4a787aa98fb) (w 0x20743f889851009 0x225644a89849903 0x320422e8b730ffd 0x2dce0f588e511e6))) (q (q (w 0x1f3c3f0854b0f21 0x1f6c3bf87d30fb2 0x7ac22e479183d6 0x191e4f586471907) (w 0x1dfc3b481050f25 0x7ac14a81e2820b 0x305c54641e38622 0x1d4a4f5c1eb0416)) (q (w 0x305e3c98a8d806e 0x321615d82bd0945 0x23fa45cc11b1171 0x2f9c3a94c878756) (w 0x2f9e0f587cf0faa 0x319260bcc170f9d 0x319651984ef0696 0x1f3c44ac8950fb1)))) (q (q (q (w 0x7ac105846b1913 0x11ac64389b29917 0x321e3e981eb0416 0x1f3c0f5820b1129) (w 0x323614a89ea912b 0x8ea647c6db1419 0x1d4a648c2550282 0x230c4694c9394da)) (q (w 0x1c2e38587a09187 0x322a469c4d5190d 0x31963e988d318ca 0x1f4a405c9a31015) (w 0x22e42294895912a 0x8a428049a387d2 0x132c04c83550f56 0x22ec39481ef12c6))) (q (q (w 0x1d04320824f11e6 0x1f5c634898d1126 0x27ac14987d50f26 0x13940bc81eb0416) (w 0x268c3ef85410a8a 0xd2c20b846b0f9e 0x1f4c1f48453067e 0x3214253846b112a)) (q (w 0x234c64383e90946 0x1cec3ed489598ca 0x82c23586131347 0x22543e787d5082e) (w 0x200244acc8711a6 0x1e82469c7e506ee 0x248439d8775021a 0xc444c0477583d6)))))))) (q (q (q (q (q (q (q (w 0x225644a87e093d7 0x1eaa632c2db1069 0x31a60f58c7f135e 0x2252642c9490fb1) (w 0x2ebc3ea48958c1e 0x7ac33e80fc9917 0xd2c50c84a48cfb 0x2a42519ca3309de)) (q (w 0xddc3d04a918576 0x12ec3714c958f2a 0x2c2c3ea44bb83de 0xb645848a309617) (w 0x268c3e74c9789de 0x82c23587d51347 0x321c26a8895082e 0x321e0f58c88912b))) (q (q (w 0x2974644c46b0bda 0x135426c88950f7e 0x20bc6444a5d894e 0x22543df8a5d09e2) (w 0x129a52ec4a709b2 0x16bc42c4c8989b2 0x263462d89490dfa 0x22543df48598622)) (q (w 0x27861f189e09933 0x1d3264dc9770df5 0xd1430b8c0702da 0x23a464487a7069a) (w 0x12ac1a5833f1932 0x231452e84a713c2 0x2162255c7d31912 0x1854255485983d6)))) (q (q (q (w 0x1bb45f344a7894e 0x185c64c80c908d6 0x81459844ab894e 0x12ae64c84ab13c3) (w 0x12ac52ec1e115b1 0x12ac52e8b328957 0x129c30b8c990192 0x56405086fa8957)) (q (w 0x2ce406484a694bb 0x2f9e44a87bf0f4e 0x1bb464244ab8956 0x32441787cf180f) (w 0x129c44a846b0f7e 0x13c43a789d90756 0x10142f344ab8956 0x1f4c30984aa880b))) (q (q (w 0x126c43388a88957 0x7ac47f45e78932 0x23fe1d5846b0e9f 0x136426a85ed1152) (w 0x135624d849913c2 0x179c52e875511fd 0x21643ed44d589aa 0x179e3f087d909b3)) (q (w 0x12ac3df84d50c31 0x4e226ac895094e 0x62c2f58525044a 0xa34171888d01d6) (w 0x26cc078859d0b46 0xb8c44640eb8f7e 0x3ae07585e90a4b 0x2fea42cc29f0271))))) (q (q (q (q (w 0x55c285414b8296 0x225407588ff85c6 0x1d32075c4a709aa 0x1e9c4f0c0e700b6) (w 0xb8c20a809d0006 0x26cc52d882d069a 0x2fee25384d501d6 0x292c51a800313c1)) (q (w 0x202c40749e18f4e 0x202c51784cc9017 0x1b643ec83110a66 0x117436786c90dfe) (w 0x111c3e781eb0192 0xd141a689e1082e 0x2fec1d583e30946 0x185407584e50f7e))) (q (q (w 0x225425584a709aa 0x10462f434588d6 0xb8c584850a869b 0x133445f834c88bb) (w 0x1f3c06488e7145e 0x11ac3d381eb082e 0x23421a6c4470c2a 0x1172202c205080a)) (q (w 0x3ac1a287bf069a 0x1f4c253889509aa 0x32437685e681d7 0x1efc235882f0f9e) (w 0x129c25580eb09e2 0x18541a2c7d3112a 0x117637684d8869b 0x203a26ac7751011)))) (q (q (q (w 0x135422e88210e76 0x11763768417088e 0x11744d983ab180d 0x1efc1a687cf0192) (w 0x129c2558345112a 0x28464d434d88d6 0x1efc1a6840508bb 0x3ac2788895068a)) (q (w 0x168c35f40eb8fa6 0x3c40c8828d1366 0x3ac253849b12f6 0xd2c19f88e881e3) (w 0xf8c1f489b2868b 0x3c41a284a30697 0x3ae5f38c9901d6 0x3c61f183ed177d))) (q (q (w 0x12921a6c61101d5 0x2d7464b43e38696 0xfb618784da87d3 0x16b433f807b146d) (w 0x25241d5860b12da 0x1da2202c1eb08d6 0x321c3e9449b940a 0x2cec3ed44a388d6)) (q (w 0x40c3ea860f0f9e 0x1dfc3ec87d30bda 0x3264075834d0946 0x3ac3088a328947) (w 0x104c00388cc894f 0x132c0e68417013a 0x19c445d81c11672 0x254c27e86f70dea)))))) (q (q (q (q (q (w 0x1f6c0a1850f06ee 0x1f5c3ef87ab0faa 0x1e9c0bc84e50f9e 0xcfc1a285450a82) (w 0x183c302834b094a 0x129c64c80eb08d6 0xd2e0f5834d0946 0xd2c3aa834507c5)) (q (w 0xd1664c84a3069a 0xeac49084171151 0x7ac3e787d91292 0x253a1a5c7d307d2) (w 0x13c43ec840518ca 0xc9447443e38f9e 0x6ba202c4a10c0a 0x278c506850f09ca))) (q (q (w 0x50c30786050fb6 0x1f5c1f184050f4e 0x127c250846b0696 0x1f7c3e787d31932) (w 0x281c24e87d50f56 0x28ba0d7c0eb068a 0x281c0d780c918ca 0x127464c84a10faa)) (q (w 0x1bb20d7c0eb068a 0x32641a281af0192 0xd165a9879e835f 0x6be075860d035d) (w 0x180c4cd8a5d09e1 0xd2e0d780eb1932 0x4e21f1c45308b9 0xf8c612809904ca)))) (q (q (q (w 0x3c4102834d1522 0x32641a580eb14de 0x1643a64099835e 0x1e9c37d8bbb000a) (w 0x39c07780a1148a 0x183c04c84050192 0x6bc1a58c9914de 0x266075860d01d6)) (q (w 0xfea075c1eb01f9 0x7ac26840f183d6 0x6be0f584cc81fb 0x11621a5c1eb08bd) (w 0x7ac267434d83d6 0xfee0f584ca87c7 0x10021ffc1eb07fd 0x7ac1fe440183d6))) (q (q (w 0x10160f5846087fb 0x24821aec1eb06b9 0x7ac254445383d6 0x11760f5891488b3) (w 0x214222fc1eb1305 0x7ac4d7446183d6 0x127e0f589b0893b 0x1b92250c1eb10a9)) (q (w 0x7ac43544a383d6 0x129e0f5860a894b 0x2632254c1eb0e81 0x7ac44944ab83d6) (w 0x13360f587428997 0xb42267c1eb0da9 0x7ac51242d183d6 0x13560f5864089a3))))) (q (q (q (q (w 0x25f226cc1eb144d 0x7ac2c845a383d6 0x16b60f58a228b23 0x293a2f3c1eb0dbd) (w 0x7ac5f8460383d6 0xb3e0f582ce8c0b 0xaa2305c1eb10bd 0x7ac44042a983d6)) (q (w 0x1b560f5886c8c83 0x217236fc1eb14c9 0x7ac43446e583d6 0x1bde0f589d08deb) (w 0x1cd239fc1eb0e7d 0x7ac343473583d6 0x1d060f58bac8d0f 0x14c23a1c1eb17b9))) (q (q (w 0x7ac49f453183d6 0x1cc60f587308eeb 0x2be2407c1eb1231 0x7ac1ee485183d6) (w 0x21560f58b5687bb 0xfd242ec1eb1645 0x7ac61043f583d6 0x1cde0f5873690bf)) (q (w 0x31123a4c1eb0e91 0x7ac2b0486983d6 0x21ae0f58c4a8ac3 0x316a436c1eb18ad) (w 0x7ac59a488183d6 0x1c4e0f587129127 0x269244ac1eb1239 0x7ac45b48a983d6)))) (q (q (q (w 0x22fe0f58c32916f 0x313a466c1eb1721 0x7ac44148e783d6 0x225e0f588969107) (w 0x116a48ac1eb12c9 0x1b4426541eb83d6 0xdc401986b488b7 0x1b0c1ff40338dce)) (q (w 0x247608f877e9233 0x1002490c0410f4d 0xb2c20046498c92 0x253e4608c82927f) (w 0x23224b2c0350f4d 0x984269496d863a 0x260e0508ac892fb 0x26361b6846f07c5))) (q (q (w 0x5da4d2c6d901f9 0x53e0a7852104ca 0x108426588bb07f5 0x148647284aa82ef) (w 0x15c40dc81b701e9 0x6e60c184d4836f 0x232a231c46313d1 0xf8a17cc2fd05f2)) (q (w 0x184c3ed42fd911e 0x1b2436c89f11197 0x1d4c3e883b31906 0x92c08081210972) (w 0xb43bf820b0f7e 0x23cc46649af8122 0x3ec4d8c4010d7a 0xd4c4d840fb86a6))))))) (q (q (q (q (q (q (w 0x26c616584550a5a 0x109c312887b0565 0x16d43b488f5010a 0x11dc159c79300f6) (w 0x3ec023835308f6 0x3243bf447788aa 0x1e4c10587bf08ee 0x1f7a23bc45501f6)) (q (w 0x237423dc4210c1a 0x1f5423883790fc2 0xb2c296831108ee 0x228c3ea44779362) (w 0x1d4c064877f08e6 0x1e4c10587bf08ee 0xb2c22a852d01f6 0x1f5223bc9b100f6))) (q (q (w 0x4040928121181a 0x115429680fb0f26 0x235407889b100f6 0xc4423b834d0d9a) (w 0x10743b448dd8596 0xde43ea85b50566 0x3c446e875306e2 0xd3438286cd11aa)) (q (w 0x1e4c4d8807b08ee 0xd4c296831101f6 0xd7207dc4550596 0x2944af80df0092) (w 0x1abc46a840100fe 0x1b4c36786cd0c86 0x1fe213841d1906 0x10a4211862d0fbd)))) (q (q (q (w 0xeac5df87dc814b 0x444111899116da 0x59c3b481390846 0x1f44124824d005a) (w 0x26c0c7828b069e 0x1f4c064877f08e6 0x203c36d40df819e 0x2db40d787e10fba)) (q (w 0x1da409c84230542 0xa3c01680b502ce 0x11cc1468249049a 0x1f7c4d787688543) (w 0x1f745b681d50846 0x11cc04d82a1040a 0x33c3e980c90efe 0x40c4fb40df81be))) (q (q (w 0x2ca452284b883ab 0x37c3e880bb0543 0x1fc51e40df83aa 0xecc64186cd11aa) (w 0x4944a5887a8567 0x54c00681010f4e 0xdc606f87d50136 0x1f3c3eb8c390565)) (q (w 0x1fc47b42b38fa2 0x7fc5c5407f8766 0x1eac62e824d02e2 0x3c3428273010a) (w 0xacc55f807f0586 0x1f3c08180a3025e 0x34c07f820b0f7e 0x1f443ee83b301b2))))) (q (q (q (q (w 0xf8a03fc0470fa6 0x1da409187d506f2 0x34c3e7810300fe 0x320c36486d901b2) (w 0x1f4c3e887dd0766 0x1da42118b6c80ff 0x1d4c09281210faa 0x1f4408187dd00fe)) (q (w 0x1fe06c80d30fa6 0x1f6404280df0f55 0x21144ee831110c2 0x1f4c3ea84231322) (w 0x1efc08180cf024a 0x88c26942738416 0xd5c29c42b3977e 0x17944ac854b09ca))) (q (q (w 0x5e40e687db0fc2 0x72c0e486170c22 0xff4360862f0dfe 0x82c3df82b30756) (w 0x291438087d90d0a 0x1bb4096808302a6 0x28c13987931212 0x4b606c820b0f7e)) (q (w 0xb40908a450dd9 0x82c3df812d0ed2 0x9ce01b8792825b 0xda42a4875f0c0d) (w 0x143c3e787e11156 0xace3ec8aef115a 0x1c8c1d586bb07f9 0x143427a85e3177e)))) (q (q (q (w 0xacc3eb89010a16 0x10a4041824d0016 0x1f6c59887df0fa2 0x22bc1318223043e) (w 0x2e6c26981cd03c2 0x1bb43c9891f0392 0x1da412789090e02 0xace10587bf005a)) (q (w 0x7b220ecab50fa5 0x24240e482b38566 0x4403283ec884f 0x2ac29d89d70b66) (w 0x1bfc4798723015a 0x1b0435e86bb0c7a 0xecc55a82ab0d8a 0x136a032c10b0106))) (q (q (w 0xc4008806d0666 0x2ac29d85350b66 0x18f437f8723015a 0x42c36286c10d76) (w 0xffc1618bda8023 0xdc3bf87cf0022 0x1d4c03287d3019a 0x72c0e4817903c2)) (q (w 0x266c3ee84e7084e 0x4dc13182230fbe 0x93c3ec86ed026a 0x242438084f10fae) (w 0x1da4041820b0f7e 0x1efc2698793005a 0x134a008c9090416 0x4421487df04c6)))))) (q (q (q (q (q (w 0x1bb4484820b0f7e 0x2422008c02d0ed2 0xa2c12340319276 0x1efc3768909028e) (w 0xa32018c0310416 0x22bc12340658e2e 0xc40a981cb0316 0x82c3df89090dda)) (q (w 0x1b630987de8063 0x2ae37686a91211 0x24220a3c8d90e4d 0x2ac11f81ff09a6) (w 0xc410587bf0dda 0x3ec35f87d88157 0x82c3df84550766 0x16c43f041ff8f9e))) (q (q (w 0x2ac1218b44847f 0x51a155c0310dda 0xaca0a3cb970b62 0x5ac00585090b12) (w 0x2cc43e881c90022 0x82c3df82ab0316 0x2ac12082431212 0x2472008c0310dda)) (q (w 0xc623887d508fa 0x82c3df80ff0bd9 0x2ae008809b0022 0x1f4a120c12510f5) (w 0x4410587bf019e 0xaae4fb80108487 0x2d0a159c1550a15 0x48408e87d51532)))) (q (q (q (w 0x90c0088103024a 0xccc15585ec8667 0x42155c20b0f7e 0x13cc0ff43338202) (w 0xd4c2c782430fae 0x1cac2c48b7a83ff 0x1c040e484f50a0e 0x21ec3d381ff02ae)) (q (w 0x82c3df83530556 0x2bc2155c5d30b1e 0xfb60ab82e10e02 0x128a213c42115b9) (w 0xd9c21487d70586 0x16d42708769122e 0x443e780ab0202 0x1f842d886170fb6))) (q (q (w 0xaac12183b30c22 0x324213877e8557 0x82c3df81010206 0x1f5400882430156) (w 0xaae12183b30556 0x11cc5b689af1819 0x1d54064877f03aa 0x163c008820b0f7e)) (q (w 0x17b2213c7d50486 0x7fc03f8157165a 0x115405583f106a6 0x3243bf858f0486) (w 0x1fe008820b0f7e 0x1c04119896f0fb1 0x3418487ab156e 0xd9c1b289af0586))))) (q (q (q (q (w 0x23c4211836b0ed2 0xfb408187d716da 0x1b6403f87cf0202 0x320c36786c90de6) (w 0x1efc064877f08e6 0x115405580110416 0x1f5412183b30b1e 0x185415587df084e)) (q (w 0x40203fc2ab0fbe 0x7fe00880ab0482 0x2afc06f84f117c9 0x81437d81ff0faa) (w 0xfc400887a70eaa 0x1efc12184550156 0x54c37d41ff8416 0x1afc41f8c268467))) (q (q (w 0x2cbc1f187d90db2 0x11cc096875306f2 0x82c3df80c90efe 0xd4c12184550022) (w 0x55c3eb85d50206 0x8cc2f683f10276 0x90610587bf0156 0x11cc597812d0ea5)) (q (w 0x17b412180c90efe 0x1f6400880ab0466 0xd4c0ff82410e02 0x82c3df807f0fba) (w 0x178a096c6150faa 0x1c8c056803305ea 0x1b0435d863d0d5e 0xb2c07d83ff0d8a)))) (q (q (q (w 0x7a019c4290486 0x1424007872b060a 0x2ac25b82c302ae 0x23cc1a540ad8486) (w 0x1f6c1bd80ad0d56 0x21401987d70c2e 0xc443d5875518fe 0x4943a981030486)) (q (w 0x1f7c00881230ed2 0x2d40a981948067 0x9244ab816704ee 0x82c3df82050df6) (w 0xcc0188974815b 0x90c0558123015a 0x1bea019c52d0022 0x2ac10587bf06e2))) (q (q (w 0x2e6428040fb8022 0x17541ff86c10de6 0x1afc27284ef0fae 0x3ec3d58755010a) (w 0xcc3b487d90852 0xfc400883330246 0x1efc12184550156 0xce3ef83530416)) (q (w 0x82c3df82410e01 0x37c00840fb8eaa 0x1f5407d820b0f7e 0x21143bf40fb8066) (w 0x4410587bf0192 0x92401680ac83ff 0xb610587bf040a 0xb42f6810303fd)))))))))) (q (q (q (q (w 0x108407d87d90622 0x4b43ef80330faa 0x90c055820b0f7e 0x2f92016c07f0fba) (w 0x13c400681cb0516 0x1fc3ee83f115e2 0xb43e7875507da 0x82c3df824308aa)) (q (w 0x26ec4a587d48067 0xda41b3830906d6 0x1d540198701001a 0x1f3c19981030486) (w 0x3243bf80ab005a 0xce008820b0f7e 0x13c44a580df0fa9 0x1bec5f28abf001a))) (q (q (w 0x11541f88033040a 0xccc10587bf0486 0x1f74008802d0f9e 0x1f3a016c0ab00fe) (w 0xb43e8809d15a6 0x137c20940338022 0x4401687d1013a 0x2b625c824a80ff)) (q (w 0x9f4366822f16a1 0x4406787d3119a 0x139c1a9820b0f7e 0x1bc425b40df8fb2) (w 0x1f6a07dc37b1386 0x1f7c07d812d8c2e 0x139c06f83ab13b6 0x1eac09287530fba)))) (q (q (q (w 0x1f6417187d70586 0x1d5403f800d0e02 0xb43e880bb0542 0x1efc00880cf0fa6) (w 0x250a06fc0330416 0x169420b87df18fe 0x23341d589b313b6 0x1aac35688f31086)) (q (w 0x185c3ed837b096e 0x1d4c09180cf0fa6 0xb0c0198353024a 0x3438084f10fb2) (w 0xb8c05d82a10eaa 0x4410587bf00fe 0x231406f802d0fa2 0x1fe008802d0fa2))) (q (q (w 0x25ac20983ab1801 0x81405640df801a 0x4401687d10176 0x2ae055820b0f7e) (w 0x26ec3a983771811 0x1f540818311165e 0x2314055875500fe 0x1dfc145802d0fa2)) (q (w 0x4406787d30192 0x25aa056c20b0f7e 0x1afc3808abf0d02 0x1d541a980ad0fb2) (w 0xb43e880cf0156 0x2ae008820b0f7e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520911015946),(8,1294399),(12,7969898751338826875028),(13,65288746528713412862705809),(16,4612122900030191558685),(22,712767),(24,725166959570427995),(25,639039),(49,309514329630138465305336471574),(50,1139513522008703144),(54,1974392),(55,10183021592041931055122),(58,65289853396423623583121544),(59,544757697290793403921059741836),(63,1843263),(76,1094496220117393614),(82,5973401625),(85,12013133887),(87,102266326851750),(90,102816753819818),(111,64985924692400213724979232),(112,1558298803491717149),(116,57128534099272615930806408),(117,1288063580436160534),(120,1540279456911474758),(126,1585320401054597152),(130,86871888822305),(137,85771571437601),(150,1843312),(152,222104838832168),(163,309521584070549423609117614102),(165,1121523314097250473),(167,72846303851798961763590289),(182,72543223806133317556904076),(187,4464548965584940433470),(194,3947837444795876573202),(212,128452353101016640017219596),(214,12685009069),(215,1585320401323098144),(219,623994324093756131316914692244),(220,58827831918639),(221,8892389092256384262289),(223,401447),(233,111225640025575111036100625),(234,12282224673),(241,309517351981630540618521722909),(244,127008760971335),(245,29319845736440270149992480),(253,9150593952648576835612),(254,34456525915544702910005266),(260,8929070911221921120426),(261,516155),(266,14020088496554242416693),(269,103916332564659),(270,1117015867252736089),(284,1139539913509134509),(287,138546586230899),(301,299606879753503323454850826265),(302,2103172047373022330904),(311,1135030266030686301),(313,10603847697),(314,3449203),(319,1414163272303001642),(320,172627352576050),(321,172627352576042),(322,172627285393450),(324,103916399624367),(339,7895918098815776399390),(340,414381198463688751),(344,10603716655),(345,1040455772025577647),(348,220457719136328),(355,67797402372312750923445173886997069834),(359,846849518089030855946956030024),(360,827042477460455760500823244872),(361,73450545562828421784527052),(379,1094495120404390089),(380,1058466323519627465),(381,1094502817254269129),(382,12987440181872551493664),(383,1117024664621293736),(385,7600878270131204579382),(396,3911088088881178435656),(397,111829881547431942942285874),(403,8634067138824709456076),(412,123705729720470),(416,129207784546474),(417,7674768884197953249416),(418,8634058098081557733406),(421,190221686366282),(422,1558296054712647754),(423,968374537145278527),(430,1504246261309063238),(450,33853465102418673280843848),(451,29017319088589939268976656),(456,16174932169),(458,1085496717913841871),(468,8855446083207043825808),(485,8929215044004330766538),(494,3579078221850168524829),(495,11437526291494759424041),(497,1585320401323032608),(498,133605831123122),(500,1094503917571203273),(501,133605831155925),(503,73752592536779443454320793),(506,29319845736439719051657247),(509,1585320401323098192),(510,1540279456911474710),(511,1540279456911376406),(512,1540278906820018198),(514,190221619183690),(516,123709286916303),(526,12618554794363924963350),(538,36271058496239748084465688),(542,1013431426891849943),(543,284755528881373903497283764246),(545,9187568539678377894089),(551,136903761952921),(552,1117015867454570701),(553,436899747295903776),(556,12987016787981636993041),(557,2842686),(558,4612231017210124419128),(559,1288061931168718870),(560,299615645461932312132019552281),(561,76171182131347190670123219),(573,139094731202647),(579,37480131907821365445066780),(583,139103053766856),(585,1139531116342493384),(589,972895731106177048),(590,279253966913945622),(591,4464503913093844582425),(592,3383358),(594,544999332492329016),(595,3539006),(596,3440702),(597,3407934),(598,4612208489316584243260),(599,7140032177226189398194071995605024),(600,601694174053358496465805500447),(601,29319845686886377241960470),(602,56831271426894235342291427456484769871),(603,12322906976431257542726),(605,194075815280699),(606,3247018808627060539423),(607,465561775549407417097021457150760446427167),(613,3506238),(614,3473470),(615,827043686533867342118183862342),(616,15090940898555722252306),(618,3959832618),(620,846853145309220565352855535686),(621,378344154972962826),(648,13577312604388663763017),(650,8486321992267675230262),(654,931039717331005828323848421448),(656,3121214),(658,127558852731055),(664,940939006552453628518105317419),(675,11812593833),(684,14020088496555383291949),(685,7707625169460437423097580949741640),(686,61147003124512628533347499552801423432),(688,63225945612343),(691,1058458625931321514),(692,15503581354),(693,8892375592454766067885),(694,9298240007368015610001),(695,1117005966950203439),(712,940939013525403965817992208413),(716,1544798451580682290),(721,34087008198678),(725,1094503917571063974),(726,1504253408134668358),(730,123705729687702),(737,921139219441970303187357958226),(738,1139547611231699122),(742,1139544311555645621),(744,9298276039463032750258),(746,126458199138375),(754,9298253512116429856951),(755,37782916796570231252451357),(768,1139545412208287850),(769,6774587278111916776881606179225670),(770,3383355),(772,106389936675052950703570969),(773,436897547735777312),(781,26105495562),(782,13651153631026661179442),(783,26373931018),(784,26642366474),(785,213308745809960),(786,213310893555784),(787,27179237386),(788,27447672842),(789,224853617901608),(791,3481969),(792,3514655),(793,3547451),(794,123709890977992),(800,4612194984016132833342),(802,29319698112933787565547542),(803,27808651527885493341773846),(804,1292580927314640918),(805,4427475311459307946008),(806,3547423),(810,3318049),(811,216057524879400),(812,218256548134952),(813,220455571390504),(814,129206173704365),(815,3187043),(816,7933045809333962793113),(817,3186983),(819,3350823),(820,3186987),(821,2140029502325308669962),(822,3187015),(824,3547439),(825,1918682085339255078928),(827,7626493056676983223126425174900808),(828,1914089222441615402),(829,3449143),(830,18740416487081880051769366),(831,3547447),(835,4027015218),(836,544759813427198308464242081834),(837,1751930493697449994),(838,13872496542762679066649),(839,1085496717980950733),(840,136355885244595),(841,3285347),(842,2176963526717732093962),(843,222656742391880),(844,1288077325875019807),(845,11585118287070851620893),(846,27808651491856696322809878),(847,224306009833544),(848,396364600662482975),(850,12618009843415447429145),(855,3481935),(856,3514703),(857,123708951314577),(858,3357699280217553043466),(859,3187027),(863,8670987648019868377263),(865,3514711),(867,132505379938449),(868,3383643),(869,111225787617547597250273360),(872,3514715),(874,4243233078742872473638),(875,1824024375511933004),(878,11208491167),(879,522480785270915134),(880,3357676760020258635807),(882,436899746759032864),(883,100949254004974105169363023),(886,12215107647),(887,12282364079),(889,3481959),(890,4464634545523806371902),(891,1288059732078338073),(893,1094477526070509718),(894,3416427),(895,3481963),(896,129205167055014),(897,477437642238214154),(900,123703447691379),(901,8855491084563197567006),(902,113261375897744),(903,1094503917168582871),(904,136351858450599),(905,7140032177226632345236223594078240),(906,14430109903),(907,139100906021032),(912,63145794036037720617211347521329856569),(914,13355924648408021327914),(916,3449191),(919,36573880323514957748928556),(920,4612194984014522073136),(922,4612231017210392854588),(923,4027015210),(924,1414199006430904349),(925,4169401060405654708286),(926,968387730479431816),(927,563013732344234046),(928,3473467),(929,4612194984015730008106),(930,34760417753075723381891134),(931,120410483581133),(932,871584748658467005220858331168),(934,113260302041135),(935,50583642456126),(936,927841588460568607),(938,12215238719),(944,1134993977180651599),(947,9150548930945954291766),(949,9298275989428407902297),(950,9298212923638247186507),(953,9150621011629736509529),(954,481918149437308975),(955,1117015863091470423),(961,871575682010008341325995057232),(962,124258908258418),(963,9150666051479267893455),(967,132503701938349),(968,76171182126839191989092411),(980,13355974815),(983,13872496542763753201720),(1014,9298240005716868702286),(1018,101167352111254),(1020,128657491878089),(1029,9298240005718076661856),(1031,126039482614154373628649532),(1042,73450766923757856256327884),(1043,128658296430691),(1044,131951059410991),(1045,12322934001327489499206),(1046,14832836817),(1047,9298276039463032807607),(1048,129207314800721),(1049,13893189833),(1050,118211191816345),(1051,13577312604388730871887),(1052,2072672),(1053,1094495120471548054),(1054,1035914785378320431),(1056,129206509478033),(1057,3449209),(1059,36574286196931021798768688),(1060,1094503917638443206),(1061,4237642543515028428393852329292736487647207468),(1062,119311441690777),(1063,12282290222),(1064,7708187196958688130282974519984208),(1065,13872496542763753201752),(1066,4243233078743140909098),(1067,3088695),(1068,851283145991192733),(1069,65892286903127867344273440),(1070,279249568330498086),(1071,436899196801892384),(1073,117581244339748101895807014),(1074,194067829317674),(1075,1013431426757615773),(1076,391847254589431833),(1077,2515318406800869481697668424515616),(1078,4464621029226359275576),(1079,119311240388806),(1080,1058466873409683663),(1081,13893189703),(1082,9150666051479267770566),(1083,1094495670428688586),(1084,127008023109782),(1085,13825605679),(1086,113813212455110),(1087,23823794186),(1088,4612208498113751253054),(1089,4464621029225822404656),(1090,1040440377856114857),(1091,116562259992721),(1092,129205167120559),(1093,91277699689437103546294314),(1094,127558852591791),(1095,13893156945),(1096,1094478076094898346),(1097,12987070831177165439005),(1098,544992735422562360),(1099,279255614637727766),(1100,13960339527),(1101,113812943978641),(1102,10738720921),(1103,10738720792),(1104,123708951281809),(1105,123705729663121),(1106,9298276039463032791218),(1107,14020088512500382261301),(1108,4612122915973915475997),(1111,842273747646120104),(1112,88521223381088),(1113,123709622419609),(1114,9150666051479267631279),(1115,309521584070576447957808676896),(1116,118208171581593),(1117,3514721),(1118,846782120068758970748452913162),(1119,8929278100436763000870),(1120,2842939),(1121,126039482375448200147861563),(1122,14429716639),(1123,1013431426891784399),(1124,1040449725382910154),(1125,2039920),(1126,1558374128562061394),(1127,10551929457416452956185),(1128,1094498968359362743),(1129,8855419053355559501905),(1130,3449175),(1131,1099011915513651410),(1133,9150404784419448447030),(1135,1040432131183337622),(1136,9150593984536427307062),(1137,4612122917624927993888),(1138,3416445),(1139,4169401058206027333664),(1140,1062978718233223343),(1141,118209782218911),(1142,1094504467595583658),(1143,127005875372207),(1145,3416411),(1147,4243165518152600313926),(1148,127008023118031),(1149,1896072624640409638),(1150,2941271),(1151,127008761372847),(1152,1044962120432017583),(1153,127005875364010),(1154,15100354663),(1155,133055537406035),(1157,13208413754460270542886),(1158,8633787858466026315806),(1159,8634085096041432768608),(1160,1094503917638443174),(1161,1080987070167130256),(1162,12987016787981636984849),(1163,15503851727),(1164,1932092624492609558),(1165,65289669010057027776749704),(1168,11677589535),(1169,234211372563578890),(1170,13208332681418425950255),(1171,36573843357957120254591001),(1172,128655344132262),(1173,120410416455878),(1174,132505379938511),(1175,129207314800838),(1176,931000429492393648415188647990),(1177,13356105903),(1178,129205167063215),(1179,968387731217784982),(1180,1015904),(1181,11745444009),(1182,109411771653779054783848495),(1183,12618036865013211848726),(1184,186372858675272),(1186,14020088508102268911676),(1187,127008023134358),(1188,3948017612972844769342),(1189,123708951281825),(1190,11409866798),(1191,173179256135762),(1192,4612122917624525439038),(1193,9664323631),(1194,1013397337399746607),(1195,136351858401432),(1196,13577366650333239574576),(1197,119311441748175),(1198,123709286916174),(1199,3357685767219580567570),(1200,968390482010407111),(1201,1558296054712582175),(1202,11677196305),(1203,85770296074299),(1204,968389380955103382),(1205,14430126247),(1206,8523382168583667310797),(1208,1080963428250878096),(1209,127007620407462),(1210,1843324),(1211,118761685573782),(1212,1013428127954157718),(1213,123709622509772),(1214,6899915550115495198873),(1215,118211594543254),(1216,13356005721448725102666),(1217,118761685901495),(1218,1558304301117038671),(1219,7933050324479871901896),(1220,1040449725517127830),(1221,1558314197057232970),(1222,12986944727088460570656),(1223,13356379571894910541922),(1225,3911061066183835009034),(1226,1139539913509396685),(1227,1139539913509298381),(1228,87421443293329),(1229,1099011914909311159),(1230,118208171548817),(1231,12987052816778052313120),(1232,111225787599529898527817745),(1233,8855364950236311781438),(1234,1855536378696826912),(1235,12282306713),(1236,129205167054999),(1237,1855551773738893372),(1238,101716571013289),(1241,14497276114),(1242,113812741693515),(1243,113813010128967),(1244,8302025743848535433361),(1245,29319808793404828973006877),(1246,9298240006267967594703),(1247,931043344219167655751412547668),(1248,134154512908402),(1249,13208413754460270772294),(1250,824256049930616982),(1251,15571149026),(1252,127008761307311),(1253,13892198475),(1254,1058469621718966472),(1255,1121496923670519958),(1257,1612413468148555846),(1258,100949475365906288218857546),(1259,12765628834200420605963),(1260,9298276039463033012434),(1262,3357699280217754394696),(1263,11437373169657520209951),(1265,8707921672962785788108),(1266,100616052662425),(1267,1040450275608510671),(1268,9298240006267967611082),(1269,109412398870107956041179215),(1270,76171292834334579537576138),(1271,76171182131347190535807180),(1273,1657454962584387664),(1274,10738720791),(1275,12282232991),(1276,10551929457416385798161),(1277,37783101318056363772248104),(1278,13577366650333239771216),(1279,118761684885527),(1280,12765709898993713274909),(1281,34457559077345613054541847),(1282,972895731106177177),(1284,1666456664415027250),(1285,114852565094406983399596124),(1286,12987016787981905813536),(1287,1121523315976626377),(1288,968386083359547545),(1289,824258249557745814),(1290,76171477315286115515269330),(1291,1094504467595583690),(1292,1139544311555875029),(1293,972895730301067417),(1294,1044962121573015718),(1295,1139544311555596466),(1296,224855429734418),(1300,8486430102296889712670),(1301,127008023134391),(1302,1630361895557636173),(1303,86871619936289),(1304,127008761258150),(1306,127008090284182),(1308,8929282601297611768013),(1309,129207314800711),(1311,8597196169225585631392),(1312,13577366650333038387277),(1313,13577366650333038239821),(1314,133603213639863),(1315,9298240006267967250602),(1316,121510733349021),(1317,127008090284191),(1318,118761685901471),(1320,1089973376687325334),(1321,1089998115900416159),(1322,120960977551443),(1323,12618090908207934595091),(1324,1085496717980852429),(1325,136903762043084),(1327,12987070831177098764368),(1328,3579060207452397232153),(1329,12618090910408166268998),(1331,911193692718559914615343013959),(1332,10671538209),(1333,936828446482432033),(1334,106390084321065885076029457),(1335,9335147005211651268781),(1336,8855364996965891448886),(1337,130306826453197),(1338,111225787599529900205940815),(1339,1121529911972421813),(1340,6494033124652764766344),(1341,9003105606939157643476),(1342,1040450825364340943),(1343,623994928667413969166757707983),(1344,129207314809039),(1345,1044962122311327951),(1346,1058466323519676623),(1347,1058470170803519662),(1348,13893156939),(1349,972886933268275348),(1350,9664323615),(1351,3173218325932796346439),(1353,13208413748962376736809),(1354,36272091640008665385730100),(1355,127006881923177),(1357,7707625170669437038695704552898632),(1358,1121529913046376658),(1359,1121529913046393045),(1360,10671562897),(1361,132505044304017),(1362,11437373169657520111647),(1363,129208120205519),(1364,13355924648406880313355),(1365,127008761307319),(1366,127558852665527),(1367,133055538471123),(1368,500916249596007452945182734355896176640080),(1369,9150666051479267909830),(1370,12618090910408166268950),(1372,13577348635934461657136),(1373,351306060910428170),(1374,11437499272096421175318),(1376,1117024664621359281),(1377,37783396502006285545832488),(1378,74962367014719950362837190),(1379,1022419931562893483),(1381,1013428126947156118),(1382,1094503917571096746),(1383,8634058126127695184017),(1384,14020088505352482938909),(1385,14430101654),(1386,37783396483989687744757812),(1387,14430101663),(1388,15503589551),(1389,123709890822301),(1391,75263159357832243644145800),(1392,132502896590993),(1393,1094503917571219660),(1394,477424446555643922),(1395,13356097706),(1396,132502896558225),(1397,1044962122311000233),(1398,12617969311018801094687),(1400,128657491878086),(1401,8670987648019868508330),(1402,123709286916241),(1403,1121529913046163637),(1405,1040428282691272873),(1406,1040448076048335047),(1407,118211460325578),(1408,127008761233447),(1409,1896072624640639014),(1410,128107534688406),(1411,1121523865061097589),(1412,118761685827751),(1413,123155504037921),(1414,1094498968359354550),(1415,14020088509751536091181),(1416,1094498968963571890),(1417,8966135553749580988598),(1418,6125441223305713281891541409120274),(1419,128655344197807),(1420,968391031765991599),(1421,1040455773166624934),(1422,1040449725651321031),(1423,129204025663563),(1424,1878064824006098994),(1426,11437499272096421175334),(1427,127008760971415),(1429,11585118260682304167978),(1431,32342344752912631104512017),(1432,118209782366383),(1433,123155906691105),(1435,11812593815),(1436,13825720367),(1438,132503232192687),(1439,12282355882),(1440,213862662881379),(1443,100617260753049),(1444,13577348635934797389872),(1445,1974368),(1446,132503232192657),(1447,1974396),(1450,1040445325658235025),(1452,13355929156955920621615),(1453,9298140884736309698590),(1455,1121523315976298665),(1456,1121524412602171542),(1457,129758144315435),(1458,65288746582760457151651976),(1459,1089973376687399062),(1460,1058469622188728465),(1461,127558852329623),(1463,13208386729564038815782),(1464,76169927396920719559073873),(1465,8458388799046729633446774136520764),(1466,13356577678601401155626),(1467,10671595610),(1468,85768416796697),(1469,9150666051479267508390),(1470,1040432130981437511),(1471,8707921672960638042284),(1472,932356187030601873),(1473,101167352111263),(1474,138544975421531),(1475,2039932),(1476,129207314800841),(1478,123707340349585),(1479,9298240006267967209642),(1481,133605361385687),(1482,842274297670369447),(1486,1040432681274720431),(1487,13208413754460270772262),(1488,118761349890134),(1489,945838393240854617),(1490,842274846889312426),(1491,136901614297260),(1492,8265123242997524987979),(1493,118211593576471),(1495,86871888371745),(1496,129205167055017),(1497,8966176086146227331247),(1498,1085496717511073962),(1499,1135036313881682090),(1500,93694038682141518159069203),(1501,1080965627274182828),(1502,109412398870107956040917039),(1503,1099011913835569335),(1504,1139544310817661106),(1505,1824026575072108616),(1506,13208805619304965660710),(1507,1837537373954220104),(1508,222109000056931),(1509,9150666051479267565734),(1510,1842038771873669164),(1511,1058472918575931567),(1512,13577312604388730839117),(1513,3911169165217732329512),(1514,1914089222441812010),(1515,119857237205085),(1516,36573585112560483258957895),(1519,1085496716705767594),(1520,128657491878055),(1521,1053962173465092266),(1522,1094498968896454834),(1524,123709756661965),(1525,109411956121223638827786285),(1526,222654258995218),(1527,1918673077040220200978),(1529,9298140851200600817696),(1530,9298276025712023183453),(1531,13824679953),(1532,10603585553),(1534,12618523254323059023903),(1535,11812519982),(1537,96218878656657),(1538,108202661326189092844003375),(1541,13825851550),(1543,9150666052577504313512),(1544,9664061471),(1545,1080950779504353327),(1546,72544220056416837224972432),(1547,13825720464),(1548,2072688),(1549,927830044595920943),(1550,8043744286519219970071),(1551,7674768860558251925640),(1553,7674750846159474008204),(1556,128658095661223),(1557,65289853400915678606860438),(1558,111829881506892948957519927),(1559,9298212975316300472413),(1560,4243142995755611521034),(1562,83571004678233),(1563,12765628837499559862301),(1564,126458200178759),(1565,98967926169768),(1566,108203104088588605979025455),(1567,7969745628951496261768),(1568,1932094823784333343),(1569,83569393541151),(1571,9150593986187239162008),(1572,13824811039),(1574,9298276039463033053394),(1576,138548934877277),(1577,1089980523714371734),(1578,1040450275608486038),(1580,8670987648569691291822),(1584,109412029908202684592807978),(1585,109415387251655096578826282),(1586,118211191840921),(1587,7626485627525184335897074103386156),(1588,9150404799259163901974),(1589,8929282597998271348910),(1590,72544220164529619514024140),(1591,14430101687),(1592,1089990971021189270),(1593,65289853522512868277403784),(1594,8302021239699354034383),(1595,8302021240799134081227),(1596,8966171583096624423118),(1597,15100797081),(1598,65289816399338940839149704),(1599,136351656902713),(1600,104581381609640746623664220),(1601,190221686366290),(1605,123155906789409),(1606,8965680620359905665053),(1607,15348200029416728420384),(1608,93696215596104448922165270),(1609,106390785351392678063595552),(1610,8855364983771751915550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda41b583091375 0x2ac3e782df0e2a 0x324067877f0fa6 0xb43e888c50206) (w 0x1f5410587bf0022 0x182403640ab80fe 0xddc36c87690fb6 0x1d4c4dd86c9133a)) (q (w 0x40c5978311130a 0xb43e888c50066 0x1f4c064877f08e6 0x82c3df8011019e) (w 0x1c02019c07f0faa 0x11cc01987d901be 0x33c07f877f0fa6 0x2ac1a787550192))) (q (q (w 0x2314081807f0faa 0x1efc008802d0fa2 0xecc3a740118416 0xce1b5835c805b) (w 0x206a03fc3b30809 0xcfc19240ab89ce 0x9b41358138815b 0x1da404287aa8177)) (q (w 0x69c0d0828281bf 0x69e57a8a8c81f7 0xda20ffc3b31905 0x108c305422f8f52) (w 0x150419e89e28467 0x90e13a84a88483 0x18bc266426d8b2e 0xa8623e8c8c84fb)))) (q (q (q (w 0x300a155c47d101d 0x2c8425542f5831a 0x12ac4798404864b 0xecc18886e08667) (w 0x10141ad8400867f 0xdc60098060869f 0x29aa1f6c6790999 0x11c40d744278026)) (q (w 0x4d409b81e688ef 0x12e637f84cc8947 0x134e2a584a11355 0x2bf2285c1b51269) (w 0x221c1b28367063a 0x16ce1c183e28a73 0xd2a2f6c37701f9 0x164c202447388e6))) (q (q (w 0x182635884ca8b27 0xfb2316c013001d 0x65414643ed8622 0x18f623886e4832b) (w 0x1012321c9071199 0x1eb43db83b30622 0x26c37d46798f62 0xc8c1a587d28d03)) (q (w 0xdac37246858612 0x270c3eb46a986ca 0x1ab600686fa8d57 0x26c08080d51296) (w 0x138411746bb8646 0x2d8a35dc6bb06ca 0xa5456882830a92 0x1af435687be8d7b))))) (q (q (q (q (w 0x1b8c36d863311ca 0x26c080810307c6 0x1ab61b2836906d6 0x1a0400681d505f9) (w 0x1ab434286c90db2 0x1aec3ea8c510efe 0x1ab419180d50fc2 0x1dfc35d87d518a2)) (q (w 0x1a1435442fd8fc2 0x108c0d786d90d92 0x46c01887d50ed2 0x4043e88103023e) (w 0x32c3e9809b15a6 0xc63f082fd0022 0xbf620c841f0d3d 0x1b9a340c9310f75))) (q (q (w 0xdbc34f46858c12 0x108c07e436f86ea 0x1aa624286e486eb 0xb2c356c9190995) (w 0x1af6105860a8d77 0x188a360c5b10e7d 0x1b7a366c2970532 0x4425546cf89ce)) (q (w 0x1b8636184ca8da7 0x138a25cc4b90a75 0x119418e853b9166 0xac003805a8dcf) (w 0x1bc61cb83671166 0x138c0778c2315b5 0x1b9c06980ef8de2 0x1b9e35983971542)))) (q (q (q (w 0x1f52378c6a10f25 0x7dc26a47059886 0x10041e883be8e4f 0xcf41a143bf87fe) (w 0x11861bb84608687 0x12a2395c01700b5 0x139c13647559606 0x1d7e1bb873084db)) (q (w 0x1e6a2ccc59907f9 0x201a3d6ca2f0e0a 0x223c3ca483f921e 0x1e8421188e70c16) (w 0x28bc2d182b10eca 0x25403d86130fa2 0x26c158800b0142 0xa2c59f42b18faa))) (q (q (w 0x15f2158c2b10f4e 0x1d963d087a50e16 0xac220ec41d0fa1 0x4426542b18c2a) (w 0x21865ad879a908b 0x1b92455c5a30f25 0x14844a248ad90c2 0x4403d88aa8a43)) (q (w 0x23660c885429157 0x26021fac47107e9 0xdac30548dd8612 0xbb42bd48f186ce) (w 0x2141ff48f585d2 0x4e2484c423120f 0x2bc126816b0432 0x21f41b4490f8392)))))) (q (q (q (q (q (w 0xd9a48cc2c110fb 0xac4125491d801a 0x247e08a860a8563 0xb842848587122d) (w 0x27dc599493182b2 0x6ec09c49438206 0x28bc5d789a704c2 0x2914081894313ee)) (q (w 0x3400586fa8377 0x24bc1b5885a9297 0x216e3f0891d0062 0x28410e892f17e5) (w 0x13c442d86fb012a 0x13c40dd894b105e 0x183c309882f1262 0x4430b87cf0faa))) (q (q (w 0x25cc2f5852a8377 0x23422f5c8850a12 0x216e19484f108ce 0xa8c14f8ba70c31) (w 0x2f9429f889101a6 0xda42f5885b125e 0x28404d836710fa 0x252c52282050012)) (q (w 0xa7c01880d2910b 0x224405a813914de 0x24bc0a68a450a7e 0x24c64a58205049a) (w 0x24c42d386010bc9 0x21f41b4885b0a5a 0x814442824d02b2 0x34a442c94b148a)))) (q (q (q (w 0x934080814d10b2 0x220c3ed4859840a 0x1e9c414883d0fbe 0x2d442c809b167e) (w 0x24bc277853f1122 0x17aa05aca451296 0x138405a885b02b2 0x21f41b488a106d6)) (q (w 0x18544a5820506ce 0x291444286110bca 0x13862148894816b 0x6ec00880b50f9d) (w 0x1f7418d87d2816b 0x6ee3ec87d70fa2 0x1f643eb826d0fb9 0x1796210885284db))) (q (q (w 0x24aa2f5c1571461 0x10840d7483d85be 0x216e21080fc90b3 0x912123c2b1048d) (w 0xac604a814d04ca 0x99e0a68267048d 0x221620682df064d 0x22862e583c50b51)) (q (w 0x1dfc3c981070ea5 0x1c160518704820f 0x222a0a7c1e5029d 0x11f40f141e5855a) (w 0xab615d8c6483c7 0x22fa285c50b11b1 0x82c44b488b8022 0xabe157867c8417))))) (q (q (q (q (w 0x9b2086c10d10d1 0x44258426d8022 0x19f60088c688963 0x303a434c4411725) (w 0xb844468ad902de 0x225e046893e911b 0x2aca45fc3c7128d 0x2c3a495ca4b05c6)) (q (w 0xc2401949318526 0x24fe2d784a48067 0x114a2f3c54b0bcd 0x1da24a3c60b16e2) (w 0x15c44f1496f86ea 0x1dbc04087b092e7 0x2bac0b78afa9323 0x26ae0b289c4933b))) (q (q (w 0x2012376c6ed1159 0x202c1f6476d8eda 0x202e3fd87e71012 0x1f6a456c3790dc9) (w 0x1f5c3ef876908c2 0x207a230c7d50f9e 0x1bb43cd49af91ce 0x1f9423887f08ddb)) (q (w 0x26ee16580f09363 0x27da4e2c2df15e1 0x22c43bf49d1823a 0x1f54235847d09c6) (w 0x105c214876913b7 0x10cc12c825a93c3 0x276c1a54259885a 0x9642a087690612)))) (q (q (q (w 0x152c2aa85570fb2 0x1c8212cc4c10a92 0x1ebc12c86c108ea 0x13dc27985b10dea) (w 0x1ccc39187070fa6 0x163c25588f30942 0x25d43ef850f0022 0xd8c16184fe84b3)) (q (w 0xdac0f281430af2 0x105c2118ba084b7 0x341b3836b0c16 0x4407f80cf1252) (w 0xd8e3ea87690206 0x1e12216c46706c9 0x21411e81ef03ee 0xd8c26e88850fa2))) (q (q (w 0x4ec07f87bf0ed2 0x119443e836709e2 0x12a433d800d06d2 0x24a40a987ab02ae) (w 0x1f421b1c011019e 0x314420b840d08f6 0x48c3ea83e30c16 0x12841b586d906c6)) (q (w 0x44494800d06ce 0x3fc08180cb019e 0x5e443283e281ff 0x1f840e587d5052a) (w 0xdac006846b118e 0x24bc43888330926 0x40c07f83231502 0x32c3bf80cf0f7e))))))) (q (q (q (q (q (q (w 0xd8e497892881ff 0x404206c0090016 0x31b207fc0cf01fe 0x10241c483c509e6) (w 0x105c3054395872a 0x4d40b580791516 0xdac008891303da 0xf1427940798faa)) (q (w 0x1e42c2892d0a82 0x2bc02b8395025e 0xb8400681c91252 0x3fc233842d06d2) (w 0x1e608180cf0196 0x1e408080cf0819 0x1014460828480f3 0x2f9207fc3b303ee))) (q (q (w 0x3fc3ee84d503de 0x1f440bc853f0f7e 0x2404e81cb0e02 0x1e43e983690612) (w 0x2c080809b0f56 0x11c45a740ff8202 0x10360068700872b 0x30540c689ab03d9)) (q (w 0x1e72216c10100ae 0x1f52219c7b5011a 0x118c2d241138226 0x1f6c1bb87ce88c7) (w 0xd74198860288f7 0x2bb4181843289bb 0x3c451483fd01e2 0x3f41b98bc68607)))) (q (q (q (w 0x22c4914433835e 0x77409c458584aa 0x4c53c460383b2 0x1a063b386809067) (w 0x1f6c3eb8ab90fbd 0x219622d89848ecf 0x221616584e71385 0x8860628221017d)) (q (w 0x1d4222dc45b0c85 0x1cda321c5a3011a 0x21b43eb47518306 0x2b1461c48c18fb6) (w 0x2343dd48c78586 0x1fcc44287fc9227 0x13ea4edc8030ffe 0x20a44d049f1951e))) (q (q (w 0x20324d0c7db0ea6 0x2ee24d7c7ef135e 0xcdc2994a078116 0x56c27e4a23865e) (w 0x10ec207416382c6 0x2de43ea4a258786 0x139c3e24a278ed2 0x14543db47c58f8e)) (q (w 0x28a6210860a8a2b 0xb02519c18303c9 0x1f8217cca8505f2 0x442534a379832) (w 0x293e00885a2947b 0x1da404084c10e0a 0x442504a5d8f56 0x29ae130813894cb))))) (q (q (q (q (w 0x2f3444a83f70475 0x1bcc27e84ed0dd6 0x2a16253867f099a 0xe3e226838f09c5) (w 0x113628285e91565 0x2692545c47102ed 0x2a3621089a594ca 0xdac5464a918fbe)) (q (w 0xdac5998a909533 0x2a4630986170faa 0x1f543098a990fbd 0x45444f4ab78c2e) (w 0x1d4c3ea8103022b 0x185c5488ab71573 0x40c59b81009523 0x270255bc58b156e))) (q (q (w 0x1c4411183e108ba 0x3c05f8139049e 0x2cdc41982e5017a 0x4456c80130a8e) (w 0x322c3d680730fbe 0x183c3f0858b0206 0x184c3ef842107e2 0xe841cc86170faa)) (q (w 0x269455b8a910d8e 0x1f5430987df0842 0x1f52172c36b0c2e 0xe861b58617134a) (w 0x1da41f8c9331069 0x162c1ce83a10862 0x184c3ef86170faa 0x18f21d0c2e50fa2)))) (q (q (q (w 0x32c13947118022 0x1b943bf84710fa6 0x1d4c3e780110d52 0xe841b587d50fc2) (w 0x24b2139c60f0c2e 0xb943e882731632 0x2ae459942738b16 0x23141f887ac8743)) (q (w 0x9cc08183a1073a 0x162c30b82e50fa2 0xb960098c3e84e7 0x1f4c04e8a8b0fa1) (w 0xe7600880cb0202 0x1dfc0888aa10ed1 0xdac1cc8b39073a 0x184c3ef86170faa))) (q (q (w 0x9cc3d3860f0fc2 0x45459941118206 0x1f5408181110ea6 0xf043e941118c2e) (w 0x1b9420b8471081e 0xdac08ac0110c16 0x183c3f086170faa 0x182a1cec09d0222)) (q (w 0x4404987690862 0x24b443d43a18fbe 0xe7613987a7073a 0xe741f8ca290fa1) (w 0x185c3ea836b0022 0xe7608886130fbe 0x20ce3a9827312c9 0x1e4a499c0110d51)))))) (q (q (q (q (q (w 0xfc21cec833073a 0xe8408a43f18022 0x2ce43f087df07e2 0x4441ce83990d8e) (w 0x183c3ea82730f4e 0x4461b586170c26 0x8ca08ac379123d 0x4404a87690f5a)) (q (w 0x8ca139c7d501ee 0x18343b342338e0a 0x14cc27e87e10aee 0x3c273813b1302) (w 0x1da45aa80130fae 0x1c1c37986ff0466 0xc2400884a1099a 0x8ce3ed82730faa))) (q (q (w 0x9ce3e983b30665 0x4411987d90646 0xe641cb87dd0612 0x8ce1b4836706d6) (w 0x105c04180750ed1 0x132c36180f10802 0x2a0416087d30766 0x1d63ee80111082)) (q (w 0x4fc3618a570309 0x1f6444588550996 0x1f44008820d00ea 0x163203ac7d70fba) (w 0x14cc2868549169a 0x133437986ff09f6 0x2a04139413f89ce 0x1e9c03a813f0fb2)))) (q (q (q (w 0xe641b2830915d2 0x443eb87dd0fa2 0x2a04184827280eb 0x4fe3ee801106ca) (w 0x1594061801b14d5 0xbe4249854107ce 0x1f7a00dc2c114fe 0x298a061c421139e)) (q (w 0x6c3e980c30dc2 0xd7c3ea8a610ed2 0x210409f836b072e 0x4427987dd0fa2) (w 0x34003800b00ea 0x6e16182e105ae 0x1da404180a507fd 0x270c3ef824b04d2))) (q (q (w 0x132c26686c30de6 0x1f6c00d87d909ce 0x1c00587d700ea 0xb0c17082d7001a) (w 0x1f743e880110466 0xd9418488548037 0x182c3ec836b0306 0x33c3d387bf18b2)) (q (w 0x1d63ee801100f2 0x1d43e98bd711ed 0xb0c17087d709e6 0x2a843b484230fba) (w 0x1f5421188f10fa2 0x2a8408181250ed2 0x6c3c989f713a2 0x1e9a00dc7d10022))))) (q (q (q (q (w 0x14b403ac9290372 0x7bc1a980b50f7e 0x27846204083849a 0x1f7c44a87930996) (w 0x241445187d30fc2 0x1f6419186110c2a 0x2c125824f0106 0x441b283670612)) (q (w 0x1f541cb89170fae 0x1f541cb891d0fa2 0x9340f781b88107 0x27443bf413f8136) (w 0x40c4b742338f26 0x17ba139c9f71542 0x10843ef82690b8e 0x23043ef42f9882e))) (q (q (w 0x2f417c844f049e 0x269c0398527017e 0x322c5aa80950026 0x130400881030f5a) (w 0x269c29382f886bf 0xbe6052876916aa 0xbe4139835f01f9 0xc8c1e2849284e7)) (q (w 0x2d44e8803101aa 0x292443842f986a6 0xe7653286d886bf 0xe4c1c6888704e6) (w 0x2302139c36b0732 0x9a44c587df169e 0x132c3b486d10186 0xbe43e98793021a)))) (q (q (q (w 0xb5c1b283091502 0x92c1278011122e 0x9cc1b3800b001a 0x30e00d87d10106) (w 0x1efc06180750fb1 0x9340f78353016a 0x9cc1b3800b001a 0x1d63e8801b0106)) (q (w 0x1b4425884730465 0x24a43e984cb0f4e 0xb0418f831d0fb2 0x34005824d00ea) (w 0xd941b3830905ae 0x6c05a808304e6 0x6e3e883530022 0xaf41e2835f01a1))) (q (q (w 0x25645c3876680eb 0xdac08887db1052 0x1f6c41489588107 0x43658b87a68187) (w 0x1f643df813f17f1 0x564041891c827f 0x442508707027e 0x20e08687d90ea6)) (q (w 0x1f843ee86010c0d 0x436202898b0766 0x1b6423b8459146d 0x1f54211810d0d92) (w 0x39408f80e70ed2 0x27dc08180d50236 0x14f4184852d0ea6 0xc8c3e981530396)))))))) (q (q (q (q (q (q (q (w 0x9141308c3a81cf 0x1da40f780950562 0x193431989f9050a 0x1e4c086c4a702f2) (w 0x1efc3a9801101ce 0x20c0a981cb0392 0x1d4c008810c81cf 0x54c0e581c90f7e)) (q (w 0xd94088842c821b 0x4fe0a981c90136 0x20c09f810d0f25 0xc43c940e781ce) (w 0x1d9c3068031806a 0x143455684f3021b 0x20a425087070b02 0xd941b581110fb6))) (q (q (w 0x1e9c3a98c590646 0x4343a9413f8022 0x17cc37a410d9052 0x1f7c3f0857d13c2) (w 0x185430889050696 0xe0c1b287d50612 0x443eb810d06d6 0x1f6c41487d30ea6)) (q (w 0x56417085aa821b 0x2c528410d821a 0x10141848369001a 0x1b4408687dd0766) (w 0x4425084cb0e0e 0x4441b2410d8fa6 0x132c36884050612 0x8ce3ee83b30022)))) (q (q (q (w 0xc2130c111122d 0x1d4c08682330c1e 0x39c09f87d30f4e 0x9f42c040318106) (w 0xdac3ed88290107 0x2ab448b82610a1a 0x105c53140e78022 0x1f54161861504b2)) (q (w 0x1f4c1b5838306ce 0x250c31e87e0821b 0x1d9c30a860d0faa 0x1f5c3e98753021a) (w 0x132c36184a10e0e 0x1f4441487db0022 0x4361a980b50fba 0x254423c82ef0709))) (q (q (w 0xb0c3f0834d14c6 0xd941b3860f0612 0x1b4436183b306d6 0x15cc1a980110996) (w 0x250c1ca86e4827f 0xf3c09f8b4b0982 0x4341c88a590582 0x2d43ee80e709e6)) (q (w 0xc41a980110f4e 0x39e3e987d10036 0x39c086c0cf17f1 0xc43a988890f4e) (w 0x1d4a073c7d10036 0x6c01887a7021a 0x11f449c410d8fa2 0x324016877f17ae))))) (q (q (q (q (w 0x1f4c00880350f26 0xd4c05a87dd0fa2 0xc43a987a7021a 0x1002086c7d10036) (w 0x1b0c000806710e6 0x21542658309062e 0x1f7427a8aab0fae 0x9e43e882270022)) (q (w 0x2d410887d30fb2 0x54c0e5817906a6 0x4fe1a980b48003 0x13d455582430375) (w 0x60088001027e 0x13d455586cf0fad 0x43ec80110fba 0x1f4c09f87dd0766))) (q (q (w 0x25f43b440018fa2 0xa2c00589f9048a 0x132c184863106d2 0x13d455587d710aa) (w 0x1e405a87930fba 0x54c0e581790002 0xc407387d9021a 0x443e8801b0ea6)) (q (w 0xf8405f400186a6 0xc636183fc8037 0x1f6a073cc6f0001 0x4363ea875308b2) (w 0x25fa00dc3e70035 0x8145f2413f8142 0x62c0ed81c48467 0x6442b441db82a6)))) (q (q (q (w 0x91637084008487 0x1f4209ac13512e1 0x162428342599366 0x26ca130c1570392) (w 0x245934273989a 0xa160ab8bca84fb 0x14aa158c0110999 0x22520bac30502ea)) (q (w 0x96216bc50f0842 0x2e3a12cc4170842 0x2fb45e442f98a16 0x2fba182c18303ca) (w 0x2ef418281cf03a2 0xc7604e88be860b 0x30ea1a6c2dd1231 0x2e0c12689ab0432))) (q (q (w 0x21943f3435f8386 0x64417c43859012 0xe3604d824c85f3 0x182a1c9c4211125) (w 0x1a4202439586b2 0xe8626586d10b46 0xf86165842107fd 0xfc61b382c30d41)) (q (w 0x1cda216c2570475 0xddc354444f82f2 0x11ce214890688b3 0x896038826b0449) (w 0x9ae1da8089069d 0x14221a7c91d0391 0xefa249c16f02ca 0x13843ef43bf8d72)))))) (q (q (q (q (q (w 0x1da43e8850d174e 0x25459880af0a12 0x237c5ce824f0016 0x2be5e781550022) (w 0x1352258c0111129 0x7bc3df8b3f02f2 0x2be3d38bcf015e 0x1e9c05781551251)) (q (w 0x2c46f44e18516 0x2bc27a82b309c2 0xace3d389030f4e 0x2fda270cb7d07fd) (w 0x1bec04d87930002 0x5ac53545079252 0xacc28387528a17 0x141e05787a702aa))) (q (q (w 0x24043c982dd17ed 0x7244d5816f013e 0x804598416f82aa 0x6ac283816f0272) (w 0x5543a989030392 0x237a0b7c2b30f4e 0x4e415982010142 0x5bc3d381d903ba)) (q (w 0x225436184e08357 0x6ac3e884290996 0x142c13187690fbe 0x237c5ce807b049e) (w 0x7640ee81390402 0x5bc15987a70022 0x1bd20b7c7a711de 0xa5439a41ab8022)))) (q (q (q (w 0x134e2d884d283b3 0x26ca25bc609096d 0x139c4f544e1879a 0x142e14a86868a0f) (w 0x149e277868f15c5 0xd722c6c5ab0fb9 0x100420f84c913ba 0x1b0c35882cb0d76)) (q (w 0x11bc31245a38996 0x40c46245ab88da 0x7c40fa83048c03 0x6e433886ff03ee) (w 0x1f720f8c4a7099a 0x2b8c5c943059622 0x182646187dc894f 0xecc3b784291005))) (q (q (w 0x22f231ec3ff0802 0x1da2337c66f11aa 0xbec31a46a98102 0xeac01842fb8132) (w 0x1b264b581ca8063 0x14cc4a485f30dbd 0xc4400884cd0dfe 0xc4433584b88be7)) (q (w 0x1f6426987da8d9f 0x9e406847058fc2 0x1cd630a8c8a81a3 0x5d42958173018d) (w 0x23d401286b4818f 0x17d45df87ab0d42 0x17720b9c3ab0b5e 0xeb40b9873f15aa))))) (q (q (q (q (w 0x128438384a91086 0x5ce25588f30696 0x1104295c097081d 0x1efc08281730fa2) (w 0x28041d5829701a2 0x1dfc00884ab11e6 0x5ce64586110fc2 0x16bc48288d70fad)) (q (w 0xc3c39f857b0fb2 0xeac0b9832f0aaa 0x18443f08a010696 0x23cc25087071916) (w 0x5ce3bf80110956 0x1b344ef86b70775 0x1f3a197c51b0bae 0x7bc1978a430dce))) (q (q (w 0xeac5df85a90f56 0xeee2d782b70b1e 0x2bb424482d30fa1 0x2d41b587ab09c6) (w 0x40c521857b0f9e 0x20ea169c555065a 0x30a4282476f812e 0xb0c3d585091092)) (q (w 0x1dbc3e884d915da 0x146c3eb86cd0d6e 0xeec169850d120a 0xadc2aa88b30e7e) (w 0x19ec081858f065a 0x128438384a911aa 0x1eac0ac86fa856f 0xb4e1fe8aed00f6)))) (q (q (q (w 0x19044c083570f9d 0x7bc3ec832f0dce 0x16a446b87ab09ca 0x16bc2dd8bbf0b4a) (w 0xcbe1d581030b1e 0x1f6456a83cf1429 0xcbc440873f0bba 0x210c3ef82d30756)) (q (w 0x1bfc25488d50cf6 0xb4e3f08297099a 0x4c435088f50d2d 0x17d45a4815f04ba) (w 0xcbe37a886d0b76 0x28c19782d30fad 0xa5c25087070fbe 0x1f4214cc7e10532))) (q (q (w 0x1f4c15b829910d2 0x414083801102e6 0x18443f087350fbe 0x1f6c06887bf1916) (w 0x277c3d541738efe 0x13942d3899b03de 0x220429a85af0bb2 0x1bfc254867b0a96)) (q (w 0x2da459c4299899a 0xa643ec81910f4e 0x27ea15bc01102f2 0x176c2ec872104aa) (w 0x22440f787ab13be 0x106c15b82d3851a 0x41c3b787d1084a 0x322c30887e1020a))))))) (q (q (q (q (q (q (w 0x12a433d80d10f7e 0x4425087330e0e 0x109416942b7882e 0x1e9c3598b3885a7) (w 0x5e414c87d90322 0x1c1c254867b05a6 0xf4400884a10e66 0xa6429587d08533)) (q (w 0x28041a583ab0612 0x5cc20b82b70fa6 0x414083828f052e 0x18443f087350fbe) (w 0x23cc06887bf1916 0x443bf87db0956 0x28041d589b282e7 0x414220876f0fa6))) (q (q (w 0x443bf84ab11e6 0xa6664586110fc2 0x23a43d386e71671 0xade479834b0612) (w 0x16943eb8c3913a5 0x1ec63e42d391ae 0x26ec2008013082e 0x1f4408187d71872)) (q (w 0xc8429d432f8f9e 0xcbc2778a1708c6 0xb4c1d583c515ea 0xa6415b87d316d2) (w 0x16f43ec854915aa 0x25142ff85af0b76 0x41c08181730bfa 0x1f8439a87df020a)))) (q (q (q (w 0x3443df8c8b0c22 0x12a439488d50956 0x443ed84a10e66 0x1bec0ac85d482e7) (w 0xff43d5807b016a 0x138c20b8aed01e2 0xf141e38af50fa2 0x31e214cc1030756)) (q (w 0x2bd41cf835d118e 0xd0c45942b786d6 0x1b9c3e782b709c6 0x11a4184801310d2) (w 0x11ac23e87d30532 0x133446a86af02e6 0x41c08180110952 0x18443f08735020a))) (q (q (w 0x1dfc06887bf1916 0x5ce64586170f26 0x1efa068c0d10f7d 0x6c403b42998f22) (w 0x16c436f41b38366 0x155439f42b78766 0x1aac3ed42d388f2 0x8262c78208865f)) (q (w 0x1f721ddc8ed0fb9 0x8043ee43c7878e 0x80e10187dc8403 0x1f721e7c5c90fb9) (w 0x16943ee43d18b4e 0x128627787dc88c7 0x13d2255c58f0b9d 0x167c3ee44ef8b1e))))) (q (q (q (q (w 0x14162ce87dc89eb 0x1f721e6c58f0799 0xf0c3ee451b8b96 0xf161e287dc8787) (w 0x1f72295c5a10fb9 0x171c3ee4205840a 0x13ce2c784f28a77 0x1f722aac8d10fb9)) (q (w 0x1bec3ee459d93b2 0x168650a87dc8b3f 0x1f722d2ca190fb9 0xf943ee45a79092) (w 0x16a654f87dc87cb 0x294a2e3ca170fb9 0x163c1e545c98b1e 0x172e53d87dc8797))) (q (q (w 0x1f722e7c58f1471 0xfac3ee45d5958a 0x110e2c7844287d7 0x1f722ecc58f14fd) (w 0x163c52845db9626 0x1aae4f687dc8bfb 0x1f7235bcaf70fb9 0x17143ee46cd914a)) (q (w 0x17462e887dc8b8b 0x1f7237acb930fb9 0x22443ee46fb948a 0x1cd650f87dc8e43) (w 0x1f7239fca770fb9 0x2ecc3ee476f961a 0x20ce41d87dc8f23 0x1f7217bc2f70fb9)))) (q (q (q (w 0x2f943ee45cd8b9a 0x203e40787dc9077 0x1f72421cacd0fb9 0x163c629484991ae) (w 0x1c3e38787dc90d3 0x31c2439cbc10fb9 0x163c63548898b1e 0x20be41787dc9117)) (q (w 0x1f7204cc0990fb9 0x21dc3ee489198f2 0x224e53787dc90ef 0x1f72412c8250fb9) (w 0x24443ee42a18542 0x2d605a87dc912b 0x9b20ddc58f0375 0xaac3ee426d8b1e))) (q (q (w 0x22962c78aae8557 0x1f7245ec8bf0fb9 0x252c3ee48a19142 0x230654e87dc917f) (w 0x1f7222dc58f08b5 0xfa43ee48c3918e 0x231e57187dc87d3 0x1f72468c58f16cd)) (q (w 0x9cc3ee48d7944a 0xc7618e87dc84e7 0x1f72119c2330fb9 0x163c159407580ea) (w 0x13862c784e08567 0x1f72293c5270fb9 0xbec3ee44a7894e 0x5ce0b987dc85f7)))))) (q (q (q (q (q (w 0x1d3a2c7c5e91581 0x105c469840f0756 0x1f7640584530dca 0x40c0f680530e7a) (w 0x1f7239ec1790022 0x5e40c5873d126e 0x40c0e581c90e02 0x9bc309809d0202)) (q (w 0x183400886150192 0x1d3c3fd473d819e 0xeac008810308a6 0x2c244b587dd882e) (w 0x1854137873d001a 0x40406780c90c1a 0x173409c473d813a 0x24d40e384f10316))) (q (q (w 0x40426f87dc9017 0x2c24067896b013a 0x6d430347dd801a 0xa1c10186910272) (w 0x9bc40581c300ca 0x137c45287dd08d6 0x340a48b0912d6 0x40406780c902ae)) (q (w 0x1f52032c73d013a 0xeac12c414997ae 0x1f4c3ef84530e9e 0x52600881490faa) (w 0x137c20783ab1199 0x271426586d10292 0x1cf400880650e02 0x40408180cf0192)))) (q (q (q (w 0x318c3e94065813a 0x2f5c4c241498fae 0xa1e452896a8387 0x137e008847d10c9) (w 0x11f414a85310505 0x14c64a787388507 0x124c05b8053003d 0x72400785090602)) (q (w 0x55c1718a4b0202 0x22b43e7401f813a 0x13342738bd480a7 0x443f487eb016f) (w 0x1f3c0f1877e8603 0x143c5b741e38fb2 0x188c33181448927 0x1eac0fb826c899b))) (q (q (w 0x1f6461e87aa8cc7 0x7dc0dc46918fae 0x1f7649f89c08e7b 0x762405c2bb188d) (w 0x48c63f4865890a 0x237e01e8c30915b 0xe92370c6e11569 0xb0437a84370c1e)) (q (w 0xbde43b82f7067a 0x2c419ecaf509c5 0x7600e8adb00e6 0x118a058c1ef1381) (w 0xc2435543a58756 0x23a625082f888c7 0xfea1a7c399069d 0x51411a48ed86fa))))) (q (q (q (q (w 0x23c63088a2691df 0x2c2075c01101d5 0x86c30340b18b5e 0x19b41d982ce8437) (w 0x95c22e48f78b56 0x21437088051006 0x24062728a308dc3 0x2032481c3b30d49)) (q (w 0x13bc4e4490797ea 0xecc19249118486 0x1c1638287de9233 0x116a2c2c0250b09) (w 0x90c00887d1019e 0x259c3f042439222 0x244623e81fe88b7 0x158401685f70649))) (q (q (w 0x116a48ec1f70766 0x2da48fc5f116ee 0x1ec53449378a96 0x24fe2208a049273) (w 0x26e2468c0a111a1 0x441224945872e 0x1f5451487de848b 0x116e22d87be9297)) (q (w 0x253e005846706d1 0x2c1b483090665 0x253c3e980110756 0x253e03d8a4e8667) (w 0xd9a4acca5d0f25 0x179c3f0496598ea 0x1f543ec87db0f7e 0x50c3eb45e78efe)))) (q (q (q (w 0x1e603c87a692cf 0x21ba4b8c1ef1075 0x262203c4070876 0x125615f8495079a) (w 0x1f42042c0850859 0x13941e8442d90f2 0x27741a5497d8a6a 0x1b4426383730e9e)) (q (w 0x2e5412344cb8996 0x31524cdc13704c6 0x245a4d3c9e70666 0x129a2c5cad90b16) (w 0x1632253c4a10d1e 0x21f452d415182a2 0x21ba43ec9a705ba 0x183417c486f85be))) (q (q (w 0x8e44ce81389373 0x128447481910b9a 0x22d625088b491d3 0x99e4cd82670271) (w 0xaf44cdc3c90b41 0x185422685d51612 0x18442c684a10c2e 0x4cc0068b7a857b)) (q (w 0x185c226c4a10ae2 0x128415e83410776 0xf221a0c6110c2a 0xaf430a85a105c6) (w 0xb844f143bb8c22 0xaf425083bb057e 0xafc30b86aa857b 0xd0415e853d0c22))))))))) (q (q (q (q (q (q (q (q (w 0x3dc60542bd8776 0xeee03e86288683 0x14b400888270971 0xaa45eb88388a7b) (w 0x78c3f0831108aa 0x78e1a9852d0306 0xaa602f81b103cd 0x6f4154813302d9)) (q (w 0x5b630b81290056 0x5b403b84a300bd 0xafc0de81290c2e 0x43a640778056) (w 0x1e9c2cf80590142 0x2e940a6816b02e2 0xa6c14f86fb0272 0x32439080e501da))) (q (q (w 0xb0c1d5841081cb 0x1422076c4fb0b36 0x28d400489870a3e 0x138a0b6c9b305c6) (w 0xab41604171891a 0xaa62188452853f 0x1da43a9810b0f25 0xb7435087d08217)) (q (w 0x2e140f544a38586 0x2cca0f5c7d50fa6 0x7ac08183430202 0x17542af85c70612) (w 0x17a42ea860f057a 0x105400283ab078e 0x105c46385a70b1a 0x7ae51a82e307d2)))) (q (q (q (w 0xd2a1f4c03f0c35 0xb0c48544fb936a 0x7bc2d783d08abf 0x106c4af84048b8f) (w 0x1d522eac3b3084a 0xa5445b45e98022 0x1a2c2d546ab890a 0x114c1b9803d0df7)) (q (w 0x12da305c0110c16 0x4426185ab05d6 0x130e5828a1c896f 0x7ac00482e30b19) (w 0x1d5600889508e9b 0xe5600883950d59 0x4436a82310801 0x114e00884528d5b))) (q (q (w 0x9da45bc3ab1411 0x21239ac5c50e6a 0x3ba4a8c0110286 0x4425240ef872e) (w 0x70600881c0894b 0x8ea11bc011046d 0x4411a423b8022 0x8f6008823c846b)) (q (w 0x1172467c011119d 0x44471445d8022 0x1276008849c91c7 0x191224fc011093d) (w 0x4439d46458022 0x12a600884a88e77 0x1d124a4c0111291 0x4432047458022))))) (q (q (q (q (w 0x1b5600886d48c83 0x1b9236fc0110dbd 0x4425946e58022 0x249e00889268967) (w 0x1cc24c3c0111629 0x4442a47318022 0x2176008885c90ab 0x217a256c0110959)) (q (w 0x44435485f8022 0x21b6008886c90d7 0x22a2440c0111101 0x4447348a98022) (w 0x220e008888291cf 0x268a4cec01117e5 0x443a749a38022 0x26d60088c908e9f))) (q (q (w 0x5da016c0110059 0x4436041778022 0x1aee00886ba8d83 0x12e219fc011067d) (w 0x441f644b98022 0x1a16008868487db 0x251a1fac01107e9 0x4419249478022)) (q (w 0x26be00889ae864b 0x281a321c0110c85 0x441c249cf8022 0x274e0088a8a870b) (w 0x452041c0110105 0x441d041158022 0x27660088a848743 0x168a22cc01108b1)))) (q (q (q (w 0x440f845a38022 0x1d7e008875e83e3 0x1b3a169c01105a5 0x4415b46cf8022) (w 0x134e00884d2856f 0x21924a5c0111295 0x4416b48658022 0x14e008805285af)) (q (w 0x76249bc011126d 0x4429041d98022 0x2de00880b68a43 0x1c123eec0110fb9) (w 0x4447747058022 0x1b8600886e091df 0x21248ec0111239 0x4426540858022))) (q (q (w 0xaa600882a88997 0x8da008c0111231 0x2c424e491983de 0x4dc0d940b1894a) (w 0x90e03282428367 0x1eaa294c5290ad5 0x1a622b5c7bf0ac2 0x1e92324c08d0c92)) (q (w 0x1dee3cd877b1266 0xd0a4f0c08d149d 0x68433549e78026 0x27b618887250a66) (w 0x14a24fcc9290f4d 0x64c30981330cba 0xaec1c58bdf1192 0x13e42be42bb863e)))))) (q (q (q (q (q (w 0xe2e532885d0e0e 0x21b2294c6ef0f4d 0x1040b748c98852 0x71652381c493f7) (w 0x243a500c16b0271 0x54c380824b02a6 0x1da405286ba921f 0x43e7816f0fae)) (q (w 0x25403d81bd0fa2 0x2112487c90f0142 0x281e1fe8a058d86 0x214c4dd85af0749) (w 0x214e18a8aa8874b 0x3ee14980fb0bfd 0x1dba265c4cb13a5 0xa9407a4a098942))) (q (q (w 0x7bc4074a158052 0x28bc0818370901f 0x2ccc36384c11666 0x19fc51e43718982) (w 0x286645d84ae942f 0x165a50ec07b0821 0x267c37d44f989f2 0x1e9a37dc8bb007a)) (q (w 0x1f43134935926a 0xbd617a87a680fb 0x189250fc61b0b55 0xf4345860b0856) (w 0x25c00982208c17 0x28a603982c0944b 0x27021b8c1e106e1 0x1e9a10cc2230432)))) (q (q (q (w 0x95c22e4223911a 0x1a523e5c7cb0f9a 0xa0439b817b0302 0x271a39bca3d0c66) (w 0x187c3514a2f8942 0x31f4639840e8d47 0x11745d58abc946f 0x7bc50b82349473)) (q (w 0x291e03d823a948b 0x29461ef8bd30b2d 0x101e43c8407134d 0x6622280970031) (w 0x1052529cbc30261 0x162452c413114a 0x27e202cc0610692 0x25ec387810b00ee))) (q (q (w 0x3344b586f50882 0x1861e3860102e6 0x1eb459989e71099 0x1804081887700c2) (w 0x11143d640618dea 0x1bd403088671492 0x2922030c60102e6 0x18043d68c8b055a)) (q (w 0xb6c04b8aca80ef 0x1dc2468635020a 0x307c4bd40778c02 0x110408286358216) (w 0x1804081807709c6 0x1eac39387ca93cf 0x5e406680030bfa 0x17c0d981e70396))))) (q (q (q (q (w 0xac4f38015000a 0x10dc4bd81050216 0x138c20b84410ed2 0x40c30886170c2a) (w 0x18603b80610c02 0x322c0818c1f1099 0x1843d68b330026 0xb6c48d40778c02)) (q (w 0xac01482c10272 0x314039805b0053 0x4c03b8a25017e 0x1eb46458b33012e) (w 0x16e300810300c2 0x2ccc27182ad15b5 0x1863008103084e 0x42c271872b15b5))) (q (q (w 0x180408180610f5a 0x1c5427082fa80c3 0x2b6c16d8017060e 0x1eb408584e30932) (w 0x5e02d86010206 0x138c56d80f30031 0x2fc03980288033 0x2ccc0098a25018a)) (q (w 0x18400b80970032 0x28da00bc6010206 0x41408380970026 0x5e3008103002e) (w 0x322c5998013183d 0x18040818441109a 0x18d400b4019802e 0x6408281030f5a)))) (q (q (q (w 0x15b41a840298c02 0x79c06b87010656 0x54002805f0366 0xac30b87150052) (w 0x184421b897b10ce 0x643d681050216 0x1804081805b002e 0x42c5658b32802b)) (q (w 0x5e00180070c02 0x4c3d6897915e9 0x18040038003002e 0x1b444664003802a) (w 0x28d427989e3108a 0x17ca00bc9b30756 0x9f43e987d9104e 0x16c43ef401989de))) (q (q (w 0x6412084e50dbe 0xf0c1f381b7002e 0x1f844d983ab0782 0x2b6c21b86110f9e) (w 0x2bd41cd83970746 0x4140858615073e 0x5e00a86010206 0x7240e5816b1875)) (q (w 0x2b2c006870d0033 0x2bd42048221018a 0x110404b80bf00e6 0x5c00a80030206) (w 0x25c2208a370c02 0x5e0018103002e 0x12ac295824d04e1 0x304a014c6070c1a))))))) (q (q (q (q (q (q (w 0x1f6401487e10e62 0x2eec61d81b10ace 0x640e6816b0f4e 0xd0c006834700b2) (w 0x26cc20982c1092a 0x1b1c44387cf055a 0x289406280bf00e6 0xc00a836b0206)) (q (w 0x1eb404b8b331916 0xbda014c601002e 0x4e406b82650ad6 0x3d4147821f0546) (w 0x322c08180b3142a 0x21341a48887105a 0x2ccc21d86c70c32 0x1eb40148447002a))) (q (q (w 0x16202dc0170c02 0x3a030cb330206 0xa9409c806102ca 0x1c459986c70c32) (w 0x1eb46458103017a 0x1f5c0d587da80c3 0x16bc25585051566 0x2f403880610c0e)) (q (w 0xc081840300b6 0x20b420b80971916 0x186442683470fbe 0x54599843b0d8e) (w 0x18043d68029088e 0x211c3ed405b802e 0x105c1b586070b5e 0x111c30c83470fbe)))) (q (q (q (w 0xc02c81cd105a 0xb8c3eb8103109a 0x1b1c04b805b082a 0x2ccc3d680290876) (w 0x16e00a8601002e 0x1c409c81dd1815 0x322c3d68103017a 0x87c50040619666)) (q (w 0x16402d82a500c2 0x322c00181030c32 0x221c3638447012e 0xa44268b330876) (w 0x5430080170f5a 0x5622d85608007 0x1e9a00bc417134d 0x7643f0402995c2))) (q (q (w 0x1663df877f0fbe 0x192a02dcae90f4d 0x180c3d3406182b6 0x2ce0f087a680ef) (w 0x2312079c9fb0f9d 0x256c20a40f5823a 0x23ec25441658826 0x68c2ff416b93b2)) (q (w 0x15ec2be8131098e 0x16ec5208ac30d2e 0xe0436581768347 0x95412885dd0346) (w 0x12c447287070e46 0x68e21086d314ca 0x6ce48b82e1159d 0x4020dbc4a306cd))))) (q (q (q (q (w 0x27fc3a741c98666 0x182c52741cb949e 0xa4c2ac82b883b3 0x79e12f864b0d06) (w 0x79e0f382130429 0xebc2db84190b31 0x87e2108452842b 0x9ca120c9191381)) (q (w 0x84424e425f878e 0x84634b871d0b82 0x702138c1f70479 0x13420afc15f02b6) (w 0x1e9a139c08907ee 0x62c3d342a59762 0x76e0ed87a68317 0x1f4a0a5c14b0f4d))) (q (q (w 0x25643ea42ad805a 0xa1614287a68573 0xc642280310161 0x191a16dc8e90f4d) (w 0x23da17bc3b308e2 0x26943618a6305d2 0x1e62174c84508a6 0x1e5c3ce87950e8a)) (q (w 0xdcc4a084d885f7 0x235435785ad08fe 0x12a41588453134a 0xdcc46f89ba860f) (w 0x269446a86af0b5a 0xb2c25482b108a6 0xd0e47187788657 0x514332803d0c3d)))) (q (q (q (w 0x7dc55e823d04aa 0x10721a3ca3d0cfe 0x215c592434991aa 0x9c21a8c50d0bc6) (w 0x16b425f4271811a 0xdce50683770596 0x204a1cdc42111c5 0x136a1d1c7e911ce)) (q (w 0xdcc2d68a57062a 0xc5650682cb13aa 0x1ef21d7c3811349 0x1a6433c43e78d32) (w 0x100e210886a87ef 0x10263da886b0f75 0x1f6c213c50f0345 0x206c1bb86848877))) (q (q (w 0x1fbc401881f102a 0x12ae64a877a892b 0x1fba25fc08d0f55 0x13b2263ca0d10b2) (w 0x71c3d344d990fe 0x1b941ab834a838f 0x141634584b689c3 0x1f42295c03d0d15)) (q (w 0x156603d808d03d6 0xd4200bc0170fa1 0x2c6c54184170276 0x1a2c3114351934e) (w 0x15b605088788acf 0x105c21089a70fa1 0x35e07b80d68b33 0x10b603d808d0859)))))) (q (q (q (q (q (w 0x22545188a29018d 0x21d22dbc8c70942 0xf8a2f9c4a31136 0xc921b6c36d0906) (w 0x111416c840b0756 0x16c4010877f1492 0x1eac0fb860f0fc2 0x2ed414f40218f7e)) (q (w 0x1f842d8868902f2 0x8423483c10c1e 0x1eac0fb87df01ae 0x27843e840218f7e) (w 0x1eac15c8021053f 0x1f5407b8c490566 0xa7c426816c8043 0x312415987ab0572))) (q (q (w 0x35c07b80210642 0x5bc25f83948043 0x129c3e884211892 0x1f543ef80d70042) (w 0x25c51a40218f9e 0x105c21887d10ed2 0x11ec3ef88e71296 0x1f3c01087db0faa)) (q (w 0x5b64a587d08043 0xb66010856d0001 0x23432289b70979 0xae420387d10842) (w 0x1f7c07b82d90f56 0x35c01083230faa 0x11340998b7e8043 0xc840ac858d16f6)))) (q (q (q (w 0x4ce45a84a1150e 0x23fa15cc3c51411 0x1f842d8859709ca 0x8425482750c22) (w 0x1efc3d581f70fbe 0x1e9c15987ab053e 0x17ac46142d99892 0x16841d582451816)) (q (w 0x185c2ac87d10c22 0x3cc3d585db0572 0x35c01082d90942 0x8606b8aa701ee) (w 0x6a16ac2d51701 0x21c41e583330026 0x6e19182d51492 0x4cc0ac89950b6d))) (q (q (w 0x2dac05f42d98942 0x1cc063801305ca 0x22cc271839f15ea 0x184409940bf891a) (w 0x4ce59c82b2818f 0xedc1a342e581ee 0xacc3d5808d15da 0x1f3c42286c31892)) (q (w 0x1f5421087bf09ee 0x843ef80030fa2 0xc08180d70036 0x8459987ad01a2) (w 0x29e409c401b81ee 0x53e0a78b65169a 0x53c3d58bfd1411 0x40c29388450d86))))) (q (q (q (q (w 0x1f7c00187d10842 0x6c06887d50026 0x843d68b3301ae 0x2814576414f81ee) (w 0xb643d58a090756 0x34408180d7029e 0x1f5421080f70f5a 0x1f7c01080030fa2)) (q (w 0x24041d3401b8036 0x22cc2d884e30b2e 0x19f409d87e1017e 0x2340fb82710c22) (w 0x19ec13a82e50f56 0x1f7c3df81030952 0x34424686170fa2 0x8400185cf01ee))) (q (q (w 0x35c553801b01ae 0x169c5598a3e817f 0xeac12282c31186 0x40c06384bf1412) (w 0x128430b80030fa2 0x34400d848d017e 0x2a9c06b80f70042 0x131c40f401b81ae)) (q (w 0x299c2d6402190b2 0x10ac21940bf8676 0x31e1b6899f0d3e 0x177c592815d11dd) (w 0x6e40638667179a 0x2d3c0fb85b11262 0x12a433d82e50f56 0x299436c87230e66)))) (q (q (q (w 0x1efc3ef87d90f9e 0x117a0a7c4f70036 0x2fc0aec6250a56 0x1f6c4738a0d0856) (w 0x267c17287ab029e 0x1f543ef87bf09de 0x299438386d90f9e 0x6c42286b10c62)) (q (w 0xedc39e8346817f 0x2114361808d15da 0x1eaa0a7c0030fa2 0x1f44210814f0266) (w 0x1f543e780bf0006 0x3dc3df87df0fb2 0x2aaa05fc01b09ee 0xdac4b6413389de))) (q (q (w 0x105c63f89a5109a 0x6da0a7c9a706a2 0x1f444a5842106d6 0x6c27780d7029e) (w 0x1f543ef87bf017e 0x6c05f81330f56 0x53e1cc89168267 0x2fc07b81331666)) (q (w 0x6de3c380008267 0x2c0413842b389de 0x19fc15987ab0946 0x1e1c3e88a3d0842) (w 0x1efc3ef87d50266 0x2fe00d84ef017e 0x4ce1e380a11311 0x24c42a985af12f9)))))))) (q (q (q (q (q (q (q (w 0x16bc12042b382fe 0x105c4c485e100f6 0x2120c9a7078e 0x2fc099c0f30266) (w 0x21c31442d981ae 0x28b40ae42e5949e 0x1f6c4738a0d0856 0xb9406387e10c1e)) (q (w 0x1efc2ed84e510a6 0x211431887ab0fb2 0x1f3c4cf86d30dfa 0xe521a3ca650db2) (w 0xd1c3e88421011a 0xfea1a3c7cf0f56 0x299436c846b06b2 0xdc449043518d42))) (q (q (w 0x2ccc3e783511122 0xc3e884210f56 0x2fc07b82d9068e 0x1f7c3ea80d70036) (w 0x13944c0848686a3 0x11a43b7832d0612 0x1cec23583d3064e 0xeac16283510fb6)) (q (w 0x4242108aed0d42 0x1bf41a380030fa2 0x1f3c42286d30d86 0x1f7c06b80bf08aa) (w 0x1eac3ea801b0fb2 0x253c20a410985b2 0xa7c16ec2dd078e 0x42416c87ab017e)))) (q (q (q (w 0x139425c432781ae 0x146c2a4821a868f 0x139429c85331142 0x125c23485f30612) (w 0x1b4c37e87d901ae 0x21143618aed0756 0xc3e88421029e 0x2ccc3d587df0faa)) (q (w 0xb6408483271916 0x86e07b801b017e 0x175c4988a530bf1 0x1f842a581a311ea) (w 0x9440a787db0436 0x2bb41d580b104aa 0x1a8438387330d86 0x1efc05f8a65108a))) (q (q (w 0x2ccc084801b0fb2 0x1f7c3ea842101ee 0xc9c00187d1011a 0x185c05fc2d90f56) (w 0x122c21e88248213 0x4240db41a38912 0x4cc079801b09de 0x110441940f381ae)) (q (w 0x1da409587528267 0x1dfa0dbc6f7006e 0x75a0dbc1b7024e 0xdbc33a857f006e) (w 0x75e12a8bcd0cb2 0x277c03d84171741 0xeac0eb8abd08ba 0x1874148829307a6))))) (q (q (q (q (w 0x1c140f8854b1416 0x2fc0fb86110fc2 0x1f3c3ec87df0f7e 0x299439987070f56) (w 0x6c25482750cf6 0x42608487db01e6 0x75e3d586a9149d 0x1ec04681330fa1)) (q (w 0x1eac08481d7149e 0x42607980bf01ae 0x269c0d18c7710ed 0x68e4e487a68267) (w 0x42427781f70372 0x1eac00d87d90f7e 0x4cc14f421b81e6 0x35c08487ab0436))) (q (q (w 0x2512084c0f3017e 0x13341384133882e 0x12a424e867b04aa 0x7dc0f882910526) (w 0x1f643f087db0e0a 0x184430b87bf0fbe 0x23405f801b09ee 0x4243d580030fa2)) (q (w 0x139446e421b81e6 0xb0c1d58ab308d2 0xb6620b86a115da 0x223444881a70f9d) (w 0x1bfc36182d909c6 0x7c43a088450f4e 0x1efc3ec87e10fb6 0x5cc24686170c22)))) (q (q (q (w 0xc3e887ab0436 0x2fc07981090206 0x2fe07b80d70036 0x2b9206bc3850ff5) (w 0xb403f80890662 0x1c1c2158ab081e7 0x267c215855c8213 0x69e1bb88e7141a)) (q (w 0x23445408a990fa1 0x1bba10dc4f318b2 0x156a0f0c7a703c2 0x1c44471842b085e) (w 0xb66532873308e2 0x5fe0bf85530a69 0x15ea193c511178d 0x972198ca230a9a))) (q (q (w 0x9c0ce8a4f0ace 0x1ca40b18533016e 0x4c212ec2130952 0x9c0ce8a4f00fa) (w 0x58c29980b704ba 0x9e10984a90e52 0x26942bd833b17b1 0xd9c1b5894b0dca)) (q (w 0x1f6c287832f0586 0x299438387d70fbe 0x1f3c3ea84a90e52 0x1f4c2c984d480fb) (w 0x150c184832302f2 0x211436887bf0a82 0xb0c0df890a816f 0x2d242bd836b06ce)))))) (q (q (q (q (q (w 0x1f3c03e80b70a92 0x143c27987d5034e 0x1b643eb87df0fb6 0x12a43948a650e0e) (w 0x25d429680bf169e 0x10ac0ae87aa82c7 0x239c4cf87a711a2 0x3dc3e78b391872)) (q (w 0x2a2429e415d8f7e 0x84c0c189f88427 0xcc436c87bf02ba 0x299438386d30dfa) (w 0x13f409d832f0586 0x1ca43eb87db0a1e 0x18c441387d90952 0x2d3c0b18839108a))) (q (q (w 0x57605f87df0fc2 0x2e8c3e78a210865 0x1a40fb87ab0436 0x1efc36f85970756) (w 0x9d453286d90b62 0x286a0b1c07b0952 0x56c3d584ff0586 0x2f1c3b48131179a)) (q (w 0x10bc21887d11786 0x177c2ee84170842 0x120c23f82930e5e 0x1efc36085fb114e) (w 0x299439987230b62 0x18a2109c4a90e52 0x31c01e821b83f2 0x2dc0bc87cf09aa)))) (q (q (q (w 0x58c10985490a86 0x13cc16c87d3149e 0x5742d887d70f7e 0x2fc53286d90fbe) (w 0x58e5a585730a5a 0x1eac46889830681 0x1f442ab869f179a 0x84c520842b085e)) (q (w 0x1ebc28787070bca 0x6ac20b8a650e46 0x16c405f87d70fb6 0x2e8212ec7df02ba) (w 0xf343a9803701e6 0x3040628073003a 0x1f4c2c8877f1162 0x1b4453287330f7e))) (q (q (w 0x21143ea8a3d0c66 0x31200eca4f00f6 0x1d4c09580738026 0x2a02060c7cf006e) (w 0x7406089ef0712 0x293c03d80a70ed2 0x105c127825d0faa 0x58c3ed81ab0f5e)) (q (w 0x17c43eb84f30a5a 0x1c8c3ef815d0b62 0x1cba00ec0bf14ca 0x2e8c0d785dd08fe) (w 0x84c2a88a4f00f6 0x24c439186d90fae 0x7cc53287330b62 0x1f645a583ab0f7e))))) (q (q (q (q (w 0x7413688270dbe 0x2fc3ef815d0b62 0x1ebc2a580268183 0x1f6406087db0e0a) (w 0x1c8c37e801d104e 0x2fc3eb8a650da6 0x1f7c0ae85b10be2 0x92c1008018803b)) (q (w 0x1e9c05081531662 0x1fd40a98018804f 0x304100824c8183 0x80450940c182a6) (w 0x108420487b881e7 0x105c127886c82a7 0x5761e3883312d2 0x1bd209fc3c7027d))) (q (q (w 0x216a0b1c5ed082e 0x243c3d341f39062 0x72a109c0410403 0x97623888e3082e) (w 0x5960b288d712c1 0x1f3c42286d109c1 0x16ec2178a028677 0xb64471885f0e9e)) (q (w 0xd06238820b07ea 0x11c403189cb0d39 0x1f4c1a087be80c7 0x2d3c5a585730a5a) (w 0x16aa1a0c01d0fbe 0x10bc27681cb0cbe 0x21ac03e87d1082e 0x1f7c00e81a70806)))) (q (q (q (w 0x1f6c29687d30fae 0xd0453287070db2 0xc6203ec7d5017e 0x262c506842f0856) (w 0x217c03e847111c6 0x1f6c29687df0faa 0x1b4453286d90fa6 0xcf203ec341108a)) (q (w 0x6dc22088d70132 0x1eac04686a90fa2 0x3dc3e78c170426 0x18c43df820b00f6) (w 0x1f600e807d108a 0x26603d8ad30001 0x1eac0468ad30fa1 0x82c03d807d0132))) (q (q (w 0x1a450f407d8f7e 0x233419d803d133e 0x1b643e9820b0f9e 0x26642286d114ca) (w 0x10bc2158a030e9d 0x1f844ce847107ea 0x6de3e9885f0416 0x1eac1d589d70d15)) (q (w 0x10ac4c1876f0c4a 0x21ac3e88417085e 0x17c430787db0806 0x7442f8099036e) (w 0x1f6427887d70fbe 0x1b443df87d30416 0x26605f807d108a 0xef4342836f0259))))))) (q (q (q (w 0x1a41e986290d72 0x1f3c4668985007a 0x1efc3e9820b0fb2 0x1f42096c8450da2) (w 0xac467832915fe 0x4a4077805f0ed2 0xdac0e6804f0ea6 0x152c320877f1692)) (q (w 0x143c30887e10506 0x1f5409686170fb6 0x18c436886330132 0x211451e87070e66) (w 0x1f4c03e87d914ca 0x1f5c3ef87bf003a 0x31c3f0402b817e 0x3043d5860f05ca))) (q (q (w 0x10403d87a7007a 0x1f7c53286d9149e 0x17e3e787d5003a 0x1b9203ec39d02c5) (w 0x26653288e70212 0x1f42060c4210d79 0x1f6c23d80c100fa 0x1efc00e87cf00be)) (w 0x17e3ea802b0fbe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362992823),(1,1761313),(8,522480784801194034),(10,9297996768449929895991),(11,127007485272150),(12,101716906598566),(13,1117021915707818015),(14,1116994969887047711),(15,127008022847647),(16,871584749913088770774127009824),(19,118209781841966),(20,132502560841774),(21,1117012566837821471),(22,63228093358167),(24,36574212297355938035589142),(25,1504317188130594886),(41,927794855726546961),(44,9298276008122253205596),(45,132502292406318),(47,9150593980138648764447),(48,4427475311459307937816),(49,512544958775088601273431482390),(50,118210050777247),(54,1974392),(55,10183021592041931055122),(57,7969822190145161576593),(58,71032472535644281364529266),(59,98967925956654),(60,120410416078894),(62,66196621237325128859770912),(63,1558308699096408138),(65,62129386946608),(66,11437526309087280939033),(76,2515318406498379772376978660384800),(82,5973401625),(85,9150638968851158327395),(86,121510666289355),(87,129208119910446),(88,63473070155292609173970966),(89,132503030603822),(90,102816619053134),(91,71335294344905092519321699),(93,136901614207129),(95,136354945515551),(96,4464548962835691429920),(97,111230030490288337657135151),(99,123323420671536547729367072),(107,8634085152673193787484),(111,100065759387671),(112,1558298803491717149),(114,842273747042017394),(115,1695927),(116,57128534099272615930806408),(117,157232310509590),(118,61484056442545548688442607980019204146),(120,1540279456911474758),(121,824258247879999602),(122,118208171581585),(125,14020939695027904798765),(126,1585320401054597152),(127,1058459723630903455),(130,86871888822305),(131,86871888756769),(133,86871620321313),(134,12987588814957059964960),(136,1974481),(137,123155772473377),(138,436897547668365329),(152,222104838832168),(153,8302025738897042055257),(154,131953543487632),(159,986406529787158642),(163,309521584070549423609117614102),(164,109416273159295822887477290),(165,1121523314097201198),(167,132506654990481),(168,1058472919314014322),(169,337599989490849359727203834295085353582624),(174,542282723721984784173863149671),(175,1360118426701742121),(177,871575984278145038657843224608),(178,7933032308978427805810),(181,2454453844411180794473893188698150),(182,1117015867252146208),(183,15503646766),(184,8302021240248908120221),(185,86871888511009),(186,136355549880457),(187,544988887400505424),(191,13356005718149585920045),(194,3947837444795876573202),(197,102815948431406),(202,8633923006042299809964),(209,127008761307182),(211,61151627521332319459823603763085172768),(212,128452353101016640017219596),(213,544999334170386520),(214,12685009069),(215,1585320401323098144),(217,1053969321029132433),(220,58827831918639),(221,111834272426527470155358258),(223,401447),(224,1360113478899417126),(225,104580126879701933228777551),(226,76171182131347187582714022),(227,11812552750),(228,116012369576095),(233,111225640025575111036100625),(234,12282224673),(235,100065758937119),(236,2454411749915450809180565459435551),(237,1085470326815825966),(240,132503433257006),(241,5755866086190589894703),(242,11142297321521979711530),(243,63140865398117378243453527212329074712),(244,127008760971335),(245,1058472920454709362),(248,37783101309035419481268255),(249,871580820129416288927610495008),(253,9150593952648576835612),(254,34456525915544702910005266),(255,1558308699163549783),(256,15772082222),(257,102816485367922),(258,102816619585650),(260,6936818044912748806259),(264,2515308503279485165888258095636502),(265,129204897832991),(266,37783175050991113221849110),(268,115461137539186),(269,1842035473472970762),(270,1117015867252736089),(271,544988887400505376),(272,7969808679346279465096),(273,1117024664487059502),(274,75264635128894884081279129),(279,113813010776223),(281,8338910223695779127410),(282,1396146674501828646),(283,1396146674501828630),(284,1139539913509134509),(285,1396146674501730326),(286,1396146124410372118),(287,138546586230899),(288,62480003920862672815812206777862651959),(289,1040434330005135475),(290,47834259308566),(291,1121499123901980838),(300,115456841883737),(301,59489078611643519304379446552884011050),(302,7932662954980949622815),(303,9298276030116714438770),(304,132506655146159),(307,136901748514988),(309,104584701379487241093767187),(310,1053968764427460658),(311,1135030266030686301),(312,93695994163116321102151711),(313,1012735900725291188677219966999),(314,3449203),(318,15503999127),(319,1414163272303001642),(320,172627352576050),(321,940939013525403961419945697309),(322,1117024664487215150),(323,981904030208155763),(324,103916399624367),(332,76171182126839191989338268),(335,117651435421727),(336,563012631691485213),(338,129205167005742),(339,7895918098815776399390),(340,544988887400054809),(341,126037084298727963754987549),(342,119854485700695),(343,2066283055127843823638),(344,424),(345,940943844211168035737010921517),(347,4612231017210795745367),(348,71032915284526946693070962),(349,72846451569883784362279086),(350,1058472921126355058),(355,67797402372312750923445173886997069834),(359,846849518089030855946956030024),(360,827042477460455760500823244872),(361,563013732679770189),(362,1040445326933696657),(363,4464621029226963460152),(364,309521584107537497796823965728),(365,8855495628299160141870),(366,69823546725036846611693599),(370,1842002486312034314),(372,284757040223115862520848039968),(378,129204227285038),(379,2535585955985303265378411156332566),(380,9298240006267967332527),(381,569518312424578215683681878046),(382,1837521980254511180),(383,1117024664621293736),(384,70730646877534465519370282),(385,846820507706706249576388157522),(386,1017933926738837618),(387,2535583480105187805648709883576352),(394,263428914408203592401049964223101294572569326965227551),(397,111829881547431942942285874),(398,1040451924875534450),(402,63779392602162),(403,1010270297844469834767580012637),(405,284757342454557254828966543391),(407,13208949747138566045766),(408,111234531356220838533414989),(409,14161666199),(412,123705729720470),(413,927794855727030304),(415,4243233072146943696927),(417,76167934882819243250024472),(418,8634058098081557733406),(419,124801751007274),(420,15533140412437671641110),(421,190221686366282),(422,1040449725651345608),(423,1085481321462358161),(430,1504246261309063238),(431,6752305564330484818070),(433,8080606258271784132774),(438,12987070831176561827872),(439,1837530776011939919),(441,32156849903345165088026223914710504380701331423263),(442,12986944724889504055321),(451,29017319088589939268976656),(453,34156139364758386114945066),(454,100617260679327),(455,8302025738900263403673),(456,16174932169),(457,106390084357094681826557981),(461,4612231007314721300512),(462,353),(464,409868250168680467),(465,72544035606949261717733408),(466,62480652945560966867165760774480781391),(468,8855446083207043825808),(471,508960090112991264),(477,1841989291702673418),(479,1010262439420710375717817466898),(481,118211795902578),(482,120410819158130),(483,120410953375858),(487,136905640812658),(488,134155586650226),(494,3579078221850168524829),(495,11437526291494759424041),(496,103367622153040725921095702),(498,124259109585010),(499,86447494081182443346591775),(500,213860313587730),(501,124259378307186),(502,486447589735653418),(503,73752592536779443454320793),(504,7674777828170389708831),(506,4612122917624860639263),(507,57494912166266088324436146942078353439),(509,1585320401323098192),(510,1540279456911474710),(511,1540279456911376406),(512,1540278906820018198),(513,307045703955184262902547406880),(514,190221619183690),(515,127008023109785),(516,41210733274188887150868609200074178592),(518,129205972459695),(526,12618554848791562485782),(531,309521583996816496009446613025),(534,1040445317067300887),(538,36271058496239748084465688),(541,594249002253421479044772716577),(543,284755528881373903497283764246),(545,9187460451637516640371),(551,11476107323),(552,1117015867454570701),(553,53332488683552),(556,4612194978516896579613),(557,138550948626493),(558,563016481593032760),(560,614090803521236687583271387168),(561,76171182131349938307481675),(569,12618117929805699014681),(571,12987070831177367224352),(573,131955220553809),(579,37480131907821365445066780),(583,139103053766856),(585,108203325485551235583762470),(586,5030631863655118179298559530901591),(589,972895731106177048),(590,30790016974870),(591,544983387359035417),(592,129208120270962),(593,8523328116583991533599),(594,66528238829624),(596,420),(597,5111761499046524597998770563842078),(598,563013731606028348),(599,7140032177226189398194071995605024),(600,66527433523256),(601,3579082725447983947798),(602,56831271426894235342291427456484769871),(603,117269752542751101043810383),(604,58830449360938),(605,194075815280699),(607,100061396852759),(609,1040449724912812182),(613,37783396411922196894179361),(615,827043686533867342118183862342),(616,15090940898555722252306),(617,4612231017211802509372),(620,513468638280433674),(621,378344154972962826),(622,6774587279018832520536411041497158),(623,563008783400951837),(631,15705333875),(633,15436898419),(634,134705409581170),(636,111829918476949987696984103),(637,12766079252987701321809),(642,17780392067639157665472765989098807306),(643,896306371617738378730550288463),(645,68723436568605),(648,13577312604388663763017),(650,8634112154473641828406),(654,931039717331005828323848421448),(656,563012083009683516),(658,127558852731055),(660,12282363950),(664,37782326473739374294351901),(668,1040451924674601105),(669,136905641074802),(670,1035891143395065898),(675,11812593833),(682,1017928977057505394),(684,8671010108833265868823),(686,61147003124512628533347499552801423432),(687,13208765039629923311654),(688,63225945612343),(692,15503581354),(693,102266796138556),(695,1117005966950203439),(706,299607786410906991185390567447),(709,132506654990511),(710,1058472919313989746),(711,131957033476273),(712,940939013525403965817992208413),(716,1040445321497026649),(718,9298276030116244635762),(719,842273746773524594),(720,76171477279255118197964914),(721,31133418933302401050091542),(722,1139534964968824946),(723,1058473471284658290),(724,1121520566459342962),(725,1747449987975569480),(726,1504253408134668358),(729,12987016787981905428497),(730,123705729687702),(731,41210936229538909918150507829535121522),(737,921139219441970303187357958226),(738,1139547610090455154),(739,124252666609715),(740,1040433780786192499),(741,9003029041347177382002),(742,1139534963089514610),(744,9298276030114096889970),(746,856691081434687506216122966034),(748,623994324019996184869802205299),(749,8338914727845095194738),(754,113643491678320666228826199),(755,623994323983093671377293148192),(756,57181517660198),(758,12987016787981637378080),(770,3383355),(772,126035128894307208792604731),(781,26105495562),(782,13651153631026661179442),(783,26373931018),(784,26642366474),(785,213308745809960),(786,213310893555784),(787,27179237386),(788,27447672842),(789,224853617901608),(790,891803995953348753),(791,3481969),(792,3514655),(793,3547451),(798,846825948315481241548315213846),(800,563012083009781840),(801,7600878292671192629279),(804,3210102802481504583711),(805,4427475311459307946008),(806,3547423),(810,3318049),(811,216057524879400),(812,218256548134952),(813,220455571390504),(814,129206173704365),(815,3187043),(816,7933045809333962793113),(817,8634112154473709068347),(819,3350823),(820,3186987),(821,2140029502325308669962),(822,3187015),(823,750222797004499309306321223690),(824,3547439),(825,1918682085339255078928),(827,7626493056676983223126425174900808),(829,3449143),(830,1116992773346967574),(831,3547447),(832,7626800098753644282063944331755574),(834,3948067152569081397327),(835,4027015218),(837,1751930493697449994),(838,13872496542762679066649),(839,1085496717980950733),(840,108207494967663784778072111),(841,3285347),(842,2176963526717732093962),(844,1288077325875019807),(845,11585118287070851620893),(847,224306009833544),(848,396364600662482975),(849,21944745994),(850,12618009843415447429145),(852,83566574952471),(853,309521584070576445756839034909),(854,6936868843000473018281953585455155),(855,3481935),(856,3514703),(857,123708951314577),(858,3357699280217553043466),(859,1121520564580032626),(861,463919145969901590),(862,436897547735752736),(863,8670987648019868377263),(865,3514711),(868,118211594281130),(870,9298276030114432434290),(871,2170460491344405912926766057537546),(872,3514715),(873,416),(874,517972787932479526),(875,1824024375511933004),(878,11208491167),(880,623996741243946144036853047321),(882,53332488618016),(883,1013423726350508177),(886,623989487689330235919275655198),(888,711617125475205175),(889,3481959),(890,120411020517490),(891,1288059732078338073),(893,71282305685716634040921000708099268631),(894,3416427),(895,3481963),(896,129205167055014),(897,477437642238214154),(898,9298276037814301646908),(900,123703447691379),(901,8855491084563197567006),(903,1058469622188793970),(904,563003285842821152),(905,7140032177226632345236223594078240),(907,139100906021032),(912,846779546565165170),(914,13355924648408021327914),(915,63225878470698),(916,3449191),(919,36573880323514957748928556),(920,563012083009585200),(922,76472896852210410891444338),(923,270248416926621736),(924,1414199006430904349),(925,508960090381549647),(926,517972784979566639),(927,1121511768487010418),(928,3473467),(929,4612194984015730008106),(930,4243215057748501389391),(931,120410483581133),(932,871584748658467005220858331168),(934,129208120172658),(935,6174761042),(936,58827899101231),(938,563003285842837578),(943,4612194984015663063088),(944,1134993977180651599),(946,911200040096166688525549699102),(947,13577920662914648899632),(949,9298275989428407902297),(950,9298212975317508284491),(951,1017928976990388338),(953,9150621011629736509529),(954,481918149437308975),(955,1117015863091470423),(957,76170591488721168286089246),(961,871575682010008341325995057232),(962,124258908258418),(963,9150666051479267893455),(967,132503701938349),(968,8670956121171934175346),(980,13355974815),(982,123155906756641),(983,13872496542763753201720),(994,8634112156672665083962),(1006,7748434218219788238904),(1014,9298240005716868702286),(1020,128657491878089),(1029,1117015867454496920),(1031,126035128894304460013535283),(1043,128658296430691),(1044,131951059410991),(1045,12322934001327489499206),(1047,9298276030114566692978),(1048,129207314800721),(1049,986407080079573106),(1050,118211191816345),(1051,13577312604388730871887),(1053,1017933376915914866),(1054,120410953343181),(1055,8634112177563386011744),(1056,129206509478033),(1057,1058472919582457970),(1058,428),(1060,1099007517198532722),(1061,4237642543515028428393852329292736487647207468),(1062,119311441690777),(1063,12282290222),(1064,7708187196958688130282974519984208),(1065,13355924648407215857675),(1066,517972787932512298),(1067,3088695),(1068,12987052816778924843040),(1070,26391433527334),(1071,53332421484576),(1072,9298167939323516395550),(1073,117581244339748101895807014),(1074,4612231017210728374301),(1076,896318592710262899),(1077,307045703955184262902547415072),(1078,544997684231733304),(1079,119311441756367),(1080,1058466873409683663),(1081,1139528917520367730),(1082,9150666051479267770566),(1083,990912328974811250),(1084,127008023109782),(1085,13825605679),(1086,136904701567183),(1088,563013732679901276),(1089,544997684231667760),(1090,886401642377635721902182555727),(1091,116562259992721),(1092,981902930159517811),(1093,8670956116773820547187),(1095,13893156945),(1097,9335110950026084720754),(1098,1058473471284396146),(1099,103366957998188231465033759),(1100,13960339527),(1102,10738720921),(1103,10738720792),(1105,123705729663121),(1106,981902929555538035),(1108,563003285641101341),(1109,10604437536),(1110,9150598470542459920441),(1111,842273747646120104),(1113,123709622419609),(1115,1666456670857748530),(1116,118208171581593),(1117,3514721),(1118,1040451924875460722),(1119,109413957820530),(1120,1121520566325100658),(1122,14429716639),(1123,1058472920589369458),(1124,4464621029226292117529),(1125,2039920),(1128,968376186748395635),(1129,8855419053355559501905),(1130,3449175),(1131,968391028141899890),(1132,1062978719843836079),(1133,9150404784419448447030),(1136,9150593984536427307062),(1137,563003285842886688),(1138,3416445),(1139,508960090113040416),(1141,118209782218911),(1142,12987016787981905887309),(1144,139098691141665),(1145,3416411),(1146,1657386792527667271),(1148,127008023118031),(1150,2941271),(1151,127008761372847),(1153,103367400765086945107173401),(1154,15100354663),(1155,9298276029017134923869),(1156,12618009843414642122777),(1157,13208413754460270542886),(1158,8633787858466026315806),(1160,12765709912188457246749),(1161,9150404781668655423511),(1162,12987016787981636984849),(1163,15503851727),(1166,4612203982418153529399),(1167,716141066268942395),(1169,234211372563578890),(1170,13208332681418425950255),(1171,4464580488031405129753),(1172,128655344132262),(1173,9150666051479267893407),(1174,132505379938511),(1175,129207314800838),(1176,14020088509751536082989),(1177,563003285104230429),(1178,129205167063086),(1179,4612203994514123972650),(1180,10670579735),(1181,11745444009),(1182,109411771653779054783848495),(1183,1013428127752511641),(1185,123157584412705),(1186,8302025743848468324497),(1187,76169927396920719559032864),(1188,481935743771099215),(1189,1117015858729320480),(1190,11409866798),(1192,93696215596118192817561625),(1193,9664323631),(1194,1013397337399746607),(1195,136351858401432),(1198,123709286916174),(1199,3357685767219580567570),(1201,1558296054712582175),(1202,8302021239699354017990),(1203,126447528566823),(1204,968389380955103382),(1205,14430126247),(1207,12987192428367037726752),(1208,1017933376915390515),(1209,623994324019996184319509495980),(1211,118761685573782),(1215,118211594543254),(1216,13356005721448725102666),(1218,1558304301117038671),(1219,747734221765796391423100370962),(1220,1040449725517127830),(1221,1558314197057232970),(1222,12986944727088460570656),(1223,13356379571894910541922),(1224,8043600154838469697559),(1225,3911061066183835009034),(1227,1139539913509298381),(1228,87421443293329),(1229,623996741871657931576532697202),(1230,1135026959375073312),(1231,12987052816778052313120),(1232,111230030490288337657126959),(1233,1080977166776893528),(1234,53332220182560),(1235,127008090284239),(1236,129205167054999),(1237,100617193595030),(1238,101716571013289),(1239,74962256262181963698995232),(1240,9298140911124588765262),(1241,14497276114),(1242,11437526317883373985814),(1244,9187559541825710022831),(1245,12618036865563303231567),(1246,9298240006267967594703),(1247,931043344219167655751412547668),(1248,134154512908402),(1249,13208413754460270772294),(1250,128657491943631),(1251,15571149026),(1253,13892198475),(1254,1058469621718966472),(1255,11437373171306787553299),(1256,100615985537169),(1257,4612231007314721300560),(1258,100949475365906288218857546),(1261,59487983428382150590640564383324520527),(1262,3357699280217754394696),(1263,11437373169657520209951),(1264,47832447057951),(1266,100616052662425),(1268,9298240006267967611082),(1269,109412398870107956041179215),(1270,7342497225312352008643822783447050),(1272,7261360160768925175141195976376392),(1273,1657454962584387664),(1274,10738720791),(1275,12282232991),(1276,128655344058414),(1278,13577366650333239771216),(1282,343),(1283,48384350765078),(1284,8671010161618616500338),(1286,12987016787981905813536),(1287,1121523315976626377),(1288,968386083359547545),(1291,311),(1292,8701777716707368020838010344628256),(1293,972895730301067417),(1294,972895731106496535),(1299,123155772538913),(1301,127008023134391),(1302,1630361895557636173),(1303,129208187412594),(1305,91277847448039477437923375),(1307,65289927079803383096459400),(1308,6288079354822128305727094372368439),(1309,129207314800711),(1310,432),(1313,13577366650333038239821),(1314,98410049232934),(1315,1396198901371297830),(1317,127008090284191),(1318,118761685901471),(1319,2147737622),(1320,4126059831970073725397927969633190445918314540),(1322,120960977551443),(1325,136903762043084),(1327,12987070831177098764368),(1330,413),(1334,106390084321065885076029457),(1336,8855364996965891448886),(1337,130306826453197),(1338,111225787599529900205940815),(1342,1040450825364340943),(1344,129207314809039),(1347,1058470170803519662),(1348,13893156939),(1350,544988887064903712),(1351,3173218325932796346439),(1353,13208413748962376736809),(1354,36272091640008665385730100),(1355,127006881923177),(1357,7707625170669437038695704552898632),(1360,10671562897),(1361,132505044304017),(1362,11437373169657520111647),(1363,129208120205519),(1372,123155973799969),(1373,351306060910428170),(1374,11437499272096421175318),(1379,1022419931562893483),(1381,1013428126947156118),(1384,14020088505352482938909),(1385,14430101654),(1387,14430101663),(1388,15503589551),(1389,123709890822301),(1391,75263159357832243644145800),(1395,13356097706),(1398,12617969311018801094687),(1400,128657491878086),(1401,8670987648019868508330),(1411,1121523865061097589),(1412,118761685827751),(1413,123155504037921),(1422,1040449725651321031),(1423,129204025663563),(1426,11437499272096421175334),(1429,11585118260682304167978),(1432,118209782366383),(1433,123155906691105),(1436,13825720367),(1438,132503232192687),(1440,213862662881379),(1443,100617260753049),(1444,13577348635934797389872),(1445,1974368),(1452,13355929156955920621615),(1455,1121523315976298665),(1456,1121524412602171542),(1465,8458388799046729633446774136520764),(1466,13356577678601401155626),(1467,10671595610),(1471,8707921672960638042284),(1476,129207314800841),(1478,123707340349585),(1479,9298240006267967209642),(1487,13208413754460270772262),(1489,945838393240854617),(1492,8265123242997524987979),(1499,1135036313881682090),(1505,1824026575072108616),(1506,13208805619304965660710),(1507,1837537373954220104),(1510,1842038771873669164),(1512,13577312604388730839117),(1515,119857237205085),(1520,128657491878055),(1521,1053962173465092266),(1524,123709756661965),(1525,109411956121223638827786285),(1526,222654258995218),(1535,11812519982),(1538,108202661326189092844003375),(1544,9664061471),(1548,2072688),(1549,927830044595920943),(1550,8043744286519219970071),(1556,128658095661223),(1557,65289853400915678606860438),(1558,111829881506892948957519927),(1559,9298212975316300472413),(1562,83571004678233),(1563,12765628837499559862301),(1564,126458200178759),(1566,108203104088588605979025455),(1576,138548934877277),(1580,8670987648569691291822),(1584,109412029908202684592807978),(1587,7626485627525184335897074103386156),(1597,15100797081),(1599,136351656902713),(1600,104581381609640746623664220),(1601,190221686366290),(1605,123155906789409),(1607,15348200029416728420384),(1609,106390785351392678063595552),(1610,8855364983771751915550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41d586490f55 0xea443b88710fa2 0xb0c03a892d110e 0x3dc191892f1502) (w 0xac00e805f01df 0x1f4410984be80bf 0x743e78a4f0e1e 0x2572084c05f0056)) (q (w 0x4a61a98a8100ea 0x7407b805f0212 0x21ac3ed405f8056 0x17c441984170c1e) (w 0x1f442018c188213 0x1f42084c5f10212 0x31c314808904be 0x1ec01e81090fc2))) (q (q (w 0xac3eb87df149e 0x299436c84f1003a 0x176a084c0bf00be 0x43d5412d827e) (w 0x1f44527808d027f 0xac08487cf025a 0x17c05f84f1003a 0x185c0ae87da8213)) (q (w 0x1f5c2ed8a4f00f6 0xe9420d836e836f 0x1f6c3f0890513fa 0xf430b86290c22) (w 0x6dc3e88a4f0112 0x1c8c38387d70f9e 0x6de42286c314ca 0x4b43e88699027d)))) (q (q (q (w 0x18c408487d5036e 0x17c27887d9108a 0x2fc00e87df0056 0x1d1413585d4803b) (w 0xae42286d10d86 0x17e1a58b1f0bfd 0x1aec084c4250d69 0x1f4420280f9007a)) (q (w 0x10944af412d8006 0x11d409684571376 0x1b44361826b08f2 0x4fe00187d1108a) (w 0xeb418586d7137d 0x2994391874f0696 0x1c6c37488450da2 0x115c4dd41b78d26))) (q (q (w 0x6dc2d6812d0dae 0x1b4436186b10dd2 0xc3e882cb108a 0xc442d6812c836f) (w 0xc3e882cb130a 0xad419a855c825b 0x82e2a68bd08397 0x1f44109c0f90d75)) (q (w 0x6dc27642b58006 0x211436886b1025a 0xc4c08482b4836f 0x1c1c00187d11486) (w 0xd2c3a7850f14ca 0xefa084c8450da2 0x100401e806b0c52 0xcc234430b8d86))))) (q (q (q (q (w 0x100420b83ab02e2 0xb2c07c848d07fe 0x1ac400187d10206 0xad2019c8450d86) (w 0x3e600187d10842 0x30620b8c4fb02ed 0x11bc3f086770a1e 0xb241d6817108e2)) (q (w 0xd243508aed0586 0x1f3c07387ab011a 0x1c8c36186d101f2 0x1f4c53288450952) (w 0x1f5421080bf0fae 0x7400187d10fbe 0x108410987d681f3 0x1f3c3e887df0faa))) (q (q (w 0x5c600e80bf0006 0x4ec0a183630f4d 0x1f443eb87bf04e2 0x7407387ab0006) (w 0x1f62109c2c3017e 0x19dc43888ed0416 0x6ac3f083d5092e 0x2a8c3ed843b0a1e)) (q (w 0xb2457683ab0426 0x1c8c361867b0586 0x12a435086d90e0e 0x1f5c0688a65108a) (w 0x1f5421080f71666 0x3e400187d10fbe 0x740b880e70f56 0x4fc08440f9817e)))) (q (q (q (w 0x1f6c197850f036e 0xac25486170e52 0x1f5c3ef87d10fa6 0xc61c87cf01f2) (w 0xcba084c0bf003a 0xcc3eb413f904e 0x34405f87cf0212 0xce07c80f7003a)) (q (w 0xdac41389f3016d 0x1f6c3f08365056e 0xc2430b8611120a 0x1f7c3e884f300fe) (w 0x1f4c01980f90fae 0x21143688a650e0e 0x2de05f801d0006 0xeac19784e50b39))) (q (q (w 0x135c24c874f1132 0x12a439487df08d6 0xdac02587668213 0xe3c4e6844909c6) (w 0x42c3a986110212 0xcc07b80d10206 0x2dc30b8a650e0e 0x2fc00e87d301f2)) (q (w 0x13941f5859c8097 0x2264235832f09c6 0xc24202834b0756 0x12c308839706ca) (w 0x211436880330206 0x2dc30b84a90e52 0x743e980f90fbe 0x1442be404b817e)))))) (q (q (q (q (q (w 0x18443f089fd0a96 0xc3c1c340518ea6 0x1d3c1a582e7075a 0x1b44260846b15b6) (w 0x16bc2e54109908a 0x138c20b83eb0356 0xe5c3f089fd0212 0x1f6402880470c22)) (q (w 0x1f6c287804b09e2 0x299438380b70c2e 0xc3e881030fa6 0x3dc00e80d10fbe) (w 0xd4c07c80bf0fae 0x9ec3a1404b8066 0x16c441387d904da 0x1f7c27985d90e0a))) (q (q (w 0x1da205bc7e10fb6 0x1443738c7f1192 0x2dc09487d90002 0x184448287410c5e) (w 0xcc02586170fb6 0xc3e8810301f2 0x3dc00e87df0f7e 0x184c00ec0bf0fae)) (q (w 0x12e306801c8067 0x1463e087110f99 0x22542c6800b16c1 0xbf419540b782b2) (w 0x10d41dd8a4e81a3 0x3f423b88d281f3 0x26441a1877081fb 0xb92084c417088e)))) (q (q (q (w 0xf0458e410b807a 0x2692094c40f0826 0xd320b8c4a3111e 0x5c20d5c9a70872) (w 0x2a5c25841718842 0xeac16741b78276 0x84e42681288417 0x6aa15ac451118d)) (q (w 0x11f429842b78886 0xae434782c08593 0x73c34a42cf8942 0x9743e842e783a2) (w 0xda2189c3f5061f 0x144c491431995ce 0x165c0768069042e 0x9d439482810b36))) (q (q (w 0x1ec51e86330952 0xcae1be8a9a8653 0xcd63fe825d102d 0x424549890708a5) (w 0x85c1948623082e 0x6740c385970d16 0x15840fb872709ce 0x20425482750e52)) (q (w 0x16cc0224109949e 0x18a431c8bc7141a 0x8c29b40458c42 0x152c2888045004a) (w 0x1bf453287070db2 0xc2442a40458da6 0x85e21589f0830f 0x72e1be81cb0dc9))))) (q (q (q (q (w 0x11ac43b853f0d91 0xf1c419841708a6 0x10bc1d743298bb6 0xd0651d8500867b) (w 0xd0e00184270fa1 0x1d65c480750581 0xb321a4c4eb02fd 0xb3604680870d46)) (q (w 0x16bc57684c51101 0x1c1c0e5434d8756 0x187c31b41cb94ca 0x1c0c61640438086) (w 0x941a383e486a3 0x11c1a980430a72 0x10e0fa81ef0306 0x22ec2298859002d))) (q (q (w 0x1b744944017908a 0x13e0278a32868f 0x6a216cc5b105b1 0x12642582930092) (w 0xddc50682cb09b9 0x239a0d4c41f0832 0x5e439343598842 0xdbe21086aa86c7)) (q (w 0xdc664a88610dc9 0x108407e88e71041 0x8601089b1120e 0x13a43758bcd1471) (w 0x165c14983ab0fa2 0x16c42b0861d0022 0x28f433f81f709ee 0xb42008c4a904ea)))) (q (q (q (w 0x1f4207ec4b70cda 0x1892168c1630352 0xcf4435842b0396 0x1b1433f89508397) (w 0xfc4e784d8870b 0x19fc2968143180a 0xe1e2548729147a 0x21621c4c27d0201)) (q (w 0x13c21c7c7ef1362 0x12e218ec5db063a 0xd5416586e909d6 0x108442c83071786) (w 0x211445d899f151a 0xc1e471830686ab 0xe5620b89a70ee5 0xe7e2a5848515a1))) (q (q (w 0x1f421d2c3831265 0x9ba1d3c3750bb6 0x22ec0d789a51062 0x240c40241af908a) (w 0x4543c043a98ef2 0x7ee3b1874b03f6 0x7ec3b584850e91 0xe5410e41fb928e)) (q (w 0x2c9427c85de843b 0x249a1cac1f70b62 0xa5c54a43af8a1e 0x6360c687a6852f) (w 0x1e9a0c8c1910f4d 0x77c3d3415782ae 0x64e0de819283bf 0x1e9a0aac1550f4d))))))) (q (q (q (q (q (q (w 0x6b43d341dd83ba 0xeee49d87a6835b 0x2a1a1decac70f4d 0x26b43d343bf837a) (w 0xf3635f87a68797 0x1e9a1f1cb470f4d 0x2cc43d343eb8e02 0xffe2a387a687eb)) (q (w 0x2dfa20cc7910f4d 0x6f462c441b837a 0x109e0de888a884b 0x1e9a217cb5f0f4d) (w 0x2b643d3443391fe 0x10e629287a6886b 0x1e9a0cac1bd0329 0x15a43d3443b91b2))) (q (q (w 0xa2614487a6887b 0x1e9a07fc0ff0f4d 0x10343d34443967a 0x11165f187a6881b) (w 0x1e9a1afc35f0f4d 0x9843d342f985f2 0x11264d487a684c3 0x1e9a226c78f0f4d)) (q (w 0x7c3d3434f869e 0x19603287a6803f 0x1e9a121c2430f4d 0x26e43d344518b16) (w 0x6f60de82ba88af 0x1e9a00cc0190f4d 0x23443d341c5838a 0xca619487a68577)))) (q (q (q (w 0x1e9a1a3c3470f4d 0xc3e843198632 0x193c5a085e888bf 0x11de51d892488eb) (w 0x1ec35d808f0eed 0x11e622f81030202 0x122621288b710e1 0x9fa06dc0db0d0d)) (q (w 0x944528817b0526 0x117433f863304ea 0x11760fb8a3d0952 0xa4c15981ef0ee9) (w 0x122e21186e08567 0x1dfa246c2b31095 0x121624284978196 0x1d20dbc2c3036d))) (q (q (w 0x26203acb331082 0x1e4a16bc2d708be 0x50c2af4499803a 0xdac0e681c706ce) (w 0x150c2a4857b0afa 0x1ec33e44a78a1e 0x1ca41b184a6897b 0x1f6c30284a90e0e)) (q (w 0x129e27987bf0fae 0x1f7a263c11b1139 0x16141f044a7894e 0x117c12881a513aa) (w 0x1c1c35886c3106e 0x143c04c808305ae 0x11ec3e78605108a 0x1efc3eb87d50fb6))))) (q (q (q (q (w 0x1f7c25385f10a5a 0x105c52640838c1e 0x40c201886b0fa2 0x218a0d2c7d701fe) (w 0x143c25481cb0e52 0xb5e2f8852d0397 0x19c40bd81cf0381 0x50c2878a3d02d6)) (q (w 0x6940a182d708be 0x1f5c3ef87d50fb6 0x126404185f10a5a 0x13941a040838f7e) (w 0x11ec04c87ce82d7 0x14b43eb87d50fb6 0x1f3a04cc0830be2 0x2643eb81a588f2))) (q (q (w 0x183c3ef84990106 0x59204cc6190107 0x1da41b2809d063e 0x1084218836b0fa2) (w 0x1f4c4ce871105b2 0xb5e3f0852d00f2 0x10c44ce80cb035d 0x6f403d81650ed2)) (q (w 0x1c8c3ea83950476 0x9d451e867f14ca 0x50c3df87e10952 0xb6421287d2835f) (w 0x59218fc52d09e6 0x6bc63f8093037a 0x7cc4ce41af844e 0xc7c0d787d10842)))) (q (q (q (w 0x126453286d905ae 0x1f543eb80990ae6 0x1dfa0d7c0830fc2 0x14b443282d916ee) (w 0x1f843ea80990ae6 0x6f624c87bf0106 0x35416bc11b1869 0x2741948101133a)) (q (w 0x30e42108306863f 0x6f418f83078fa2 0x1f843ea8499044e 0x6f60d787cf0106) (w 0x8d411d80670c51 0xfc0a18a3d0cfe 0x9fc0fa8628863f 0xc7c5e6817b0526))) (q (q (w 0x18cc06381bd007e 0x1f3c5328a3d0db2 0x1f5c3ea87e1035e 0x6920d7c0830f7e) (w 0x6963eb810301fe 0x2144328837f022d 0x17d42fb872f0cae 0x16f439b8293052a)) (q (w 0x12c425285170b76 0x299439986d90842 0x117c51e867f12a2 0xe640658112837b) (w 0x175c5e241f59502 0x1f4c4e984ad06d6 0x1ca40a1845f03ea 0x319a0fac7d70952)))))) (q (q (q (q (q (w 0x5dc52f84830bee 0x195c3288117009a 0x117c2108293052a 0xa5653287230db2) (w 0x8ac491817b04fd 0x7d43e786bb007e 0x6f412a8251052a 0x19fc3198951139e)) (q (w 0x1f840d28143147a 0x126400e87bf0fae 0x117c21080990106 0x20e3ef87d5035e) (w 0x4ec4a640998c22 0x6be2e38234834b 0x299439187af164a 0x13f42728a3d0cfe))) (q (q (w 0x12a4394850f0286 0x10a446287d083eb 0x47e08f889d0ed2 0x1f4c23e844f00bd) (w 0x21143688a650e66 0x274419405f8efe 0x31ec3b484290fa2 0x105c08f845b00be)) (q (w 0x2994391886d072a 0x12a413a8a3d0cfe 0x227202fc7e10f7e 0x1f5c02f8c7f115a) (w 0x1f6c11384990106 0x1f7c04186170132 0x1e4a041c60d00bf 0xe1c3e740998d32)))) (q (q (q (w 0x2ce211ac7bf0fae 0x7dc0a1823d13ea 0x28f433f87bf0fae 0xc942868b0684ff) (w 0x103c16183ab09fe 0x19fc11e807b0826 0xc7e2548729147a 0x13cc04183630389)) (q (w 0x28f433f8b250276 0xc7c2238768838b 0x1f44527822d0102 0x28f432681f70132) (w 0x93c3c987d700be 0x11fc17282c6845b 0xdb4506803d0e22 0x712163c7cf08f6))) (q (q (w 0x1d4a0e2c7bf045a 0x29b4192c77f023a 0x1f8407f87d30b22 0x20c4de87d50fb6) (w 0x1ccc36c81c509e6 0x1b4451e863314ca 0x3142194c7bf108a 0x11ec506871116ee)) (q (w 0x1f543ed87e10f9e 0xca41a0ca650db2 0x2c920e2c1c50106 0x19fc3eb822d0286) (w 0x8b60e287bf147a 0x29c08e80730ed1 0x1dfc3a9824f00f6 0x105c5368b25047a))))) (q (q (q (q (w 0x26743e981430b22 0x7dc3eb87db0fc2 0x1efc2798083084a 0x19fc53287330db2) (w 0x21143688a3d0c66 0x93c18f87d080e7 0x1c4459284170352 0x1f3c23d814311ce)) (q (w 0x7dc3eb87db0fc2 0x28f433f8a650db2 0x8b403988450d62 0x14b40e287d50f7e) (w 0x1f4a039c08300be 0x1f8422f80a7923a 0x9144f48a548353 0x1e4c415808d0612))) (q (q (w 0x211435887d50fb6 0x17643e782cb038b 0x1efc22f80030352 0x1cc27980830fae) (w 0x1b0c484889e845b 0x1f5407f8c39108a 0xc081822d063f 0x29a116c07308be)) (q (w 0x9fc3df84f3084a 0x117c08180830fc2 0x17c30a822d00e6 0x58e0b187d080e7) (w 0x3bc04c830f0fa5 0x28f432687930faa 0x211436c86b1058e 0x1f6c3f0879314ca)))) (q (q (q (w 0x20c29687d70faa 0x3be02f861500e6 0x3bc04180790681 0x29b41508324845b) (w 0x1f6c3f087d301fe 0x1cc04187bf0faa 0x8b453286d901de 0x3be07780830682)) (q (w 0x109427284770fad 0x3bc07fc4a90e52 0x8d40b187ce845b 0x1b643ea80730fb6) (w 0x58e11680ef14ca 0x2a6c161857509fd 0xdac1c0837d06ce 0x1f4c0a1871108e2))) (q (q (w 0x1f5c3ed87e1133a 0x12a43948a650e66 0x11ec38887d2845b 0x58c116827f8fc2) (w 0x20c2e980ef0faa 0x17c30a807300be 0xc8c117807481df 0x9455d40758206)) (q (w 0x11c46418963076a 0x1b4422f87d50f26 0x11c3e98353108a 0x1d404187e11666) (w 0x253203ac07301de 0x243b783690a7e 0x1d408081c90016 0x3bc0818073044e)))))))) (q (q (q (q (q (q (q (w 0x5040f3849c8013 0x131420f85010616 0x297c25a808d09ca 0x1f5423d8793038a) (w 0x1ac453287330db2 0x12a439488450d86 0xb2c3d680a30fc2 0x174c22a845f0f9e)) (q (w 0x2342d140758fae 0x50622f87d50f26 0x1efc3e780750fa6 0x3bc03980830fae) (w 0x289a004c00900be 0x1d6081889d0196 0xc081831f0011 0x1092004c0ef08be))) (q (q (w 0x9ec0af416382d6 0x3ec11e82910c96 0x11c40468609154a 0x1b4c22f87d50f26) (w 0x19fc3388a650e66 0x28c0a18a3d0c66 0x1f3c0b187d30f5a 0x1efc3f08143070e)) (q (w 0x1cc04185d30fae 0x12a439480ef08be 0x2207dc00900be 0x117c039823501fe) (w 0xa0207fc00901de 0x11c431986d3101e 0x96c1fd4163947a 0x262c32583090152)))) (q (q (q (w 0x8f411d827b02be 0x19fc3388a650db2 0x1ca442286d1147a 0xa4c23881430952) (w 0x1f4c0b189390522 0x1f5c3ea87db0fc2 0x1cc04187bf0ba6 0x3ec004805f01de)) (q (w 0x1cc004823501fe 0x17c30a80ef08be 0x1ce12e87d28013 0x20d2041c1810e4d) (w 0x25c56940ef85be 0x1f5417b87d281f7 0x10fa07fc793011a 0x131c3b480df0846))) (q (q (w 0x4c56f41638efe 0x17c309800882d7 0x17e4f087928013 0x131420f815b03cd) (w 0x1a8413889df042a 0x117c3ea8793011a 0x299439987ad0146 0x7260fb8a3d0cfe)) (q (w 0x1f4c3f084710675 0x14c3a942158faa 0x266411acc51045f 0x3d43a9425b8196) (w 0xa0603c879284f7 0xa863c9809d10f1 0x1f543e9842105d1 0x2427b82c78fbe))))) (q (q (q (q (w 0x2455387d106a6 0xba6004801b0542 0xbde004801b0f25 0x55c21c858f17fd) (w 0x131c3b4430b9496 0x10c4192c77f063f 0x1f3c3e988e707ba 0x1f7c3ea87db08f6)) (q (w 0x2418582f68653 0x1f6c1ac87ce8617 0x1f4419dc7df0faa 0xbda174c30b05d2) (w 0x1da2185c009003e 0x7dc3e8849f18f6 0xba417b87bf0fbe 0x127c44f42e98616))) (q (q (w 0x7dc22f81030fbe 0xba617482f70f7e 0x19fc55e84c701bd 0x16c421085e10e5a) (w 0x183c00f87e10fa2 0x131c63f430b844e 0xc2e3ef82270616 0x7c3f0836f0fa1)) (q (w 0x1f54185877f0c1e 0x1efc17480090fbe 0x37c33e430b85ee 0xd6622f8227098e) (w 0xda60898aa1144d 0xc2c3df81f706b2 0x185c17442f785ee 0x166443d42e985ee)))) (q (q (q (w 0x3d63ea80f5021a 0xcec47381f3058d 0x1f6c3ea87df0842 0x21ec171862c821b) (w 0x12a413a848f0912 0x5c23d41f38986 0x1dfc3e98bd707ba 0x11ec21889a4802f)) (q (w 0x123c0f984890ed2 0x2c9403d813b0986 0x28f433f81f7093a 0x21943f084a904ea) (w 0x1b6407a80170efe 0x7ce00487d50c0a 0x158c19083630a89 0x7cc63f80930426))) (q (q (w 0x1dfc43287e1002e 0x1b6408687d101ea 0x89c3ef87d50c0a 0x6c174879309ee) (w 0x2dda086c7bf0012 0x14b430887e10022 0x1efc3ef810d0f26 0x1f82008c0090036)) (q (w 0x443bf86110a16 0x4608687bf03ee 0x1074045808306a1 0x20e22f80030fa6) (w 0x36c0bb88311345 0x117c3ea84210efe 0x1f842d8845c821b 0x20c065810c82ef)))))) (q (q (q (q (q (w 0x117c29687d50842 0x9d442286c303ee 0x60431340838952 0xedc27487270dd2) (w 0x1f842d8861d0b2e 0x12a413a80830c22 0x14b43df87df03ee 0x6c174879309ee)) (q (w 0x46008845f0012 0x1a341d584170935 0x1f842d8861d08ba 0x2427b852d0c1e) (w 0x1efc302872303ee 0x5da041c4a904ea 0x20c3e884210c1e 0x4417484f70a5a))) (q (q (w 0x6c3c987df0f7e 0x42041c7d50012 0xa12008c0830c2e 0x4400484a10c1e) (w 0x19b410588488107 0x12942d586c30b5e 0x1f4c422833d08a6 0x128427b8353084a)) (q (w 0x183c3ed833b0842 0x20c3a687d10faa 0x702086c0090022 0x4ec2bc8bcd02f6) (w 0x46c2db86770d3e 0x11b423787230ce2 0x28f419e801708a6 0x265c3e98a8d14ca)))) (q (q (q (w 0x183c3ed85f1084a 0x1d343e884210942 0x4400d87930106 0x5de1138c7f0012) (w 0x5dc0478c1b0201 0x20c3ea810d18fe 0x89c004801b0f26 0x20e30887df0f7e)) (q (w 0x982086caf31085 0x5de25082850942 0x108445484971339 0x1d343e887d50fc2) (w 0xb3c28f89c682f7 0x5ec3c941818942 0x20c00480110036 0x1dfc08d8c2a82f7))) (q (q (w 0x7061f281ef0e72 0xefa0bdc17b0fbd 0xaf415c85a108ce 0x20c0bb817b03e7) (w 0x4411380090942 0x129433f81ae8107 0x143444a417b947a 0x12840bd84b10276)) (q (w 0x12840ba89c682f7 0x31fc04780c4835f 0x1f54210817b049e 0x40c00d87930fbe) (w 0xad430781af08be 0x89c00480830006 0x59c09c420b8022 0x82e308820a82cf))))) (q (q (q (q (w 0x6bc0c081c11335 0x93c63f808f018a 0x28f4210863302f6 0x1efc3ef87d50fc2) (w 0x82c22f81030942 0xc15a801b0f26 0x4411380090106 0x1284105817703e6)) (q (w 0x4600482270022 0x1c9c3df401b8c1a 0x184c5c7808382f2 0x102a047c0110036) (w 0x16bc1d585ef0a06 0x2af42cb859b049e 0x28f433f84e503ee 0x23c3df84a904ea))) (q (q (w 0x4452d812900f6 0x20c2a240c58012 0x8f2094c3230107 0x20ac1fc817b834a) (w 0x151418487d50fb6 0x7dc2cd87cf06c6 0x1ac451e867f0f7e 0x4a42548275108a)) (q (w 0x64c2a2412989ca 0xfcc39d41818646 0x1f6c3e784851056 0x7dc2cd87d50fc2) (w 0x64c2a283090f7e 0x9d409481811672 0x6c42284a90d62 0x3143e8808f09ca)))) (q (q (q (w 0x44309801b0ae2 0x3141908082818b 0x166c0fb87be8107 0x29cc1d584a904ea) (w 0x31404784e50106 0x23e07f87e08107 0x22062c27f0fa9 0x31207fc011056e)) (q (w 0x6c0d441298036 0x29e05387e08303 0x245a0c0c1810f7d 0x1f4c388819386d6) (w 0x243ea81af8fc2 0x6a43df41c18036 0x7060c081c08353 0x20c00d81a90252))) (q (q (w 0x1f42041c0110c26 0x71a0d4c01f014e 0x20c0c683230cba 0x58a07fc0ff0107) (w 0x1f4404783b30592 0x1f4c0fb847101fe 0x89c3df87d50fc2 0x702041c0830036)) (q (w 0x133a041c083084e 0x23e353869f05d6 0x23c08580cb0f25 0x1dfc1eb86b10906) (w 0x116447388450dca 0x1f843ed87cf08f6 0x6c22a852d0faa 0x184c04181290106))))))) (q (q (q (q (q (q (w 0x2a9c00440838022 0x79c3338bc6811f 0x277c162815b028a 0x1e4c0e480a304e2) (w 0x1f5422f80750f5a 0x299439981f70fc2 0x2ce207fca3d0cfe 0x15aa094c08f0196)) (q (w 0x297c07f812908b6 0x1f3c23d8a650db2 0x89c3df87d50fc2 0x6c00885d309ee) (w 0x23c004808308be 0x20a00dc0110c26 0x4430a801b0302 0x1f8403187d28037))) (q (q (w 0x12840d140638faa 0x1e4c2ac8a4e8107 0x6ba047c0090036 0x18343ea84a1137a) (w 0x3fe00d80090022 0x23c008860d0681 0x23e008861501fe 0x4dc15f85710835)) (q (w 0x282441d82070792 0x128430689bd0106 0xb0c0ab858c8107 0x1f3c250860d038a) (w 0x2400d80030106 0x44047845f044e 0x1cec20f89dc81ff 0x1f4c2388c831316)))) (q (q (q (w 0x1f6c42286d101fe 0x18343f0845f0faa 0x23c00180830f9e 0x6c00482270022) (w 0x6c00484a10712 0x4430a808f0206 0xb042918a2e81ff 0x128415c83bf0642)) (q (w 0xafc09b89728253 0x282441d83c9040e 0x20c07f81290942 0x44306808f0006) (w 0x184c00d82270012 0x296c20540098022 0x2b4c16f883d0666 0x126200dc4990023))) (q (q (w 0x1a6414040838c1a 0x6c3e88a3d0c9a 0x42c1938a0c8037 0x1f3c3c987d90a96) (w 0x1f5c3ea87e10fb6 0x20c53287070db2 0x260200dc0090036 0x18343e680511396)) (q (w 0x1f143e387c90f86 0x126400486d30dfa 0x4240dd40518036 0x1f5c3ea87db0fb2) (w 0x242548275044e 0x20c028801b03ee 0x20c10a40518f26 0x277a00dc01b00a2))))) (q (q (q (q (w 0x28f433f827100c2 0x16e43c981f708be 0x1b4c37e85b102fe 0x12a413a84e70b2e) (w 0x20c3f0405183ee 0x1efc3d680a300a2 0x2400d87d90fae 0x1461b184448037)) (q (w 0x1f7a030c00900f2 0x166c1d5860d04b2 0x1f5423d8827134a 0x2042047c4a904ea) (w 0x206440d87eb034e 0x299438386d91012 0x7dc030808e81ff 0x186004801b0f7e))) (q (q (w 0x6c00ac0cb0029 0x142047c0610f7e 0x31404787bf0012 0x6ea028c061011e) (w 0x7dc00184a904ea 0x6c02887bf00ea 0x146308801b8012 0x166c1dc80230d9d)) (q (w 0x153c63084a904ea 0x1b4c37e83110a66 0x1f84384866280c3 0x6c004822700a2) (w 0x141c3ec401b8f7e 0x1f843ed87cf0fa6 0x15dc5ac40518fae 0x1f6441386911466)))) (q (q (q (w 0x1efc11387d70fb6 0x12a43948a3d0ce2 0x6c00486d30dfa 0x1e1c16387d08037) (w 0x23e27b83530502 0x23c19d892b0fa1 0x13bc05f86110f26 0x23e30680090036)) (q (w 0xb43e9861100e9 0x1da4263877f01b6 0x2fc3ef8793093e 0x183422f87bf03ee) (w 0x2f1a03ac01b011e 0x283401e82e505e6 0x6ac3e788370bda 0x299438386d90faa))) (q (q (w 0x1f4450786150fb6 0x1e4c2a5801d0d32 0x13bc3f087db0fb2 0x28f432680750036) (w 0x131c4b7408f8012 0xe7c140877f08f6 0x1f643ea81a90fa2 0x3dc3f087db003e)) (q (w 0x1ccc36c80750036 0x1efc047800914ca 0x127c18f845a81b7 0x1d400487df0e0a) (w 0x6c00f87d10c2a 0x36c3df81f7011e 0x4ec0f481c8811f 0x1e4c00e82710ba6)))))) (q (q (q (q (q (w 0x28f433f845f09de 0x1d400d87e10012 0x1e4a06dc08f0f7e 0x36c30a801b017e) (w 0x1efc00a80a68037 0x1d4047801b08be 0x6e39e87d8802b 0x5600a87bf0012)) (q (w 0x1f6c3a983830185 0x114c1ec85be80eb 0x29f44d3408f9102 0x131c070877e814f) (w 0x1dbc3b487d30756 0x21ac3e884310bb6 0x1f5c3ea87df0806 0x5411387930be2))) (q (q (w 0x7442286d109e2 0xf8205fc7db0012 0xd1c3c940db80f6 0x40c00e80090213) (w 0xff209bc0bf0253 0x6e42e0822b07aa 0x9440e78bcd0e3e 0x7d42f28a330842)) (q (w 0x17c43eb87d50fbe 0x28f43388a650e46 0x117c00a88450d86 0x2fc3ec87bf026e) (w 0xca205fc7db0012 0x1efc11382a1063a 0x740048015017e 0x131c4848768826f)))) (q (q (q (w 0xa041b380170586 0x1f44546833b06d6 0x1f7c42286c3026e 0x2fc00e87bf0faa) (w 0xc7400b41378932 0x1efc00a822701ea 0x211445d8499017e 0x1f7c3ea8009026e)) (q (w 0x15d41e98676802f 0xc24161853701e2 0xdac1be836506ce 0x1084546833b10b2) (w 0x60c19e80170fa2 0x543ec87d50fbe 0x22ec36185f10f7e 0x1bf45328723108a))) (q (q (w 0x1f6c00481370da6 0x3c60ab89f8802f 0x6ca07ac009017e 0x227458541378196) (w 0x2faa09bc103026e 0x194c32f865909d6 0xc3424341458c9e 0x56e0c1893d0a6e)) (q (w 0x844312808b07d1 0x14641ed815b0a9a 0x1b4c37e84b1094a 0x9440a281168117) (w 0xe4045815f04ae 0x36409b87cf0e76 0x1b4c37e8a3d0ce2 0x13dc3ec87930306))))) (q (q (q (q (w 0x117c3ea84210be2 0x38402187d28117 0x1772021c8450da2 0x16bc42e8b590aee) (w 0x1e144e0822909ca 0x1bf453287230fba 0x3860f781830da6 0x1f3c42e803f05cd)) (q (w 0xeac1fe80430462 0x44c3bf81b901c2 0x117c3ea84210116 0x1f640c188450d86) (w 0x743df80f50fbe 0x2400b8015017e 0x269a00bc60d0fb6 0x5c30c403f888e))) (q (q (w 0x22e2ed80728087 0x22c05fc6990fa1 0x1f543f08015044e 0x5c51e864d09e2) (w 0x474649408b8012 0x2414083470fa6 0x11ec1d340e18f26 0x131c3b480e1018a)) (q (w 0xe7c3bf808b0f26 0x13c453286d90e66 0x1f6c3df8015044e 0x5c3f080090fb2) (w 0x10b4031408b8faa 0x18e04580170f7e 0x5403182dd017d 0x18e51e864d0116)))) (q (q (q (w 0x42c23f82f30d3d 0x239c5068a7506da 0x1f643ed80630f9e 0x1c1c36c87d50fc2) (w 0x18e004801714ca 0xdd44ce828108f5 0x7c3b487d10846 0x1dfc0318793098e)) (q (w 0x299436c8733073e 0x243ec87db0f7e 0x22c3ea80170fc2 0xa44149867280c7) (w 0x190439885210a26 0x221a045c4c9098a 0x2427883671182 0xb0c1d58c391666))) (q (q (w 0x43c04586a115da 0x10c3df801501ee 0x1f543f087d90fb6 0xc42286c308be) (w 0x1f5c004801700c6 0x2403181030212 0x112c1e283ee80c7 0x22e29c853b0922)) (q (w 0x18e00480f100c5 0x196c5e1871b011d 0x2cac0e881cf0262 0x1c1c319838b0a22) (w 0x1f5c5328a3d0e86 0x1f5402185d3002a 0x1f6c00b87e10a96 0x1f643df80630306))))))))) (q (q (q (q (q (q (q (q (w 0x11c45bb40bf8012 0x1a4c3bf871b011e 0x1e4c275839f1656 0x7c43a187330c66) (w 0x13dc0c18a65147a 0x174c3df8015017e 0x243ec87db0086 0x18c3ea80170fc2)) (q (w 0x7440e78922811f 0x50c1c589cf004a 0x2fe51e867f08be 0x220447683d51529) (w 0x1a9448488f51786 0x1ba432a81170846 0x14dc02380bf09d6 0x1bf403a839f1656))) (q (q (w 0x1c1c39986330d86 0x1b4c0f887430db2 0x117c5328a3d108a 0x152c0318183011e) (w 0x1f6c3ec87e10faa 0x2400b87bf002a 0x184400bc0430ba6 0x18e63d80168087)) (q (w 0x1f4c141811f0efd 0x21b421487d10bb6 0x1f5c031876918fe 0x5c3df801509e2) (w 0x1f7c3f087d90fb6 0x2994399801d0f26 0x21143688a3d0c66 0x1e4a031c009044e)))) (q (q (q (w 0x6dc239408f98f6 0x31fc0428429017f 0x1f44047c08f0ed2 0x19fc3618063003e) (w 0x1f7c3c98a3d108a 0x10c00b8227003a 0x1262031c0170c2a 0x3c600b80e18c2a)) (q (w 0x1d4c0618b490091 0x1262a581831052 0x2a8463f81f50919 0x543ef87e10092) (w 0x1ccc38382b101e2 0x1f643ed86d30dfa 0x89c004804314ca 0x5a00ac0630f7e))) (q (q (w 0x183c00ac0150c2a 0x1f7c11f826c802f 0x5c3df81f70087 0x12600a86130012) (w 0x1e4a031c6170029 0x30e00a80338066 0x1f4c21882830649 0x1f3a078c7e1133a)) (q (w 0x3c403c85db060e 0x1ccc02484f1044e 0x1b4451e863314ca 0x1f6406187bf108a) (w 0x1b400b87e10012 0x5430b80150faa 0x1f441c9849680db 0x12427882270bb6))))) (q (q (q (q (w 0x1f840618a650db2 0x1f7c3ea8009002e 0x1dfc13d87d08093 0x1c4434d8421009e) (w 0x1f7c02487d3133a 0x1efc51e86330ce2 0x243ec80c300da 0x1f5400b87e10fae)) (q (w 0x5430b80150c26 0x95414a87508093 0x60c0de89511656 0x19fc00e81290fbe) (w 0x1f6422f8a3d0c66 0x1f5c3df80490012 0x184c3ea80170fc2 0x3142024c063002a))) (q (q (w 0x3c442c804f8196 0x299439986d90faa 0x21143688a3d0c66 0x7c3e8808f0fbe) (w 0x1243df87930fbe 0x1b0c51e867f003a 0x2400b87d9108a 0xbc428e401f844e)) (q (w 0x1f3c2cc89a50bba 0x24c431586f9018e 0x15cc0fb85b107be 0x1b6402484f7002a) (w 0x19fc53287330e46 0x28f431981831656 0x18e00b87e10f7e 0x1242cc81931349)))) (q (q (q (w 0x22f409e8a4680db 0xacc3e8862b179a 0x19fc399845506aa 0x60c59586d30dfa) (w 0x1b640638a3d0c66 0x11c44c2407994ca 0x1b43e780790fa6 0x2114368804900c6)) (q (w 0x2d2c00b87e10f7e 0x2400a87d90fbe 0x18e094801f803e 0x6e3df80090036) (w 0x4f4258816110b9 0xd2432c406d84aa 0x1e632786530cbe 0x23e51e86330d35))) (q (q (w 0x19fc12b80bf0109 0x21642286c3147a 0x45c02689d316ed 0x1e4047877f010a) (w 0x1f54210801b00da 0x1b4c37e804909ee 0x743c9801f08be 0x1f640c18b2b0fbe)) (q (w 0x2451e863300c6 0x185c00b87e10f7e 0x2600a8613002a 0xd7c4a640158f56) (w 0x5e04d884f0a52 0x6e3f083130fa5 0x1f5200fc6290e3d 0x39c00a401b8036)))))) (q (q (q (q (q (w 0x136288832a8093 0x1d4c031c9d101a9 0x1f5c3ef87d503a6 0x46c4f2406d8fb6) (w 0x23e307899c80f3 0x250c4e889e5144d 0x75424c40bf8206 0x185405f40c38f56)) (q (w 0x1f4205fc0090f56 0x1b0c1b980d58576 0x211422a86d90d62 0x1f543eb801b0c0a) (w 0x2bc3ed87930f9e 0x20c29680490f7e 0x1b6416840f1802a 0x1d0453288e70d5e))) (q (q (w 0x1f6c3df84550a5a 0x1f5c3ea80490f9e 0x9fc0788015015e 0x2ce404180490faa) (w 0x3e45e340838092 0x152c3888511062a 0xf5c01e804b0fc2 0x1ac436186fd145a)) (q (w 0x1b6438386d30dca 0x209c3028845134a 0x1f3c3ed816f0fae 0x174c024847b0fb2) (w 0x1f5459c8793003a 0x12404187bf002a 0x1f441398a4e8097 0x1ac4179807d178e)))) (q (q (q (w 0x239c372801b0c82 0x1f643e787db108a 0x20c3f087d508f6 0x74306804b0092) (w 0x12459c401b8f26 0x11ec4a580d4803b 0x12e00487ab0092 0x13e306804f0189)) (q (w 0x1b9402580490036 0x12e3ea804908f6 0x10c408081210ed1 0x1f3c3ef88e710f6) (w 0x6c04f80490096 0x18346284083802a 0x1f3c506887b13a2 0x211445d80150036))) (q (q (w 0x12e024804b0106 0x179c01c89d10ea5 0x13e02786e48107 0x6c024847b0676) (w 0x1f543ed804b0fa2 0x11ec027801a8097 0x12c013404f8092 0x312013c0090f56)) (q (w 0x1da4306809104b6 0x1af421084230fbe 0x1eac23d80270fa2 0x6c02480090f7e) (w 0x9dc0cb83ca804f 0x98c00c40af92ae 0x574383806c8033 0x27c3eb87df14ca))))) (q (q (q (q (w 0x9c00d804b002a 0x93425d85ec80db 0x1f844b58417123e 0x115430683c71066) (w 0x1243e787bf013e 0x116c407873881e3 0xe43a989d10efe 0x283437186db0c66)) (q (w 0x1f4c30687e108e2 0x6c3df87cf01e2 0x12c01380150092 0x3043ef406d80da) (w 0x1f4402487bf08f6 0x78a027c04f00da 0x1da43e988eb0236 0x1f6420b84311066))) (q (q (w 0x28aa036c09f03d6 0x27440f187d3078e 0x7ac3ec80390ea6 0x1efc3e787ab013e) (w 0x12c00d80490012 0x11ec0b6804f004e 0x183404140398092 0x9c025801b016e)) (q (w 0x243d587cf009e 0x1f6c01c804908f6 0x6fc27f401b8faa 0xdec38386f30b02) (w 0x30e430282b10a1e 0x1f3c3eb87df0ea6 0x5415d80490f7e 0x126400a801b171a)))) (q (q (q (w 0x9e00d86150fb6 0x2ba01cc0e10035 0x24fc4b4870f0432 0x243d583c7013e) (w 0xd7429789c28097 0x18bc35786f30af6 0xdec10087d90562 0x30e42878b8d0ea6)) (q (w 0x1243e787d70fbe 0xe400d80150096 0x6c30a87db004e 0x12e04d8338804f) (w 0x12402586110531 0xe401380150402 0x2e3443d40278036 0xe400a80490097))) (q (q (w 0x2292013c01b004e 0x21ea01cc09f10d2 0x5bc013404f8092 0x12c00d4027802a) (w 0x1240138499002a 0x30c00dc01b0c2a 0x279458540278012 0x92a041c1030097)) (q (w 0x1eb41348095109e 0x9c00d80090f56 0x2fc0138615003a 0x183c00dc01b004e) (w 0x9e30b801a803b 0x52019c0330035 0x6c0598bff109e 0x2de25787d4815f))))))) (q (q (q (q (q (q (w 0x2fe0248a650db2 0x5415d80cb0fa2 0x1e405f80d48183 0x1c4c3ea40c3802a) (w 0x35653280490db2 0x2bc00e80c30182 0xde454640af8066 0x206c3f5875b0183)) (q (w 0x2e8c62884528187 0x26c4e883bf08ce 0x1f7c279801b0c1e 0x1f444348a1081c3) (w 0x1a3c04880cb017e 0x6c30787d501c2 0xcc057801509e6 0x2fc06581fa817f))) (q (q (w 0x211445d87d501c2 0x54024801b0c1e 0x136a05fc033015e 0x214c516848103f2) (w 0x1f640dc899f0552 0x1f3c3b488270efe 0x1bfc42288bb0f7e 0x1f7c4e880490562)) (q (w 0x1242b740e19542 0x31c429821a81e3 0x1f8441380430fb2 0x1bfc02487bf0f9e) (w 0x384078801d0562 0x2fc42288bb0faa 0x2fe01980af002a 0x1f7c42c89d104dd)))) (q (q (q (w 0xe400d860f0fa2 0x13c00a88451176 0xcc05780bf0faa 0x1f5462880588073) (w 0x542e48032809f 0x183c02740398072 0x185c01c404f8036 0x32c01940398036)) (q (w 0x1eac4e8808280b3 0xcc00d86170012 0x184c013804f0072 0x44402e40278036) (w 0x202c4ab89ab005e 0x4043308277025e 0x25a420a8219000e 0x6c04f8833078e))) (q (q (w 0x1640138033002a 0x1f541c987e0805f 0x1f4401cc77f0fbe 0x7453286d9005e) (w 0xb5c5eb401d80b2 0xde40298101134a 0x1f7c3ea80630ea6 0xcc00a801d0f9e)) (q (w 0x5404f802f8092 0x36c017404f8066 0x1f3c3ef87d50fae 0x1f4402488450d86) (w 0x18c019402f809e 0x6c30b802e809f 0x1f54628821e805f 0x1e406a40538fbe))))) (q (q (q (q (w 0x7400d860f009e 0xba02ec0150066 0x1f42031c01502de 0x1f544ce805300da) (w 0x1243df87cf0fbe 0x6c01780270c1e 0x17400e8033002a 0x5600d861700c6)) (q (w 0x54019805906d1 0x12a00ec01b0c2e 0xcc00e8103009e 0x185c00a80090f56) (w 0x2600d86130036 0x2d243ef401584f2 0x6440e381cd0fb6 0x24279843b0a92))) (q (q (w 0x6e53287070fae 0x253409d81cb0fad 0x1f6c3ef87d51916 0x64429685f1019a) (w 0x2e7c3eb401d8012 0x1f6c3ef894d0276 0x1bcc00e82f909ca 0x2400d81910562)) (q (w 0x64419183188037 0x13cc22b401d8012 0x12ca013c0090036 0x322c62887d1011a) (w 0x1f541bb80cd0832 0x1f3c3d587db0f26 0x6c3068009003a 0x6c41334027804e)))) (q (q (q (w 0xbe427987210512 0x64400d80270c1a 0x85c4d2401b8012 0xcc41b0836b1296) (w 0xcf428783090586 0x1f5c413853d065e 0x1f643ef87db0faa 0x1bfc3798a650e0e)) (q (w 0x22013c3530562 0x6c013402f819a 0xd6c197403382f2 0x1f7c413853d0f9e) (w 0x17c407f82b10de6 0xce0bc801b0066 0xcc024c02f1915 0x1f5c0d284928067))) (q (q (w 0x1bcc3ef87d90fb6 0x186400d80330562 0x1fa422c87888067 0x1a2c38c404b926e) (w 0x11a41d58a4f0b86 0x11ac1eb84b90612 0x239c506803d09ce 0x1b643de87f1102e)) (q (w 0x12c254827514ca 0x13e30680328097 0x1f82029c9370f49 0x1f6c3ec87d7126e) (w 0x13e0bc801b009e 0x2202cc2030011 0xa6c004405d853a 0x1b60c7800880c7)))))) (q (q (q (q (q (w 0x2203cc1910011 0xa2c0044083819e 0x2fe0648008815f 0x22063c28d0011) (w 0x540c440c98546 0x33610280088197 0x22067c18b0011 0x167c00440d58aaa)) (q (w 0x3861de800881b7 0x19aa078c6b70011 0xf3400440f5802a 0x3e61f5800881ef) (w 0x22084c8af0011 0x1cfc004410b8e42 0x45e20c8008821f 0x2208ec5cd0011))) (q (q (w 0x20bc004411f8e2e 0x4be10480088253 0x2209bc1950011 0x24d4004413d8876) (w 0x56e1528008828b 0x2205ac0b50011 0xa24004415d8472 0x586123800882bf)) (q (w 0x220b1c01503f9 0x1034004416d917e 0x60617c800882ff 0x220c1c2330011) (w 0x1124004418983b6 0x63644980088317 0x220c7c44d0011 0x90c004406580ca)))) (q (q (q (w 0x65616d80088323 0x220cbc2670011 0x544f6400981ca 0x5600a806081cb) (w 0x1b92025c02f0095 0xeec09c406186ae 0x66c23d857e834b 0x69e53287070a9e)) (q (w 0x19c03485150b35 0x69c07a4067810e 0x1eaa0d3c02300d3 0x6ae3e881a98d32) (w 0xcc51e864d0022 0x26041848318835f 0x1e743d2879f09ce 0xac437f81af0f42))) (q (q (w 0x6c019804f0c1a 0x1e2c22c87ea809f 0x69c02541af903a 0x18342e987d5035e) (w 0x9d45278067005e 0x12ac3cd404b8952 0x13c01787db0096 0x12400d80330c1a)) (q (w 0x1ef41c9877c8067 0x17c3d5404b8f76 0x7741ff404f8fa2 0x1ecc34c879a80bf) (w 0x169443786f4834f 0x1f5434c8152835f 0x28f432687df0f26 0x17c40d787d10c1a))))) (q (q (q (q (w 0x54e019801b09e2 0x69c04c802f0095 0x1b64326825f0fa2 0x6c2788a65147a) (w 0x1e4a00dc1530066 0x13a0a9c64d0352 0x1f52008c01b0022 0x13c3ed87cf00fa)) (q (w 0x5ca008c0110066 0x44019801b805e 0x2bc455824c8023 0x2532019c011109e) (w 0x44019807d909e 0xce06781968023 0x1fba008c0490021 0x10843d18815112e))) (q (q (w 0x65e3e8830311c2 0x16520d3c0b30469 0x6a628a87bd11b6 0x1dec20b8a1d149d) (w 0xd9c1e0836b134a 0x6be41e82df0582 0x6bc3e880990095 0x299451e86d90c9a)) (q (w 0x1f54025c0110722 0x4204cc0110c1e 0x18425c41af8c1e 0x209c3ec87cf18a2) (w 0xbc04c8179035e 0xb02030c7d500f2 0x26649683910e8e 0x1f5404c8a05032d)))) (q (q (q (w 0x443c283ab078a 0x1e42788061060a 0x183c0f7804280c3 0x26605588148087) (w 0x1f52030c0af00c1 0x160c0e340ab834e 0x18400884f3027a 0x54c37180b6832f)) (q (w 0x77c08f81170fa2 0x31c017815f0166 0x16422181c6816f 0x740cb80b7022f) (w 0x12a00ec0610022 0xbc0c781a500ba 0x12e3ea801100c2 0x12c0d3805d0271))) (q (q (w 0x77c017818f0faa 0x12e0088061038e 0x440258043018d 0x13a021c01d00c2) (w 0x10c08b84f1060a 0x760088061003a 0xd3a014c0291665 0x12400e40438166)) (q (w 0x743098010803b 0x2aa025c529003b 0xbc645804b035e 0x4600e801101ce) (w 0x2ffa00ec179004d 0xa1c584404b97c2 0x1865ff805d801a 0x1ef2055c1490fb1)))))))) (q (q (q (q (q (w 0x2bc205bc7b5126e 0x2f5c50641178586 0x1e4c4c681d88293 0x1b643d587cf0fa6) (w 0x54e3ed833d14ca 0x29c43d887110f79 0x7603c801c82bf 0x1f44210808d0811)) (q (w 0x63e527807b15a6 0x2b4c0c789130fa1 0x1e4c527807b0fb6 0x7630c801d0be2) (w 0x108403c81170d41 0x117c3d587df0f26 0x1d9a00ec011003a 0x2534006836706d6))) (q (q (w 0x29943838145039a 0x740088445003a 0x1f4402e894c803b 0x1b4451e864d07ee) (w 0x25dc3e8405d908a 0x1a6407c841700f6 0x1e8c3dd89af149e 0x440a98a3d0c9a)) (q (w 0xf42824145803a 0x1fbc4018a4f141a 0x54c3d187bb135e 0x299407f86d90fb6) (w 0x440a2801d0be2 0x1fc437d8c8082a7 0x21143688045100a 0x208a0c7ca4f010e)))) (q (q (q (w 0x293c043818f008a 0x843e883350fb2 0x1f6c0a9837102be 0x440a28a650db2) (w 0xb2c3784045803a 0x1f7c3eb87cf0842 0x7402287ab08be 0x105c110401d8faa)) (q (w 0x21e09d80f8808b 0x293c368807f1839 0x245203fc7d1108a 0x2aec314885f05fa) (w 0x9460e80890f72 0x1f4403f80eb0d32 0x299436c8a3d0c9a 0x1fe306801c804b))) (q (q (w 0x1c2c486836b131d 0x1e743d286ed0f3e 0x13cc0c082b10dfe 0x51603d8ad28113) (w 0x1934044802501d6 0xd4c03f8011147a 0xc244c583e6804b 0x2b4c18c87d1183a)) (q (w 0x293c479864d00f6 0x1e4c03c86d3147a 0x26ca044c07f0022 0x16a4569833310de) (w 0xdf42a58a9a81d7 0x107c34c87b90f6e 0x1f8438888e308e2 0x28f4472864d0fa6))))) (q (q (q (q (w 0x174c07587d10da6 0x239454d40eb89e2 0x1b4c229837d0702 0x21843d286ed0e16) (w 0x9404480eb0f42 0x1fc00e85d30022 0x2261d080e4804b 0x19a406540eb807a)) (q (w 0x11fc288819b0c4a 0xf449b854b0ebe 0x1ff43ff836d141a 0x1c1c36c87e51002) (w 0x1fb418040cb94ca 0x57e0bf841282a7 0x4403f80250189 0x21040b581a4804b))) (q (q (w 0x1f3a03fc2f500f2 0x322c599807f0282 0x443eb87d30f5a 0x943d58103003a) (w 0x1dc02286a0803b 0x12c00982c30016 0x2ccc0a087cf15e2 0x743eb87d30f5a)) (q (w 0x40c22f87ab0f26 0x2e3ea8011004a 0xa7a00ec4f301ed 0x1eac30787e100e6) (w 0x1f54008800b0f26 0x2c03c8029004b 0x116307800a8053 0x10c43e880fb0ed1)))) (q (q (q (w 0x1143ef899d0842 0x1f5400586130022 0x10e00580431666 0x20743b684e70111) (w 0xf415886ff102e 0x184c096880c808b 0x1a8435886d10992 0x1a143c982cb108a)) (q (w 0x1f643eb87d30f9e 0x10c012845f0f56 0x2e008800b0052 0x13cc07b802581ce) (w 0x2406940298022 0x2c00880790052 0x105c0f780ec8053 0x139c28780a107ea))) (w 0x200c3fe89db11ce 0x9d415886f30fca 0x21c7db0952 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362992823),(1,1761313),(4,100616723734642),(5,1035951071812632622),(8,1035951074295660590),(10,2332756911211386740069372254371886),(11,12282224686),(12,1121498024323104814),(13,120407127375905),(14,8671005662418377269294),(15,25031753738),(16,58491143595847221928563082456961048608),(18,1035951073490354222),(19,5030631863655118206320706714943520),(20,1058472371302940718),(21,36574249258400280969076767),(22,63228093358167),(23,1794205),(24,36574212297355938035589142),(25,136901479981102),(28,106394770402116380348047392),(31,1121523315238363289),(33,22655951786595334071886697531208931155655419871264),(34,343043510440676668138320233016916871217183),(36,123160000446497),(38,4237642504136547623886238370229647202535022673),(39,117659959279648),(40,896344759624742164816830513267),(41,623969536612966538943433883678),(44,12148170866),(45,132502292406318),(46,4746623651378014395674907252097055),(47,11342585902),(48,981902928078856238),(49,12685058205),(50,14429708334),(51,916146359717950851494646571027),(52,4868288370328688922640102285525002),(54,15772000427),(55,10183021592041931055122),(58,111230030490288337657274415),(60,15771983918),(62,12282314798),(65,1794207),(66,8522940745993075220505),(67,15770959911),(69,616563963110808357464184070258),(71,1085487363473997856),(76,9150639029324633497699),(82,5973401625),(83,127008023150799),(85,109416420787298211269074986),(86,121510666289355),(87,1466539),(88,63473070155292609173970966),(89,132503030603822),(90,12281856078),(91,623991299749592318643716669482),(93,136901614207129),(95,1302685),(96,4464548962835624099857),(97,614088989246703207151989088288),(98,9298240000220116664352),(99,12617924778),(100,16980091037),(101,2676407966338839729565094682114899017914908703),(102,12282388594),(103,11611234350),(104,8275507875632336085717309616029727),(106,124258908299378),(107,8634085152673193787484),(109,100616455241842),(111,100065759387671),(112,124806382313518),(114,896300930824261719804348612618),(115,1695927),(116,57128534099272615930806408),(117,7342497225312352008652618876583967),(119,118211393192089),(120,136904365744242),(121,824258247879999602),(122,207189775000682506),(123,1058470171877425198),(124,15771942958),(126,3724370105957280796572412520803682689225408584),(127,5030631863655118206320157563633696),(130,86871888822305),(131,86871888756769),(132,100617327837352),(133,103366375325810),(134,71032915316054894205812850),(135,136903292002418),(136,1974481),(137,123155772473377),(138,436897547668365329),(139,128657491877959),(142,139103388999794),(143,16980091048),(148,1135043460707311730),(151,846776797584769139),(152,222104838832168),(153,8302025738897042055257),(154,131953543487632),(155,1053945678844493871),(158,129758144512046),(159,108207716346633456483983430),(162,14430101527),(163,309521584070549423609117614102),(164,106393515609127175525621792),(165,1121523314097201198),(167,132506654990481),(168,1058472919314014322),(169,623994323983120703967422169130),(170,127005875298350),(171,15503515694),(173,15771967534),(174,139103993348269),(175,1058464674117500974),(176,136901547188390),(177,4206091864026900660242),(178,7933032308978427805810),(179,101716906573991),(182,13356163186),(183,15503646766),(184,571990864525559706897199923231),(185,86871888511009),(186,136355549880457),(187,1117021915707228206),(189,11437746967876500570134),(191,15772213294),(192,1135039063265132590),(193,1017933376915955826),(194,3947837444795876573202),(195,914293953456300074),(196,132503433486382),(197,15771820078),(198,1139539910623338610),(200,127004264259630),(201,15503843409),(202,1080993118688264238),(209,127008761307182),(212,7505115550092952816780514607906870),(213,1288147153386209311),(214,12684992558),(217,1053969321029132433),(225,104580126879701933228777551),(227,11812552750),(235,100065758937119),(239,132503030800430),(240,132503433257006),(242,11142297321521979711530),(255,1558308699163549783),(256,15772082222),(270,9150593980686123450457),(272,7969808679346279465096),(273,1117024664487059502),(274,75264635128894884081279129),(278,343044507361673531910620238909192190418976),(279,927820694585835552),(283,1396146674501828630),(285,1396146674501730326),(286,1396146124410372118),(288,62480003920862672815812206777862651959),(290,47834259308566),(302,7932662954980949622815),(303,9298276030116714438770),(304,132506655146030),(309,104584701379487241093767187),(311,1135030266030686301),(314,3449203),(318,15503999127),(319,9298239996920775581728),(322,1117024664487215150),(331,2535598341431173753980246311804957),(335,117651435421727),(339,7895918098815776399390),(341,126037084298727963754987549),(342,119854485700695),(343,2066283055127843823638),(344,424),(350,1058472921126355058),(358,23576710133417695275835402),(361,563013732679770189),(362,1040445326933696657),(364,309521584070644009649404862496),(381,569518312424578215683681878046),(383,1117024664621293736),(391,4612122917624793530399),(397,111829881547431942942285874),(409,14161666199),(410,623991301078208245865556213791),(413,9150666047629633970208),(414,544997683828957216),(415,4243233072146943696927),(416,9298240000219310972960),(417,37783396483986388672765985),(418,8634058098081557733406),(421,190221686366282),(422,465546989835112676602930390821519132729375),(440,5111761499046967536030421218492446),(450,103669853607938883508887577),(452,127008760922271),(454,100617260679327),(455,7140032177226632345205983198953504),(461,4612231007314721300512),(462,353),(464,409868250168680467),(465,72544035606949261717733408),(466,4612194978513742438417),(468,6937208072120736654353789046415415),(471,36574175471421784959795225),(481,118211795902578),(483,120410953375858),(487,136905640812658),(488,134155586650226),(497,100617260572718),(502,486447589735653418),(504,7674777828170389708831),(506,118209782366254),(512,1540278906820018198),(514,190221619183690),(515,127008023109785),(535,1121523315976249390),(537,127008761372718),(538,15503589422),(540,127558852730926),(542,15503540270),(546,1053962173465051182),(552,132506654990382),(559,704545),(560,614090803521236687583271387168),(561,76171182131349938307481675),(569,12618117929805699014681),(570,10662731543242737508390),(573,131955220553809),(581,623996741243946148984655372313),(585,108203325485551235583762470),(586,5030631863655118179298559530901591),(592,129208120270962),(593,8523328116583991533599),(596,420),(603,117269752542751101043810383),(604,58830449360938),(606,1116992773347794994),(607,100061396852759),(611,10671595673),(613,37783396411922196894179361),(616,15090940898555722252306),(617,4612231017211802509372),(623,563008783400951837),(631,15705333875),(633,15436898419),(634,134705409581170),(656,563012083009683516),(710,1058472919313989746),(723,1058473471284658290),(725,1747449987975569480),(730,123705729687702),(738,1139547610090455154),(744,9298276030114096889970),(781,26105495562),(788,27447672842),(790,891803995953348753),(792,3514655),(798,846825948315481241548315213846),(801,7600878292671192629279),(806,3547423),(814,129206173704365),(815,3187043),(823,750222797004499309306321223690),(824,3547439),(829,3449143),(831,3547447),(832,7626800098753644282063944331755574),(844,1288077325875019807),(847,224306009833544),(848,396364600662482975),(852,83566574952471),(854,6936868843000473018281953585455155),(856,3514703),(857,123708951314577),(865,3514711),(870,9298276030114432434290),(872,3514715),(873,416),(874,517972787932479526),(882,53332488618016),(883,1013423726350508177),(889,3481959),(891,1288059732078338073),(894,3416427),(895,3481963),(898,9298276037814301646908),(901,8855491084563197567006),(904,563003285842821152),(914,13355924648408021327914),(916,3449191),(922,76472896852210410891444338),(930,4243215057748501389391),(934,129208120172658),(935,6174761042),(938,563003285842837578),(944,1134993977180651599),(946,911200040096166688525549699102),(961,871575682010008341325995057232),(962,124258908258418),(980,13355974815),(982,123155906756641),(1020,128657491878089),(1044,131951059410991),(1053,1017933376915914866),(1055,8634112177563386011744),(1056,129206509478033),(1058,428),(1063,12282290222),(1067,3088695),(1068,12987052816778924843040),(1070,26391433527334),(1077,307045703955184262902547415072),(1081,1139528917520367730),(1082,9150666051479267770566),(1084,127008023109782),(1085,13825605679),(1086,136904701567183),(1088,563013732679901276),(1089,544997684231667760),(1090,886401642377635721902182555727),(1092,981902930159517811),(1102,10738720921),(1103,10738720792),(1105,123705729663121),(1108,563003285641101341),(1113,123709622419609),(1116,118208171581593),(1117,3514721),(1118,1040451924875460722),(1122,14429716639),(1125,2039920),(1130,3449175),(1131,968391028141899890),(1137,563003285842886688),(1139,508960090113040416),(1144,139098691141665),(1145,3416411),(1148,127008023118031),(1150,2941271),(1157,13208413754460270542886),(1158,8633787858466026315806),(1160,12765709912188457246749),(1163,15503851727),(1177,563003285104230429),(1179,4612203994514123972650),(1186,8302025743848468324497),(1188,481935743771099215),(1189,1117015858729320480),(1190,11409866798),(1192,93696215596118192817561625),(1193,9664323631),(1194,1013397337399746607),(1202,8302021239699354017990),(1203,126447528566823),(1208,1017933376915390515),(1215,118211594543254),(1216,13356005721448725102666),(1219,747734221765796391423100370962),(1220,1040449725517127830),(1222,12986944727088460570656),(1225,3911061066183835009034),(1230,1135026959375073312),(1231,12987052816778052313120),(1232,111230030490288337657126959),(1234,53332220182560),(1235,127008090284239),(1240,9298140911124588765262),(1242,11437526317883373985814),(1247,931043344219167655751412547668),(1248,134154512908402),(1250,128657491943631),(1256,100615985537169),(1257,4612231007314721300560),(1266,100616052662425),(1269,109412398870107956041179215),(1275,12282232991),(1283,48384350765078),(1286,12987016787981905813536),(1291,311),(1292,8701777716707368020838010344628256),(1293,972895730301067417),(1299,123155772538913),(1307,65289927079803383096459400),(1310,432),(1314,98410049232934),(1319,2147737622),(1330,413),(1348,13893156939),(1351,3173218325932796346439),(1360,10671562897),(1362,11437373169657520111647),(1372,123155973799969),(1381,1013428126947156118),(1387,14430101663),(1389,123709890822301),(1398,12617969311018801094687),(1400,128657491878086),(1433,123155906691105),(1436,13825720367),(1444,13577348635934797389872),(1465,8458388799046729633446774136520764),(1466,13356577678601401155626),(1489,945838393240854617),(1492,8265123242997524987979),(1499,1135036313881682090),(1510,1842038771873669164),(1515,119857237205085),(1524,123709756661965),(1526,222654258995218),(1535,11812519982),(1544,9664061471),(1556,128658095661223),(1559,9298212975316300472413),(1562,83571004678233),(1563,12765628837499559862301),(1564,126458200178759),(1566,108203104088588605979025455),(1576,138548934877277),(1584,109412029908202684592807978),(1597,15100797081),(1599,136351656902713),(1601,190221686366290),(1605,123155906789409),(1607,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x318401e83a100d1 0xac437f87cf0622 0x108407e404b8fb6 0xe8c1888a0d06ee) (w 0x1b6419e804b0fd2 0x29943ed88450d62 0x26418880ea8097 0xac437f804b0fde)) (q (w 0x7bc1fa404b8086 0x243444280150f2e 0x12c3ce87a30f2a 0x1bcc2f880ff0086) (w 0x283200ac7db0562 0x12c021c7eb185e 0x299436c801506e2 0x22143ef40158fb6))) (q (q (w 0x117c3ec87d70f9e 0xac437987db002a 0x12e06187f6802b 0x1f943ab80c10fe5) (w 0x16ac1d8894880d3 0xe84314861b0d3e 0xc444c6803d133e 0x1b6402580690f9e)) (q (w 0x77c084404b94ca 0x1860c483f500c2 0x18402582a705f5 0x5e403e404b83c2) (w 0x200c3f7881b18c2 0x18615886ff102a 0x1840f08b330095 0xa40058011002a)))) (q (q (q (w 0x117c0754015804a 0x20fc5d487e70056 0x201c3fd8809101a 0xac437f80150f36) (w 0x560088029004a 0x5406683f50305 0x2c008802909e2 0x18343098180802b)) (q (w 0x34413584d08053 0x1fdc1bb898d0596 0x1b6440887ff0fd6 0x211436886c30d62) (w 0x32c402402b94ca 0x18612e87f08097 0x139c03089eb0089 0x10c02582b10dfe))) (q (q (w 0xdc419a8a650db2 0x1f8c4d881fe8087 0x12dc1d0861a808b 0x239c188803d141a) (w 0x12c36c86d1008a 0x299442280430056 0x443ed860d06e2 0x542798029004a)) (q (w 0x10e27380e48057 0xae00a86130055 0x1f4c3e7833f0f25 0x10a022c45f0fb2) (w 0xe8415886ff007a 0x1fec4048ba90fce 0x114015879b100e 0x442798029004a))))) (q (q (q (q (w 0xaac3e94025802a 0xa3c1378a0d0db6 0x42c00487e10efe 0x33405a80790c1a) (w 0x323a014c6130fb6 0x24147826f16e6 0x3541d580330216 0x4401484f10b8a)) (q (w 0x1f6c05a8353019a 0x2c00a80250c26 0xf8c3d640118faa 0x2c01280cd0022) (w 0x402008c0830017 0xd9c0c581ed00ae 0x6d42c1817f02b6 0x1e409e801d038e))) (q (q (w 0x9bc156401589e6 0x5e43e880270c1e 0x4400a80bf088a 0xcea012c00b00ca) (w 0x1943e880278c1e 0x206c16c881c8053 0x9bc26383a88057 0xac18889490eaa)) (q (w 0x15cc3e983b30352 0x1f44014838f0042 0x9d453286d911aa 0x8603280150952) (w 0xb2c18d83b30d59 0x1fec40480298fce 0x9d401087b3100e 0x1f4401284a911aa)))) (q (q (q (w 0x2c0328011002a 0x963d48af08043 0x1f3c3e984210e89 0xae30784950fae) (w 0x1f443d5848b113d 0x1f4401580650206 0x540108103004a 0xae005801100ca)) (q (w 0xac40380290ff5 0x9425488d504ea 0x843ec81030f56 0x1943e88011002a) (w 0xe743c140218016 0x4043ef801100ca 0x5fc1b3836b0316 0x181a014c7d50016))) (q (q (w 0x4e42b2865d015a 0x47c063805909ea 0x1bcc28088148057 0x1d3c158842107e6) (w 0x1f543e987e111c6 0x56c09d802b04de 0xa407b84e501f2 0x1f4403c80bf038e)) (q (w 0x44010800b00ca 0x13c4057883a8053 0x44014844500ca 0x2162010c00b0042) (w 0xae53286d917ae 0x206c3f78c370f19 0x1b4405f802b1006 0x4403287d1108a)))))) (q (q (q (q (q (w 0x1f5400580290042 0x2fc44e8a268043 0x92015c1030053 0xac01040258316) (w 0x9408040218016 0x8400b800a804b 0x183413786e4802f 0x860bf836706d6)) (q (w 0xd92019c60d002d 0xdac3fe87ff030e 0x1943e886e5005a 0x9bc41d844502f2) (w 0x13c422280af0066 0x4400b80650042 0xd02008c00b017e 0x2c00b860d0c26))) (q (q (w 0x2c01587d50022 0x46308825e8017 0x1e7a00bc6110015 0x1c12010c79d00a6) (w 0x24dc3ff4033851e 0xf640087fd100a 0x1e543cc870b07d9 0x1ee2021c79f0f4a)) (q (w 0x1042022c7b7016e 0x1f4422082df12ca 0x293c03d86990d52 0x1e82025c8450c62) (w 0x11402580218042 0x1e40bc800b0c22 0x1a644e287d080a7 0x1e402288450c62)))) (q (q (q (w 0x14c00b802102f2 0x2c30b807902f2 0x1d6c49b875880a7 0x28da02bc7610eba) (w 0x110402b80130256 0x293c01b807b0d52 0x54c01086990fa2 0x21143188611008a)) (q (w 0x2c0178617006f 0x11603c805302f2 0x11415886ff0155 0x1160bc807900a6) (w 0x13cc0e38017176d 0x1edc24987b880a7 0x2534025813b0f6a 0x1d92025c2b10de6))) (q (q (w 0x12c3ce87a10a1e 0x73430b8a650e0e 0x14c00587df038e 0x1ee2025c017008a) (w 0x1eec3db87bd09a6 0x37437b806e80af 0x6740cf805701c6 0x8c30d80f50c76)) (q (w 0xcc097820d006e 0x18fc0058a4f00ce 0x9d4422863114ca 0x114029804b0952) (w 0x1e4c01780170efe 0x602011c00b0c2e 0x2c30b84f30c22 0x8c02284450067))))) (q (q (q (q (w 0x11400e805c806f 0x763c98023006e 0x18c452781450355 0xde3c98023908a) (w 0x31fc3548087055d 0x57c3d584410f26 0x116027800b0316 0x293a002c00501f1)) (q (w 0x44025c7d1097e 0x2c00e804509e2 0x8842e840118f26 0x2b2c09380070c22) (w 0x293c03d86a90882 0x1e641a28404800f 0xeac3d580070f2a 0x2114368878501a6))) (q (q (w 0x18440214007815e 0x13c4003804b02f2 0xdc0228011003a 0x1e00586170016) (w 0x1aa4565800d1299 0x2c527807b0f56 0x1e0278793000e 0x93c63f80e9018d)) (q (w 0x4ec11e8aa503de 0x1e451e867f01f2 0x1eac22f8103011a 0x5cc002818b0f26) (w 0x1002002c0070066 0x2341d986c3022e 0x117c010803d108a 0x3630b81790f56)))) (q (q (q (w 0x22cc35984651289 0x2fa40178105020e 0x3422240118016 0x1c30880050022) (w 0x2bc222400d8016 0x340b9802f1076 0x1427880070006 0x1f7c61c813e801b)) (q (w 0x1bcc30b80118006 0x34003800b0562 0x17c09c400d800a 0x2bc0bd401d819e) (w 0x1e4c046883b03de 0x5cc0178a3d0cfe 0x1eac00284f1001a 0x1854003800308be))) (q (q (w 0x1e04180058016 0x48c16180df0c79 0x543e8802515e2 0x14403288450d86) (w 0x185c30882b10dfe 0x140058007002a 0x6b452280c6801b 0x4ec0ad807903da)) (q (w 0x16d463f861701f2 0x1eac0e3818b1146 0x56002800b00f2 0x11ca012c6810f71) (w 0xce3b487df1872 0xde0028c7b0015 0x1f4406f8971046d 0x31fc0128a3d0cfe))))))) (q (q (q (q (q (q (w 0x19401b8a650e46 0x542788007001a 0x18540058617000a 0x137c3f040058016) (w 0x1f643e787d30efe 0x361008004800f 0x44527807b0499 0x84057884f01ce)) (q (w 0xac43798179002e 0x5c094800d000a 0x185c00684f1000a 0x1854002807d0016) (w 0x2bc1c6400b8016 0x2534002800b109e 0x1f62002c005109e 0xa14002400b96ea))) (q (q (w 0x1e4a006c07909de 0x68c02d87d10c86 0x13bc00281570866 0x10d2008c00d00f2) (w 0x4430b8b330166 0x12006c005001a 0x1ec00740118446 0xb8c0ba8793149e)) (q (w 0x13c00281570872 0x10e42c480e0802b 0x1400a804f04c2 0x1c94272883a802b) (w 0xc3ec87d30f9e 0x5e400882b10dfe 0x3400a801b015e 0x16c599400d80f2)))) (q (q (q (w 0x540ab800d0c2e 0x24443e9400d800a 0x10f400240118fc2 0x140b7800d002b) (w 0x13bc219804e801b 0x2f200bc00500f2 0x2ec009807104fa 0x40c64587ad1666)) (q (w 0x10bc09c8615002e 0x1403c80cf09de 0x4e002843d001a 0x4e40a582e3009d) (w 0x54002800d019e 0x55c00e894c802b 0x185400a8b33000a 0x15409a4015801a))) (q (q (w 0x2ffc48b8333001e 0x1f6a007c15705c2 0x2e15886ff0016 0x183430a802f0189) (w 0x3400a810f001e 0x13a007c013000a 0x43c00780d3078e 0x3e009800d002a)) (q (w 0x5cc3d680630449 0x5402c83cf001e 0x184c00680130c2a 0x640b0400f801a) (w 0x14006800f02aa 0x3e272800a801b 0x1f44308802b0675 0x3400280650446))))) (q (q (q (q (w 0x6440ca8223000e 0x340028083017e 0x1eac06f823c800f 0x140c8800c8027) (w 0x13940bc800a802b 0x1c3068139085e 0x33c0028015032a 0x2c00780f08017)) (q (w 0x654003860d02f2 0x1421e8005002a 0x44c50c8844800f 0x55c228805b01ae) (w 0x20c05f861704de 0x54307861302ee 0x19400287d1000e 0x1e59c8005801a))) (q (q (w 0x3ba005c2ed0599 0xd43a987691082 0x1a643e88a4f0102 0x2ce400288450c62) (w 0x363d58793000a 0x1f6461e800b0da9 0x1f5c0a182b10de6 0x1452780410076)) (q (w 0x2e3d5800d0f26 0x1ec3e888790f9d 0x19340208a4f0d32 0x1e4c002800b147a) (w 0xe6c3ef400b8f56 0x12006c7d30faa 0x39c003400f8082 0x1f82005c00b002b)))) (q (q (q (w 0x124005400d801a 0x4143738106802f 0x1c00580170206 0x2a242024017805e) (w 0x91416188450da2 0xecc00387ab011a 0x5c005845f0fa6 0x663fc8874802f)) (q (w 0xc0038001002d 0x1f52000c7930016 0x2e3ed87cf0292 0xb200bc09d1111) (w 0x1f443ea87d317ae 0x30d2010c017003b 0x2c3ef88e71172 0x963e787db0faa))) (q (q (w 0x8442288bb0015 0x2e0008083017e 0x2c08180290001 0x1f4c16c87e08017) (w 0x184c30787d50fbe 0x400580830ae6 0x70c3ec400b8a5a 0x1b443ea87cf0fa6)) (q (w 0x20c05f800b108a 0x2b5c000400b8002 0x2fc00e400b8016 0xac00580010106) (w 0x76308800b8002 0x37c3e981470fbd 0x8663f87690fc2 0x82014c6150015)))))) (q (q (q (q (q (w 0x27dc46287d1003a 0x400581250106 0x443bf40218052 0x14010887a8023) (w 0x4600887d08043 0x2c0008c7b0041 0x1b4400b80108017 0x404180bf108a)) (q (w 0x2d2000c01d0016 0xca005c001001e 0x463b487d7070a 0x1834001808304fd) (w 0x1d3423040178c26 0x1c041899d0c1e 0x1f7c21880010006 0x1f6a00ec7690faa))) (q (q (w 0x10c400187cf11ce 0x863b487d50fbe 0xc014c0831339 0x10c4010860f005b) (w 0x1da400380170fbe 0x2fc51340178faa 0x1f5421189a48043 0x184c23d40338ed2)) (q (w 0x1f4400380210066 0x42019c7d5002e 0x108c01987df010a 0x143ea80170fa2) (w 0x185400bc7ab0ed2 0xf609288c4806f 0xaf2021c00512a6 0x10c3e880110106)))) (q (q (q (w 0x1f3c0038001000a 0xdc3ef80170f56 0x1c1c01e89a08023 0x1430887e114ca) (w 0x10a4018403d8fb2 0x401e87d101be 0x1eac3b487cf000e 0xdc3ef8c7f002e)) (q (w 0x4600b86170022 0x27c124824f0039 0x400880cd000e 0x23c23040178066) (w 0x92405f824f144e 0x5c0c184a10136 0x4406680070106 0xcc3ef84310002))) (q (q (w 0x1b3200bc7690faa 0x9240a68c290e6a 0x76066809f01b6 0x274451380270071) (w 0x211408a88bb0ea6 0x10c400b801d0fa2 0x1c3ea80330fbe 0x400887690f9e)) (q (w 0x1404d8954802f 0x4400380170f9e 0x5e000874c8023 0x20c41d80af0219) (w 0x54200ec0010942 0x4740ae813905c2 0xeba013c0010942 0x1f6c3eb87df0286))))) (q (q (q (q (w 0x1e4a018c7690f56 0x441a980b503ae 0x10a404240338002 0x2143d540378fa2) (w 0x40088353016a 0x18543ef87690852 0xe6019845f0f5a 0x1401c86170061)) (q (w 0x441a980b508be 0xcc3d686150002 0xce50b89508063 0x1da405280290fa9) (w 0x21f43e886150c1a 0x12f2014c0110062 0xf0c439898903de 0x41a980b5014e))) (q (q (w 0x2143e840398022 0x13dc308821d0072 0x441a980b50f56 0xa43ef87690002) (w 0x267421b87d48073 0x269c12080a7082e 0x41a980b50f56 0x19fc01b8a650e46)) (q (w 0x1da43ef8039147a 0x2d43d5802918fe 0xa6000801106a6 0x16342c3816905fd) (w 0x448b82e10b4e 0x1f54041822c806f 0x1eac01cc001000a 0x2d430686130c2a)))) (q (q (q (w 0xa4018801106a6 0x1c4201ec0010ba6 0x44ce8471009a 0x1f4c53287330e0e) (w 0x10e3f087d90a96 0x2544022cad70fa1 0x1eac3ef8a3d0cfe 0x140008353016a)) (q (w 0xf401887690fae 0x23c2014c0110052 0xf60148031017e 0x8430a80850fbd) (w 0xa43d5845f014a 0x1da40008353016a 0x17ea010c0110062 0x16bc0e78557130e))) (q (q (w 0xeac03589c102c6 0x83c0548253140e 0x4c11d87db03de 0x1ccc338867f0c26) (w 0xcc5328a3d0fbe 0x1f8401087d70286 0x143b480df007a 0x2d401487ab08be)) (q (w 0x46000801106a6 0x4e3c98023000d 0x9c59c4015802a 0x400d4021800a) (w 0x215c11d4023802a 0x23f457640278bc6 0x2fb427683b509fa 0x45e681310dd6)))))))) (q (q (q (q (q (q (w 0x50c013825104aa 0x1c1a013c08d000a 0x19bc0f2402994ca 0x2d242c081a1066e) (w 0xec01381cf0052 0x14210808d0a1e 0x843eb80230fa6 0x1f7c22f852d0faa)) (q (w 0x5430787db0c1a 0xd2a010c7930f56 0x23cc59c884108c6 0xbc3e984710da6) (w 0x2ccc0008173000a 0x1f5400a80210fc2 0x1f3a014c613004f 0x53c018c45f0996))) (q (q (w 0x1f7c01380230fa6 0x843f08b330052 0xb4a013c7d5002a 0xed44c989c10b5e) (w 0x320c1a5803b0756 0x1b4433d823d03de 0x1f4c23888450952 0x14b40038353005e)) (q (w 0x23401087e102e6 0x1f5c0a187d508be 0x1400a87ab004e 0x1f6a014c8cb0002) (w 0x1f5401087e10686 0xfc2010c0150f56 0x108401080070732 0x9c3eb80290fbe)))) (q (q (q (w 0x117c3d58b330faa 0x42003c793002a 0x3cc0b34021812a 0x1b401080db0492) (w 0x4400080cd0012 0x2430a80068013 0x9e000801502e6 0x50c28784750231)) (q (w 0x1f6c3eb87df006a 0x440518001000a 0x3642968023057a 0x1c30b84c10f56) (w 0x400a81730012 0xa5a003c793004e 0x1484177837d07b2 0x314445489331102))) (q (q (w 0x43ed860d0fc2 0x1dfc00387d90ba6 0x263ea802f0c26 0x14008803f1671) (w 0x10c3eb40158096 0x174c30687d50fb6 0x184c0038009002a 0x101c3e740098f26)) (q (w 0x5600280110082 0x543e881711671 0x1400487d50fbe 0x25c4bf40158f56) (w 0xf1c008800f0f9e 0x3e3d5829f0002 0xcf4485842b151d 0x5943ed832d10d6))))) (q (q (q (q (w 0x1ec04687d10c1e 0x12a452783530e52 0x1f7c3eb81431672 0x1400880010faa) (w 0x1eac2f88009002a 0x1f4c006830e802b 0x5400487d50fc2 0x1e4c0058793001e)) (q (w 0x440458b388013 0x2400081731666 0xd343ed400f800a 0x7bc30983d10f0a) (w 0x13c43eb8143047a 0x1f5404687d9001e 0x12a446a867b0fc2 0x1c00280010c1a))) (q (q (w 0x3e004845f0f56 0x1459981b31671 0x560048007001e 0x1f5c0a189710479) (w 0x19ec007801509e2 0x1c00280030952 0x1eac22f808d0002 0x22007c7930012)) (q (w 0x7a00ac0010036 0x143425c89bf062e 0x1409d8509030a 0x7e0008a650e46) (w 0x58c0e7817d10b9 0x64272801f047a 0x19ec3ec87db1672 0xeb41da86a10586)))) (q (q (q (w 0x94412a80150fa6 0x235457683ab0162 0x43ea84210952 0x117c0468007000a) (w 0x2400787df0f56 0x4da00cc5f10c1e 0x9440f781630332 0x50c4da8aa5047a)) (q (w 0x2bb41da80190fae 0x3c3ef87d50842 0x12a446a867b011a 0x117c3d58007000a) (w 0x5cc06480150fa6 0xc200cc0010012 0x1f4c4e9836b06ce 0xb0c00c87e1002a))) (q (q (w 0x1f7c3ea84210d42 0x243d5845f001e 0x5b4316400f8f26 0x5441d8c290042) (w 0x2ccc00180070022 0x4004800f019a 0x400d80128013 0x2b6c09984a2801f)) (q (w 0xc241cb82d506c2 0x13ac4f589810f9e 0x11c08c864f0cbe 0x1eac26080a30002) (w 0x18443f084f701b2 0x304400886170fb6 0x1b4c37e87d90fa6 0x4c0b98007001e)))))) (q (q (q (q (w 0x2600280090002 0x12a433d89670479 0x24278800f12e2 0x1eac22f8003011a) (w 0x1c00280010026 0xe3c9800b0f26 0x1e00084a10711 0xc01b80170039)) (q (w 0x404988bc8013 0xe943a9400b8022 0x1dfc3ea87db0fc2 0x183400381210236) (w 0x1d2003c0030022 0x1f8453287071542 0xc00887d50fb2 0x1e003860d000a))) (q (q (w 0x1f444a581930675 0x3e00380030016 0x24c01288d7014d 0x1b6400180110002) (w 0x2f5a009c00714ca 0x4c3e88859017e 0x1f543ef8a650db2 0x1e00780070006)) (q (w 0x3e0018aa10021 0x23e41d589490f9d 0xb413787d31746 0x4404988b90016) (w 0x4443ef87d50c1e 0xc30980090fb2 0x1f44041800c8013 0xc309860f0012)))) (q (q (q (w 0x40c44e4007800e 0x1e0088003000e 0x1f6c3a983831105 0x20a43ea87d70fbe) (w 0x1c002860d001e 0x1eac01c887a8013 0x3c2e98003000a 0x2430c80070012)) (q (w 0x1f52003c0030056 0x21ea004c26f045e 0x1a002c005001e 0x34022400b8c1e) (w 0x1430980830016 0x3c55c8003000e 0x440018c7b0006 0x13c40c68008800b))) (q (w 0x44c05c8a1b0306 0x2a840ac85b513ca 0x2fc132813902da 0x92407983530106) (w 0x33404880b501b6 0x440008003000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h67 h77 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z4129,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,Z1265,(R Z2196 u59 59),(R u128 Z3214 128)⟩,⟨Z518,(R (R Z1470 u13 13) u61 61),Z2342,Z3582⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1839 98),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨Z1037,Z2028,(R (R Z2884 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4164,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1328 82),Z2229,Z3321⟩,⟨(R u67 Z558 67),Z1535,Z2375,Z3642⟩,⟨Z808,Z1886,Z2680,Z3854⟩,⟨(R u18 Z1083 18),Z2056,Z2948,Z3977⟩⟩,⟨⟨(R u7 Z320 7),Z1370,Z2256,Z3456⟩,⟨Z614,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2435,Z3721⟩,⟨Z926,(R u98 Z1937 98),(R (R Z2747 u119 119) u125 125),Z3883⟩,⟨(R Z1151 u55 55),Z2091,(R Z2990 u50 50),Z4055⟩⟩,⟨⟨(R Z404 u71 71),Z1423,(R (R Z2302 u13 13) u61 61),Z3496⟩,⟨(R Z694 u13 13),(R u67 Z1791 67),(R u128 Z2481 128),Z3763⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z2783,Z3917⟩,⟨Z1218,(R u98 Z2145 98),(R (R Z3094 u59 59) u64 64),(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4136,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1285 u73 73) u81 81),Z2211,(R u63 Z3246 63)⟩,⟨Z525,(R u77 Z1481 77),Z2356,Z3593⟩,⟨Z781,Z1852,(R (R Z2645 u119 119) u123 123),Z3828⟩,⟨(R Z1044 u17 17),Z2039,(R u128 Z2903 128),Z3955⟩⟩,⟨⟨Z287,Z1343,Z2233,Z3327⟩,⟨Z584,(R u63 Z1568 63),Z2379,Z3680⟩,⟨Z818,(R (R Z1903 u69 69) u97 97),(R Z2697 u114 114),Z3861⟩,⟨Z1100,Z2063,(R (R Z2961 u123 123) u125 125),Z4022⟩⟩,⟨⟨(R u7 Z357 7),(R (R Z1390 u95 95) u123 123),Z2262,Z3463⟩,⟨(R u77 Z647 77),Z1754,Z2453,Z3733⟩,⟨(R u67 Z949 67),(R u98 Z1944 98),Z2753,Z3895⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z2995,Z4061⟩⟩,⟨⟨(R u1 Z421 1),Z1430,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨(R u77 Z703 77),(R u34 Z1800 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3773⟩,⟨(R u82 Z1000 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2794,(R (R Z3925 u32 32) u96 96)⟩,⟨(R Z1232 u96 96),(R u98 Z2154 98),(R u128 Z3114 128),Z4108⟩⟩⟩,⟨⟨⟨⟨Z159,Z4153,Z159,Z159⟩,(R u18 Z1297 18),(R Z2220 u123 123),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z544,Z1507,Z2362,Z3613⟩,⟨Z790,Z1866,Z2653,Z3833⟩,⟨Z1064,Z2043,Z2922,Z3963⟩⟩,⟨⟨(R u7 Z302 7),Z1355,Z2242,Z3337⟩,⟨Z606,(R u63 Z1573 63),(R u63 Z2390 63),Z3686⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1910 34),Z2710,Z3868⟩,⟨(R u82 Z1113 82),Z2070,Z2966,Z4040⟩⟩,⟨⟨Z373,Z1398,Z2270,Z3470⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z1770 u3 3) u33 33),(R Z2460 u64 64),Z3739⟩,⟨(R u67 Z953 67),Z1955,Z2761,Z3901⟩,⟨Z1189,(R u34 Z2119 34),(R Z3017 u114 114),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z497,(R Z1442 u96 96),Z2332,Z3543⟩,⟨(R u77 Z707 77),(R u34 Z1811 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨(R u82 Z1010 82),Z2015,(R Z2805 u114 114),Z3931⟩,⟨Z1236,Z2170,Z3177,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z4158,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1316 82),Z2224,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z548,Z1520,Z2368,Z3635⟩,⟨(R Z803 u32 32),(R Z1875 u33 33),Z2664,Z3842⟩,⟨Z1076,Z2047,(R (R Z2935 u59 59) u61 61),Z3971⟩⟩,⟨⟨(R u7 Z310 7),(R Z1365 u59 59),Z2252,Z3385⟩,⟨Z610,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2398 63),Z3706⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1918 34),(R Z2725 u61 61),Z3878⟩,⟨(R u82 Z1121 82),Z2083,Z2972,Z4046⟩⟩,⟨⟨(R Z400 u71 71),Z1410,(R Z2297 u61 61),Z3489⟩,⟨Z671,Z1780,(R u128 Z2477 128),Z3758⟩,⟨(R u67 Z963 67),(R u7 Z1965 7),Z2773,Z3912⟩,⟨Z1211,(R u34 Z2131 34),Z3087,(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1447,Z2337,Z3572⟩,⟨(R u7 Z729 7),(R u98 Z1827 98),Z2598,Z3800⟩,⟨Z1023,Z2020,Z2878,Z3939⟩,⟨Z1254,Z2185,(R (R Z3198 u61 61) u64 64),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4131,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1268,Z2198,(R u128 Z3215 128)⟩,⟨Z519,(R (R Z1471 u13 13) u61 61),Z2343,Z3585⟩,⟨Z777,(R u98 Z1840 98),Z2623,Z3816⟩,⟨Z1038,Z2031,(R u128 Z2900 128),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4167,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1329 82),Z2230,Z3323⟩,⟨Z565,Z1536,Z2376,Z3644⟩,⟨Z810,Z1892,Z2681,Z3858⟩,⟨(R u18 Z1087 18),Z2057,Z2958,Z3979⟩⟩,⟨⟨(R u7 (R Z322 u3 3) 7),Z1375,Z2257,Z3458⟩,⟨Z615,Z1746,Z2446,Z3722⟩,⟨Z935,(R u98 Z1938 98),(R (R Z2748 u119 119) u125 125),Z3884⟩,⟨Z1156,Z2093,(R Z2991 u50 50),Z4056⟩⟩,⟨⟨(R u1 Z408 1),Z1424,Z2307,Z3498⟩,⟨(R Z695 u13 13),(R u67 Z1792 67),(R Z2483 u111 111),Z3764⟩,⟨(R u18 Z985 18),(R (R Z2006 u71 71) u111 111),Z2787,Z3918⟩,⟨Z1224,(R u98 Z2148 98),(R (R Z3096 u59 59) u64 64),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4137,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z528,(R u77 Z1490 77),Z2357,Z3595⟩,⟨Z782,Z1854,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨Z1051,Z2040,(R u128 Z2905 128),Z3956⟩⟩,⟨⟨Z288,Z1344,Z2235,Z3328⟩,⟨Z588,(R u63 Z1569 63),Z2380,Z3682⟩,⟨Z821,(R (R Z1904 u69 69) u97 97),(R Z2699 u114 114),Z3863⟩,⟨(R u82 Z1103 82),Z2064,(R Z2963 u125 125),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z361 7),(R (R Z1392 u95 95) u123 123),Z2265,Z3465⟩,⟨(R u77 Z648 77),Z1763,(R Z2456 u64 64),Z3735⟩,⟨Z950,(R u98 Z1948 98),Z2755,Z3896⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2114 u73 73) u97 97),Z2997,Z4063⟩⟩,⟨⟨(R u1 Z426 1),Z1436,Z2329,Z3524⟩,⟨(R u77 Z704 77),(R u34 Z1801 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3774⟩,⟨(R u82 Z1007 82),Z2011,Z2795,Z3928⟩,⟨(R Z1233 u96 96),(R u98 Z2157 98),(R u128 Z3115 128),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4154,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z545,Z1509,Z2363,Z3620⟩,⟨Z792,Z1867,Z2654,Z3835⟩,⟨(R (R Z1070 u69 69) u81 81),Z2044,Z2932,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z304 7),Z1358,Z2243,Z3339⟩,⟨Z607,(R Z1574 u32 32),(R u63 Z2392 63),Z3690⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u82 Z1114 82),Z2076,Z2968,Z4041⟩⟩,⟨⟨Z396,Z1402,Z2275,Z3471⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z1777,(R Z2461 u64 64),Z3741⟩,⟨(R u67 Z960 67),Z1958,Z2762,(R (R Z3903 u32 32) u96 96)⟩,⟨Z1192,(R u34 Z2122 34),Z3071,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z498,(R Z1443 u96 96),Z2333,Z3546⟩,⟨Z715,(R u34 Z1813 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨(R u82 Z1011 82),Z2016,Z2859,Z3934⟩,⟨Z1242,Z2172,Z3194,Z4114⟩⟩⟩,⟨⟨⟨⟨Z184,Z4160,Z184,Z184⟩,(R u82 Z1319 82),Z2226,Z3317⟩,⟨(R u67 Z555 67),Z1532,Z2370,Z3637⟩,⟨Z804,(R Z1877 u33 33),Z2665,Z3847⟩,⟨(R u18 Z1077 18),Z2052,(R (R Z2938 u59 59) u61 61),Z3972⟩⟩,⟨⟨(R u7 Z314 7),(R Z1366 u59 59),Z2253,Z3412⟩,⟨Z611,(R u98 Z1735 98),(R u63 Z2399 63),Z3716⟩,⟨Z917,(R u34 Z1922 34),(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z1126,(R Z2085 u33 33),Z2977,Z4048⟩⟩,⟨⟨(R Z401 u71 71),Z1414,(R Z2298 u13 13),Z3491⟩,⟨Z687,(R u67 Z1781 67),(R u128 Z2478 128),Z3759⟩,⟨(R u18 Z972 18),(R u7 Z1971 7),(R Z2776 u50 50),Z3913⟩,⟨Z1212,(R u34 Z2134 34),Z3091,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z512,Z1452,Z2338,Z3575⟩,⟨(R u7 Z741 7),(R u98 Z1828 98),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨Z1025,Z2021,(R (R Z2880 u55 55) u64 64),Z3940⟩,⟨(R Z1256 u17 17),(R Z2191 u59 59),(R (R Z3199 u61 61) u64 64),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4132,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1274,Z2200,(R u128 Z3217 128)⟩,⟨Z522,(R (R Z1473 u13 13) u61 61),Z2345,Z3589⟩,⟨Z778,(R u98 Z1841 98),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨Z1039,Z2032,Z2901,Z3951⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1337,Z2231,Z3324⟩,⟨Z569,Z1546,Z2377,Z3661⟩,⟨Z812,(R (R Z1900 u69 69) u97 97),Z2682,Z3859⟩,⟨(R u18 Z1089 18),Z2058,(R (R Z2959 u123 123) u125 125),Z3980⟩⟩,⟨⟨(R u7 (R Z323 u3 3) 7),(R Z1388 u95 95),Z2258,Z3460⟩,⟨Z616,Z1751,Z2448,Z3724⟩,⟨(R (R Z940 u3 3) u17 17),(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125),Z3885⟩,⟨(R (R Z1177 u95 95) u119 119),Z2096,Z2992,Z4059⟩⟩,⟨⟨(R u1 Z414 1),Z1428,(R u77 Z2311 77),Z3500⟩,⟨(R u77 Z700 77),(R Z1793 u97 97),Z2488,Z3765⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2788,Z3919⟩,⟨Z1227,(R u98 Z2151 98),(R u128 Z3110 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4139,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1288,(R Z2218 u111 111),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),Z2359,Z3596⟩,⟨Z784,Z1855,Z2647,Z3830⟩,⟨Z1053,Z2041,(R Z2908 u119 119),Z3959⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1349,Z2239,Z3333⟩,⟨Z590,(R u63 Z1571 63),(R u63 Z2385 63),Z3683⟩,⟨(R Z826 u96 96),Z1905,Z2700,Z3864⟩,⟨(R u82 Z1107 82),Z2065,(R (R Z2964 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u7 Z362 7),(R (R Z1393 u95 95) u123 123),Z2267,Z3467⟩,⟨(R u77 Z654 77),(R (R Z1768 u3 3) u33 33),(R Z2458 u64 64),Z3737⟩,⟨(R u67 Z951 67),(R u98 Z1949 98),Z2756,Z3897⟩,⟨Z1182,(R (R Z2115 u73 73) u97 97),Z2998,Z4064⟩⟩,⟨⟨Z460,Z1440,Z2330,Z3531⟩,⟨(R u77 Z705 77),(R u34 Z1802 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3784⟩,⟨(R u82 Z1008 82),Z2013,(R Z2800 u114 114),Z3929⟩,⟨(R Z1234 u96 96),(R u98 Z2160 98),(R u128 Z3116 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4156,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u67 Z546 67),Z1510,Z2364,Z3632⟩,⟨Z795,Z1868,Z2655,Z3837⟩,⟨(R (R Z1072 u69 69) u81 81),Z2045,(R (R Z2933 u59 59) u61 61),Z3969⟩⟩,⟨⟨(R u7 Z308 7),(R Z1363 u59 59),Z2247,Z3341⟩,⟨Z608,(R u34 Z1719 34),(R u63 Z2394 63),Z3691⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u82 Z1115 82),Z2077,Z2969,Z4044⟩⟩,⟨⟨Z398,Z1403,Z2276,Z3473⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z1778,(R u128 Z2473 128),Z3745⟩,⟨Z961,Z1959,Z2767,Z3906⟩,⟨Z1201,(R u34 Z2125 34),Z3085,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z501,(R Z1445 u96 96),Z2335,Z3547⟩,⟨Z723,(R u34 Z1815 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3791⟩,⟨(R u82 Z1012 82),Z2017,Z2871,Z3936⟩,⟨Z1247,Z2174,Z3195,Z4115⟩⟩⟩,⟨⟨⟨⟨Z185,Z4161,Z185,Z185⟩,(R u82 Z1323 82),Z2227,Z3318⟩,⟨(R u67 Z556 67),Z1533,Z2371,Z3639⟩,⟨Z805,Z1880,(R Z2670 u50 50),Z3848⟩,⟨(R u18 Z1081 18),Z2053,Z2946,Z3975⟩⟩,⟨⟨(R u7 Z315 7),(R Z1367 u59 59),Z2254,Z3439⟩,⟨Z612,(R u98 Z1736 98),(R u63 Z2401 63),Z3718⟩,⟨Z922,(R u98 Z1932 98),Z2736,Z3881⟩,⟨Z1129,(R Z2088 u33 33),Z2978,Z4049⟩⟩,⟨⟨(R Z402 u71 71),(R Z1415 u32 32),(R (R Z2299 u13 13) u61 61),Z3493⟩,⟨(R Z692 u13 13),Z1789,Z2479,Z3760⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),(R Z2778 u50 50),Z3914⟩,⟨Z1214,(R u34 Z2135 34),(R (R Z3092 u59 59) u64 64),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z513,Z1458,Z2339,Z3578⟩,⟨(R Z747 u13 13),(R u98 Z1836 98),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨Z1027,Z2025,(R (R Z2881 u55 55) u64 64),Z3944⟩,⟨(R Z1260 u17 17),(R Z2193 u59 59),(R (R Z3200 u61 61) u64 64),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4135,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R Z1282 u73 73) u81 81),Z2205,(R Z3228 u125 125)⟩,⟨Z524,(R u77 Z1479 77),Z2354,Z3591⟩,⟨Z779,Z1850,(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨Z1043,Z2033,(R u128 Z2902 128),Z3952⟩⟩,⟨⟨(R u1 Z213 1),Z1341,Z2232,Z3325⟩,⟨Z575,(R u63 Z1566 63),Z2378,Z3670⟩,⟨Z816,(R (R Z1901 u69 69) u97 97),(R Z2696 u114 114),Z3860⟩,⟨(R u18 Z1094 18),Z2060,(R (R Z2960 u123 123) u125 125),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),Z2259,Z3462⟩,⟨Z617,Z1752,Z2450,Z3726⟩,⟨Z948,(R u98 Z1943 98),(R (R Z2752 u119 119) u125 125),Z3886⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2102,Z2994,Z4060⟩⟩,⟨⟨(R u1 Z420 1),Z1429,(R u77 Z2320 77),Z3506⟩,⟨(R u77 Z701 77),Z1799,Z2499,Z3771⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2789,Z3923⟩,⟨(R Z1230 u96 96),(R u98 Z2152 98),Z3113,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),Z4140,(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u67 Z543 67),Z1500,Z2361,Z3606⟩,⟨Z786,Z1860,Z2652,Z3831⟩,⟨Z1058,Z2042,Z2912,Z3960⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1352,Z2240,Z3335⟩,⟨Z597,(R u63 Z1572 63),(R u63 Z2388 63),Z3684⟩,⟨(R Z829 u96 96),(R u34 Z1906 34),Z2706,Z3866⟩,⟨(R u82 Z1109 82),Z2067,Z2965,Z4039⟩⟩,⟨⟨(R u7 Z363 7),Z1394,Z2269,Z3469⟩,⟨(R u77 Z660 77),(R (R Z1769 u3 3) u33 33),(R Z2459 u64 64),Z3738⟩,⟨Z952,(R u98 Z1950 98),Z2757,Z3900⟩,⟨Z1186,Z2117,(R Z3015 u114 114),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R Z483 u2 2),(R Z1441 u96 96),Z2331,Z3539⟩,⟨(R u77 Z706 77),(R u34 Z1810 34),Z2525,Z3786⟩,⟨(R u82 Z1009 82),Z2014,(R Z2801 u114 114),Z3930⟩,⟨Z1235,Z2166,(R Z3121 u123 123),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z4157,(R u67 Z174 67),(R u67 Z174 67)⟩,(R u18 Z1306 18),Z2223,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u67 Z547 67),Z1519,Z2365,Z3633⟩,⟨(R Z798 u32 32),Z1872,Z2656,Z3840⟩,⟨(R (R Z1074 u69 69) u81 81),Z2046,(R (R Z2934 u59 59) u61 61),Z3970⟩⟩,⟨⟨(R u7 Z309 7),(R Z1364 u59 59),Z2250,Z3384⟩,⟨Z609,(R u34 Z1723 34),(R u63 Z2396 63),Z3697⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u82 Z1120 82),Z2080,Z2971,Z4045⟩⟩,⟨⟨Z399,Z1404,Z2281,Z3488⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u67 Z1779 67),(R u128 Z2475 128),Z3756⟩,⟨(R u67 Z962 67),(R u7 Z1962 7),Z2768,Z3908⟩,⟨(R Z1203 u32 32),(R u34 Z2128 34),Z3086,(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1446 u96 96),Z2336,Z3559⟩,⟨Z724,(R u98 Z1826 98),Z2594,Z3792⟩,⟨Z1021,Z2019,Z2872,Z3938⟩,⟨Z1248,Z2179,Z3196,Z4119⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4163,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1325 82),Z2228,Z3319⟩,⟨Z557,Z1534,Z2374,Z3641⟩,⟨Z807,Z1881,Z2679,Z3849⟩,⟨(R u18 Z1082 18),Z2055,Z2947,Z3976⟩⟩,⟨⟨(R u7 Z316 7),Z1369,Z2255,Z3451⟩,⟨Z613,(R u98 Z1739 98),(R u63 Z2402 63),Z3719⟩,⟨Z924,(R u98 Z1936 98),Z2745,Z3882⟩,⟨(R u7 Z1135 7),(R Z2089 u33 33),(R Z2989 u50 50),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R Z403 u71 71),(R Z1420 u32 32),(R (R Z2300 u13 13) u61 61),Z3495⟩,⟨(R Z693 u13 13),(R u67 Z1790 67),(R u128 Z2480 128),Z3762⟩,⟨(R u18 Z981 18),Z1985,Z2782,Z3916⟩,⟨Z1215,(R u34 Z2137 34),(R (R Z3093 u59 59) u64 64),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z516,(R Z1469 u61 61),Z2341,Z3579⟩,⟨(R u77 Z751 77),(R u98 Z1837 98),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z1032,Z2026,(R (R Z2883 u55 55) u64 64),(R (R Z3946 u32 32) u96 96)⟩,⟨Z1262,(R Z2195 u59 59),(R (R Z3201 u61 61) u64 64),Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
