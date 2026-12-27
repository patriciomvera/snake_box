import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2569751 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12885540928) (lf 90119) (lf 90119)) (lf 8560118009301034123400) (lf 5436465169) (lf 3187075)) (node (lf 9664848010) (lf 864788446912544936) (lf 119311441764505) (lf 3178821)) (node (lf 84628054252200188107210760) (lf 106115288719541) (lf 128108608643239) (lf 3375481)) (node (lf 53330676293661) (lf 1679561) (lf 133605898215603) (lf 11677319198))) (node (node (node (lf 92919001391241) (lf 16241279043) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 16309215443) (lf 3490065)) (node (lf 7674638256168252833928) (lf 1482805) (lf 14765605018) (lf 3359055)) (node (lf 1269787) (lf 9150449853405299277976) (lf 1117020815994978472) (lf 10939924496)) (node (lf 1400995) (lf 14362935495) (lf 139104664576213) (lf 12214255651))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 26941189316623) (lf 16443449557) (lf 3260709)) (node (lf 14161240211) (lf 16443220149) (lf 53332555800657) (lf 3375457)) (node (lf 103914386186389) (lf 12953559221) (lf 129758144315562) (lf 95667712540696)) (node (lf 1368103) (lf 43435877294091) (lf 16712016089) (lf 16241279011))) (node (node (node (lf 918828892453707914) (lf 16242221170) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719405) (lf 972895731106496662) (lf 3309875)) (node (lf 30238650327059) (lf 100617260679318) (lf 827491) (lf 3178857)) (node (lf 1288046537603203086) (lf 1441187618913386528) (lf 202317388120112) (lf 95667980976156)) (node (lf 3288670247) (lf 13758980237) (lf 14020088509751603462204) (lf 133052584837166)))) (node (node (node (node (lf 9518817198302440800262) (lf 15369502784) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745468587) (lf 101553310987325458780586000) (lf 3285391)) (node (lf 44532435656719) (lf 63225610018867) (lf 136903762026649) (lf 3293509)) (node (lf 88520954929289) (lf 106115288719513) (lf 127558852591782) (lf 3506553)) (node (lf 88521223381137) (lf 1876173) (lf 1099011914909499570) (lf 639006))) (node (node (node (lf 109962438246537) (lf 786510) (lf 109962438246537) (lf 109962438246537)) (lf 7315267629) (lf 1089988771796639890) (lf 3490073)) (node (lf 1812127763) (lf 4094107701) (lf 68725987057749) (lf 3539279)) (node (lf 10537361555) (lf 12617924778) (lf 7315742795) (lf 9664225296)) (node (lf 827437) (lf 7047094345) (lf 9298276040563618513076) (lf 548899))) (node (node (node (lf 13624369291) (lf 827488) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3211559)) (node (lf 86321931657363) (lf 1396146674501828646) (lf 1585320401323098144) (lf 3490145)) (node (lf 121508719730837) (lf 12685058205) (lf 8389501005) (lf 10201186328)) (node (lf 56628540203047) (lf 15772246155) (lf 1024115) (lf 16912449571))) (node (node (node (lf 43433863553039) (lf 16913309820) (lf 43433863553039) (lf 43433863553039)) (lf 4362477615) (lf 53332287348821) (lf 3473719)) (node (lf 47832447049751) (lf 66524279136309) (lf 1876195) (lf 3309933)) (node (lf 35736342749213) (lf 12953559201) (lf 1990771) (lf 10469621788)) (node (lf 7046832169) (lf 15906611405) (lf 16980484317) (lf 12214362166)))) (node (node (node (node (lf 10872832138) (lf 136352327729216) (lf 10872832138) (lf 10872832138)) (lf 15772000427) (lf 47834460741651) (lf 3449251)) (node (lf 97316510998665) (lf 133602945179827) (lf 1117012018962432152) (lf 3227975)) (node (lf 119309428007061) (lf 136901614297241) (lf 7047274569) (lf 3244411)) (node (lf 105563922071704) (lf 56630151028807) (lf 66528306159701) (lf 1875998))) (node (node (node (lf 2885804043) (lf 15704342606) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 6241853525) (lf 3359007)) (node (lf 5570256915) (lf 12416622771) (lf 68725987057693) (lf 3342675)) (node (lf 1286299) (lf 11946770586) (lf 58830516477995) (lf 126453501706256)) (node (lf 1482915) (lf 15638012103) (lf 2039929) (lf 14362001443))) (node (node (node (lf 42333143932939) (lf 16241279072) (lf 42333143932939) (lf 42333143932939)) (lf 96218744414351) (lf 1540279456911376406) (lf 3309867)) (node (lf 954862087250813074) (lf 101717107957927) (lf 63229100089443) (lf 3228003)) (node (lf 8117414157133615939732) (lf 16980091037) (lf 139104127639725) (lf 126454038577176)) (node (lf 100617059377319) (lf 6241787981) (lf 2072701) (lf 11677491246))) (node (node (node (lf 25840603750407) (lf 138553901154406) (lf 25840603750407) (lf 25840603750407)) (lf 4362477585) (lf 53332287348761) (lf 3350935)) (node (lf 118209782161559) (lf 31339772715033) (lf 1892455) (lf 3441009)) (node (lf 53328528793625) (lf 869298094524989600) (lf 64329148424243) (lf 15369207836)) (node (lf 11342766217) (lf 1504245711217672206) (lf 139104664395965) (lf 12214640694)))) (node (node (node (node (lf 4764852231) (lf 786499) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 133605092925651) (lf 3383707)) (node (lf 7674566190327676371080) (lf 16308953267) (lf 14832722075) (lf 3244363)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 352291) (lf 98530627489893313900199942) (lf 112434676543674628493180980) (lf 16643981342))) (node (node (node (lf 9597722763) (lf 14362083414) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 14832804051) (lf 3522847)) (node (lf 10403111059) (lf 12685090997) (lf 16980353229) (lf 3490135)) (node (lf 33537051025429) (lf 35738221912093) (lf 130307900137643) (lf 138548129792016)) (node (lf 1482925) (lf 15638143177) (lf 1693419988130136120) (lf 1335397))) (node (node (node (lf 112710479093899) (lf 15436914790) (lf 112710479093899) (lf 112710479093899)) (lf 96768768655502) (lf 119311441649815) (lf 3457327)) (node (lf 47830433718291) (lf 828762948696850582) (lf 133606435250403) (lf 3424615)) (node (lf 17044242358287) (lf 1581121) (lf 7315726385) (lf 138548666662936)) (node (lf 819750800968704162) (lf 100344827939109294114947084) (lf 8389500989) (lf 11677769774))) (node (node (node (lf 81604190059559036492267526) (lf 136355683172466) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 97318524493969) (lf 66526963769417) (lf 3473729)) (node (lf 117659959222418) (lf 66524816023605) (lf 1612345848116297798) (lf 3539313)) (node (lf 35736342732825) (lf 811075) (lf 63228563054643) (lf 136349911810076)) (node (lf 15637815465) (lf 53331750412361) (lf 2072769) (lf 133053121708086))))) (node (node (node (node (node (lf 155655) (lf 117660629778496) (lf 155655) (lf 155655)) (lf 1400875) (lf 6510223437) (lf 3195139)) (node (lf 11678122127) (lf 797232803100295312) (lf 136903762043081) (lf 3195205)) (node (lf 84122774184073) (lf 101717107974297) (lf 127008828350631) (lf 3424633)) (node (lf 53328528744465) (lf 1745097) (lf 134156727894226) (lf 12214255646))) (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 14430134419) (lf 3522833)) (node (lf 1204243) (lf 3825639475) (lf 120960373571738) (lf 3440975)) (node (lf 17044376608787) (lf 12685041835) (lf 1925227) (lf 95667175669776)) (node (lf 1466531) (lf 15436677319) (lf 139104664576181) (lf 12215148598))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 25841409253391) (lf 14564368533) (lf 3309861)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 53332555800609) (lf 3408225)) (node (lf 103914386186381) (lf 12953559213) (lf 129207784521898) (lf 100065759117336)) (node (lf 30239724216359) (lf 12175328511995280900106) (lf 16712016057) (lf 16241680498))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 35737416622121) (lf 118761685827734) (lf 3326259)) (node (lf 47830836371475) (lf 1515577) (lf 860261) (lf 3309929)) (node (lf 1318945) (lf 1441187618644951072) (lf 202317387923504) (lf 100066027552796)) (node (lf 3825541159) (lf 14832771277) (lf 16980549869) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 126456722931776) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 14027423944) (lf 3293443)) (node (lf 82209907429036952849072140) (lf 63225610002451) (lf 136903761928345) (lf 3342661)) (node (lf 101715094462601) (lf 136902151184567) (lf 127008761233574) (lf 3539321)) (node (lf 106113677893785) (lf 125358554317000) (lf 133605831098546) (lf 14362001438))) (node (node (node (lf 109962438312073) (lf 827470) (lf 109962438312073) (lf 109962438312073)) (lf 7315365933) (lf 1744981) (lf 3522841)) (node (lf 3422740499) (lf 7852204085) (lf 53332555767837) (lf 3244369)) (node (lf 10537361555) (lf 12617924762) (lf 7315742763) (lf 9664315408)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 9150688575524852891828) (lf 1335363))) (node (node (node (lf 13624500363) (lf 1876064) (lf 13624500363) (lf 13624500363)) (lf 1360112928808026126) (lf 1761367) (lf 3326247)) (node (lf 117108257235091) (lf 1396146674501828630) (lf 1585320401323032608) (lf 3514795)) (node (lf 121508719730829) (lf 16980091061) (lf 8389500973) (lf 117657945423896)) (node (lf 56628003266567) (lf 128656552321162) (lf 1024107) (lf 16912769148))) (node (node (node (lf 25840603750411) (lf 128658296356966) (lf 25840603750411) (lf 25840603750411)) (lf 3288719377) (lf 66526426882133) (lf 3506487)) (node (lf 47832446984199) (lf 35737953558569) (lf 1908965) (lf 3342701)) (node (lf 53328528793629) (lf 12953526449) (lf 7852679267) (lf 117658213859356)) (node (lf 7046897705) (lf 1504246261309063238) (lf 16980484285) (lf 12214452278)))) (node (node (node (node (lf 1006706695) (lf 138551351017536) (lf 1006706695) (lf 1006706695)) (lf 129204227498123) (lf 63227757748243) (lf 3482023)) (node (lf 114910844559501) (lf 12148170899) (lf 1117012018828214424) (lf 3293511)) (node (lf 119309428007049) (lf 106115288703129) (lf 7047274537) (lf 3342715)) (node (lf 105563922071696) (lf 56630687899719) (lf 66528306159669) (lf 15435874334))) (node (node (node (lf 5033287691) (lf 16241279054) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 7852466261) (lf 3440927)) (node (lf 10134659219) (lf 12685058227) (lf 12839492372788570325020) (lf 3359063)) (node (lf 1269907) (lf 1548349) (lf 7181262891) (lf 128652524994576)) (node (lf 1417385) (lf 13490512009) (lf 66527500640313) (lf 14362632278))) (node (node (node (lf 86321394720907) (lf 16643981408) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 1540278906820018198) (lf 3326251)) (node (lf 954862087519248530) (lf 101717107957911) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 130307900154029) (lf 128653061865496)) (node (lf 127005338443943) (lf 7315529805) (lf 8389566573) (lf 11677581358))) (node (node (node (lf 43432789794823) (lf 133056611369066) (lf 43432789794823) (lf 43432789794823)) (lf 106114751783085) (lf 66526426882073) (lf 3375425)) (node (lf 118209782145171) (lf 66524279136297) (lf 57731273482311) (lf 3457393)) (node (lf 35736342749201) (lf 581699) (lf 7718330451) (lf 126454307012636)) (node (lf 15637749927) (lf 1712209) (lf 139104127525053) (lf 15369420854)))) (node (node (node (node (lf 2617434119) (lf 827459) (lf 2617434119) (lf 2617434119)) (lf 15771984011) (lf 118211795902611) (lf 3211535)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 14161633435) (lf 3293515)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 136904835915977) (lf 83572547584016)) (node (lf 417827) (lf 98531217785703672605851654) (lf 139104933028083) (lf 16912449566))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 16443416787) (lf 3178789)) (node (lf 12013723795) (lf 12416622741) (lf 14832738461) (lf 3539287)) (node (lf 51129237069837) (lf 68723839311917) (lf 129207851638955) (lf 85772107743256)) (node (lf 1876141) (lf 14564270217) (lf 1693419987324829752) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 15704342629) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 118211661586583) (lf 3506479)) (node (lf 30238650343447) (lf 101167352135846) (lf 1053968771944571042) (lf 3457383)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 7315529777) (lf 10469228572)) (node (lf 1035923583082487970) (lf 14027432139) (lf 8389369917) (lf 15369355310))) (node (node (node (lf 81605370651179753903570950) (lf 138554706460786) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 106114751783057) (lf 53332287234073) (lf 3506497)) (node (lf 1253401) (lf 35737953443865) (lf 1612345848116297766) (lf 3309941)) (node (lf 53328528777241) (lf 696393) (lf 134706483716307) (lf 138548935098396)) (node (lf 12416524425) (lf 5436465225) (lf 2040001) (lf 136351656640566))))) (node (node (node (node (node (lf 548875) (lf 12885688384) (lf 548875) (lf 548875)) (lf 58827026571307) (lf 6510223433) (lf 3227907)) (node (lf 11678113930) (lf 864788446778294416) (lf 119311441666201) (lf 3227973)) (node (lf 101715094462613) (lf 136901614297269) (lf 127558852821190) (lf 3449251)) (node (lf 53330676293657) (lf 1876169) (lf 134156727894194) (lf 12885426206))) (node (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 133605092909203) (lf 3326229)) (node (lf 1812111379) (lf 4094074931) (lf 14094516378) (lf 3457359)) (node (lf 17044376608779) (lf 12684976283) (lf 7315742819) (lf 100065222246416)) (node (lf 1859747) (lf 1646665) (lf 134706483601589) (lf 12885426211))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 16443482325) (lf 3326245)) (node (lf 7748434236364146507923) (lf 1499191) (lf 53332287299617) (lf 3440993)) (node (lf 121508719763613) (lf 12953559197) (lf 1941613) (lf 105563317338136)) (node (lf 56628003282983) (lf 15772262603) (lf 16711884985) (lf 16643981347))) (node (node (node (lf 25840603766799) (lf 16644874360) (lf 25840603766799) (lf 25840603766799)) (lf 3288719401) (lf 118211594469526) (lf 3359031)) (node (lf 47832446984211) (lf 35737953558581) (lf 893029) (lf 3342697)) (node (lf 18144022470681) (lf 12953559225) (lf 202317119488048) (lf 105563585773596)) (node (lf 3825606697) (lf 15906513101) (lf 16980549853) (lf 138550143057966)))) (node (node (node (node (lf 1335435) (lf 128655746220096) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 1728595) (lf 3326211)) (node (lf 97316511015053) (lf 11289920812058490978322) (lf 1117012018962530504) (lf 3162439)) (node (lf 101715094446217) (lf 101717107875993) (lf 1908841) (lf 3187075)) (node (lf 106113677893777) (lf 1630279) (lf 2007157) (lf 786462))) (node (node (node (lf 1138699) (lf 1876046) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 6241820755) (lf 3244315)) (node (lf 5570224147) (lf 4094074901) (lf 68725987057741) (lf 3277139)) (node (lf 10537361547) (lf 12617859226) (lf 7181459531) (lf 117657408552976)) (node (lf 1384611) (lf 14027399367) (lf 9298262528114529304756) (lf 639011))) (node (node (node (lf 7453250302387237781643) (lf 15435874400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510351) (lf 1540279456911474758) (lf 3162411)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 1585320401054597152) (lf 3539297)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 110016824868412175078228012) (lf 10201333784)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 942187) (lf 100067235512366))) (node (node (node (lf 43432789794827) (lf 133056342933606) (lf 43432789794827) (lf 43432789794827)) (lf 4362477613) (lf 53332287348809) (lf 3522871)) (node (lf 100615582834835) (lf 35737953558553) (lf 1941733) (lf 3285391)) (node (lf 18144022437905) (lf 12953526433) (lf 7852679251) (lf 10469769244)) (node (lf 11879653543) (lf 1504246261309063182) (lf 16980353213) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 639043) (lf 1543626759) (lf 1543626759)) (lf 11745452171) (lf 12470512450370236071954) (lf 3514795)) (node (lf 114910844690577) (lf 16308936883) (lf 14832787659) (lf 3342663)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 8121032777) (lf 3391869)) (node (lf 1335331) (lf 56630687948871) (lf 68727597867093) (lf 15704342558))) (node (node (node (lf 2885902347) (lf 16643981390) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 7852499029) (lf 3473695)) (node (lf 12013707411) (lf 12148170901) (lf 16980353237) (lf 3424599)) (node (lf 1269899) (lf 35738221977629) (lf 130307900334283) (lf 133050571571216)) (node (lf 1482921) (lf 14564335817) (lf 1693419988130267224) (lf 786467))) (node (node (node (lf 95117487743115) (lf 16912449632) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688294) (lf 119311441748167) (lf 3359023)) (node (lf 1237015) (lf 101717107859607) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 1067481769849749676) (lf 133051108442136)) (node (lf 127005875314855) (lf 7315628109) (lf 8389566557) (lf 117659421818926))) (node (node (node (lf 43433863536647) (lf 136355146301546) (lf 43433863536647) (lf 43433863536647)) (lf 97318524526737) (lf 66526963769429) (lf 3408193)) (node (lf 100065759912082) (lf 66524279136281) (lf 57731273482279) (lf 3482023)) (node (lf 53328528793617) (lf 614467) (lf 7718330419) (lf 128653330300956)) (node (lf 12416589993) (lf 53331750412365) (lf 1139544861982818492) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 16309199059) (lf 3244303)) (node (lf 7674638256168252850316) (lf 16308920467) (lf 14765670602) (lf 3342667)) (node (lf 7969822190145161576584) (lf 9150449853405433594024) (lf 136904835915945) (lf 85771570872336)) (node (lf 811043) (lf 98531217821732469624815622) (lf 136905641320661) (lf 11677319203))) (node (node (node (lf 11476770955) (lf 15369683030) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 14295916693) (lf 3195173)) (node (lf 14161207443) (lf 16443187381) (lf 16980353181) (lf 3244381)) (node (lf 85835946946058649289785356) (lf 68723839311901) (lf 129758144512202) (lf 10200793112)) (node (lf 1876149) (lf 15638012041) (lf 16712114409) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 15705350250) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 118761685926086) (lf 3522863)) (node (lf 47830836387863) (lf 101167352135830) (lf 1089997568963535010) (lf 3506535)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 7047094321) (lf 10469269532)) (node (lf 1035927981128999074) (lf 14832738507) (lf 68727329366109) (lf 126455514972206))) (node (node (node (lf 81605370723237347941498886) (lf 138555109113976) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 106114751766673) (lf 66526963769369) (lf 3522881)) (node (lf 48930482233367) (lf 66524816023593) (lf 1612345848116068390) (lf 3342709)) (node (lf 35736342732817) (lf 696397) (lf 134706483716275) (lf 286750)) (node (lf 15637881001) (lf 6510223439) (lf 16913465536) (lf 138550679928886))))) (node (node (node (node (node (lf 548883) (lf 12885729344) (lf 548883) (lf 548883)) (lf 10994736873683535806474) (lf 6510223377) (lf 3260675)) (node (lf 1187857) (lf 1466419) (lf 136903762043033) (lf 3260741)) (node (lf 119307280507029) (lf 106115288719529) (lf 127558852821158) (lf 3473785)) (node (lf 53330676293649) (lf 1745101) (lf 134156727763122) (lf 548894))) (node (node (node (lf 110512261243017) (lf 14362001486) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 16309182611) (lf 3424537)) (node (lf 3422724115) (lf 7852171315) (lf 1810525) (lf 3490127)) (node (lf 1270030489893355530) (lf 12013887643) (lf 59930565173323) (lf 105562780467216)) (node (lf 434221) (lf 5973352521) (lf 9298276040563618513108) (lf 12886237248))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 14832803989) (lf 3162407)) (node (lf 10182981059645284720658) (lf 31339772698647) (lf 1585320401323098192) (lf 3473761)) (node (lf 103914386137229) (lf 16980123837) (lf 7315742797) (lf 10201096216)) (node (lf 30239724199943) (lf 13758980235) (lf 1121530463204868280) (lf 16644333688))) (node (node (node (lf 43432789811215) (lf 16912449637) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622097) (lf 1777753) (lf 3424567)) (node (lf 30238650327047) (lf 31339772813337) (lf 958565) (lf 3244397)) (node (lf 18144022470673) (lf 12953559217) (lf 1657384043480219696) (lf 10469531676)) (node (lf 3288670217) (lf 14027432077) (lf 16980549821) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 133053792796736) (lf 1335443) (lf 1335443)) (lf 11611234443) (lf 63227757764691) (lf 3350935)) (node (lf 114910844559503) (lf 12282405043) (lf 1117012018962530456) (lf 3211591)) (node (lf 119307280490633) (lf 136901614297257) (lf 8121032807) (lf 3219847)) (node (lf 106113677861009) (lf 47834058006599) (lf 68727597867123) (lf 827422))) (node (node (node (lf 1812062219) (lf 15435874382) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 7852433491) (lf 3391773)) (node (lf 3422773267) (lf 7852236853) (lf 53332555702301) (lf 3293523)) (node (lf 10537361547) (lf 103366039781530) (lf 7181459499) (lf 9664462864)) (node (lf 1417379) (lf 14564270279) (lf 9298276040562678857908) (lf 1335374))) (node (node (node (lf 24740957888523) (lf 15704342624) (lf 24740957888523) (lf 24740957888523)) (lf 97318524477583) (lf 1540279456911474710) (lf 3244331)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 1859683) (lf 3162467)) (node (lf 8117288054694580748428) (lf 16980091053) (lf 139104127639757) (lf 15369175064)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 207816020082794) (lf 105564793733166))) (node (node (node (lf 43433863536651) (lf 136354877866086) (lf 43433863536651) (lf 43433863536651)) (lf 4362477609) (lf 66526963769431) (lf 3277117)) (node (lf 118207768879251) (lf 66524816023607) (lf 2007269) (lf 3375473)) (node (lf 35736342749209) (lf 12953460897) (lf 7852679219) (lf 10469810204)) (node (lf 12416524455) (lf 1504246261309030414) (lf 139104664527069) (lf 12214599734)))) (node (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (lf 15772016811) (lf 14430150867) (lf 3547567)) (node (lf 6493974569610265067656) (lf 12282388627) (lf 14832787611) (lf 3162443)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 8121032745) (lf 3416479)) (node (lf 319523) (lf 47834057990151) (lf 68727597867061) (lf 16241279006))) (node (node (node (lf 5033517067) (lf 16912449614) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 14564368595) (lf 3490079)) (node (lf 14161191059) (lf 16443154611) (lf 14832803997) (lf 3473751)) (node (lf 1286173) (lf 68723839311925) (lf 130307900334251) (lf 136349106503696)) (node (lf 1876137) (lf 15638077641) (lf 1693419988130267192) (lf 1335392))) (node (node (node (lf 95118293049483) (lf 15435874405) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688270) (lf 119311441748119) (lf 3440943)) (node (lf 17044108140563) (lf 100617327796375) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 18144022421519) (lf 9298023808193998979228) (lf 1135037413527748780) (lf 136349643374616)) (node (lf 127005875364007) (lf 6241755149) (lf 8389501021) (lf 11677728814))) (node (node (node (lf 43433863667727) (lf 138554169589866) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783081) (lf 53332287332377) (lf 3440961)) (node (lf 117657945956498) (lf 35737953542169) (lf 57731273252903) (lf 3506545)) (node (lf 53330676293663) (lf 680003) (lf 7718199347) (lf 133051376877596)) (node (lf 11879653513) (lf 5436465229) (lf 2072825) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 15704342595) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 14295916691) (lf 3293455)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 14765670554) (lf 3391821)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 136904835670185) (lf 9663922192)) (node (lf 1368227) (lf 127008023060679) (lf 136905641320629) (lf 11678277678))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 14832836821) (lf 3227941)) (node (lf 12013756563) (lf 12685058197) (lf 1135028616360984732) (lf 3318163)) (node (lf 86322065875085) (lf 11658900734476825231388) (lf 129758144512170) (lf 10939990040)) (node (lf 1026919682631073954) (lf 1663051) (lf 16712114361) (lf 15704809578))) (node (node (node (lf 918828891648401546) (lf 16241279077) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622125) (lf 118761685926038) (lf 3277107)) (node (lf 47832447000599) (lf 101167352037526) (lf 1089999767986790562) (lf 3539303)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 202317388120144) (lf 10940022812)) (node (lf 1384489) (lf 15906480331) (lf 68726792364093) (lf 128654538260526))) (node (node (lf 96216999387275) (lf 106114751733905) (lf 136903762043093) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 66524816023577) (lf 1612345298024710182) (lf 3252619)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 134706483585203) (lf 1335326)) (node (lf 15637749897) (lf 53331750412305) (lf 3162371) (lf 12885450816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3a43fc4e50a99 0x1c9a440c26b04e2 0x2206440872304d2 0xe2a441c3fd07d5) (w 0x1941234885876a 0x222638c86d6910f 0x1c64318488b8ce6 0x56c446c6730c63)) (q (w 0x22463828656911f 0x224e426850f10a5 0x19f244ac7190ce5 0x225e1b1867d8c2e) (w 0x226636c87050c65 0x18dc1b186150cf5 0x2276090832a9137 0x19dc44fc7050e05))) (q (q (w 0x1bc2451c5b71143 0x1412452c7030e0a 0x12141c548a789b2 0x22ae38c86549153) (w 0x1c0e38187050d89 0x22be2dc88ad899a 0x16d2458c1770999 0x18c436048b38a1e)) (q (w 0x1c0245bc15f116b 0x1c6436048b98e32 0x22f644487009177 0x22fe28788b309f2) (w 0x1b6a398c4070e61 0x225432a48c18c26 0x230e45c8664912b 0x1482462c2c90b6e)))) (q (q (q (w 0xf6c44248c783e6 0x232e38c86ee9193 0x2336076829b05b9 0x1b9a31cc6170c71) (w 0x153431f88cf8dfe 0x1534467868491a3 0x1b2c310454d86fe 0x233e10b825a8c43)) (q (w 0xb72469c1c90489 0xa6419448d58532 0x2366134836291af 0x236e32c86f50c69) (w 0xb6a46ec2170f01 0x237e0ea850903fa 0x23860bb81730e5d 0xd8c26685b30ac9))) (q (q (w 0x16ce33986c10dde 0x238e0d1829d0021 0x16ba472c2ef0591 0x145c2b048e7857a) (w 0x232c36b48e984ca 0x23b646d815c91d7 0xd7c0ae83331139 0x186430986730c6a)) (q (w 0x57a30cc6550cb2 0x1a1232ac17101b6 0x75c283489d8dfe 0x23c62cd858691df) (w 0xd84479c88d02bd 0xd441a2881291eb 0x23e63d9801091ef 0x19ec47dc6cb0d91))))) (q (q (q (q (w 0x23fe37a86a491fb 0x1a9a480c48b023d 0x241632d89038d96 0x132a483c6110ccd) (w 0x1f2c0084909916a 0x1e9e3d380109217 0x1a2a3dbc7b70021 0x1204454490d8c1e)) (q (w 0x243e210845c9153 0x92432cc6130cb1 0x1c6433249118cf2 0x245645085b89227) (w 0xb3448bc9130ce5 0x246e30a866a9233 0x1ad248ec637059a 0x2486319891f8e0a))) (q (q (w 0x1c64359492388a2 0x18ca492c7010d67 0x185c37c4927920e 0x246c16749298aca) (w 0x1e8c008492b8c6e 0x185e30b865c8f47 0x1144496c91f0d45 0xbbc422492f87de)) (q (w 0xb82498c8030fda 0x12e41c5493383ae 0x1fb423787fa926b 0x1acc36049378fde) (w 0x1c5638b87149273 0x214a30ac6150c6d 0x18de3f7880505de 0x190414686090cbd)))) (q (q (q (w 0x20f43d981be8c13 0x1ece340837e8cbf 0x1f2e43487cb037d 0x183e0d5860f0c89) (w 0xb44008804104b5 0x8241968329017e 0x24ee05e849e8c8b 0x161249ec1350659)) (q (w 0x2506274893f89de 0xca24a1c3470655 0xd824a2c32b008e 0x8543db494791fa) (w 0x108c22f49498fae 0x67c0d182e09297 0x253e10b8540929b 0x6aa4a8c0bf0021))) (q (q (w 0x136429f48d191a2 0x2556488836092a7 0x1b044abc7190d41 0x162a4adc3ef12b3) (w 0x1b6427e495d89b2 0x258647f863492bf 0x18444af496387de 0x259646086b692bf)) (q (w 0x34a333c8910ccd 0xafe15f84470292 0x1a8a223c92302bd 0x24bc3c448918e0a) (w 0x75c284492f8f16 0x25a60eb825a92cf 0x57a4b5c50f09f9 0xfbc413496d9136)))))) (q (q (q (q (q (w 0x184c35a86a508a2 0x57c31986350c22 0x1e7c0084611925e 0x24be4a680108d6b) (w 0x34a3d7c7af0021 0x12ec0a7494d856a 0x13a4277858292df 0x25ce10a825692e3)) (q (w 0x25d612488db02bd 0xca20edc19f03b5 0xb724bbc341051e 0x1bca4bcc0ed052e) (w 0x25f62b2897b8c26 0x25fe3ea846f0fc5 0x2606117823b0a81 0x260e27683e50aad))) (q (q (w 0xc7e0d981b9063d 0x26161df840d0949 0x261e01e8043012d 0xc760d981b90639) (w 0xcaa4c4c4170715 0x92a4c5c2b10572 0x1c342ff498d8cce 0x6ac004863b131f)) (q (w 0x264e28685b69323 0x16e24cac5910b71 0x110c069499788fa 0xeee1dd80288887) (w 0x266643a82ef1019 0x266e123889506c1 0x17fe30085ff0011 0x180616688c30b75)))) (q (q (q (w 0xd7a4cec439097d 0xbbc3ab499f8666 0xbbc3e749a185da 0x12c19849a38f9a) (w 0x265e17a8996934b 0x13724d3c1c909fd 0x19a226ec1a509d2 0x1242a149a98c26)) (q (w 0x14fa4d6c0471357 0x150a4d7c2030a8a 0x16ea4d8c043008a 0x232c35049b38a1e) (w 0x1bcc30986789197 0x1bce17787848c27 0x127449ac4b51269 0x4cc21184a4936b))) (q (q (w 0x26e622085aa936f 0xd7c4ddc9170595 0x26fe099849e937b 0x2706117823504ad) (w 0x1a5a36dc9a90db5 0x267c19546978e1a 0xecc1d88200933f 0x270e17a88109353)) (q (w 0x1b624e2c4210949 0x10fc1c549c78e0a 0x22e645c86a09393 0xf2a4e5c1b90509) (w 0x1241e549cd87be 0x199e3338244939f 0x1b6e27e86db0599 0x12924e8c58d0b6d))))) (q (q (q (q (w 0x24a432e49d38792 0x24a60f781da8cbb 0x275e17089d585ba 0x1a0239fc73f0021) (w 0x263e1bf8009131e 0x27662f882c10b5d 0x276e02b83550299 0x16120d6c1ad0021)) (q (w 0xa6417049dd899e 0x278614c833093bf 0xd5a4f1c3430659 0x136a4f2c5f10582) (w 0x941c544db89d2 0xebc1d049e7836e 0x251e4a384c893d3 0x1bda4f5c4070999))) (q (q (w 0x108422f49ed8d96 0x12e41e284a093df 0x27ce222858293e3 0x1f7a4fac41d093e) (w 0x13224e9c5cd13a6 0xebc22f49f788e2 0x245c1b149f988ca 0x182630481aa93f7)) (q (w 0x113a4fec2a70ade 0x13224ffc15b1242 0xf7424f4a01916a 0x3740ad4a03894a) (w 0x281e14c858a940b 0x273e24f89cf0939 0x2826165892702bd 0x16aa505c33d06bd)))) (q (q (q (w 0xd7a2bfc2b70afe 0x25642634915922a 0x1332506c3fd07da 0x1aaa507c4511272) (w 0x1026204837f113a 0xcb4355c04b0795 0x82c0df489d894a 0xca2508c1d30022)) (q (w 0x1332509c2b70582 0x28560ae88b5916a 0x143c23e88ad0b75 0x21542fb8852915b) (w 0xae01580a0942f 0x16124f6c9ed0d91 0x10142af4a198532 0xf242a14a1b8a22))) (q (q (w 0x287e4ac83ea943b 0x246c35c4a21899a 0x288e199832c9237 0x56a512c9270595) (w 0xff42af4a27916a 0x3a4491815a9453 0x28ae07487809247 0x1332516c21b13c1)) (q (w 0x7b40ed4a2f87f2 0x28ce0b587609463 0xb7a51ac1710e81 0x1a2c1bf4a37861a) (w 0x4c4519815a8d17 0x3c43a04a338242 0x199645d86649473 0x28ee06f8185141d))))))) (q (q (q (q (q (q (w 0x28f62af88eb09f1 0x1ae251fc50f07fa 0x86c47146b98d96 0x290e1d1845c9483) (w 0x2fc522c1350021 0x127422285870f3e 0x254424f4a47894a 0x160c2c584450792)) (q (w 0x14d652385350f3e 0x2546366867d1415 0x1d02336c67f0cd9 0x25442644a3b9476) (w 0x291e51582ca92a3 0x29262af89ed098d 0xff444188cb0abd 0x29362fd87ce9497))) (q (q (w 0xb6a527c3fd0ac5 0x6d40ed4a5183b6 0xf7c24e4a5385b6 0x1f6c29a838b07d2) (w 0x2956074815a8a6b 0x109c522c79f1489 0xe2c1f483df0942 0x14d63ed8535083a)) (q (w 0xdfc367870d0d01 0x295e28784f88d03 0x113a52cc1f505bd 0xb6a52dc6c5123e) (w 0x2f416e4a5d860e 0x14740ea850694bf 0x1a16342837e94c3 0x142a531c3a10a09)))) (q (q (q (w 0x1e02463c505118e 0x1e7c00880ef146a 0x29962fb87e4946b 0x1e7c09a81330021) (w 0x1f6c1c58a0314cf 0x167c148858694d3 0x114449c84c694d7 0x1a26344837e94db)) (q (w 0x190c27c86bf0722 0x7942c181ab099e 0x15942c685950b2e 0x1b7437b88b30b76) (w 0x152c36486cb0e12 0xff42878a49098e 0x1b261e2849c8b2b 0x29be2c684cf0b05))) (q (q (w 0x160c2c582b70b5d 0xdfc486864a94e3 0x29ce114854c921b 0x1d0253ac7030b69) (w 0x119c23e845f01de 0x29e60bb878094ef 0xfb453dc9590995 0x133253fc06714fb)) (q (w 0x4d4252495b92b6 0x2a0e23f8a429503 0x2a162a083270949 0x28ee23384891475) (w 0x28ec2e382e3148d 0x13e428682990f9a 0x1bd436586690dba 0xff444186a50d4e))))) (q (q (q (q (w 0x2a141df87d3072a 0x161c1438583099e 0x1f3c54187d50b3a 0x1f7429a85fb0fae) (w 0x3a416546a594d2 0x220c45c88b28d4f 0x22e62a48a488deb 0x1f7251dc0cf0891)) (q (w 0xff445c4a4794ae 0x28e22cac50f0b2a 0x22e63e789a305fe 0x28e62dd88a106bd) (w 0x165451f85dd117d 0x1e743e887d3072a 0x160c26787dd0fb2 0x1f8c3ea87d712fe))) (q (q (w 0x60451045958d4a 0x5041ca83fd0ec2 0x17d43e783bf0fa6 0x17e4224849d093e) (w 0x14d42ca87e5096a 0x1f543eb897f0fba 0x1bd2224c6a514d2 0x1f4c1ca87d712fe)) (q (w 0x1634222849d077e 0x1a943f18a690892 0x1b62224c7d50fba 0x291c44185959122) (w 0xefc3e983950bbb 0x160c24e84cf0fae 0x1f542248441087e 0x1a943f18a690fba)))) (q (q (q (w 0x1e040b88a268893 0x17741c6846501aa 0x127c3a083bf0242 0x119c21f88a9093a) (w 0x1f6c3e98a4307fa 0x1f5c35287e3070e 0x160c2678a690892 0x1a942208a428d4b)) (q (w 0x1b5a224ca690892 0xd1419546a59176 0x1b661ca88828daf 0x298c4bf850d0b69) (w 0x2ec00848918fc6 0x1c64380889108be 0x1e7c3e988830d42 0x1f6c463838d077e))) (q (q (w 0x1f5c220859d0096 0x254c2c585830b1a 0x112429a84d90a7a 0x1c661e2838a8d43) (w 0x136429e87db0d42 0x1132224c5350892 0xbb41b146a1924a 0x19c4b1815c8f3f)) (q (w 0x22ee05a894c9123 0x76226dc1a509b5 0x13bc2d341d9833e 0x16ae27785aa8b4f) (w 0x137a2d6c4ef0b59 0x68c14f44df834a 0x8760d0821c853f 0x16a20eec19f03b9)))))) (q (q (q (q (q (w 0x13bc47345a989de 0x16be27785ae917f 0x14822aac4ed0aa9 0x13b42ab452189d6) (w 0x239e27789b88aaf 0x27622bfc4ef0afd 0x139c2cc4925888a 0xe761b9839c8b33)) (q (w 0x81a1e1c3750785 0x138c28c42078332 0xa360cd828c8a33 0x73a20ac3770829) (w 0x65c0e641cf832e 0xe6e1b9839a839b 0x13521ccc3730731 0x67426944d5833a))) (q (q (w 0x135e0ce84d689a7 0x2842273c4e713f9 0x6bc322494d8342 0x182e30580088c8b) (w 0x22306c60d0011 0x181400446038c06 0x2630380088c0b 0x6aa303c63b0355)) (q (w 0x18fc0d5463b8c7a 0x18fe32081aa8c7b 0xdfa0d5c6430355 0x1a1c1bf46418d06) (w 0xf6634f83d886ff 0x173a321c7110b9d 0x1c5c31745cf8e26 0xf6638b83d88c5f)))) (q (q (q (w 0x18a2313c7050c4d 0x19fc31146298d96 0x18ae33f862a8c47 0x1a3233fc70d0d9d) (w 0x1c3432346838e1a 0x1936386864c8c8f 0x18ea301c70f0c05 0x1c3c320463b8e1e)) (q (w 0x1a1e37f86d08c83 0x1812346c6ff0d21 0x1bfc31e46058dfe 0x1a1637f86848c7b) (w 0x18fa004c6ed0011 0x1bb41bf463f8dda 0x187e35f861e86ff 0x1a6a348c6bf0d25))) (q (q (w 0x1afc35746938d7e 0x182e35f860a8d37 0x1892344c6bf0d11 0x19c432546258ce2) (w 0x194e33886528c97 0x1832331c6710cc5 0x67c008460d8ce2 0x6c60d88010833f)) (q (w 0x420d2c1a50021 0x6840084195832a 0x68e0d180108343 0x420d7c1af0021) (w 0x1ee400846718f56 0x1abe3bf80108d3f 0x4235fc7bb0021 0x1d7c00846cb8f86))))) (q (q (q (q (w 0x1b463e380108d9f 0x42376c7bf0021 0x340df40118e42 0x3e00781be801b) (w 0x134a0dfc37909a9 0xde426b44d386f2 0x6fe27081be89ab 0x1352269c4e109a5)) (q (w 0x13a426f44d589c2 0x137e21d857e89af 0x139a270c4ef1249 0x1a8445944e78336) (w 0x1a8600681a28aff 0x87237fc0470439 0x1c16198832b045e 0x158a386c00b0182))) (q (q (w 0x1c461b0870f8c26 0x27ca389c60b0cc1 0x10ec2c547178872 0x25840ae47218b0a) (w 0x183a3bfc3f10ebf 0x163450c47ab8676 0xd8c45085ba8f73 0x3400786b48f77)) (q (w 0x1f0e0e085088f7f 0x27723afc75f07d9 0x4c43b047c7850e 0x103424f49259416) (w 0x232c1f549638242 0x151429e49b98abe 0x2776119855693b3 0x35423149f38a86)))) (q (q (q (w 0x1b8e34486e293fb 0x284622f80b90d69 0x127c05c80490d69 0x127a534c45f093a) (w 0x4842504a838242 0x10341df849c950b 0x2a260908a54950f 0x2a2e1b186130ac9)) (q (w 0xe723dfc7db0f7d 0xfb44418a8d8032 0x7042834a8f87fa 0x19f43544a918a1a) (w 0x1a6e34d86d29527 0x2a361f68a8d07d5 0x29c254aca790f9d 0x136429e4a9789b2))) (q (q (w 0x2a6e2fc8a949533 0x2a762dd82ab0b31 0x2a7e2d084190b05 0x16122daca9d0b69) (w 0xf3c1f54a9d8b46 0x543064aa187a2 0x2a8e1f783eb0066 0x113422880ad0829)) (q (w 0x105455186b0954b 0x2b62268451015a 0xdfa358c8b10f01 0x10343568449074a) (w 0x1f443ec844d154a 0x1074224437f8fc2 0x1ac2552c7db0716 0x2aa63848aa791f6)))))))) (q (q (q (q (q (q (q (w 0x12ce34286bd0965 0xf0a35ec3530019 0x2aae1f783eb0066 0x157c2b283d514e5) (w 0xe342314a738a1e 0x29a62108a68955b 0x2a92372c60f0dc9 0x2643914aaf878a)) (q (w 0xffc0b1803d0086 0xeb426384c90d6a 0x247c29a86c50766 0x12542268a990a86) (w 0xe3426c840d084e 0x271409784be8e47 0xd7c47e84c89563 0x2a5c1c184489567))) (q (q (w 0xee422e4ab58fb6 0x2ade224839f114e 0xf241c083831561 0x1ad2558c4210892) (w 0x127c1e48ab98266 0x2af62538abb893a 0x1ad24e9c13513a5 0x2afe24c832b052e)) (q (w 0x2afc55ccab90949 0x274c2e487e50bda 0x14343e188e4957f 0x268c2dc85bb0ade) (w 0x2aec55f87c38f9a 0x17243f285f90f9e 0x1b1444f86cd0cda 0x1f7c1fe8abd098e)))) (q (q (q (w 0xefc55c49a38b9a 0x274c4d1838d1106 0x2af426386c112ae 0x268e2e687df07fa) (w 0x237c15c822f0f7d 0x30c4bc832b0662 0x128246fc6b50182 0x1f3a55cc1350792)) (q (w 0x17a42a047c38f86 0x86c55fc3c91572 0x1f8c3e188df1583 0x1f942e687df0bf2) (w 0x1ac23e1c7e10b92 0xe34226891f0d8a 0x2aa4553866b0f86 0x25fc1fe89a3081a))) (q (q (w 0x17e43e787e30faa 0x1f0e3f085c90fca 0x12bc1e0805107b1 0xe5c06c833f0bfe) (w 0x1134227866f0d12 0x1454303863f0356 0x89c13785590ada 0x16e42dd8995055e)) (q (w 0x1acc44f835f06c6 0x1b0436186c50cfa 0x61417f84cd0d9a 0x17e43e787c30e82) (w 0x1e743e887d907fa 0x1f944bf87d50fc6 0x22ca028c7e10b92 0x1acc44f844d0ada))))) (q (q (q (q (w 0x291a06cc6c10d8a 0x15fc35b856b1182 0x131c55e840d089a 0x1f741ca83fd01b2) (w 0x25fc3ea87e300a2 0x1463f085cd0fbe 0x36609a83c90945 0x46a1cbcaa30d39)) (q (w 0x28cc3c043c19176 0x28ac227840d093e 0x1b3436086390d66 0x8cc1c0855687b3) (w 0x136454c85430a6a 0x162c06c88e28ab3 0x109c35a457f89b2 0x15fe0288ab90afe))) (q (q (w 0x17fe55a84950ab1 0x1f0e28583b10a0d 0x237e26c85e50b05 0x151428683fd1491) (w 0x12543918a99114e 0x15fc25385ff11be 0x15fe028897f0faa 0x8722ffca67093d)) (q (w 0xcb2391c331069e 0x269425048df868e 0x268e14c86b5026a 0x268c3e683d90d61) (w 0x1f542fc87cf07fa 0x1f7c2e587e512fe 0x1442ff84270afe 0x5ac5008a5487b3)))) (q (q (q (w 0x1f3444e81210f02 0x17942f685870532 0x129c028897f0faa 0xf6425e87610972) (w 0x15fc3ef85cb0fca 0x161c2f8832a8bff 0x22762f6832a8d63 0x296c26449a38532)) (q (w 0x1acc515844e9403 0x1f341fe84c70d82 0x17fc20684971346 0x172c3f283d9094e) (w 0x25fc3ea857f0fbe 0x29bc37a43d980a2 0x1f7424e83bf0bba 0x1441ec87dd072a))) (q (q (w 0x15fe3f187d512fe 0x17fe2d788bf14a5 0x2b4226842f1165 0x1b144ab86b3113e) (w 0xe541fe84c70d82 0x268e098832a8deb 0xe0c2c384bf09c2 0x1f7c22482990702)) (q (w 0x1bd2515c7e50b96 0x1f742bf86f5894e 0x25fc028856907b2 0x1f443ce87e30faa) (w 0x12841df86d88aff 0x109c52286b711fe 0x1f741ca840d089a 0xf644bf857f00a2)))))) (q (q (q (q (q (w 0xf643ee86f50faa 0x1e743e880510ad2 0x1464bf87d50fc6 0x289c1c680d508c9) (w 0x1d843c0816b1442 0x12740908131077e 0x108c35a43d9893e 0xcb4159829e8aff)) (q (w 0x15fc55d46f58662 0x1f842e687df1572 0x289c3c0457f80a2 0x119c1fe83d892ff) (w 0x28821ecc42114d2 0xf642bf4a3387fa 0xdf42da43d980a2 0x183c37586fd10fe))) (q (q (w 0x16ec11481e50556 0x25ec44f85651166 0x131c52486c70d8a 0x24240ad42298a1e) (w 0x15fe2b782ca8557 0xd7c07f813912fd 0x121406a88b90e82 0x2a6c22e84650f9e)) (q (w 0xff42e487e50bf2 0x1f742b588b28dd7 0x1bac1c6839f148e 0x19f43158889113e) (w 0x131c36686c10d8a 0x29dc35a46eb87fa 0x1ad2375c9d30dd6 0x1f942f485410436)))) (q (q (q (w 0x1f842e687df0b92 0x1d843758423092a 0x17243f28935097a 0xf6425387db0fc2) (w 0xcc2375c7e300a2 0xbd416548b991c6 0x25fe14382990f9a 0x28d43a082f51159)) (q (w 0xe3422e8465090a 0x4c44e283bf0bba 0x1f7453884bf099e 0x2adc55883810706) (w 0x172c3e687df0892 0x1f8c3ed87e51456 0x161a4e9c3fd0842 0x1b34336897f0bca))) (q (q (w 0x121406a84c70e82 0x129c22e846508ce 0x14942ee497f87fa 0x1f641148a490a52) (w 0x1f7428783fd0f3a 0x26e429287de8453 0x27141df83c90bba 0x8a453b86b5026a)) (q (w 0xe341cf87dd0a1e 0x274c2e8893512fe 0x1bac2b4842107fa 0x1f8c3ed83d9094e) (w 0xa542c2405180a2 0xf66096832c8453 0x30c38645dd8436 0x1bae45387dc8d6b))))) (q (q (q (q (w 0x150c29e82110aad 0xd0c108832c8e1b 0x25fe2a4855e8fb7 0xefc25049b987ee) (w 0x28ae14c82da93a7 0xe2a028c0510fad 0x277251ac4bb096e 0x277629e854307d2)) (q (w 0x2aac522c6970f65 0x11b41ca83cf148f 0x10c621883fd0db2 0x158a371c6e30a31) (w 0x7642834a5b9196 0x29be2f9832c94cf 0x11fe241847f0715 0x29de2548469098d))) (q (q (w 0x2a6e28283af14c5 0x2a8e24584890715 0xf0a541ca8314a9 0xf8c4424aa78d3a) (w 0x52408f4885887e 0x2ad62a7838a9553 0x158c1d581e90dc5 0x4ac24f41e98abe)) (q (w 0xcb405f829e8dc7 0x3745074ab78652 0x17245324abb82e2 0x1a72532c7e100a2) (w 0xefc4ec4abd8c1a 0x2b0e14b82e093b3 0x472562c2c10b59 0x2b2618d8ac78042)))) (q (q (q (w 0xebc54d84550891 0x117222ac8a709b2 0xca21d8c4490762 0xec254dc2990422) (w 0x2abc2ac43b18842 0x109c2c54aaf8a36 0x2b361e584a29597 0x2a12567c3e30715)) (q (w 0xa641954ad1894e 0x2b562e587de95a7 0x14421084830892 0xff45554ad794ca) (w 0x13e4267853c95b3 0xe5422686b71182 0x10341e28a990fba 0x2b542248535154a))) (q (q (w 0x2994233850d0772 0x1e0229acad70faa 0x112424587411576 0x286c522444988ce) (w 0x29dc1e785d71556 0x25ec36286d9098e 0x113435b891f11fe 0x1f641fe8449081a)) (q (w 0x148c23387d70fa2 0x14d422a87dd072a 0x2b5c3ea8a6500a2 0x167c14a85868893) (w 0x14d653b80ac88ab 0x17dc3f2844915a9 0x29e4265444980a2 0x2a562fd8a94948b))))))) (q (q (q (q (q (q (w 0x1bae1c683950dd5 0xdfc34c846d0d09 0x1f6429186eb1556 0xdfa552c5690fa2) (w 0x15a43758aa50982 0x113420883968983 0x255c359837f1556 0x29b452486c10a92)) (q (w 0x1f7c3ce87d1098e 0x5dc03c439787fa 0x132c30f8017030e 0x222447d86d309fa) (w 0x28f437786f709aa 0xcc52385491372 0x1f443ec86d907de 0xe5c234846d07fa))) (q (q (w 0x1a0426a4079872a 0x1bbc27c89b90c3f 0x1a063518957138e 0x11a434080791499) (w 0x1f741ca839708da 0x15a43e887d9155e 0xec43ea850d0fca 0x10c429a40798fbe)) (q (w 0x1bdc4ab86b311f6 0x175c1ca855f0dde 0x2abc1fe80790fba 0x1f6428683b10faa) (w 0x1f7c2b4879d0fa2 0x22e203cc7e50b96 0x238c4e2858b0a76 0x29a42108ab11422)))) (q (q (q (w 0x104455e83c2872f 0x1134019801506fa 0x1acc44183ef015a 0x131c53686c112ae) (w 0x2604196401587fa 0x1efc49282110067 0xb8c18a831b0f9e 0x1f942e38a950bf6)) (q (w 0x12942bd89dc86fb 0x1f3c1ad89250942 0x16342f085fb152a 0x25ec38a856306fa) (w 0x1b3436386c30cfa 0x152453c84cb0fca 0x1f644418a47077e 0x1f3c234846d07fa))) (q (q (w 0x5423887410bf6 0x1f443ce85690dd6 0x172c3ef83970faa 0x11243eb80790fca) (w 0x291200ac05114ca 0x1f3c00a88ff0d8e 0x1443eb83fd0bf6 0x286c2ac87dc802b)) (q (w 0x25ec4418a47077e 0x1f7c3e887d911fe 0x28ac3e6437d87fa 0x70430782e305ca) (w 0x144c27f826d06be 0x158c0f484d50f9e 0x1bbc36985fb0abe 0x255c3458689138e))))) (q (q (q (q (w 0x130423684c30d46 0xdf433c86b706fe 0x1e743e887d907fa 0x175c2ed85690b62) (w 0x1f5437584ad0952 0x1f7c00a84a714d2 0x112403c87e50b96 0x17dc53280510fae)) (q (w 0xa64528401580a2 0x135433f860680a3 0x7a6160832a80f3 0x17d21beca350941) (w 0x32c062437f89be 0xe5e38184c88197 0x183a1d8c6410d1d 0x57a208c26d04de))) (q (q (w 0xf744e4443181d2 0x130609a8a2c8893 0x130e21280f308bd 0x129229ac59d0b05) (w 0x160a2acc4270266 0x225c366457b883a 0xe041c3848c8c83 0x1a0614e8330891b)) (q (w 0x1b0e2af89ed0999 0x1b8a375c46f0999 0xee446346e3884e 0x29d426647038a0a) (w 0x1e764f685648e83 0xcaa3dfc40713d6 0xd4c0a647d991c6 0x5600a87d28fbb)))) (q (q (q (w 0x13323e9c0db1411 0xf8402f47df8f3a 0xf8605e819e80bf 0x225e303864d040d) (w 0x190617f86410999 0x1e0a45cc2150659 0x12c44a8492582ee 0xcf4258894692a3)) (q (w 0x27ae2fb89369373 0x256a508c2ff0ff5 0x117c2328467071a 0x28f610b83309437) (w 0x150a522c0470341 0x1dc3f54a4d89b2 0x11f417f8ab294cb 0x29d644a824694d3))) (q (q (w 0x29e619682b30661 0x1fcc007800d0f45 0x2a96098832c952b 0x2aae22084370b05) (w 0x283a557c1d30a11 0x85c196415982b2 0x2aee26c8aaa9563 0x141a223c0dd088d)) (q (w 0x129c2644abd83a6 0x2b5e14a832895ab 0xfb2445c88b09f5 0xe0c248495992b2) (w 0x5c43f7448f891e 0xa7419544918f06 0xd44094815095b7 0xd541a98a9495bb)))))) (q (q (q (q (q (w 0x9a428787ba95bf 0x16ec45e84fc8f77 0x174c44f88b2917b 0x143c2638a490d8a) (w 0x2b861fe87ea9493 0x27ce54c84d913e5 0x2b8e3d188e31595 0x2b9614a859f0b09)) (q (w 0xca2573c1d304a9 0x2a52574c32d017e 0xa32575c313062e 0x1d32576c2a70cc2) (w 0x2bbe1768637090e 0x127a0bfc17f0eb5 0x23ac27d4af1926a 0x14340e0860091d7))) (q (q (w 0x922579c5050a16 0x10fc24f465d8cba 0xacc1ab4af58716 0xd8a57cc23515ef) (w 0x2ec0d149199232 0x128421c8ace95f7 0xebc1d14acf894a 0x108c57ec46508be)) (q (w 0x2c06210858a95ff 0x10842c182b70b15 0x2c1611189909607 0x2bd2583c2150de9) (w 0x75c16f4af59406 0x6840cf825a9613 0x246617689189617 0x141428581f303b1)))) (q (q (q (w 0x2bbe57787ee83b3 0xcb41988341053d 0x2c3e1f48556961b 0x181a588c39f0715) (w 0xec41cc4b138c9a 0x9a43cf439986e6 0x1e7e44a82448763 0x225633989130591)) (q (w 0x155a562c5f11589 0xe7c57a4b158476 0x118a57ac46508be 0x1c8c1954b17873e) (w 0x10a421c84a08e47 0x10e42144b199502 0x2c760e4884c9637 0x91258fc0bd0b0d))) (q (q (w 0xf7c2a14b218382 0x1dc38f4b238a7e 0x1943954b2580d2 0xfba593cb250f12) (w 0xff43954b29872a 0x2cb620085649657 0x1fba361c3fd0d85 0x25642664b1d963a)) (q (w 0x3a4227495987fa 0x1e140ba8726965f 0x1dc3c54b31900a 0x2cd625884c89667) (w 0x58c05088e11661 0x2ce60748a08966f 0xfb259dc4210b05 0x9a44004b3d87fa))))) (q (q (q (q (w 0x14fc58a832c967f 0x257c3514b159646 0x1e124afc3950db2 0x220a5a0c80100ee) (w 0x14fc1df854514b6 0x13e252dc3fd0a86 0x1acc444844d0ae6 0x9ec4074b43872a)) (q (w 0x343654b458e6a 0x9cc3504b4790c2 0x67c12a4b4984ee 0x325a5c00d0342) (w 0x2025a6c6af0f22 0x1040cf4b4f8082 0x2ba45a8c25704aa 0x2d2e0078b4a96a7))) (q (q (w 0x8245a9cb530659 0x1e2a5aac7911696 0x2d5e233846f08be 0x19125acc13316a1) (w 0x3c5a64b5b846a 0xd3c3224b4d8f22 0x2d7600787a68c8b 0x2d7e4048209042a)) (q (w 0x2d76404800d16b9 0x22fe2c28721117d 0xcaa1cbc3970b71 0xe825b0c331045e) (w 0x13642854b638f86 0x202c1ca880296cb 0x2da626c850696cf 0x9525b5c2b90651)))) (q (q (q (w 0x2ada5b6c1f503de 0x154429f4b6f869e 0x8244e0832c96e3 0x2dae1588b6a96e7) (w 0x2dd63bc847d0e75 0xf2a5bbc42515f9 0xcc25bcc4a51406 0xe543f54b7b853e)) (q (w 0x27c1f3806096fb 0x14342834061812e 0xe142758a6296ff 0x1294061832a870b) (w 0x3d422f4b818266 0x2e1610a81a09707 0x95c12a807f033d 0x22541ae4b87970a))) (q (q (w 0x2e2e1198b4c9713 0x8dc0d981b916a9 0x4bc2504b8d8476 0x12c29e4b8f8792) (w 0x11c1954b918a7e 0x2e561fe84ca9727 0x9a45cbc50f0ac1 0x2e6e01181169733)) (q (w 0x24b6226892d07d5 0x1aea5cec3511549 0x4c424f4b9f8c2e 0xee41d788a69743) (w 0x2e8e28e85068773 0x238a5d2caf50741 0x10943574ba78096 0x162c21386ae9753))))))))) (q (q (q (q (q (q (q (q (w 0x2e9e26c804b174e 0x2eae21383c90d5d 0x29c25d6c9050491 0xe0c5d585830bc6) (w 0x13645d3853f0f22 0x2fc05d8ba48bc7 0x1c841e4841d0d5e 0x2e9c59185e30716)) (q (w 0x27ca2f1c4d90f22 0x2e9626c8387153e 0x2ea45d28ab514e1 0x178c54c84d90f22) (w 0x150c1d089c5008e 0x26a55ac4d90bc6 0x92c1228b2704ba 0xfbc1ff878c974b))) (q (q (w 0x2c9604d871f164a 0x13642f1821b0a85 0x2fc2f784a2974f 0x109c2c1858b14e2) (w 0x2ad41c18ba70d5e 0x13643c885e31532 0xe045d589f28bc7 0x2a6428e8b8a8bdf)) (q (w 0xe2c38c8a631646 0x13643c88ba90bde 0x17be2f1859f0b3a 0x13642f788e30b15) (w 0x161406186ae8bdf 0x17be26c85ef0b06 0x17dc2f782131439 0x2c8a38cc4d90bc6)))) (q (q (q (w 0x1c645c885571482 0x178c2fb85ef09b2 0x2c944828ba48e33 0x260c3c081ed03e2) (w 0x8cc10c803d169a 0x1e060e087890406 0x1c642c58bab0a85 0xe343c0498389b2)) (q (w 0x141c0258a991362 0x260c1098b4d0a3a 0x16142cf85f70bde 0x84e26c85e30e32) (w 0x168c290838113e5 0x14e45a68ae50452 0x136428581f30466 0xcaa2cfc213114e))) (q (q (w 0xb042cf8a990936 0x168c3c885a514e2 0x13645728229056e 0x167c1088b4c8b3f) (w 0x229c26c850b03e6 0x8fc0ec459f8426 0x168c5d585828b4b 0x142c0f98551169a)) (q (w 0x14fc2a18213114e 0x7622f1c4d90b3e 0x16bc2c28b8d0532 0x142c0f985210706) (w 0x155c0dc8213114e 0x167c29f85e31646 0x16742bd41d989b2 0x1e440ec851b0716))))) (q (q (q (q (w 0x167c5918213114e 0x11cc3a641d989b2 0x11c4429421388de 0x1d2a28dc2130eae) (w 0x1cf22bdc83908fa 0x15ec422459f88fa 0x11c441345e38a36 0x11f43c645ef8e92)) (q (w 0x10c12a47198f32 0x1cf42fd87188f03 0x108c5ab47198f0a 0x260e237878b01de) (w 0x1e5a3c0c78104b1 0x7cc12c4a4183b2 0x74c5a54a9983f2 0x2bea55ac4e909b6))) (q (q (w 0x2c96195832d042a 0x158a5abc4a7093d 0x1b0437784c70bae 0x175c2634b8b92ae) (w 0x81c329869c971b 0x185c12380370786 0x15242a58b8d0d9a 0x6a41034b8d8ac6)) (q (w 0x1a6434e86850ca6 0x131c01b84ad0786 0x185c47d824714ee 0xe3c5c686f90dee) (w 0x2e2c1f683ef06ea 0x61c3c641a987fa 0x284a342c8e10e3e 0x28d40aa4699842e)))) (q (q (q (w 0x23861e285408d3b 0x29de13e827f1529 0x47a5c5c1750fdd 0x2e2c3c14b8d819a) (w 0x2a8c18a8b8c9717 0x2b162228ac4974b 0x2baa02fc03f00bd 0x1a145984aeb8612)) (q (w 0x84e109857a9663 0x2bb22bdc00f0d41 0xd6457746a18ade 0x29c64b88a7095db) (w 0x2e924dcc1811371 0x2c5834aef837a 0x29a60c28a68960f 0xe541ff806907dd))) (q (q (w 0x181430e807c974b 0xd1c1a085ae80fb 0x21540b5877a8c3b 0x1c842d78584974f) (w 0x229e1d088a69753 0x2eae41b83ff0e71 0x2ebe38e83ff0ed1 0x2ec618383011695)) (q (w 0x24b25d9c39509f9 0xe544384bb5872a 0xe543c44bb7906e 0x141c3e185209773) (w 0x2ef61fe87889777 0x2efe438850f10f9 0x95a5e0c58109b9 0x1b9428c4bc3808a)))))) (q (q (q (q (q (w 0x1cbc20088288dcb 0x14fc5918556978b 0x21b42878878978f 0x21ac28788749793) (w 0x2f360078b0a9797 0x2194006800f0da1 0x2d8e5b1850a979f 0x2f4626b85810949)) (q (w 0x117a5e9c21716a5 0x2e407a4bd58876 0x2f6605c832a97af 0x25dc37fc6ff0655) (w 0xb725edc3410372 0xa6445f4bdd81e2 0x2ea40ea84da97bf 0x2f8e14c8a2b17c3))) (q (q (w 0x1e325f2c885093d 0x7b45154be788de 0x13a45d84be980a2 0x3400781a49763) (w 0xa3c2bd4beb89d2 0x34007819e97db 0x10ee21d85ac97df 0x2a9231fc63f0cdd)) (q (w 0x143c2db466f842e 0x2fce099868097e3 0x2a921b7c36f16a5 0x48c3064aa5868a) (w 0x4c42504125824a 0x2fde09a833097eb 0xcb25fcc3c91501 0x2fee1988bed069a)))) (q (q (q (w 0xcc25fec27917d9 0x10443454bff8172 0x2e402086ae9803 0x11941d789c89807) (w 0xebc24949c988be 0x30160208968875f 0x1282603c39508a5 0xa3c2d64c09808a)) (q (w 0x1044e045ad8532 0x2f1a605c3290662 0x26c44674c0d8686 0x2f1c11b853e981f) (w 0x304e135871e9823 0x159438f84010f11 0x305e0fc8bba982b 0xb7260cc0b90d5d))) (q (q (w 0x75c16d4c1b81e6 0xb7c0ea8bec983b 0x9dc5734c1f85ba 0x2b61ca80ac9843) (w 0x1e2c2108bf90d5d 0x292438c846f1306 0x1e241fe85cb0f2a 0x17ec3cc85c90f2e)) (q (w 0x1e3425883590f26 0xd143ad83470f36 0x1e5c0ec87948e33 0x1e5a0ecc5c90b96) (w 0x76438c49838b92 0x180238cc3470f36 0x308e17a847301be 0x30965b58b6d17d5))))) (q (q (q (q (w 0x307c613cafb05b5 0x30a60ea850703fa 0x2862615c34b0655 0x12c4e241e983d2) (w 0x3c39f4c2d808e 0x1bb2617c74f001a 0x30c642e800f001a 0x682619c20915d1)) (q (w 0x2fac5d44c35801e 0x30e61858307186f 0x20b4007800d0f5d 0x20bc0e487ea9877) (w 0x3a406d874a987b 0x1b6e0e486da987f 0x3106006800f0f6d 0x30fc3a180dd0fd9))) (q (q (w 0x72406d87509887 0x5b40b8872e988b 0x31064258c4082db 0x2164006800f0d7d) (w 0x2d1e0078b46988f 0xfb2624c1c912e9 0x21ba482c247120a 0x127a625c7fb0392)) (q (w 0x31362108a031392 0x313e1d683b5121d 0x31465ca8077116d 0xb32629c07707e1) (w 0xc45824c5581d2 0x24aa62bc249048a 0x2bec22f4c5981d2 0x15042f484a098b7)))) (q (q (q (w 0x31761e480430082 0xcc262fc1690f19 0x4d410d85431782 0x199c1644bc19502) (w 0x80c4a481c904d2 0xcb43f78637050e 0x17b450c88050b0a 0x21442fc85f70bca)) (q (w 0x136c2e585cd10aa 0x4d42508bc1109e 0x3102333c00b09e2 0x95c12d8b7303da) (w 0x2526198832d0566 0x1fbc31b81c91711 0xf244274b89900a 0x2e444274c618b96))) (q (q (w 0x318e42884dd0b9a 0x318c14c82691711 0x17e42fb85eb100a 0x25243eb8c6110aa) (w 0xcb41988333050e 0x199c02480450096 0x2526471866789e2 0x2e2651e849b129d)) (q (w 0x9a40e4888b06b9 0x133c26d8b890fae 0x13c44a485850b0e 0x174450b850f100a) (w 0x17dc2fc86370fde 0x222e2f585e70666 0x9a40e4879f06b9 0x14fc10182170fae))))))) (q (q (q (q (q (q (w 0x214426e85cd109e 0x13c419985eb1116 0x17e431b87ef100a 0x15ac27d488b8bee) (w 0x227c4e389498b6e 0x9144d785609713 0x213c5c486570de2 0x13c442884dd0b9a)) (q (w 0x9a42e88a170a1e 0x213a4d7c5f9100a 0x151429584cf0a7e 0x25ec460856109f6) (w 0xca414382c90cd2 0x174450b850f0406 0x9a444585f70c6e 0x1fbc0e485f9100a))) (q (q (w 0x13ec2c687c69713 0x241c4e385b711ca 0x2e241228657113e 0x201413481c9135e) (w 0x1fbc2e88a170a1e 0x1f1e2fb85f90c6e 0x26be10b8ae90f6d 0x2b6a54ec2951539)) (q (w 0x173442887b70266 0x1f1c3eb89af109e 0x281a3e3c6671116 0x136c428888b884e) (w 0x31024d7c5230b9a 0xd3c17082dd03de 0x28f457480b90696 0xa5c4d7884f042e)))) (q (q (q (w 0x5bc3dd49af8f6e 0x2e263c6874d0bc6 0x2dc2630c16f0f19 0x25e43a64b718422) (w 0x1eea631c2e305fe 0x2e22630c5e318c2 0x1f5c2fb89791836 0x318c14b84f1135e)) (q (w 0x20143e386670f6e 0x2e262e88a170bf2 0x3b43a680f318c1 0x318c5c489291586) (w 0x1f1c4d787d70f6e 0x17e42fb8a17100a 0x1f1e33384f10ba2 0x109c198853b140d))) (q (q (w 0x28624d7c1330ab2 0x30e25c4cbdf0b7e 0x31861b283011536 0x20a2631c5bf0b0d) (w 0x912632c78d00ee 0x9a41b04c678406 0x31ae318867318d3 0x109c340853b0b15)) (q (w 0x1edc47181330ab2 0x17242e58851109e 0x199e33387c710aa 0x1f1e14d8b1f05b9) (w 0x68258fcafb163d 0x1dc4ba4c6d81de 0x31c60fa828098df 0xb4619482d104a9))))) (q (q (q (q (w 0x31ce1a1820f11ad 0xec263ac2990b0d 0x209a1d8c2ed1376 0x178c3204a8f951e) (w 0x19063a58839108a 0x2ea263bca29104d 0x2102529c8bf14a6 0x133c2a285270a7a)) (q (w 0xff44134527877e 0x1bbc63dc56318f3 0x70463ec2451156 0xa642c285bf05b6) (w 0x200c1348839099e 0x210263fc5270bf6 0x133c10185310a86 0x72463e4531877e))) (q (q (w 0x149c2988c7f0fda 0x17ec40182691072 0x31f644188268a4f 0x1bbc63c856509e6) (w 0x91432d88ab1206 0x17ec41c880304d2 0x20e2279c7ed0392 0x1bbc2b2882707fa)) (q (w 0x1fb40e482451156 0x231263fc8450a1e 0x211c5d48597050e 0x183c2fc82a105d2) (w 0x9a413282611006 0x1ec441d850f18fe 0x231642287ed0392 0x1724421829914a5)))) (q (q (q (w 0x5dc3c54a53908e 0x210c34c822898ff 0x165c03c42298b92 0xf2447c40798b1e) (w 0x85c14e85430d33 0x172411488431752 0x12a43444229908e 0x320e63f83609903)) (q (w 0xd723d5c3370f55 0x17f2450c5bb1142 0x321e1ac8c858ba2 0xccc10b8c1116a5) (w 0x31e42b24c898ba2 0x100c30f4c8b92f6 0x25ec2db85650ad6 0xd7433b8679113e))) (q (q (w 0x14fa646c47908ea 0x32462a28c8f842e 0x133c33c897b0ac2 0x322c33c4c939082) (w 0x322e41c88450a1e 0x2e72641c8391906 0x12447c4c95842e 0x25e42a18c97865a)) (q (w 0xd8c1718931042e 0x133c2f18c9318fe 0xccc41c83591082 0x324e422850f1906) (w 0x2d4c194855117f9 0x1cb449882170a7e 0x322c63f87bf06c6 0x20e464183331926)))))) (q (q (q (q (q (w 0x133c41e8c87108e 0xd64422850f1082 0x228664688a097fb 0x322c641cc7f06c5) (w 0x2e4447c4c879072 0x23e2646c9791917 0x25e464685e91572 0x24c417f8a530e96)) (q (w 0x133c5fe8c8705c6 0xd64420884509e2 0x14fc2f58b5297fb 0x1f541148c87842e) (w 0x133c5fe825d04d2 0x100c4bf4bfd9082 0x11e42c7861e92ff 0x163e2dd85b708ea))) (q (q (w 0x1bbc01889571679 0x87c413855f040e 0x14c429f8bc70a8a 0x1f5452988c50406) (w 0x1b5463c86530452 0x211c2e4884309aa 0x2ff440185f91072 0x143c42084f1099e)) (q (w 0x8ec5a94531908a 0x85c29f8bc71822 0x23162e588468c3f 0x104437e4bfd8a62) (w 0x16dc23a82af0b32 0xf82208c35f0b76 0x235450385e7128a 0x24c45158a190532)))) (q (q (q (w 0x320a2ccc5f905c6 0x2b2a37ec5610c26 0x227c2084acb853a 0x31dc37c86f10cfa) (w 0x166437e8c7f1927 0x17e441c88030a4a 0x20ec2878bfd0ba2 0x210c42284cf0f62)) (q (w 0xd7a268c53109a2 0x1724421453198fe 0x3266018820697fb 0x13d4124854b048a) (w 0x194c63c85650ac6 0x2ff42b484d50daa 0x22ac4bd861f0faa 0x20e426786730cf2))) (q (q (w 0x210426885f7108e 0x80c52d882689eb 0x2ff44234c9b848a 0x2f0264ec4d10bee) (w 0x6cc1f08bc70096 0x281c0288a2b11aa 0x183c10f8bc6993f 0x13cc17282eb0406)) (q (w 0x135436a8c9f0fda 0x20ec64e85690a4e 0x320c17184f10f62 0x200c27a861f0faa) (w 0x13442fb88390bf6 0x1f52279c4cf1082 0x13cc27ac2690c3e 0x133c42085fb1006))))) (q (q (q (q (w 0x2312279c4d10bee 0x13cc26885278bee 0x12b4254868a89a3 0x87c1018bc68953) (w 0x91464c824889e7 0xf8410d8a129933 0x281c46a8a2b1752 0x32765ef8a190532)) (q (w 0x3202517c479145d 0x15145c84c81895a 0x1744267861e993f 0x77c28c4ca19082) (w 0x158c286840514ce 0x16342e98a190ac2 0x7045d1865e8a33 0x152c29f8c990422))) (q (q (w 0x210441f84cf0a8a 0x134426986d50ca6 0x158c2028c808a97 0x2b9428c854b0bc2) (w 0x133c41d88170b62 0x19fc37086d3107e 0x19cc45584d109a6 0x19e44bd86750e2a)) (q (w 0x17f42e488430faa 0x20e42e883591942 0x4c456987ec8a33 0x172464c88430386) (w 0xcec3ea876b0c1e 0xccc6448337067a 0x20ec33988ab0a32 0x194c42084cf0f62)))) (q (q (q (w 0x146626884d30daa 0x152e3a5897911f1 0x177417582fb0fda 0xcf419d876b0c1e) (w 0xb8c1b08333066e 0x31fc3d8883b1906 0x1b5442088390a32 0x13d217dc4d109a6)) (q (w 0xbec42085d1099e 0x6cc61442fb8b96 0xcde0eb8bbb0f02 0x305a19dcb95104d) (w 0xcde19b88ef03ae 0x9141238017039d 0x13d6149832a839f 0xe3464d45198252))) (q (q (w 0x133c28385050382 0x178641c84d1107e 0x325a33fc22510fd 0x150c29f85eb15d2) (w 0xbec42384cf042e 0x228428685e08dc3 0x211441c883b102e 0x1b843ea88ab0bee)) (q (w 0x178617d88471082 0x183c0e081df1775 0x1c5632985f71932 0x70415789930a0d) (w 0x22863298c990e2a 0x88c37e8a910489 0x227c2f088a10456 0x1ec441d83630cee)))))))) (q (q (q (q (q (q (q (w 0x17dc422883f099e 0x134c36a883918fe 0x210437087d509a2 0x178645582fb108e) (w 0x150c19483c915f5 0x87c10185eb183e 0x1d2c38a81cf191a 0xbfc17c82ef05fa)) (q (w 0x22ac2f082e31262 0x133c3d8883d1076 0x17dc4228359107e 0x134426986d50c96) (w 0x211c42086e10faa 0x31e42d945e185f6 0x17dc42285e10dc3 0xbec423883918fe))) (q (q (w 0x9a464387d48bc3 0x133c42085e104ba 0x302a2f0c2fb108e 0x1c5632f88f9050e) (w 0x7040e9894d11ca 0x2a742868acb0a0e 0x19cc42186fd1226 0x24c41b185cd0a4a)) (q (w 0x133c41e83370fda 0x21141ac84d1107e 0x178441c8c7f0bee 0x1bf2450c2fb108e) (w 0x9142cc81c116fe 0x1734292852f1086 0x134441f84cf1156 0x211c2f088390bee)))) (q (q (q (w 0x1b8445087d505f6 0x20e463f85f7108a 0x2a3a297c2fb108e 0x211441c84d10a2a) (w 0x1b4c3488c930bee 0x1734292852d037e 0x21143d8883b12ae 0x24c42f0883918fe)) (q (w 0x14bc13487d5066e 0x20f426784d1107e 0xbec42385f706b2 0x2b2c4a68506837f) (w 0x210c2088a9d0a1a 0x14c41998b530b9a 0x24c40df86730e02 0x97413487d5066e))) (q (q (w 0x20ec63f85e10a5e 0x20fc26787b1107a 0x211441c835909a2 0x6fe17d88470bee) (w 0xbee2c784030acd 0xbee17d85490b1d 0xba617982e90c1d 0x143457d8c9f0ac1)) (q (w 0xbce28382df05b6 0x91c19bcb33104d 0x2eec0d98bc70406 0x1f542fd84d1107e) (w 0x200c26785f90c3e 0x2ac1464525837e 0x326416482cd034e 0x32743f685250382))))) (q (q (q (q (w 0x22ac48985c91086 0x198c32988470bf6 0x1f5426884d30daa 0x133c2fc88410c3e) (w 0x2ff20d3c1bf1006 0x210a292c847193a 0xb242e482871752 0x80c1228657120e)) (q (w 0x299c0da81b3178e 0x141c0e085250fda 0x1bbc38082fb0a1a 0x210430f87d5034e) (w 0x20fc267883b102e 0x17e4423883909a2 0x6fc40185fb108a 0xbee2fc88c4834f))) (q (q (w 0x3262292c1bf1006 0x23e2279c24509e6 0xba410f8bc70436 0x210c64e8acb0fda) (w 0x134c0d386d50b92 0x1ec441d85251082 0x17e442384d1099e 0x6fc40185fb108a)) (q (w 0xcde19b8248834f 0x141c5dd81fd05e5 0x25fc56c882685e7 0x14342db870712f6) (w 0x7042858507071a 0xa845d482870592 0x994130860f00f2 0x32743ea86930fda)))) (q (q (q (w 0x210c30f86d30daa 0x172c2e4884109a6 0x20fc26787b11076 0x17e4423883909a2) (w 0x6fc40185fb108a 0x1e64ab8913034e 0x1f543f6826105d1 0x210c30f8c9d0daa)) (q (w 0x14962e4884109a6 0x1ec441d80790b96 0x17e442384d1099e 0x6fc40185fb108a) (w 0x25fc2c74079834e 0x27cc56586988a5b 0x1a241e685c91086 0x157464084c708ea))) (q (q (w 0x134c369852d0a2a 0x133c41d88171082 0x211c41c84d1107e 0x200c2fd88450bf2) (w 0x1bbc36081a7037e 0x211c2e580790e02 0x1e60df88030bf2 0x133c3d8883b0a49)) (q (w 0x21142fc884709a2 0x1e40df88030bf6 0x17e442385cb034e 0x187a03cc1bf1006) (w 0x85460541a78bee 0xf362e58840837f 0x13462fb8847034e 0x134e3c08c271611)))))) (q (q (q (q (q (w 0x75c5dd81f903fa 0x1344642452591de 0xf5423a84b28a5b 0x2ec60788f88a5f) (w 0xb8c0e082db05be 0x19f4444836309f6 0x32442b086f90dde 0x31fc422850f00f2)) (q (w 0x1344292883f1072 0x320c2c688a28a93 0x173442185991432 0x211c41c85491082) (w 0x149441f850f0a5a 0x14b640184d1108a 0x15261e685d10c3d 0x25ec63d8c911081))) (q (q (w 0x20e463f83630cf2 0x253438a82c88acf 0x20fc28381c103a6 0x31e42b2850d0a1e) (w 0x17344218a9d1596 0x19e4489897b0ace 0x20e463f83630ce6 0x21144988549108e)) (q (w 0x20f429687ed09a2 0x13041f044d19006 0x281c5c488d51456 0x14b62e885c91086) (w 0x15262e881311629 0xb8c17f8c8d0e95 0x31ec2eb833a8acf 0x19e433d897b11f6)))) (q (q (q (w 0xcee41c8c7f06c2 0x6cc0e08c67178d 0x14742c7ca670a0e 0x2b940e4865f107e) (w 0x80c1088843048a 0x1f5445585490b92 0x31ea2a4c7ed0ba2 0x20e42a486ef0bb2)) (q (w 0x210419d833d0ed6 0x1526094832a8677 0x2104296833b0bf9 0x172c2e884d11006) (w 0xcb4098876a8677 0x20fa296c333067a 0x220c179856509ee 0x91441381c107fa))) (q (q (w 0x14fc29e8203077e 0x20e42fb89571156 0x151463d42f38faa 0x142c1c68c7c89ef) (w 0x7040e4883f0bb3 0x14f410183bf048a 0x255c45588390a7e 0x13de33c897b09ee)) (q (w 0x1be433e85671905 0x17dc422883905e6 0x159e63d883885e7 0x320c17182ff0a95) (w 0x2ae42b386f90cfa 0x20e417985450bd2 0x320a179c5f7108a 0xbcc3f6893109ee))))) (q (q (q (q (w 0x20e426887d51006 0xbce19d88470bee 0x211441c8c7f0dc1 0x200c17984f78bee) (w 0xbce420833b108e 0x7042a5c0d513bd 0x80c3c5824502b6 0x179c19583290242)) (q (w 0x17344218a190532 0x73a2b3c8ab0c62 0x159a2f0c6070c8e 0x159e41c87d518fe) (w 0x14ac12281c10bb1 0x25ec3ea8c7b0a52 0x176641c8c830cf2 0x20fc28781c909f5))) (q (q (w 0x1fb449885d90bd3 0x22ac4ab88890ace 0x13443ea880300f2 0xcec42385f7108a) (w 0xcec42384f705e6 0x4d40d242f39006 0xa644d78a3d0677 0x134642385c91086)) (q (w 0x15440fc8bed0651 0xe344a789670bd6 0xff459e83ef077e 0x25a412a8063104e) (w 0x85c41c883d03ae 0x7046128a2a8aa3 0x143c46b84fb069e 0x85c2a8883f09ba)))) (q (q (q (w 0x1e426885f7108a 0x1f54420888912ae 0x154623388b089a3 0x25ec2b185d70995) (w 0x159e33d88fb0cf2 0x31e42b3852d06c1 0x211c10b883918fe 0xefc547452d9006)) (q (w 0x15143d9894f0d06 0x132c25784ab0a2a 0x31e43b585650ac6 0x205c26e84f1192a) (w 0x20e42fb88451076 0xe661fe83988acf 0x7c21984790806 0x13ec2db85bb0aca))) (q (q (w 0x136441f850f14ae 0x227c4bd88fb0ace 0xd8c33b86790cf6 0x20e4422893118fe) (w 0x1f54268852d0bee 0xbcc40180791076 0x7e420888912ae 0x26bc219c4c10349)) (q (w 0x211c2e488430532 0x14b626c85e889a3 0x136441f81c9066d 0x13443f685c91086) (w 0xcde45582f3108e 0x192c374867f039d 0x11d41ea868b0d12 0x133426585170a2a))))))) (q (q (q (q (q (q (w 0x25ec47d85650ac6 0x24f2268c6790cf6 0xb8c4bc81a50436 0x13441b083630666) (w 0x13742788c790c82 0x1744420883b102e 0xb1463f85f7108a 0xd3c4a244d19072)) (q (w 0xc0c18681a5001a 0xb8c3dd85e301da 0x70414c89df1456 0x136441f850f09f6) (w 0x1e441e8c7f09a2 0x20e442088891156 0x209a268c5f7108a 0x91400b839d148e))) (q (q (w 0x21fc11582251336 0x1a243d986e90d06 0x132c28a847507aa 0x205c2b28563099a) (w 0x13c44ab88ab1076 0x25ec47d8c7918fe 0x137464186790cf6 0x17dc42288390ba2)) (q (w 0x13443f689310a5a 0x7c19b85f7108a 0x2224179880300f2 0x2a34413401f9082) (w 0x13462e5801e866f 0xc0c18686450cbd 0x14b463c86408a5b 0x136c26b81d71456)))) (q (q (q (w 0x200c63f85f705e6 0x24340e7452d9072 0x14ac28b851508ea 0x158c2b284cd0a8e) (w 0x19e433d897b11f6 0x25144bc81a4839f 0xd84641833305c6 0x20ec40b8641039e)) (q (w 0x31fc42284db09e2 0x135c14c82c51072 0x14b43ea8c790a46 0x17dc17985231156) (w 0x211c41c8803003e 0x109c4df41cf89a2 0x1ecc34183368a5b 0x151c294851508ea))) (q (q (w 0x205c2b18565099a 0x148c26d84f11076 0x17dc422883918f2 0x19e433d897b11f6) (w 0x31fc0e7893106c6 0x134442385f71072 0xbcc00f89571006 0x158c2ef84ca803f)) (q (w 0x20e463f836118f2 0x1b043398803108e 0x200c27b801f0dde 0x1a045fe401f803e) (w 0x95c03f88f916b2 0x9742fb8847042e 0x9c439682690faa 0x73e4208803003e))))) (q (q (q (q (w 0x1e0447c42f38bfa 0x295c1c88826866f 0xf542a6439180f2 0x157c265847509a3) (w 0x25ec47d83910b76 0x19e433d8889113e 0x20ec40b86730cee 0x20fc49885310a1e)) (q (w 0x209c0e981d107fa 0xccc1a7834b0cbe 0x31fc10b8b5304aa 0x211417985d11072) (w 0x1f54136825d039e 0x2104401801f04d2 0x3214179c527039f 0x16dc3dc88428723))) (q (q (w 0x14c433b889f0b9a 0x16642e6884289ef 0x73c17985cb108e 0x210c56588f88a4f) (w 0xccc5a982150b9a 0x143c41c852709ee 0x1f5412e8525107e 0x73c401801f04d2)) (q (w 0x2d4a27bc2f3108a 0x2b2c32f894d069e 0x211c2e68843153a 0x20f45b181d30722) (w 0x7c13487d504ba 0x1042293c1cf1006 0x1b7c444867d0e02 0x2b2c19b81c109f6)))) (q (q (q (w 0x20e463f85cd1086 0x149c41f850f0722 0x1ec441d84f71262 0x9a43ea825d00f2) (w 0x21140e78803003e 0x1fc4b942f385e6 0x4cc358852c866f 0xcdc47c829d084e)) (q (w 0xbcc26b8391108e 0x1cb413487d504ba 0x148c401801f04e2 0x8a4420401f839e) (w 0x17e442385fb0b96 0x13645fe41cf803e 0x73c00f85f9108e 0x7c2fc8847079a))) (q (q (w 0xca414a865e8453 0x9541b3827704e6 0x1bbc44484fb0382 0x143c10b8c790aca) (w 0x8a441f84db09ba 0x211441c8079039e 0xe72179c01f0bf6 0x2fe447143918d2a)) (q (w 0x85c5ac83310b02 0xbcc12e81cf09ba 0x17e442383cd0452 0x2ccc59e41cf803e) (w 0x2ccc12342299072 0x2f1c37c82030c2e 0x2eec28681b30aca 0x1f542fd85f90a0e)))))) (q (q (q (w 0x209c1fe84d9039e 0x2412179c01f1072 0x14fc1df82031666 0xff40e787d50a7a) (w 0x1a341ce43cd9072 0x1d432783a514b6 0x13cc0f985210406 0x185c2c782450492)) (q (w 0xf342a285630df2 0x73c3ea82f30382 0x17ec64e84f10a46 0x209c1fe84d90bf2) (w 0x1842179c01f1072 0x1e2c1098c3f00ee 0xc8c1b88163031e 0x7f41c68ba9178e))) (q (w 0x2eec28581b50366 0x32743f688450a0e 0x20e441383fd0bf6 0x1364179826b0e5a) (w 0x17e442385c91086 0x84e0e787d5003e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634576),(10,1425454),(15,14362869846),(21,515043509127709532471063355532),(25,1058456974717698202),(40,8966153548904489402536),(47,111611974123661),(48,435806883542358030672054009992),(60,14362107990),(62,1582191371073917348503010435743750),(86,465561775529117575319551556915063255744546),(101,64383048328715367900954771),(108,129207381934219),(146,123615100178952994481725446),(172,1967611635298214628990811881299983),(182,79167052046361),(191,702614870398582801),(202,9799024675),(207,11208376458),(208,11476811914),(209,12013682826),(210,15234908298),(211,136904970092719),(212,2535563673064485448080016904937486),(213,14905419600110310195234),(214,11342594186),(215,11611029642),(216,12147900554),(223,97868280340619),(230,10847144907794660253702),(231,14362730582),(236,15503171614),(237,126455515512999),(238,126456052383911),(244,8966135533956089921690),(259,1342130966025822218),(265,8671010163816968536150),(270,1053937981860438154),(276,12323388858842539966511),(326,1378164161628233746),(335,1089971177462849682),(341,29319845686869884500394006),(351,121508719665298),(360,6936809038262981484714),(372,123617129618052973334986786),(377,8966176092743229161520),(381,117660697059414),(398,1116998273120780461),(399,1116994424628682904),(411,96768768483467),(413,15234982034),(439,869298093920960673),(446,1026931779137937562),(447,76473708738656327737770163),(450,127008962789590),(456,15053002578592818323462),(459,36574286124867380446691360),(460,2028481146727792945720322110840838),(461,12027736546106405347334),(462,12027736550504451858438),(471,1117012018828206232),(472,19647073935791654179119126),(476,1094503917571219657),(477,119308287082633),(480,534854176828931903333271257224),(481,1486246156249423882),(492,103365502804107),(496,116009685147786),(516,2028478670243140771177216585777168),(522,1522279351851835410),(536,10551929453568162258958),(537,1094503917302505618),(541,1135041812513841332),(545,977380085656101010),(547,26599578080260235488075790),(548,1026942225639629000),(554,136905506832565),(575,1121521666105204940),(582,136354006221005),(583,136354006220952),(584,100059182276633),(596,123315045737123898500644930),(601,307039356319737415769300418588),(608,133606434857099),(609,1094493471136735379),(616,2515288693821595332952751874785324),(617,8523224525002375553190),(618,194621209395299),(619,16242262243),(621,15705358563),(622,16242229475),(623,136355885244595),(624,136355885326525),(627,526949196901974034),(634,103366240977043),(652,103366241001619),(653,136349643120727),(656,136355079848104),(658,1117019716348993711),(662,16309256339),(663,20605488376129393170920806707225968668),(666,1121529913046376658),(676,103366039675027),(677,133602945056791),(680,12987485162342346924063),(682,130307833036972),(683,138554371571884),(684,16309108883),(701,1026919683100868776),(703,11437508310082001494038),(714,2941263),(719,684613670324084766),(722,1040455772025569327),(723,1135043461982863572),(724,1135043461982863540),(725,1117027414004367540),(726,1135041810500346035),(727,1135043461982617780),(729,124523823969265791388745760),(730,931043344219167655751412547668),(743,224308694499434),(750,129205234016395),(752,411078048925814595148352666896638757109794),(753,136353804386393),(759,963853889651286094),(767,623996742240588306150480822446),(768,36573843362457421347078166),(769,14499438098204019736582),(770,14647012050793696149510),(771,14315123789751604543522),(772,282280554021248159845097685010),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(777,3023169),(778,3514655),(779,3547439),(780,91582698169463164836765710),(782,1117027411990945981),(783,138554237534383),(784,3514641),(785,3547409),(786,3350805),(787,3449113),(788,3514649),(789,3547417),(791,3416349),(792,3383583),(795,1116998272918749241),(796,3547423),(797,14499591230488700059682),(798,14647165183078376472610),(799,11695686131284848214050),(801,217711624732778),(806,3186987),(809,3350827),(810,10551974489564368805902),(812,3481903),(814,3837283081693209870350),(815,963869287847886934),(818,2892087),(819,843872),(822,3547447),(823,129205234163869),(824,9799024707),(830,3547457),(832,133602072543379),(833,3187015),(834,9664208929),(835,3252579),(836,14942313105852063088706),(837,15052993570294320398402),(843,3187019),(845,2908499),(846,68916151262428048192077964),(847,9799024741),(848,222109200965650),(850,2941281),(851,11437373169657520209951),(853,128656552321195),(855,9799024670),(856,9335146997516613337242),(857,3383639),(858,128657021845651),(860,3514711),(862,68915893012521213693763723),(863,126453636218982),(865,3984965147614729855008),(868,129207381934285),(869,133050705985650),(871,85771705991196),(872,136349240868984),(875,106114818744474),(876,12322888965331752706122),(877,31435871654542306642878486),(881,133605428011155),(882,2434149150677748454006948261855266),(885,12987052816778589241376),(886,128652659474538),(889,864757652734271518),(890,1089971176791556242),(895,8633923001094229033131),(897,9150625517433354133702),(898,1053940181017772170),(902,1135036313881903306),(903,176478864670768),(904,3984857043629607616544),(905,11326598117525976858630),(907,133605831188693),(908,12953559070),(912,133605831123122),(913,9335106441478050889866),(920,1035907085978312785),(927,83572682735640),(928,36574286156395326617550880),(943,24181431311140196295327758),(959,23879015370781403396653070),(960,96768768655499),(974,194070782279728),(975,1445681871819456550),(977,100065357152310),(979,105562915291200),(981,123617277192009961460531234),(983,9799024718),(985,14315123807345938333762),(987,9799024736),(989,36573806468974221797482528),(991,3837359664877174784017),(993,127008761258150),(995,1099011912090706067),(997,1135006073687965820),(1001,16926990841650492131713038),(1004,133603280502922),(1005,129205569691802),(1006,58337349238422802915295372),(1007,3837359664879322398752),(1087,13429788191944845393964),(1088,105564794388529),(1089,1504255607157899334),(1090,125359158403281),(1091,11142049619144025038865),(1092,3383655),(1093,133605830877331),(1094,2629919),(1095,1445673074652561430),(1096,24181431293125797785845777),(1097,136354877743200),(1098,1445686270402904102),(1099,262473513392650549699564290058),(1100,2941215),(1101,1292568830941724704),(1102,139103053430938),(1103,3449209),(1105,1445722008624889912),(1106,3088753),(1107,8966176093294126874824),(1108,1026940026482163865),(1109,3383599),(1110,36573806509514864780902425),(1111,36574286124865180886564896),(1112,12986944725439260139551),(1113,1693419988130259032),(1114,1292586425275514912),(1115,1589788262728384526),(1116,103365838323851),(1117,116560246309013),(1118,36573843430029008950460454),(1119,9298276039463032791218),(1120,3481959),(1121,3088695),(1123,9150625517433353994438),(1124,1026940026280878283),(1125,3023183),(1126,1094475876802961555),(1127,129204361674894),(1128,2515288693821595256373964144181282),(1129,11142297321521979711530),(1130,133603012305046),(1131,133603280740522),(1132,1441187618644942880),(1133,2482463),(1134,129204092256286),(1135,139101174317210),(1136,129758144340138),(1137,16308920458),(1138,11437526296992653131814),(1139,1117027414004408500),(1140,1657391190573965353),(1141,1661885444017373222),(1142,1364608281359892494),(1143,1044962122311065775),(1144,1139547611231568050),(1145,1445673074652528654),(1146,19647258394216945615552526),(1147,103914385932352),(1148,117657543196758),(1149,3514721),(1150,2892097),(1151,3481935),(1152,75263048690878600000471176),(1153,3514703),(1154,24181431311148993462222862),(1155,3449143),(1156,1292586425543950368),(1157,138548264124540),(1159,133605160050886),(1160,1445681871819423758),(1161,3383607),(1162,36574286084320138514333728),(1163,2629943),(1164,19647073926779507122053142),(1165,2810167),(1166,1292563883072208918),(1167,3449175),(1168,2810143),(1169,26599578080272879938953242),(1170,819708462857895969),(1171,2547999),(1172,126456253759655),(1173,1292563332980850710),(1174,26599578134329822517215302),(1175,100615381467274),(1177,1040432131183337622),(1178,139103523545288),(1179,1117010367546597430),(1180,2892119),(1181,120956615057555),(1182,12617859211),(1183,133606032556210),(1184,16309330098),(1185,139101174382746),(1186,12617924747),(1187,29319845722916825407553568),(1188,931039112868091513011654033446),(1189,118761685434515),(1191,129758144315567),(1192,37782510927659966457446429),(1193,1094504467595583658),(1194,19647258394225192422604814),(1195,3383631),(1196,3579064710502537232398),(1197,29319698112943135964528654),(1198,1094503917571162290),(1199,31435871776156540622946342),(1200,2744607),(1201,14764630043),(1202,2941271),(1203,1044962120432017583),(1204,1040432130981970062),(1205,1612355193964904486),(1206,19647110820264355939139598),(1207,7563885732483294199948),(1208,16309330130),(1210,14508844000472858901004302),(1211,106115154485418),(1212,101167351931027),(1213,3481969),(1214,233653200879664),(1215,1657393389329195085),(1216,129206173802669),(1217,16241369118),(1218,10335445067),(1219,6494024117452704669832),(1220,1026938926702100680),(1221,12416622746),(1222,1400645325454360590),(1223,2028448957264014187361744988487686),(1224,2028404384168011861222355525255174),(1226,13872496542212319518776),(1227,13872496542762679066649),(1228,9150639008432972570679),(1229,19647258394225192691040270),(1230,1135028616293875868),(1231,11806717932574542856224),(1232,1116976274834137143),(1233,12617924765),(1234,111612376858763),(1235,13208332681418425950255),(1236,7416487435123968778406),(1237,1058470168655782027),(1238,129207784136843),(1239,1094503914349674643),(1240,129207784038539),(1241,1693419987257720888),(1242,1139536064144818376),(1243,14430060691),(1244,4612122915974116933661),(1245,1445686270402904086),(1246,19647258430258388293386262),(1247,14765670547),(1248,103915594293390),(1249,9150449786876590481433),(1250,133605092835482),(1251,3449191),(1252,8412710711340798935190),(1253,864790646137094288),(1254,130307833028746),(1255,128657626120396),(1256,1693488158186733624),(1257,14765211723),(1258,8486326530506415726742),(1259,1035928531555958934),(1260,129207783759947),(1261,58337054090517623562469515),(1262,1135036313882042570),(1263,133602945056918),(1264,133602945089690),(1265,106114483306650),(1266,9039899997201130422428),(1267,954875282531164297),(1268,14564376775),(1269,1139528365683449910),(1270,3023201),(1271,133605160050838),(1272,139103993176218),(1273,9298253517067185127626),(1274,133605831123098),(1275,12986944727638752886809),(1276,118211594494102),(1277,1400655221998616608),(1278,118761685827607),(1279,26599578134303431016529942),(1280,29319845722928921511723030),(1281,14094540954),(1282,10551929440923711389721),(1283,133605831098551),(1284,16926990841650492131688462),(1285,11806479192865420607517),(1286,3579082729849184927758),(1287,29319698144468883111936022),(1288,9150404751430072582169),(1289,16443154602),(1290,29319698112917294823981070),(1291,8322482272),(1292,134156727894199),(1293,532377691032703401500782886926),(1294,129207784259723),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,11409768509),(1298,1292563883072307222),(1299,29319698112917294823981078),(1300,1657384043480358991),(1301,133603012305062),(1302,1094503914349478027),(1303,12987052816778052313120),(1304,126455716888743),(1305,3579064710502537543712),(1306,125359158263965),(1307,824251651682672790),(1308,36573843362462369485094944),(1309,73752592536779443454320793),(1310,129204563075226),(1311,36573991003987097997140038),(1312,129208119345182),(1313,1035946675981140168),(1314,11476885650),(1315,55497419007051623021921723318199173186),(1316,37783396438947093528903760),(1317,3984965147614125834310),(1318,1094503917571096746),(1319,1657384043010449456),(1320,8486331036855090659496),(1321,623996741687167970640196386902),(1322,10551929453568162258970),(1323,1612355193965133894),(1324,824256049930616982),(1326,869295345343209638),(1327,950360688727310483),(1328,1121523315976364201),(1329,1044962122311319752),(1330,819684822149750799),(1331,8560329705972183711912),(1332,4464548965583463874585),(1333,1121529911972389045),(1334,29319845722928921377816598),(1335,1139541012685078682),(1336,9298276039463033012434),(1337,500916249595990120877827675837286534676546),(1338,1445681871819456526),(1339,7121262966551994310710),(1340,12148097178),(1341,1508759207657734176),(1342,29319845686895725909377038),(1343,240188175867049786649616834577),(1344,14094516363),(1345,86446313615642172389064735),(1346,14765604891),(1347,14764630091),(1348,10552235715936553009183),(1349,3837283091039662768160),(1350,827042477460455760500823244872),(1353,2744641),(1354,819754099772031030),(1355,623996742166823858302160109778),(1356,128104850071694),(1357,1094503914685259949),(1358,139104530219189),(1359,1139544311555875029),(1360,1504253408134668358),(1361,1121521666105114777),(1362,12953403549),(1363,1837526927184322570),(1364,547234786332095281645961289864),(1365,133605831155925),(1366,118761685434439),(1367,1044962120431952041),(1368,129205234163866),(1369,29319845722916825407619104),(1370,70730536080009972552138919),(1371,1089974476131958954),(1372,15772385419),(1373,1094503917571219669),(1374,1044962122311000233),(1375,139103992889483),(1376,16980467851),(1377,100616455241875),(1378,134706416558269),(1379,65288783422205408773849233),(1380,75263602025646816876478609),(1381,16309305491),(1382,8634067133876504051850),(1383,1026935627563204762),(1384,13556752411),(1385,133603280740506),(1386,1585388571379564576),(1387,133603280724138),(1389,133603280502931),(1390,9335043381186522153107),(1391,7121294492848293650486),(1392,100062068351030),(1393,1094498966479913014),(1395,1040428282691272873),(1396,12617859219),(1397,869296444452053046),(1398,8006855301971831169081),(1399,75263159357832243644145800),(1400,1139536064144801946),(1401,571996609764109550677930729494),(1402,8523422700980447428758),(1403,9298023808193931870364),(1404,9298023808193931911324),(1405,12013723786),(1406,126458267320470),(1407,126458266828947),(1408,133605831139506),(1409,133605831139509),(1410,16616688737389691836617105506075492358),(1411,1089971177127100555),(1412,1040432681274695830),(1413,96217066487946),(1414,8929093426470473384082),(1415,138554371711148),(1416,8523422700980582056135),(1417,11031603344631304355874),(1418,1135036313881624730),(1419,1040450275608436886),(1420,8929188013056690634891),(1421,1089992620221554834),(1422,1035927976296177703),(1423,1099011909875818634),(1424,1360178899908419626),(1425,129207784546474),(1426,103365838323863),(1427,9664061455),(1428,12322888959833724805134),(1429,79171347423248),(1430,1657381842778980369),(1431,12617969311018801094687),(1432,12886081569),(1434,12987070831177165439005),(1435,62871226962395530910769183),(1436,26296202859679909463449614),(1437,134156727894231),(1438,1504255607157899278),(1439,105558351159343),(1440,105557411618831),(1441,124825834094778407486939215),(1442,8929021365024385925136),(1443,8929251051358054056050),(1444,68915892971992665942253714),(1445,8412526042313250930856),(1446,98967590600734),(1447,10403053711),(1448,792729753094414482),(1449,103365905604778),(1450,6936786516416486768670),(1451,14094123101),(1452,96768768688283),(1453,833266548257185965),(1454,864790096045736000),(1455,7084360468456138932288),(1456,11946795162),(1457,127008761364646),(1458,1094503917571063974),(1459,8486466149785069477952),(1460,1094503917638443174),(1461,12416622762),(1462,101716571013289),(1463,9335142472474495918250),(1464,139103993348269),(1465,96218878525582),(1466,9150287705671201398812),(1467,1094501167717859475),(1468,128656954572938),(1469,8929043885775060680850),(1470,819711762869313590),(1472,13557530771),(1473,7969961829223346929810),(1474,11745452178),(1475,96768768491665),(1476,1135040711928258743),(1477,100059182276625),(1478,65288783476248604570755208),(1479,129207381500043),(1480,129758144512139),(1481,103366039789707),(1482,1585320401323024416),(1483,1657391190574424112),(1484,13577348633185682464815),(1485,65289410570967669760229521),(1486,16979935389),(1487,2810159),(1488,14765670557),(1489,1121523315976249510),(1490,100949106403997718168330257),(1491,1134992876326101023),(1492,9298276039463032750258),(1493,1134986279256858705),(1494,1508732266602610702),(1495,702640713217220636),(1496,68613661539609205741576364),(1497,13208337187767973437478),(1498,31133086873891927057096778),(1499,1135033558256771143),(1500,56630687883294),(1501,1117019716348870822),(1502,6510223390),(1503,1135043460975263849),(1504,129208052957323),(1505,914327493124898955),(1506,9664462929),(1507,1135036313881641130),(1508,1117025763930816617),(1509,1117021365884239977),(1510,68915413334124902462111882),(1511,1116991675178483832),(1512,1053967120931905690),(1513,129205234172079),(1514,1103500670391722134),(1515,100065961246871),(1516,103366039625875),(1517,8633945521841614766254),(1518,968375087236792473),(1519,9298276039463032791223),(1520,5111781311830583937523975525310631),(1521,623996742166819328860989325481),(1522,1026940026146660506),(1523,66526426882078),(1524,8966153548904489427118),(1525,124806650757288),(1526,1026921332368310440),(1527,1026919682631073959),(1528,1693419988130259000),(1529,16308846739),(1530,14765605021),(1531,11946770571),(1532,15772303499),(1533,8412539549813128274074),(1535,97867944616083),(1536,2028448957264014187378789700739106),(1537,85222285762590),(1538,8523220017004298854539),(1539,12618036865013211848726),(1540,120956614992011),(1542,9298217483319813578922),(1543,1058470168991416459),(1544,1135036313881682090),(1545,79168125919262),(1546,1657403834689257502),(1548,85222285721630),(1549,968375087236792467),(1550,1040432681274720431),(1551,8523422683936205406358),(1552,1040437628540108969),(1553,4464580488031405129753),(1554,1022418831984132266),(1557,139100369076378),(1558,133605092581515),(1559,810742502202212376),(1560,1053941280395296874),(1561,103365838479507),(1562,8412526040113959207050),(1563,76171477315255875388407976),(1564,623995229164649726271867469996),(1565,98967590600782),(1566,1035927975088218151),(1568,98967590600800),(1569,963870386016215063),(1570,69518842685763405895426071),(1571,1035926881885814886),(1572,255032272593907155633241767950),(1573,9150620988537844391975),(1574,1094500068206264470),(1575,133605092892873),(1576,29319845682374531277381654),(1577,12322780866295170981919),(1578,11437373169657520111647),(1579,3367548648892260790728930442054176270729756678),(1580,10588822941716789379103),(1581,972895731106341002),(1582,139103992668299),(1583,52780920479773),(1584,76171292811793488569360562),(1585,1121529911972405426),(1586,6442835983),(1588,1441187618913378336),(1589,1292568831210151968),(1590,968367938397724810),(1591,23878056036510077672480790),(1592,864792845160399020),(1593,1094480824605450379),(1594,134156727763127),(1595,13577767467951095291990),(1596,117654254436433),(1600,122408351372412926619615298),(1605,8707921672962516861014),(1607,129758144512175),(1610,139103992930461),(1612,91284894117780385517895718),(1614,9298276039463637106871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569751,get4 s2569751 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569751 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136456585451915 0x17e442385c91086 0x23e42ab8b90879b 0x229c53383810366) (w 0xefc114441189b2 0xe0437789f312ae 0x14340f985211452 0x209c10983cd0822)) (q (w 0x210c26c8acb193a 0x211c41c85fb0b92 0x73c3ea801f0bf2 0x84e1df8b3c83e7) (w 0x11d423c82e90d15 0x175c2e98a490b6e 0x25fc2b2855f04c2 0x13ec44486ef0e02))) (q (q (w 0x294c3f68c790392 0x1e43d8883b102e 0x1f542fc88471072 0x211441f850f039e) (w 0x1fb2114c01f0bf6 0x7040e482e31456 0x222444f84fb0b6e 0xff42b286ef0de2)) (q (w 0x143c03c85d3104e 0x28aa1e6c4dd107e 0x7243f6829918c2 0x1582208c5f90382) (w 0xf3641f850f079a 0xd143b5816b0f15 0x16dc0b182e306e2 0x156c2eb85d30996)))) (q (q (q (w 0x17ec422850f1072 0xf3463b85f9108e 0x222447d86ef0e02 0x137420884fb0dba) (w 0x7cc41f850f0452 0x17e4423883900f2 0x1f5400f85fb108a 0xbec00f41f3839e)) (q (w 0x7cc12e82f285f7 0x172442182fb1082 0xbce00f85f9108e 0x143c20888eb0799) (w 0x210c179883f0452 0x21040f9825d0b92 0x211c41c807905f6 0x7c2fd88450bf2))) (q (q (w 0x2f0200fc1cf0faa 0xda41b740798792 0x7ce0e98ba2839f 0x94a114c1c1059d) (w 0x8c51a42538382 0xbee2018c0085e7 0x1e2a1b7c18f013d 0x236c12343cd9886)) (q (w 0x13ce26c8b628823 0x13de11682370a81 0x23e2269c1d709a5 0xae416d452781da) (w 0x11427b45318566 0x151e177876289ef 0x2a522a6c7130519 0x20d22adc349069a))))) (q (q (q (q (w 0x22dc266456787fe 0x166603388348b1f 0x14221ecc21507b1 0x4c45fd45d3871a) (w 0x132c23785668bb3 0x8bc1ab45678992 0x49a2f4c32b0662 0x20d2093c6050c5a)) (q (w 0x236c125460580ee 0x17243bb461182be 0x190603b88368c5b 0x19161b9837708a5) (w 0x70412082590029 0x1532120c25d00c6 0x2952057c19b015e 0xcfa2a6c0e9144a))) (q (q (w 0x154c2a0433f8c7e 0x172c2e488728aa7 0x191e19e87688c7f 0x46a325c395134d) (w 0xfe4507411b8042 0x242a331c38f08da 0x8442a9467f826a 0x18cc48382288aa7)) (q (w 0x132423787368453 0x2ebc37545678ace 0x2eac375468d8ef2 0x159c34684b110fa) (w 0x1a362038b2a8acf 0x1422348c5cb109d 0x8ec57b46938a3a 0x1a662e587fc8d2b)))) (q (q (q (w 0xe2a370c4450b59 0x9d412b46e98a3e 0x29943c146fd8412 0x268450887428e0f) (w 0x26844e187448e27 0x310c06f873c8e2b 0x1dc0af472d8896 0x30d23b5c0dd0e97)) (q (w 0xce40d547b1801a 0x23641b082fd05f2 0xa9c05741ab84d2 0x1ee64b88860854f) (w 0x1f5641885cd1065 0x1bfc19447ed87fa 0x20e64308b468dff 0x14e602585391399))) (q (q (w 0x2bea41dc269149d 0xf242a048a1841e 0x22de0cf82da914f 0x21d2462c5cd10b9) (w 0x2e5246dc8790b9a 0x28a2475c83b13da 0x2d02486cb9513da 0x1e745ca493184d2)) (q (w 0x23f446c479d87fa 0x12ac345494d972a 0x2eb45944971895e 0x255c5d249738392) (w 0x70417182de92ff 0x28aa4c9c24906c6 0x245c62a49c383aa 0x27360bb8363122f)))))) (q (q (q (q (q (w 0x25a4f6c20f0659 0x2fb461549f38042 0x4cc3d74a11801a 0x68c45b4a25826a) (w 0x293e0f882de916f 0x462529c30d158d 0x23ec56a4a5b819a 0x152614b854894cb)) (q (w 0x2a3e09681290f6d 0x2624c6c98d059d 0x8408a4a9180a6 0x2b560e08b62958f) (w 0x2eca56cc5cd0f2d 0x11bc2dd4ae58392 0xa541954b2b85de 0xd341a48b4c9667))) (q (q (w 0x151e2a38778968f 0x2dfe3f582ef1069 0x2e4654a82ef179d 0x2e8e006800f0d9d) (w 0x2eae18a831b1699 0x8f25d6c1f103b5 0x293c08e423d87ca 0x293e0f8811c87cb)) (q (w 0xca45d7c287059d 0x103e207898e9767 0x1e9a4c7c16b0ec9 0x8b43d84bc1825a) (w 0x210c2e6884097fb 0x302e03b88309803 0x21d260bc5cd10ed 0x1c72613c86b17e2)))) (q (q (q (w 0x1e6a614c16b02ea 0x172c3cd4ba7974e 0xf045ee4c358f2a 0x5fc38f43c181e2) (w 0x5d4395417f9852 0x59c3b64c3f8f12 0x5dc0b8874498c3 0x5dc0c2873c98cf)) (q (w 0x5c40b5873a830b 0x1cf40bd875a98ef 0xff445a417b98ee 0x11f441a4c798ed6) (w 0x2b643ca4c7b8e92 0x31f6287880a95b3 0x31fe3ac847d10f9 0x320e3b484b1106d))) (q (q (w 0x60e0ba81830e79 0x60c38f81710e35 0x32162e488388307 0x634643c27d06e1) (w 0x322e1a988389913 0x32360b88c79106d 0x3246593868d0b1d 0x11c40b88c791065)) (q (w 0x325e1ca84469927 0x326e238817118f1 0x2a6a64fc4d91939 0xc0461d8ca18686) (w 0x8fc64f80511936 0x328c63c88309947 0x11c40b88c8d0b96 0x17246494c798bf6))))) (q (q (q (q (w 0x325e03b8c969927 0x32362388c931919 0x305e31f8c1710f5 0x31e62fc8c791919) (w 0x1284252858113b9 0x3dc4d78be29927 0x3ec14c88d50bf6 0x31e418381b50896)) (q (w 0x322263cc5f9191a 0x140c2324c8986aa 0x6d45f08a5c991b 0x2f861808c3894bb) (w 0x17ec64e8c1b0865 0xa646508be1003e 0x30e607981a48867 0x140c2328425125d))) (q (q (w 0x2fac6398c3913be 0x7c2fd8ba909b6 0x327614c843317b6 0x327418385fb17c5) (w 0x8fc14c843317b6 0x32143e54be398f2 0x1af61aa86bc990b 0x132426683fd1905)) (q (w 0x327603b89589907 0x20cc650c5c9106d 0x32962e488789947 0xff42c74ca790fa) (w 0x209c654c0770b1f 0x32b61478bda9957 0xcb414b820f125d 0x2e4c0d84caf8656)))) (q (q (q (w 0x25de14789770682 0x30e45f581350fb5 0x251410d8c0c9727 0x2e4c5dd82d7033e) (w 0x1f2a5c9c0f312ee 0x25140cf4c0d8b92 0x2eec16b8c850686 0x8fc5c984d7195a)) (q (w 0x2fac58a4b9381e6 0x30e610d81350fb6 0x278a658c4eb0a09 0x67c642820f026a) (w 0xb7416f828f052e 0x5740908cae9967 0xff426686cd0c72 0xd946428ca300ee))) (q (q (w 0x7c5c98cb30602 0x5c463c8be30bf6 0x8444d581ae9727 0x228419649ab8fb6) (w 0x4843f68a269143 0x32141a189ab1142 0x242a3f6c0d5051e 0x32144a289ab0c7e)) (q (w 0x1fb4528830106ca 0x5c406a8cab01e6 0x2e4c5f184dd18f2 0x126c386463f847e) (w 0x76c16f47ed8fb6 0x154c38648a1847e 0x321464e83bf182e 0x18fc45083011946))))))) (q (q (q (q (q (q (w 0x2e4c5f184dd02e2 0xd140c683708aa7 0x57c03b8ca28c7f 0x18fc64186cd0c72) (w 0x354386cc9104fe 0xc1c0db81b3183e 0x26ae03c8c169143 0x35416e8297125e)) (q (w 0x154c45083070e1a 0x31fa2a9cbe302e2 0x2f8c07d85fb194a 0x154e2fc855308fa) (w 0xebe22f83af08c9 0x11964738bd50b55 0x2ae22d5c18d02a1 0x2e452248a1894e))) (q (q (w 0x1c64195832905ba 0x239e3cd89830532 0x17243cd49838aa6 0x2e4e0ec879a948b) (w 0x136c5ef4bd58aa6 0x17243cb8be39536 0xc1c5a6834317aa 0x1e6c4c183010616)) (q (w 0x1b02185c5f90aa6 0x154e1fe84cd1686 0xdc222cc45913d1 0x15924c1c18b0d7a) (w 0x2d0e287840704d6 0x1efa5eac0f115f9 0x17ec3ab47bf84d6 0x31cc0064c798616)))) (q (q (q (w 0x327c43286d1195a 0x31fe51581d50bf6 0x25e463f85fb194d 0x31fe63c8309047e) (w 0x1440cf84c114b9 0x25e4641c2991456 0x21f465285fb0612 0x8fc63c8c7f0bf6)) (q (w 0xcac094873e98f3 0x1d5263fc299128a 0xd1463f8c918b92 0x172c3a94c7f8616) (w 0x1d6463c85b1193e 0xc2c3ac8c910616 0x13ec35284c89947 0x2ea421984cf0a36))) (q (q (w 0x1440e081b514ba 0x12c464882991456 0x1d442878c7f0e76 0x31e42d8823f1946) (w 0x3242219c30b0eb2 0x30bc1a18ca317c6 0x16c42198301060e 0xc06185875918f2)) (q (w 0x1d641808c7f18ed 0x31cc5f543018616 0x29745ed819f1752 0x10ce14c8c9f1456) (w 0x146e107812d13c5 0x141a352c5dd116d 0x305a52ec1d503f2 0xc244bc83450d4a))))) (q (q (q (q (w 0x25dc61c88b68d4b 0x305c180830912f2 0x8fc2d889790866 0x2f6e63c83010612) (w 0x305c55c8b1b17f1 0x7c237870c985f 0x6dc60f80d501e2 0x25e42198bdb0366)) (q (w 0xc2463c85b1047e 0x23b4123470d8602 0x1dc63b88ba291db 0x1b044ab8ba51065) (w 0x21b439a84b10992 0x1b025d1c5c90eee 0x1ce42b3883712fe 0x16c42378ba310e2))) (q (q (w 0x25fe2e488468acf 0xc244bc85b11905 0x304410882829747 0xd140c583708507) (w 0x2f1c10d88b6974b 0x2f5400f4bdb8366 0x84459187ed0ace 0xa0c1478ba5190a)) (q (w 0x305c26e830914a2 0x31e4180870d1746 0x25e45ed4283847e 0x1fb61a18c868acf) (w 0xa0c147818f190a 0x137460b856714a2 0x31e411f870d1746 0x25a141c3010612)))) (q (q (q (w 0x28b4614803b0082 0x2fa426d81f1174a 0x25dc2198ba900a2 0xa645158979033e) (w 0x2e9a01dc1630612 0xec0b586a50c5a 0xa0c11f8c790b62 0x239a01dc5f90602)) (q (w 0xec185873d0612 0x8fc440403b8bf2 0xc061a485188507 0x2f62185c2c50e59) (w 0xa3c0f444338176 0x146614e89ae83d3 0x1b922b3c00b185d 0x139426846a589c6))) (q (q (w 0x126624c832c89a3 0x2542372c4d90b05 0x8cc3d8470d8302 0x15944658b288467) (w 0x21542e488508e5b 0x4c436b48cb8076 0x2546333884c91cf 0x21542e5884f193e)) (q (w 0x1e4a465c03b1196 0x172c39949779772 0x17e446549af8e72 0x23fc59448cb8bf6) (w 0xd0c1a08bce94a3 0xd0c1a088389747 0x2f562e488549773 0x205a5ecc35306e1)))))) (q (q (q (q (q (w 0x1a4442a46458c8a 0x2f6e11d8bc68d23 0x2fa642084730ea5 0x68a60fc0bd16f1) (w 0x75c5dd4c29852e 0xd0c10b8bc6985f 0x1cbc630878c9873 0x11bc423417f82fe)) (q (w 0x172443e4c6190aa 0x31de0b2876c98e7 0x27f263cc13113c5 0xec42a49fd871a) (w 0x320e210849c98ff 0x197c5e7846f1881 0x321e237884e990b 0x5264fc2971835))) (q (q (w 0x2e40d048cb9196 0xdc2651c32b128a 0x85445b4ca584fe 0x2c920e7c36d039e) (w 0x25e416e80f70172 0xda41b681cf052e 0x85c608837086db 0xdb4608cc171872)) (q (w 0xdb62fc88cb09ba 0x305a61cc2090f61 0x32ae1b5836517a6 0xdb646585f906da) (w 0xcac4a280b9116d 0xd041a18c36995b 0x235451581d1195a 0x2f8261bc5f90532)))) (q (q (q (w 0xa6461b836517c6 0x73c6084be18bf2 0xdb426e85f9193e 0x32aa0e7c8cb17c2) (w 0x232c0e78be10bf2 0xa5c1478b48839f 0xdb60eb82db09a6 0xd945d8820905a1)) (q (w 0x1494274836d06d6 0x306a0e7c8cb039e 0xe2456742d18536 0x6845e3436b8816) (w 0xe26079894a86db 0x2ca2465c0f315fd 0x2d5c1cb4aff87fa 0x2f1e17f87ba9763))) (q (q (w 0x2f8635f87a70e7e 0x2f8e63381850f09 0x24c612289310495 0x227c46c8c7d0b75) (w 0x133436686c50cfa 0x136c0f48ba89823 0x277a60dc299145a 0x17f24eac29913aa)) (q (w 0x3cc4eb4c37839e 0x2d9c40049d7852e 0x25e44948ac296cf 0x3c44974cab81da) (w 0x32be2f884a0995b 0xcc426d804b1432 0x2842659ca2d0656 0x200265ac32d069e))))) (q (q (q (q (w 0x30ac5af4cb787fa 0x15243d34b5f8662 0x2fda2a4c35107b2 0x17344064cb9842a) (w 0x203c58c83c91977 0x32ce14c8cb2997b 0x203265fc21b1975 0x20042e68c511142)) (q (w 0x330606a8785002a 0x203c14c8c2d0661 0x1e9c07b81351982 0x200c64d88009983) (w 0x1d143c28cc101e6 0x29bc2a04c9b802a 0x203465f8ab90792 0x1e9c4ea880f0b9a))) (q (q (w 0x29be3d381351936 0x275c40185531001 0x27544078a6f0aa7 0x11f4405850f1936) (w 0x32f2537cbe30e8a 0x3b43d381351966 0x15044064c9b81e2 0x1b0c2e683bf0a8a)) (q (w 0x1e9c65f8801193a 0x154c407880b0a1e 0x143c64d89d5101e 0x154e40580150f0a) (w 0x132c1eb813b0965 0x188c47d815d0116 0x2d0c37c86f70c72 0x22043938065080e)))) (q (q (q (w 0xf5e40387ff002a 0x284208dc30d0235 0xf02311ccb5041e 0xc340108a530312) (w 0x4d41eb84170c46 0x32ac078845f0f4e 0x11bc23a84791006 0x17443c2855308ce)) (q (w 0x32ea1ebc80b1012 0xa640d1880f0bba 0x1d941a8832b052e 0x2f022a9c78502d6) (w 0x1e140b587650252 0x29bc1eb85530def 0x1c6a1ebcc37039e 0x143c3dd87bf05fe))) (q (q (w 0x1cc417f8c108aa7 0x57a2a9c5530ea2 0xff403b85b30c62 0x1cf43a4873184d2) (w 0x1efe06a87bb05fe 0x22063c98731105d 0x17d23dfc0d50f7e 0x2ae43a94a118a8a)) (q (w 0x9a44a385cd094e 0x86c2e6875294df 0x1d545378333065a 0x20ba537c7bb05fe) (w 0xbfc6088b4387fa 0x1efc4ea8a6f0ea2 0x1efe1eb8015039e 0x29be25380bd137d)))))))) (q (q (q (q (q (q (q (w 0x31c419081fb013d 0xfcc53782d90322 0x23ec12284cd0382 0x19cc33d80631156) (w 0x154c1b089471336 0x844101833306a2 0x1c8c1988c2b0656 0x73c3df8be1052e)) (q (w 0x541eb8269186e 0x4d40998be08aa7 0x154e00a81cf0aa6 0x11f439e873118f5) (w 0x255c2d947bf81aa 0x31ec1fe807707de 0xe3423e82690e7a 0x1efc23385e308c6))) (q (q (w 0x2f8c1eb80150aa6 0xccc4cd4553839e 0x1efe198832b0406 0xff4537c3951441) (w 0xefc1e48c010faa 0x32cc5e0c00b1632 0x220461b855301e2 0x22061eb801501aa)) (q (w 0x9142508a650cb5 0x22a2532c2030096 0x105c25083c1078e 0xccc4a38afd094e) (w 0x6dc532832d173a 0xb7c0e081db175a 0x9a43dd82e31782 0x154c44089d5002a)))) (q (q (q (w 0xb7a0edcc3707ae 0x21aa532ca650382 0x251c2e684a71572 0xc34532832d0666) (w 0x76c42c886d0c46 0x9a461b888113aa 0x76e2a9801507ae 0xcb419582970341)) (q (w 0xb8c65588b690b3 0x2d0c26648818f76 0xd8433d88fb1102 0x9a40ed88590666) (w 0x76e2a9801507ae 0x10d43444881826a 0x1b0445981ab0992 0x100c202889f0ce6))) (q (q (w 0x56c51386330c62 0x299406a892e94cb 0x65433886af0d9e 0x4cc09886bf0d3e) (w 0xf5c0ed81211102 0x1cc44134195802a 0x76e06a80f10f16 0xf0234fc8c510c1)) (q (w 0x188c49a830d004e 0x128420b84bd0d3e 0x12c10d8b191502 0xf2460043c18016) (w 0x64a398c00b1632 0x46e18683e50236 0x188c27688a70d3d 0x117c20b88bb0236))))) (q (q (q (q (w 0xf041988b9d0e62 0x540e781db13aa 0x119c2a983d7186e 0x149a08dc19508de) (w 0x22ac59041db81e2 0xd84186867305b2 0xccc1a782030f62 0x21641988c2b107a)) (q (w 0x76c497829713ae 0xf5c1348c370236 0x6542378553002a 0x76c099892e8237) (w 0x654237811b026a 0xa6456c411b8aa6 0xcb419588590436 0x60461b875b06a2))) (q (q (w 0x6561eb811b02ee 0x1aba0edc12d0eb5 0x6540ed875b0252 0xf5c08d818102ee) (w 0x6563cf83608237 0x76e4008b410b1d 0x128420684a71401 0x62408a43c1894a)) (q (w 0x117c00f43d78192 0x1e121f2c46708de 0x1dc4174527931e 0x7446078cba8aa7) (w 0xa6426e8b5d101e 0x188a2c7c2150662 0x303c29f81d109da 0x9743c04731842a)))) (q (q (q (w 0x854196833306c2 0x1284022825a8f3f 0x23ec5ca84a7107b 0x7443ea879f0cf6) (w 0x163c398869f0c46 0xd2c1a7829909ba 0x73c10a832d0662 0x86610c8a1c8b1f)) (q (w 0x163e08d858f186d 0x163a398c4190b0d 0x3cc561458f826a 0x1cfe656873e8f3f) (w 0xcc2440c1890299 0xcc2453c217052e 0xc8245dc1a30342 0x22dc0d681b101f6))) (q (q (w 0x7443d840fb8e7e 0x286405e84ef1586 0x1734407473f940e 0x17343aa48c5901a) (w 0x26fc2538a690ea6 0x28e24c7c0ed017a 0xa5c4c782d905c6 0x1ec40e888c508de)) (q (w 0xd3c39f8c010d3e 0xcc461584db0666 0xb6614b88a710b2 0xe5436189d91441) (w 0x143c16c498f87fa 0x1ec439f869e85b3 0x30ac26d834f03a2 0x229c42c8ac30662)))))) (q (q (q (q (q (w 0x21b24ecc0f3052e 0x21ac1a785cd0e7e 0x21641988c2b09b6 0x232c16c8297114e) (w 0x46c61b81cf1176 0x152c4ff42d98b1e 0x694503840d033e 0x1bb44c78a248a97)) (q (w 0x1abc2a586cb0b9a 0x69409088f908de 0x4cc35f80fb0a1e 0x3ee0e7858f05b2) (w 0x149c0c081770eb5 0x149e0bb86ae85b3 0xb641a8854907b2 0x20040bb87888a93))) (q (q (w 0x163e25e849e8a97 0x22ee40581770f25 0x216247cc5270f4d 0xeec08a498f86a2) (w 0x4a429341198232 0x2c2a443bb8dee 0xeea293c2d9131e 0xb6429383bb825e)) (q (w 0x46c61b81cf01f6 0xaec08883208237 0x130c17080c503a2 0x3cc14d842505a2) (w 0x4466598c1a818b 0x2c642e683c910e9 0x446005811110f2 0x1b643068aa1154d)))) (q (q (q (w 0x20d40378395172a 0x19cc33d895711f6 0x65429183610396 0x1f8c10e82690f7e) (w 0x211443788230f8a 0xcc410186d10146 0x21e41a5873e8397 0x21d42e585cd10fa)) (q (w 0x8bc0e588a709b6 0x216414b83330662 0x73c40881110da2 0x86c46d41118236) (w 0x72e195832d0532 0x21d421085cd10f1 0x1f8a168cab9093e 0x9c41348737066e))) (q (q (w 0x1b3433e836104ba 0xccc16884a7172a 0x305a0e5c8350396 0x275c45389d9018a) (w 0x204408881cb0da2 0x1b42062c1cf0236 0x4d436841118266 0x316062811b0266)) (q (w 0x3140e5c1770f31 0x3160e7811b1022 0x46e025800b1631 0xcb2168c8b910b1) (w 0x297a08dc8590236 0x173443543218186 0x12c43b2452790da 0x9745a845499026))))) (q (q (q (q (w 0x2fc060858a8def 0xeee1dd82d88fc7 0x1d22207c413081d 0x7d461c441382de) (w 0x1cc2436c25904b6 0xa5c39145a18b42 0x2c09a8b188e63 0x236e1e3849c9173)) (q (w 0x263e1e381350941 0x244646c82691221 0x26fa381ccb10e05 0x236c4e749d98846) (w 0x2806134856091b7 0xf3250ec0d9139d 0x6bc1b6430b8616 0x67c0d68bba86db))) (q (q (w 0xdb60d2836c879b 0x117251ccb11121d 0x184c1ae43ad875a 0x184e38a87e688bb) (w 0x2d044058c490fcd 0x5a438e4a5f8f0a 0x19c39c4a6582e6 0x1d340b6878c9543)) (q (w 0x152c414416d8306 0x213c0bb880c8307 0x20040c3872a8a97 0x152c3ca41879052) (w 0x1d140b287848e57 0x5bc39d41658eca 0x2bce17a8af2954f 0x2c460b880db18a1)))) (q (q (q (w 0x1db2553c169154d 0x2c6616c880518be 0x45a590c91d02b5 0x1e4a5a1c0c901de) (w 0x1c4c1b14b5194ae 0x1cf40bc875a9783 0x20da0b2c165154e 0x8242bd46478c8e)) (q (w 0xffc53f4aa7852a 0x1f661ec87d894ff 0x2a9e1968aa70655 0x8725f0c8e30e09) (w 0xcba608c05300b6 0x1a4a60dc3330406 0x684194469383a6 0xf643ec88e30252))) (q (q (w 0x4b409487ae8fb3 0x29fe0ba8a7e986f 0x2d4a61cc3171749 0x31261af825d0666) (w 0x1d2a62fc1050299 0x9c44b6491d923a 0x5f438f4c7180ce 0x31241b1417d8eb6)) (q (w 0x21ac45687529893 0x72e0e588529937 0x1e22492c9250fdd 0x235a655c80112da) (w 0x5f2023cad3008e 0x3cc0d0417d94ca 0x95c00a4a6585c2 0x310c1858782995b))))))) (q (q (q (q (q (q (w 0x310e49084528617 0x20fc3c98b390fe9 0x32c60e48c6e907f 0x2142659c06702bd) (w 0x27f41f74cb587fa 0x19c13888f49977 0x11dc23d868a997b 0x11ee1c683ee88ef)) (q (w 0x5247ec8fd0999 0xb8c12e84d389a6 0x32fe1b08c6906be 0x9545b1820d09ad) (w 0x1dc419420d84ea 0x132c1ea856296c7 0xf5620186c10dde 0xfba660cb630f2d))) (q (q (w 0xf6c2054cc380ee 0x33164b08b3c8817 0x12c4663cb951065 0x332e0bb87969993) (w 0x194208c41102bd 0x333e00580f6999b 0x2c12668c1e30489 0x2a401a801b03c6)) (q (w 0x57c0ae8249048e 0x2c1615486390c2e 0x2a400d80350c19 0x1d2c0ae8249048e) (w 0x2a603b86311156 0x21ea352c1eb0d49 0x17822efc5df0bee 0x2c141b045e199a2)))) (q (q (q (w 0x56a582c67d06c6 0x29606b80ff014a 0x35e33e86171325 0x25c644827f1071) (w 0x40e0818105019a 0x1dda082c3131071 0xc5c08249938262 0x52c49d86ca820b)) (q (w 0x41402983711277 0x1dc0d44cd180b6 0x2c3460885231066 0x21ec2d382c30176) (w 0x10fc4548843097a 0x2e3401d85ab08ce 0x20e4066835315de 0x9ec13f80910fc2))) (q (q (w 0x1740828cd104ba 0x1ddc3cb886100b6 0x20e413f89f28587 0x40c0a6835506a6) (w 0x47a081c7770586 0x169e0a782c3910a 0x2cc15f8c090d95 0x2bbe43080a10b4e)) (q (w 0x8457780391275 0x4141b883531072 0x20e406687dc9277 0x1f7649d808d04fe) (w 0x16c1aa8c5f1911 0x1ddc4c981030fba 0x5d40b587550e6a 0x203c0b1879702e2))))) (q (q (q (q (w 0xa7c19541039996 0x32240a683090192 0xc260dc805b06aa 0x2841da88c9159d) (w 0x20e413f8021023a 0x41443080cf019a 0x8464547dd8612 0x4143ee8115029a)) (q (w 0x329441c47dd8612 0x41406681471193 0x2445ec88389277 0x1f7449d81150042) (w 0x1cd43bb8309020a 0x58c3cb817502d6 0xc260818ccb101e 0x4fc1b880910229))) (q (q (w 0xd4c34e413f8286 0x45401080231072 0x232234ec10510c2 0x4fc34e8141019a) (w 0x104365413f820a 0x1a7608680c9012e 0x1f7608b88850141 0x322434e815505e6)) (q (w 0x4fc13e805b06aa 0x2b1c41c413f90c2 0x1cd409f877685e7 0x203c0b1817502d6) (w 0x1e5c18481031996 0x1d540b887968207 0x24c0aa41038206 0x40e0818850827f)))) (q (q (q (w 0x43e0a7810f0141 0x57a184c3fd11f9 0x23b234ec6bb0c72 0x21cc2a08203150a) (w 0x15141df81030a52 0x91c29985ce9193 0x1be437786170152 0x1f0441088c90ac6)) (q (w 0x256a054c3ed0206 0x17e4407453387fa 0x20ec1998a109193 0x1b1c33e897b06c2) (w 0xff413484cd0d9a 0x1a2c1d485b491fb 0xcf619e8c688b6b 0x24ee319890718a9))) (q (q (w 0x21b2443c26b110d 0x2ffa436cc75057a 0x4cc60f495b852e 0x284606288049327) (w 0x2fb412a84f704b5 0x2fda27bc21505ae 0x229c4c94a858532 0x5142504aef8266)) (q (w 0x2f6618182dc971b 0x2f325cfcb9f08a5 0x2dac55b4bcd801a 0x184e389861296d7) (w 0x2dea477c8ef0029 0x1d7a5bdc00b0096 0x127457883bf0242 0x2f8c0b7880497ef)))))) (q (q (q (q (q (w 0x307e25384ca97ff 0x317e06d816f1231 0x3122645c2691515 0x2dfc4004ca5842e) (w 0x28160b78a049997 0x16ec1b1855d0999 0x18c444f86730d82 0xd141964cd18c66)) (q (w 0x6d40dc828099a7 0xd0c1398b528503 0x18c47942738412 0x1bf610486fd1892) (w 0x19642b1852b110d 0x23ce135863512f6 0x9a446c807714e9 0x11ee23d850894eb))) (q (q (w 0x2b9c12d81f900c6 0x9041664cd583a6 0x317e1348c5e8483 0x132a66bc0c3053d) (w 0xa943044cd9880e 0x1c2c33e835f054b 0x9bc13684e70b6e 0x336e1fe84cc89cf)) (q (w 0x33762a783c5129d 0x492120c24102bd 0x337e0ae815f01ce 0x2d2a670c3c517e9) (w 0x1a2a5a5c34d0692 0x1fd2671c46908da 0x1a2a4d9c7fb1366 0xa7a1fbc3fb07ee)))) (q (q (q (w 0x2de21fdc4230842 0xab44c84ce5884e 0x3fc0f38013044e 0x57c0808363014a) (w 0x40658480c48027 0xd7a0e7c5fb039d 0x1fc14240138026 0x79e10a878104b6)) (q (w 0x30a2113c88f06bd 0xab616b825b0082 0x75c1f084db140d 0x223e10a82171456) (w 0x1de24c8c33311e9 0x10c2673c81102d2 0x33a63fc87970206 0x912633cc671009))) (q (q (w 0x57c6094ceb84d2 0x304e30b8639048e 0x2c09986b516f1 0x33be2538b1099db) (w 0x2e6a678c4bd17e9 0x80c4824b9b8312 0x2e5458286cc99e7 0x25b267ac07704d2)) (q (w 0x2a267bc2ed01b6 0x1f0403b8b050d52 0x2a6081885f1042 0x85c12b81ed119d) (w 0xbbc4fd88e499f3 0x33ee47d84ca93f7 0x33f6176816f0fa5 0xca4090820311d9))))) (q (q (q (q (w 0x4a40a64cff8f7e 0xccc635815c9a03 0x9a43df8cff0242 0x22b61fe88ac98d7) (w 0xb3204ac095027d 0x15bc2dc413f85da 0x159267fc6a708de 0x1dc1fe8b050df2)) (q (w 0xefc5684d0384d2 0x18c459e8b9502ba 0x35c2d986a90d9a 0x2b46134807707fa) (w 0x22a4231839f01f5 0x3c42d884b9126a 0x2ae44ec892e81f7 0x3c456887d51a0b))) (q (q (w 0x2d4a683c01f01f6 0x27042fa82370466 0xc341818465179a 0x1e9a080c0f10202) (w 0xff450d84231572 0x3c446288011682 0x7c2fe8101002a 0x341c6828ad8846f)) (q (w 0x3ec0808015046e 0x7c07885b10bfa 0x8de10b80148203 0x20b43c8853f15a2) (w 0x13a4276869f1012 0x3c462e892e8607 0x312232c01f13b2 0x2b4400a85258a4a)))) (q (q (q (w 0x119426b88c50faa 0x16c42fe80fb01e2 0x119456c492f803e 0x16c42fe80fb125e) (w 0x7c07883030202 0x19b43808cfe81f7 0x2ec2080c6bb0d66 0x404597840d0ada)) (q (w 0x11bc6688a550242 0x1b7c38589488203 0x3a462184308607 0x12844ce84a488cb) (w 0x25260b98cbc925f 0xb5c26e8c0f182d 0xe1c2ab499d8532 0x11642e385410b5a))) (q (q (w 0x7cc349851d09ae 0xb4c14c81b3133a 0x79a4cec045042a 0xb5c1688781046a) (w 0x79e0e78041133a 0x2f8c3a68bff0f19 0x1c6e238871a933b 0x1e124e0cc910eb1)) (q (w 0x115c5404a1b84d2 0x23d208dc1350236 0x191e3c488010c8e 0x1e125d8c2691025) (w 0x19f431c83610e96 0x1d2c4b08c5297c7 0x16b41c38a1c97ff 0x1b84614828f0876))))))))) (q (q (q (q (q (q (q (q (w 0x96a21dc2990bee 0x30a416b821503ce 0x1ba45fd41e78bee 0x12dc22b85c709d6) (w 0x128425d8a811172 0xaa2d6c041008a 0xe041f180f10322 0x6cc250892f1172)) (q (w 0x10ec2d68af915ee 0x17ec2fb82d30532 0x79c0418039008a 0xae6148041065a) (w 0x20e26e8b15182d 0x20a1f1c0770f25 0x116428485f7026a 0x7fc0fc80968107))) (q (q (w 0x2cc40968bfb00a6 0x116627581631632 0x17dc5fd851d1355 0x1a345e245ad89d6) (w 0x2f8c35483ed0d1b 0x191e1418b270c8e 0x6421dbc3b70815 0xedc04e809b0212)) (q (w 0x8e402683bf0c8e 0xccc2d68af915ee 0x17dc06a8299065a 0xac22c81e7002a) (w 0x30a409a8c290bf6 0xac04185c68057 0x30a416b82d30532 0x46c2e3402b8876)))) (q (q (q (w 0x58c04b8b30809b 0x10c567809a8107 0x305204dc04b007a 0x2c9c60984110df2) (w 0x7e4041809b0506 0x13ac2bd851f03fe 0xf4025804d0a1a 0x10c1918327041e)) (q (w 0x5421d802b0406 0xa3c14c85fb03ce 0xae61482d301aa 0x270a026c1211445) (w 0x19f446c4083861e 0x2761d486a48137 0x1ec2084c2690329 0x114208dc1ef1316))) (q (q (w 0x6820c8c47101be 0xac16f41e7817e 0x1f1c08d82e08473 0x27841178299163e) (w 0x30663a80c115a6 0x20a2141c34d0ed1 0x3040d742d3818a 0xc142df8bef037e)) (q (w 0x20b414c892905a6 0x26e414141bf83de 0x118c3d785ef008e 0x20dc26c85030d6a) (w 0x20a45f78a1918ea 0x17142df83110bee 0x9a40f7882d060a 0xa640df8933002a))))) (q (q (q (q (w 0xa0e0e7880105aa 0x2fbc16bc34f0bf9 0x1ad43d780470572 0x20b450c8c7509b2) (w 0xb5414c893303de 0x172c41843b7839e 0x8ec4a9840b906e 0x10ee023820f0bce)) (q (w 0x1ebc14c893319d9 0x2a6c11d895288b3 0x2fbc21d84590422 0x6fc14183b7057a) (w 0x6fe41682d503de 0xa0e4ad822f0865 0xede1078a250661 0x6fc16e82830f5e))) (q (q (w 0x328c509443b8532 0xb7421d8c3b0582 0x10ee0ea8299037e 0xedc61d834b0815) (w 0x31d426c83e1008e 0x10ec0ea82991432 0xede14c81bf05ba 0x31a41b086f70029)) (q (w 0x5a40ad86310ce6 0x48461b87690f12 0x200414c895b0662 0x61a21dc0d5039e) (w 0x1e220c3c163130e 0x61c3d788cd0826 0x2eb45188269032a 0x10ec101888f002a)))) (q (q (q (w 0x7040e788010666 0xedc14c81bf05ba 0x251421987ae830f 0x6fc16e8187076f) (w 0x11cc48a41878532 0x1e242c6882702de 0x20b43d780c101e6 0xedc19981cf1002)) (q (w 0x333a0dfc8350532 0x1d240df8413985a 0x8bc61d830d061e 0xedc19982b90876) (w 0x61c4ef8a2b05c6 0x2fac49f41878532 0x2784117811b037f 0xede15c81ef0532))) (q (q (w 0x10ee46b84330341 0xb7417083b715a5 0x56c3c242e18532 0x1e5204dc6390136) (w 0x17dc60b43b782d2 0x13ae45188d888b3 0x2dba281c32516b1 0x4d4365451f8372)) (q (w 0x19b412083628b5b 0x2cac668870b0cfa 0x2f24333846f05de 0x17e446285f710f2) (w 0x149c0748103182e 0x16fe03b8c6a8483 0x7042b1852b0489 0x1434363850712f6)))))) (q (q (q (q (q (w 0x1d522e2c7df099a 0x171423e846f01f6 0x21cc26b85b31156 0x3ee13483590206) (w 0x3ea2e2c1330e61 0x1f5443c80c507fa 0x3ee60b85f710a2 0x16b2323cced0d95)) (q (w 0x225446c45ad8266 0x1ad611f8cec8ccf 0x7040e48bbb0a4d 0xa1c14f89fb036a) (w 0x263c4c446e189ae 0x1ba61cf893515e2 0x16b43df80770f2d 0x1f54134800b0dc2))) (q (q (w 0x3ec3fc88790206 0x232411f864708b2 0x17b416840fb982e 0x188c0e8883d0b5a) (w 0x1a7c60b8b07042a 0x191e07d80150b5a 0x231c49683950a4d 0xe041d087d5196a)) (q (w 0x127c206869f09ae 0x11bc2d684a1077e 0x1b2c4ec8c0110a2 0x1fe237bc8790c8e) (w 0x1f0a398c0c50482 0x2b6439887c783a6 0x17dc42886f70716 0xcac615834f1072)))) (q (q (q (w 0x2764061841f1802 0x1a7c60b84d7093e 0x1b2c07d80150b5a 0x1f1c120441f8c8e) (w 0x2b6441c89c91802 0xcac3fc82930186 0x17b45928c3305a2 0x3ec00a85ad09ae)) (q (w 0x24d425c86470d96 0x3ee20f8c170d3e 0x2c12120c46f0991 0x8e416d441f80ee) (w 0xb6e00585c48473 0x11bc0628309197d 0x21d41998c01109e 0x1dd41db87d508b2))) (q (q (w 0x231407d85cd06a2 0x2b622e2cc17068e 0x754284850d1a06 0x216c34f80c50dd2) (w 0xd3c618881f0f7a 0x1dd41db84590696 0x4d407d85cd06a2 0x213c60b8347118a)) (q (w 0x3ec2e687d50b8a 0xd3c61881ad002a 0xb6c07d85cd0696 0x29a442742db982e) (w 0x4d441e4647894e 0xccc32386ed042a 0x116443a8347118a 0xd3c61881d10f3e))))) (q (q (q (q (w 0x173416d8c170696 0x3c451b464781f6 0xb6c0e886470ea6 0x3ec2e6834f1862) (w 0xb6e2e28c170696 0x26f42b78997109d 0x116443a8ad901b6 0xbb41af8677113e)) (q (w 0x1dd40bc82db0fee 0xccc07d85cd06a2 0x5e660b8347118a 0x1834063804f0279) (w 0x25c4312860f024a 0x213c45884c90752 0x23ec07380e10b76 0x2b644de862f113e))) (q (q (w 0x164433a86770cf6 0x24541af856f0b26 0x216c43a82ef076e 0x2314199881f0f7a) (w 0x77c1a88775068e 0x305c1a5834f1862 0x17340bc82db0fee 0x13e60b85f701f6)) (q (w 0x1a2c26583f51061 0x18c447d8cdf12e2 0x11d41af86730cf6 0x116443a82ef08f2) (w 0x207c3de885b109e 0x1dd41a388c50666 0x13c16d87f706a2 0x31e60b80fb0b9a)))) (q (q (q (w 0x15bc27c89fd1379 0x149c613850f0ad6 0x19dc444889f157a 0x11bc1af801f0ce6) (w 0x17dc54c887505de 0xd1c462833309ae 0x305c1a5834f1862 0x3ec2e682db0fee)) (q (w 0x31c031804f08ce 0x2b6407d85cd109e 0x4f61db8774818f 0x540908c0b02b9) (w 0xd1c462813d018e 0x3ec2e68c1706a2 0x12845bd872282f3 0x18c44ec8179053e))) (q (q (w 0x11bc56c8673003e 0x17b443a884f18d2 0x4f406380150bee 0xd4446282db009e) (w 0x305c19983470696 0x20c2027c0fb0b9a 0x80c56c854b14ea 0x13c3fb8ab705de)) (q (w 0x231400a85f710ea 0x3ec2e68c170bf2 0x2b4406a874a818f 0x4f431885b2827b) (w 0x152c418826907fa 0x231442785f710ea 0x3ec2e68c170bf2 0x31e00a80c715b2))))))) (q (q (q (q (q (q (w 0x137c2fa83df0aa9 0xcac24f84a10412 0x149209ec5f7065a 0x173442785f709ae) (w 0x5e660b80c701f6 0x77e09981350dd9 0x305c02780c7027a 0x2722063c0fb0b9a)) (q (w 0x7c0d684330846 0x12e4027869f0202 0x31c25e87750302 0x21d43fb82ef109e) (w 0x231407d85cd0bee 0x30c456c8c170bf2 0x173455b82150412 0x135c292804f01f6))) (q (q (w 0x3ec2e6884f0bee 0x1f0c2934101982e 0x22ac12288d30382 0xbbc10188d90ce6) (w 0x9a40bc87f7156e 0x1dd40c08101002a 0x135c0638935097a 0x17e4462804f0d3e)) (q (w 0x305c42785f710ea 0x2b62063c0fb0b9a 0x213c2fc88c502ee 0x40607d85cd182e) (w 0x9a437f82930dc1 0x6e443a804f047e 0x4f607d85cd0fee 0xf4c27c83a70731)))) (q (q (q (w 0x16445458b2b0b76 0x309c2878b970ad6 0x70400d8bbb0a4e 0x216c26b89fb0596) (w 0x227c33988891226 0xd8c33c897b0cee 0x3ec2e6887505de 0x5e609981b08037)) (q (w 0xa1c16dc32b128a 0x6d4427804f0036 0x231407d85cd0fee 0x6e60b85f70bf2) (w 0x9745a9821502f1 0x4f400a804f0036 0x17e446280c70202 0x68a07dcc170bee))) (q (q (w 0x3ec19581798526 0x6c12e8b53042a 0x17dc027813d002a 0x31c60b85f9118a) (w 0xa3c16d401b8202 0x6e02780c70036 0x472027c3951061 0x223c16e40c78886)) (q (w 0x286406081a481f7 0x235c37f80fb057a 0x6e442e801b008e 0x80c1db81088183) (w 0x75c09a801513c2 0x1dd426d8427034a 0x203450c8c750382 0xd0416085310692))))) (q (q (q (q (w 0x30600d80c10666 0x6c07bc42101ed 0x21045f4844e81f7 0x28ac18680fa8203) (w 0xb841178c3103aa 0x426005801b064a 0x3ec18780271201 0x13840a48a35028a)) (q (w 0x136c2c284a113ca 0x6c170885d0212 0x2c11780c11862 0x42619287050096) (w 0x136c04184e10945 0x6c0848c75140e 0x30c419287050096 0x213a041c0c1045e))) (q (q (w 0xee00a80830076 0x6c01d81df13c1 0x31d420681008077 0x2454339858d0d66) (w 0x1d4c0b78be906be 0x1e54532880d10ea 0x46c183830f061a 0x8544478c3105c6)) (q (w 0xb844f080d50412 0x6c199803b03be 0x277a01dc0c110ba 0x82461881d10876) (w 0xec46b80470182 0x11c21d40838036 0x92a080c01b0183 0x302c30c41099816)))) (q (q (q (w 0x2034171854b0212 0x277c0e08203039e 0x20c00a88d70202 0x20e3ca801b0076) (w 0x11c041843b05b9 0x87201dc01b0076 0x6940eb895b0506 0x6c1f08a0709b6)) (q (w 0x5a403b86108107 0x204c3bd88370f36 0x2fac31183410692 0x80c06a81c109d2) (w 0x6c060822f064a 0x7540418215002a 0x7a427787b08203 0x172c0ea81010b0a))) (q (q (w 0x8bc1928a2b0076 0x40600d82dd0182 0x6c060834718fd 0x122c5544109802a) (w 0x3ec2508145146a 0x8bc00583570bfe 0x6dc0f48a07175a 0x161439080510212)) (q (w 0x854025810109b6 0x3041928a2b0106 0xec2e5801b05ba 0x40426d8585195e) (w 0x20c06083250096 0x2a1400d8a2b05ba 0x6c51582dd0106 0x1e9c0b482268107)))))) (q (q (q (q (q (w 0x242c35786cf068e 0x4841998131026a 0x6c46b89e112b6 0x20c171803b0b96) (w 0x13b411940fb81aa 0xe841c08acc8203 0x2fac35881fd12ce 0x1cfc05e80f309b6)) (q (w 0x20c15c82150342 0x6c060822f064a 0x104c382410981f6 0x30407d83250212) (w 0x6fc3d841098036 0x46c18681088237 0x3ec06082b9045e 0x3da084c0830036))) (q (q (w 0x12c25140f7884e 0x31d443684e10e0a 0x18c40af806301ee 0x30d40b7835f0ce6) (w 0x42418387591026 0x46c0db830f061a 0xccc15c8325045e 0x35416a80fb0182)) (q (w 0xb8c01d85cb0036 0x4cc0cf403b8106 0xec17089df026a 0xff4457403b8036) (w 0x108464684da8107 0x163c58c40f79602 0x9fc18b837081f7 0x46e1a889a28213)))) (q (q (q (w 0x1c9a09ec5f91632 0x5f43b2878502ce 0x1dd40b5884e82fb 0x6fe61a8ba70b96) (w 0x75609e832b0262 0x4f40ea8345037d 0x7560bb8854837f 0x6fc09e8813186a)) (q (w 0x4f42a58c3483bf 0x4f60df81df0b96 0x6fe37685cb1215 0x172c0efc1d51025) (w 0x2c58f41e98a96 0xa0e2cd85828467 0x264a084c18f0211 0x5bc67b42b98016))) (q (q (w 0xaf60058aee82df 0x103a156c3270559 0x5dc67a42c186ee 0xb6e49a8bf685ab) (w 0x312183c21704ad 0x5cc638430d8b62 0xd1e59a884e864b 0xe6609a8133037d)) (q (w 0x21d21d3c44b18c1 0x1a643fb43b7990e 0x128c1c386aa87bf 0xcac19884e10c3a) (w 0xccc6308914870f 0xbbc195858d10fa 0x6c2c383871026 0x21f401d83df027a))))) (q (q (q (q (w 0x112c6308b2e87c3 0x16e400b82a6881f 0xa9e0178c550d4e 0x1c40df82150fc9) (w 0x183437d85b48827 0x48c25584130c16 0x204c36b83310ef6 0x13341e882a705de)) (q (w 0xbc1d388550992 0x1b043808a550862 0x1aec35986390cda 0xf842068427081e) (w 0x4f400d856910fa 0xec1ef83990896 0xe9e43387c9104a 0x204a1e8c3bf1105))) (q (q (w 0x2cc07c43e18bf6 0x12c5c689868167 0x103e198832b037e 0xdf221dc0770029) (w 0x6fc025840f004a 0x17ec2f440258662 0x8bc43487cb004a 0x31aa012c3310656)) (q (w 0x941a088130c82 0x4f40df8215002a 0xe64198832b074e 0x16f44f38200804b) (w 0x318c55a8beb0b3a 0x162c22a85871406 0x94005842717c2 0xcac117801b074e)))) (q (q (q (w 0x1422012c3990662 0x16742de838b1352 0x280c6318ab517d6 0x2f842c584550b0e) (w 0x8bc00d800b084e 0x6fa100c3310656 0x9ac666440f842a 0x110e101840f002a)) (q (w 0x110a22cc949106d 0x4f401287390402 0xcc41d3886901d2 0x9601d83df0732) (w 0x11b403e89711729 0x2cbc0178123024a 0x18c435988fb14aa 0x19cc33d8413142e))) (q (q (w 0xd8447a823f010e 0x10343bd8281050a 0xd0422a83491026 0x2094074801b036a) (w 0xccc2d888670f92 0x1ce203ec25d045e 0x9dc13c881308b2 0x5432084108403)) (q (w 0xcc410180e9027a 0x97401d83df0732 0x8043e54281804a 0x8bc19980e900fa) (w 0x94140821519ca 0xcac1d3813d0036 0xec1ef83990662 0x7243208610804b)))))))) (q (q (q (q (q (q (q (w 0x80c074813d002a 0xe6401288710662 0x109c207803b07be 0x6c01284db0b16) (w 0x1042012c3990662 0x4f460588f51836 0xec1ef80e90732 0x203413480250b96)) (q (w 0xd1a03ec0250b96 0xeda100c6310d82 0x3a40af82010bf6 0x1f436b87751816) (w 0xec1ef8399027a 0x6fa012c0250b96 0xcc410a801b19ca 0x9601280150732))) (q (q (w 0x161c2fd8399070d 0x7c03ec01b0842 0xe5c4274201804a 0x22a423f88750e2a) (w 0x129c2228a3908ce 0x8041cc8a03093e 0x136c4a083df027a 0x10842c3858d1602)) (q (w 0x6c01d8025003e 0x1c541cb88548403 0x119c454847f10fa 0x127c25384451472) (w 0xf7c09e83991406 0x163458084db1282 0x9400f84210b0e 0x8042e5801b0076)))) (q (q (q (w 0x96012801f00fa 0x1f643a85cb10f9 0x1a82012c0251869 0x17e401242018d12) (w 0x29e0538200845f 0x31aa100c5f70049 0x32e436842818c0a 0x1e6409e8281002a)) (q (w 0x804213822f1022 0x4844cf42018036 0x3a435d89ff0cfa 0x16fc3f54281965e) (w 0x3a434e43478502 0xd1c3f38b41165e 0xe6666d878c868f 0x6921d3c381139d))) (q (q (w 0x24d42c588db0a5a 0x9410088f110ca 0x33140af43b78036 0x161c2f289ce881f) (w 0xe0400d8201004a 0x16fc3c64201876e 0xb6a1dbc46f100a 0xb6e00a807707fa)) (q (w 0x4cc2848b611569 0xd8412e87a30742 0x1b343a0867d0a1a 0x4f401d8cdb07fa) (w 0x112c2c385a30b1a 0x6c2c584db004a 0xb6c65c820108de 0x8bc31b813d05de))))) (q (q (q (q (w 0x6c012858709de 0x104e10085b10076 0x4841c68aaf16bd 0x1d045138a0f0a1a) (w 0x52221c46f07fa 0x1f9c07484431952 0x136c2c6813d0826 0x162c117863708de)) (q (w 0xec00d80250b0e 0x1e0a209c2010b62 0x4cc0d244558de6 0xb6c65c832b08b3) (w 0x18dc22a84130666 0x94117813d0076 0x8042d8858709de 0x1d2a16dc01b0b16))) (q (q (w 0x16e400a870b0c72 0x2014074846f0886 0x9a44b644138fce 0x3a4245c0770887) (w 0x28c28684e68947 0x6944b68b390a12 0x9e412c80630742 0x1cbc37e8beb03a6)) (q (w 0x11bc3da8849064a 0x2a22192c0e90896 0xccc385832b0c72 0x32e419289150b72) (w 0xc962b484a3002a 0xc9449b80830fdd 0x20e2d8844b0826 0x1e342378bbd115d)))) (q (q (q (w 0x4f401d82db0106 0x162c26d858d045e 0x9410085870b46 0x161c2f283a70036) (w 0x301a041c0250036 0xe5423242db81d2 0x9424b889c864b 0x32e43d143a78106)) (q (w 0xec1a38413802a 0x109c206822f027a 0xec49b801b0106 0xd1e10085b10896) (w 0xedc00a8cb90f6d 0x804117813d08de 0xede00d8083084e 0x10c415382810ffd))) (q (q (w 0x1acc31c866d0e02 0xedc59789ff0d76 0x6c2b4834701d2 0x1034100822f027a) (w 0x32e40d242a78106 0x16342c288fd002a 0x109c3c683fd115e 0x4f41538be70f0a)) (q (w 0x20c100822f004a 0x104a153c3a70036 0x4f422a84270b7e 0xbbc041822f0036) (w 0xd1e01d8201054e 0x2cbc35986c119b5 0xd1c3f3880508de 0x20c20682a708aa)))))) (q (q (q (q (q (w 0x804117813d0076 0x20c11788008107 0xd1e2378828854f 0x2a0a1d3c0830402) (w 0x20a4140840d19a2 0x4f401d87eb16fe 0xa9c04182010b62 0xec3f54281874e)) (q (w 0x5c05743a78106 0x31543538335005e 0x19b41af843114aa 0x904366867d0c72) (w 0xbbc40a88290ed2 0xa0425384bd074e 0x4f400d8569054e 0x1e240418201004a))) (q (q (w 0x4d422c40178106 0x20e0ad80d5189a 0x16342dc870b0c72 0x4f42108b010b0e) (w 0x6c00b801f1282 0xf1c05c81a48503 0xe7c51c8af1136a 0x2c04487845f09b6)) (q (w 0x250401285a10842 0xa9e00d8017003e 0x692140c28108ce 0x22a449a898f13b2) (w 0x184c58082a7090a 0x5c00f8941004a 0xd642d8801b0076 0x313409a86ae874f)))) (q (q (q (w 0x192404d81cc876f 0x784304863b0006 0x19b41ac82cd0596 0xeda001c78f0efa) (w 0xc06a8c4d0266 0xd8c27885690f06 0x1c2c19a83390cfa 0x119c2c685b9122a)) (q (w 0x2c04153858709b6 0x7c4a0813d0842 0xa0400d803b002e 0x20c3ad4003874e) (w 0x16e438586390236 0xa9c2c384670b1a 0x9409e84211602 0x6c00b801f1282))) (q (q (w 0x1e9a001c003074e 0xcac09a80838266 0x942f38003045e 0x5c00f84210b0e) (w 0xd7a001c2010036 0x8bc07f88050272 0x1db43a6867d0c56 0x4f42dc83970e16)) (q (w 0x354233858f0402 0x9424f84a7189a 0x48450189411152 0x161c2c682a70006) (w 0x6c00b801f0842 0x26c1c386128137 0x280c47885871152 0xc0908421054e))))) (q (q (q (q (w 0x9400b801f1282 0x1e6a001c01b0076 0x31dc3a640259542 0xd443ec403b82f6) (w 0x2af40fc8ae68137 0x109414e858a8273 0x7360f68a58827b 0x2020f0c79d1001)) (q (w 0xa8c05742018016 0x58c0a98b18845f 0x72e0e588108503 0x1e62153c4550f31) (w 0x1d121c3c79317e2 0x20044058811115a 0x3bc1eb43a7900a 0x104e1fe8768876f))) (q (q (w 0x28aa22cc8a91685 0x36c48e449783ea 0x20d463d8bc68947 0x22b226fc82f0e92) (w 0xe5422644e785ea 0x149617789bc89f3 0x149e2508b1b0949 0x40629e81010a85)) (q (w 0x14c61f7859512d5 0x152e167891b08a5 0x15563fa80e90f25 0x162a2b5c171192d) (w 0x127c57d80b9034a 0x320c21083c908be 0xf3c1ba8a468adf 0x2df42aa459587d6)))) (q (q (q (w 0x25dc227844d165e 0x2e5c41a4555889a 0x16862b183fd105e 0x168e66d893909f1) (w 0x132426683f90951 0x1cf417f879887f3 0x16d61718bdd0953 0x2d322decc1908bd)) (q (w 0x26722e2c27504f2 0x2db408a45e78bf2 0xc8e05d80b50646 0x2e1c06484bd15b9) (w 0x58c2f385c51632 0x1c6408445e98bf2 0x8415c83d68beb 0x17145c38129147a))) (q (q (w 0xf5c18d85fc87af 0x842f48b870646 0x58c2e285f51632 0x1741e58b808647) (w 0xeec35780c9029a 0x17d458c878d00fe 0x5421ddcbd302c6 0x4a406481ef0586)) (q (w 0x27c3c88b8704b2 0xc8c1dd85c50042 0x58c2e285f51632 0x26741a2817a8587) (w 0x179c61a43238f1a 0x1e32191c3230cde 0xc8e19183bb82f6 0xf5e1b8831316a9))))))) (q (q (w 0xf5c1a083431699 0xb0a1ebc27b0bea 0x2c62161c323036a 0xc8e0b1832307ae) (w 0x34021ebcae90d5d 0x2a9c00d45c58192 0x179e5a387910262 0x179c11f88dd07ad)) (w 0xb0c1918b4707b2 0x587 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1917106),(4,14794586003383372562438),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634576),(9,239478555724302879372056982676053456799775627191435274),(10,1425454),(11,15704932439),(13,1982698),(15,1753174),(18,1134986279256711183),(21,136901480046743),(25,1058456974717698202),(29,85772107784223),(35,133603280740491),(38,11409006619),(39,1053900593833893959),(40,8966153548904489402536),(47,111611974123661),(48,435806883542358030672054009992),(60,15772467339),(62,138555110015096),(65,105563519270976),(74,66498631664601462463430801),(77,139104529801373),(78,297137347494756763937762803746),(82,708186330525489717430808944659),(83,289708195437664667597495754773),(84,40213609309650095603301628976665321503),(86,465561775529117575319551556915063255744546),(87,34456821063449881121734662),(89,117659959222421),(96,133603280740503),(98,136354878382177),(99,3732409073848838952774638649884808),(101,64383048328715367900954771),(107,1072111387911702669827462397966),(108,129207381934219),(123,8966171580345093513366),(125,1139526167331815457),(128,1058470170803470504),(129,16241279009),(130,8929093428119875035250),(132,869298093518168209),(135,36558171682005433899783182154179158156),(136,136349844848760),(140,55616786528941771532173456),(141,16980000925),(146,123615100178952994481725446),(147,19948530528354027813552134),(156,1040455770481967273),(158,133605831139475),(159,11437274089914821189654),(172,1967611635298214628990811881299983),(178,105563586494497),(182,10201727009),(183,2398324453952106733582),(188,12148170890),(189,85772108308513),(190,105563586428961),(191,10470162465),(193,12885540897),(194,83569393803297),(195,16308953166),(200,12618009843414642122777),(202,19647258394225192691089440),(207,11208376458),(208,11476811914),(209,12013682826),(210,15234908298),(211,136904970092719),(212,2535563673064485448080016904937486),(213,8194885798074113179567715988537373),(214,11342594186),(215,11611029642),(216,12147900554),(223,138554169770122),(229,136352327729185),(230,100617193595030),(231,1581239),(234,1134975280180633631),(236,15503171614),(237,475398294783626893508454113302),(238,126456052383911),(239,1135012667535400991),(240,58032276701169277657808928),(243,98417767571594),(244,1135035761842987039),(249,1121523315976298665),(256,9866182799),(259,1342130966025822218),(262,73148535446313658018480273),(265,1504313882482171918),(268,129207784300683),(270,1053937981860438154),(275,19647258430245742634549270),(276,1292624905967648790),(279,34456821085967879258587142),(281,134156727279763),(283,15771983918),(284,136901547188390),(286,63173938086708093874684044),(288,12987052816778924843040),(297,792729753094307879),(313,12953444525),(320,8117432186925086769185),(321,1139547611231699154),(326,1378164161628233746),(335,1089971177462849682),(338,282280554353289553171869614098),(339,1116998272918429726),(341,29319845686869884500394006),(342,824257149844807831),(348,15704711315),(350,100617059229843),(351,121508719665298),(352,2332724718724998253256490438705158),(353,96216998486046),(360,103366375366810),(361,136354878382158),(362,2028481148540997140141485374849055),(363,136352328294573),(364,105563586043937),(365,103366957998188231465033759),(368,133602944958614),(372,123617129618052973334986786),(377,40212879281571180919325734689263722610),(381,16617317549041412627748213487919570978),(384,12147990675),(385,130568453148416927244681254),(387,129204428857486),(388,1445708812606103584),(389,117659959230487),(390,126456119107681),(398,1116998273120780461),(399,1116994424628682904),(400,116010826260627),(402,255041945254986797511415685134),(411,96768768483467),(413,15234982034),(414,11806479192864816627741),(415,307039355139001662269479469084),(419,66526426882126),(437,114912522731674),(438,138554236878986),(439,62871263855890825760325768),(446,1026931779137937562),(447,76473708738656327737770163),(450,127008962789590),(451,13873068562588792979486),(452,118761685704851),(456,15053002578592818323462),(459,36574286124867380446691360),(460,1585315452647899166),(461,12027736546106405347334),(462,12027736550504451858438),(467,74961887183155610859798560),(470,972895731106586825),(471,9150553451042148909206),(472,19647073935791654179119126),(475,64986551913254707258335368),(476,1094503917571219657),(477,85772107784222),(480,61056435924611024069853206),(481,1486246156249423882),(486,1117019716348690570),(488,1504313882482171974),(490,1855536377958367264),(495,138554170064950),(496,138555176222784),(497,1035883994690215951),(498,945838393240854617),(507,15052993570294656000066),(508,8276094665860160089353458796740640),(509,968389930576674995),(516,2028478670243140771177216585777168),(517,16913350734),(519,29319366044502370287796238),(520,14508844018487257410486286),(521,85768417189916),(522,1522279351851835410),(527,71946493708433412669367604883407241247),(536,10551929453568162258958),(537,12617703571),(541,95662813470735),(545,19647110815760756311769102),(547,26599578080260235488075790),(548,1026942225639629000),(554,864791192133902366),(556,564565645203929936007949082760),(558,1661864000654606384),(562,26297162157928485549760526),(571,123314123386405014953541657),(573,100953866267494516076961806),(575,1121521666105204940),(581,23878683266345928245895190),(582,136354006221005),(583,136354006220952),(584,100059182276633),(587,1094475326644625574),(588,121509659508906),(593,195611453197918226425913270297),(596,1116976274834137118),(601,307039356319737415769300418588),(608,133606434857099),(609,1094493471136735379),(616,307042076882487431396084695084),(617,1040432681274703918),(618,194621209395299),(619,16242262243),(621,15705358563),(622,16242229475),(623,614087778328423547984385794080),(624,136355885326525),(627,36573806509514314957979673),(629,36574286156377732283752480),(633,1094503917571195046),(634,103366240977043),(635,581900733988161334595084804235),(636,12618036865563303231567),(641,103915661418651),(652,133606434857107),(653,106114483200139),(655,1139543758846927018),(656,136355079848104),(658,36572404390318332344270870),(659,1089988771125084306),(662,16309256339),(663,20605488376129393170920806707225968668),(664,36573806432953122299363342),(665,3579064710502268796942),(666,1121529913046376658),(668,15906463915),(675,9150404801458388541468),(676,9298023790046486437952),(677,26297162157928486757777430),(678,26296202859679909463449626),(680,12987485162342346924063),(681,1035883992542601231),(682,12618608874393092939858),(683,138554371571884),(684,16309108883),(685,851280396406726710),(691,138554707198091),(693,255044967790932804961032200217),(695,1094503916833013975),(701,1026919683100868776),(703,11437508310082001494038),(711,139102315061402),(714,6774587281134563385326454354542662),(716,1116958680366063631),(719,684613670324084766),(720,13577920657408903618608),(721,31133418919791602369683488),(722,1040455772025569327),(723,37887237359087562859652910133361606792),(724,1135043461982863540),(725,66498041368780108440174737),(726,16241614962),(727,1135043461982617780),(729,124523823969265791388745760),(730,74961333740315296645193758),(734,7969961829221534875678),(735,6567396710348444925983),(738,6936696433977102327948),(743,224308694499434),(745,127558852329543),(748,1026921331764297885),(750,129205234016395),(751,9187568482496658776125),(752,411078048925822023393198867443441444667426),(753,136353804386393),(759,963853889651286094),(768,36573843362457421347078166),(769,14499438098204019736582),(771,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,14206428078128464511811598),(777,1116998272919207993),(778,3514655),(779,3547439),(783,138554237534383),(784,3514641),(787,3449113),(788,3514649),(790,133051376967708),(792,3383583),(795,1116998272918749241),(796,3547423),(798,14647165183078376472610),(799,869295894964707473),(800,1134975278972657679),(801,217711624732778),(802,188030850195478),(805,108202661326189092844003375),(806,3186987),(809,3350827),(810,10551974489564368805902),(812,3481903),(814,3837283081693209870350),(815,963869287847886934),(817,3579060206902842753046),(818,2892087),(819,19647110851799450009255968),(822,3547447),(824,9799024707),(830,3547457),(831,138548868169852),(832,133602072543379),(833,3187015),(834,9664208929),(835,3252579),(836,14942313105852063088706),(837,15052993570294320398402),(838,1179729),(840,16913350752),(841,1121523314097250473),(842,9298226471827102130332),(843,3187019),(845,2908499),(850,297137347494716231541116469282),(851,11437373169657520209951),(855,9799024670),(857,3383639),(858,15704678447),(860,3514711),(862,8412584596254762442891),(863,126453636218982),(865,3984965147614729855008),(868,129207381934285),(869,133050705985650),(871,85771705991196),(872,136349240868984),(875,106114818744474),(876,12322888965331752706122),(877,31435871654542306642878486),(881,133605428011155),(882,1099011915513651410),(885,12987052816778589241376),(886,128652659474538),(890,1089971176791556242),(895,1053945678844510380),(897,1117019716349272262),(899,100059182391311),(902,4612122915974116999197),(903,176478864670768),(904,3984857043629607616544),(905,1116992773347090489),(906,1116998270905163831),(907,133605831188693),(908,12953559070),(909,5608458770086332391440),(912,133605831123122),(917,128655746220065),(918,31435871731116696058331150),(928,36574286156395326617550880),(933,10551893420373096783894),(943,24181431311140196295327758),(949,86441406191725022686732313),(952,810742502202245148),(959,23879015370781403396653070),(960,96768768655499),(977,100065357152310),(979,105562915291200),(981,123617277192009961460531234),(983,9799024718),(984,1026919682631098536),(985,14315123807345938333762),(987,9799024736),(988,15369650290),(989,36573806468974221797482528),(991,53802880862786068028850190),(997,1135006073687965820),(1001,16926990841650492131713038),(1005,129205569691802),(1006,37887480728195765903539943364824760456),(1007,3837359664879322398752),(1009,133605830647955),(1014,869295894763405457),(1052,1089970077414260850),(1053,13577290080341602082863),(1055,569517102317698549896393785358),(1068,103366375194762),(1087,13429788191944845393964),(1088,56825306493165181198278796),(1089,1504255607157899334),(1090,125359158403281),(1091,1360112928807968785),(1092,3383655),(1093,133605830877331),(1094,2629919),(1095,8965946382771337650327),(1096,24181431293125797785845777),(1097,136354877743200),(1099,262473513392650549699564290058),(1100,2941215),(1101,1292568830941724704),(1103,3449209),(1104,15771721821),(1106,3088753),(1107,1058446529491320979),(1108,1026940026482163865),(1109,3383599),(1113,1693419988130259032),(1114,1292586425275514912),(1115,101167351873674),(1117,1035933474257379361),(1118,36573843430029008950460454),(1119,9298276039463032791218),(1120,3481959),(1121,3088695),(1125,126458267099283),(1126,1094475876802961555),(1127,129204361674894),(1128,2515288693821595256373964144181282),(1129,11142297321521979711530),(1130,133603012305046),(1131,133603280740522),(1132,1441187618644942880),(1133,128657626120331),(1135,139101174317210),(1136,129758144340138),(1137,16308920458),(1138,11437526296992653131814),(1139,12953469085),(1140,1657391190573965353),(1141,32644576212319888159924256),(1142,14508844018487257410519054),(1143,1044962122311065646),(1145,10588913027453030752273),(1146,19647258394216945615552526),(1147,103914385932352),(1148,864771402065780769),(1149,3514721),(1151,3481935),(1153,3514703),(1154,24181431311148993462222862),(1155,3449143),(1156,1292586425543950368),(1157,138548264124540),(1158,3984965147614998290464),(1159,133605160050886),(1160,2398328957002448109582),(1161,3383607),(1163,11843201539279130247199),(1164,19647073926779507122053142),(1166,195611453197918226425913270294),(1167,3449175),(1168,2810143),(1169,26599578080272879938953242),(1170,100059920646177),(1171,2547999),(1173,1292563332980850710),(1174,26599578134329822517215302),(1175,1135019269840666778),(1176,1360192643736616998),(1177,1040432131183337622),(1178,139103523545288),(1179,1117010367546597430),(1181,10588822942266880737311),(1182,12617859211),(1184,16309330098),(1185,139101174382746),(1186,12617924747),(1187,29319845722916825407553568),(1188,2914878330609317625873),(1189,118761685434515),(1190,29319845682384428492775456),(1191,129758144315567),(1192,1884256),(1193,1094504467595583658),(1194,19647258394225192422604814),(1195,3383631),(1196,3579064710502537232398),(1197,100616723685523),(1198,1094503917571162290),(1199,31435871776156540622946342),(1200,2744607),(1201,14764630043),(1202,2941271),(1204,1040432130981970062),(1205,1612355193964904486),(1206,19647110820264355939139598),(1207,7563885732483294199948),(1208,123314123386407213708361757),(1209,255041945181199821217651351566),(1210,14508844000472858901004302),(1211,126449676247070),(1212,101167351931027),(1213,3481969),(1214,233653200879664),(1215,138552827338838),(1216,129206173802669),(1217,564558995374124356240726499467),(1218,10335445067),(1219,6494024117452704669832),(1222,16624574905800796888285198),(1224,57124143269711187126960142),(1226,13872496542212319518776),(1227,13872496542762679066649),(1228,9150639008432972570679),(1229,19647258394225192691040270),(1230,12886147105),(1232,1116976274834137143),(1234,111612376858763),(1235,13208332681418425950255),(1238,129207784136843),(1239,138554169753616),(1240,129207784038539),(1241,113648177664763678119362614),(1242,1139536064144818376),(1243,14430060691),(1244,4612122915974116933661),(1245,1445686270402904086),(1247,14765670547),(1248,138554706690072),(1250,133605092835482),(1251,3449191),(1252,8412710711340798935190),(1253,864790646137094288),(1254,240186664156269352916145717279),(1255,128657626120396),(1256,1693488158186733624),(1257,14765211723),(1258,1094501165570572438),(1259,1035946124077547667),(1260,14765711507),(1261,58337054090517623562469515),(1262,1135036313882042570),(1263,133602945056918),(1264,133602945089690),(1265,106114483306650),(1268,14564376775),(1269,1139528365683449910),(1270,103365704106123),(1271,133605160050838),(1272,139103993176218),(1273,53198971783200660266270860),(1274,133605831123098),(1275,12986944727638752886809),(1276,118211594494102),(1277,36572404367797585294180384),(1279,26599578134303431016529942),(1280,1657384043480096815),(1281,14094540954),(1282,10551929459065653248025),(1284,16926990841650492131688462),(1285,11806479192865420607517),(1286,3579082729849184927758),(1288,1117019164311478336),(1290,29319698112917294823981070),(1291,8322482272),(1292,134156727894199),(1293,105556404985886),(1294,120960373588107),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,11409768509),(1298,1269838),(1300,1657384043480358991),(1301,133603012305062),(1302,1094503914349478027),(1303,12987052816778052313120),(1305,3579064710502537543712),(1306,125359158263965),(1308,73450766964290252902662348),(1309,73752592536779443454320793),(1310,129204563075226),(1311,36573991003987097997140038),(1312,129208119345182),(1313,1035946675981140168),(1314,16912375838),(1315,55497419007051623021921723318199173186),(1316,37783396438947093528903760),(1317,3984965147614125834310),(1318,1094503917571096746),(1319,65288783422209257534333078),(1320,15680196381248863199246),(1321,65288746528717261354746001),(1322,10551929453568162258970),(1323,1612355193965133894),(1325,65288783476248604570755222),(1326,1040455771018895529),(1327,569510453225519528251844984854),(1328,1121523315976364201),(1329,1044962122311319752),(1331,8560329705972183711912),(1333,1121529911972389045),(1334,29319845722928921377816598),(1335,255044967790932805512935850016),(1336,9298276039463033012434),(1337,500916249595990120877827675837286534676546),(1338,23878683266345928916992031),(1339,7121262966551994310710),(1340,12148097178),(1341,1508759207657734176),(1342,29319845686895725909377038),(1343,3579082724901046706193),(1344,14094516363),(1347,14764630091),(1350,827042477460455760500823244872),(1351,10537361504),(1352,62870046285209169762017416),(1353,2744641),(1354,819754099772031030),(1355,623996742166823858302160109778),(1357,1094503914685259949),(1358,139104530219189),(1359,1139544311555875029),(1361,1121521666105114777),(1362,12953403549),(1365,133605831155925),(1366,118761685434439),(1368,129205234163866),(1369,29319845722916825407619104),(1371,1089974476131958954),(1372,15772385419),(1373,1094503917571219669),(1375,139103992889483),(1376,16980467851),(1377,100616455241875),(1378,134706416558269),(1379,55616823422429918951276689),(1380,75263602025646816876478609),(1381,16309305491),(1385,133603280740506),(1386,127008761364519),(1387,133603280724138),(1389,133603280502931),(1391,7121294492848293650486),(1392,100062068351030),(1393,1094498966479913014),(1394,108202698242195238399959087),(1395,1040428282691272873),(1396,12617859219),(1397,869296444452053046),(1398,8006855301971831169081),(1400,1139536064144801946),(1401,571996609764109550677863374870),(1402,8523422700980447428758),(1404,9298023808193931911324),(1405,12013723786),(1406,126458267320470),(1407,12322888965331752706062),(1408,133605831139506),(1409,133605831139509),(1410,71946493676246668789299004826024402958),(1411,1089971177127100555),(1412,1040432681274695830),(1413,96217066487946),(1414,8929093426470473384082),(1415,138554371711148),(1416,29319845682378930330525721),(1417,11031603344631304355874),(1418,1135036313881624730),(1419,1040450275608436886),(1420,12886179873),(1422,1035927976296177703),(1424,16926990787607296603275286),(1425,129207784546474),(1427,9664061455),(1428,12322888959833724805134),(1429,113643491624268673533354039),(1430,1657381842778980369),(1431,12617969311018801094687),(1432,12886081569),(1433,133603280724122),(1435,62871226962395530910769183),(1436,26296202859679909463449614),(1437,134156727894231),(1438,1504255607157899278),(1439,105558351159343),(1440,105557411618831),(1442,8929021365024385925136),(1443,103915124400158),(1444,68915892971992665942253714),(1445,8412566574709897232541),(1446,98967590600734),(1447,10403053711),(1448,13208904651217364893726),(1450,6936786516416486768670),(1451,14094123101),(1452,96768768688283),(1453,833266548257185965),(1454,864790096045736000),(1457,1089933785140813839),(1458,1094503917571063974),(1459,1035945574924869696),(1460,1094503917638443174),(1461,1089974476333301930),(1462,101716571013289),(1464,139103993348269),(1465,96218878525582),(1466,9150287705671201398812),(1467,1094501167717859475),(1468,128656954572938),(1471,1116992768381034553),(1472,13557530771),(1473,7969961829223346929810),(1474,11745452178),(1476,1135040711928258743),(1477,100059182276625),(1479,129207381500043),(1480,74960116241692341310070841),(1481,16913326110),(1482,1585320401323024416),(1483,1657391190574424112),(1484,13577348633185682464815),(1485,65289410557456870878118033),(1486,16979935389),(1487,1364638521352568854),(1488,14765670557),(1489,1116998823144915064),(1490,869295894964707481),(1491,138548935098401),(1492,9298276039463032750258),(1493,1121498023584800798),(1495,1396214294466838550),(1496,1135012667535532079),(1497,11437828095892047314966),(1498,31133086873891927057096778),(1499,1135033558256771143),(1500,1089977225380692082),(1501,1117019716348870822),(1502,6510223390),(1503,1135043460975263849),(1504,96723215973969593341706272),(1505,914327493124898955),(1509,1117021365884239977),(1510,8412526041763293757582),(1511,1116991675178483832),(1512,1053967120931905690),(1513,129205234172079),(1514,16912375904),(1515,100065961246871),(1516,824258249557745814),(1517,9298226495469085237418),(1519,9298276039463032791223),(1522,1026940026146660506),(1525,124806650757288),(1526,1026921332368310440),(1527,1026919682631073959),(1528,1693419988130259000),(1529,16308846739),(1530,14765605021),(1532,15772303499),(1533,8412539549813128274074),(1534,1026919682966642856),(1535,23879015370789649801011222),(1537,85222285762590),(1538,8523220017004298854539),(1540,120956614992011),(1542,1135006073687965811),(1544,8633859946850014077069),(1550,1040432681274720431),(1551,1585388571379499040),(1552,1040437628540108969),(1553,4464580488031405129753),(1554,1022418831984132266),(1556,12282388618),(1558,133605092581515),(1559,9150625516330956480680),(1560,1053941280395296874),(1561,103365838479507),(1562,16913350686),(1564,869291496448434329),(1566,1035927975088218151),(1567,79171347398689),(1568,98967590600800),(1569,1292580927314640918),(1570,69518842685763405895426071),(1571,1035926881885814886),(1572,11806704430571753766944),(1573,9150620988537844391975),(1574,1094500068206264470),(1575,133605092892873),(1576,29319845682374531277381654),(1577,12322780866295170981919),(1578,11437373169657520111647),(1579,3367548648892260790728930442054176270729756678),(1580,10588822941716789379103),(1581,972895731106341002),(1583,2398324453402820730905),(1584,1135024762164027481),(1586,6442835983),(1587,864774695634083871),(1588,1441187618913378336),(1589,6567333650057050447886),(1590,968367938397724810),(1591,23878056036510077672480790),(1593,138555109081203),(1596,106114483306653),(1598,1035933475532513344),(1600,122408351372412926619615298),(1601,133605428486346),(1602,9150548929847785488473),(1604,869295894763380881),(1605,3837283091039662759968),(1607,129758144512175),(1609,9298253517065238765722),(1610,139103992930461),(1611,255042247670909137507758366745),(1612,91284894117780385517895718),(1613,4746653345616207888986748932784160),(1614,29319698108436786014584863),(1615,118209849516179),(1616,16912375886),(1618,11806974649298175066144),(1619,138555110080632),(1620,29319698108421941600968726),(1621,58031317285805668635426830),(1622,96768432914478),(1624,255039526407083772286255489046),(1625,10551893412126692392977),(1627,105559626489920),(1628,11946811531),(1629,100953275899579284265820174),(1632,133048557756431),(1633,12322785372643577421855),(1635,12987597761680021094432),(1636,106394400913231674891042845),(1637,1116998272918601785),(1641,106114281873562),(1642,100953829121806994521063503),(1643,1089987120515678387),(1644,1585320401322639377),(1645,1585320401054588960),(1646,139103993176239),(1647,8296213649545309759541139105619982),(1648,129207381893277),(1649,123314123386405015691821122),(1651,9150449837458353037343),(1652,10552627581334896435214),(1653,1360122824748253222),(1655,66796730557873171841933337),(1656,16980197533),(1657,51684530623402246461054990),(1660,129204361699470),(1661,1932097572630560800),(1662,2398324455051618361358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569751 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a191c50f0e59 0x25ca1ebc39501d2 0x45a1ecc06904d6 0xa15dc11d0576) (w 0xe3466145e7850e 0x25dc5a845e98a12 0x117622e85628beb 0xbfc3b181cf0ec9)) (q (w 0xa2ffc73b05ea 0x22a302c01b052a 0x188447d8cd90276 0x120422f408b880e) (w 0x2aac62d413b8832 0x1e32203c4190e42 0x18d2304c7ef0a9a 0x32cc1ff806714a2))) (q (q (w 0x187607787a68c33 0x255c3608cb70995 0x97459b4621967a 0x10409587a68c47) (w 0x18ae4718a3c8c4b 0x1294317c045010a 0x188c124463b8c4a 0x5459481c907e6)) (q (w 0x1fc011861711fe 0x2cc44ce86bb0d6e 0x18c074846508a6 0x28b43f340398072) (w 0x1e144008b670072 0x1141be84f10896 0x18ec20684270f4e 0x119201cc8090c4a)))) (q (q (q (w 0x2d9c4f087e71632 0x10c02284a5081a 0x13c4225878500c6 0xb6431040438072) (w 0x200425383bf100a 0x1e9c213849f094a 0xe601c80630086 0xe601c80410105)) (q (w 0x13644d88acb0f4d 0xe601c880b0087 0x1043d380b915f9 0x10c01c88030842) (w 0x10c31789c48087 0xca01cc0391006 0x27741f485570a6e 0x10e65b88048067))) (q (q (w 0x2b5a041c3411665 0x170438142d98682 0xee41c543e98a0a 0x238c00d43b99576) (w 0x141619b83070006 0x99e13380651609 0x1f7a29bc5c30471 0x121c4a5455784d2)) (q (w 0x129c296862c8b83 0x1dd2310c5f70ef6 0x31a42e58015147a 0x17dc3bd832b0666) (w 0x18b2311c5fb0eca 0x1b3433e862311c6 0x1dec3b686210996 0x18862fd8b190bee))))) (q (q (q (q (w 0x4cc31084130ed9 0x18862e587748827 0x1b3a311ccdb0ed1 0x293403c44138826) (w 0x1dec2e487770436 0x18963bd85cb0eea 0x32b2317c3c90ee9 0x188231dc25d04d2)) (q (w 0x104c2fb877b0792 0x104e2fb84130c4a 0x272a323c3370e39 0x104c2fe4649836a) (w 0xd2c49e466f86b2 0x15040228cf88ceb 0x7044fd4699842a 0x1d8c31d869d84b6))) (q (q (w 0x6c2508299008a 0xcc414384130ef2 0x17b43b88699042a 0x4d4196834f0bd6) (w 0xd6410a8b190cea 0x124196463b8cde 0x19d64a98a4d0bd6 0x234c6758ad50ee5)) (q (w 0x236c45584210b02 0x11742f686730a56 0x1d8c2a3832d06ba 0xc00d8299026a) (w 0xff42098abf0eea 0x18ec00a82690eda 0x1dc3ad445d8cde 0x80c1348b191336)))) (q (q (q (w 0xd6431d801508ba 0x20ec29784cc88bb 0x19e433d897b11f6 0x253464583630a2a) (w 0x17f42e88b1904d2 0xd643bc87670ede 0x14be3b684130a8e 0xccc3bd80470c59)) (q (w 0x18b61ac8b18808f 0x118c1c68cc30eb5 0x11bc5ba801f01e2 0x18ee209877908ce) (w 0x20ec17c822b067d 0x1b1c33e897b06c6 0x155c66d85170d9a 0x18b42d989570c76))) (q (q (w 0x14bc02385d10eda 0x104c3bc875d0ede 0x1892023c26908ba 0x1db228bc5cb0c5e) (w 0x1a72023c04707fa 0xcb458c82870082 0x104c3bc8215128a 0x1d843b1833306b2)) (q (w 0x191a297c45d008e 0x1d84297825d04e2 0x30141684271808e 0x1de43b6830d042a) (w 0x1d8422e83330826 0x1dea023c271008e 0x11c3b285f90a2e 0x179453840478ed2)))))) (q (q (q (q (q (w 0x109c4fa8583093e 0xb4620982718fc6 0x117628381fd1775 0xb4602382d10d9d) (w 0x7fe1de81ff0a41 0x1cea1dec29d0005 0x2ddc0778b1909ce 0x1dcc20987790ed2)) (q (w 0x141e20980c50ec6 0x145e02385590d9d 0x145c29d8bf30d9d 0x145e31082d1008e) (w 0x17fc2a388cd0d9d 0x11c209877905c6 0x7c28386ce8a43 0x11c209877908de))) (q (q (w 0x188a283c76d0bf2 0x16ec38488fb1632 0x1de4278850f0a0e 0x1dec2fc876d0826) (w 0xef436745078a2e 0x11c283877309b2 0x17e43b2852105a2 0x1b3a168c5170ef6)) (q (w 0x108c36743bd81de 0x17243bd4507808e 0xf92290c5f90a2f 0x2dd400f83bd0a0e) (w 0x104c3bc804708de 0xc2446c43bd8eda 0xea420184b28613 0x26542dd84cd0992)))) (q (q (q (w 0x19dc33d889f11f6 0x188a1d4c26906c6 0x329433d876d11f6 0x1d941de82d10036) (w 0x11c4bc86ce87cb 0x11e17185ff0a8e 0x1d94209877907ca 0x104c023877887cb)) (q (w 0x17441d440478eca 0x104c3bc87670ede 0x1db41de82d10eee 0xf943b080470a2e) (w 0x2c643b282d10eee 0x11e16887770a42 0x290a168cbdb0a7d 0x93c23d43a9875a))) (q (q (w 0x308c429424f80c6 0x29fa1d6c7ef0e9a 0x127c25284a7077e 0x2fc3cb883310a2) (w 0x6a1dec7350186 0xbca082c1050fb6 0x4160c781050fda 0x2d5c4288b111065)) (q (w 0x4143aa81cf0ff2 0xa4c06180b5077a 0x1e5c3f080bf0176 0x23b4045865a820b) (w 0x196032826b110e 0x1bd400d821b0d95 0x572045c1cf020a 0x16b4045410596c6))))) (q (q (q (q (w 0x2144664887a8117 0x18c436085f90206 0xef604588e685e7 0xbce1de82f30eed) (w 0xbcc3f081030209 0x280c21180d2820b 0x47408a88a90902 0x33a40af884301aa)) (q (w 0x331a179c10310c2 0x18c17986310d82 0x1cd4010898700c2 0xd9c10184b100ca) (w 0x2ee41a0836906ca 0xcc442887770686 0x21ec08186d70656 0x1f8408281211286))) (q (q (w 0x1863cb808b039e 0x10d42028403014d 0x265c26484cd01fe 0x1f4c42882f508fa) (w 0x1b042fd887905ea 0x18cc318889f0c4e 0x217c41080db02be 0x1e5c3aa81cf0ff2)) (q (w 0x5c4428406580c2 0x18403287970eaa 0x1d2a030c7e11982 0x12c4054406581b6) (w 0x1f041fe82d5094e 0x9a4428885f1042 0x20cc3f08061101e 0x129c4e98b3c8117)))) (q (q (q (w 0x1dc20f82d50d52 0x22c3bb81311066 0x214442f88210f82 0x18440782690206) (w 0x62408740618fc2 0xe5423784508117 0xefc2538a7c814f 0x1272054c4a5093e)) (q (w 0x18c41df86c1183e 0x2a4090815d0ebe 0x186030879681ff 0x16cc2b185df10f1) (w 0xf4c46841058dde 0x62617a82cc821f 0x57a179c31105b9 0x18c12a82870452))) (q (q (w 0x6c2828217147a 0xd8408284ca8453 0x20e2082c6730d82 0xda6030827504f2) (w 0xf0a1dec1d71585 0x1a5c1ce8a8d0002 0x29cc3d98a470d06 0x132c5178475095e)) (q (w 0x255c4bd88fb099a 0xff433986790cf6 0x1b2c0eb80788003 0xff405480c319ae) (w 0x95451e82b31066 0xc1c10b8b5900c6 0x18400d810317a6 0x19ec2eb8cfa8567))))))) (q (q (q (q (q (q (w 0xd2c1b0871110f6 0x1840438369168a 0xccc159825d0206 0x6d41a0828486d3) (w 0x84c4a7439d846a 0x1c44082854512ae 0x9dc67c880f00c6 0x40c030839d1072)) (q (w 0x8d4199825d0036 0x20cc15983fd06d2 0x40c2d68ab08207 0x23d2030c01b00c2) (w 0x8d4612410380c6 0x1860308850820b 0x95460e81050651 0x2d6c5f6410583ae))) (q (q (w 0x75c12a880903ea 0x3352109c1cf042e 0x5f42008cb312c2 0x13dc40983510e4e) (w 0x22dc2e48ab100fe 0x84c58480d5055a 0xa6403088010f0a 0x75c4678809052e)) (q (w 0x1e9a0bec1cf042e 0x28f408280b9135a 0x73c10b817d1266 0x2cb4286824e82fb) (w 0x73c0be87ce8427 0x1e9a127c01b02fb 0x73c3e781d70f02 0xa1411a88d6855b)))) (q (q (q (w 0x1f3c127824d03ea 0x28ac10082ad039e 0x73c12787cf03ae 0x93c24b8284849b) (w 0x93412c8969045a 0x8b60e787cf03ae 0x9e45ae82910005 0x73c0be87cf04ea)) (q (w 0xa116c22d049e 0x8b43c087a70536 0x1f3c0eb817d049e 0x10e42c3417d839e) (w 0x2d94030422d888a 0x6160c2874c849b 0x239a127cb0100c1 0x11045c1429b856e))) (q (q (w 0x16a42d784210dc6 0x17e40e785fb0536 0x16ba156c1850e8a 0xab425b85fb0536) (w 0xa6e0c287450bf2 0x12ec4e4823301e9 0x27043a784211742 0x6143a285f9039e)) (q (w 0x6163a6817b0536 0x214a119c5990e6d 0xa6e3cc873702ea 0x1fbc39783d91051) (w 0xab634687d7109a 0x18cc10189071765 0xace0e4815f0c22 0x2c74426850f0759))))) (q (q (q (q (w 0x79412442b790a6 0x18cc48381c318aa 0x20520f2c6350cb2 0x23fc1b9837518a6) (w 0xe762c5806086d3 0xe721d6c40d173d 0xf0e20684cf0af2 0x14f429f83bf19e5)) (q (w 0xf6620083d887cb 0x2d6c5e74403906e 0x84a209c1cd1612 0x57c31a897b11fe) (w 0xa3c200841301aa 0x1cdc0b9825d00c6 0x8fc0be879900fe 0x3a44e288448427))) (q (q (w 0x1cdc4088949051f 0x95403f80451692 0xcc4340883504b6 0x29e43cc832d0666) (w 0x10064f087fb10ca 0xa3c209c92b1965 0xa1c41a8173051f 0x7043fd87990662)) (q (w 0xcdc39b8257008a 0x10044f081dd03da 0x1de40b3828e82e7 0x1cdc0b98811068a) (w 0x7b412b8337008a 0x1e6420081c103ba 0x27843fd832d106a 0xcc44718331050e)))) (q (q (q (w 0x5ce57486d082cf 0x8a2061c0c316f1 0x20442280e904f2 0x27640c08cf90f32) (w 0x1de45e7881110a6 0x2e7428f88df0be6 0x137400d8ca70a7e 0xa5c3fd829302ce)) (q (w 0x6a0b9c1730da2 0x59c26e81730432 0x2dcc5e741678662 0x5ce10b8a7919f2) (w 0x339c4228c590861 0x1fec66b879915ea 0x254c0e081d715f6 0x8ec1a6804504aa))) (q (q (w 0x2f3c5d18981046a 0x29e4196816710ca 0x18c10b8331050e 0x2040b9422982e6) (w 0x8a40b38ae704f2 0x84c583428f842e 0x74c0fc8b69051e 0xcc40b9822915ce)) (q (w 0x5ce10b883502ce 0x4460b980410221 0x2c5bc84270035 0x1a0403041738266) (w 0x8a65bb80608427 0x1d62147c89909fd 0x21aa14bc7530b96 0xe545db83378b96)))))) (q (q (q (q (q (w 0x65c4c644018816 0x32ca0cdc1990336 0x18221ac3ff1212 0x167c3cc443992a6) (w 0x108621080608883 0x182148c29100c1 0x16140304295852a 0x11ee2c38060888b)) (q (w 0x182240c58900c1 0x238c030449789b2 0x12de2b484d68967 0x182266c57d00c1) (w 0x15a414f44d78b02 0x13662cd8060853f 0x18220cc41900c1 0x15a4214441d883a))) (q (q (w 0x109e21380608853 0x182212c42500c1 0x167403042998532 0xa7614e806089ef) (w 0x1372282c9c500c1 0x27d403044dd8ad2 0x145e53880608a0f 0x182290c9df00c1)) (q (w 0x2a5c030452f94d6 0x15e654f80608a8f 0x1822bec71700c1 0x130c0304581921e) (w 0x14602880608987 0x1822acc55900c1 0x15a458645839606 0x161e2b48b068b0b)))) (q (q (q (w 0x2b122c4cae300c1 0x2b6c030458b8ad2 0x166e45f80608b33 0x1822cecbdf00c1) (w 0x2cec030459f9752 0x16b650c80608b53 0x1822d9ca2b00c1 0x235403045d7985a)) (q (w 0x179654d80608bbf 0x1822f9c9ef00c1 0x313403045ff989e 0x188e54e80608c43) (w 0x182312cb8900c1 0x2b2c03045198a32 0x18be52680608c5b 0x2ada296c52d00c1))) (q (q (w 0x1b94030463b8ad2 0x19be64980608c8f 0x1822b3c5690acd 0x320c03046819116) (w 0x1a5e51c80608d07 0x2daa34cc9e100c1 0xa0c030469d8ad2 0x8362b4820c8507)) (q (w 0x18234fc88f00c1 0x2b4c03046a196d2 0x61e0c380608d57 0x182170c2e100c1) (w 0x15a437a40c18182 0x3de07b80608d63 0x270200dc5690035 0x250403046b78ad2))))) (q (q (q (q (w 0x147e2b4851e8d97 0x149a29ac53500c1 0x26c03045278ad2 0x15be2b780608137) (w 0x18209ec13d00c1 0x19d403046e193aa 0x20e04180608ceb 0x18216cc2d900c1)) (q (w 0xe403043b98772 0x18ae31580608073 0x182203c40700c1 0x4ec03044c18982) (w 0x15a62b48cd68277 0x182138c27100c1 0x257403044f389e6 0x18611680608dc7))) (q (q (w 0x8b62cc8b850659 0x15820b0c92b02c1 0xbea04ec563013a 0x5ac3ca42fb880a) (w 0x5ac3c146e58eea 0x1bce2e487fc8dd3 0x337400d46f58bf2 0x17243fe87f31152)) (q (w 0x1bee00087ea8def 0x6c2e68ca50fde 0x1fec22587e90fe2 0x1d8c3c181690b92) (w 0x1bd43f386f70e26 0x6c66e87fc82d3 0x1fcc0b4847f0b92 0x1bde2fb86f282d3)))) (q (q (q (w 0x80c2a7c54f11c1 0xce45e085e11152 0x31a413488d9066a 0x185c3fe85f90fce) (w 0x1b342e4801b0cfa 0x1fcc3d087f10992 0x5a400a876308ce 0x1f7a19ac4f10dee)) (q (w 0x6aa2f0c515080a 0x9a42f086890df6 0x1fc42e685f90fce 0x112c23387e90f42) (w 0x12bc25587fd0ff6 0x543b183350962 0x1d8c37486f702d2 0x2b843ef41ab8fde))) (q (q (w 0x1f9c0c082690a1e 0x6ac3fa87ef0dea 0x5a400a86f70ff6 0x1faa0b4c76308ce) (w 0x13420d5c46719b6 0x15942b183390a2a 0xe3c4b8433586c2 0xbe4031860f0a66)) (q (w 0x54652821704ae 0x974134826f04da 0x1fec3f583fd066a 0x119c3f487a10fe2) (w 0x1f9c25585d1003e 0x2ca43fa426d8bf2 0x85c12b8ae700c6 0x95e12e8269002a)))))))) (q (q (q (q (q (q (q (w 0x25ec00d85f704d9 0x1b34363867d0b9a 0x1ba43b181690356 0x4d40d141ab8ec6) (w 0xca45588ae904db 0x85c23389470666 0x2f4c1a58a94866b 0x147c19a825d04ae)) (q (w 0xff416a8015042e 0x255c3f487a10fe2 0x60400d84c90d82 0x1f9c2338169003e) (w 0x1fac3b181ab0bf2 0x5a637987ef0f06 0x10a40b888a90e85 0x1dc05b83bf12b2))) (q (q (w 0x1e0c21b815117ea 0xd4425e80150fd6 0x1ff464a89f10b1e 0x1fcc2e4801b0262) (w 0x2de3f7816908ce 0x6ae3b584711169 0x1fba12bc4910e85 0x1f9a16ac78302d6)) (q (w 0xd2e49283358bf2 0x1c9216ac2d50ec5 0x172c0d4438f9716 0x1f343f587070353) (w 0x7c49287e704f6 0x1fcc08f84671152 0x9741a587fd02c6 0x24943f344918fde)))) (q (q (q (w 0x33428aca7709a3 0x27c02e84910bc3 0x26616a81630132 0x58c0a3837109a1) (w 0x50c5f2449185aa 0x249421b87e706e2 0x124408f83b50716 0xb541f381630fe6)) (q (w 0xd4c53b40938126 0x221404a84d10287 0xb540b187f3023e 0x26404980970bc2) (w 0x1e8a04ac2d502c6 0xdc40a481411812 0x23c06489250fce 0x23e0b182d5012a))) (q (q (w 0x45402080b90f45 0x1fcc049808f0b4e 0x23e04a82d502c6 0x58c05081431101) (w 0x52c24f409385aa 0x1f9c049808d06e2 0x1e8c05e80b9124a 0x58c08a808f05aa)) (q (w 0x2dc282408d812a 0x2c022804101f2 0x58c08f8115011a 0x1244050408d812a) (w 0x1454046808f02c6 0x23616a808d019a 0xd2c09887db07bd 0x24943f3808d15d6))))) (q (q (q (q (w 0x2b7c268408d85aa 0x23e046802105aa 0x8c3f98a3505a9 0x29dc1b84093811a) (w 0xb540b180cd021a 0x2445758370812b 0x254049815500b6 0x23404789250fce)) (q (w 0x95c1c782d502c6 0x23e1e28682811b 0x1972048c4970c3d 0x24e1328513038a) (w 0x25618983170019 0x2663db816b0d9d 0x463db81750021 0x2de267858d0b51))) (q (q (w 0xe343fa8a571166 0x2f63f985810d2e 0x26cc086c5f90c25 0x12e405e83b91152) (w 0x1b0444487f3096a 0x129c26486c5113e 0xe5a05ec7fb011a 0x1fec28b87ef021a)) (q (w 0x23423388a908fe 0x141c3f985a90b1a 0x127c2538a0309b6 0x287c265410d8842) (w 0x1fac3f7808d07fa 0xefc0868581071a 0x108424f8505094e 0x50e09a8588821b)))) (q (q (q (w 0x4320a5c421093e 0x11fc34b87a317f2 0x93c14e84211406 0x175c24c410d8fe6) (w 0x141408684e10f46 0x15f4127829d0b52 0x1e8a086c14b0286 0x1a0c24f80490a5a)) (q (w 0x156419d41438842 0x50c08684490a0a 0xae407a414b8fe6 0x4dc25f80bd02ab) (w 0x121423387ef087e 0x52c1c089c90906 0x2f63f984210286 0x1fdc1dc8a490fe9))) (q (q (w 0x1d8c25e87fd0b96 0x1fbc1fe84a7017a 0x50c1c084670fd6 0x52c24187fb0fe6) (w 0x2e45fc87a2817b 0x2e621080bd0be6 0x1cc036860d08ed 0xfac1f884c907ea)) (q (w 0x18d431888ff0d82 0x1d2c31587cc80db 0x1fa43d087f100da 0xe340a184a7011a) (w 0xefc2c087eb01aa 0x1e0c07787430146 0x14141e4810d034a 0x1fbc05e85f30172)))))) (q (q (q (q (q (w 0xe7c49a83de80db 0x2f42c0810d09b6 0x1b603681430fe6 0xcfa051c42d09f1) (w 0x155c11581eb0552 0xff441d88d918d2 0x1b1c4bd86cd0cfa 0x32543e6833519b6)) (q (w 0x6c2e487fd0fd6 0x2343d087f108ce 0x2e63f78169026e 0x54415a80b5053d) (w 0x13a41c240b58656 0x4362f78828817b 0xd7a0a1c71b0e5d 0x1a741b8414b85de))) (q (q (w 0x8941034169839e 0xf9403b8790838b 0x13a4647801504d2 0x6f40db8b5d09da) (w 0x212c41683fd0376 0x234c30b830283d7 0x1a9c3c842578a1e 0x143c2dd870b0cda)) (q (w 0x2d744328b91190a 0x6dc0de81bb0cbe 0xa1c62385f70fe6 0x21742e588690006) (w 0x16b40db81bb0b52 0x7ac27484ef0036 0x6c2d480bd037a 0x7ae27784e903d6)))) (q (q (q (w 0x2ed462342b98bf2 0x20b405e83bf07fa 0xfec29e865f190a 0x1b2c3dc885d081a) (w 0x13a42fd8c0d0b96 0x1f2c0f581cf09da 0x6f40dd81b70572 0x23e43db40bd9096)) (q (w 0x6ee3778564836f 0x53a0decc6110f9 0x4435741eb8316 0x116c229801e8023) (w 0xae620680d5071a 0x1e0404b81f11305 0x25401e818b04f6 0x25ba105c0bd0416))) (q (q (w 0x22a402cc0590316 0x3e4083812f017a 0x2872083c1cf01ea 0x9c1c58417146a) (w 0x73c07a80f900b2 0x2f435e4059817a 0x14140e7858485ab 0x14c0c5814d00be)) (q (w 0xb540a68057007a 0x3d40c580f900b2 0x276c04a4057839e 0x3d40c58057023e) (w 0x15e05e8107039e 0x239a02cc5d719a5 0x73c0668059053e 0x73c07a805701f2))))) (q (q (q (q (w 0x2f41c54057825e 0x41e05e88a880b3 0x151a16ac0bd1269 0x2f4007433b817a) (w 0x3605e800c801f 0x28d21a5c0bd08fd 0x2f45514385817a 0xe3e05e857a8717)) (q (w 0x2bc21cbc0bd1369 0x2f457a43b5817a 0xf9e05e8b4887cb 0x2fea1f5c0bd17d9) (w 0x2f44e443fb817a 0x10de05e8620885b 0xdf2224c0bd0f61 0x2f43ee437d817a))) (q (q (w 0x120e05e8bcc88ff 0x2d2a248c0bd0bb1 0x2f45fe4499817a 0x134605e8bee896b) (w 0x11621dcc0bd0771 0x2f404a4459817a 0x2f606f8188812b 0x1a120c4c5f90d21)) (q (w 0x3a432242c38586 0x5dc40c44e9902e 0x11ee270847a89db 0x1e1a270c50d13a1) (w 0x1ffc46c84ef89da 0xdcc441881489f3 0x14564ab881906ea 0xbbc28a867309f1)))) (q (q (q (w 0x17dc41144f98ffe 0x172c41284f90a7b 0xde41b989a689f3 0xb340ab87868a8f) (w 0x55e17782690492 0x2092277c4ef0ffd 0xda433c45578bee 0x9a4276836306d3)) (q (w 0x156641182ef0f0e 0x1ffc2ac85c90aad 0xff448245598fa2 0x2c54101881500ee) (w 0xda419e457b86ea 0x20642bd81310ece 0x125c2fb882504d2 0x207c3c387ff09de))) (q (q (w 0xda62ac87d109f2 0xb941758223112d 0x234c277836306c2 0x151c36f867d0c2e) (w 0x1ea440d8369103a 0x13e43ff8269000a 0x55c46c43698fa2 0x1b7c33e86170cda)) (q (w 0xde41b981c914ae 0x22942db457b85de 0x181c28682af0ac2 0x206c0e081c30d42) (w 0x7c404f41c38f52 0x1ca43508a6703da 0x15841f980890a1a 0x19a4031897b0ac6))))))) (q (q (q (q (q (q (w 0x9a416281570492 0x10e42a28163092e 0x55e3e8857b103a 0x1bbc16488e90549) (w 0x55c32b88ab120e 0x81c2a2864d0386 0x206c10182230872 0x9a400380050f52)) (q (w 0x207c2bd881d05de 0x7bc52740058fa2 0x3f43508a670e8e 0x16dc2dc850d08ce) (w 0x35414384450b1a 0x125c16282cd0592 0x1e483889f02c6 0x15942dd84c51031))) (q (q (w 0x1c0e086a10a1a 0x195c455889f0dde 0xb2c07e874682af 0x111415c8287023a) (w 0x16ec2c684670c8e 0x227c483891f0b6e 0x1ca207ec163092e 0x15941f98089013e)) (q (w 0x7fc0fc80fd0de2 0x1a845dd845d0a1a 0x91c0e08063049a 0x9a40028157048a) (w 0x15ec40e849705de 0x58c40f87d11046 0x14340ff80fc800b 0x70412686a108ba)))) (q (q (q (w 0x141ae8677000e 0x207424b82ef04d2 0x207c3e888230af6 0xd8c28a8672800b) (w 0xda441182ef000a 0x1f4427c87ff04d2 0x220c40c40058ab2 0x17ec41140079206)) (q (w 0xdcc1fe892d08de 0x1440c837706ea 0xcea044c815102e 0x125c5fc80fd880e) (w 0x172c2a3881f103a 0x206444186a3138e 0x17e441285c90842 0x2241ba83730bf6))) (q (q (w 0x163e88005102a 0x2594044c4e90f0d 0x6a0abc82314ae 0x32920d3c4dd034e) (w 0x1ffc277840f058e 0x1446785fb00c6 0x220c354867d0f0e 0x70e0e0837306ea)) (q (w 0x172c2d484d91049 0x69c0e1881f09b6 0x271c52b84ff1046 0xdcc40c88830d46) (w 0x2074002837906ea 0x60453d41a7902a 0x20643b3888307fa 0xdd41b984a7097a))))) (q (q (q (q (w 0x20942fb81568303 0xde41b9881f0b96 0xdd41b9800682af 0x247c0444007902a) (w 0x233c03183f10d46 0x69c40a800506ea 0x1c36e84ff0382 0x55c40e837306f2)) (q (w 0x3292003c1a7103a 0x206417788831526 0x17dc3ff84ed1046 0xdd41b985f90f0e) (w 0x1400d85c9104a 0x13445dd4089902a 0x17dc3118b710272 0x24624b8091042e))) (q (q (w 0x2a4c4414157800a 0x2c6440c82ef1892 0x2e1409a88df0ffe 0xdd41b984b30136) (w 0x17dc40a8823000a 0xc0b985cb104a 0x1c0448157103e 0x208c06a82f2800b)) (q (w 0x11c423786450e8e 0xff4351892d123e 0xddc1ba83731106 0x205440b80050fd2) (w 0x206400287e90532 0x19c41e48100800f 0x14bc24b868114c2 0x22600287e90842)))) (q (q (q (w 0x1fa446584c10ce1 0xa0c412409b800a 0x26c40f84db0b96 0x155a04dc0070842) (w 0x26c044881f0b96 0x15442614089800e 0x60446d86710f0e 0x1ffc40f85cb104a)) (q (w 0x255c36083fd039e 0xdcc1ba88191106 0x1c21080050fd2 0x175c1e4862e8137) (w 0x26c24b86810ce2 0x2244118a57103a 0xdcc44186a3138e 0x143f4837906ea))) (q (q (w 0x1e40a80071032 0x19c2044cc250b39 0x2ffc3e88219057a 0xdcc06a801b102a) (w 0x1ffc3c3817706ea 0x206400287e9039e 0x14f204dc00709ba 0xdcc6478545147e)) (q (w 0x209440a801b06f2 0x35a080c0070b92 0x314c35480d784d2 0x205408087d100ee) (w 0x1e1c0bb837506e6 0x143f481cf0ffe 0x1c40e84dd1032 0xdcc441409b8136)))))) (q (q (q (q (q (w 0x1341b0410186ea 0x18c12e867d0efe 0x40446782550d52 0xdd41b981d7042e) (w 0x73c3ff878702ee 0x26c00d88151032 0x1e00287e9000e 0x1dc35480d501ad)) (q (w 0x1c3e88c5317fe 0x20643c38177102a 0x73c3ff837506e6 0x1d02002c0050fd2) (w 0xff428785a30ada 0x21542fc8804800f 0x35e25f89ce8137 0x209a080c34909e9))) (q (q (w 0x5720abc749140a 0x15fc2db41819136 0x242a0d3c89f120e 0xcc2a041c38b92) (w 0x4d41e48ab90036 0xce00d81c30436 0x28f400a8b1110a9 0x3bc57d86b70f36)) (q (w 0xe241f284a70ffa 0x2c09989d90846 0x172400d88370066 0x33bc35b403388ce) (w 0x215210cc8550f36 0x3bc10c424582e2 0x5441b81c313b2 0xcc00d84dd0c3e)))) (q (q (q (w 0x117a0e1c5c90ffa 0x108c485421988ce 0x70e2e481c30432 0x1ac210cc1331215) (w 0x2c10d824d826a 0x242a0e1c01b0386 0xcc2e4801b00f2 0xce23381c30712)) (q (w 0x70e2e481330cfd 0xbfc198802b18e5 0x3c448586b70436 0x17240e788130036) (w 0xae1718c9f0386 0x2552141c21b0341 0x73c4098a231762 0xac16f82830382))) (q (q (w 0x6c2e482e3193e 0x2acc42a402b8386 0x2ae42ee84a70666 0xf92152c1cf1026) (w 0x3ce4eb842301e6 0x6c15282af9216 0x8fc0e180330b92 0x1a542a0402b8056)) (q (w 0xf24198801b065a 0x6c01582af0436 0x1dc11f81c3039e 0x204c0ea85c9106e) (w 0x17243cd85c9039e 0x12844c08b0e8057 0x242a019cab1129e 0x5445380330792))))) (q (q (q (q (w 0x172400d81c30056 0x15a421689d88057 0xcc453c86b10176 0x86400d83c50056) (w 0xce2e4801b0792 0xcc4db802b0499 0xcc4db85c91216 0x86c4db81a08067)) (q (w 0x21c20e1c0330036 0xe340e081c90a16 0x91403b861117fe 0x31b421641d581b6) (w 0x276421181d50eb2 0x80c01587fd1216 0xefc10b80150436 0x20dc019853b078a))) (q (q (w 0x1e6c2e4801b0386 0x1254216402b8b92 0x1abc585843a8067 0x75603181c38f5e) (w 0x7764678cf903b9 0x75210cc3e31879 0x6c1e2803313b2 0xcc4db81c28067)) (q (w 0x233c21d403380c6 0x18c357819f0f5e 0x27642f68432833f 0xcc015801b033e) (w 0x67e2a7801a8067 0xac00d8ac10065 0x2dcc53c84828067 0xa9a0e1c21719f2)))) (q (q (q (w 0x106c06541d58bee 0x3154017822e8197 0x19b452a8431059e 0x1e6a117c0050c72) (w 0x13842224245848a 0x70400184970d42 0x227c16582cd050e 0x2fc136424d920e)) (q (w 0x2c5a05fc003086e 0x3f2136c0590772 0x3f624b800b084a 0xee4136841908bd) (w 0x10dc0f3824e84db 0x125c1368b230bae 0x9b607785c083cf 0x295403181210385))) (q (q (w 0x84431d42a58862 0x12458a42af869a 0x12610d862f092e 0x10b215cc8c30b71) (w 0x72405e42bd81de 0xb1e077845e858b 0x182a004c0050011 0x1430642df800a)) (q (w 0xbfe002868a85e7 0x49219dc0050c05 0x146404125800a 0xda60028c5686bb) (w 0x25c2056c0050159 0x140934373800a 0x2be00280ae824f 0x11da1bac0051609))))))))) (q (q (q (q (q (q (q (q (w 0x1466f4377800a 0x4e002801286f3 0x338a1c4c0050811 0x141fb43e3800a) (w 0xfde002841e87e3 0xfe217dc00505f5 0x1413343f9800a 0x6002800084cf)) (q (w 0x15a002c1310d31 0xec1dd40578016 0xeee0ba84348077 0x6aa203c21b0ce9) (w 0x6e415741ab82e2 0x1026238856a855f 0x10660748c4314a9 0x127a145c28b059d))) (q (q (w 0x4840c0441b8842 0xa641718bb10f7e 0x61c03b81cf1026 0x1a644ad867e883f) (w 0x3540e086110406 0x1dc20f85df0b66 0x73c0ef441f830e 0x109620f801483bf)) (q (w 0x140a216c2990005 0xca451e8089046a 0xa6420f8015042e 0x61a044c79b085a) (w 0x57403183070876 0xd7c33986310f36 0x1a6419982350242 0x73c40982110bca)))) (q (q (q (w 0xa6406082dc842f 0x256c65c890a8183 0x109414c82dd0d3e 0x148407b8846860f) (w 0x48411380d501ba 0x85c19486990666 0xc3c3e587590412 0xb8c04483050622)) (q (w 0x73c4098299060e 0x1e6a044c79b084a 0x1862044c08903be 0x376423879b01d2) (w 0x6c07bc61f0029 0x1aa4170826709ba 0x224459480d50242 0x219c3cd80250c32))) (q (q (w 0x13c41ff80870f92 0x73c4098847072a 0xb2a012c0dd0ffa 0x37617785b90ae2) (w 0x77e3cd81771025 0x85e18d838b023d 0x1dc113c3fd01fd 0xe54238844684cf)) (q (w 0xc6e23788b4860f 0x336c15483ab0d49 0x19cc360836106c6 0x107e06a89908757) (w 0x912212c0ef0f6d 0x12ca122c5c90bf2 0x17e461a88e70bba 0xd140b8824502f6))))) (q (q (q (q (w 0xc7c644417b82f6 0x5ec0c24245839e 0x3f607e895082f7 0x91462082b111cd) (w 0x31041a9837102f6 0x5ec0b185fb048a 0x6260bd8188830b 0x9162e486a112a1)) (q (w 0x7f40f785f910aa 0x5ec0c281890c7e 0x53415a8944830b 0x1eda0c4c35300a6) (w 0x310454781890202 0x58c0c2827d04fe 0x4060b6803b02f6 0xdaa0bdc0570359))) (q (q (w 0x22c242810707b6 0x50408e82bf028e 0xc5c1db817b022a 0x40413f81090042) (w 0x5a42cd408b82c6 0x51e5f58449071e 0x16c28d85c5035d 0x17e41a28313028e)) (q (w 0x58c0808ba50bf6 0x4b40c441478116 0xe3c47341698362 0x9f4045816302d2) (w 0xc040074169828e 0x51c13e808b02d2 0x2d340b58c408117 0x8f405041478ee2)))) (q (q (q (w 0x1540838113130e 0x10402285048143 0x15602a827d012e 0x58c02a810b0be5) (w 0x264050802b0202 0x17e413e810106e2 0x3f40b9405582c6 0x17e45d380550b92)) (q (w 0x9f41b8831902d6 0x58c0458109028e 0x22c02340558202 0x2dc1c3405580aa) (w 0x244c460870109f6 0xca414382c90cd2 0x1e4c0e4850f0422 0xac61a87991482))) (q (q (w 0xb8c2fc8b55002a 0xdc418c81cf011a 0x51c0b1805504fa 0x15604581010212) (w 0x17245d340978e32 0x28604585f90133 0x34a05bc6e5109d 0x4ec08a84370266)) (q (w 0x842108bf9084a 0x40418b804702d6 0x11c0b5869102c6 0x22c2fc8343028e) (w 0x156050809700aa 0xb6403c81330341 0x181401581d90106 0x1542fc8ba70bf2)))))) (q (q (q (q (q (w 0x79c4a840978116 0xa544a286ff084a 0x11c04b816b0056 0x17e41a0837104f6) (w 0x22c02a81b90626 0x6c202ac10102c6 0x15c0da811901de 0x33418981b50232)) (q (w 0x1540bf81630202 0x3bc02b80108117 0x15e02a817f0202 0x5fc097812b0021) (w 0x7ac02f837c812f 0x46408a8027012e 0x58c1aa805706ca 0x9e02a817f0202))) (q (q (w 0x58c013809702a1 0x118a013c05502fe 0x121402b81170766 0x5fc0808163070a) (w 0x42013c02700aa 0xe7c02c405f801a 0x1ce40ba879a812f 0xf1c1be40a190aa)) (q (w 0x7dc1b8814101a7 0x118c1d980590052 0x58c02b811d019e 0x40401380c90022) (w 0x31e202bc05502fe 0x9c064805f096a 0x154045817f0202 0x17c1aa816306e2)))) (q (q (q (w 0x5fc04580270192 0x23a067c10100aa 0xac61a808f870a 0x5d4047873281fb) (w 0x174401585cb01fa 0x40402b8107090a 0x1a4202bc05502fe 0x7e40f68057048a)) (q (w 0x4042e8817f174a 0x4202bc0cf00aa 0x32418b805f0a36 0x22c0bf8101004e) (w 0x282008c05700aa 0x4602a80110bf2 0x9e0d281a30b3d 0x2c6202ac1e7017d))) (q (q (w 0x22ec42640578262 0x96c0fa84b480bf 0x77c42a408b84b2 0x2fe0778228811f) (w 0x8c2ff80451521 0x280c15e8385036e 0x4c4210841b0a0a 0x2cc458c899d02c6)) (q (w 0xd240a640cf8022 0x4b44f640cd819a 0x16c1a685c5036e 0x2cc458c899d02c6) (w 0x34c083405b8022 0x2c644ce812d090a 0x1ac406740d38022 0x4458c812d0016))))) (q (q (q (q (w 0x33c0788a52819f 0x2674598805b001a 0x33406981630022 0x58c4ce8b19025a) (w 0x33c404740cf8022 0x1cac0088b190b96 0x44067821b0096 0xedc0fa847e8097)) (q (w 0x3340a7800f0042 0x6dc09480ef0192 0x2c644ce81630096 0x12e02d80111662) (w 0x16400782930195 0x3bc0648b9b0042 0x6dc08384590252 0x16c025805300ba))) (q (q (w 0x58c4ce8b191662 0x6c401340118022 0x1ccc08484488097 0x5d41a28cd30a36) (w 0x1bb409a8795016e 0x16e39581730c0a 0x16c3a981710f29 0x2de2fc887680b7)) (q (w 0x16c21082671061 0x33600d87950197 0xea4399802306dd 0x119c03180671486) (w 0x20c41fe874101fe 0xf9c21085a90b1a 0x33400a80030c0a 0x21d43ca805b027a)))) (q (q (q (w 0x17ec5e584db0036 0x2a041f38bc280cf 0x5cc57d8015170a 0xc02a86050196) (w 0x6c21080670f2a 0x32e2fd887480cf 0x336033884108de 0x30c410e82771871)) (q (w 0xcb40a98231007a 0x239c1a28131052a 0x6c25887750316 0x113a01ec0b7094e) (w 0x18e43598a5512c6 0x33426486cd0d82 0x19c42080e900b6 0xf43ca81cf0fee))) (q (q (w 0x1ccc1058cd2816f 0x17e41dd84bf16f2 0x2dc501804f0736 0x1a3c206812100c6) (w 0x10541bd842b0676 0x1ef401780090d5a 0x6c22884310032 0x1b3431c8a550162)) (q (w 0x132436086b3089e 0x1fdc074803d00b6 0x19c4208795039e 0x7245d78002809f) (w 0x13c00a874b0736 0x1a3c356841506f6 0x64058833b0012 0x29542278451005e))))))) (q (q (q (q (q (q (w 0x18e433686b30862 0x1ef426486cd0d82 0x19c42080e900b6 0x6c3ca81cf0fee) (w 0x3d2004c0cd007a 0x11f40654019827a 0x336a01ec0090ea6 0xc14382cb0cca)) (q (w 0x1d4c43a82f500b6 0x13e0e787f70012 0x1d4c3fb884101be 0x73c418803d0012) (w 0x13c06a85f280cf 0x19c418803d0036 0x35402a40678bf6 0xff464d801b009e))) (q (q (w 0x16c43a848f05ea 0x243a981cf0fee 0x17ec0338831007a 0xf633682ca8013) (w 0x52027c2730029 0x2dcc00a40678412 0x2de34980148163 0x192c16782870785)) (q (w 0x1d2c00a40cb8392 0xf601e86ba819b 0x642067c2a50029 0xa9201ec287007a) (w 0x52069cca5111a 0xa9406640ef8386 0x247c06e844e819b 0x5206ec89f120e)))) (q (q (q (w 0x17e414b40918122 0x3f620e853481e3 0x4a07fcca50029 0x4e31486150ce6) (w 0x92a080c31514b5 0x1552085c199032e 0x90441a41138d66 0xc6c6594115972a)) (q (w 0x24ec218411787fe 0x135417986d48233 0xff41d585648257 0xfd425684ca825f) (w 0x5061bb83f88277 0x51e09d82f70c1e 0x19ec00088fb0dd5 0x1bbc097400187fa))) (q (q (w 0x138c2728a28825f 0x1dc1348374829b 0x68c0d2824e829f 0x39e073815e82a7) (w 0x33aa0b4c437003d 0x94c00a417b832e 0x960128738830b 0x2e5c2b2822b021d)) (q (w 0x143c17c82fd06b6 0xff40ac8532821f 0x3a40b4415988de 0x2b84375416981aa) (w 0x19f4360814b0313 0x11bc2aa86bb0d66 0x62e1488bd88297 0x6b61ce88db0345))))) (q (q (q (q (w 0x6de36185291465 0x214a0dcc3c5072d 0x129c2b741c3844e 0x76666d8b9508ce) (w 0x27e43ab81b9020d 0x56c06a80db0be6 0x214c0ec86cd0c72 0x11bc66d41b98842)) (q (w 0x185c085837483bf 0xbac137836283d7 0x1ce03980e683eb 0x1b3431c8cbb02bd) (w 0x1282073c6c112ae 0x108411341f793ba 0x118c20b809683f3 0x15400f409788be))) (q (q (w 0x25a0fec0d501d2 0x12341dc4209820e 0x16e02d884e8417 0x4aa004c009109d) (w 0x1d2c3f5412b833a 0xb3415180ae833b 0xbc0e48071059e 0x19b40ad815f005f)) (q (w 0xcec30d40af8c72 0x5342ca407b80f6 0x11a41fe8b95072a 0x108c163414d88da) (w 0x1aec33682c482b7 0x9ac0e48248843b 0x1da438e877300d2 0x8a6173860e80d3)))) (q (q (q (w 0x52115c1a50799 0x95400a41d183a2 0x8f612d80148463 0x5210ac2150029) (w 0x9dc00a41d783ae 0x9461288014848b 0x52042c23f0109 0x74c00a407f80fe)) (q (w 0x94e13c801483a7 0x299a12ac2750029 0x8fc0284259847e 0x96e4a7801480a3) (w 0x52135cb0b0029 0x2b9c00a426f8b0e 0x9d65b6801484e7 0x5213bc8cf0029))) (q (q (w 0x2d6400a42799866 0x9f6617801484f7 0x30420f9c1f30029 0x8fc4eb4291847e) (w 0xa8e24180148527 0x52152cab10029 0x83400a42b1947a 0xad624c8014841b)) (q (w 0x1b8215ecc8f0029 0x4e400a42c5847e 0xb1e31580148273 0xab217bc3bd0029) (w 0x41400a42ad847e 0x59e0b38014820b 0x52088c1110029 0x8b400a42fd970a)))))) (q (q (q (q (q (w 0xb0e1618014845b 0x52079c23f01e5 0x22c00a41dd83ba 0x8fe61080148117) (w 0x7a00ac0d30029 0x28c05640d38022 0x23ec66d84c701a6 0x1c0438489570d66)) (q (w 0x25aa051c50f0b76 0x1a6c20a40ad871a 0x16e426a80e5085e 0x1c043258451089a) (w 0x19ac48988c10d72 0x19f418143018cd2 0x2d32181c50f11b2 0x28ea080c1011592))) (q (q (w 0x13dc20e848900c2 0x70428686a080c3 0x1a840f882588627 0x13420f8c49703fe) (w 0xaec18e81ff83de 0x151404e4259823a 0xc560e085d28577 0x54421e80c90851)) (q (w 0x1112064c4bd0b1e 0xfba0a8c1a50346 0x7620d1c249062a 0x50218ac67b11f6) (w 0xc343db413b8276 0x9601288708283 0xde2186c5f91015 0x2d9c1b986390066)))) (q (q (q (w 0x292c48684790df2 0x201c3d286c31452 0x2c643b28c7d1002 0x1e1440888050fce) (w 0x15145ce83bf0bf2 0x137415e80f70a86 0xf243374319846e 0x91413d82c70562)) (q (w 0x8dc02782d917d6 0x32dc0dd424581ee 0x70412e84fb1112 0x143c11e8cad09aa) (w 0x201440580390d0e 0x17442fc86431022 0x7820ddc2370a46 0x4c412e8b190a92))) (q (q (w 0xe428780ef195a 0x91440888051016 0xe611b83190376 0xe40ddc1cf1421) (w 0x164c2c882fa8073 0x25ec5f885a10abe 0x143c33b8679113e 0x1eb4415882901fe)) (q (w 0xaf42a28b7f106a 0xcc59e41e189ba 0x1bbc1ca8957003e 0x9162878a291496) (w 0xfb45f8859107e1 0x18c44ab889f06f2 0x7c33986770066 0x1db431b801501fe))))) (q (q (q (q (w 0x1fbc3c688490f6a 0x561ac8b19048a 0x1be44228639019d 0x97411385630066) (w 0x214c13d849b07fa 0x543fd81670f32 0x15142a183bf03c2 0x3dc5ce8b19057a)) (q (w 0xe41ac823709ba 0x78600080fe802b 0x2134122c77305de 0x1fd44378857105e) (w 0x17445ce8b19002a 0x8dc29184dd01ee 0x77200ac03906b2 0x19cc318837900c6))) (q (q (w 0x1e243d6876901fe 0x3fe1ac8ccb0fd6 0xe542338581003d 0x143c51f86c3071a) (w 0xbbc0f0804683bb 0x29ba0f0c52300da 0xefc0f0801f08de 0xff42a284e504b6)) (q (w 0xa3c06741dd83ba 0x6e40e0801f072a 0x1e640888121047a 0x17440ee87fb02ce) (w 0x912067c237173a 0x33c3fa886f10ae 0x1a1c26a80ff12a2 0x2e7432185cf1632)))) (q (q (q (w 0xd6411b85230ba2 0xd642fe80150072 0x3144a840158072 0x17dc07b4015802a) (w 0xb1a01cc01509ba 0x4cc1b640c580f2 0x542fb8079018a 0x14e41bf40158072)) (q (w 0x33c408d84bd0b1e 0x2c6401cc13106a2 0x9bc2b48b7880f3 0x2fd2062ca790662) (w 0x6a067c3bf094e 0x44c36040ff802a 0x20d2088c6eb08de 0x4444378233064a))) (q (q (w 0x5cc0d041118d1a 0x248a089c015042a 0x1f4200846f02b2 0xf7c348840b186a) (w 0x4f42c180268237 0x236c2f8822c804f 0x10842d484b3026a 0x5400180ff09b6)) (q (w 0x1b64543841882b3 0x77c253886f072a 0x332c47f86c1022a 0x29542a686350c62) (w 0x143c1ca81b68373 0x1fd43f587f7126e 0x28a0dbc01f0ff6 0x1e645de82a708de)))))))) (q (q (q (q (q (q (w 0x28e3be87890f26 0x200465b8b671441 0xccc1e08525077e 0x4840b3832d08de) (w 0x6dc05181b901d2 0x28e00f8003050e 0x3a4292804d0c11 0x1e3442988050c6e)) (q (w 0xc14380a30fde 0x18c0c2404d803e 0x17e42fb804c8147 0x44c07f801502b2) (w 0x16bc2be88da809b 0x160c2d48421004e 0xe3c1d9821682b3 0x1641a681450b02))) (q (q (w 0x3d415f80d70696 0xcb421b841b1406 0x4d425940d78842 0x160c0ac80fd01ae) (w 0x5426d813d049e 0x35e026811301fe 0xb3a07fc11b003d 0x18e407484310146)) (q (w 0x172c40640a38cda 0x97457c836111ee 0xa1c33e80a30666 0x220c4c284528147) (w 0xcb405186a90d76 0xf4424e40a381d2 0x18d420684a711fe 0x48452a84190556)))) (q (q (q (w 0xff407485fb0146 0x102c61a80030802 0x7c07f83df0d22 0x54089804d01ae) (w 0x1e62fc8078809b 0x85400a8173037d 0x23a03cc04d00f2 0x172c5d340a38b96)) (q (w 0x35e02d85f9154a 0x35c58c8b9d0145 0x13400a805b00f2 0x17dc2fd80a280f3) (w 0x54026807900b6 0x16e00d842c809b 0x8e200ac015009a 0x20d2026c30f03a2))) (q (q (w 0x11bc3cc886f05b6 0x1e600f8555126e 0x18e41ef84311869 0x9441b40a38d76) (w 0x504368402590aa 0x3fe0a68cda81af 0x44e16185fb0f09 0x94422483050471)) (q (w 0x9e20a0c04d00ce 0xa8a0a2c00f069e 0x2c4656823d03da 0x1cc66540b194f2) (w 0x3a43368c55045e 0xad41a6828480e7 0x94c12a83ea829b 0x4cc09a86be82cf))))) (q (q (q (q (w 0x6de1588002830b 0x6e61a6834909a1 0x85411b80c305f9 0x13c00740c3836e) (w 0x5411f8a790d62 0x8020e8c0c3009f 0x540a2827304a6 0x30c3588a7901de)) (q (w 0x9ca077c1d10bfa 0x29e41c7414584a6 0x30c06241d18a3e 0xb5a077c0ef03bb) (w 0x77e061832d13c6 0x13340a8804517a1 0x2440ef838f0272 0x2c40db82950426))) (q (q (w 0x30e00a80c301de 0xcc2077c91706bd 0x40c5ae413983a2 0xd24074825d047a) (w 0xd3415a81b9168e 0x2822081c3330ab6 0x11ec296415181aa 0xc9c00141b7884e)) (q (w 0xdb41a8863a8373 0x4a6094812d0362 0x4d4099822b0029 0x297426940c38186) (w 0x4b60eb827d08ba 0x11412d85eb0bf9 0x8d45f581cd15f6 0x8c40b38649065a)))) (q (q (q (w 0x9dc11b8105039e 0x30c0eb812d096e 0x4140b38b4f002a 0x12dc11b82770462) (w 0x54061812d03ae 0x41424b805a820b 0x30e00a80c3025a 0x1e6a082c2370035)) (q (w 0xb8c2e487fd1672 0x12fc280843f0b8e 0x5141c78103041a 0x7c5bc808101ee) (w 0x127c50183e50b16 0x2ec143856900c6 0xcc4137832d0162 0x17dc0278a790d62))) (q (q (w 0x13e08280150186 0x18ec0d785fb06ad 0x17dc0988133026a 0x4cc09a81b08103) (w 0x30c02780818102 0x5141c7404f820a 0xac458c8b31055e 0x41402780c50bf6)) (q (w 0x2c62062c0150186 0x41402785fb0252 0x204062404f8186 0x29e2062c0c3020a) (w 0x7740628105009e 0x13e06181050102 0x7cc5bc84d70005 0x30c03382150892)))))) (q (q (q (q (q (w 0x19e00a804f0122 0x13342e3850513d1 0x7cc05b851d04ea 0x11419685fb029a) (w 0x2c419884b300fe 0x104c0a14081802a 0x30d4597830b021a 0xfa42e180a3023a)) (q (w 0xf7c1d08a630052 0x2a04497840d0702 0x3e400f828717a2 0x6cc11881c10a0a) (w 0x2040c9835715f2 0x17dc259807f008a 0x84c04880c30bf6 0x2c4031832d0662))) (q (q (w 0xa6027801500ce 0x5402780910371 0x74c11e40678052 0xca4259838f0082) (w 0x9aa03fc01506ae 0x8d45a78279026a 0x4c403f827b04aa 0xa406185fb0bee)) (q (w 0x18d2014c04f00ce 0x7a4089406792fa 0x30c2fd85f70052 0x181400a804f0122) (w 0xa600a804f0122 0xac415283fb15f1 0x14dc477404f839e 0x134118804f096e)))) (q (q (q (w 0x22c0a086990bee 0x30c0eb8239060a 0x1242027c029002a 0xc140458141009a) (w 0xa40eb80c30472 0xbdc357404d802a 0x1340b281811806 0x73c02781210082)) (q (w 0x18c18882e302fa 0x22c0a0823104ba 0x75c0618239060a 0x20da00ac0150052) (w 0x172404d846f193a 0xd640158c7312fe 0x1c6404c81f7077e 0x17e4014c01509ba))) (q (q (w 0x21c420187388083 0xac4bf85c90ffa 0xcac36b8040809b 0x2eda020c01b053e) (w 0xc2c15b8a6d0b92 0x2bf41f9801f0bc6 0x7ec2b484a7013e 0x18fc36b8433016a)) (q (w 0x2141a2818d1872 0x844007827f0016 0x104014800b809a 0x20da014c0150bf2) (w 0x1adc3cd88710812 0x118400f82b70b92 0x12fc21f83830746 0x42400589bf1406))))) (q (q (q (w 0x10cc0268211001e 0x17e4014832b0ad2 0x10435a8041002a 0x2c52005c5fb002a) (w 0x3e00588df09ba 0xa618b818f158d 0x5400786b50d61 0x52c41a400b8016)) (q (w 0x10c40668c651682 0x18e4634878501d2 0x7c03c86bb0cfa 0x10621181a0801f) (w 0x1fd44f585a30fd5 0x1034020801f001e 0x86c2f68951093e 0x541a88b190666))) (q (q (w 0x11bc03b8a0c801f 0x312c61e85730bea 0x1acc444893100f2 0x45436686c10c2e) (w 0x129c57e801f12a2 0x2e0407d89bf077e 0xcac14f85690176 0x2c0078203002a)) (q (w 0x1e1423287e6801f 0x13600f8b4116ce 0xf5a007c00f0035 0x204c5df883705de) (w 0x17243fe879b10e2 0x13e0158c7312fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510960528475846183894695958282269),(1,1917106),(2,100616723734642),(3,299616249924842123846734176288),(4,15705055338),(5,8486371568702115233907),(6,98967590600843),(7,626472621765540554113887191155),(8,1761313),(9,4784070647042639330752900292227786498428289034),(10,46),(11,15704932439),(12,8338896695302361899122),(13,1917043),(15,1753174),(18,9298194958721318092832),(19,9298276030116445372530),(20,7121204404911619604625),(21,16913195123),(23,6287829258592844106737360927113231),(25,14429347855),(28,139104865312925),(29,10470228001),(30,443211853725340544760767782934),(32,118211661357194),(33,12885565504),(35,1277980),(36,1135036314216915058),(37,1135043455338233970),(38,569517102686993733635365265440),(39,76171477256715677570326575),(40,8486331036854419079215),(42,127008022642802),(43,12886171681),(44,14228750536),(45,1917111),(47,126456722931745),(48,9187437913295058837618),(50,86441110935733452277014553),(51,157786898563120),(52,91282385585819119482429468),(54,118209714733110),(57,589416584438427735152052024296547075489823),(61,193128923104871765245213884422),(62,138555110015096),(65,106115020046450),(68,138550747037810),(70,12214255649),(71,138551351017505),(73,463914745238724622),(74,869296444452053131),(75,1040450275608461462),(77,8322285632),(78,7464223872398003729398358012690466),(80,138548129792033),(82,708186330525489717430808944659),(83,103367622153040725921095702),(84,63474287563835883835883534),(86,1612398076126617638),(87,1072090532207275337998464704534),(89,117659959222421),(92,119309226369078),(94,11437526309087280939033),(95,1035946122064060530),(96,103366442541170),(99,3732409073848838952774638649884808),(100,626462344346448235736973123699),(101,7261870192064704909931283600498710),(102,708172730073229160141054795798),(103,10536853579),(105,704545),(107,1117019163707195530),(108,129207381934219),(110,1042382087327481035551121268758),(115,874050957662197947152369704974),(119,215421214094086426219935694879),(120,128655813705752),(121,968374535534567471),(125,1139526167331815457),(126,136904366006386),(127,7464798344880688735215373741842464),(128,5050854833395951128523527764975646),(131,119311441690777),(132,869298093518168209),(133,166029410197518),(134,117657945448526),(135,61147003124510512802469183315899785250),(136,41210733274194931152660282000959340575),(138,12987624773931600896032),(139,299610809168276952073365536785),(140,26296202859673312393682958),(141,76171477274750966800506912),(146,15089589791726120427526),(147,1254504712646430900230),(149,4206335084793312657414),(151,68457675924644693035218492124620406816),(156,9334872249898978459763),(157,1010265462141132823406800273433),(158,124259243548786),(159,11437274089914821189654),(163,3925101312742167678799194081404364583195639833),(167,1072086300081508007254702686239),(168,45639015973513976258748430),(169,118207299010674),(170,128655075508375),(171,86446091993499562355712026),(172,9298276034515230711922),(173,118761685459091),(176,16624574865262352122691598),(180,693617018469081111),(182,10201727009),(183,2398324453952106733582),(185,1917075),(188,12148170890),(189,1360122824748253219),(191,10470162465),(192,19647110820264355939172366),(193,12885540897),(194,15436308582),(195,12281856078),(196,106392187285919084715622432),(197,824258247879999602),(200,12618009843414642122777),(202,19647258394225192691089440),(205,247723820377620494),(206,86444910960509036817276950),(207,139101979623539),(208,11476811914),(209,6775072593529606585026371066912782),(210,15234908298),(211,127243907144476693860114454),(212,309514329519489537056660905998),(213,29319661219454987001913369),(214,8634094160972229001330),(219,1116996623383289970),(221,136354878382144),(222,1135043459901522009),(223,138554169770122),(225,74961148989093354984955918),(226,1342132619454013450),(229,136352327729185),(231,1581239),(234,1139516271055282206),(236,106394143064138609421049888),(237,475398294783626893508454113302),(242,86743637538542289527496718),(243,1058472920454709362),(244,1135035761842987039),(245,1072086299564922611997035716622),(248,74962071826253230996602927),(250,1441187618577784864),(251,1135036313881886874),(252,64983969098827720630198286),(254,1040394189776609303),(255,101716906573991),(259,1342130966025822218),(260,1040449725114032278),(261,9150643533480527052914),(268,8486321985116822626319),(270,103669853607938883508887577),(275,7748069403554723651598),(276,1012665177384107977171185975321),(277,136354945187978),(288,12987052816778924843040),(294,127247965455200005283831830),(295,124259243802738),(299,2454456319382793896898171861549094),(300,5030572429837740257951814373261448),(307,7748069403555730292767),(310,136903627317395),(312,136354609651826),(320,8117432186925086769185),(321,15771984018),(325,11437499269896189689875),(326,1378164161628233746),(328,8633846428353745231919),(329,1035946124077326383),(330,12148170866),(331,138554169819160),(332,12282388594),(333,136349106503713),(334,12013690994),(339,1116998272918429726),(342,8486322008209855537199),(343,1058445979601313907),(345,465496586640511594948123082766),(347,74961887138119616733831215),(348,1400686012351053880),(349,7464513553993973967226571931877410),(352,2332724718724998253256490438705158),(354,1035928529676419119),(360,1135036313881780394),(361,136354878382158),(362,16980353224),(367,1823976541990764550),(368,100615649935474),(372,123617129618052973334986786),(377,1841990940500246534),(383,1837523629186318408),(384,3467930593980750763120406401560156361378422831),(385,299616249924697991063787585568),(387,255044967754003262176997089294),(388,29319698108431838816362528),(389,117659959230487),(390,139103656788032),(393,1058472913676345383),(394,97024967962125233317077024),(400,116010826260627),(401,36573806464478870050832398),(410,139100435251254),(411,128658296512614),(414,11806479192864816627741),(415,307039355139001662269479469084),(419,66526426882126),(430,14942425704640249831496),(436,411077715827796721407849408258558233034758),(438,138554236878986),(442,8782530966035846037480816169443342),(443,15052993577442018426905),(452,247617025176164644919093821456),(453,136903761952921),(455,98968060395688),(456,15053002578592818323462),(460,1585315452647899166),(467,74961887183155610859798560),(470,1364706691409035286),(471,9150553451042148909206),(472,19647073935791654179119126),(474,139102315413658),(488,1504313882482171974),(490,1855536377958367264),(491,257522661221303457866307723295),(492,3800421135786149535761),(495,138554170064950),(496,138555176222784),(497,15052993577442018517068),(507,8782530970267713599941270992846879),(512,1135035764393566279),(515,1139539913844285554),(516,31133418915283602346598425),(517,16913350734),(519,29319366044502370287796238),(520,14508844018487257410486286),(525,120960708722802),(527,57127316186261854995341326),(528,14430134386),(530,968358042658750560),(536,10551929453568162258958),(539,118207835979890),(540,1062978720179241074),(544,1116976276981882910),(545,19647110815760756311769102),(547,26599578080260235488075790),(548,98967590625448),(554,864791192133902366),(562,26297162157928485549760526),(576,1099002567986659442),(581,23878683266345928245895190),(587,129208120270962),(593,195611453197918226425913270297),(596,1116976274834137118),(608,129204898324594),(618,194621209395299),(621,15705358563),(622,15436898419),(623,614087778328423547984385794080),(627,36573806509514314957979673),(629,36574286156377732283752480),(633,1058472920387731570),(642,118211057238130),(643,124259109388402),(651,9298276030116244635762),(652,129204898390130),(656,100616455241842),(659,963881381267652723),(662,14765154418),(664,36573806432953122299363342),(665,3579064710502268796942),(676,9298023790046486437952),(677,26297162157928486757777430),(681,1035883992542601231),(682,12618608874393092939858),(691,138552827535475),(692,950359589014364275),(695,1058466873208397938),(700,1139534964968824946),(704,118761685827698),(716,103364428980338),(722,1040455772025569327),(724,134155586953330),(725,66498041368780108440174737),(729,101167352037490),(730,74961333740315296645193758),(734,7969961829221534875678),(735,6567396710348444925983),(747,118208976740466),(753,136353804386393),(755,1916979),(756,827014072463315075702471385119),(761,118761685434482),(768,36573843362457421347078166),(771,14315123789751604543522),(775,15089887040847405711394),(776,14206428078128464511811598),(777,1116998272919207993),(778,3514655),(779,3547439),(782,7932964726946336424000),(785,139103388999794),(786,1135031363327942770),(787,3449113),(790,15167807602),(792,3383583),(795,1116998272918749241),(796,3547423),(797,846776797584769139),(798,14647165183078376472610),(800,1134975278972657679),(805,108202661326189092844003375),(806,3186987),(809,3350827),(810,10551974489564368805902),(812,3481903),(817,3579060206902842753046),(819,19647110851799450009255968),(822,3547447),(823,9298217470124734234738),(830,3547457),(838,1179729),(840,16913350752),(844,100616723710066),(850,297137347494716231541116469282),(853,103366375194738),(855,9799024670),(857,3383639),(858,15704678447),(868,129207381934285),(872,136349240868984),(877,31435871654542306642878486),(881,1058472920119394418),(885,12987052816778589241376),(889,138550679855158),(899,100059182391311),(902,4612122915974116999197),(903,176478864670768),(905,1116992773347090489),(906,1116998270905163831),(933,10551893420373096783894),(943,24181431311140196295327758),(949,86441406191725022686732313),(977,100065357152310),(979,105562915291200),(981,123617277192009961460531234),(983,9799024718),(987,9799024736),(989,36573806468974221797482528),(1055,569517102317698549896393785358),(1068,103366375194762),(1087,13429788191944845393964),(1092,3383655),(1097,136354877743200),(1103,3449209),(1104,15771721821),(1109,3383599),(1118,36573843430029008950460454),(1129,11142297321521979711530),(1132,1441187618644942880),(1138,11437526296992653131814),(1139,12953469085),(1141,32644576212319888159924256),(1145,10588913027453030752273),(1146,19647258394216945615552526),(1148,864771402065780769),(1149,3514721),(1151,3481935),(1153,3514703),(1155,3449143),(1160,2398328957002448109582),(1161,3383607),(1164,19647073926779507122053142),(1166,195611453197918226425913270294),(1167,3449175),(1168,2810143),(1171,2547999),(1176,1360192643736616998),(1179,1117010367546597430),(1192,1884256),(1194,19647258394225192422604814),(1195,3383631),(1199,31435871776156540622946342),(1205,1612355193964904486),(1206,19647110820264355939139598),(1209,255041945181199821217651351566),(1210,14508844000472858901004302),(1211,126449676247070),(1212,101167351931027),(1213,3481969),(1215,138552827338838),(1227,13872496542762679066649),(1228,9150639008432972570679),(1229,19647258394225192691040270),(1230,12886147105),(1232,1116976274834137143),(1234,111612376858763),(1235,13208332681418425950255),(1239,138554169753616),(1244,4612122915974116933661),(1245,1445686270402904086),(1251,3449191),(1254,240186664156269352916145717279),(1265,106114483306650),(1272,139103993176218),(1273,53198971783200660266270860),(1275,12986944727638752886809),(1279,26599578134303431016529942),(1280,1657384043480096815),(1284,16926990841650492131688462),(1285,11806479192865420607517),(1290,29319698112917294823981070),(1291,8322482272),(1293,105556404985886),(1298,1269838),(1303,12987052816778052313120),(1312,129208119345182),(1314,16912375838),(1316,37783396438947093528903760),(1322,10551929453568162258970),(1327,569510453225519528251844984854),(1338,23878683266345928916992031),(1340,12148097178),(1344,14094516363),(1362,12953403549),(1366,118761685434439),(1372,15772385419),(1376,16980467851),(1392,100062068351030),(1394,108202698242195238399959087),(1398,8006855301971831169081),(1401,571996609764109550677863374870),(1405,12013723786),(1406,126458267320470),(1407,12322888965331752706062),(1415,138554371711148),(1416,29319845682378930330525721),(1417,11031603344631304355874),(1418,1135036313881624730),(1420,12886179873),(1422,1035927976296177703),(1424,16926990787607296603275286),(1427,9664061455),(1429,113643491624268673533354039),(1432,12886081569),(1436,26296202859679909463449614),(1438,1504255607157899278),(1439,105558351159343),(1440,105557411618831),(1459,1035945574924869696),(1464,139103993348269),(1468,128656954572938),(1471,1116992768381034553),(1472,13557530771),(1479,129207381500043),(1481,16913326110),(1482,1585320401323024416),(1484,13577348633185682464815),(1486,16979935389),(1488,14765670557),(1491,138548935098401),(1493,1121498023584800798),(1496,1135012667535532079),(1499,1135033558256771143),(1502,6510223390),(1503,1135043460975263849),(1514,16912375904),(1515,100065961246871),(1530,14765605021),(1532,15772303499),(1535,23879015370789649801011222),(1542,1135006073687965811),(1556,12282388618),(1562,16913350686),(1564,869291496448434329),(1566,1035927975088218151),(1567,79171347398689),(1568,98967590600800),(1570,69518842685763405895426071),(1573,9150620988537844391975),(1576,29319845682374531277381654),(1583,2398324453402820730905),(1586,6442835983),(1587,864774695634083871),(1588,1441187618913378336),(1589,6567333650057050447886),(1591,23878056036510077672480790),(1593,138555109081203),(1605,3837283091039662759968),(1611,255042247670909137507758366745),(1612,91284894117780385517895718),(1614,29319698108436786014584863),(1616,16912375886),(1620,29319698108421941600968726),(1621,58031317285805668635426830),(1624,255039526407083772286255489046),(1627,105559626489920),(1637,1116998272918601785),(1645,1585320401054588960),(1648,129207381893277),(1653,1360122824748253222),(1656,16980197533),(1662,2398324455051618361358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569751 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x33ac12388d30431 0x13c00a406384d2 0x25aa007c00f0016 0x7c4e38107155a) (w 0x36c07486570e8a 0x724308893101aa 0x202c40887e71682 0x70a03cc0150f0a)) (q (w 0xbbc19780770ad2 0x31a446c83331996 0x1fe03188ab0ce6 0x29d44cd86f9021d) (w 0x1fec3f5870707ee 0x1fc3d087f10fea 0x1fe13485230ba2 0x1e6422a81c904ad))) (q (q (w 0x9a403f87930f06 0x54005819f00f2 0xff4298407f801e 0xdc01a875e8103) (w 0x89c2b48330806f 0x1e145a08801100a 0x21600780150016 0x49c42b80011099)) (q (w 0x7240e380e1006a 0x24444b68181187a 0x6642e882ef11b2 0x18ea000c01504d2) (w 0x462589550666 0xd600a82690a46 0x7c66589cd1051 0xd4019824300ee)))) (q (q (q (w 0x9a403f800f0016 0x1fba01ac015010a 0x1be4045c56515c2 0x1fec38383750a1e) (w 0x66401a87f10fea 0x54042826900fe 0x11540e48302806b 0xd43c987830f32)) (q (w 0x6c00a800b010a 0xcbc1a88b18806b 0x2c01a80fb0ad2 0x2c00a804f001e) (w 0x88c5898c98801f 0x3e2fb800e806b 0x19cc2ba8889134d 0x13e0e488d90cce))) (q (q (w 0x1fe1128b130389 0x21c441b80e91961 0x17243fe8bb10f36 0xb22042c02b12fe) (w 0x212048c28905ca 0x3e0058015001e 0x2c64042c3510191 0x2660b1899d0022)) (q (w 0x23a04fc2030661 0x2c00785c90132 0x3e2a980148017 0x29e2051c5c9011d) (w 0x38414540b18406 0x22ac0008246816b 0x202c17788d90ce6 0x542fb886f0bf2))))) (q (q (q (q (w 0xc32007c793001e 0x54438800f04d2 0x3a46378836801f 0x172400a802b12fe) (w 0x118c0568810816f 0x2b63a281070bee 0x70a05dc1b50271 0x2dfc05d821b0082)) (q (w 0x2b41b182ef0bee 0x3a44e38673003e 0x195c45580d501b6 0x27c412489750bf2) (w 0x6c00a81c9016e 0x27342fb8cca8083 0x7c2fc88011052 0x2dc020803300ee))) (q (q (w 0x2442020c0150392 0x17e43c280ad83aa 0x13a05bc0150392 0x17e44bb878503aa) (w 0x1e6c05b8033003e 0x172400780150082 0x1842020c00b0b9a 0x25fc07480150162)) (q (w 0x2c62e486410056 0x1e41038043006d 0x18f432785f71002 0x1e94403826504c2) (w 0x542fc89f10542 0x2cfa021c01504d2 0x2c42fc804300ee 0x17342e4800f0392)))) (q (q (q (w 0x10400a800b0036 0x1e6c2fc8a1a8017 0x172400a80410016 0x1fec287808a8017) (w 0x1fc40f586f90bee 0x1063838014801f 0x542fc800f0fcd 0xcd2021c5c90ffa)) (q (w 0x1ff4020804304d2 0x172400587f50f06 0x7244af400b802a 0x21c45df8837077e) (w 0x17ec2e4895103ee 0x23406980a309ba 0x262020c0150016 0x6c00580410bf2))) (q (q (w 0x11942bb81608017 0x2edc0e480e900ee 0x114a020c7fd106e 0x1043cd40438196) (w 0x1724015897f10e2 0x1060058121002a 0xb9419c82bb0a7d 0x31a413482030002)) (q (w 0x202c3b9806311b2 0x19644bd8523002a 0x631886730c6a 0x9242bb82690099) (w 0x66c00081c902c2 0x1042fc8131002a 0x18d432c80e909ba 0x2c090801f14aa)))))) (q (q (q (q (q (w 0x24405a836880f3 0x1eb4634826903ea 0x1c45a08c3d1056 0x1964339807900ee) (w 0x18cc31a8631120e 0x48400a801f14aa 0x1e600580410bf2 0x72412482690f4d)) (q (w 0x18d432c810b0002 0x5403c803302ba 0x4d409981310242 0x137400580410bf2) (w 0x2e2fc80408003 0x7d4675803518d1 0x724056403584d2 0x1c3a03cc0150f0a))) (q (q (w 0x9a4675803500fe 0x23ec37780fe8117 0x196c45580919206 0xb943c68bbd0116) (w 0x7c4bb804f05d6 0x1e2403c803300de 0x1e4c0e4800b0f0a 0x54000877d0f1e)) (q (w 0x1fd2000c0410a46 0x1c1c00a8269001e 0x43c185f90fce 0x1e92000c0150082) (w 0x6a005c19902f6 0x119c1cc40018002 0xed406c85bc801f 0x14241cf845b05aa)))) (q (q (q (w 0x25c06a81a70a1a 0x19ec47d8677001e 0x542fc878511b2 0x1e345de86ea801f) (w 0x67c007878b0083 0x22ac47d82470406 0x2444339867b0382 0x9a4153879911b2)) (q (w 0x400d85f90f0a 0x68a007c789002a 0x19cc28688ab12ae 0x13e13488d91916) (w 0x102007c5f7001d 0x1e6446c867b11f6 0xcc3c58785054e 0x17dc00780150bf2))) (q (q (w 0xf2410d8540801f 0x1e64f882088083 0x80c3a6819f0411 0x36c0278a7507fa) (w 0x54221801501aa 0x67c19385be8117 0x1fc04e40ad93e2 0x104447a802d0446)) (q (w 0x8240ad80d50456 0xdd437c80ad020e 0x268413487c510c6 0x22c17782eb05ca) (w 0x22e00a852309e2 0x1d2409080d500f1 0x332c0b781811956 0x17e400a808b167e))))) (q (q (q (q (w 0x22e000801b001e 0x10c4318867311b1 0x88c09788528163 0xbbc1348c690822) (w 0x18c433980b116fe 0x7c07484310336 0x3c00084f10116 0x4d4115408b802a)) (q (w 0x36c3a280790266 0x17a2058c5f901aa 0x69c0e0850d0aba 0xf3c17f40b5923a) (w 0x32a42078a2f08ea 0x2d4174880518a2 0x201c3d2801504c2 0x23fc31985f91022))) (q (q (w 0x57c31886c10c6a 0x68c1fe8804816b 0x18cc2fc81a70a1a 0x57c31a88ff0cb2) (w 0x2de000800f002a 0x2ae42538b951009 0x2dc38a82090c3a 0x2d42088203033e)) (q (w 0x2c40af86310d82 0x20444008015001e 0x400d85f90116 0x201465b86ea8163) (w 0x7c21886310d82 0x17e404588110162 0xd1c06e408b801e 0xd8c00f867701d2)))) (q (q (q (w 0x2cfc41a8ccb0066 0x17e404580771682 0xdda007c015001e 0x2c44654840f079e) (w 0x3e2fb800e8117 0x8ac326802d040d 0xbe4111815b0c0e 0x23d420881e30e26)) (q (w 0x25c06a8c6f12da 0x541348523015a 0x7c0c487ee805b 0x9a41ba86cd005a) (w 0x1f9c3f887a10172 0x543f587fb0bf2 0x6c3c180150e0e 0x3e00785f70002))) (q (q (w 0xda016c5c907c1 0x1b9c03f887f07a6 0xb94111863d013a 0x2ec446c8c69048e) (w 0x19643398867106e 0x18c40f285c912f6 0x3a4218819b0c6a 0xac00f403786b2)) (q (w 0x13c42d8802d006e 0x336a016c0150a46 0x1b0441b8bd5037a 0x7c21886310b92) (w 0x4007802d0056 0xb6000800f1726 0xb400a80771941 0xbd415c402d801e))))))) (q (q (q (q (q (q (w 0x2e4a01bc0bd08e6 0x6c0168001001e 0x129c5fa87628003 0x2cf45ca84b1077e) (w 0x1bca016c6cd0d52 0x2e52000c00f0002 0xff4073822b1142 0xe42007c2270846)) (q (w 0x11c2498125074a 0x185c67880790016 0x1b3400e83bf0242 0x336c2998c9d142a) (w 0x3c23384571952 0x541fe8227082e 0x7c2fb84f1039e 0x30a46358801100a))) (q (q (w 0x540e7801f0066 0x17b45c0400f9582 0xefc09084a10a4e 0xff403b8c9d142a) (w 0x1e661485be803b 0x5400e846f1022 0x31aa00ec44b039e 0x73c400807f9852)) (q (w 0xe45ce4097802a 0xbcc07189fe8073 0x101417f82c1024a 0x45437584af0956) (w 0x289442c40ad88de 0x1b3433e8c690666 0x25c0358071015a 0x20ac3d68801106a)))) (q (q (q (w 0x11c0e78015003a 0x1fc04d401d8072 0x174400a801d18ca 0x40078ac10bee) (w 0xcb411d8b0e801f 0x2ae409a821b0082 0xdb409980f2803b 0x1e44094039802a)) (q (w 0x73c00a85c9106e 0x3e007801d0002 0x42fb801d0071 0x13c61485b4803b) (w 0x742fe80331582 0x1e2400a878d177a 0x3c00081cf0f0a 0xe62fb8a448067))) (q (q (w 0xb8c25489790d5d 0x17f423783091582 0x1e243c680390f32 0xcc3c581cf0f0a) (w 0x3e00a8001001e 0x3c1498ac101ad 0xac00e8001002a 0xfdc3548afe803b)) (q (w 0x2ec442a884700ee 0x1f2443388371026 0x542e485f710e2 0x740078001039e) (w 0xce23780068057 0x200440888051006 0x2b0403c40399016 0x73c01c82d3002a))))) (q (q (q (q (w 0xac00e800f0002 0x6f400388548073 0x31cc4bf8871106e 0x7401580390b92) (w 0xa4c3574007801e 0x17dc0198798803b 0x4560801d0f16 0x1e240078793002a)) (q (w 0x1e340038a45000e 0x7ac3664001800e 0x6000801a800f 0x98c0a387ab06bd) (w 0x1b04007c13b04be 0x2484053401d8ce6 0x2694252402b8e96 0x1394500403396f2))) (q (q (w 0x15c04c403989c6 0x319c09880848083 0x440b185f91632 0xabc0bc8c0c809f) (w 0x1d6447383450212 0x204c02385670e72 0x5c40b58175009e 0x172400080110136)) (q (w 0x1060208000809f 0x15e02080a30001 0x6e00d804f06b2 0x402081cf0145) (w 0xcba000c01b039e 0xd34197401b8a76 0x17e452240418422 0x1d22000c00100ae)))) (q (q (q (w 0x10a027cc3d027e 0x10243a14057872a 0x1e6504883f0fde 0x2bec09e81b70035) (w 0x141421b8bf901ea 0x79a00dc0010842 0x6a00cc4970032 0x108457e401b8bee)) (q (w 0x6c000801917ae 0x18e4039819c8037 0x7041c684510d76 0x125c52084f30b4a) (w 0x1ce00f8001002a 0xe9c15b830909bd 0x178c039899d0c26 0x5400d801f0616))) (q (q (w 0x247200dc99d0bee 0x200440580db0392 0x317a039c7850fce 0x1d1203fc065187a) (w 0x1dc027407380e6 0x19cc4b689130e0e 0x8aa042c8d904d2 0x424b840704e2)) (q (w 0x1e342208308812f 0x80c09086988133 0x26403b8a750302 0x541348001030e) (w 0x30403b841e8137 0x26c17184a9058a 0x40c3801504d2 0xb8204dc99d0376)))))) (q (q (q (q (q (w 0x1d2c0ae80d50242 0x1dc0008187002a 0x28e0008187002a 0x17dc00d80970135) (w 0x1d1465b81aa8037 0x49a04dc8051002 0x20dc0ab80a50e1a 0x189c3d68749021a)) (q (w 0x1c403b8c650c62 0x25b4339867700d6 0x296185826911b2 0xaa44bd82bb0871) (w 0x18d40cb82030446 0x1d2c637841111ea 0x9a4278800100ee 0xbb43f540a7802a))) (q (q (w 0x29405380ad8e92 0x290400d80150136 0x400c830b003e 0x26a058c5b1133a) (w 0x184c4ce801f014a 0x290400d80150162 0x5204dc0010032 0xb43fe40a58916)) (q (w 0x1dc4888c45163a 0x1faa058c8d90cfa 0x18c4058874900fe 0x1fe04288d90ce6) (w 0x1fc3c481d90f19 0x1cc46c867b11f6 0x267400a809b0036 0x4c420d407f8002)))) (q (q (q (w 0x1d1458884a70a92 0x1e1440287e71002 0x762042c001002a 0x31bc3188b1d0d82) (w 0x2c600080150e96 0x10842f9822715d9 0x9a400080b101aa 0x2d6056801500ee)) (q (w 0x2de39e82ed0f05 0x6c03f8085016a 0x4ea03fc99d0136 0x184436082210c1e) (w 0x36c0e4863114be 0x1cc32a82f105ce 0x1d144098b411016 0x201c40287e71002))) (q (q (w 0x1ce4ce87850f4a 0x1d4442b800f10e1 0x25b448e8b1d0392 0x18c4360867300ee) (w 0x3c3fe40858e96 0x2143f887ef0e86 0x196433986c10216 0x25b43a586350c62)) (q (w 0x244c00e400f80ee 0x27da042c919059a 0x2bc07786cd0bb6 0x1fac61e882f106e) (w 0x400788290e92 0x72404240b5802a 0x1e343c187930f36 0x1df43c7873d0f12))))) (q (q (q (q (w 0x1d42042c015016a 0x241c00a82ed00ae 0x1fd202bc9c7123e 0x15c3f787430812) (w 0x15e00a874b0c66 0xc2c04280ad016e 0x2674039807f003e 0x1ce04d801b002a)) (q (w 0xc84060828305a1 0xa6424b86e30c4a 0x13043d3407f8002 0x61c18388030526) (w 0x2d0440580150002 0x543c288050e8a 0x267400d807300fe 0x1cec3b7801c810b))) (q (q (w 0xccc35581310eda 0x19cc505835f06c6 0x18d432c810b0c62 0x40c380770146) (w 0x80c002401d802a 0x6cc0e083570496 0x1442d980c1036a 0x7204dc0150002)) (q (w 0x18d432c809b05c6 0x61c04480770146 0x7603f80150002 0x400a831511b1) (w 0x2263c68001030e 0x40c384710611 0x2243c5409b802a 0x2263c6873d0136)))) (q (q (q (w 0x9a400282030329 0x6cc0e0833306ae 0x1442d980c1036a 0x21400e808905c6) (w 0x1fc00a8001133a 0x184a00dc01b00e6 0xc14382cb0bee 0x241c06d801b003b)) (q (w 0x1f9c3c280650c66 0x267400a87451002 0x1962e5881280a3 0x14600d880d00a2) (w 0x154143815100d9 0x17dc30980738006 0x1fe000801500ee 0x36c042c5e70761))) (q (q (w 0x5403f87490fd6 0x17dc30980a480ff 0x1d2404287ea8113 0x6c03f830b0112) (w 0x1fe028899d002a 0xf7c14b82ed00e5 0x102c000801500ee 0x4840aa843680e7)) (q (w 0x267400d8072810b 0x33f2039c07f00a2 0xf7c00b8297050e 0x7c00a840b00ee) (w 0x14400d807f00e6 0x1d2c493801c80e7 0x10841d7401d802a 0x136c2bc801d01aa)))))))) (q (q (q (q (q (q (q (w 0x17dc000801b00e6 0x76000806d133a 0x2b406d80851641 0x743a487eb187a) (w 0x267400a801b0002 0xa5a00ec07300a2 0xa5a007c00f05da 0x1b400a800f01b6)) (q (w 0x6c00e840b0002 0x3e0398051133a 0x15c00b828700f1 0xc2c00f801500ee) (w 0x244c0358012803b 0x43402781190cd6 0x1d243f58c3d015a 0xc2c00e882b0f5a))) (q (q (w 0x54039800f003e 0x3e028899d0036 0x267400a85f70131 0x1443c182ed0f12) (w 0x6c61a800f0e7a 0x3e00d805b001e 0x1c0416683130b75 0x64435d86b30cda)) (q (w 0x11c424b8af3071a 0x2c5431681a08027 0x6e00084970092 0x37c00b84010079) (w 0x20bc133884c802f 0x3a00ec0150f26 0x32a4429403d8bf2 0x32a43a6404f906a)))) (q (q (q (w 0x319422340518e92 0x2bcc17a838d0026 0x424b8a41002a 0x1fac65487ee8027) (w 0x178c02780510026 0x290400c801f0616 0x73c00080150bf6 0x99c3a44013801e)) (q (w 0x17ec00740198e9a 0x24c130822880af 0x2c4251808b0336 0x36c00a83fd00ee) (w 0x138c2878893106a 0x36c05786df09f6 0x6400a81c90002 0x2fe400e8027099e))) (q (q (w 0x4c01e81cf0842 0x15c000800f002a 0x1e64273878c8033 0x6439e87890f26) (w 0x403680570026 0x1fba00cc00f039e 0x1fac3a187f5060e 0x17544cb401d8e0e)) (q (w 0x21bc44f86c10482 0x18cc3188871109a 0x902013c76b192e 0xdc05785d50d9a) (w 0x20bc41a8829106e 0x540008027187a 0x1d44015874c804f 0x5401387490eae))))) (q (q (q (q (w 0x642013c00f039e 0x1e4c3cc878d043a 0x54013873d12ee 0x743c14027807a) (w 0xc2c02b85e3004e 0x73c00a8019003e 0x1a42009c013001e 0x1b400f401983f2)) (q (w 0x400a83fd0356 0x763f587430fde 0x62013c33710e1 0x6600a80770002) (w 0x13c31982f50499 0xc2c2f1843100a2 0x5403b8019003e 0x15c009803d039e))) (q (q (w 0xf42058001001e 0x3c0e7801d0026 0x66009803d186a 0x56417a8017108d) (w 0x1f414b86910b96 0x3c00484db0002 0x64009803d07be 0x4e00781cf00ae)) (q (w 0x16aa00bc20f13c5 0x141c0688517092a 0xa5414e866f0a76 0xd144738aa50262) (w 0x5b42fd85f90002 0x6600780130076 0x30d4348817101e1 0x3c00985f90032)))) (q (q (q (w 0x1abc62887ae801f 0x4e06a8425094e 0x2c74632826912e9 0x314200cc78d100a) (w 0x30f200ec8010a92 0xde4e6896d00ee 0x9a43b489b9106d 0x89a01dc01d1952)) (q (w 0x2d04400804d081a 0xff4033403d802a 0x2224048404d819a 0x12ec670404f8dba) (w 0x1fac0a7802c80a3 0x1f9c3f787fd0e0e 0x54a016c7a10fe2 0x3c210826d17f2))) (q (q (w 0x241c02140578002 0x2bc31986bb0dbe 0x20044058b670862 0x3a400080151682) (w 0x17cc009856e80d7 0x10845fc800f002a 0x312c63740138002 0x9a401b8ccb05de)) (q (w 0x540748019007a 0x11bc3dd403d803e 0xa9c3c687930f32 0x29c41b40738f0a) (w 0x5400e88d9067a 0x201419e8a16803b 0x29543188673003a 0xb4023801501d2)))))) (q (q (q (q (q (w 0x290400d81210262 0x17dc2d880150002 0x1a9200ec057003e 0x10444b980798446) (w 0x198c026819b11ea 0x9a4074807707fa 0xbc52a404d85ca 0x543188913005f)) (q (w 0x132203fc0e90002 0x31a42ed87ab07c6 0x1b3403f867307aa 0x1eb441b8975015e) (w 0x13461e882f1056 0x64134803705d6 0x5400080e900d6 0x54016801f0b62))) (q (q (w 0x6600e85f700ae 0x1eac47581c50329 0x1b54037835d0ca6 0x25cc28885130da6) (w 0x192c1348ae509aa 0x2ef43cd81c9009e 0x1e0c3c687930f12 0x643be878f0f0a)) (q (w 0x15c2fb801f003a 0x6600a85230002 0x1b2200ec0970bf9 0x2fc00981070972) (w 0x4e00780010842 0x1c1c1348ae10645 0x1fbc3fd87eb0fea 0xf4039402d8fce)))) (q (q (q (w 0x74009801f005a 0x4e00a80190bfa 0x35a00cc5f706d9 0x130400c85fd012e) (w 0x4e00080130a32 0x196c4838615005d 0x3a400080150cae 0x2e3c29688f88033)) (q (w 0x40098b19097a 0x4279401d900a 0x964059811e805f 0x188c620802f03de) (w 0x125c10581f116e2 0x440b1800f002a 0xbe00080130bee 0x2e642b283d30711))) (q (q (w 0xe4c334846b12f6 0x1b6c166860107ae 0xbc02f8b1d1126 0x5dc17782691092) (w 0x2cc404380e9003a 0x17dc0e580d3011a 0x1ea00ec0150026 0x185c12488d30062)) (q (w 0x1c2c07580e5072a 0x143c5958601117a 0xa9c134846f0392 0x1e14520878d0f26) (w 0x17dc0e5801d0efa 0x2cc40438001002a 0x7600980d3011a 0x7458c81310035))))) (q (q (q (q (w 0x271c021401b8026 0x1a8c336802f923e 0x2d045b38aff0d52 0x34c00880150306) (w 0x34c074805f100a 0xc6009808d0036 0x92432b8907005d 0x34c0c18c65072a)) (q (w 0x34c0748269002a 0xc40bb8b1d011a 0x54009801b00be 0x2e841d680628037) (w 0xcac19881490406 0x18402c8023023e 0x1441c58131002a 0x45208977001e))) (q (q (w 0x23fc1e884a48047 0xb3c2a58669081a 0x1045d58022805f 0x724007802f050e) (w 0x25dc09880150f26 0x3262011c0011482 0x192c32886df0c2e 0x40409582df043e)) (q (w 0x1d401180d501ca 0x2ef4134897300de 0x1df406981630a46 0x29043c981c90f0a) (w 0x1441c58015011a 0x3c00080131632 0x1e340098b310306 0x27c12540238036)))) (q (q (q (w 0xbe14380150392 0x163420684cf0901 0x271c2dc85550c96 0x400a889f123e) (w 0x1c042cb85b88063 0x192c3308889051a 0x400a812b05be 0xdc037802e806f)) (q (w 0x2ac07580310cae 0xc0447282cd050e 0x148c098818312ee 0x1df400e808f1632) (w 0x29043c981c90f0a 0xa9c00a808d0002 0x34c01181cb08de 0x6e00d878d0026))) (q (q (w 0x7600780ed0341 0x148416e818b03fd 0x1410d8211003a 0x6c00780010532) (w 0x192002c0131632 0x4e002880d0bee 0x102c00dc2670029 0x762fb80010842)) (q (w 0x104403382e500f1 0x1d2c0cd8b3911ea 0x102c236807707fa 0xc14380e90076) (w 0x1be404e402384d2 0x7ac17282230a56 0x3a459c88f50822 0x26ec1b1402f84d2))))))) (q (q (q (q (q (q (w 0x13c42d880228063 0x7400f85f7002a 0x103a00ec5f70d22 0x102c03b8c51019e) (w 0x17dc34885f7002a 0x74000813102d2 0x2a041ee84be803b 0x3f421081bf035a)) (q (w 0xcfa011c1730002 0x8142e58a550246 0xd430a8c6906d2 0xe4339800b11a6) (w 0x1c403f80190cd6 0x2bc4ba82cf0df2 0xb94011801f01d2 0x724134866705d6))) (q (q (w 0x40018027050e 0x742fb801509b6 0xefc5ff840a8047 0x121c2c08505071a) (w 0xde0008015001e 0x31a410285cb067d 0x19cc00588d3006a 0xb9403f80190072)) (q (w 0x199c4ba86f905d6 0xa1c0e480af04d2 0x540008003004e 0x4c40b48037003e) (w 0x42fb8023026e 0x2e0028013003a 0x1400585f707bd 0x2c2fb8c348017)))) (q (q (q (w 0x6c400400b800a 0x76a009c0010842 0x4c00f80e908de 0x664028811002a) (w 0x35400d8ccb0061 0x5402a842104d2 0xba00ec2870002 0x332c43187c500ee)) (q (w 0x9a4018899905de 0x13c40748003050e 0xc00e801f002a 0x9a40fe8030803b) (w 0xc143801d0c6e 0x2c00c8001002a 0x1c0c44019800a 0x7c13487f10e0e))) (q (q (w 0x1f9c00a800100da 0x6400587fb0fde 0x661348030800f 0x199a009c0131009) (w 0x5400d8ccb187a 0x214c31b84ea8037 0x1634210801b1126 0x93c00982870b52)) (q (w 0x5400584db0002 0x1c01e8007000a 0x2c01640138016 0x1b400f8015000e) (w 0x62003c0010026 0x400a805501aa 0xc243c440138f06 0x4c00f846f002a))))) (q (q (q (q (w 0x7243334013850e 0xc14380130f26 0x1e140028783002a 0x1c3c68799054e) (w 0xe002805b0016 0x12f414082911739 0x540f483510262 0xc59880051632)) (q (w 0x14c02e83ca800f 0xd4425e8cf10502 0x2c640988b31000a 0x140038c350006) (w 0x12a002c5f90007 0x125c02485fb0c5a 0x1e0008003000a 0x27ca005c5fb0005))) (q (q (w 0x11401f838f06ce 0x20c019832d13c6 0x69409a85d71502 0x14210800b02b2) (w 0x63c00a86b50002 0x32009c00f0006 0xc00081350106 0xa41a280c6801b)) (q (w 0x3404a81090042 0x12c09a8083002e 0x63c0e7800101f2 0x1ad4006c00f0006) (w 0x4c00a800b000a 0x23cc3a54013800e 0x102c1ef89af02d2 0x73c0008015186a)))) (q (q (q (w 0x5640d281350006 0x1ad400480050022 0x4c3468015000e 0x4600580010006) (w 0x1f44d780e9022d 0x30d4205869107be 0xc0e7801f000a 0x662e580a0802f)) (q (w 0x4c0058011002e 0x1400180070012 0x2fc5fc804a800f 0x1c00280010842) (w 0x1662008c00b001e 0x34000829d036e 0x1b44074802a801b 0x6143d18a250f6e))) (q (q (w 0xc0e7801f002a 0x4400681350266 0x4e00280070016 0x724287804f09f9) (w 0x1e243c9879912ee 0x1c00a87830f1a 0x4c00bc003039e 0x4400f800b0a46)) (q (w 0x1e642378a488027 0x5ac5de84b10f26 0x4c45d3804712a2 0x1c0058005001a) (w 0x360098011003e 0x1400181cf0235 0x136c0058159003e 0x34009c001000e)))))) (q (q (q (w 0x1dc040401b800a 0x1a4403e84010392 0x23461a80270816 0x56400f80150036) (w 0x400384db0016 0xc0e78005001a 0x1a425884ca801b 0x18d431886590d82)) (q (w 0x1e241ec87928037 0x2c9c00d84310e3e 0xacc054882e8037 0x4441a28131081a) (w 0x1a34593801b01d2 0x73c00a800d055a 0x14ca00dc0070006 0x1fac3fa8937072a))) (q (q (w 0x1401280170036 0xab40058523164e 0x540068011003e 0x5e0038003039e) (w 0x844224825d1871 0x239c55281a9052a 0xa6c0bf8c3f08de 0x7c15680170142)) (q (w 0x1400780010022 0x2c00a800d164e 0x600181cf000e 0x2400c80050026) (w 0x14001800d0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h55 h56 h59 h61 h67 h79 h93 h95 h97 h103 h109 h112 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569751 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4067 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1021,(R u56 Z2021 56),Z3318⟩,⟨(R (R (R Z348 u67 67) u79 79) u103 103),(R Z1230 u120 120),Z2253,Z3632⟩,⟨Z590,Z1421,Z2624,Z3858⟩,⟨Z793,(R u98 Z1735 98),Z2958,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z184,Z4097,Z184,Z184⟩,(R u18 Z1077 18),(R u109 Z2102 109),Z3397⟩,⟨Z405,Z1288,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3680⟩,⟨Z618,Z1446,(R Z2699 u120 120),Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1794 u67 67) u97 97) u103 103),Z2997,Z3983⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1135,(R u98 Z2157 98),Z3493⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),Z2446,Z3758⟩,⟨Z703,(R u93 Z1527 93),(R (R Z2750 u119 119) u125 125),Z3922⟩,⟨Z917,Z1856,(R u128 Z3114 128),Z4011⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4148,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u56 Z1186 56),(R Z2220 u123 123),Z3560⟩,⟨Z524,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3943⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R Z3203 u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4072,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u93 Z1051 93),Z2033,Z3324⟩,⟨Z362,Z1239,Z2265,Z3639⟩,⟨Z596,Z1426,(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨Z814,(R u98 Z1740 98),(R Z2963 u125 125),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z4105 u103 103) u112 112),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1089 18),(R Z2114 u97 97),Z3437⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),Z2341,Z3688⟩,⟨(R u93 Z650 93),(R (R (R u93 Z1495 93) u95 95) u125 125),(R u61 Z2708 61),Z3904⟩,⟨(R u18 Z896 18),(R u34 Z1811 34),Z3013,Z3989⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4133 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),Z2166,Z3500⟩,⟨Z486,(R (R Z1363 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3762⟩,⟨Z716,(R u93 Z1532 93),(R u56 Z2767 56),(R Z3928 u103 103)⟩,⟨Z935,(R u109 Z1898 109),(R u63 (R u61 Z3125 61) 63),Z4015⟩⟩,⟨⟨⟨Z310,Z4152,Z310,Z310⟩,(R u56 Z1191 56),Z2224,Z3577⟩,⟨Z531,Z1398,(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨Z780,(R u128 Z1648 128),Z2912,(R Z3949 u103 103)⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R u128 Z3217 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4077,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,(R u93 Z1058 93),Z2068,Z3333⟩,⟨Z391,Z1265,(R Z2274 u112 112),Z3645⟩,⟨Z607,Z1430,(R u56 Z2653 56),Z3869⟩,⟨(R (R Z826 u79 79) u112 112),Z1752,Z2968,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4109 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),(R u34 Z2128 34),Z3460⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),Z2345,Z3706⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2719,Z3912⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z3071,Z3995⟩⟩,⟨⟨⟨Z256,(R Z4138 u112 112),Z256,Z256⟩,Z1167,(R (R Z2195 u47 47) u59 59),Z3524⟩,⟨(R Z509 u66 66),Z1369,Z2499,Z3769⟩,⟨Z720,(R u93 Z1536 93),Z2788,Z3934⟩,⟨Z948,(R u34 Z1916 34),Z3177,Z4020⟩⟩,⟨⟨⟨Z317,Z4157,Z317,Z317⟩,(R u56 Z1202 56),Z2230,Z3613⟩,⟨Z548,Z1402,Z2594,Z3828⟩,⟨Z784,(R Z1653 u95 95),Z2922,Z3954⟩,⟨(R u82 Z999 82),(R (R Z1984 u47 47) u55 55),Z3222,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4085 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,Z2093,Z3341⟩,⟨Z401,(R u93 Z1274 93),(R u109 Z2311 109),Z3665⟩,⟨Z614,Z1439,Z2671,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),Z1768,Z2990,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4115 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3467⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R u109 Z2363 109),Z3722⟩,⟨Z677,Z1514,Z2736,Z3917⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨Z282,Z4142,Z282,Z282⟩,(R (R Z1180 u95 95) u119 119),Z2205,Z3540⟩,⟨Z516,(R Z1388 u95 95),Z2525,Z3787⟩,⟨Z735,Z1606,(R u56 Z2872 56),Z3939⟩,⟨(R Z964 u67 67),Z1929,(R u61 Z3186 61),Z4026⟩⟩,⟨⟨⟨Z321,Z4165,Z321,Z321⟩,Z1214,Z2240,Z3617⟩,⟨(R (R Z564 u67 67) u79 79),Z1407,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),Z2932,Z3959⟩,⟨(R u82 Z1009 82),Z2016,(R u128 (R u127 Z3294 127) 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4068,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1023,(R u56 Z2025 56),Z3319⟩,⟨(R (R (R Z351 u67 67) u79 79) u103 103),(R Z1231 u120 120),Z2257,Z3633⟩,⟨Z593,Z1423,Z2636,Z3860⟩,⟨Z795,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z185,Z4099,Z185,Z185⟩,(R u18 Z1081 18),(R u109 Z2103 109),Z3399⟩,⟨Z406,(R u18 Z1290 18),(R (R u109 Z2327 109) u125 125),Z3683⟩,⟨Z619,(R u93 Z1478 93),Z2700,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1795 u67 67) u97 97) u103 103),Z2998,Z3984⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1141,(R u98 Z2158 98),Z3495⟩,⟨(R u65 Z452 65),Z1337,Z2448,Z3759⟩,⟨Z705,(R u93 Z1528 93),(R (R Z2752 u119 119) u125 125),Z3923⟩,⟨Z922,(R Z1877 u45 45),(R u128 Z3115 128),Z4012⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,Z1187,(R (R Z2221 u111 111) u123 123),Z3561⟩,⟨Z525,Z1394,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3944⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R u128 Z3214 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4073,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3325⟩,⟨Z377,Z1251,Z2269,Z3641⟩,⟨Z599,Z1427,(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨Z815,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4106 u103 103),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1094 18),Z2117,Z3439⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2342,Z3691⟩,⟨(R u109 Z651 109),(R (R (R u93 Z1496 93) u95 95) u125 125),(R u61 Z2709 61),(R Z3906 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z3015,Z3991⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4134 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3506⟩,⟨Z489,(R (R Z1364 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3763⟩,⟨Z717,(R u93 Z1533 93),(R u56 Z2768 56),Z3929⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),(R u63 (R u61 Z3126 61) 63),Z4016⟩⟩,⟨⟨⟨Z314,Z4153,Z314,Z314⟩,(R u56 Z1192 56),Z2226,Z3578⟩,⟨Z532,Z1399,(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨Z781,(R u128 Z1650 128),(R u61 Z2917 61),Z3950⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),(R u128 Z3218 128),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4078,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1059,Z2080,Z3335⟩,⟨Z395,(R u93 Z1267 93),(R Z2275 u112 112),Z3649⟩,⟨Z611,Z1432,(R u56 Z2654 56),Z3872⟩,⟨(R (R Z827 u79 79) u112 112),Z1754,Z2969,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4111 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R u34 Z2131 34),Z3463⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),(R Z2354 u45 45),Z3716⟩,⟨(R u109 (R u93 Z663 93) 109),Z1500,(R u61 Z2720 61),Z3913⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z3091,Z3996⟩⟩,⟨⟨⟨Z275,(R Z4139 u112 112),Z275,Z275⟩,(R Z1176 u95 95),(R (R Z2196 u47 47) u59 59),Z3525⟩,⟨(R Z510 u66 66),Z1370,Z2511,Z3773⟩,⟨Z721,Z1538,Z2789,Z3935⟩,⟨Z950,(R u34 Z1917 34),(R u61 Z3182 61),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z318,Z4159,Z318,Z318⟩,Z1210,Z2233,Z3614⟩,⟨Z554,Z1403,Z2597,Z3829⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),(R u61 Z2929 61),Z3955⟩,⟨(R u82 Z1000 82),Z2011,Z3223,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1069 93),Z2094,Z3384⟩,⟨Z402,Z1277,(R u109 Z2320 109),Z3668⟩,⟨Z615,Z1440,Z2681,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),Z1769,Z2992,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3488⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R u109 Z2364 109),Z3724⟩,⟨Z680,Z1515,Z2745,Z3918⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),Z2211,Z3542⟩,⟨Z518,(R (R Z1389 u95 95) u123 123),(R Z2537 u97 97),Z3789⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,(R u56 Z2875 56),(R Z3940 u79 79)⟩,⟨(R Z966 u67 67),(R u98 Z1932 98),(R u61 Z3187 61),Z4027⟩⟩,⟨⟨⟨Z322,Z4166,Z322,Z322⟩,Z1216,Z2241,Z3618⟩,⟨Z565,Z1411,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z790,(R u34 Z1720 34),Z2946,Z3960⟩,⟨(R u82 Z1010 82),(R u56 Z2017 56),(R u128 (R u127 Z3297 127) 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4070 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1027,(R u56 Z2028 56),Z3321⟩,⟨(R (R (R Z352 u67 67) u79 79) u103 103),(R Z1234 u120 120),Z2258,Z3635⟩,⟨Z594,Z1424,(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z796,(R u98 Z1737 98),(R (R Z2960 u123 123) u125 125),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,(R u18 Z1083 18),Z2106,Z3420⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3684⟩,⟨Z620,(R u93 Z1481 93),(R u61 Z2705 61),Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z3001,Z3987⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3496⟩,⟨Z455,Z1341,Z2453,Z3760⟩,⟨Z713,(R u93 Z1529 93),Z2753,Z3925⟩,⟨Z924,(R u109 Z1886 109),(R u128 Z3116 128),Z4013⟩⟩,⟨⟨⟨Z308,Z4150,Z308,Z308⟩,(R u56 Z1189 56),(R (R Z2222 u111 111) u123 123),Z3572⟩,⟨Z528,Z1395,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z778,(R u128 Z1645 128),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3946⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R u128 Z3215 128),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,Z2064,Z3327⟩,⟨Z382,(R Z1260 u29 29),(R Z2270 u112 112),Z3642⟩,⟨Z605,Z1428,Z2647,Z3866⟩,⟨Z817,Z1746,Z2965,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4107 u103 103),Z194,Z194⟩,(R u82 Z1103 82),(R u34 Z2122 34),Z3445⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),Z2343,Z3703⟩,⟨(R u93 Z652 93),(R (R (R u93 Z1497 93) u95 95) u125 125),(R u61 Z2717 61),Z3907⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z3016,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z244,(R Z4135 u112 112),Z244,Z244⟩,Z1158,(R (R Z2191 u47 47) u59 59),Z3517⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3764⟩,⟨Z718,(R u93 Z1534 93),Z2778,(R Z3931 u112 112)⟩,⟨Z940,Z1905,(R u63 (R u61 Z3135 61) 63),Z4017⟩⟩,⟨⟨⟨Z315,Z4155,Z315,Z315⟩,(R u56 Z1197 56),Z2228,Z3579⟩,⟨Z541,Z1400,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z782,(R u128 Z1651 128),(R u61 Z2918 61),(R Z3952 u112 112)⟩,⟨(R u82 Z997 82),(R (R Z1982 u47 47) u55 55),(R u128 Z3219 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4079 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1063 93),(R Z2089 u45 45),Z3337⟩,⟨Z399,(R u93 Z1268 93),(R u109 Z2307 109),Z3651⟩,⟨Z612,Z1436,(R u56 Z2664 56),Z3874⟩,⟨Z830,Z1763,Z2977,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4112 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u34 Z2134 34),Z3464⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),(R u109 Z2361 109),Z3719⟩,⟨(R u109 (R u93 Z664 93) 109),Z1512,Z2732,Z3915⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z276,(R Z4140 u112 112),Z276,Z276⟩,(R (R Z1177 u95 95) u119 119),Z2198,Z3536⟩,⟨Z512,Z1375,Z2512,Z3774⟩,⟨Z723,Z1540,(R Z2802 u120 120),Z3937⟩,⟨Z952,(R u34 Z1922 34),(R u61 Z3183 61),Z4023⟩⟩,⟨⟨⟨Z319,Z4160,Z319,Z319⟩,Z1211,Z2235,Z3615⟩,⟨(R (R Z559 u67 67) u79 79),Z1404,Z2598,Z3830⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z3956⟩,⟨(R u82 Z1007 82),Z2013,(R Z3228 u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,(R u109 Z2096 109),Z3385⟩,⟨Z403,(R u93 Z1280 93),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3670⟩,⟨Z616,Z1442,Z2682,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z1770,Z2994,Z3981⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4117,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,(R u98 Z2152 98),Z3489⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),(R u109 Z2365 109),Z3745⟩,⟨Z692,Z1516,(R (R Z2747 u119 119) u125 125),(R Z3919 u79 79)⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),(R u128 Z3108 128),Z4007⟩⟩,⟨⟨⟨Z288,Z4144,Z288,Z288⟩,Z1182,(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨Z519,(R (R Z1390 u95 95) u123 123),(R Z2538 u97 97),Z3791⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u56 Z2878 56),Z3941⟩,⟨(R Z967 u67 67),(R u98 Z1936 98),Z3194,Z4028⟩⟩,⟨⟨⟨Z323,Z4167,Z323,Z323⟩,Z1222,Z2242,Z3619⟩,⟨Z572,Z1412,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z791,(R u34 Z1723 34),Z2947,(R Z3961 u79 79)⟩,⟨(R u82 Z1011 82),(R u56 Z2019 56),(R u128 (R (R Z3316 u112 112) u120 120) 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4071,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1048 u29 29),(R u56 Z2031 56),Z3323⟩,⟨Z353,Z1235,Z2259,Z3637⟩,⟨Z595,Z1425,(R (R Z2642 u119 119) u123 123),Z3862⟩,⟨Z797,(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z187,(R Z4103 u103 103),Z187,Z187⟩,(R u18 Z1087 18),(R u109 Z2109 109),Z3434⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),Z2329,Z3686⟩,⟨(R (R Z643 u29 29) u45 45),(R u93 Z1490 93),Z2706,Z3903⟩,⟨(R u18 Z894 18),(R u34 Z1810 34),Z3012,Z3988⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3498⟩,⟨(R Z483 u2 2),Z1349,(R (R Z2456 u47 47) u64 64),Z3761⟩,⟨Z714,(R u93 Z1530 93),(R u56 Z2756 56),Z3926⟩,⟨Z934,(R u109 Z1887 109),(R Z3121 u123 123),Z4014⟩⟩,⟨⟨⟨Z309,Z4151,Z309,Z309⟩,Z1190,Z2223,Z3575⟩,⟨Z529,Z1397,(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z779,(R u128 Z1647 128),(R (R u56 Z2885 56) u64 64),Z3947⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),(R u128 Z3216 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1057 93),Z2067,Z3328⟩,⟨Z389,(R u93 Z1262 93),(R Z2272 u112 112),Z3644⟩,⟨Z606,Z1429,(R u56 Z2652 56),Z3868⟩,⟨Z820,Z1751,Z2966,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4108 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R u34 Z2125 34),Z3452⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2344,Z3704⟩,⟨(R u109 Z653 109),(R (R u93 Z1498 93) u125 125),(R u61 Z2718 61),(R Z3909 u112 112)⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z3017,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z255,(R Z4136 u112 112),Z255,Z255⟩,Z1161,(R (R Z2193 u47 47) u59 59),Z3521⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),Z2488,Z3765⟩,⟨Z719,(R u93 Z1535 93),Z2787,Z3933⟩,⟨Z941,(R u34 Z1910 34),(R u61 (R (R Z3149 u29 29) u45 45) 61),Z4019⟩⟩,⟨⟨⟨Z316,Z4156,Z316,Z316⟩,(R u56 Z1200 56),Z2229,Z3602⟩,⟨Z542,Z1401,(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z783,(R u128 Z1652 128),(R u61 Z2919 61),Z3953⟩,⟨(R u82 Z998 82),(R (R Z1983 u47 47) u55 55),Z3220,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1064 93),(R u109 Z2091 109),Z3339⟩,⟨Z400,(R u93 Z1273 93),(R u109 Z2309 109),Z3661⟩,⟨Z613,Z1437,(R u56 Z2665 56),Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,Z2978,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4113 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3465⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R u109 Z2362 109),Z3721⟩,⟨Z671,Z1513,Z2733,Z3916⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z281,Z4141,Z281,Z281⟩,(R (R Z1179 u95 95) u119 119),Z2200,Z3539⟩,⟨Z513,Z1381,Z2513,Z3784⟩,⟨Z729,Z1552,(R Z2805 u120 120),Z3938⟩,⟨Z961,(R u34 Z1923 34),(R u61 Z3185 61),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z320,Z4161,Z320,Z320⟩,Z1213,Z2236,Z3616⟩,⟨(R (R Z560 u67 67) u79 79),Z1406,Z2604,Z3831⟩,⟨Z787,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z3958⟩,⟨(R u82 Z1008 82),(R u56 Z2014 56),(R u128 (R u127 Z3291 127) 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u109 Z2097 109),Z3388⟩,⟨Z404,Z1285,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3672⟩,⟨Z617,Z1444,Z2693,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,Z2995,Z3982⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R u98 Z2154 98),Z3491⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),(R Z2381 u112 112),Z3756⟩,⟨Z702,(R Z1525 u29 29),(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,(R u128 Z3110 128),Z4008⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4147,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1184,(R (R Z2219 u111 111) u123 123),Z3559⟩,⟨Z522,(R (R Z1392 u95 95) u123 123),(R Z2539 u97 97),Z3792⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3942⟩,⟨Z970,(R u98 Z1937 98),Z3197,Z4029⟩⟩,⟨⟨Z329,Z1225,Z2252,Z3620⟩,⟨Z588,Z1413,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),Z2948,(R Z3962 u79 79)⟩,⟨(R u82 Z1012 82),Z2020,Z3317,Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
