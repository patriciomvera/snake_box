import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 90119) (lf 133603213631667) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 82209907429036952849072140) (lf 1548349) (lf 1657386792259289136) (lf 10469769244)) (node (lf 102814874558611) (lf 1663051) (lf 68727329366109) (lf 105565599039546)) (node (lf 1324114368157466630) (lf 7852499029) (lf 3522871) (lf 133056342933606))) (node (node (lf 9597689991) (lf 31339772796951) (lf 127558852821190) (lf 3375485)) (node (lf 5570256915) (lf 35738222010417) (lf 134706483585203) (lf 786462)) (node (lf 103914654638235) (lf 14027432139) (lf 3285391) (lf 12885729344)) (node (lf 1450121) (lf 1540278906820018198) (lf 3342661) (lf 1450121))) (node (node (lf 1812062219) (lf 66524279136309) (lf 136905372803273) (lf 9664503824)) (node (lf 17044108140563) (lf 1679561) (lf 136355885498580) (lf 15704342563)) (node (lf 18144022470681) (lf 1712209) (lf 3424537) (lf 704590)) (node (lf 4094042157) (lf 1810643) (lf 3359063) (lf 4094042157))) (node (node (lf 112160656171146) (lf 136902151184537) (lf 68727060930637) (lf 10201251864)) (node (lf 84628054144109948558278664) (lf 4899528713) (lf 136905573990584) (lf 16241770610)) (node (lf 53330676293657) (lf 131955422724240) (lf 3260709) (lf 16912449622)) (node (lf 12953460911) (lf 12839492372788570325020) (lf 3309923) (lf 12953460911)))) (node (node (node (lf 1204359) (lf 133053390700723) (lf 16242262243) (lf 3309941)) (node (lf 114909770817679) (lf 68723839311931) (lf 132506990543024) (lf 131951865233436)) (node (lf 12550643867) (lf 15772262603) (lf 139104664527069) (lf 12483035194)) (node (lf 12282290311) (lf 16443416787) (lf 3375425) (lf 133056611369066))) (node (node (lf 13355835527) (lf 1396146674501730326) (lf 127008761233574) (lf 83572547584016)) (node (lf 10403111059) (lf 1441187618644951072) (lf 134156727763122) (lf 16107044894)) (node (lf 121508719763613) (lf 14832771277) (lf 3449251) (lf 133053792796736)) (node (lf 1908873) (lf 53332287348809) (lf 3244363) (lf 1908873))) (node (node (lf 80396297311661228071944203) (lf 35737953542169) (lf 1925227) (lf 133050571571216)) (node (lf 47832447000599) (lf 1630279) (lf 66528306077785) (lf 16912449571)) (node (lf 18144022437905) (lf 62128917192783) (lf 3277083) (lf 15704342606)) (node (lf 97318524477583) (lf 14832787611) (lf 3539287) (lf 97318524477583))) (node (node (lf 43431850270727) (lf 4094124075) (lf 139104396091627) (lf 131951596797976)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 1024107) (lf 105565330604086)) (node (lf 106113677893777) (lf 63227757748243) (lf 3211559) (lf 16107044960)) (node (lf 132504104607919) (lf 14832738461) (lf 3457383) (lf 132504104607919)))) (node (node (node (lf 1006706695) (lf 4094074931) (lf 1892455) (lf 3424633)) (node (lf 7674638256168252850316) (lf 106115557187741) (lf 7852679251) (lf 286750)) (node (lf 1286173) (lf 1679437) (lf 139104597410012) (lf 131953878499386)) (node (lf 127005875364007) (lf 16443482325) (lf 3506497) (lf 136355548954736))) (node (node (lf 1188989885655097350) (lf 101717107859607) (lf 13282160193960349040712) (lf 11678122000)) (node (lf 14161240211) (lf 106115221553312) (lf 68727597867093) (lf 1425443)) (node (lf 8117414157133615939724) (lf 8707854109071898132620) (lf 3383707) (lf 704579)) (node (lf 102816082649227) (lf 66526426882073) (lf 3359055) (lf 102816082649227))) (node (node (lf 10403045515) (lf 12953526455) (lf 130307900334251) (lf 10200793112)) (node (lf 30238650327047) (lf 47834057990151) (lf 1693419988130267192) (lf 1425475)) (node (lf 53328528793617) (lf 53331750395921) (lf 3408159) (lf 16912449614)) (node (lf 96768768688270) (lf 1663131) (lf 3408225) (lf 96768768688270))) (node (node (lf 9961376916589078724614) (lf 103916399648939) (lf 131957302051020) (lf 10469228572)) (node (lf 7969822190145161560200) (lf 14564270279) (lf 876603) (lf 12214599734)) (node (lf 352291) (lf 133055135768722) (lf 3309873) (lf 15435874405)) (node (lf 16174686353) (lf 1135028616360984732) (lf 3244397) (lf 16174686353)))) (node (node (node (lf 2617368583) (lf 7852204085) (lf 1612345848116068390) (lf 3539321)) (node (lf 3422724115) (lf 105565801365660) (lf 7718199347) (lf 12885426206)) (node (lf 51131384569883) (lf 7315529805) (lf 3162371) (lf 12885450816)) (node (lf 1515687) (lf 48934106587159) (lf 3195205) (lf 138555109113976))) (node (node (lf 1138699) (lf 101167352037526) (lf 16175145191) (lf 9664225296)) (node (lf 10182981059645284720658) (lf 811075) (lf 136905641320661) (lf 639011)) (node (lf 1288047087694594070) (lf 1504246261309063238) (lf 3457297) (lf 16107044931)) (node (lf 102266259726474) (lf 136903762026649) (lf 3539279) (lf 102266259726474))) (node (node (lf 13624500363) (lf 16711622839) (lf 129758144512170) (lf 102264782405656)) (node (lf 100615582834823) (lf 13423403142) (lf 136905641107641) (lf 1425509)) (node (lf 35736342732817) (lf 132505178579089) (lf 3522847) (lf 15704342614)) (node (lf 35737416605713) (lf 53332555767837) (lf 3514795) (lf 35737416605713))) (node (node (lf 95667109314694) (lf 103366643826858) (lf 62129454063665) (lf 102265050841116)) (node (lf 32437673631771) (lf 15638077641) (lf 8389566525) (lf 131953610063926)) (node (lf 1315106070263595042) (lf 7852433491) (lf 3359031) (lf 16643981413)) (node (lf 32439284424723) (lf 1585320401323098144) (lf 3457393) (lf 32439284424723))))) (node (node (node (node (lf 155655) (lf 133602945163411) (lf 133606435250403) (lf 3178869)) (node (lf 82209907429036952849072136) (lf 35738222026805) (lf 132507057856689) (lf 10469810204)) (node (lf 10537361555) (lf 43435877294091) (lf 68727329235005) (lf 12482797626)) (node (lf 12282355879) (lf 6241820693) (lf 3359035) (lf 136354877866086))) (node (node (lf 13355786375) (lf 30239992635415) (lf 127558852821158) (lf 3391869)) (node (lf 5570453523) (lf 1441187618913452080) (lf 133605898215603) (lf 827422)) (node (lf 103914386186389) (lf 14832738507) (lf 3293443) (lf 126456722931776)) (node (lf 1908913) (lf 1777753) (lf 3162439) (lf 1908913))) (node (node (lf 2885804043) (lf 35737953558553) (lf 16712081641) (lf 126453501706256)) (node (lf 17044108140551) (lf 1745097) (lf 138554908754132) (lf 16107044899)) (node (lf 18144022470673) (lf 53331750412365) (lf 3490073) (lf 786510)) (node (lf 3288702989) (lf 1810635) (lf 3424599) (lf 3288702989))) (node (node (lf 1171471) (lf 16711622809) (lf 68727060930605) (lf 10201333784)) (node (lf 84628054252200188107210772) (lf 5973352521) (lf 136904768684216) (lf 16644423800)) (node (lf 53330676293649) (lf 1728595) (lf 3309861) (lf 827488)) (node (lf 11879702673) (lf 16980353237) (lf 3342691) (lf 11879702673)))) (node (node (node (lf 1204363) (lf 133053122240658) (lf 827491) (lf 3342709)) (node (lf 6493974569610265067656) (lf 35738221977629) (lf 132506722107568) (lf 133051376877596)) (node (lf 12550627475) (lf 13758980235) (lf 139104664527037) (lf 12483076154)) (node (lf 15503646887) (lf 14832836821) (lf 3408193) (lf 136355146301546))) (node (node (lf 11208417415) (lf 1396146124410372118) (lf 1908841) (lf 85771570872336)) (node (lf 12013723795) (lf 106115490054320) (lf 133605831098546) (lf 16241279006)) (node (lf 121508719730837) (lf 15906513101) (lf 3482023) (lf 136352327729216)) (node (lf 1044936280432230536) (lf 66526963769431) (lf 3293515) (lf 1044936280432230536))) (node (node (lf 9597722763) (lf 66524816023605) (lf 7315742795) (lf 136349106503696)) (node (lf 30238650327059) (lf 47834058006599) (lf 66528306077753) (lf 12215238710)) (node (lf 35736342749209) (lf 53331750412305) (lf 3326235) (lf 16107044942)) (node (lf 96218744414351) (lf 14832722075) (lf 3244381) (lf 96218744414351))) (node (node (lf 43432789811215) (lf 4094124059) (lf 132507057873101) (lf 133051108442136)) (node (lf 7969822190145161576596) (lf 5973286921) (lf 1024059) (lf 12214362166)) (node (lf 106113677861009) (lf 12470512450370236071954) (lf 3309863) (lf 16241279072)) (node (lf 132503030849681) (lf 16980353181) (lf 3506535) (lf 132503030849681)))) (node (node (node (lf 2617319431) (lf 3557187605) (lf 57731273252903) (lf 3449251)) (node (lf 7674638256168252850312) (lf 139101174472891) (lf 7852679219) (lf 1425438)) (node (lf 33537051025429) (lf 6241755211) (lf 139104597409980) (lf 133053390143546)) (node (lf 127005338427527) (lf 14832803989) (lf 3522881) (lf 138554572243056))) (node (node (lf 10268778631) (lf 100617327796375) (lf 13282196222757368004680) (lf 100065222246416)) (node (lf 14161436819) (lf 581699) (lf 68727597867061) (lf 12214255651)) (node (lf 8117414155484147122316) (lf 44535523139655) (lf 3211529) (lf 786499)) (node (lf 129205167055019) (lf 66526963769429) (lf 3440975) (lf 129205167055019))) (node (node (lf 11476787339) (lf 106115288719513) (lf 130307900137643) (lf 10200834072)) (node (lf 47830836371463) (lf 56630151012359) (lf 1693419988130136120) (lf 1425486)) (node (lf 53330676293663) (lf 62128917192777) (lf 3440927) (lf 786518)) (node (lf 96768768655502) (lf 120960373571738) (lf 3440993) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 103916399648923) (lf 138554371817676) (lf 10469269532)) (node (lf 1269787) (lf 15638012103) (lf 1702428836518248506) (lf 12214640694)) (node (lf 417827) (lf 1744981) (lf 3277107) (lf 15704342629)) (node (lf 132504104607889) (lf 53332555800657) (lf 3285391) (lf 132504104607889)))) (node (node (node (lf 4764852231) (lf 4094074901) (lf 1612345298024710182) (lf 3187075)) (node (lf 1812127763) (lf 138551150198940) (lf 13651113095330339110962) (lf 548894)) (node (lf 85835946946058649289785356) (lf 7315628109) (lf 3187075) (lf 12885540928)) (node (lf 1368201) (lf 1540279456911474758) (lf 3227973) (lf 1368201))) (node (node (lf 1006739467) (lf 100617260679318) (lf 136904835915977) (lf 9664315408)) (node (lf 86321931657363) (lf 696393) (lf 139104664576213) (lf 704547)) (node (lf 1288047087694594062) (lf 1504246261309063182) (lf 3522833) (lf 16241279043)) (node (lf 128654538793098) (lf 136903761928345) (lf 3162451) (lf 128654538793098))) (node (node (lf 42334217674763) (lf 136901614297241) (lf 129758144315562) (lf 105563317338136)) (node (lf 83573018345606) (lf 1646665) (lf 136904835801273) (lf 15436464230)) (node (lf 53328528777233) (lf 132505178546321) (lf 3178789) (lf 16107044950)) (node (lf 62126769446957) (lf 68725987057741) (lf 3539297) (lf 62126769446957))) (node (node (lf 1187857) (lf 103366643826842) (lf 1657386792527921232) (lf 105563585773596)) (node (lf 32437673615379) (lf 14027399305) (lf 8389501021) (lf 133053121708086)) (node (lf 1368103) (lf 6241853525) (lf 3424567) (lf 16912449637)) (node (lf 63225878470707) (lf 1585320401323032608) (lf 3482023) (lf 63225878470707))))) (node (node (node (node (lf 9518817198302440800262) (lf 133603213598867) (lf 15705358563) (lf 3195253)) (node (lf 114908697059469) (lf 35738222026797) (lf 132506990739664) (lf 126454307012636)) (node (lf 102814874558603) (lf 58829174300683) (lf 68726792364093) (lf 12482887738)) (node (lf 11745419399) (lf 7852433429) (lf 3391803) (lf 138553901154406))) (node (node (lf 10134610055) (lf 1396146674501828646) (lf 1044962122311188646) (lf 3416479)) (node (lf 10403094675) (lf 1441187618913452064) (lf 134156727894226) (lf 15435874334)) (node (lf 103914386186381) (lf 15906480331) (lf 3326211) (lf 128655746220096)) (node (lf 1515657) (lf 53332287348821) (lf 3211591) (lf 1515657))) (node (node (lf 5033287691) (lf 66524816023607) (lf 16175145161) (lf 128652524994576)) (node (lf 30238650343447) (lf 1745101) (lf 138555110105300) (lf 16241279011)) (node (lf 35736342749213) (lf 62127843434573) (lf 3522841) (lf 827470)) (node (lf 7315267629) (lf 1810587) (lf 3473751) (lf 7315267629))) (node (node (lf 17043571204107) (lf 1531963) (lf 62129722466349) (lf 126454038577176)) (node (lf 84628054252200188107210760) (lf 7047094345) (lf 1121530463204868280) (lf 16912859260)) (node (lf 88521223381137) (lf 63227757764691) (lf 3326245) (lf 15435874400)) (node (lf 16174686383) (lf 14832803997) (lf 3359079) (lf 16174686383)))) (node (node (node (lf 9799024774) (lf 133053390676114) (lf 860261) (lf 3252619)) (node (lf 7674566190327676371080) (lf 35738221912093) (lf 1990771) (lf 136349911810076)) (node (lf 12550627467) (lf 15772246155) (lf 139104664395965) (lf 126456320278586)) (node (lf 15503515783) (lf 16443449557) (lf 3440961) (lf 138554169589866))) (node (node (lf 13355901063) (lf 101717107957927) (lf 66528037642343) (lf 9663922192)) (node (lf 14161207443) (lf 106115490054304) (lf 2007157) (lf 16643981342)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 3514795) (lf 138551351017536)) (node (lf 1400875) (lf 53332287348761) (lf 3342667) (lf 1400875))) (node (node (lf 11476770955) (lf 66524279119897) (lf 7181459531) (lf 138548129792016)) (node (lf 47830836371475) (lf 56630151028807) (lf 66527500640313) (lf 12483674170)) (node (lf 53328528793625) (lf 62127843434513) (lf 3391773) (lf 16241279054)) (node (lf 792729753094504590) (lf 1728715) (lf 3318163) (lf 792729753094504590))) (node (node (lf 43432789794827) (lf 3959840795) (lf 139104127639757) (lf 136349643374616)) (node (lf 7969822186296669536392) (lf 7047028745) (lf 942187) (lf 12214452278)) (node (lf 105563922071696) (lf 16309199059) (lf 3326247) (lf 16643981408)) (node (lf 12953460881) (lf 139103053717661) (lf 3211625) (lf 12953460881)))) (node (node (node (lf 4764803079) (lf 7852171315) (lf 1612345848116297798) (lf 3473785)) (node (lf 1204243) (lf 139100906021021) (lf 64329148424243) (lf 12214255646)) (node (lf 51129237069845) (lf 7315497035) (lf 139104597278908) (lf 136351925076026)) (node (lf 127005875298439) (lf 16443416725) (lf 3547567) (lf 136355683172466))) (node (node (lf 10268844169) (lf 101167352135846) (lf 136905372803303) (lf 102264245534736)) (node (lf 29139004497941) (lf 614467) (lf 112434676543674628493180980) (lf 12482723875)) (node (lf 17044242358287) (lf 44535523106831) (lf 3391755) (lf 15435874371)) (node (lf 129204361715851) (lf 66526963769417) (lf 3457359) (lf 129204361715851))) (node (node (lf 13624270987) (lf 136902151184567) (lf 129207851638955) (lf 11678187544)) (node (lf 47832447049751) (lf 98531217821732469624815622) (lf 1693419987324829752) (lf 1425494)) (node (lf 35736342732825) (lf 53331750363153) (lf 3473695) (lf 827478)) (node (lf 96218677297294) (lf 1810525) (lf 3473761) (lf 96218677297294))) (node (node (lf 96216999387271) (lf 103916399583387) (lf 138554573168844) (lf 11678220316)) (node (lf 17044376608787) (lf 13490512009) (lf 2072701) (lf 126456051843126)) (node (lf 811043) (lf 5973385299) (lf 3309875) (lf 16107044965)) (node (lf 1466419) (lf 53332555800609) (lf 3375473) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 128108608643239) (lf 3219847)) (node (lf 5570224147) (lf 138551351550108) (lf 134706483716307) (lf 639006)) (node (lf 85837127663781805736280084) (lf 6241755149) (lf 3227907) (lf 12885606464)) (node (lf 1908903) (lf 1540279456911474710) (lf 3260741) (lf 1908903))) (node (node (lf 1812045835) (lf 1515577) (lf 16712016103) (lf 9664380944)) (node (lf 116558702747794) (lf 696397) (lf 139104933028053) (lf 786467)) (node (lf 1288047087694561294) (lf 1504246261309030414) (lf 3178773) (lf 16643981379)) (node (lf 128655344099466) (lf 136354006204616) (lf 3277139) (lf 128655344099466))) (node (node (lf 42334217805837) (lf 12953526425) (lf 129207784521898) (lf 10201096216)) (node (lf 100065692762246) (lf 5436416071) (lf 136905574121688) (lf 15704899690)) (node (lf 53330676293661) (lf 114912656949392) (lf 3195173) (lf 16241279062)) (node (lf 62126769446929) (lf 53332555702301) (lf 3162467) (lf 62126769446929))) (node (node (lf 26940249612303) (lf 103366643761306) (lf 1657386792527921200) (lf 10469621788)) (node (lf 32437673615371) (lf 15638143177) (lf 8389500989) (lf 136351656640566)) (node (lf 56628540137479) (lf 7852466261) (lf 3473719) (lf 128658296356966)) (node (lf 92487031319405306755432466) (lf 1585320401054597152) (lf 3506545) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1138823) (lf 102266796662930) (lf 16242229475) (lf 3277173)) (node (lf 88520417992841) (lf 35738222026781) (lf 132506990739632) (lf 128653330300956)) (node (lf 10537361547) (lf 12175328511995280900106) (lf 14020088509751603462204) (lf 12482953274)) (node (lf 15503581351) (lf 14564368595) (lf 3350935) (lf 131957099724906))) (node (node (lf 11208351879) (lf 1396146674501828630) (lf 127558852591782) (lf 3383707)) (node (lf 12013707411) (lf 1441187618913386528) (lf 134156727894194) (lf 15704342558)) (node (lf 121506840682645) (lf 13758980237) (lf 3350935) (lf 131954281152576)) (node (lf 1908921) (lf 66526426882133) (lf 3162443) (lf 1908921))) (node (node (lf 5033385995) (lf 66524279136281) (lf 16712016073) (lf 131951059927056)) (node (lf 47830836387863) (lf 14228750536) (lf 2039929) (lf 16643981347)) (node (lf 53328528793629) (lf 53331750412361) (lf 3244315) (lf 15435874382)) (node (lf 97318524510351) (lf 14832787659) (lf 3490135) (lf 97318524510351))) (node (node (lf 17043571204103) (lf 4094124083) (lf 110016824868412175078228012) (lf 128653061865496)) (node (lf 6789122479188201341064) (lf 5436416009) (lf 1024115) (lf 102266795671606)) (node (lf 106113677893785) (lf 47834460741651) (lf 3162407) (lf 15704342624)) (node (lf 106114751783057) (lf 16980353229) (lf 3424615) (lf 106114751783057)))) (node (node (node (lf 1105927) (lf 3825639475) (lf 958565) (lf 3375481)) (node (lf 7674638247921714299016) (lf 68723839311901) (lf 7852679267) (lf 138548935098396)) (node (lf 837755303000948874) (lf 128656552321162) (lf 139104127525053) (lf 128655343566906)) (node (lf 100617059360903) (lf 14564368533) (lf 3473729) (lf 133057014022256))) (node (node (lf 13356032135) (lf 101717107957911) (lf 62129454243913) (lf 9663963152)) (node (lf 12013756563) (lf 106115489988768) (lf 68727597867123) (lf 16912449566)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 3547567) (lf 639043)) (node (lf 10994736873683535806474) (lf 66526426882121) (lf 3391821) (lf 10994736873683535806474))) (node (node (lf 13624254603) (lf 66524816023577) (lf 130307900334283) (lf 85772107743256)) (node (lf 47832446984211) (lf 56630687948871) (lf 1693419988130267224) (lf 12886327360)) (node (lf 35736342749201) (lf 62128917192781) (lf 3359007) (lf 16643981390)) (node (lf 96768768688294) (lf 1728667) (lf 3375457) (lf 96768768688294))) (node (node (lf 43432789794823) (lf 11584825526706189451290) (lf 139104396091597) (lf 138548666662936)) (node (lf 7969822190145161576584) (lf 14027399367) (lf 942139) (lf 12214517814)) (node (lf 319523) (lf 16309182611) (lf 3309867) (lf 16912449632)) (node (lf 16174817457) (lf 139103053652125) (lf 3309929) (lf 16174817457)))) (node (node (node (lf 1543626759) (lf 4094107701) (lf 1612345848116297766) (lf 3506553)) (node (lf 1812111379) (lf 139101174472861) (lf 7718330451) (lf 12482723870)) (node (lf 33537051025421) (lf 6241787981) (lf 139104060407996) (lf 138550948364346)) (node (lf 1450151) (lf 9003002018649834406036) (lf 3178821) (lf 138554706460786))) (node (node (lf 13490135177) (lf 101167352135830) (lf 132506789404873) (lf 105562780467216)) (node (lf 46731190542357) (lf 680003) (lf 139104933028083) (lf 12885426211)) (node (lf 10551681742394114621454) (lf 43435743043599) (lf 3293455) (lf 15704342595)) (node (lf 129205167022219) (lf 66526963769369) (lf 3490127) (lf 129205167022219))) (node (node (lf 11476885643) (lf 12416639129) (lf 129758144512202) (lf 100065759117336)) (node (lf 100615582834835) (lf 127007083520135) (lf 136905641238745) (lf 1425504)) (node (lf 53328528777241) (lf 62128917192721) (lf 3490079) (lf 15435874390)) (node (lf 1450033) (lf 68725987057749) (lf 3490145) (lf 1450033))) (node (node (lf 79174434898054) (lf 102816351084699) (lf 1974385) (lf 100066027552796)) (node (lf 17044376608779) (lf 14564335817) (lf 8389566557) (lf 128655075131446)) (node (lf 434221) (lf 6241820755) (lf 3326259) (lf 16241279077)) (node (lf 32439284441139) (lf 1585320401323098192) (lf 3408241) (lf 32439284441139)))) (node (node (node (lf 4765048839) (lf 1499191) (lf 127008828350631) (lf 3342715)) (node (lf 3422773267) (lf 1581121) (lf 134706483716275) (lf 704542)) (node (lf 85837127663781805736280076) (lf 100344827939109294114947084) (lf 3260675) (lf 12885688384)) (node (lf 1515697) (lf 1540279456911376406) (lf 3293509) (lf 1515697))) (node (node (lf 2885787659) (lf 35737953558581) (lf 15638257865) (lf 9664462864)) (node (lf 1237015) (lf 11953940565911115726914) (lf 138555110105330) (lf 15435874339)) (node (lf 1318945) (lf 1504245711217672206) (lf 3375385) (lf 16912449603)) (node (lf 3020251149) (lf 119311240331416) (lf 3342675) (lf 3020251149))) (node (node (lf 112159850864778) (lf 16711688377) (lf 1941613) (lf 10201186328)) (node (lf 1253401) (lf 7047028807) (lf 136905574121656) (lf 16107552880)) (node (lf 53328528744465) (lf 131955422757008) (lf 3227941) (lf 16643981398)) (node (lf 1369129474381414416) (lf 68725987057693) (lf 3228003) (lf 1369129474381414416))) (node (node (lf 82209907356971112272592904) (lf 102816283967642) (lf 1657386792527724592) (lf 10469687324)) (node (lf 10404224881745549475850) (lf 14564270217) (lf 8389369917) (lf 138550679928886)) (node (lf 1324087979878400006) (lf 5973385237) (lf 3506487) (lf 131956831289446)) (node (lf 102816619585683) (lf 1859683) (lf 3539313) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6e31881dd0d9d 0xb1a3cec3490671 0x189c2f2479f85ee 0x153e313854e8f43) (w 0x1e9609c87a38b12 0x1e9e3b2842d0ed9 0x164a3d4c7a3054d 0x14b42c845938a5e)) (q (w 0x9ea3d5c5570552 0x184c30847ad81e6 0x13443d8c58d0f5f 0x134c29786188f67) (w 0x100c21047b58ab2 0x1ee630985d28f6f 0x1eee1fe86118c22 0x54c1fe47bd89a6))) (q (q (w 0x1f0621684ce8f7f 0x183a3e1c54f0b9d 0x189c2e747c58c4e 0x10543d0860e8f8f) (w 0x160a3e4c42d0f82 0xd5c31645838c4e 0x14ac2f447cb8d52 0x8ec0cc82368f9b)) (q (w 0x1f463e285788f9f 0x17d23e9c3210f3d 0x14b430b47d58c4e 0x1f662e783fc8faf) (w 0x17c2297c52f0ab1 0x119c2af85598c1a 0x15642cd455f82f2 0x752233c2bf08ce)))) (q (q (q (w 0x63c11c45598366 0x127422b45f181b2 0x1f76079827c8fb7 0x1f7e34981b30d2d) (w 0x18fa3f0c0d7046d 0x12023f1c153029e 0x17d415483fd099a 0x32266c5890b9e)) (q (w 0x91411247e5840a 0x11ec3ea85e48fcf 0x74402a845a8fd3 0x1eb614087ac8fd7) (w 0x1fb60a680c50279 0x4c23f7c4690909 0x64421147f1852e 0x1fd625b84a88fe7))) (q (q (w 0x4f23fbc46908ad 0x1fee15387f98f46 0x1ff639682910e2d 0x1ff414b82950e01) (w 0x1ffe22084dc8ffb 0x175a400c25701cd 0x20162c888038bb2 0x16da403c5fb0b69)) (q (w 0x14a42bd45b78bb2 0x15ee3e183fa8a53 0x202608181070019 0x16822c2c6250b09) (w 0x6440e7480b8a4e 0x203e3138578901b 0x134a408c7d10451 0x1ec426947d78fae))))) (q (q (q (q (w 0x205640785889027 0x170a40bc52d0afd 0x206e2a988198c26 0x189c2e0481d873e) (w 0x154a410c60f103f 0x205c11548238a52 0x2a406e48258aae 0x1f5e3eb85c6904f)) (q (w 0xe7c414c8190b65 0x9143af482b867a 0x8ea416c71d0dde 0xf9c163482f8322) (w 0x1bbc1d586fc9063 0x207c2e748338de2 0x188e3128622906b 0x1db2296c52d0aad))) (q (q (w 0x155e378871f048a 0x15ca09bc81d026d 0x14862b081fd0a42 0x159241bc597057d) (w 0x752293c1790a4e 0x12dc270456580a2 0x20ee0ce84e29073 0x9e241ec29304f5)) (q (w 0xa9a41fc27b00ae 0x6cc0e74841900a 0x21160d9845a9087 0x129a423c1e90555) (w 0x189c2d84849896e 0xcf4426c5cf1097 0x1e1421a8792909f 0x214e25b84dc90a3)))) (q (q (q (w 0x109a42ac8070aa9 0x2f242bc1870872 0x4f2095c3930256 0x6442134859903a) (w 0x21760c881d490b7 0x13ac35582010d2d 0x1c4a42fc6af09ce 0x4f2430c68b050e)) (q (w 0x159413e48638f56 0x20ac38d45658362 0x6c40e8482b8e3a 0x1a9407c868490cb) (w 0x7fc11b46858e1a 0xbf4245486781ae 0x14ac2fc486985ee 0x1b541d586e290d7))) (q (q (w 0x1806313860090db 0x156c437c61b0a31 0x1342438c179000a 0xedc26948738856) (w 0x21de140827a90eb 0x121c7c38f0179 0x89a28cc51b0a32 0x135228dc5310af2)) (q (w 0x752298c2290fa2 0xa041524879837a 0x90c122866c90f7 0x1b2c12286ce90fb) (w 0x220612384d290ff 0x21d2441c3ff08ad 0x220c20a4875848e 0x221622f84589107)))))) (q (q (q (q (q (w 0x221e029805508b9 0x1162444c42d09a9 0x1f542d8488b88d2 0x14ae295858e8fab) (w 0x742446c4ad0a21 0x14ac2fc488f8366 0x12b414085148a57 0x224623485108bf3)) (q (w 0x20c2449c2450d31 0x2054113483187c6 0x145244bc2a5112b 0x65c0e84899895a) (w 0x22760f181d29137 0x16ea44fc3910a2d 0x22862cb85bb8c36 0x169a451c42b0829))) (q (q (w 0x10ac26a45a78c36 0x21ee43d827a914b 0x1b7a453c2930a29 0x91c39548a98f36) (w 0x179e30985e69157 0x16c2408c81109a1 0x68c24447c58f8a 0xbfc16348ad890a)) (q (w 0xec426942ff871a 0x13740d384e0915f 0x22ce0d184e29163 0x165a45ac529044d) (w 0x21be15f800510de 0xab245bc50d0989 0x129a45cc2af033e 0x80411d48bb87fe)))) (q (q (q (w 0x22fe100827e917b 0xb62460c38d0a21 0x21041fc48c385e2 0x23161ab83fc9083) (w 0xfe2463c5d90bf9 0x205415448c9875a 0x1b3c371887f044e 0x14840bc48158d96)) (q (w 0x232e10a84930a43 0x233609c881b0739 0x1294192844f08e1 0x1f0c1fc48cf8a22) (w 0x234e063813891a3 0x109a46ac2010955 0x4f246bc2f905de 0xa9246cc2271046))) (q (q (w 0x204c15248db851e 0x237619684729027 0x129421584ad099d 0x7bc24348df8842) (w 0x238e41a83fc91c3 0x59c15648e5873e 0x75c215848a91cf 0x23a612782a909aa)) (q (w 0xff2475c059061d 0x23b609d87c38f86 0x4e2477c06b0696 0x1eec26a48f181f2) (w 0x20723ddc42d076e 0x23ce46980c7075a 0x115a44dc89b03a9 0x231c2eb48f588da))))) (q (q (q (q (w 0x10bc1a9847a918f 0x23e6186845c91ef 0x6dc10348fb8806 0x2c20188fb0956) (w 0xff4426833891fb 0x205e40b85c691ff 0x215409e4901844e 0x2416140827c9207)) (q (w 0x89a483c1f5044d 0x242609c88239046 0x10ac26f823d044d 0x17642bf85eb082a) (w 0x1b2c485c39f0b8e 0x32432a490d83ea 0x1b54167890d0772 0x12a41ff88b10746))) (q (q (w 0x1b6c36584b9094a 0x170c3dc83f8921b 0x35433a839f028e 0xf541f282cf10da) (w 0xf4c36a86d70d26 0x23f436d86d3121a 0x206c09e47b98d96 0x1f0c09c490f873a)) (q (w 0x244e1a4847a9223 0xee432a80c91215 0x12a40fa88b10746 0x242e36586db0972) (w 0x35448ac81d0271 0x24660798693122f 0x19d248dc14d0d25 0x202634981471012)))) (q (q (q (w 0x1b5c36a886d1232 0x1b2c36a82cf1216 0x1ee402b845d07fe 0x1ee647e86db0da6) (w 0x108a47ec1b7117d 0x24660c5890b8872 0x100c25284bb08ea 0xd1c1fe491d858a)) (q (w 0x24860f682b0923f 0x1b92491c3490dbd 0xf4c1f1892589d6 0x19d2494c6cd124f) (w 0x23f4494492b828e 0x31c488492d8f72 0x246c4798692925f 0x22c41dc86d70caa))) (q (q (w 0x1b6c16780f30972 0x5fc20d491b923a 0xe6c2e385d90bd6 0x161c2b585bf06d6) (w 0x1429185250b9a 0x1ac436880d3019a 0x3cc01c8693122a 0x21b436a86d3059e)) (q (w 0x87c1b9848d0dae 0x1b6c02b845d07fe 0x202436b4039923a 0x24b4369891b0072) (w 0x195201cc7b90daa 0xc3401c47b9829a 0x12ac228827e8073 0x1b32404c9290fca))))))) (q (q (q (q (q (q (w 0x1b94085891b89d6 0x202405784a90976 0x246a404c039001a 0x12ec37284ab0fca) (w 0xe4404844f094a 0x202614a86748073 0x18c436782551241 0x247609f815f02c2)) (q (w 0xf4c34980f311e5 0x1b4c16786d7123a 0x1954369890d0daa 0x12e445883b90716) (w 0x95c11c490d8db6 0x195448ec0d90312 0x239a496c14d1253 0x62445e49318522))) (q (q (w 0x16862d082be9267 0x8d408482510539 0xac13c827f0976 0x80449984510952) (w 0x12ec492493391aa 0x3cc4798928924b 0x24b43668693124e 0xb3c36586931266)) (q (w 0x4e2493c6d30daa 0x24a607981091256 0xf541f2892b07f1 0x24ce14b88e6925b) (w 0x195436786e504ba 0x43c0a6815309d6 0x3cc49481390d9a 0x173c2a9892d07a6)))) (q (q (q (w 0x17042e186270c26 0x249c34980d5073e 0xb3c004800710da 0x243436b86d30daa) (w 0x1b32087c6db0072 0x243625288d5124a 0x21fc1ef82910ce9 0x183c31084d30a0e)) (q (w 0xe7c14085c10c4e 0x1b2c10380d504fa 0x1a4c167886d121a 0xf4436a86d70da6) (w 0x12e425d86e30dca 0x114c25284ab095a 0x117c36d810f089e 0x242a087c0390012))) (q (q (w 0x12ec0c6c475031a 0xb142018621894a 0x15e201cc039021e 0x1fa420a410f8f8e) (w 0x3240b088e48af3 0x10b41a485788fd3 0x24362ec85c69217 0x6e2492c1b70fc9)) (q (w 0xac2493c2070016 0x164c46d492d84ba 0x16542c048db8bb6 0xe7c2fd85c48b03) (w 0x11ec46383f6926b 0x24e614087dc926f 0x11ea49dc2770371 0x1f561a4879d0faa))))) (q (q (q (q (w 0x18c249ec5810455 0x1f409f81d70122 0xb411c407d80c6 0x24d42f44091805e) (w 0x20ec05f841b0746 0x96411a823702f6 0x117402b893a926b 0x42433a493b8956)) (q (w 0x13ac0a386cd127f 0x250607980d51222 0x250436582011235 0x1b5c24f88b10746) (w 0x15e24a1c6d50d26 0x98c27189458856 0x25041d183ad0caa 0x1b8c4a189350d96))) (q (q (w 0xd2449d83ff1216 0x1b5c3698693059e 0xc9422f83d30daa 0x11b437286df065a) (w 0xe4163846b0db6 0x62c49289269277 0x10f42108423005e 0x1294255845d098a)) (q (w 0xc94236893b0806 0xcf201cc039058e 0x16cc1fe847f00fa 0x189c30985cf0bea) (w 0xd241cd85c10b86 0x138c200894480fb 0x167c2e682630bc2 0xeb41d28655057e)))) (q (q (q (w 0x35409c45c18752 0x177430d85968b87 0x4b433a4597857e 0x21b2492c13f028e) (w 0xb3c03e83a30b82 0xcac19786d30692 0x1b6435886d10622 0xd8c22f8449091a)) (q (w 0x1b5436f86db0072 0x249e1b682c68b83 0x10522e0c0390b82 0x67c11c493b885a) (w 0x17062e086d69283 0x19544a1c1f31259 0x5440a686cf0c62 0x249a4a2c13f02a6))) (q (q (w 0xe42e0894788d6 0x10a4016823a8b83 0x108c0cc84e29293 0x62c211494b887a) (w 0x166e2cd82be929b 0x253e30683a9074a 0x1f4164843d0841 0x1704201836308be)) (q (w 0xe8c4a549518072 0x1b4c195832f12a2 0xdb436a82c70dae 0x1b7c2e084030072) (w 0x108c01782d892a3 0x10a24aac42112a7 0x25662108957833a 0xcac197807d0da5)))))) (q (q (q (q (q (w 0xdb436a886d058e 0x1b7c01c836308be 0x100c4a889590592 0xe44a386d70b82) (w 0x1f625b85108073 0x17061cf883507ed 0x12040a9815103bd 0x189c2e785f507f6)) (q (w 0x10542bc85e508c6 0x98c2b884e30856 0xafc32a859f0b9a 0xe8c1d483ad074a) (w 0x1b7c36c86d10b82 0x24fc1e941df8db6 0x1b340ef83d507be 0x1b7c1a480d509d6))) (q (q (w 0x24d20efc6db059e 0x77c365891b0402 0x1b4c34983ff059e 0xc4418486d708ae) (w 0x1b6c01c86d5058e 0x15c6418807c83bf 0x77e01c81df0dca 0xb342cfc59f057d)) (q (w 0xffc2b184150b9a 0x12c425984a502f2 0x185c2f587c1095a 0xfdc23185d70bb2) (w 0x118e1a4842d126e 0x15b2258c4c50949 0x1442259c2bf1016 0x189c2e783f707aa)))) (q (q (q (w 0x10543e485e5095a 0x1b7c1a486db085a 0x1f041ea888c8baf 0x202e2e7860f07ee) (w 0xecc0e2c1c508cd 0x202c23d8481076a 0x10b436c86d10bea 0x184426744678dca)) (q (w 0x22360a383f89017 0x173c233850107ed 0x242c3e485e50c4e 0xffc1678349082a) (w 0x1b5c22b86d310da 0x1b8c21686d50612 0xe422486df03be 0x77e16383110db6))) (q (q (w 0xfea233c3590911 0x544035833b109a 0x110c242491b8696 0x17ec2aa813a926b) (w 0x1ac19e85b58b6a 0x18c40798151127f 0xd04194835907a6 0x1b4c34982cf126a)) (q (w 0x251e18486d50dae 0x22861b588a1057d 0x1ac427c84f07f9 0xeac167863102a2) (w 0x1b4c349834106b2 0x1b8c45686d50dae 0xe416381df128e 0xa9c36741df8db6))))) (q (q (q (q (w 0x1b3c0f98630928f 0x1f24a8c15302a2 0x534472495b87c6 0xee432a895d818e) (w 0x1b7c45883490746 0x228a4afc6db059e 0xd042ec84850bd6 0x5341cf88e50b8e)) (q (w 0xe8c1dc8655018e 0x228e06a82268b8f 0x13ac36682010d96 0x17a42fd857d03ea) (w 0x1384215823d082a 0xb3c4af85c709ba 0x1b5436b86d30d26 0x12a41ff895b0dca))) (q (q (w 0x1b6c01c84b9094a 0x1f143e0457d83be 0x118449b45c78f3a 0x256e1f185108bd3) (w 0x1b7a46dc8db07f1 0x17a24afc6db1276 0x118e21684630692 0x118c48585010f91)) (q (w 0x175c3724463859e 0x1ac436886df08c6 0xb3c25283ff0db2 0x144437245d78db6) (w 0x17963e385e48bd3 0x10ac4a2841507fa 0x1f1e0f886db090e 0x22b41a0835d0d26)))) (q (q (q (w 0xb3c36b886d0bae 0x1b8c36d82c50da6 0x15f425283ff0daa 0x115a2ebc03903be) (w 0x118c2e383ff0602 0x251447f4463859e 0x1a4c2e3c4570602 0x1f241ff87c68f93)) (q (w 0x22b41a0835d0d26 0x1b4c16784630dbe 0x1b6c36c86b10da2 0x12ec37286d710da) (w 0x1b8c36a85d7095a 0x15f401c81df058a 0x118e148827a83bf 0x6e22bec2cf0f39))) (q (q (w 0xc2416345d784e2 0x21b421584ce8f8f 0x189c30786e312aa 0xc04369879d0b62) (w 0x16c64ac82c90dbe 0x2552313c34107f9 0x1b5c25c85b10872 0x100c22b84a5095a)) (q (w 0x115c3e381df0072 0x77e0ef80390806 0x204a2d8c0f304fd 0x1ac09d47c9849e) (w 0x2586164833c9217 0x258e11b802b0469 0x22a24b2c0a70179 0xe4445b48a9853e)))))))) (q (q (q (q (q (q (q (w 0x5c60b881ae916f 0x12d20d7c40d0861 0xacc16a4431881e 0xc1e15a830685ab) (w 0x7f2219c40d0865 0x5bc0bf41fd82e6 0xdae15b836a82ff 0x10020c0c16f0301)) (q (w 0x103c465417582ea 0x12d61d687e88803 0x12291c5230009 0x147400245258a4a) (w 0x1628f80048a3b 0x5e2024c5350091 0x15740bc451f8ab6 0x156e2b081788a6b))) (q (q (w 0xafa0bcc56302f1 0x167415f455d8b32 0xc7e2d7831e857f 0x1532279c61f09e5) (w 0x1894024454d8c4a 0xc7e312831e8093 0x14e22a0c6130a81 0x17642a145398bf6)) (q (w 0x14ee2ca853a8a87 0x17722a2c5950a89 0x186c2d145618c36 0x159e30d85668ac7) (w 0x14d22cac61d0c09 0x18742ae45358c3a 0x166630685de8abb 0x166a28ec60d0a39)))) (q (q (q (w 0x17cc002459b8c1a 0x156e2f9855a800b 0x14da15fc5f3057d 0x17342d545378b9a) (w 0x148e2e685228b3b 0x152a2cfc5cd0b3d 0x161c2b6454b8b0e 0x15de2c385768adb)) (q (w 0x5d2292c5870a49 0x10020bac40b0572 0x544477440182e6 0x161e0a688f28817) (w 0x115a2d1c92703bd 0xa1c15245ab8612 0x173602b81ba8b5f 0xa9a2ecc1bb04fd))) (q (q (w 0x14ac23f45dd8b26 0x148c2ba45df854e 0x134c410839c8be7 0x18162c082268bf7) (w 0x12aa306c829067d 0xcfa309c4a70712 0x11cc242461b8b6a 0x34c06685248c3b)) (q (w 0x21ac23f461f827a 0x1fa60ca82388c4b 0x1352410c1d7054d 0x75c21582a90f62) (w 0x12a23d8c489090a 0x109a465c1f506c6 0x16d419d48ef82f6 0x23ce035834d0b6b))))) (q (q (q (q (w 0x8d245dc1f51175 0x6540064927883a 0x804086823512cf 0x25ae149851692d3) (w 0x145c25682811025 0x25be06388cc92db 0x1a603482d30679 0x17ea169c5930549)) (q (w 0x1e8c15245fb8192 0x25ce22f845692e3 0x14524bac1fb1211 0x256436d4977852a) (w 0x25e6064839c92b3 0x25ee288845f08f5 0x17ea4bec0270019 0x167c2f745fb848e))) (q (q (w 0xa942fc84d292ff 0x164c4c1c60f1303 0x4da4c2c5c9103e 0x256209bc2cf00d6) (w 0x134a4acc2c9059e 0x23a24c3c227092a 0x154c2a787af0b12 0x19d414b812e9313)) (q (w 0xac40eb84809317 0x183c26a823d0996 0x263630784cf0bea 0x22c24c7c2810559) (w 0x11c42884991897a 0x265625e85109327 0x12024cbc0f30b85 0x17a2295c2a90a56)))) (q (q (q (w 0x12122f4c4ad095e 0x130428849998856 0xa5c12982ac9337 0x54c0a686cf0caa) (w 0x26761a0848484a7 0xb524cfc15d1081 0x1bc43749a18036 0x269615286ce9347)) (q (w 0xfb61f683ef058d 0x19d436782970a2e 0x23021f7c14702a6 0x58415248c18716) (w 0x26a614b82ae934f 0x1a4a4d5c4370841 0x7cc15749ad928a 0x1b3c3188675052e))) (q (q (w 0x4fc0b0815f02ae 0x51c1298674935f 0xbbc2424253827e 0xbe424349b185e6) (w 0x268419c49b38912 0x7cc24549a18676 0x26de20184b0936b 0xb441cf8017067d)) (q (w 0x26ee20184569373 0x133c26a82190861 0xc5c18983388433 0x121c0f8835c937b) (w 0x266c16182c5090a 0x144425684cf0856 0x5c29249bf8dc6 0x270619e8339008a)))))) (q (q (q (q (q (w 0xe6c1cf809d06d5 0x1b3c4a186309387 0x195409f815d02b6 0x27042df4943935e) (w 0xe6c1cf809d06d6 0xe421b87b6813b 0x271e192830e938b 0xb1c21c89b10f6d)) (q (w 0x14444dd84bb0612 0xb6c15f49c988d2 0x270c1b185bd03be 0x1b8436886d90736) (w 0x273616b800c9397 0x12244e7c1f10c61 0xff24e8c3410696 0x172c1f089d11286))) (q (q (w 0x1b9436886d90b36 0x3a40d280ea9287 0x1954165839f017e 0xd1c1fe813f135e) (w 0xff41f78692834b 0x200c0d28943062e 0xb0c3078617103e 0x266c4df838d072a)) (q (w 0xf5437284690a22 0x133a0d2c86d0daa 0x5a415741af835e 0x26be22783d29287) (w 0x27462ae85ed035d 0x140623d8501099d 0x56c36789210c61 0xf824e9c13f02ba)))) (q (q (q (w 0x16aa1f0c59b0b96 0x7cc15845ab88d6 0xce402283068b97 0x97432a49d5867a) (w 0x5740ab89d30d9e 0x275e00082d493a7 0x11ec240831b0389 0xc242d141c5885a)) (q (w 0x271421b89bb13b3 0x23431849db8f6e 0xd2c09f804d00a6 0xb5c1fb83f9001a) (w 0xe42e982f505de 0xe6c4dd845d1032 0x100c1b1836f078e 0x1424242408d8592))) (q (q (w 0xa9440283f893bb 0x278616985da93bf 0x26de4db82c303bd 0x109c4f1c86712cd) (w 0x134c267823d0856 0x10ac47787e693cb 0x21fc26984d50926 0x1f02477c6cf0d96)) (q (w 0x207c3d7839b0922 0x1fba4f3c5cf0ba6 0x266a4f4c3410872 0x11a41ea81a506e6) (w 0x13b436e84e70dca 0x65c21341a58dc2 0x10dc4d989b113d7 0x174c3d789bf1062))))) (q (q (q (q (w 0x11a44f481a507ee 0x1b7427386e510da 0x239a0d2c6e109da 0x1b3c33a829304ba) (w 0x239e1fe87bf028e 0x95c0c580350355 0x11fc21581d70f36 0x145422f829308f6)) (q (w 0x139c37284ad0bd2 0xf4a2f4c4ef0d9a 0x27924dfc10d061a 0x27a627786cd0bd2) (w 0x145c1e9845304f9 0x23bc06a82931252 0x139c37289e90d96 0x1b3427686dd137e))) (q (q (w 0x27042d649e989de 0xda44f7c9d513db 0xb241cd839f137a 0x207c43587af13d2) (w 0x174c29785811096 0x239c2ed85cf0baa 0x13b435886d107aa 0x13bc36684e70dca)) (q (w 0x278c11c49bd8692 0x124436584d3047a 0x17041cd80bf01aa 0x1b344df89e90592) (w 0x14bc27686dd09de 0x173c40f85db0b02 0x174c3d785d510d6 0x114421049e387ee)))) (q (q (q (w 0x143c23d827d0856 0x95c11b49e988be 0x144c1ce85d7017e 0x1b944f284ad0922) (w 0x13bc36681b709ce 0x144a4f8c4ed0dba 0x27c447782930982 0x1b9437189e908b6)) (q (w 0x1b7427786cd09ce 0x3b2477c6e109da 0x134c11e823712ca 0x2fc06a84910d96) (w 0xbc417a85c10736 0xf0c1e288ef0592 0x278c1f1883107d6 0x160440f886b0f5e))) (q (q (w 0x176c2e785d50ba6 0x1b5437189bd07ee 0x1b8427386e510da 0x69436f83490d26) (w 0x174232831e85eb 0x93407f851f07ba 0x1426988370a92 0x12441b483650a32)) (q (w 0x4f41ce83370082 0x174c297881f0f5e 0xb442ed85cf0ba2 0x239448883fd0596) (w 0xd2427780c7029a 0xffc0fa849a800b 0x27940db845d04fe 0x35416486cb0bd2))))))) (q (q (q (q (q (q (w 0x21ac3d7839d0736 0x17542e9881f0c02 0xf341e788e70b9e 0x195417a83630782) (w 0x69436f8349000a 0x1b8c35886d10db2 0x139c372886d0daa 0x13b436e84ef0d9a)) (q (w 0x22b202ec6930dc2 0xd2436f81a588d2 0x11a42e3424d8682 0x279c473865485eb) (w 0x93417a86df000a 0x17436d8407059e 0x1ac436886d90d26 0x1b9443686d50dc6))) (q (q (w 0x1b7427786cd09ce 0x602002c6e109da 0x12441ce405d8ad6 0xe40db89cc849b) (w 0xbd620189bb08ba 0xc2418689cd0b45 0x13ac1b786cd05ea 0x276c4e486e5136e)) (q (w 0xe4160847485eb 0x26dc1e6831f9376 0x10a219bc00505ea 0x10ac3db43e385ae) (w 0xf8e0ca83e28937 0x15262018203001a 0x4fc0a3898b0d9d 0x237a2e3c3fd0f7e)))) (q (q (q (w 0x212c3d7879d0592 0xc042e385cf0ba6 0xd2405780a707a6 0xf4a2e8c4030956) (w 0x152447d830d00ae 0x77c25585d1040e 0x126a2a4c6930806 0x21ac1cd847b0592)) (q (w 0x126e2e785d5103e 0x51c36787f10ce9 0x126c1fe87bf027e 0x117422f81b9009a) (w 0xd8c1e683cf1376 0xd2420186930a92 0x18640bd893c8a93 0xb5c06a88df0852))) (q (q (w 0x26fc0fa87e50d96 0x100c0ef84ab11aa 0xff447387b88ba3 0xf344dd845f0936) (w 0x152434985d106c6 0xbd436f83370692 0x1443686d50dc6 0x26ec4e2831e85eb)) (q (w 0x1b544db83c7011a 0x108a19bc3d510da 0x26ea179c42905e6 0x100c25285090786) (w 0x1b7c1a489368937 0x1edc4ed845f0856 0x126c1e3808d1376 0x1b5417a83d5066e))))) (q (q (q (q (w 0x1762046c00510da 0x14bc09c42f587a2 0x134c45e8619017e 0x25a4006823d032a) (w 0xbd41e980f30216 0x80412984a9095a 0x75c40a43378d26 0x7d41f784890526)) (q (w 0xbd416083210a2e 0xf1e349830f064a 0x12b425482730a29 0xd1c1a1837713a2) (w 0x173c466891107f2 0x154c2a781470f5e 0x3cc08489290cea 0x1b2c06a83c707a6))) (q (q (w 0x104436886d9066e 0x13c436684e90dca 0x1404686930dba 0x11dc37186d510da) (w 0x21fc06a8896878f 0xa4c36589ad0d9e 0x9f40fa82010502 0x4341e9805904fe)) (q (w 0x1b3427486e5078e 0x23434986dd09e2 0xf1e37186d5000a 0x127c1f7895911fd) (w 0xbd446782c1064a 0x21b436a8301061e 0xbd636f83490d26 0x3cc084892b1221)))) (q (q (q (w 0x1b2c06a82f507a6 0x1b3427486e5066e 0x23434986dd09e2 0x1b8c36a886d000a) (w 0xbd61e386df0692 0x1b3c43f89251025 0xa0414a8293017a 0x9f425684bb0402)) (q (w 0x16402788cf04fe 0xbd4005810d07a6 0x21b43718693078e 0x1b3427486e5000a) (w 0xbd604686dd09e2 0x1b3c43f81531309 0xf1e149827c866f 0x22f411a825701b5))) (q (q (w 0x9fc0dd80070316 0x128413d449b8402 0xcdc14985498a2a 0x126c36580d5073a) (w 0xd8c1b783cf0d26 0x21b436a86e305ea 0x1b3427486e5000a 0xbd604686dd09e2)) (q (w 0x126e254850d04f5 0x1bc02ec52300b9 0x4f411580f701ea 0x80436580d50b86) (w 0x14bc2c0849b03ea 0x1a4c0a383f90bb6 0x1b5435886d1078a 0x1b34002841110da)))))) (q (q (q (q (q (w 0xfac33a83d509e2 0x1b7427486e505ea 0x23617a83c1011a 0xd2436f84450fdd) (w 0xaf418342f58682 0x4ec04e85ad00da 0x212c40f89c101e6 0x173c06683d30a5e)) (q (w 0xff447283010bb6 0x10b44c645d191fe 0xe7c4d6881f0dbe 0x54c36586cf01aa) (w 0xbd42e8813f04a6 0x1b9436e81df0d26 0x1b4436684eb09e2 0x1b6c167848d0d62))) (q (q (w 0x94c17a85d08bd3 0x11240ef82c3098a 0x80446a84a9080a 0xb3c24686b10da2) (w 0x1404685e90db6 0x1a4c37186d510da 0x113c4cc841485eb 0x77c16184b107fe)) (q (w 0x174637284e90dba 0x9f423480590375 0x174419b82930a2e 0x15f419c86df0682) (w 0x1f3449483d30602 0x17242e2852f100e 0xbd436580d5073e 0x21b437185e90d26)))) (q (q (q (w 0x23436d82cf000a 0xde43e042f58daa 0x207c3d7809d0736 0xfdc2e785d31096) (w 0x9ea2e8c2cf0692 0xfc445b85e98212 0x80416082c30952 0x13ac36e86cd03be)) (q (w 0x267a300c6e509d2 0x7bc36747b9850e 0x11a44d981d70f72 0x122a3dcc4f10dba) (w 0x10541fc842b12a2 0x12c43e685d307fe 0xb0c2e288190682 0x3540ef839f0b82))) (q (q (w 0x180427486cb0dba 0xf5443686d50dca 0x1b2c06a839e8c03 0x126c2e78201103e) (w 0x1ee40a386cd07f2 0x180441883eb0cea 0x174436f83c50d26 0x1ac436882f507aa)) (q (w 0x14246886d0dc6 0x1b5404686db059e 0x1a4c1ef888c85eb 0xff2300c1090cea) (w 0x251421587b9933a 0xffc228895f082a 0x804262827f094e 0x26d23f8c6db0dc6))))) (q (q (q (q (w 0x133c318887f0856 0x13dc1a0834b09a6 0x20642e983f907fa 0x1b8c4d6881f0c1e) (w 0x10b428085d08c63 0x1fc431886df0692 0x1b7436686010d26 0x1b4437284e909d6)) (q (w 0xdb424686e30d62 0x171443587cd000a 0x207c30788190ba6 0x21b417a83630736) (w 0x1b5404686db059e 0x11a43ed88908a03 0x1806036886e8ba3 0x10b41ff897308f5))) (q (q (w 0x174436f895f0692 0xd0445646318db6 0x9ec25383fd0a16 0x171c491820104a6) (w 0xa5414980bd066e 0x101427886cd0a92 0xf3c34986310dba 0xdb43718501079a)) (q (w 0x21ac3e6800506de 0xe6c40c85d30b8a 0xb3c43682f506c6 0xf0436a808d0db6) (w 0x82c13f400585ea 0x94e2bd8138811b 0xbd617b82fd0fdd 0x1b6a19bc7b30549)))) (q (q (q (w 0x118423d45018f6e 0x10dc30e45c7868a 0x80411a461d8582 0x1b8e21b87ee8c63) (w 0x9fa2fcc5f90549 0x1436b47b391d6 0xfa41f282c6800b 0x1f6e196847487cb)) (q (w 0x75c4a347f188ae 0xb1c22089b311c2 0x115c25e82810612 0x205623488910a2e) (w 0x2754436c5a7106d 0xea4167831310ff 0x22361bd83490afa 0xc344e988090371))) (q (q (w 0x11a428b845708b2 0x1b7c22087ee9013 0x10ca467c3410692 0x95415548df92fe) (w 0x7ce0f9848884ab 0x137a473c46f0a21 0x3341d048ef847a 0xd0c30048fb86d2)) (q (w 0xce419f8365068e 0xb3c4dc88fb0736 0xf5c1d283f68c03 0x108417889549247) (w 0x24a61dc82c6924b 0x534497492b8776 0xee41e9865501e6 0xac2497c3a3070e))))))))) (q (q (q (q (q (q (q (q (w 0x1b44d1493d84c2 0x23ec300833f074a 0x18061a18347059e 0x1e7e1c583290f3d) (w 0x121c4a2c19f09c5 0x25462348435128f 0x23842ed85dd0d9d 0xa040eb834107fa)) (q (w 0x145c243848507de 0xe8c234843505ea 0x1776404881487df 0xa92404c26109c5) (w 0xba446f48158512 0x180419c495988f6 0x1806167890d0b6e 0x1b5247ac30911e9))) (q (q (w 0x109c36782c9096a 0x66412f86550d96 0x10f4271826304b2 0x144a886df0692) (w 0x1644180860092a3 0x1b6423485dd08ae 0x177600286b10da2 0x1b3c32a84b50d95)) (q (w 0x180612f826304b2 0x138c22388f5058d 0xd2430086dd1322 0x177436f86d5059e) (w 0x254436d86e1080e 0x1436b86dd0daa 0x2bc105495f8dca 0x257a4b4c27904fa)))) (q (q (q (w 0x257e37084e709da 0x10ac220847b0dbd 0x25fc30084e292ff 0x14942d689d5062a) (w 0xcf447d806d00de 0x1ac436882cf0672 0x207c42589510db6 0xfec2ea886b0b9e)) (q (w 0x233c1f58675028e 0xf5400286dd1062 0x1a4c36b895f0daa 0x1b8427386e509da) (w 0x244428587dc8ceb 0x6640a680c709be 0xbc41dd84270caa 0x113c228892f058e))) (q (q (w 0x1f7621e83a308da 0xbfc0308063011d 0xc2418687d30676 0x8dc36540618602) (w 0xdc41ce80ad01aa 0x9d413883d306c6 0x75c3cd806108b6 0x164c425881f054e)) (q (w 0x54c3df85db0b9e 0xa0414982950d9e 0x144428b88c109b2 0x1b7c49283490fba) (w 0x141d183ef087a 0x31c47240618daa 0xeec47a892885ff 0x1b7c1a4895d0caa))))) (q (q (q (q (w 0x1b6c20382cf0bba 0x1437086d500c2 0x62c36540618746 0x1b6c213817b0456) (w 0x207c1ce82cf0932 0x173c063895d0b02 0xfdc32a86d50bb6 0x233c17883bb05fa)) (q (w 0xe8c03083d51062 0x1b9436686dd0cea 0x1a4c27384ef09da 0x18637080050dae) (w 0x1bc1f7c5250b59 0x23ec19e89d500da 0x7fc11d45dd859e 0x11a422189468ceb))) (q (q (w 0x195406486ca8f37 0x122a3eec25904c6 0xb446148fb8682 0x24be20189249253) (w 0x251e21d89d9063d 0x15c24a8c36f0955 0xa04169495f8072 0x25fe062813885a7)) (q (w 0x1f41a4845f126d 0xbf421a88310dbe 0x1fa24c5c3a30856 0xc3c1e947e981b2) (w 0x2666100827a931b 0x220a4cec4e90db9 0xb3c1cd85c50f9a 0xd8c18489bb0db6)))) (q (q (q (w 0x26740ef80390b46 0x1841d1842b05fa 0x257434940398daa 0xe8c0ef83bb0caa) (w 0x275447b886c8b47 0xfdc491831309f6 0x201c43585d30afa 0xd8c1cd85c51032)) (q (w 0x1b4436c83490b46 0xb3c22483a30dae 0x1401c892f0db6 0x1a4a2d1c6d500c2) (w 0x77c1dd8655018e 0xe8c1cd839f06c6 0x220e4d683fc83bf 0x273c245499f8746))) (q (q (w 0x267c1a0834b1347 0x1b7c0ef88190ba6 0x24bc36d82cf0b46 0x1b5403086d7000a) (w 0x248c04e40398072 0x1b9401c899c83bf 0x16b415e89d48073 0x1b6c16786008b47)) (q (w 0xbf446784df125e 0x12dc36b86d512be 0x18060308039000a 0x1b2c11380d50d25) (w 0x233e11e81f50402 0x12a41b187dd0739 0x173c2c0881f119e 0x1b5425b83a30bb6)))))) (q (q (q (q (q (w 0x24be0f8848a9247 0xd241a589a30dbd 0x1b3449183f70682 0x1b5c4c584df09e2) (w 0x18401c84b70746 0x248e30086dd000a 0x207c11388cb0739 0x5841528589101e)) (q (w 0x1f7412c86550d96 0x8f412f86cf04c6 0x1454140843d09be 0xe8c36b892307aa) (w 0x18401c86d5096e 0x1e7436f48cb800a 0xb1c226807d08de 0x10ac17e84151062))) (q (q (w 0x13c436688cf09be 0x17142c088070f9a 0xd8c1c3839b0b92 0x101416784a5094e) (w 0x1b7436a88cb0db6 0xe8c01c84b70c02 0xe636b800500c2 0x113616482cf0a01)) (q (w 0x272c2d483a90b35 0x1b64224844d13aa 0x272a280c48d0da2 0x1234226850107e6) (w 0xe6c1b389ec87e7 0x212c40f89cb13aa 0x170449b85cf08c2 0x1b7435886d107ee)))) (q (q (q (w 0x54c03845018692 0xfec29b801902c6 0x1e8440185e10832 0x15e42fa85fd02ea) (w 0x11443f84610b8e 0x1b4436c857d067a 0x14041d283a90692 0x165c0ba4071859e)) (q (w 0x179c2fa84150b8e 0x141a29bc5b31096 0xfec256813f131e 0x984401862309c2) (w 0x171c36785fd0bee 0x14dc43f807108c2 0xea41d283ad0caa 0x251c36d82cf0a02))) (q (q (w 0x1b4436c84770692 0x1b5421586e5091a 0x22340ef40718dba 0x17f4425881f1006) (w 0x13ec167847b0bea 0x251c1a480710db6 0x10ac36a84430dbe 0x123435886d10db2)) (q (w 0x1c637284e90dba 0xaf41b383ef060d 0x2741cd8045002e 0x212c40f879d067a) (w 0xd241fb85c10b9e 0x77e13184e2802f 0x113400b83ad0caa 0x1b5436886b1091a))))) (q (q (q (q (w 0x1c437284e90dba 0x1403080390dae 0x9863ee85c0802f 0x19521f7c19f0915) (w 0xd0413083ad04c6 0x5c36f84e307de 0x13a436e86d5089a 0x1b5c01c80710dca)) (q (w 0x1b6a00bc00500c2 0x21fc18088f7063e 0x1b64403886b0f3a 0xd2423b86dd0da2) (w 0x8fc31886ca84c3 0xa940bd8527047a 0x5d4367841b03b6 0x1784404847f12b2))) (q (q (w 0x167c32a85e70bea 0xfd42d9884b0b42 0x272c1f983a9075a 0xd24130858f0b8a) (w 0x131c35886d10db2 0x13fc27586cd091a 0x11341ed83d709f6 0x13a436e80170daa)) (q (w 0x1b5c01c80710dca 0x220a130c061000a 0xc7e4e588190ba6 0x16e440485931349) (w 0xeb41fa887f0caa 0xfbc1a0831f0752 0x98436f84e3047a 0xf5c1ed86d5089a)))) (q (q (q (w 0x1b74038801709fe 0x1b4436c86e509d2 0x1b5c0028061091a 0x11bc03e40178072) (w 0x12dc4584071858e 0x18401c801704c3 0x158428f4005800a 0x11ac163401782ea)) (q (w 0x1861d689788073 0xc7e4188995058d 0xfce09d80f70c3d 0x11a417a88c10779) (w 0x113630883f887eb 0x9e2230c1db0a4d 0x125411345018526 0x14de06a813c8a0f))) (q (q (w 0x109a156c1690559 0x43447e45798856 0x171e25c84a48b2f 0x11a417a88c1058d) (w 0xb0416283bc8bfb 0x184621c88e08c03 0x182230fc20504fd 0x231c1fe46238b3e)) (q (w 0xeac1fe465588f6 0x1b3640583fc8d63 0x1b5e162846f1335 0x11c236cc43d03bd) (w 0x231c24046db858a 0x25ea36ec357118a 0x1436946df895a 0x1f7606288d8800b))))))) (q (q (q (q (q (q (w 0x202e163832d0909 0x130a441c25f09c5 0x129a446c4df071a 0xc9c02f48c18806) (w 0x231e2ab84d0864f 0x232e01580ad0019 0x236a467c1b104f9 0x93c37e48db87be)) (q (w 0x23f60d9827e91ef 0x277a491c4eb0dcd 0x149249bc3b7049e 0xa924a3c0fb01fa) (w 0x9f2124c2830492 0x3cc20549598212 0xe1c252495f87a6 0x6740e74979871a))) (q (q (w 0x262e03a81d292f7 0x7424c7c187084d 0x6cc13e499583d6 0x267620189789337) (w 0x21624cfc8350f7d 0x7ac0e94859818e 0x117c18088449347 0x26b6426833a934b)) (q (w 0x24b2311c6230431 0x81413d49b583da 0x26e623a89ba936f 0x267449282fd058d) (w 0x1f944a849bd8806 0x61c0e749c5801a 0x9f405782789393 0x27362e783f89397)))) (q (q (q (w 0x18240fe84eb0861 0x11ea2bac2150aea 0x16dc1a28339062a 0xc563d085f50bd6) (w 0x14c24e7c15b0ce1 0x1084214842b02f6 0x274e190835c93a3 0x12aa4ecc0ab0019)) (q (w 0x6c404649db840e 0x278e0c8823893bf 0xa04144827b0e0d 0x279e1f5867e93cb) (w 0x10a2261c50d0985 0x108a4f4c0270052 0x21a401c49ed886a 0x9c41e085148073))) (q (q (w 0x2cc10383cd08ba 0x27c625b84a7094a 0x27ce22c832508b9 0x1a5c4fac34d127d) (w 0x12024fbc7050c6a 0x6cc00249f9869a 0x19561a4865493f7 0xd244d6c9ad07f9)) (q (w 0x27fe06a839c93fb 0x1c7c34c81510c6d 0x1a7407c867c9403 0x3e43444a038e0a) (w 0x1dba502c7110d52 0xfe2503c70909d6 0x67c26f4a0987be 0x1a8416787d49417))))) (q (q (q (q (w 0x1a7c35486a50d3a 0x283606a88d88fab 0xcfa507c3490675 0x28463a5877f059e) (w 0x1ca2509c5230add 0x25f250ac64903ce 0x25f60e881cf00a2 0x9f450bc1b10019)) (q (w 0x9f44e5897c9433 0x63c06c823a9437 0x129c30984c4943b 0x122c1958472943f) (w 0x11342694473890e 0x288617982d8889b 0x1c72511c4030851 0x108a512c723059e))) (q (q (w 0x6640e74a278806 0xb242144a29833e 0x227e44f84c09457 0x28b60cf81990399) (w 0x1d2a25fc89f097d 0x75244fc34b06ae 0xd5c3dd4a2f831e 0x11a42434a3182be)) (q (w 0x28d625b85129467 0x39a51bc2cf0dd9 0x11c21c7c0ef071e 0x6cc22e4a39865a) (w 0x28f60d98a289477 0x12a251fc25f0561 0x1452520c9b70162 0x74a51cc5131472)))) (q (q (q (w 0x262a521c9e90326 0x1cc0064a45830a 0x1d40e64a4780ea 0x74a524c1e3030a) (w 0x2764525c0250056 0x293e11c8235149b 0x137a528c8310a2d 0xb041b04a53833a)) (q (w 0xb141ae435f86be 0xd860cf848686bb 0x6f252ac34907f5 0x28a452bc1d300a6) (w 0x11f252cc19f0332 0x20a419c4a5b885a 0xa544ac48298736 0x297614982aa92b3))) (q (q (w 0xcf417580150061 0x20e1a5808307fa 0x20c2175c4f10d4d 0x13b43554a5f8882) (w 0x138c284836094c3 0xfba1b0c4431162 0x137a1f7c79f0886 0xd843cf83ef13ba)) (q (w 0x79434943618886 0x277612f8a5c87df 0x164440188fb07f9 0x1a643288161054a) (w 0x97c131819f0502 0x110c26f8515047a 0x200c3dc48fb8746 0x75c24347b98b22)))))) (q (q (q (q (q (w 0x19c40ae87b9054e 0x1ee628b8281052a 0x11bc1f78869058d 0x23ec25e83a30f72) (w 0x29723dcc44306c2 0x13643dc869903de 0x1366350836111f6 0x22c435384b714c1)) (q (w 0x136626c87b98f36 0x138a47dc4ef0d55 0x20c428a4a6384b2 0x135c44882ea94cb) (w 0x136434b84411062 0xfbc24542eb8f72 0x164c47782a489b3 0x23be0b083fd0bb6))) (q (q (w 0x1a64533c25f09bd 0x12f428a828111de 0x24ac16386510d42 0xe8c1f7848708de) (w 0x1ee426c82f70682 0xb1a175c36105d6 0xbc43db436186b6 0x61c34943ef85fa)) (q (w 0x1ee621e842289b3 0x1a4e22e81b50d25 0x23be21181a303a5 0x100c0dc81871441) (w 0x8e2534c00900b2 0xb44aa8207034e 0x29a400682d7005e 0x1f7a017c0590806)))) (q (q (q (w 0x32017c02f04ca 0x184c3e382d706de 0x100c02c802f0956 0x1f1e186800c805f) (w 0x136620184d905e5 0x32534c00905b1 0x129425d8a69031a 0xb1c22c830d06da)) (q (w 0x100c01789f309b2 0x6362018693005f 0x18820dcc1d30371 0x166a26cc2c506da) (w 0xe6c2d483a7075e 0x17d4425881f13aa 0x23c316834d08f6 0x1aa425881a306c6))) (q (q (w 0x16ac197832b08da 0x8c26c82c70622 0x255416c842b13d2 0x1124351869b0d3e) (w 0x117c356869d0592 0x8e201802f1376 0x12c4057850907a5 0x23e1b784a50956)) (q (w 0x3226cc3b10bf5 0xb0c16b818d011e 0x100c01789bb0046 0x100c178894a8047) (w 0x10f44aa402f8046 0x8e0118403005e 0x1eda017c3d50a2d 0x8e201802312ae))))) (q (q (q (q (w 0x23e34b84eb0d5d 0xe8c1d584e30d59 0x1c541d88658831b 0x1bf41d886568bf7) (w 0xeac1d886628c43 0x19b41d6876c8d27 0xedc33049578d26 0x2cc1064a698ea6)) (q (w 0x8cc0ea4a6b8942 0x255c534875e94db 0x1d9c1d6866692af 0x19ac1d6876a94df) (w 0x14e02981ce94e3 0x8e411a80ab0419 0x29ce1d5872a841b 0x74a3f5c1b50fd5))) (q (q (w 0xcbc02f405380a6 0x29d601186aa80bf 0x11cc26f838d0071 0x6740e9403989c6) (w 0x110c239438d8346 0x25fe0a0897e94ef 0x276253cc1870809 0x29ee13d827d0362)) (q (w 0x103415982cb11bd 0x18b40b186a091bf 0xb141df47e38fc6 0xe442614a7d8582) (w 0x13e02783268723 0x26d2193c7e31401 0x1a4c53444c382d6 0x256e25d895a8d27)))) (q (q (q (w 0x25722bac4930ae9 0xb3c46f495d875a 0x26d61028a4091bf 0x24da4efc00b13bd) (w 0xa4c262493782c2 0x1dbc0a3868e898b 0x290618285189403 0x254e3db840312a5)) (q (w 0x19320bfc01f02fd 0x19f2534c7510696 0x73a53fc62b0696 0xb3c3c24a8194ae) (w 0xff43504a838ea2 0x2a1e02b897c950b 0x1e62544c2c910b5 0x1d0a545c785085a))) (q (q (w 0x11d2546c63f069a 0x1e5223ac45913e6 0x10a2547c781085a 0x6cc50d4a219442) (w 0x2a4e054827a9523 0x121a2e6c5cd04f5 0x65c3184a9588a2 0x2a660d98458952f)) (q (w 0x2a6e324834d0e99 0x97c54ec1e10555 0x3dc07a8524953f 0x30e06185249543) (w 0x9e2551c07503a9 0xac11b4aa58402 0x144a553c2010c62 0x1b6c26044bf897e)))))))) (q (q (q (q (q (q (q (w 0x1ef2289ca39097e 0x9411c46db86ae 0xbdc2714aa9804e 0x22cc0e742f985f2) (w 0x2aae0c882349167 0x2882556c18b0471 0x7844e44aaf8316 0x2ace085897c9563)) (q (w 0x27255ac2cf0d39 0x8c353409d859e 0x6cc55840238d56 0xec406485309563) (w 0x7ec1134531848e 0x2ae60c18238956f 0x6140e74abb84ae 0x2afe4238004957b))) (q (q (w 0x137a470c50b11c1 0x238455f4ac1896e 0x110c26f48e18886 0x1c3a470c25f11c2) (w 0x198255fc4ef09da 0x742561c0d5018a 0x2b160038027037a 0x196434b80c70e0d)) (q (w 0x195c06386ee958f 0x53431f4ac39586 0x1ed44bf41498292 0x2b2606a82288f6b) (w 0x22ea565c0f912fd 0x13443f38417095a 0x22ee3d785290bce 0x2b36121814b0549)))) (q (q (q (w 0x1d4a441c43d1105 0x182a567c6a101aa 0x79c15745778aee 0x2b4e10084a895a3) (w 0x7ca56ac2cf0679 0x2b0c4ba41f388d2 0x6140e949758dde 0x269e12789a695af)) (q (w 0x5a56cc1b312b1 0xfea00bc4ef050a 0x168456dc34f038a 0x167a56ec3b3076a) (w 0x123c0ba85e115b6 0x135426883b3076a 0x16443d7886b1006 0x10b4152858d0b1e))) (q (q (w 0x1f92247c24b0506 0x178602981d300ea 0x10c456dc4610c15 0x135426883b3043a) (w 0xf5c2d04adf854a 0xed448f4ae187b6 0x2b8e246820c923f 0x602572c1a30fe5)) (q (w 0x904293401d803a 0x2b9e080800c8483 0x105a574c3490e81 0x5fe216893b02fe) (w 0x742575c0750019 0x15b456e4aed836a 0x21ac401817f09aa 0x163c2c887a10f5e))))) (q (q (q (q (w 0x2bbe21685890b1a 0x147c3d0856702fd 0xa9456f82830c1e 0x2b7e21681db15de) (w 0x200c2fa8add07f9 0x159c0bf85eb0f42 0x2b7c12584610a3e 0x1cc4324add83b6)) (q (w 0x2b7e4f48a2090cb 0x1ee2577c43509bd 0x2bc620187b9830e 0x11ac579c30908b5) (w 0x2bde0ee89f895eb 0x8aa57cc4eb0e0d 0x59c4964afb82f6 0x2bfe03181d295fb))) (q (q (w 0x2bf252bca571391 0x5ec0e64afd83c2 0x2bf43304b0180c6 0x2c0e0a3814d0cfe) (w 0x1b6e3a989570db5 0x2b0c12188951599 0x146244ac6ef0cc2 0x79c4a14b0581a2)) (q (w 0x2b04221875a9287 0xa9c11e882d03ba 0xf82583c71d054a 0x11fc1bd83b50636) (w 0xd5c3af83fb118a 0x1d6c560886b1006 0x68c0cf858f0b22 0x1cc414082a703ca)))) (q (q (q (w 0x75c08887610eaa 0xbe22f802e9613 0x21ac401847f07f6 0x24aa585c58f0b22) (w 0x138451a8515065a 0xaa411e882d096e 0x1d6c586c3571616 0x1d840eb8b0903ca)) (q (w 0x21ca587c71d15f2 0x1d7c4168b11895a 0x2c4e03e8511090e 0x11a458ac4f10eb1) (w 0x1d843838b13162f 0xdec1f04b1995f2 0x12041fd831b05d2 0x7741ab88c508fe))) (q (q (w 0x21ac4018b190eb6 0x16342c785910f5e 0x1cc41408129160e 0x44457c87610eaa) (w 0x2c5c28b431b8e3a 0x2be43b087071633 0xc6c57c876107d6 0x1d4c0b2863d161e)) (q (w 0x1d6c0ee8b0c9637 0x18f4587831b1636 0x1d8438e81650ea6 0xb406e431b95f2) (w 0x3bc07880bb084e 0x204c21683a30eae 0xd5c3a9402d89a2 0x13243df8752961b)))))) (q (q (q (q (q (w 0x200c0168b0d0902 0x163c2c887af10d6 0x1d7c4168b070b1a 0x6843ad8ac10c7a) (w 0x68c0cf81e3032e 0x1a7c38e828103ca 0x2c3c3a9402d83ae 0x11fa0d0c1eb0c7a)) (q (w 0x163c31e886b161a 0x117c41682a903c6 0x75c28a8517096e 0x1d6c1f584c98e3a) (w 0x2be43b0802d0342 0x3bc5258076805b 0x14c16383bd06b2 0x6741c681a90976))) (q (q (w 0x26cc288807d034e 0x1c1c58b8489090e 0x26ca0d0caf90ec2 0x1d840d083ed0a1e) (w 0x100c0de41a195f2 0x27240c3842300a6 0x1344215842d0eae 0x20b4152858d0f5e)) (q (w 0x144403e84ad0ebe 0x6f638e8af90ec2 0x11ec21688c10ead 0x13c4435875915d2) (w 0x1d7c41682a50b1e 0x11b454043bd8e3a 0x22c4560892b033a 0xef43a943ed84c6)))) (q (q (q (w 0x6f422f850b07da 0x2be43b082810e0e 0xc6c01681a10eb6 0x68657c876107d6) (w 0x3bc07880bb01b9 0x29644348037158a 0x11bc23482c71502 0x1d8428a85170976)) (q (w 0x2be43b083eb15f2 0x61c20182f2806f 0x2ba423d41bd8eae 0x10b4268861510d6) (w 0x117c23682c7037a 0x209c07741bd8ea6 0x1804562819b0262 0x11c452c8a81065e))) (q (q (w 0x12dc3af84bb037a 0x14543ad8517095a 0x12dc4168af90ec2 0xfac57c87610a2a) (w 0xc6c01681a1006e 0x21ba016caf90ec2 0x34401d835306fe 0x2c2c1a788410196)) (q (w 0x1cc43a988f10276 0x16242a786bb0eaa 0x153407c811d023e 0xf5414382a70b16) (w 0xee0168298806f 0x7943ad80370991 0x1d8437781d70076 0xb433f871d15f2))))) (q (q (q (q (w 0x2c5201bc7070d3e 0x2be43b0811d9122 0x26cc41841a18e0e 0x13c43ac846905e7) (w 0x6f43ac431b9632 0x12ec3af882d09e2 0x145428b84ad096e 0x6f41e084a8837b)) (q (w 0x200c57483fa865f 0x12dc41682a50b22 0x6f41ea8753065e 0x1d6c38e867f050e) (w 0xb401b803b0636 0xb657c87610e0e 0x1d4c0f18b090c79 0x2c640de875a806f))) (q (q (w 0x186413386048077 0x12b425b875f10ea 0x6f63a986610dde 0xc6e2a7826d0271) (w 0x2b0c1528589112a 0x1bbc33082430d3e 0x154c13388b4865f 0x90c197826b0272)) (q (w 0x198434f8ac30dde 0xb6383871d005a 0x1d72197c46d0809 0x159c28f437f89de) (w 0xfb61bf8706877b 0x11bc221892b09c5 0xb41bf44c984c6 0xdc01d45678e0e)))) (q (q (q (w 0xde1bf871d0ec2 0x47c08d83830171 0x15bc0b88177037e 0x10c28c85230a7a) (w 0x23c409d80cb01a2 0x19fc07c826f09e2 0x153c2c1854d006e 0x1cc415385890b16)) (q (w 0x1a7c38e86ef0d76 0xde0fa81d701be 0x114c5078b130eb5 0x74c0e7875300c6) (w 0x2bc1e987410602 0x1f9c0bd82070166 0x203c42587af0eb2 0xa942c4858d09e2))) (q (q (w 0x1bbc383875f105a 0x2be43b081f50e3a 0x129421e832e8077 0x22c40598ac11256) (w 0x12dc03e820704c6 0xdc3b083ed0076 0xde3838af90ace 0x17a01dc2990a29)) (q (w 0x29c097813302ca 0x29ac4ed800b015e 0x82428a8517093e 0xdc14082870cfe) (w 0x2be43b087070ace 0xb43ae40378e3a 0x1bbc38381f503f6 0x2b0c1218896805b))))))) (q (q (q (q (q (w 0x10e33086ef0d3e 0x2b0c3b081bd0a29 0x1bbc33082430d3e 0xdc38e80430502) (w 0xdfc3838af9005a 0x34450940378e0e 0xfc47881710196 0x9bc08f84f1037e)) (q (w 0x162c2a785830a9a 0x24aa01fc0f90b12 0xdfc25b84e107ce 0x1c74152823d105a) (w 0x1cc41f5867f007e 0xf5434f86ef0d76 0xfc14389e6807f 0xa1c44b403f8e3a))) (q (q (w 0x2b0c12183eb0cfe 0xb401b803f0cc2 0x2be43b086ef0e0e 0x1d4a016c69f0e3a) (w 0x1c7434f802d02a6 0xde25b8514805b 0xfe0d38a3314b1 0xfc3ad88990db5)) (q (w 0xaac0b4823d0c7a 0x1d8414b8afd055e 0x1d4c581875f15f2 0x4743834043805a) (w 0x19844ab87b480bf 0x1bbc28a84ad04ba 0x10c33f80f90ebe 0x8f43838af90ec2)))) (q (q (q (w 0x1eea05cc02d0556 0x2b2c4f3411b8692 0x255c1fc85db0a5e 0x1d4c1ea86ef0cc2) (w 0x47e4d98a50823b 0x90401881c300fd 0x1d5c26880690106 0x142c24386110856)) (q (w 0x1aec3aa805f095a 0x102c1da806b0696 0x201c29c85530f5e 0x242c2a785cf0aaa) (w 0xc1a018cb030e82 0x24fc27881c513ae 0x16a4018875b11e6 0x166c2d085a50a66))) (q (q (w 0x173c1fd83dd0aba 0xecc2aa854f10d6 0xd2c205890b076a 0xac40b5863d0e82) (w 0x1d5439880df04ba 0x1d8438380f91606 0x129c2018a808063 0x10b40fa817b0eae)) (q (w 0x135411382290eb6 0x12b43d785290342 0x25d43da85530eba 0x255c56182471596) (w 0x19fc07c80310cc2 0x1bbc58180430172 0x1c1c57c802d03c2 0xc634f875f0ea6))))) (q (q (w 0x176c3a0852f1215 0x5ac31e835707f6 0xbcc12e875b0562 0x3e458183d50a1e) (w 0x10e3838afd0cfe 0x10c02fc25d0555 0xc40f08b03023a 0x1c1c57c8761005a)) (q (w 0x73a018c69f0ea6 0x1f425b845114a6 0x13bc3ac875d13e2 0xc40f0825f09e2) (w 0xb43838af90ec2 0x87 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,174),(11,262473515126739078117316788258),(14,161635054706711),(17,127001244287006),(22,864793395251765334),(23,139100838273117),(24,1116994974384513110),(27,1139547611231649980),(28,76171514199768163258138800),(29,9335151500565276999836),(31,9335137971074227372207),(33,990894184818139222),(36,126033247002113479417102347),(39,13624279181),(41,96768768655499),(46,30830043546049851988983814),(47,106115489988761),(48,12618009843415447429145),(56,76473745663681218024734920),(62,1139547611231781084),(70,8929066404872709161106),(71,16912957470),(72,109413756493959),(78,465561775529117575319551556915063255744546),(97,1012654900665982928595003260938),(135,2892087),(141,299615645461932311582263738393),(143,1139543212715114672),(149,121508719665298),(155,2089306092920087586909012038434833),(164,79167052046361),(186,194621209395299),(188,1819509228529090594),(191,108209708086022336584368182),(192,161635054706694),(198,8560117965864955469854),(210,139104396075216),(215,931039717331005828323848421448),(220,6862981522973755818122),(226,4103505916690493054526937070523963172245274690),(239,136904768684185),(249,9335137998013805895825),(254,11289920815357093109778),(262,1089973376754573478),(268,931043344219167655751412547668),(292,11806208973589042167833),(294,12618099930801560543254),(297,29319845686869884500394006),(298,1121502422705299632),(304,139104933011672),(342,869298094524833937),(351,14794739153262386675778),(361,1950162546862784544),(362,12027736550504451858438),(373,139104932995102),(378,1139543212648243401),(380,136903225057464),(383,240186967199489090452979965977),(387,1486246156249423882),(394,13245271208861257801798),(397,15237276345301798739990),(399,1139547610761756872),(403,12886081569),(411,36574286156377732552261664),(430,117112015749264),(431,16107839632),(432,1085484072456257681),(437,1522279351851835410),(447,16241049659),(454,15637799054),(455,55616491363022193669849224),(456,134706416558269),(478,1328616869145706530),(483,1139516821147566234),(496,307039356319737415769300418588),(497,1040455772226904199),(498,14832697501),(502,16241868886),(503,1094503917571219657),(505,8296213655892576140887563882962958),(506,1139547061341741273),(512,526953045662466066),(517,3579064710499651502097),(536,13724936101522781667380),(537,1621361843598311496),(550,36574286124867380446691360),(560,123616834470152191827386402),(561,869297544366366874),(563,1085497266327126161),(569,1135039612953886896),(570,1135039063265132714),(583,11327987038224252927322763093740117438144463675424),(589,76473524203656097062863002),(600,9298276039463033012434),(601,10884029409635961733186),(602,29319661219450040407744537),(607,1139547061408858300),(609,12953264273),(610,9150688559029829476539),(612,1139547611097571481),(614,1020099166546597742856454406176),(620,4464634531228745654297),(633,1837536825339363386),(640,1139516821147631786),(643,93696068076206599713513494),(649,9335169527061636006076),(652,14351864145614343323654),(653,1860017436120989718),(654,14647012050793696149510),(655,1747451634491162658),(656,282280554242613596177798807570),(657,14942159955973048975366),(658,15089733908562725388294),(659,1842027226665943074),(660,3449143),(661,34155991687204313848217632),(662,3514655),(663,3547423),(664,4464580488031405129753),(666,1769969632628015138),(667,10551929453568162258958),(668,3481873),(669,3547409),(672,3449113),(673,3514649),(674,3547417),(676,76473524199153047258488986),(677,3350811),(679,3383583),(683,1116998272918749241),(684,1058448728514674830),(685,1805998429646979106),(686,14499591248083033849922),(687,307042076882518952194087419938),(688,3187043),(689,3187015),(690,846779546028261515),(694,3350823),(696,1139547611231781064),(698,1819518576525467666),(699,3055923),(700,127006881923177),(701,1292586425543950368),(702,100949475365906288218857546),(704,3547447),(706,3416379),(707,3579060201952221806617),(713,3547457),(714,3219829),(715,1094503914618151051),(716,3252579),(718,3318091),(719,14942313105852063088706),(720,15052993570294320398402),(721,123322756503161708915318854),(723,3187019),(725,132506923581645),(727,11806208973589243494429),(728,102816283967515),(730,24181431311140196295327758),(731,3514703),(733,3187027),(736,29319845722928921377816598),(737,10551929453568162258970),(739,1121529913046376658),(741,1085473625417711761),(742,8633923006042299809963),(744,76473524293741835720483018),(747,851278747542053002),(748,8633918497494601515146),(750,3813882065300745560857892824355396323750723615),(751,34156139261156903793066016),(752,73449143430113391803678865),(754,2941281),(755,3449191),(756,103366643826845),(760,828762948495417479),(761,11326598117525976858630),(764,96723400612527874823880736),(765,9150422813659485626426),(766,1139543212648243404),(770,1950089428668399638),(774,1544778107864006670),(777,133605831123122),(781,23879015370781403396653070),(782,9298244509318174605513),(783,1094477525197996179),(784,9150404799260976144438),(785,511805285337479959051515661745160391819330),(786,1914091971287842864),(787,1585381974309797920),(792,1094477526137757862),(810,34156139369260888915304480),(826,842273746773524627),(834,1035930179346415643),(841,10201538649),(856,12987052816778589241376),(870,36574286156395326617550880),(875,9335169527061703000269),(876,136904701575321),(878,34155991763778151360233489),(879,111230510447903428141973584),(881,9335137998015349522633),(973,1139547611097555160),(974,12322934001327489499206),(975,14832836817),(976,3383655),(977,2629919),(978,1445673074652561430),(979,1117019159009239136),(980,1292568831210160160),(981,1292568830941724704),(982,102816283074587),(983,3449209),(984,596758433233301074223644999712),(985,8633995072433034772634),(987,1094503917638443206),(988,136904701657263),(989,299615645461932312132019552281),(990,36574286124865180886564896),(991,12986944725439260139551),(992,13872496542763753201752),(993,1292586425275514912),(994,3088719),(995,129206240559238),(996,36574286084320138514137113),(997,1080943081916342302),(998,3481959),(999,12282380438),(1000,3088695),(1001,119311240405195),(1002,8855473042675487817758),(1003,1544801200426909752),(1004,1855536378696826912),(1005,138554573168861),(1006,16926990841650492131713038),(1007,129204092354590),(1008,828762948696744083),(1009,9664208929),(1010,1094477525801844870),(1012,1040432681274515591),(1013,1062978716488294539),(1014,10551974489564368805902),(1015,1139543212648366288),(1016,9298240006267967611082),(1017,1044962122311065775),(1018,1139547611231568050),(1019,1139543212648317130),(1020,1445673074652528654),(1021,19647258394216945615552526),(1022,851266649557827642),(1023,1121530463808848073),(1024,6752228991040782237832),(1025,3514721),(1026,2892097),(1027,3481935),(1028,1121523865061171353),(1029,8892375600151817486536),(1030,1040432131049119914),(1031,3383607),(1032,36574286156372784414244886),(1033,36574286084320138514333728),(1034,11806479192865622130720),(1035,2810167),(1036,3449175),(1037,2810143),(1038,1292581477405999126),(1039,3383639),(1040,1441249191900184608),(1041,1292563883072307222),(1042,1292563332980850710),(1044,26599578134329822517215302),(1045,58031686328785630658740238),(1046,1116998272918667321),(1047,1040432131183337622),(1048,16980353224),(1049,136351656386614),(1050,2892119),(1051,14315123807345938333762),(1052,1139547611231617208),(1053,136903694680231),(1054,1139516821147631770),(1055,103366643826827),(1057,1058448728581857446),(1058,1062978718233223343),(1059,1085473625686343855),(1060,1139547611231699122),(1061,3383631),(1062,2892111),(1063,29319698112943135964528654),(1064,9298280537558256320614),(1065,1139547611231748312),(1066,2744607),(1067,132506654916783),(1068,26599578080260235488075790),(1069,1044962120432017583),(1070,1040432130981970062),(1071,138550747488286),(1072,8929061886975671803965),(1073,19647110820264355939139598),(1074,842269899086766219),(1075,842274297670213779),(1076,132505715417264),(1077,3481969),(1078,12212194982943049449538),(1079,2028448957264014187361744988487686),(1080,247607957051759257103510880262),(1081,1693481561117065272),(1082,13872496542762679066649),(1083,102816283836477),(1084,8633913992245169733770),(1085,96720965453179301778620448),(1086,1116976274834137143),(1087,55497419007051623021921723318199173186),(1088,13872496542762075086873),(1089,136904701575361),(1090,129207784259693),(1091,129207784038539),(1092,13872496541113814548536),(1093,1139543212648317098),(1094,9298280542513307263160),(1095,1058448728581857422),(1096,1139544862318485724),(1097,864757652734271518),(1099,19647258430258388293386262),(1101,11745443982),(1102,96218408689806),(1103,131947905556497),(1104,282280555201983913344918634514),(1105,11437373169657520209951),(1106,1693481561116835896),(1107,1139544860908855483),(1108,1080959577744744497),(1109,9150449786876590481433),(1110,16175169744),(1111,13872496542762007986201),(1112,16712106200),(1113,9187451427393683931302),(1115,136355885326525),(1116,12953551008),(1117,8539496118570289373311757392994342),(1118,1094477526070509718),(1119,1094477526070542490),(1121,14564253830),(1122,12987016787981636993041),(1123,931005870027791519697861410912),(1124,12986944727638752886809),(1125,116009685147786),(1126,26599578134303431016529942),(1127,846779546028163211),(1128,1292586425544015904),(1129,10551929440923711389721),(1130,1094498968359362743),(1131,127007620407462),(1132,16926990841650492131688462),(1133,37782510927659966457446429),(1134,138554371817693),(1135,36271648796553706618847303),(1136,139104932995265),(1137,1544788004408262688),(1138,29319698144468883111936022),(1139,1139544862318362829),(1140,7626978365443625745080110658355225),(1141,128656552321195),(1142,29319698112917294823981070),(1143,1040455770481934478),(1144,10551803340134145040406),(1145,34155069322960886986653713),(1146,139103993348301),(1147,9150404751430072582169),(1148,129207784259723),(1149,16240828446),(1150,1058448728716075162),(1151,29319698112943136233275424),(1152,1544765462205054998),(1153,1508723469435715598),(1154,102815746965565),(1155,1396214294534086678),(1156,16926990841650492131721238),(1157,10551893412126692425745),(1158,3514711),(1159,26599578134303431016497166),(1160,29319698112917294823981078),(1161,13577312604388730871887),(1162,26599578080260235488083990),(1163,26599578080272879938953242),(1164,132506655146167),(1165,3579082724901046706193),(1166,12282175623),(1167,12987052816778052313120),(1168,106115221422225),(1169,102266796220470),(1170,127558852821209),(1171,8597223194669492920498),(1172,14564253847),(1173,136903761952921),(1174,106114684551321),(1175,132506722107537),(1176,869297544769020057),(1177,1139516820946133145),(1178,136905372827856),(1179,4464548965583463874585),(1180,102815746203675),(1181,13208413754460270772294),(1182,1121502421899804825),(1183,24181431293125797785845777),(1184,100617193570454),(1185,869298093920854161),(1186,136904768684209),(1187,123615100291544634567647238),(1188,8523413676186859257991),(1189,136904701657304),(1190,127558852821175),(1191,119989577382464785461379138),(1192,133605830836371),(1193,1094503917638443208),(1194,127558852821192),(1195,16644243545),(1196,139100771664029),(1197,139104530301141),(1198,3579060207452397232153),(1199,544757093344018592313614000145),(1200,1504311682318065678),(1201,101167352135815),(1202,116560246309013),(1203,1040432130444902538),(1204,1089974476467519658),(1205,1139540462862344379),(1206,5132056291677862923232846442594336),(1207,26599578134303431016529945),(1208,1292568831210225696),(1209,129207784521837),(1211,1139544860908806301),(1212,133605831155925),(1213,128104917229738),(1214,792729753094414482),(1215,10551785325185745502233),(1216,7626978369070845925781767211909152),(1217,8357145114802306061043868258205728),(1218,849303339624973870246088081440),(1219,7626953570371634206016490371997718),(1220,710650428004830577800832614425),(1221,792729752825897095),(1222,8634067133876504051850),(1223,127558852591791),(1224,139104932790485),(1225,9335151511563212128460),(1226,1085463728873414798),(1227,10552235715936553009183),(1228,1094478076094898330),(1229,1058449279075868826),(1230,1094503917571219669),(1231,12654903332112488210463),(1232,827042477460455760500823244872),(1233,1085463728604979342),(1234,1058448728514207819),(1235,11806461196059701379097),(1236,1139516820409286813),(1237,1085494518957547718),(1238,29319698112943136232964110),(1239,8744815161660094955674),(1240,132506990485703),(1241,132506990485680),(1242,1099011912359174291),(1243,1094478076094660755),(1244,76171292834334579537576138),(1245,1094504467595583690),(1246,1094503917571219660),(1247,1058466872805515403),(1248,8296332496021207130562548075782162),(1249,103375628089503363965288518),(1250,1094498966815457414),(1251,130307833028746),(1252,127005405601962),(1253,103366643761299),(1254,1855536378965327904),(1255,702614870398582801),(1256,571996609764109550677930729494),(1257,114912589840528),(1258,100957481266335730660638790),(1260,98416425255046),(1261,8966135548799832473746),(1262,1139547607875936432),(1263,8929066404873044705419),(1264,1589806406616678432),(1265,1040432681274695830),(1266,6567734513308464062525),(1268,127008760782983),(1269,127558852591793),(1270,1121528813870399654),(1271,55497418957532510145617503549334413330),(1272,9335174031210683580598),(1273,129207784546474),(1274,34155069304946488477171729),(1275,56220363783318729667117082),(1276,13577312602188029493265),(1277,15772115115),(1278,34155733468823776722681870),(1279,12617969311018801094687),(1280,1134992876326101023),(1281,102265051004955),(1282,1080966175620202523),(1283,16912957536),(1284,12987070831177165439005),(1285,136905574121649),(1286,26296202859679909463449614),(1287,12322934001327489499150),(1288,100954161410866409458188302),(1290,8929021365024385925136),(1291,842269349062525062),(1292,6936818041062713081990),(1293,846779546095444138),(1294,824256600088977543),(1295,1135043461848514738),(1296,127008760971398),(1297,1094503917571063974),(1298,1035933472713662528),(1299,1094503917638443174),(1300,12416573610),(1301,127008760971335),(1302,101716571013262),(1303,824254950485901447),(1304,36574175471427282584936465),(1305,1139543212648366256),(1306,1139547611231781052),(1307,819711762869313590),(1308,1139544862251368636),(1309,1058470170803527855),(1310,129205167136943),(1311,136902151110816),(1312,963149692244623915106269544454),(1313,1040455770549117063),(1314,96768768483463),(1315,96217066512527),(1316,96218677125255),(1317,96768768532615),(1318,806241102067851402),(1319,6789226074625692450954),(1320,139104060244156),(1321,136905573728423),(1322,12987016787981905813536),(1323,8634116660276386717862),(1324,128655344214191),(1325,13577348635934797389872),(1326,1139516821147680944),(1327,1139547611097538781),(1328,16241221662),(1329,136904768684215),(1330,139104597115068),(1331,136905574121665),(1332,1134986279256858705),(1334,6752314571529672384654),(1335,1053925882802675799),(1336,1089954680358510679),(1337,9150449805020680085568),(1338,129208119345182),(1339,1135044011470176432),(1340,128658095595687),(1341,6936818041062713122950),(1342,14564303000),(1343,702640713217220636),(1344,1053944579198673062),(1345,1135033558256771143),(1346,1585315452715008030),(1347,792729752087707787),(1348,1044962119425318983),(1349,9298276032309361516649),(1350,79172421288017),(1351,9150675058121249792105),(1352,1058449279075877039),(1353,846779546229465235),(1354,8892389116999019921579),(1355,1094477526137757873),(1356,1062978719843836079),(1357,1089950282312196177),(1358,106115490054319),(1359,136902151209135),(1360,123615100178952994481725446),(1361,788223404419457159),(1362,1094478076094898346),(1363,1094477526137757831),(1364,101167351849095),(1365,1040432681274720431),(1366,127005942538390),(1367,127008761110662),(1368,1058472918978617519),(1369,842269899086971035),(1370,56630687883294),(1371,11437499272096421175318),(1372,101167352111254),(1373,100617059246230),(1374,96768768688263),(1375,15704998003),(1376,1139547611231748280),(1377,100065758928919),(1379,102264782405655),(1380,11437373169657520111647),(1382,11806208974138932191257),(1383,6442901527),(1384,869298093920878737),(1385,1099011913835569335),(1386,12322888959833724805134),(1387,96768768458887),(1388,1139539910891790493),(1389,112736502093620529255030818),(1390,51016718210339774570955145658269306552551841116630555230950670368),(1391,127008760971407),(1392,123315045737123898500644930),(1393,837770698042949747),(1394,1040455771018895535),(1395,842259452384067718),(1396,62128917233745),(1397,788210208870621322),(1398,1058442681200525451),(1399,1121530463808970936),(1400,1121529913650503855),(1401,129758144340138),(1402,132506923409578),(1403,13577312602188029632529),(1404,12483272790),(1405,1396207697397170198),(1406,106114617417881),(1407,96768768655375),(1408,792729753093464079),(1410,963137299869344482792256454666),(1413,794833976715789493584905240608),(1414,62128178995217),(1416,1693488165703065656),(1418,15704178747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e456082fd1061 0x10c12f84ef0eba 0x2be43b0802d0062 0x10ec271402d8e0e) (w 0x21a419682c68063 0x1ebc43940438912 0x1fe0658b0480d3 0x27c2016c02d0da9)) (q (w 0x181c21840838806 0x32e05982068173 0x1a7a08ec4690911 0xe2c02141719586) (w 0x12941b782068087 0x68657c876082ef 0x1d720dec4031441 0xd641b041bf89ce))) (q (q (w 0x906525800c8387 0x278c11a80531499 0x1fac52742f38322 0x79401f432f8306) (w 0x11a40f2832e807f 0x14c527432f805a 0x2c521b0c18306b3 0xcbe383803f065e)) (q (w 0x1d6a299c1831501 0xb2197c1a1065e 0x2c54383453d84b2 0x1eec12b86608a9b) (w 0x1d5c11e802d15d2 0xdfa2b3c75f0ea6 0x69c3f9856f8806 0x159e01687070ace)))) (q (q (q (w 0x2c522c1c0d70019 0x1b5419787070ace 0x5c2b4817e8acf 0xa9c12582850a6a) (w 0x1e842ff85930552 0x1d5457484cd0902 0xb410f87070d76 0x118200bc42d0892)) (q (w 0x2b740ba85e3091e 0x1d5c00b84ef15d2 0x1c1c35d87550e62 0x11243af802d043e) (w 0xbcc2b78ae4802f 0x1b543a98707002e 0x159c2a684f5005a 0x1b5419781a10e3a))) (q (q (w 0x5fe0d18ac0802f 0x74a197c70706fe 0x60c527448f8306 0xd62266c48f110e) (w 0x133420384b714a6 0xcbe29e802d065e 0xcbc0c88af10419 0x5c2a6802d0a7a)) (q (w 0x253200bc1a10daa 0xf5428a41a1834e 0x5ec20c432f8502 0x13541be8430899b) (w 0xd6c245453d89a2 0x54c34f4437886e 0x1c743a980170acf 0x15be1018950802f))))) (q (q (q (q (w 0x121a2c5c1830419 0x94400b40398072 0x166e00b8921005a 0x16963c584e90f31) (w 0x7f22f1c2450549 0x13a437b45f38be6 0x13dc40946018dfe 0xa9428184d28c23)) (q (w 0xd2c3ec45038c1e 0x1b6e0c783588c2b 0xfec1d5834b0e9d 0x151c07f47b587f2) (w 0x139c3ca451d8a3a 0x1f6627487668a8f 0xdac07f854b0b7d 0xadc1d040ff8142))) (q (q (w 0x74c002454b8566 0x1f9e0eb806302f6 0x17ce0b9809f0be5 0x123f5c4430915) (w 0x208c2e147f3839e 0x139c3c4482781aa 0x110c01c484189d2 0x225601a80ec90e7)) (q (w 0x9f244cc23f0a3d 0x147245ac28113f6 0x9f2460c06d00de 0x2a8a490c1b3053a) (w 0x111c271494d8366 0x25d60bd855892a3 0x9fa4ebc1e31489 0xd1c47249e793f6)))) (q (q (q (w 0x2bea165c2cb0752 0x14da4fdc5530a52 0x21442134a1380c6 0xfe41d5864a949b) (w 0x29fc35847b58f6a 0x29a43584a4f8d1a 0x1ed452783df0f32 0x21ce0f788728f6b)) (q (w 0x227c31d83490c8d 0x16c60d985b0913f 0x89a527c43d084d 0x13b43c6410f821e) (w 0x151c3cc4a6b8f2e 0x90c06488968a8f 0xe2c17e83be9547 0x24ba17ec4e109be))) (q (q (w 0x23dc32b4ac58886 0x22ac32d48f790fa 0x324328487d90fa 0x78c24748ab9586) (w 0x60c4a081d2891f 0x2b7614681789597 0xf4a572c2150be5 0x13b43a640b38166)) (q (w 0x173413c4ae98e92 0x145c1e2827a8b9b 0x110c0f8848695f3 0x91431944c98992) (w 0x18942aa4b038c96 0x16422989c68c4b 0x271e276878e88a7 0x2592186c30d08b5)))))) (q (q (q (q (q (w 0xa3c3c94395872a 0xf642d049658d12 0x10342674b0587ba 0x10d4271440f881e) (w 0x2c26146851e960f 0x2b9a27fc4ff0c21 0x42c0064105820a 0x1e4c27587108c23)) (q (w 0x2c3e277874c95cf 0x1f82589c44309c5 0x67410647e1815e 0x2aba58ac4e31072) (w 0x6642114b178806 0x98c5894b19834e 0x119e23584669627 0x276425881f0139))) (q (q (w 0x2c6e3c984e90f0d 0x2c7612283ab09a9 0x2c7e37682450e9d 0x129a590c43d09bd) (w 0xf4a065c4a50196 0xf4a591c30107aa 0x5ec5154b2586c6 0x2c9e1b2886e9457)) (q (w 0x244a594c1470cf5 0x13bc380497392e6 0x2cb627587009657 0x2afc38984f10f11) (w 0x2afe27687588f13 0x23843c54b2f8eba 0x1d22598c78d0f0e 0x1e2a599c70509e2)))) (q (q (q (w 0x1a5a59ac71509e2 0x18aa59bc6a709e2 0x1c3a59cc14702a2 0x13a438b4b3b89d6) (w 0x28043574b3d89e2 0x1b9c27886f6967f 0x1a9c27486ae9683 0x172e0b585ca9687)) (q (w 0x273e59c89cf0c59 0x1e5a59cc14711e1 0x1c4a5a2c4ef09d6 0x2d165a2871709ce) (w 0x2d1e1488167055d 0x160a5a4c1430d01 0x196a4b1c23712c6 0x19425a5c153029a))) (q (q (w 0x2c825a6c15302c2 0x2b041064b2184b2 0x193a106c18b087a 0x19c25a7c14d028e) (w 0x2d3e5a7865102ae 0x1a9a5a8c2cf0efd 0x57c31e4a6194c2 0x280c4694b538cc2)) (q (w 0xf7c3464b558cbe 0x19f41ef875096af 0xe001836a96b3 0x2d6e33783ad0ec1) (w 0x28fa5abcb570f31 0x19425aec1ed02d2 0x18a20afc15102be 0x57e0af862d029a))))) (q (q (q (q (w 0x18ec3a58a310e8d 0x2cea518c65f0e9e 0xa5c1564b3b967a 0x25e422383be855b) (w 0x1c424bccac11072 0x21625afc78709e2 0x9445e4b61859e 0x29ae4208a6a96c7)) (q (w 0x2cee59e8b3b0f19 0x2d9638684f10ef9 0x19222cdc1690b35 0x11725b3c74d0696) (w 0x12dc5294b69836e 0x2db621c847296d7 0x68c2114b6f83de 0x1d825b8c18b0847))) (q (q (w 0xf7c53f4b7389ce 0x29bc3ac4b7594d2 0x19641d6870694df 0x22ae10f88aa96ef) (w 0x2a4a2cdc59b002d 0x96458a4a938156 0x83612c820c962b 0x188a439c8e110e5)) (q (w 0x100c2524623881e 0x236e0ae88da96f3 0x2b525bdc34b0675 0xb0c1ae4b7d8696) (w 0x2dfe21686dc86bb 0x1c1255acab50d49 0x18d25c0c70d059e 0x2e163248b8389de)))) (q (q (q (w 0x19ac5c3c4ef0cb1 0x199c27886589713 0x2e3606388f09717 0x1c1a5c7c80715a9) (w 0x50434745fb8bf6 0xd0456a4b918d5e 0x2e561a68ad49727 0x199a2a5c54b0e61)) (q (w 0x125cbc7590762 0x60c4214b9983c2 0x2e760ff800c9737 0x1c1e38383ab0e11) (w 0x21625cfc2f30009 0x19bc3a88a8300d6 0x2e863b086af0c9a 0x273c31f8b490d41))) (q (q (w 0x1dbc1d58760939f 0x200c09e8a849693 0x2a1630c86170a5e 0x1a025d1c4e70f25) (w 0xd343214ba58282 0x13ac38a4ba78e8e 0x2eae128858a9753 0x1daa587cb0f0e09)) (q (w 0x1a725d6c70909de 0x23ec34b4b5596aa 0x2ebe277870c91f7 0x2dfc3164bb18f02) (w 0x1c425bfc6ad0d42 0xeac3b44bb389de 0x1c525dac7910eb6 0x2ee63ca8bb789de))))))) (q (q (q (q (q (q (w 0x2ee41d5837f0e0d 0x1c1c38a437f975a 0x2cd42788b969773 0x78415845fb8bf6) (w 0x2ef627887669777 0x2a453d4bbf8e12 0x60c0294bc181b6 0x2bb60398aec9787)) (q (w 0x2f165a58b4d0d31 0x2f1e38081610cb1 0x9ea44ac2571129 0x13b43c34bc9973a) (w 0x2ec0b280e69797 0x2ca65948698979b 0x23e256dcadb0a79 0x7fc13f48f9836a))) (q (q (w 0x60c33a4bcf8366 0x1ca25e8c8d5015a 0x19aa5e9c72509da 0x1c125eac66709da) (w 0x54c3384bd789de 0x1a72594cb2902ba 0x1a925ecc71b02a6 0x2f225edc72302a6)) (q (w 0xd45e64bdd852a 0x2f3e5e7800c979b 0x19225e1c1e51785 0x60c0e74bdf932a) (w 0x2f225f1c1e517c3 0x289438d48cf919e 0x6fe0df87609793 0x2f963c084ed0ef9)))) (q (q (q (w 0x2f9e54184eb1701 0x2fa639683df0cf5 0x2c605780b10955 0x2c9a5f5c4eb0ea1) (w 0x67c0e9436986d2 0x2fb60d8827e964f 0x73a5f7c44714c5 0x22ac0b84bf183ae)) (q (w 0x22ae23787b082e3 0x1ba25f9c86b15ed 0x514315487d90fa 0x1ac3264bf5829e) (w 0x198c0a486a097ef 0x2f643a14bf982be 0x1d9c0a9872497b3 0x1a625fec6a717f7))) (q (q (w 0x2ffe33d865b0282 0x2742600c14b0c9d 0x3143d24c03848e 0xd640024acd959a) (w 0xd2c2bd890a980b 0x30262218a62980f 0x2eea600c1451801 0xca42424bbb84ba)) (q (w 0x1a040a286a08653 0x10da605cb290e3e 0x11a44d94c0d83d6 0x1a741a486a89367) (w 0x92e125851e981f 0x2fe2608c1e50009 0x1812609c13f15a2 0x176c2e78c158636))))) (q (q (q (q (w 0x306621e8a66982f 0x300432881550ce1 0x9c42534bff97fe 0x262e0c9898a9803) (w 0x286a527c187149d 0x306e15281d70502 0xc8e19683231089 0x242a45dc2451175)) (q (w 0x7744314c1d829e 0x10b445d4c1f80d6 0x5643164c218b1a 0x306c15441598ce2) (w 0x1db40a986ac9837 0x1bc40a986949847 0x28c65188742984b 0x309e149825d108d))) (q (q (w 0x286a528c46914a1 0x30a614981b303c2 0x2a92615c19f02fd 0x19524ccc99900ae) (w 0x2fd40ac46558856 0x8a40eb8b0082b3 0x14bc2c082a9027a 0x28a411c4b018b26)) (q (w 0x68c0294bf58306 0x3401281d4985b 0x28ba617c1ff0466 0x2c9c0024c31804a) (w 0x7440024c3380c6 0x5c434a4c3580c6 0x206c1d041719586 0x1bb4506869c9587)))) (q (q (q (w 0x283437a4c378e82 0x195a61cc7570d4a 0x2b5261dc651141a 0x240c56a4c3d80c6) (w 0x1d343c08a9b00d6 0x1aac324875d0f1e 0x2a6e035813c9207 0x30fe03581dd0ff5)) (q (w 0xa9411e81d7173d 0x1e8c09d4b9f854e 0x21545074c41854a 0x2c2e58582a8941f) (w 0x162a621c0f90275 0x2c06d4c45833e 0x2844374c47800e 0x25c4374c4986ee))) (q (q (w 0x145c3cb43838706 0xf54140845f0a0a 0x38c04b81388a0b 0x1e7c07840978182) (w 0x2c543486f825a 0x226e0d9889a950f 0x31360318c4b800a 0x22ba627c52f0279)) (q (w 0x153c3d785890bf2 0x2602628c24f0aa6 0x154c2a787af0b12 0x260e2c489829303) (w 0x7f2427c349109d 0x862218c4310aee 0x1c4a10cc5a105ca 0x30bc11c45778366)))))) (q (q (q (q (q (w 0x314e0d98183046a 0x1aaa62ac0bf1575 0x18c14080bf0ff6 0x7842ac85650e52) (w 0x60c5148c5303ae 0x315e0d98bf51736 0x1924394814f0d55 0x315c5cd81e303c2)) (q (w 0xd640f1890298af 0x60c5148be3155e 0x10245fa80bf1862 0x1dac4ac868b028e) (w 0x240a62ccc570d56 0x7845b880bf064e 0x71c56581e503c6 0x71e62b8c590812))) (q (q (w 0x29c45b382cf05fd 0x1d43c0866b02be 0x340e98a43123a 0x1d340d881ff0306) (w 0x21620afc76b0d56 0x2f743358b4f14e2 0x1e0408580d7059e 0x18c0128adf001a)) (q (w 0x1d743a681d30476 0x57c0c1876b0d56 0x10240d8875d038e 0x29aa0afcc5718b2) (w 0x1ca20afc15f18ae 0x51c0a9868b1352 0x314409e41c7827e 0x18c3358795018e)))) (q (q (q (w 0x162c0e9825704b2 0xfac5d587290306 0x1aac3b581c70eba 0x310211dc15f168a) (w 0x162c0e9823d00c6 0x2eac39488610306 0x3e45a2876b038e 0x1aac389823b0d16)) (q (w 0x57e0af8c4502be 0xd8c569423b8dc2 0x7fc054827e85ff 0x26a60ff823710c3) (w 0x8e411b818f1739 0x2eae41a839e9487 0xe7417fc4ad05fd 0x310612c823697bb))) (q (q (w 0x121a4a4c1951291 0x122a622c4431822 0x209a505c4431416 0x30442454c5781f2) (w 0x24ac5894c118886 0x316e514800498b3 0x21f2018c031080d 0x2f24415487d91ee)) (q (w 0x317605e80e89057 0x214c4a5879b0811 0x16bc3404c5f8886 0x2f52630c71f0e12) (w 0x200c3df83ad04c6 0x2f4c59782a50b22 0x297c2884c63847a 0x6cc3694a5f89ba))))) (q (q (q (q (w 0x319e277870518cb 0x31a64f8888b0e9a 0x31a420384b714bd 0x297e62f8c0908d2) (w 0x297c62fc26115d1 0x1d34633845894bf 0x1172633cc5f04c2 0x2fbc16343cb8796)) (q (w 0xf2c28a84bd0416 0x23d413e82791396 0x9843a684ef0e0a 0x68c0ce88428797) (w 0x142c3698a2909ca 0x1d3427787050796 0x319462f8c6704c2 0x9843a684ef0e0a))) (q (q (w 0x7d461b43cb98be 0xf2c130840689cb 0x272421e89448797 0x1d3427787050366) (w 0x10f4429494584c2 0xf2c369894515d2 0x1b4e0a58acc8797 0x13424a2c25906c1)) (q (w 0x78c00246df8dbe 0x2b360c180049397 0x10825f7c1b31835 0x1c6a4aac95505de) (w 0x31c1ce4c5f963e 0x2b7c4774c658762 0x31a60f081d298cf 0xa943d6814b11a5)))) (q (q (q (w 0x1eb60a585930a5e 0x2a6a54ec2511539 0x250a635c64f018e 0x78c0e74c6d8522) (w 0x31be004800b00ee 0x24a611c892909c5 0x6cc0f48a290561 0x31ce5f7800498e3)) (q (w 0x272263ac3fb0ea5 0x31e60d98c7783ca 0x1a7c33f81470ea5 0x55c3a9459b8b36) (w 0xa4412e867f0cc2 0x166c0f682af0562 0x159c3a9459b827e 0x122b3c59b0e3a))) (q (q (w 0x56c33f859b95fa 0x2d4c31e81630e3a 0x20020b1c5670ea6 0x1b522b3c03301b2) (w 0x22a2073c0e71452 0x6ac04581cd0886 0xa9c11e882d03ae 0x4e42a78589054a)) (q (w 0x39c05f802b004a 0x49438e80330ace 0xa04148812304ea 0x414079869f02c6) (w 0x22e12e89308067 0x4ea019c1210065 0x1fe415240e78f56 0x49621c848a820b)))))))) (q (q (q (q (q (q (q (w 0xff20d5cc4f0c31 0x173c26a82a908f2 0x154c2a787af0b12 0xe4e1c980bc839b) (w 0x159e16182f718b9 0x214c50583a30c4d 0xb62313c163096e 0x13a43b047ab8052)) (q (w 0xbc43d58b268ff3 0x1d844298ac11003 0x10f40c38a4f09d2 0x6cc23a48a98eb2) (w 0x22a420180831263 0x20e36a8477005a 0x1842454c7f90eb1 0x109c13d8b538052))) (q (q (w 0x297458c81a7093e 0x61c0f08c690aca 0x1b5401682931472 0x18f2627c4771152) (w 0x42c0ee800d1316 0x127c1a4827b1616 0x6c40c38c670ea6 0x2c2a62ec74102c6)) (q (w 0x1d4c1a48c5d03ae 0x11dc0b180051472 0x153c4854c5d8e82 0x306c0f185890c7a) (w 0x3cc36a81631436 0x31763a08c5d04fa 0x18c4b0c961084d 0x61c4e481d50346)))) (q (q (q (w 0x11fc3f3822898f7 0xc14225833d00fe 0x158c21389a10592 0xf6436f88370856) (w 0x295448f83d507ba 0x140c387530692 0x212c3d7886b1006 0x16342c78591101e)) (q (w 0xa54152867f0b12 0x1d543a08c5d0502 0x1bbc0b187310d76 0x1d643af8411005a) (w 0x313c416871d1152 0x2272041c69f0106 0x8a4031844b82f6 0x58c2a7880f027a))) (q (q (w 0xf3e1e784aa8dbf 0x6cc0c384231391 0x20c20186d50847 0x2fc452d4083805a) (w 0x163c45d886b02f6 0x20b42168c1b0b1a 0x27c4614875f0e3a 0x6cc22c847508be)) (q (w 0x11dc01686ef02c6 0x14aa627c0830eae 0x1d7c416842d161a 0x1fe2295c71d02c6) (w 0x67c31e852b02fe 0x1d5c0eb81e303c2 0x2c3656b800c82ff 0x6aa454cc4f1151))))) (q (q (q (q (w 0x18c268869f02e2 0x1d7c63484ad085a 0x8f412e81991472 0xb452e829313ba) (w 0x2baa0d5c47702c6 0x774079863d136e 0x164c29782a90276 0x12b40d884d10c32)) (q (w 0x11dc0b18a391436 0x30040e74c5d80c6 0x22ec268817b095a 0xa04152858d0f5e) (w 0x1d7c416842d18ba 0x6ac38e86ef02c6 0x313c3ac817f1152 0x6ae0418757005a))) (q (q (w 0x9c45148b6b039d 0x22ee25b88491472 0x14ae38e81dd0a55 0x74456b81b11389) (w 0x22a445d869f0356 0x20c627875902fe 0x19820bfc02d08ee 0xa7434f86d30066)) (q (w 0x23f413c80f30502 0x14ac56084df093e 0x28a40f081a30e3a 0x1d5c37781e30c7a) (w 0x20c0bf84050366 0x2acc47e4033805a 0x13ec48941ab8366 0x17d43a0875314aa)))) (q (q (q (w 0x105c2f587a11006 0x127c0d544fb82c6 0x13ec216875f14a6 0x73c0bd83ff0eae) (w 0x306a0d5c4050366 0x1c74416875f1842 0x6ac3b08c2916d6 0x5ec3ab86ef02c6)) (q (w 0x6cc01981cf0332 0x20c016817f080a 0x20e49588388067 0x164c15282110a41) (w 0x76c20084d10c32 0x6ae1a483fc82ff 0x100636a80330eb9 0x13ee23683091089))) (q (q (w 0xc622c8031063d 0xc4270850b12d1 0x2cbc0d984fb1256 0x20b411e848d0daa) (w 0x1c7437782430cc2 0xc624681bf005a 0x100222ccb730801 0x10ac57b40318062)) (q (w 0x16245f78b2e8a43 0x1004246803102c6 0x14ae01686d50e3a 0x65c09d80630ab1) (w 0x23f40798ab30d3e 0x2cbc11281b303ea 0x58c295854f101e 0x123401686d50dde)))))) (q (q (q (q (q (w 0x1002018c0310802 0xcc36a4401957e 0x11d455884068a57 0x1a7a23ac1b30526) (w 0x11d44b446d38276 0xc420081b30a56 0xc601686d508ee 0x1b540d981e1039d)) (q (w 0x2cbc018817b005a 0x144a200c6d50066 0xcc5974475953e 0x16c2295c6d50892) (w 0x1a7c637813b0416 0xa0415385890a9e 0x67c0d18ac112d2 0x18c200871d02c6))) (q (q (w 0x6cc0e781d70ab2 0x1d64018817b005a 0x116622c86d50a56 0x6cc2ac8c6f0415) (w 0x1d64018817b005a 0x1b4a2d8c6d50a56 0x23f2369c16301e6 0x156403186d30b62)) (q (w 0x16242a7803102f6 0x1d6422c882d17de 0x1b54200871d0a56 0x1b54019802d02c6) (w 0xce0d9888a8063 0x1094177c2ef0f55 0x10e40c3812503a6 0xb40198b2e8803)))) (q (q (q (w 0x6fe0df80310eb6 0x6fc2048c79080d 0x6fe018875b005a 0x1472212c10907a5) (w 0x1a42c64459807a 0x6fe0df86d480d3 0x176c29787ed0d3d 0x58c3a9895707fa)) (q (w 0xd04295c0630cc2 0x97447081d30916 0x7bc1558199034e 0xb437786d50526) (w 0x14aa2d8c0310eb6 0x5b4434834b01d2 0xfac41887530726 0x1d4010863d0e82))) (q (q (w 0x6c40068a4b15ae 0x14544da81e51436 0xbec0b685668a57 0x15262a483d285f7) (w 0x424085824105f5 0x1ef418789570a92 0x122c3a983410386 0x11bc28482c7088a)) (q (w 0x12ec256875f02c6 0x79450d81b30362 0x20b429581e5023e 0x16c401681bf0dde) (w 0x282a08fc0310eb6 0xdc120c8b10f3e 0xc43ad811f096e 0x2784313411f837e))))) (q (q (q (q (w 0x110c560823d0ea6 0x2a8217dc71d02c6 0x34609d813d01a2 0x1b431e807f0dbd) (w 0x1a7c3a080d100d6 0xf641da85a1106e 0x1d541fd83fd07ba 0x153c0b187310d76)) (q (w 0xb1c138861280ff 0x494222897b080a 0x1fc3a944458916 0x6fc37784450682) (w 0xb40f282950cfe 0x16243af80310eb6 0x20b415285911006 0x16c438e81630502))) (q (q (w 0x6fc17d889111ce 0x16c414080310eb6 0x12241a08c7480ff 0x200c03f83d50a1e) (w 0xbec41682a50b22 0x16c438e81bf02c6 0xc43ad81e50502 0x121c03482a480ff)) (q (w 0x12dc285875f105a 0xa040f2807f095a 0xc43ad8163023e 0x1b542d8871d037e) (w 0x25ea03fc7f900d3 0x1fc3ac81b303ca 0xc43ad802d000a 0xc40f2875a80ff)))) (q (q (q (w 0x40414e411f8daa 0x1f940068c7104fe 0x122c57681850112 0x6cc0e881cf1522) (w 0x6fc034807f08e6 0x1b54018875b023e 0x2a1c03b4089805a 0x5c4580410183a2)) (q (w 0x21bc2ed871d105a 0x4ac09483fb0522 0xd741e983d507e2 0x128c34f80390ea6) (w 0x1f9444380550096 0x58c08088fd0c3e 0x122c1a0832b0dde 0x9c04484871522))) (q (q (w 0x73c0cd8a2903a2 0x1a403f84730366 0x47c018875b037e 0x1eaa016c02d0daa) (w 0x29e442b81d311ae 0xe941d485a08063 0x162430788e88073 0xde424889c280d3)) (q (w 0x1b9a03fc5bf0736 0xd9c4f7408989de 0x207c04e839b057a 0xff42e784f11096) (w 0x86c4384101859e 0x25c07180110382 0x47e09e80e50552 0xa9c15281d90495))))))) (q (q (q (q (q (q (w 0xd441aa88368253 0x58e63680048257 0x54c32386890e4e 0x6fe3b48151028e) (w 0x28a20ecc1450b5d 0xd6210dcab90362 0x92e0c181e104a2 0x1e3c5fa81b31795)) (q (w 0xa9214ec183117a 0xa044b8411f823e 0x292c0318bc1027a 0x52c11e80bf164e) (w 0x1c9c334819f0d52 0x95c14e823104a2 0xd563d282a485f7 0x75461880510019))) (q (q (w 0x218413f8183053a 0x53c3fd435d853a 0x78432387270d52 0x30bc031807303ae) (w 0xd7411981d5039e 0xd7614e80bf0502 0x8cc0ea8051185d 0xd7413c827d06cf)) (q (w 0x101446a435d853a 0x6cc31881911196 0xbec4e384738362 0xd740d98787053a) (w 0xbee44684e2853b 0xd7635589170df5 0x2372295cb4b0e3d 0x12541ce450f8a1e)))) (q (q (q (w 0x154c3d7881909a6 0xec4062882712fe 0x14c36d800c892b 0x18b43f187fa8a93) (w 0x15940ea828100c6 0x8e405f86370362 0x8d40ff854903ae 0x13b432245498306)) (q (w 0x18c4324854918a6 0x13b432445498306 0x159e3228a4b117a 0x18b4140814b0209) (w 0x3433a80bf1782 0x6c40d980630ace 0x28a40cf8b270c52 0x152431b823d04ae))) (q (q (w 0xdaa082c1830496 0xdd61cf83a106ea 0x26522a4c0f90d15 0x238c1ce45678366) (w 0x16c642683fc8b5f 0x160a309c7a317dd 0x2a3c240458381b2 0xbe017847e8c4f)) (q (w 0x21e076808701d5 0x1366249849909b1 0x14da33ac81f00c1 0x10a369c0d51586) (w 0x53c61f40438f3e 0x80461682fa8dab 0x2d8217dc233045e 0x2cbc5748bd500d6))))) (q (q (q (q (w 0xe8c5fc8a6117ca 0x123c0d1810509c6 0x156436d840916e2 0x36455482330402) (w 0x416002822f173a 0x1a84295c14b0a55 0x18a236dcbc50cc6 0x139c33546df875a)) (q (w 0x6c45f146ef8cde 0x1eae08280050f4b 0x29b23f1c92b01b5 0x15923fcc1050362) (w 0x8ce00281050466 0xcc217dc2fb0209 0x142c3fc80550096 0x137c1af87e30722))) (q (q (w 0x8040d181e309c6 0x8bc3d5800703fe 0x1417d8233020a 0xa9a025c005128a) (w 0x162423e872712ca 0x1562aa854f10d6 0x41644f8a8d0ed1 0x86e025821b0009)) (q (w 0x2f82117ca9d0009 0x8bc138800503c2 0x8bc5668234845f 0xf04252422f84a2) (w 0xd042448c0e8467 0x1c34275878485f7 0x92e12580048663 0xac21afc34d0679)))) (q (q (q (w 0x3241cf439183ce 0x1c123f1c3ad0f57 0x12c11c47f997d6 0x21160138b62905b) (w 0x196a426ca930019 0x1624152872b115e 0x21be2a9854f0f5e 0x12446c2010f9d)) (q (w 0xbfc632489f8362 0x22ee13a8ab29153 0xb3c62c84b517a9 0x121c5f283410656) (w 0x7943dc84430916 0x57c597876b0df6 0x10244708bd315d2 0x277c4c6432b94d6))) (q (q (w 0x2f94167835d01e6 0xeac0f28401038e 0xe245978a610ed6 0x10242608ae902be) (w 0x29ac36b87950f12 0x26141cf41c78656 0x2f9406a8245059e 0x100453086fb0756)) (q (w 0x1024574815f165e 0x5740f2832b0f2a 0x2f4c28a82950d16 0x1e2453581c7114e) (w 0x26042e141c78ed6 0x2f921aec3ab048a 0xe7c32482cf181a 0x173c297881f1536)))))) (q (q (q (q (q (w 0x3540a383f90bb6 0x2cbc53086fb0756 0xcac3ca8ae902be 0x1a2c3b5883107aa) (w 0x1453581c707d6 0xcae1d587c0838f 0x29ac0e3829308e9 0x2b221c4c0050f12)) (q (w 0x1f9c05085191132 0x207c29b89ff00da 0x173c168852f0b02 0xff447289110bb6) (w 0x54c3bb873b0d8a 0x8fc2f9447581aa 0x1bc3f38ac90456 0x14bc2c0853700da))) (q (q (w 0x30f41c644c181aa 0x98c3dc84e317ca 0x29c41d184090b72 0x76c23a83ab0f2a) (w 0x2f4c002815f0df6 0x71c3c783490712 0x1dac5978ae914c2 0x14bc26085c288eb)) (q (w 0x1cec3c4826508ea 0x2f4c0a98b2f15d2 0x1bec530876b0712 0x8aa23ac00502be) (w 0x1bc32485f30896 0x2a6c11f806300da 0x160415485370b86 0x1e2413285930a5e)))) (q (q (q (w 0x2f4c0a98ae90e76 0x1bec06a876b0712 0x2cbc530800502be 0x1414631444b88ea) (w 0xeac215879509c6 0xff4240847f0746 0x112c2ed85ff07f6 0xe245e9815308ea)) (q (w 0x2cbc530876b0692 0x71e0e3878f15d2 0xf741d488df10fd 0x29541fe848106f6) (w 0x17fc2ed85b90692 0x29ac14a86870ece 0x13b439b87730f12 0x29521bdc4c7038e))) (q (q (w 0xdec3b38349005e 0x71c2768a6b0f0e 0x2f92017c5ff0bb6 0xe7c16482cf0842) (w 0x31645ea8a6f018e 0x29ac204851708de 0xdee22181c709da 0xd2c1c4c92f0c89)) (q (w 0x2c4c537444b8682 0x112c1fe44758746 0x176c0e384ed08ea 0x13b401787670886) (w 0x12f4532402f838e 0xeac1fc444b8586 0x14543b383d508eb 0x13060e384ed14d6))))) (q (q (q (q (w 0x1e1a282c1eb0915 0xd241a5842b0712 0xeac1fe84cf0682 0x13b43c586190bb6) (w 0x13043b384ad038e 0x71c276878b0bb6 0xcd41b4839a8713 0x2c141f9806d00de)) (q (w 0xeac1fe83f90686 0x16242a78767123e 0xa0414a82a70d0e 0x1b043b9878914d6) (w 0x1e2c2ed85c90e6e 0xe240e384ed005e 0x2ab45f2402f805e 0xda609e8ad5017e))) (q (q (w 0x18c035848f0c89 0x1411e852f06d2 0x13b43c582450dee 0xbc2c982a9038e) (w 0xe6a1b4c5cf1096 0x10ac1678415092e 0x7ac179848b17ca 0xd241a587870c8a)) (q (w 0x207c3d083690682 0xeac002823d0b9e 0x13b43c582450dee 0xbc2c982a9038e) (w 0x286c4338a1686d3 0x1e1c32281eb0be2 0xda41fe83490696 0xa9c140823d0756)))) (q (q (q (w 0x1bdc1278667000a 0x164c154878b048a 0x1e240e384ed005e 0xda60e384ed0ece) (w 0x26c069811708b1 0x242c0358a9b0102 0x9f40d88a428137 0x14dc07980bf0dee)) (q (w 0x71c276813b027a 0x146458441178f12 0x123c10580951182 0x1dcc13280f304f6) (w 0x71c27687370d82 0x1b403187890502 0x2fc55c43f380de 0xfcc2e181390dee))) (q (q (w 0x85c04d8645022e 0xa9c002823d0502 0x164c297853b0552 0x1b043c48265005e) (w 0xbe0e384ed0e6e 0x1c941498a9f0009 0x71c2768789005e 0x1b64537402f94d6)) (q (w 0x2b541fe8be50746 0x15542a788070b9e 0x71c27687670a6e 0x11c418885dc8137) (w 0xf5436c851717ca 0xff452a83a314de 0x153c40c88070b9e 0x1cdc36085530aaa))))))))) (q (q (q (q (q (q (q (q (w 0x71c27687670f0e 0xa2c44b411794d6 0x230428c851f047e 0x9ec0fa820b012a) (w 0x1bc08b85c301e6 0x2f4c0ed809b00da 0x1dcc3c4826513ba 0x75c3c387370d82)) (q (w 0x1bdc06a8a6b005e 0x8d208bc1c709da 0x1e240c188950096 0x17c4467404b84b6) (w 0xe8c02580bd0212 0x219c5f282cf11ca 0x1d9c225825b05e6 0x1e240e384ed14d6))) (q (q (w 0x2f944c588ce8097 0x257448882cf01e6 0x1d9c0258bd514de 0x77432280050f12) (w 0x75c08b825517a6 0x71c276802f0f0e 0x199c12d8ab8805f 0x1401780bf018e)) (q (w 0xbe0e384ed022e 0x2b34025c82d0469 0x45e3c48259017b 0x2f920edc81f0499) (w 0x2c646198bd516c2 0xeac0eb835904ae 0x29843b38c0b06d2 0x140c18ae9165e)))) (q (q (q (w 0xa5420481170f16 0x71c276829317a6 0xe7208bc78914d6 0x2a8c064849914de) (w 0x162440f80df165e 0x45c37b8243054a 0x13b414a868702aa 0xa4c5e98281038e)) (q (w 0x1d9a0aac78914d6 0x354016421782ba 0x204c2498a61112e 0xa043c58245042e) (w 0xa54343829317a6 0x45c37b878914d6 0x191212ac1c709da 0xd241a587870992))) (q (q (w 0x2f9406a82cf11ca 0x2cbc57487b914c2 0x199c08b86f70812 0x1a1c0ae825502aa) (w 0x2f4c0e384ed052a 0x143c48a6b0526 0x9560e384ed0ece 0x2c142d0835107f5)) (q (w 0x16442a7880301a2 0xed41d982a50b12 0xd2c04d40d1848a 0x3443c58b2f15d2) (w 0x1b043b986450ece 0xa4c5e982810e6e 0x29ac3c482950d0e 0x71c27681170dee))))) (q (q (q (q (w 0xd3c01c40d184aa 0xd043f5878708c2 0xd4639b86c10ee6 0x2c1452f84610f0d) (w 0x8fc1a883fb0136 0x153c2c485cf054a 0xea406a85370ff6 0x1cdc3608773165e)) (q (w 0x1a1c1498bd30502 0x1bdc5358789052a 0x1d9c12a83a3022e 0xb204dc1c709da) (w 0x26c1a8c78b0756 0x78c12a81170ece 0x26e06881c709da 0x199c068c38d03bd))) (q (q (w 0x18c12a83a302aa 0xd440e384ed0136 0x71c2768255022e 0x29840e384ed0ece) (w 0x45e10b86868137 0x2f4c08b809b0009 0x1e245358293052a 0x12a04dc1c709da)) (q (w 0x5560c4811784b2 0x77e0ee86251215 0xba10bc0750009 0x51c59882558692) (w 0x12fc34384c711c2 0x2104535896b07d6 0x2cbc574809b0f12 0x71c276876714c2)))) (q (q (q (w 0x82c13b80b286a3 0x24441d5878a8167 0x4243438147005e 0x25a4059827b01e6) (w 0x11c41a483e7064a 0x26c3c48a6b0f0e 0x1bdc06a876715d2 0x2cbc53081c709da)) (q (w 0x304c24a8686864b 0x3cc084823d17aa 0x173413d8847184e 0x2984597809b0f12) (w 0x210423b8b3114d6 0xc3a1d4c1c709da 0x25a410580b30016 0x1411e88468167))) (q (q (w 0x13042ed8581044e 0xfac2848687028e 0x2cc41d481f50166 0xd44192847708de) (w 0x26c3c4884114d6 0x13b437b80d50ece 0xc3e5978a61038e 0x131c12286050711)) (q (w 0x1bdc06a8ae90136 0xc3c5fd8bd3165e 0xd4653081c709da 0x14241a882410f15) (w 0x13b43c481f50166 0xc94237809b038e 0x20641bd40b394d6 0x170c1ae85530f16)))))) (q (q (q (q (q (w 0x2cc13d80f3078a 0x26c3c48a6b064a 0x1bdc3b38b2f15d2 0x13b41878bfb17a6) (w 0x1e1a059ca61038e 0x90625f8c4504aa 0x29ac1878bfb0166 0x29845978ae90136)) (q (w 0x2ce0e384ed0ece 0x2ba404d824114d5 0x8bc5fd8767165e 0x71c27687890166) (w 0xbc289424194c2 0x26c53587870692 0x2fec3b38b2f15d2 0x13b43c480b3045e))) (q (q (w 0x12017ca61038e 0x199c05f82559576 0x2fec3b3895d11ca 0xb3c5308789045e) (w 0x71c276891917ca 0x2ba401784090166 0x69c602430f965e 0xc3c1a0848b033a)) (q (w 0x1e2c1b483ab03ae 0x2f4c3b38b2f15d2 0x1e24059822f17f6 0x71c276802f14c2) (w 0x12c0cb8868838f 0x112c12c8c09058e 0x29ac017846f038e 0x904059809b0f12)))) (q (q (q (w 0x26e2398236805f 0x2ce3ac8b970739 0x21840e3c10d0019 0x9d40178aa7046e) (w 0x344228a2c845f 0x9d4117810d0216 0x2ca117c005005e 0x12b440f8ad306c6)) (q (w 0x2e5c15288130b12 0x1c943c586670296 0x94412c82570d4e 0x22fc05f8473047a) (w 0xa04002822f111a 0x211459340b3805e 0x26c0c188bd109a 0xbc0598aa51332))) (q (q (w 0x2664426409b800a 0x6440dd88608167 0x232c46a8405001a 0x8dc44f822f805e) (w 0x9060178aa70c62 0x8bc120810d117d 0xbc5538631046e 0x21bc454872a845f)) (q (w 0xa9432d871d04b2 0x154c2a788190b12 0x134a120c23d0272 0xec440f87af17ba) (w 0xa9435685890b1a 0x194434f869904b2 0x8f41498bff0482 0x94439642418502))))) (q (q (q (q (w 0x234c2a78589054a 0x1a3c3b0866f0282 0x13a401782411686 0xa04117823d0136) (w 0x3cc0e380d90212 0xbc55288bf10c2 0x2c9c0dd41c7817e 0x2114003822f0462)) (q (w 0x2632120c1c7005e 0x69c42d82d90582 0x2f4405684050936 0x9d411781b1001a) (w 0x71c01782410166 0xdbc06d40ad800a 0x176402c83d2861f 0xc3c5698b27116e))) (q (q (w 0x16242a7813d00c6 0x1cb45a1814b054a 0x95c05682510cde 0x2cc140827504b2) (w 0x2fc11881c70482 0x8f404d84e9005e 0x26e017888d045e 0x2b638084f10e49)) (q (w 0x5c1d58bbd1771 0x1c0c28e41c7898e 0x10400881130d6a 0x25c07280e304d6) (w 0x14bc2a282a5027a 0x23341ce85c90b26 0x1472117c0c70296 0x10400881130d6a)))) (q (q (q (w 0x25c07280e304d6 0x14bc2a28139027a 0x2cd426988130c32 0xadc25484ad096e) (w 0xbc063822f06c6 0x26c59b814b1676 0x2e2c05680170463 0x17ea120c23d0136)) (q (w 0x26c125824104b2 0x212449384048483 0x2cec01782519582 0x8c2120c2410136) (w 0x2e2c2a685fb049e 0x90412580ad166a 0x96c12842318136 0x8c404d8b3b005e))) (q (q (w 0x94655580048483 0x2fec0a984f10e11 0x13c43224275815a 0xf541fc43258c6a) (w 0x95c128840486a3 0x2f0c5af43698462 0x173c11e81ab12c6 0x12ac1e0881f130a)) (q (w 0x90459a81c7177e 0x2b45998231000a 0x2cec01783690496 0x20bc5b242318136) (w 0xe741cd80bf059e 0x92c0e38b330462 0xd8c1208b35000a 0xbc1b4854d0956))))))) (q (q (q (q (q (q (w 0x71c2d742318136 0x9d2120c54d177e 0x26c59b82310496 0x19e427886868137) (w 0x1414b8ad08463 0x51c0a88231064a 0x4fc5df8b3704ea 0xa542f442759676)) (q (w 0x302c0f682ae86d3 0x302c149813f139e 0x50c31b437b86d2 0x5660ac867b0d32) (w 0x2d0a1bdc37b04e9 0x1a1c12e86670282 0x9745c8866e8713 0x13a41c443a98522))) (q (q (w 0x9d4148837b0752 0x19140ad87668713 0x1dba1d4c68703da 0x1a3c0f6864d02b6) (w 0xe2415883a909d2 0x9d41bd813f0522 0xabc0f085cc82b7 0x56e13a813f02b6)) (q (w 0x2d0c1c4c1530edd 0xea60ad837b0e5a 0x13a41bd8bfb1685 0x1cb20adc15b0752) (w 0xdee5fd84e90712 0x14aa1c4c4b70949 0x5045c640df81be 0xea612f88728283)))) (q (q (q (w 0xd9a1dac151180d 0xadc624436784ee 0x10060f2840087e7 0xd720efc34d03bd) (w 0x53c60f435d82a6 0x77e0a781de8897 0xb222cc7a90275 0x12560ad809b0b86)) (q (w 0xe8c24bca090ecd 0x144c586448983 0x75c5838b1b03ba 0x142616787488993) (w 0x1df425583630742 0x35426084c9080a 0x8f4122878b005a 0x16242e782a7054a))) (q (q (w 0x12542a9854f1032 0x1e3434386f7051e 0x56c04d802f0e4a 0x42c006810901e6) (w 0xe82147cb3b021a 0x101425583631506 0x12542a98819005e 0x130637f80d501e6)) (q (w 0x132604d828f09d2 0x74c0ee80291499 0x75c0c9898b0c9a 0x3426480050822) (w 0x1cb459d810d0216 0x270a264c28f09d2 0x10cc15d82df05d2 0x27fc01c876e8577))))) (q (q (q (q (w 0x60411581fd0146 0xaec24080550632 0x12342088b071636 0x340078265005e) (w 0x14a439f810d0216 0x155443585531032 0x149c11e80d5098e 0x15a42ad85bd0ae6)) (q (w 0xa3414585350bda 0x2cec084868f054e 0x162415486c90ef6 0x156274872d0a9e) (w 0x2c1215dc09b0981 0x1dbc1fc891105ba 0xaec02a83a3122a 0xa9c146828b0a4e))) (q (q (w 0x56c01680d50992 0x424347873f0e5a 0x173c2c4877b0d92 0x13a437f84950a9e) (w 0x3cc59d809b051e 0xaee209818080ab 0x7f429e80a30742 0x14d42b986070ad2)) (q (w 0x35456488270ab6 0xa940e0828b005a 0x1543cc82450552 0x1ebc29488190b12) (w 0x1dec24a85530a9e 0x1cb434786ff0d92 0x123404d828f09d2 0x3cc132815b005e)))) (q (q (q (w 0x42c006800f0212 0x1e6202acb3b021a 0xaec11541fd9692 0x15b42de836b0146) (w 0xf741bb8b05057e 0x1dbc051c2df07f2 0xd8c25484ad099e 0x1e640fe839d122a)) (q (w 0x3c0ad802f091a 0x153c2e785290f5e 0x12542a988190a96 0x3cc086810b001a) (w 0x2cec084868f01aa 0xe8c0d5428f8ef6 0x2dbc44187511636 0xbc0ad84ab080a))) (q (q (w 0x138c21e8a828577 0xb7e4ff83a10746 0x35412f82bb06c6 0x153c2e785531032) (w 0x15414780f3092a 0x14243be428f8ede 0xe841d184e3087a 0x12542a9881913fe)) (q (w 0x1d9a15dc0d501e6 0x1d2458d83a30356 0x12ac2028b6f1106 0x173c0ad82bb06c6) (w 0x13a407984950a9e 0x97c02a802f051e 0xeac3b3405580aa 0x1a1c02a84970f16)))))) (q (q (q (q (q (w 0x153c2e7828f09d2 0x424079815b092a 0xb1447540559676 0x9fc45b84c507a6) (w 0x2d24409428f84f6 0x9ec25687990502 0x12a4147872d048a 0x180459d815b005e)) (q (w 0x27fa147c7990136 0x6457242bb9692 0x10456488a309a6 0x340d886e485d3) (w 0x862219cb3b001e 0x10cc29185250c12 0x9fc34780f507b2 0xba4122872d08c6))) (q (q (w 0x1dbc1fc83fd062e 0x170c29b80411692 0x14bc2c085cf0c1e 0xdbc15d85c9103e) (w 0x12343cc828f06c6 0x2cec132815b005e 0x1cfc04d860100aa 0x1e4a10cc77b0d92)) (q (w 0x4ac1a9864d0b96 0xf6455085190b42 0x1cfc231868f01ea 0xa3e18b877b0d92) (w 0x8fc2f987e70455 0xa3c15dc72d054e 0xbc24683f907fa 0x10439f80d504ca)))) (q (q (q (w 0xa040ad85c30a6e 0x26c300805504f6 0x10ce3b7823d1676 0x45458282e701c1) (w 0x2a843b788c907fa 0x19bc12187fd0d1e 0xe7440f85cf0866 0x1b2439f80d504ca)) (q (w 0x56c2e184e90ef6 0x26c300805504f6 0x3862c085451676 0x2a8416383110071) (w 0x118c404868f088e 0xe8c3bd86c90e7e 0x123415d843396b6 0x10439f80d504ca))) (q (q (w 0x9ec14085c30a6e 0x56c2c080e10ede 0xdb41b184e90432 0x26c3008055005e) (w 0x172416f40e19676 0x86406a823d01c2 0x26c300836309d2 0x1cb4219876e81c3)) (q (w 0xfe414783fc8577 0x84c071866f0ede 0x16042e788a30be6 0xe742e4881f0a8a) (w 0xa94396825f0576 0x354132848d01c2 0x10427482190e7e 0xd8c0ad85c30a6e))))) (q (q (q (q (w 0x9ec140802f06da 0x2cec04d860100aa 0x1474020853681c3 0x3401481d28427) (w 0x6c43dc8a79149e 0x1b543a8428f9676 0x794396864d1636 0x38215dc1e103c6)) (q (w 0x2a0a070c5930a5e 0x3541d082c9149e 0x101415d828e85bf 0xb7a147c02f0956) (w 0xa3c1b180e10b92 0x1c004800f0bb2 0xa0410c878d01aa 0x180402a827f04f6))) (q (q (w 0x32070cb3b0136 0x2cec017836f113e 0x2d6c619884e851f 0x187436c84e31636) (w 0xb2416c88c311ae 0x10f40028187149e 0x38414784ab080a 0x56c13f876f0ea2)) (q (w 0x26c30080551676 0x1e2a070c02f0432 0x2c6c152824514ee 0x153c0eb81dd0b12) (w 0x1d2210cc13d0ff6 0x3540ad821900d6 0x180402a827b0502 0x13a43928b3b0136)))) (q (q (q (w 0x1184570421981c2 0x2c6c1658a55047e 0x173c5b68767054a 0x1fec3a4854f0b12) (w 0x78c0e98063027a 0x1b0406a815b030e 0x9ec14087370ee6 0x2cec04d860100aa)) (q (w 0x8643228725000a 0x3211fc0e109d2 0x12ac1b7828f93ae 0x2cec13f81b1005e) (w 0x864322823f080a 0x180402a80e109d2 0x291210cc0050136 0x1ac369423f83c2))) (q (q (w 0x8fc32242bb859e 0xdbc00687490576 0x10143be84ab06c6 0x13a40d8815b005e) (w 0x180402a827f01c2 0x8640028b3b0136 0xeac441878a847f 0x173c3b38a090746)) (q (w 0x74c031813d0a9e 0x1a1c0f0823f030e 0x13a4002821908c6 0x56c02a80d501c2) (w 0xb404d86011676 0x1f643b740558136 0x15602a8b4281c3 0x8541c280990861)))))))) (q (q (q (q (q (q (w 0x91c44080e3044e 0x16042a283b10192 0x85640f860f0b92 0x86628a8351177d) (w 0x167a11fc59f0ae9 0xe0417281790e06 0x5bc1338211062e 0xfe420784d309aa)) (q (w 0x173c3078229044e 0xe742e4881f0b02 0x5e60e083ab0482 0x9063b984f10e15) (w 0x164c15281790551 0x91414f839d0b92 0x13c438141798756 0x26141ce429f8e6e))) (q (q (w 0x12dc60c840485bf 0xb9602a802f1092 0x228211fc099047d 0x89c3f182e10132) (w 0x160440f80e501c6 0xddc30c860f0a8a 0x1ef422684d3062e 0x2cd42548247095a)) (q (w 0x9040ad802f091a 0x26c5a080c9053e 0x228a04cc363075a 0x172410a826d0b02) (w 0x123404c89ff12de 0x15427a815b005e 0x131c59b809b1682 0x26412e8b8a8133)))) (q (q (q (w 0x2cd41d5823d177e 0xac2170cbbf04be 0x91c04c43519732 0xb8617083508133) (w 0x15417082931171 0xd461d5844c85c3 0x109a218c1e10375 0x6640d38c6916a6)) (q (w 0x10142188a5d0b9a 0x1404149827b00ae 0xa4c13d83cf00aa 0x2cca02bc02f00aa) (w 0x28a1e7c0d51536 0xf6409585bb0006 0x27fc1cf83f907fa 0x14a440c85cf099e))) (q (q (w 0xf3c2a9854f0f5e 0x5ac0b383250462 0xa7c120802f091a 0x2d02001c3ab01aa) (w 0x2cd41d5809b0132 0x4aa04cc05705ca 0xff403383d90a32 0x14bc2e7853707f2)) (q (w 0x3d42e4881f0d6a 0x23341ce80f901ee 0x12b400140a381aa 0x8c405183630952) (w 0x2e2c0b58167064a 0x56c01783ab0132 0x90404d8b4105c2 0xb9459a8b37053e))))) (q (q (q (q (w 0xe02b8bbf00ae 0x2efa02bc3b1045d 0x3540ad836302f2 0x2b404d8b41166e) (w 0xc0e340998006 0x5bc10888708147 0x70405080410036 0x8a411389ff073e)) (q (w 0x207c15485c30a6e 0x183c2c9852f0b02 0x28c40984d30c32 0x91404c84a9095a) (w 0xa7c120815b005e 0x2cdc06a8003015a 0x2cca04cc09b1682 0x2bbc5df8b5f0356))) (q (q (w 0x86414082a5047a 0x172440f85930b9e 0xbc25b80d5073a 0x28e1d188b08143) (w 0x12a420283630142 0x26459a8849096e 0xbc5a08b37015a 0xc02a815b0136)) (q (w 0x154130802e8133 0x14541e4827a8143 0xc4222412b80aa 0x264c202800503ca) (w 0x11fc19a874e8063 0x163c40f886b0742 0x35415387fb0b12 0x6c457581d282df)))) (q (q (q (w 0x1432581871392 0x1e440b781d703ba 0x117c287803111ce 0x10141b786fd06c6) (w 0xf0428840318502 0xbc253812b0062 0x1cac04c805502b6 0xe8c05086ad0006)) (q (w 0x18c44e40318136 0xaec369864b0257 0x4345f6416f859e 0x5bc633878282f3) (w 0x5e40068363030a 0x1424e874f06de 0x28435686fd0062 0x56c04d802f0746))) (q (q (w 0x208456b40318132 0x5e413d800d0502 0x14bc29b8063000a 0x23342e480f30b26) (w 0x1cac06a89ff06de 0x26c01786ad0dfa 0xd8c04c800302b6 0x3cc43d40318062)) (q (w 0x3542e488cd0b26 0xbc41df416f93fe 0x2b040cc8263084e 0x2842028387087a) (w 0x15401780311092 0xa9c0eb88ba8063 0x170c2a78589000a 0x4f2050c28101e6)))))) (q (q (q (q (q (w 0x29e457f41c1941e 0x272c0e0830b0376 0x22b43c886d50c96 0xf4c13f83010642) (w 0x56c140850b0142 0x354001872b0132 0x12a4356809b0dfa 0xc43fa874f0eda)) (q (w 0x262a0e3c02f00aa 0x77c325821983c6 0x3cc0858791001a 0x9ec22f846f0376) (w 0x71c28b883f04f2 0x26416388310e9e 0x12ec001872b0d5a 0x101402a87f50952))) (q (q (w 0x71e01780310956 0xf4a117c47115f1 0x143405082bb8f66 0x1ab404c815b045e) (w 0xc395809b0dfa 0xbc01887f50952 0x8be0e382c100aa 0x215a170c3c50935)) (q (w 0x28400685cd05ae 0xb8415d810d0216 0x1cac04c815b045e 0x1ab404d86fd0006) (w 0x12ac20280550fea 0x71c160802f0062 0xb6453c84268063 0x75c0ee86331316)))) (q (q (q (w 0x1b342c9842b054e 0x26c0d583490bb6 0x101425484ad02b6 0xc41d5802f0956) (w 0x10e40f284868143 0x28437c81c788de 0xb1c2028245000a 0x12ec25580030aae)) (q (w 0x26c01780550952 0x263a050c031098e 0x1b34472842b0592 0xeac0e387270692) (w 0xb9606a822f800a 0x12b40ad80a10dd2 0xc2ab82c7080a 0x15425484bb0956))) (q (q (w 0xc4263809b005e 0xbc644986948143 0x102c00682190c65 0x5e413d80f30216) (w 0x9141174219800a 0x284140821901aa 0x26c2ab83ab05e2 0x1014256800302b6)) (q (w 0x15425d82c70132 0x12ac01884c70952 0xb9438f40a1805e 0x10ac0bf42198dd2) (w 0x218c5068427012a 0x262c03182d9001a 0x18fc0c381e303a6 0x2ed435e87630896))))) (w 0x35426382650756 0x2ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,128655813918807),(2,174),(11,12886425686),(14,161635054706711),(17,127001244287006),(22,1491030),(23,1982698),(24,128654806810711),(25,9335137998015013806255),(27,1139547611231649980),(28,123314123386405015691821122),(29,9335151500565276999836),(31,1139543209359646895),(33,132505983983792),(36,126033247002113479417102347),(37,1121499123901980838),(39,13624279181),(41,96768768655499),(42,16913350834),(43,460550267830307604527801688089),(46,30830043546049851988983814),(47,106115489988761),(48,12618009843415447429145),(52,1020135437826175646525613670425),(56,76473745663681218024734920),(62,1139547611231781084),(63,15054083459546891345990),(65,9335174031208602861721),(67,65288783350142316842197135),(68,102266796138550),(69,106115422724249),(70,8929066404872709161106),(71,16912957470),(72,109413756493959),(75,708186330525489717430808944659),(76,128655344156759),(77,15704973490),(78,68623707732133345900019043124610875426),(80,70729908980784552580079673),(81,16712106073),(86,128655746875456),(88,133605830647955),(89,8965964399369407094918),(92,14757953769650516557876),(94,136901748523191),(97,1012654900665982928595003260938),(101,1099011914909302966),(104,1121515066216358030),(111,105555331112985),(112,16913350752),(115,19647110820264355939172366),(127,34457485285851971472023562),(128,1271282688770091462077457424766480533688680471),(130,16107307089),(135,1589801458478759958),(139,136901748514982),(141,299615645461932311582263738393),(142,1139543212648169648),(143,239478555724302879372056982676053456799775627191435274),(146,132506654998704),(148,7870367244415686452791706793541649),(149,96218408689679),(155,2089306092920087586909012038434833),(160,10551929455767118389273),(164,79167052046361),(170,136901748514951),(172,105563586428961),(173,15704932385),(175,133053189316722),(177,106115422724241),(183,31074314888285602602824292065740062751),(184,12215058455),(186,194621209395299),(187,9003105606937009897651),(188,102816284008587),(191,12053451507497038062443663401981373078731982929960834737373215),(192,161635054706694),(198,8560117965864955469854),(208,127008761127095),(210,139104396075216),(213,12987016787981637378080),(215,931039717331005828323848421448),(220,6862981522973755818122),(222,1094503917570801798),(223,1080966722422579231),(224,279803768244540444497489870862),(225,132505379938449),(226,4103505916690493054526937070523963172245274690),(227,1139543212379709615),(230,710614156725252678529719926816),(236,11806208973589243486237),(237,15237537589268316872726),(239,34156139256653302219358225),(249,9335137998013805895825),(254,138555109113945),(262,1139547610426065079),(265,3189124992620875076991142087282901426303549446),(266,6957173539756478022558477596229657),(267,9731956871),(268,2821358722586520839823627469466982775282466847),(269,1121499123834839179),(280,128655343976476),(281,134156727894237),(285,16241844338),(287,289708195437664667597495754773),(288,15704997989),(292,11806208973589042167833),(293,1581239),(294,12618099930801560543254),(296,127005942538418),(297,29319845686869884500394006),(298,12282175638),(304,139104933011672),(314,15704997921),(327,96217066512522),(334,1080966727188471920),(335,15704997955),(342,1139516820946133137),(349,70730277960716323407675546),(351,14794739153262386675778),(357,3579060206902842753046),(361,1950162546862784544),(362,12027736550504451858438),(367,42041297796418856933272514776873041942),(368,9335146997516613410994),(372,34348745257497599698115149610225852366472685510671),(373,139104932995102),(375,14027382927),(376,864791192133902366),(377,1040432681274704047),(378,1139543212648243401),(380,136903225057464),(381,1062946275592904734),(382,1121530462466408600),(383,1094477526070108243),(387,1486246156249423882),(390,129758144053387),(391,1094490718129545350),(394,13245271208861257801798),(397,15237276345301798739990),(399,1139547610761756872),(401,1058467422225785007),(402,128655343878160),(403,12886081569),(404,1085497268139434189),(405,113643491678320666228826199),(407,139104596238397),(408,138553901662310),(411,36574286156377732552261664),(424,36574286124867380379582496),(426,19647258430245742634549270),(428,828762948562706598),(430,5131994359914743288121347778273306),(431,12322933991431280402446),(432,101167352119471),(435,6899906540717217112215),(436,139100771729565),(437,1522279351851835410),(442,103375628089502813068115986),(445,1135035761842987039),(447,136355683713113),(449,16617236399593237087901235419493253126),(452,1139547611231699154),(454,15637799054),(455,55616491363022193669849224),(456,869295894897623185),(457,121506505072786),(458,134702188167317),(468,16712081601),(474,3579082724898160984081),(478,1328616869145706530),(483,1139516821147566234),(485,139104932790350),(496,307039356319737415769300418588),(497,1040455772226904199),(498,14832697501),(502,16241868886),(503,1094503917571219657),(505,2028471242300489109506482273075206),(506,1139547061341741273),(512,132506655146159),(517,3579064710499651502097),(519,206716307021912),(529,1058472921193210031),(530,990907380299948189),(539,1085494517279621265),(549,34155069282441684479819793),(550,36574286124867380446691360),(553,15906463915),(556,19647258394216945615585294),(560,123616834470152191827386402),(563,1085496716571312273),(569,73449143452635238231269527),(570,12987052816778924843040),(583,100617059180686),(600,9298276039463033012434),(601,10884029409635961733186),(602,29319661219450040407744537),(607,1139547061408858300),(609,12953264273),(614,1612380482799722566),(620,4464630027627306311705),(626,6715421030048287948814),(633,1837536825339363386),(637,1139539912099848367),(639,37783396393906147640672288),(641,8357145076113027251948350610014240),(642,1085495067505189009),(643,93696068076206599713513494),(652,14351864145614343323654),(653,1860017436120989718),(654,163425615864559321056148537350),(656,13577853039091116417041),(657,14942159955973048975366),(658,15089733908562725388294),(660,3449143),(662,3514655),(663,3547423),(664,4464580488031405129753),(665,1053944579668443311),(667,10551929453568162258958),(668,3481873),(670,931043344219167655751412285492),(672,3449113),(673,3514649),(674,3547417),(675,138555110080632),(676,8928926755893415239707),(677,22951780374),(678,15704997974),(679,3383583),(683,1116998272918749241),(684,1058448728514674830),(685,1805998429646979106),(686,14499591248083033849922),(687,307042076882518952194087419938),(688,3187043),(689,3187015),(690,846779546028261515),(691,8892389092256518381710),(695,133605830877331),(696,1139547611231781064),(698,1819518576525467666),(699,8929282573806599028794),(700,127006881923177),(701,1292586425543950368),(702,100949475365906288218857546),(704,3547447),(705,100615582834826),(706,3416379),(707,3579060201952221806617),(709,1089973376754573487),(713,3547457),(714,3219829),(715,1094503914618151051),(716,3252579),(717,12953297049),(718,3318091),(719,14942313105852063088706),(720,15052993570294320398402),(721,123322756503161708915318854),(722,138555110015096),(723,3187019),(725,132506923581645),(728,1508759207389298720),(730,24181431311140196295327758),(731,3514703),(733,3187027),(736,29319845722928921377816598),(737,10551929453568162258970),(739,1121529913046376658),(741,1085473625417654417),(744,76473524293741835720483018),(747,851278747542053002),(751,34156139261156903793066016),(752,73449143430113391803678865),(753,11806461178467179749408),(754,2941281),(755,3449191),(760,828762948495417479),(761,282270278373146871828672757766),(764,96723400612527874823880736),(766,1139543212648243404),(768,138554170064950),(770,1950089428668399638),(774,1544778107864006670),(776,102814740201606),(777,86749098369333628722675744),(778,15200554014284338954257),(781,23879015370781403396653070),(783,1094477525197996179),(784,9150404799260976144438),(785,62476231120297846563851675032787419202),(787,911198831244116011604052148272),(792,1094477526137757862),(810,70424098443154899761487904),(826,15237447501882203758617),(834,1035930179346415643),(841,10201538649),(856,12987052816778589241376),(870,36574286156395326617550880),(873,26297162157928485549760526),(874,34155069282443883503075345),(876,136904701575321),(877,12886147105),(878,34155991763778151360233489),(879,5608458770086332391440),(881,9335137998015349522633),(887,138554706690072),(899,102262702284858),(973,1139547611097555160),(974,12322934001327489499206),(975,14832836817),(976,3383655),(977,2629919),(978,1085470326815842443),(979,1117019159009239136),(981,12617969311017995788313),(982,1072112597870639041122626953241),(983,3449209),(984,596758433233301074223644999712),(986,871585959133831136440144814112),(987,1094503917638443206),(989,299615645461932312132019552281),(990,36574286124865180886564896),(991,12986944725439260139551),(993,1292586425275514912),(994,3088719),(995,129206240559238),(996,36574286084320138514137113),(997,1080943081916342302),(998,3481959),(999,12282380438),(1000,3088695),(1001,119311240405195),(1002,8855473042675487817758),(1003,1544801200426909752),(1005,138554573168861),(1006,16926990841650492131713038),(1007,129204092354590),(1008,828762947153240211),(1009,12618009843414642122777),(1010,1094477525801844870),(1011,3288653839),(1012,1040432681274515591),(1013,136905372598448),(1014,10551974489564368805902),(1015,1139543212648366288),(1016,9298240006267967611082),(1017,11812552870),(1018,1139547611231568050),(1019,1139543212648317130),(1020,16912957518),(1021,19647258394216945615552526),(1023,1121530463808848073),(1024,977390532962934950),(1025,3514721),(1026,2892097),(1027,3481935),(1029,8892375600151817486536),(1030,1040432131049119914),(1031,3383607),(1032,36574286156372784414244886),(1033,36574286084320138514333728),(1034,11806479192865622130720),(1035,2810167),(1036,3449175),(1037,2810143),(1038,1292581477405999126),(1039,3383639),(1041,1292563883072307222),(1042,1292563332980850710),(1043,26296202859679909463449626),(1044,26599578134329822517215302),(1045,69520318573926233982287886),(1048,16980353224),(1049,136351656386614),(1050,2892119),(1051,14315123807345938333762),(1052,1139547611231617208),(1053,136903694680231),(1054,1139516821147631770),(1057,1058448728581857446),(1058,1094477526070321287),(1061,3383631),(1063,34155733468823776454246414),(1064,9298280537558256320614),(1065,1139547611231748312),(1066,2744607),(1067,132506654916783),(1068,26599578080260235488075790),(1069,1044962120432017583),(1070,1040432130981970062),(1071,138550747488286),(1072,842273747041968275),(1074,842269899086766219),(1075,842274297670213779),(1077,3481969),(1078,12212194982943049449538),(1080,247607957051759257103510880262),(1082,13872496542762679066649),(1083,102816283836477),(1084,8633913992245169733770),(1086,1116998272919207993),(1087,55497419007051623021921723318199173186),(1088,13872496542762075086873),(1090,129207784259693),(1091,129207784038539),(1092,13872496541113814548536),(1093,1139543212648317098),(1094,133603213631638),(1095,1058448728581857422),(1096,1139544862318485724),(1099,19647258430258388293386262),(1101,129205167054990),(1105,11437373169657520209951),(1106,1693481561116835896),(1109,5132046379694514500566031740108832),(1111,13872496542762007986201),(1112,16712106200),(1113,9187451427393683931302),(1114,129205166882877),(1115,136355885326525),(1116,12953551008),(1118,1094477526070509718),(1119,1094477526070542490),(1122,12987016787981636993041),(1123,931005870027791519697861410912),(1124,12986944727638752886809),(1126,26599578134303431016529942),(1128,1292586425544015904),(1129,10551929440923711389721),(1130,1094498968359362743),(1132,16926990841650492131688462),(1133,4612122915974116999197),(1136,139104932995265),(1138,29319698144468883111936022),(1139,1139544862318362829),(1142,29319698112917294823981070),(1143,1040455770481934478),(1144,10551803340134145040406),(1145,34155069322960886986653713),(1146,139103993348301),(1147,1116992773347090489),(1148,129207784300683),(1149,16241868830),(1150,1058448728716075162),(1151,29319698112943136233275424),(1152,1544765462205054998),(1153,73148867559747532437585942),(1154,102815746965565),(1155,1396214294534086678),(1156,16926990841650492131721238),(1157,10551893412126692425745),(1158,3514711),(1159,26599578134303431016497166),(1160,29319698112917294823981078),(1162,26599578080260235488083990),(1163,26599578080272879938953242),(1165,3579082724901046706193),(1166,12282175623),(1167,12987052816778052313120),(1168,76170997470230226033410202),(1169,102266796220470),(1170,127558852821209),(1172,9187523493234663153830),(1173,136903761952921),(1174,106114684551321),(1175,132506722107537),(1176,9298240006267967332527),(1177,1139516820946133145),(1178,136905372827856),(1179,4464548965583463874585),(1180,102815746203675),(1181,13208413754460270772294),(1182,1121502421899804825),(1183,24181431293125797785845777),(1184,100617193570454),(1185,869298093920854161),(1186,136901480022191),(1187,123615100291544634567647238),(1188,1040455771018903687),(1189,136904701657304),(1190,8670811983992216232071),(1191,119989577382464785461379138),(1192,136903694819512),(1193,1094503917638443208),(1194,127558852821201),(1195,16644243545),(1196,139100771664029),(1197,139104530301141),(1198,3579060207452397232153),(1199,544757093344018592313614000145),(1200,100953866267494516076961806),(1201,828762948696744074),(1203,1040432130444902538),(1204,1089974476467519658),(1206,5132056291677862923232846442594336),(1209,911194901644780352360602673231),(1210,1058448728514478119),(1211,1139544860908806301),(1212,9335174031210079256728),(1214,792729753094414482),(1215,10551785325185745502233),(1216,710654055225011279457386168352),(1217,1020139065046356348182167224352),(1218,849303339624973870246088081440),(1219,7626953570371634206016490371997718),(1220,710650428004830577800832614425),(1221,1040428282691068039),(1224,139104932790485),(1225,9335151511563212128460),(1227,10552235715936553009183),(1229,1058449279075868826),(1230,1094503917571219669),(1231,12654903332112488210463),(1232,827042477460455760500823244872),(1233,1085463728604979342),(1234,1058448728514207819),(1235,11806461196059701379097),(1236,842274297670353043),(1237,1085494518957547718),(1238,29319698112943136232964110),(1239,8744815161660094955674),(1240,132506990485703),(1241,1139543212648112304),(1243,1094478076094660755),(1244,76171292834334579537576138),(1245,1094504467595583690),(1246,1094503917571219660),(1247,1058466872805515403),(1248,8296332496021207130562548075782162),(1249,103375628089503363965288518),(1250,1094498966815457414),(1252,127005405601962),(1254,1855536378965327904),(1255,10470162465),(1256,571996609764109550677930729494),(1257,114912589840528),(1258,100957481266335730660638790),(1259,11745239175),(1260,98416425255046),(1261,8966135548799832473746),(1263,8929066404873044705419),(1265,1040432681274695830),(1266,6567734513308464062525),(1267,129205167079578),(1268,127008760782983),(1269,127558852591793),(1270,1121528813870399654),(1272,9335174031210683580598),(1273,129207784546474),(1274,34155069304946488477171729),(1275,56220363783318729667117082),(1276,13577312602188029493265),(1277,1292624905967648790),(1278,34155733468823776722681870),(1279,12617969311018801094687),(1280,1134992876326101023),(1281,102265051004955),(1282,1080966175620202523),(1283,16912957536),(1284,12987070831177165439005),(1286,26296202859679909463449614),(1288,100954161410866409458188302),(1289,10552181672741024563231),(1290,8929021365024385925136),(1292,6936818041062713081990),(1293,846779546095444138),(1294,824256600088977543),(1295,1135043461848514738),(1296,127008760971398),(1297,1094503917571063974),(1298,1035933472713662528),(1299,1094503917638443174),(1300,12416573610),(1301,127008760193063),(1303,824254950485901447),(1304,74962256289173876259799096),(1305,1139543212648366256),(1306,1139547611231781052),(1307,819711762869313590),(1308,1139544862251368636),(1309,1058470170803527855),(1310,129205167136943),(1311,136902151110816),(1312,963149692244623915106269544454),(1314,96768768483463),(1315,96217066512527),(1316,96218677125255),(1317,96768768532615),(1319,136904701427887),(1320,1139543212648104124),(1322,12987016787981905813536),(1323,8634116660276386717862),(1324,128655344214191),(1325,13577348635934797389872),(1329,136904768684215),(1331,136905574121665),(1332,1134986279256858705),(1335,128653061865561),(1336,1089954680358510679),(1337,9150449805020680085568),(1338,129208119345182),(1340,128658095595687),(1341,6936818041062713122950),(1342,14564303000),(1343,702640713217220636),(1344,1053944579198673062),(1345,1135033558256771143),(1346,13909241392326823297038),(1348,1044962119425318983),(1349,9298276032309361516649),(1351,9150675058121249792105),(1352,1058449279075877039),(1354,8892389116999019921579),(1355,1094477526137757873),(1356,1062978719843836079),(1357,10551893412126692392977),(1359,136902151209135),(1360,123615100178952994481725446),(1361,26296534923593984359268377),(1363,1094477526137757831),(1364,101167351849095),(1365,1040432681274720431),(1366,127005942538390),(1367,127008761110662),(1369,842269899086971035),(1370,126449676247070),(1371,11437499272096421175318),(1373,100617059246230),(1374,96768768688263),(1376,1139547611231748280),(1378,136905372598417),(1379,102264782405655),(1380,11437373169657520111647),(1381,100617059221646),(1383,6442901527),(1385,1099011913835569335),(1386,12322888959833724805134),(1388,1139539910891790493),(1389,4192708897484635846834146376609091886793498658),(1390,122105197422659802929315869),(1391,127008760971407),(1393,837770698042949747),(1395,138554572750960),(1398,1058442681200550027),(1400,1121529913650503855),(1401,129758144340138),(1402,132506923409578),(1404,1139540460714811570),(1405,1396207697397170198),(1406,106114617417881),(1407,96768768655375),(1409,9150404794861318774800),(1410,123314123386407213708361757),(1411,1121528813870317752),(1413,5131915129334377353029298560565280),(1414,792729751483695242),(1415,16241868878),(1416,1693488165703065656),(1417,136905372663961),(1418,1139547609419432119),(1419,1094503917570941062),(1420,15503999161),(1421,138554573144176),(1422,113643491624268673533354039),(1423,1116992768381034553),(1424,136905574113463),(1425,115459056443467),(1426,120959836307539),(1428,105563586043937),(1429,105565599457344),(1430,105565599539264),(1433,15704997966),(1434,136355146842232),(1435,15704997918),(1436,10551974491763392094230),(1437,16913350842),(1438,16912957547),(1439,138548935098401),(1440,128655344189494),(1441,16913350686),(1442,16913416378),(1443,869297544232149145),(1444,138546787590233),(1445,864774697848676383),(1446,83569393803297),(1447,85772108308513),(1448,8855473044873370263623),(1450,86445058993886516537311264),(1451,9298275991627162722397),(1452,1134992874514653262),(1453,1134990677303369817),(1454,136902150955153),(1455,131957100331120),(1458,128658297012326),(1459,1089950282312065105),(1460,1058470170803527819),(1465,16912375894),(1466,9297861653862831333457),(1467,837753100084912186),(1468,1099011915513651410),(1469,12322861933837510909966),(1470,100949106403997718168084494),(1471,614061784984482822801965973534),(1472,1035930174715650106),(1473,102264246001680),(1474,133053390389264),(1475,102264782872600),(1476,133053390454808),(1477,128655343943704),(1479,15680196381248863199246),(1481,12323366350190788861966),(1482,100949475365900790123339790),(1484,1581233),(1485,1058448729051627695),(1486,842273747645841542),(1487,11806956639297712128032),(1488,76170812822621860919967776),(1489,138554572169328),(1490,702614320642777113),(1491,1035907086716551249),(1492,136351925117048),(1493,1589819052812451862),(1494,16241868896),(1495,126456320385126),(1496,133056343523430),(1497,131953878524016),(1498,136355548889177),(1499,136351925076083),(1500,136351924822074),(1501,106114617442457),(1503,15704997984),(1507,7084387477404552478753),(1508,126456722677824),(1510,6789108968389319221393),(1511,71031291808897980798419078),(1515,12483190862),(1516,12885540897),(1517,1035933474257379361),(1519,73148904205551995882192912),(1521,132503433502890),(1523,1135033562417520711),(1524,9298023790046486437952),(1527,96722736381154319414001696),(1528,96218677297201),(1529,15680241426590918516753),(1530,100617059385494),(1531,9297807599670978142223),(1532,10201727009),(1534,128655746220065),(1537,571996609764109550677863374870),(1541,12886179873),(1542,1085494517279613073),(1543,131947905556510),(1544,16712081616),(1546,1072180897788982561040507330582),(1547,106689880549023540245159958),(1550,10551893430268634284049),(1553,136347495440417),(1554,100059920646177),(1557,139104933011633),(1560,824254950485975175),(1562,11812552719),(1563,6714966154390892969998),(1564,69519949702081959495467022),(1565,450656116691009473866453155854),(1568,136901480038550),(1569,10551803340134145040398),(1570,16712081644),(1571,10201784459),(1573,15772115086),(1574,15772114959),(1576,710654055225011278907630157849),(1578,100617059246103),(1579,215419400557778545337688121373),(1580,136905372565657),(1581,1515690),(1583,1116998272918601785),(1584,96721149956649937485103136),(1586,12618117929806504124441),(1587,127008761045158),(1588,106114617491598),(1589,5801155429879026014521381324292113),(1593,11806974655895244832800),(1595,132506654728362),(1597,12323465468970579656783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186413d852f132d 0x5fc40984d30502 0x12340028179038e 0xd2445586f882ff) (w 0x20cc37887bd0682 0x5fe263821902fe 0x1ef41a088ab181d 0x5fc34c86a10756)) (q (w 0x56c04d82c70142 0x12ac20284ad0006 0x26401884a90976 0x109a050c02f00aa) (w 0xb5c0028193087e 0xaec086810b001a 0x101404c80a10582 0xbc170802f0956))) (q (q (w 0x11d2050c09900aa 0xf04050417f900a 0x8661d5871e838f 0x160430782e90a6d) (w 0x23342e4881f0a5e 0x123438c8219073a 0x86606a8265005e 0xe842b582cf0301)) (q (w 0x203c40f85231592 0x225c2c48173013e 0x3cc13d8281054a 0x14dc2e1804100de) (w 0x103429e409f81aa 0x6042b485950aba 0xb3c10882c70622 0x228c1d082a5003e)))) (q (q (q (w 0x14a440c85891592 0x27c2a9854f0f5e 0xebc1d380d509ea 0x5bc1d5873302de) (w 0x1540ad848d0432 0xd8c01880990006 0x5ce01780a106da 0x176c3de85930bf1)) (q (w 0x1ef210cc1ab0692 0x11bc3d884ad0682 0x1ba410c86f911ce 0xb1c26388330de2) (w 0x1540ad809b02e6 0x2841b680310006 0x1be20b9c1c7005e 0x14378821910ae))) (q (q (w 0xe6c16482cf0dea 0xc402a815b130a 0x1ba40e380a106c6 0x26c41980030136) (w 0x2ed2117c031098e 0x13440bd8c670f4e 0x142c0860f1592 0x131c1d085c9103e)) (q (w 0x8bc06a80a106c6 0x1e9a13dc0310756 0xeac2638bb50842 0x289215dc2c90856) (w 0x5ec2978429013e 0xaec26888110c32 0x127413d82b30592 0x56c0178993095a))))) (q (q (q (q (w 0xc404c800300aa 0xb040e380a106c6 0x5ce11780d502e6 0xb3c3b288570009) (w 0x14bc04f427b8592 0x9ec39983a10b92 0xc0ad81730e3e 0x35405083630132)) (q (w 0x27e01883ab045e 0x14dc174816f0e31 0x207c29785810c1e 0x27c4ff88cd0b92) (w 0xbc246822f01aa 0x264132800302b6 0x27e05083630062 0x1a643548219159d))) (q (q (w 0xb1c0f8843682df 0x5ce0e187b108de 0x12b42ed82d30a29 0x18b41a587bd07fa) (w 0x2ad40b786a102e6 0xb7c4c1881f0736 0x5be34c836d06c6 0x1a540b783ab0d41)) (q (w 0x1540ad809b013e 0xbc05080310006 0x914419409f838e 0x334520416f898e) (w 0x2a6c094833b01a6 0x164c29788771096 0x1efc07985db0b9e 0x1bc4035834b0816)))) (q (q (q (w 0x1bac2638b0302de 0x5be12286f30d66 0xdbc0028179051d 0x26417886f702de) (w 0x284001802f02b6 0x26c018809f048a 0x5e40f58b0c82df 0x6ac03180050e4e)) (q (w 0x207c29785cf0a6e 0x1c7c1d589ff0b92 0x27fc1d5855682e7 0x18dc54d85531032) (w 0x5bc37480d502e6 0xd8c1b7809f05e2 0x56c04d802f0142 0xc426380990006))) (q (q (w 0x27c001871a813f 0xc41d587428007 0x84440940a1813e 0x12a402084ad0be6) (w 0xd8c29b88a30036 0xb7c4c0880f073e 0x12341ae8983130a 0x99402a815b005e)) (q (w 0x1d0c06a80310132 0x26c376872f163e 0xc04f8031098e 0x26c376401b8142) (w 0x642f940a1813e 0x2b24451828b0082 0x160415285370b86 0x11d42ed85930a5e)))))) (q (q (q (q (q (w 0x91439787430cfa 0x6c1ea83eb0142 0x56c017848d0006 0xc404c826500aa) (w 0xe04f869d013e 0xb200dc1d715fd 0x1aba001c09b0006 0x10144bc403197ee)) (q (w 0x1e845f3841480ab 0x26e1d688fe8133 0x198a04fcbc70e11 0x1c52050cb4f174a) (w 0x25020adc659049e 0x2c03b416f832e 0x83c2f941738012 0x6fe0df86a8838f))) (q (q (w 0x1da43b687a7118d 0x846611872a841f 0x1e4210cc2f10d59 0x8be37c8727048a) (w 0x205213dc24f0f75 0x77431642bb848a 0x77458542d38d52 0x2e6c0cf863085af)) (q (w 0x5b41c742df8306 0xb96626813c85c3 0x295a174c4510fe5 0x46a178c40514f2) (w 0x2a6c31f430b848e 0xe6a0a4c1490643 0x91444b435d859e 0xe3e4078982870f)))) (q (q (q (w 0xe821d3c4eb0e59 0x1d2a1d0c22b102e 0x35435243af96a2 0x173c0d543c98dea) (w 0xd244ae88fa879f 0x10364958bad1712 0x4fc0a98bbb0e51 0x1447d80d511ca)) (q (w 0xb141df8bad0692 0x10361d1840d0582 0x8aa210ca4f0009 0x1e0202ec58100ba) (w 0x103416482cf0842 0x10c62348c44881b 0x1bea219c02f168a 0x1e3c206823b8476))) (q (q (w 0x1c32206c43307da 0x257416482cf0842 0x24ac3888b890692 0x1a5c5a2802f0bfa) (w 0x2eb41f6840d09de 0xdc44af8b848867 0x108416c800913ae 0xf9c47a8005080e)) (q (w 0x10cc16082c50612 0x10342778697175a 0x2c3c1d18b45005e 0x1c01481b8858b) (w 0x6640cf842705b2 0x23d4203843d09c6 0xb04184846d08b6 0x6e61628b45005e))))) (q (q (q (q (w 0xb241678a4f1761 0x74c1d6806310b2 0x97c0cf8b890db6 0x111c27182630332) (w 0x2d1445884bd058e 0x23ec58781b9058a 0x1720dccbad07da 0x9b407d82cf05a2)) (q (w 0x244447285db01fa 0x1b1439d80d507fa 0x6e4002405d89de 0xb1624c839c8373) (w 0xdc638084ef0e51 0x10a16bc35705ad 0x176c2c982a903ae 0x2e2c2a681611192))) (q (q (w 0x17f41dd80ad177e 0x2b044708853047a 0x110416083d50372 0xfb649186fe86af) (w 0xd6e220835b125d 0x10361c5879f1015 0x12e41f8832d0651 0x6e420684dd07ca)) (q (w 0x92c01643298886 0xfac14c4017802e 0x10140bb440d84be 0x19620bbc1b90006) (w 0x1c2a219c66f09d6 0xcc221bc77b09d6 0x2cec1ff8403082a 0x27c0b083a6887f)))) (q (q (q (w 0xd2438d409f8866 0x2f9c00b41618e4e 0x6e416487b7088b 0x54c047445b9676) (w 0xa9c27e847e88c7 0x1fc41ff841b0fce 0x1e84435879d0602 0x173c2ea85931096)) (q (w 0xd242318a550bb6 0xf5438b87110e02 0x34c28e44639676 0x176c297813d019a) (w 0x1ac1a5804707f6 0x11be0a883b51236 0x33406980470a39 0x212c09d813d0676))) (q (q (w 0xfec2ed85cf0a5e 0x2d74380846302a6 0x26e41a48331088a 0xf0c59d835b0e22) (w 0xfc4088846f0c6a 0x23c50382c10586 0x5c35a87030ff2 0x2322088c3d50372)) (q (w 0x8e41f643f19756 0xe7c0bd80bf01aa 0xcc45f382630836 0x1e8422b89bb07fe) (w 0xb1c2e7832d103e 0xe8c1c583bf07f2 0x2cec0dc801707aa 0xf9433c81470786))))))) (q (q (q (q (q (q (w 0xcb60478a070222 0x354563825507d9 0x9560478017017e 0x1fc421f85e514a9) (w 0x138c194842b0e22 0xf0c59d83d50372 0xf9433c81470ff2 0xcb40478a070222)) (q (w 0x10cc5bb83f0865b 0xf541968263002e 0x4441f28679028e 0x95612a808f140e) (w 0x254c20184350fe1 0xf0c088825517ce 0x4460dc80171676 0x176c56386050dcd))) (q (q (w 0x295411e83bb045a 0x1c445608853084e 0x1c241ab843b1666 0x9d4001883103ea) (w 0x12dc11983d50806 0xb245c081b90222 0x98c041422d802e 0x1c441a4895d0cb2)) (q (w 0x1c241ab87050d2e 0x5c11683e71062 0x316a041c1b90222 0xbf42068a3508a2) (w 0x12dc11982611256 0x2e2a088c1b907ce 0x214c129892b018e 0x8c421d834901f2)))) (q (q (q (w 0x2ccc59b87670f0e 0xd5c0888275080a 0x8cc1f583e71062 0x6e400b83d5096e) (w 0x1e4a088c08309e2 0x2574534834906b6 0x20c2758433077e 0x2f9c503808f0ff2)) (q (w 0x5c1e08b3b16f2 0x8b61c581110372 0x10ac59f80991399 0x98c49584df07d2) (w 0x5c1ea83a3045a 0xffc503808309d6 0x6e45bc83310466 0x8b608883c11676))) (q (q (w 0x2d6c04c814d1399 0x1374131842b0866 0xffc198822d09c2 0x5c1ea823316f2) (w 0x2cec04184eb0372 0x444503808f0782 0xf9421d87b6845b 0xe7c34782c917ce)) (q (w 0x173c297881f1672 0x31c0a683f90bb6 0x5c1ea843316b6 0x20c2758b3b0372) (w 0x8c60888a07011e 0xca212ac4031295 0x16a217ec1110882 0x16dc4ea83f7129e))))) (q (q (q (q (w 0x2642f583150b9e 0x1fc41a483ff087e 0x138c21582fd15ce 0x9541988be704c6) (w 0x2cec278801707aa 0x20c275873f086e 0x44450387f90786 0x94a04cc2310372)) (q (w 0xcc407c83490202 0x254c3478b3f15ce 0xe8c26b83e90652 0x8c404c892b0776) (w 0x1fe40478a07045a 0x44459d873f0d92 0xf5400b808309d6 0xfb2041c1b9091a))) (q (q (w 0x26605f80d51576 0x257421980050b82 0x281c00b87f90692 0x26400b4111811e) (w 0x1cb204cc005011e 0x5ec43f8c6907ae 0x5d420a841b085e 0x18c15a85a90b32)) (q (w 0x1f3456a879d13aa 0xe7c0a985c5100e 0x24ac188809911ca 0xe8c21b8b3d091a) (w 0xd244ae8433000a 0x281c0dc80170ff2 0x5c5f38111011e 0xc9a04cc3310746)))) (q (q (q (w 0x18d2088c13f1776 0xff454d8a6909d6 0x207c29785cf0222 0xfb406a839f0b92) (w 0x1fe450385f113ae 0x2ca448b422d811e 0x1f8414d83ed153e 0xdbc1e980f30206)) (q (w 0x2f9c04782630106 0x8c659d81b915e2 0x6d457a809915cd 0x2f9c1168231001a) (w 0xe8c0dc800515e2 0x24ac1848a07002e 0x1faa116c2631676 0x161c047423183ca))) (q (q (w 0x24d4573429b81e6 0x23c4ae83410692 0x10cc14d83d3089e 0xdb42e38a070ff2) (w 0x8b41df899d17ce 0x8b60dc80831676 0xa6e31a84eb0c99 0x6e459d83ef0131)) (q (w 0x8c45734099845a 0x8b417b80050132 0x27c04d4099802e 0x281c3fc83010866) (w 0xa6c1ad8ae68137 0x26c04fc34b0692 0x26e3fc8017140e 0x5c5f3843b08b5)))))) (q (q (q (q (q (w 0xbde21584cc845b 0x138c116825f0135 0x26427182630132 0xeb41cf409b888e) (w 0x17ac219890d018e 0x10ac103841504b6 0x13740538331088a 0xffc20184a909c2)) (q (w 0xb1c2e384b9072e 0xf340478a070136 0x2cec04c80170612 0x2b9a04dc1b90106) (w 0x23c4ae83490886 0x10cc50380170ff2 0x8b64ae808e814f 0x1fe4047809f12b9))) (q (q (w 0x12e4163409f802e 0x2b9c24284dd08d6 0x2cec0dc83410692 0x27c11687f90132) (w 0x10cc00b8a07014e 0x29e12a8be6813f 0x2cec04c8017013e 0x29c00b409f8372)) (q (w 0x29e0dc8b3b0132 0x179c2fa843f12e5 0x18c19e85b31096 0x2b9c215838d0692) (w 0x6e41318b1309c6 0x29c04d80991676 0x281c3fc809f000a 0x67417489788133)))) (q (q (q (w 0x11b449584db0346 0x12dc04188b100fa 0x27c204dc1b90132 0x67c0cc825905d2) (w 0x20c03e809b1582 0x2b204dc1b90132 0x2d0421e8aa314ce 0xdc14084b702ee)) (q (w 0x6e404c8083002e 0x26c00181f504ea 0x9645908054806f 0x26425b8b8b006e) (w 0x2d7a01bc09b0372 0x98c0388ac10caa 0x2efc01b83bb0772 0xe8c04d82751666))) (q (q (w 0x1f422f84b71162 0xde04181b90132 0xe6c4ff8a370791 0x1561cd8ab5073a) (w 0xd243a38a5b0e9d 0x20d41ae407188fe 0x7941b0407d8356 0x2660888bf88107)) (q (w 0x26e33e82870e35 0x319a04fc3b100d1 0x7bc09240a7830e 0x5de24780048223) (w 0x6e603186e90c6e 0x12a116c2971171 0xb441ba42558316 0xba613b8002850f))))) (q (q (q (q (w 0x4e417ec0bf1595 0x1c54621806301f2 0x170c00b43298d1a 0x1c5407c83290dfa) (w 0xe72194c0050d1a 0xcb640f880f0a0e 0x15521abc4030161 0x2a6c1a5806b171e)) (q (w 0x18c4ba870086b7 0x64020851c86c3 0x4e404b8229156e 0x14bc2a285810fda) (w 0x12bc50484d30c32 0xff41a087ef0e5a 0x37c1db86b70e32 0x2adc1b04019818a))) (q (q (w 0x14bc2c087ed0452 0x640b04361818a 0x18641fe84d50856 0x1cac1db83610bb6) (w 0x196c06f887d0dd2 0x37e17383828033 0x1caa00cc0190009 0xfe423a83a31072)) (q (w 0x28342a7823d0b9e 0x2b5438e42e78a6e 0xd8609d8555100e 0xd841a582170c6d) (w 0x1c6c391869900c6 0xdb601380291446 0xe4183860d06b9 0xdc53940398b5a)))) (q (q (q (w 0x2b542d9881906ba 0x251c07e80390686 0x1b4c37488bd0e02 0xe635b87190e42) (w 0xdc002894d0c6d 0xeac1cc872b06b6 0xd2c2d88ad48707 0xe0c00280750c6e)) (q (w 0x1124031836d0072 0x1c7434c8025001e 0x288c5e4871b0e46 0x3e38f80270052) (w 0x3e0078217064d 0x9e02881030019 0xe9a01cc7e511f9 0x42c0f58701023a))) (q (q (w 0x1e403b834102c2 0x3cc0288361001a 0x1c6c38f869900c6 0x4743964217801e) (w 0x1431b84eb03d6 0xd841a0834b02c2 0xd8638d871f01f2 0x18dc00280730071)) (q (w 0x15544038ad50696 0xdb638f800f00c6 0x4f437480bf1119 0xdb6380836d0a6e) (w 0x19ec605821706c2 0x85e38d869900c6 0xd8638d806306d9 0x6941a081011055)))))))) (q (q (q (q (q (q (q (w 0x1cac1d5884f0e4e 0x99427580370e5a 0x1c64246806306c2 0x1c6c38f86990d6e) (w 0x85c01384111792 0x2aec3744361801e 0x58441580bf01aa 0xfac0968085034a)) (q (w 0x13ac395872d0756 0xe405d8701006e 0x1b6c0028073001a 0x9c1b0813f064e) (w 0x18c208871f042e 0x1e2013c699001e 0x100c4438a21030e 0x1c7400780270e46))) (q (q (w 0xbc52287e4801f 0x9e432888f0006 0xe6a03cc2610e55 0x1ac43b240858756) (w 0x1f22096c7570f06 0x207c1cd42178d26 0xdb616487e286c3 0xe0e4f4819311dd)) (q (w 0x6860ca81a10471 0x172440f85930a05 0x18c0e489608717 0xe5e0f0888e8393) (w 0x208a1ccc3ab1411 0xe9e062897f048e 0x8fa1dcc0d50eb9 0x38c1c08353069e)))) (q (q (q (w 0xedc43a83f907fa 0x5a445c423f848e 0x25b44484169852e 0xf5427f879708d2) (w 0xeac1cf4353805e 0x266c3894381859e 0x1b141508ada8777 0xc642af42a18eee)) (q (w 0xa0c150847d0902 0xa0e3bb86c5050a 0x1fea150c9d911f9 0xa9c394431983ae) (w 0xac01285588783 0xf2612382288057 0xf060eb81e90781 0x1d721f2c3b10f55))) (q (q (w 0x170c3ae43e7859e 0xf061e086e087d3 0x1aaa1f7c9b314a1 0x101c22b83010b6a) (w 0x1b841c6843900c6 0x4741a0874d005e 0xfc601784691466 0x13ac3cb86e103ca)) (q (w 0x10360af86fa87ef 0x1e5437082d7048a 0xb5e3c78265006e 0x1644401837f1189) (w 0x1dac16b8281054e 0x192439481d70f1e 0x99401b86e103c6 0x7841fb84eb0f2e))))) (q (q (q (q (w 0xdc3ca42d78dc2 0x10d612d8236885f 0x1daa21dc265006d 0x10ec3ca874d0616) (w 0xc2e1fb878f0f02 0x1ca21f4c3e90d55 0x9bc141828100be 0x15542c287af10d6)) (q (w 0x19ac1f485510aa6 0x13c454782d70616 0xfdc3c7843b0f2a 0x17e370840d09d6) (w 0x24ec1a282dd057d 0x158423081750c4e 0xdf430186070c16 0x21ac26a84d10a7a))) (q (q (w 0x16342c787a10f5e 0x1b1412282a50b12 0x2a3c3c087770e76 0x1242fb426f8f2a) (w 0xd14232830308f6 0x14642cf806300b6 0x5f4166855b03a6 0x5d420b893b02f6)) (q (w 0x15d430186070ac2 0x179c268853d06fa 0x1ddc39d86c50f5e 0xb8c4ea40498dc2) (w 0xf9c49d8315057e 0x181c2ce856102ea 0x14f41be85750c06 0x16cc3bb873b09a2)))) (q (q (q (w 0x88c09c86aa80b7 0x183c3d083e70832 0x13ac024855300b6 0x1e543a6878105ae) (w 0xfdc3c7843b151e 0x17c0fc81f709e2 0x200c0d5876a8093 0x2a3c02484d50c2e)) (q (w 0x1e3c3a6843b0f2a 0x5ac481404987ee 0x91c11082b10cd6 0x9bc3948049047a) (w 0xfdc3c784eb03ee 0x10ec3ca874d05ae 0x8ec02f826709e2 0x57c1dc86fa8093))) (q (q (w 0x644024405b8dc2 0x170c03186fb03a6 0x12616b86e10276 0xdc1bf81ab0e99) (w 0x1dac024854f0b9e 0x1d7438983f70f1e 0x17e0d9802e8093 0x5d637081ad0092)) (q (w 0x1b840bec34918f5 0x6b463b878e835b 0x1b820d6c74d0dc2 0x120c3c741f79452) (w 0x186c2be84e3186a 0x1e5448b83010746 0xe04167845d1532 0x7dc0d68781080e)))))) (q (q (q (q (q (w 0x154c2aa8819100e 0x16c37d81390e9a 0x1dac370802f02be 0x10ba0d6c75d02ea) (w 0x2f7a0fcc1ab0756 0x1b8409d890b00c6 0x9a41e083f08443 0x8842a78589168a)) (q (w 0x16c09c42218e26 0x1e3a111c5db0a5e 0x88c3a6822103f2 0x5d40d680490eba) (w 0x285449640498ed6 0x54c0a8866b0e52 0x5d6370813f029a 0x7d413688fd0e25))) (q (q (w 0x154c37d85290456 0x16c09e802f02be 0x7440e7806302f6 0x5d402480f30dc2) (w 0x178c3ca41ad8ed6 0x1624389803704d6 0xbc2a786fb0366 0x18c0e5813d06b2)) (q (w 0x1dac0ba80490dc2 0x9b41c3879483f3 0x1bec389803704d6 0x7e4370815f004e) (w 0x5944968729035a 0x16c3b581750092 0xbc1368576835b 0x28a40e9806311b2)))) (q (q (q (w 0x16c12b86fb0332 0x12437081ad047a 0x6b6324876b02ea 0x1c4c370805f03ed) (w 0x1dac0ba804901f2 0x7d44fd813c83ef 0x6cc47e8063039e 0x3540fcc02f004e)) (q (w 0x275c00688670df6 0x1d74370886501e6 0x5d402480f90e26 0x6b434581f70ed6) (w 0xe9443641ad8c92 0x11c18981f7860e 0x173c19d83fb07fa 0x2a6c2aa854f100e))) (q (q (w 0x1d345b382cb00d6 0xbc02d84490eba 0x1ddc39d81ad00f6 0x11e3b581750092) (w 0xff401e831d03ed 0x173c040833b07f6 0x15542a78539100e 0xf61a5806b1536)) (q (w 0xb2c01e81e30c91 0x16c224875d0e9a 0x1b843bb873b005e 0x75c3b581750092) (w 0xeea023c047007b 0x3cc370802f04d6 0x10407f407b8502 0x6b62a487128103))))) (q (q (q (q (w 0x2a8c5b381690e51 0x3e4136805d0d16 0x1d34538899b0e26 0xbc0af86fb0eba) (w 0x5d402480f30dc2 0x31a202ec66b0ed6 0x1bec0cc87ed00c6 0x5a6370824b0556)) (q (w 0x12403d804700b9 0x23f202ec76b02ea 0x225c017803703ea 0x251437d80c50486) (w 0x5d402480f30dc2 0xf4023866b0ed6 0x1bec11f822680f7 0x1ebc2a088030f1e))) (q (q (w 0xd4c0af805b101e 0xedc2c4858d0b22 0x1e544d38937049e 0x1b843bb873b00f6) (w 0x11c335876b02ea 0x6b202dc05d0502 0x16c3948293052e 0x1dac0ba804900ba)) (q (w 0xb9202ecb4500b7 0x282401785db0a5e 0xa44345875d14e2 0x1e5c3b5817500ba) (w 0x92c37d80c500b6 0xfe202ec0470cd6 0x1ebc2e784d309ee 0x1e542a9854f076e)))) (q (q (q (w 0xaac54f8169047a 0x1dac0ba86e100ba 0x1e5c01e80470cd6 0x266c5a2403d80b6) (w 0x12407986e1005e 0x12602d876b02ea 0x24dc12783b709fd 0x124140807b0f2a)) (q (w 0x16c3cb803d0e52 0x1dac0ba80470cd6 0x31dc21c8a94807b 0x1aaa023c1e50802) (w 0x4183403d807a 0x158c2d382d51342 0xf740e2883710fe 0xff41fd891f0766))) (q (q (w 0x1644425886b1006 0x61a485890b1e 0xdd2024c1a313d5 0x28a4555405b8b7e) (w 0x6440cf81ce80bb 0x215463d407b8366 0x18dc0ac834d1536 0x266c039872d052a)) (q (w 0x2fc1b3800d09ce 0x1a6403d89e31552 0x7fc100803d0e36 0x31dc39381910ab2) (w 0x6cc02e824b0366 0x27e421581c880bb 0x68c0d382f280f7 0x1741b88191144e))))))) (q (q (q (q (q (q (w 0xbc02ec24b0d9e 0x57e0f282f282b3 0x14c00688450a65 0x56402e86cf0322) (w 0x5a60b9819f0496 0x5a40bac6310159 0x56402e86cf0322 0x67c0ba41698496)) (q (w 0x5a40e9815900ba 0x5a612586cf0322 0x5a412581e30d9d 0x34101800282eb) (w 0x5a40ba80531316 0x1b3c0c8805d02b2 0x84c09c41598496 0x19bc274866682d3))) (q (q (w 0x100c2d589bc82eb 0x6b6511803c833f 0x27c401e41c58592 0x7de5a686628393) (w 0xa4c54882e91435 0xd343de86f08427 0x92c51c86f9095a 0xabc09f82ab047a)) (q (w 0xb3c61c42218526 0x18cc110885710b2 0x97c3ee86210dfa 0x4fc01681f51876) (w 0xa4c155823d055e 0x109c55a42218496 0x89c2bf890d073e 0x88435686950762)))) (q (q (q (w 0x29140148c371876 0x20f40fa87e5034e 0x8f403181cb0426 0x6c454882af027e) (w 0xaac12f802d1436 0x74c12581710526 0xa614982ab0332 0x69e319806b0dd9)) (q (w 0x6c6325806b0e9d 0xa4c155825d0051 0x17c4b4402983c2 0xa614980290496) (w 0x5443b6405f800a 0x23920e5c6ad0c96 0x14fa109c2cf0696 0x12ac01e4221901e))) (q (q (w 0x8ee3fa803c8447 0x1554435880700f5 0xd340b780bf027a 0x75c03187a50f22) (w 0x1ab4039864b029e 0x3543af407b82b2 0x1cac3c886d502df 0x1cc0f081e50c96)) (q (w 0xa043a781d5039e 0x22fc37e86ad04fa 0x97e4128a9a847f 0x1d3c0a7816f82de) (w 0x1bf4356827f03ea 0x65c432864b02f6 0x5ba133c23f117e 0x1cac148868d0286))))) (q (q (q (q (w 0x65c432864b04ce 0x1d3c356823f02f6 0x7d445f86fd04fa 0x78455e414384fe) (w 0x6c429b875e82df 0xa9c2c48a490a9e 0x1ab41408abd03ae 0x65e45f827d0dfa)) (q (w 0x65c0a78a490c95 0x1f940b786ad0e56 0xba0a1c27f0286 0x53c1a685df110a) (w 0x1ab451780750c96 0x1cac5f18bf10f22 0xa04105824b031e 0x240a184070e9e))) (q (q (w 0x78c0fc416f84fa 0x1ab403b875f01aa 0x1cac3b6815d1136 0x151c4ac83c70d1a) (w 0x7fc37e8143005e 0xba0aec16f001a 0x50c203815d11f2 0x278c105414384fe)) (q (w 0x9fc03b81730056 0x68c5138a291136 0x50c4e481e3030e 0x1ec4ef415d8366) (w 0x61c0d18a2702ba 0x1d3c0a1889b1392 0x794548407b8366 0x77a0a1c07b04e6)))) (q (q (q (w 0x1cac0a788f3134a 0x3cc0a1879103c2 0x1ec1398a910e9e 0x3403a864b0d5a) (w 0x50e03d8051015e 0x784395814f08b1 0x1ab40b9897d03ae 0xa0403d80f300c6)) (q (w 0x192c0d9814304f2 0x50c03a86108287 0x16920a1c07b00a2 0x1f94017414f80be) (w 0x57600580090006 0x50c0a7416f8286 0x65e0a1802e829f 0x2dec1fd84a31645))) (q (q (w 0x5ec40385cf15be 0x97c2aa854f0f06 0x1bf406a853706b6 0x18c00181f50402) (w 0x1d3c3b6834b0ebe 0x841ca80e883bf 0x14541d18957004a 0xf14476800d02da)) (q (w 0x3cc028810904e6 0xd2c0ef80030b4a 0x1d3c35680630eda 0x53c0cb81cb0c96) (w 0x860a1816f148e 0x9a074c61f0079 0x18c0b0800503e2 0x1ba406a82e704a6)))))) (q (q (q (q (q (w 0xc39681f50402 0xed431b80ad09d2 0x50e38d87250d32 0x18dc0a7c1e3004d) (w 0xb9c031806b000a 0x1cb40fa82010dd2 0x1c9434c84e90006 0x50c07c87010e36)) (q (w 0xb2c58241438d32 0x4d603781351542 0x3d607a82871541 0x1e61d183ab00f1) (w 0xd045e481f10249 0xff448a87270c6e 0x173c07a81ab0816 0x1adc2a9854f1032))) (q (q (w 0x3d638d871d0e32 0x3d42e181350a6d 0x2c1441b85bb00f2 0x80437480d50596) (w 0xf641ee80ad0006 0x123438d814317d2 0x1adc33d86991816 0x1c7c38e87210e32)) (q (w 0x5842b3870080f3 0xd6c47280f90c6e 0x2f2400782fd122a 0x1c7c38e867b0e36) (w 0x1c8c0028c0b0d32 0x34202ec07900ba 0x1cac32d8005001e 0x3461d183ab075a)))) (q (q (q (w 0x245416487b71791 0xe3444d870101f2 0x354002800f0e3a 0x1c7433d805d0dd2) (w 0x344605869900f2 0x17638e871f00f2 0x249203cc1f513cd 0x293a068c94b087a)) (q (w 0x137c00281871002 0x3d600180d1093e 0x50e3a884e90e91 0x3fa07ac43d01e9) (w 0x3d445840ff822a 0x34600180d1093e 0x75c560819d0fe5 0x164c15282a7047a))) (q (q (w 0x17460580550b92 0x25dc14082710746 0x8cc1b1851504c2 0xb402f84b70712) (w 0x26450940f58402 0x68c00285e103a6 0x8ac11e817b09be 0x17242978581044e)) (q (w 0x22c41b183a300aa 0xb406a81f5094a 0x28fc1bd40998402 0x14bc5094115827e) (w 0x6ac00285db03a6 0xc0409383d282db 0x70407680ef05c2 0x18c03a8a9f1496))))) (q (q (q (q (w 0x74c1388277001a 0x5d400281cf00a6 0x2c6c08a816d075a 0x68c22184d7033a) (w 0x38401b80030352 0x3be0a18b4301aa 0xb3c54184e90ef9 0x304458d41278286)) (q (w 0x5be47283410692 0x4561bd8b990229 0x5d413180ef09c5 0x4540b783a3075a) (w 0x38410280990942 0x50c5a1860101aa 0x34420280f5024e 0xc01b8201005a))) (q (q (w 0x3460fb865a8133 0x2d3c077cb5d17f1 0x4560f3893c81eb 0x22ba093c9450009) (w 0x172430c8c6505fe 0x5be01e82010f5a 0x2a6a0cbc2570105 0xf20d1c34b0af6)) (q (w 0x129401e41a9894e 0x77e254803c8397 0xf20f8c4030079 0x123420441f98fca) (w 0x8fe24f803c8417 0xf2129c4a30079 0x12dc01e4261893a 0x99e25d803c84c7)))) (q (q (q (w 0xf2134c36f0079 0x123410442018402 0x9be25c803c8413 0xf2102c2050079) (w 0x123420342038406 0x9de46a803c84e7 0xf213fc4b10079 0x256c01e42838f6e)) (q (w 0xa564dd803c850f 0xf2155c5d10079 0x271401e42af9372 0xb364db803c8563) (w 0xf216aca1f0079 0x2a5c01e42d792a6 0xb8e553803c85c3 0xf2173c48d097d))) (q (q (w 0x276c01e42e995a6 0xbfe2b8803c85fb 0xf2065c0cb0079 0x2de401e4303962e) (w 0xc562468b448617 0x2eb218ec48d0b15 0x15bc01e433b891a 0xd3624688fa868b)) (q (w 0xf21a9c48d06fd 0x30ac01e40b18162 0xdbe45f803c86b3 0xf21b8c4730079) (w 0x8cc01e4375944e 0xdee446803c8467 0x232059c0b30079 0x1234017408d891a))))))))) (q (q (q (q (q (q (q (q (w 0xdf624686ee805f 0xf2187c30f0079 0xd5c01e42df85be 0x3e007803c86af) (w 0xf201cc0390079 0x6f401e437f8b2e 0x67e0cf803c837b 0xf202ec05d0079)) (q (w 0x2c0c31b403d8132 0xe1e1668a188133 0xe260d9808d0071 0xe42110c22101c5) (w 0xd2447f439182d6 0xe9602f86fe872b 0xec634a814d0de1 0x1ba21d9c13f1775))) (q (q (w 0xece00283b3184a 0xec61d983b10cad 0x24c21d9c3630395 0x3cc59243b983e2) (w 0xf064d889aa8777 0x317c3a783370e35 0x89c00e8224866f 0x7be0f78a32803b)) (q (w 0xd72112cb4f0d41 0x207c1a4809d06f2 0xde601b883286bb 0xec437586b30202) (w 0xf1e1a486e7005a 0x7242e7883306c1 0xc4c157836b14aa 0x16fc1838311057a)))) (q (q (q (w 0x270418080450b5a 0x1bac359879d067a 0x11dc224802d0762 0x6aa022c1f10692) (w 0x11442585cf06f2 0x1161d883c70dea 0x7264f68199160d 0x1b44e1881b0275)) (q (w 0x20dc4a385250b76 0xabe06680d30b42 0xf5c16386e30dfd 0xc5c1a082af06e6) (w 0x1bcc23a891f07fa 0xb41d886eb0d66 0xb1a157c1f10b56 0x16ac23482870782))) (q (q (w 0xb0c16b42bd83e2 0xaf4267827f0856 0xe6c1b1830b095a 0x173c2e9881f0f5e) (w 0x72437e8833055e 0x67e01681f1033e 0xbfc13182f50ffd 0x7ac36541c988d2)) (q (w 0xd041a5811d0c66 0xfb40e488330202 0x11437c819f0dea 0x1b9c1d886eb0d66) (w 0x116378802d019a 0x1bd40d6819d0505 0x1140cfc2c9059e 0x67c0164045805a))))) (q (q (q (q (w 0x21442828792833f 0x10020e4c34114d2 0x18fa131c0470416 0xd2c1fe427f8dbe) (w 0x5fe0bf85e28507 0xe72157c02f0079 0x53432c42c3933e 0x7d40d442d78d2e)) (q (w 0x5ec164841f0742 0x81e103800285eb 0xf2217fc5ab005d 0xa407043078192) (w 0x12b40ef4029977e 0xc4645b83d281c3 0x3540ec87a311e1 0x37c0724145828a))) (q (q (w 0x47206fc31701c6 0x1abc1a087cb03ca 0x7661d5839907fa 0xc4e39880d50a95) (w 0x215c09282ef03a5 0xbbe00281e5030e 0x178c0eb828107dd 0x1c621b0c2450552)) (q (w 0x122c0eb81e90552 0xff426a83410856 0x207c2c985cf0c1e 0xacc1d5839b0b92) (w 0x141431c436b856e 0x105403583410856 0x201c3e6833f0672 0xacc06a854b0b8a)))) (q (q (q (w 0x1cd439882b9056a 0x13ac39f42ef85de 0x10ac2ac87ef0e06 0x10540bd80630682) (w 0x1f3419f83390836 0xad415985c5100e 0xbbc34d42b98572 0xdc39e42ef8e5e)) (q (w 0xbbe17786d086e7 0x21615b82b30109 0x1714403879d0e65 0xad4159869b0626) (w 0xbbe39782ef0e72 0xa189c1f10845 0x2fc21a43798402 0xeac2a5865d0e7a))) (q (q (w 0x16cc4148819075a 0xad4159879d0692 0x1cc417786eb056e 0xbbc37582010e5e) (w 0xeac1b9439b8e66 0xad415983491052 0x1ccc1cd872f056e 0x251215bc7390e62)) (q (w 0x1b4417786eb03ca 0xae43974373856e 0xde414f439b8e6a 0xdac11e815f0736) (w 0x1cc40428153056e 0x92c38c87330d36 0x21636882ef0dd6 0x21604283730e79)))))) (q (q (q (q (q (w 0x1cbc01782b90a95 0x152a14fc0850e6a 0x1ce43ce85b31032 0xad4159872f053e) (w 0x6cc5fa429f8e66 0x1bac277802f0e06 0xa7c05f808505de 0x6c09e429f8da2)) (q (w 0x6e2c9852f0552 0x18c39c89a30c71 0xce419f879d0696 0xa9a15bc2b50566) (w 0x75c2c9861b1272 0x15640e785b900c6 0xacc0c881b3056e 0x1c6434d8153056a))) (q (q (w 0xbc39787330496 0x2142778703053e 0x21636882ef0dd6 0xa7e47c8611179d) (w 0x1244366418f831e 0xd340a9807d80fa 0x1c0419d83530692 0x2edc21684ef0496)) (q (w 0xace5eb8017006e 0x1f61a4842d00f9 0x6cc14f802b17e9 0xace20882730566) (w 0xad63b7805f0e3d 0x30a02dc52500b5 0x30d2060c0850182 0x70c24440c383c6)))) (q (q (q (w 0xacc5d3847e856f 0x75c09d855510d6 0x15640e7845f00c6 0x9cc01781b31532) (w 0xa7614e87108573 0x8e415383671209 0x153c11e8589046a 0x18c0eb813b01ce)) (q (w 0x5640d98559039e 0x10ac5f940e78322 0xb2460e84270aaa 0x39c4fb8bd71706) (w 0xbc27781590322 0xbc1598bae846b 0x63c15c42ef846a 0xa7411a827305de))) (q (q (w 0x2f8c11ac4ef005e 0xa7a15cc02f0366 0xbc0c782b9129a 0xbc159829c853f) (w 0x16d215ccbaf09de 0x74c24480630682 0x1ac30d42ef8306 0x5c0f582cf1706)) (q (w 0x1fdc234830105de 0x2f5c18a8baf0572 0xa7e0178273053e 0x2ee41a4812b11d9) (w 0xa745eb81910676 0xdc131823509de 0x1414f802f01ce 0x8d60a6876e8257))))) (q (q (q (q (w 0x11341fc8493021d 0xedc12380c5029a 0xbc2368af2821f 0xdc16f8004853f) (w 0x1040e342df807a 0x170c29b822b1592 0x71e042852f0b02 0x12177c3b90009)) (q (w 0x24944a54339947a 0xdae221836783e2 0x8e605f823902e1 0x9640c58929084d) (w 0x7d411d418b887a 0x203c1ce822706c6 0x20ec4594373903e 0x109a1cdca3d0366))) (q (q (w 0xe7c03182c9071a 0x173c297881f0a6e 0xe8606a81870bb6 0x1aba1d8c1f105a9) (w 0x57459d4235846a 0xdd458881a88773 0x7d40bd800303e2 0x14a43d782270452)) (q (w 0x6de0db888a8353 0x1401e839b006d 0x61c21443c18746 0x2e5409682c903e2) (w 0x1ac3b4810513ea 0x153c2e78555100e 0x4b63a1863f1216 0x11c0d28b930ec9)))) (q (q (q (w 0x1554403806b025a 0xcec3a1863f1216 0xdc07c8a07177e 0x5c35087090d02) (w 0x23b2023c005139e 0x4b63c186850756 0x14bc2e786b10651 0x4b21e3c5b91096)) (q (w 0x40448a412d95aa 0x18ac1d582cf01f2 0x6c432186350c5e 0xf26042812d00d6) (w 0x774376824b0e35 0x10b448886dd01aa 0x18ec3a7874b0756 0xf1c1e487471406))) (q (q (w 0xf5e08289cf002e 0xeac1eec1010425 0x1a5c35686910c5a 0x5c1eb86a50d3a) (w 0xf5e0428105139e 0x141eb81f1014d 0x95c18e40a7808e 0x1ac5c1431d800a)) (q (w 0xf9e1a68bd7025a 0xfa6502840b0c8d 0xfc642d852102b1 0xd7c29b82c90112) (w 0x21ac1f48b8300d6 0xff42ed85d50a5e 0x4141f3834d06a6 0x4a21f4c017139e))))))) (q (q (q (q (q (q (w 0x1bb412581590136 0x35406685930a32 0x24442ed806700ca 0x1d2c1d588c511da) (w 0x1c14501863b0e9e 0xf9c1f487450d72 0x273c00b834d078e 0x2140828047000a)) (q (w 0xb241f88b4080cb 0x14bc435835f0a6e 0x176c2ea806b078e 0xff41928b3716be) (w 0x2ccc1eb80050756 0x11c0828065014e 0x29c59a8017139e 0x11a414a406580ca))) (q (q (w 0x16d41808b35176e 0xed41e38b57025a 0x192c0d880f90696 0x5c38a86ad0d1a) (w 0x19e0328047139e 0xb240cf81910359 0x216c11e88a48137 0x98c04d8b4102be)) (q (w 0x14dc096833d0592 0x173c42585db0a5e 0xeac1fe85d30f5e 0xc9415e83c88137) (w 0x26c0358b830536 0xeac1fe85cf1096 0x29d41ee86a48137 0x2cdc34b86910c5a)))) (q (q (q (w 0x2141d5809b069a 0x19400289cf0137 0x29e00b8067008e 0x2e0c14d82bd0649) (w 0x245462a8632825b 0x4b432182cf122e 0xd2c31a862d01f2 0x19c1d580a714fe)) (q (w 0x11c00289cf002e 0x2aec376406780ca 0x5c053c0bf01aa 0x2cca096c69d000a) (w 0x173c0cfc7b5034a 0xd0409681390a9e 0x280c34e8065139e 0x19600b804700ce))) (q (q (w 0xeac03280a71221 0x19c34e8a030e9e 0x11c00289cf002e 0x31ac3384047806e) (w 0x2a6c6218ac680cb 0xeb41fe406780d6 0x1a74328834b014f 0x93c630412d8d42)) (q (w 0x38445741ad8e3e 0xe9c12381f503f6 0xd8c0d6824b0de2 0x153c4878a850b12) (w 0x5243b6806b01f2 0x29c3a187090d02 0x4b4063803712ae 0x38600b89cf008e))))) (q (q (q (q (w 0x281c5df833b0579 0x1a0407c81370eca 0x5c06387430e12 0xd2c0cf4137820a) (w 0x3841a08105026e 0x255c4e78017025a 0x8a070c047006e 0x12011c4ef09e2)) (q (w 0x13bc01183d70136 0x1a8434b86ad0696 0x14bc5aa806500ce 0xdc4e780170bb6) (w 0xa0c32f4023808e 0x255c01180e10cc6 0x8e02389cf006e 0x6bc25688910649))) (q (q (w 0xd2400b864b0702 0x17bc01b8911068e 0xf545ba83d90b3e 0x1ebc40c85cf07f2) (w 0x153c08283470686 0x31c0a089110aa6 0x18b4320862b01f2 0x18ec13f86290c6a)) (q (w 0x273c02380230c7e 0x21c2011c085002e 0x3f4124828500de 0x5645cf813d01f6) (w 0x19cc33b80c71222 0x5c33886830cf2 0xff42ed852f0b26 0x5ac08a4065810a)))) (q (q (q (w 0x298c0ce804a80cf 0x18c44d404b84b2 0x2d7a070c5370137 0x3ee01780030402) (w 0x161a08ac1e70e4d 0x42c5d9412d875e 0x2bc05487ce826f 0x1b4037805a8283)) (q (w 0x154c40c874b075e 0x2543ad80d50b86 0x1be435480f30d86 0x16e04281370282) (w 0x3543a583810ed1 0x206401b87910eb6 0x3cc02d813b0aa6 0x1be43bf86a90216))) (q (q (w 0x51c3b4405b8282 0x40c02d86890d52 0x2ecc1ab800280b7 0x16e085805b015e) (w 0x16c11d89e70771 0x9a4004800b03f2 0xf4c22a815c812b 0xb340ef8095116e)) (q (w 0x240fc822301d2 0x256134805b0016 0x24cc057c4c30045 0x8f411782470cd2) (w 0x134a09bc6f90f22 0x1be409b88a30fa2 0x1aa43ad81f50406 0x12b401b8bb50f22)))))) (q (q (q (q (q (w 0x8ba09bc09515ce 0x1a24002866915fa 0x183c59c888109a6 0xe042e4881f0a5e) (w 0x4ee3c8821f01aa 0x8f412789630cd1 0x50612587270016 0xa041ea89af0a2d)) (q (w 0x54c0a0881306a2 0x4ec37c824b0e4e 0x4dc11181f10efe 0x1d2c134805b095a) (w 0x1c4435487690eb6 0x2ed43c88b5f15ce 0x105209bc095006e 0x16043e688a30996))) (q (q (w 0x4ec1c085c90b8a 0x1dfc1d786f901aa 0xc2c0fa820307fe 0x2ed409b81df0396) (w 0x1c4401b8b5f0f22 0x1d6c3b486a9012a 0x2e8a04ac2690e96 0x8bc104809500be)) (q (w 0x134a09bc21f012a 0x243430789ff0922 0x4dc451857f101e 0x7d404a8791176a) (w 0x29a09bc75b0d52 0x3d43f687e3066a 0x243429686a90cd2 0x9c5d9413b9006)))) (q (q (q (w 0x75c03180050c8e 0x54c1548a0d1536 0x3543b4874b012a 0x203c2c4857f0a5a) (w 0x5063ad86a91146 0x19c32381511535 0x504393813b000a 0x1d2c451857f0a5a)) (q (w 0x1d6c35480d50ed2 0x14dc031838c8277 0xc5c25981808283 0xff416882cf06ca) (w 0x8ac1cf89ff07f2 0x153c29488190b9e 0x1dd416581410aa6 0x50604280d503ea))) (q (q (w 0x51e04a81bf0411 0x51c3ad81410009 0x8f427084df0746 0x25410f81370276) (w 0x1aa43b4874b03ea 0x1be45ce8bb28283 0x2400580950282 0x16c4f3815c8283)) (q (w 0x144cd802e828f 0x19a202dc05b012a 0x111c12184e31256 0xa4c285831f0e4e) (w 0x4ec11e8ba3053e 0x2e7413886f9026e 0x16c0a381f50282 0x2e04a800b0012))))) (q (q (q (q (w 0x14da02dc0951766 0x148a04ac5e30f46 0x2141f04137810a 0x50604282be8277) (w 0x27020a3c0850a31 0x214311416b810a 0x676042851c8303 0x47a04ec0850139)) (q (w 0x214080411f810a 0x604280008203 0x4d20b4c08502d1 0x2141ae4135810a) (w 0x21604280de833f 0x5a06fc10906dd 0x28411241ad84ca 0x68e0a881a28143))) (q (q (w 0x2b9a0d7c0c705c9 0x315447283490106 0x99400280170ede 0x93c5a4866f0ea2) (w 0x20e11e824b0e5a 0x4f440f8335073d 0x31c3cc8989013e 0x1e4c01b809f8682)) (q (w 0x1cb40a987510692 0x5c3378b5b0496 0x93c01b8798837f 0x164c2978545023e) (w 0x1efc48885db01fa 0x19bc5ad80c7037e 0x99400b86c90ef6 0x6fe125872d02a6)))) (q (q (q (w 0x219c006821b02f1 0x79e002825b0be2 0x79e0f3843b0e2d 0x193433780670e59) (w 0x19e0a8814d02a6 0x19c0e483a1014d 0xbc0e341fb8822 0x257429782d101c2)) (q (w 0x7ec0d583490bb6 0x19c13280d50ea2 0xb242bc8480838f 0x17544ae81d710d6) (w 0x5b60d5834902da 0x72421382c912b9 0x71c0bd816d10a2 0x71e03387510822))) (q (q (w 0x21640e4c063029d 0x2d6c0e38a831742 0x1abc03387610cde 0x14bc07082ae838f) (w 0x7ee06a839f0b92 0xbc104cb131261 0x7ec1d183c104e6 0x86e37f80671506)) (q (w 0x1bfc00286d9038d 0x6ac3c942258ede 0x6cc2a78af50b9e 0x1d44357876101c2) (w 0xe8c49582af0ede 0x19c0e3821b044a 0x1d8437f8037000a 0x45a033c76f0d5e)))))))) (q (q (q (q (q (w 0x26c15741178322 0x1d8408b8a8310b2 0x2d6c0df8717000a 0x92c0f38b4b0cde) (w 0x19e3b786af00ce 0x176c04dc1910035 0x54c4ae80a71506 0x45e063824b0e5a)) (q (w 0x45c1a4809f0539 0x1d8433781bf049e 0x1cb40a987990ea2 0x2a2403f409f8496) (w 0x874230842b1516 0x1ef415282a909aa 0x1cb43cc86c90ef6 0x9ac38b407f8496))) (q (q (w 0x2fc4ec89110aca 0x2e7c4f182510502 0x1fc11e85f10322 0x173c40f85d30f5e) (w 0xd240d585db0b26 0x1404f876102a6 0x7f43a8824b0e5a 0x1fe357876f00ce)) (q (w 0x1e14195807d033d 0x173c2e987af00fe 0x1d443b086c90356 0x54c03381fd0f32) (w 0x1dbc357824b0e5a 0x7f455d809e80ff 0x1abc03380050ede 0x207c62a8380822f)))) (q (q (q (w 0x1d44002809f0f32 0x1abc3b7806703fa 0x320dfc7610f0a 0x17c438b80d710ca) (w 0x135411e8083022e 0x29a40f5848b0856 0x173c30783fd0682 0x1404f81530f32)) (q (w 0x19c0fe824b0e5a 0x1fc3c986af0ede 0x20e0df87611506 0x3432681eb00a5) (w 0x2fc06b80d91536 0x7ac53483fc822f 0x342a780530b9e 0x1d4406b80d9022e))) (q (q (w 0x2aec125872d02a6 0x1fc3c980830322 0x1dbc3578005013e 0x1862029c06703fa) (w 0x274458e841d0036 0x262c24582d90856 0xd0453481eb181a 0x54c3b080d503fa)) (q (w 0x1bfc122876f0d5e 0x1fe033879900a6 0x173c2e9832d0351 0x1fc041c3fd0f7a) (w 0x1e643b78153048a 0x1bfc06a806703fa 0x1fe3b086af00a6 0x1d8437f80d50105))))) (q (q (q (w 0x29a412e85ca8107 0x27c1d083fc813f 0x1bfc3b78afd1402 0x284c4d1409f8ec2) (w 0x14c430c817b0a5e 0x29a4245842b09aa 0x53412380830682 0x1cb40f4809f0cde)) (q (w 0x1dbc357876100fe 0x1bfc03381fd0f32 0x130c396407f80a6 0x5340a9864d0cde) (w 0x27e3b786af02a2 0x19bc29b83910061 0x914123852f0e5a 0x6ac04185db047a))) (q (q (w 0x1403f87930692 0x1dbc3a886af0ec2 0x1bfc03381fd0f32 0x122a018c09f00a6) (w 0x18c0f589a305ee 0x1f343c98537000a 0x19341a083490a5e 0xd6c47285c90b8a)) (w 0xc43c28a830702 0x14c37f80d5013e 0x1dbc033879903fa 0xc63b086af0ea2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436943164614871021813957627690432533364765),(1,1917106),(2,174),(5,131953945895024),(7,1058451475145834560),(11,1523798),(12,5030619471559233034823523358998559),(13,1072108970650359255324858507286),(14,11438305440069220491314),(16,1116995523670302840),(17,12483526800),(19,842269899086766222),(20,128655813894240),(21,1058448728514551943),(22,1491030),(23,1917043),(24,2064508),(25,9335137998015013806255),(27,2039994),(28,71031291772857637833588850),(29,9335151500565276999836),(30,16712024178),(31,1139543209359646895),(33,132505983983792),(34,581888040229869106081342677015),(35,102265051619472),(36,15503769777),(37,136903694704823),(39,13624279181),(42,12618608874393092939858),(43,460550267830307604527801688089),(45,16107331696),(46,105563586183232),(47,16980123835),(48,12618009843415447429145),(50,314451814750145224670804967077901871841305),(52,1020135437826175646525613670425),(56,111230326025496487961305136),(60,129205166882867),(61,9150643509288452178040),(62,2454456322406842629050850762940448),(64,34457485285851971472023567),(66,25577393817150391245278141298661327990851740188678),(67,65288783350142316842197135),(68,102266796138550),(69,106115422724249),(70,6899902032168378056819),(71,16912957470),(72,109413756493959),(74,299607786041985620508739362830),(75,708186330525489717430808944659),(76,9150449851753615007760),(77,8782855341994136039816010540507158),(78,8376917447770183825685918350172194),(80,10470228001),(81,16712106073),(83,12986944724889504055321),(86,128655746875456),(87,106115355607193),(88,124255217016946),(89,6936818045460558168178),(92,14757953769650516557876),(94,136901748523191),(96,15089589791725851959306),(97,96218677125135),(101,1099002566376079474),(104,105563317084184),(111,842273747042017394),(112,708172733763010338040922243103),(115,581901640830118012546023940122),(116,842266599142613106),(119,1121502420624670753),(122,1121502420288675873),(125,131957100306544),(127,282278439581799577845237981194),(128,155185875094005305429377127042839549837335),(130,16107307089),(135,36574249231379230812790809),(136,132506654998721),(138,8855234388731628486720),(141,299615645461932311582263738393),(142,1139543212648169648),(143,29233222134314316329594321042099601097795785900042),(146,132506654998704),(147,16711606448),(148,7870367244415686452791706793541649),(149,824221955875135514),(150,594280736224117942634756128793),(154,136129065544303796074289267346410903396367),(155,1823976541990764550),(157,37480390175749196260900892),(160,1805998431794724936),(161,16913350734),(162,26296534919090934823247901),(163,1751918947952836614),(164,86443509197128211359801366),(167,102816082436238),(170,136901748514951),(172,15503646784),(173,9150422813657874776121),(174,15705006227),(175,1085494516138827951),(176,1080969470195408960),(177,106115422724241),(180,389297484288523703855386854194951345029126),(181,1012735900393213761052850970642),(182,314448490808012149424359133748101055242265),(183,3793263718511453111298992850067481),(184,12215058455),(185,9866182799),(186,138554169819160),(187,12282110094),(188,102816284008587),(190,100953829121806990763106383),(191,299610809352780439751368302624),(192,7626493056676983223126425174900808),(197,16711999671),(198,8560117965864955469854),(199,8670987630975894544551),(203,132503433502873),(206,17530678889124769464139782),(207,68623768606604394096035633998932336674),(208,1040455771018674311),(209,3579082724898160951313),(210,139104396075216),(211,819734300642762767),(212,127247965455200005283831830),(213,12987016787981637378080),(214,704571),(215,86446866914381590702579737),(216,1116971880478400527),(219,9335137998015013806219),(220,864726316451233807),(222,1058472917166243954),(224,279803768244540444497489870862),(225,132505379938449),(226,1058472917166080071),(228,102816082436111),(229,134155586912370),(230,710614156725252678529719926816),(236,58490798614115696094255323953840242717),(237,15237537589268316872726),(239,134154512908402),(247,1139543212648366273),(248,129208120270962),(249,9335137998013805895825),(251,83567246057496),(252,842271545871089778),(253,5050783033777710294734331296612383),(254,138555109113945),(256,102816619585650),(257,100617327632498),(258,102816350888050),(259,128655344189586),(260,623997044103090316134365651097),(261,15705333875),(262,1139547610426065079),(263,931005871798895162593184219232),(264,136352327729185),(265,255044967790932804960025493521),(266,6957173539756478022558477596229657),(267,45943645779875041280000025),(268,1116998272918429726),(272,93997229354213564211183636),(273,124258908258418),(278,139101174235293),(279,9150666030035837517881),(280,136905372598447),(281,134155587002482),(282,138546786869273),(284,101166211072023),(287,134705409581170),(288,15704997989),(293,1581239),(294,12618099930801560543254),(296,127005942538418),(297,124808731189362),(298,1121523313359126711),(303,195611150781955346336275677201),(304,134705409843314),(305,132506654728307),(307,139104664330354),(308,14161174642),(311,136905641074802),(313,15436898419),(314,15704997921),(315,1017928977057505394),(317,299615645461932312132623532057),(323,139104060350578),(327,96217066512522),(336,71031291772857638706036870),(341,76473450479735696176791666),(342,1139516820946133137),(343,2040042),(344,1017916329385050226),(345,8670793969590283935847),(346,102812659482688),(347,1085497266796888209),(348,8855473085561743728755),(349,96718677800160054364004384),(350,1139543212648358002),(353,240186967199498103152007438358),(354,12618090908758831423510),(357,3579060206902842753046),(361,1080943079768596510),(362,1135043460707270770),(363,837753100084658209),(367,16711606386),(368,842274297670410354),(369,842274297670066290),(371,1139547061005811827),(372,1098993770350174322),(373,139104932995102),(375,9298240006268302876786),(376,1053967119858139311),(377,1040432681274704047),(378,4949479931739378680936744920473622),(380,136903225057464),(381,1062946275592904734),(382,8338874179505261527154),(383,132506319429747),(385,1058472918307094642),(387,11437526309087280939033),(389,1099007517198532722),(390,129758144053387),(391,950343094393421938),(392,9150688557930921828506),(393,1058472918575865970),(394,16912957555),(396,53497365864910495131287566),(397,15237276345301798739990),(398,102266863558771),(400,86443509197128211426959382),(401,1058467422225785007),(403,12886081569),(404,86447346525261846580297759),(405,113643491678320666228826199),(407,139104596238397),(408,138553901662310),(411,614076294640027436117242904608),(412,15772115129),(413,12483190880),(418,124257096065138),(422,12483190814),(424,36574286124867380379582496),(425,136351925035097),(426,19647258430245742634549270),(428,139104932470898),(429,255044967754003262176997064721),(432,792358098593123057195991621664),(435,1121525515402666098),(436,139100771729565),(437,1121528814138876018),(438,12618469216075332902937),(439,842273747041992818),(440,56524071293057989585592434),(441,8377261639227856812533385364168726),(442,1058473471284396146),(444,128655411306610),(445,102816619348082),(446,138548666589208),(447,1058448729051324530),(448,103367622153040725921095702),(449,127008761045127),(451,6936818041062712983666),(452,581888342461598770553766887558),(453,849264650346164774728439889952),(454,15637799054),(455,770075177110709532652544131104),(457,121506505072786),(458,34155733468823776722993184),(459,1058452027854938254),(460,106390084357094681826557981),(461,1121525514328563887),(466,869297544634531894),(468,16712081601),(471,1080990361923018823),(472,9298276035065321767026),(473,134155586125907),(477,120959835725851),(478,1328616869145706530),(480,16711041113),(485,139104932790350),(487,15200626076826783572000),(497,1040455772226904199),(498,12618117929805699014681),(502,138550948839478),(503,1139543212648005808),(505,2028471242300489109506482273075206),(506,1139547061341741273),(512,132506655146159),(517,3579064710499651502097),(519,206716307021912),(528,16711999686),(530,990907380299948189),(536,139104932995307),(537,138550948593688),(539,16912957541),(549,34155069282441684479819793),(550,36574286124867380446691360),(553,15906463915),(563,1085496716571312273),(570,12987052816778924843040),(602,29319661219450040407744537),(609,12953264273),(620,4464630027627306311705),(626,6715421030048287948814),(633,1837536825339363386),(637,1139539912099848367),(639,37783396393906147640672288),(653,1860017436120989718),(660,3449143),(662,3514655),(663,3547423),(667,10551929453568162258958),(673,3514649),(674,3547417),(679,3383583),(683,1116998272918749241),(684,1058448728514674830),(702,100949475365906288218857546),(704,3547447),(705,100615582834826),(713,3547457),(717,12953297049),(721,123322756503161708915318854),(722,138555110015096),(725,132506923581645),(737,10551929453568162258970),(747,851278747542053002),(753,11806461178467179749408),(766,1139543212648243404),(768,138554170064950),(777,86749098369333628722675744),(778,15200554014284338954257),(826,15237447501882203758617),(834,1035930179346415643),(856,12987052816778589241376),(874,34155069282443883503075345),(876,136904701575321),(877,12886147105),(899,102262702284858),(973,1139547611097555160),(977,2629919),(979,1117019159009239136),(983,3449209),(984,596758433233301074223644999712),(990,36574286124865180886564896),(993,1292586425275514912),(994,3088719),(995,129206240559238),(999,12282380438),(1001,119311240405195),(1002,8855473042675487817758),(1003,1544801200426909752),(1005,138554573168861),(1006,16926990841650492131713038),(1007,129204092354590),(1009,12618009843414642122777),(1011,3288653839),(1012,1040432681274515591),(1013,136905372598448),(1015,1139543212648366288),(1019,1139543212648317130),(1020,16912957518),(1021,19647258394216945615552526),(1025,3514721),(1027,3481935),(1030,1040432131049119914),(1031,3383607),(1032,36574286156372784414244886),(1036,3449175),(1037,2810143),(1038,1292581477405999126),(1039,3383639),(1043,26296202859679909463449626),(1049,136351656386614),(1050,2892119),(1057,1058448728581857446),(1061,3383631),(1067,132506654916783),(1068,26599578080260235488075790),(1070,1040432130981970062),(1071,138550747488286),(1072,842273747041968275),(1074,842269899086766219),(1077,3481969),(1084,8633913992245169733770),(1086,1116998272919207993),(1088,13872496542762075086873),(1092,13872496541113814548536),(1093,1139543212648317098),(1095,1058448728581857422),(1096,1139544862318485724),(1099,19647258430258388293386262),(1101,129205167054990),(1105,11437373169657520209951),(1111,13872496542762007986201),(1112,16712106200),(1114,129205166882877),(1124,12986944727638752886809),(1128,1292586425544015904),(1129,10551929440923711389721),(1132,16926990841650492131688462),(1133,4612122915974116999197),(1138,29319698144468883111936022),(1142,29319698112917294823981070),(1146,139103993348301),(1147,1116992773347090489),(1148,129207784300683),(1150,1058448728716075162),(1151,29319698112943136233275424),(1152,1544765462205054998),(1155,1396214294534086678),(1156,16926990841650492131721238),(1158,3514711),(1159,26599578134303431016497166),(1160,29319698112917294823981078),(1162,26599578080260235488083990),(1163,26599578080272879938953242),(1166,12282175623),(1168,76170997470230226033410202),(1173,136903761952921),(1176,9298240006267967332527),(1178,136905372827856),(1179,4464548965583463874585),(1183,24181431293125797785845777),(1185,869298093920854161),(1188,1040455771018903687),(1190,8670811983992216232071),(1192,136903694819512),(1194,127558852821201),(1195,16644243545),(1198,3579060207452397232153),(1203,1040432130444902538),(1216,710654055225011279457386168352),(1217,1020139065046356348182167224352),(1218,849303339624973870246088081440),(1219,7626953570371634206016490371997718),(1224,139104932790485),(1225,9335151511563212128460),(1235,11806461196059701379097),(1236,842274297670353043),(1238,29319698112943136232964110),(1241,1139543212648112304),(1247,1058466872805515403),(1256,571996609764109550677930729494),(1257,114912589840528),(1259,11745239175),(1260,98416425255046),(1265,1040432681274695830),(1266,6567734513308464062525),(1273,129207784546474),(1278,34155733468823776722681870),(1279,12617969311018801094687),(1281,102265051004955),(1282,1080966175620202523),(1283,16912957536),(1284,12987070831177165439005),(1288,100954161410866409458188302),(1294,824256600088977543),(1300,12416573610),(1301,127008760193063),(1304,74962256289173876259799096),(1305,1139543212648366256),(1309,1058470170803527855),(1310,129205167136943),(1315,96217066512527),(1322,12987016787981905813536),(1324,128655344214191),(1335,128653061865561),(1338,129208119345182),(1341,6936818041062713122950),(1342,14564303000),(1344,1053944579198673062),(1356,1062978719843836079),(1357,10551893412126692392977),(1361,26296534923593984359268377),(1365,1040432681274720431),(1366,127005942538390),(1367,127008761110662),(1369,842269899086971035),(1370,126449676247070),(1373,100617059246230),(1378,136905372598417),(1379,102264782405655),(1383,6442901527),(1388,1139539910891790493),(1390,122105197422659802929315869),(1393,837770698042949747),(1398,1058442681200550027),(1404,1139540460714811570),(1405,1396207697397170198),(1406,106114617417881),(1409,9150404794861318774800),(1418,1139547609419432119),(1420,15503999161),(1422,113643491624268673533354039),(1429,105565599457344),(1430,105565599539264),(1433,15704997966),(1434,136355146842232),(1435,15704997918),(1437,16913350842),(1440,128655344189494),(1441,16913350686),(1443,869297544232149145),(1452,1134992874514653262),(1453,1134990677303369817),(1454,136902150955153),(1455,131957100331120),(1458,128658297012326),(1460,1058470170803527819),(1465,16912375894),(1470,100949106403997718168084494),(1471,614061784984482822801965973534),(1475,102264782872600),(1477,128655343943704),(1486,842273747645841542),(1487,11806956639297712128032),(1492,136351925117048),(1495,126456320385126),(1498,136355548889177),(1499,136351925076083),(1503,15704997984),(1508,126456722677824),(1510,6789108968389319221393),(1515,12483190862),(1516,12885540897),(1517,1035933474257379361),(1523,1135033562417520711),(1527,96722736381154319414001696),(1530,100617059385494),(1532,10201727009),(1534,128655746220065),(1537,571996609764109550677863374870),(1541,12886179873),(1543,131947905556510),(1544,16712081616),(1546,1072180897788982561040507330582),(1547,106689880549023540245159958),(1560,824254950485975175),(1563,6714966154390892969998),(1568,136901480038550),(1571,10201784459),(1573,15772115086),(1574,15772114959),(1576,710654055225011278907630157849),(1578,100617059246103),(1579,215419400557778545337688121373),(1580,136905372565657),(1583,1116998272918601785),(1587,127008761045158),(1593,11806974655895244832800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082588 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fa029c2470109 0xdc400240678682 0x37c100823700ff 0x52c605866f04ae) (w 0x1c5a041c24b0e5a 0xce438b409f86f2 0x2cc11b409f813e 0xa059c20105c6)) (q (w 0x162415381d7111e 0x3409c80510a9e 0xa041b7886101e6 0x8dc05980bf06e2) (w 0x92c396820105c6 0x1abc132809f000a 0x14404186ae80a3 0x20e06a835a80a3))) (q (q (w 0x10a204fc245130d 0x278c048802b0416 0x12b41d9402b832a 0xe7c00a81688123) (w 0x14b448680e5012e 0x314451857f0a86 0x25c008819c802b 0x452008c04101ca)) (q (w 0x54c34b409783d6 0x7ac51940d98e02 0xb3c1d6885881bf 0x45e1d587c2822b) (w 0x52e33483af07c9 0x24220a9c1b50619 0x23b2062c247018a 0xa043fd41698682)))) (q (q (q (w 0x83412c82548323 0x6d60258b14832b 0x23a092c1e50249 0x2f6c3b241bf82c6) (w 0x36606c8708838f 0x53432284c30ccd 0x5465fe86a702a2 0x1340dd81e1168d)) (q (w 0xa44084827d0262 0xf7c3438b3b02ce 0x2ba026c3d509ea 0x1343c6805f0b36) (w 0x68c2618644809b 0x1bdc3ac80d50e92 0x13602686a70496 0x4c61a08803014d))) (q (q (w 0x12b42c0890703bd 0x59e1fc83510bb6 0x11d40ddc4f71101 0x15fc40788030c1e) (w 0x17c064878d044e 0x199c12381510eb2 0x7d412586f7009a 0x77e0268a6f0006)) (q (w 0x77e0ef82af0f15 0x1ac14b89430c89 0x7d43ee8c570d0e 0x1e2c12380031676) (w 0x1d240ef870f055e 0x1bdc0a887590d4e 0x1402686670496 0xc5c0a080b882a3))))) (q (q (q (q (w 0x135405b80b505da 0xff41fc8a091102 0x200c30780e301ca 0x89c2bf880f0a86) (w 0x91c001802f03ea 0xa042f140b5876e 0x176c25685930a2a 0xb1a05bc3fd0f7a)) (q (w 0x2e627d8a3d12a2 0xdc1578141800a 0x2d6c4ab83a3097a 0xdc4ab41df8cc6) (w 0x255c0ef80a283cf 0x28c27a837c8147 0xf41cd80048147 0x77e4ab83a303ce))) (q (q (w 0x12c00b40a38146 0x255c05183ad005a 0x139c01840a38746 0x1dbc25e814083cf) (w 0x22c4157803709ce 0x77c4ab83a30146 0xf1445a89368147 0x6cc061414187aa)) (q (w 0x2a6c09e80050c7a 0x1d0400b81411302 0x2ab20efc24f0d3e 0x2fc00b820b8672) (w 0x92c38e876103be 0x175c3e7420d8ebe 0xcc1e185170437 0x1fdc23481b71116)))) (q (q (q (w 0x1d5c139811b0eb6 0xbc0ef80bf041a 0x1c7412784e70ec2 0x1d7c00b87530e82) (w 0x6943c8420d8496 0x29c0d58341044b 0x8ee017854f0b9e 0x234c00280f300f5)) (q (w 0x1ab438a823b0493 0xbc051876d0e9e 0x8ee273803109de 0x1ef418b81190275) (w 0xd942488217089a 0x1c2c165812b00ae 0x139c19d8bd7069a 0x173a095c24f09de))) (q (q (w 0x4ee464835103b6 0x1ebc40c824d115d 0x1634639802e83b7 0x936051824f03b6) (w 0x28c0ac823b0256 0x924167881c8257 0x1d3c35687150f06 0x4ec1ea89848477)) (q (w 0x2cac5d7815b0702 0x13bc051833b17ae 0x76c2c68c728277 0x28c277823b049e) (w 0xcc0b0415b805e 0x1a645e4800512ba 0x8ec09d815b0e3e 0x92c051812b04e6)))))) (q (q (q (q (q (w 0x139c01884ef005e 0x222c10d82e68257 0x1aa423481b70066 0x82c13986a500fa) (w 0x2b1c350869d0d5a 0xc409580bf018e 0x83401784e709de 0xb14113412b8146)) (q (w 0x21f409dc5291032 0x1bf4124805f0aa6 0x5c401686ad0e2a 0x23620adc4ef005e) (w 0x91c00a80c5026a 0x1ad438584d9021e 0xcec5eb8089069a 0x6434c410f89de))) (q (q (w 0x43c02f824d0e3e 0xbc273803102b6 0x28c095802d02e2 0x17c16b833a8033) (w 0x1b6c27384ef046a 0x151408f40198032 0x176c07e85930a5e 0xfe2087c0a71222)) (q (w 0x4c42c84085810a 0x47e23483610f62 0xc0a095c1f50029 0xb240244131800e) (w 0x176c2c989a6826b 0x5ba0adc0a70502 0xe0c002416f849e 0x7c40988345001a)))) (q (q (q (w 0x18c0bb81b0836f 0x1d3c0db8783022a 0x2cd40edc75f0d5a 0x76c001420b8032) (w 0x76e00c820b0402 0x8040f889490561 0x5a2105c01706fe 0x3043d8806d01ee)) (q (w 0x19fc27981df08d2 0x6b400b84f506d2 0x93c3a0869f0d76 0x13dc49b40c18892) (w 0x19fc08489e5042e 0x1d6c060803111b6 0x28c10587570236 0x6400b82010e82))) (q (q (w 0x76c125871d049e 0x6400b82010006 0x9ac08c80808183 0xddc29788d3027a) (w 0x134c10b844d0c32 0x15c1b1830b095a 0x29d4040c0c7049e 0x224207bc0a302b2)) (q (w 0x1ef401184ad07d6 0xa1c3d883410386 0x1afc087411988d2 0x46c1a4870d0ee2) (w 0x26120b4c0c7049e 0x4b4502839f07d6 0x4b6063824f075e 0x4f4518806302ed))))) (q (q (q (q (w 0x31c09681cd02d2 0x304127811901ee 0x5de051801903b6 0x1aa4607827b0d49) (w 0x28c127811902ee 0x640ed80c101ee 0x21641ad81b882ef 0x2f2438d8723018e)) (q (w 0x28c0bb81ad8d32 0x30407b824b043e 0xd4207bc01903b6 0x93c27f893709f2) (w 0x3dc0188b2d02ef 0x3040ed824b0146 0x2be41a0815a81ef 0x46c35484690f62))) (q (q (w 0x14434e8a750d4a 0x804127817702de 0x46e0078c4a80a3 0x6405180f700a2) (w 0x14606081db0496 0x141008a5902bd 0x176c04d800481ef 0x28c07b8b5f0356)) (q (w 0x31c0018201049e 0xe0425687d68137 0x26c2028b650396 0x2ccc063805706c6) (w 0x93c0018201166e 0x5640d6409b8146 0x76c06080510136 0x92c10f80190146)))) (q (q (q (w 0x341f182c680a3 0xc2c1a288f504ce 0x1a0204dc1f10262 0x24544c280f907d6) (w 0x3063508753073e 0x2efc167809b0ec9 0x281c02b83630182 0x1a84063816f0e12)) (q (w 0x1d4c00c80a30e86 0x14438f876d049e 0x92c36d40518496 0x9b4480405180a2) (w 0x154c16485c30fc6 0x3240f881a91806 0x30543074057848e 0x7c44e8409b8c32))) (q (q (w 0x173c1b1867481ef 0x14a0adc3f902ce 0x39411483f90026 0x3f42a285810b9e) (w 0x245c4ae85c9103e 0x38400240138fc6 0x1a2072c1cd00a7 0xe04472881f0682)) (q (w 0x146c4c14069859e 0x57e00183d503ea 0x1f8a0b7c3a50dd1 0xb5416481f51202) (w 0x91c06481f101ee 0x6b629780528193 0x1e8c07041b98bb6 0xd2409641c397de))))))) (q (q (q (q (q (q (w 0xfb408780810232 0xb400c80a311ee 0x1bf437986b302e2 0x14437686950dce) (w 0x19415681a68397 0x244429780f9027a 0x1be40d583490bb6 0x1bb434a86e7057a)) (q (w 0xd240f986f880cb 0x84c4ae86330682 0x2c6403240f9859e 0x1ba407c86f503e2) (w 0x1bb434a80190396 0x144016817107da 0x1960288b410146 0xd041a482250061))) (q (q (w 0x1d3c356810f09d6 0x3e63bc86c70e2a 0x1c143a3809b1111 0x47c040812d02d2) (w 0x20605181770062 0x29d455a8c0f11c9 0x5dc018811f0102 0x6405188f701f2)) (q (w 0x1940288171005a 0x160418d822a8103 0x5b42ed85cf02f6 0x1d3c15e87910356) (w 0x3e635684eb0062 0xd041a481f30f21 0xb3c109895d0c96 0x13ac01880f90f06)))) (q (q (q (w 0x1cac38a874f0d5a 0x3dc10a836c81f3 0x4a02bc24700ae 0x1adc39087011792) (w 0xe04386410f848e 0x4a096c705042a 0x4e12383af0d86 0x305c21681ab0e8d)) (q (w 0x135421581ef0026 0x43c096809b081e 0x4e27a824700ae 0xd0460781f30c59) (w 0x1a6435288e50426 0x4c34e8a75156a 0x17242a280108027 0x1f8c48b88590732))) (q (q (w 0x6a416485530ba6 0x46275824701ee 0x1bc2a285cf0109 0x25742e4881f00da) (w 0x2f9c3f1891710b2 0x10dc27586b50022 0x4c018808f0ff2 0x28c04080f9048e)) (q (w 0x14400c8171005a 0x57c018401180ca 0x6447b817702b6 0x1940088b3502e2) (w 0x4e0518051005a 0x7d427886b50029 0xc12080b502a2 0x4c12380ad166e))))) (q (q (q (q (w 0x28c0328011166a 0x460288171005a 0x5dc0188c51035d 0x1bf401680a30282) (w 0x255408840138d2a 0x17c0f882ef0872 0xd2404b802680cb 0x25743198063000a)) (q (w 0x1bd41678213022a 0x6400986e900ca 0x5c434a86ed0022 0x4e0518051005a) (w 0x21640318027034d 0x140f288570592 0x7240024027805a 0x734225813d0c66))) (q (q (w 0x1a401386f480cb 0x5bc43e80650df2 0x4c30084f500be 0x28c37e86950dda) (w 0x440288171005a 0x153c1e787908027 0x15c3a78249057a 0x1b1c095402789ea)) (q (w 0xc406483b111b6 0x52a02bc265004e 0xc410a811f01ca 0x23dc02b823b02ee) (w 0x5c401680190146 0x4c008826500a2 0x64051802680af 0x440288171005a)))) (q (q (q (w 0x5ec0e240278026 0x14a440c822b0fc6 0xec412481f50aa6 0x6405180270192) (w 0x440288171005a 0x14a418340278026 0x3840e7855302f6 0xeba032c1b303d2)) (q (w 0x21642e780698356 0x38403280630a9e 0xb408d8005072e 0x1d2c3d7888880db) (w 0x1407080650aa6 0x91c036871b0e8e 0x28c02b80270476 0x1440b8802d0032))) (q (q (w 0x9e009801104ca 0x173c30781bb07f1 0x2ad43f1881f042a 0x28c01386ad14ea) (w 0x994028802d0032 0x882013c0130022 0x209c11380150226 0x7d443e872b1546)) (q (w 0x1b1c2d2800300be 0x3fa02bc265005a 0x38c0308881070a 0x203c2a1890d0c1e) (w 0x236411380410afe 0x56c00181f5018a 0x640518057048e 0x9940288171005a)))))) (q (q (q (q (q (w 0x10601380130022 0x17c113838f0d31 0xc5a183d503ea 0x104356824702b6) (w 0x28c0088013004e 0x1440b8802d0032 0xdd41b182f48023 0x1c7a009c0f70616)) (q (w 0xb3c3b480c103de 0x10ac00987650f4e 0x26c44084d5095a 0x1a843a18709140e) (w 0x1d92009c76d048e 0x135418383e50826 0x1ebc29488190352 0x14c0094027848e))) (q (q (w 0x1db401385530d42 0x4c0a78bbe8027 0x52429b8063000a 0x1a843a180270aa6) (w 0x5c400886f10eda 0x14401680190146 0x2fe411681be8023 0x53409f86710db6)) (q (w 0x281a009c01102ae 0x2845fc822d02c6 0x44009813f0db6 0x2aac01589d88023) (w 0x2e1c5568c47000a 0x23941a081a48027 0x199403e82cf0cd2 0x44330866d0146)))) (q (q (q (w 0x6419c80128033 0x7dc331865f170e 0x27c1ce40138022 0x663d785291032) (w 0x2e1c02980278aa6 0x195c009837c8057 0x19b433080a30056 0x4e00881f70ca2)) (q (w 0xd041a481a50cd1 0x10616788e50057 0x28c02081b70cc9 0x44331865f0cc2) (w 0x26a422a831080a3 0x3413b82e90152 0xb8c0598237061e 0xe0202bc37f0402))) (q (q (w 0x13fc33283f9106a 0x80402b823d0762 0x28c02880310866 0x198c32f86610cda) (w 0x146009801103ee 0xaf42e981ab0cd1 0x18602086650352 0x10cc27f88d100a5)) (q (w 0x195c43e80610062 0x19b4051801300a2 0x198c32f86510cc2 0x4e008865b03ee) (w 0x9cc5ce87c716d1 0x8dc556818903fe 0x1460b880bf0472 0x440098b870672))))) (q (q (q (q (w 0x196098896680c3 0x194332802b0201 0x15c11b86590406 0x194c051823d0472) (w 0x7dc331865f0cc2 0x5c405f80110cb6 0x32015c0610026 0x7c409883450342)) (q (w 0x28c1bd811880af 0x196c0fb86630cda 0x4c0b880bf0022 0x1ef2032c02b00c2) (w 0x6ac1a485cf033e 0x15c33280650cd2 0x194c05180610056 0x198c32f86610cda))) (q (q (w 0x2fc008865b03ee 0xdf2015c01302e2 0xdec21940578022 0x2fc0b8802b00ae) (w 0x319a009c0110026 0x142c0831b15f6 0x19a40d585db0b9e 0x19945c381f1057a)) (q (w 0x28c32881710082 0x198c12586570cc2 0x44009805f0cb2 0x282015c0110cbe) (w 0x4c015813f045a 0xd2c0b186288057 0x173c1cc83fd0c9e 0x19b421980530a9e)))) (q (q (q (w 0x1944337824b0cae 0x2fe40b184328083 0x28c33180410142 0x4401580130cc2) (w 0xbc009c0110cbe 0x18a44eb83868057 0x3cc0358281000a 0x5c441388d9112e)) (q (w 0x7d4100865710fa 0x19843288b8b0006 0x196c0fb802b0026 0xae008865f0022) (w 0xac0ba805f1715 0x62c008c0110026 0x17f40254013805a 0xb400882af11ea))) (q (q (w 0x12015c273002e 0x1d6c15780418566 0x4400987570056 0x9640284013805a) (w 0x4e0098b728057 0xe7a025c0370021 0x153c40c85cf00d2 0x6bc2fe80518aa6)) (q (w 0x65413988f5036a 0xabc06380110146 0x1043a340578022 0x29f42fe81950e96) (w 0x4402b82af0796 0x2162020c04b0026 0x6543b282cf189a 0x12c0208743055e)))))))) (q (q (q (q (q (q (q (w 0x79c00980110146 0x15e21080108083 0x15c50884691269 0xb241a083350666) (w 0x173c1cf80a70356 0x15542a78819100e 0x31c05181af0aa6 0x243a02bc011055e)) (q (w 0x90c6268c370932 0x28c02b871b0dda 0x18600882af018e 0x6bc121813b0aa5) (w 0xabc03082b50de2 0x104025801109ea 0x79c0518013018e 0x36c03f89a88027))) (q (q (w 0x4412c8155046e 0x4c01680170402 0x4c16f80108083 0xdcc2c48c728097) (w 0x15c38d86ed0486 0x12c0518037007a 0x4c0088041018e 0x1be41b586f480af)) (q (w 0x173c1cf81ab059e 0x6bc2a9854f1032 0x31c00880a30dda 0x19621e836680c3) (w 0x9bc1df82f91821 0x4422184df09c6 0x31c02881ae80d3 0x54084807880a3)))) (q (q (q (w 0x1a402886b90cfa 0x994051824311b6 0xce4018801100ca 0xf408d805700c2) (w 0x104008804b006e 0xb3c0fd40158026 0x1d0c3788765000a 0x4c01e8065002a)) (q (w 0x44020804b006e 0x5ec11440138146 0xb2421040158036 0xc41758c0f096a) (w 0x1a840c5869509ce 0x4c34c869f0022 0x239401581708037 0x139c01882eb181e))) (q (q (w 0x1a7c55a82af006e 0x4c00880a30d42 0x29d4157401b8036 0xae00d80130022) (w 0x1060088359024d 0x2fc22882fb11c9 0x31041a289a905c2 0xdfc0aa800d04b2)) (q (w 0x10401e803710be 0x2ad435080110146 0xac00d80130d3e 0x303c562862c8037) (w 0x5c425a82130682 0x1a8434c86a5156a 0x6c016869d0d2a 0xac00980110146))))) (q (q (q (q (w 0x17c01b40138db6 0xae0f3801b8022 0x19401e40418026 0x10600880410097) (w 0x15e273805f0061 0xff45ac8b5d0209 0x18402881b91192 0x92c01680a30752)) (q (w 0x4401b803d0026 0x4c020801b0056 0x303c0f687ea8057 0x84c472862d0682) (w 0xac34e86a5156a 0x5c401680110146 0xae00980410496 0xb3c01b81fb0009))) (q (q (w 0x1bc435087650e86 0x4405180410056 0xae009824b005a 0x4c00880ef0141) (w 0x10c41be40138056 0xae0088013055e 0x65429780530cad 0xabc01b837d0bb6)) (q (w 0x197c01586690356 0x34433180110146 0xae00986510cc2 0xabc17f85fd0f35) (w 0x106009837d0022 0xe541808a3b0009 0xabc01b80410cd2 0x1994139865f059e)))) (q (q (q (w 0x198400880a30056 0xae00980d10cc6 0xac020c04b0021 0x96405e80368057) (w 0xabc008404b8022 0xdc0d685c880a3 0x195c0b88061873e 0x199416780510096)) (q (w 0x34432f86510056 0x4c33080110146 0xac00d837c8057 0x18200dc0410026) (w 0x6c3328051059e 0x197c32880f502e2 0x198c015824b0cae 0x4c33080110146))) (q (q (w 0x41408b9e8023 0x2ed407987e914f6 0x98c0738a3d17ea 0x1c743a987410cfe) (w 0xb43af87550d3e 0x7f456c81b309da 0x141a9802f09ce 0x75c0c840018022)) (q (w 0x1fa403180bf14f6 0x21745fa880d01e6 0x6cc0ac80e7147a 0x4e0178011000a) (w 0x42c08681930019 0x6e010807b0ab2 0x153c2c4855717dd 0x4c419802b81c2)))))) (q (q (q (q (q (w 0x1c7c1a9802f000a 0x400d83ab0d42 0x6002802f06a6 0xb400b80130d3d) (w 0x44009831c8037 0xd840d587108027 0x2cac00c858d0ba6 0x13bc0178089176e)) (q (w 0x12e1a081248083 0x2fbc0d583fd045e 0x69a028c5890b9e 0x6cc09e80530186) (w 0xff4025816080a7 0x14c2a785cf00a2 0x139c018802f0082 0x2f5c01380e08083))) (q (q (w 0x1043a7871b0dda 0x5f437c4027805e 0x6cc028884b04c6 0x354044816f0dda) (w 0x9e273802f004e 0x2fbc06a80190b19 0x1c7c2ab86f10e12 0x1400980270eda)) (q (w 0x6c277802f0002 0x2fc09a88e48027 0x98c55d880d181e 0xbc27787df0022) (w 0x10ac06f86a88033 0x200c58e81ab03b2 0x2fbc2c685910f5e 0x19c400c82190d2a)))) (q (q (q (w 0x1a8434e834d15b2 0x6c00986ad0d32 0x401784e70062 0x24ac36c4001800a) (w 0xdc273803109f6 0x440028001055e 0xc456c80d88003 0x302c01784e709de)) (q (w 0x600280010027 0x66016861300a5 0xe7433e83630849 0xc440c85cf1412) (w 0xc8c18485530a9e 0xb0a00dc0e109f6 0x2aea013c9110776 0x2b8a020c0110b06))) (q (q (w 0xb2025c01104ae 0x60c02540418082 0x30c403b85588097 0x12c0d9818f1576) (w 0x18d2025c8f90022 0x14638686e70106 0xf4444d81730119 0x1c12030c1b31476)) (q (w 0x12c139806100a2 0x1413988f90082 0x182028c00109de 0x14384804b8096) (w 0x4028827309de 0x474180806680a3 0x1c1c16783150fee 0x10438687150e0a))))) (q (q (q (q (w 0x106002827311f2 0xe2405581991799 0x1d40c788fd1242 0xcc44788431566) (w 0x7ac47c80110366 0x13bc020870880c3 0x413981eb00c2 0xa82020c051000a)) (q (w 0x63c55d83d1129a 0xae447c80111476 0x1c42032c273000a 0x1c54382870700fa) (w 0x317c61b40678e1a 0x18c0fa800b13fa 0x226c47e808d0756 0x28ec18083d100f6))) (q (q (w 0x9cc00280670366 0x1440208065005a 0xac378400b8002 0xb4005871f0e12) (w 0x144000800500ca 0x822005c4ef0082 0x16ac00880331256 0x69c5be402b84e6)) (q (w 0x316400840338c66 0x2c01580368083 0xa3a015c001000a 0xdc005405180b6) (w 0x24ac4c880b880cb 0x1940d9893113e6 0x44002800b0056 0xd34005c00104e6)))) (q (q (q (w 0xac030804a8057 0x12e0008273000a 0x10ac1ca8a3d0319 0x1a8434f86a9156a) (w 0xc0422f87d50d3a 0x12c0158a3b1532 0x413980050016 0x4c0024001805e)) (q (w 0x2bc00840018002 0x457e80010017 0x402b8011000a 0x155c0a286808003) (w 0x65c00840138de2 0x562c080148057 0xff416e801f07e5 0x200c1cf89ff0452))) (q (q (w 0xe2c1ed80fd101e 0x5fc1aa85890b22 0x7e12282890576 0xbe0f282f10801) (w 0x12e14381eb056d 0x78c4eb81bd1501 0x15e0028001030e 0x81a023c011008e)) (q (w 0xfac288406182e6 0xb042388b3b00cb 0x6f411f804905b2 0xac557825105e6) (w 0x61c0008257123a 0x319a033c011000a 0x140c3800103e2 0xb04130899280d3))))))) (q (q (q (q (q (q (w 0x41c02c82d907a6 0x18443c81d5000e 0x15c033800107d6 0x1240178c67008e) (w 0x140c380691502 0x32003c0691676 0xbe00281e315da 0x1d3c023c35b0c95)) (q (w 0x12601383ab0f06 0x1aa416983ab16fd 0x41402486ad0d4a 0x18dc1ad87228093) (w 0x12434c80578e36 0x9ac49f4049864e 0x18fc3b482cf0daa 0x1c2435087650e86))) (q (q (w 0x4141f580490e3e 0x1f1c01783270046 0x247401580bf01ae 0x5c00880051576) (w 0x1f6c0244059800e 0x1f1c0178153140e 0xac05f80d7001a 0x1402c8abb123a)) (q (w 0xbe00380170022 0x94090812301d5 0xe34155807707a6 0x28cc1f7815313a6) (w 0xfc23481a51366 0x4400283f503ca 0x96000802307d6 0xfe06a80450dd9)))) (q (q (q (w 0xa9c15281dd0131 0x4f435881b0808b 0x16242c8854f1006 0x164022805680b3) (w 0x16c05d81330502 0x1241e887c7009e 0x5c0008011007e 0x8c193802f000e)) (q (w 0xeac05b4045820a 0x1a6435686950432 0x18c18c800e809f 0x145c0ea81cf0502) (w 0xf3417e844f08aa 0x1140248009030a 0x5c002804f007e 0xfac193802f000e))) (q (q (w 0x9408280010046 0x1da401f844a8013 0x1a843a185570c7e 0x401280090e3e) (w 0x12a004c02f002e 0x8e002800108d2 0x9652a84750e9d 0xca450183810d09)) (q (w 0x5c000803f0272 0x173c40f85db0a5e 0x1a942168b1c808b 0x1ebc02286ad0d2a) (w 0xf4a022c0170ba6 0x9a422984510162 0x6043a740498002 0x6ac1a7847906ee))))) (q (q (q (q (w 0x21c1d1802700aa 0x441e980a50152 0x941ea800104d2 0x4f42a988190f5e) (w 0x317c272402780c6 0xc0422781c10446 0x15544358071004e 0x9a400b803f027a)) (q (w 0x4605805d008a 0x13a013c06308be 0x28a40e88027181e 0x11b416382db0092) (w 0xf5401d851704ce 0x13d400b8045004a 0x2bb4006802300a2 0x1400489d703c6))) (q (q (w 0xa64000805d1816 0x1a82012c007005e 0x17401287090026 0x4e01780170002) (w 0x1d1c3a7842d066d 0x6643e980f0804b 0x70403181d30126 0xa1c03284ad004a)) (q (w 0xd400281e30002 0x9e180801102ca 0x4285844f0195 0x13c01f8026806b) (w 0x14400b80250692 0x12b41408023000e 0x9a41e9803500ca 0x40c05d8165025e)))) (q (q (q (w 0x40f18aed001a 0x44002800913ae 0x96009802f07d6 0x71c19587c50af9) (w 0x5c012821117b2 0xc04011800700a2 0xf4c01a8065095a 0x2ec0b2812f04d2)) (q (w 0x78c576800d0206 0x1400489d70002 0x4c01783eb0022 0xa8c3f3833e804b) (w 0xb3c40885931096 0x1e9c30c860f007e 0x1d0c3b686f10aae 0x83c38f86a10eca))) (q (q (w 0xd403284ad004a 0x4bc1e982810602 0xfac0b281030176 0x14400682690026) (w 0x8c0f189d715da 0x5c00880050012 0x26000802f000e 0x1c143a783ab003d)) (q (w 0xcc2009c7450d72 0x91400a85c90702 0xc400b80051752 0x2cb401880170026) (w 0x5c000803f07da 0x24018802f000e 0x362009c009011e 0x24018801309d6)))))) (q (q (q (q (q (w 0x102004c009140e 0x4e00281eb08ce 0x3ea004c0370011 0xb3c47283490056) (w 0x2cd45998b650756 0x1462a8017000a 0x2efc00380090022 0x7e00482750012)) (q (w 0x8e00a85c90701 0x2d945a0824501aa 0x140568b351666 0x7c0038009002e) (w 0x245df8009166e 0x1e01b800904ea 0x287400680d706f5 0x14000820102f2))) (q (q (w 0x9c40ea40098022 0x97c1ea817b0a2a 0x319a00bc1f50346 0x97c00b817b047e) (w 0x842d2814f0c96 0x1400088330756 0xc0fa8009005a 0x45c54d401f80d2)) (q (w 0x1bf431980258696 0x8fc51588e4804f 0x192c00b834b04be 0x7d400080210b4a) (w 0xcbc0b340178006 0xb431b8b03112e 0xc129823f03ea 0xb244e8402b8002)))) (q (q (q (w 0xc42e4802b073e 0x18dc58184e9002a 0x9c00b80250c8a 0x1a4004802d000a) (w 0x53a00bc007003e 0x840a7401f948e 0x1d403981f88043 0x5c013c001029e)) (q (w 0x1c0348003000a 0xfe41ea8982802f 0x5411385db101e 0x1bb462f81430756) (w 0x1400b871b0e9e 0xc0fa8009005a 0x2b7200bc00700d2 0x67409b81290516))) (q (q (w 0x176c1828593028e 0xd2c20586b1135a 0x1bdc00f8633034e 0x1bcc35988330dfa) (w 0x35406986e90dda 0xc1028017019a 0xb413280050002 0x5e00380690012)) (q (w 0x87414683bd0039 0x176c0bf86710b02 0x1ac43de83d507d6 0x9c316834b009e) (w 0xeac5a1800303ea 0x1ab434a82190d3a 0x5c35186910d32 0x240168411000a))))) (q (q (q (q (w 0xc8200bc00700d2 0x6a40018553004e 0x1db43788557159e 0x1a400b86a10e86) (w 0x1c00480050002 0x140008312802f 0x1c0008017007a 0xe0440d8052802f)) (q (w 0x76004802d000a 0x212c1a585cf0d61 0x3a2015c0330c66 0x40d9801f0216) (w 0x1bd4015801f800a 0xbe004802d0dfa 0x78c4eb88650561 0x1bd4015802f080a))) (q (q (w 0xb400280010dfa 0xae00b80070012 0x190a017c0470f05 0xb40178025003a) (w 0xa0404a401d8012 0x8413c8063001e 0x6cc00e8027029e 0x35400b80050002)) (q (w 0x1c004802d0056 0x18dc5818022801f 0x35401780250c86 0x3c0018027005a) (w 0x2400b80050056 0x244269400f800e 0x10142e48619073a 0xeac06a81c3002a)))) (q (q (q (w 0x1c6c3a786ed18be 0xb40028001001e 0x3e0038009002e 0xd0460787ef0061) (w 0x1ac423a842b09ee 0x1ebc40184d509a6 0x145f7858d0b22 0x56004802d0756)) (q (w 0x1ef402784ad0465 0xc013862d0696 0xeac00a84051686 0x1a6435682190d3a) (w 0xb40028001001e 0x3e0038009002e 0x9c46c806b0c7d 0x2b3c00c800303ea))) (q (q (w 0x1a843a186f10aae 0x24002800f0e3e 0x212c30a4003800e 0xf2007c0330c66) (w 0x1bd41e0800f003e 0x2400b802d0002 0x190a007c003000e 0xb3c3bf834b0026)) (q (w 0xf041cf81ab07fa 0x154c2a788190b9e 0x5c002800101c2 0xb400780d50006) (w 0x401e80070012 0x41e0400f8006 0x24ac1cd40138006 0x4400280130036))))))))) (q (q (q (q (w 0x3c37680d50006 0xf40038009005a 0x303a007c0030002 0x168a009c3410462) (w 0x33c425809d02d6 0x4c1fe88e50b9e 0x1a4400080050892 0xb455a86a50d2a)) (q (w 0xf0401e869d0012 0x1c00b8001001e 0xe8c1cd400f8006 0x1bc416781fb055e) (w 0x3c35087650e86 0xb400280170006 0x572001c0070012 0x21944eb800d0072))) (q (q (w 0x302c084832703c6 0xc00280070002 0x42003c00b0007 0x132004c0030986) (w 0x166c008400b89d2 0x3b2003c0070006 0x26fc1c987db0086 0x37447c815304a6)) (q (w 0x6140cd88fd00ee 0x7840b988431566 0x6cc1cb8a290116 0xc02f824b0002) (w 0x1c0048011000a 0x400580288003 0x17c0188011000a 0x3000e)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h61 h84 h90 h95 h97 h109 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1274,Z2513,Z3833⟩,⟨Z377,Z1500,(R (R Z2884 u55 55) u64 64),(R Z3952 u112 112)⟩,⟨Z650,Z1852,Z3194,Z4050⟩,⟨(R (R Z940 u20 20) u23 23),(R u34 Z2134 34),Z3579,Z4155⟩⟩,⟨⟨(R u65 Z115 65),Z1344,(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨(R u1 Z424 1),Z1617,Z2948,(R (R Z3972 u79 79) u112 112)⟩,⟨Z700,(R u98 Z1932 98),Z3324,Z4071⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2196 u47 47) u59 59),Z3641,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u1 Z205 1),Z1398,Z2690,Z3910⟩,⟨Z513,(R u98 Z1735 98),(R (R Z3015 u90 90) u114 114),Z4007⟩,⟨Z778,Z2011,Z3434,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u18 Z1087 18),(R u111 (R u109 Z2303 109) 111),Z3716,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1439,Z2767,(R Z3929 u107 107)⟩,⟨Z587,(R u34 Z1803 34),(R (R Z3120 u123 123) u128 128),(R Z4031 u23 23)⟩,⟨Z796,(R (R Z2062 u103 103) u112 112),Z3493,(R Z4123 u107 107)⟩,⟨(R u84 Z1213 84),(R Z2354 u45 45),Z3773,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1283 u81 81) u90 90),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3848⟩,⟨Z388,Z1504,(R (R Z2909 u119 119) u128 128),Z3957⟩,⟨(R u109 Z654 109),(R u109 Z1886 109),Z3220,(R Z4056 u112 112)⟩,⟨(R u84 Z951 84),(R u98 Z2151 98),Z3614,Z4159⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R u65 Z443 65),(R (R Z1631 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),(R Z3977 u79 79)⟩,⟨Z713,(R u98 Z1942 98),Z3333,Z4076⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2228,Z3665,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z218,Z1406,Z2700,Z3915⟩,⟨Z522,Z1746,Z3085,Z4015⟩,⟨Z782,Z2019,Z3446,(R Z4109 u103 103)⟩,⟨Z1161,(R u109 Z2309 109),Z3724,Z1161⟩⟩,⟨⟨Z307,(R u61 Z1456 61),Z2781,Z3936⟩,⟨Z613,(R u34 Z1813 34),(R u63 (R u61 Z3126 61) 63),Z4035⟩,⟨Z817,Z2080,Z3500,(R Z4137 u112 112)⟩,⟨Z1217,(R u109 Z2364 109),Z3789,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1293 18),Z2594,Z3860⟩,⟨Z403,Z1529,(R u61 Z2918 61),(R Z3961 u79 79)⟩,⟨Z671,Z1905,(R (R Z3224 u125 125) u128 128),Z4061⟩,⟨Z961,(R u98 Z2160 98),Z3618,Z4163⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1375,(R Z2670 u20 20),(R Z3900 u23 23)⟩,⟨(R u65 Z450 65),(R (R Z1657 u95 95) u128 128),Z2977,(R Z3981 u23 23)⟩,⟨Z721,Z1955,Z3341,(R Z4081 u107 107)⟩,⟨Z1063,Z2233,Z3680,Z1063⟩⟩,⟨⟨(R u65 Z231 65),(R u84 Z1425 84),Z2733,(R Z3919 u79 79)⟩,⟨Z529,Z1764,(R (R Z3093 u59 59) u64 64),(R Z4020 u23 23)⟩,⟨Z786,Z2026,Z3462,(R Z4113 u103 103)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 (R u109 Z2317 109) 111),Z3759,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z321 u23 23),Z1478,(R (R Z2802 u86 86) u114 114),(R Z3940 u79 79)⟩,⟨Z617,(R u98 Z1827 98),(R u63 (R u61 Z3139 61) 63),(R Z4041 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2114 u97 97) u107 107),Z3550,Z4141⟩,⟨(R u84 Z1227 84),(R Z2381 u112 112),Z3813,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R u1 Z414 1),(R (R Z1547 u86 86) u90 90),(R u61 Z2931 61),(R Z3966 u79 79)⟩,⟨Z681,(R u34 Z1917 34),Z3317,Z4065⟩,⟨(R u84 (R u82 Z998 82) 84),Z2174,Z3633,Z4167⟩⟩,⟨⟨Z194,(R (R Z1392 u95 95) u123 123),(R u84 Z2680 84),Z3904⟩,⟨(R Z483 u2 2),(R u34 (R u1 Z1669 1) 34),Z2994,(R Z3993 u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3395,Z4095⟩,⟨(R (R Z1070 u81 81) u86 86),Z2265,Z3688,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1429 84),(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨Z546,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3113,(R Z4026 u23 23)⟩,⟨Z791,Z2053,Z3467,(R Z4119 u107 107)⟩,⟨Z1196,Z2342,Z3763,Z1196⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1495 u95 95) u125 125),Z2878,Z3945⟩,⟨Z621,(R u98 Z1837 98),(R u61 Z3184 61),Z4046⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u34 Z2125 34),Z3572,Z4149⟩,⟨Z1247,(R (R Z2458 u47 47) u64 64),Z3829,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1277,Z2525,Z3842⟩,⟨Z378,Z1501,Z2898,Z3953⟩,⟨(R u109 Z651 109),Z1856,Z3196,Z4051⟩,⟨(R u84 Z948 84),(R u34 Z2135 34),Z3589,Z4156⟩⟩,⟨⟨(R u65 Z118 65),Z1355,(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R u1 Z426 1),(R (R Z1628 u31 31) u64 64),Z2958,(R Z3973 u79 79)⟩,⟨Z703,(R u98 Z1936 98),Z3325,Z4073⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2223,Z3642,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u1 Z206 1),Z1400,(R u84 Z2691 84),Z3912⟩,⟨Z517,(R u98 Z1736 98),(R (R Z3016 u90 90) u114 114),Z4009⟩,⟨Z779,Z2013,Z3437,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u18 Z1088 18),(R u111 (R u109 Z2304 109) 111),Z3719,(R u18 Z1088 18)⟩⟩,⟨⟨Z300,(R u84 Z1440 84),Z2768,(R Z3931 u112 112)⟩,⟨Z588,(R u34 Z1810 34),(R (R Z3122 u123 123) u128 128),(R Z4032 u23 23)⟩,⟨Z797,Z2064,Z3495,(R Z4133 u112 112)⟩,⟨(R u84 Z1214 84),(R u109 Z2361 109),Z3774,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z400,Z1512,(R (R Z2910 u119 119) u128 128),Z3958⟩,⟨(R u109 Z663 109),(R u109 Z1887 109),Z3221,Z4057⟩,⟨(R u84 Z952 84),(R u98 Z2154 98),Z3615,Z4160⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1367 u31 31) u59 59),Z2647,Z3896⟩,⟨(R u65 Z446 65),(R (R Z1654 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z716,(R u98 Z1943 98),Z3335,Z4077⟩,⟨(R u84 Z1021 84),Z2229,Z3668,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1407,(R u61 Z2708 61),Z3916⟩,⟨Z524,Z1751,Z3086,(R Z4017 u23 23)⟩,⟨Z783,Z2020,Z3449,(R Z4110 u103 103)⟩,⟨Z1167,(R u109 Z2311 109),Z3745,Z1167⟩⟩,⟨⟨Z309,(R u61 Z1457 61),Z2782,Z3937⟩,⟨Z614,(R u34 Z1814 34),(R u63 (R u61 Z3128 61) 63),Z4036⟩,⟨Z820,(R Z2089 u45 45),Z3505,(R Z4138 u112 112)⟩,⟨Z1218,(R u109 Z2365 109),Z3791,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1296 18),Z2604,Z3861⟩,⟨Z404,Z1530,(R u61 Z2919 61),(R (R Z3963 u23 23) u79 79)⟩,⟨Z677,(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),Z4062⟩,⟨Z962,(R u98 Z2161 98),Z3619,Z4164⟩⟩,⟨⟨(R u84 Z175 84),Z1381,(R Z2671 u20 20),Z3901⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),Z2978,Z3983⟩,⟨Z722,Z1959,Z3352,(R Z4085 u112 112)⟩,⟨Z1064,Z2235,Z3683,Z1064⟩⟩,⟨⟨(R u65 Z232 65),Z1426,Z2736,Z3920⟩,⟨Z530,Z1765,(R (R Z3094 u59 59) u64 64),(R (R Z4022 u23 23) u103 103)⟩,⟨Z787,Z2028,Z3463,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R u109 Z2327 109) u125 125),Z3760,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1479,(R (R Z2804 u86 86) u114 114),Z3941⟩,⟨Z618,(R u98 Z1828 98),(R u61 (R Z3149 u45 45) 61),Z4042⟩,⟨(R u18 (R u1 Z838 1) 18),Z2117,Z3559,Z4143⟩,⟨Z1228,Z2446,Z3823,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1305 18),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u1 Z417 1),(R (R Z1551 u86 86) u90 90),(R Z2936 u59 59),(R Z3967 u79 79)⟩,⟨Z692,(R u34 Z1922 34),Z3318,(R Z4067 u103 103)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2191 u47 47) u59 59),Z3635,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1393 u95 95) u123 123),Z2681,(R Z3906 u103 103)⟩,⟨Z486,(R u34 Z1720 34),Z2997,(R Z3995 u107 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1982 u47 47) u55 55),Z3399,Z4097⟩,⟨(R (R Z1072 u81 81) u86 86),Z2269,Z3697,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z257,Z1430,(R (R Z2750 u119 119) u125 125),Z3925⟩,⟨(R (R Z560 u79 79) u107 107),Z1799,Z3117,(R Z4028 u23 23)⟩,⟨Z792,Z2056,Z3488,(R Z4120 u107 107)⟩,⟨Z1197,Z2343,Z3764,Z1197⟩⟩,⟨⟨Z353,(R (R Z1496 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z3946⟩,⟨Z630,(R u98 Z1838 98),(R u61 Z3185 61),Z4047⟩,⟨Z917,(R u34 Z2128 34),Z3575,Z4151⟩,⟨Z1248,(R (R Z2459 u47 47) u64 64),Z3830,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1280,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3843⟩,⟨Z383,Z1502,(R (R Z2906 u119 119) u128 128),Z3955⟩,⟨Z652,Z1868,Z3197,(R Z4053 u103 103)⟩,⟨(R u84 Z949 84),(R u34 Z2137 34),Z3591,Z4157⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1363 u31 31) u59 59),(R Z2643 u119 119),Z3875⟩,⟨(R u65 Z437 65),(R (R Z1629 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨Z705,(R u98 Z1937 98),Z3327,Z4074⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2224,Z3644,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u1 Z207 1),Z1401,(R u84 Z2692 84),Z3913⟩,⟨Z518,(R u98 Z1739 98),(R (R Z3017 u90 90) u114 114),Z4011⟩,⟨Z780,Z2014,Z3439,(R Z4106 u103 103)⟩,⟨(R u18 Z1089 18),(R u111 (R u109 Z2306 109) 111),Z3721,(R u18 Z1089 18)⟩⟩,⟨⟨Z302,Z1447,Z2769,Z3934⟩,⟨Z590,(R u34 Z1811 34),(R Z3123 u128 128),(R Z4033 u23 23)⟩,⟨Z814,Z2067,Z3496,(R Z4135 u112 112)⟩,⟨(R u84 Z1215 84),(R u109 Z2362 109),Z3784,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z401,Z1514,Z2912,Z3959⟩,⟨(R u109 Z664 109),(R u109 Z1898 109),Z3222,Z4059⟩,⟨(R u84 Z953 84),(R u98 Z2157 98),Z3616,Z4161⟩⟩,⟨⟨(R u65 Z129 65),Z1369,Z2652,(R Z3897 u79 79)⟩,⟨(R u65 Z447 65),(R (R Z1655 u95 95) u128 128),Z2965,(R Z3979 u79 79)⟩,⟨Z719,(R u98 Z1948 98),Z3337,Z4078⟩,⟨Z1023,Z2230,Z3670,Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1410,(R u61 Z2717 61),Z3917⟩,⟨Z525,Z1752,Z3091,(R Z4018 u23 23)⟩,⟨Z784,Z2021,Z3452,(R Z4111 u103 103)⟩,⟨(R Z1176 u95 95),(R u111 (R u109 Z2313 109) 111),Z3756,(R Z1176 u95 95)⟩⟩,⟨⟨Z315,(R u61 Z1466 61),Z2787,Z3938⟩,⟨Z615,(R u34 Z1815 34),(R u63 (R u61 Z3135 61) 63),(R Z4038 u103 103)⟩,⟨(R (R Z827 u79 79) u112 112),(R u109 Z2096 109),Z3506,(R Z4139 u112 112)⟩,⟨(R u84 Z1225 84),Z2374,Z3794,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1297 18),(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨Z406,Z1536,Z2922,(R Z3964 u79 79)⟩,⟨Z678,(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128),Z4063⟩,⟨Z963,(R u98 Z2163 98),Z3620,Z4165⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1389 u95 95) u123 123),Z2678,Z3902⟩,⟨Z471,(R u34 (R u1 Z1666 1) 34),Z2990,Z3985⟩,⟨Z735,Z1965,Z3363,Z4091⟩,⟨Z1065,Z2240,Z3684,Z1065⟩⟩,⟨⟨(R u65 Z233 65),Z1427,Z2745,(R Z3922 u23 23)⟩,⟨Z531,Z1770,(R (R Z3096 u59 59) u64 64),(R (R Z4023 u23 23) u107 107)⟩,⟨Z789,Z2029,Z3464,(R Z4116 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2329,Z3761,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1481,(R (R Z2805 u86 86) u114 114),(R Z3943 u23 23)⟩,⟨Z619,(R u98 Z1829 98),Z3177,Z4044⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3560,Z4145⟩,⟨Z1235,Z2448,Z3826,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),Z2624,Z3868⟩,⟨(R u1 Z421 1),(R (R Z1552 u86 86) u90 90),Z2946,(R (R Z3969 u79 79) u103 103)⟩,⟨Z694,(R u34 Z1923 34),Z3321,(R Z4068 u107 107)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2193 u47 47) u59 59),Z3637,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u1 Z199 1),Z1394,(R u84 Z2682 84),(R Z3907 u107 107)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1723 34),Z3003,(R Z3999 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1983 u47 47) u55 55),Z3412,Z4099⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3703,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z267,(R u84 Z1437 84),(R (R Z2752 u119 119) u125 125),Z3926⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1800 34),(R (R Z3118 u123 123) u128 128),(R Z4029 u23 23)⟩,⟨Z793,(R (R Z2059 u103 103) u112 112),Z3489,(R Z4121 u107 107)⟩,⟨Z1202,Z2344,Z3765,Z1202⟩⟩,⟨⟨Z361,(R (R Z1497 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),(R Z3949 u103 103)⟩,⟨Z632,(R u98 Z1839 98),(R u61 Z3186 61),Z4048⟩,⟨Z937,(R u34 Z2131 34),Z3577,Z4153⟩,⟨Z1260,(R (R Z2460 u47 47) u64 64),Z3831,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1282 u81 81) u90 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3847⟩,⟨Z384,Z1503,(R (R Z2907 u119 119) u128 128),Z3956⟩,⟨(R u109 Z653 109),(R Z1877 u45 45),(R Z3203 u64 64),(R Z4054 u107 107)⟩,⟨(R u84 Z950 84),(R u98 Z2145 98),Z3613,Z4158⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨(R u65 Z440 65),(R (R Z1630 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨Z710,(R u98 Z1938 98),Z3328,Z4075⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2226,Z3661,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),Z1404,(R u84 Z2693 84),Z3914⟩,⟨Z519,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,Z4013⟩,⟨Z781,Z2016,Z3445,(R Z4108 u103 103)⟩,⟨Z1158,(R u109 Z2307 109),Z3722,Z1158⟩⟩,⟨⟨Z305,(R u61 Z1454 61),Z2778,Z3935⟩,⟨Z612,(R u34 Z1812 34),(R u63 (R u61 Z3125 61) 63),Z4034⟩,⟨Z815,Z2068,Z3498,(R Z4136 u112 112)⟩,⟨Z1216,(R u109 Z2363 109),Z3787,Z1216⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z402,Z1516,(R u61 Z2917 61),Z3960⟩,⟨(R Z665 u79 79),(R (R Z1901 u97 97) u103 103),Z3223,Z4060⟩,⟨Z960,(R u98 Z2158 98),Z3617,Z4162⟩⟩,⟨⟨(R u65 Z130 65),Z1370,Z2653,Z3898⟩,⟨(R u65 Z449 65),(R (R Z1656 u95 95) u128 128),Z2966,(R Z3980 u79 79)⟩,⟨Z720,(R u98 Z1950 98),Z3339,(R Z4079 u103 103)⟩,⟨(R Z1046 u23 23),Z2231,Z3672,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1413,Z2732,Z3918⟩,⟨Z528,Z1763,(R (R Z3092 u59 59) u64 64),(R Z4019 u23 23)⟩,⟨Z785,Z2025,Z3460,(R Z4112 u103 103)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 (R u109 Z2315 109) 111),Z3758,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z318,(R Z1468 u31 31),Z2793,Z3939⟩,⟨Z616,(R u98 Z1826 98),(R u63 (R u61 Z3137 61) 63),(R Z4039 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2109 109),Z3524,(R Z4140 u112 112)⟩,⟨(R u84 Z1226 84),Z2375,Z3799,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1299 18),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨(R u1 Z411 1),Z1542,(R u61 Z2929 61),(R Z3965 u79 79)⟩,⟨Z679,(R u34 Z1916 34),(R (R Z3227 u125 125) u128 128),Z4064⟩,⟨(R u84 (R u82 Z997 82) 84),Z2166,Z3632,Z4166⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1390 u95 95) u123 123),Z2679,Z3903⟩,⟨Z472,(R u34 (R u1 Z1668 1) 34),Z2992,Z3987⟩,⟨(R Z746 u47 47),Z1971,Z3388,Z4093⟩,⟨Z1069,Z2242,Z3686,Z1069⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1428 84),(R (R Z2747 u119 119) u125 125),Z3923⟩,⟨Z541,Z1782,Z3111,(R (R Z4025 u23 23) u112 112)⟩,⟨Z790,Z2031,Z3465,(R Z4118 u107 107)⟩,⟨Z1182,Z2341,Z3762,Z1182⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1490,Z2859,Z3944⟩,⟨Z620,(R u98 Z1836 98),(R u61 Z3183 61),Z4045⟩,⟨(R u18 Z894 18),(R u34 Z2122 34),Z3561,Z4147⟩,⟨Z1236,(R (R Z2456 u47 47) u64 64),Z3827,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1341,Z2636,Z3872⟩,⟨(R u1 Z423 1),Z1606,Z2947,(R (R Z3970 u79 79) u107 107)⟩,⟨Z695,Z1929,Z3323,(R Z4070 u112 112)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2195 u47 47) u59 59),Z3639,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u1 Z200 1),Z1395,(R u84 Z2683 84),(R Z3909 u112 112)⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),(R (R Z3013 u90 90) u114 114),Z4005⟩,⟨Z777,(R (R Z1984 u47 47) u55 55),Z3432,Z4101⟩,⟨(R u18 Z1082 18),(R (R Z2271 u107 107) u112 112),Z3706,(R u18 Z1082 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1438 84),Z2753,(R Z3928 u103 103)⟩,⟨Z565,(R u34 Z1802 34),(R (R Z3119 u123 123) u128 128),(R Z4030 u23 23)⟩,⟨Z795,(R (R Z2061 u103 103) u112 112),Z3491,(R Z4122 u107 107)⟩,⟨(R (R Z1203 u20 20) u23 23),Z2345,Z3769,(R (R Z1203 u20 20) u23 23)⟩⟩,⟨⟨Z375,(R (R Z1499 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),(R Z3950 u107 107)⟩,⟨(R Z643 u45 45),(R u98 Z1840 98),(R u61 Z3187 61),Z4049⟩,⟨(R (R Z938 u20 20) u23 23),(R u34 Z2132 34),Z3578,Z4154⟩,⟨Z1273,Z2488,Z3832,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
