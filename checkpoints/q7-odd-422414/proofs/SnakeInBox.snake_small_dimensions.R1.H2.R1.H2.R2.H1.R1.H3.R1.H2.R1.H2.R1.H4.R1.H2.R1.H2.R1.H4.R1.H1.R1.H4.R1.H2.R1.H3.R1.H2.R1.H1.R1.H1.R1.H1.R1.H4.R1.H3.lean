import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s390224 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362722390) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510375) (lf 120410953392339) (lf 136905574121688)) (node (node (lf 113810124955783) (lf 15369715802) (lf 113810124955783) (lf 113810124955783)) (lf 1515577) (lf 1558295504352788506) (lf 3350935)) (node (lf 84628054144109948558278664) (lf 56630151012359) (lf 1612345848116297798) (lf 3342701)) (node (lf 1368227) (lf 14832738507) (lf 130307900154029) (lf 16241279000))) (node (node (node (lf 13355835527) (lf 15033876576) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 14564368595) (lf 1711436585662906428)) (node (node (lf 97316511015053) (lf 16643981413) (lf 97316511015053) (lf 97316511015053)) (lf 417835) (lf 53332555767837) (lf 3408207)) (node (lf 981871590655615122) (lf 7047028807) (lf 66527500755017) (lf 3375481)) (node (lf 127005338443943) (lf 114912858300615) (lf 132506990739632) (lf 131951865233436))) (node (node (node (lf 11476770955) (lf 15436611686) (lf 11476770955) (lf 11476770955)) (lf 100617462112403) (lf 119311441748119) (lf 3449251)) (node (lf 12013723795) (lf 1135012671898681500) (lf 1843297) (lf 3391835)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 9150666052578913616040) (lf 3383707)) (node (lf 12416524455) (lf 62127843385361) (lf 1099011914909499570) (lf 15704768618))) (node (node (node (lf 918820095555379338) (lf 128656685744206) (lf 918820095555379338) (lf 918820095555379338)) (lf 12685090997) (lf 66526963769369) (lf 3522845)) (node (lf 47830433718291) (lf 630857) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 88521357631633) (lf 120410416439435) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 1053937981793255562) (lf 8855378520966094717072) (lf 139104933028021) (lf 15033720928)))) (node (node (node (node (lf 1204363) (lf 1876142) (lf 1204363) (lf 1204363)) (lf 792729753094504590) (lf 133605361377491) (lf 136904768684216)) (node (node (lf 7600842263877932630150) (lf 138553095848026) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1405189058262892584) (lf 14832853147) (lf 3227973)) (node (lf 1269787) (lf 127007486189767) (lf 128108608643271) (lf 3441009)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 15704965226) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 14832836821) (lf 16980484285)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074909) (lf 68725718556701) (lf 3539279)) (node (lf 1286173) (lf 99135754527527676485877768) (lf 66528037642281) (lf 3473785)) (node (lf 127005338427527) (lf 114363102445710) (lf 64329148555347) (lf 1335454))) (node (node (node (lf 11476885643) (lf 16644571256) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 118761685926038) (lf 3383707)) (node (lf 14161436819) (lf 106115557171361) (lf 1585320401054597152) (lf 3539291)) (node (lf 88521357615247) (lf 58829979639883) (lf 59930564976683) (lf 10939924496)) (node (lf 15637815465) (lf 114912858316945) (lf 66528306159669) (lf 16912728188))) (node (node (node (lf 1171471) (lf 138552290541646) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 123709622509769) (lf 3309861)) (node (lf 118208171532435) (lf 1745097) (lf 1089997568963535010) (lf 3506535)) (node (lf 123705863954577) (lf 981897982156300426) (lf 62129722712109) (lf 1335320)) (node (lf 7315365933) (lf 1728595) (lf 9298262528114529304756) (lf 16107044899)))) (node (node (node (node (lf 1543626759) (lf 16241770610) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 1089988771796639890) (lf 1990891)) (node (node (lf 44531361898509) (lf 128657893703776) (lf 44531361898509) (lf 44531361898509)) (lf 136902151184567) (lf 1810525) (lf 3162439)) (node (lf 6107144219) (lf 127007486173319) (lf 127558852821190) (lf 3539313)) (node (lf 1482921) (lf 15906480269) (lf 1657386792527921232) (lf 12886179868))) (node (node (node (lf 40133852274697) (lf 16912924796) (lf 40133852274697) (lf 40133852274697)) (lf 106114751733905) (lf 14832803989) (lf 3162371)) (node (node (lf 1204243) (lf 133057014022256) (lf 1204243) (lf 1204243)) (lf 68723570745373) (lf 123709890977949) (lf 3391829)) (node (lf 85837127663781805736280076) (lf 13490512009) (lf 132506789404841) (lf 3219847)) (node (lf 3825541159) (lf 44535523123217) (lf 1666395641519685682) (lf 1294403))) (node (node (node (lf 15944059559947) (lf 15435874371) (lf 15944059559947) (lf 15944059559947)) (lf 3825639445) (lf 48934106603545) (lf 3490065)) (node (lf 29139004497941) (lf 106115490054320) (lf 123709622460577) (lf 3440993)) (node (lf 87971601793166) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 1400875) (lf 123709085573265) (lf 68727597867061) (lf 1491107))) (node (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 101717107859607) (lf 136904298930377) (lf 3457321)) (node (lf 118209782210711) (lf 1876181) (lf 893029) (lf 3342697)) (node (lf 123708011454621) (lf 6241755211) (lf 68727060930605) (lf 13825064984)) (node (lf 11611234445) (lf 63228026200147) (lf 1693419988130267224) (lf 16643981347)))) (node (node (node (node (lf 11208302727) (lf 1491011) (lf 11208302727) (lf 11208302727)) (lf 1369121227708629008) (lf 6241820755) (lf 2072701)) (node (node (lf 82209907356971112272592904) (lf 138553498501216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1116994424628740264) (lf 68725718605901) (lf 3244363)) (node (lf 120407060603019) (lf 1035945575462789254) (lf 1908841) (lf 3473779)) (node (lf 1026919682631073954) (lf 1504246261309063238) (lf 132507057856721) (lf 119857237147676))) (node (node (node (lf 5033271307) (lf 14631305306) (lf 5033271307) (lf 5033271307)) (lf 8855301943827363070096) (lf 1540279456911474758) (lf 3293443)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 139101174472877) (lf 123709890863261) (lf 3473751)) (node (lf 121508719730843) (lf 15638143177) (lf 136905372803241) (lf 3441021)) (node (lf 7046897705) (lf 62128917192781) (lf 16443662515) (lf 15033679968))) (node (node (node (lf 112711552835723) (lf 119860592590926) (lf 112711552835723) (lf 112711552835723)) (lf 12416622771) (lf 66526426882073) (lf 3473689)) (node (lf 116558702747794) (lf 581699) (lf 123709555343520) (lf 3539297)) (node (lf 18143888220177) (lf 113813212455051) (lf 130307900137643) (lf 15369109520)) (node (lf 129204361732267) (lf 132506252353737) (lf 136905641320661) (lf 13825761358))) (node (node (node (lf 96217938911371) (lf 133055269191766) (lf 96217938911371) (lf 96217938911371)) (lf 101167352135830) (lf 1794139) (lf 3506485)) (node (lf 13745439023113) (lf 56630151028807) (lf 1941733) (lf 3457387)) (node (lf 319523) (lf 7315628109) (lf 139104396091627) (lf 1875992)) (node (lf 15906250925) (lf 63228026183699) (lf 136905641238745) (lf 1491118))))) (node (node (node (node (node (lf 1138823) (lf 14631157850) (lf 1138823) (lf 1138823)) (lf 97318524510351) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 113811198697607) (lf 126458467762266) (lf 113811198697607) (lf 113811198697607)) (lf 66524279119897) (lf 14832853203) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 56630687883271) (lf 1612345848116297766) (lf 3285391)) (node (lf 1400995) (lf 15906480331) (lf 139104396091565) (lf 16643981336))) (node (node (node (lf 11208417415) (lf 1491045) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 14832804051) (lf 1711436585126035516)) (node (node (lf 114909770817679) (lf 16644874360) (lf 114909770817679) (lf 114909770817679)) (lf 352283) (lf 68725987057741) (lf 3440975)) (node (lf 981871590655615114) (lf 4899528713) (lf 66527500754985) (lf 3408249)) (node (lf 127005875314855) (lf 114912858267791) (lf 132506990543024) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 15705047146) (lf 10403045515) (lf 10403045515)) (lf 133602945179827) (lf 119311441649815) (lf 3482023)) (node (lf 14161207443) (lf 1135012671898615964) (lf 1585320401323098192) (lf 3440987)) (node (lf 8117414155484147122316) (lf 58829174317131) (lf 1925227) (lf 9663873040)) (node (lf 11342766217) (lf 62128917192721) (lf 2007157) (lf 16107421808))) (node (node (node (lf 918828891648401546) (lf 131955220676686) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416622741) (lf 66526426767385) (lf 3178789)) (node (lf 47830433718279) (lf 696393) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 106113677910173) (lf 129206509461643) (lf 1941613) (lf 138548129792016)) (node (lf 1417261) (lf 8855446076609906966672) (lf 136905641074869) (lf 1876131)))) (node (node (node (node (lf 1335435) (lf 15436464230) (lf 1335435) (lf 1335435)) (lf 96768768688294) (lf 120410953375891) (lf 2072819)) (node (node (lf 1187857) (lf 15033213024) (lf 1187857) (lf 1187857)) (lf 106115288719541) (lf 14698569883) (lf 3260741)) (node (lf 1946378259) (lf 127008023060679) (lf 128108608643239) (lf 3457393)) (node (lf 1417379) (lf 14027432077) (lf 9298240007367613317292) (lf 10940022812))) (node (node (node (lf 1122313) (lf 16107618416) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 16443449557) (lf 16980353213)) (node (node (lf 7674638256168252850316) (lf 133056342933606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8389107765) (lf 123709890978005) (lf 3162451)) (node (lf 85835946946058649289785356) (lf 14027399367) (lf 108807751456828358694338600) (lf 3506553)) (node (lf 127005875298439) (lf 113813011087502) (lf 64329148424243) (lf 1425566))) (node (node (node (lf 13624369291) (lf 16913006716) (lf 13624369291) (lf 13624369291)) (lf 3825639475) (lf 118761685827734) (lf 3522823)) (node (lf 7748434236364146507923) (lf 106115557105825) (lf 12986944727638820388896) (lf 3318163)) (node (lf 88521357582479) (lf 50033081278475) (lf 1630362445917470794) (lf 11678122000)) (node (lf 12416524425) (lf 123709085573321) (lf 68727329415253) (lf 1425443))) (node (node (node (lf 43431850270731) (lf 119861129461846) (lf 43431850270731) (lf 43431850270731)) (lf 9002857885867424759956) (lf 136904298930391) (lf 3326245)) (node (lf 118209782145171) (lf 1876169) (lf 1089999767986790562) (lf 3539303)) (node (lf 123708011454623) (lf 1053955576194228362) (lf 68726792478797) (lf 1425432)) (node (lf 7315234829) (lf 50033618231379) (lf 9298276040562678857908) (lf 16107462768)))) (node (node (node (node (lf 4765048839) (lf 16644423800) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1089990970819895442) (lf 1990875)) (node (node (lf 26939175837705) (lf 131956428636256) (lf 26939175837705) (lf 26939175837705)) (lf 136901614297257) (lf 68725987057755) (lf 3424585)) (node (lf 87421711769747) (lf 127008023044231) (lf 127558852821158) (lf 3359091)) (node (lf 1482925) (lf 8707854109071898132620) (lf 1657386792527921200) (lf 10469531676))) (node (node (node (lf 109962438189190) (lf 1572931) (lf 109962438189190) (lf 109962438189190)) (lf 132504104607913) (lf 16443416725) (lf 3187075)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 106115557138589) (lf 139103322218709) (lf 3359063)) (node (lf 85837127663781805736230924) (lf 14564335817) (lf 136904835915977) (lf 3375485)) (node (lf 2751782921) (lf 62128917192783) (lf 1666395090623021106) (lf 13825720398))) (node (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (lf 7852204085) (lf 66526963769431) (lf 3522833)) (node (lf 46731190542357) (lf 106115490054304) (lf 123709823844560) (lf 3473761)) (node (lf 87971601760398) (lf 99740291233316286277107722) (lf 15906726115) (lf 117657408552976)) (node (lf 7181017131) (lf 132505178595473) (lf 112434528969722038816768052) (lf 1572899))) (node (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 100617327796375) (lf 1008925627905638600) (lf 3162411)) (node (lf 118209782145159) (lf 125358554317000) (lf 958565) (lf 3359083)) (node (lf 123708011454609) (lf 7315497035) (lf 62129722466349) (lf 14362001432)) (node (lf 15906218155) (lf 63228026216531) (lf 1693419988130267192) (lf 16644333688)))) (node (node (node (node (lf 13355786375) (lf 13825917006) (lf 13355786375) (lf 13355786375)) (lf 106114751783085) (lf 7852433491) (lf 68727329366077)) (node (node (lf 82209907429036952849072140) (lf 15436914790) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1116998273120764072) (lf 51133398229021) (lf 3342667)) (node (lf 120407194820755) (lf 1035945575865442438) (lf 66528037642343) (lf 3506547)) (node (lf 1368103) (lf 1504246261309063182) (lf 132507057660081) (lf 123155772080156))) (node (node (node (lf 5033287691) (lf 15033958496) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 1540279456911474710) (lf 3326211)) (node (lf 10403094675) (lf 139101174472861) (lf 139103322218653) (lf 3490135)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 136904835670185) (lf 3473789)) (node (lf 7046766601) (lf 62127843418129) (lf 134706483585203) (lf 1294437))) (node (node (node (lf 95118293082253) (lf 123159127523406) (lf 95118293082253) (lf 95118293082253)) (lf 12685058227) (lf 53332287332377) (lf 3490073)) (node (lf 116560313360530) (lf 614467) (lf 1859683) (lf 3162467)) (node (lf 53328528777241) (lf 120410282221707) (lf 15772442827) (lf 126453501706256)) (node (lf 129204361715851) (lf 123709085524113) (lf 136905641320629) (lf 14362001443))) (node (node (node (lf 113810124955787) (lf 136353804124246) (lf 113810124955787) (lf 113810124955787)) (lf 828762948696850582) (lf 1558296054712647754) (lf 3522869)) (node (lf 31337759301653) (lf 56630687899719) (lf 2007269) (lf 3506539)) (node (lf 352291) (lf 7315496973) (lf 132507057873101) (lf 15435874328)) (node (lf 12684992653) (lf 102157552558725185994768402) (lf 136905641238713) (lf 1573038))))) (node (node (node (node (node (lf 1204359) (lf 15033811040) (lf 1204359) (lf 1204359)) (lf 97318524477583) (lf 118211795902611) (lf 136905573990584)) (node (node (lf 113811198828687) (lf 131956025983066) (lf 113811198828687) (lf 113811198828687)) (lf 66524279021593) (lf 121510733439131) (lf 3178821)) (node (lf 84628054252200188107210760) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 3375473)) (node (lf 1466531) (lf 13758980237) (lf 132507057627309) (lf 16912449560))) (node (node (node (lf 13355901063) (lf 1876150) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 16443416787) (lf 16980549853)) (node (node (lf 114910844690577) (lf 16913309820) (lf 114910844690577) (lf 114910844690577)) (lf 1414163271698956314) (lf 53332555702301) (lf 3457359)) (node (lf 981870491076804746) (lf 5973352521) (lf 57731273269289) (lf 3424633)) (node (lf 100617059360903) (lf 114363102478534) (lf 132506722107568) (lf 138548935098396))) (node (node (node (lf 11476787339) (lf 16107700336) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 118211661586583) (lf 3514795)) (node (lf 12013756563) (lf 1135011022027194524) (lf 1585320401323098144) (lf 3473755)) (node (lf 8117414157133615890572) (lf 43435877294091) (lf 59930565173323) (lf 85771570872336)) (node (lf 15637749927) (lf 123709085573325) (lf 68727597867123) (lf 16241639538))) (node (node (node (lf 918828892453707914) (lf 133054732320846) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443187381) (lf 123709622509781) (lf 3195173)) (node (lf 1252047976952643590) (lf 11953940565911115726914) (lf 133606435250403) (lf 3424615)) (node (lf 123705863954589) (lf 129207314768011) (lf 68727060930667) (lf 10469212184)) (node (lf 7315234859) (lf 8855446076609906933904) (lf 139104664330421) (lf 15435874339)))) (node (node (node (node (lf 1335443) (lf 15704899690) (lf 1335443) (lf 1335443)) (lf 96768768688270) (lf 133605092909203) (lf 2072811)) (node (node (lf 9346855575561) (lf 15369764960) (lf 9346855575561) (lf 9346855575561)) (lf 136901614297269) (lf 14698504347) (lf 3293509)) (node (lf 50029725442067) (lf 127008023109831) (lf 128108608413863) (lf 3482023)) (node (lf 1482915) (lf 15906611405) (lf 1974385) (lf 11678220316))) (node (node (node (lf 13745036271623) (lf 16241836146) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 14564368533) (lf 139104664395965)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009373) (lf 123709890977997) (lf 3277139)) (node (lf 85837127537679366701088780) (lf 14564270279) (lf 136905372803303) (lf 3539321)) (node (lf 8486285992611741450374) (lf 1712209) (lf 1666395641519816786) (lf 1491102))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 7852171315) (lf 118211594469526) (lf 3375377)) (node (lf 1220629) (lf 106115288670369) (lf 123709890961569) (lf 3375457)) (node (lf 87421577519247) (lf 58829174300683) (lf 1630362445917470762) (lf 12214992912)) (node (lf 15637881001) (lf 132505178595529) (lf 68727329415221) (lf 1425571))) (node (node (node (lf 43431850270727) (lf 123159664394326) (lf 43431850270727) (lf 43431850270727)) (lf 101717107957927) (lf 136903762043081) (lf 3162407)) (node (lf 100615985488007) (lf 1745101) (lf 827491) (lf 3211625)) (node (lf 106113677893777) (lf 1053962173263995018) (lf 68726792478765) (lf 1490968)) (node (lf 11879686315) (lf 63227757764691) (lf 2039929) (lf 16241279011)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16912859260) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62125695672337) (lf 1089990970954113170) (lf 1925339)) (node (node (lf 44533509398541) (lf 133055940280416) (lf 44533509398541) (lf 44533509398541)) (lf 136902151184565) (lf 53332555816989) (lf 3490121)) (node (lf 87421711769739) (lf 963883583378350214) (lf 127558852591782) (lf 3391859)) (node (lf 1876141) (lf 1695823) (lf 1657386792527724592) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 13825998926) (lf 1138699) (lf 1138699)) (lf 132504104607889) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 139101174472885) (lf 123709890928797) (lf 3408215)) (node (lf 103914654638235) (lf 15638077641) (lf 136904835915945) (lf 3391869)) (node (lf 7046766631) (lf 53331750412305) (lf 16443662563) (lf 14362591318))) (node (node (node (lf 42333143965709) (lf 16643981379) (lf 42333143965709) (lf 42333143965709)) (lf 7852171285) (lf 53332287348761) (lf 3277079)) (node (lf 99516339626131) (lf 106115489988768) (lf 123709823844512) (lf 3490145)) (node (lf 87421510402190) (lf 120410416455883) (lf 15906726091) (lf 119856431841296)) (node (lf 10994736873683535806474) (lf 132506252353741) (lf 112434676543674628493180980) (lf 1573027))) (node (node (node (lf 113810124972175) (lf 128657222615126) (lf 113810124972175) (lf 113810124972175)) (lf 828762948696850582) (lf 1117012018962530504) (lf 3211569)) (node (lf 963857191810515078) (lf 1630279) (lf 1876195) (lf 3391851)) (node (lf 1008894837821505680) (lf 5167996941) (lf 110016382146554406048989228) (lf 14630469656)) (node (lf 12685025453) (lf 50033618214931) (lf 1693419988130136120) (lf 16912449571)))) (node (node (node (node (lf 10134610055) (lf 14362787926) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 5704933397) (lf 1711436585663037532)) (node (node (lf 82209907429036952849072136) (lf 16107044965) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 499763) (lf 68725718605853) (lf 3490125)) (node (lf 120407194820747) (lf 1646665) (lf 62129454243913) (lf 3309941)) (node (lf 1324080283297005574) (lf 1504246261309030414) (lf 132506789224625) (lf 15369207836))) (node (node (node (lf 9597722763) (lf 1572965) (lf 9597722763) (lf 9597722763)) (lf 7717953587) (lf 1540279456911376406) (lf 3350935)) (node (lf 14161191059) (lf 139100905906333) (lf 139103053652125) (lf 3539287)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 8855486620552901755048) (lf 3506557)) (node (lf 89464347826477860678582280) (lf 62128917192777) (lf 16309313715) (lf 1876126))) (node (node (node (lf 112711552868493) (lf 15369617486) (lf 112711552868493) (lf 112711552868493)) (lf 12148170901) (lf 66526426865689) (lf 3522841)) (node (lf 116560313417877) (lf 680003) (lf 63229100089443) (lf 3309923)) (node (lf 53328528777233) (lf 129206375243915) (lf 15772442795) (lf 131951059927056)) (node (lf 783720904639398026) (lf 132506252353681) (lf 134706483601589) (lf 14362632278))) (node (node (node (lf 113811198697611) (lf 138552827412566) (lf 113811198697611) (lf 113811198697611)) (lf 101167352037526) (lf 1558296054712647706) (lf 3211577)) (node (lf 31337759301641) (lf 56630687948871) (lf 1892455) (lf 3178861)) (node (lf 417827) (lf 100344827939109294114947084) (lf 132507057873069) (lf 15704342552)) (node (lf 15906349229) (lf 102158438002440724053245970) (lf 136905641107641) (lf 1425475))))) (node (node (node (node (node (lf 1335431) (lf 1425509) (lf 1335431) (lf 1335431)) (lf 96218744414351) (lf 133604958691475) (lf 1121530463204868280)) (node (node (lf 7600770206283894702214) (lf 136354072559706) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1405154423310975000) (lf 14832853195) (lf 3195205)) (node (lf 84628054252200188107194376) (lf 118211393167559) (lf 1612345298024710182) (lf 3408241)) (node (lf 1859747) (lf 14832771277) (lf 8855504637150434525356) (lf 10604478492))) (node (node (node (lf 13356032135) (lf 15436529766) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 14295916693) (lf 16980549821)) (node (node (lf 7674566190327676371080) (lf 128658296356966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548349) (lf 68725987057693) (lf 3490127)) (node (lf 981871590588432522) (lf 7047028745) (lf 66528037642313) (lf 3449251)) (node (lf 127005875364007) (lf 114363102478478) (lf 1990771) (lf 1294371))) (node (node (node (lf 13624270987) (lf 16241918066) (lf 13624270987) (lf 13624270987)) (lf 1089970077883973778) (lf 118761685926086) (lf 3547567)) (node (lf 14161240211) (lf 106115557171377) (lf 1585320401323032608) (lf 3490139)) (node (lf 88521357615255) (lf 58829979623499) (lf 59930565173291) (lf 10604380176)) (node (lf 12416589993) (lf 132505178595533) (lf 66528306159701) (lf 16644292728))) (node (node (node (lf 918828892453732493) (lf 136353267253326) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685058197) (lf 136903762043093) (lf 3227941)) (node (lf 100615985488019) (lf 1679561) (lf 1053968771944571042) (lf 3457383)) (node (lf 106113677910161) (lf 1053962173398221003) (lf 62129722712141) (lf 1294360)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 9150688575524852891828) (lf 15436374118)))) (node (node (node (node (lf 89070240874630) (lf 16107552880) (lf 89070240874630) (lf 89070240874630)) (lf 96768768655502) (lf 981902380739747986) (lf 2072795)) (node (node (lf 26939175854093) (lf 126458870415456) (lf 26939175854093) (lf 26939175854093)) (lf 106115288719529) (lf 990912328639266970) (lf 3342661)) (node (lf 1946378251) (lf 118211393151111) (lf 127008828350631) (lf 3506545)) (node (lf 1417385) (lf 14832738445) (lf 62129722695729) (lf 12215091228))) (node (node (node (lf 22541666230281) (lf 16644489336) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607917) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107741) (lf 139103322218715) (lf 3342675)) (node (lf 85837127663781805736280084) (lf 15638012103) (lf 132506789404873) (lf 3187075)) (node (lf 8486322021408760414342) (lf 62127843434573) (lf 1666395641519816754) (lf 1573022))) (node (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094107701) (lf 1777753) (lf 3457297)) (node (lf 15944596496403) (lf 869298094524989600) (lf 123709890896033) (lf 3408225)) (node (lf 87971601793174) (lf 58829979607051) (lf 1630362445917274154) (lf 12886081552)) (node (lf 8560118009301034123400) (lf 132506252353743) (lf 68727597867093) (lf 1490979))) (node (node (node (lf 87420906365067) (lf 14362124374) (lf 87420906365067) (lf 87420906365067)) (lf 101717107957911) (lf 136904298930389) (lf 3211559)) (node (lf 118208171532423) (lf 1876173) (lf 860261) (lf 3309929)) (node (lf 123705863938193) (lf 1679437) (lf 68727060930637) (lf 1572888)) (node (lf 12684992683) (lf 47834460741651) (lf 66528306077753) (lf 16241680498)))) (node (node (node (node (lf 9597689991) (lf 1573046) (lf 9597689991) (lf 9597689991)) (lf 62125695639569) (lf 1744981) (lf 138554707362010)) (node (node (lf 44533509398537) (lf 136354475212896) (lf 44533509398537) (lf 44533509398537)) (lf 136902151184553) (lf 51133398294557) (lf 3162443)) (node (lf 120407194837147) (lf 1035941177416278150) (lf 127008761233574) (lf 3424627)) (node (lf 1876149) (lf 44535523139655) (lf 1657386792259289136) (lf 117658213859356))) (node (node (node (lf 1006739467) (lf 14362869846) (lf 1006739467) (lf 1006739467)) (lf 8855234388183685070992) (lf 1761367) (lf 3260675)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 106115557073053) (lf 139103322218701) (lf 3424599)) (node (lf 121506840682651) (lf 14027399305) (lf 136905372803273) (lf 3416479)) (node (lf 3825606697) (lf 62127843434513) (lf 16443662547) (lf 14631026778))) (node (node (node (lf 42334217707533) (lf 117661569302606) (lf 42334217707533) (lf 42334217707533)) (lf 93091568025198314593337364) (lf 48934106505241) (lf 3408153)) (node (lf 117110136348821) (lf 106115221553312) (lf 123709823778976) (lf 3514795)) (node (lf 1318945) (lf 129206509478091) (lf 15906726059) (lf 123154966773776)) (node (lf 96218878664843) (lf 123709085556881) (lf 139104933028083) (lf 13825064995))) (node (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (lf 101167352135846) (lf 1117015867454554312) (lf 3162419)) (node (lf 963870385950048390) (lf 47834058006599) (lf 1908965) (lf 3441003)) (node (lf 1008911880453062800) (lf 6241787981) (lf 110016824868412175078228012) (lf 15033171992)) (node (lf 11879686285) (lf 63227757748243) (lf 1693419987324829752) (lf 16912769148)))) (node (node (node (node (lf 11208351879) (lf 14631223386) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 102762974726248130400632852) (lf 1711436585663037500)) (node (node (lf 82209907429036952849055752) (lf 16108003440) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 499755) (lf 68725987057749) (lf 3359055)) (node (lf 711654513434574986) (lf 5973286983) (lf 62129454243881) (lf 3252619)) (node (lf 100617059377319) (lf 1504245711217672206) (lf 132506990739664) (lf 126454307012636))) (node (node (node (lf 10403029131) (lf 1876160) (lf 10403029131) (lf 10403029131)) (lf 11289920812058490978322) (lf 1540278906820018198) (lf 3416479)) (node (lf 10403111059) (lf 1135012671898681516) (lf 9298154428528259072156) (lf 3359067)) (node (lf 8117414157133615939732) (lf 1663051) (lf 9150634525732254580904) (lf 3539325)) (node (lf 11879653543) (lf 53331750363153) (lf 16309182643) (lf 15436333158))) (node (node (node (lf 112711552966797) (lf 126457662455886) (lf 112711552966797) (lf 112711552966797)) (lf 16443154611) (lf 53332287234073) (lf 3391773)) (node (lf 1237015) (lf 811075) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 53328528744465) (lf 129207314800843) (lf 15772246187) (lf 133050571571216)) (node (lf 1053936882281627786) (lf 8265082710607389065360) (lf 139104933028053) (lf 15033172003))) (node (node (node (lf 96217938911367) (lf 123159932829786) (lf 96217938911367) (lf 96217938911367)) (lf 100617260679318) (lf 1558296054712582170) (lf 3522875)) (node (lf 48932092846101) (lf 47834057990151) (lf 57731273482311) (lf 3244397)) (node (lf 811043) (lf 14027432139) (lf 139104127639725) (lf 16107044888)) (node (lf 8707709976289488486540) (lf 102158438020455122562727954) (lf 136904835801273) (lf 13825851470))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15da45dc409088d 0xecc1cc48bd89e2 0xb6416f8500917f 0x5e40bf85029183) (w 0x231619982f29187 0x231e1d5832b074d 0x225a464c7410dc1 0x1dea465c88f0a36)) (q (w 0x11843bf48cd88c2 0xe9a467c8b31126 0x223a468c0770792 0x1c92466c8ad119a) (w 0x1c9c38448d38e4e 0x235e2cb88d58e4a 0x144246cc33308ed 0x1c9c36848db89ca))) (q (q (w 0x237e26488dd8e4a 0x146c2f848e18bea 0x190439285f491c7 0x239e464872091cb) (w 0x23a645483c30eb5 0x141c373c6430dcd 0x23b6230877291d7 0x2312477c1c50a81)) (q (w 0x1d0438248f186fe 0x1916322872a91e7 0x15dc344871f0dfd 0x1b5c328457785ca) (w 0x1a2646b88e28ca3 0x132237fc4590eed 0x19da46bc3c302be 0x62411f86630e5e)))) (q (q (q (w 0x19de0788154847f 0x23d6197850d0a7d 0x187a47bc2650bd5 0x1682155c5d10556) (w 0xca47cc5a50712 0xccc22540198032 0x23cc37048fb8656 0x141447ec5910dc3)) (q (w 0x164a47fc5650a36 0x146c2fb890191aa 0xf1c17949038aca 0x1682482c32b062e) (w 0x5ac0a94907843e 0x20ec257884a9213 0x14b42d0490b9072 0x243e21088f0921b))) (q (q (w 0x244639a87370d9d 0x206a489c7dd001d 0x3a48ac7f9010a 0x24663e8891780f2) (w 0x245c40a491b8ff2 0x192439949178fee 0x1ebc15d87c88c93 0x247e36b86d4923b)) (q (w 0x1a9a352c70d0d49 0x1d0435f46a78dae 0x1cca490c6cd0d7f 0x1fdc00749238d7e) (w 0x1f563ea800e924b 0x1ee23f0c7e1001d 0x18f43474927898e 0xe92494c66b05ca))))) (q (q (q (q (w 0x12cc179492b861a 0x7e416a44b7896e 0x24be0d3820a925b 0x24c6401808510b1) (w 0x24ce42d80851009 0x48609180090241 0x20d4091c3c505e5 0x1f8c0074935907e)) (q (w 0x191632285f48fc7 0x1aca35bc7270d6d 0x1f4400749378e82 0x191632286ba8fa3) (w 0x10f449cc6b70d45 0x86c16a493b873a 0x24fe49b86cc927b 0x6624a0c7370e69))) (q (q (w 0x47441c4943838a 0xfa4063847d0faa 0x251e10d8198928b 0x1fde45287f7102a) (w 0x1fde3fb82211029 0x1f7643887dd0331 0xb52452c68505c9 0x18f433549498572)) (q (w 0x1acc21e463d8312 0x251e11089468cd7 0x182427d85db1285 0x1ffa4a1c1810c0a) (w 0x9fa4a5c07b00f2 0x5524a6c181030a 0x8a4168494f810a 0x1926324869e92a3)))) (q (q (q (w 0x3a4a9c11b029d 0x1d0434f49558236 0xe744acc6cd12af 0x1b0639b86c092b7) (w 0x257e23e895d8d6a 0x258640a82291169 0x14144b1c6e70d71 0x9da4b3c43d12cb)) (q (w 0x9da4b4c181030a 0x1c9c351496b84b6 0x69c4b5894692db 0x69c28a496992d2) (w 0x25c60d3821092df 0xea41d38319009a 0xfcc441497380fa 0xfcc42349759156))) (q (q (w 0x7cc10549779072 0x25e61e7821f0b46 0x25de30a861112ed 0x1f0c4bdc51b0a09) (w 0x1b842cb497d8f7e 0x1efc3e1851b12fa 0x1f363e6800e92fb 0x20d24a6c94d001d)) (q (w 0x3a4bfc8371276 0x13743e047d98fb2 0x137444849818f8a 0x25f64be87c69307) (w 0x50a2c0c5810ac1 0x6b215ec4bd057a 0xcd429f41ad8302 0x91a25ec5a30b42)))))) (q (q (q (q (q (w 0x83a4c2c25f0b72 0x180a4c3c19f0442 0x16924c4c4f709f6 0xf9a4c5c3330672) (w 0xea41d5833306fe 0x190e321870a931b 0x1e6c44c849d10fd 0x13e41c4858a8e17)) (q (w 0xba417683e6931f 0x264e3a086f29323 0x16444cac8d50bed 0xc441d449979196) (w 0x63c0c982989333 0x1c5e39387169337 0x1bca4cec37f06d9 0x1d0438946f391e6))) (q (q (w 0x23ce13082c48e27 0x153e2ca86f30a9d 0x1c9431086410e71 0x1bce27c85888c83) (w 0x18c2392c9410e45 0x4331899f8e5e 0x171c2fa49a18312 0x26962e287c69347)) (q (w 0x1c824d3c7370e29 0x1cdc37149a98e26 0x26943e447158e2a 0x18cc3188000934b) (w 0x18ce19583188c63 0x1c1a472c8e50e71 0x26b631189ab9282 0x1f824d7c0250751)))) (q (q (q (w 0x18cc1d349b18236 0xd844d9c3ab0c67 0x26de0f681de936b 0xbca4dcc2c505a1) (w 0x191c33f49bb879a 0x19fe2e286208c8f 0x129c4dec2af0c41 0x270606f8154937f)) (q (w 0x13a60c384f509d1 0x17da4e1c08102a5 0x165a265c4cb11ba 0x10ac2f34995932a) (w 0x271e11487c2938b 0x83237cc70d0df1 0x8324e4c1ef03ea 0x12410849cb837e))) (q (q (w 0x1bd639b86f4939b 0x161a208c4250821 0x14bc2cf49cf8b36 0x1a1439786aa93a3) (w 0xf0c28d84ca8d57 0x1a5e39786968997 0x221a4e9c16b029d 0xf3c269495592aa)) (q (w 0x20404287cc93ab 0x276628c85f693af 0xabc4edc5650c45 0xc1c23282f293bb) (w 0x185a4efc44d0892 0xcb418b49e18b82 0x2796226844913c7 0x279e23483070895))))) (q (q (q (q (w 0x108c26983a10895 0x279c4ef82f30842 0x27a6132862e93cf 0x1b924f5c5650b29) (w 0x70413c49ed8e4e 0xc341d549ef835a 0x20d41e5893493e3 0x27ce25682f2926b)) (q (w 0x27d623284ab09a5 0x11324fbc04902a1 0xbca4fcc023004e 0x23ec22489fb8852) (w 0x2141d349fd870e 0x280626e88ea93ff 0x2122501c6091091 0x28162e185c50c02))) (q (q (w 0x112a503c11b02a9 0x72429f490f921e 0xbca504c59f0b46 0x1132505c46508d2) (w 0x11c41794a0d861e 0x26a64d485b0941f 0x180430482650bd1 0x284e25589f29423)) (q (w 0x18fe31f87351379 0x2856421860d1095 0x182250bc1ef0411 0x73429e4a198a32) (w 0x182250dc6010c0a 0x8e40e38a1d8392 0x287e107821103ae 0x48a510c1db0421)))) (q (q (q (w 0x7f449641238796 0x2141d543cb931e 0x27be4f7827e925b 0xb523b4c769001d) (w 0x29a511c2d704c2 0x1bc05582310066 0x44cf8684944b 0xc4016899f85ca)) (q (w 0x40c08280d3019e 0xf641794a2782b2 0x13641c384d49453 0xb9c17684751457) (w 0x54405f8908945b 0x24a64948188945f 0x28c626b833309a9 0x1e5a519c33509b1))) (q (q (w 0x188a51ac86b0222 0x5a40a84a37893a 0x13d42734a3980de 0x28ee196831489cf) (w 0x1c3a51ec3c30991 0x7343024a3f8dae 0x89c1064a418c02 0x291614589469487)) (q (w 0x2914523c24104f1 0xa442a04947928e 0x9dc28b832f039a 0x135a522c1a70a26) (w 0x412524c17307ae 0x267a525c02f050a 0x1452526c3410696 0xf82527c3350656))))))) (q (q (q (q (q (q (w 0xba426984d502de 0xe342c44a5185da 0x294e2b2854a8b13 0x72c00d83310065) (w 0x10f449f84c88037 0xfd41f5899e8397 0x283e2378a0e8663 0x1622514c3d51451)) (q (w 0x16262d2859f03f2 0x262c2d0858505e5 0xbcc1c4856094ab 0x104a478c33311e2) (w 0x17da52bc6150c22 0x237e28d846111be 0x2bc05580170065 0x2966186844c802f))) (q (q (w 0xe9a4e5c9cb0421 0x131252dc04b0086 0x1b5252ec47d1242 0x45c0a84a3f947e) (w 0x29860df81ac94bf 0x1402531c15f0ed5 0xb4a532c6dd09c6 0x1d043354a678576)) (q (w 0x29a6230876a8cd7 0x1daa347c68f05c9 0xeb42694a6b88b2 0x140447385f694db) (w 0x23f42804a6f8a36 0x1b86370850091fb 0x10f235dc6d70d75 0x23542c84a7181be)))) (q (q (q (w 0x202c407851b11c6 0x29ce157878c91ab 0x29d622380250891 0xe9253bc2fd0ffd) (w 0xb5a53cc3a70042 0x73416b4a7b8502 0x1cdc39a862294fb 0x1b5c39e86228e6b)) (q (w 0xc5c2234a7f8daa 0x29e418c4a8194ea 0xa4c3044a79874a 0x2a1623584d29507) (w 0x2a1e3d5816b0ff5 0x11f4544c921098d 0x2a362128a1a9517 0xe361c6838909a5))) (q (q (w 0xb9436d872f0d09 0x14d40d185128d0b 0x2a3e4d5861c8a6b 0x9c18a4a918b22) (w 0x2a562888a938a26 0x145a54bc1570991 0x1802477c51111de 0x3c42264a998a5a)) (q (w 0x2a7630588149537 0x18e428e86cb14c9 0xfd400880010662 0xe7421c843d0696) (w 0x1ba434f86b3117e 0x1b5436686d70e82 0x1a7e1d982fd0986 0x1d2a359c1c50a79))))) (q (q (q (q (w 0xeb41db84d702de 0x10f449f84c282df 0x1d0623b84488dab 0x28aa346c68d05c9) (w 0x79c2bb493f82d6 0x237646e85f08aef 0x131a532c46b1501 0xb9254fc39b12b2)) (q (w 0x256c26446ab8d56 0x1b1e36b86c692b7 0xe62372c96d0dc9 0xc34223496d85fa) (w 0x2a8e0cd85029543 0x2a963fc82910ff5 0x2a9e3d5893f0ff5 0x1812554c2f50739))) (q (q (w 0x70c00c4aab8522 0x70e0c384e68033 0x179a123c185048d 0x13ec2f444e789f6) (w 0x13ae0c384ea8bcf 0x77a0eec18303b9 0x6040d741df8306 0x17a627b88f4835f)) (q (w 0x17aa47ac4fb11ed 0x60c0f045eb89f6 0x161e27c858683c3 0x150229ec4f70a79) (w 0x13e42c5454189ee 0x14fe27b853e8b17 0x275a47bc1851309 0x13ec4e2498580f6)))) (q (q (q (w 0x26de0c189b689f7 0x17520bdc17b03a9 0xb6418241d589e6 0xd4e16d8352860b) (w 0x14aa1a8c2db06a1 0x13cc2e9452b89de 0x5e60bc819c8ba7 0xffa0cec4f10ae9)) (q (w 0xb741fd43ff85ba 0xff616e83fc87f7 0x137a270c17f09c1 0x5fc27144df82fe) (w 0x17e02f82bc89c7 0x288215ec4f9139d 0x1fcc4aa457580f2 0x5f60be823e8bab))) (q (q (w 0x251a11fc2c712d1 0x12d45284947801a 0xb6e16d8a4c92ab 0x287a198c2dd0661) (w 0x18e4000496980f2 0x18ee31d80008c73 0x231ac6350001 0x192c00a40018c6e)) (q (w 0x18de3318188802b 0x622325c6650311 0x19a40c446638cce 0x6f633881bc8313) (w 0x95a332c67904ad 0x1a1c17242578cf6 0xb9634582e48ccf 0xca2334c6950651)))))) (q (q (q (q (q (w 0x1a741be43298d26 0x107e358841e86fb 0x107a32fc7370cbd 0x1c9c194441f8e6e) (w 0x193e386864e8653 0x196a0dec70d0379 0x1b5c334465b8dae 0xdf636b837c8cd3)) (q (w 0x1972329c6830ca5 0x1a0c330465d8d06 0x5634180148cc3 0x1b6a12bc68304ad) (w 0x1cbc34846718e5e 0x19b6397866c8cf3 0x18d2339c72f0ce5 0x1cc432546358e62))) (q (q (w 0x199e39886668c97 0x2331c71f0cc5 0x1c0c17240018e06 0x18e6365863885cb) (w 0x18ea33dc6cb0d19 0x604007463b8d02 0x6360c6800e8303 0x3a0c3c187001d)) (q (w 0x61400741838306 0x62e0c5800e830b 0x3a340c7a9001d 0x1fbc00746838fce) (w 0x1a2e3f5800e8d0f 0x3a346c78b001d 0x1d2400746918fe6 0x1e0038198801f)))) (q (q (q (w 0x662005c00b0331 0xb7c270400d801a 0x137e16f84de8333 0x662270c2df09c5) (w 0x13b426f419989da 0x138627684e089bf 0x17a2271c4f509d5 0xe2415e44eb838a)) (q (w 0x17a60018972857b 0xe92349c1091289 0xd244b6469585ea 0x16442b28a9c8d3b) (w 0x1ac6308880d0a36 0x1ac4365c5651359 0x1a8236bc611101a 0x1a7423f86db8d82))) (q (q (w 0x203c1e787ff0692 0x184440683ad0dae 0x1c0e54384d88daf 0x1e3408882af0dae) (w 0x1b5e2488429096a 0x3b416281150f99 0xb4c0a8815303ea 0x1ffc140898505ae)) (q (w 0x255c469869d0bee 0x1ac428d87050e12 0x24a2358c611101a 0x1744290852303c6) (w 0xa3c2fa85f7000e 0x126400f827d0502 0x424021847f030a 0x10f406f8909029e))))) (q (q (q (q (w 0x1a8c36086b711a6 0xd2417e869d0d42 0x1ac440783cf0ffe 0x113c1d68243048a) (w 0x1fec26a84d70ff2 0x201c40487ab150e 0x184440687cb0ffa 0x14fc2d246b1902a)) (q (w 0x282437981f9031e 0x204c36b86b08e1b 0x200c40482f3082e 0x1ac64058801102a) (w 0x11bc36bcaa50c09 0x1ac640482f30d62 0x1c7e3d580f10ff1 0x1ac423287278892))) (q (q (w 0x182c2e0880905e6 0x1352358c6110386 0x10ac217872f950e 0x1ac640482f30d62) (w 0x1ac421084230e5d 0x1ac6309880905e6 0x11344c28021062d 0x91423a871f02a6)) (q (w 0x2a9c54387ab0ff2 0xbb430881c30b82 0x53c3d547318d62 0x1cde06180c7150e) (w 0x1fe43e6801f04fd 0x1eac0a9814f0086 0x103c22085bf150e 0x2a9c17687310e6e)))) (q (q (q (w 0x1c0c247318d62 0x7240fa87498016 0xb5c3018243048a 0x1fec55287f905a6) (w 0x1e2e40485c1150e 0x11ac3c58737081d 0x18440e18aa70e62 0x1ac2398c6b105da)) (q (w 0xb4c3fd4737954e 0x148c494478b950e 0x9a43c545238a42 0xbb430585eb11ea) (w 0x2982358c7310d62 0xb5c13c827701da 0x2a1c3d587fb0ff2 0x16e439b85fd0f17))) (q (q (w 0x1ac630987310d62 0xe7a1aac35514f1 0x11c1b647319272 0x1bca39bc3a9074a) (w 0x1ea62cf85a503f2 0xcc406f8a6b0875 0xbdc034806b02a6 0xe641cd874b05fe)) (q (w 0x1eac26c83ad07ba 0x1f2c4038801150e 0x2443a547e79026 0x55c09887ab02d2) (w 0xe641cf83ad09b2 0x2a643f3844705ea 0x188c2b2856b101e 0x198435286b70e66)))))))) (q (q (q (q (q (q (q (w 0x1b2436286c30d7e 0x1e34157811108fe 0x10a425a8423085e 0x11fa048c3490922) (w 0x44431187e79246 0xb5a3f5c2af093a 0x84c0a9851504e2 0x165417a80690a32)) (q (w 0x1c1c1cc839b0b22 0x1bee37d86f50d4e 0x28ec010802502a5 0x1bec52984db11de) (w 0x1ffc40487ab0ff2 0x2a1c3fd880f0aca 0x5bc4aa8465141e 0x203c2b287eb0f1a))) (q (q (w 0x200c3ff80910692 0xbcc30588150c26 0x184440686b11012 0x1bee0b587aa82df) (w 0xdc17f82f7133d 0x4c41cc839b019e 0x1b1433086a5025e 0x4440ac847f0d92)) (q (w 0x60201bc2af093a 0x9fc02181130356 0x4f2364c909029e 0x1fbe08a8151007a) (w 0x1b2407680e7030d 0xadc16a46c98b7a 0x614298859d000e 0x170454a8243048a)))) (q (q (q (w 0x14c626b87ef0d92 0x1e343f5856b006d 0xeb41ee874b0a62 0x1eac26b87fb0ff2) (w 0x1ff44038809150e 0x182c40a86b10f96 0x184c40187ff0692 0xde4008611101a)) (q (w 0x11fc24084990661 0x1ac3d581510212 0x1d2c17f82f700d2 0xeb41ee83990736) (w 0x14c63e5880709ae 0x108421580370ed5 0x5bc3978465085a 0x184440687ff0122))) (q (q (w 0x202417984170d62 0x184c401860b102a 0x11640718a26806f 0xa04293876b0662) (w 0x84c30082d71026 0x16442ca874b0a32 0x13643fd83ad07a2 0x1f2c3fe8807150e)) (q (w 0x197435f864308fa 0x188c39f87330e76 0x444157880f0aca 0xd3c1a38aa11002) (w 0xf3c3814091901a 0x10bc248809102df 0x12d43c688150846 0x15940b7880e8123))))) (q (q (q (q (w 0x12d43c680910fd6 0x2463978815101a 0x34429485271251 0x4c4097859100a6) (w 0x1cfc39d86610c86 0x127408881590c46 0xc443e6416f855e 0x1b242e088ef048a)) (q (w 0x1ac454388090fde 0x1c0e3fc87fb0f56 0x1e343f5834702dd 0xeb41e8874b0e06) (w 0x1ff44038a8709ae 0x204c30988030f96 0x1844406880f0aca 0x188a0b7c60b102a))) (q (q (w 0xb5434782a70932 0x149c10982150c7a 0x16442ca874b0a52 0x135c1d683d10ff6) (w 0x12663e587fd100e 0x5bc1e78a8709ad 0x1084507842b0ed6 0xdc0488429085a)) (q (w 0xbcc20b86b10c22 0x184c401860b1012 0x2461f48a58806f 0x36a0b7c0c3081d) (w 0x4f40a080b904ce 0x6ac13e413d829e 0x1fec3fc829101da 0x4f408a81130f9a)))) (q (q (q (w 0x26ac30f413d82ca 0x1ffa381c59504cf 0x1fce19f83491256 0x23d600680070f99) (w 0x1fcc51649458016 0xe1c3588611101a 0x25b60788a2c8fe7 0x234c14089d90b11)) (q (w 0x15943618279101e 0x4943f5847f048a 0x12e41c387f30f1a 0x203423c88090922) (w 0x204c30588150c22 0x54c0218a2b089e 0x1fe44b6814f0212 0x1fce3d58a87006e))) (q (q (w 0x8409286c911dd 0xf541e28089000a 0x10c3f984d71492 0x1fe44b68153029e) (w 0x202454387ab0ff6 0x1b2623c80370d62 0x9143f9c0e704f1 0x8dc0c882c492db)) (q (w 0xe1c1c583d5027a 0x7d43d582ed07ae 0x180c2858276827b 0xb142ed825b0b82) (w 0x103c09e84d70972 0xb4c16b81f512da 0x1fec3fc846b0522 0xbb454387ab1456)))))) (q (q (q (q (q (w 0x12e6148896c827b 0x1b222c4c52d0b11 0x1ac423c860b027a 0xfa421d4037806e) (w 0xdc3098802827b 0x1ac6189844c806f 0x1a8a364c9ab0b21 0x25ce2d687178e2e)) (q (w 0x26ae03683010739 0x1b8a1fcc3f905b5 0x248c23e49ad9282 0x11f44ae843a9247) (w 0x273e363870e938b 0xabc08889230c41 0x204c2e283f31247 0x275c393880093af))) (q (q (w 0x10a401b88110922 0x200c25a878d0846 0xbcc25988150956 0x1a941cf47279012) (w 0x276618c83a893af 0x168a50fc0470006 0x1b5c3934a498afa 0x20241798429085e)) (q (w 0x3b407387cc8daf 0x293629489288e4f 0xb42528c8ef1015 0x159446a4a538502) (w 0x7c0c048d58b8a 0x190632085f494c3 0x10e2377c67b0ddd 0x1be435c4a6b9272)))) (q (q (q (w 0xbf426e84390a96 0x203a54cc3f30692 0x2fc3e648d591aa 0xbd417e8a50953b) (w 0x72453e4a519012 0x1bec26a4a7d8a82 0x248a37dc7fb0dae 0xacc47a4923893a)) (q (w 0xb4c11881f511eb 0x2942553c80905ae 0x1c4c21c85ad09b6 0xa042fa8721126e) (w 0x1ffc40983e1154e 0x8bc11988f494a3 0x23d640482d705a6 0xbfc17b80e105b5))) (q (q (w 0x1afc21c843b0a62 0x17d43908957126e 0x1fbc52888f50502 0x10b420b87cb100e) (w 0x135c1f987ff0f56 0x1194400876b0dae 0x1bec227880905e6 0x204c01b88110b8a)) (q (w 0x14c4491878c8a63 0x20041f988130b8a 0x202417986fb08ca 0x54a298c0371022) (w 0x10ec47ac06901be 0x1b0c35286b70736 0xaec09f4a518d8a 0x120408481110f1a))))) (q (q (q (q (w 0x1834406834914a2 0x113c3d58531102a 0x1b5c26b83ad085a 0x1bec232880107e6) (w 0xdc408880905e6 0x24a2216c7fb0ffe 0x1264298c5710ade 0x17c414182850a4e)) (q (w 0x1c1439087330bea 0x203c3e587fd100e 0x6b224cc4d7079e 0x9e413f8081051e) (w 0x136c11d890911de 0x16b42d882f501be 0x24dc38984390876 0x17143fc87ab0932))) (q (q (w 0x1dac2278813082e 0x1bec232880107e6 0xdc408880905e6 0x1b5c26b842d079e) (w 0xb5c10985968103 0x8da24cc2810bde 0x294616b82d303ea 0xe8c0d1815304e2)) (q (w 0x146c40588ef0a26 0x203c40988090a32 0x1c8424c85f6954f 0xbec34744998e0a) (w 0xd1c477863b1016 0xbd407080e3069e 0x1afc21c843b0902 0x1ff44038809126e)))) (q (q (q (w 0x12642f84aad8f96 0x37c0a744998e42 0x24dc556843b0212 0x1eac3fc8aa70932) (w 0x2054306880d09c6 0x113c40984170102 0x20041f983ad0ed6 0x202417986fb08ca)) (q (w 0x203c1e880371022 0x1b5c26b842d079e 0xa9c16940818ff6 0x235453e8a9487a3) (w 0x34123442d9026 0x1e2c0fa823304b6 0xa0454a82d705a6 0x20242f885f50a32))) (q (q (w 0x16ba53ec7fb006e 0x202c3c584dd0476 0x204416b859d152a 0x10f23c5c7fb006e) (w 0x22247ac39d11ea 0x9c40a78909023a 0xbf440585170356 0x1c4c3c588f505ea)) (q (w 0x29f43908957126e 0x1fec3fc842d07ba 0x17141d688010f56 0x1ffc40980371022) (w 0x47408d87cc87bb 0xc4424787ab085b 0xf3c46a88ef0742 0x2034271881507ba))))))) (q (q (q (q (q (q (w 0x20440186150c1e 0x204c36b84d7075a 0x108422780371022 0x202417986fb08ca) (w 0x15942c84081950e 0x1bee2be85a087bb 0x1cba3c5c5c30c09 0x1b5c40482f308de)) (q (w 0xa4430446d78102 0x23561f989228e5f 0x251247ac65d144d 0x1aac1fe49459012) (w 0x29f62b2861c8d57 0x2a9e17a83e9088d 0x2054556c60d1019 0x111c0618412955f))) (q (q (w 0x29a44094ab18896 0x2ace26f85ae94d3 0x2ad630684e30a21 0x16821fec6ad07f9) (w 0x169255bc5a3066a 0x18444084ab9846a 0x2af60bc85069577 0xe6401d80110c75)) (q (w 0x183c401463b873a 0xffc31d86ae957f 0xffe21c843d0166 0x2512357c6131021) (w 0x56c3b54ac18566 0x16b405b83fa9587 0xec1a940b78b5e 0x1ac21a9c39d0732)))) (q (q (q (w 0xde42bb43fb81e6 0x15de28d85910b2e 0x1bc2358c2f50895 0x244426246f18c7a) (w 0x171453e49118c42 0x2b16561878c94fb 0x2b1e28b832f0a25 0x9e2189c3130895)) (q (w 0x28a426b4ac9818a 0x2b3617e84389597 0x2032567c6710331 0x202a568c6110aca) (w 0xcac5584ad391b6 0xc2c5584ad585d2 0x14bc3d44ad785d2 0x1bbc295452f85ce))) (q (q (w 0x2b6614882d08ddf 0x129c1578a7f098d 0x9f412c824695b7 0x1a45544add84fe) (w 0xbca554c1550896 0xc4a56fc46d08ce 0x10bc508431381e6 0x10a41c388c495c3)) (q (w 0x17841468602870f 0xba419a8a10918b 0x2b96146860495c7 0x1b5a573c2690bcd) (w 0x179a574c2e905da 0xfe2575c53d0322 0x248423f43f987e2 0xeb42d24921898a))))) (q (q (q (q (w 0x2b361f98acc95db 0x14ba572c5db15c9 0x28fc263452f8666 0x2bc6176847295df) (w 0x2b4a1eec3b307b9 0x1382569c2f505fa 0x19c431b46858d0a 0xcfc34a4af389c2)) (q (w 0x24dc35f843908f6 0x2bd618685108d2b 0x2bde1d2832d14f1 0x2be6452869706a1) (w 0x1d2a57dca3f0b29 0xc1c5584afd82ba 0xad44a24aff85d2 0xfcc34a4b018572))) (q (q (w 0x19ec38e85d28d2b 0xe061c089fa8ba7 0xe9a581c5190a29 0x3ac2244b0586c6) (w 0xe0c2cf4b07881a 0xf1e1e389ba9613 0x5424ddc2331289 0x1ea2585c3ab0096)) (q (w 0x184c3088737065e 0x10f2586c3cd05ce 0x28fc2644b0f85ea 0x264423b4b118b22) (w 0x2fc52c4b138666 0xce44774b15818e 0x237426448ef8a22 0x2c5e321859091bb)))) (q (q (q (w 0x10ea58cca3f0b2d 0xfcc21c4b1b87e6 0x2c7e073814e963b 0x11ee23d895d087d) (w 0x1b1c590c11108f9 0x2c9658082d29647 0x12da593c42f05e5 0x2ca626c84d708e2)) (q (w 0x26ea595c60b1021 0x158430b49bb845e 0x2cbe1e28a0e965b 0x2cb2598c6131421) (w 0x170408e804b0092 0xbb421081510b16 0x39c3e6847300de 0x9e428581ab0e3e))) (q (q (w 0x96c3d587f904ee 0x7d429e894514a2 0xce416b82d30392 0xa92037c5f90bfe) (w 0x19cc2d5834b02f6 0x44431b847d08fe 0x1d2c3c685cd042e 0x124c0b381630c42)) (q (w 0x184440188110f56 0x164440681e70c2a 0x190c4a083dd0b2e 0x1b4c36786470d7e) (w 0xecc26486d90d9a 0x6ae0ab87cb100e 0xd5c13e892b0d65 0x20043fc8adf0e3e)))))) (q (q (q (q (q (w 0x203430888110d2a 0x1b3c4a086230aca 0x202424984c50d9a 0x17fc19c844f101e) (w 0x1e341e18ada8b17 0x15940b381630e96 0x55c30a880d0f56 0xa9c10982d09257)) (q (w 0x190c1d981ab0b2e 0x200c24984c50da6 0x1e320d5c1571256 0x186c3a589bd02da) (w 0x84c2cb85930786 0xd42528c2a705a2 0x11fc098869b00a2 0x1e3410b81110c7a))) (q (q (w 0x17340b381630e96 0x203430888110f56 0x15942b8856f0b2e 0x162c3118621075a) (w 0x25040d587ff14a2 0x1b3c33086bf0c86 0x131436c86cd0da6 0x201c49588030926)) (q (w 0x1464227880f0f96 0x1eaa0d5c1570bfe 0x29fc262458b82c6 0x6ac03745cd894e) (w 0x2032037c805102a 0x15942e281ab9576 0x1b3c4a086230c42 0x162c3c684a7098a)))) (q (q (q (w 0xb5c1688157054e 0x204c2a081c9039a 0x113c4028815101e 0x26f2037c06f0672) (w 0x179a4dec6030b86 0x64c3018a518856 0xb4c168816d046e 0x25044de881494ff)) (q (w 0x1e3425384c50d9e 0x55c227881514fe 0x129c4de4a7f85a6 0x25043d581630f1a) (w 0x8c43a58a3d0d9e 0x113c40a880f14fe 0x29fe169815705a2 0x2bee1e18afb1479))) (q (q (w 0x1d2c118822d1289 0x1844406856515f6 0x203c53f86030bb6 0xb44109844f102a) (w 0x1bc40282d302ae 0x2cb6134860294ff 0x9dc13e80e7048d 0x26f2599c7ab0ff2)) (q (w 0x129c26286cf1282 0x20540ab858b0f1a 0x25140df8b32937b 0x26f416b81f51667) (w 0x24424decb2d089e 0x162c3c68b35894e 0x244259bc2a702ae 0x252a488c4a702ba))))) (q (q (q (q (w 0x5440e5880d15a6 0x1c0c08a815f0aca 0x3b440087cd0ed6 0x25b413e871f01be) (w 0xf0c488878d0ff2 0x6fc11887ab0e96 0xb5c10981f5128a 0x26f430185c3166e)) (q (w 0x203c53f82a7165a 0x1bc2278805102a 0x18fc367406f954a 0x162c3c684a7098a) (w 0x2aea4dec1570c7f 0x113c4dec9bd0b8a 0x173c158892894ff 0x188c1dc83bd0a52))) (q (q (w 0x25042ca85930c3a 0x131436986cf0c86 0x1e344a284a70492 0x1d2c118816d045a) (w 0x1f2c3fe880715f6 0x2032158c1570426 0xac430ec56514fe 0x113c40282d105a6)) (q (w 0xacc59942b19026 0x2b0c2624a7f83ea 0x1884561c73d123e 0x171453f878d094e) (w 0x113c30882a71022 0x146c3444a7f85ae 0x1d2c5318afa8d13 0x84c15989450462)))) (q (q (q (w 0x296c54e4a6383ea 0xea40a881530622 0x1ffc3a587ab00ea 0xeb41d983c31016) (w 0x190c2c985950a36 0x1e3425386230e76 0x29fc406856514c6 0xa9c22782d70426)) (q (w 0x250430e862280eb 0x1e3425384c50d9e 0xa9c03a81570b16 0x204c22788050562) (w 0x55c2e2863e80eb 0x14c4142876a8563 0x1d4407461d877a 0x18fe14587f880eb))) (q (q (w 0x8b43a588d70ed5 0x113c531c63f128a 0x1cac48f82d5038e 0xa0422785c50bea) (w 0x6640e9854c94ff 0x229434786710c7a 0x149c1dc85d10b9e 0x164c2ca85f50a52)) (q (w 0x1b444c9864311a6 0x1ff440386cd0da6 0x66648185650f96 0x113c308880d14c6) (w 0xb540e382130502 0x1fe20e9ca7f1022 0x98415b8945051e 0x298e2e286408773))))))))) (q (q (q (q (q (q (q (q (w 0x20342b28ac30c45 0x29fe53188110c22 0xa9c1dc878d094e 0x74e140844f03a6) (w 0xabc3114a9d8b16 0x149c2e885cf0a62 0x234c2fb85f50a52 0x131436786d11282)) (q (w 0x55c54e878d094e 0x1f2c3fe880703a6 0x17da0e9c281089e 0x1d22c7c6230b1e) (w 0x203c037881303a6 0x1502037c805102a 0x14c203ac3390392 0x17da0e9c5d10b9e))) (q (q (w 0x201c2cb85930c3a 0x2aca30ec7cb0ffa 0x229429886710496 0x127c25185270aca) (w 0x17d42f888e30c3e 0x1b3438985c50c42 0x1b4446986cf1282 0x127e21084768497)) (q (w 0x14a42fb81b70c39 0x187614285f68947 0x149c2cb4a9d8a52 0x128c0e943bd877a) (w 0x204c2e885cf077a 0x188431185c30c0a 0x1b44321894111a6 0x1ff440386d30d9e)))) (q (q (q (w 0xa9c16b82130f96 0xacc56243bd85a6 0xf0c3a58231128a 0x7d41de84c50986) (w 0x123a1dec2d305ae 0x1fbc02380db084e 0x53c58f801d0f9a 0x1eac52f81170ff2)) (q (w 0x129c401878d0566 0x2512213c4910926 0x7d43028269143a 0xef453482d305ae) (w 0xef640782d3084e 0x1d2c1e18a190b2d 0x1b4c32187ab02ce 0xb441098157098a))) (q (q (w 0x128c4de88128947 0x1d2c57d8565101a 0xb4410987ab02ce 0x1bc1de8157101e) (w 0x2042251c815100a 0x181440982b115a2 0xa9c59b86230b86 0x131436789410946)) (q (w 0x1bc1de8157101e 0x165a158c815100a 0x1b4c30486430a32 0x59c3a583c3098e) (w 0x29a410981570f56 0x1e2c31044a385a2 0x1d2c0b387aa8f17 0x1cf448f84c70786))))) (q (q (q (q (w 0x128c15381570f16 0xef440782b114d2 0xac640a880500de 0xac4249892b1005) (w 0x201440a880f077a 0x664406406f80de 0x17d42e288110c22 0x25120ccc6d111a6)) (q (w 0xf0c3a5822d0c7e 0x2a9440981990986 0xa0416a8213038e 0x2504469858e8563) (w 0x66636786d10332 0x1e345528a7f1025 0xa0415882a70772 0x7dc05082368563))) (q (q (w 0x1eac08b8a5f0282 0x200c3c682d5038e 0x124424984a7084e 0x29a2050c80f0562) (w 0x29ca050c0a1154a 0x203c26281990b16 0x204c0ab8281102a 0x201403780a1154a)) (q (w 0x162c3c64117902a 0x1bc0508117094e 0x204a050c815100a 0x1dac0508461154a) (w 0x602037c80500de 0x1db2050c0230186 0x2940bb411788aa 0xac608987d08333)))) (q (q (q (w 0x11643b643b98086 0x5940a743bd905e 0x128e0af876c884f 0x60a2c5c9570739) (w 0x56c3b6458f8092 0x149c29485308c7f 0xac608a82b08f17 0x1f423e6c35711a1)) (q (w 0x2346412800d0016 0x1d32495c60b1569 0x184c39b49bd876a 0x287624a8a5c9433) (w 0x2082534c00711a1 0x3a43e84a738992 0x84253fc44d01de 0x130a559c9cb035e))) (q (q (w 0xfcc4af4ac38926 0x12743c7495f963a 0x27ce21489f295a3 0x2b4e10789b70421) (w 0x168a599c1df0415 0x234c2f84b378aae 0x2cee04283a89673 0x20aa0b7c42102dd)) (q (w 0x1cc45664b3d8b42 0x257421c473185fa 0x25641cd495d8902 0x132419486d092b3) (w 0x29a259fc03102be 0xacc4684a69904a 0xacc16948d1856e 0xadc1598a689683)))))) (q (q (q (q (q (w 0x17dc47385049687 0x5125a2c51b11cf 0x6ba0a0c1410176 0x129c3c74b47838a) (w 0x2d260ab8163098e 0x20825a5c1a10415 0x3da5a6c74d076a 0x1cc4de4b4f8012)) (q (w 0x11d24dec7f9122a 0x14be214852f0b12 0x162641583b70e99 0x2d4605f8a5b0fa1) (w 0x1e3c30589dd1061 0x206c1d583110562 0x11fc416833f0692 0x24dc35f89411636))) (q (q (w 0x45c26186cd0d9e 0xc460a8810901be 0x1b0c35b81171635 0x184441683f308fa) (w 0x42406f83111052 0x19cc0bd411782a2 0x16ac0ce82a50dfa 0x18840f5837b0072)) (q (w 0x2504098847f0c46 0x1b3c33086470d7e 0x297426286d90d9a 0x20b431f82af0222) (w 0x20c430a881f0c22 0x139a0bdc8290c1a 0xdcc2c8419d884a 0x1ba435383af0732)))) (q (q (q (w 0x842188c8c90e0a 0xabc3c343af8336 0xe1c021848e89cf 0xe1e1b083a50756) (w 0x286a31fcae10c01 0x16b2339ca1115d6 0x198c34c46fd8e2a 0x1a662b185948cc7)) (q (w 0x28622380a10895 0x1c5628b861509c5 0x2776060801d0309 0x286e0c7821f0979) (w 0xf7a570c59d0419 0x8a42d28aeb91f2 0x281e0748a0696a7 0x6125aac61515a5))) (q (q (w 0x63c0ef4b578182 0x2d665698ab3035e 0x2d62246c48d1259 0xea25adcab30092) (w 0x5da4cec92d133a 0xb340bb4b5d8522 0x243e48783a896bf 0xc3e1878a0d125a)) (q (w 0x254a5b0c30d1565 0x8540c44b6381d2 0x27ac25386ca96cb 0xdac24746cb855e) (w 0x2da60d28ad296cf 0x8425b5c1a704f9 0xc3a5b6c1830302 0x2d72187c08501de))))) (q (q (q (q (w 0xe1400d84770152 0xdb44db827905da 0xc1c1d0855f16b2 0x6bc186892c870b) (w 0x83c10681c1009a 0x1ec5854b59810a 0x28241c183a680f7 0x189c1624905920a)) (q (w 0x2c2e28d88869413 0x15f42cd88f305a9 0x4744d843cb8796 0x9f414582468b37) (w 0x91c13c49b184fe 0x170c133859296bb 0x99e30486050a32 0x15825b7c9891145))) (q (q (w 0x6f25b8c61109d2 0x243c52c41bd805e 0x2682487c30d13e2 0x154216fc2df09da) (w 0xcbc22544ed867e 0x27e456e4b738672 0x1b8a5bac6130916 0x2dde28385510dea)) (q (w 0x1134224802113c5 0x2de62e4892893c7 0x8600f80210a2d 0x2dee07680e71225) (w 0x21f25a7c003169d 0x185430788750d96 0x2df65bd81548d97 0x9f413b80ed16ad)))) (q (q (q (w 0x1c96392861e96ff 0x6440c781bf1371 0x9e413b80ed035a 0xf361e683189373) (w 0x2e062e284610c81 0x135a2adc55b06d9 0x239453e4b838702 0x2e16197831891cb)) (q (w 0x48c597842f0c09 0x2d3c4b88318970f 0x54c001807b0092 0x13443044b8982a2) (w 0x14402989a09717 0x434067812e971b 0x2e3e17e839c821b 0x165a5c8c3b30ea1))) (q (q (w 0xecc5884b93876e 0xecc4ac84c89623 0x136409b84be92b3 0xcd4303413789a6) (w 0x2a2423f46078666 0x1a5cbc495172b 0x1d225ccc2210436 0xe6a5cdc2210436)) (q (w 0xedc36dc47f0db6 0x6041054b9d8692 0x2e7e00580070306 0x834105804314c1) (w 0x2e861f98a5c94c3 0x104a5cfc00d173d 0x1a025d1c4850846 0x343de80070016))))))) (q (q (q (q (q (q (w 0x1f9c4ed4ba58f7a 0x1c942f947e78692 0x2c00687d48e4b 0x29825d3c83f000e) (w 0x146c3924ba9843e 0x1fc3ea47258aca 0x16941c486f29757 0xed45cb4bad8b42)) (q (w 0x1e45d54baf8692 0x75c03f81829757 0x2ec610f820b041e 0x53c0a980c71755) (w 0x2ed60888bae9767 0x270c5dbc0850359 0x7c5db4bb982a6 0x205c0d387fa976f))) (q (q (w 0xed41a48a9e9777 0x20d404287fa953f 0x9fc12284e2977b 0x205c3fd8bab0a2e) (w 0x2f065638314977f 0x71c5e1c1c10415 0x2f1e4648502978b 0x2f045df4bc989ba)) (q (w 0x23ac3624bcb9082 0x2f36062827e91d7 0x2f3e10881d915a5 0x286a535ca6b0739) (w 0xfa452e4bd18b06 0x71c0e0820897a7 0xed41e1886297ab 0x124c24a87a497af)))) (q (q (q (w 0x2f6e577859697b3 0x2f760ca857d0979 0x2eea1fdc3fb13c5 0x27bc0f781ed05aa) (w 0x9fc0a4820703ba 0x2f7e078894d018a 0x24242d0860d00dd 0x7b40f98bbb0a1a)) (q (w 0x11340ee81e113de 0x31413f8bdf018e 0x27fa0f0c0f1129a 0x11dc1c28be19322) (w 0x7041488909097a 0x69c18b820102a6 0x65419680f104fe 0x11ac14d438583e6))) (q (q (w 0x7041c28be382ee 0x64c078827f02a6 0xa6c1e48ade870b 0x7c41c281670152) (w 0x6c0e08193032a 0x69c18b820102a6 0xe1619680f104fe 0xeb41e988df1089)) (q (w 0x2b7c41d80a91092 0x1dbc41f884100ca 0x55c0b387cd02d2 0x13441ab89fe8793) (w 0x11240bb883f13be 0xbc423b47cd81e2 0xa441458909173e 0xe140ef83c90f9a))))) (q (q (q (q (w 0x7840d38201062e 0xcb408d81130502 0x31c226801b0892 0x9fc0e08bdf02a6) (w 0x786078894d018a 0x2d7c4ef84651209 0x112419683170456 0x2d144224385889a)) (q (w 0x2e9c1468849070a 0x44c1408841107e 0x112422781c10336 0x69c063844d05ea) (w 0x54c16680c504fe 0x8745f1438581e2 0x83416683850326 0x31413f81c10226))) (q (q (w 0x7844a680c70892 0x13220f0c0f102a6 0x2ab21c2ca3d1722 0x1ffc3a5806f175e) (w 0x20141e4c8030f1a 0x11dc17683df0b4a 0xa4448482cd02ce 0x27bc5dd8b150a1a)) (q (w 0x4240a9815703c2 0x31413f811b0226 0x31c2268449065a 0x2220f0c0f1129a) (w 0x2eda3e6c9e3034e 0x1694407490594b2 0x255c1ce83ad0766 0x1ffc24a84c50d9a)))) (q (q (q (w 0x2b1403488030f1a 0x11dc178800d045a 0x2ba58ac44f0982 0x20411683d700ba) (w 0x13ac58a8805128a 0x46c08982910516 0x6c17a8449065a 0x278c0d387cd0292)) (q (w 0x9fc0f081c1120a 0x2534063844d018a 0x24144f18bbb01e2 0x31c13f81c103c2) (w 0x176078894d018a 0x2060788bbb13dd 0x210c42583490fd5 0xe4c2b18a570c16))) (q (q (w 0x10843c884d1099a 0x104c50e883b1416 0xfa40ab844f0842 0x2be41c8791107e) (w 0x2e9a09bc60b026d 0x87442481e1851a 0x5dc50e80a908c2 0xcac20981371076)) (q (w 0x6c18b82e705d2 0x1e4441c80af0896 0x2408488350ede 0x47401f81150096) (w 0x174021815302ae 0x69c4f283e90382 0x6e078826d0102 0x65414d8a8d0245)))))) (q (q (q (q (q (w 0xf3c22482390326 0x2984052817709a2 0x69c00d8a5b118e 0x12c02480090102) (w 0x1740218153022a 0x6e13681c101e2 0xf7c5d4830d13dd 0xbc417689910016)) (q (w 0xf92040c0490012 0x6b2057c9f115d6 0x112c27580af041a 0x2be47d849f11f6) (w 0x1e5409bc51b1621 0xbc63d1879f0f42 0x216444281371105 0x4de1788a1d110e))) (q (q (w 0x20144018a1d0f19 0x454084844f041a 0xfa40a98157023a 0xe4e07880430092) (w 0x20144f885a50791 0x55c08483c993de 0x13ac0a981671212 0x219a24fc0f10896)) (q (w 0x1414263851b0766 0x1b1435f86e70d9a 0x11843b244cd88fa 0x125426649058f46) (w 0xe4c106849e899b 0x4540258049015e 0xa4413681c1023a 0x6c0b382cd1212)))) (q (q (q (w 0x3c402e804302a6 0x69c4ff89e4815f 0x2041e4839381e2 0x113419684eb08ee) (w 0xb340b380af0892 0x6c148828b1212 0x12c08481c104da 0x54c0ab811d022a)) (q (w 0x6e078805d0086 0x1d2c040cbaf1019 0x1844401878d0ffe 0x20140a981570212) (w 0x6c56e811d022a 0x54c3fd81670012 0x2be078805d0086 0x296c40a83ad15b5))) (q (q (w 0x158c265880f0b06 0x202c0ff849508c2 0x200c3c6876b0e96 0x2bc4f889451026) (w 0x59c1648909100a 0x1fec148828f059a 0x45402580490502 0x54c0ab811d007e)) (q (w 0x9fc12c805d0086 0x6c10880f10036 0x6e02e80430092 0x134c30086251421) (w 0x112c18b8ad516e6 0x17614d817717c6 0x14fa057c3b711bd 0x28a42d243c996e6))))) (q (q (q (q (w 0x132e0178b8c893f 0x210a4adc3b512b5 0x141c42584dd0c1a 0x211c41c88410926) (w 0x2c2c2824a8d82c6 0x241446688cf092a 0x2a340bb82910b4a 0x255c4f686cd098e)) (q (w 0xed44ad8aa90d46 0x53c0ab867700d2 0x112c17a840b160e 0x1124064827f0336) (w 0x1b9455448cd81e2 0x224c28d83b70a0a 0x20ec14885a5112e 0x112c17a88cd111e))) (q (q (w 0x1124064827f0336 0x237c43148cd81e2 0xa442d28bd710ce 0x20d43b8885f1266) (w 0x55c33b8281119a 0x1332466c0f1029e 0x16943a2875d0222 0x1d543ad81630522)) (q (w 0x2dcc466874f0eae 0x69c102831715aa 0x32417a827f0336 0x112c58383e90816) (w 0x1cc0a781570892 0x19dc03c894d010a 0x44450e44cd81e2 0xfa42058755119b)))) (q (q (q (w 0xdac2478616920b 0x10ac214836b8c5e 0x9140f981d905da 0xcb413f820b08ee) (w 0x34482844d0f9a 0xa3c16682c90e8a 0x1d640b182910516 0x53c0ab874f0eae)) (q (w 0x1e44a6808500e6 0x133422780f10cee 0x7641b549058036 0x82c176842903e6) (w 0xb2427d8477001a 0x2174148828f059a 0xbd4196895b106a 0x96412280c9089a))) (q (q (w 0x113c0ab81a704fe 0x220c057877486d7 0x4444438931110a 0x7fc2b1813705e2) (w 0xb242d28061001a 0x55c14081630516 0x2bc4c58844826f 0x1dbc41a88411092)) (q (w 0x236417382eb026e 0x55c14084770792 0x102c1f4844f029e 0x32413f81c1080a) (w 0x4de078867713c6 0x256430b833f0b01 0x2954179884500be 0x5dc41f8835174e)))))))) (q (q (q (q (q (q (q (w 0xa4414685ff08da 0x7041038205026e 0x32405e84e904fe 0x278c205840d080a) (w 0x53c0ab806906d6 0x1e4042807301e2 0x265a02fc44f0cee 0x7fc4498563076e)) (q (w 0xb9c10380610b4a 0x32423b88d904fe 0xa044f183c9080a 0xa4444b885b089e) (w 0xa3c446828b001a 0xbb41ef85a280c3 0x144c23b8541017b 0x76422684e3065a))) (q (q (w 0x82c12280c903e6 0x3403081a704fe 0xa2c14782cd0592 0x223441d81630522) (w 0x53c266890500be 0x1e44a6808500e6 0x17e078801b0cee 0x2d2c289855d03bd)) (q (w 0xa6c0c781c7039a 0x1860d3827f04b2 0xbe424b849d0aed 0xe6c1ce847d0692) (w 0x1ca44ab86bf0c86 0xedc28d85f70e42 0x8141e4849f108a 0x20e413f81110382)))) (q (q (q (w 0x21041f4840b0192 0x11ac424806113c6 0x1a4140844f08ca 0x20f4419883f00f2) (w 0x1cc3a78085106a 0x5940b587910cee 0x141209bc0f1029e 0x11f428d86c50dce)) (q (w 0x134c24f8491108a 0x172178c111107e 0x2dcc1788849051a 0x814420831715aa) (w 0x9fc0cd81c1034e 0x101406482f51072 0x112c58383e90816 0x20fc3c881370892))) (q (q (w 0x253402f816502d6 0x19dc039808500f2 0x176078801b029e 0x1dac40284611199) (w 0x17e40988030f1a 0x17a09bc46112b5 0x32412382f18812 0x4dc4a5436b87d2)) (q (w 0x204c3b5874b100a 0xdac4f7830d0112 0x3c4224844b05ea 0xfa402f413780d2) (w 0xdae4c28a590816 0x2a741a189a316f1 0x1024407880d1022 0x17c2c1857f0642))))) (q (q (q (q (w 0x20541cd85f70bea 0x2b6c4ab88d307d2 0x158c36686d1089a 0x256c0ff84c905ea) (w 0x1ffc01e8045076a 0x201c03482810112 0x1e3440987cb0ffa 0x78c402874b0ed6)) (q (w 0x2261e188de807b 0x11341d185a5101e 0x27bc1e4880b0192 0x201401e898506d6) (w 0x2514409876b0e96 0xa2c14880f10502 0xb2409b844f051e 0xa2c0b582cd02ce))) (q (q (w 0x1743fd81630522 0x6c33b814f02ae 0x96413f401b81e2 0xf63fd829b034a) (w 0x1fec02ec07f041d 0x4de14781c70382 0x492178c3e905e1 0x28341fd815516ea)) (q (w 0x5ac166805d05e2 0x26c4001815702c6 0x140788137007a 0x57c044405d8036) (w 0x202c402880f06d7 0x1016409876b0e96 0x270c0a985bf07f5 0x1413f89b100ba)))) (q (q (q (w 0x3c400d8137007a 0x58c245805e80bb 0x54c48483e902ae 0x69400f89f902aa) (w 0x4dc078803d00ba 0x2f3c5d3405d8036 0xa343fd81a500fe 0xc09b805d0522)) (q (w 0x27340aa401b8036 0x1fc48c405d80f2 0x54c166820e80bf 0x3bc00d805f102e) (w 0x86c10481d70fa2 0xa5414b805f14d2 0x2f3a1fdc01b102e 0x16f4065440d8012))) (q (q (w 0x17fc28980dd09c6 0x1422489e508ce 0x208454f874c88cf 0x1e3a23bc8291036) (w 0x207c23b8821092a 0x2140a484670816 0x59c0b5840d00d2 0x7bc16a815702c6)) (q (w 0x205c14a821b03b2 0x82c1fd80e90036 0xa5414b8a690436 0x256a1fdc01b102e) (w 0x1124226844f05ea 0x44424a8a8a881b 0x10341f4840b103e 0x5ac3c78821137a)))))) (q (q (q (q (q (w 0x3a440b815702c6 0x2082233c91500d2 0x11240ac846b081a 0x53c1dc80c70f1e) (w 0x1cc48a874d08ce 0x14074820d00d2 0x103402f820c881b 0x29a410d876d081b)) (q (w 0x6c40b8295052e 0x554245812488ef 0x13360c1802313f2 0x243c27dcbb51035) (w 0x3a450381af103e 0x1d3441084cd000a 0x58c0b3816b0f1e 0x7bc41482d502ae))) (q (q (w 0x11dc0eb820703b2 0xa5c4128a690436 0xfec00d8817052a 0x24ac41843fb954a) (w 0x17d454e852703a6 0x190c39585950b2e 0xdbc51386590cb6 0x113c22180751416)) (q (w 0x1f3c4118819104a 0x20ac10980df105e 0x2b5c30584be88ef 0x28ac26c83e105d2) (w 0xedc3c7847709aa 0x11de3a6882b1036 0x235c1a088f50db1 0x11dc4108461172e)))) (q (q (q (w 0x6bc4f8881b076e 0x20bc3e788231032 0x1d340ac882b01be 0x8a411382110f1e) (w 0x12c5ea820d103e 0x1f4401a8049023a 0x3a407781090562 0x205c140815302a2)) (q (w 0x6c3fc83fb0eda 0x2a740168b8c88ef 0x194c469809b013a 0x113c1ce86a90d46) (w 0xedc53f844905ea 0xb5410982291056 0x206440b824904c2 0xfec41787cf1046))) (q (q (w 0x2c448a807900d2 0xee43c78159018e 0x1fc48d80e9029e 0x11dc039874d0eda) (w 0x1682266c01b0ff2 0x18340ef45778af2 0x88416a82c51786 0x53c1dc84cd0532)) (q (w 0x1fc48d807901d2 0xfec4cd881708ee 0x8321dcc01b0ff2 0x119c48d447780fe) (w 0xb3423b820d099b 0xee440b81670e9a 0x1d3223bc01b0ff2 0x133640b8167099a))))) (q (q (q (q (w 0x20b415784a71701 0x15fe30786131062 0x188c2b1878b1679 0x208c40c82af0ba2) (w 0x13ea2c0c5190f9e 0x77c414800316b2 0x106c2c088310c1a 0x250446985f70bea)) (q (w 0x287426286cf0da2 0x15fc40f8111092a 0x58c3c782cd1336 0x1d340b5882108c2) (w 0xee40ab881702ce 0x1db41fd882f0ff2 0xee623b82810036 0x82c03f81c1035d))) (q (q (w 0x19ec5b243fb841a 0x150403a8a3288ef 0xa6413082d50452 0x1240ef4075839a) (w 0x1cc03c800e89f7 0x704107457f80fe 0x3bc03f81548b03 0x1b164eb86c48cb7)) (q (w 0x2012466c4931061 0x200c3ff878d0102 0x104c3a040818e96 0x11f23a0c2e705da) (w 0x129c44448d9939e 0x22ba3cccbd90f32 0x17142e487f50a46 0x22445547f589de)))) (q (q (q (w 0x1fd43c088b10ebe 0x22614085f70bea 0x11fa3fac56b144d 0x10a425f46c58d8a) (w 0x23d6301882e9113 0x1c3c1ce83210b2d 0x274326865112ae 0xcc2326c3b70062)) (q (w 0x18a1a0c34b0682 0x4fe09d813f071e 0x153e1a483b70a9d 0x194617382e9097d) (w 0x1c2a482c3b71089 0x1944518470b8f32 0x243e14b82d68f33 0x235c2e7878b1631))) (q (q (w 0x5641e1891115f6 0x113c24888e49233 0x23962e284d909ae 0xf5e1eb83db05e5) (w 0x180c30283390d65 0xba4359860887b7 0x246e1ed85e70856 0xf8e1f182e707c9)) (q (w 0x23821f2c4610ecd 0x131a495c7b508a6 0x1140ef49318766 0x7040c78bc5041e) (w 0x5cc26c4997838e 0x10e449c83989347 0x270e1f987b49273 0x1ed24e6ca2909a5))))))) (q (q (q (q (q (w 0x2a0c3d649cf888e 0xa543d749d78a72 0x275c5d285e10c0a 0x1ebc15a895093af) (w 0x17fc5d289e38f56 0x5d24ebc9d70a72 0xa2c4f149ef87a6 0x188c3e44a078f5a)) (q (w 0x28ce2b182a70c52 0x9f403e808316ad 0x69c52ac20f04ee 0x1ecc3d787ad0522) (w 0x134a52cc7ab0692 0x48c53c8af70ca2 0x170407581750bb2 0x1dc34082450196))) (q (q (w 0x249a545c7bd00fa 0x250c1d6831908d6 0xeac4e483a7118e 0x2c8406683e91516) (w 0x198435f891f025e 0x44439f87330e7a 0x55c09484790242 0xf3c4f74927834a)) (q (w 0x28cc4ed87c30b46 0xd243d98a55124e 0x12741578129067e 0x70c30c84790c2e) (w 0xb5c16887ab0a86 0x1ee2493c7af0522 0x170c5cb860509a2 0x1ccc2d18621075a)))) (q (q (q (w 0x158c2b286bf0f86 0x55c49387eb08fe 0xabc3d7829105ae 0x19ca493c49d0222) (w 0xb443d746739452 0x19cc2f185fb058a 0x63c3de86190bf2 0x4a419a853d0392)) (q (w 0x177c3e483cf13df 0x2a2e3de81230bb2 0x2a2c3c381710f5d 0x17ec3de8b8709aa) (w 0x25543c34a8b8bf2 0x177c3e4846f13de 0x1402237ca8b0bb2 0x1f044c0869d0dca))) (q (q (w 0x1bf428046e585fa 0x15840ec87aa8dfb 0x11bc29c8599174a 0x1834339446f8bc6) (w 0x1ef41cc833f08de 0x1ecc2fc8335075a 0x1eb2237c4e91516 0x10fc11d80df04f6)) (q (w 0x9ee0cd83f30b62 0x104c5588005062d 0x14122ccca65084a 0x269c35b89ed04f6) (w 0x1b9213dc6a10d46 0x1ed417e827b08de 0x170c1d687c50b32 0xcd42fd851908f2))))) (q (w 0x2a2c3d987bf0bf2 0x73419c854084f7 0x56c3b3446f8bfe 0x186416a891d0f0e) (w 0x50c27345998f5e 0x19ce13c87ac8287 0xeb426b817109cd 0x4e78922))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,130868802688602808906743815),(11,62871522110316105037914252),(12,13423141001),(13,118209916625055),(16,127008760782983),(27,133605763907758),(30,74960485199097860952604807),(46,788221204926480523),(47,819751350120366223),(48,614088082036014352037395480714),(55,1135039062526664878),(58,614088687716445298113813799072),(61,932353985255563403),(64,4746638510286148740834576698703898),(68,2305061884357440492533321439306145079800683608791708958752),(72,1040449725315334227),(80,972895730300936330),(87,2454451367624149496481904544915473),(91,916177787583101432530488442964),(94,596758433824011280628315455632),(134,703177750965524787600633831443),(139,2575983822581190608774887771060867660853731408),(144,119857371906203),(145,1026944424327389391),(155,833266547720183943),(158,1540347076943732758),(159,465517444485211665817465389194),(160,8117414157133615882380),(161,544750442628953971534915936317),(183,981904030141407383),(188,161630893957126),(189,55010257340573031378649117),(190,34458075442046894512341010),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,14905419600110310195234),(197,95117554827398),(198,99515601338502),(204,8265082702908995412124),(206,1117027414004359348),(213,11677876330),(214,1035923583082487942),(215,1035927981128999046),(222,1052280467530134745602920226833),(225,15705358563),(229,29319698144468883111936022),(233,20771641895413477735266988153133924386),(234,13724936101522781667380),(238,95669055742090),(239,128654404575370),(240,9187343341552919740584),(287,69823878667341090608521391),(291,133052988022930),(293,3936251688831021646868734085245998621891297314),(299,130870499888155476302905364),(307,616559428347343398083389521968),(317,5050926655077125077272603242250331),(341,1711436585998581813),(344,819742553893200006),(350,1067481768574460076),(365,2028466290842674116885172300431366),(367,245127845437653925773738852358),(370,14794739153262386675778),(376,614091709994199940024247746592),(386,12027736550504451858438),(391,8412683685342639022215),(392,13245271208861257801798),(393,1040450275608289415),(404,127243279833567804797796360),(408,2028466291749516060052333485178886),(416,2028466291749516073564784185065478),(424,12175328513094859710474),(425,827043686533867342118183862342),(426,69521315265630145689002184),(437,36574175471427282584936465),(446,129661279064764051601571852),(448,1026942225639629000),(450,106393072833226210968010784),(451,68916852369334729495330955),(454,130307229155533),(457,4361238062473204929685562686955654),(471,96218677100583),(476,14429921439),(478,136351656386647),(483,1085492868750647503),(484,9150634525731381903510),(485,623993417325554898408658174108),(486,72846267097940547285344390),(488,106115221422141),(491,1026944424327389329),(493,75264635363109006095089831),(494,111225787599529900205940815),(497,1080987069898670224),(498,86869539561561),(508,2332724719933924086383570313297926),(509,69520060742900351029821599),(510,14757908716609799348242),(511,3813882065134267505692918882532686877061300258),(514,74962256289213460692205624),(518,616559126042331235801275555865),(520,1103514963975757970),(527,126034796753829742013726740),(531,1013397337870123158),(534,986383986577334406),(563,64986478144296109464477713),(567,131957033476281),(571,153824246902122092289668271055942659096593),(573,27808651550416138681237526),(582,8080606258271045804187),(588,1020120928945452853645913292880),(591,8892375604000980631728),(593,100062067957777),(603,1139536065151606984),(604,9187573029531962040467),(606,74962293209726508034556072),(613,136123913954110099019494177768791812939782),(614,7932919695348646142086),(623,194620672491619),(624,194621209395299),(625,16242262243),(627,68009198508172809807208509),(628,16242229475),(629,136355079839911),(630,1630414672719790122),(637,128654404575387),(657,20106703344301110340738612848971055138),(661,13282196222757367775272),(663,5111763977949840370287294874829008),(664,20771479616325677961960456857401491490),(666,1121523315976364201),(670,1080992019110232232),(671,1117020816129196200),(672,1117024664621220008),(679,279807093823638639888784769041),(685,1022436975872401546),(698,1058442130840871051),(699,1139543212648366256),(703,788217355763310608),(704,833262699832221838),(707,1080994218401956012),(708,1080963975791386703),(709,1860030631871299598),(711,94018647244934),(716,9334845222802984542241),(717,8265127720761850642528),(742,37782916796574629366071325),(745,2434178864865468816033824912195636),(746,74959267578856266007511130),(755,1135041812513849524),(756,64685206127272410331078795),(757,1135043461982617780),(771,1121530461661241528),(782,13872496536165005205529),(792,14351864145614343323654),(793,69521130766660912129622150),(794,14499438098204019736582),(795,14315123789751604543522),(796,14942159955973048975366),(797,8296332496021207130562548075782162),(798,15089887040847405711394),(799,76171514204269013838307544),(800,37783396497491139636985912),(801,3481969),(802,1544801200426909752),(803,3547451),(804,3121487),(805,14499591230488700059682),(806,279798327856874156190974746638),(807,3481873),(808,1135028616763613340),(809,3547409),(813,968370137823658119),(814,3547417),(815,3416349),(816,3547421),(817,12212194965348715659298),(818,129359342613637189834522644),(819,14499591248083033849922),(820,129661131472797063147208712),(821,1860035030454681622),(822,3186983),(824,3187043),(825,101167016427670),(827,968374535870169230),(828,3187015),(829,14942313105852063088706),(831,14020088512500852293692),(832,86871217619078),(833,1035908187906162790),(834,282282369181081207639739269186),(835,1089951383434608754),(836,36574286196931021798768688),(837,1080944184179867760),(838,702641815480746012),(839,15052993570294320398402),(840,1116972981198831736),(841,104579868787443079075381340),(842,1022601344229814078840305811543),(843,3187019),(844,1657454962584191024),(846,100949254004974105169363023),(847,85315250605123499506184511839931206082456947326992418),(850,3481935),(851,3514703),(853,2312442308819152052944432278290450),(855,14698266738),(856,118761685434439),(857,8855486620552901755047),(859,3449175),(861,3514711),(863,3383643),(864,3416411),(866,27808651514382943346966542),(867,3514715),(868,1715933587683737680),(869,542282418907747000173245890589),(874,29319845722928921377816598),(875,123708749971630),(877,27808651518889292021841934),(880,1661885444017373254),(883,3481959),(887,2434149150677748508063339809095720),(888,13318999609771288756258),(889,1135037413930401964),(890,3416427),(892,3481963),(893,1085496718383251629),(894,35063091988392191936053318),(895,1008872843427651671),(897,37783212016548399215509552),(901,1135030266030686301),(902,5111781311226121239412233716990152),(905,3383667),(906,1089998118115131558),(907,3039567),(911,14429831319),(914,309521584107542001946609549368),(915,824254399991963786),(919,1121523865061171383),(920,284757342233196325944452268046),(922,1878069771338743868),(923,8634058125577939419334),(928,614091407762758549366939762834),(932,8412526043962317013138),(948,80273610948632),(965,20771641885508748347590385332159676450),(972,9298172442926029996188),(980,9298244509318241714380),(998,35727262202822991638791025948517023878),(1000,100065357152390),(1002,105562915291270),(1004,927821796849270862),(1006,963869287847886934),(1008,1008886590141939808),(1009,125903880405126),(1011,309519165923766794971609792538),(1013,563009333156724765),(1015,8117288055794293702795),(1017,828762948696793235),(1018,209532293924836160822824809563602059799193903767363594),(1019,1135013221050491004),(1092,9298154428528594616476),(1106,14315123807345938333762),(1117,1094495120471548102),(1118,13429788191944845393964),(1119,12322934001327489499206),(1120,196819561537603),(1121,196819561537571),(1122,1139547610493149365),(1123,113813011112078),(1124,3383655),(1125,9150621011627119288416),(1126,1135007168165814363),(1127,1117024664016519257),(1128,7121294492848293650566),(1129,3449209),(1130,4612208499212189098013),(1131,12987016787981636935697),(1132,1661878846142169114),(1133,1094503917638443206),(1134,36574286156395326617550880),(1135,299615645461932312132019552281),(1136,36574286124865180886564896),(1137,13872496542763753201752),(1138,4564057192239613579184868365787192),(1139,36573843430029008950460454),(1140,8855473062466563088465),(1141,1562805702123634726),(1142,963836847221055574),(1143,74962256293719262833090758),(1144,71032804635589902595661994),(1145,1135011022362738844),(1146,1099005864776745080),(1147,16443138194),(1148,132506722082992),(1149,118211527385238),(1150,34156139369264188121284678),(1151,309521583996834513706021339174),(1152,1697919189174255664),(1153,309521583996834513706558095408),(1154,1080969469121650705),(1155,1085497268139057325),(1156,1013416029701980302),(1157,995401079087431770),(1158,1121528814205984944),(1159,1121502421899878560),(1160,37783211944479808718872593),(1161,963850593868234838),(1162,100066229608526),(1163,9297875165764312416380),(1164,93547158655438334500777791905990259993879792981319697),(1165,5111783787408652626005323712725159),(1166,103914453311612),(1167,3514721),(1168,29319845736440269612777498),(1169,563013731203301405),(1170,1134987379708313724),(1171,5050889499042187423410017455005725),(1172,2028448957264014187371642338213922),(1173,529886093848652072235395645472),(1174,932356186829086879),(1175,1040432131049119914),(1176,12987016787981905813536),(1177,1008893737302753358),(1178,1013426478418231374),(1179,3383639),(1180,26599578134329822517215302),(1181,26599578125322072902254606),(1182,869298093920985248),(1183,1013428677173059743),(1184,3416445),(1185,9187573042176412975271),(1186,98967724851368),(1187,68915892985502365178314899),(1188,1139516820409393312),(1189,87420772114510),(1190,824241204979908742),(1191,932341340804694166),(1192,1085473625686343855),(1193,986376289995899027),(1195,3383631),(1196,34155733468823776722681870),(1197,29319698108434585984573454),(1198,27506309415048039130251290),(1199,34760011924706101771681818),(1200,1135013220848730224),(1201,2941271),(1202,1544791853705510950),(1203,31435871735624143372337174),(1204,5050914267817201515230301978230923),(1205,851281496925184166),(1206,1094475876803010707),(1207,1044962120432017583),(1208,1040432130981970062),(1209,1508769654561849426),(1210,8929260079443331440723),(1211,129205501878355),(1212,8892344067255361183910),(1213,13208413754460270542886),(1214,614090803520939380733129392166),(1215,529900603577798996116161871886),(1216,1089999763288154211),(1217,8634085096041432768608),(1218,113810124980367),(1219,869295345141883022),(1220,16711983288),(1221,132505715417264),(1222,72543814295617704243101838),(1223,1135039063399211180),(1224,1080987070167130256),(1225,3383659),(1226,36574175475925936020848688),(1227,128655277023401),(1228,1040445877024571527),(1229,136351858475181),(1230,579421832480570821402724253834),(1231,2028448957264014187361744988487686),(1232,2028404384168011861222355525255174),(1233,1013428677374386321),(1234,1135043456143368307),(1235,3416435),(1236,1697920838911279154),(1237,12322888955985366491143),(1238,3121511),(1239,936862532081139847),(1240,8929093427019960729746),(1241,8486466158039661658246),(1242,69521315265629591570571398),(1243,128654740119690),(1244,5111736730875752244242743737704604),(1245,1085473625149415598),(1246,819742552953200721),(1247,1711436585662947357),(1248,87421510336535),(1249,963857189394145363),(1250,27808651554922487624187926),(1251,869292046606909552),(1252,103915594293390),(1253,96218677321870),(1254,8892357587952868196564),(1255,972892981521793110),(1256,1085497268072218825),(1257,1013416029702013078),(1258,1085491220020134095),(1259,9335174030111037292702),(1260,69521130771167260603170950),(1261,14020088508102268911676),(1262,98416425296010),(1263,68917073721256414755258518),(1264,76171329700796180517765298),(1265,1139543209225396382),(1266,8486470663288824971398),(1267,68917073721254765286482070),(1268,9335115471767989592245),(1269,13577366650333239574576),(1270,3449191),(1272,1040449725315760270),(1273,8412728729038447386824),(1274,1013430327111753936),(1275,770203507882049675),(1276,118211594215559),(1277,1026942225639637192),(1278,8412710711340798976150),(1279,936862535503962271),(1280,15680250435441051353126),(1281,1044953873692164216),(1282,8560262133282249810035),(1283,1139543209829376158),(1284,1103485824635601052),(1285,1026944424662982860),(1286,968389382498336903),(1287,1121521666642092236),(1288,76171514204269013838266580),(1289,1026944424931451080),(1290,12885917802),(1291,6973661989615506342030),(1292,8966171576498749276358),(1293,74962293209726508034547885),(1294,29319808829438021958082586),(1295,69521130771167260804972683),(1296,1058442130840731787),(1297,106115020226720),(1298,4219236431911836070952497394573446),(1299,3122240455364105195389349438561857214248787978),(1300,1085492869623087313),(1301,123709555318944),(1302,1117016417008984224),(1303,8301904115868982468750),(1304,123709823721632),(1305,1711498163213549660),(1306,981902376980627483),(1307,14020088505352415838237),(1308,1013397337668722827),(1309,977398780709625990),(1310,12987016787981636993041),(1311,3023201),(1312,136905573990569),(1313,869290946759630990),(1314,594281042735798494028914639023),(1315,828762948898046099),(1316,1085496716772638893),(1317,693282995252667918627511648273),(1318,164715443065075300034506988143020549177378),(1319,127007620407462),(1320,1135041812513890484),(1321,106115489988665),(1322,7637780809464317075622),(1323,129206845071506),(1324,75264155459493122955501643),(1325,114363102093451),(1326,29319845736440270149648410),(1327,986376289995956366),(1328,792729753094414482),(1329,37783396492987540009615416),(1330,75264118786712700272099528),(1331,1139516820946157725),(1332,100067639132328),(1333,26599578134329822517182478),(1334,123709823844433),(1335,36574175471427834488602680),(1336,1540314091594899526),(1337,12987516734269519691808),(1338,118761685926023),(1339,927837187662864455),(1340,8486466158589753508040),(1341,106114684551225),(1342,114852565094406983399596124),(1343,7933045816480721264778),(1344,8486475169637500305608),(1345,1121523865061089449),(1346,1121520017039089872),(1347,15100919969),(1348,1562802403186180128),(1351,1661896989761962076),(1352,37783212016548400826384464),(1353,70126220951341723301773511),(1354,8560329705974331457736),(1355,1585355586030731344),(1356,284758853980834210783664201807),(1357,968389381894627487),(1358,13872496541112807530521),(1360,1040450275608510671),(1361,1612380482799722594),(1362,16711622830),(1363,118761684885575),(1365,1121530462130938039),(1366,16979968106),(1367,11677958250),(1368,8929206035155875692742),(1369,8486322025257252274310),(1370,1139543762202845382),(1371,132506990485680),(1372,1085495067505336465),(1373,15772008562),(1374,108209708004949294739423238),(1375,16979968090),(1376,7121294488450515665053),(1377,12987070831177367224400),(1378,95667981393953),(1379,127008761258150),(1380,828762947153215635),(1381,8892357587952868163744),(1382,103367400792108542938767439),(1383,213862662848611),(1384,819740902477766747),(1385,1053938531213361290),(1386,8929206035155875668169),(1387,8929264583050610270409),(1388,1121502422705299632),(1389,4612172460518826835997),(1390,1089971726278901906),(1391,1121521666105204940),(1392,8892380097151891751054),(1393,76171514204266814009647305),(1394,1121529912375042229),(1395,1135041812513849533),(1396,15101239470),(1398,132506721845329),(1399,1661881594988331040),(1400,1008925627905581256),(1401,282282369181081190045405478946),(1402,1044962122311327951),(1404,2150183031385254387290908018622474),(1405,34156139337730741036646417),(1406,783705506509496349),(1407,8929206035155875651785),(1408,1139516821281816744),(1409,127006881923177),(1410,1058460275534053515),(1411,1094493471136735379),(1412,1085495067505434827),(1414,1135040712935071945),(1415,1540340479873966102),(1416,34156139369260888915304480),(1417,9150666047630373167248),(1419,1914091971288039504),(1421,12618090910408166268950),(1422,12618090910408166268998),(1423,824246703410593939),(1424,1558296054712647709),(1425,1932094823784398877),(1426,9334921797191863697568),(1427,1103507267864068296),(1428,9335174022963675136160),(1429,16979968114),(1430,1121523863249158325),(1431,9187505493132019638479),(1432,76171514159230817937326292),(1433,8633868956249298878602),(1434,37783211944479808718897181),(1435,1085496716772638891),(1436,1896081971361939544),(1437,936862535235526815),(1439,257520847869472037016447426577),(1440,869295895300276381),(1441,869298644146520221),(1442,36574175471422335722389542),(1443,1049465169229701254),(1444,871568125043044129176510275664),(1446,1008906381753458767),(1447,117659959222411),(1448,7674777879852000403590),(1449,596757224898160137502744502416),(1450,986384536802803850),(1451,98416425255046),(1453,70730646769481062965952646),(1454,8929052894624253919378),(1455,8264974608270527529104),(1456,532376786146502467953674535046),(1457,986406526632845459),(1459,579422437386256546727319519370),(1460,8633900481444676976775),(1461,1040432681274695830),(1462,788210208669253766),(1463,15369437304),(1464,1062978720112394410),(1467,32342566145363964701524006),(1469,7896030709700805869654),(1470,64684283573870651220508758),(1471,828762947891486858),(1473,68917073730262514229903520),(1474,1049465171377447046),(1476,529900906104793662106828390539),(1477,9187523507529992044705),(1478,16616688715103144019930474951534026758),(1479,12322888959833724805134),(1481,13577312602188029493265),(1482,29319845736435871566266394),(1483,29319808793404826892607514),(1484,8412584591307564245127),(1485,68915892971992665942253714),(1486,279806791038781414018727944206),(1487,8412526042313250930856),(1488,284755528881373903497283764250),(1489,1089992620019769490),(1490,98967590600862),(1491,105565197271208),(1493,864787346394071183),(1494,9298244509318241452204),(1496,8892118868581690892434),(1497,7785390786451892068502),(1498,32342344752912629024137233),(1500,69520872336584250657857686),(1501,15503720615),(1502,105563787747406),(1503,579425761157416149075203637391),(1504,69823804974949734867583110),(1507,1860043827621675046),(1508,15237528577672089493542),(1509,318541850469825070187335589193043858735206),(1510,824250001677009043),(1511,788225053686874250),(1512,76473708761179824573505709),(1513,63774416067403188021755930),(1515,1080977166776803345),(1516,1134992874514653275),(1517,34155991763780352531103776),(1518,74962293205222904917500072),(1520,594278926562126282770917613712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s390224,get4 s390224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s390224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a142388355141d 0x1eb43e3827d034e 0x41c06f82810506 0x1eac31e80d10202) (w 0x164c10a8217012e 0x1cfc39d865d0c86 0x1a3c3d984e70c3e 0x12a41e083b70f6e)) (q (w 0x1e1c3b38747093a 0x113c0ab817102e6 0xeb41bb84d309ae 0x1eec3d887a70f7a) (w 0x1c45ab40978922 0xd56107827d04ee 0xb0a032c04100c9 0x266a160c2c10326))) (q (q (w 0xb0e2d082d70a5a 0x15943db86150f81 0x8b40e48ba486ef 0x1b961348a0889cf) (w 0xba42128aa10a79 0x2a84183853c92ab 0x25542f385b7088e 0x168c3e189310f66)) (q (w 0x1ed4372818f03fa 0x131c26283ad08aa 0x129c310873d123e 0x5cc0b687b90f0e) (w 0xa9c27382d702ae 0x189c3e482690b86 0x139e3b385fb0bf2 0x1ee43a389a30f5d)))) (q (q (q (w 0x1cdc3d983dd076e 0xeb429e82e7065e 0x1f0c3e085650b22 0x29643f543dd8a32) (w 0x18443e086130f6e 0x1e1c15b87ae9263 0x1f042b281f51262 0x1cec32183dd0c22)) (q (w 0xa9c3e185650c3e 0x18443e08613031e 0x1884324869c87bb 0x1ecc54084930f6a) (w 0xeb451483c70f72 0x2adc29685a30f7e 0x16dc3db87c107ba 0x1ef430986110bb2))) (q (q (w 0x7d40fe85c3054e 0xf762fc86270f92 0x2e9c3e8829104ed 0x11ea2dbc1850302) (w 0xfcc590447b87e6 0x1844360882d0c93 0x20a417f839d0d42 0x44436d834905b6)) (q (w 0x29a2498c8230f9e 0xa5c14a8b43127a 0x12d417983350c12 0x2cc4328493d904a) (w 0x29a410d82d50c5a 0x18243008297052a 0x24f441282e9066a 0x18b649f84d909aa))))) (q (q (q (q (w 0x14b4042807307c1 0xb540f783fb1392 0x181414a8a690436 0xbcc2178a410c02) (w 0x24fc26c84d50c5a 0x7d453443fb904a 0xb4c16b82690392 0x20741dc86050c12)) (q (w 0x113c1fd882108aa 0x247c5a4462d8f5a 0x17842cb88310e1e 0x86c4158a690786) (w 0x208410982210452 0x24f60b3874d02d6 0x20741dc86e50c09 0x7bc20646e58f5a))) (q (q (w 0x146449e82d10dca 0x20741dc86050c12 0x58c0b5882108aa 0x1fe440b844f0c5a) (w 0xcd42a0440d8f5a 0x121402f81508c5b 0x23ec328844701d2 0x163a372c7ad0656)) (q (w 0x2a840a88ab301d2 0x108c187808513be 0xad437282f307c2 0x7d41138b4314d2) (w 0xb4c16b82210452 0x24fc0b584d909aa 0x118440e88210772 0x1eb4206882f077a)))) (q (q (q (w 0x205c41287f90eda 0x81416b43bd889e 0x3c400d815304fa 0x81c1e58b70881b) (w 0xb5c13f8875034e 0x1b6c11480c50692 0xda442b83e1163e 0x214039891316f6)) (q (w 0xeb4034807f00f2 0x822103c40d10d6 0xf821e5c2d704e2 0x1241e58229044e) (w 0x5445bd8b890b1f 0x12d451a82071212 0x21c417984b70956 0x2db2103c40d0922))) (q (q (w 0x122409246e59712 0x3b4372858f0272 0x1364484815101ce 0x4e622784d51456) (w 0x163e3b484590d21 0x69c0ca81fd0979 0x314089827f11e6 0x18ac2c780e7163e)) (q (w 0xf8411482d70522 0x1fc03c808500e6 0x135451584d90272 0x3b42c74139889e) (w 0x2145c4890901ce 0x8a4113829107c2 0x81c09c82d505a6 0x28ac26c83bd081a)))))) (q (q (q (q (q (w 0x25aa09cc44f09aa 0x8fc4be8ba50336 0xb5c109822903ea 0xf2a103c7bd05a6) (w 0x7bc10543cb83ae 0x86c16a844904e2 0xbd4103828b174a 0x1f1c22c87b5088e)) (q (w 0xbcc21784231556 0xef409c87bd0ece 0x13641d684d51456 0x120c2234139889e) (w 0xadc15c87b50ca2 0xa2c3e38ba508b2 0x113c16b82d50522 0x116424189ce840f))) (q (q (w 0xacc15a87c70ca2 0x2e9414582d30c12 0x113c3b382070436 0x12241028150840f) (w 0xacc15a82770ca2 0x108e14582d304b6 0x2c3ee800d0b1d 0xb5c0fa84231732)) (q (w 0xa2372c2eb05a6 0xa603f80ed034a 0x46c10d89490f31 0xbac58f800d0226) (w 0x242410d83ca91e7 0x244a1e5c0790016 0xa447983cb0b1e 0x103439786e50516)))) (q (q (q (w 0xcd41958337040e 0x136426a813905d6 0x2dfa09cc3bd089e 0x2c00682078302) (w 0x9a40fa8b99174a 0x262430282d305ae 0x114c37f43378522 0x1e0c22a889688a7)) (q (w 0x103443d445388a6 0x23b4436458f8f8e 0x10341f287b88dcb 0xcdc229858f0dca) (w 0x4e61de844f0272 0x4e4110828f05ad 0x28ac1794139877a 0x181454185d90a76))) (q (q (w 0x116422a88491076 0x39c0788247106e 0x20fc227827d04ee 0x116442443e58322) (w 0xf941dc8293106e 0x2f3458f43e5833e 0x75c108453b81ce 0x2eac0a980ed0faa)) (q (w 0xb400a46ff8a76 0xe7416d86a901c6 0x1d3c41c82fd0db6 0x42408d88350162) (w 0x2ee40348bab00e6 0x9c44208153029e 0x124437f819b034e 0x2e9c26c84d5075a))))) (q (q (q (q (w 0x115c424883b051a 0x20dc22c845108aa 0x20f43e9844f0772 0x135419a8b26802b) (w 0x112226ac4d91456 0x182236dc0f11766 0x212441d860509aa 0x1b6c41b845908aa)) (q (w 0x20fc3b783e5002a 0xef422781390f5e 0x16ec0648246802b 0x25dc421413984be) (w 0x16c426ac4dd07cb 0x141437189a70b5e 0x554042883505fa 0x23dc4b680c5108e))) (q (q (w 0x8ec0cd81a71082 0x170c3d7827904fa 0x75c13982108b77 0x1ebc07680e70faa) (w 0x273419a86b28db7 0xea441a46ff89a6 0x1ccc464850505fa 0x1bfc24884cf0c42)) (q (w 0x175c2ec884b055e 0x1ebc0b28791107e 0x21040cd85190b86 0x10bc31285e691db) (w 0x2b8429e493d8c0a 0x24f42694949866a 0x69c5c288ed1292 0x2e9c0eb86db04ee)))) (q (q (q (w 0x3b407387d50296 0x181430485190b76 0x20d236dc7af106e 0x137417e8843160a) (w 0x1ccc46485030a0a 0x1bfc24884cf0c42 0xabc0cd81a71082 0x178c423884b04ee)) (q (w 0x1b6c57285e104be 0x39c076814b0faa 0x1e4441b883f0b76 0x18142e187af02ca) (w 0x2dfa2ddc6090a32 0x16ec0cf853912d2 0x16ee3d781690c12 0x3b43ea8bb112d1))) (q (q (w 0xa345d386db81ce 0x1743ea48ed8526 0x14f4197833d0052 0x9fc0aa80c51762) (w 0xa4c1468ba711da 0x20e429b8a128053 0xedc1a484d3108a 0x1a9c1ce839f075a)) (q (w 0x20fc26e85010dd2 0xcfc362405d8a32 0x7e424e811116e2 0x1854105884b1072) (w 0x17442181d90c1a 0x9fc17e8245108e 0x2eac042814b106a 0x20dc420802900d2))))))) (q (q (q (q (q (q (w 0x5a43a781650f22 0xa4c1468ba70f5e 0x190c5c940298b76 0x82c2d982130e32) (w 0x7644bb84db108e 0x2efc28b823b048a 0x52c5de831504fe 0x2f3c03f8bab010a)) (q (w 0x14b42998969108a 0x1d3c41b85190052 0xa345d387af02d2 0x20e2014c5bb0526) (w 0x25dc30a884b1246 0x16d4271805d8c1a 0x24d21cfc5c30a26 0x177c24084d30692))) (q (q (w 0x20e430b81110c4a 0x241c42245339086 0xabc30f85630aca 0x1ccc299860f1096) (w 0x16b438d87130d8e 0x14ce42188470b86 0x87c42285650e05 0x5245b345b58426)) (q (w 0x16d41078079010a 0xabc26982ed075a 0x183c425863f1422 0x14cc1f483f31072) (w 0x17442184dd107e 0xe7c42088470b86 0x1ebc0b287910c02 0xba417683e0873f)))) (q (q (q (w 0x14ce31f8a1109a6 0x13741f989730d39 0x20dc1cf883a8b6b 0x16e436d827e873f) (w 0x5a40148601073e 0xa4c1468ba70f5e 0x27fa014c83b0b76 0x1fac41a8935067e)) (q (w 0x44424e85650fce 0x184c30888391086 0x18fe15787af0bb2 0x185c18c848d02a9) (w 0x14cc02e82e9010a 0x20fc422863f1422 0x212c2e187af106e 0x1ccc034858a80bb))) (q (q (w 0x20d430f820d05fa 0xeb41e7856303e6 0x17410f85a50b42 0x210441b884b055e) (w 0x16d449a405d8b86 0x134c4218839075a 0x177c306860f108e 0x17ec02e85d70c4a)) (q (w 0x123642088370b86 0xd24299c92d1069 0x1ba43638481067e 0x137408883f30a06) (w 0x182c4218839108e 0x162e3d7860d0c1e 0xea419a83cf0a79 0x2ec21a45df810a))))) (q (q (q (q (w 0x5540eb8181018e 0xe7437f80691292 0x174a05dc3ad099e 0x95402a847d07e6) (w 0x122409781311072 0x124441e88330212 0xe742d1890484ab 0x9540aa8069040a)) (q (w 0x124431086230ac6 0x1b1c4a080bb09a6 0x1ba437186610d4e 0x20d417e85050dd6) (w 0x162c42582af0bbe 0x12343008519170a 0x212441b883f02ae 0x5a43a781650f22))) (q (q (w 0x2ee420819b0f5e 0x95608d811d0301 0x69c13881a50175 0xa4c1468ba70052) (w 0x115c424883b0b76 0x20dc22c845108aa 0x1dbc00a83bd089e 0x8e44ea83168053)) (q (w 0x91c209819305d2 0x5a453085bf1746 0x47402484611076 0x2eac4a688490cee) (w 0x67c0d381a50c0a 0x9e413e81390192 0x3c400d844b0892 0x113c3d7876f0052)))) (q (q (q (w 0x49a014c015077a 0x2984024812502c6 0x1b9443d4127818e 0x1146148843588a6) (w 0x12409280c504f2 0x5240a3820d0892 0x49c227816302d6 0x118414887c6824f)) (q (w 0x5c409a87b905a2 0x49e09387670242 0x1f242cb849311b1 0x2aac39785e10a32) (w 0x1ee423083c30f8e 0x4845d287c302e2 0x4d6084844f0ece 0x12541e18a891641))) (q (q (w 0xc5a22bc7a3112e 0x104c174899113fe 0x1b94224844b0b7e 0x2aac22988cf08ae) (w 0x31409288f70096 0x9f413c81a7034a 0x4d40b1816b028e 0x8841098157089e)) (q (w 0x49c10d82cd0452 0x22c01483bd002a 0x23dc55584348117 0x51c13c8449018a) (w 0x2bba09ac44f02d6 0x14643e485970926 0x1f1c555872f0bc2 0x5c43dc84610786)))))) (q (q (q (q (q (w 0x1d9c0908ba50f86 0x113c04583e9026a 0x8a4110821302ae 0x54093821b059a) (w 0x1d82045c029077a 0x9e409c84611556 0x5ac0a381350eae 0x22c11387430e8e)) (q (w 0xef42278127059a 0x215a045c029002a 0x9e2090c77108aa 0x2aac093c4490272) (w 0x1154443886b0522 0x5ac0a3887f08c2 0x113c04587b70eea 0x22e0148015077a))) (q (q (w 0x9f41dc829110f5 0x46c08e894d034a 0x290c0ba4135828e 0x1a0408c80490086) (w 0x2aac09380f301d6 0x4d43e387b50522 0x466227846108aa 0xee414884530ee5)) (q (w 0x4743b481a504fa 0x174e3b381470236 0xee4148845310d9 0x51c2cd81a504fa) (w 0x4662e981190f72 0x114e13c80c511ed 0x2fc07a8003023d 0x1f1c1488aab08a6)))) (q (q (q (w 0x1d9c22787b508b2 0x111c19782f288a7 0x134c4fa8485095a 0x67c1108208890b) (w 0x10c24289711292 0x3cc07586810092 0xa44555872f024e 0xeb447e42098f7a)) (q (w 0x111c269856505ea 0x12243e489810f82 0x146c30986150916 0x121611487c30c1e) (w 0x22ec46489810a05 0x23fc2c882f50e0a 0x122628d87c10aca 0x25c43df84850419))) (q (q (w 0x5ac3e380490086 0x3ac0638448890b 0x114c1048485023e 0x22c08c816b02e2) (w 0xa400a83bd089e 0x29d407586808117 0x3cc4d841198892 0x10242058681034a)) (q (w 0x146c3e1411f8232 0x26944c089cd0dfa 0x1efc30786150906 0x112c4d882f5034e) (w 0x47c00487c70f7a 0x10243e2840107d2 0xeb424487c28413 0x120c3e484d3139a))))) (q (q (q (q (w 0x10043de860f0c2a 0x114e0cd81a70f7e 0x1c6428d8565162d 0x27342d683ad0f86) (w 0x26943e0898109a6 0x183c30a84830f92 0x1f141f487c70f7a 0x121438a87be890b)) (q (w 0x1004104844508a6 0x123a104c7c70812 0x23f21adc4ad06b6 0x260428d8565076e) (w 0x1ea43df87b30f86 0xcac185832f060e 0xcae3e087c905ea 0x123c02680470421))) (q (q (w 0x185419582f30956 0xd6c3de860f0c26 0x114e0b987470f8e 0x2a042558361091d) (w 0x184c30a832b05e6 0xd6c22981a70c1e 0x1d1c08f8209088e 0x11843da87b902e6)) (q (w 0xef422787c708b2 0x1ef40458029002a 0x25c453242098ece 0x123c1d0804d008e) (w 0xcbc17984ab09a6 0xcae397844706b6 0x9dc0d384830dfd 0x47c19584010272)))) (q (q (q (w 0x1cbc55582910f7a 0x30c0d280f4823f 0xcae09c827904ee 0x140c30a86131301) (w 0x1006276848e86b7 0x18842d784910542 0x1f143e08981055e 0x183c30986150f92)) (q (w 0x1b8c37a89a71282 0x66c0d387bf06b6 0x9dc06088f688a7 0x47c195845304fa) (w 0x170c14881710f0e 0xcae39785191556 0x1534310837905c9 0x2dc150829d0d5a))) (q (q (w 0x1bd44d389410b5e 0x1efc4c085030dc6 0x1f0413b819b034e 0x185447b87c90f8a) (w 0x49c075860f0c26 0x117c22a845b0f6a 0x170c28c832b0f72 0x8241488aab0e5e)) (q (w 0x113c3d887bb0ece 0x22c0148015077a 0x102c0c040b788f2 0x196c224827d00f2) (w 0x6e078801b0cee 0x246c2f385370179 0x140a05ecaab0e5e 0x13743108209935a)))))))) (q (q (q (q (q (q (q (w 0x21f443c84a7055e 0x21b43cb887510e6 0x224422a877c86f3 0x1d944df878488a7) (w 0xfa4200445b88aa 0x13742d785ad0542 0x225415786210922 0x250422d879b1132)) (q (w 0x2252200c6f5134e 0x1cca23cc78108aa 0x115422d877b1792 0x1374371850288b7) (w 0x11e422d888f0802 0x184c30a837908a6 0x146455585c30c1e 0x113c1de84350e5e))) (q (q (w 0x6c0b1819b034e 0x5ac22783bd0116 0xde60148015016e 0x9f413b80e711ed) (w 0x6c21a8aab06f2 0x5405b816b0116 0xa4422783bd0052 0x2dc0b5801b086a)) (q (w 0xa400a83bd089e 0xee4228401b8116 0x1e4064894c816f 0x19dc32d844904f2) (w 0x7f405e437981e2 0xb445cf86270b72 0x8140cf81a704be 0x55413e8279010a)))) (q (q (q (w 0xb1205ecaab1312 0xb42200c2cb142e 0x91c2eb84011736 0xb42200c27304be) (w 0x11464a1821b1392 0x8a44a889c9173d 0x11ea229c9891236 0x4843ba877b05fa)) (q (w 0x235444c412188aa 0x11e4090887f0f36 0x2f5c5cb41218e16 0x21b43cb8753146a) (w 0x13c19f812110d6 0x2b8c0c080670752 0xb44359820105ce 0x114c0c9826912a2))) (q (q (w 0x67c06f85c302ae 0x1144076872f170a 0x26242008277034e 0x2f4073814b02c6) (w 0xde421a8aab02ce 0x540b580b70116 0x113c014801b077a 0x86c00585b68243)) (q (w 0x17844c4862705a2 0x100413b819f0242 0x2f407380ed0296 0x2aac4c4816702c6) (w 0x22c05b8379086a 0xef4014801502d6 0xae4168408b889e 0xf0c5ed40b78436))))) (q (q (q (q (w 0x1f0c10982270e8e 0x1d1a090c95105a2 0xde626383c309ce 0x168c21ac1fd173d) (w 0xeb41bc87c30a72 0x188439e891f098e 0x48415382cb04d2 0x170c3de81570926)) (q (w 0x11410541218a32 0x67c4c38355008b 0x247415c8175174a 0x2e921aac7c90596) (w 0xd5416882210436 0x1ee409087c90bc2 0x1f1c555872f0522 0x1d9c22787b908c2))) (q (q (w 0xc7c1ce41218f6e 0x2a4410b808f0a62 0xd4218fc3b71726 0x165c2b282170cc6) (w 0x159413343519522 0xd44192809515f2 0x1ccc4ab844f063e 0x256310873b0c86)) (q (w 0x168c51485d904f5 0x14b413482c503fa 0x2543e1822912a2 0x14402980d1083a) (w 0x4bc590847f00aa 0x1ccc33086bf0262 0x127415786210e7e 0x1ec43d387bd0c32)))) (q (q (q (w 0x170c3c381110f76 0xae44a840958a32 0x304123426793ae 0x2e9218fc27d04ee) (w 0x178418f819f016e 0x1cbc04a87c90bae 0x1d9c0ab844f1556 0x5cc3a381710f6e)) (q (w 0xa41de801b0242 0x2e9204ac08b002a 0x29b2192c31f033e 0x66c0d3897d0c4a) (w 0x2ac413b821305ea 0x9a42f2825f05a2 0x182c05b832513c6 0x2dc305832486a3))) (q (q (w 0x12cc2c3862e86ab 0xaf4317437985da 0x1b845c942bd89a6 0x1efc3d9851b1302) (w 0xaf425b830b060e 0x1ef41bc8ab105ea 0x182c30682130f86 0xd544f182b505a2)) (q (w 0xc2e3e380b706a2 0x1540298a4d0be5 0x234c097813101fe 0x19fc39f87390cc2) (w 0x1eec3d887a7134a 0x1f243e3845d08c6 0x70c20185c086a3 0x9dc13581a701b2)))))) (q (q (q (q (q (w 0x1f1458382430c22 0x113c4a887c306a2 0x1f1c22c87b50f0e 0xe9a1aac2490ece) (w 0x100c19f807d0246 0x1f9c2e087eb0f66 0x18443e081c30aca 0x1ed43de83510f8a)) (q (w 0x127415787c708b2 0x17ca1bcc1110f92 0x3fc02a80530a46 0x1f140978131134a) (w 0x1ce4308866111a6 0xe3451986f30e7e 0x1efc1bc87c3097a 0x3cc07581a70302))) (q (q (w 0xb2c12d827904ee 0x1e9c3de815706aa 0xabc22e87bb0f62 0x1d1c18587c9093a) (w 0x1e1c088844f02e6 0x11643da87b702e2 0x4843b380950f8e 0x54014801b0116)) (q (w 0x9240c98191077a 0x2c8402a86aa81ff 0x1afc1a8810d0262 0x1cfc39987c30cc2) (w 0x170c134862112a2 0x1ec40ab824901fe 0x127422e84630f76 0x1ed418587c9055e)))) (q (q (q (w 0x2543b387c708b2 0x5cc3a387b70222 0x4840b88787089e 0xa400a83bd0036) (w 0xff459040ff8116 0x198435f82e5021a 0x1fac39f8733068e 0x18443e0856513b6)) (q (w 0x12743dd87b10f8a 0x8f412b42e5855e 0xd4439f828301a2 0x44417289a50cfe) (w 0x1f1c22e846308b2 0x95e3e482af093a 0x7f410581a70979 0x2544162818f03de))) (q (q (w 0x3fc12b87c30452 0x1f1c22c87b50616 0x1ef40ab844f012a 0x1e1c0b987470ece) (w 0x541de812102e2 0x6c04587b70052 0x25e40eb8086812b 0xc4c0d3820f0416)) (q (w 0x60403e87b281ff 0x82c1a48b07003e 0x1f0430b87eb041a 0x286c5ee856303e6) (w 0x1f2412b87c301fe 0x1d1c3de8157089e 0x1edc0b8878702e6 0xa2c1478ba5059a))))) (q (q (q (q (w 0xa443e384590f6a 0x22c0908767012a 0xef400a80290036 0x3fe07f8bd084af) (w 0x112437483e91645 0xc2e0cd82710a06 0x7cc08c819d0c5d 0xe8c18b411983ae)) (q (w 0x82c00f82710896 0x134c56a8119041a 0x1a45ce41198c16 0xc2c57f820f0f66) (w 0x260408c8491096e 0x4443de87bf0a36 0x1f0430587c70f6e 0x150428941198c1a))) (q (q (w 0x138c08c81a715ae 0x1f0c5d2860b0c1a 0xe6455384808233 0x4620cec9570d7e) (w 0x11643da825701fe 0xa2c14787c7174a 0x25414882cd0592 0x5cc0b887470f0e)) (q (w 0x22c3de87670242 0x113c00a80290036 0x3c447d4015877a 0x1cbc40984591002) (w 0x24fc26c82f3066a 0x2024227816b15d2 0x2aac07881268037 0x11544098801154a)))) (q (q (q (w 0x1dac00d880508c2 0xef400a87fb0f56 0xacc5d24015889e 0x114107401b856e) (w 0xa5c14a8ba48053 0x4441a4895c808b 0x184c2e087b707d2 0x10f406f86728117)) (q (w 0x260428086e90d76 0x29e43d982fd0116 0x1e1c28c85f90706 0x8a40b888f90b46) (w 0xf54238844f008a 0x11ac3da87bd141e 0x1ebc3df87c10386 0x22e18f87ac808b))) (q (q (w 0x2560e481c5041d 0x3fe5c289490751 0x27240fc862f0c2d 0x277c21282390806) (w 0xf1426781231212 0x2140a980a5079e 0xb9c1b688c68233 0xcfc1d68b948243)) (q (w 0x49e042892d0752 0x95e223832f0c11 0x2e7a14bc2fd0395 0x23ac240430b8342) (w 0x10fa189c34909ba 0x13741f9850712c6 0xb6417b86ee866b 0xf5c11b42d989de))))))) (q (q (q (q (q (q (w 0xacc0a243519452 0x83c5e78b9900c6 0x18e41288170ff2 0x2e8a0b7c44102dd) (w 0x13dc3594355818e 0xe0e0788b7a86f3 0x2f421dec00d0e91 0x17c3d643c5832a)) (q (w 0xf5633b8b7c80bf 0x95a0bfc17f05bd 0x26241ed425788da 0xf5e0ae8bb485bf) (w 0x289216cc2fd05b1 0x13c429843db8006 0x1076277878a87fb 0x2cfa0e9c4f103a5))) (q (q (w 0x7c3e643bf877e 0x10fe0ca8a1a884b 0x26721edc16707b5 0x117c1df4441810a) (w 0x3fe4e580fe877f 0x111e3d681a515b9 0x113e58e85c50c89 0x540ab816b14e5)) (q (w 0x207c06f895288a3 0x1a8c35b8b1d087a 0x20c222ac7ad073a 0x2e7c2e289970aee) (w 0x1d44cd82610bea 0x8a416b82d50502 0x20943fc8817002a 0x12a41fe40758bda)))) (q (q (q (w 0x1e3c418867f08b3 0x2c0c2cb445b856a 0x24c222ec213040a 0xfcc24e89230b96) (w 0x2a542718615103e 0xae4238846f1062 0x2d0c5cf878f07f6 0xb5c16a890f052a)) (q (w 0x1c14412858d08ba 0x10dc2d380b1010a 0xbf441382f705ea 0x1144034805f08aa) (w 0x245400a88170d9a 0x138a22fc7ad0ff2 0x14b42d085110aa6 0x209c22f882b0452))) (q (q (w 0x5422a82f505fa 0x1a440b86cd08a2 0x169c3fc805f122a 0x11ac1fd445f8f5a) (w 0x1fe422f8461903a 0x205c3d686cd08a2 0x20c424e867e88bf 0xac4006878f056a)) (q (w 0x53c10d8221054e 0x3a416b82d3103e 0x118e41283b916c6 0x14544cd82610615) (w 0x117428c82d705aa 0x209c03a882b0932 0x207422a82f505fa 0x5422f882f08c6))))) (q (q (q (q (w 0x1ccc3908705104a 0x1a440b86cd08a2 0x1eb403f805f122a 0x128c26440758ff2) (w 0x1fe4039874d002a 0x1594418430b8f5a 0x1844305882908ab 0x84c114882b0b2a)) (q (w 0x276c4688ad088bf 0x207c41489971062 0xa9c30986110c16 0x7f42ff85a088c7) (w 0x265c14c8a6907f6 0x98423186111056 0x20b422f82d705aa 0x1fc185882100ea))) (q (q (w 0x114439987050ff2 0x1d640b87ad0d9a 0x83430889c909f5 0x118a22fc22905aa) (w 0xb5c16a820f0046 0x20a441889eb0426 0x117c41586110c16 0x54439987050ff2)) (q (w 0x205c48486cd08a2 0x116a22fc0750f5a 0x1f3c40c82a70566 0x8c07b445b8492) (w 0x118e16b83b9041e 0x24240a880bf0452 0x54405f846288db 0x118e3d688171212)))) (q (q (q (w 0x20bc293852908b5 0x146416982690c06 0x6a4012851488b7 0x146c41383b901ee) (w 0x146422d8295105e 0x8842cb859514d2 0x20ac23182130436 0x2fc22f882d08da)) (q (w 0x1c143fc890902a2 0x1eb436684510e66 0x233222dc075102e 0x297c16a881f0576) (w 0x56c3a6878f044e 0x130c264876d02be 0x114403a845b1042 0x1fe440b80150d9a))) (q (q (w 0x246447a40758f5a 0xad43c7883108b7 0xa9c1638b4304d2 0x92441187cf1032) (w 0x1db410d822114d2 0x89c3a680150426 0x205c3fc82291056 0x54c08b881e858f)) (q (w 0x20c4317860f0922 0x14a42fa882703a6 0x2074417851b0a4e 0xa041dc8265052a) (w 0x165c28c82c705a6 0x1b442b1864311a6 0x57c46b8afb0da6 0x1d344158a690eda)))))) (q (q (q (q (q (w 0x89c114821b0442 0x1fe440b80150426 0x45e3d687cf1032 0x1604163c9c914d1) (w 0x45c16b82d504c2 0x145208bc7f9102e 0x209c17a81cd0382 0x1eb41dc881d05fa)) (q (w 0x117e03a8957073a 0x207c08883f31439 0x184430a846d905a 0x20ac56d85651052) (w 0xae43c782c31062 0x117c5348b4303fa 0x20740af82fd104e 0xb541dc82610eda))) (q (q (w 0xe7440b801505ae 0x1a43fc80730e9a 0x1eb448a807512ae 0x2682161c821022e) (w 0xe60dd803903d6 0x57c04e809b005a 0x1db42ca85970492 0x86c110882b14d2)) (q (w 0x190c16182130452 0x1d3436c86d30ca6 0x1cc185839b0162 0x45c034891500be) (w 0x1fe43d688171042 0x255c41187cf1032 0xe404d411780ea 0x185440f4039813a)))) (q (q (q (w 0x7ae1a6834b1052 0x274016802f1341 0x20c438885710ca6 0x7ac5b8860d08ba) (w 0x208c3e788190406 0x20ac113874d0426 0x88453482490452 0xbd440b87f90436)) (q (w 0x255c1cd833f073a 0x4fa0f5c56300ea 0x2415980d50226 0x274265809a81ab) (w 0x209c22e87110ca6 0x3a440e82fd05fe 0x208c3e788190f5a 0x924114882b0426))) (q (q (w 0x2c410d822114d2 0x205c113874d02b2 0x255c1ce82f50ff2 0xb426540e980ea) (w 0x1c44329809d0136 0xd2441481eb0b2a 0x3a40a7811b103e 0x208c3e788190736)) (q (w 0x20ac109807512ae 0x28bc05882490452 0x3543c78159022e 0x1eb410d822114d2) (w 0x1fe440b82270e9a 0x1eb440b8a2f00d2 0xdbc1f0409b822e 0x34c51884d7114a))))) (q (q (q (q (w 0x4c409580310922 0x5643298661013e 0x20a4306883081ab 0x1654074c5690ae2) (w 0x2e3415680d50e22 0x208c3e788190c6e 0x20ac113874d0426 0x88453482490452)) (q (w 0x4241ca88170436 0x1fe404d805f02a2 0xb4a06ac7ad022e 0x14644178295165a) (w 0x1c443968597153a 0x8a44158213002a 0x1fe410d822114d2 0xbdc230413f902e))) (q (q (w 0x2e4c452870f0cd2 0x1540dc882f01a6 0x27c0828a4b0202 0xbc09f86530cba) (w 0x206400a863101aa 0x20ac10988230f9e 0x17c48480df0452 0x1b408b87ad0136)) (q (w 0x89c3a6815900d6 0x40206ac7f9102e 0x54017813f0cba 0x1fe440b82270e9a) (w 0xa041e8812a827f 0x19840808103011a 0xa220f5c1590cba 0x12a433e862103a6)))) (q (q (q (w 0x20c42b883fd0c96 0xa0416982a7056a 0x20ac41187cf1032 0x88453482490452) (w 0xa2640b87f90436 0xabc16989e91061 0x4b40958491054e 0xa2408186570cbe)) (q (w 0x8845348031011a 0x7ac39f81590436 0x205c3fc82270e9a 0x19ea144c563002a) (w 0x20bc21d852707de 0x541dc8295103a 0x20ac41188190f5a 0x86c1108a690452))) (q (q (w 0x1a3a161c8170ff2 0x127425483530642 0xad4097883113d6 0x1a5c16182d3054e) (w 0x14c31b81890c7a 0x193c32f809f00aa 0xa2408086590cae 0x7ac38885950b2e)) (q (w 0x56406a80cf027e 0x208c3e78819002a 0x84c03a893712ae 0x8a441582270e9a) (w 0x86c1108a690492 0x42440b890901be 0x1fe404d805f02a2 0x20b206ac7ad022e))))))))) (q (q (q (q (q (q (q (w 0x207458d8ad30c22 0x45440f80ef0046 0x1fe400a8a5f0562 0x205c48480df02a2) (w 0x2d54092413f8f5a 0x7ae07b8b4f0046 0x24240a882d30772 0x17c09f87ad102e)) (q (w 0xa141fe42898ff2 0x7aa158ca630e06 0x24240a882c3886e 0x26c02f813f0f5a) (w 0x1d449b81170eda 0xac2185c8170ff2 0x184441685c507e2 0xd2424e88291642))) (q (q (w 0x3bc3e8811d103e 0x54417830b103a 0x92435f87cf1032 0x19343d681511212) (w 0x84c113874d02b2 0x20c415382291056 0x3541cd8289056a 0x255c02f813f0f1e)) (q (w 0x24dc08b876d0136 0x86c1108a6900ea 0x118206ac8170ff2 0x54409f80d50586) (w 0x205c04d805f1212 0x45c03a89370ff2 0x7aa04dc76d0f5a 0x118416984370566)))) (q (q (q (w 0x86c1108a69052a 0x28bc0a889090ff2 0x18a06ac8170f5a 0x48c09280d7096a) (w 0x24b41d48ad306be 0x2d3c51682f50046 0x5421b843d01ee 0x8845348227104a)) (q (w 0x28bc0a887f90436 0x1eb440b890901be 0x1245b0406381aa 0x207407787d100f6) (w 0x24240a88a2f00c6 0x205c04d881b122a 0x45c03a89370ff2 0xfac16d40638f5a))) (q (q (w 0xa6450783fa8137 0x18542478997095a 0x30c21d809b103e 0x209400a80df017e) (w 0x98449b88230f9e 0x2c417f82f705aa 0xe741cd833f00be 0x245403a895700d2)) (q (w 0xee440e811708c6 0x1eb440b806305ae 0x125c59040d58ff2 0x1e3c40f82db0136) (w 0x3540a781130236 0xe6c17b82ff0162 0x245402f881d073a 0xb5c23183b900d2))))) (q (q (q (q (w 0x1fe440b811700c6 0x255c3d688230f9e 0xe72031c0750d7e 0x2af206ac06d05fe) (w 0x236c06bc8270a4a 0xc5419484e10a32 0xc417b866f0dba 0x26c31a8639063a)) (q (w 0x11fc1f9834b105a 0x1254088882914ba 0x1f3c40c801507ae 0x55c46486bf1046) (w 0x1e3c0b588210eda 0xe5422886d102c6 0x59c3a680d5086e 0x255c3d6881700c6))) (q (q (w 0x26e058800500ea 0x256c0e580691381 0xfb42b588a481df 0x184c418882d15b6) (w 0x208c40c88290c1e 0x37c21d8615022f 0x1a403581550c62 0x1e3c49b87cf1032)) (q (w 0x1d44ab80d502c6 0x46c07782f70162 0x5ac410809b103e 0x55c40b81670e9a) (w 0x4fe00a87ad00c6 0x20a408b834d0c61 0x45e3e788190c2a 0x184c41885cb1059)))) (q (q (q (w 0x34c0f5c41f0c1e 0x20843b680150942 0x1b3c0b1878f02d6 0x1eb440b806308a2) (w 0x4cc14e85b28513 0x26430880f9105a 0xdc41ba882909be 0x18e436e88a50686)) (q (w 0x208c3e788190c62 0x1d343b681570e26 0x194c0b1878f02ce 0x18c22886d90cc2) (w 0x255c1cd88170f5a 0x185441440f980ea 0x10ec14480f9069a 0xbf409f839b022e))) (q (q (w 0x207c08d80ef05ee 0x24dc00a80b10136 0x1e3c0b5882102ae 0x59c3a680d502c6) (w 0x255c3d6881700c6 0x6a45aa409b80ea 0x209c08e87d101f3 0x10e406f82fd02aa)) (q (w 0x1d449b80150876 0x1eb43fc809b00be 0x3e607c87f8822f 0x41c0d881b90a09) (w 0x14c04682a90c6e 0x1284069812d025e 0x18544148343114a 0x256c1cc806b0c62)))))) (q (q (q (q (q (w 0x1f4407c882705fa 0x206400a8109023a 0x55c46488230f9e 0x1e3c0b588210eda) (w 0x1b64330865d02c6 0x59c3a680d508a2 0x255c3d6881700c6 0x1fe404d805f00ea)) (q (w 0x2d3c07c8826827f 0x3bc0aa82fd01ee 0x20840ab8015027e 0x59c3a6843702d6) (w 0x26c02f881700c6 0x20b207bc7ad0ff2 0x3dc1fb813f8c26 0xd0423f40f7822e))) (q (q (w 0x12540888a5d022f 0x5407b881f0513 0x55c35f88230f9e 0x58c3c7816b1042) (w 0x18c0b3874d01aa 0x1d44ab87ad102e 0x236c2728a9281ef 0x20a441684e101ae)) (q (w 0x232449b83d7163a 0x10dc1ca81630f1e 0x1b441948519063a 0x18ec36f803108a2) (w 0x256c03586350cde 0x255c0b3874d01aa 0x3843e7881900ea 0x5407b82f70396)))) (q (q (q (w 0x1db40ab816b1042 0x35e40b87ad00c6 0x209c29284dd1579 0x3bc08e87d101f2) (w 0x35c40f83ff06a6 0x18ec31a869b0cde 0x72c194806b01c2 0xb8c01882f712b6)) (q (w 0x26c02f80f705c2 0x20643fc801501aa 0x232449b89570f9e 0x1d343b6815700ea) (w 0x1b440b5882102ce 0x205c3d6806308a2 0x14745a9882a8137 0xe5417c83290a32))) (q (q (w 0x9a45cf40d7863a 0xb440d081ef01ef 0x20c207cc20f041a 0x29a414ac5e1137e) (w 0x170c07c821b0442 0x20ac293882f0c06 0xc844ad806916a6 0x20840ab88250a32)) (q (w 0x1b3c4a081630f1e 0x207418e83b9072a 0xc406b88270136 0x1144368874d0eda) (w 0x1eb4031816702d6 0xa663fc8015102e 0x2e7c41482b508a9 0x83416881ef0aba))))) (q (q (q (q (w 0x165c58884cd0426 0x144441581a90342 0x55c4128b530a2a 0xee41ca86d30c86) (w 0x209c04d881d063a 0x1144368803101ae 0xefc17a87f9002a 0x1db40b3874d0532)) (q (w 0x205c031816b1042 0x4445e941a98f5a 0x18540ed881f14fe 0x5ac4108157002a) (w 0x1eb440b81630f1e 0x19fc41742b18ff2 0x184c161c52d105a 0xf5c2b2881f1056))) (q (q (w 0x2b6c25382b11052 0x27245cf82b51062 0x55c4128095041a 0x1b3c4a081630f1e) (w 0x1b4401880d7104e 0xbd43fc801508a2 0x59c3a68299077e 0x18c0b588210eda)) (q (w 0xee416882a70352 0x1eb440b809b103a 0x1fe4233805e8063 0x1eb440b81670e9a) (w 0x8a45c9882a80bf 0xa6402f80310426 0x190c0b3874d0ff2 0x1eb403184510da6)))) (q (q (q (w 0xc604d881d102e 0x6e407280d30205 0x18c45c68655114a 0x208c3e788190002) (w 0x7aa000c05100aa 0x62440f867b0942 0x41c05981b9143a 0x408580cf0202)) (q (w 0x27402a805300da 0x1f3c40c8015013e 0x1d343b681571046 0x1e3c0b5882102ce) (w 0x197432986cf02c6 0x165c018809b0db2 0x190c10982291056 0x1eb403184510da6))) (q (q (w 0x88410d8a690492 0x24a2000c8170ff2 0x4ac25084a503d2 0x14e08580cf025a) (w 0x256c035808d0c62 0x3a431b8679060a 0x13f4000802d005e 0x208c3e78819002a)) (q (w 0x59c3a6876d02ae 0x58c3c7816b1042 0xc404d86d90cc2 0x84c114882b0b2a) (w 0x18c22886d30c86 0x86c53482490f5a 0x640b87f90442 0x20bc30185c30529))))))) (q (q (q (q (q (q (w 0x146400088270a36 0x8844158a690b2e 0x1fe410982290436 0x58c3c7816b1042) (w 0x1b3c4a086d30c86 0xee440b806308a2 0x63d6809b103a 0x170c48886271061)) (q (w 0x146428d882f0c06 0x20840b3874d002a 0xa9c0b1878f02d6 0x205c1dc800105a2) (w 0x18c04d881d0f5a 0x431382d0805f 0x205c04d881d0772 0x25430140558f5a))) (q (q (w 0x5446e882f00aa 0x17c0b5882102ae 0x1fe405b8a6900c6 0xee400082d1056a) (w 0x1eb440b809b103a 0x2dc04a8a6880ab 0x416882b50ff2 0x205c04d881d0772)) (q (w 0x4fc40f406d8f5a 0x59c3a683d709ba 0x58c3c7816b1042 0x20a2046c8170f5a) (w 0x5e4281808d0c1a 0x2bc14186370cda 0x170c0368603105e 0x232441187cf00aa)))) (q (q (q (w 0x207402f83b90eda 0x1d44ab89ab0136 0x190c5c98217042a 0x59c3a684510da6) (w 0x20840ab8827005e 0x1eb440b806302d6 0x20bc16f820e80ab 0x129c31085c303a6)) (q (w 0x2c4410b80551062 0x54413802f1726 0x55c3e788190ff2 0x5ac41081670e9a) (w 0x1b4c32181630f1e 0xc422886cf1282 0xee400082d1054e 0x17c2c687ad102e))) (q (q (w 0xbe031809b103a 0x20b4286867f11e9 0x159441486110562 0xad44188adb094e) (w 0x8344e481a114d2 0x17c01780f9041e 0x20840ab88250ff2 0x25040b1878f02d6)) (q (w 0xa9c03184510d9e 0x20741dc800105a2 0xbe3d688170136 0xad42d08095173d) (w 0x6ba018c9c90c52 0x207c00186130586 0x16842a183d703be 0x129c0c8856302f6))))) (q (q (q (q (w 0xc441882c515b6 0x17c107820d1392 0xb44153802f1056 0x26c40e83b90002) (w 0x55c41287f9002a 0x5ac41081670e9a 0x1b3c4a081630f1e 0x205c3d6806308a2)) (q (w 0xac402681de8003 0x6440d7830d13e2 0x83c10689c9058a 0x440d891505a2) (w 0x20c425383b90ff2 0x58c3c7816b1042 0xbe40b87ad00c6 0x165c124851908b5))) (q (q (w 0x86c110882b14d2 0x170c01782130452 0x20c425382af0c42 0x208c3e78819002a) (w 0x20840b3874d0eda 0x190c0b1878f02d6 0x114436789410da6 0xc3c1dc881700c6)) (q (w 0x206c3d688250ff2 0x146c415402f8002 0x83c3048229105e 0x1404221819b0a32) (w 0x2d6c26e81550a0e 0xeac4f882f5104e 0x1254088847f067e 0x1834416881f1052)))) (q (q (q (w 0xc3c017860b0c1e 0x232435f88250772 0x1e3c0b5882100ea 0x245440b806302c6) (w 0x1fe4000881b0f5a 0x1560888ba0805f 0x54307860b08d9 0x1e3c0b5882102ae)) (q (w 0x1eb440b806302c6 0x15202fc02f103a 0x13742814055802a 0x1464296819b104e) (w 0x20ac11485a1041e 0x207c30a88290aca 0x232433f882f00aa 0x1144367894100ea))) (q (q (w 0x20743fc8001122a 0x158c15784a7005e 0x208402f883115b6 0x1eb40b1878f02d6) (w 0x1b60318157102e 0x83c28680271709 0x49c41582290b42 0x207c41481110aca)) (q (w 0x1b441686130c22 0x20c456d84a70ac6 0x20840ab802f00be 0x18c0b1878f02d6) (w 0x206c3d68915102e 0x24a2000c7f90002 0x157c4db402f8ace 0xe9c1078211009a)))))) (q (q (q (q (q (w 0x8a42c4405f875a 0x59c2314063844e 0xedc1d9874d1042 0x206c031820e80db) (w 0x43fc881700be 0x18c03687ac80bf 0x1b640b87f90002 0x288c0b3816b1699)) (q (w 0x8340f9809514d2 0x1b441585a30b4a 0x1eb43fc881700c6 0x2d1a036c001075a) (w 0x208203ac0270a1a 0x59c0b5874d0786 0x288c0e082c6811b 0x20ac04682d705aa))) (q (q (w 0xea403a88170b4a 0x206c00083ad0ff2 0x1d602f87ad00da 0x2340a98b5102a1) (w 0x9c03a82291056 0x17c036881b0752 0xeb43fc87ad102e 0x73421a405f8002)) (q (w 0xb5451185a30b4a 0xedc0b5882b05ae 0x26f4031874d1042 0xeb402f891500e6) (w 0x1eb43fc88250002 0x2e7c4a24001902e 0x16942d184f703fa 0xb54511828f00bf)))) (q (q (q (w 0xeb4000806385ae 0x129c48f84c480db 0x160c2fb88150e56 0xa4414589451026) (w 0x400a8281051e 0x236314881480eb 0x1d416882a70b9a 0x55c00a88050f1a)) (q (w 0x158c2d2851902c6 0xeb4036816b0b46 0x67c03c8b3280eb 0xad4168409b930e) (w 0x15e404d8b9f0516 0xed43b1409b8b06 0xed43ca40af90d2 0xabc2e640b38e8a))) (q (q (w 0x5405780b301af 0x2ce0f981de815f 0x27fc1068559009a 0x11cc55540e5810a) (w 0xbb4024853f0cee 0x7cc37981df05ce 0x76c3f987e081d3 0xb44134825b01d2)) (q (w 0x6940f98b9f0516 0x83c1068095034e 0x141204ac4f70002 0xe5c39980f99192) (w 0x69c3f58623111e 0x82c43f870b0336 0xabc0008b370c2a 0x168c2b188990f36))))) (w 0x4ae1d685a50a32 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,182),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,89),(11,62871522110316105037914252),(12,13423141001),(13,869298643206914205),(16,127008760782983),(20,96768768655499),(23,153825742750172195952898288667683769876514),(24,626470506071618796762032365710),(27,133605763907758),(28,1667436721537682882070737874580025130762822053897691054086),(30,74960485199097860952604807),(34,338961285193281097882838532307675988107422),(41,212523987676085549755578877815080328760969933900374028),(42,34760196396652087761698845),(46,1544941851495387032546096728193015040566503753372813803549),(47,8892267496166426804392),(48,614088082036014352037395480714),(49,8892267498365651386528),(50,918828893460463757),(54,1085473624880840785),(55,1135039062526664878),(58,8892199935024787873873),(61,932353985255563403),(64,4746638510286148740834576698703898),(68,2305061884357440492533321439306145079800683608791708958752),(69,1089972276974370974),(70,130304812892284),(72,1040449725315334227),(74,41875489375248680716481967438404108384),(75,37388452277731099324008110658832539729),(77,5132046388460075567310891319156895),(80,972895730300936330),(87,623984045235574540675515555872),(89,130307832766602),(91,1139516820946280621),(93,11551246600748210706652268498372425493480446399953597855596616),(94,338958460218615062115227382779722360602768),(106,12322816898391328563207),(107,4612172460519363706909),(114,8744693553472086597791),(116,23021371801502510184028633401349934452114277523598),(119,26421530147491132530697548603102330897),(123,74055119017970746848018600),(124,1860043827621445670),(127,576949579437753854169768378502),(134,703177750965524787600633831443),(139,470967413034733159802024464445375066095622),(140,2609497563135674282560103529651492589317382294),(143,41376785453249355304201380304264609946),(144,8634058125027780444298),(145,1026944424327389391),(147,4198949065107823898001154597191706),(149,41875570509838854853111371771664801871),(154,4442325603369693312592603763376214),(155,833266547720183943),(156,16443400371),(158,1540347076943732758),(160,8117414157133615882380),(161,544750442628953971534915936317),(183,119861331779735),(188,161630893957126),(190,34458075442046894512341010),(191,29922832695026112912244742),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,14905419600110310195234),(197,95117554827398),(198,99515601338502),(204,8265082702908995412124),(206,1022603762376493120289075970074),(213,11677876330),(214,1035923583082487942),(222,1052280467530134745602920226833),(225,15705358563),(229,29319698144468883111936022),(233,2535600817311215543840439949131810),(234,13724936101522781667380),(238,95669055742090),(239,128654404575370),(240,9187343341552919740584),(259,6789226065277897228422),(260,1715928639545819174),(287,69823878667341090608521391),(291,133052988022930),(293,3936251688831021646868734085245998621891297314),(298,986380138286637190),(299,1121514518809747640),(307,626472924403053518121485066398),(317,5050926655077125077272603242250331),(324,3858165048411301544940845837691767133506347014),(331,255044967790932805512935505942),(341,1711436585998581813),(350,5132053815193506356032459261747372),(352,138551351550108),(364,297137346941367964621597106216),(365,2028466290842674116885172300431366),(367,9187577558973266985127),(370,215079227393941744990771412709753271590937),(376,614091709994199940024247746592),(392,13245271208861257801798),(393,2332742054721546701969483549163546),(399,1089972277175812262),(402,73146801312761889785479326),(405,41376785453249354492499600665784598682),(408,2028466291749516060052333485178886),(410,284758551601751309140934049814),(411,75263602133745853793632416),(424,564568667813847565138505597096),(426,133055739748507),(429,13208855131962831855654),(437,36574175471427282584936465),(443,711637468185469018),(444,1080992019110232231),(446,129661279064764051601571852),(448,1026942225639629000),(449,824246153117778006),(450,106393072833226210968010784),(451,68916852369334729495330955),(454,130307229155533),(457,4361238062473204929685562686955654),(463,338961451306181086143450959132152340684896),(471,96218677100583),(476,14429921439),(478,1026919683100868776),(479,3837359656632313913361),(482,9335169526511208620205),(483,1085492868750647503),(484,9150634525731381903510),(485,37887561899931094165624133585277804683),(486,72846267097940547285344390),(490,6752224487990373728342),(491,3948040130970779885585),(493,62871522186872349894213771),(494,75264672270109599046410398),(497,1080987069898670224),(498,105560230518867),(508,2332724719933924086383570313297926),(510,2535581007851665260734022372622370),(512,22747351382618586655590380340840320773455080472718),(514,74962256289213460692205624),(518,7932969247040249004191),(520,1103514963975757970),(526,2535600816102142132265419658395682),(527,126034796753829742013726740),(529,4482910232640235006548538436092063),(530,4361238061868040971532107659731082),(531,1013397337870123158),(534,986383986577334406),(543,9150670557827942441133),(544,70730204160225930347012234),(547,8929012348481698939015),(551,309521584070549424160954171448),(553,343046002986587411516861261776796255576206),(555,5030592225995748808007092407631889),(556,20771479616323561899027244192165543965),(558,911193691685830513700486651984),(571,153824246902122092289668271055942659096593),(582,186346302548755768541633669043863483951232680937439261),(588,1020120928945452853645913292880),(591,8892375604000980631728),(604,9187573029531962040467),(606,74962293209726508034556072),(618,7084067694893108748371),(623,194620672491619),(624,194621209395299),(625,16242262243),(628,16242229475),(629,136355079839911),(661,13282196222757367775272),(663,5111763977949840370287294874829008),(665,7453376424069739831374),(666,1121523315976364201),(669,824250002012627091),(670,1080992019110232232),(671,1117020816129196200),(672,1117024664621220008),(679,279807093823638639888784769041),(685,1022436975872401546),(698,1058442130840871051),(703,788217355763310608),(709,5131939912014325798206505291661341),(711,74960522083574410533339222),(716,9334845222802984542241),(717,8265127720761850642528),(730,287236849679589296934451019855),(733,5050877129616834687132389105590433),(742,37782916796574629366071325),(746,74959267578856266007511130),(756,64685206127272410331078795),(757,1135043461982617780),(771,1121530461661241528),(782,13872496536165005205529),(790,1117024664621293736),(792,14351864145614343323654),(793,69521130766660912129622150),(794,14499438098204019736582),(795,14315123789751604543522),(796,14942159955973048975366),(797,8296332496021207130562548075782162),(798,15089887040847405711394),(800,37783396497491139636985912),(801,3481969),(803,3547451),(804,12765664863547799822365),(805,14499591230488700059682),(808,1135028616763613340),(809,3547409),(814,3547417),(816,3547421),(818,129359342613637189834522644),(819,14499591248083033849922),(820,129661131472797063147208712),(821,1860035030454681622),(824,3187043),(827,968374535870169230),(829,14942313105852063088706),(831,14020088512500852293692),(832,86871217619078),(833,1035908187906162790),(834,282282369181081207639739269186),(835,1089951383434608754),(836,36574286196931021798768688),(837,1080944184179867760),(838,702641815480746012),(839,15052993570294320398402),(840,1116972981198831736),(841,104579868787443079075381340),(842,1022601344229814078840305811543),(844,1657454962584191024),(846,100949254004974105169363023),(847,85315250605123499506184511839931206082456947326992418),(850,3481935),(851,3514703),(855,14698266738),(856,118761685434439),(859,3449175),(861,3514711),(863,3383643),(864,3416411),(868,1715933587683737680),(869,542282418907747000173245890589),(874,29319845722928921377816598),(875,123708749971630),(883,3481959),(888,13318999609771288756258),(889,1135037413930401964),(890,3416427),(892,3481963),(893,1085496718383251629),(897,37783212016548399215509552),(901,1135030266030686301),(902,5111781311226121239412233716990152),(905,3383667),(907,3039567),(911,14429831319),(914,309521584107542001946609549368),(915,824254399991963786),(919,1121523865061171383),(920,284757342233196325944452268046),(922,1878069771338743868),(923,8634058125577939419334),(928,614091407762758549366939762834),(972,9298172442926029996188),(980,9298244509318241714380),(1002,105562915291270),(1004,927821796849270862),(1006,963869287847886934),(1008,1008886590141939808),(1009,125903880405126),(1013,563009333156724765),(1015,8117288055794293702795),(1018,209532293924836160822824809563602059799193903767363594),(1019,1135013221050491004),(1092,9298154428528594616476),(1106,14315123807345938333762),(1118,13429788191944845393964),(1119,12322934001327489499206),(1120,196819561537603),(1121,196819561537571),(1122,1139547610493149365),(1123,113813011112078),(1124,3383655),(1125,9150621011627119288416),(1129,3449209),(1131,12987016787981636935697),(1134,36574286156395326617550880),(1135,299615645461932312132019552281),(1136,36574286124865180886564896),(1137,13872496542763753201752),(1138,4564057192239613579184868365787192),(1139,36573843430029008950460454),(1140,8855473062466563088465),(1143,74962256293719262833090758),(1144,71032804635589902595661994),(1145,37388614623681263073195031203641811091),(1149,118211527385238),(1152,1697919189174255664),(1153,309521583996834513706558095408),(1156,1013416029701980302),(1157,995401079087431770),(1158,1121528814205984944),(1160,37783211944479808718872593),(1161,963850593868234838),(1163,9297875165764312416380),(1165,5111783787408652626005323712725159),(1167,3514721),(1168,29319845736440269612777498),(1169,563013731203301405),(1170,1134987379708313724),(1171,5050889499042187423410017455005725),(1172,2028448957264014187371642338213922),(1173,529886093848652072235395645472),(1174,932356186829086879),(1175,1040432131049119914),(1177,1008893737302753358),(1179,3383639),(1180,26599578134329822517215302),(1181,26599578125322072902254606),(1184,3416445),(1186,98967724851368),(1187,68915892985502365178314899),(1188,70428415436174596618125454),(1189,87420772114510),(1190,824241204979908742),(1191,932341340804694166),(1195,3383631),(1196,34155733468823776722681870),(1197,29319698108434585984573454),(1198,27506309415048039130251290),(1199,34760011924706101771681818),(1200,1135013220848730224),(1202,1544791853705510950),(1203,31435871735624143372337174),(1205,851281496925184166),(1206,1094475876803010707),(1207,1044962120432017583),(1208,1040432130981970062),(1210,8929260079443331440723),(1211,129205501878355),(1212,8892344067255361183910),(1213,13208413754460270542886),(1214,614090803520939380733129392166),(1215,529900603577798996116161871886),(1216,1089999763288154211),(1217,8634085096041432768608),(1218,113810124980367),(1219,869295345141883022),(1220,16711983288),(1221,132505715417264),(1222,72543814295617704243101838),(1223,1135039063399211180),(1224,1080987070167130256),(1225,3383659),(1226,36574175475925936020848688),(1227,128655277023401),(1228,1040445877024571527),(1231,2028448957264014187361744988487686),(1234,1135043456143368307),(1235,3416435),(1236,1697920838911279154),(1237,12322888955985366491143),(1239,936862532081139847),(1241,8486466158039661658246),(1242,69521315265629591570571398),(1243,128654740119690),(1244,5111736730875752244242743737704604),(1245,1085473625149415598),(1248,87421510336535),(1249,963857189394145363),(1250,27808651554922487624187926),(1251,869292046606909552),(1252,103915594293390),(1253,96218677321870),(1254,8892357587952868196564),(1256,1085497268072218825),(1257,1013416029702013078),(1260,69521130771167260603170950),(1261,14020088508102268911676),(1262,98416425296010),(1264,76171329700796180517765298),(1266,8486470663288824971398),(1267,68917073721254765286482070),(1269,13577366650333239574576),(1270,3449191),(1273,8412728729038447386824),(1275,770203507882049675),(1276,118211594215559),(1277,1026942225639637192),(1278,8412710711340798976150),(1279,936862535503962271),(1280,15680250435441051353126),(1281,1044953873692164216),(1282,8560262133282249810035),(1283,1139543209829376158),(1285,1026944424662982860),(1286,968389382498336903),(1287,1121521666642092236),(1290,12885917802),(1292,8966171576498749276358),(1294,29319808829438021958082586),(1295,69521130771167260804972683),(1296,1058442130840731787),(1297,106115020226720),(1299,3122240455364105195389349438561857214248787978),(1300,1085492869623087313),(1302,1117016417008984224),(1303,8301904115868982468750),(1304,123709823721632),(1306,981902376980627483),(1307,14020088505352415838237),(1308,1013397337668722827),(1309,977398780709625990),(1310,12987016787981636993041),(1311,3023201),(1314,594281042735798494028914639023),(1315,828762948898046099),(1316,1085496716772638893),(1319,127007620407462),(1320,1135041812513890484),(1321,106115489988665),(1322,7637780809464317075622),(1323,129206845071506),(1325,114363102093451),(1326,29319845736440270149648410),(1328,792729753094414482),(1329,37783396492987540009615416),(1331,1139516820946157725),(1333,26599578134329822517182478),(1335,36574175471427834488602680),(1336,1540314091594899526),(1339,927837187662864455),(1341,106114684551225),(1342,114852565094406983399596124),(1346,1121520017039089872),(1347,15100919969),(1351,1661896989761962076),(1355,1585355586030731344),(1356,284758853980834210783664201807),(1357,968389381894627487),(1358,13872496541112807530521),(1361,1612380482799722594),(1362,16711622830),(1365,1121530462130938039),(1366,16979968106),(1367,11677958250),(1368,8929206035155875692742),(1370,1139543762202845382),(1371,132506990485680),(1372,1085495067505336465),(1373,15772008562),(1375,16979968090),(1376,7121294488450515665053),(1377,12987070831177367224400),(1378,95667981393953),(1379,127008761258150),(1380,828762947153215635),(1381,8892357587952868163744),(1382,103367400792108542938767439),(1383,213862662848611),(1385,1053938531213361290),(1388,1121502422705299632),(1389,4612172460518826835997),(1390,1089971726278901906),(1391,1121521666105204940),(1394,1121529912375042229),(1395,1135041812513849533),(1396,15101239470),(1398,132506721845329),(1400,1008925627905581256),(1401,282282369181081190045405478946),(1402,1044962122311327951),(1405,34156139337730741036646417),(1406,783705506509496349),(1408,1139516821281816744),(1412,1085495067505434827),(1414,1135040712935071945),(1415,1540340479873966102),(1416,34156139369260888915304480),(1417,9150666047630373167248),(1421,12618090910408166268950),(1422,12618090910408166268998),(1423,824246703410593939),(1424,1558296054712647709),(1426,9334921797191863697568),(1428,9335174022963675136160),(1429,16979968114),(1430,1121523863249158325),(1431,9187505493132019638479),(1434,37783211944479808718897181),(1435,1085496716772638891),(1436,1896081971361939544),(1437,936862535235526815),(1440,869295895300276381),(1442,36574175471422335722389542),(1449,596757224898160137502744502416),(1450,986384536802803850),(1451,98416425255046),(1454,8929052894624253919378),(1455,8264974608270527529104),(1460,8633900481444676976775),(1461,1040432681274695830),(1462,788210208669253766),(1463,15369437304),(1464,1062978720112394410),(1467,32342566145363964701524006),(1471,828762947891486858),(1473,68917073730262514229903520),(1474,1049465171377447046),(1477,9187523507529992044705),(1478,16616688715103144019930474951534026758),(1479,12322888959833724805134),(1481,13577312602188029493265),(1483,29319808793404826892607514),(1484,8412584591307564245127),(1487,8412526042313250930856),(1490,98967590600862),(1491,105565197271208),(1493,864787346394071183),(1494,9298244509318241452204),(1500,69520872336584250657857686),(1501,15503720615),(1503,579425761157416149075203637391),(1504,69823804974949734867583110),(1507,1860043827621675046),(1509,318541850469825070187335589193043858735206),(1511,788225053686874250),(1515,1080977166776803345),(1516,1134992874514653275),(1520,594278926562126282770917613712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s390224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225443683b912d9 0x140c28284dd05fa 0x16cc1f4848e825b 0x15342a582a1067e) (w 0x1c2c309889509ba 0x269c4a086230922 0x223c09686e30dea 0xabc000819b034e)) (q (w 0x82a096c8990f36 0x4ac448812d0166 0x52403f80790fc2 0x394057885b012a) (w 0x13dc2b180750136 0x58c2d285a30a32 0xeb4000816702d6 0x35a03ac06d02ae))) (q (q (w 0xa40594095802a 0x184c3db40af8416 0x13144c084930167 0x1cac464891f0a06) (w 0xa443e385f70e42 0x1efc00d82d10502 0x2bc0cd81a7033e 0x14643d58001002a)) (q (w 0x158c3e480950f0e 0x2e7c14582d081af 0x82a095c7bd0036 0x4ac0cf812d8aae) (w 0x2543c380d70afa 0x169403681570002 0xeb43d585a30ac6 0xb1209fc0750f92)))) (q (q (q (w 0x2e7a0bdc2d112d6 0x2aaa0d0c28f0516 0x155c10641a9941e 0x7ae30a8650835f) (w 0x14fc1748339139a 0x6440bd81a70352 0x68416882c504d2 0x1ef4000857d0af6)) (q (w 0x5ee3d585a30b4a 0x14fa14ac2e70de5 0x1bcc173838d008a 0x1160fe82c504b6) (w 0x273439184910e69 0x1f1c17483390bee 0xb4414082910a7e 0x14643de8015008a))) (q (q (w 0x5c43c382af0ac6 0x2bc0d3819f0f92 0x5ec14cc0010f56 0x1b409f87b902e2) (w 0xeb403a85a30b4a 0x2bc0cf8b9e80db 0x1b42c18579140e 0x1d43d587bd0b46)) (q (w 0x20da036c3ad0002 0x182c1dc88471532 0x1ebc000801504f2 0x1d4307883880eb) (w 0x43ea80e70482 0x1d63d788351086 0x19dc18d858b106d 0x1ebc03c820d0092))))) (q (q (q (q (w 0x69c42081a50336 0x14fa09fc7fb0002 0x169459484d91316 0x1d409f87908543) (w 0x158c41f82a102ca 0x169428c87af01ca 0x67c5d381a71082 0x168c05781a50b06)) (q (w 0x1b43fd8001075a 0x2a419e801880eb 0x1cc10681df0082 0x1d441d83b50e9e) (w 0x3940578583106a 0x1ebc1d685a30b4a 0x6203ac06d0ff6 0x10437980a905ce))) (q (q (w 0x1cc10681f303be 0xb041354019815e 0x9cc29f80d90bf2 0xbb41c6816504e2) (w 0x2e9c0a8815505ce 0x8340f980490de6 0x67c0d3800900f2 0xa3413c413f815e)) (q (w 0x2e9c17382410a7e 0x2ec2dd42a18de6 0x283c20b80a109b2 0x14fc17983170bda) (w 0x39c0cf81a7107e 0x1ebc3fd81a50faa 0x82433f42b18002 0x1e4442382af09ba)))) (q (q (q (w 0xa6c0b2849112da 0x14dc26c89cd1092 0x161415882e90672 0x1f5407382a10326) (w 0xed41d8883b027e 0x69442080190e9e 0x20d40cd81a7033e 0x168c28c80e5015e)) (q (w 0x1ebc1d680010b4a 0x212c42187fb107e 0x1d3a00cc06d00ea 0x19203ac835076a) (w 0x2a417381f102c2 0x83429f833d015a 0x20d41da874f00e6 0x69c0cf84eb1676))) (q (q (w 0x1cc03a4065875a 0x196032820f010a 0x1fec1d6812d0b45 0x141203ac06d0032) (w 0x2b646480a985fa 0x13644e6816503d5 0x67c29f82e91316 0x168c2bc8075034e)) (q (w 0xeb400080651076 0x643fd883f0f5e 0x39c523406580da 0x6940ed87d480eb) (w 0x4b65d5820f041a 0x9e40cf8a490779 0x39c004807516fe 0x7ae5248ba6827f)))))) (q (q (q (q (q (w 0x168c09f857d03c1 0x4b457680650a72 0x1ebc41f87fb0032 0x6600083ad00da) (w 0x20fc29c81e1027d 0x1962d1857d0b4a 0x66c0d380a91081 0x1c8412088c904fe)) (q (w 0x7342fb81eb106e 0x5409f82810772 0x169428c80e7107e 0x21242d180e5106a) (w 0x43d787fb00ca 0x7342ab85a080cb 0x9fc0ec8259174e 0x243fd820b16fe))) (q (q (w 0x1b600087af01ce 0x2b3428386df09c1 0x255c49b88c90c76 0x2a626186d50d9a) (w 0x14145d385190df5 0x1ae442486e7051a 0x66c00a8439089e 0x40d38841033e)) (q (w 0xee441b82810ff6 0x157c10640e58f5e 0xbf441a80850756 0x20e442380e505ea) (w 0x212c30a861112ee 0x1ebc1dc88370c1a 0x1fec00081a71082 0x2141bf836881cb)))) (q (q (q (w 0x76430a820d16e2 0x39403a8ba70afa 0x1fec03681a7033e 0x19400087af0012) (w 0x1b617e8a6a80cb 0x21441a83490e61 0x1a9c34e40e580d2 0x140c22086e9106a)) (q (w 0x10dc4218519170a 0x13742d088391082 0x66c4218009000a 0x55209fc841041e) (w 0x17ec0e6c5c1018e 0x25b4122829b0b42 0x9540aa41e181ce 0x784423813f03d7))) (q (q (w 0x77c0e1819303e6 0x83c10681a7033e 0x2400287fb0032 0x19400087af01ce) (w 0x146405785a0827f 0x137428385010336 0x1a8c4f680651086 0xbf400c8069073a)) (q (w 0x1ebc09f8085106a 0x2b0c41d41e18ff6 0x20e42ec85fb093e 0x182c309829b1096) (w 0x9142e0899704ca 0xfa40f0884712da 0x255c35b86cd0872 0x70c17e839d0d46))))) (q (q (q (q (w 0x6400080151082 0x20d40348065107e 0x1fec3d7813f010a 0x9142718ac683c3) (w 0x69c5df827f062a 0x10dc09f808503c2 0x1ebc07380050ff6 0x2792032c0650002)) (q (w 0x3140d38155010a 0xee413c8b7f0192 0x240738065106e 0x1fec3d78001000a) (w 0x4fe0aa87ae80cb 0x2eb20f0c1cb1075 0x141441c85190c1e 0x1ae435286e70d3a))) (q (q (w 0xbf409f80df087a 0x4b44218019002a 0x75c0d388410336 0x1f540248677106e) (w 0x4106820f034a 0x1ebc3fd80651756 0x27fc1e6892c827f 0x82409f88348413)) (q (w 0x1f54024804d0cee 0x83c10681a7034a 0x1ebc3fd80651756 0x14645d640658002) (w 0x223437380310a0a 0x66c21e81cb0d72 0x8340eb81db041e 0x1b3428c80f8827f)))) (q (q (q (w 0x21b401884c9175a 0x83c0cd813f10e2 0x3e610681d703b6 0x184c28184dd10f1) (w 0x1b3443585191192 0xc426483d7175a 0x1e5c43a886d0ea6 0x5407c82fd10e2)) (q (w 0x83c0cd80650032 0x3e610681d703b6 0x2adc3028af107bd 0x3a409fc4bd0b46) (w 0x2e7c0188269175a 0x5ac0b180f91136 0xb5c168815702ce 0x1944c380df04e2))) (q (q (w 0x76c000820f034e 0x220a018c20d03ae 0x223c3ad879f07ae 0x96c13c40e9914e) (w 0x2e7c150c2d101f3 0xc40aa42b18342 0x12f2018c0010cee 0x6540f989c915b2)) (q (w 0x83c0d38987041a 0x1a0c14b87e0832b 0x37c073815702d6 0xc40aa815107aa) (w 0x5410781a7034a 0xc603280190002 0x45e0888495022d 0x15ac2e583f7133d))))))) (q (q (q (q (q (q (w 0x204404a82af1222 0x18543098815101a 0x10ec08b88030c1e 0xbfc36689370d7e) (w 0x1e3407784c905ee 0x5ac0b1874b100a 0xd40a8815702ce 0x20040aa80df0e4e)) (q (w 0xc43e588070ffa 0x19dc0328019002a 0x158c09f40318002 0x21a442d8795012a) (w 0x55c0b3816b02c6 0xb5c16882b504d2 0x6540d381a1173e 0x1ffc42e820f130e))) (q (q (w 0x19400086770062 0x1fb405488948063 0xb744ba83f305fa 0x21b456d887c827f) (w 0x1adc56642c38f2e 0x2974361888f112a 0xf7a09fc13f08fa 0xac459b82eb05de)) (q (w 0x40328167028e 0x54a0efc04903be 0x2792163c2d704e2 0xee413c894d0192) (w 0xb1c0b581de85c3 0x83c1068987032a 0x77e01880650002 0xa0414885f71025)))) (q (q (q (w 0x16841688519058f 0x540ee81f303de 0x20520eec0650002 0xb8e2b1858315b6) (w 0x2e34555861d1025 0x4c42e180cf01a2 0x20542538911025e 0x11cc0ff82a70572)) (q (w 0x14641ef82ed0716 0xb8c2d085a3156e 0x201c3e580650002 0x1b64330876b0ffa) (w 0x255c06a86d111a6 0x201400a84c90d9a 0x643a588010ffe 0x251414582a08263))) (q (q (w 0x202150c5a1038a 0x2b6c40a85790c1e 0x409882a10ac6 0x1e3440281090032) (w 0x51c032816702ae 0x77602481dc8543 0xbae147828b1289 0x9f2177c0c5048d)) (q (w 0x4150813105d6 0x1940b3878d0212 0x1b4446981dd028e 0x6400a81570992) (w 0x14642d04131900a 0x77636888d30bee 0x7f456288130992 0xb54140829105d6))))) (q (q (q (q (w 0x64000801505ae 0x10244fc42a180ca 0x184404042ff885a 0x31412d824705fe) (w 0xee413c82d104fa 0x55c0b381470262 0x42403280010542 0xadc1754131900a)) (q (w 0xa860b182d705aa 0x2c0451684bf1595 0x3b41478291085a 0x242416b82d50e3e) (w 0xa84098816b15d2 0x401881df1012 0xf3c031403180ca 0xb8c0ee406382d6))) (q (q (w 0xbac56288130992 0x400a82810522 0x4c63c680650032 0x5f40eec5490549) (w 0xa14088810d172e 0x184c2fb880d1006 0x171428c88110c22 0x25425389110ba2)) (q (w 0xae40fe88150b42 0xa9c403806503c6 0x234c36c86470cc2 0x6400a84c90da2) (w 0x4f42e0410d9026 0x1c7c28588111002 0x9e413b85c501be 0x2c0425e825b102a)))) (q (q (q (w 0x20240008015128a 0x16842e1881305a2 0x182c18f413d80ca 0x6440e282c502fb) (w 0x1b3449b85a1027a 0x43400c80150992 0x55c3b581670e96 0x201409882d105ae)) (q (w 0x194150878d00c6 0x2b6c046413d8002 0x17c409e808d8ac6 0x1b4446982d10f1a) (w 0x4c416b81570992 0x201400c80150542 0x4032803100c6 0x140d6413d9026))) (q (q (w 0x77e12d831f048e 0x200c08881dd172d 0x77c3088613101a 0x20544dc80950476) (w 0x4f429685391602 0x191c04685a10a32 0x55c15384c90db2 0x201409882d705a2)) (q (w 0x6400a82a10f1a 0x4032803100c6 0x2db4026820880c7 0x834158807501e2) (w 0x6940d38195130e 0x1682046c197041e 0x2e7a09ec4f709f2 0x65409e81a1011a)))))) (q (q (q (q (q (w 0x40188063130e 0x52c07c403180ca 0x41458a2305a2 0x2f2031c0650062) (w 0x52c1ef82e115e2 0xa4416b816b0292 0x168455b81a70a7e 0x17c0f781fd0416)) (q (w 0x1e403f80850002 0x18c5cf803100e6 0x138a046c065027a 0xb8e0ec81df8b7a) (w 0x69c13f820b0a2e 0xbfe55b843f062a 0x22ba182c53f16a5 0x1e52185c86905fa))) (q (q (w 0xc2c04a879f05fa 0x132436689370872 0x1b4447430f802a 0x32c1f4830f1266) (w 0xc14174818101ba 0xb0c05781a704da 0xbfc2b1809b0afa 0x5240a583b90522)) (q (w 0xb440ab816b02c6 0x18c5cf808d05aa 0x1a400c8001002a 0x1fc0428065027a) (w 0x18e018807300f2 0xb5c036c14b04f9 0x18c147819f011b 0x18e03280310002)))) (q (q (q (w 0xa8401881310119 0x236031800100ca 0x17c51683d90dad 0x288c1dc828f0522) (w 0x40b582d705aa 0x168202fc06300ca 0xb144a281c50c52 0x19409882d10137)) (q (w 0x55c168878d021a 0x32e032813105ae 0x63c0fe890d0359 0x1d2c07c80cb0136) (w 0x7c0b3814b0ed6 0x4c404682d705a2 0x18c150805f100a 0x7e01880650002))) (q (q (w 0x26042e183e90b81 0x27b428385f50872 0x66c13688d30d6e 0x15f405786a30386) (w 0x13f417e84bd073a 0xa043e38019002a 0x6840ca8069051e 0x19400f87ab0f7a)) (q (w 0x28c2d140318002 0x7bc0f9808705aa 0x17e0d3820b0052 0x6543d980310f7e) (w 0x7c3d587bd0342 0x145a018c00100ca 0x9142d184e30746 0x82c13f81d903e6))))) (q (q (q (q (w 0x101c2e04063834e 0x24ac2e189a50f8a 0x1ef41e783c70f72 0xa643dc408d8f8e) (w 0x55c04685a501ae 0x70c05782d504da 0x12f41e2857d03fa 0xc403e868100c6)) (q (w 0xa3c14080190f6a 0x1eac3de81a1032a 0xc60008065003e 0xf1c22684210141) (w 0x15f42d280af0746 0x1a0403184bd0792 0x1ee2031c7bd00fa 0x28c55c817301ae))) (q (q (w 0x2360ab801f00ca 0x282c1ec83170895 0x26c47d83de8137 0xb5404683c90b4a) (w 0xf142be81fd0b0a 0x6540188063097a 0x1eac14787bd0342 0x17c0008065003e)) (q (w 0x654147803100c6 0x7c3d587bd0342 0x1ee2018c00100ca 0x16f4010405f8992) (w 0x82c13f81f3087e 0xc400281a5088e 0x1eac3de81a1032a 0x860008065003e)))) (q (q (q (w 0x1cac4bc891f00bd 0x146405185f7010e 0xb542d085a302ae 0x82c01481ef03e6) (w 0x654010801d04e2 0x400a82810342 0x1eac3de80650032 0x10fa010c01f0f8e)) (q (w 0xc60fe81ef125e 0x17e0d3819f0979 0xa41078a55010d 0x23600e827c80c7) (w 0x17c10780a300c6 0x2ba02fc7bd0b46 0xb5c02f820b0aae 0x19400f87ab0042))) (q (q (w 0xfe42d640638002 0x26ac30a84ff0f6e 0xf3c3d9839b073a 0x146429085a5175a) (w 0x255c38988d30be2 0x269430f87330e72 0x1eec3d380150f8a 0x69c3df82a70f8e)) (q (w 0x2b6c3dc81730e8e 0x1ef45cf8a070f92 0x1e1c02f856302ae 0xc4031819f0256) (w 0x6400087ab05a2 0x7c032802105ae 0x1844379409b80d2 0xa5429f40a18712)))))))) (q (q (q (q (q (q (q (w 0x1ee40d385a502f6 0x2e7c50387c915b6 0x17c2b181570f7a 0x18c0cf812b0f0e) (w 0x43d582d10062 0x8416b801f0032 0x26c0d740af80ca 0x2bc1c486f30142)) (q (w 0x18c0cf8b9f140e 0xb5c168803100be 0x1ef403280010042 0xcaa010c01f0f56) (w 0x1edc0d280870086 0x9a413d808b08a6 0x181429c852d04ce 0x5cc1e784d10c12))) (q (q (w 0xb4416b801f0f56 0x19400080210522 0x17e05181748063 0x1eac1928195056e) (w 0xb5c00f803105a2 0x19400080210522 0x1a0407587b480c7 0x1ecc4c081db05fa)) (q (w 0xf4c2828503041a 0x66c0ba87bf0146 0x9dc01185190a5a 0x96c15982b10c06) (w 0x18c0c8819304d2 0x1ee426486cd1192 0x1ef400c80150062 0x55c168801f0f56)))) (q (q (q (w 0x4010829105ae 0x5ec022403180ca 0x1f243c380950f72 0x99c2b181fd0256) (w 0x16942d185390a5a 0x55c168801f0f56 0x4010829105ae 0xf74162404580ca)) (q (w 0x18243028ae504ce 0x18e148817109a2 0x6c5d2805f0329 0x11401880630a72) (w 0xb5c00f87ab05a2 0x19400080210522 0x175c30f87c880bf 0x168430185630b86))) (q (q (w 0x1704309816e810f 0x9dc0cd850309b6 0x9a412d8ae50562 0x14b402f87bf0326) (w 0x250404385190a72 0x132436686cf1192 0x11401880630f72 0xb5c1688157054e)) (q (w 0x1eac3de80210522 0x5400c8065003e 0x69c1bc40198002 0x96c301860704ee) (w 0x304340401f84d2 0xa413e8277011a 0x249c3db4021841e 0x1f2430886130f82))))) (q (q (q (q (w 0xb7c00d85d70f0e 0xb4401081a7033e 0x643d587af0522 0x24443f040318002) (w 0x15fc03f8079122e 0xb5c0b5806f1392 0xb1416082910972 0x6400080150252)) (q (w 0x175c2e182a70062 0x1e4346404584d2 0x1bc16289c900fe 0x12e416b816b02c6) (w 0x1064342405f8522 0x187c31085650ade 0x1414283851d1096 0x250435b89ed0872))) (q (q (w 0xbf41ce86a10d46 0xedc1dc8841106e 0x1d3c4b6819b034e 0x1cc5d5820b106a) (w 0x27240f78069010a 0x21143fd883d057e 0x9a4022805f1066 0x400a85c30bae)) (q (w 0xa9c01885a70032 0xa34149800c808b 0xa45bf8bab03de 0x20fc0d3820f0416) (w 0x188c1b9869e80bf 0x255c4a088bf0d3a 0x124c26186cd0d9e 0x20e2031c2fd0766)))) (q (q (q (w 0x169c00a80630c26 0x18e41e88330fa6 0x67c12d89c90779 0x25b413e82791756) (w 0x20fc00083b901e2 0x9c416f40658ff6 0x2c7a043c20f02a6 0x5940438bab0226)) (q (w 0xafc14682de810f 0x20d4042820f1392 0x20dc043883b00c6 0x182c160884b00ca) (w 0x21143fd805f1082 0xa9c01880010032 0x69c16f405f808a 0x18c036820e80c7))) (q (q (w 0x1b6305806e80cb 0xa4416b816b00ca 0x400c804500be 0x75c5d340458062) (w 0x69403187d50bb6 0x2eac107820d033e 0x44c0aa405f92da 0x55c2b280950f22)) (q (w 0x5a402e8790810f 0x1fec043883b02ca 0x210c3ea81531096 0x211410681d903ae) (w 0xa4c1468ba70772 0x69c2fe85fb0bae 0x1fec02f8271034a 0x64018804515b2)))))) (q (q (q (q (q (w 0x44c21340878002 0x235c41d805d0f22 0xedc1ce89570d9a 0x2eac41a874f05fa) (w 0x21c034808500e6 0x69c0d282711082 0x20dc3b78845002a 0xa4c1468ba70772)) (q (w 0x17c2fe85fb0bae 0xc40228ad90ff6 0x9fa02ec0010032 0x83c5d580e7048a) (w 0xfa426d85c0810f 0x27b421c85070117 0xedc1ce86a30d6e 0x1cc41a874f05fa))) (q (q (w 0x1fec00a8069010a 0x70c0e687d4811b 0x23410681d903ae 0x2e9c136827100ba) (w 0xee41468293106e 0x66c00c884500be 0x21c0d38841034a 0x11456c87fb0062)) (q (w 0x75c0c540318002 0x1161218245174e 0x27b421c84d50a0d 0xbf41ce86a30d6e) (w 0x69c1dc8841106e 0x5413f82790336 0x45d580e700d2 0x20d4039874f076e)))) (q (q (q (w 0x1763fd87af010a 0x1bd442585650a99 0xe7441c86a10c1e 0x5417e84dd01ca) (w 0x1cc3a783b700d2 0x1fec3d78085106a 0x210c2718bcb00bf 0x2e9c10581d903a2)) (q (w 0xee4149826d106e 0x90403f808500ca 0x31400080e7029e 0x2114018884700ba) (w 0x1ebc3fd8bab0032 0x20e42da8842810f 0x1094307860d106e 0x69c13688411236))) (q (q (w 0xedc0738079107e 0x21441a80730e9e 0x17406480010482 0x1fec5d58845108e) (w 0x17c420408d8f5e 0x76442184e30a26 0xa4c2fd8837174e 0x82c18f81d10772)) (q (w 0x211c02e80010482 0x2eac00c88450062 0x17604387af0ff6 0x17202fc2fd01dd) (w 0x6404385c3011a 0x97c177405d8062 0x27da043c15504f2 0x39c0e587d502ae))))) (q (q (q (q (w 0x1ebc000801501be 0x7645d3408d906e 0xc4c13c8843051a 0x1f5441c80c507e6) (w 0x554084804904aa 0x6940cf819b0f5e 0x40d3884105fa 0x2804421409b8ff6)) (q (w 0x39c21e812d0d72 0x5417e809b01be 0x83401888470f5e 0x83c0d388410336) (w 0x26e3fd800100ba 0x3c433b804905c1 0x1ebc1ca809b106e 0x83c0d281a7041a))) (q (q (w 0x26e3fd800100ba 0x28622081210631 0xee41468ba703b2 0x9543ea80c504f2) (w 0x69c3d781550092 0x1fec00081a5033e 0x1f5402689b28147 0x20d405180e701e2)) (q (w 0x69c10687af0136 0x402e820f034a 0x272407b405d8ff6 0x1eac0108063130e) (w 0xa445b78ad90032 0x26e2f6800100ba 0x261c4e480f700c9 0xb5c2f68b6f15b2)))) (q (q (q (w 0x71430140a38522 0x2c0415a8627063e 0x26c0b580a300de 0xb5c56c80310032) (w 0x26e02e80010522 0x2c0431381a305bd 0x2a1c0a5806f04fa 0x28e00082910f56)) (q (w 0x2f4134862714a1 0x5ac0a4814b00ca 0xa4416b8ad902ce 0x246c15c8ba480cb) (w 0x18c0d3819f04d2 0x26c05180650042 0xa4456c8b6f05ae 0x17b400c803100ba))) (q (q (w 0x125402a40218002 0x204440088030063 0x9f202ac78d100a 0x4dc01e405d80c6) (w 0x1f540d280ed16fe 0x1ebc000811d0236 0x1244a640658ff6 0x9f406281a514c2)) (q (w 0x61204dc3b904f2 0x83c10681a50092 0xdb2051c0c51756 0x8341bf804b0abe) (w 0x20d40428b3b125a 0x232428282f505fa 0x210428d85f70e42 0x9e40cd8bbb0502))))))) (q (q (q (q (q (q (w 0x212400a806504fe 0x211404d88370146 0x1ebc3fd80210032 0xcfc4ae40a38002) (w 0xbf44b28acc815f 0x1f540248a60817b 0x405180ed01ce 0x14ca051c7fb0f5e)) (q (w 0x146c4b382f505fa 0x66c0d3804d1082 0x2eac3ea820f041a 0x3b407880e7106e) (w 0x1ebc000801501be 0x6442288490ff6 0x28c0aa80cb8042 0x18413e40d78f5e))) (q (q (w 0x32c06b80790002 0x3763fd80210f5e 0x94c07e8b8d0131 0x17c42fb8a9d01c6) (w 0x194c46987910ede 0x20ec35486a302ca 0xbf4077839d12fe 0x2104170851b106e)) (q (w 0x20cc3e98001002a 0x253c41a83b7107a 0x1ebc0a781570ff6 0x2640d380dc8133) (w 0x1fc03c80b10e9e 0x35c0348bab00e6 0x1fec42480a30196 0x6400087af108a)))) (q (q (q (w 0x2b1c2a040998042 0xb8c0d040a38a26 0x9fc14780a309ea 0x264010801904fa) (w 0x25ba065c20b0002 0x17dc21e851905ea 0x153437b88d30d6e 0x1f0430587c90aca)) (q (w 0x28c0ec84db09c6 0x1f0c3e38ba50f6a 0x3ac140828f0516 0x2d5c0c1827701ce) (w 0x74406580df003a 0x54107820b0052 0x26401080190002 0x9f44ee82768197))) (q (q (w 0x70c0ec81a101af 0xa4105820f09ea 0xa406b820e81bb 0x2e9403f87e281af) (w 0x3de145828f0342 0x255c1cd83490165 0x146c1db85f70e42 0x1f1c3df87c10f66)) (q (w 0x1fc04187470f86 0x8400c801500e2 0x3dc0ec818300d2 0x1c614080990002) (w 0x17ac392842f0285 0x182c2e187c10f92 0x17040ec81ef03e2 0x1f0c3e38ba50f7e))))) (q (q (q (q (w 0x39c05f80c30172 0xa2c038824504fe 0x6406b8281051e 0xa4105820f0042) (w 0x404c80cb01ba 0x10ec1f6866680e3 0x3ac0bc87b50cde 0x41434081b30646)) (q (w 0x400a80df003a 0x4e00987bb0f62 0x183c22689c30f6d 0x2b7411d80c90b66) (w 0xb540ab801304fe 0x15341b985650f92 0x264c38985030aa2 0x1c8432e89371192))) (q (q (w 0x29bc2fb82f50e5a 0x1f144c087c10a36 0x1f0c3e387670f7e 0x8400c8001002a) (w 0x21b2009c2810132 0x24cc1db839d05fa 0xb540ab83850eae 0x9bc12380c513a6)) (q (w 0x41458069002a 0x1f6205fc3b90132 0x39c1c1843d05fa 0x247c05f827f01be) (w 0x1c843958957126e 0x400a851b0bee 0x234c04440bf8502 0x1b441a185c70c1e)))) (q (q (q (w 0x13244ac88e101d2 0xb54447815702c6 0xedc13f80c513a6 0x229c455885f01ce) (w 0x2fc42886830eb6 0x26400c8001002a 0x225a044c28100d2 0x255c4e986cd11ae)) (q (w 0xbf413f839d018a 0x21ec3b080e7076e 0x1a443c18867115a 0x8400080150112) (w 0x2261dc80690132 0xb54449815712b5 0xbf413f80c513a6 0x218c43b88a901ce))) (q (q (w 0xee4044875d0d16 0x4c039807f010a 0x540f181d903de 0x32c04c80190002) (w 0x74410780690052 0x2232009c0710416 0x9fc1b580c513a6 0x228c03980e70eb2)) (q (w 0x3dc3bc889f1136 0xa2c00981a1174a 0x640008281051e 0x83c06580990042) (w 0x52c16740138052 0x74060825b0d02 0x4c13e8277063e 0x83c04c800100e2)))))) (q (q (q (q (q (w 0x16a428040138052 0x1adc4f688e30872 0xbf41ce86a311a6 0x225c44a886d076e) (w 0x5446587571266 0x17c43b402980d2 0x400a814701e2 0x1d1a02fc3b502ae)) (q (w 0xecc1db87b902e6 0x7ec234801680e3 0x1ee43a382d50896 0x5e1d683b3076e) (w 0x1f044788b830ac1 0x11a423287c90aca 0xb5422581ef0572 0x7fa044c5630f7a))) (q (q (w 0x6c02d87c103b2 0x56c3e487870aca 0x235c26487470b32 0x16442b180890f72) (w 0x5417e87b5002e 0x1cac48f87290c86 0x141417a850309b6 0x146c0cd87211192)) (q (w 0x643e180210f8e 0x1d9c13881a70f7e 0x67c04c828b174a 0x1f0200bc0010026) (w 0x1f24106856503b2 0x13243a3859900ee 0x643e1801511ae 0x85c0e9864080b7)))) (q (q (q (w 0x1dc3db8747093a 0xd6c17d87870f92 0xa9c00d82b91392 0x1ee404482d50f6a) (w 0x1ec42cb859100b6 0x247c39486430f4e 0xbd428184db0e56 0x66c39088c90a0a)) (q (w 0xa2c5d2876704e2 0x5c3d9819f0132 0x643e1851b0bee 0x400981a70f7e) (w 0x16e01087c7002a 0xae424387990701 0x135c1d284d90036 0x2aa044c7bd05aa))) (q (q (w 0x1d1c03b820d03e2 0xeb404487b911ae 0x2e9400b87b300b6 0x67c04c828b0ece) (w 0x141417a872b123e 0x542fb87211192 0x843e3851b0336 0x69c3df80190f86)) (q (w 0x26416b80010026 0x2bca00bc09914f6 0x234c471824b04a6 0x1d4006405b8da2) (w 0x22bc28d88b88113 0x39c5648b1e817f 0x32e16b80988183 0x53c0a980430301))))) (q (q (q (q (w 0x136431588888087 0x23cc51683e109ae 0x216c056849881af 0x232c447889710da) (w 0x5416a80d71126 0x44c08d8bb90336 0xa2c1dc8043029e 0x2640cf81a5034e)) (q (w 0x54c03980190042 0x400980cb04e2 0xadc5ec40ad802e 0x35e3ee886b0572) (w 0x124c15c82b70f49 0x1dc442c8b9f02b6 0x132406b82fd10ba 0x232448f85050986))) (q (q (w 0x146c2fb84990e56 0x2e3c43b40d785aa 0x2e3c43340dd90c6 0x5406e80d70b1e) (w 0x46c0568bb90336 0xa2c1dc8043029e 0x67c0d281a70502 0x1a400c80210132)) (q (w 0x4065827102a6 0x228a07bc013002e 0xae40d0889f01ae 0x255c36684c30e16) (w 0x2ee40cd801501ee 0x44c08d80ad0982 0xa2c1dc8043029e 0x67c0d281a70502)))) (q (q (q (w 0x32c13880190042 0xb5400980170002 0x184409f40d78132 0x1d6c0ad849507ae) (w 0x217c441879f01d2 0x5406b877b10e6 0x13040588bb90336 0x44c08d8109015a)) (q (w 0x69c1dc8043029e 0x54c039819f034a 0x400980cb04e2 0x1cc48440ad802e) (w 0xecc1db88970ec2 0x1362065c8b310ce 0x23cc51684d713f6 0x2ac0fd82d481af))) (q (q (w 0xed43ae80ab80e6 0x218c00680d71126 0x216a07bc3ad113e 0x21b207cc85d01ae) (w 0x3e417e887101ae 0x1d44055800c81f3 0x3e41d983c310ba 0x10c07b851b11ce)) (q (w 0xeb40d2819b002a 0x32c1dc828b0502 0x9c40d3819f1772 0x2b4000801305ae) (w 0x640108099002e 0x35c1d9888e8157 0x2ac07b889b10be 0x9c41dc8bb90086))))))))) (q (q (q (q (q (q (q (w 0x2b41d682d70516 0x2640108019002e 0x4c0d381a5033e 0x2c7443f40178002) (w 0x253c04d811b10da 0x25b407386bb112a 0x14140c082810dd2 0x83417a804d11ce)) (q (w 0x216c4998b3b13fe 0x232c4478757076e 0x66c0108015112e 0x400981a7034a) (w 0x5c04c816702d6 0x12543aa4043875a 0x247c4a784c50236 0x14140c086e901ce))) (q (q (w 0x27fc10682f5009a 0x1d1428d80851676 0xecc1e187610ea2 0x6400a804311d2) (w 0x69c0d2819b0042 0x58c0ab80010026 0xeb400b809902ce 0x22c40d0896c8087)) (q (w 0x2214090803103b2 0x26c08d831910ee 0x13434580e7129e 0x21459d89ff041a) (w 0x1e84449875d17ae 0x641d68043113e 0x400981a7034a 0x59c0b1816b02ae)))) (q (q (q (w 0x18ca021c0170132 0x12545cb8127067e 0x42404d811b110a 0x2ae0738085129e) (w 0xe4c43b82fd0151 0x12545cb83e9067e 0x541eb8111143a 0x214c3f481a50336)) (q (w 0x2a600081a71152 0x554170806901b9 0x218c05488850236 0x2c407380ab07c6) (w 0x69c45481a50012 0x58c3d080010026 0x1b344ab81670eba 0x2640b588930992))) (q (q (w 0x5c0ab80150032 0x17c0aa40ab8086 0xe4c43b40ad84aa 0x2a41f4833f07ea) (w 0x22140888a1d172e 0x541f18863015a 0x69c4548157034a 0x2a63ae88930002)) (q (w 0xeac46386770631 0x834056c04d0092 0x2ac34580790152 0x69c0d280190f42) (w 0x58c0b580010026 0x10c00b809902ce 0xc642af81208157 0x55404d89b30236))))) (q (q (q (q (w 0x834056818101ce 0x4c0d281a7010a 0x157c22040cb8002 0x26c08d89b30196) (w 0x2b40c080e702aa 0x69c0d28085041a 0xb82065c0010026 0x1a3a06bc0e70012)) (q (w 0x225431d843907da 0x25b435386bb0cd2 0xa04374831101fa 0xbf4473850512ce) (w 0x223c3bb885b10da 0x232c3ef884f1116 0x2c40008015112e 0x46c077885e81bb))) (q (q (w 0x10e44bd875b12ea 0x132436688c9126e 0xabc2e2891081ef 0x183c45740f9802a) (w 0x22ac018888301f2 0x185442c410d8eb6 0x219426e803110c2 0x43428d82fd0a06)) (q (w 0x132436688c901ee 0x175407740f7802a 0x1d8445b82fd159a 0x2407b88ad10ce) (w 0x1324366893702ce 0x32c0d280d701ba 0x69c04c816b0156 0x84009819b0002)))) (q (q (q (w 0x10c00b8157002a 0x45c309888681df 0x26ac21c85050a3a 0x22b4433876105fa) (w 0x3de00a87f11142 0x35430982891105 0x149c3f2885f0eb6 0x3dc2fb84ef0a36)) (q (w 0x59c077896d0502 0x232435f893712ae 0x132436888d30d9a 0x32c0d280d701ba) (w 0x69c04c816b0156 0x84009819b0002 0x10c00b8157002a 0xe6c1a288bc81df))) (q (q (w 0x21e4035870109ba 0x74c4b6817f0c7a 0x1644140828303ce 0xbe44d585030b2e) (w 0x238c28d897b11be 0x215c43d8753153a 0x2134437877310e6 0x190c46980ef0fb6)) (q (w 0x1b4c36889571192 0x35c06e84c90d9a 0x66c01080150162 0x400981a7034a) (w 0x2640b3816b02ae 0x32c0558043002e 0x1a3c1bd805280d7 0x21e401a85c70c72)))))) (q (q (q (q (q (w 0x19da06ec4f31226 0x108403c841304aa 0x3c44f2844b05c2 0x372077c1a7034a) (w 0x3bc42b82f91356 0x19d433e8219050e 0x94c0c4863d0c96 0x17dc17a81e7036e)) (q (w 0x230446185970b22 0x232432188d312f6 0x1b44279866112ae 0x237436c86cd0da6) (w 0x6940cd80150992 0x104a06ec51b0002 0x19dc18b825505d2 0x1e407889e501de))) (q (q (w 0x69c0d287e110da 0x3c404d8676822f 0x1a0c43980790137 0x400981a7034a) (w 0xfa422b88868243 0x279433b81350253 0x21ec3b0807901e2 0x45c09080dd0d22)) (q (w 0x4c0d381a50042 0x58c0b581570002 0x10c00b809902ce 0x37603580cb0156) (w 0xc406f81eb110d 0x225c45b8079052e 0x54456869110ce 0x45e00081a7034a)))) (q (q (q (w 0xd431c80e10875 0x21943ec81890b52 0x79c0db82530ee2 0x230c17e830309e6) (w 0x165c2c885f71182 0x146c4bd88e30a06 0x190c36688c9126e 0x43436888d30da6)) (q (w 0x6940cd80150992 0x552086c001034e 0x259c43f80df0b36 0x225401482fd017a) (w 0x434465888f10b6 0x5406e8437022e 0x55c01081a70336 0x10c0008013034a))) (q (q (w 0x5ac0b380cb0156 0xa603580170132 0x10e42f8841b1149 0x1aec39086310cd2) (w 0xc4407080e301fa 0x259c47386e91192 0x1f8417e803512f6 0x222c447877710b6)) (q (w 0x2f646587df109e 0x6dc0e9860b10d1 0x16442fb82fb05fa 0x238c46088c30b2e) (w 0x40206ec51b12f6 0x33c02980e10126 0x94c0f381890c72 0x23742cb85910bee))))) (q (q (q (q (w 0x190c36c86610cba 0x1b444698a9d0da6 0x252049c0150992 0x22bc157891103a6) (w 0x1f9442880150c16 0x149c17b83be81fb 0x217c3ad8a9d01fa 0x190c46980dd0ef6)) (q (w 0x1b3436986d11192 0x66c00a80bd0992 0x1ac055804302ae 0x59c010816b0052) (w 0x32c0d38099002e 0x2f60008013034a 0x24dc35f88c901ed 0x225c26486cd12ae))) (q (q (w 0x66c0108015017a 0x55c0008013034e 0x5c04c816702d6 0xa406580ab0086) (w 0x27942048128817b 0x443d876101e2 0x3de05b800a81bb 0x26e03c809b0001)) (q (w 0x138404785450735 0x18f40bf86df00a6 0x140c2cb82f903ce 0x232432189ab12f6) (w 0xa14141866112ae 0x237c36c86cd0da6 0x215c3a984c91622 0x1f6c426886f0ee6)))) (q (q (q (w 0x5401a809b10da 0x146c2d380430336 0x59c065802901ba 0x55c04c816b02c6) (w 0x4c0d281a7002e 0x2f409080210002 0xb82014c0ab00d6 0x2f401489130706)) (q (w 0x4c0d381a500d6 0x3da014c0cb0002 0x3bc3d2894d0486 0x74c078827901ae) (w 0xbd417e82f90f2e 0xa1436688c912f6 0x132446e8b110502 0x1e543cd851b11be))) (q (q (w 0x1e4c3c487650f3e 0x32c014879d0f46 0x5ac0b180430156 0x66c04c8021002a) (w 0x4c0d381a5033e 0xa600b81570002 0x1ee43b38a5311bd 0x55c0cf801b02e2)) (q (w 0x69c3df80210f8e 0x5c03880010026 0x26401480190f86 0x14e15a8ba48087) (w 0x1f24035c0b705a2 0xbe40db828103a6 0x234c4bd85970bee 0x1b4c36888c90c86))))))) (q (q (q (q (q (q (w 0x132446e8b110d9a 0x55c0cf819b002a 0x1f1c28d87a70f62 0x4c0d387bf0042) (w 0x1f0c00b80710002 0x23e04c80290032 0xb4412d85bf048d 0x7fa04dc00904f2)) (q (w 0xb245d281d700b2 0x282c35840598516 0x26c140805911ce 0x67c0cd80150ac6) (w 0x1f1c28d87bd002e 0x4c0d387bf0042 0x26400c80290f86 0x28dc3db40598002))) (q (q (w 0x91c05b84090f92 0xb44153825b174a 0x234c2fb828104f2 0x164438387091282) (w 0x67c00a89e500b2 0x843e3851b034a 0x1c400981a70f7e 0x1e1c00c87c3002e)) (q (w 0x1ee400080990086 0x2401487b3011e 0x6741a487c080b3 0x100c3db8a570222) (w 0x18344d2409b8812 0x2f63e289810157 0x184c2e0816f0135 0x238c26d85c3017a)))) (q (q (q (w 0x1c2446488d30a06 0x146c0cd80150e0a 0x69c3df80210f8e 0x643e1801700e2) (w 0xa402187870132 0x26e009800104e6 0x832029c0b700a5 0x1f040ed8b71008e)) (q (w 0x158c02987c90aca 0x9c4168809b0b22 0x146c0cf800900b2 0x69c3df80210f8e) (w 0x5c03880010026 0xa43d980190f86 0x125c16d40478132 0xc0435f84811642))) (q (q (w 0x17dc473872105f2 0x9e43db82810222 0x27941f480c90816 0x11c34080b101d6) (w 0x1e9c0d2819b002a 0x843e3851b0f76 0x400981a70f7e 0x10c3c380190f86)) (q (w 0x18e2021c0290f66 0x6241cc839d0076 0x38407182830d4e 0x239c10a82170dd2) (w 0xbf44be897b12ce 0x1d9c3a380430f6a 0x1c404787b902e6 0x66c04c80150f66))))) (q (q (q (q (w 0x1eec3d387b1002e 0x1efc01087c70a36 0x1f0c0008013034e 0x1f1201dc0190052) (w 0x4cc4d2849d0166 0x19843908b8d11c6 0x232407080e301f6 0x544bd89670dd6)) (q (w 0x146c3dd87a70f62 0x1f243e38283050a 0x164c1dd84768087 0x238c2e781d30b22) (w 0x11e28d87050e42 0xd1c1a783311641 0x1edc3e0849d0fd6 0x74c3e2835b0c22))) (q (q (w 0x1eec3d387b1134a 0x1663e487c70a36 0x250430f84590c41 0x232402c88e30e46) (w 0xc0c17d80470d7e 0xa9c02987c90086 0xa04142828305a2 0x55c0cf819b002a)) (q (w 0x1f0c3dd87a70f62 0x1efc01087c70032 0x1d9c0008013034e 0x5c43c381730e8e) (w 0x10e01480170132 0x1274023c6150f6d 0xabc39286410f82 0xbec18187c900b2)))) (q (q (q (w 0x1c8446486bf11ce 0x1f1c28d80150bee 0x1834305898080a7 0x6f202cc1a70f7e) (w 0x140c02c8053042e 0x17dc39087291192 0x1d9c3a387870086 0x26400a817302e2)) (q (w 0x1f1c28d80170336 0x4c0d387bf0042 0x6401487c30002 0x1d1c03b83a88087) (w 0x132451e8053875a 0x239c39582f5123e 0x146c0ab80150bee 0x28f417a805280e3))) (q (q (w 0x232448f897b0992 0x14e00a87210e56 0x15c4366805b178d 0x129c04a84c50aca) (w 0x1de28d8015055e 0x14c03b8a9d0ecd 0x1e9c3d88157002a 0x74a029c0710f76)) (q (w 0x190c4bd859105f6 0x237436686d31192 0x1d9c1e188d7050a 0x14c3c3816d0e8e) (w 0x1c4140806b0f92 0x26400a80430f72 0x5c0ab819f0336 0x1f1c28d87a70f62)))))) (q (q (q (q (w 0x4c0d387bf0042 0x6401487c30002 0x186c02d40438076 0x165c2c882150aca) (w 0x1b4c46486430a06 0x235c14288dd0d9a 0x5b43a387670786 0x55c00a80530f0e)) (q (w 0x146c3dd87a70f62 0x188c1e086c880a7 0x1edc2b2849d05ca 0x2f430886130f82) (w 0x146c0ab89a50b9e 0x5cc3a387670086 0xb4415381710f0e 0x1ac3e480530f72))) (q (q (w 0x69c3df803b033e 0x1f0c01087c70002 0x4c0cd80170032 0x10e14080990052) (w 0x188430f849d06ed 0x5447187231282 0x1de24e89da80b7 0x1b8c3e087b71282)) (q (w 0x1f1428186110c26 0xa9c02d89a50086 0x1ee40b882d10f0e 0xa0403587c900a6) (w 0x5c0cf819b0132 0x1efc01087c70a36 0x643e18013034e 0x10e01d80290002)))) (q (q (w 0x184c3e080770f6d 0xabc02d80bd0c22 0x140c3c380590f92 0x1ee4464894102e2) (w 0x17dc03887210e46 0x1efc28d803b0086 0x5c01487c30f8e 0x54009819b034e)) (w 0x26401080190002 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,182),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1441967),(10,89),(12,1974448),(13,869298643206914205),(15,616566682824886558957763993775),(16,2039984),(23,153825742750172195952898288667683769876514),(24,4243188036150669606941),(27,133605763907758),(28,1667436721537682882070737874580025130762822053897691054086),(30,74960485199097860952604807),(34,601696894284350887331099902086),(35,15771877466),(42,73148277209932465138008096),(46,75264635363083714307678358),(47,4868176969629423545047417430335505),(48,614088082036014352037395480714),(49,75264635363083714307678375),(50,136354140258459),(54,1094506665880330414),(55,1135039062526664878),(58,828762948898119827),(61,932353985255563403),(64,4746638510286148740834576698703898),(67,74055635504290659795386510),(68,68915560944106289157628051),(69,1099011911687364691),(70,4340911075843693401570751418073158),(72,1040449725315334227),(73,6076927245669953012690832552434039741970666494422437607849990),(75,37388452277731099324008110658832539729),(76,1573040),(80,38884584370724171464149310769110007942),(81,9150666051479267508390),(84,2676394351055606664510410398232997315639640093),(85,1117021910808305779),(86,569514986734718517448069439622),(87,61356343049228447222644762),(93,11551246600748210706652268498372425493480446399953597855596616),(94,9150675018539032436835),(95,9298276032309361516649),(96,828762947488833683),(106,12322816898391328563207),(114,31905021714226775826050789370902544471),(116,579425459885309025342553112655),(119,4908875500567582401174983199154322),(124,4612231017210728128529),(127,576949579437753854169768378502),(140,2609497563135674282560103529651492589317382294),(143,41376785453249355304201380304264609946),(145,1026944424327389391),(147,4198949065107823898001154597191706),(156,16443400371),(160,8117414157133615882380),(183,119861331779735),(188,161630893957126),(190,1139511873076887718),(192,91819019944070),(195,124804368777350),(198,99515601338502),(204,8265082702908995412124),(206,1022603762376493120289075970074),(212,75264635309063060177035447),(213,11677876330),(214,1035923583082487942),(225,15705358563),(229,29319698144468883111936022),(233,2535600817311215543840439949131810),(234,13724936101522781667380),(238,94904698711882854738313242),(239,15705333939),(240,554655169286210679480818860054),(259,6789226065277897228422),(260,596756620066319953411897024646),(287,69823878667341090608521391),(291,133052988022930),(298,986380138286637190),(299,1121514518809747640),(331,255044967790932805512935505942),(336,7121267467952397213853),(341,1711436585998581813),(350,5132053815193506356032459261747372),(355,113646148320254142364581976),(364,297137346941367964621597106216),(367,9187577558973266985127),(368,569517405434962017293123534982),(373,869296445190422700),(376,614091709994199940024247746592),(389,9298194954321929101383),(393,2332742054721546701969483549163546),(399,1089972277175812262),(408,2028466291749516060052333485178886),(410,284758551601751309140934049814),(411,75263602133745853793632416),(424,564568667813847565138505597096),(426,133055739748507),(446,129661279064764051601571852),(451,68916852369334729495330955),(457,4361238062473204929685562686955654),(463,338961451306181086143450959132152340684896),(471,96218677100583),(476,14429921439),(478,1026919683100868776),(483,1085492868750647503),(485,37887561899931094165624133585277804683),(493,62871522186872349894213771),(497,1080987069898670224),(498,105560230518867),(508,2332724719933924086383570313297926),(510,2535581007851665260734022372622370),(512,22747351382618586655590380340840320773455080472718),(514,74962256289213460692205624),(518,7932969247040249004191),(520,1103514963975757970),(526,2535600816102142132265419658395682),(527,126034796753829742013726740),(529,4482910232640235006548538436092063),(555,5030592225995748808007092407631889),(558,911193691685830513700486651984),(582,186346302548755768541633669043863483951232680937439261),(623,194620672491619),(625,16242262243),(628,16242229475),(661,13282196222757367775272),(663,5111763977949840370287294874829008),(666,1121523315976364201),(669,824250002012627091),(670,1080992019110232232),(679,279807093823638639888784769041),(685,1022436975872401546),(698,1058442130840871051),(703,788217355763310608),(733,5050877129616834687132389105590433),(742,37782916796574629366071325),(756,64685206127272410331078795),(790,1117024664621293736),(794,14499438098204019736582),(795,14315123789751604543522),(798,15089887040847405711394),(801,3481969),(803,3547451),(804,12765664863547799822365),(805,14499591230488700059682),(808,1135028616763613340),(809,3547409),(814,3547417),(816,3547421),(818,129359342613637189834522644),(819,14499591248083033849922),(821,1860035030454681622),(824,3187043),(827,968374535870169230),(829,14942313105852063088706),(831,14020088512500852293692),(832,86871217619078),(833,1035908187906162790),(835,1089951383434608754),(836,36574286196931021798768688),(837,1080944184179867760),(839,15052993570294320398402),(840,1116972981198831736),(841,104579868787443079075381340),(842,1022601344229814078840305811543),(844,1657454962584191024),(846,100949254004974105169363023),(850,3481935),(855,14698266738),(859,3449175),(863,3383643),(864,3416411),(869,542282418907747000173245890589),(874,29319845722928921377816598),(875,123708749971630),(883,3481959),(888,13318999609771288756258),(892,3481963),(897,37783212016548399215509552),(901,1135030266030686301),(902,5111781311226121239412233716990152),(905,3383667),(907,3039567),(911,14429831319),(915,824254399991963786),(919,1121523865061171383),(923,8634058125577939419334),(928,614091407762758549366939762834),(972,9298172442926029996188),(980,9298244509318241714380),(1002,105562915291270),(1004,927821796849270862),(1006,963869287847886934),(1015,8117288055794293702795),(1018,209532293924836160822824809563602059799193903767363594),(1019,1135013221050491004),(1122,1139547610493149365),(1123,113813011112078),(1124,3383655),(1125,9150621011627119288416),(1129,3449209),(1131,12987016787981636935697),(1137,13872496542763753201752),(1138,4564057192239613579184868365787192),(1143,74962256293719262833090758),(1152,1697919189174255664),(1153,309521583996834513706558095408),(1156,1013416029701980302),(1157,995401079087431770),(1160,37783211944479808718872593),(1161,963850593868234838),(1163,9297875165764312416380),(1167,3514721),(1168,29319845736440269612777498),(1169,563013731203301405),(1170,1134987379708313724),(1172,2028448957264014187371642338213922),(1174,932356186829086879),(1177,1008893737302753358),(1179,3383639),(1180,26599578134329822517215302),(1181,26599578125322072902254606),(1184,3416445),(1186,98967724851368),(1187,68915892985502365178314899),(1188,70428415436174596618125454),(1189,87420772114510),(1191,932341340804694166),(1195,3383631),(1197,29319698108434585984573454),(1198,27506309415048039130251290),(1199,34760011924706101771681818),(1200,1135013220848730224),(1203,31435871735624143372337174),(1206,1094475876803010707),(1207,1044962120432017583),(1208,1040432130981970062),(1210,8929260079443331440723),(1211,129205501878355),(1213,13208413754460270542886),(1214,614090803520939380733129392166),(1216,1089999763288154211),(1217,8634085096041432768608),(1218,113810124980367),(1220,16711983288),(1222,72543814295617704243101838),(1223,1135039063399211180),(1224,1080987070167130256),(1225,3383659),(1226,36574175475925936020848688),(1228,1040445877024571527),(1231,2028448957264014187361744988487686),(1234,1135043456143368307),(1236,1697920838911279154),(1237,12322888955985366491143),(1239,936862532081139847),(1241,8486466158039661658246),(1242,69521315265629591570571398),(1243,128654740119690),(1244,5111736730875752244242743737704604),(1245,1085473625149415598),(1248,87421510336535),(1250,27808651554922487624187926),(1251,869292046606909552),(1253,96218677321870),(1256,1085497268072218825),(1260,69521130771167260603170950),(1261,14020088508102268911676),(1264,76171329700796180517765298),(1266,8486470663288824971398),(1267,68917073721254765286482070),(1269,13577366650333239574576),(1273,8412728729038447386824),(1278,8412710711340798976150),(1279,936862535503962271),(1281,1044953873692164216),(1282,8560262133282249810035),(1286,968389382498336903),(1287,1121521666642092236),(1290,12885917802),(1292,8966171576498749276358),(1294,29319808829438021958082586),(1295,69521130771167260804972683),(1296,1058442130840731787),(1299,3122240455364105195389349438561857214248787978),(1300,1085492869623087313),(1302,1117016417008984224),(1303,8301904115868982468750),(1304,123709823721632),(1306,981902376980627483),(1307,14020088505352415838237),(1308,1013397337668722827),(1309,977398780709625990),(1310,12987016787981636993041),(1311,3023201),(1314,594281042735798494028914639023),(1319,127007620407462),(1325,114363102093451),(1326,29319845736440270149648410),(1329,37783396492987540009615416),(1331,1139516820946157725),(1336,1540314091594899526),(1339,927837187662864455),(1342,114852565094406983399596124),(1346,1121520017039089872),(1347,15100919969),(1351,1661896989761962076),(1355,1585355586030731344),(1357,968389381894627487),(1358,13872496541112807530521),(1361,1612380482799722594),(1362,16711622830),(1365,1121530462130938039),(1366,16979968106),(1367,11677958250),(1368,8929206035155875692742),(1370,1139543762202845382),(1373,15772008562),(1375,16979968090),(1376,7121294488450515665053),(1378,95667981393953),(1379,127008761258150),(1380,828762947153215635),(1381,8892357587952868163744),(1383,213862662848611),(1385,1053938531213361290),(1391,1121521666105204940),(1394,1121529912375042229),(1395,1135041812513849533),(1396,15101239470),(1402,1044962122311327951),(1405,34156139337730741036646417),(1406,783705506509496349),(1408,1139516821281816744),(1412,1085495067505434827),(1414,1135040712935071945),(1415,1540340479873966102),(1417,9150666047630373167248),(1421,12618090910408166268950),(1424,1558296054712647709),(1426,9334921797191863697568),(1429,16979968114),(1430,1121523863249158325),(1431,9187505493132019638479),(1434,37783211944479808718897181),(1436,1896081971361939544),(1437,936862535235526815),(1440,869295895300276381),(1442,36574175471422335722389542),(1450,986384536802803850),(1451,98416425255046),(1454,8929052894624253919378),(1455,8264974608270527529104),(1460,8633900481444676976775),(1461,1040432681274695830),(1462,788210208669253766),(1463,15369437304),(1464,1062978720112394410),(1467,32342566145363964701524006),(1471,828762947891486858),(1477,9187523507529992044705),(1481,13577312602188029493265),(1483,29319808793404826892607514),(1484,8412584591307564245127),(1490,98967590600862),(1491,105565197271208),(1493,864787346394071183),(1504,69823804974949734867583110),(1509,318541850469825070187335589193043858735206),(1511,788225053686874250),(1520,594278926562126282770917613712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s390224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186400c806f0131 0x298c35740178026 0x1b5c3cc8a310922 0xa841dc82a7145a) (w 0x5c0b582d705aa 0x26400080150c32 0x8400988130f56 0xb5415c82ea802f)) (q (w 0x182c02a402985ae 0x55c3d582a10c1e 0x404c8029150e 0x37c082403b8026) (w 0x68c0e7827d0056 0xa40ab82d11602 0xac1dc803a8057 0x234c2fb8519080a))) (q (q (w 0x235c36c86d10cba 0x59c402876b0e96 0x5c40a8029150e 0x1eac04c8001002a) (w 0x4c4098019101e 0xbec04940178042 0x1c9c0e580350606 0x201c3e5801501be)) (q (w 0xa843c681570ffa 0x59c3a583c30ed6 0xa454388050f56 0x204c28d80010132) (w 0x64009880f0042 0x24c08782a48057 0x140c18182fb0a8e 0x9e40cd823b12f6)))) (q (q (q (w 0x201c3e5802b04fa 0xa843c681570ffa 0x5c14082d1054e 0x1b3446486d90c8e) (w 0x84409851b0b22 0x235c36986430786 0x1dac00a81670e96 0x201400c880f0f56)) (q (w 0x404c8029150e 0xbc4408402b8026 0x140c17a84dd089a 0x3c413e819b12f6) (w 0x5c140802b1002 0x1b3446481570542 0x540b3874b11ae 0x2a1c40287ab0ed6))) (q (q (w 0x146c00080990052 0x4c40780211026 0x68c406880b0032 0x4305831f0c1a) (w 0xa041688b01056a 0x860098099002e 0x84037816b05ad 0x4c3d580170502)) (q (w 0x2aea009c0190132 0x18dc33884df0b5e 0x1884406829d049e 0x201c3e589eb0ae2) (w 0x4c109859509fa 0x200c1f88b2a802f 0x1a3c069841f0c1e 0x1e343b58aaf0ace))))) (q (q (q (q (w 0x93c169863d02c6 0x1eac00a82a703d2 0xa043fe88070f96 0x24a200cc7fb102a) (w 0x4bc141802181a6 0x55c0b1878d0ed6 0xa63fe88070f96 0x4bc3b582510041)) (q (w 0x1e34118874b02ba 0xa416982bb1602 0xa043fe88070f96 0x35414180388043) (w 0x2b141cd810b0e96 0x8c4400894b0ed6 0x1c7c39380690f1a 0x53c0a882bb1602))) (q (q (w 0x4c109800105a6 0x1ff440387cb0f56 0xa608487fb0502 0x58c3c68111157d) (w 0x843fd87ab0052 0x1fec3d585670ad2 0x205436c86610ca6 0x1c4c4a080170032)) (q (w 0x165429485270bde 0x4c10986d30c86 0x130c36786cd12ae 0x58c5334021802a) (w 0x20540108aac8053 0x1b3438985ef002e 0x1b4c32186cf1282 0x5e29480150986)))) (q (q (q (w 0xaa412681dd1019 0x8640881d50c22 0x18f415681e50549 0x1c7401085c90b56) (w 0x106c1b9868f0cf6 0x201c3e58b2108fe 0x1e3455f81110ffa 0x1b3435f86d90c8e)) (q (w 0x234c2fa81d3102a 0x1b4c32185950da2 0x4c10980150986 0xba010c7fd0f96) (w 0x204440685c70b92 0xbac305860d03c6 0x74c40a80210052 0x14a429380170bea))) (q (q (w 0x1f2c3fd87ab0002 0x1b4446987fd100e 0x130c36986430b2a 0x5e0098213002a) (w 0x8f415480d10cc9 0xae378852a8043 0xdec0288011133d 0x27c04e80d3019e)) (q (w 0xac0dd8107020a 0x4408040218042 0x43c31a802d013a 0x9442d8812f016a) (w 0x14ac01586ed047a 0x5401081b90032 0x1ff440387cb0426 0x204430c85c309fa)))))) (q (q (q (q (q (w 0x55c0f180290f1a 0x4c4a2822d0e96 0x68c58082d30ed6 0x231430185d7063e) (w 0x163403780010a32 0x1fec3d58813154a 0x3c403480868023 0xc741938473013a)) (q (w 0x8b40ab874b0022 0x68c580894505a6 0x10ac46285d7063e 0x2a94397860300de) (w 0x190c2ca80171026 0x194c32e86610e26 0x1b3436986cf123e 0x84c00a84c30db2))) (q (q (w 0x43fd87ab0026 0x46260858d0a32 0x8b458082eb05a5 0x1bc00bc1670462) (w 0x16341e1874b0033 0x130400c40218982 0x6fc036831e8033 0x163417582370322)) (q (w 0x400987fb0982 0x50421980da8057 0x12543c68163028a 0x1244317860f1006) (w 0x7d40fb81f900de 0x4400c802b0326 0x4c00084c10042 0x462c687fb0f56)))) (q (q (q (w 0xa7c31b8acf0a99 0x250431182ab14fa 0x27ac38287071326 0x1f2c00982130aca) (w 0xfcc4d4402b900e 0x298c40185f5053a 0x184440886150b8a 0x20044098281002a)) (q (w 0x28b436b8a310922 0x5ac00082910772 0x2042016c7ab0ff6 0x23943ff832d1432) (w 0xac1d683b709b2 0xa0427e802d101a 0x1b5c51884911026 0x414883b9145a))) (q (q (w 0xae3d587fb02d6 0x20444af82f51569 0x1e3440181110c16 0xac40a84bb095e) (w 0x14a436b8a310922 0xee44098801145a 0x8b4169874b0522 0x4c00a81e303ea)) (q (w 0x1fec0b585190002 0xae00888050f56 0xad4017c1bf02f9 0xb4c00080131602) (w 0xe63fd87ab02d6 0x14543cc81a31581 0xb4c01b832d0c26 0x5ac1d684d905d6))))) (q (q (q (q (w 0x185c19689f28077 0x135c01d84e30a22 0x190c2ca83ad09b2 0x20342b289db0e76) (w 0xa9c40480130426 0x20543d5816b05a6 0x43fd82eb0072 0x9e438f88008077)) (q (w 0xb14590825b07e6 0x43fd82eb0f1a 0x1460df831e8087 0x1afc02182b3128a) (w 0x200c409867f0e66 0x204457386150c06 0x2ba4009803b0c22 0x1eac0b582d3054e))) (q (q (w 0x1fec1758039102a 0x644028403b8002 0x135c518803706a2 0xac175803b0922) (w 0x44402816b15d2 0x20243fd87ab0026 0x12fa008c5190002 0x28a456587a90c2a)) (q (w 0x180c13c871f145a 0xb4c134825b0566 0x1eac0b58ae9164a 0x417585191012) (w 0x203c1178233128a 0xae00987fb0022 0x184432e87f51019 0x13142e688110db2)))) (q (q (q (w 0x3e401a876b0bde 0x1c9c253891102ba 0x9e43c6881301be 0x9a412d82b30c06) (w 0x2c941698961054e 0x201c3e587ab002a 0x8d43a585190ffa 0x8cc4a2800105d6)) (q (w 0x1fec008880f045e 0x14601588050026 0x204c121867f1021 0x1b3c301826b1282) (w 0x129c48884c50b86 0x1d2c28c8015055e 0x251400082eb046a 0x44407822f0466))) (q (q (w 0xb2c0ab802b100a 0x1eac0b1878d0026 0x2bd404040538ff6 0x138c40180550222) (w 0x1464306860f0c16 0x203c0158013046a 0x58c3c681570022 0x1663fd87ab00a2)) (q (w 0x204c06f85ef0205 0x1b6430182790cba 0x13142e180cd04ba 0xabc253891100a6) (w 0x1e343b5805912c2 0x54028815702c6 0x8d43a585190f56 0x8cc4a2800105d6))))))) (q (q (q (q (q (q (w 0x1fec008880f045e 0x4601588050026 0x2582015c1631681 0x1462538495157e) (w 0x163400a815d098a 0x4c3fd82350e96 0xfcc08889c480a7 0x184430a88111006)) (q (w 0x2b2c26c84910a5e 0x37c38f88011452 0x2c94169825b04f2 0x14c402816b15d2) (w 0x20243fd87ab002a 0xf6a02cc1910002 0xec51c8339007e 0x9e4248872700b7))) (q (q (w 0x201412d84d909ae 0x59c1d6802105a6 0x16440782370b2e 0x4c10981910326) (w 0x4400087fb0f56 0xb1202cc7050d9a 0x5ac16981f50072 0xe63fd87ab0026)) (q (w 0x84c00080210b2d 0x443fd87ab0026 0x1ac029880e80d7 0xb1a029c7050d9a) (w 0x1b63fd8001002a 0x201403680590071 0x1e34008872100a6 0x132400c8afc80a7)))) (q (q (q (w 0x84035870f123e 0x4c0008015101e 0x26ec00cc7fb0f56 0x1fec0098039100a) (w 0x163402840218f1a 0x3c404880808073 0x200c02a811114ba 0x54306860f0c16)) (q (w 0xe411a874b02ba 0x43c688050032 0x14600987ab0ff6 0x9dc28789850755) (w 0x184412185c10102 0x29741f4802100ea 0x8d43a5815d002a 0x1afc088847f067e))) (q (q (w 0x6401c880300a6 0x1fec000878d100a 0x180a02cc0130f56 0x1134409827d0a1a) (w 0x204402a80f901e2 0x44452e83e900b2 0x401c815d1006 0xabc48885c30f56)) (q (w 0x201400c82350e96 0x5400987fb0f1a 0x204c29686028073 0xe4309881101f2) (w 0x5415789110b86 0x201400c82350e96 0xe600987fb0f1a 0x163401c805112c1))))) (q (q (q (q (w 0x1fec00988050032 0x10c40140398f1a 0x14bc30886151022 0x1c7c59280530d7e) (w 0xd4426b849109b2 0x4169825b04f2 0x64c4048ae90026 0xe40b580210322)) (q (w 0x8da021c7ab0ff6 0x1244021880f00b6 0x1c9c1a884d909ae 0x2ba4169825b04f2) (w 0x6440c9803902d6 0x1fec3d580130042 0x156a010c0011012 0x1ec1d288ef090e))) (q (q (w 0x1b5c26c84d7065a 0x165c3ff8a2d075a 0x643218b93100a 0x8bc394874b101e) (w 0xbac1dc806d045a 0x84c01082cd0522 0x20243fd87ab0026 0x663c680110002)) (q (w 0xa438488d300d9 0x1eac402806f00d6 0x203c00c80110ff6 0x12443f787268043) (w 0x6fc01d827d01b6 0xb4c0fa89450392 0x4009802b0182 0x203c3fd801902c6)))) (q (q (q (w 0xe60108ae90f56 0xc2440a802d0e6d 0x1ffc25d84b1075a 0x190c5c98a310b2e) (w 0x28b4394874b0dae 0xbac1dc806d045a 0x203c01080390522 0x4400982130002)) (q (w 0x1fec3d5801902c6 0xbac01589448023 0x64008822f0466 0x1fec3d580130002) (w 0xb4c12d89b88023 0x440b58019964a 0xbac11989450056 0x1fec0008013045e))) (q (q (w 0x90413a40218f56 0x28340d6827c805b 0xfa4305805501e2 0x12540888a5d0102) (w 0x54306860f1006 0x84402815d0022 0x8cc4a2802b0f1a 0x1d2c000822f05d6)) (q (w 0x1fec3d58013046a 0x16a4551827c8073 0x1540888a5d01e2 0x202c3d580011006) (w 0x1b34464878d0022 0x20444028015098a 0xe1c53b88008077 0xbd413e8b7f0e3e)))))) (q (q (q (q (q (w 0x140c28083e90336 0x185440684dd0b66 0x180c55585190076 0x1c4c40880f91026) (w 0x1b3411d82431192 0x2cd426289b90b86 0xe440a82af094e 0x444058809002a)) (q (w 0x1e34010880502ba 0xbac11989450056 0x1d2c3d58001045e 0x8600987fb046a) (w 0xac11b81670031 0x660c881930516 0x1fec0088021005e 0xbe00080130f56))) (q (q (w 0xdcc18182fb0661 0x297457d8b970daa 0x84c00a83c3092a 0x202c40387cb0026) (w 0x1e6201cc1110022 0x20140b58037005e 0x20043b581590072 0x2dfc06f871f006a)) (q (w 0x6fc3a5831f04fa 0x64401880f0462 0x1eac3fd80110042 0xbe3c680010026) (w 0x1540d680271535 0x29741f4860b063e 0x2a1c402806f092a 0x25140fa82d302ae)))) (q (q (q (w 0x543c68111005e 0x4401080191006 0x400987ab0ff6 0xedc17e893a804f) (w 0x20040a880691296 0x2dfc06f871f022a 0x8c40df874b04fa 0x58c16981f5128a)) (q (w 0x203c4058015004e 0x1fec00880210032 0x9e00080130f56 0x5430886951021) (w 0x1ffc26c832d0e6e 0x165c5c98491075a 0x1ca436b86431462 0x10140368a2d0e42))) (q (q (w 0x8b4400851b0e96 0xa4417583b91026 0x40138281059a 0x1fec3d580130426) (w 0x8440780111016 0xa4420240279006 0x443fd80010502 0x140768b5c805f)) (q (w 0x175c18f81bf035a 0x146c40988c50c06 0x1b4c32185970a32 0xa43c6815d147a) (w 0x5c3a583c3005e 0x400a880500de 0x1fec3d580130426 0x8440780111016))))) (q (q (q (q (w 0x12c43f78b7e802f 0x251416280db037e 0x183c0fa80190182 0x6aa00cc16b05a6) (w 0x20541578a631206 0x124425884af0f1a 0x28b440986d71462 0x6414082910772)) (q (w 0x9c00b816b15d2 0x400a8021101e 0x1fec3d580130426 0x81a008c0111016) (w 0x5440a9804b01da 0x2dfc0d28180802f 0x44424a89208033 0x641b088390043))) (q (q (w 0x5c0ab81610f22 0x1cc000801500ea 0x8745d387af106a 0xcfc00980110446) (w 0xbe1388210804f 0x27fc52d804d129e 0x4076803c806f 0x2d1442040398f5e)) (q (w 0x39c13f80610336 0x400a80390faa 0x212414087af0022 0x41468259006e) (w 0x88c10e8ba700e6 0x4459d82f50026 0x3b45b6403b8f5e 0xec013403d81ce)))) (q (q (q (w 0x1ebc3a7883513fe 0x843aa40278022 0x55c0b183610e8a 0x5404480170032) (w 0x1d64110821b0002 0x89c3a38751010a 0xee19f80110026 0xb3401b803d02a5)) (q (w 0x1d4404289ff0076 0xecc01382270e8e 0x4400980010786 0xf44844027875a) (w 0x3b4007403b810a 0x3e0b58909145e 0x3c2bf82050a75 0x3e3ab874f02d6))) (q (q (w 0x8143ec816b0a75 0x10e03f80851266 0x242451780ed0fb1 0x6201dc16b0076) (w 0x54c16680518112 0x10c01d888d007a 0x2b4a01dc21b0442 0x1f5409281a506be)) (q (w 0xfac2f680ba8087 0x64c4ae832d0536 0x69c11c88370632 0x9fc41c81c10772) (w 0x14062811b04f2 0x253c0b281090086 0xf417a833f02a6 0x20ec0428b3b13fe)))))))) (q (q (q (q (q (q (q (w 0xedc1e0803b106a 0x4c0008015001e 0x9c1d6858d0022 0x39c07687d4801f) (w 0x1cc41d816902a6 0x4c000800f044e 0x1362007c0270022 0x88c05380330676)) (q (w 0x27fc41a83b70e9e 0xeb40a8804b007e 0x280a019c0790006 0x66c19689670a36) (w 0x20dc2f4884101fe 0x19dc4b8821101be 0x296c17a804d129e 0x20d459d89ff006e))) (q (q (w 0xcc0b4874f076e 0x4c00080151076 0x1e40018027075a 0x2cb423a40338022) (w 0xa2c21182d30a7a 0x1d6201bc4290442 0xdc1e5885d076e 0x12c02489ff12e2)) (q (w 0x136426b840d02a2 0xeb42c6800102d6 0xcc110822700f2 0xde0098011001e) (w 0xcb44b3872f1195 0x17a407f888f0336 0x25c410880df10da 0xbd4026894f0cee)))) (q (q (q (w 0x216c59d89ff14b6 0x89c01b8757076e 0x3c00180790066 0x440098001002a) (w 0x9d2007c027075a 0xfcc4ae40338516 0xd7c5b48680806f 0x1a0201dc3a706c2)) (q (w 0x238a01fc08300fa 0x1f1c4d2851b1202 0x10e0098213002a 0x84c04b8a8f0b25) (w 0x1f0430787c90aca 0x1ebc01387b90c2a 0x2762029c00f0026 0x9e413b8023040a))) (q (q (w 0x180c397825f08e2 0x170c0d440238516 0x146429e805305ce 0x427e80430046) (w 0x2e943de83ad0b1a 0x184c3e282210436 0x1f0430787c90aca 0x1ecc01387b90c2a)) (q (w 0x1ebc1138747076e 0x8e00780110026 0x9f42f4802516ad 0x69c5228ac70a2e) (w 0x184c27180230f7e 0x1ef41d6858d0c2a 0x88410d8ba50516 0x1d1c1db87b30002))))) (q (q (q (q (w 0x4400987af044e 0xfc4cc4023801e 0x9dc13e824101ea 0x86c5d2828b034e) (w 0x20c4d740438442 0x2e4312826a80a7 0xb2c0b886510482 0xcb426c84d301ea)) (q (w 0x86c5d2828b0632 0x400980110442 0x2d5c13b40558f5e 0x1541d4820500fa) (w 0x86c5d2828b00a6 0x443d780430442 0x2dda02ac0010026 0xdc3e089810546))) (q (q (w 0x1f141b182f5067e 0x90c34083a9074e 0x251c0cd8205034a 0x1efc02a827d04f2) (w 0x10dc01187b70086 0xa2c3de83ad002a 0x4110821b174a 0x89c3a383b70f66)) (q (w 0x1ee400880130f5e 0x279a011c027001e 0x69434083a706b2 0x1ef413e8947040a) (w 0x88410d8ba50516 0x10bc13989e080b3 0xbcc10884d30966 0xc1c18684430386)))) (q (q (q (w 0xd8c1ac804d088a 0x1a041d483a70076 0x1640758053007e 0xedc3d980230f6a) (w 0x1ef43dc82270e8e 0xeb4013800f0f5e 0x3e00880130002 0x1cbc02683af12f9)) (q (w 0xc3422186810a7a 0x84c00080eb060e 0x1ebc110800f0b1a 0x8e17a80110026) (w 0xc64243832d09a5 0x4c000804300aa 0x8c3d7801100a6 0x4402983a9074e))) (q (q (w 0xfc1208276804f 0xa2c013803b840a 0x44110821b174a 0x9e3d780010026) (w 0x86c5d2828b0075 0x400980110442 0x57c3b3403b8f5e 0x8c3da80438396)) (q (w 0xec1d483a705ea 0x37c02980270f72 0x89c3a3800f002a 0x8e00880130f5e) (w 0x66c12f82df12f9 0x1634109827d04f2 0x2e941458b6b001e 0x1ebc00982210436)))))) (q (q (q (q (q (w 0xbd4013c0010022 0xfa029c0230752 0x8c0298205005a 0x88410d8ba50516) (w 0x1ebc00080130022 0x1e1c00d82d28047 0x130c264849502ae 0x86c5d2828b002a)) (q (w 0x400980110442 0x25bc3df401b8f5e 0xb4a01fc2f505fa 0x9a029c91f152e) (w 0xa2c5b587bf05fa 0x44110821b174a 0x1563d780010026 0x89c3a380150085))) (q (q (w 0x37c00980110f5e 0x165c029870e8087 0xfc3df8519047e 0x5402a804305fa) (w 0xa2c3de800f0426 0x44110821b174a 0xfe3d780010026 0x1f04100835d0ac1)) (q (w 0x2b7c2b284e904ee 0x1cbc3e485db04be 0x146c3e388c50c06 0x165c28c896f0f7e) (w 0x1b4c57d86430ac6 0x1a043b388d702be 0x84c00a80f301d6 0x89c3a387bd001e)))) (q (q (q (w 0x88410d8ba50516 0x43d780130022 0x146c30187c68087 0x235c3b340538a32) (w 0x165c387891f00ab 0x9e43df825f00a6 0x3c109801516d6 0x2e9414582270e8e)) (q (w 0x4c00882210436 0x138a02cc0010f5e 0x9dc510805b8486 0x146c3df81a70a26) (w 0x165c28c872f0f8e 0x1b4c4ad864300d2 0xbd422188d702be 0x3ac02186810ece))) (q (q (w 0xfc3da805901e6 0x1d1c0078213002a 0x86c5d2828b044e 0x400980110442) (w 0xabc33f403f8f5e 0x124435087c91282 0x1a4269839d0c1a 0x1e1c51087c70886)) (q (w 0x1f14271860301ea 0x97c12081710d02 0xb4c17a80250486 0x144c5b5896f04ee) (w 0xa2c3de81a7047e 0x44110821b174a 0x1663d780010026 0xfb430a89230f6d))))) (q (q (q (q (w 0x1ec42b283fd0f82 0x86c5d282490f4e 0x4c00887af0442 0x1ed43c382af0e06) (w 0xb4c3e4846b02e2 0x9a4462872f0f8a 0x14c3e385c30bb6 0x1efc28d851f0a3a)) (q (w 0xa2c007821300b2 0x44110821b174a 0xfc3dc80010026 0x14643d780230f66) (w 0x9e538802680a7 0x2f402cc24304ed 0xa2c28285010336 0x44110821b174a))) (q (q (w 0x1863d780010026 0xd242a782a30901 0x1edc3e081d307d2 0x184c30887c90b82) (w 0x140c3058a9d09b6 0x90c13b819b0ece 0x89c3a387a70f62 0x410d8ba50516)) (q (w 0x18417c85c30d7e 0x238c00887af0442 0x5438488d30f8e 0x84c2cb87051192) (w 0x1ecc029800f0026 0x15cc1be406b8046 0x199c1fc80570936 0x19bc3c385b30c96)))) (q (q (q (w 0x9dc0bc81710476 0x66c0d882d30f6e 0x269428182b50c1e 0x1ac3e280bd0b8e) (w 0x238c2fb806105f2 0x1e9c3d880150f8e 0x2e9414582490f76 0x1ee400082210436)) (q (w 0x1c4c464870f007e 0x255c4d5870911a6 0x84c02985970e0a 0x4c3d782270e8e) (w 0x3c01187b30022 0x2ac41aa811e80af 0x14f42f18257065e 0x11ac3978aab15ca))) (q (q (w 0x9a030c28b150a 0x15c03087b505fa 0x1634000801509fa 0x1ebc110821b174a) (w 0x1ecc01f87b90022 0x165c38289370046 0x3c009821300a6 0x745aa87b6804f)) (q (w 0x1ed407a8b1b0006 0x7606f8aab08d6 0x28c2f880ab09c5 0x9043e2801d0f8e) (w 0x2dac13b824304be 0x234c01387bf034e 0x165c3828709126e 0x1ecc01f87b900a6))))))) (q (q (q (q (q (q (w 0x163410980150046 0x86c5d2828b001e 0x400980110442 0x1c5c1ce401d8f5e) (w 0x26943d980690b5e 0x138c306830d1442 0x90407a8b570f8a 0xbd4012823b0486)) (q (w 0x28c4b7827709b6 0xa2c00781a716d6 0x18b4000821b174a 0x44110801d0b1a) (w 0xaf2011c7af0026 0xb4c26884cf0c1a 0xa8c0ce4027856a 0x48c3d983490a9e))) (q (q (w 0x5bc06180f50806 0x1d1c3de800f0426 0x9dc0d2801d044e 0x86c5d2828b0486) (w 0x43d780130442 0x159413c87b70022 0x170430986110f82 0x9dc0cd850309b6)) (q (w 0x1f244d287c50486 0x234c2f885c3004e 0x165c38287091192 0x5401187bf0a36) (w 0x2e94145800f0426 0x4c00882210436 0x1f1c00e87af0002 0x10ec04585028047)))) (q (q (q (w 0x1ed438289371192 0xbd428d80430b2e 0x66c0d3897d0f7e 0x90c13c827701be) (w 0x3c2c68213002a 0x88410d8ba50516 0x1ebc00080130022 0x9e01187b90f8e)) (q (w 0x10ec28185a90be1 0x1c2449b88c911a6 0x10c2cb87b50e0a 0x25f43df82f50a36) (w 0x400a819b034e 0x163400880130426 0xfe06f87c7001e 0x1ee43a3801500a9))) (q (q (w 0x4400987af044e 0x94510868080a7 0x1efc051896f09c6 0x1b4c32185970a36) (w 0xfc13b824100a6 0xa2c00782130076 0x1f1c000821b174a 0xf8c3dc82210c5a)) (q (w 0x4c3d782270046 0x1f14008801d0b1a 0x6c0238980804b 0x1c3c464891f0a06) (w 0x66c28d85970e0a 0x945b5827d0f7e 0x2e94145800f0426 0x1f1c00082210436))))) (q (q (q (q (w 0x4c3d780230f72 0x1a243df401b8022 0x9c13b85c3034e 0x543e3801b0486) (w 0x2e94145800f0426 0x4c00882210436 0x9da00dc7af0002 0x8e12185db00c6)) (q (w 0x1ee423984430085 0x178c39784d10666 0x69c10080631292 0xb4c13c8277040a) (w 0x163400d801d003e 0x88410d8ba50516 0x1ebc00080130022 0x165c51f8052804b))) (q (q (w 0x180c555851909a2 0x7c169802504be 0x3c2c682130036 0x88410d8ba50516) (w 0x1ebc00080130022 0x2ce4384401b803a 0x22ac28d88b6803b 0x1244324890a803f)) (q (w 0x2c0068b6c804b 0x9e10d82211732 0x4c10980150d11 0x742cb403b801e) (w 0x3c0098213002a 0x2c0068682803b 0xfe110821b1732 0x4c10980151329)))) (q (q (q (w 0xa2c01f4043801e 0x3201fc89b1082 0x3434840478516 0xa4445180070016) (w 0x1e0e3821b0516 0x43ea81a5179d 0x14e00d80111756 0x127459089db07c9)) (q (w 0x4743c88839055e 0x250438286bf022a 0xbc0aa40558e0e 0x15e00d80110002) (w 0x18bc06f85fd0919 0x182c42380251636 0x1543c888391096 0x20ec02b8115023a))) (q (q (w 0x24dc35f891f11ae 0x1dbc00a87050e1e 0x8743a781f903ea 0x2eac4b880530006) (w 0xa345d3801103da 0x20dc00981c70002 0xc4a012c01b0772 0x210c1f9883505fa)) (q (w 0x12c30688391366 0xc02b8109023a 0x20dc4b8803f00a6 0x7b4108819b0772) (w 0x211c008801b1756 0x41468ba70c16 0x55202ac013038e 0x27ac4218b710096)))))) (q (q (q (q (q (w 0x3c10980551096 0x2eac4b8805303f2 0xa345d3801103da 0x6c00981c70002) (w 0x445d5802f004a 0xa345d381ed0036 0x9600981c70002 0x1c14017c9eb1095)) (q (w 0xe7441c89570c1e 0x84c00a82fd01ca 0x20d4034800f0026 0x210c00d8011010a) (w 0x21441b84e31796 0x14e423801b0022 0x16ca02acbc10a2d 0x1174382871312ee))) (q (q (w 0x211c11d8837001e 0x39c13f824500a6 0x2f3c042805509b6 0x71c1468ba70012) (w 0x1400080130022 0x15e00d83b9004a 0x142451d895b073d 0x5402a805705ea)) (q (w 0x1410e874f0772 0x39c13f824500d2 0x245e78085106a 0x4c0e3828d174e) (w 0x9429d81570022 0x24e202bc01b0002 0x2dc417e833f12ee 0x540298057007e)))) (q (q (q (w 0x7b41dc8837001e 0x9fc122800503f2 0x2f3c042883501ce 0x71c1468ba70012) (w 0x440008013004a 0x182c01740538036 0xdc4ab88470e0a 0x84c00a83490d3a)) (q (w 0xbe17e800f0026 0x210c5b88977015d 0xbe00a82fd005e 0x211c4918a0f1409) (w 0x18444bb83571096 0x26cc07f80a10c1a 0x1e445af802f106a 0x42408d81131072))) (q (q (w 0x69c01f815502a6 0x240738053040a 0x8740fc8025000a 0x20dc1468ba703da) (w 0x71c003883f1092 0x4400980010772 0x39c56440078036 0xc1b189b2804b)) (q (w 0xf4012894e805f 0xef2029c0850032 0x7e44c78949118a 0x2dc44ff80f104f2) (w 0x2b44e58363005e 0x662017c0850006 0x54c52d81150232 0x2b44e580f10cee))))) (q (q (q (q (w 0x14c01780850006 0x16344c6860880af 0x29400d8011010a 0x1861d08b8b0026) (w 0x1cdc50f832d0c11 0x3fc00b835900c2 0x2b401780571366 0x21402980030012)) (q (w 0x440098001106a 0x5e41f801b0b1a 0x37c42585d700b9 0x1c14423843d13d6) (w 0x1a8c4ab83f30d6e 0x5417e869d1272 0x4400982130002 0xbe1a4800f0b1a))) (q (q (w 0x6944f2813900c5 0x4078827904fa 0x15e00d858d0022 0x17610081db16fd) (w 0x1ae42b086430d31 0x13a449c8439067e 0x210c02e861112ee 0x15c41b82fd005e)) (q (w 0x5427e8017072a 0x4400982130002 0x5e41c801b001e 0x72435b8b0f12dd) (w 0x138c2a880450dee 0xe541a4805509b6 0x40d38013002a 0x74442188370022)))) (q (q (q (w 0x20ec26885ba805f 0xeac0a882f5011a 0x124017883513fe 0x1e42ba8971009a) (w 0x2dfc06f80ed01e2 0x21040d38b6b04ee 0x440008839002e 0x8e200bc01b001e)) (q (w 0x29427181d70a6a 0x27fc309861512e2 0xd8433b81511366 0x2140298003023a) (w 0x64418f402f906a 0x20ec51c86130472 0x77c02a8841052e 0x54406f883702ae))) (q (q (w 0x9f413b80030cee 0x8040f689b70092 0xe5400780150406 0x163400d8017005e) (w 0x15e00080130022 0x16541cc85450a0d 0x1ae432186a50dce 0x5540cd80df087a)) (q (w 0x5403c811d0422 0x3c00880130426 0x55202ec2fd0036 0x604102825501ce) (w 0x1400c406196fe 0x174420400580c2 0x1634017805712e2 0x1e408e8677106e))))))))) (q (q (q (q (q (q (q (w 0x40098017000a 0x1854421801b0022 0x160038849002e 0x13c247838f00cd) (w 0x17414b8890802f 0x55406f800f002a 0x1e408e815102ae 0x2bea017c01b0022)) (q (w 0x22bc45380578aca 0x84c00a875b111e 0x15c3a8405d8026 0x5442d886910c2) (w 0x21b202bc0130426 0x5a030c7970d96 0xbc208805706c2 0x25c4108805d00c6))) (q (q (w 0x8c0ab8009044e 0x88410d8b6f0016 0x1854307858d000e 0x5440b5816300c2) (w 0x408e8677000a 0x3c00d801100f2 0x15200bc0130426 0xce429e847317c2)) (q (w 0x9dc2008aab0c06 0x138c00b8201009a 0x2400182270c2a 0x58c0b581550cee) (w 0x86c5b7800b0046 0x4740a880070442 0x4c002801b00f2 0x5e00080110b1a)))) (q (q (q (w 0x22b414b89b510cd 0x190c2cb851912de 0x72c26482f50da6 0x5ac00b887b112e) (w 0x5540a880df02ae 0xc03c811d0cee 0x4c1098001002a 0x6c002800f0022)) (q (w 0xbe4518050802f 0xbe017898900a1 0x1c00d8001002e 0x4400282210436) (w 0xbc00040178026 0x88410d80070036 0xbe0098011000a 0x11cc134816b05a5))) (q (q (w 0x3c439786030856 0x21fc58d886c80a3 0x5ac2648057912a 0xb4c49b891f02ae) (w 0x165c11f87050e1e 0x5402885190a7a 0x37c00b800f0426 0x2c011801b01e2)) (q (w 0x884017821b1312 0x163400280070026 0x2162028c0010022 0xc0c2b787d70662) (w 0x10f44ba830b05fa 0x2e5c43540618876 0xcfc0308797146a 0x9dc100804f131a))))) (q (q (q (q (w 0x2314196825f12de 0x13bc28c872f0c06 0x24dc32185970b2a 0x5426486cd0da6) (w 0xd400b800f0426 0x8c07880df00f2 0x19c18e80010b1a 0xac113805105ce)) (q (w 0x88401789890016 0x4c008821b000e 0x51c002816b02ae 0x146446240618036) (w 0x190c4e285970e16 0x21b435c811107e6 0x225402b887f0f36 0x84c00a816b00c2))) (q (q (w 0x3c406f8017001e 0xac000858d0046 0xbc10d89890016 0x1c00980110442) (w 0x2cb2011c01b000a 0x8c19b82d30672 0x44c4800b00a2 0x14110821b000e)) (q (w 0x8e01780130022 0x1462e086110385 0x27141f483f3116e 0xad408888b9093a) (w 0x1e8c11f826904b6 0x1c00a802b05a6 0x21ec00b888701be 0x2c00d800101e2)))) (q (q (q (w 0xbc10d80231146 0x4c00880050442 0x219c0dc82d880c3 0x190c0938a270b2e) (w 0x1b4c17a83730cba 0x44424a8b970db2 0xfac46b81cb15f6 0x58c22b88970f46)) (q (w 0x21ec030815702d6 0x22843b088870f06 0x3c401187f110aa 0x84c000801501be) (w 0x14113801b001e 0xd400b80110026 0x2c4c2244023805e 0x2e5c43d833f0726))) (q (q (w 0x1e8c1f483f30222 0x16340ab816308ae 0x1d8413e8003001e 0x225c00b8887044e) (w 0x22dc00d80791212 0x86c451800b0486 0x440028221005e 0x401182790026)) (q (w 0x2c12d82d3000e 0x14110821b1146 0x9e4008802f0026 0x5e00380010046) (w 0x2624031825f0015 0x8c13e8279002e 0x1410d8221005e 0x440098001000e)))))) (q (q (q (q (q (w 0x18344c140058b1a 0x171446488990a06 0x223c2cb801d0e0a 0x4c10988951196) (w 0x1e00285ed001e 0xfa431789fd0725 0xc450e861710e6 0x158c3cf888316e2)) (q (w 0x165c2ca851b003e 0x1c26486d30c86 0x554084811d0096 0x90c12d82d302ae) (w 0x9e40cd820104be 0xa2c0158b6b04fa 0x84c0008015032e 0x142f6800f0026))) (q (q (w 0x4403c89090006 0x182c3fb40078036 0x1c3c48f84c30926 0x146c30985971102) (w 0x2dac13c889b048e 0x3c1098001002a 0x2c4468009000a 0x4c110821b000e)) (q (w 0x6c00880791212 0x1c1668152800f 0x4c008801b00f2 0x144c27a83bc800f) (w 0x146c01f81a704fe 0x414080430a32 0x44110821b000a 0x940aa40178026)))) (q (q (q (w 0x5c13e8019040a 0x4c008801b0002 0xa2c03a8018802f 0x40038017003f) (w 0x1202003c0110036 0x113442183e90692 0xbf40fc883716e2 0x24b40b488350472)) (q (w 0x64264804b1076 0x19401281571072 0xbd40aa81530212 0x1afc464891f12f6) (w 0x146c2cb87050e1e 0x66c102819f0402 0x545b5827d1082 0x4400982130002))) (q (q (w 0x1c00d800f0b1a 0x210200bc0050bda 0x96428d827f034e 0xa040e3829b0086) (w 0x4c0008007002e 0x1e00285ed0022 0x55c0ad813b0f21 0x25bc41d82f50396)) (q (w 0x12402088411472 0x84428c851b0472 0x10c0c9826104c6 0xa040e3829b04e2) (w 0x3c2c68013002a 0x1dbc00285ed01be 0x3b43ea80111756 0x1c078883701ce))))) (q (q (q (q (w 0x28a00bc01b0002 0x144a011c04509c6 0x6440e482470b7a 0x9dc2c680130046) (w 0x142f68211002e 0x3b43ea85751756 0x400d800701ce 0x19ac38240178022)) (q (w 0x146c41a859705fa 0x84400b8841015a 0x3c0098213002a 0x445d5800501be) (w 0x20dc07380ed0faa 0x6c000800701e2 0x136c2e08846802f 0x10ec28183e90b52))) (q (q (w 0x165c38289371192 0x210401d851b0b86 0x5c0cd81a704e6 0x4c1098015106e) (w 0x37c002800f0022 0x6c000800701e2 0x235c0b58894802f 0x1e04432875f00f6)) (q (w 0x60426d85a90b82 0x3b407382fd0a06 0x66c00b82270036 0x413980110026) (w 0xfa4387891f1192 0x24dc21e82f50876 0x5400380df0e0a 0x8e002801d0b86)))) (q (q (q (w 0xbdc24e83fd0c45 0x47442f830b1106 0x1ec3cf82a7056a 0x5ac01582d302a2) (w 0x235c54e8027111e 0x1dec341889b0fca 0x106c12980230eb6 0x39c002801d0086)) (q (w 0x5c113801b01da 0x4400981a7040a 0x1c3c48f800104e2 0x1c2446987071282) (w 0x10f417a843b05ba 0x1c06f8705126e 0x74c3114023802a 0xc2c441849d0c42))) (q (q (w 0x1e7c15382b5023a 0xac169815100f6 0x235c01388cb02d6 0x1dec341889b0fca) (w 0x146c29385290eb6 0x10f416e82f50046 0x24dc48f89410876 0x54382870f0e0e)) (q (w 0x39c06f80050bda 0x5c113801b01da 0x4400981a7040a 0x8e000800704e2) (w 0x18bc135843101b1 0x74c05f8029056a 0x14a429385ed0b86 0x146c3f288510ac6))))))) (q (q (q (q (q (q (w 0x183c3058974804b 0x2dc41b288828053 0x27ac20e88a707d6 0x146c3f288510ac6) (w 0xbc01480be805f 0xa6124851b0bda 0x220c20e84970c41 0xa9c15a811d017e)) (q (w 0xac16981510f3e 0x1b3446b88cb02d6 0x10ec35a89371282 0x9c12480250052) (w 0x1a0c44d88510fca 0x165428d875b0ef6 0x84c00a80230b2e 0x37c00285ed001e))) (q (q (w 0x89c00d80ed01ce 0x8040d38205002e 0x9cc13880110026 0x28da011c0070002) (w 0x21f443582f903a6 0xa9c15a811d10ae 0xb4c0a8807b0f2e 0xbd4436816b0056)) (q (w 0x247c4a0897b11ae 0x1c3c38382851192 0x146c2cb80430e0a 0x1f6c42688730076) (w 0x1d4c3ee89130ee6 0x8140d382710046 0x3c10980150336 0x3c407680e7000a)))) (q (q (q (w 0x89c00d8001000e 0x4400b82210436 0x171443e40238026 0x2b4432402590f2) (w 0x22ac03c82fd0422 0x2b410840298d0e 0x171449289170616 0x54012843d0052)) (q (w 0x3b407380df0022 0x6c000800701e2 0x24dc002801d0046 0x4c10985970e0a) (w 0x183c02b401d801e 0xb4c0ab816b0992 0x54121825b003a 0x6c00380f101be))) (q (q (w 0x247c3828937002e 0x4c10985970e1e 0x10c1408277001e 0x760118001000a) (w 0xbf410880ad10b9 0x6444d843d00f2 0x5400e83bd0fba 0x3c407680e701be)) (q (w 0x88410d801b000e 0x1c1449b8011002e 0x3c00982130b2e 0x14021828104ee) (w 0x2a007c0230002 0x6427a857500b6 0x17b42c6800f0146 0x86c00d800701ce))))) (q (q (q (q (w 0x4c00880170442 0x14021828104ee 0x3a2007c0230002 0x55c0b5805d0c1e) (w 0x15d4113802b05a6 0x86c44d800b04b6 0xfc13b80170442 0x844056885f0026)) (q (w 0x3b434180790046 0x6c008800701ce 0x14007851b0002 0xa2c02c84e2801f) (w 0x13d40c3800b0aea 0x884011800f0146 0x39c07680170436 0x6c00285ed000e))) (q (q (w 0x4400980010b1a 0x2cbc4c88472800b 0x28c02a8aab13fe 0x97c12184e3158e) (w 0x13402482770cee 0x15d400582110516 0x1e0d3800300f2 0x1a2c00c828b1731)) (q (w 0x2dfa007c229113e 0x227c003800f008e 0x89c114821b0442 0x39c0c64007834e) (w 0x964146827f0072 0x87c5d3800116fe 0x440028845044a 0x16744ff400f8026)))) (q (q (q (w 0x20ea00bc51300aa 0xeb41e782f5011a 0xc42289ff0756 0x8440248677009a) (w 0x14003800f00f2 0x4400081a70026 0x293c18a896e8033 0x274200dc1a70b3a)) (q (w 0x1ae437c854d0ac6 0x5417a8315087a 0x19dc41b8005108a 0xd242a8401d8002) (w 0x184c39088391326 0x744b785190bee 0x7442ba8843002a 0xa04026801709b6))) (q (q (w 0x20d406f828d1092 0x96413f80190036 0x19dc112821f174e 0xc03c82110092) (w 0x1c42281a7001e 0x40098011000a 0x5c271824304ee 0x84402680490cee)) (q (w 0x3c00180790aea 0x211410f8225174e 0x4c00081a7000e 0x1ea2003c0050022) (w 0xa5a00bc59f0722 0xeb434e4019876a 0x20e43088843002e 0x1ae4352860b0c26)))))) (q (q (w 0x259c027843d0a32 0x9e40cd820101be 0x25b412187d504ee 0x89410f8ba7002a) (w 0x82441a82fd0026 0x210400288450022 0x433b8837000e 0x59400c883a802f)) (q (w 0x15ec033815102ae 0x1c420801516e2 0x2114115874f043e 0x20dc0098011000a) (w 0xcc0010cee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,182),(2,113),(3,1892511),(5,1026919682631073931),(6,1026919682631073939),(7,105564257640586),(8,174),(9,176),(10,89),(11,601699916930963826431711363206),(12,39050169898342201703652864898724651030),(15,7121267470701243392138),(16,3579078226249221668893),(19,8412584591307564245134),(22,6789226077373867409555),(25,7121267470701444776086),(27,34759975017706604842237978),(30,6752296548333794738314),(40,1099011915177935026),(41,7637780809464249835658),(47,4868176969629423545047417430335505),(49,75264635363083714307678375),(80,38884584370724171464149310769110007942),(84,2676394351055606664510410398232997315639640093),(106,12322816898391328563207),(119,4908875500567582401174983199154322),(188,161630893957126),(225,15705358563),(240,554655169286210679480818860054),(260,596756620066319953411897024646),(368,569517405434962017293123534982),(410,284758551601751309140934049814),(476,14429921439),(483,1085492868750647503),(698,1058442130840871051),(756,64685206127272410331078795),(805,14499591230488700059682),(814,3547417),(827,968374535870169230),(837,1080944184179867760),(841,104579868787443079075381340),(846,100949254004974105169363023),(850,3481935),(864,3416411),(883,3481959),(892,3481963),(902,5111781311226121239412233716990152),(928,614091407762758549366939762834),(1123,113813011112078),(1156,1013416029701980302),(1174,932356186829086879),(1179,3383639),(1184,3416445),(1198,27506309415048039130251290),(1199,34760011924706101771681818),(1203,31435871735624143372337174),(1206,1094475876803010707),(1211,129205501878355),(1241,8486466158039661658246),(1248,87421510336535),(1251,869292046606909552),(1266,8486470663288824971398),(1279,936862535503962271),(1290,12885917802),(1299,3122240455364105195389349438561857214248787978),(1325,114363102093451),(1412,1085495067505434827),(1414,1135040712935071945),(1421,12618090910408166268950),(1437,936862535235526815),(1462,788210208669253766),(1483,29319808793404826892607514),(1491,105565197271208),(1493,864787346394071183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s390224 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x76c5b6803d0059 0x64027401b8402 0x6c0aa80df007a 0x4c112821f174e) (w 0x433b8209106a 0x1c00288450022 0x15b4307884a8033 0x3540bc866f0c96)) (q (w 0xd242cf8839075a 0x7442a685510ac6 0x66c0da85190422 0x1b9c37c85070a02) (w 0x5421e86b90d4a 0x8ac3a7883d0fa6 0x89410f8ba70492 0x4c0088005108a))) (q (q (w 0x433b883705fa 0x6e003884109ba 0x211c00c88431382 0x441048835002e) (w 0x19dc0038005108a 0xeb438640178002 0x20e417482ed0d3a 0x17043058613081e)) (q (w 0x6c35c88470d4a 0x55406f80e7087a 0x20fc00a88430386 0x2104104883505fa) (w 0x96433b8837000e 0x400b828d04ca 0x2114112821f174e 0x660098011000a)))) (q (q (q (w 0x55401e82710ae9 0x400880170032 0xeb42aa859e802f 0x1ae428c86a50732) (w 0x20d417e843d12ce 0x542ba83630336 0x20dc0088005108a 0x55406f80010cee)) (q (w 0x660038841067e 0x184c1b3837f1611 0x6c4b388470a32 0x211400a839505fa) (w 0x37c33b8837000a 0x8440cd80191086 0x554008803d009a 0x40038841002e))) (q (q (w 0xeb41e781e08037 0x760028845002a 0x182c00e8b0d0bd1 0x21140008335108e) (w 0x20e441b8011000a 0x211c2ee85c0803b 0x24dc21d8b1b07d2 0xf1c41d84c90d9a)) (q (w 0xbd459d83ad079e 0x54441c8157003a 0x9cc00d883506c2 0x210c0e182110336) (w 0x37c01e8019009a 0x19dc41b801702aa 0x210441f8001002a 0x89410f8ba7000e))))) (q (q (q (q (w 0x4c0088005108a 0x1e440ab8b96802f 0x46c08981531072 0xf3c5b6803d1076) (w 0x2cec19f804b075a 0x21140088001125a 0x6600b8109000a 0x14c0a9811502ed)) (q (w 0xe8410483b901e2 0x8ac0038001079e 0x4c0088005108a 0x9e200dc019002e) (w 0x25dc4ae401d8772 0x20e400e88370142 0xf419f82410236 0x6c52d89ff16da))) (q (q (w 0x5441a801905ea 0x87c5d380070002 0x440028845044a 0x6600b81090026) (w 0x9044b6826500a1 0xd2424e8a148037 0x8e00a803712be 0x8c42380c70035)) (q (w 0x20dc41c879105fa 0x2db4170811b0226 0x2e9c00388410002 0x144228225043e) (w 0x5c08480130022 0x257200dc019072a 0x70c1a485c107d2 0x20dc17e86111086)))) (q (q (q (w 0x90c13c801d04ca 0x1c4208001002a 0x2114112821f174e 0x960098011000a) (w 0x104c07782e9062d 0xa60088001082a 0x20da015c2fd0045 0x211c014802b13ca)) (q (w 0x84441c8791004a 0x24024811d022a 0x1c42080110036 0x641ca80170212) (w 0x1a4c2e185c08037 0x212c157849d0c42 0x250428384db0c16 0x9cc42386e70d82))) (q (q (w 0x8c35c86b50336 0x10f410888390f22 0x12408e811505fa 0x37c078803d106e) (w 0x5c08480190036 0x1c4208001002a 0x90413f40178022 0x5c5d5820501ce)) (q (w 0x89410f8ba70002 0x4c0088005108a 0xc0d2800e802f 0x3e0088001002e) (w 0x9c145811d00a5 0x5e114889f010a 0x214013828b00a5 0x440028229113e)))))) (q (q (q (q (w 0x6600780010026 0x90c1f380630e81 0x3c400e890904be 0x296c46382111366) (w 0xc00480490096 0x89c00380170032 0x227c04280270516 0x4c00880050452)) (q (w 0x2212001c00f0002 0x1e8419f83610042 0x5ac0b189b31126 0x544076803d02ae) (w 0x214001867702aa 0x1c0028001002a 0x4c008800f0452 0x17c0b588928007))) (q (q (w 0x89c3ae815502a2 0xc43180071152 0x4c008800f0452 0x4403c8009800a) (w 0x341208032802f 0x81434580e7001b 0x400b800900fe 0x8a444f82210436)) (q (w 0x140098011001e 0x534006868a8013 0x88410d807f040a 0x9a006c229113e) (w 0x227c000800d003e 0x4c008800f0452 0x54a006c009000a 0x242444983b50152)))) (q (q (q (w 0xc43182270eba 0x1e8403c80490422 0x8a4004800d022a 0x140098011001e) (w 0x17bc1b98a26802f 0x1274310862308fe 0xad403188b51166 0x250416982a704d2)) (q (w 0x1af435a865d0d82 0x21dc17e843d12ce 0x37c07881470efe 0x22143d0819b002e) (w 0x47408a828b0422 0xd403c800b0092 0x218c0048109001a 0x227c44e88a90006))) (q (w 0x8843ae87e910a6 0x3c11382290436 0x4c0008015000e 0x1eba000c0050022) (w 0x440028001138e 0x26 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h55 h59 h61 h76 h95 h97 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have good : Claims4 f s390224 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4023 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1156,Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z344,Z4126,Z344,Z344⟩,Z1394,(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z587,Z1765,(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),Z2789,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4041 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,(R u98 Z2145 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z382,Z4149,Z382,Z382⟩,(R u31 (R u29 Z1458 29) 31),Z2342,Z3682⟩,⟨(R Z667 u93 93),(R u34 Z1802 34),Z2655,Z3858⟩,⟨Z950,Z1985,(R (R Z2907 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4073 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1264,Z2200,Z3333⟩,⟨(R u65 Z446 65),(R Z1549 u93 93),Z2435,Z3735⟩,⟨Z721,Z1854,Z2699,Z3881⟩,⟨(R u82 Z998 82),Z2030,(R Z2962 u123 123),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4109,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1325 82),Z2242,Z3458⟩,⟨Z516,(R u34 Z1719 34),Z2512,Z3784⟩,⟨Z805,Z1893,(R Z2749 u119 119),Z3916⟩,⟨(R Z1075 u93 93),Z2060,Z3004,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4027 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1176 u95 95),Z2102,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z349,Z4132,Z349,Z349⟩,(R (R Z1416 u27 27) u32 32),(R u125 Z2312 125),Z3635⟩,⟨Z618,Z1778,Z2623,Z3828⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z2804,Z3941⟩⟩,⟨⟨⟨Z139,(R Z4045 u27 27),Z139,Z139⟩,Z1217,(R u98 Z2154 98),(R u125 Z3212 125)⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,(R u29 Z1506 29),Z2348,Z3688⟩,⟨Z671,Z1824,Z2665,Z3862⟩,⟨Z962,(R (R Z2009 u111 111) u119 119),Z2920,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4077 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨(R u65 Z452 65),Z1644,(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨Z752,Z1866,Z2710,Z3899⟩,⟨(R u82 Z1009 82),Z2041,Z2969,(R Z3980 u15 15)⟩⟩,⟨⟨⟨Z300,Z4113,Z300,Z300⟩,(R u82 Z1332 82),Z2254,Z3495⟩,⟨Z551,(R u98 Z1736 98),(R Z2538 u97 97),Z3791⟩,⟨Z812,(R Z1900 u97 97),Z2757,(R Z3921 u76 76)⟩,⟨(R u18 Z1094 18),Z2064,Z3016,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4031 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2114 u97 97),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z357,Z4136,Z357,Z357⟩,Z1427,Z2329,Z3642⟩,⟨(R u29 Z628 29),Z1791,(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R (R Z2880 u55 55) u64 64),(R Z3946 u32 32)⟩⟩,⟨⟨⟨Z159,(R Z4049 u27 27),Z159,Z159⟩,Z1225,(R u98 Z2161 98),Z3317⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,Z1520,Z2359,Z3708⟩,⟨Z695,(R u98 Z1829 98),Z2680,Z3868⟩,⟨(R u18 Z972 18),Z2018,(R (R Z2935 u59 59) u61 61),(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z249,Z4091,Z249,Z249⟩,(R u18 Z1302 18),Z2227,Z3397⟩,⟨Z471,(R (R Z1654 u95 95) u128 128),Z2479,Z3760⟩,⟨(R (R Z774 u95 95) u111 111),Z1875,(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨Z1023,Z2046,Z2978,(R Z3984 u27 27)⟩⟩,⟨⟨⟨Z332,Z4117,Z332,Z332⟩,Z1375,Z2266,Z3512⟩,⟨Z557,(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z819,(R u34 Z1910 34),Z2768,(R Z3928 u76 76)⟩,⟨(R u82 Z1108 82),Z2070,(R (R Z3092 u59 59) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4036 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1203 u23 23) u32 32),(R u34 Z2122 34),Z3177⟩,⟨⟨Z375,Z4140,Z375,Z375⟩,(R Z1444 u76 76),Z2337,Z3665⟩,⟨Z653,(R Z1796 u97 97),Z2647,Z3839⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1979 u47 47) u55 55),Z2897,Z3951⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4069 u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1234,(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1541,Z2370,Z3721⟩,⟨Z707,(R u98 Z1839 98),Z2691,Z3876⟩,⟨(R u18 Z985 18),Z2025,(R u125 Z2945 125),(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z283,Z4104,Z283,Z283⟩,(R u82 Z1316 82),Z2233,Z3436⟩,⟨(R (R Z507 u66 66) u76 76),(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u111 111) u128 128),Z3764⟩,⟨Z788,Z1882,Z2736,Z3911⟩,⟨Z1053,Z2054,Z2994,Z3994⟩⟩,⟨⟨⟨Z340,Z4121,Z340,Z340⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3569⟩,⟨Z567,Z1752,(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z2781,(R Z3933 u76 76)⟩,⟨(R u82 Z1115 82),Z2083,Z3111,(R (R Z4017 u23 23) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1158,Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z345,Z4127,Z345,Z345⟩,Z1410,(R u125 Z2308 125),Z3620⟩,⟨Z588,Z1766,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z2794,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4042 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R u98 Z2148 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z388,Z4150,Z388,Z388⟩,(R u31 (R u29 Z1461 29) 31),Z2343,Z3683⟩,⟨(R Z668 u93 93),(R u34 Z1803 34),Z2656,Z3859⟩,⟨Z952,Z1991,(R (R Z2909 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4074 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1265,Z2205,Z3335⟩,⟨(R u65 Z447 65),(R Z1550 u93 93),(R (R Z2456 u47 47) u64 64),Z3737⟩,⟨Z722,Z1855,Z2700,(R Z3895 u76 76)⟩,⟨(R u82 Z999 82),Z2031,Z2965,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4110,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1328 82),Z2243,Z3488⟩,⟨Z521,(R u34 Z1720 34),Z2513,Z3786⟩,⟨Z806,Z1894,Z2753,Z3917⟩,⟨Z1076,Z2061,Z3007,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4028 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1177 u95 95) u119 119),Z2103,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,Z1421,(R u125 Z2321 125),Z3637⟩,⟨(R u29 Z624 29),Z1780,Z2624,Z3829⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),Z2805,Z3942⟩⟩,⟨⟨⟨Z141,(R Z4046 u27 27),Z141,Z141⟩,Z1218,(R u98 Z2157 98),(R u125 Z3213 125)⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,(R u29 Z1507 29),Z2356,Z3697⟩,⟨Z692,(R u98 Z1826 98),Z2671,Z3863⟩,⟨Z963,(R (R Z2010 u111 111) u119 119),Z2922,(R (R Z3963 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4078 u32 32),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3349⟩,⟨Z455,Z1646,(R Z2461 u64 64),Z3756⟩,⟨Z755,Z1867,(R (R Z2721 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨(R u82 Z1010 82),Z2042,Z2971,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z304,Z4114,Z304,Z304⟩,Z1337,Z2255,Z3496⟩,⟨Z554,(R u98 Z1737 98),(R Z2539 u97 97),Z3792⟩,⟨Z813,(R Z1901 u97 97),Z2761,(R (R Z3922 u23 23) u76 76)⟩,⟨(R u18 Z1095 18),Z2065,Z3017,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4032 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R Z2115 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z365,Z4137,Z365,Z365⟩,Z1429,Z2332,Z3654⟩,⟨Z645,Z1792,(R (R Z2642 u119 119) u123 123),Z3833⟩,⟨(R u82 Z910 82),Z1955,(R (R Z2881 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4065 u32 32),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1226,(R u98 Z2163 98),Z3318⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1538,Z2367,Z3716⟩,⟨Z697,(R u98 Z1836 98),Z2681,Z3873⟩,⟨(R u18 Z973 18),Z2019,(R (R Z2938 u59 59) u61 61),(R Z3969 u15 15)⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,(R u18 Z1303 18),Z2229,Z3399⟩,⟨Z472,(R (R Z1655 u95 95) u128 128),(R (R Z2482 u111 111) u128 128),Z3761⟩,⟨(R (R Z775 u95 95) u111 111),Z1877,(R u125 Z2731 125),Z3907⟩,⟨(R u29 Z1032 29),Z2047,Z2989,(R Z3987 u32 32)⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,Z1381,(R Z2271 u76 76),Z3517⟩,⟨Z558,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z823,(R u34 Z1911 34),Z2769,(R Z3929 u76 76)⟩,⟨(R u82 Z1109 82),Z2076,(R (R Z3093 u59 59) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4038 u27 27),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1210,(R u34 Z2125 34),Z3195⟩,⟨⟨Z377,Z4142,Z377,Z377⟩,(R Z1446 u76 76),Z2338,Z3670⟩,⟨Z657,(R Z1798 u97 97),Z2652,Z3840⟩,⟨Z917,(R (R Z1982 u47 47) u55 55),Z2901,Z3952⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4070 u32 32),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨(R u65 Z437 65),Z1542,Z2371,Z3722⟩,⟨Z718,(R u98 Z1840 98),Z2693,Z3877⟩,⟨(R u18 Z986 18),Z2027,Z2948,(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,(R u82 Z1319 82),Z2236,Z3437⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 (R u1 Z1666 1) 34),Z2488,Z3765⟩,⟨Z790,Z1887,(R u125 Z2743 125),Z3912⟩,⟨Z1065,Z2055,Z2995,Z3995⟩⟩,⟨⟨⟨Z341,Z4122,Z341,Z341⟩,(R Z1391 u123 123),(R (R Z2297 u47 47) u61 61),Z3570⟩,⟨Z568,Z1754,(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z2782,(R Z3934 u76 76)⟩,⟨(R u82 Z1119 82),Z2086,Z3112,(R (R Z4019 u23 23) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4025 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1161,Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z346,Z4129,Z346,Z346⟩,Z1414,Z2309,Z3632⟩,⟨Z590,Z1770,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),Z2795,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4043 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,(R u98 Z2151 98),(R u125 Z3209 125)⟩,⟨⟨Z399,Z4152,Z399,Z399⟩,(R (R u29 Z1472 29) u61 61),Z2344,Z3684⟩,⟨(R Z669 u93 93),(R u34 Z1810 34),Z2657,Z3860⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4075 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,Z2211,Z3337⟩,⟨(R u65 Z449 65),(R Z1551 u93 93),(R (R Z2458 u47 47) u64 64),Z3738⟩,⟨Z723,Z1856,Z2706,Z3896⟩,⟨(R u82 Z1000 82),Z2039,Z2966,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4111,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1329 82),Z2250,Z3489⟩,⟨(R (R Z538 u15 15) u27 27),(R u34 (R Z1729 u2 2) 34),Z2525,Z3787⟩,⟨Z807,Z1898,Z2755,(R Z3918 u76 76)⟩,⟨(R u18 Z1083 18),Z2062,Z3010,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4029 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1179 u95 95) u119 119),Z2106,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z354,Z4134,Z354,Z354⟩,Z1424,(R u125 Z2322 125),Z3639⟩,⟨Z625,Z1789,Z2630,Z3830⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z2859,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z146,(R Z4047 u27 27),Z146,Z146⟩,Z1222,(R u98 Z2158 98),Z3222⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,(R u29 Z1508 29),Z2357,Z3703⟩,⟨Z693,(R u98 Z1827 98),Z2678,Z3864⟩,⟨Z966,Z2011,(R (R Z2933 u59 59) u61 61),(R (R Z3964 u15 15) u27 27)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3392⟩,⟨Z459,Z1649,Z2474,Z3758⟩,⟨Z761,Z1868,(R (R Z2722 u55 55) u61 61),(R Z3901 u27 27)⟩,⟨(R u82 Z1011 82),Z2043,Z2972,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z307,Z4115,Z307,Z307⟩,Z1369,Z2257,Z3498⟩,⟨Z555,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨Z817,(R Z1903 u97 97),Z2762,(R (R Z3923 u27 27) u76 76)⟩,⟨(R u82 Z1103 82),Z2067,Z3071,Z4011⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z4033 u23 23),Z113,Z113⟩,Z1198,(R Z2116 u97 97),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z369,Z4138,Z369,Z369⟩,Z1433,Z2333,Z3658⟩,⟨Z646,(R Z1794 u97 97),(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨(R u82 Z912 82),Z1958,(R (R Z2883 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨Z194,(R Z4067 u32 32),Z194,Z194⟩,Z1228,Z2166,Z3319⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1539,Z2368,Z3718⟩,⟨Z700,(R u98 Z1837 98),Z2682,Z3874⟩,⟨(R u18 Z974 18),Z2020,(R u125 Z2943 125),(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z262,Z4099,Z262,Z262⟩,(R u18 Z1308 18),Z2230,Z3427⟩,⟨Z491,(R (R Z1656 u95 95) u128 128),(R (R Z2484 u111 111) u128 128),Z3762⟩,⟨(R (R Z776 u95 95) u111 111),Z1880,(R u125 Z2734 125),Z3908⟩,⟨(R Z1046 u23 23),Z2051,Z2990,(R Z3988 u32 32)⟩⟩,⟨⟨⟨Z335,Z4119,Z335,Z335⟩,(R Z1388 u95 95),(R Z2273 u76 76),Z3546⟩,⟨(R Z560 u76 76),Z1746,(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨(R Z825 u76 76),(R u34 Z1912 34),Z2776,(R Z3930 u76 76)⟩,⟨(R u82 Z1113 82),Z2077,(R (R Z3094 u59 59) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4039 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,(R u34 Z2126 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z378,Z4145,Z378,Z378⟩,(R u31 (R u29 Z1448 29) 31),Z2339,Z3677⟩,⟨Z659,Z1799,Z2653,Z3848⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z1983 u47 47) u55 55),Z2904,Z3954⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4071 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1242 29),(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨(R u65 Z441 65),Z1546,Z2375,Z3724⟩,⟨Z719,(R u98 Z1841 98),Z2696,Z3878⟩,⟨Z995,Z2028,(R u125 Z2956 125),(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z289,Z4107,Z289,Z289⟩,(R u82 Z1322 82),Z2239,Z3439⟩,⟨(R (R Z511 u66 66) u76 76),(R u34 (R u1 Z1668 1) 34),Z2499,Z3773⟩,⟨Z792,Z1888,(R u125 Z2744 125),Z3914⟩,⟨(R Z1070 u93 93),Z2057,Z3001,Z3996⟩⟩,⟨⟨⟨Z342,Z4123,Z342,Z342⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3582⟩,⟨Z573,Z1763,Z2594,Z3810⟩,⟨(R u18 (R u1 Z838 1) 18),Z1929,Z2783,(R Z3935 u76 76)⟩,⟨(R u82 Z1120 82),Z2088,Z3113,(R Z4020 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1167,Z2100,(R Z3121 u123 123)⟩,⟨⟨Z348,Z4131,Z348,Z348⟩,(R (R Z1415 u27 27) u32 32),(R u125 Z2310 125),Z3633⟩,⟨Z591,Z1777,(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),Z2802,(R Z3940 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4044 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R u98 Z2152 98),(R u125 Z3210 125)⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,Z1500,Z2345,Z3686⟩,⟨(R Z670 u93 93),(R u34 Z1815 34),Z2664,Z3861⟩,⟨Z961,(R (R Z2008 u111 111) u119 119),Z2912,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4076 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1286 u93 93),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨(R u65 Z450 65),Z1643,(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z751,Z1860,Z2707,(R Z3897 u15 15)⟩,⟨(R u82 Z1007 82),Z2040,Z2968,(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4112,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1331 82),Z2252,Z3491⟩,⟨Z550,(R u98 Z1735 98),(R Z2537 u97 97),Z3789⟩,⟨Z811,(R Z1899 u97 97),Z2756,(R (R Z3919 u15 15) u76 76)⟩,⟨(R u18 Z1089 18),Z2063,Z3015,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4030 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1180 u95 95) u119 119),(R Z2112 u97 97),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z356,Z4135,Z356,Z356⟩,Z1425,(R Z2324 u111 111),Z3641⟩,⟨(R u29 Z626 29),Z1790,Z2636,Z3831⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),Z2872,(R Z3944 u27 27)⟩⟩,⟨⟨⟨Z158,(R Z4048 u27 27),Z158,Z158⟩,Z1223,(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨⟨Z405,Z4157,Z405,Z405⟩,(R u29 Z1510 29),Z2358,Z3706⟩,⟨Z694,(R u98 Z1828 98),Z2679,Z3866⟩,⟨Z967,Z2014,(R (R Z2934 u59 59) u61 61),(R (R Z3966 u15 15) u32 32)⟩⟩,⟨⟨⟨Z244,Z4085,Z244,Z244⟩,(R u18 Z1299 18),Z2223,Z3395⟩,⟨Z460,(R Z1653 u95 95),Z2476,Z3759⟩,⟨(R (R Z773 u95 95) u111 111),Z1872,(R (R Z2724 u55 55) u61 61),(R Z3903 u32 32)⟩,⟨Z1021,Z2045,Z2977,(R Z3983 u27 27)⟩⟩,⟨⟨⟨Z328,Z4116,Z328,Z328⟩,Z1370,Z2261,Z3500⟩,⟨Z556,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z818,Z1905,Z2767,(R (R Z3925 u32 32) u76 76)⟩,⟨(R u82 Z1107 82),Z2068,Z3086,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4035 u27 27) u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1201,Z2117,(R u125 (R Z3175 u93 93) 125)⟩,⟨⟨Z372,Z4139,Z372,Z372⟩,Z1438,Z2336,Z3661⟩,⟨Z648,(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨(R u82 Z914 82),Z1959,(R (R Z2884 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4068 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1231,Z2170,Z3323⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1540,Z2369,Z3719⟩,⟨Z701,(R u98 Z1838 98),Z2690,Z3875⟩,⟨(R u18 Z981 18),Z2021,(R u125 Z2944 125),(R Z3971 u15 15)⟩⟩,⟨⟨⟨Z263,Z4103,Z263,Z263⟩,Z1311,Z2232,Z3433⟩,⟨Z504,(R (R Z1657 u95 95) u128 128),(R (R Z2485 u111 111) u128 128),Z3763⟩,⟨Z777,Z1881,(R u125 Z2735 125),Z3909⟩,⟨Z1052,Z2052,Z2992,Z3993⟩⟩,⟨⟨⟨Z336,Z4120,Z336,Z336⟩,(R (R Z1389 u95 95) u123 123),(R Z2275 u76 76),Z3553⟩,⟨(R Z562 u76 76),Z1751,(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨(R Z829 u76 76),(R u34 Z1916 34),Z2778,(R Z3931 u76 76)⟩,⟨(R u82 Z1114 82),Z2080,(R (R Z3096 u59 59) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4040 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,Z2140,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z379,Z4146,Z379,Z379⟩,(R u31 (R u29 Z1449 29) 31),Z2341,Z3680⟩,⟨(R Z665 u93 93),(R u34 Z1801 34),Z2654,Z3854⟩,⟨Z948,(R (R Z1984 u47 47) u55 55),(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4072 u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1259 u27 27),(R (R Z2196 u47 47) u59 59),Z3331⟩,⟨(R u65 Z443 65),(R Z1548 u93 93),Z2380,Z3733⟩,⟨Z720,Z1852,Z2697,Z3879⟩,⟨(R u82 Z997 82),Z2029,(R u125 Z2957 125),(R Z3975 u15 15)⟩⟩,⟨⟨⟨Z293,Z4108,Z293,Z293⟩,(R u82 Z1323 82),Z2241,Z3452⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z2511,Z3774⟩,⟨Z795,Z1892,(R u125 Z2746 125),Z3915⟩,⟨(R Z1074 u93 93),Z2059,Z3003,Z3999⟩⟩,⟨⟨⟨Z343,Z4124,Z343,Z343⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z581,Z1764,Z2597,Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),Z2788,(R Z3936 u76 76)⟩,⟨Z1126,Z2089,Z3117,(R Z4022 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
