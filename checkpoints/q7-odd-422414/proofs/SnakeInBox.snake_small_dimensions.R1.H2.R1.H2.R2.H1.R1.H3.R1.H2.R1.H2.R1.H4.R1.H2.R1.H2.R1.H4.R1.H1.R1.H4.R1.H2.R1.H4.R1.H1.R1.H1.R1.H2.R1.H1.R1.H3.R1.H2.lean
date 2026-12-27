import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2501561 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416524441) (lf 1080994218401956012) (lf 155655)) (node (lf 82209907429036952849072140) (lf 129206509478091) (lf 3482023) (lf 82209907429036952849072140)) (node (lf 51131384602653) (lf 1744981) (lf 3490139) (lf 51131384602653)) (node (lf 7315267629) (lf 123709890863261) (lf 1425454) (lf 7315267629))) (node (node (lf 13355901063) (lf 68723570860085) (lf 7852548179) (lf 13355901063)) (node (lf 29139004497941) (lf 14832738507) (lf 3490077) (lf 29139004497941)) (node (lf 10805813401) (lf 6510288981) (lf 3457387) (lf 10805813401)) (node (lf 96218677297294) (lf 106390194929471084095471648) (lf 131955220676686) (lf 96218677297294))) (node (node (lf 13624270987) (lf 1679561) (lf 1777849) (lf 13624270987)) (node (lf 31338296188951) (lf 113813011087502) (lf 3506479) (lf 31338296188951)) (node (lf 3154436103) (lf 12765570287955624935450) (lf 3473779) (lf 3154436103)) (node (lf 8855234388183685070992) (lf 7584161865) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 9961593105863866925062) (lf 15638012103) (lf 1056863) (lf 9961593105863866925062)) (node (lf 32437539397651) (lf 123709085556881) (lf 3293509) (lf 32437539397651)) (node (lf 58827831894059) (lf 68725987057741) (lf 3408255) (lf 58827831894059)) (node (lf 16443154611) (lf 129758144315562) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1204363) (lf 1531963) (lf 62129722695729) (lf 1204363)) (node (lf 97317584773257) (lf 129206509461643) (lf 3408135) (lf 97317584773257)) (node (lf 85837127663781805736280084) (lf 14295916693) (lf 3408225) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 9298154428528259072156) (lf 1835104) (lf 15906250925))) (node (node (lf 22541666230281) (lf 68723570745373) (lf 203417436569650) (lf 22541666230281)) (node (lf 810733705035423890) (lf 15906513101) (lf 3178789) (lf 810733705035423890)) (node (lf 10805780625) (lf 53332287332377) (lf 3244397) (lf 10805780625)) (node (lf 62125695639569) (lf 123709622460577) (lf 131956428636256) (lf 62125695639569))) (node (node (lf 15944059559947) (lf 1630279) (lf 68727329366109) (lf 15944059559947)) (node (lf 84626873552489231146975240) (lf 62127843434513) (lf 3408183) (lf 84626873552489231146975240)) (node (lf 11678318759) (lf 120960977617098) (lf 3449251) (lf 11678318759)) (node (lf 3959840787) (lf 16175145161) (lf 3959840787) (lf 3959840787))) (node (node (lf 783705509597364358) (lf 14564270217) (lf 8658067569) (lf 783705509597364358)) (node (lf 50031738724379) (lf 8855378520966094717072) (lf 3359055) (lf 50031738724379)) (node (lf 102816082665643) (lf 123709890978005) (lf 3539327) (lf 102816082665643)) (node (lf 3825623079) (lf 68727060930605) (lf 3825623079) (lf 3825623079)))) (node (node (node (lf 2617368583) (lf 11584834534455803985946) (lf 13577380161131920359472) (lf 2617368583)) (node (lf 10403094675) (lf 1053962173263995018) (lf 3244303) (lf 10403094675)) (node (lf 121506840682637) (lf 9003002018649834406036) (lf 3359079) (lf 121506840682637)) (node (lf 11142112670088899674150) (lf 778331) (lf 123156980039726) (lf 11142112670088899674150))) (node (node (lf 1812045835) (lf 516143) (lf 8389566517) (lf 1812045835)) (node (lf 1677910023) (lf 12322848423588720623686) (lf 3326245) (lf 1677910023)) (node (lf 160532187676712) (lf 14564368537) (lf 3408241) (lf 160532187676712)) (node (lf 11879702697) (lf 123709555343520) (lf 138554572243056) (lf 11879702697))) (node (node (lf 918820095555379338) (lf 113812943986823) (lf 14020102025498824900700) (lf 918820095555379338)) (node (lf 84628054252200188107194376) (lf 123709085573325) (lf 3522871) (lf 84628054252200188107194376)) (node (lf 15637749927) (lf 120410617757850) (lf 3391869) (lf 15637749927)) (node (lf 12483723443) (lf 59930564976683) (lf 12483723443) (lf 12483723443))) (node (node (lf 26939175854089) (lf 50033081294923) (lf 3187075) (lf 26939175854089)) (node (lf 120409073885339) (lf 696403) (lf 3359063) (lf 120409073885339)) (node (lf 129205167055019) (lf 139103053766869) (lf 123154966773776) (lf 129205167055019)) (node (lf 1396149973103722518) (lf 132507057873069) (lf 1396149973103722518) (lf 1396149973103722518)))) (node (node (node (lf 10134610055) (lf 12550815914) (lf 132506990739664) (lf 10134610055)) (node (lf 12013756563) (lf 7315497035) (lf 3490073) (lf 12013756563)) (node (lf 53328528777241) (lf 1540282755513466902) (lf 3342697) (lf 53328528777241)) (node (lf 97318524510351) (lf 53332555800609) (lf 128655343566906) (lf 97318524510351))) (node (node (lf 5033517067) (lf 1441952) (lf 2007257) (lf 5033517067)) (node (lf 10201784466) (lf 114363102478534) (lf 3359023) (lf 10201784466)) (node (lf 12081004712) (lf 14564270233) (lf 3539313) (lf 12081004712)) (node (lf 16174686381) (lf 196819561496614) (lf 16174686381) (lf 16174686381))) (node (node (lf 25839664226311) (lf 7047094345) (lf 139104664527069) (lf 25839664226311)) (node (lf 7969822186296669536392) (lf 132506252353743) (lf 3350935) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 68725987057755) (lf 3506557) (lf 15637881001)) (node (lf 7852236853) (lf 1630361895557480490) (lf 7852236853) (lf 7852236853))) (node (node (lf 44531361882121) (lf 58829174300683) (lf 3293443) (lf 44531361882121)) (node (lf 981870491076804746) (lf 679955) (lf 3490135) (lf 981870491076804746)) (node (lf 1053944579064430763) (lf 139103053766813) (lf 102264782405656) (lf 1053944579064430763)) (node (lf 3825541145) (lf 139104396091565) (lf 3825541145) (lf 3825541145))))) (node (node (node (node (lf 141838208024582) (lf 1515689) (lf 1135037413930401964) (lf 141838208024582)) (node (lf 82209907429036952849055752) (lf 129207314784459) (lf 3514795) (lf 82209907429036952849055752)) (node (lf 51131384569877) (lf 14564368595) (lf 3539291) (lf 51131384569877)) (node (lf 90673421238059478307651596) (lf 139103053717661) (lf 1523770) (lf 90673421238059478307651596))) (node (node (lf 13356032135) (lf 33539064438813) (lf 7852417075) (lf 13356032135)) (node (lf 46731190542357) (lf 15906480331) (lf 3522845) (lf 46731190542357)) (node (lf 10805813393) (lf 5973385241) (lf 3506539) (lf 10805813393)) (node (lf 1450033) (lf 106390194929471083827036192) (lf 138552290541646) (lf 1450033))) (node (node (lf 11476885643) (lf 1745097) (lf 16443580601) (lf 11476885643)) (node (lf 48932092846103) (lf 1712209) (lf 3522863) (lf 48932092846103)) (node (lf 385063) (lf 12765570287405265141786) (lf 3506547) (lf 385063)) (node (lf 1466419) (lf 7584161833) (lf 1466419) (lf 1466419))) (node (node (lf 113811198713999) (lf 14564335817) (lf 1056831) (lf 113811198713999)) (node (lf 50029725442067) (lf 132506252353737) (lf 3342661) (lf 50029725442067)) (node (lf 58827026554891) (lf 68725987057693) (lf 3441023) (lf 58827026554891)) (node (lf 12416622741) (lf 15772237994) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 9799024774) (lf 32439015923739) (lf 13577380161132188991568) (lf 9799024774)) (node (lf 114910844690577) (lf 129207314768011) (lf 3424519) (lf 114910844690577)) (node (lf 85837127663781805736280076) (lf 14832836821) (lf 3473761) (lf 85837127663781805736280076)) (node (lf 1062946280693907596) (lf 6510338139) (lf 1917034) (lf 1062946280693907596))) (node (node (lf 40133852274697) (lf 11658617006051033448476) (lf 203417436438578) (lf 40133852274697)) (node (lf 954848893111279762) (lf 15906611405) (lf 3195173) (lf 954848893111279762)) (node (lf 15100813465) (lf 53332287234073) (lf 3342701) (lf 15100813465)) (node (lf 11215841098488869093392) (lf 123709823844560) (lf 138553498501216) (lf 11215841098488869093392))) (node (node (lf 24740957921293) (lf 647239) (lf 68727329366077) (lf 24740957921293)) (node (lf 84628054144109948558278664) (lf 62128917192777) (lf 3424567) (lf 84628054144109948558278664)) (node (lf 11275657350) (lf 120960977617050) (lf 3187075) (lf 11275657350)) (node (lf 483379) (lf 16175145129) (lf 483379) (lf 483379))) (node (node (lf 1187857) (lf 15638012041) (lf 8658067553) (lf 1187857)) (node (lf 50031738707987) (lf 8855446076609772716176) (lf 3440975) (lf 50031738707987)) (node (lf 129204361732267) (lf 123709890977997) (lf 1179664) (lf 129204361732267)) (node (lf 4228325415) (lf 13429788193594314162220) (lf 4228325415) (lf 4228325415)))) (node (node (node (lf 4764852231) (lf 11584834533905444192282) (lf 132507057856721) (lf 4764852231)) (node (lf 12013707411) (lf 1679437) (lf 3490065) (lf 12013707411)) (node (lf 990878240020267148) (lf 5973368855) (lf 3424615) (lf 990878240020267148)) (node (lf 11142112670088899674126) (lf 6376087631) (lf 113262180548666) (lf 11142112670088899674126))) (node (node (lf 1812062219) (lf 12416589985) (lf 16980549845) (lf 1812062219)) (node (lf 204823) (lf 12322848423588720623630) (lf 3162411) (lf 204823)) (node (lf 1417385) (lf 15101272265) (lf 3457393) (lf 1417385)) (node (lf 11879702673) (lf 876643) (lf 11879702673) (lf 11879702673))) (node (node (lf 918828891648401546) (lf 13826064583) (lf 14020102025498824900668) (lf 918828891648401546)) (node (lf 101715631349909) (lf 132505178595533) (lf 3309881) (lf 101715631349909)) (node (lf 12416589993) (lf 1810525) (lf 3416479) (lf 12416589993)) (node (lf 12081062034) (lf 1630362445917470794) (lf 12081062034) (lf 12081062034))) (node (node (lf 44532435656719) (lf 58829979623499) (lf 3195139) (lf 44532435656719)) (node (lf 120409073868947) (lf 5704933395) (lf 3408215) (lf 120409073868947)) (node (lf 129204361715851) (lf 121510733455517) (lf 131951059927056) (lf 129204361715851)) (node (lf 1396149972701069334) (lf 139104127639757) (lf 1396149972701069334) (lf 1396149972701069334)))) (node (node (node (lf 11208351879) (lf 12550815898) (lf 132506990739632) (lf 11208351879)) (node (lf 14161240211) (lf 5436448781) (lf 3522841) (lf 14161240211)) (node (lf 53328528777233) (lf 1540282755513368598) (lf 3359083) (lf 53328528777233)) (node (lf 96768768688294) (lf 53332287299617) (lf 131953878499386) (lf 96768768688294))) (node (node (lf 13624254603) (lf 12349472928) (lf 2007225) (lf 13624254603)) (node (lf 10201784454) (lf 936862535504150670) (lf 3408175) (lf 10201784454)) (node (lf 1368103) (lf 50033349713947) (lf 3359091) (lf 1368103)) (node (lf 11879653521) (lf 196819561267238) (lf 11879653521) (lf 11879653521))) (node (node (lf 43433863553039) (lf 7047159881) (lf 16980541676) (lf 43433863553039)) (node (lf 7969822190145161576584) (lf 123709085573265) (lf 3547567) (lf 7969822190145161576584)) (node (lf 1400875) (lf 53332555816989) (lf 3539325) (lf 1400875)) (node (lf 93091568025198314593337364) (lf 130307900137643) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 44533509398541) (lf 12175256455500821782538) (lf 3326211) (lf 44533509398541)) (node (lf 1286173) (lf 120410819158163) (lf 3539287) (lf 1286173)) (node (lf 1053937981860438154) (lf 139103322218709) (lf 131951596797976) (lf 1053937981860438154)) (node (lf 1405154423310975000) (lf 132507057627309) (lf 1405154423310975000) (lf 1405154423310975000))))) (node (node (node (node (lf 1138823) (lf 1515673) (lf 1135039063399170220) (lf 1138823)) (node (lf 88520417992845) (lf 129207314800843) (lf 3547567) (lf 88520417992845)) (node (lf 51131384569869) (lf 14832804051) (lf 3318163) (lf 51131384569869)) (node (lf 11879686315) (lf 139103053652125) (lf 1687630) (lf 11879686315))) (node (node (lf 7305658333200028598407) (lf 68723570860061) (lf 6644457523) (lf 7305658333200028598407)) (node (lf 99516339658901) (lf 13758980237) (lf 3178785) (lf 99516339658901)) (node (lf 123705863938193) (lf 6510288969) (lf 3539307) (lf 123705863938193)) (node (lf 62125695688721) (lf 123709890961569) (lf 123159932829786) (lf 62125695688721))) (node (node (lf 13624369291) (lf 1745101) (lf 134155989614776) (lf 13624369291)) (node (lf 48929945329673) (lf 62128917192783) (lf 3211569) (lf 48929945329673)) (node (lf 319495) (lf 121510733373595) (lf 3539315) (lf 319495)) (node (lf 434227) (lf 62129453998121) (lf 434227) (lf 434227))) (node (node (lf 113811198697611) (lf 15638077641) (lf 778303) (lf 113811198697611)) (node (lf 32437539397643) (lf 123709085524113) (lf 3162443) (lf 32437539397643)) (node (lf 58827831861259) (lf 68725718556701) (lf 3473791) (lf 58827831861259)) (node (lf 16443187381) (lf 1941613) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 1105927) (lf 11584834534455804051498) (lf 13577380161132188991536) (lf 1105927)) (node (lf 1812127763) (lf 981897982156300426) (lf 3522823) (lf 1812127763)) (node (lf 85837127663781805736230924) (lf 16443482325) (lf 3490145) (lf 85837127663781805736230924)) (node (lf 1433647) (lf 794719) (lf 1966192) (lf 1433647))) (node (node (lf 756688309946753158) (lf 11658900734476825231388) (lf 203416228479026) (lf 756688309946753158)) (node (lf 954862087250813074) (lf 8707854109071898132620) (lf 3227941) (lf 954862087250813074)) (node (lf 15100813457) (lf 15101272277) (lf 3285391) (lf 15100813457)) (node (lf 11879702701) (lf 123709823844512) (lf 131957099724906) (lf 11879702701))) (node (node (lf 42333143965709) (lf 5302181895) (lf 68727329235005) (lf 42333143965709)) (node (lf 84628054252200188107210772) (lf 62127843385361) (lf 3473719) (lf 84628054252200188107210772)) (node (lf 7046832169) (lf 120960977551514) (lf 3219847) (lf 7046832169)) (node (lf 417811) (lf 131957033337000) (lf 417811) (lf 417811))) (node (node (lf 26939175854093) (lf 8560262142083443769480) (lf 8657969249) (lf 26939175854093)) (node (lf 50031738707979) (lf 1728595) (lf 3457359) (lf 50031738707979)) (node (lf 129205167038635) (lf 139103322218715) (lf 102264245534736) (lf 129205167038635)) (node (lf 1396149973103820838) (lf 139104396091627) (lf 1396149973103820838) (lf 1396149973103820838)))) (node (node (node (lf 79187223900077411688054791) (lf 102816351084699) (lf 132507057856689) (lf 79187223900077411688054791)) (node (lf 14161191059) (lf 5436448843) (lf 3522833) (lf 14161191059)) (node (lf 1318945) (lf 5570617367) (lf 3457383) (lf 1318945)) (node (lf 11142112670088899641358) (lf 778319) (lf 119859250413626) (lf 11142112670088899641358))) (node (node (lf 5033287691) (lf 1507504) (lf 16980549813) (lf 5033287691)) (node (lf 188435) (lf 12322848423588720590862) (lf 3309867) (lf 188435)) (node (lf 1482921) (lf 123709622395033) (lf 3482023) (lf 1482921)) (node (lf 16174686383) (lf 7047241799) (lf 16174686383) (lf 16174686383))) (node (node (lf 1171471) (lf 13423403142) (lf 14020102025498824769596) (lf 1171471)) (node (lf 6789122479188201341064) (lf 123709085573321) (lf 3522875) (lf 6789122479188201341064)) (node (lf 11879653513) (lf 53332555817045) (lf 3441021) (lf 11879653513)) (node (lf 1482805) (lf 1630362445917470762) (lf 1482805) (lf 1482805))) (node (node (lf 44533509398543) (lf 58829979639883) (lf 3227907) (lf 44533509398543)) (node (lf 120409073868939) (lf 745555) (lf 3424599) (lf 120409073868939)) (node (lf 129205167022219) (lf 139103053766861) (lf 138548129792016) (lf 129205167022219)) (node (lf 1515577) (lf 139104127639725) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13355835527) (lf 12550750362) (lf 132506990543024) (lf 13355835527)) (node (lf 14161436819) (lf 7315628109) (lf 3244315) (lf 14161436819)) (node (lf 53328528744465) (lf 1540282755110715414) (lf 3391851) (lf 53328528744465)) (node (lf 96768768688270) (lf 106390194929471084095537232) (lf 138550948364346) (lf 96768768688270))) (node (node (lf 10403045515) (lf 12349472928) (lf 1908953) (lf 10403045515)) (node (lf 10134634630) (lf 114363102478478) (lf 3440943) (lf 10134634630)) (node (lf 3154452519) (lf 12765570287955625001034) (lf 3391859) (lf 3154452519)) (node (lf 16174686377) (lf 196819158614054) (lf 16174686377) (lf 16174686377))) (node (node (lf 43433863536647) (lf 14027399367) (lf 16980541660) (lf 43433863536647)) (node (lf 7969822190145161560200) (lf 132505178595473) (lf 3178821) (lf 7969822190145161560200)) (node (lf 32438747504683) (lf 68725718605853) (lf 3359103) (lf 32438747504683)) (node (lf 12416622771) (lf 15839617226) (lf 12416622771) (lf 12416622771))) (node (node (lf 44533509529617) (lf 12175328519691929477130) (lf 3350935) (lf 44533509529617)) (node (lf 15944730714125) (lf 14228807826) (lf 3359067) (lf 15944730714125)) (node (lf 3288703019) (lf 123709890928797) (lf 138548666662936) (lf 3288703019)) (node (lf 12416622745) (lf 139104127393965) (lf 12416622745) (lf 12416622745))))) (node (node (node (node (lf 1204359) (lf 12416524441) (lf 1974385) (lf 1204359)) (node (lf 97317584773263) (lf 120410416439435) (lf 3383707) (lf 97317584773263)) (node (lf 85837127537679366701088780) (lf 16443416787) (lf 3375457) (lf 85837127537679366701088780)) (node (lf 15906218155) (lf 8265136760400524181660) (lf 1785946) (lf 15906218155))) (node (node (lf 13745036271623) (lf 68723570810909) (lf 203417436569682) (lf 13745036271623)) (node (lf 117108525703317) (lf 14832771277) (lf 3244321) (lf 117108525703317)) (node (lf 15100813469) (lf 6510288921) (lf 3178861) (lf 15100813469)) (node (lf 62125695672337) (lf 123709890896033) (lf 128657893703776) (lf 62125695672337))) (node (node (lf 13624500363) (lf 14228750536) (lf 2072701) (lf 13624500363)) (node (lf 48932092846101) (lf 53331750412305) (lf 3522869) (lf 48932092846101)) (node (lf 96218610196615) (lf 120410684874907) (lf 3252619) (lf 96218610196615)) (node (lf 3557187603) (lf 1621357445551554600) (lf 3557187603) (lf 3557187603))) (node (node (lf 113811198697607) (lf 15638143177) (lf 210015311609918) (lf 113811198697607)) (node (lf 50029725442059) (lf 132506252353681) (lf 3342667) (lf 50029725442059)) (node (lf 10994520702001000833034) (lf 68725718491165) (lf 3506559) (lf 10994520702001000833034)) (node (lf 1098979476296319124) (lf 68727060930667) (lf 1098979476296319124) (lf 1098979476296319124)))) (node (node (node (lf 1543626759) (lf 11584834534455804051482) (lf 13577380161132188794928) (lf 1543626759)) (node (lf 82814444134824463330082835) (lf 1053955576194228362) (lf 3211535) (lf 82814444134824463330082835)) (node (lf 121506840682651) (lf 14832803989) (lf 3514795) (lf 121506840682651)) (node (lf 26941189349391) (lf 6510338127) (lf 2064508) (lf 26941189349391))) (node (node (lf 900812294115631238) (lf 516155) (lf 2007157) (lf 900812294115631238)) (node (lf 1237015) (lf 1695823) (lf 3309861) (lf 1237015)) (node (lf 1008894837687255184) (lf 123709622493337) (lf 3375473) (lf 1008894837687255184)) (node (lf 132503030849709) (lf 123709823778976) (lf 138554169589866) (lf 132503030849709))) (node (node (lf 774704907479523466) (lf 581639) (lf 68726792364093) (lf 774704907479523466)) (node (lf 84628054252200188107210760) (lf 62128917192721) (lf 3506487) (lf 84628054252200188107210760)) (node (lf 12416524455) (lf 990912328639266970) (lf 3375485) (lf 12416524455)) (node (lf 102816485367955) (lf 1925227) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 44531361898509) (lf 1663051) (lf 3162371) (lf 44531361898509)) (node (lf 10404369013426299748362) (lf 6107603027) (lf 3490127) (lf 10404369013426299748362)) (node (lf 102816082649227) (lf 123709890977949) (lf 113259361976336) (lf 102816082649227)) (node (lf 1396149973103820822) (lf 132507057873101) (lf 1396149973103820822) (lf 1396149973103820822)))) (node (node (node (lf 10134560903) (lf 102816283967642) (lf 132506789224625) (lf 10134560903)) (node (lf 14161207443) (lf 6241755211) (lf 3522835) (lf 14161207443)) (node (lf 18143888220177) (lf 1540282755513466950) (lf 3539303) (lf 18143888220177)) (node (lf 11142112669538808283150) (lf 1843297) (lf 123157785346106) (lf 11142112669538808283150))) (node (node (lf 5033385995) (lf 1507488) (lf 16443416757) (lf 5033385995)) (node (lf 188423) (lf 114912858300559) (lf 3522861) (lf 188423)) (node (lf 1482925) (lf 15101272217) (lf 3506545) (lf 1482925)) (node (lf 11879686289) (lf 196819561496646) (lf 11879686289) (lf 11879686289))) (node (node (lf 43431850270731) (lf 7047028807) (lf 14020102025498287898684) (lf 43431850270731)) (node (lf 7969822190145161576596) (lf 132505178595529) (lf 3244349) (lf 7969822190145161576596)) (node (lf 15637815465) (lf 53332555817037) (lf 3473789) (lf 15637815465)) (node (lf 4094107701) (lf 1630362445917274154) (lf 4094107701) (lf 4094107701))) (node (node (lf 26939175837705) (lf 50033081278475) (lf 3260675) (lf 26939175837705)) (node (lf 837755303000948874) (lf 6107586579) (lf 3473751) (lf 837755303000948874)) (node (lf 837765199746654346) (lf 121510733389981) (lf 1245208) (lf 837765199746654346)) (node (lf 3825639449) (lf 139104396091597) (lf 3825639449) (lf 3825639449)))) (node (node (node (lf 11208417415) (lf 33539064504349) (lf 132506722107568) (lf 11208417415)) (node (lf 15944596496403) (lf 14027432139) (lf 3277083) (lf 15944596496403)) (node (lf 1297054836503805968) (lf 1777753) (lf 3441003) (lf 1297054836503805968)) (node (lf 96768768655502) (lf 106390194929471084095537184) (lf 123159127523406) (lf 96768768655502))) (node (node (lf 11476787339) (lf 178126521466952) (lf 1908921) (lf 11476787339)) (node (lf 48929945346069) (lf 114363102445710) (lf 3457327) (lf 48929945346069)) (node (lf 2751782919) (lf 12765570287955625000986) (lf 3424627) (lf 2751782919)) (node (lf 16174686353) (lf 1908841) (lf 16174686353) (lf 16174686353))) (node (node (lf 9961593089371192508422) (lf 14564270279) (lf 16980476124) (lf 9961593089371192508422)) (node (lf 1269787) (lf 132506252353741) (lf 3227973) (lf 1269787)) (node (lf 58827026571307) (lf 68725987057749) (lf 3383707) (lf 58827026571307)) (node (lf 12148170901) (lf 15839617194) (lf 12148170901) (lf 12148170901))) (node (node (lf 82208726765350394861289480) (lf 120410416455883) (lf 3449251) (lf 82208726765350394861289480)) (node (lf 51131384569883) (lf 14631461010) (lf 3391835) (lf 51131384569883)) (node (lf 4094042157) (lf 139103322218701) (lf 1277980) (lf 4094042157)) (node (lf 1515701) (lf 1135039063399415980) (lf 1515701) (lf 1515701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf22d9c263048d 0x14422dac2c104ba 0x152425e45118abe 0x16e601f80688b6f) (w 0x119a25cc55f0971 0x15722ddc4870aba 0x16f623385070abe 0xb3c2b545bf8746)) (q (w 0x120428a45c18b1a 0xd222e1c3bd0a2b 0xa7c2d945c5850a 0x17262af852e8b8f) (w 0x143c249455d8aba 0x172e0a181908927 0x119a25cc4b90a5d 0x1041f045678ace))) (q (q (w 0x61c22d45cd833a 0x17461f684188b9f 0x14222e9c1fd0271 0xec22eac5510aa6) (w 0x121c2a745d785b2 0x1766287850c890f 0xec2276c53509d9 0x143c27745db85c6)) (q (w 0x132a260c4c109df 0xe442c3447f88fe 0x177e11785828bbb 0x153c27ec55f09f9) (w 0x178e16a82468bc3 0xeb41d8837f06f6 0x178e1b585e28bcb 0x91a2b1c56308cd)))) (q (q (q (w 0x8e22f3c37f06f6 0x174a2f4c45f0312 0x120425f45d38402 0x17b616882468bd7) (w 0x13d22f7c3950b09 0x157c27844f58a92 0x12fc29a856489e3 0x17c60ca84bf88ce)) (q (w 0x13aa261c4850985 0x13ae15a831b09ea 0x91a2f9c1ad0471 0x13c4283437586ea) (w 0x15462a985508beb 0x120e241850d0741 0x8fa2fbc1ad0271 0x8c42c045f989ba))) (q (q (w 0x4c423e84b08bf7 0x12c61c6858888fb 0xf822fec1b10bed 0x6d411a45ff82e2) (w 0x13a62af84e88c03 0x13cc301c55309fd 0x132e2db84ca89e7 0x16122dbc1b90471)) (q (w 0xecc2c544eb89d6 0x1940b7819c8c0b 0x120624085328c0f 0x74a299c55f0a35) (w 0x182610c821d0132 0x146a29fc5490a7d 0x157c29d451b8b92 0x106c15484028abf))))) (q (q (q (q (w 0x5660ac82a9883e 0x17261e985330a9d 0x862264c5530991 0x14ea305c15b0386) (w 0x10a422a8487890e 0x14ee23081cb044a 0x4e2306c1dd0435 0x54c09c460f830a)) (q (w 0x132e26581968c23 0x12a4309c54b08dd 0x58c30ac1310006 0x154c29e416382be) (w 0x185e0b081968a7b 0xa30cc121046d 0x952237c47108de 0x61411a447184ba))) (q (q (w 0x1544298461b82f6 0x187e01082be8c3b 0x11c616084710579 0x4ec0a181a10b01) (w 0x188e1f3858c8c43 0x1352312c2d7048d 0x50c1de4485890a 0x10c02283e289ab)) (q (w 0x18a614282c08c4f 0x18ae01f804107c5 0x67a316c3ed07bd 0x10bc22e462f8046) (w 0xdc61b883748c63 0xd2a1bac1e108b9 0x14d4290463381e6 0x14d60e5820e8a43)))) (q (q (q (w 0xbf228ec5530a39 0x12141064307860e 0x12e625c81928aa7 0x178a272c54b09c9) (w 0xeb41d885e386d2 0x18de16c83aa8c6b 0x103a31cc3e708ad 0x1524289463b87ce)) (q (w 0x18f61b582468a27 0x91a31fc30b048d 0x97c12346418666 0x132626484fe8c87) (w 0x115a27fc3690c79 0x17b22e4c4610b92 0x12e420745ed85aa 0x18f616c82b88973))) (q (q (w 0x8fc001861309b9 0x27c015802709bb 0x45c06680cf0146 0x33e1718246819b) (w 0xb8e1d882a70759 0x184e1d782630759 0xe8a322c1570381 0x143c29b4647859e)) (q (w 0x192e14282b88c93 0xeba326c36d08b9 0xe7a327c12d05c2 0x180c2b045bd8b7a) (w 0x194e233833d0ca3 0x72c19f84c903dd 0x1372117c22f05ea 0xa3a138c27104ee)))))) (q (q (q (q (q (w 0x9de1a58349008a 0xf4a264c2ab0805 0xbbc26e465587ce 0xcbc12342ef85ee) (w 0xcb432042f7866a 0x33e16f80ce865f 0x107c20c81890991 0x13260f08218866b)) (q (w 0x1906022803d0579 0x102a286c6490a19 0x4e2165c3c10596 0x80c09c464987e2) (w 0x1966162840a8caf 0x5da2b0c56108cd 0xd642de465b830e 0x138e271823e8cbb))) (q (q (w 0x197e202818707c5 0x15a227cc50f09f1 0x119c1098661890a 0x134626d84d08427) (w 0x198e23381ef0ad2 0x7615e801d0571 0x8ea332c225041d 0xb6400e466783ea)) (q (w 0x19ae09582368cd3 0x19b615c801d04a9 0x8fa2aec55d08cd 0x138411f44df89be) (w 0x13862878500847f 0x119a280c0f506a1 0x11c14646618cc2 0x83a337c3df07ba)))) (q (q (q (w 0x6e409c420f8cc2 0x119c328833e8cc3 0x19c612582b08ca3 0x1972323c46d0c8d) (w 0x17bc275465d8716 0x11e623c800289d7 0xa23dc47b0005 0x11d4001447388e6)) (q (w 0xe23b800288eb 0x5223bc48b0029 0x123400a44898912 0x23e24b808e802b) (w 0x4c2245c4a90261 0x12b4098448d8956 0x4c62578130892f 0x76a0c1c4b70305))) (q (q (w 0x15a423341db898e 0x119e2b284668953 0x126223bc54908ed 0x143c25044998a1e) (w 0x125626d84948943 0x128a24dc4db0935 0x136c00a44a389b6 0x23e26d808e802b)) (q (w 0x76a0c1c4db0305 0x152c25941db89b6 0x11ce2a684728957 0x11d2246c54d0919) (w 0x151c24b44758a8e 0x12b62a384de892f 0x11e2001c52d0005 0x141411f44798a0a))))) (q (q (q (q (w 0x11ee26c847a847f 0x8ba257c46b0cb9 0x8c005422f8722 0x12de13a86708967) (w 0x1072263c0e90cc9 0x10c0bd44d98556 0x137e2ae840e89b7 0x14160dc81bd0271)) (q (w 0xa42287c27f0cd9 0x14b615f82b90082 0x106420f81890805 0x151e2f083408807) (w 0xe041708125075d 0x103c30e84528a93 0x137e1f384de8a97 0x8da2a6c1a30471))) (q (q (w 0x7fc32b456583ea 0x1412a82be8ad3 0x95614880418082 0x11542638423067d) (w 0x11560c384048847 0xc62263c65f07b9 0x6c00545e18166 0xf4c29084f68c3b)) (q (w 0x9d412583b3062e 0x1574205465785ea 0x1976219845c8abb 0x131a32fc0df0695) (w 0x3a421144c7850a 0x92c1db442386ba 0x19c60e1821a8ccb 0x9d4329467381be)))) (q (q (q (w 0xe0c1c282468ca7 0xe1623e852a8707 0x106a295c1bf0471 0x107a33ac41d04ca) (w 0xa0c1ee4677837e 0xd413e467987de 0xf4a13ec2b50562 0x146214ec29d052e)) (q (w 0x99c2e8451988fa 0x26c17e426784c6 0x33c1d745d1869a 0x86c0c284da8cf7) (w 0x26c147834c8cfb 0x19fe13b82fd0012 0x8ea340c3630741 0xaac22a4683837e))) (q (q (w 0x17e222ac3dd07c6 0x159a13ec27d09ca 0x175422b44838906 0x1756176834889cb) (w 0x91a2fcc3ef07b9 0x8ea19cc3390662 0xa9c2d94685840a 0xfbc20c45b38616)) (q (w 0x17462e883488d0f 0x2a344c43508b9 0x12ac0b3468b81e6 0x14fc21344ab8916) (w 0xefc1dd468d8ac6 0xc601884dc8777 0x1072343c0cf0d0d 0xa9c123468f8586))))))) (q (q (q (q (q (q (w 0x108e11284228d23 0x131c22a82450ba1 0xae412f866c898f 0xc0e18185c48d27) (w 0x13122e2c27f0ba1 0xc9c2f0448d891a 0x178632e8246898b 0x131a2e2c2450b89)) (q (w 0x143420744c7850a 0x10c40e284288a1b 0xf8c01f82bc8cbb 0xc2c181403f8512) (w 0xa0614085f88607 0x8da2fcc243070d 0x9241db46958252 0x1a5e1028618876f))) (q (q (w 0x106234cc2610571 0xb4c312469b8546 0xb5c1e484028c4b 0x1a6c201469d848e) (w 0x5960b283d88807 0xc6234fc4f90a85 0x13cc18e46a185ea 0x92431e46a3867a)) (q (w 0xdac2e8463d84de 0x99c29646a5865e 0x8da133c24104be 0xccc2f3452d8ad2) (w 0x7c2353c3b1075e 0xfe42b446a989a2 0x1aae168832e87f3 0x8d2356c18908b5)))) (q (q (q (w 0x13941cf46af8346 0x143432344e586c6 0x118c2a546b1859e 0xa9615280528a97) (w 0x115a359c0e9067d 0x18c0ce46b5844a 0xe041be82468d6f 0x1aee078821c8d73)) (q (w 0x87235ec1b50335 0x26c1a446bf82e2 0x1a1c197409b869a 0xf943474687865a) (w 0xf7c151828c8d1f 0x7f411b428d87c6 0x6de0db82388d83 0xaf415f82a10c85))) (q (q (w 0x1b0e031819e8c87 0x8620a8c1510295 0x1072362c21d0132 0x46c2bf46c7836a) (w 0x194033800a8237 0x74a364c58100cb 0xf9420746cb83c2 0xd3418286908d9b)) (q (w 0x5842d3469186a2 0x54c11b45a78b2e 0x196c1ee46cf8382 0x9241de465b87c6) (w 0xaf412e86908da3 0xa141f1425d8582 0x109e1d984268d23 0x10aa369c1cb0855))))) (q (q (q (q (w 0x130c0c846d58a7a 0x1b660e581ec8daf 0xd3236dc3bf0819 0x140628082fd060a) (w 0xeba182c30505f9 0x12c41d686dd8d56 0x12402586148dbf 0x38c04f81088dc3)) (q (w 0x1b961d984288dc7 0xf8a373c3c90831 0x15aa374c3df0546 0x163a375c58500b6) (w 0xf7a376c58706b2 0x11a420546ef87e2 0x196623686588de3 0x12d22a9c5530951))) (q (q (w 0x117a0b3c16708f2 0x2a25ac3e506a6 0x6c01e86f38d8a 0x1bd610e819d0336) (w 0xf430e46f782d2 0x4e230ec19d0336 0x8040fe86f98dee 0x17da37dc5df0bf6)) (q (w 0x17ec37d820103fa 0x9d42a386388bef 0x18722a3c46508c6 0xd642a346fb835e) (w 0x1bfe04e83508dfb 0x862380c1690439 0xb3c2d0470383ba 0x33c20f4705858e)))) (q (q (q (w 0x18340e9821a8e0f 0x1c2e15584008e13 0x1c0c22e845b02e2 0x5c4146470d83ca) (w 0x1c3e0b883e2851b 0xe2612082430711 0x184a388c3e50bfd 0x80c11d43898712)) (q (w 0x1c46388858a8e27 0x4e438ac1ff046d 0x8e40d681b10e2f 0x117238dc5fb0e33) (w 0x794385c45b0e16 0x1c36386823683cb 0xb0c164801d0b09 0x1c7e16785888e3b))) (q (q (w 0x11a431d8711081d 0xb8417282468e23 0x1c860c3813885c3 0xa9c2f38371070d) (w 0x1bda1c1c30d0706 0xb141d047238312 0x116c1c1845e8e4b 0x1c9e21a845a8707)) (q (w 0x1ca620f843f0469 0x16cc395c1ff0889 0x195c2c2472d8826 0x4bc1bc858704ce) (w 0xce412382370cee 0x7fc222831f0616 0x99e1cb84b1086a 0x16242f383330e55)))))) (q (q (q (q (q (w 0x1cb4394841504ce 0xaac1f283ed0b16 0x99e21a86890e4e 0xeaa20ac2030469) (w 0x6f420a4657819e 0x99e13386778272 0x1602393c3ed08b5 0x9d41a047298c02)) (q (w 0x1cb6078834a8e57 0x157623483e70ab9 0x652397c16107a9 0x7e406844c18982) (w 0xa408181010936 0x40e14282bc81a3 0x34429c83c30819 0x346227858d08d2))) (q (q (w 0x20c2498537081d 0x11f427182cd0056 0x89c19b857701a2 0x4041b281050452) (w 0xc7c2c6846906ce 0x18c15e402b889e 0xecc2e1846681a3 0xcde17a86a28203)) (q (w 0x67229bc2090bbd 0x170e13283cd082e 0x1cc6121824505d1 0xe9c2e8829f0cfd) (w 0x1cce0d682348cff 0xaf239ac2c30755 0xb3c34047378bda 0x4a4090856b0afe)))) (q (q (q (w 0x5cc2e64681822a 0xb6417386ea8b9b 0x1a8434f842c85cf 0xf2c154469f85ea) (w 0x1ce6102866a8797 0xa9239dc205046d 0x484360403b8076 0x1b06011814a854b)) (q (w 0x1b9a31dc4690c75 0x11a431c42d785ae 0x1a861c886a08c73 0x1c9225bc393096d) (w 0xc2c32146e788da 0x1c3609b870c8c87 0x143a1e5c1330795 0x11b4358450f8482))) (q (q (w 0x1a8e1c886a28d63 0x1a02352c32d0d49 0x1c05d468188da 0x11b416540b98172) (w 0xb2e1c684c48177 0x190a1c7c38f0dcd 0xe4c32944c58b66 0xcde1c883368b67)) (q (w 0xad2321c1870801 0xe3412582c700b6 0x1141a28290871b 0x1400380f68ca7) (w 0x1b9e1a9834a81ef 0x9721dcc3b30771 0x118c2724725850a 0x154431c44e588ca))))) (q (q (q (q (w 0x1624096856a8e7b 0x1d0616282c90e7f 0x5da3a1c063057d 0x5de1ef83dd008e) (w 0x167a3a2c6e10219 0x10123a3c5710592 0x11c23a4c3df0dd2 0x1692144c0050512)) (q (w 0x5c437a45a58d42 0x1b140b485688e97 0x1bd23a6c5370b06 0x6d43a6800b02de) (w 0x8723a6c5370b06 0x15a400381690df6 0x180429b85830e9a 0xb7416c812e8df7))) (q (q (w 0x1d3e37d85fa8e9b 0x156a0edc0a103b5 0x12c31c810b0946 0x135c11547518452) (w 0xc9c3584753892e 0x45423285770ad6 0x484091874f0b1a 0x1d5638d81270b12)) (q (w 0x5fc1f482290afe 0x1d4a0bfc74f0b1a 0x18ec22881a903b2 0x76629b846307ce) (w 0x1c442c3826f0681 0x8740d180df01e2 0x7642c581710e96 0x142427e84810aa2)))) (q (q (q (w 0x118c1d085070a16 0x5fc08a85fb08ca 0x1624091856b059e 0x177c38d857f024e) (w 0x67a0ecc74f0b1a 0x9140a3828f00ca 0x24c05681390016 0xee01d811303be)) (q (w 0x5a43aa81a3069a 0x87410d816f02e2 0xd64227858701e2 0x49c2c481d906a6) (w 0x17ec2bf81230242 0x10aa056c5df0e36 0xbb41eb851f0a7e 0xd2c0ad81c304de))) (q (q (w 0x177c10e821b069a 0x8a61df844483b3 0x12040d1840d0056 0x1c0c0f08541046a) (w 0x70c10a81d30856 0x3cc3a7858d08c6 0x1134227858b03b2 0x15ac1ae858706a6)) (q (w 0x2b41b18589025a 0xfa617685df0e36 0xd401481cd0c29 0x20404183d70856) (w 0x14bc24a85330abe 0x68c38e840f0a72 0x1d3c2c6811508c6 0x15ac0958577001a)))))))) (q (q (q (q (q (q (q (w 0x8d40ad871b025a 0xfa410c81690ad2 0x2c2fd82ed068e 0x162c0ec80f501e6) (w 0x113422783630b12 0x5fc1138353020a 0x2b41ae85870bbe 0x103c01587348053)) (q (w 0x14cc11a852f0346 0x56c0b483d70ad2 0x1d3c2c685fb08c6 0x4b42b5844f06a6) (w 0x1c6c05683630b12 0x17b414740818bbe 0x77c1d58311053e 0x68c2fe802b03c2))) (q (q (w 0x20410c86f506a6 0x15ac014834904de 0x3d4096874f0bf6 0x162438d858b03b2) (w 0xd4c226844f06c6 0x2b41ae85870bbe 0x19c31782c08053 0x20620283de8057)) (q (w 0x18740d6870f0506 0xa40b886c5043a 0x17ec223835d0b0e 0xa6056874f0bbe) (w 0xa0c30e81ad0101 0x2063a785fb088e 0x14cc18c84210ca9 0xc7c059852f09e2)))) (q (q (q (w 0xa7c16483ab081e 0x1194231828f0b0a 0x1112041c3e704de 0x9fc19783ab0b86) (w 0x15ac0418065020b 0x1d3c2c685fb0aee 0x1c6c2c5812b025a 0x41603381048107)) (q (w 0x163438d87410b09 0x120420781050e9e 0x68c04184510aae 0x4d438181e1046a) (w 0xd1401485fb08c6 0x162c1f380f50016 0x864362821d0102 0x2063a7858d0bbe))) (q (q (w 0x177c04085fd0de9 0x15a411a40818bf6 0x5a40ecc5fd020b 0x79a141c5df0bf6) (w 0xd2a1f4c42f0ad2 0xa0c1f4821505fa 0x4ac05680fb0156 0x14cc2a7845102d2)) (q (w 0xf9c0ad826f07ae 0x1d3c2c6871b0b16 0xdac122802908c6 0x2040b78171051e) (w 0x86a141c5df0bf6 0xa0c0798633013a 0x5c40b7828f06d6 0x2762fd85df0102))))) (q (q (q (q (w 0xa0e10181b10469 0x17ec2ef81cf03b1 0x68c36d8444851f 0x118c3848235065e) (w 0x10bc3a7858d0bbe 0xf9c0b48215051e 0x16342ef81710b16 0xf321f4c5fb0e9e)) (q (w 0x11141d5840584ca 0xa0c09c81ff065e 0x9fc1f4821b068a 0x153c228842f013a) (w 0xf9c1eb85330a5e 0x56c0b881690b16 0x177c2fd84630102 0x9bc014874f0b1a))) (q (q (w 0x5bc04880f88103 0x27610c821b03ce 0x1034073825905dd 0x14bc1a0833d081e) (w 0xf5c291853309c2 0xa442c5800d0526 0x56c0b781710016 0x177c2fd846508c6)) (q (w 0x161c137874f0b1a 0xa4e02280f884b3 0x2741478259043a 0x4e40ff82350346) (w 0xa405680fb0bbe 0xa0c225842f0102 0x1b14149409d8bf6 0xa3e0b48259843a)))) (q (q (q (w 0x14842ab809d08a1 0x5c42c583e707ae 0x204147825902b6 0x1d3c2c685fb08c6) (w 0x177c01480ad01f6 0x2cc350408184de 0x1d0438d409d8aee 0x1be2147c74f0b1a)) (q (w 0x177c2fd8139035a 0xf9c2ff858a8527 0x2742c342ef87ca 0xc7c1d2832d0ba2) (w 0x199204ec71b0256 0x11141df83e98c0a 0x1544228842f013a 0x14bc29884f10a22))) (q (q (w 0x118c11a81a3081e 0x1d3c2c682ef0052 0xa3c2fd80810e1e 0x7fc149409d8bbe) (w 0x16142fd8283013a 0xf341328698813b 0xbbe1d4869284cb 0x132421b81990e6d)) (q (w 0x8d413282ef088a 0xa0c04e829303fe 0x1d3c2ef871b0bf6 0x1bfc10d40818102) (w 0x12340d5409d81e6 0x118c32c840f029a 0x1d2c2c541ab858a 0x15ac0d581b307ce)))))) (q (q (q (q (q (w 0x89c0bf82310bf6 0xe3c2858481015a 0xa42ef871b022a 0x2042c4874f0b1a) (w 0x6ae0b883de82ff 0x17ec1f283e70b16 0x9963a7858d0bbe 0x994149c6af081d)) (q (w 0x5fc035812f0bee 0xb141c7850b0902 0x163438d811508c6 0xa405680fb0e9e) (w 0x1ada014c0810b12 0x17dc2b4812f02d2 0x17ec2ef871b046a 0x161404080ad01f6))) (q (q (w 0xb3c286417f8052 0x6cc097856b0d02 0x1194231817f0346 0x1d3c2c6871b0bf6) (w 0x2042c480ad01f6 0x17fc14282588103 0xf941f3858b02e2 0x3ec01485850102)) (q (w 0x16342fd85df015a 0x6b43a440298e9e 0x2062fd874f088e 0x2b6232828f0565) (w 0x2042ef86f50bf5 0x67403386f28103 0x5fe2fd85df0c0e 0xace0d182650ea9)))) (q (q (q (w 0xb0416180830a95 0x6840058023057e 0x874264806501ea 0xd742c485870d8a) (w 0x1d3c2c6835306c6 0x68c04082650052 0x4e42ef871b0466 0x15fc2fd81b1035a)) (q (w 0xafa011c17f0566 0x19432081a10966 0x17ec2ef86c5043a 0x155c240840f0586) (w 0x5fc0d180230c72 0xa43a7858d08c6 0x8e040858b04ca 0x103c009817d02cd))) (q (q (w 0x120405682b107ae 0x39c07184e90a66 0x18e42a3854f0aae 0x14dc232846306ba) (w 0xa43a7858d0462 0x161413a828f04ca 0x196040858b0046 0x37c07886fd0b0d)) (q (w 0x1c6c093821d0b12 0xa43a7858d0bbe 0x8c2c280810b16 0x28400686e08107) (w 0x42c084800b013e 0x1b1410e80df01ea 0x2b62ef871b022a 0x42404f80a10dc1))))) (q (q (q (q (w 0xc24f40e38216 0x2b42bb400381de 0x1624096812b0ad6 0x103c205838f029a) (w 0x156425184810bb2 0x118c31c855b0aae 0x1d3c2c6871b022a 0x2042c582650052)) (q (w 0x161c0118585051e 0x2b6041857f00ca 0xfa2073c21d0bbd 0x102c29785110102) (w 0x16340118585051e 0x59e13284630e9e 0x103c04f80710195 0x15c24d848108f6))) (q (q (w 0xc6c27584fb09ee 0xf0427180b30496 0x454232846302ce 0xa3c132874f0b1a) (w 0xd941b380230b0a 0x4ac2bb812d0ad6 0x15fc05683630b12 0xeac18f871b0106)) (q (w 0x2b41a983630b12 0x3cc07a800b001a 0x15fc032858701ce 0x19fa006c5df0106) (w 0x1cc403285870102 0xd8c2c4812d001a 0x1c6c041857f015a 0x38a006c74f0046)))) (q (q (q (w 0x4ac2bf85770162 0x118c1d08589024e 0x8e38d811508ca 0x4ac02bc0b30aed) (w 0x1c61b180658b12 0x3c41a640818e36 0x16241ac85870107 0xd4c040857f024e)) (q (w 0x103c13781a90046 0x14cc24085d907ae 0x153c2ab85590946 0x163438d84630ab6) (w 0x56c13280290e9e 0x177c00681710b16 0xec10d40238bf6 0xd642c380f1069a))) (q (q (w 0x48409382b30b12 0x5a40b8816f0e36 0xd4c2ef85fb001a 0xec038857e8077) (w 0x1d3c2c6871b0c72 0x340b8858b0052 0x19201dc5fb0bbe 0x1ac01d8023059e)) (q (w 0x8e3a7858d0e36 0x2fc2ad84a30211 0x15dc1b184e50c72 0x48c09485890afe) (w 0x454011856b025a 0xa43a7858d0e36 0x340b8858b04ca 0xc2011c5fb0bbe))))))) (q (q (q (q (q (q (w 0x176408683a10536 0x2fc2ad85590946 0x2c431c832b0652 0x15fc2bb836309ca) (w 0x4b409181290b12 0x1c6c08a846508c6 0x994014874f0b1a 0x177c00681710b16)) (q (w 0x8e011808d0bf6 0x119409586810b11 0xc63a7858d0e36 0xec2ac85d900ae) (w 0x119418c40238046 0x1d1201dc4f90046 0x1960fb81f9018e 0x122c37081a70305))) (q (q (w 0x1e403b840e80e3 0x126423180c9021a 0x6a403840778942 0x3f405080c500fe) (w 0xcec01d806500ee 0x124c011871b022a 0x155c240855b0942 0x9d4030846f0ad6)) (q (w 0x18e42a7853307ae 0x56c3a7858d0052 0x340b8858b04ca 0x11cc24785fb0bbe) (w 0xf14206403b8462 0x38c05181a909c6 0x118c139803b0212 0x1204250871b022a)))) (q (q (q (w 0x153c29983d70aae 0x1d3c2c680290c72 0x5c42c5826502b6 0x15ac2fd85df001a) (w 0xa3c31d403b88f6 0x38c02681a904f6 0x139c01d80030216 0x1c6c08a853708f6)) (q (w 0xf5c2ab84810942 0xa431c854f0a66 0x9940ad874f0b1a 0x177c00681710b16) (w 0xad2001c56b0bf6 0x103c205806d076a 0x11f4273827b051e 0x12c02681f703f2))) (q (q (w 0x27c371810d00ee 0x45423284630006 0x120427784a10046 0x14cc1eb83d50aae) (w 0x163401486390a9e 0x162c132815b0e9e 0x15ac2fd800d02e2 0x42a001c5df0e36)) (q (w 0x33201bc0370092 0x95c12d848903d6 0x1b4098840b047e 0x154423181a900f6) (w 0x13401385570902 0x92409f84888077 0x161427182b908fa 0xb0c3a082cd00de))))) (q (q (q (q (w 0x28c050803b0c76 0x42c0848751009a 0x12042a884990046 0xc013826f0aae) (w 0x153c29983d7006e 0x56c3a7858d0c72 0x340b8858b04ca 0x45401484a10bf6)) (q (w 0xee2b585df0e36 0x1634166832309c5 0xed423b40498e9e 0x124207840b00da) (w 0x7dc0f581f908fa 0x12c02680770196 0x1d3c2c6846301fa 0x9c38d81150932))) (q (q (w 0xb341e0840a8093 0x12740778273047e 0x6a40d384970262 0x1d3c2c6853708c6) (w 0x15415e85848097 0x18ec03f82c30e82 0x43405180a10096 0x4013803b0092)) (q (w 0x4542b580370006 0x128424980230e36 0xf542ab84810aaa 0x153c29983d704de) (w 0x1d3c2c680290c72 0x5c42c5826502b6 0x62fd85df001a 0xe3c16180d10b09)))) (q (q (q (w 0x118c09685890742 0x1c6c08a85fb08ca 0xe82001c74f0b1a 0x15fc0938589059e) (w 0x9bc001856b0002 0x18e42a7853307ae 0x1c6c08a846508c6 0x994014874f0b1a)) (q (w 0x340b8858b02b6 0x412000c5fb0bbe 0x17ec00681690566 0x101422240038bbe) (w 0xa0c0d1854b085e 0x16342b482c3046a 0x5a413280290e9e 0xeac2ef85fb001a))) (q (q (w 0xa3c29782928047 0x9fc1eb85850a66 0xea419782ad04de 0x4b402785690046) (w 0xd8c1ae85890b0e 0x1c6c231800106a6 0x5bc0ad82650b1a 0x5c40b483ff0b16)) (q (w 0x1d3c2fd85df001a 0x6001857f088e 0x8e2c386a50045 0xd4c1b1835d0b12) (w 0x15641eb863904de 0xc2bf80010a46 0x994014874f0b1a 0x340b8858b02b6)))))) (q (q (q (q (q (w 0x8a000c5fb0bbe 0x1c6c093857f06ba 0x141c29983d704de 0x18e4132835302b6) (w 0x162c00085090aa2 0x17ec2ef800d02e2 0xe3a7858d0052 0xd8c2c380830afd)) (q (w 0xd4c001858906b2 0x15441eb863904de 0x428385090a66 0x994014874f0b1a) (w 0x340b8858b02b6 0x1cf2000c5fb0bbe 0x16242bf850906c6 0x15dc09581210062))) (q (q (w 0x340b8858b0002 0x1c6c3a7858d0052 0x792000c5df0bf6 0x105437c4003826e) (w 0x8cc2c7874b0006 0x17ec38d80010df6 0x962001c5370b06 0x43c1f1800d868a)) (q (w 0x1c2c10e845d0e36 0x1ccc09c86fb0992 0x42c782350362 0x17ec00185370b06) (w 0x4e421a870b02e2 0x163c11a87330362 0x160c2fd80010df6 0x15aa000c0030a6e)))) (q (q (q (w 0xbb43734003834a 0xa616c841e8047 0x1612018c0f30c39 0xa1433640378496) (w 0x8d40dc82668077 0x10ec22d83f90093 0x56c0cd40498092 0x14dc36c404b8276)) (q (w 0x13e074857e809b 0x1861f2826f07ad 0x107a032c6d70951 0x14dc107406d85ba) (w 0x1c60e481f280df 0x1b4a03bc4f90b49 0x6cc11c407985ea 0x1fe12582b480f7))) (q (q (w 0x138a040c147033d 0xf8a041c36106be 0x14841ea409f8516 0x28e1ac83a08143) (w 0x19a2056c2850039 0xf441a040b1850a 0xb4428740bf88ae 0x11a416780a2818b)) (q (w 0x32616882f68147 0xeaa065c01b02a1 0xd6c35940cd8bda 0x39e1e4870681c7) (w 0x3be33d832d0759 0x122a07ec5370a69 0x7f433541098446 0x14dc1ad84828217))))) (q (q (q (q (w 0x1b60df806c821b 0x154a09fc36b065d 0x176a0a3c53702c2 0xcbc1d84151865e) (w 0xdf41c085ed02cf 0xec41c0832e82df 0xfb420e417f875e 0x8e410086608307)) (q (w 0x972085c2370216 0x6861f1862b0086 0x7260c2818907c1 0x10b20f2c1610419) (w 0xe141f541eb8766 0x11d4248805e83fb 0x83e29b85ba80bf 0x179a111c32f0759))) (q (q (w 0x6dc09c425d85ca 0x19e033819e84cb 0x15ca0cfc24b09a9 0x99e382856f058a) (w 0x17c2139c4690b51 0x130403f427b8286 0xa541a0427f8286 0xd5c2b084830c06)) (q (w 0x1400380f88517 0xa4e26581f2851f 0x35a037c1cb00dd 0x11e214ac331014e) (w 0xd3a14dc0eb01da 0xbc426e42ad85da 0xb360ab860e8567 0x1632177c1430771)))) (q (q (q (w 0x11ac2c742f188da 0x1632191c58905ef 0x130c0ca80038006 0x11b423585b08653) (w 0x166c0b085ac8657 0x4d409b81c0865b 0x46e08d856a8663 0x12e219dc2c50b19)) (q (w 0x15fa1a7c15b07ca 0x15da08cc5770232 0x1d3420e4357864e 0x6ec091871286bf) (w 0x15ac08e857686c3 0xe06142865a86cb 0x14aa1c2c6230b15 0xfb40bb43b58246))) (q (q (w 0xa26315828882ef 0xb142df43c58cb6 0xf5e0de83ca87a3 0x16ba0dbc123036d) (w 0x1c2a1f4c59d02c2 0x6240e043f98d5a 0xffe15086528313 0x832108c5370421)) (q (w 0xe5403f420d8a6e 0x38e1c580e280ff 0x39a051c38b0145 0x8c413d40e78486) (w 0x84e29b821284f7 0x872149c2310525 0x14dc211400d801a 0xca600083288717))))))))) (q (q (q (q (q (q (q (q (w 0x7921c9c3930e55 0xe4434f41e58a6e 0xe5623484de8723 0x5ea13fc23104fd) (w 0x13b403f4405830a 0x37c0e182168843 0x108e1b683ae842f 0x8e208dc11b0b11)) (q (w 0x45c2b5444f836a 0x83208bc5770afe 0x6cc11a445782b6 0x6c411d4473825e) (w 0x11e6027858688ef 0x26a03fc2c500fd 0x5cc04f447b850a 0x5ce17a81ea813f))) (q (q (w 0x7ae2c285b30b15 0x1612244c001095d 0xaca1c9c58b0726 0x17b400e42b385f2) (w 0x3d428042f98962 0x121c21340f58012 0x160a213c46108a2 0x146c205448782c2)) (q (w 0x1742245c46107a6 0x1602122c2450546 0x31419742a382e2 0x12c41d584b10bde) (w 0xf9c1d9848a891b 0x123e14380f48917 0x15fc242822501f9 0x181432a81270a4a)))) (q (q (q (w 0x12462c584b10b06 0x8fc26b83670455 0x7140d38131092e 0x1b9431d845308a2) (w 0x14cc29f852f0a9e 0x19541e183c10a3e 0xf9c23083b30916 0x78c06980a88263)) (q (w 0xefc21784450622 0x3c4319848b0262 0x37c13784910412 0x1634161834b0692) (w 0x15ac2f6830105b2 0x1234355858f05b6 0x162c25885ef0dbe 0x102c0fa82288153))) (q (q (w 0x15c268848103de 0x10b409585450a82 0x119423085830396 0x1602069c3e70962) (w 0xae0d180030056 0x157c1ea860b0859 0xf9c31d852f0a66 0x15a41e684448263)) (q (w 0xadc1a387010102 0x68c001802b0b02 0x34c247800b0262 0xbb417d83070766) (w 0xb54161858b0152 0xb6c2f682d90b1a 0x1b7c24686ab0b1e 0xb6426384b10bde))))) (q (q (q (q (w 0x17842f784b1091a 0x17bc24682d505a2 0x7ba015c5dd0962 0x1494268808180ae) (w 0xdbc2bf40a98386 0x1a2069c02b0962 0xf8c04381318332 0xa1408182f9007e)) (q (w 0x178c1b6869d01ce 0xcbc31a8369048e 0x12c42f7802b06d6 0x7a436882b88333) (w 0x157c32a842904de 0x11442a785110a66 0x78e1f383b308c2 0x14cc29786af0819))) (q (q (w 0x98415c826f0caa 0x78c2178445077e 0xf9c1d9846103ea 0x74345835083c7) (w 0x123c299865504de 0x109c2c1854f05da 0xd4c230853b08a2 0xf9c1d980d30bc6)) (q (w 0x16342f784c70b16 0x12c41b6858f0332 0x274005401d8056 0x118435a8583091e) (w 0x162c1f380d306a6 0x6642c685ef098e 0xac258836d0b1e 0x8cc0cd858083d3)))) (q (q (q (w 0xf5409d814302b6 0x153c2888533077a 0x162c1f383b30c6a 0x163c0cc858d098e) (w 0x111412485ef06da 0xcbc1b4824704c2 0x10bc258802b06d6 0x4ac054401d803a)) (q (w 0x9bc1a286550436 0x7435a81e90b06 0x18d4232846104a2 0x162c0f183e70766) (w 0xcbc0cc858d098e 0xda41b5824701a6 0x12c41b6858f0bc6 0x7601583530bde))) (q (q (w 0x86c09581c30101 0x149411284d10b06 0x9bc1a286550b92 0xf9c0f1801d0572) (w 0x1634263858b0766 0x119419786350332 0x178c1b6858f06a6 0xda41b582470bde)) (q (w 0x7606984b10056 0xae01f813107c5 0x177201fc25907c5 0x7ac2c3401d803a) (w 0x2a61b285888103 0x18ea069c2a50a09 0x6f438941318a9a 0x50c25f81968277)))))) (q (q (q (q (q (w 0xa9c26c4199803a 0x7a6093817e83c7 0x7ae09c820108ed 0x7be09082a50be6) (w 0x16342c582750ca9 0x8a617283b08403 0x17e2115c3ed0ce9 0xcec2c2423f8482)) (q (w 0x8a6096822884a3 0xade08a807b0151 0xe4a15cc12300f5 0x14ac05442d1809e) (w 0xb6e0dd871285ab 0x163a17cc4690b19 0x9cc2d542018402 0x7432842738656))) (q (q (w 0xc0600e831685f7 0xe7a188c01d0745 0x741a04317803a 0xcee00e833e8657) (w 0xe8219ec01d0679 0x741ce433f803a 0xc6e00e831a8683 0xc6218ec01d0639)) (q (w 0x741a14319803a 0xad600e82b48687 0x16f2158c01d0561 0x743234365803a) (w 0xdbe00e866286cf 0x12a21c9c01d0b75 0x742b1439d803a 0xe8600e8560873f)))) (q (q (q (w 0x119a1d1c01d0acd 0x7410943b1803a 0xe2e00e838a8427 0x83a13ec01d04f9) (w 0x74358420f803a 0x102e00e85be8783 0x1572206c01d0d65 0x740804427803a)) (q (w 0x114600e868c8203 0x1a02229c01d0905 0x7405f4461803a 0x51e00e8146817f) (w 0x4321cac01d0729 0x74032410d803a 0x9ee00e827a80cb 0xa2a13fc01d04fd))) (q (q (w 0x74037428b803a 0x7600e83d080df 0x1a6a1e8c4e10745 0x119616c832f087a) (w 0xa4a233c1b50b01 0x72420e44778286 0x1aa427d41c987e2 0x118c01b831d0286)) (q (w 0x122e27f80ee8907 0x10de32b84370a09 0x7cc18e8425033d 0x12f423f84f50a26) (w 0x118c1258143032a 0xaa246c6eb0b0a 0x123414281030cd2 0x111421b83a7066a))))) (q (q (q (q (w 0x8d40d1812d0092 0x8dc02b86010b02 0x13fc1d5402b8e72 0x8d401583c9082e) (w 0xcd6199848a8057 0xe9420c8245065d 0xac21e83350752 0x9dc17684828057)) (q (w 0x15c0fa856907e2 0xb7c014841b040a 0x10fc119841f074e 0xcd600d814a84ef) (w 0x16021d4c6bd033a 0x106c39083a904ee 0x10fc0ff82030466 0x176c27f42778056))) (q (q (w 0xac220827701de 0x8d421f841a8057 0x18021d4c18704ef 0x6741d483c98ad2) (w 0x1241e5814b0036 0x4e40ff86008037 0xf2c00d819b0752 0x104c337401b8092)) (q (w 0x1a1c222414b85be 0x66c065819c85bf 0xfc40b5841b0197 0x120a00dc01b0792) (w 0x3f21d4c58705ea 0x3f62068503090a 0xbd4027835d044a 0x161c2bf858f0b06)))) (q (q (q (w 0xf2601581270092 0xe462c386050721 0x162c17a82750d45 0xeac1a98587006e) (w 0xe4418f8445082e 0xf423883e30b0a 0x70c0f080f9051e 0x1824362821d04b2)) (q (w 0x15c01581270432 0x3e61e482350256 0x50c19d86730525 0x161c2bf82f506ba) (w 0x64c25d86030b1e 0xcdc2c3425988c6 0x9bc232863706a6 0xb9c15f82bd0492))) (q (q (w 0x56c12c80550dd6 0x49c11a81a301f2 0x15c0158049025a 0x3e62c083c90256) (w 0x15c390835f0751 0x7fc119860903ea 0x49c2c080f90406 0x3e609583c90056)) (q (w 0x6e07c81b50035 0x182207cc2f90b1d 0x412119c23503fe 0xfa082c23302d2) (w 0x614308423382e2 0x9d6000839484b3 0x192a149c1610425 0xbea12fc26304be))))))) (q (q (q (q (q (q (w 0xbd41a1426385ea 0x5ec02380f485f3 0x3d60e581f2808f 0xcea023c04702f1) (w 0xdc422e417985ea 0xd7e17a831c8687 0x19ba1c1c3ed0705 0x168a1c8c3dd053e)) (q (w 0x13e418e43a988d2 0xfb636a83a08793 0xc5a1f8c28506a1 0x6b437a431786b2) (w 0x7fc11a441382d2 0x10de29083b08837 0x66e0ce83350335 0x17b219ac2cf067d))) (q (q (w 0xcfe1d5845d0866 0x103a21fc35b0655 0x11061678335096a 0x119606f867103e5) (w 0x120e09b84350e15 0x1c5a245c4ef0745 0x862246c5b70276 0x952247c21b09b6)) (q (w 0x12da12ac66d0542 0x96411b448b8916 0x17d435042598472 0x114a248c3270622) (w 0x10fa249c46b06c6 0xe94136443f81d2 0xbe2136c3a70bce 0x10dc1ec42f989c2)))) (q (q (q (w 0x84e0e5821287b3 0x64e26180030325 0x68221bc4690745 0xa142da41a1850a) (w 0xb843678238892b 0x1862170c37b074e 0x77412c437b8ba6 0x9a431f43a7846e)) (q (w 0x162206ac0d501ae 0xc62134c58d08da 0xe7c27a83650046 0x152409282228047) (w 0x1aac35341258d72 0x1bb42c442238bca 0x99c3a385a88633 0x125e193836484cf))) (q (q (w 0xbde2c4804905ed 0xc6a24cc1b30475 0xcda24dc3270166 0x43c00643378492) (w 0x3610c821d06ea 0x1276160829f057d 0x168207bc0f70699 0x4dc30443a98752)) (q (w 0x90c2198342893f 0x12860b686ee8687 0xcd2254c2310b95 0x11ac18b433588da) (w 0x9161558244862f 0x19b20d5c7230355 0x404040418082 0x64e00081928103))))) (q (q (q (q (w 0x720ccc2310331 0xb640a5401d88da 0x8c6124831c8297 0xc02257c12d0d05) (w 0xdd409c44b1806e 0x1074166841886eb 0xb3637483ef0722 0x36406b8129005d)) (q (w 0x3660b5819a805f 0x1624000831908a5 0xc0612583008833 0xc161a6830506a1) (w 0x107605482a50235 0x9f6158829704f9 0x4960bf82e50249 0x3f2117c04f045d))) (q (q (w 0x42a027c225009e 0x119413140fd8256 0x16040a1800100ae 0xd4c39c84d10466) (w 0x10dc270838b0b06 0x13fc2c383930a9e 0x11a4000839d090a 0x15fc2f3858f0b1a)) (q (w 0x85c0b9410b8d72 0x18141ea815b04c6 0x160c085858b070a 0x121428e853d0716) (w 0xe741d084e10a9e 0x163423484370726 0x13fc2c383530002 0x1ae42bf85e70b1e)))) (q (q (q (w 0xcf431e80808217 0x161c02b82f5063a 0xe8c30184f901fa 0x13fc1a980010742) (w 0x1bac0cc40818216 0xf8c336858102b6 0xf4419e40fd8e1e 0xd4c00080fd04de)) (q (w 0xb7a07ec58705ea 0x3f4067814b061a 0x13fc2508569095e 0x13a040c10b0102) (w 0xd4c040858305ea 0x179c2c784ff0b0e 0x1232027c6b90afe 0x13e085804f0036))) (q (q (w 0x20602d81a504fd 0x103407ec4f30639 0xf9c378410b85ea 0x14f431880788297) (w 0x161c01b835e834b 0x98c33983ec842f 0x5141de423385ea 0x13cc2064145849e)) (q (w 0x1c214bc2f50d42 0x19e41664071816a 0xb361d98598816b 0x91a16fc1610951) (w 0xf8a12fc30304be 0x102a172c3dd069e 0xeda08ec2c7023a 0x1aac1d64303877e)))))) (q (q (q (q (q (w 0x5cc2c5416f82de 0x102c03b41738b0e 0x70c0b940778746 0xd3e00c861e82e7) (w 0x26e04d80f70015 0xeb207bc1ab0e91 0x1632064c3af0192 0x3da0d5c58f084e)) (q (w 0x193c19740f782e2 0x1c5412c435f875a 0xf46078821a876f 0x3bc1b5815109fd) (w 0x6860d0838082a3 0x1c3c304800d0e19 0xb14249417182e2 0x32609580c88703))) (q (q (w 0x66a115c22b0705 0xe0e20086430266 0x10a20c1c22b0305 0xbcc216422b8896) (w 0x14a423784ad038e 0x10241f581fd0a4e 0xd40098181029a 0xee40cb806504ae)) (q (w 0xec428a839d0986 0xf6414c83a10a7a 0x12c10640358766 0xc4c19d404b809a) (w 0x93415a41818732 0xe6419e827100ba 0x176192839b0642 0x17418e808d0301)))) (q (q (q (w 0x1c5a02ec24b0602 0x11020c0c361036e 0x1c2a0cbc52f0a0e 0x4e421a81b502e2) (w 0x41620981050362 0x9a42bb84970b11 0x96408a80490002 0x61c102845f06a6)) (q (w 0x127c0c28235026e 0x92407e833a82e3 0x37c147802d04da 0x8c207ec36d06a6) (w 0xb42a1826d09f2 0x1c240e180070856 0x161c17a80fd0436 0x49c096836d00ae))) (q (q (w 0x8d4221820502e2 0x9640c2842f08be 0x4dc24f85cf030e 0x9a4119402d8266) (w 0xd4c09783790b0e 0xcdc2c340fd8bf6 0x9bc07e836d04da 0x15c1a9804907ba)) (q (w 0x55c22c842f020a 0x4e420a81bb02aa 0x10d43048259005a 0x5ec00481d281fb) (w 0x10d430480fd091e 0x1da07ec02d020a 0x131404e826904ce 0x454034831f074a))))) (q (q (q (q (w 0x5d400381bb088a 0x54c0ab825907b6 0x4e430481d3082a 0x116c02b81050bf6) (w 0x12401680fd0e16 0x94c012800a80ef 0x85418282bd047e 0x9605c83db02ea)) (q (w 0x524012800d07c5 0x48c04580870112 0x8d411b8189025a 0x1dc09a81dd039e) (w 0x3f4385845b020a 0x2aa006c049005a 0x79a012c30f0122 0xe94097407783fe))) (q (q (w 0x54c0ab81bb088a 0x9403b8139082a 0x86c10c83b7021e 0x3601680fd001a) (w 0x15dc2c683270781 0x13ec10b40258ad6 0x10e419f86eb0326 0xf9422e80250b12)) (q (w 0x96408a815b08be 0x1242c086890c12 0x123c1ed80570ba2 0x1174219845f020a) (w 0x10540dd81a30c12 0xb400686890272 0x16a4040859e804b 0x1de13385910ae2)))) (q (q (q (w 0x33402b86eb08ed 0x44c0978581065e 0x24c0bd83f300a6 0x70c36582150012) (w 0x10540ad81bb004a 0x10cc09c860904b2 0x3422e845f0d12 0x15ea006c02d020a)) (q (w 0xb942c640258166 0x1bac03b82f107b6 0x10141ed847104ce 0x160430480430b72) (w 0x10e19881a30bf6 0xf6c1a484590889 0x91420282fd0672 0x55c19886090686))) (q (q (w 0x41411b81290382 0xb400685d3046a 0x10c0028007051e 0x4a4095823506f6) (w 0x41401685d3046e 0x1b2a003c049001a 0x8fc12340438132 0x123c1ee83450542)) (q (w 0x117c22d830d0086 0x8dc095837b000e 0x34082802d0ba6 0x11b41c98196800f) (w 0x68c2b5858d0b12 0x2f4185802e8087 0x11c0028387047e 0x116c39383f7080a)))))))) (q (q (q (q (q (q (q (w 0xdd40f081cf03be 0x86c02181bd0a0a 0x4ac0948007043a 0x174c11a8237022a) (w 0xb400685fb06f6 0x11b42d34007820a 0x362c08049065a 0xb61be80cf02fd)) (q (w 0x342cb846b07d1 0x362c58161031a 0xbe00384870b15 0xea2021c703046d) (w 0x56411d40478dba 0x10c09c4053837a 0xbc0ad80530b6e 0x11a42b940438b6e))) (q (q (w 0x10c07c40538aea 0xc7c2eb4043805e 0x13e40cf86a10b26 0x1de26684cf0a2a) (w 0x51412780150a2d 0x58c2b68059004e 0x7dc0fc81cd095e 0x1dc0f881f303ea)) (q (w 0x50c0b084630166 0x5439d8578802b 0xb340b081510b2a 0x10c1f484690b36) (w 0x562c58161005e 0x8dc11c87030c21 0x120c30440278b6e 0x54006802704e6)))) (q (q (q (w 0x1c07c400d82b6 0x562c581610b06 0x124191800d0036 0xc541de400d802a) (w 0x12ec29e83b3085a 0x12f423f81f30a26 0x560a184630952 0x9e02a82bf0dd5)) (q (w 0x8da017c1dd0a09 0xbe17b802f0036 0x3e2021c4690af9 0x242024059805e) (w 0xfe424186090d96 0x1dc24181d080ef 0xbe02c802f031a 0x74202cc04904d1))) (q (q (w 0xbc11a81dd000e 0xc8c00d80f880ef 0xbe03b802f0472 0x1de191801b0471) (w 0x6c0dc81bd0e2d 0x12403bc0770646 0x2261688586810f 0x10a045c67d0431)) (q (w 0x52012c0250166 0x342c180158396 0x634017808b0346 0x340018014805f) (w 0xbc11c812d010e 0x21c13480070b06 0x9741af400d8b16 0x111200ac12d0d4e))))) (q (q (q (q (w 0x3407c402f840a 0xb841d6400d810e 0xe441fa83f3065e 0x340c686a70446) (w 0x171c352404381f2 0x5411183ad0e62 0x13da043c36d0846 0x14c18d805b0842)) (q (w 0xd7c18f82c30496 0x11e1d683af008e 0x17b41d480810b19 0x8a40b380530586) (w 0x13fc1b583690666 0x10c0438025008e 0x19bc0ff8648804b 0x4ec2eb82e3046e))) (q (q (w 0x10f4343402b8056 0x9600680250056 0x68c161827f0b09 0x10ec21c82350756) (w 0x1bac00d80f908ba 0x191411a402b825a 0xfd422c8569088a 0xdfc1b683a50cde)) (q (w 0x3e4006818d0056 0xae012812d0036 0x7cc2c382f9099d 0x196c13784790286) (w 0x72c01582890342 0x49c0c6846300ae 0x3e40038583001a 0x692006c0250036)))) (q (q (q (w 0x1ce4006401b86a6 0x3417b8269001b 0xfe41fe8382801b 0x160421d845b0e16) (w 0x16043998049001a 0x120c09c4025801a 0x342c080490506 0x7642c04025804a)) (q (w 0x23c370402b801a 0x128c063824f020e 0x7e428182970216 0xcec2bb873f0afe) (w 0x4540e58479045e 0x8dc2c3858305ea 0x1ce4093800700ae 0x11741a98237072e))) (q (q (w 0xac0ea843500b2 0x1934134402b8ad2 0x4e40158049086a 0xae00685810506) (w 0x44404282a100a1 0x62c2e683e108be 0x6b40b583f5033a 0x1604012802b0be6)) (q (w 0x1dc07c800d801a 0x944366400d801a 0x5421a858908b6 0xe042c7800d0b1a) (w 0x6342fd820f0a5e 0x16340968589022a 0x34091857f0b0a 0x1c1c0858e804b)))))) (q (q (q (q (q (w 0x16342bf80250b06 0x4540c685fb0b0a 0x1c5409685890246 0x9637581a3037e) (w 0x103a015c00d0621 0x341a04043801a 0x1460068410808f 0xdba029c00d06c9)) (q (w 0x341c94059801a 0x1de006839c80b7 0xe82040c00d073d 0x341d14085801a) (w 0x22e00683b0810f 0x402047c00d0715 0x342284091801a 0x26600684528127))) (q (q (w 0x51a04ec00d017d 0x3408640ab801a 0x19600680648167 0xa2a05fc00d04f5) (w 0x3403740c7801a 0x33600686b480df 0xbea067c00d0331 0x3413140f9801a)) (q (w 0x406006821281fb 0x122a082c00d0921 0x340114107801a 0x42e00683ec8047) (w 0x1062086c00d0525 0x3408e410f801a 0x3600680348223 0xd74112809d0421)))) (q (q (q (w 0xecc050403581d2 0x4043409d8116 0x16242e080428143 0x181439741138b1a) (w 0x4049411d8b16 0x4360e5810c8127 0x11ca074c0e901f9 0x35209ac71503fe)) (q (w 0x174c11e40d58ba6 0x49c0b781e8826f 0x51e1ac8098828b 0x16da0a4c4490131) (w 0x6d40c14153822a 0x162409b811882ab 0x54c08a811b037e 0x55e08a82d48233))) (q (q (w 0x55c0a980d3026d 0xfe2069c119022a 0x45411c82370876 0x7ac15b40d381a6) (w 0x1ec20e81150be6 0x13208cc1150b02 0x161209bc1430aca 0xcf4137805d078a)) (q (w 0x6342c3835305ea 0x21c27084f909de 0x34c08c80070002 0x72c025405d86f2) (w 0x34e1ae81788097 0x1bc07e844d0215 0xac2085c1cb05ea 0xf9c04e415384de))))) (q (q (q (q (w 0x5661e4808682af 0x2e41a785e30191 0xee2064c097017a 0x19c30d858b0c42) (w 0x81422283bf082e 0x1400080810a26 0xc1c05c8339003e 0xbf412182eb0c52)) (q (w 0x6424e80c9069e 0x7e04b80bd0042 0xf34103812901b9 0xc2400f82dd005e) (w 0x5c17e83070486 0x127405c8339069e 0x25c05e80210032 0x66225820c802f))) (q (q (w 0x15ac2c6871f0355 0x5c17f401f8b16 0x50c07a4017812e 0x86040847f0b06) (w 0x33a017c07b0b01 0xa0405a406782b6 0x6e41fd8276812f 0x2d41eb8138816b)) (q (w 0x19a04bc0970092 0xa041ef8581004a 0x19e1f7841b036a 0x196000814300c9) (w 0x862033c067012d 0x204010853f02e6 0x15c300861b0b02 0x1714000804103fe)))) (q (q (q (w 0x25c152824105a6 0xe342b5404180ce 0x16242c284ef00cf 0x43008581010e) (w 0x104043c3b503fe 0x21c09c4041812e 0x6e40de837704aa 0xf7412082a703c6)) (q (w 0x10602082ab0542 0x106020812705c5 0x2ac237821f0211 0x4340e580e501c2) (w 0x412043c13d0282 0x1a5c04bc57700ae 0x161c0a285890b82 0x2e6209852c816b))) (q (q (w 0x3dc2c540bd825e 0x118428584810c76 0x16342e080070b1e 0x8d430081290346) (w 0x16242c182050172 0xae409a86f88173 0x1afa064c2830366 0xe54087858b01e2)) (q (w 0x16342e0858f0002 0x8d430080070346 0x162420980bd0ad2 0x160c05c80c9056e) (w 0x2f609486848173 0x202064c13301b1 0xc9c01540818002 0x36600081948057))))))) (q (q (q (q (q (q (w 0x7c206ec0010321 0x40f640e18002 0x3d600081f281cb 0x162029c00100a5) (w 0x402d40598002 0x1de000807680b7 0x22a042c0010109 0x4048408b8002)) (q (w 0x26600080988123 0x72063c001018d 0x407c401d8002 0x3f600080fc81f3) (w 0x124a082c001086d 0x408341098002 0x8e0008022820f 0x442038c00100e1))) (q (q (w 0x400641118002 0x7e000801e801b 0x55a010c0010041 0x40ac412f8002) (w 0x4d600081468267 0x272074c00101d1 0x430b409d8002 0x5060008148827b)) (q (w 0x3ba000c0010215 0xb0c13a402d805a 0xa1c00483048217 0x15fc084858e8013) (w 0x1423841098b12 0x16004803d050e 0x262c5810d0b05 0xf6002847b0015)))) (q (q (q (w 0xf20a3c27902c9 0x7bc2c0403d815a 0x55e006809c8293 0x72c02680c101e9) (w 0x56624c85808183 0x16020b2c47900dd 0xd1c14841678012 0x4c048416b808a)) (q (w 0x5a42c040118022 0x67c21280f48027 0x1afc2c041698286 0x3260d680c882df) (w 0x12b20b8c1af0ded 0x189415f417386aa 0x5dc0c2818282eb 0x18c421441778c5a))) (q (q (w 0xeb411484fe82f3 0x13fc36e417b825a 0x4fc1af417f8c6a 0x184c174413f82f6) (w 0x199c02c417b875e 0x60e1bc845e80b3 0xde40c180610699 0x38633380e080c3)) (q (w 0x98403481b50051 0xdac27f825f0452 0x2c4081864b007a 0x97a01ec2d9000a) (w 0x12c2058c635018a 0x5ec18f829f0baa 0x196a062c3ad075e 0x14142872500c6))))) (q (q (q (q (w 0x82c33380e48207 0x134405f80cf0346 0x17a072c14300ee 0x1604072800f801e) (w 0x160c2c380ed00f6 0x17e03582af011a 0x50c072c1cb01e9 0x13442c1807b0b02)) (q (w 0x37c081805f00ee 0xcc046800e80bf 0xb7c06781a301c2 0x1ec2c081610286) (w 0x160c03b84d10986 0x17c2c582af00d6 0x18a40a786c0801f 0x18c0d986c302b2))) (q (q (w 0x5ca019c1a1031a 0xf9426b832b0176 0xf8c1ef822d04de 0x56c0ae81d70b1a) (w 0x1bc080804d02ee 0x111c2c081430b06 0x134405084e101f6 0x1ec02d852f00ee)) (q (w 0xd6c189805280bf 0x138402f857f01c6 0x17e06385830142 0xc6418b831301f1) (w 0x2842ec805f0b1e 0x3c01985870b12 0x1dc268814301ca 0xce03d85810b06)))) (q (q (q (w 0xcc0078009005d 0x16406a80568013 0x2540da81cb0502 0x2b40e4800b00d2) (w 0xd4c04c82c30b82 0xfc4392834d002e 0x2e1428583000a 0x160c080815b07c5)) (q (w 0x2c007c0df050a 0xb0c36385c08017 0xd4c1e9809907ca 0xbb41a8834b04de) (w 0x1474040853f085a 0x72c2c08605010a 0x1d404c40178b06 0x21c07f813d01ba))) (q (q (w 0x5840f280610afe 0x1dc24284c3002e 0x37c2b580850a3a 0x1b1a00bc5830396) (w 0x2642c683e50586 0x9bc1a9865507a6 0x21428e83510696 0x14fc1d9842d05da)) (q (w 0x16242c0858f0102 0xbe2c181cb0b16 0xce08e83b30455 0x5c2c7802f03ca) (w 0x14fc03b84850396 0x160c042851d0102 0x2c06f858b0b12 0x160200bc0090b12)))))) (q (q (q (w 0x5c086802f8e32 0x160c2c4800b0b16 0x5542e0400b8012 0x5e2c3857f0166) (w 0x5c2c081550169 0x163200bc5810b06 0x5c2c780a3089e 0x161c05085d90b02)) (q (w 0x12d402140178ad6 0x17042c680030132 0x16240bb805b0a5e 0x9ac20f4043831a) (w 0x29c05282470a0a 0x30c2bb80db01ae 0x50c057804d03ea 0x8618f85830042))) (q (w 0xc7c161857f0082 0xc5c09a808f0b1a 0x5c021858f0146 0x134405085d909c2) (w 0x16c2a78077090a 0x2c2c385890b06 0x4c0090ad6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68725584125978),(1,131951059410991),(2,14698537099),(3,2072763),(4,8670978634771957284896),(6,37480722280185769044033574),(7,1058466322848366747),(8,7180771335),(9,102815948431406),(10,16980385937),(12,94905289052747901348233258),(13,1878140139076280379),(14,508960090113040416),(15,9298240005718076948584),(16,6288143727102623114016442016276527),(17,8080367511959618453526),(18,927841040919289871),(19,936857583808274447),(20,1085495068646301872),(21,1585320400517333017),(22,132506251952285),(23,1310766),(24,8080516174183870578843),(25,7505387892666333287572443243102255),(26,940939013525403961419945697309),(27,1687623),(29,1058466322915647688),(30,1085496717913841871),(31,1058465771750244508),(35,1585320401323098192),(36,2072817),(37,94912114613803835848089656),(38,170428262187046),(39,15101305032),(40,1657386792259289136),(41,53332488683552),(43,1245207),(45,413),(46,9335061429120135864353),(50,3221610538),(51,1504281446889152559),(54,132506722099345),(55,4027015194),(56,170428262039571),(59,432),(60,203417436512315),(63,1504264404458921998),(64,420),(65,1837537373954220104),(66,416),(68,104580717454789898616406075),(69,424),(71,114860719424487787185266717),(72,7181221926),(73,7785431122),(75,684600475781824544),(76,53332488618016),(77,8117553791813754781834),(78,7248633898),(79,129207314538635),(80,428),(84,123155504037921),(85,481918149437308975),(88,1058469622188728480),(89,3579078221850168524829),(92,15033819194),(94,11812413585),(95,3221610510),(96,1396148322628280345),(98,846823530722402731279152054416),(100,15772016813),(101,128104917229738),(102,14020088505352482938909),(103,3154460686),(104,936862535503962257),(105,1558314196654071834),(108,1360113478899384334),(115,132506252288176),(116,50583642267677),(119,132506252443808),(122,170427658059798),(123,1135039063264813231),(126,6174760986),(130,28723617905),(131,58829979648079),(132,1135030261869314080),(133,941321049181347888),(135,1135030266030063648),(136,436897547668365329),(137,13577884625315765780528),(139,85772108693537),(140,15032762401),(141,123155772473377),(142,1630431715216810031),(146,123705796829329),(151,68727060914218),(152,13577524282917670182992),(153,5503500310),(155,170435040206895),(157,16174620832),(159,123709756276881),(160,4612212999513684181024),(162,15101190301),(163,13355924648407215857675),(164,10537345070),(165,13577366650333239771216),(168,132506252435616),(169,1504313881341321286),(171,4575274454475914690598),(177,32340684347767820887670790),(178,119857236901947),(179,128655344123930),(180,13209264918295558348822),(181,1053958324973297819),(183,129205166882862),(184,132503701938349),(186,1085484072321990798),(188,1666470965112750130),(191,1013430326574776480),(192,10738704529),(205,96768768688296),(208,1058466322848366766),(237,1072091135083769661873400815641),(242,11585037196439035723823),(247,11745337497),(256,109417084915129649931706447),(262,1414163272303001642),(267,188031119769622),(273,139103322103968),(296,131955220553809),(306,98967322099857),(314,563012083009585200),(318,6774587279018832520536411041497158),(320,132506923425997),(326,8670951612624504479882),(330,7859141725703172726934),(333,1824007880823758854),(334,1630361895557636173),(337,129205167022126),(340,9298244509318241452204),(342,990912328102002771),(345,373840555345526790),(357,188022998581273),(363,132506990534857),(365,11342708881),(371,1085491219280551951),(375,196819762872367),(385,196828219367522),(396,138553499271261),(404,15975961310911032246286),(410,12987016787981905428497),(427,10201342041),(431,123709823385745),(435,12987016787981636993041),(440,139103053766856),(450,131957099831405),(452,9298172442926029996188),(454,1504255607157678097),(455,12987016787981905813536),(467,12013887648),(477,196828218310694),(485,1135039612953428137),(488,120409074057373),(511,128657693171867),(513,9298244509318241714379),(525,1482928),(543,12765583798203610259485),(554,1135039063265091786),(555,1414224295265525810),(560,12987232991552560046177),(563,16174686254),(567,213856219643910),(570,218254266155014),(572,119857236893723),(574,224853617901608),(575,3449143),(578,3547451),(580,563003285842886688),(586,1058466322848489614),(589,188022998482969),(590,113813212414094),(591,12550774954),(592,132506923262125),(596,166029477404714),(597,17531343052985563827470346),(609,3547439),(616,3547447),(618,196819158614063),(624,3514715),(631,3514703),(634,3449175),(636,3514711),(642,16174710961),(649,3449191),(650,3481959),(652,198465338834984),(654,3416427),(656,3481963),(662,1409184),(671,3449203),(692,1515692),(731,16174653600),(736,131951059804241),(748,3514721),(756,139102986281120),(757,3481903),(770,1917027),(772,12550832298),(774,102816753819802),(777,123709823721632),(780,12349317273),(784,11409670183),(786,132505379938511),(787,15771852939),(794,1013430327178813600),(810,13356005721448725102666),(814,203418040549429),(815,120960977616923),(827,16174710956),(834,11812470937),(839,132502963200081),(840,129207314800810),(842,12349284497),(843,1286297),(855,1507377),(861,120409073991837),(866,12550750355),(868,113809252540462),(869,16443138194),(885,113259361722383),(897,102816753819818),(901,1139544862251368620),(906,1482912),(916,16174743598),(918,990912328639144093),(925,1310873),(928,88518270001231),(929,936862535235526801),(932,1135039063264690346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2501561,get4 s2501561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2501561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xecc0a1800d09a9 0x14740408513023a 0x111c005c161010a 0xcc2c7400d8b06) (w 0x72c01781e5001a 0x20429f8077090a 0x162c2c180850a3a 0x17a429640098012)) (q (w 0xd5a006c09906a6 0x4dc2c0401783de 0x1dc2688583002e 0x94400e800d0212) (w 0x362c485850b1a 0xb141c7824b04f9 0x3200bc3250642 0x19c2c0400d8012))) (q (q (w 0x15dc34281b5037e 0x13bc27c80370936 0x1062c485850142 0x3240da85690475) (w 0x24020800c8087 0xc9400882b28013 0x51c14e842d00fe 0x72c00e838f0c0a)) (q (w 0x13bc2c185850b1a 0x20429f80a10bb2 0x362c580850a3a 0x72c05580330015) (w 0x21428e80810a7e 0xa14007834c8017 0x15ac03181a0801f 0xd4c1b88335092a)))) (q (q (q (w 0x162405085d9001e 0xa1422a800e8023 0x25a008c58d0022 0xce09081230b82) (w 0xcc2bf835b01d1 0x161c2c480090b06 0x181421440118022 0xcd41a9845d085e)) (q (w 0x17642c681290ad6 0xce040853f0142 0x170406f874302cd 0xac01182490586) (w 0x15dc02b83270936 0x13e42c181cb0066 0x442c480a10bb2 0x9bc06840238012))) (q (q (w 0x2cc21f81670586 0x160c091857f08f2 0xae2c380a109c2 0x2cc2bf8121012d) (w 0x8c2c3802b0b82 0x2400885890b06 0xae1b180cc8047 0x11f411081f70095)) (q (w 0x5340d380830b02 0xd9c12d81a30006 0x15ac00f8113066a 0x15dc015857f0246) (w 0x8c2c7838508c2 0x1344242852f0a9e 0x28403b805b0bb2 0x242c185890b1a))))) (q (q (q (q (w 0x2cc00b40118022 0x13bc2c181210afe 0x7412880a10bb2 0xd5c1e785850b1a) (w 0x242c2858d003a 0x162400680110b12 0x46024800d8022 0x15fc084868f0055)) (q (w 0x153c2c781bf0246 0x3c2c2401780b6 0x14c088858706a6 0x163c2bb83270912) (w 0x160c00880170ad6 0xea007c009001a 0xf940b2858505ae 0xac11282c3058e))) (q (q (w 0x3c090857f0212 0x15ac02d854f0b1e 0x342c18011002e 0x6404e40098012) (w 0x6d41e5819b02b6 0x18140e585810852 0x14fc03b84850016 0x162c2c1858f0102)) (q (w 0x260048011001a 0x16040da83cb0335 0x1622006c15b02c2 0x88c06240098012) (w 0x26a007c36d002a 0x2fa002c285000a 0x26a008c0030dd6 0x160404f803702a6)))) (q (q (q (w 0x142c287410022 0x541b6800f024e 0x163405084f909de 0x88c008802e801f) (w 0x6c07e4017802a 0x49c00dc4790033 0x2140078587002e 0x72c0bc400f8b06)) (q (w 0x5e2c1836d0c0a 0x160c04281450035 0x20429f80170b0e 0xb24083401b801e) (w 0x5c2c3801b0b0a 0x16342c580150ad6 0x3e00780810a7e 0x15fc11280b102c9))) (q (q (w 0x3242964015828a 0x4fc00bc0110b02 0x15fc09280168037 0x6c2c3858f011e) (w 0x4142708583002a 0x153c03b84850b1e 0x1200ac58d00b6 0x16093828508aa)) (q (w 0x5e2bf822502c9 0x3240e584570e91 0x5c00280110b02 0x49c096857f044a) (w 0x163c03b8485002a 0x184c0bf40058b06 0xd4066858706a6 0x4c200ac1450afe)))))) (q (q (q (q (q (w 0x16142c6856b0592 0x4fc1a980888037 0x5400d812506be 0x562c783850b16) (w 0x10b406f826f0559 0x18140e5806f0caa 0x21428e80810a7e 0x3342c383530b16)) (q (w 0x49c2bf8035044a 0x163c2c58385002a 0x28427085830b1a 0x153c2978077090a) (w 0x5fa002c00500b6 0x13a00ac6350666 0xb407781510712 0x160c01e80168037))) (q (q (w 0x12400d81270b1e 0x1bc027865e803b 0x5a42c081b501ce 0x15c01b813305da) (w 0x20400b84d10a26 0x89400e858500ee 0x6c09581270afe 0x7602485830b1e)) (q (w 0x162c0e5800d0419 0x15fc1128077090a 0x6c093858f0b06 0x1602006c01d0092) (w 0xc42c0401b851a 0x7e0c681a0803b 0x1602011c0cb0b01 0x5c42c0402b81ee)))) (q (q (q (w 0xc605c8580805b 0x362019c0430b01 0x15da01ac07d00e6 0x30400881f50d2a) (w 0x50c2c1801f009a 0x2403b84d10232 0x11e402e845c8023 0x162403c8019085e)) (q (w 0x20429f80850b0e 0x6a416780508033 0x129c0fd811f0786 0x2dc14d847509a6) (w 0x5240a1804d01ea 0x3b407584310aee 0xbd400080790596 0x163c00b80fb0396))) (q (q (w 0x163400885870032 0x134402d852f0b06 0x20429f84f500ee 0x102008c0090b12) (w 0x4540088033003e 0x189401040198012 0xd42c280470502 0xa54252811f071a)) (q (w 0x15dc05780b708de 0x30407a80ed03ea 0x141c0e58001009a 0x28427784c300b6) (w 0x454019814300e2 0xc642c3807709a2 0x160c00c801701f6 0x44024858f0b12))))) (q (q (q (q (w 0x2c08c40018012 0x242c180010b16 0x4002800f0003 0xf1a000c001001a) (w 0xeec20140058a32 0x18940ba82bd0492 0x2e20182bc8013 0x1c2a006c2090001)) (q (w 0x4bc2c7400f8d96 0x5e35d80008023 0x2003c0070001 0x442c64019843a) (w 0x5b400040118b16 0x861518000803f 0x2019c0f30001 0x864000403581e2))) (q (q (w 0x4e00980008077 0x201ec6c50001 0x1cb4000401b8036 0x10e30680008083) (w 0x12aa023c7030001 0x74000404b801a 0x1363048000803b 0x2028c16f0001)) (q (w 0x1284000403f807e 0x16624f800080a7 0x2015c02b0001 0xb4000405d87a2) (w 0x3600680308003 0x6a00ec4670039 0x3c01d401b8c4e 0x1c015400f807a)))) (q (q (q (w 0xb62b487288057 0xc0c15f40018002 0xa2005c3b30016 0x72011c4670046) (w 0xb4008401d8042 0x56c009c013000e 0x802014c01900a2 0xb62c285870c0a)) (q (w 0x4e0ad80210025 0x3d200ec01d0055 0xec36481c30c42 0x3400a812b00ae) (w 0x1dc26880330026 0x10c40ed40158052 0x12c0e281f7044e 0x19540a6817d0072))) (q (q (w 0x15fc302814b04ea 0x163c2c685770e82 0x4ac2c585850022 0x14bc2908015005e) (w 0x1c03b805b0116 0xa400e8035001a 0x8c00d40158002 0x15fa00dc00d0056)) (q (w 0x5142c3858f01a6 0x138400380df001a 0xb400a80290142 0x6c003808b0a42) (w 0x40148013002a 0xe00180648003 0x80c00181bb0469 0x4001c01f0272))))))) (q (q (q (q (q (w 0x56c003801102b6 0x4e024800d8032 0x3400ac0530ced 0x5340af80048037) (w 0x24a002c0bf019e 0xdcc0a0834b05da 0x43c2c4810907a6 0xb0416182e704de)) (q (w 0x148428a80090016 0x163c2c580010116 0x1401b80550c0a 0x135412482570cba) (w 0x163c302814305de 0x20428a853f0b16 0x101c000801b0116 0x4e2004c00d0026))) (q (q (w 0x2e08a80530276 0x1c28285b70551 0x2c2c582ef077e 0x2408a808b0a2a) (w 0x12a2004c00d0002 0x64021815b0d5e 0x404585eb0012 0xfc30c80568013)) (q (w 0x8d407a80250d22 0x56c01d80470386 0x11fc0a18065017e 0x106a005c0010102) (w 0x54005c00b0346 0x1340ad8002801b 0xe000800d0016 0x12005c1cd02c5)))) (q (q (q (w 0x95c040853f0cba 0x145417781430122 0x422002c4070116 0xffc0b582910082) (w 0x127416182d9008a 0x1402a80270582 0xefc2c7860500da 0x924045851505de)) (q (w 0x160a1858b0122 0x15c127800b01e9 0x68c05e81430122 0x11fc03b80bf0652) (w 0x181432e80110286 0xf0c040853f0b1e 0x14542c582ef0b1a 0x2e00080030116))) (q (q (w 0x1540c7810b0575 0x4432a826f0016 0x148400480050b1a 0x9242c786050116) (w 0x50c001858b0122 0x162c04880370002 0x1600081430006 0x3a004c1570121)) (q (w 0x240ad804900b2 0x14223858b0286 0x46a000c0030002 0x5a001c11504ca) (w 0x45a002c05d074e 0x2608a813f0e76 0x1c5408d82db0005 0x1a5c0544003822a))))) (q (q (w 0xe08a80030302 0x45c1c4804f06bd 0xc003873b0012 0x85a003c001022a) (w 0x13e40038005028a 0x45439d80570142 0x10006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h55 h61 h79 h94 h95 h96 h123 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u51 := (R (R (R Z3975 u15 15) u79 79) u115 115)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2501561 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1437 96),(R Z2802 u114 114),(R u1 Z9 1)⟩,⟨Z377,Z1881,Z3335,Z377⟩,⟨Z687,Z2117,Z3739,Z687⟩,⟨(R u18 Z1089 18),Z2370,(R (R Z3963 u15 15) u79 79),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1507,(R u57 Z2920 57),(R u65 Z129 65)⟩,⟨Z471,(R u98 Z1936 98),Z3456,Z471⟩,⟨(R u96 Z815 96),(R u43 Z2224 43),Z3806,(R u96 Z815 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2459,Z4110,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),(R u124 (R u123 Z3107 123) 124),(R u65 Z233 65)⟩,⟨Z571,(R (R Z2010 u111 111) u119 119),Z3542,Z571⟩,⟨(R u27 Z934 27),(R Z2300 u61 61),Z3839,(R u27 Z934 27)⟩,⟨Z1231,(R u51 Z2653 51),Z1231,Z1231⟩⟩,⟨⟨(R Z326 u15 15),(R u98 Z1828 98),(R u63 Z3235 63),(R Z326 u15 15)⟩,⟨Z624,Z2052,Z3639,Z624⟩,⟨Z1038,Z2343,Z3882,Z1038⟩,⟨(R u82 Z1323 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,Z2872,(R u65 Z28 65)⟩,⟨Z396,Z1894,Z3342,Z396⟩,⟨Z694,(R u98 Z2152 98),Z3759,Z694⟩,⟨(R u82 Z1115 82),Z2380,(R (R Z3972 u15 15) u79 79),(R u82 Z1115 82)⟩⟩,⟨⟨Z158,Z1520,(R (R (R u57 Z2934 57) u59 59) u61 61),Z158⟩,⟨(R Z506 u66 66),(R u98 Z1943 98),Z3488,(R Z506 u66 66)⟩,⟨(R u96 Z820 96),Z2236,Z3813,(R u96 Z820 96)⟩,⟨Z1201,Z2479,Z4137,Z1201⟩⟩,⟨⟨Z249,Z1746,Z3194,Z249⟩,⟨Z586,Z2021,Z3574,Z586⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),(R (R Z2323 u111 111) u125 125),Z3861,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨(R u27 Z1247 27),(R u124 Z2690 124),(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1840 98),(R u63 Z3266 63),(R Z347 u79 79)⟩,⟨Z628,Z2060,Z3680,Z628⟩,⟨Z1051,Z2356,Z3886,Z1051⟩,⟨(R u27 Z1343 27),Z2768,(R u27 Z1343 27),(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1471 u61 61),(R Z2884 u55 55),(R u1 Z100 1)⟩,⟨(R u65 Z437 65),(R Z1903 u97 97),Z3385,(R u65 Z437 65)⟩,⟨Z712,Z2166,Z3784,Z712⟩,⟨(R Z1151 u55 55),(R u63 (R u43 Z2394 43) 63),Z4025,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z199 1),(R u63 (R u27 Z1571 27) 63),(R u57 Z2972 57),(R u1 Z199 1)⟩,⟨(R u27 Z520 27),(R Z1979 u55 55),Z3496,(R u27 Z520 27)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u124 Z2265 124),Z3827,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1213 96),(R (R Z2486 u111 111) u128 128),Z4164,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z295 u66 66),Z1779,(R Z3198 u61 61),(R Z295 u66 66)⟩,⟨Z591,Z2039,Z3579,Z591⟩,⟨(R u82 Z1000 82),(R (R Z2328 u111 111) u125 125),Z3874,(R u82 Z1000 82)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u121 121),Z2710,(R (R (R Z1283 u81 81) u91 91) u121 121),(R (R (R Z1283 u81 81) u91 91) u121 121)⟩⟩,⟨⟨Z359,Z1854,Z3318,Z359⟩,⟨Z654,(R u57 (R u43 Z2067 43) 57),Z3716,Z654⟩,⟨Z1064,Z2361,Z3909,Z1064⟩,⟨(R (R u27 Z1366 27) u59 59),Z2783,(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2906 u119 119) u128 128),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u34 Z1911 34),Z3437,(R u65 Z449 65)⟩,⟨Z790,(R (R u43 Z2193 43) u59 59),Z3800,Z790⟩,⟨Z1158,Z2448,Z4060,Z1158⟩⟩,⟨⟨(R u1 Z213 1),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u124 (R u123 Z3100 123) 124),(R u1 Z213 1)⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R (R Z2005 u111 111) u119 119),Z3536,(R (R (R Z561 u79 79) u91 91) u107 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u124 Z2269 124),Z3832,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1223 96),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨Z306,(R u34 Z1811 34),Z3220,Z306⟩,⟨Z615,Z2045,Z3613,Z615⟩,⟨(R u82 Z1011 82),Z2332,Z3878,(R u82 Z1011 82)⟩,⟨(R u18 Z1306 18),(R (R Z2726 u55 55) u61 61),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z366,Z1868,Z3325,Z366⟩,⟨(R Z666 u79 79),(R u57 (R u43 Z2080 43) 57),Z3722,(R Z666 u79 79)⟩,⟨(R Z1071 u81 81),Z2365,Z3924,(R Z1071 u81 81)⟩,⟨(R u27 Z1402 27),Z2794,(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u124 (R u96 Z1438 96) 124),(R Z2804 u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z379,Z1886,Z3337,Z379⟩,⟨Z690,(R u98 Z2145 98),Z3741,Z690⟩,⟨Z1100,Z2374,(R (R Z3965 u15 15) u79 79),Z1100⟩⟩,⟨⟨(R u65 Z130 65),Z1508,(R u57 Z2922 57),(R u65 Z130 65)⟩,⟨Z472,(R u98 Z1937 98),Z3458,Z472⟩,⟨(R u96 Z817 96),(R u43 Z2227 43),Z3808,(R u96 Z817 96)⟩,⟨Z1182,Z2460,Z4113,Z1182⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),(R u124 Z3112 124),(R u65 Z237 65)⟩,⟨Z575,Z2011,Z3543,Z575⟩,⟨(R u51 (R u27 Z935 27) 51),(R Z2302 u61 61),Z3840,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1235,(R u51 Z2654 51),Z1235,Z1235⟩⟩,⟨⟨Z336,(R u98 Z1836 98),(R u63 Z3236 63),Z336⟩,⟨Z625,Z2054,Z3641,Z625⟩,⟨Z1039,Z2345,Z3883,Z1039⟩,⟨(R u82 Z1328 82),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1464,(R Z2880 u55 55),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z399,Z1898,Z3343,Z399⟩,⟨Z695,(R u98 Z2154 98),Z3761,Z695⟩,⟨(R Z1126 u94 94),(R u63 Z2385 63),(R (R Z3976 u15 15) u79 79),(R Z1126 u94 94)⟩⟩,⟨⟨Z159,(R Z1521 u32 32),(R (R (R u57 Z2935 57) u59 59) u61 61),Z159⟩,⟨(R Z507 u66 66),(R u98 Z1948 98),Z3489,(R Z507 u66 66)⟩,⟨(R u96 Z822 96),Z2241,Z3817,(R u96 Z822 96)⟩,⟨(R Z1203 u32 32),(R (R Z2482 u111 111) u128 128),Z4140,(R Z1203 u32 32)⟩⟩,⟨⟨Z261,(R u51 (R u43 Z1763 43) 51),Z3195,Z261⟩,⟨Z587,Z2028,Z3575,Z587⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R (R Z2325 u111 111) u125 125),Z3866,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u124 Z2691 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z353,(R u98 Z1841 98),(R u63 Z3267 63),Z353⟩,⟨Z637,Z2063,Z3683,Z637⟩,⟨Z1053,Z2357,(R (R Z3897 u15 15) u79 79),Z1053⟩,⟨(R u27 Z1346 27),(R Z2779 u50 50),(R u27 Z1346 27),(R u27 Z1346 27)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1473 u61 61),Z2897,(R u1 Z101 1)⟩,⟨(R u65 Z440 65),Z1905,Z3397,(R u65 Z440 65)⟩,⟨(R Z722 u94 94),(R u43 Z2174 43),Z3787,(R Z722 u94 94)⟩,⟨(R Z1153 u55 55),(R u63 Z2396 63),Z4053,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1649 96),(R u124 Z3003 124),(R u1 Z205 1)⟩,⟨(R u43 (R u27 Z522 27) 43),(R Z1982 u55 55),Z3517,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u82 Z906 82),(R u124 Z2266 124),Z3829,(R u82 Z906 82)⟩,⟨(R u96 Z1216 96),(R u57 (R u51 Z2499 51) 57),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1793 u97 97) u107 107) u115 115),(R Z3199 u61 61),(R Z296 u66 66)⟩,⟨Z603,Z2040,Z3586,Z603⟩,⟨(R u82 Z1007 82),Z2329,Z3875,(R u82 Z1007 82)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R Z2721 u55 55) u61 61),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩,⟨⟨Z362,Z1860,Z3319,Z362⟩,⟨Z663,(R u57 Z2074 57),Z3718,Z663⟩,⟨Z1065,Z2362,Z3914,Z1065⟩,⟨(R (R u27 Z1367 27) u59 59),Z2787,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2907 u119 119) u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R u34 Z1918 34),Z3439,(R u65 Z450 65)⟩,⟨Z792,(R (R u43 Z2195 43) u59 59),Z3801,Z792⟩,⟨(R (R Z1177 u95 95) u119 119),Z2453,Z4061,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u124 (R u123 Z3101 123) 124),(R u65 Z227 65)⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R Z2006 u111 111),Z3538,(R (R (R Z563 u79 79) u91 91) u107 107)⟩,⟨Z917,Z2294,Z3833,Z917⟩,⟨(R u96 Z1225 96),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z310,(R u34 Z1813 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z310⟩,⟨Z616,Z2046,Z3620,Z616⟩,⟨Z1023,Z2333,Z3879,Z1023⟩,⟨Z1311,Z2736,Z1311,Z1311⟩⟩,⟨⟨Z369,(R Z1874 u33 33),Z3327,Z369⟩,⟨Z671,Z2097,Z3724,Z671⟩,⟨(R Z1072 u81 81),Z2367,Z3936,(R Z1072 u81 81)⟩,⟨(R (R Z1420 u32 32) u60 60),Z2795,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 (R u96 Z1439 96) 124),(R Z2805 u114 114),(R u65 Z24 65)⟩,⟨Z381,Z1892,Z3339,Z381⟩,⟨Z691,(R u98 Z2148 98),Z3756,Z691⟩,⟨(R u82 Z1103 82),Z2375,(R (R Z3969 u15 15) u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨Z139,Z1510,(R u57 Z2932 57),Z139⟩,⟨Z497,(R u98 Z1938 98),Z3469,Z497⟩,⟨Z818,(R u43 Z2228 43),Z3809,Z818⟩,⟨Z1192,Z2474,Z4124,Z1192⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),(R (R u124 Z3123 124) u128 128),(R u65 Z238 65)⟩,⟨Z580,Z2019,Z3546,Z580⟩,⟨(R u51 (R u27 Z937 27) 51),Z2311,Z3841,(R u51 (R u27 Z937 27) 51)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2666,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z342,(R u98 Z1837 98),(R u63 Z3246 63),Z342⟩,⟨Z626,Z2055,Z3661,Z626⟩,⟨Z1043,Z2348,Z3884,Z1043⟩,⟨(R u82 Z1329 82),Z2753,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1469 u61 61),(R Z2881 u55 55),Z88⟩,⟨(R u1 Z417 1),(R Z1900 u97 97),Z3349,(R u1 Z417 1)⟩,⟨Z697,(R u98 Z2160 98),Z3762,Z697⟩,⟨Z1129,(R u63 (R u43 Z2388 43) 63),(R (R Z3977 u15 15) u79 79),Z1129⟩⟩,⟨⟨(R Z188 u66 66),(R Z1526 u32 32),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z188 u66 66)⟩,⟨(R Z509 u66 66),Z1955,Z3491,(R Z509 u66 66)⟩,⟨(R u96 Z823 96),(R u124 Z2261 124),Z3823,(R u96 Z823 96)⟩,⟨(R u96 Z1210 96),(R (R Z2484 u111 111) u128 128),Z4158,(R u96 Z1210 96)⟩⟩,⟨⟨Z262,(R u43 Z1764 43),Z3196,Z262⟩,⟨Z588,Z2030,Z3577,Z588⟩,⟨(R u18 Z983 18),(R (R Z2326 u111 111) u125 125),Z3868,(R u18 Z983 18)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2696 u114 114) u115 115),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z356,Z1850,(R u63 Z3272 63),Z356⟩,⟨Z638,Z2064,Z3684,Z638⟩,⟨Z1058,Z2358,Z3902,Z1058⟩,⟨(R (R u27 Z1363 27) u59 59),Z2781,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩⟩⟩,⟨⟨⟨Z113,Z1490,Z2898,Z113⟩,⟨(R u65 Z441 65),(R u34 Z1906 34),Z3399,(R u65 Z441 65)⟩,⟨Z777,(R u43 Z2185 43),Z3789,Z777⟩,⟨(R Z1154 u55 55),(R u63 (R u43 Z2399 43) 63),Z4055,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u124 Z3004 124),(R u1 Z207 1)⟩,⟨(R u43 (R u27 Z528 27) 43),(R Z1983 u55 55),Z3524,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u82 Z907 82),Z2267,Z3830,(R u82 Z907 82)⟩,⟨(R u96 Z1217 96),(R u51 Z2597 51),(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨Z300,(R (R (R Z1796 u97 97) u107 107) u115 115),(R Z3200 u61 61),Z300⟩,⟨Z612,Z2042,Z3596,Z612⟩,⟨(R u82 Z1008 82),Z2330,Z3876,(R u82 Z1008 82)⟩,⟨Z1288,(R (R Z2722 u55 55) u61 61),Z1288,Z1288⟩⟩,⟨⟨Z363,Z1866,Z3321,Z363⟩,⟨Z664,(R u57 (R u43 Z2076 43) 57),Z3719,Z664⟩,⟨Z1069,Z2363,Z3917,Z1069⟩,⟨Z1394,Z2788,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u34 Z1922 34),Z3445,(R u65 Z452 65)⟩,⟨Z795,(R (R u43 Z2196 43) u59 59),Z3803,Z795⟩,⟨(R (R Z1179 u95 95) u119 119),Z2456,Z4064,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u124 (R u123 Z3105 123) 124),(R u65 Z231 65)⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R (R Z2008 u111 111) u119 119),Z3539,(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨(R u27 Z922 27),(R Z2297 u61 61),Z3835,(R u27 Z922 27)⟩,⟨(R u96 Z1226 96),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z319,(R u98 Z1826 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z319⟩,⟨Z617,Z2047,Z3632,Z617⟩,⟨Z1025,Z2339,Z3880,Z1025⟩,⟨(R u82 Z1316 82),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z373,(R Z1877 u33 33),Z3328,Z373⟩,⟨Z676,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3733,Z676⟩,⟨(R u18 Z1077 18),Z2368,Z3939,(R u18 Z1077 18)⟩,⟨(R u96 Z1432 96),Z2799,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z1440 124),Z2859,(R u65 Z25 65)⟩,⟨Z387,Z1893,Z3341,Z387⟩,⟨Z693,(R u98 Z2151 98),Z3758,Z693⟩,⟨(R u82 Z1109 82),Z2377,(R (R Z3971 u15 15) u79 79),(R u82 Z1109 82)⟩⟩,⟨⟨Z146,Z1519,(R (R (R u57 Z2933 57) u59 59) u61 61),Z146⟩,⟨Z498,(R u98 Z1942 98),Z3471,Z498⟩,⟨(R u96 Z819 96),(R u43 Z2230 43),Z3810,(R u96 Z819 96)⟩,⟨Z1198,Z2476,Z4136,Z1198⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3177,(R u65 Z239 65)⟩,⟨Z581,Z2020,Z3570,Z581⟩,⟨Z949,Z2320,Z3854,Z949⟩,⟨(R u57 Z1245 57),(R (R Z2673 u50 50) u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z345,(R u98 Z1839 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z345⟩,⟨Z627,Z2057,Z3670,Z627⟩,⟨(R Z1044 u17 17),Z2349,Z3885,(R Z1044 u17 17)⟩,⟨(R Z1337 u94 94),Z2755,(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1470 u61 61),(R Z2883 u55 55),(R u1 Z99 1)⟩,⟨Z429,(R Z1901 u97 97),Z3384,Z429⟩,⟨Z701,(R u98 Z2161 98),Z3763,Z701⟩,⟨Z1132,(R u63 Z2390 63),(R (R Z3980 u15 15) u79 79),Z1132⟩⟩,⟨⟨(R Z190 u66 66),(R u63 (R u27 Z1566 27) 63),Z2965,(R Z190 u66 66)⟩,⟨Z512,Z1958,Z3495,Z512⟩,⟨(R Z825 u79 79),Z2262,Z3826,(R Z825 u79 79)⟩,⟨Z1212,(R (R Z2485 u111 111) u128 128),Z4161,Z1212⟩⟩,⟨⟨(R Z294 u66 66),(R u51 (R u43 Z1766 43) 51),Z3197,(R Z294 u66 66)⟩,⟨Z590,Z2031,Z3578,Z590⟩,⟨(R u82 Z998 82),(R Z2327 u125 125),Z3873,(R u82 Z998 82)⟩,⟨Z1267,Z2700,Z1267,Z1267⟩⟩,⟨⟨Z357,Z1852,Z3317,Z357⟩,⟨(R Z644 u15 15),(R u43 Z2065 43),Z3686,(R Z644 u15 15)⟩,⟨Z1063,Z2359,Z3906,Z1063⟩,⟨(R (R u27 Z1364 27) u59 59),Z2782,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1494 u94 94) u95 95),Z2904,(R u65 Z116 65)⟩,⟨(R u65 Z447 65),(R u34 Z1910 34),Z3410,(R u65 Z447 65)⟩,⟨Z788,(R (R u43 Z2191 43) u59 59),Z3792,Z788⟩,⟨(R Z1155 u55 55),Z2435,Z4056,(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z212 1),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u124 Z3007 124),(R u1 Z212 1)⟩,⟨(R u43 (R u27 Z532 27) 43),Z1988,Z3534,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u82 Z910 82),(R u124 Z2268 124),Z3831,(R u82 Z910 82)⟩,⟨(R u96 Z1222 96),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z304,(R u34 Z1802 34),(R Z3201 u61 61),Z304⟩,⟨Z614,Z2043,Z3601,Z614⟩,⟨(R u82 Z1009 82),Z2331,Z3877,(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),(R (R Z2724 u55 55) u61 61),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z365,Z1867,Z3323,Z365⟩,⟨(R Z665 u79 79),(R u43 Z2077 43),Z3721,(R Z665 u79 79)⟩,⟨(R Z1070 u81 81),Z2364,(R (R Z3919 u15 15) u79 79),(R Z1070 u81 81)⟩,⟨(R u27 Z1397 27),Z2793,(R u27 Z1397 27),(R u27 Z1397 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1506,(R (R Z2910 u119 119) u128 128),(R u65 Z128 65)⟩,⟨Z460,(R u98 Z1932 98),Z3446,Z460⟩,⟨(R (R Z798 u15 15) u32 32),Z2223,Z3805,(R (R Z798 u15 15) u32 32)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2458,Z4105,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u124 (R u123 Z3106 123) 124),(R u65 Z232 65)⟩,⟨Z569,(R (R Z2009 u111 111) u119 119),Z3540,Z569⟩,⟨(R u27 Z925 27),(R Z2299 u61 61),Z3837,(R u27 Z925 27)⟩,⟨(R u96 Z1228 96),Z2647,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R Z322 u15 15),(R u98 Z1827 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z322 u15 15)⟩,⟨Z618,Z2051,Z3635,Z618⟩,⟨Z1027,Z2341,Z3881,Z1027⟩,⟨(R u82 Z1322 82),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z374,Z1880,Z3333,Z374⟩,⟨Z681,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3735,Z681⟩,⟨(R u18 Z1087 18),Z2369,(R (R Z3940 u15 15) u79 79),(R u18 Z1087 18)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z2801 u114 114),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
