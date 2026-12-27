import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2536570 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133052584837166) (lf 90119) (lf 90119)) (lf 62125695688749) (lf 7852433491) (lf 2039929)) (node (node (lf 927820697673220230) (lf 136355683172466) (lf 927820697673220230) (lf 927820697673220230)) (lf 1515577) (lf 53332555817045) (lf 3490079)) (node (lf 981886983818403978) (lf 5973352521) (lf 57731273482279) (lf 3457359)) (node (lf 15637749927) (lf 936862535504150670) (lf 1135037413930401964) (lf 3228021))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 132503030849681) (lf 48934106587159) (lf 14020102025498824900700)) (node (lf 5570453523) (lf 12550758555) (lf 139103322218715) (lf 3408175)) (node (lf 1288081172622131214) (lf 58829979639883) (lf 62129454243913) (lf 3359067)) (node (lf 10994736881380184383498) (lf 53331750363153) (lf 132506990543024) (lf 3408255))) (node (node (node (lf 13624254603) (lf 123159664394326) (lf 13624254603) (lf 13624254603)) (lf 63225878437907) (lf 66526963769431) (lf 8658034785)) (node (lf 5838659591) (lf 1441222253261226016) (lf 6510338135) (lf 3211577)) (node (lf 1482921) (lf 1053962173263995018) (lf 1925227) (lf 3162467)) (node (lf 3288702989) (lf 132506252353737) (lf 133605898215603) (lf 131951059927056))) (node (node (node (lf 3154239499) (lf 131956428636256) (lf 3154239499) (lf 3154239499)) (lf 1482931) (lf 51133398278171) (lf 3514795)) (node (lf 3959644171) (lf 56630151012359) (lf 123709890961569) (lf 3195205)) (node (lf 127005338443943) (lf 15906611405) (lf 68727060930637) (lf 3457387)) (node (lf 25841409253391) (lf 12470404365078758055954) (lf 139104933028053) (lf 2031736)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 7583703087) (lf 7852499029) (lf 66527500640313)) (node (lf 97317584773263) (lf 8120639543) (lf 68725718605909) (lf 3227941)) (node (lf 10478164982626875817996) (lf 14564270279) (lf 1612345848116068390) (lf 3260753)) (node (lf 15637881001) (lf 1712209) (lf 62129722499121) (lf 3252619))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 1080961229026328720) (lf 12617996333166656897046) (lf 139104664527069)) (node (lf 14161207443) (lf 16980074677) (lf 139103053766861) (lf 3211569)) (node (lf 270365) (lf 12175256455500821782538) (lf 13282160193960348811304) (lf 3490139)) (node (lf 102816082649227) (lf 123709085573325) (lf 64329148555315) (lf 3539327))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 12691900403601495457864) (lf 1056865)) (node (lf 100065692762246) (lf 178126521466952) (lf 6376087631) (lf 3473723)) (node (lf 30239724216359) (lf 7315497035) (lf 1630362445917274154) (lf 3342691)) (node (lf 1417387) (lf 8855446076609906966728) (lf 66528306159701) (lf 1277980))) (node (node (node (lf 5301723143) (lf 128658296356966) (lf 5301723143) (lf 5301723143)) (lf 1499191) (lf 12765570287955624935450) (lf 3211535)) (node (lf 50031738707979) (lf 118211393167559) (lf 1013430876934635680) (lf 3342661)) (node (lf 127005338427527) (lf 44535523106831) (lf 13429788191944845393964) (lf 3244397)) (node (lf 1360112928808026126) (lf 133605361361107) (lf 1135043461982617780) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 128655075131446) (lf 2617368583) (lf 2617368583)) (lf 3288670225) (lf 16443416787) (lf 13872528070709319761976)) (node (lf 7674638256168252850312) (lf 136351858458792) (lf 53332555767837) (lf 3162407)) (node (lf 14832345229) (lf 15638077641) (lf 15638257831) (lf 3342675)) (node (lf 58827026571307) (lf 62127843434569) (lf 13577380161132188794928) (lf 3187075))) (node (node (node (lf 109962438189190) (lf 123159127523406) (lf 109962438189190) (lf 109962438189190)) (lf 32439284441139) (lf 14564384967) (lf 139104597410012)) (node (lf 7748434236364146507923) (lf 16980025501) (lf 123709890928797) (lf 3326259)) (node (lf 794657) (lf 129206509478091) (lf 132506789404841) (lf 3342685)) (node (lf 837765199746654346) (lf 132505178595529) (lf 1666395641519816754) (lf 100065222246416))) (node (node (node (lf 918828891648401546) (lf 126458467762266) (lf 918828891648401546) (lf 918828891648401546)) (lf 1089971177462849682) (lf 136904298930391) (lf 3227907)) (node (lf 1269787) (lf 14228750536) (lf 778319) (lf 3375425)) (node (lf 56628540203047) (lf 7315628109) (lf 129758144315562) (lf 3506535)) (node (lf 15906250925) (lf 50033618231379) (lf 68727597867093) (lf 1687630))) (node (node (node (lf 96216999387275) (lf 138553901154406) (lf 96216999387275) (lf 96216999387275)) (lf 30239992635415) (lf 121510733373595) (lf 3277079)) (node (lf 102814874558603) (lf 118211393151111) (lf 1013430876934635680) (lf 3162443)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 132507057873069) (lf 3375473)) (node (lf 792729753094504590) (lf 133605361344659) (lf 2039991) (lf 126454307012636)))) (node (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (lf 97318524526737) (lf 16443482325) (lf 136905641238745)) (node (lf 3422740499) (lf 172627285393434) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 1812127759) (lf 1663051) (lf 15503777959) (lf 3473751)) (node (lf 58827026554891) (lf 62127843434513) (lf 132507057660081) (lf 3416479))) (node (node (node (lf 5033287691) (lf 133054732320846) (lf 5033287691) (lf 5033287691)) (lf 63225475784723) (lf 1777753) (lf 8658067569)) (node (lf 3691175955) (lf 3825606689) (lf 139103053717661) (lf 3424567)) (node (lf 10805805200) (lf 129206509461643) (lf 1117024664621465800) (lf 3440993)) (node (lf 1417261) (lf 132505178595473) (lf 16443662547) (lf 119856431841296))) (node (node (node (lf 1140973575) (lf 136354072559706) (lf 1140973575) (lf 1140973575)) (lf 7852171315) (lf 9150593986187843240136) (lf 3326211)) (node (lf 6107144219) (lf 43435608825863) (lf 106390194929471084095537184) (lf 3506497)) (node (lf 10847144907794660253702) (lf 15906480331) (lf 62129722712141) (lf 3342697)) (node (lf 1433647) (lf 63228026216531) (lf 13724936101522781667380) (lf 1884262))) (node (node (node (lf 113811198713999) (lf 138554169589866) (lf 113811198713999) (lf 113811198713999)) (lf 1396146124410372118) (lf 120960977551514) (lf 3359007)) (node (lf 120409073868939) (lf 1646665) (lf 15705358563) (lf 3342667)) (node (lf 7046897705) (lf 114912858300559) (lf 139104396091565) (lf 3391859)) (node (lf 96768768655502) (lf 1089990970954113170) (lf 1892567) (lf 136349911810076))))) (node (node (node (node (node (lf 141838208024582) (lf 136351119769646) (lf 141838208024582) (lf 141838208024582)) (lf 3288719401) (lf 6241853525) (lf 66528306077785)) (node (node (lf 1187857) (lf 138554706460786) (lf 1187857) (lf 1187857)) (lf 3825655861) (lf 53332555817037) (lf 3522847)) (node (lf 981886983751221386) (lf 7047094345) (lf 56631493189671) (lf 3490127)) (node (lf 12416589993) (lf 114363102478478) (lf 1135039063399170220) (lf 3277173))) (node (node (node (lf 11208351879) (lf 128655343566906) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 48934106488855) (lf 1711438235534524524)) (node (lf 14161191059) (lf 102816351084699) (lf 123709890977949) (lf 3457327)) (node (lf 1288081172219478030) (lf 50033081278475) (lf 62129454243881) (lf 3391835)) (node (lf 102816082665643) (lf 62128917192721) (lf 132506722107568) (lf 3441023))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 11289668611578937106450) (lf 66526426882121) (lf 1056889)) (node (lf 5838921751) (lf 630857) (lf 6510338127) (lf 3359035)) (node (lf 1482925) (lf 1679437) (lf 58830516477995) (lf 3228003)) (node (lf 7315267629) (lf 123709085524113) (lf 1099011914909499570) (lf 133050571571216))) (node (node (node (lf 5301723147) (lf 133055940280416) (lf 5301723147) (lf 5301723147)) (lf 1515701) (lf 51133398212635) (lf 3547567)) (node (lf 6107127819) (lf 56630687883271) (lf 123709890896033) (lf 3227973)) (node (lf 100616656707719) (lf 15906480269) (lf 68727060930605) (lf 3506539)) (node (lf 1360113478899417126) (lf 12470512451469814947858) (lf 139104933028021) (lf 2064508)))) (node (node (node (node (lf 9799024774) (lf 119858981978166) (lf 9799024774) (lf 9799024774)) (lf 62125695688721) (lf 7852433429) (lf 13872528070710125199448)) (node (lf 6493974569610265067656) (lf 8120639541) (lf 68725718605901) (lf 3260709)) (node (lf 10805813403) (lf 15638012103) (lf 1612345298024710182) (lf 3342673)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 62129454063665) (lf 3375481))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (lf 1080961229026295952) (lf 12617996333166656798742) (lf 16980549869)) (node (lf 12013756563) (lf 12550774941) (lf 121510733389981) (lf 3162419)) (node (lf 6509830173) (lf 12175328513094859710474) (lf 13282196226605859799080) (lf 3539291)) (node (lf 129205167055019) (lf 132505178595533) (lf 64329148424243) (lf 1179664))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 102816619585683) (lf 123709622509781) (lf 3162371)) (node (lf 117657878806662) (lf 1679561) (lf 778331) (lf 3506491)) (node (lf 56628003282983) (lf 6241787981) (lf 1630361895557480490) (lf 3408231)) (node (lf 15906218155) (lf 8265082710607389065360) (lf 66528306159669) (lf 1425454))) (node (node (node (lf 43433863536647) (lf 131956831289446) (lf 43433863536647) (lf 43433863536647)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3244303)) (node (lf 85232590957988797898440714) (lf 127007486189767) (lf 123709823844512) (lf 3162439)) (node (lf 1035923583082487942) (lf 43435743043599) (lf 13429788193594314162220) (lf 3309933)) (node (lf 97318524510375) (lf 120410819158163) (lf 2040051) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 131953610063926) (lf 4764852231) (lf 4764852231)) (lf 7583703081) (lf 14295916693) (lf 16712114409)) (node (lf 7674638256168252833928) (lf 1531963) (lf 68725987057741) (lf 3211559)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 128108608413863) (lf 3359063)) (node (lf 58827831877675) (lf 44535523123217) (lf 13577380161131920359472) (lf 3219847))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 63225610018867) (lf 118211661586583) (lf 1056863)) (node (lf 46732801122323) (lf 16979959965) (lf 139103322218701) (lf 3391797)) (node (lf 2214830097) (lf 129207314784459) (lf 136905372803273) (lf 3318163)) (node (lf 1053944579064430763) (lf 114912858284177) (lf 1666395641519685682) (lf 102264245534736))) (node (node (node (lf 918828892453707914) (lf 128657491050586) (lf 918828892453707914) (lf 918828892453707914)) (lf 1089973376486105234) (lf 136903762043081) (lf 3260675)) (node (lf 1946378259) (lf 1630279) (lf 1843297) (lf 3408193)) (node (lf 56628003266567) (lf 7315496973) (lf 129207784521898) (lf 3178857)) (node (lf 1417357) (lf 63227757764691) (lf 68727597867061) (lf 1753174))) (node (node (node (lf 113809185431691) (lf 131957099724906) (lf 113809185431691) (lf 113809185431691)) (lf 1396146674501828646) (lf 120410684874907) (lf 3244315)) (node (lf 120407060603019) (lf 127007486173319) (lf 63229100089443) (lf 3195211)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 139104127639757) (lf 3457393)) (node (lf 96768768688294) (lf 981902380739747986) (lf 1990887) (lf 128653330300956)))) (node (node (node (node (lf 9597689991) (lf 117660227125306) (lf 9597689991) (lf 9597689991)) (lf 132503030849709) (lf 9003002018649834406036) (lf 1121530463204868280)) (node (lf 5570224147) (lf 172627285327898) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 1288047087359016974) (lf 50033081294923) (lf 1044962122311188646) (lf 3490135)) (node (lf 58827831861259) (lf 62128917192781) (lf 132506789224625) (lf 3539325))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 32439284424723) (lf 53332287348821) (lf 8658067553)) (node (lf 5838659603) (lf 175930450837552) (lf 139103053652125) (lf 3473719)) (node (lf 15033704604) (lf 129207314768011) (lf 1117024664621465768) (lf 3490145)) (node (lf 3288703019) (lf 132506252353741) (lf 16309313747) (lf 123154966773776))) (node (node (node (lf 3154255887) (lf 138553095848026) (lf 3154255887) (lf 3154255887)) (lf 3825639445) (lf 1117012018962530504) (lf 3350935)) (node (lf 50031738724379) (lf 56630687899719) (lf 106390194929471084095471648) (lf 3522881)) (node (lf 10847144912192706764806) (lf 13758980237) (lf 62129722712109) (lf 3359083)) (node (lf 26941189349415) (lf 50033618214931) (lf 13724936103172250435636) (lf 1917034))) (node (node (node (lf 113811198697611) (lf 133057014022256) (lf 113811198697611) (lf 113811198697611)) (lf 12282388647) (lf 990912328639266970) (lf 3408159)) (node (lf 837755303000948874) (lf 5436416071) (lf 16242229475) (lf 3359055)) (node (lf 11879653543) (lf 114912858267791) (lf 132507057627309) (lf 3424627)) (node (lf 96218677297294) (lf 1744981) (lf 1892535) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 62125695688745) (lf 7852466261) (lf 66528306077753)) (node (node (lf 44533509398543) (lf 138555109113976) (lf 44533509398543) (lf 44533509398543)) (lf 66524279136309) (lf 68725987057755) (lf 3178789)) (node (lf 1286173) (lf 7047159881) (lf 1612345848116297798) (lf 3539279)) (node (lf 11879653513) (lf 114363102445710) (lf 1974385) (lf 3309941))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 47834326425623) (lf 1711438235534524508)) (node (lf 10403111059) (lf 102816283967642) (lf 139103053766869) (lf 3506479)) (node (lf 1318945) (lf 58829174300683) (lf 66527500755017) (lf 3440987)) (node (lf 129204361732267) (lf 101553310987325458780586000) (lf 1085497268139327664) (lf 3473791))) (node (node (node (lf 11476787339) (lf 128657222615126) (lf 11476787339) (lf 11476787339)) (lf 11289920813158069854226) (lf 66526963769429) (lf 8657969249)) (node (lf 47832446984199) (lf 696393) (lf 794719) (lf 3391803)) (node (lf 12081004712) (lf 5436448843) (lf 1630362445917470794) (lf 3260771)) (node (lf 7315234829) (lf 132505178546321) (lf 2007157) (lf 136349106503696))) (node (node (node (lf 43433863536651) (lf 136354475212896) (lf 43433863536651) (lf 43433863536651)) (lf 1482901) (lf 12765570287955625001034) (lf 3383707)) (node (lf 6107389979) (lf 12027664488512367419398) (lf 123709622460577) (lf 3260741)) (node (lf 100617059360903) (lf 1695823) (lf 62129722466349) (lf 3539307)) (node (lf 1360113478899417102) (lf 12470512453668838203410) (lf 1117027414004367540) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 14564368595) (lf 13872528070710125199416)) (node (lf 7674566190327676371080) (lf 8120639529) (lf 68725718605853) (lf 3309861)) (node (lf 121506840682651) (lf 13490512009) (lf 15638257891) (lf 3162451)) (node (lf 1400875) (lf 62127843434573) (lf 13577380161132188991568) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 117661569302606) (lf 92918464454791) (lf 92918464454791)) (lf 1080961228892078224) (lf 12617996332616565440534) (lf 16980549853)) (node (lf 14161240211) (lf 16980074669) (lf 139103053766813) (lf 3277107)) (node (lf 270353) (lf 12175328519691929477130) (lf 136905372803303) (lf 3178845)) (node (lf 129204361715851) (lf 114912858316945) (lf 63228563054643) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 138552827412566) (lf 13624500363) (lf 13624500363)) (lf 133603213631667) (lf 136903762043093) (lf 3187075)) (node (lf 117659959222418) (lf 1745097) (lf 6376054863) (lf 3522875)) (node (lf 56628540153895) (lf 7315529805) (lf 129758144512202) (lf 3424615)) (node (lf 1450157) (lf 8855378520966094717072) (lf 68727329415253) (lf 1490998))) (node (node (node (lf 5301985295) (lf 133056342933606) (lf 5301985295) (lf 5301985295)) (lf 31339772796951) (lf 121510733439179) (lf 3457297)) (node (lf 102814874558611) (lf 113812943986823) (lf 123709823778976) (lf 3211591)) (node (lf 1035927981128999046) (lf 12322848423588720623686) (lf 139104396091627) (lf 3342701)) (node (lf 97318524510351) (lf 133605361377491) (lf 2040039) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 7583703057) (lf 14832836821) (lf 16712114393)) (node (lf 1204243) (lf 32439015923739) (lf 53332555702301) (lf 3309863)) (node (lf 2214813719) (lf 14564270217) (lf 15504007367) (lf 3408215)) (node (lf 32438747488267) (lf 62128917192783) (lf 132507057856721) (lf 3375485))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 32439150206995) (lf 14430134423) (lf 25636634718)) (node (lf 98966516703378) (lf 102266662387868) (lf 123709890863261) (lf 3359031)) (node (lf 6509830173) (lf 129207314800843) (lf 136905372803241) (lf 3375457)) (node (lf 1053937981860438154) (lf 132506252353743) (lf 1666395090623021106) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 131956025983066) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 136904298930389) (lf 3285391)) (node (lf 1946378251) (lf 47834058006599) (lf 53332555800657) (lf 3440961)) (node (lf 56628540137479) (lf 14027432139) (lf 1941613) (lf 3211625)) (node (lf 1941677) (lf 63228026200147) (lf 66528305913909) (lf 1785946))) (node (node (node (lf 96216999387271) (lf 133056611369066) (lf 96216999387271) (lf 96216999387271)) (lf 1396146674501828630) (lf 120960977617098) (lf 3375389)) (node (lf 120409073885339) (lf 963883583378350214) (lf 194620672491619) (lf 3244363)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 139104127639725) (lf 3482023)) (node (lf 792729753094504590) (lf 1089988771796639890) (lf 1990871) (lf 131951865233436)))) (node (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 1761367) (lf 2072701)) (node (lf 3422773267) (lf 1414162721943142426) (lf 123709890978005) (lf 3309867)) (node (lf 1288081172622163990) (lf 58829174317131) (lf 1908841) (lf 3539287)) (node (lf 10994520702001000833034) (lf 53331750395921) (lf 132506990739664) (lf 3359103))) (node (node (node (lf 5033385995) (lf 138552290541646) (lf 5033385995) (lf 5033385995)) (lf 63225878470707) (lf 66526426882133) (lf 1056893)) (node (lf 47832446984211) (lf 175930450837536) (lf 9298154428528259072156) (lf 3506487)) (node (lf 160532187676712) (lf 981897982156300426) (lf 1117020816129196200) (lf 3514795)) (node (lf 3020251149) (lf 123709085556881) (lf 16309313715) (lf 126453501706256))) (node (node (node (lf 5301739535) (lf 126458870415456) (lf 5301739535) (lf 5301739535)) (lf 7852204085) (lf 1794139) (lf 3449251)) (node (lf 3959644179) (lf 56630687948871) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 100617059377319) (lf 14832771277) (lf 68726792478797) (lf 3391851)) (node (lf 26941189349391) (lf 63227757748243) (lf 139104933028083) (lf 1966192))) (node (node (node (lf 113811198697607) (lf 136355548954736) (lf 113811198697607) (lf 113811198697607)) (lf 12282290327) (lf 120410617757850) (lf 3440927)) (node (lf 981870491076804746) (lf 5973286983) (lf 16242262243) (lf 3408207)) (node (lf 12416524455) (lf 113813078204559) (lf 1135039063399416012) (lf 3539315)) (node (lf 1450033) (lf 5973385299) (lf 1761463) (lf 119858445107246))))) (node (node (node (node (node (lf 1204359) (lf 113261912113206) (lf 1204359) (lf 1204359)) (lf 3288719377) (lf 5973385237) (lf 66528305946681)) (node (lf 82209907429036952849072140) (lf 3825655849) (lf 53332555816989) (lf 3195173)) (node (lf 10478164982626875818004) (lf 14027399367) (lf 1612345848116297766) (lf 3244369)) (node (lf 15637815465) (lf 113813011087502) (lf 62129722695729) (lf 3342709))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 797232803100295312) (lf 12617996333166656897094) (lf 1711438235534458972)) (node (lf 12013723795) (lf 12550840477) (lf 121510733455517) (lf 3522863)) (node (lf 2214830097) (lf 58829979607051) (lf 66527500754985) (lf 3473755)) (node (lf 129205167038635) (lf 101553901283135817486237712) (lf 1990771) (lf 3506559))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 11289920815357093109778) (lf 66526963769417) (lf 1056881)) (node (lf 10256777044238822162438) (lf 696397) (lf 6376087639) (lf 3440955)) (node (lf 1368103) (lf 6241755211) (lf 1630362445917470762) (lf 3309923)) (node (lf 11879686315) (lf 132506252353681) (lf 68727597867123) (lf 138548129792016))) (node (node (node (lf 3154239495) (lf 138553498501216) (lf 3154239495) (lf 3154239495)) (lf 2007221) (lf 12765570287955625000986) (lf 3178765)) (node (lf 50031738707987) (lf 12027736546106405347334) (lf 123709823844560) (lf 3293509)) (node (lf 127005875364007) (lf 44535523139599) (lf 13429734148749316948012) (lf 3178861)) (node (lf 1360113478899384334) (lf 120410953392339) (lf 1135041812513849524) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 7583703085) (lf 14832804051) (lf 13872528070710125068344)) (node (lf 7674638247921714299016) (lf 11511308765289750364200) (lf 68725987057749) (lf 3326245)) (node (lf 14832378013) (lf 14564335817) (lf 15638257863) (lf 3293523)) (node (lf 32438747504683) (lf 53331750412361) (lf 13577380161132188991536) (lf 3449251))) (node (node (node (lf 92368641532038) (lf 119860592590926) (lf 92368641532038) (lf 92368641532038)) (lf 1466419) (lf 119311441748167) (lf 16980484317)) (node (lf 14161436819) (lf 16980074653) (lf 139103322218709) (lf 3309875)) (node (lf 6509830161) (lf 120410416455883) (lf 132506789404873) (lf 3244381)) (node (lf 129205167022219) (lf 123709085573321) (lf 1666395641519816786) (lf 95667175669776))) (node (node (node (lf 9887797121271134789642) (lf 123159932829786) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 133603213598867) (lf 123709622509769) (lf 3195139)) (node (lf 117659959222406) (lf 1745101) (lf 778327) (lf 3350935)) (node (lf 30239724199943) (lf 5436448781) (lf 129758144512170) (lf 3457383)) (node (lf 11879686285) (lf 1728595) (lf 68727329415221) (lf 1523770))) (node (node (node (lf 81605370723237347941498886) (lf 136354877866086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 31339772698647) (lf 121510733439131) (lf 3162391)) (node (lf 120407060603027) (lf 127008023109831) (lf 123709555343520) (lf 3342663)) (node (lf 1384489) (lf 100948774286038799349235726) (lf 132507057873101) (lf 3285391)) (node (lf 96218744414351) (lf 120410953375891) (lf 2040023) (lf 123155772080156)))) (node (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 91882494582086001678942224) (lf 16443449557) (lf 16712016089)) (node (lf 1812127763) (lf 172627285393450) (lf 68725987057693) (lf 3326247)) (node (lf 2214780943) (lf 8560262142083443769480) (lf 15504007335) (lf 3424599)) (node (lf 58827831894059) (lf 53331750412305) (lf 132507057856689) (lf 3391869))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 63225878454323) (lf 972895731106496662) (lf 8658067577)) (node (lf 1237015) (lf 138550546104476) (lf 139103322218653) (lf 3408183)) (node (lf 123705863938193) (lf 120410416439435) (lf 132506789159081) (lf 3408225)) (node (lf 1053944578930204810) (lf 123709085573265) (lf 16443662563) (lf 117657408552976))) (node (node (node (lf 1140973579) (lf 133055537627226) (lf 1140973579) (lf 1140973579)) (lf 3825639475) (lf 136904298930377) (lf 3293443)) (node (lf 3959660571) (lf 56630151028807) (lf 70925010313297) (lf 3473729)) (node (lf 10846928735012546469894) (lf 14832738507) (lf 68727060930667) (lf 3309929)) (node (lf 15906218125) (lf 63227623530515) (lf 13724918087124272185396) (lf 1835104))) (node (node (node (lf 113809185431687) (lf 136355146301546) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501730326) (lf 120960977617050) (lf 3490077)) (node (lf 120409073868947) (lf 1035945575462789254) (lf 194621209395299) (lf 3293515)) (node (lf 7046832169) (lf 114912858300615) (lf 139104396091597) (lf 3359091)) (node (lf 96768768688270) (lf 1089990970819895442) (lf 1990839) (lf 133051376877596)))) (node (node (node (node (lf 13355786375) (lf 123157785346106) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 48934106587207) (lf 68727329366109)) (node (lf 5570256915) (lf 12550824107) (lf 123709890977997) (lf 3359023)) (node (lf 1288081172622163982) (lf 58829979623499) (lf 66528037642343) (lf 3211609)) (node (lf 10994736874783114616842) (lf 62128917192777) (lf 132506990739632) (lf 3383707))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 63225610002451) (lf 53332287348809) (lf 8658034801)) (node (lf 3691175943) (lf 175930450772000) (lf 6510338139) (lf 3522871)) (node (lf 1417385) (lf 1053955576194228362) (lf 1117024664621220008) (lf 3539297)) (node (lf 7315234859) (lf 132505178579089) (lf 16309182643) (lf 128652524994576))) (node (node (node (lf 43433863553039) (lf 128657893703776) (lf 43433863553039) (lf 43433863553039)) (lf 11363716797751741530132) (lf 51133398278219) (lf 3482023)) (node (lf 6107127827) (lf 47834057990151) (lf 123709890961617) (lf 3178821)) (node (lf 96218610196615) (lf 15906513101) (lf 68726792478765) (lf 3441003)) (node (lf 26941189316623) (lf 63228026183699) (lf 139104664576213) (lf 1982578))) (node (node (node (lf 783705509597364358) (lf 138554572243056) (lf 783705509597364358) (lf 783705509597364358)) (lf 828762948696850582) (lf 1810525) (lf 3473695)) (node (lf 981886983818403986) (lf 7047028807) (lf 1892455) (lf 3440975)) (node (lf 11342766217) (lf 114363102478534) (lf 1080994218401956012) (lf 3178869)) (node (lf 3288719405) (lf 6241820755) (lf 1117025763931635894) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ebe10a82090f5d 0x221e1ca84c306d9 0xe0a444c30f05a1 0x1412445c387060e) (w 0x16c0f2488d85a6 0x22463cf8678911f 0x147c43248938da2 0x1e7c368489590ba)) (q (w 0x2266072811c912f 0x216441484bf0262 0x1b6e33186da9137 0x1b5444ec78f0f19) (w 0x227e072881e8dab 0x1ce63c6878f0e71 0x4c43c6c4c509b9 0x228e28f860a9143))) (q (q (w 0x229642880e51041 0x18d2453c8910e69 0x1e72454c6650f3a 0x18d439a88ab8f3e) (w 0x1b0a457c4dd115b 0xe8c3de46c38f3e 0x197c3a748b190d6 0x1e2a459c50b0e9f)) (q (w 0x228c31a88ab9156 0x1a7e44b869e916b 0x222245bc33508e9 0x22ee1c288b986aa) (w 0x1e7445ec79f0ee1 0xeb41d982d0917f 0x230e33186829183 0x15a437187890ed1)))) (q (q (q (w 0x6ac0fd45698592 0x231e0a881e2918b 0x1ea2464c7a70c69 0x1a0e34186350cc6) (w 0x232e35187750cfd 0x5b2466c2d30709 0x233e0fb81fb02f6 0xe1a468c0e5023d)) (q (w 0x65c0f248bb9176 0x4c409687ba91a7 0x235e22087d291ab 0x137446cc6090b25) (w 0x1b4439a87710582 0x2376127800a91b7 0x1aaa46fc3b70709 0x91434286ab8f22))) (q (q (w 0xa241394245827a 0x238e465811e91c3 0xa5c472c6c30da1 0x18ec09882bd11cf) (w 0x1954345813c91d3 0x23ae2b6859c8d17 0x13ac276840d1171 0x1b8a45cc47908ee)) (q (w 0xb2439788ed8f12 0x15b42a644998932 0x195437282c891df 0x1b960d4800a8cab) (w 0x1cde3cb87990e6d 0x1e52478c3b509dd 0x1cf439d48f38cca 0x1c0247bc6d911eb))))) (q (q (q (q (w 0xf0427747018eea 0x23ee32487d691f3 0x1ae2381c73d0e05 0x229c26d465d8cba) (w 0x1e5c3cc86d28d73 0x2a47fc2bf11fb 0x2a480c0ef01e6 0x1c82481c0ed01e2)) (q (w 0x198436549058f3e 0x1b163cc86c4920f 0x241c39449098cf6 0x242e324881e920f) (w 0x213a486c63d10cd 0x240440e490f8c92 0x12b443349119206 0x245632d86e89227))) (q (q (w 0xb4248bc68f0592 0x12cc2578919875e 0xdfa48dc4eb09de 0x127c48c491d85de) (w 0x1e8e3d18634923f 0x248625984af05a1 0x248e254832f08f1 0x3fa492c65f0d45)) (q (w 0xb4207fc1010012 0x1e7c35a41018752 0x24a636a860e924f 0x9dc493c9270da1) (w 0x1c5e3c787169257 0x24be215892d8cfa 0x19e2389c79f0e25 0x197433e4679917a)))) (q (q (q (w 0x1a8c3ba87a49263 0x24ce0f386a38c6a 0x1bfa353c6630d4d 0x12a416849358e2e) (w 0x20242208814926f 0x1c4c39a4809901a 0x24e63cc87968e27 0x219249dc6610d01)) (q (w 0x1a1a49ec80d0512 0x1b0609e86c10f26 0x1cee330873b09b5 0x1a040f386610d49) (w 0x1a0636f82c88cc3 0x196e09e865b0d1d 0x96e164825b0dd2 0x4f2347c33708f1))) (q (q (w 0x23dc15f46878d0e 0x24fe0d585508d4b 0x1bea4a0c24b0015 0xf0449046fb8f3e) (w 0x25163cc87229287 0x191443247158e2a 0x190c43249478c7e 0x198408d49498c92)) (q (w 0xdfc1ab82d08cc3 0x11d24a5c3a909da 0x59c0fd494d866e 0x21b41ec8850929f) (w 0xafc44b879c92a3 0x147c284479d8c6a 0xa3e360828e912f 0x213a360c4f310bd)))))) (q (q (q (q (q (w 0x7da4a9c7ef01b2 0x255e03d89558352 0x16842cf83110a79 0x208406b87f092b3) (w 0x1e9e39e87a692b7 0x21f2341c6830241 0x251e4a388610c82 0x257618783130b45)) (q (w 0x213a32fc65f0ee5 0x1dce3f78867091a 0xe124afc79f0eb5 0x65c14d496185e6) (w 0x25961bb859c92c7 0x1b1c4b3c78f0ef5 0xe1c1aa83408d8f 0x22f43ad4969870a))) (q (q (w 0x1e7e3cf87768eb7 0x168c2cf835f0b01 0x168a4b5c189117b 0xb2c1af896d8a7a) (w 0x25ac4b7c9590b02 0x11f41ab833e92d7 0x23f415e497188ee 0x54442849738c4a)) (q (w 0x257c3ca49759016 0x1de43cc86b692ef 0x1894479877692f3 0x1dde319823d0b62) (w 0x1842479c4c50fad 0x1d6c2a4497b8f16 0x25fe0e3814492fb 0x7ec0d181830289)))) (q (q (q (w 0x7240da498183f2 0x1e443254983854a 0x4f40018685130b 0x26260c88199130f) (w 0x7a23bcc7990ef1 0x17e4425498b832e 0x17bc421498d90de 0x1f4a4c6c98d0bda)) (q (w 0xa2443b498f8bde 0x17ac2f788489323 0x22042fa884a9327 0x17f43e649939326) (w 0x79434f82be932b 0x265e117827e8d3f 0x192e326864b0005 0xe12326c30705ed))) (q (q (w 0x171c2d949998052 0xe1c32683829337 0x26760e381b68c9b 0x7e2350c7990d41) (w 0x1f824cec1fb133a 0x65c401499f8512 0x98412848039052 0x25de4bb854a9343)) (q (w 0x1b324d1c3b105a1 0x171c31246638cc6 0x20b42f7883a8d9b 0x269e0a8850a934b) (w 0x154a4d4c6c30f29 0xe1a4d5c0490096 0xc441e549ad866a 0x154a4d7c59f0b42))))) (q (q (q (q (w 0xb024d8c045008e 0x15b42a749b38512 0x26de2e28630936b 0x7da4dcc02b03f1) (w 0x15b431849bb8356 0x20342f88864937b 0x27062fe87d2937f 0x13ea4e1c17b02d5)) (q (w 0x13ea4e2c5ed0bd6 0x16ba4e3c5f70bf6 0x129449b46038c06 0x17924e4c475126f) (w 0xab40a249cb882e 0x15544db49cd8552 0x2d420d49b78b5e 0x273e07b8476816b))) (q (q (w 0x1b244e8c7750ec1 0x274e13386308d93 0x27560e481cd03ed 0x7ea4ebc17b03ed) (w 0x99c2f249d98092 0x8f414c45e58c62 0x1b26364829a93b7 0x1d724eec1970a92)) (q (w 0x278635b89df8f32 0xe124f1c41107e9 0x13cc4c949e58762 0x1e3c3af498d931a) (w 0x1dee2d785450ef6 0x16724c9c663052d 0x1a843ae49e78a5e 0x1d762aa85448d43)))) (q (q (q (w 0x1b7c386c7910e19 0x1bc63c886f093d3 0x247a4f5c5c71079 0xed4273491f893a) (w 0xc34185818a93db 0x1ffc10387c08317 0x27be0ec82090fff 0x189a3d7c7af0ffd)) (q (w 0x63415247ff8aae 0x27ce1f6847c93e3 0x1d324fac5570b21 0xbbc1c3474d8f1e) (w 0x1e3e24f82d085df 0xdfa4fbc41505a1 0x61c29e49f985d2 0xb424fdc59d0b42))) (q (q (w 0xb424fec44b089e 0xc2416849ff88ae 0x11b44fe84369403 0xb8c4c44a0386ae) (w 0x1e3e24e878e940b 0x8a6115813f0451 0x1522115c9b70a89 0x7542bf4a0793a2)) (q (w 0x402505c6311413 0xed41bf4101875e 0x19943ca8626941b 0xc4c286de941f) (w 0x8ec4c346df8592 0x99c2f442318462 0xf0416845e98c5a 0x13bc1ae84ea930b))))))) (q (q (q (q (q (q (w 0x284616582cf08b6 0xa921e1c3c305a1 0x245c09e424d849a 0x13b418784ea922f) (w 0x105e20b86309427 0x8f443681511001 0x199435a827504ee 0x199631982c10da2)) (q (w 0x1f620c5c18b05ed 0x1a9426c46b582a2 0x20061d184dc8d4b 0x285602180230015) (w 0x1ec250bc33506fd 0x71448b4a1980b6 0xa2c146840b06a6 0x41c08486250c4e))) (q (q (w 0x1b4433a8795057a 0xd4e3cc867a838b 0x4b414c8909023d 0x18d4455860e8817) (w 0x1362455c5c70ceb 0x25143d048ad915a 0x287631a84651437 0x287e25f863b090a)) (q (w 0x28862fa85f909f5 0x288e18d83230dbd 0x190c09480d90389 0x28960ea8630838b) (w 0x11dc23a804b067d 0x9d44988120944f 0x28ae31e82bc9453 0x24a632189290579)))) (q (q (q (w 0x139c27581370799 0x16021e6c2cf059a 0xa542da4a2d86c2 0x283c3904a2f8a96) (w 0x1714305472188ca 0x155c2a24a0f8a3a 0x28ce29685a29463 0x1c4e215871309b9)) (q (w 0x22641a9c3530e45 0x1c1a391c0e508d2 0xe961d282c911da 0x23b61ed83d10dbd) (w 0x26124ffc45513fd 0x36423449858776 0x7445164a358642 0x1c9a51bc5a30b3a))) (q (q (w 0x152c23287610eea 0x229c26e47278642 0x229e06b811c8ec3 0x28e63d581270f91) (w 0x7ea51dc48508d1 0x10c1c149d793ae 0x1b3c37c4a3d8096 0x28fe001832b0cb2)) (q (w 0xcc4520c5730a99 0x1e4c38f84489487 0x1632224c2c90dc2 0x9d238fc521073e) (w 0x1d8408e49319262 0x29161ca858c8ec3 0x24be061892f0239 0x1c6a523c38f09b9))))) (q (q (q (q (w 0x10ac3d3c6350f4e 0x292e3d086349493 0x22b2526c1cb0361 0x12144564a4f892e) (w 0x1e5c3cc87a094a3 0x18843d0c6350f2f 0x1ba637482c894a7 0x189a52ac7950c45)) (q (w 0x72c2a94a5791fa 0x1cf438d4a598b06 0x29260618a488e37 0xa7452dc6630f51) (w 0x1b7435f4a5d8c6a 0x18d413a87a90d7f 0xe0c012837e8dbb 0x18d43cb862294bf))) (q (q (w 0x29861da8a5e8f2f 0xbda531c6bf04f1 0x139a532c37f14be 0x9742ec4a6788b6) (w 0x29ae061811c94d3 0x1e1245fc8bf0c69 0xb242ec86e70e66 0x29b628f85048bb3)) (q (w 0xe12371c6e30591 0x17743184a6f8046 0x29c6072829c8bbb 0x404539c33114c9) (w 0x127c23a4a7585a2 0x3942344a778666 0x29ee01c832c94f3 0x1a5a373c6e70591)))) (q (q (q (w 0x1a5e0ab82c9122a 0x182a48ac1c30ad1 0x1e142eb47398e72 0x142c0b9852a8baf) (w 0xf445114a7d8a0a 0x27a41644a7f87b6 0x1ca639e872893d3 0x18d2540c0f908f9)) (q (w 0x30c13a4a5b94b6 0x1534026833c9507 0x296c14c4a858a9e 0x177c257863094b7) (w 0x89411181448bbf 0x18d450d8466950f 0x13b420a84ee9437 0x2a2e24e88b69513))) (q (q (w 0xdb2546c51d0b3d 0xb744434a8f85ba 0xa7c0e481b0910f 0x29e053800a9523) (w 0x16724d4c9a90c49 0x17408f4a938a5a 0x17a620c85e8952b 0x2282451c63f1145)) (q (w 0x132c44c48a18c92 0x28ee25f8a3a9133 0xf32400c6451001 0x130438943cd8962) (w 0x1a9632486a48983 0x1d82389c4bf14a1 0xb2c4a54761898a 0x294631e879c9297)))))) (q (q (q (q (q (w 0xa46dc64311b5 0x196400146578cae 0x193e32780028cb3 0xa328c6510005) (w 0x1a1409e40038ca6 0x1a16344813c8ca7 0x97a09ec68d0279 0x1b84164425f8d66)) (q (w 0x1a263d486348593 0x97a31ac7a50c69 0x1dd4336425f8f32 0x19de39e86768cdb) (w 0x1baa346c7910e81 0x1e4433746b38f22 0x1a463c886908cdf 0x1bca34cc7910d31))) (q (q (w 0x1e4c32746e18f26 0x1a1e3c986868c9f 0x1d0a164c7930591 0x1e243c046eb8f12) (w 0x19463c486508de7 0x1b8a342c7890d09 0x1dbc3a246e38f12 0x1c263b787088e7b)) (q (w 0x1bda001c76f0005 0x1ccc38746f78e66 0x195e39986568e1f 0x1ac2373c7330dcd) (w 0x1b3c32c46b18d9e 0x1b3e31e82ba8cb3 0x1c8a399c4cf14d5 0x18ec38947238996)))) (q (q (q (w 0x1d062678a488e27 0x1d0e221843d0dcd 0xdd23a2c2d306fd 0x1c04235842d0232) (w 0x1e8c31a89450e2e 0xc84547476f9496 0x1e064a286fc8eeb 0x16040e8813f12d9)) (q (w 0x16823c8c9fb0f13 0x149c48b479386c2 0x2b44c147998a4a 0x22a436847a58012) (w 0x25b645f85908f53 0x2992524c6570d5d 0x3643994a6b865e 0x2a5e2bb89fa951f))) (q (q (w 0xe141bf80470681 0x168c0e885809533 0x2ec32c41d18b3a 0x48454ec0c11537) (w 0xb7c16a86de953f 0x2a8e4a28a4a9543 0xef4552c13709d9 0x1140da4aa7896a)) (q (w 0x2aae3d482c09553 0x25b2388c6590e21 0xf3c23b496d8aae 0x24ec08e4aad81a2) (w 0x259c37f4aaf9192 0xf7c5114ab18b5e 0x2ad63ca86249567 0x119455bc7290ea1))))) (q (q (q (q (w 0x2ae619082dd0a0a 0xe123d4c7a90579 0x2aee023800505ee 0x2afe5328abd8682) (w 0x1892560c5ab0c49 0x23fe2e3848d11fe 0x1532561c1cb0b05 0xb545114a5994b2)) (q (w 0x1d5a563c2df158b 0x15b45424ac98dce 0x159c373876a9597 0x15144e887188ed7) (w 0xc8416e84f3084e 0x1544664acd87b2 0x297c0054acf8856 0x2b4e2398a3d15a3))) (q (q (w 0x245a56ac10b0271 0x5122b1c5630ac2 0x1bbc1734ad784c6 0x17845054ad98cb2) (w 0x2b762f0863095b7 0x2b7e1e7831908e9 0x1c9252cc33514b1 0x14742ce4ae192ce)) (q (w 0x2b961ab854c95c7 0x2b9e2a281bf0ad5 0x28721f1c9e907c5 0x1a436f49e98642) (w 0xc842798544943b 0x2bae32c86ee95d3 0x12e625c84bb05a1 0x105a25dc65b0ed9)))) (q (q (q (w 0x2bb62f28417882a 0x27ea577c7690acd 0xc1c2ce4af18bf2 0xc442cf4af38616) (w 0x29a43084af58b42 0xd1c1b64a698c16 0x3c32c4af78696 0x2be61b9836d0072)) (q (w 0x126a57dc26d0485 0xf82397c6e30e5e 0x2bf62d885af0142 0x2bfe2b783330a99) (w 0x29ee1b98a7b06d9 0x16342c983511229 0xd1c2a249158a3e 0x1cdc26c4b0186a2))) (q (q (w 0x6d2582c6251607 0x153a583c2a5055a 0x2b8c28245b78b6e 0x2c264d082a495c7) (w 0x23aa35cc6b90239 0xb02585c30f0626 0x2b41fa4b0d8da2 0xccc53b8b0f88f2)) (q (w 0x13b253bc2cf093e 0xa343674b11930a 0x15542d24b138426 0x2c5e16e8426962b) (w 0x71258cc6070c49 0x2bc3d241c5891a 0xa3410982ba891b 0x18942e985d10ac6)))))))) (q (q (q (q (q (q (q (w 0x15842c645d18c4e 0x112c275438d871a 0x14bc0e845619622 0xcfc23c47a58596) (w 0xfd400480ad1637 0x14bc27d4b1d944e 0x2c7e2b688eb150a 0x12ae25584a705a1)) (q (w 0x15342a983611585 0x67e34d819e9587 0x2c860dd869b8d0a 0x1bc653d86f10d01) (w 0x18c239dc73b1191 0xc641154b238aee 0x8ae23b8479079e 0x2c961ee80bb0859))) (q (q (w 0xb42593c56f0a99 0x11341684b298a66 0xd744444b2b88a6 0x15bc2ce4889882a) (w 0x2c3e5878474965b 0x2902597c0ef08ed 0x3dc00543338666 0x2cc632c86f89483)) (q (w 0xdcc53d806300d2 0x67253dc2dd164a 0x16ba599c6530d32 0x142259ac7a312ce) (w 0x99c2f34b378a3a 0xc33880c68bcf 0x2ce60e382268ce3 0x2aca59dc98511d5)))) (q (q (q (w 0x9240a24ab387aa 0x2cfe1c485a2967b 0x2cb258bc3d9162d 0x1e9c58b4b2d930a) (w 0xd841ac84748f4f 0x2d0e1ae82d09683 0x1772598cb310659 0x24dc5a2c2d10aee)) (q (w 0xb3c5874b4787d2 0x29925a4ca591586 0x22da5a5c37f0612 0xcbc5874b4d881a) (w 0x85c34386a8969f 0x16d412c85da96a3 0x17841684b538b5e 0x106420888b696ab))) (q (q (w 0x2b6e56d82d096af 0xb425acc2cf169d 0x2a7a56ec93715ba 0x2d225adc11f01aa) (w 0x12ac23c4b49866a 0x109c00b82e696bb 0x15cc2f24b5f8852 0x1141c14b6185a2)) (q (w 0x2d9619c855316c7 0x2c9a5a6c4151699 0x2b45694b278662 0x2b4e19a88b708f2) (w 0xb2400c86ed05c9 0xb243764b678a0e 0x83c109865a8ddb 0x149c0a6850696d3))))) (q (q (q (q (w 0x149e0618120829b 0x2dae07b80f90015 0x11f22ebc6e70bad 0x16725b6c3f101ee) (w 0xeac4d14b6f86b2 0xec429981d09347 0xec44fc4b7185a2 0x29ce1658a7296e7)) (q (w 0x15b4585841705a1 0xb2c167845896eb 0x2dde061889888b3 0x7423c4c3590f11) (w 0x1e244fd4b7996de 0x2dee12782a48f13 0x67a5bec6ad0485 0x1b9c3c2419f8ca2))) (q (q (w 0x2dfe17983868f0b 0x2cba5c0c19b0a95 0x1ce426e4b2f87e2 0xb3c2bb85e48e73) (w 0x18442c582c09707 0x23d444e86d109ba 0x162e46487a31152 0x10a2308c2ed0709)) (q (w 0xf642134b8587b2 0x24a62e38928970f 0x2e2623287150859 0x116a5c5c9070535) (w 0x24845b04b8d8596 0x2e3e1848a9896c3 0xb2c1848b0b1531 0x2e4e35886e89723)))) (q (q (q (w 0x2e5e12c8b958486 0x13bc27684571241 0x2e6e38187629733 0x16725cec6630535) (w 0x289a5cfc2d106c2 0x27fa5d0c2d1081a 0x12844f64ba38752 0x18c430c859c974b)) (q (w 0x36c2334ba78aee 0x2eae49e860c9753 0x121c40b82af0fc9 0x101c12d4bad890a) (w 0x41c0ba81c1069e 0x6ac15241078212 0x70652b82be8213 0x96e15582a70289))) (q (q (w 0xd3e06e80e10cb1 0x1892203c28b0579 0x194a52bc2bd04ba 0x195a5d7c1ff0406) (w 0x15aa5d8c0df01c6 0x80c09e4bb3869a 0x9841524bb583fe 0x2ee628881f2976f)) (q (w 0x14f25ddc07503f1 0x1f40054bbd8302 0x1ec1c34bbf80f6 0xfce20683f29783) (w 0x7ea5e1c039147d 0x2b423a4bc58056 0x103423b4bc788f2 0x170c2ff4bc9882a)))))) (q (q (q (q (q (w 0x1c542134bcb89f2 0xd6419e471588d6 0x29a25e6c5530a9e 0xedc27647858f0a) (w 0xe141ab8a00979f 0x19244644a018706 0x2f4e03c81f897a3 0xc2c53285ef0a79)) (q (w 0x6040b64bd58a1e 0x2f660b081f297af 0x1425edc1cd0b41 0x47a089c11303a6) (w 0xb420e9c0d90996 0x51c0fd4bdd85d6 0x2b8e3a78ae297bf 0x2f8617880770709))) (q (q (w 0x141a5f1c93708ed 0xec41bf4be58e9a 0x2fa60c8865a97cf 0x25625f5c5550b21) (w 0xf2a5f6c13f0436 0x98415b4bef86aa 0x24ae49582c097e3 0x11f423c840f1685)) (q (w 0x5b409f81b69687 0x233c024899d119e 0x2fd62af862297e7 0x26725fbc1a91611) (w 0x4cc15f4bf982ca 0x21841dc87ba8267 0x15325fdc209040e 0x1522526c553149a)))) (q (q (q (w 0xc1c5a146a18d42 0x261a5fec3870706 0x16ca0a5c1530296 0x1a643294bff847a) (w 0x1bb637682e49803 0x78a601c7790b65 0x8f41394c058d4e 0x302618c854a980f)) (q (w 0x160a2f3c62d0bcd 0x248c168458383aa 0xfd420784788c5b 0x103c1fa4c0b9502) (w 0x303e0a8885c981b 0x2f8a4f2c2ed13c9 0xe12608c2d107d2 0x7461d881d10616))) (q (q (w 0x304e27784b10201 0x214a60ac4f30a8d 0xc2c17b4c1789e6 0x306e18482f69833) (w 0x167260ec4f30b61 0xd642a94c1f8a66 0x16c3da4c218a9e 0xb741b94c2380da)) (q (w 0x1a8e35181e8984b 0x24ca613c06d0d05 0x303c406493382a2 0x30a60618428981f) (w 0x30ae40c80d70fd1 0x30b641280d70fe9 0x1362617c0d70fdd 0x15c42a74c31892e))))) (q (q (q (q (w 0x28a60618a288ae3 0x139c277810d0979 0x30d61ca83709867 0x153a522c6451489) (w 0x1a222c1cc210b06 0x195c34e49939326 0x7ca61bc19d0d3b 0xfda50ac1f7142a)) (q (w 0x2f321fbc46f081e 0x5f40f9446f938e 0x6944ce4c398306 0x15e45f64c3b83f6) (w 0x6942ba854e987b 0xe5c1d18836987f 0x121424387fa9883 0x31164c285a29887))) (q (q (w 0xdb2623c56d0b3d 0x125c42d4c498642 0x20e2621cc430fda 0xb7440349eb93d6) (w 0x3136279880e9897 0x1f82627c05f0f61 0x5f40fc4c5191ae 0x2f360d58bcc98a7)) (q (w 0x2f2a62ac1ab0aa5 0x310c3b94bcb8be6 0x2eee0af8bba8ee7 0x8740af807503e1) (w 0xef61de83c298af 0x87c62cc21b0289 0x31760d2857098b7 0xf2a62fc6390c45)))) (q (q (q (w 0xe5426d4c61859e 0x7e402281b698c7 0x5f409f8c3918cb 0x147c2c74c678306) (w 0x2bea635c20918d3 0x1e9257dc2570132 0x26f23d2c2cd130a 0x14b42cf4c6d84ce)) (q (w 0x31be4c284e68a5b 0x18c2638c5950c61 0xc842344c738bc6 0x31de1e282d098eb) (w 0x151a63cc0f508ed 0x12c0814c7b832e 0x31fe19a838298fb 0xe0a640cbc70015))) (q (q (w 0x2432641c3b700f2 0x22cc31a490d8c92 0xf645c448b389e6 0x321e4e087cc990b) (w 0x1f5a644c1d512b1 0x1f4c645c7e10882 0x323e1908878991b 0x32460fc804503e5)) (q (w 0x324e1da83c71845 0x32560c3818103f1 0x222a0e8c2cb03a1 0x22f264bc2cb0682) (w 0xe544034c998a6a 0x1040294c9b9026 0x22e625188b8993b 0x201a64fc9fd09dd))))))) (q (q (q (q (q (q (w 0x18432c4ca180da 0x10642f34ca38dd2 0xfde05683f68bcf 0x29e2652c63d057d) (w 0x18e44fa4a798996 0x329e1d88c1e93eb 0x1ffa366c6370d99 0x133c61447ff8c72)) (q (w 0x2e162638b849853 0x1dd251ac4c91469 0x134454a47758992 0x234626588d0952b) (w 0x2c9258bc4c9162d 0xc3c5c84b25899e 0x101e31b84069723 0x2f42293c4cf0a4d))) (q (q (w 0x19146314bd1898a 0x31ae31f8c6a98c7 0x2bc24a5c2cf1295 0x13243d34af18bde) (w 0x280620a8a008f4f 0x22d264cc13f1931 0x18dc45548b58c7e 0x1c9e26487269157)) (q (w 0x23fa535c2cb14d5 0x18f44b948ff8c6e 0x1c56263871492e7 0x295a5c4c4c71711) (w 0x190439c4a578c7a 0x2a7e2678a9e8e73 0x1dba55cc4cd1571 0x134453d476f89a2)))) (q (q (q (w 0x33400380ce94f7 0x33e322871e819b 0x2e1a1c6c6390719 0x130c61a471f898e) (w 0x30d62618c62970f 0x27a25fbc00917ed 0xb2c58f49e98992 0x318e31e8992963f)) (q (w 0x2b32642c4c71909 0x18fc48a4acd899a 0x32a60e5857e922b 0x32ae328866b00dd) (w 0x32b602584710681 0x3ee002800701f5 0x11da657c2211889 0x32540a24cb188fe))) (q (q (w 0x32d627985069967 0x245a65bc33517f9 0x144c5eb4cb98ab2 0xe5c3e345138056) (w 0xe5c3f44cbb907a 0x72c0db4cbd8f5a 0x32fe2f8853c8397 0x72e0f98c910395)) (q (w 0x21c2660c74909ed 0x5aa661c83d05ba 0x2562662c1410bf6 0xbda663c16702ba) (w 0x1343264cc9992e 0xb4c18c87149997 0x27dc2774ccd8706 0x2b4a4fbca1109da))))) (q (q (q (q (w 0x1340d84ccf8712 0x55a668c54f0a9a 0xe644184cd38d26 0x2fe40054cd58f76) (w 0x335e1c18337066a 0x222a66cc07d1331 0x147c43b4cdb866a 0x26ac0054cdd90d2)) (q (w 0x1419c864c99bf 0x213c5c2884099c3 0x171c4264ce390c6 0x152a673c84919cb) (w 0x10c41bf4ce98642 0x33ae05280fc8863 0x14a676c1a503e5 0x1e4047436386c6))) (q (q (w 0x16841bc854c99df 0x2940b5827e99e3 0xa40654cf3800e 0x21fc2e3887a99eb) (w 0x1f44dc838699ef 0x33e62e388149373 0x1832272c4e51695 0x1f45bf4cfb8a3e)) (q (w 0x354069865896ff 0x35607a847881a7 0x7da540c33b1501 0xaac59e4cfd8442) (w 0x1d40fd4cff854a 0x340e5b486e89a03 0x2ae2682c68719a5 0xc6423e4ab987b2)))) (q (q (q (w 0x32c61e78cb09a0f 0x1e8631b87a10d99 0x2ad2684c0f71429 0x138430d4ab59152) (w 0x8f413a44e18bce 0x232438183748bcf 0x343626787d29a17 0x1f4a687c5f30fbd)) (q (w 0x344e2678d118bf2 0xa940c689770d99 0x1f842e387770f9e 0x840538c870bde) (w 0xc645018471066e 0x1f8c23f837f070a 0x1f7c279841d0942 0x1f6c68987d90bea))) (q (q (w 0xb4468682e9142e 0x29e479849f093a 0x1f523bbc6331255 0x29e053892b8996) (w 0x171c4bbc5f50fbd 0x29c48f892a9407 0x13443e840a791e6 0x201a053c0a71a27)) (q (w 0x1fb268ac83302a2 0x47c4688d1781ae 0x2ae62798ab89a33 0x1a860cb86a111a5) (w 0x213a68dc4f310a1 0x345a68ec8310642 0x27841394d1781ca 0x8f4279815118f6)))))) (q (q (q (q (q (w 0xd242008ac893c3 0x16c417f81770a56 0x141c285854b0b6a 0x13cc0cb89e103c6) (w 0x1aec4e8874f124a 0x8f413986b70ef2 0x6340f946b782a2 0x30c3e949e1828e)) (q (w 0x20140cb88109593 0x3486320873a9a3f 0x7da691c641115d 0x34960028023036e) (w 0x1f32693c0d90fcd 0x232c4684d299592 0x16c3d548cb83ca 0x232e02d88ca9a57))) (q (q (w 0x21ba602cc050d11 0x168a696c81502a2 0x1b41ba4d2f8772 0x30c13b4d3185ba) (w 0x34d610482be9a67 0x4f211dc23b04f1 0x252269bc17104ba 0x20c2486c90d0bc6)) (q (w 0x1c6c6714d3980da 0x2ffe1ec8bfe99c7 0xdc416e832110d1 0x5444344d3b86e6) (w 0x34f60f388d31022 0x34fe323864310f9 0x11a2555c2891555 0x275c3e54b8b9716)))) (q (q (q (w 0x57e0af81f89a83 0x188a465c1971195 0x123c3734d438386 0x351e10e81449a8b) (w 0x3526249848f0dd1 0x291a6a5c33b0aa5 0x124c6a24a47888e 0x353600a81589a8b)) (q (w 0x353e2c786050c45 0x30226a8c3f1139d 0xd442b44c09831a 0x255603889548ad3) (w 0x35226a9c9d10a8d 0x111c2b14d558cb2 0x1f44ce4d57888a 0x1f40b281f89ab3))) (q (q (w 0x1e5458c88ac9ab7 0x291c32d8d491152 0x22a439a8407057a 0x297a6aec8a90da2) (w 0xd3c08f4d5f866a 0xa9460484789ac3 0x1cc19b83829813 0x35960e1876a9ac7)) (q (w 0x2bba6b3c0e10c95 0x2bbe24986858d0a 0x2dc25cecb9d0d11 0x4c43d44b7194d6) (w 0x12c41de4d69898a 0x7e26b5c4ef09d6 0xea45354d6d80aa 0xb3c24f8b4e9adf))))) (q (q (q (q (w 0x7c60a381f0969f 0x7d26b8c0bf0c95 0x14c46234d73831a 0x340e1cd8d029aeb) (w 0x2f5a6bbcaf5126d 0x4042734d798046 0x35f62438ba89af7 0x3112200c4010bb5)) (q (w 0x115427545db8a66 0x17144de4d7f9622 0x1b4436189da9b03 0x142c17f852a9b07) (w 0xd841684d858a0e 0x261a6c3c5a112ba 0x359a6c4c0b9017e 0x362e3298d6781ba))) (q (q (w 0x141a6b8c0b91ae1 0x12143124d8d89ee 0x264e0cb89929b1f 0x13ba6c8c9ff11f1) (w 0x12d40808d9393fe 0x12d44ff4d958962 0x268a25ac4ed09de 0x10042da4d978bc2)) (q (w 0x1e1c27a84018b62 0x3666329865b0d1a 0x4f427a85cb0b61 0x18432b4d9b8e8e) (w 0x63c0f14d9d80ce 0x36862b685a09b3f 0x2a926d1c3c709d9 0xed42d14da5878e)))) (q (q (q (w 0x36a649084ea9b4f 0x2ff26d5c069069d 0x36b62a989b10092 0x2ca26d7cd451769) (w 0x15ee2d085a30af6 0x15ec594c3bf18ed 0x31de0cb82968af7 0xcb416b838f06d9)) (q (w 0x1d5a6d8c6f90dd2 0x13cc2da4db39a8a 0x36de23f88ac9b6b 0x15aa4f3c3c513cd) (w 0x277c2a544bb8976 0x36126dcc4f31496 0x1a126ddc65b0eb2 0x36fe1a88dbd8386))) (q (q (w 0x2a926e0c20914a1 0x361c2774aa58946 0x23426c3c4ed1512 0x36745da4dc380da) (w 0x371e29b82d09b8b 0x1fea6e4cb911579 0x1f926e5c7f70b8e 0xf644cd4dcd8512)) (q (w 0x91e52482469b9f 0x3746442848510b1 0x374e15281c9056d 0x3ae328867301d5) (w 0x1f2a339c07d03f1 0x51c0ef8dd583f2 0x91a6ebc1fd00aa 0x8441604247813a))))))))) (q (q (q (q (q (q (q (q (w 0x1cca6edc2871bb3 0x275a498c0c31262 0xb744d349d780f6 0x377e14186529bbb) (w 0x3786031806901d5 0x14b2680c1ab1a01 0x13026f1c1d5039a 0x130616a843f071e)) (q (w 0x7ea6f2c249056d 0xe543e04de780fa 0x2ad26f4cc410f6a 0x8942d14ab5890a) (w 0x7da6f5c3b90a6a 0x1f326f6c1a30432 0x5740fc4def933e 0x8243ce4df1843a))) (q (q (w 0x1ca421084669be7 0x22fe45f85929beb 0xff41a280671945 0x119c23481d307be) (w 0x22b44a283011186 0x121c525873b0d12 0x21d43f98ca381b2 0x37e6169871e9bef)) (q (w 0x22b44648df5155d 0x1f1414487b09beb 0xafc15e82071bf7 0x2cfe28e8b3e9bfb) (w 0x1d9a2a8c33b0aa1 0x1b9c5da4dff8c96 0x125424886e89c03 0x380e2228680892b)))) (q (q (q (w 0x3802702c6491081 0x3946fa4e078516 0x38260728aae9beb 0x125234ec69d0341) (w 0x2d6c45084d9071e 0x23425adc93b11ea 0x29445ce893b03ba 0x20d2705c0e51192)) (q (w 0x1fca706c8371b42 0x202a707c7f51b42 0x1b7a708c83f0186 0x24ec0e94e1381be) (w 0x25141a284689c2b 0x385e2418a4b0e76 0x3f6002800701f9 0x20fc3f58ca31091))) (q (q (w 0x386e15481449c33 0x201270ec713102d 0x81c4654e1f81ca 0x388623f8c6c9197) (w 0x388e3718707074d 0x3632401c80310ed 0x35c45d7468d8d1a 0x190c1048aaa9b1b)) (q (w 0x89429b8d2e9c4b 0x38a612a8bb49c4f 0x37ca705c63d1c15 0x63c0f24df38c8e) (w 0x38b611e8a5a9c57 0x2ace2348ab308cd 0x195a717c2dd0a15 0x155c41b4e31806e))))) (q (q (q (q (w 0x37343fc4e33906a 0x201c144883a9b9b 0x38de141865a9c6b 0x38e621f838f115d) (w 0x38ee32481350f39 0x38f62cf81d51179 0x38fe43c848510a5 0x1b7a23dc3cf08f5)) (q (w 0xe3c0a98e4187a6 0x22cc2138325063a 0x11046988c25164a 0x1c5c31a870105ba) (w 0x65c538431d8f46 0x390e2bb8a9294e3 0x119a722c4871469 0x391e1ec8b85022a))) (q (q (w 0x38c193c32708d5 0x25fe0c3897e9c93 0x39164118e450fcd 0x21a2725c1511969) (w 0x47a726c835162e 0x4bc3d64e4f81ae 0x65c4394e518256 0x23444154e53904a)) (q (w 0x395e03688189cab 0x1fba72cc12b114d 0xe5c3d54127824e 0x2fae5f587dc9cb7) (w 0x397643f84970fe9 0x20f272fc06d0fa1 0x339c3124e339c66 0x2b3a730c84d1096)))) (q (q (q (w 0xe243d186830e2e 0x1545fe4acf915e 0x10243c24e6381a2 0x33462b68cd08f0b) (w 0x39965c2892d1131 0x22ba733c9b119c1 0x395442d4e69872a 0x20ac072885a9cab)) (q (w 0x1ee407287b29cd7 0x39b6090811d00b6 0x39be415819710f1 0x39c62fe85f11095) (w 0x25ea739c1af0aa5 0x394417497b9152 0x48408e806d1cae 0x39d628f897a9caf))) (q (q (w 0x1e1273bc5311179 0x22d43c5839b073e 0x147c4548d23115a 0x39e606c881c8f0b) (w 0xac0b54e7b8fce 0x39fe19a8a4c9cfb 0x307245fc51f117d 0x33de43d887319ee)) (q (w 0x1eaa740c5f70fbd 0x22643f6488f911e 0x13cc11548a7914e 0x35c3fb87f30457) (w 0x1f6a741c0d112b6 0x238c0f24e8589e6 0x32ec24b8cbc91c7 0x32f645688af1977)))))) (q (q (q (q (q (w 0x3a1e3d683a30fe9 0xd8a656c3571959 0x133461241d783ae 0x30962648c4886c7) (w 0x3962624c4bf1af9 0x132c7244d7d898a 0x13362668d308997 0x31a2523c4c3148d)) (q (w 0x2ac6794c698c7e 0x28a62678a2899e7 0x24ba2edc2cd0bb5 0x131435c44cf899e) (w 0x1ae62638d3a898b 0x2ad2497c6491ad1 0x13446134ab58c76 0x309e2648d0a89a3))) (q (q (w 0x335a263c4c71c8d 0x191c2e84bbf977e 0x328e25f8ca28ba3 0x363a523c641148d) (w 0x132463a4cd78c76 0x2aae3218aaa98eb 0x15ea4b6c63912d9 0x12fc55a457b8446)) (q (w 0x13262648ab2897f 0x328a261c4c31b61 0xb346304ab38256 0x21f467b886a956b) (w 0x103c1678b1a98c3 0x245a207c97107ea 0x155c42f4b1b8b92 0x984662827e9947)))) (q (q (q (w 0x33de3b987a0998b 0x10ac5c282dd10a1 0x13bc5c789f69a17 0x36c4284a119422) (w 0x12842764b8f8fe2 0x206c220881e9a63 0x25f64be89f49037 0x22ca001c00316f9)) (q (w 0x2df643c88711986 0x189c31184971b95 0x220c5be884c9a77 0x394409387ba96fb) (w 0x207c52787e6824f 0x11044264d699056 0x32244b74db190ce 0x21ac10587bc9913))) (q (q (w 0x391e2e486ec9b97 0xa6a724c6ef05c9 0xe0a728c1f7031a 0x158c62f4e5983da) (w 0x3a2606b829898bf 0x393e4158e4f0ff5 0x7ca745c18d052d 0x3a360ae8c6598ca)) (q (w 0x2182575caeb05c9 0x3a3e43e88470882 0x267240dc81b1051 0x4bc4004e91828e) (w 0x3a4e0ae8c909003 0x3a5603c8cc90709 0x22b46a28bb50f39 0x3a6619a8bc69d2f))))) (q (q (q (q (w 0x2c0e2428b0319ad 0x2b0e19a8ac3178d 0x21b2628c5fd18a1 0x2ace3f888511566) (w 0xc72316c2e90c59 0x11044e0431d80da 0x1ba45b4879c9d37 0x39d445a828b0812)) (q (w 0x352e0d68d4a9d3b 0x22b41cd839f1d39 0x31a74ece9b1a46 0x3a743ec40c78cde) (w 0x6ac12582a48cdf 0x1a0400780c69d3b 0x1fac70b81d3155e 0x31e464893b107e))) (q (q (w 0x19ba0e9c4ad08ed 0x198c728466f8262 0x19be33787dc9ca3 0x5743ce81fd1921) (w 0xe840374e9f939a 0x1944374866b1c72 0x19ae00780bb0cb2 0x38c2042c0850f39)) (q (w 0x1f82718c13d001e 0x12b43fc466f8cde 0x1fa41698a989c73 0x1fdc18e871f1706) (w 0x11fc2438c430712 0x1104456871b1a46 0x38644648ab31bee 0xa942b88de49bef)))) (q (q (q (w 0x1f2a6f2c1af136a 0x3a7c6214df79bee 0x71474f8db09887 0x22b422084470fd6) (w 0x37dc26988a91886 0x7162fb84fb1bca 0x30405d82db0dbd 0x220a621cb850e3e)) (q (w 0x1c4c38d8c43055e 0x23d426c84830902 0xbec36f4df79192 0x2e1438f80c10176) (w 0x348c38d8df710da 0x23d426c84830902 0xabc4264df79192 0x39826fbc7131bee))) (q (q (w 0x37da70cc8a90f2a 0x37de2fb803311ae 0x712750c7130fc5 0x12520e2c66f1bee) (w 0x2ec17b865905f2 0x20bc5678a990182 0x3a7c5c187cb063a 0x348c42d847f0712)) (q (w 0x1fb44298a4f115a 0x13ec019866f1bca 0x11042fb885710a2 0x2aea6f2c1c5107e) (w 0x16c1c183a705f2 0x3ac385811f00aa 0x2b3c06080bb0cb2 0xcc2c2831d105e))))))) (q (q (q (q (q (q (w 0x22b458088c91276 0x277c429885109e6 0x110469183891496 0x2845ca431d907e) (w 0x182c2d885af0a4a 0x216c203848f0b8e 0x2c0418e87fd1d3e 0x1b443c5896713be)) (q (w 0x13cc3d18a4b115a 0xa4c13488531152 0xc7641f844110a2 0x155442d85c70f2d) (w 0xc740d7854f136a 0x71442b8de5020a 0x6be33785f709f6 0x2d8a0e2c0d90f91))) (q (q (w 0x1c467e431d809a 0x6be2fe81ae80e3 0x3312385ccf710b5 0x110470c479784c6) (w 0x1ff62698773115a 0x2b3e005824b160e 0x16d417d85cb1729 0xf642138095166a)) (q (w 0x220c438800b09e6 0x12042418e3f109a 0x1c6c4568d230e26 0x2d8e3d189671192) (w 0x11046d884851c31 0x134c1348b6396c6 0x33161ec8db4972b 0xa4c56782af1729)))) (q (q (q (w 0xaf2567c1af0bfa 0x109c17d879d1c0e 0x120c426888307b2 0x22b469187130902) (w 0x22a436888c90e36 0x36c46738d8e972b 0x1f2c2698b950882 0x383a5cac8a90f2a)) (q (w 0x121c1c4879d03fa 0xabc64688ad1a46 0x16145678541172a 0x2b3e26985fd0cde) (w 0x2d8a5cace9d0015 0xa040c54b6389a6 0xaf410f815d1532 0x51436d83890fd2))) (q (q (w 0xaa43448d230f4e 0x2e0c3f587f70fe2 0x30f4456847f090e 0x2e54134829316c6) (w 0xabc56781af0cde 0xa4c0d78b9516c6 0x17f446b8acf04d2 0x149474b418b8bee)) (q (w 0x22742e384070c16 0x6be45486d10f46 0x21c20c5c18b0fa9 0x1c6c01988831886) (w 0x235e24184811192 0x2a643ec8b170fa1 0x1f7c38f82d31706 0x348c1c4847f0e36))))) (q (q (q (q (w 0x1c4c45688d71192 0x235e33787d30882 0x2e72567cdc31065 0x21c4279854b08c6) (w 0x20ac73788831c7e 0x22b43898a4b13be 0x235e2fe88d699cf 0x10a417182fb11d9)) (q (w 0x33de5c2886d0856 0x1fdc6c7c2b319a1 0x363c5594db59106 0x36d438f8c431986) (w 0x110427d803316ca 0x120424384830712 0x1c4c4568d230e36 0x1f4c22087cb1192))) (q (q (w 0x19bc0c588d70bfa 0x2ace33588d091af 0x1c6c49d8c43104e 0x22b424184811192) (w 0x363e0ec803316cb 0x33dc6c78ab31041 0x24ec38d84810906 0xcc46488ad1a46)) (q (w 0x2ace3e9844103b2 0x2aca6c7c28d1bb1 0x235e46b818b0bfa 0x24ec3e380851ca9) (w 0x21646487131a46 0xb4246bc5f711ad 0x283c4754a97952e 0x227423f8389137a)))) (q (q (q (w 0x283e3d188ad1a46 0x2e5a559c21f1d25 0x1c7c2da8b3505f6 0x259c464871b07b2) (w 0x132c6214b978f46 0x20e26dac3d91c9a 0x23426dacdb51b86 0x36d46ecc64d00aa)) (q (w 0x1ca449d8b830682 0x19bc67388d70f9e 0x1364241848108fe 0x1c6c3e988a90e6a) (w 0x37960c587cb1192 0x2d7c074832508d5 0xbec34086b30c96 0x2545c2871f002e))) (q (q (w 0x2c436895110d2 0x1ca438d87d31bca 0x137446b87cf1192 0x1cd426c84830902) (w 0x13762fe818b1152 0x3764567cdb5159d 0x3a6c26e4db58fa6 0x15471544dd8bee)) (q (w 0x1ba43738bb50cb6 0x330c145828d070a 0x1c7c3d482d305f6 0x120c1c488831056) (w 0x1c4c38d86a70902 0x232434488ad115e 0x7244da4de58882 0x2702668ccd11bef)))))) (q (q (q (q (q (w 0x1f2c27d8cd11bca 0x17dc33784dd0316 0x2e5e2798b9689bb 0x2c4138823012a) (w 0xd644fd4de59042 0x381e54c837f0596 0x3934707c4cb0c95 0x5c17d86811c0e)) (q (w 0xf645c2871f05a6 0x2c3ef80950712 0x1c6c39484810906 0x19bc46488ad115e) (w 0x235e46b87d30882 0x330c1c280790109 0xe24441871f05a6 0x232445787130e36))) (q (q (w 0x62c26e87d30882 0x57467881f88317 0x51419e84dd843e 0x15b42a68c6d1706) (w 0x235c507818a99e3 0x62e33787d30882 0x235e16783ab152d 0x62e2fb85fd0315)) (q (w 0x14141bf82dd105d 0x21442ce851d1832 0x36e42a383190aaa 0x277c1c4819709e6) (w 0x292c45788530e9a 0x6bc42d8a0f0f46 0x110442b881d10a2 0x188c0e187989c33)))) (q (q (q (w 0x171c52884070c16 0x1e543c586d1091e 0x22bc456834b1152 0x87c0ae81f28f33) (w 0x62e0c587d49c57 0x101c3d084471b5d 0x22a436881af14a2 0x142617d85089b5f)) (q (w 0x3a745ca833b1815 0x35766ae89ea9c7f 0x357430583031d2d 0x80c0ff878b115e) (w 0x1b4415e828b0f3a 0x330c2134e939152 0x3a4c74ec84d1d2f 0x2c464871b066e))) (q (q (w 0x11dc23c83cf091a 0x3a4e3e588ad08fe 0x2acc4ea8b3d0549 0x246058047009a) (w 0x188c28e8b149d3f 0x92c4f84b158c16 0x187c43a800b0a92 0x277c0fe8b150b8e)) (q (w 0x1e741c4878b0f2a 0x22b445788a91496 0x62c33784790632 0x277c60449f19b6e) (w 0x292c12584f308fe 0x21c44418879115a 0x3a4c74f89f10016 0x35724f8c18b0cde))))) (q (q (q (q (w 0x80c23c8b15066a 0x1e2c3ca81fd03fe 0x22a43ce847f0712 0x30263e588ad115e) (w 0x11e41e783351d2d 0x232423f871b08ee 0x38fc604884d115a 0x27c60c5866f13e2)) (q (w 0x2c12604c9d50289 0x17f44f84b058b8e 0x130c70649f198a2 0x130e2da84f30cb6) (w 0x130c42484cd1071 0x1fc40368b5a8987 0x8bc26188431066 0xcc19b804d054a))) (q (q (w 0xfec18c870308ba 0x130e15783cf07ea 0xbe43ef8b1b0b65 0x7fc26183e705a2) (w 0xa94117879d03fa 0xa2c146800b009a 0x2e0c3d483cf091a 0xe244b3847708f2)) (q (w 0x23243d1847f0696 0x1f2c2c288ad115e 0x283c337818b13e2 0x2112246c9f10cde) (w 0x1cec27983891b42 0x196c386849515fa 0xaf4303828b175e 0x7fc10186d112ce)))) (q (q (q (w 0x1e7445487a303fa 0xabc42188490fd6 0x111c222844108ba 0x62c24687cb0bfa) (w 0x35da246c66f13e2 0x14dc2d144c38c5e 0xfac19f82d11346 0x130c23b84791706)) (q (w 0x51410f8ab30016 0x30f415485fd1c7e 0x19bc0c589f1091a 0x1f646d787de891b) (w 0x1e7229bc7cb0fc6 0xc0c6a4865b1a86 0x1e54145828d0c16 0x22b445788ab0f16))) (q (q (w 0x3512386c5c71152 0x7cc09e81470a12 0xc642a4818d0326 0x11e4146861f0c0a) (w 0xe2420382bd162a 0x1e543a689df08fe 0x22bc0fe86d10f16 0x22a43d18a4b115a)) (q (w 0x209c436887514a2 0xa3425d45098e1a 0x15142e58193057a 0xf3c18c8b350a96) (w 0x11fc1a5847708f2 0x22bc27986d113be 0x21e44548a4b115a 0x142443888831056)))))))) (q (q (q (q (q (q (q (w 0x1c343ef45098b0a 0x2c1f78e9c8c0b 0x11e41e7833b066a 0x22b438d847f08ee) (w 0x14dc28486051192 0x3a6c337818b091a 0x1f7c11587da8677 0x62c456847f0fb2)) (q (w 0x292c4ef87a312ce 0x19bc19d84fb19a2 0x3a0a284ce9b091a 0x38ac08f81450562) (w 0xcdc1c281b700aa 0x8ac41188350a6f 0x8ae169847905ba 0xfd432583fb0d01))) (q (q (w 0x1bba302c0090066 0xe145af80551ac2 0x2ec302833f06ca 0x109c00b82d31042) (w 0x20e2302c3cf0852 0xb7411588270a6e 0x109c16982fb0c0a 0x11dc23c8b83079e)) (q (w 0x277c23f83890696 0x22bc49d871b12ce 0x1e8c5258a0f115a 0x1f4c2208c3d1192) (w 0x19bc284833b0bfa 0x62e2fb848d0316 0x1ff2115c9a306fd 0xcee0c585fd1206)))) (q (q (q (w 0x214442b81af10b5 0xcec3e58e9b19ce 0x215c488870a835f 0x17f414984d316c6) (w 0x1f7c47f87c8891b 0x28540fe87d50fc6 0x62c004804901e2 0x62c134848d035e)) (q (w 0x19343898b7c891b 0x7ec0a3804b0faa 0x62c02481af0086 0x2df2284ce9b0bfa) (w 0x1c4c04283891d2a 0xa0413f8147115e 0x29405581af0f52 0x62c24685090016))) (q (q (w 0x215c3cc885a810b 0x17f404241af90a2 0x1fca042ce9b035e 0x2e740cb8e6f149e) (w 0x28f20d7c4d31ad2 0x1c44578cbd0712 0x12407981af0f96 0x171c58a448d81a2)) (q (w 0x7dc12280551c9e 0x7f40ba818d0376 0x1e745ce82bd04ae 0x1e5449d838914b6) (w 0x35a445786d10f16 0x1f2c26988a91192 0x2c04a80ef035e 0x2dac0688269091a))))) (q (q (q (q (w 0x62c33780851d36 0x26ac520833a810b 0x6be04284fb0316 0xcee74d8ea10fa9) (w 0x34ec10b8d9d1c9d 0x1a1c09e86850d52 0x20c0dd8257051a 0x2e743ce8a5b057a)) (q (w 0x11fc1a588b71976 0x35a436887951276 0x22a446488ad115e 0x2b4077854109a6) (w 0x26ac068800b012a 0x6bc19d8e9b09f6 0x62c3378585010a 0x1fac62187f0810b))) (q (q (w 0x2b624084870fee 0x1b437a83290a95 0x2ec33586511312 0x2abc08f84910182) (w 0x214c3f6883f09e6 0x24ec056885110ae 0x292c4ef88c90e36 0x17f445688af0696)) (q (w 0x3c43d4828d0516 0x62c00580d10066 0x2b627d818b19be 0x1fac3f88b970fe5) (w 0xd2c24084870fee 0xb7454c882e835f 0x214c41f88b305a6 0x51c0d7885110ae)))) (q (q (q (w 0x1ea414085fd04fe 0x22bc23f83891706 0x2541498269115a 0x13ec15089b4835f) (w 0x2ac05280ed035e 0x2140c5866f015a 0x1ca404d8466815b 0x23240638487155e)) (q (w 0x31e2fe883f0fd6 0x344134800b01e2 0x111c22284410316 0x3b406341af815a) (w 0x62c0688269035e 0x2b422384450882 0x20ca056c18b16d6 0x3934621846b0642))) (q (q (w 0x2b3c5b240c787b2 0x1934063886d104e 0x1f4c3ea8cf70902 0x10c0198c7d01a2) (w 0x1c6c49d818b0206 0x22bc1a588c90e52 0x3a6c2fe80ad115a 0x1cbc6da8de48207)) (q (w 0xb2c17c83ff0682 0x1f4c16982f7084e 0x2324394871b1276 0x120456741af8696) (w 0x1c6c49d87d30f9e 0x381c1a588c90e52 0x41445687cb035e 0x9a430e800901fe)))))) (q (q (q (q (q (w 0x3a6c4578389010a 0x19bc056818b0206 0x1f4c33787cb1c32 0xd046ec40ff815a) (w 0x6be70382f70596 0xf647268327018d 0x2344031866a818f 0x38240d780c71072)) (q (w 0x1c6c49d84811bca 0xd2c1c488c90e52 0x7643ea88ad115e 0x24068826901fe) (w 0x19bc0c581031d36 0x31e2fe80ad0fa6 0x51407fc26304fd 0x13744ac81eb0207))) (q (q (w 0x2946788357150a 0x15345f6800b0156 0x15b44da8cd11356 0x21427d818b018e) (w 0x1e72063c0ad0cde 0x15e415a86e71c52 0xfec213863105f6 0x11d458783cf13c6)) (q (w 0x1f4c005804b01e6 0xd2c464871b08fe 0x72a0d7c8ad115e 0x1e740fe85a3177a) (w 0x2efc58e82cd13f6 0xe245c181af0f96 0x62c45688af08fe 0x2b404280c70cde)))) (q (q (q (w 0x6044e185a2835f 0x2940558cf304fe 0x1e72055c7a90502 0x47a0e5c1f703fa) (w 0x30f40db81cb00aa 0x22bc49d83890156 0x3440d780091192 0x2b4042866f0316)) (q (w 0x12c021864c8157 0x3a6c2fe80aa835f 0x31b407782b48157 0x15345f684710016) (w 0x2ac2b68cd11356 0x13ec04280ad018e 0x2162fb818b0cde 0x212055c3790679))) (q (q (w 0x13cc67440858262 0x31e03c8cfc815b 0x39020c5c0850fc1 0xee46b141cb87ba) (w 0xbde19789fe842f 0x13ea193c1830459 0xcd44d68a4d05e6 0x10341fa433b800a)) (q (w 0x12461508552891b 0x27f447944dd866a 0x14de0b28d588a13 0x302a302c24b160d) (w 0x3432335c00901f2 0x7dc3e546a98bfa 0x1c365ef87ca8e17 0x18cc2a2875b0b19))))) (q (q (q (q (w 0xb3c1ac8b0e8c67 0x112c2278a968eb7 0x1fae1da84510f33 0x11e23fbc1ab044d) (w 0x1ff66408337147a 0x11444fe835f15d9 0x21b61f381009093 0x276a43ac1ab0f95)) (q (w 0xcbc4fe46c78d8e 0x23fe35487cc9157 0x1dda488c2890f99 0xdfa3bbc28902a2) (w 0x23cc4558475085e 0x343447984e71a26 0x1ddc3328820885f 0x1f2c3d788ff133e))) (q (q (w 0x1aa40648027133a 0x199605280b7024a 0x16c4fa86790235 0x25f233cc7bd1b96) (w 0x7ec0fc818d03fa 0x21a42ab86790f96 0x155c27986328cf3 0x1f7433c851f0fb6)) (q (w 0x23cc1db83b50712 0x32401387df0fc6 0x3752319c0b70d52 0x46c4fa805b03fa) (w 0x1d944af88c30ee2 0x21dc4c687c51462 0x18cc013887d110a 0x10dc05b80a50192)))) (q (q (q (w 0x34418c837906ee 0xedc354847708ea 0xe241d48509083a 0x10bc1da85f9024a) (w 0x10bc4368d1311e6 0x22da064cd1311e6 0x17bc064411b90da 0x46c1d4850909d6)) (q (w 0x3264798d13085e 0x199408dcc790271 0x25342fc84eb076e 0xed41d78a8b15b6) (w 0xddc21b83790752 0xf9c23b884908ea 0x23cc21780c90202 0x16c33045099a26))) (q (q (w 0x18ce3548d2d0416 0x18cc3e5811b1339 0x21f43e2800b004e 0x10dc05b80a50a12) (w 0x2b6c068837906ee 0x17e44a6847708ea 0x40409283e71516 0xed4064884909d6)) (q (w 0x10bc1d483af076e 0x29668688f31a26 0x24aa064c3370cd5 0xcc44fe40a5814a) (w 0x27ec2b789fc8237 0x27b4227811b123a 0x34342fa80a4885f 0x14265e38ad0814b))))))) (q (q (q (q (q (q (w 0x2382052c0a70149 0x1e3c27340a782a2 0x10c608d84308c67 0x168c18b8185005d) (w 0x2440e78052805f 0x258c4024053811a 0x155c2a4408d9022 0x61c0e387f68123)) (q (w 0x6162d0854f0b3a 0x204a0e7c4f31461 0x6a446746618ffe 0x19ae1aa833e8ccb) (w 0x1f4a33cc2810c35 0xd7c2a646a98bea 0x29407284668eef 0x1fde02e87c688cf))) (q (q (w 0x1f5a436c13110bd 0x29452848ab8262 0x23ce0528aa2916f 0x2e2a3f6c1290fd9) (w 0x1f2a47fc0a501b6 0xd4c63a491d8436 0x24bc49c8b189257 0x25360528a4b115a)) (q (w 0x1a8e05281510d45 0x1e4a4afc131109d 0xd844fd479386ba 0x4b43d5496386ba) (w 0x10141c785d692fb 0x22a605288a88baf 0x21824c6c1290f91 0xe5442a49c39946)))) (q (q (q (w 0x370c42749e3905e 0x283e321885893e3 0x293609881290fdd 0x2bd2527c22103f1) (w 0xa2c3294a518ada 0x2a5e10482ba9517 0x1fea551c44f1241 0x5443d84ab38252)) (q (w 0x4fc73b4acf8f7a 0x294495811e95a3 0xf8e22283e29257 0x219a57ec21f02bd) (w 0x54440949c39386 0x2943d14b1590d6 0x2c6605c86588f47 0x2192375c6eb0ed1))) (q (q (w 0x29450d4b1b8262 0x2d6e29a859c9437 0x4724f5c9eb1075 0x294090411d814a) (w 0x109e05284268243 0x47a26cc0a509b1 0x294091411f814a 0x11a605284688247)) (q (w 0x136a232c0a508c9 0x29421544db814a 0x10b6052842c8857 0x11aa214c0a50851) (w 0x29446d446b814a 0xdc6052837091b7 0xdba1b9c0a506e5 0x2941b6436f814a))))) (q (q (q (q (w 0xdd6052837486db 0x1c82341c0a50d05 0x2944564721814a 0x1a9605286a4915b) (w 0x1b72205c0a50815 0x29433a46dd814a 0x1a2605286888ceb 0x2322525c0a51495)) (q (w 0x29431a48c9814a 0x2be60528af88c6b 0x2aba52ec0a514b9 0x29457b4aaf814a) (w 0x1bc605286f095ef 0x22ba5afc0a516bd 0x29463148af814a 0x2d960528ba896c7))) (q (q (w 0x2cd2459c0a51165 0x29439c4b35814a 0x1e76052879c8e73 0x22d239dc0a50e75) (w 0x29452948b5814a 0x2df60528d1894a7 0x296a3d0c0a50f41 0x2945554a5b814a)) (q (w 0x2e2e0528d229557 0x264a5cbc0a51a41 0x2944b64993814a 0x2ea60528dc092db) (w 0x30125dec0a51b71 0x2946fa4bbf814a 0x24ce052893297bf 0x2e72602c0a51c2d)))) (q (q (q (w 0x29471d4b9d814a 0x310e0528e0a9817 0x37ca628c0a51c49 0x2947164c63814a) (w 0x1e16052878498fb 0x39d2471c0a511c5 0x2946854c81814a 0x229e05288a69947)) (q (w 0x30c265dc0a51cd9 0x2944bd4c31814a 0x32f60528e5692f7 0x212582c0a51609) (w 0x2945814085814a 0x19be052866e9607 0x162a66fc0a51cd1 0x29445f458b814a))) (q (q (w 0x339e0528e08917f 0x1ea2400c0a51001 0x2940c547a9814a 0x62e70a88c8814b) (w 0x168453283591579 0x18543184cf1876a 0x33de5d389fe99e7 0x220c1da892113da)) (q (w 0x191c31e886310f6 0x185c5b748838c92 0x29925b7c3b513fe 0x18f43f14d0b9526) (w 0x344e38d842a9a1b 0x2d2a68cc2dd0fb1 0xbde22883b505ee 0x10b2690c5eb0fbd)))))) (q (q (q (q (q (w 0x6c18b4d23925a 0x28a4407401b804a 0x28a43e643179086 0x1c1446181209a5b) (w 0x8c0b64d3b86c6 0x2040fc4d4383ee 0xc5a648c16d1922 0xc5e4078821047a)) (q (w 0x356621683d90fa9 0x35760f98d7903ed 0x358619086b91089 0x35844288363107d) (w 0x22646934d6386e2 0x17c46944d27823a 0x35de1dd8e429ad3 0x35c0998893023d))) (q (q (w 0x136c1a885908267 0x35e61cd87350ee2 0x136a6d7c06d06e5 0x1ffa6dac38b0906) (w 0x35c08f4db788fe 0x33fe07a8cfe9b73 0x370644887350f19 0x372e1ff809f0dbd)) (q (w 0xafa5edc57917b5 0xa0c15d4dd98db6 0x63c0ca8657027a 0x79c0f28149029e) (w 0x1a220a7c6db0d4e 0x379609181959186 0x22a436d87950ba1 0x292a2e8c63d0d12)))) (q (q (q (w 0xc540184df39272 0xc560cb8a5c8063 0x285a055c3550155 0x23126fac30f0612) (w 0x5946f34e0982ca 0x3dc05489709c17 0x16d4570846a9c1b 0xd8c49a8b1695c3)) (q (w 0xa461318290926b 0x2b7270ac3d91435 0x24c21e2c3c5077e 0x8f44984e1781ae) (w 0x2cee6e38b3a9c33 0xdb2712c71b0e3d 0xf642354e298712 0x274c5ed81449c5b))) (q (q (w 0x1b1e3638bfe9c77 0x21da71fc6470fb9 0x87c3e54e4189e6 0x393632187e09c87) (w 0x5121a9c35308d5 0x37fc2b54e4f93a6 0x2ce60f68b389caf 0x47a19ec3570679)) (q (w 0x10b2382c7051186 0x1c0438d836d15be 0x75a35dc6bb0d7a 0x1061c1808f0082) (w 0x2182047c22119dd 0x203235ec6490c8e 0x217442f88630d6e 0x343235bc7cb0c92))))) (q (q (q (q (w 0x2ce42a74adf939a 0x381c2b68b3b14a2 0x12cc49082e9070a 0x1fac4f684a1095e) (w 0x17bc4a48d3f076a 0x2ce66868a210bf2 0x220259dc6431051 0x39640da48818c86)) (q (w 0x39660e3831d0682 0x343425784b31232 0x186c0c18ad69233 0x71c2cd89a30bc2) (w 0x15dc1ab8d0a9cd3 0x1af47348e590596 0x2c8a48ccd0d1232 0x1af42bb859d0c26))) (q (q (w 0x342e68684e71cb2 0x186a734ce691a19 0x7b464a818316aa 0x8a411683af0752) (w 0x24646858e690d7a 0x393459c8d0d038e 0xb442578ada838f 0x343435e83af0752)) (q (w 0x1403d8cca8453 0x2b7a0d9c1b3036e 0x332a1d4c59f0a6a 0x6d60da8aa9000a) (w 0x1f6a48cc64910b9 0x17ac4414aa9982a 0x48433d89df1552 0x193446a8d2900aa)))) (q (q (q (w 0x15542f883411372 0x6cc0da83a912ae 0xeac2f689190392 0x2ce411483b50762) (w 0x6d60e3818d1c9a 0x15dc299834114c9 0x28cc2d085a3063a 0x12dc09c84ee8453)) (q (w 0x8a468686bd09ce 0x2ce472681c7036a 0x8b44dc41b59a1a 0x2a4c53941c78282) (w 0x8a665389a305a2 0x242c0c28e690751 0x27142a6831911fe 0x12e449087ef121e))) (q (q (w 0x8a42f089bd08fe 0x39343248ca7031a 0x343471f856d1672 0x192442f41b5836a) (w 0x218c70c880c863b 0x7cc3e543a98c92 0x26e61da88fa9107 0x168a539cd4303e5)) (q (w 0x2afa554c5350306 0x28cc2d185770a66 0x2b5a55fcda10b42 0x2aa460acd0d17b6) (w 0x342e72689b91997 0x13cc6a1c64910c5 0x65c48c85471c33 0x2032734c90b063a)))))))))) (q (q (q (q (q (q (w 0x18ac30d4e6d8c92 0x3432737cd0d0b2e 0xd041ab8e3b9c76 0x13ec29a8abb136a) (w 0x329c549859d14ca 0x2afc68585eb1cde 0x393459c8d0d1372 0x1cca0dace3f036a)) (q (w 0x71c15a49b99212 0x1374085800b0362 0x15d423c8bc70aa6 0x2b6c56e8e67066a) (w 0x139c2758d6f075e 0x17b468686bd0942 0x393459c81b5138a 0x9645f487868217))) (q (q (w 0x16bc5a985b50a8e 0x277c3bc87df09e6 0x34a43e5811d0cf6 0x18741508d0911aa) (w 0x1ada0e3c0d11a1a 0xebe140890b18ce 0x27245a183cf038d 0x11cc05a41c79a1a)) (q (w 0xfac4d040b581ee 0x7e405a8be31306 0xabc06481c706f2 0x5140b7817d075e) (w 0x16542cc861b04c6 0x16142f585f10c02 0xfec59c85ed1232 0xb3456e8555144a)))) (q (q (q (w 0x17844de831d059e 0x6d40858ba51c9a 0x2aa430d40b59a1a 0x34a421640c98a6a) (w 0x71e1c2817d85a6 0x23541d7cd290241 0x17c40e3805509bb 0x42c5d28e051c9a)) (q (w 0x1c5c59c8d0d036a 0x39a43b2875f1186 0x106c6ae83cf0f96 0xaa413285970366) (w 0x32460a81450c36 0x28944de8555016a 0xb3416785e115ba 0x2ce42f585ed0be2))) (q (q (w 0x6d40858ba51c9a 0x38642a240b59a1a 0xdf40e3871913a2 0xf3c1fa8007005e) (w 0x246470285f108ee 0xc7418c89a30bda 0x329c2aa8533066a 0x17ac587832f05a2)) (q (w 0x6d45d280b51672 0xbe0858d0d1c9a 0x235473782810751 0x71e06889cf1216) (w 0x71c005801b13c9 0x14cc2d1802f08e6 0xcbc19b82d1194e 0x17c405a8b0f1346))))) (q (q (q (q (w 0x2e947028e4d0bd6 0x2ce468681b50216 0xbe3178ca68037 0x6d400d89371c9a) (w 0x1af200dc10b1a1a 0x13b205acd3f08ae 0x3434250830f0272 0x190c43b410b8036)) (q (w 0x1a841578b3a836b 0x1540fe8d0d0f96 0xea61588144838f 0x42c0da81c7043e) (w 0xb3445d895d08ae 0xc641848a170aaa 0xc3c189859d0af2 0x42e00d80b51a1a))) (q (q (w 0x15143b288c309b9 0x350c2f6891909e6 0xc7418c80550aaa 0xc2416688bb142e) (w 0x42c4a485f11672 0xc4c05a830f0b3a 0x42c4a485eb0036 0x71e66589488217)) (q (w 0x2d4115810b1721 0x6c68682cd0612 0x42e50a87ca816b 0x17c446a8d290239) (w 0x11545f180d11672 0xcbc1688d0d081a 0x47a239c01b016a 0x17ac6a144dd91aa)))) (q (q (q (w 0x277c2a284f30d43 0xc7448c84730cf6 0xcd418c84550bda 0xcbc16884170aaa) (w 0x11ce686801b016a 0x25241da8ad509d9 0x10345f1893708e6 0x2d400d832f05a2)) (q (w 0x7ec3e544739a1a 0x34fc4ff86bc8d6f 0x11ce00d832f08e6 0x128422a85eb161d) (w 0x6c59c8d3f0d7a 0xfd250ac4731a1a 0x27245e3840d168e 0x2d400d8b39126e))) (q (q (w 0x2a4e50a84731a1a 0xed42508a610ff9 0x11cc50a8a931292 0x35dc16844739a1a) (w 0x1ff61da845514ca 0x23ea496c92d0851 0x6c05a8e4d0ffa 0x1ff671f8d0d1672)) (q (w 0xb4469f84550d79 0x6c686833116ea 0x2af2198c7fd016a 0x34fc1da833111ae) (w 0x2d459c8d0d1292 0x6a50ac7fd08e6 0x1f743fe8a1516de 0x252250ac8fb0c8e)))))) (q (q (q (q (w 0x2c22549ca150bda 0x39438a4aa98bf6 0x2aa43e98b3b07b2 0x17cc44047158b4e) (w 0xed41c282d30e2a 0x2402680470096 0xcc41a08d3f141e 0x10e459c82cf08aa)) (q (w 0x1ff418c84730036 0x116a198ca93142a 0xcc405a801b1672 0x38fa00dca150bda) (w 0x139c68689ff1aee 0xcc604488ba816b 0xc644ee808f0f95 0x155410b847503ae))) (q (q (w 0x2d605a8e4c811f 0x3ec04781410061 0x6c09b8b3b056a 0x3440da84170af2) (w 0x139455d834117c6 0x2dd405a84ed0fd6 0x139c20682cd059e 0x1020dacd3f1a1a)) (q (w 0x51403b802d044a 0x6d44e782a90016 0x2aec5ba85790682 0xb34167840d082e) (w 0x1fac272801b026e 0x13b42738d3f1a1a 0xcc44ae402d816a 0x1fac016845b0612)))) (q (q (w 0x13b42738d0d1a7e 0x38fa016c0b50036 0x3434273802d19ee 0x1e411081f4805b) (w 0x23c3e58031003a 0x155423b80d113ba 0xf3c6b48428803b 0x746e440318872)) (q (w 0x15143af87170062 0x38145a581b30632 0x242c2bb85551656 0x350c27982b10552) (w 0x24642b6831d0bd6 0x38ec2bc81450bda 0x6c35e8deb1a1a 0xec02d1292))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(13,13892714625),(14,990911228993462401),(22,1013430876397756545),(23,9335174030110232273097),(32,586846450401634976841080094856),(41,515044717463179285298995609736),(56,1085463728873414795),(66,74961887142613322904313953),(70,94909310753744476157894682),(72,13356005721448724906026),(82,9150620989088540393569),(83,11437526317883374059567),(85,981899631356141706),(86,109412029908202684592807978),(99,1085481321395208337),(100,9187577559522083471529),(102,14362787991),(103,13577312604388663763017),(105,224852074258438),(106,990912328102273181),(117,27202970889757340920266758),(125,102265051635847),(126,119857237680263),(127,824258249557852310),(128,123709286916303),(129,6752310066280643477654),(131,47189460052425859838996917693020610586),(132,1058448728716075162),(133,792727003308638254),(137,544755278406032920444406988938),(141,8670983143871089336523),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,157231907782670),(147,123155772473377),(153,38687803159659207563812878),(158,222104838832168),(165,31131758528153741401669642),(166,13208413748962376736809),(167,1072094761824330511264897974286),(175,792729753027199111),(190,12618536826151212081234),(194,72846488553454369890590864),(197,576510782230208526),(202,2351232),(207,32038231518424478720802822),(215,8486466158036507517062),(217,70730646913613845308473515),(224,4722929492202868834336),(226,10469728283),(227,1085490669458759809),(229,34759827421229969580310534),(231,109412398879118454434881610),(232,9298244509316563935374),(233,1139531116342124698),(248,792729753094307879),(267,1085487920612253835),(276,75264524664632913168072911),(277,1085484072322023622),(280,17833685210871661313736710),(285,11437247068317056942099),(290,34456378341592113233592338),(291,34456525915544701768908806),(294,1094477526070542490),(301,12550733981),(303,15385107005820423782420),(327,4427475312559356477480),(328,16644513960),(356,216059672625224),(375,1040449725315760270),(379,75264524637605818181296335),(394,4722848400468722704410),(395,4665484103398464085158647520559118),(398,128657893892202),(403,1080965627274166416),(409,1139539913509396685),(413,599234011486632664189098901639),(414,995415378242396298),(423,224854087524358),(425,1292583126337929242),(433,12322888959833724805134),(438,1504246261309063238),(439,12322785372643846045710),(440,1504246261309063182),(441,1504246261309030414),(442,1504245711217672206),(454,13577366650333038239821),(466,29017319088589939268976656),(468,139099765014685),(471,1288147153386209294),(478,123709286916241),(481,1013426478418329745),(482,76473745654671269923790993),(486,8855450584058294812829),(497,2454453841690544221455374980022290),(505,981904030141407378),(507,133055739748507),(512,921139219441970303187357696050),(515,1441220608355901472),(517,265739867550523406),(519,599233709255209296722970951818),(523,139104060383445),(531,1540279456911474758),(532,1540279456911474710),(533,1540279456911376406),(534,1540278906820018198),(535,614091105937163543278098448591),(536,8670983143871089344719),(548,4427619445341766123592),(556,1117015867454570701),(562,1558296054712647754),(563,1558296054712647739),(564,1558296054712582170),(565,1558295504352788506),(567,8670951612624236003466),(573,990912328102002771),(582,1089990421198299282),(584,1058470170803527835),(586,1837521980522823709),(588,29017651170518961222123548),(597,121510733349021),(602,1121520016233332893),(604,139103053611165),(605,37480832969660159670714408),(607,68727262158939),(608,38689205287875036433350678),(609,1139543211708735664),(610,38689205310393581574504470),(611,856757874586225719177231654945),(612,856689267197407851383156326406),(613,1558304301049856011),(614,12322888959833657655343),(615,3247018808627060539418),(616,576504186167099414),(620,12987084341976316444704),(621,12987084341976316379168),(622,1288152648394162190),(624,75264561540101164989087905),(626,69521536640073127620591777),(644,8117553795113699328138),(649,128106460790951),(659,1288077325875019790),(662,1121528814205984944),(667,70729798237272470224715911),(680,1062978719373934731),(688,1085491220020125856),(689,37783101318056363772248104),(692,37480722275694266527842348),(696,1085496717980573866),(701,1121528812594897041),(705,1135039063265132714),(709,38690090848694061414940704),(731,1103515515208163498),(744,563016481458847816),(747,2434178864865358158090130040651828),(748,37481017459623294560436276),(749,1121528813467541680),(750,1139547611231781084),(751,1139544312227045589),(754,9335169527061367455956),(755,11437499272096421175318),(756,16645005533),(769,111830102944390724457275474),(770,626468388938756412872705859722),(776,936862535436583047),(790,76472638732920062094139546),(793,1013430327178821832),(794,3473536),(805,213856219643910),(806,8486466158039661658246),(807,216055242899462),(808,218254266155014),(809,213308745809960),(810,220457719136328),(811,222652312666118),(812,224851335921670),(813,224853617901608),(814,3449143),(815,3481969),(816,114856808120269011021430838),(817,3547451),(818,69520134529876093897367686),(821,1053957225595887754),(822,3481873),(823,9150666050926625685601),(824,3173083187703512645638),(825,932341891634348167),(826,576527280542253112),(827,3514653),(828,1121530463204868153),(832,213310893555784),(833,70370891841550),(834,33853944816841031007174696),(835,216057524879400),(836,3539072),(837,220455571390504),(838,117581244339748101895807014),(839,990912328437547147),(840,3186983),(843,207996898847090930422877839366),(844,3186987),(845,32038452888361113923944458),(846,32038674240282247750041606),(847,4722582681493101084686),(848,136904231100530),(849,4722830383870988599310),(850,436899747295789088),(851,3547439),(852,1990742),(853,3186995),(856,3350835),(857,3187015),(858,126447528566823),(859,93469629595694),(860,827014676888993628745944915982),(861,770065203435651097029996232726),(862,16107962497),(863,3547447),(864,8634085096041432768608),(865,3383611),(866,3416379),(867,35063091929836598069747738),(868,199565320208410),(870,1711436585998639196),(871,175930249510960),(874,3088705),(877,3547457),(878,576491542320398358),(879,3099395317538511470598),(880,3219787),(881,218258695880776),(882,842269349062525062),(883,222656742391880),(884,224306009833544),(885,2990435),(886,25995004526041467670028294),(888,6774587278111916776881606179225670),(889,3252597),(891,3318091),(893,3383631),(896,3481935),(897,3514703),(898,184170345349134),(900,3285329),(901,96768432914478),(902,93468018196519),(903,3318099),(904,186368428949510),(905,563003285842886688),(907,3449175),(909,3514711),(911,12618090910408166268998),(912,38690238400125904376971338),(913,3394610777814538125334),(915,32342381650910976496230442),(916,3514715),(919,37480131907821365445066780),(921,1288077325875019802),(923,3121505),(924,36574286156395326617550880),(925,576514084792041504),(926,3285347),(928,576509136654090295),(929,1824024375511933004),(930,114363102478407),(934,3449191),(935,3481959),(941,8929291605748087439565),(942,1630433364417462346),(944,38689205292379183065022486),(949,33853944816845430664527916),(951,38688983926947801589170246),(953,1135030266030686301),(954,100949254004974105169363023),(955,1058470171273437386),(956,3416435),(957,35063092006408789468790858),(960,2842959),(962,2596455474971368998528150712025120),(964,623996742093032377856596467912),(966,12987084341976047943712),(967,123709890977992),(968,623996742093032377856596476104),(969,132505983885488),(971,824258249289285766),(972,626472622171585121259710243024),(974,8590327840),(975,3383667),(976,68727597850716),(977,3440768),(978,9298244509318174744777),(979,38689869442725882091987023),(980,8590393376),(983,131953073455153),(1014,119857237147681),(1019,1134986279256711183),(1023,1711436585461702748),(1024,1585329197751664657),(1025,9150639005139001606187),(1028,9150593984536427307062),(1037,9150593984536695742522),(1060,76473487328187847724949713),(1078,128657893703713),(1082,129205167022126),(1089,96768433111086),(1091,100949475365906288218857546),(1092,14832836817),(1093,113813011112078),(1094,1612398074985767010),(1095,1360166255524700202),(1096,3383583),(1097,2629919),(1098,9150621011627119288416),(1099,13208413754460270542886),(1100,1288079525166710806),(1101,86447346669393527331102742),(1102,3449209),(1103,1008908577555570715),(1104,193520556769360),(1105,13872496542763753201752),(1106,1035947773545725979),(1107,10552519480646496944150),(1108,3383424),(1109,1835041),(1110,576514084792107040),(1111,576514084523606048),(1112,8855473062466563088465),(1113,4722884455657577693222),(1114,544999334170386520),(1115,8389001248),(1116,1013430323420307610),(1118,9298244509318241452204),(1119,4722911480553876881456),(1120,116562259992721),(1121,3547423),(1122,1058448728514674830),(1123,11142297321521979711530),(1124,3506304),(1125,3948013091778682159121),(1126,114363101986887),(1127,8486322025257252274310),(1128,1288079525166710798),(1129,11142315338119512449038),(1130,15033565217),(1131,76473708761179823164465352),(1132,911162559004888571988586995760),(1133,124523824041332732282142752),(1134,1094477525801844870),(1135,1013423728900579470),(1136,1396182408629731366),(1137,1771099123350495248398),(1138,2629947),(1139,176475576090666),(1140,4612122900030594367530),(1141,1139543212648366288),(1142,27506272503542194532073478),(1143,1139543212648317130),(1144,1085491219751624864),(1145,2842752),(1146,3514721),(1147,2892097),(1148,1085491219751575712),(1149,1835137),(1150,3121473),(1151,3394610777814538207261),(1152,120407060603014),(1153,102814874558598),(1154,3383643),(1155,2842939),(1156,2580767),(1157,123157785616442),(1158,134705208270977),(1159,123159933100122),(1160,12214804537),(1161,8265136760946588352608),(1162,61147003124512628533347499552801423432),(1163,3099395317540793450536),(1164,126458870636646),(1165,1139534415280070816),(1166,132503030833198),(1167,1013431426891784399),(1168,139103322218696),(1169,1139531116141191322),(1170,3481903),(1171,2629943),(1172,4612231017210124369952),(1173,32342160285471891928596494),(1174,1292581477406097430),(1175,794680),(1176,3209985700644520198170),(1177,4722830383871055749134),(1178,284757342233196325944519417870),(1179,139103053766856),(1180,3416445),(1181,3514655),(1182,1117015865104793657),(1183,1062978718233223343),(1184,842273747645841542),(1185,1139543211977187537),(1186,3416411),(1187,136355549806721),(1188,16644833409),(1189,1013423729370775712),(1190,4722929499350030319648),(1191,1040432130981970062),(1192,8929260079443331440723),(1193,1008926173768187931),(1194,842269899086766219),(1195,932347939015483531),(1196,9150670557827942449320),(1197,1035930179346415643),(1198,132505715417264),(1199,123159932780577),(1200,1040445877024571527),(1201,9150670554528803823816),(1202,8892393620597305336007),(1203,3449203),(1204,8634058125027579117706),(1205,623996742093032377855052742828),(1206,563012083009585200),(1207,623996742093032377854448730280),(1208,8634062630277010899082),(1209,563013731270197280),(1210,8486484158686758821927),(1211,1761394),(1212,3039543),(1213,576527279736946744),(1214,1179681),(1215,128105185681579),(1216,6899915548466227757198),(1217,8633918497494601515146),(1218,132506252378321),(1219,1918659564040838266886),(1220,32340684347767820887670790),(1221,11142315338119445266446),(1222,1277985),(1223,2039894),(1224,1117021357562339383),(1225,576519580135342127),(1226,1761334),(1227,828762947891413043),(1228,936862532081139847),(1229,13651153631026661179442),(1230,8633913992245169733770),(1231,16643465271),(1232,133053122240658),(1233,132505379938511),(1234,113257751429198),(1235,13208332681418425950255),(1236,1418704259755442268),(1237,129207784136843),(1238,1058466322848465038),(1239,72846488503903778604712080),(1240,129207784038539),(1241,11806492734450561318944),(1242,1139543212648317098),(1243,111834973357709642949214290),(1244,1418681715068764186),(1245,1058448728581857422),(1246,1139544862318485724),(1247,123153356161078),(1248,1499222),(1249,9298240005718076661856),(1250,2040035),(1251,1859767),(1252,1139531116342493384),(1253,1117027414004408500),(1254,16980074664),(1255,990912328639144083),(1256,3481963),(1257,139104060407989),(1258,11745468558),(1259,932341341543014539),(1260,788221204657979531),(1261,1414193508872806426),(1263,3416427),(1264,96768767647783),(1265,8855419053355559501905),(1266,1085481323139809415),(1267,1085497268072161425),(1268,4722848418613416312911),(1269,9298276038911934242894),(1270,1085491220020134095),(1271,131951059410991),(1272,708169410360348741612343779360),(1273,1094495120404332698),(1274,13577366650333239574576),(1275,9150598488137800417440),(1276,968388282987135177),(1277,9150670557827942711496),(1278,123709622509772),(1279,136904298930380),(1280,995414828620832910),(1281,118205889585269),(1282,2170472869535577772188658445910034),(1283,1914089222441615402),(1284,131957302051020),(1285,9335151511563212128460),(1286,1085491219147604166),(1288,614088989948012807706455433376),(1289,123709823721632),(1291,1058466322915647686),(1292,819734300642893839),(1293,576511335945879578),(1294,25390357139784014084825098),(1295,563003285842837578),(1296,1859799),(1297,27506161805062804009533446),(1298,139104597278893),(1299,8634067138824709456076),(1300,3209985700644520198158),(1301,175930249510944),(1302,1135037413930541228),(1303,7505387856700126030729720984199195),(1304,13356005721448725102666),(1305,1121528813870252208),(1306,12765628834750780792861),(1307,9298244509318241820880),(1308,10470162465),(1309,12765709902292852490266),(1310,114363102093451),(1311,32039412254177976394006534),(1312,986391133134340230),(1313,1139539913509298381),(1314,13577312604388730871887),(1315,12987052816778052313120),(1316,168776242905094),(1317,3408000),(1318,15033663521),(1319,1085463728604979342),(1320,1139543212648112304),(1321,576529479565672540),(1322,1855553423610380396),(1323,14020966716625668972576),(1324,76171182131347190535807180),(1325,70372704010266),(1326,576493191252230170),(1327,114363102478471),(1328,1085491219147604103),(1329,1950088878576943126),(1330,8486466158589753508040),(1331,74961702841849758124474568),(1332,7627107077052457967525339046019156),(1333,8486488679886492393677),(1334,13208413754460270772294),(1335,936862535235461255),(1336,11585037213481465954351),(1337,8486322025807343861928),(1338,71032878418060948539039944),(1339,8929282601297611768013),(1340,1558296054712582203),(1341,56831271429371022594851252093598687308),(1342,891425031574052344718489616454),(1343,27506272503543844001349638),(1344,1058466323049701515),(1345,1396163716999209010),(1346,8707921672962785788108),(1347,132503232192657),(1348,123709354016928),(1349,1747463179698798632),(1350,132506990280809),(1351,10551947485560401297437),(1352,98417969029258),(1354,1288072926284955665),(1355,1441222257086496815),(1356,8634058125577939419334),(1357,1842020077893926918),(1358,224855966539786),(1359,15090724729618744590346),(1360,26297235985448724523532298),(1361,1139534415615697111),(1362,1013430326641533073),(1363,123708816728209),(1365,66524144861216),(1366,120960976576539),(1367,70370891874326),(1368,1508769654561849426),(1369,138548935098401),(1370,1008923428546789520),(1371,2941275),(1372,284758551638698843234070356047),(1373,69521130771167260804972683),(1374,4746653365566915466453483746058440),(1375,626472924402985975673557475504),(1376,114852675792885822756905011),(1377,76171182131347190535807123),(1378,225331384385924658206408327174),(1379,27506272508047443628711954),(1380,14361747479),(1381,76473450479738995181469900),(1382,284758853980834210783664201807),(1383,8486322008206566809616),(1384,9298244509318174343337),(1385,1058466873409667279),(1386,10805797008),(1387,12416549032),(1388,30830486416546749686562822),(1389,76473745650166570851860680),(1390,9335174027361318961352),(1391,12550733953),(1392,34760233285631686878838810),(1393,128457260727661745998151750),(1394,1062978719844114637),(1395,7383693401798483610300883088785451),(1396,109412029912708484048838735),(1397,25994783138088232987738118),(1398,9335169527061367455961),(1399,2535578531972398459317549885915176),(1400,1085497266998477000),(1401,132506990485703),(1402,132506990485680),(1403,1504253408134668358),(1404,123624987840968476690931730),(1405,1378133375638200343),(1406,1085463728806281351),(1407,1085496717980950733),(1408,1630361895557636173),(1409,38690238436157450175053856),(1410,316950433453550340663233151008),(1411,76473192009122789901680778),(1412,8929066404872709161106),(1413,1139543212648243401),(1414,1855553418979311648),(1415,8929215044004330766538),(1416,1085491220020101280),(1417,1441220608356393001),(1418,8855473083357954695207),(1419,103367400792108542938767439),(1420,1842002485707882502),(1421,136354475212833),(1422,599233709292125307270466224332),(1423,626470808782878213465190285513),(1424,32038452901873012317683722),(1425,1139544862318362829),(1426,1540294300318351379),(1427,1085496717980852429),(1428,132505379938449),(1429,136903762043084),(1430,8892389116998885998797),(1431,1094495670428213395),(1432,32039854976035745423245318),(1433,17531343052985563827470346),(1434,576524531696156754),(1435,1612416766616059942),(1438,842273747646120104),(1439,132502963167313),(1440,130306826453197),(1441,986403230916870298),(1442,76473745663681218024734920),(1444,623994928667413969166757707983),(1445,8486479672687237652682),(1446,1058466323519676623),(1447,8929237562002467578061),(1448,33851841631294956146851856),(1449,921139219441970303187357958226),(1450,1139547611365736648),(1451,1103511116020621519),(1452,8929215044004330725581),(1453,1121528814205796521),(1454,986399382491603098),(1455,846849518089030855946956030024),(1456,76473708765686172778922184),(1457,68723436568618),(1458,12765561280206010277917),(1459,59485062437019035034756677438475403335),(1460,224857711607857),(1461,120409073868934),(1462,1094495119531794579),(1464,41875732783973988844894913459260096719),(1465,1085485721589465289),(1466,1139543212648243404),(1467,10551947485560669921312),(1468,9298244509318241714379),(1469,1094477525197996179),(1470,10552519480646496944142),(1471,1040445326933483655),(1472,13355924648406880313355),(1473,9335169527061703000269),(1474,12618090910408166268950),(1475,12322934001327489499150),(1476,27808651550416138681237526),(1477,544988887132012576),(1478,1117012018962530509),(1479,8486484144393913065499),(1480,9335137988668561154249),(1481,168780672630856),(1482,71031291808897980798419078),(1483,544988887400448032),(1484,1139547610023592096),(1485,2974031),(1486,70372703944730),(1487,8892375600151817486536),(1488,70730278001255868154872008),(1489,1121520016837714127),(1490,9335137992516986142927),(1491,76473745654662473696542925),(1492,68727060422688),(1493,7626800096939074717809861051875424),(1494,6899901992032109551670),(1495,213308745850927),(1496,222657211752454),(1497,13429788193594314203180),(1498,222104838873135),(1499,102816485294234),(1500,1049465718582927530),(1501,792729753027223687),(1502,4722884455657577725994),(1503,576487143736950822),(1504,932356186829086859),(1505,32039412254177976394047494),(1506,896312544523829383),(1507,120960977551507),(1508,120411087610010),(1509,614092012926716688527107997874),(1510,71032730812578761746538634),(1511,1013430876330262673),(1512,3506273),(1513,932341891634348177),(1514,8597119600884155211944),(1515,1049465169229701254),(1516,1040428282691272873),(1517,139104395853997),(1518,1040448076048335047),(1519,38689205310399632579715104),(1520,968388282986668167),(1521,1139531116342476954),(1522,1896072624640639014),(1523,1085481323207401670),(1525,13577884632461517389872),(1526,9150670557827942441133),(1527,8265082710607321956496),(1528,138550478995612),(1529,579425458483194356600140841094),(1530,14020102025498824892461),(1531,8929066404873044705419),(1532,70729023460506175280332935),(1533,8265082711149895884847),(1534,986402131404865678),(1535,111829918476942290041921591),(1536,164380478373928),(1537,1878064824006098994),(1538,4722803382066446860314),(1539,11437499272096421175334),(1540,98967791927438),(1541,6509953053),(1542,1089992620221554834),(1543,8486511180284925698087),(1544,9335146996416699236506),(1545,8302030247448095752349),(1547,8634058074443668545626),(1548,1049465171377447046),(1549,1035947225669755014),(1550,13651113095330943262770),(1551,1121528814205796553),(1552,129207784546474),(1553,113259361722383),(1554,12322906976431257542726),(1555,4722776353871411855374),(1556,1540279456911474743),(1557,927843788289327131),(1558,1080966175620202523),(1559,1008892084880891931),(1560,106390195055573522660458525),(1561,623989789920938291659305222299),(1562,12987016787981905813536),(1563,17531121683048928624328710),(1564,101716571013289),(1565,6862977020473640075402),(1566,9335169526511208620205),(1567,1139539913509036205),(1568,1080977166776803345),(1569,562999985160183840),(1570,1085495068646342832),(1571,1139543212648366256),(1572,12765583798204147130397),(1573,7600878270131204579382),(1574,8486321992267675230262),(1575,6715263404610951700495),(1576,544997681010171936),(1577,833262699832221838),(1578,1058470170803527855),(1579,788223404620783751),(1580,1085466478122492072),(1581,132503232192687),(1582,1085496717980590253),(1583,940872213068905544127873450024),(1584,7505115550093248009750285254524978),(1585,7583686688),(1586,8633913992795529773222),(1588,13577348635934797389872),(1589,13577348635934797389871),(1590,1139543212648267957),(1591,1085491220020134100),(1592,9335151512112900833489),(1593,1139547610761887925),(1594,12765628834750780792858),(1595,1414189110826254383),(1596,990912328639144093),(1597,13355929156955920621615),(1598,576523978181894170),(1599,1058466322915647630),(1600,4722911480553876947000),(1601,1013423729169260689),(1602,34760011924705551143452694),(1603,704566),(1604,76171477306278366437310632),(1605,136354474958935),(1606,136354475982937),(1607,9298212923638247186507),(1608,569514684466392652439331405958),(1609,1085491219280551951),(1610,128104850071694),(1611,8634058125027780444298),(1612,9298280541963685331113),(1613,8855364996965891448886),(1614,918845935957803149),(1615,1013428127618662560),(1616,927841582420713487),(1617,846820508149126327687409426454),(1618,175930249445408),(1619,1121528814205788361),(1620,1080994218401956011),(1621,23575750664013640577925126),(1622,128657693171867),(1623,8892375602350840471697),(1624,120406858768467),(1625,1049437680969285774),(1626,13208386729564038815782),(1627,1058466322848104590),(1628,279807396055062014500664606760),(1629,86446239720610822038487062),(1630,86446239810705904330080278),(1631,1049465170437791912),(1632,224308023345251),(1633,9298194954321929101383),(1634,111829881547431942942285874),(1635,74962293209700666021634215),(1636,4746653365566915461945481910894726),(1638,4219253764885110406635521900691482),(1639,1058466873409658961),(1640,9335137998015013798062),(1641,14462490573459618586630),(1642,8265069165717538734161),(1643,1711436585662947419),(1644,936862533691826311),(1645,1058466322848489614),(1646,9150639029324163661929),(1647,4722875442959758254112),(1648,8671005660219421343883),(1649,1062225701984066208323351543830),(1650,9298122849998177460310),(1651,576510784042172438),(1652,13355924648408021327914),(1653,981870491076845706),(1654,1058442681200779430),(1655,62871780364736984255660168),(1656,4888640139939974774716667598012592),(1657,1139547610761887961),(1658,117661100073106),(1660,9150404784419448447030),(1661,113643749955257346237980728),(1662,1085463728873414798),(1663,8080516178031825715357),(1664,8670811983992216232071),(1665,34155733450810477590773809),(1666,16322417233370934451429382),(1667,120410617364555),(1668,8080516174183870578843),(1670,2064513),(1671,1892466),(1672,1892438),(1673,1932092624492609558),(1674,8486430115490425069607),(1675,119857236893723),(1676,126449676312647),(1677,8486484121854260568154),(1678,8265123242997524987979),(1679,8633913996085943459883),(1680,2039922),(1681,1292580927314640918),(1682,70729023428980979902242951),(1683,10552375365460568571926),(1684,14362787863),(1685,9664061455),(1686,6715006686787539304462),(1687,1085495067438088337),(1688,1139534415481405600),(1689,1396163716999208998),(1690,1441222257086423072),(1691,1819518574713471015),(1692,1008919572671488015),(1693,31133049948876929757265934),(1694,747786514375139103323181146126),(1696,93469830922286),(1697,133055940403314),(1698,1824026575072108616),(1699,810745251451207825),(1700,1837537373954220104),(1701,1058470171944280203),(1702,10847144907794660253719),(1703,7708226811946787259666526789640240),(1704,1094495670428459155),(1705,1914089222441812010),(1706,37782510950181810334679046),(1707,309521583996843517607345029160),(1708,12618554794363857715222),(1709,932345739992227975),(1710,8597218666330316988586),(1711,1058466322915647623),(1712,6774904233079173723743311811403790),(1713,827014676889565655717609332750),(1714,33853944816845430664527921),(1715,213858971246598),(1717,1013428674152865937),(1718,96768768655375),(1719,8486515704233438339277),(1720,213858702778378),(1721,792729752825872427),(1722,9335137998015349260457),(1724,124524082295749764014538784),(1725,1013430876934668495),(1726,1288082823701569558),(1727,1121528813467697312),(1728,1139543212648267893),(1729,1445718706264399898),(1730,891425031574052344718489354278),(1731,1085491219214500000),(1732,2029376059480614297610),(1733,2176950012070290743302),(1734,2029376062229863129098),(1735,11806492734449621663761),(1736,9187564039926302974112),(1737,1121520016233693344),(1738,9187491980133442781341),(1739,9335174032310597722319),(1740,61479310120983581885907971940762877992),(1741,8195009592078595304595239553302568),(1742,222654258888719),(1743,11142099159290017587238),(1744,1139543212648169648),(1745,1085491220019675281),(1746,1085491220019650705),(1747,1085495068646301872),(1748,1139534415280013472),(1749,1842015682263474191),(1750,8670987648569691422859),(1751,1504246261309030447),(1752,9298167937122211668057),(1753,1625868191467806792),(1754,106390194929469433955590176),(1755,1711489362825191531),(1756,1288061931168702478),(1757,7261399777570449922909246547361830),(1758,33853944816841031007215656),(1759,33853944816850376856051752),(1760,10589007612393806233632),(1761,10551947481162623344672),(1762,234214121812410383),(1763,1085495617529675945),(1765,28110587807869520008265734),(1766,1116992773615460380),(1767,111830250545370408986271794),(1768,9298276025712023183453),(1769,9298001285247925452954),(1770,96768164479022),(1771,3288653839),(1772,238052857741344),(1773,11806492698165737947153),(1774,108202661326189092844003375),(1775,1747427995192492072),(1776,27203745788116975902408719),(1777,136905372786861),(1778,70370489188366),(1779,932341341542989959),(1780,1080977169931051089),(1781,1121528812259319953),(1782,842269349196734606),(1783,16644489273),(1784,824254950418817166),(1785,3121280),(1786,1058466323519627465),(1787,1139543212648317101),(1788,12618469225971206258775),(1789,1116992772810154000),(1790,96723215973965199523045408),(1791,200662080110598),(1792,3099395317540793491503),(1793,14315218390085811142728),(1794,123159664664662),(1795,614091105900292572028834799814),(1796,8670811988390866698375),(1797,932345739925078151),(1798,70730241049204429214081162),(1799,117580801586356887660675078),(1800,981902378725490711),(1801,27506161791550352840015878),(1802,4722884447410435317786),(1803,26296313544650701335167005),(1805,139100771680424),(1806,76169041687463665823301664),(1807,837769592356388891),(1808,1139543212647948381),(1809,33853022367048455967801360),(1810,15827824379233628250182),(1811,1085481323140030609),(1812,1504317179809054790),(1813,1085468127255675049),(1814,12765664862997775466522),(1815,13208332681419566997542),(1816,15717659162145441464860687),(1817,9298240005716868702286),(1818,1117005969499996217),(1819,1842003587367272488),(1820,9335169515515353694236),(1821,8892393614000302391425),(1822,1135039612953886896),(1823,1966209),(1824,9150638968851158327395),(1825,132503030800430),(1826,856725236208822016331158773818),(1827,2454461274770835405505767825530886),(1828,15052930516600733884422),(1829,108203104088588605979025455),(1830,2031745),(1831,1139540462862172328),(1832,15975673097583686279194),(1833,8855491099955487432747),(1834,86447494243346117275418638),(1835,307042983687456023622700843014),(1836,70730204164734479723012267),(1837,79171347423311),(1838,9298239962829606887517),(1839,13824811023),(1840,940910601334199779887437021270),(1841,986402131403825167),(1842,34759975017706603835293718),(1844,7342831510231565776160249026019375),(1845,1135026965348057115),(1846,123157517180982),(1848,12281905238),(1849,1058470170803527819),(1852,981886977240703003),(1853,981886983817609243),(1854,1035937327380496551),(1855,71032730817082911062605962),(1856,1499250),(1858,128650578813027),(1859,8855139796093801996316),(1860,172627285393437),(1861,172634801659954),(1862,70729023460506727251017897),(1863,9150666047630171045977),(1864,8633913992243559088167),(1868,1058466873409659027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536570,get4 s2536570 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536570 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104018c01f0709 0x2aec1f5800b00ee 0xb445328abf0836 0x186c29985970bde) (w 0xac413285ed003a 0x15dc0a2890d038e 0x1af46f58e3b0af2 0x343400d802d1292)) (q (w 0xee41db86bc803b 0xbc49b402d8036 0xbe35e89491a1a 0x26d2047c62f1a19) (w 0xd5c27d83410362 0xaa453285eb1576 0x5142f6808f194e 0xbc55f82230442))) (q (q (w 0x37ac016801d1a1a 0x17bc4a4801b0d7a 0x2241c2402f9292 0x1f52047c5a115e6) (w 0x34842f88d29190a 0xb4c23f87d31c9a 0x2241c1831905d2 0x15b454c830b1b4e)) (q (w 0x2e4447c808f0966 0x7401789210942 0x38fc686801b005a 0x761858a988037) (w 0xb640e88c31a4d 0xbe00d86491061 0x2c5c2aa8ae30e31 0x22627982dd159a)))) (q (q (q (w 0x135c37183930f75 0xa5463a846b07fe 0x1bcc0a282550802 0x1f2c3b482210436) (w 0x33a40c981970ad6 0x1ca44ef8779184a 0x14143a8874b0e06 0x25243008d0d0c3a)) (q (w 0xbc19086bd0b0a 0x90457040b589e6 0x64c72b41b187be 0x1b2467441b58336) (w 0xc8430e81b1036a 0x259c20485ae838f 0x33a41ea875f0e4e 0x39c32581b50d02))) (q (q (w 0xb5c17081c701d2 0x1614686861d016a 0x2d6279802f0d7a 0x11845a984090ef5) (w 0x71e2a2875f12ce 0x3a6074819b0535 0x1192073c0e70361 0x1ba41ea846b038e)) (q (w 0x3a407386590f0e 0x141c282801905ae 0x1d8c331874d0e52 0x2d42a287650ebe) (w 0x16842ce851d0a6a 0x381459583430aee 0x343430e84f30112 0x252430086bd0872))))) (q (q (q (q (w 0x243c350802f0642 0x2e9c5d040899292 0x377462740b5926e 0x1d7c353874d11a6) (w 0x87c3e58e690eca 0xa4c01786bd044a 0xc7448c8d4309e6 0x64c34340e783fa)) (q (w 0x29f42a381730eaa 0x1d3c4e885050a16 0x954694842b0e32 0x18042f880e7028a) (w 0x350c27986bd0b0a 0xbc48c82dd063a 0xbe44a484531c0a 0x307c2aa85790872))) (q (q (w 0x2242f580b512ba 0x252400d8d0d063a 0x23aa044c9190d7a 0x252468680890c2e) (w 0x2d6c56f40898d7a 0x2524686856d01cf 0x39c4a440e98d7a 0x2b3435040e78d7a)) (q (w 0xbc4a48439121e 0x18bc58e41739c0a 0x15dc595801b0bd6 0xb344a48d0d0d7a) (w 0x15dc5958173016a 0x3a418e80e70aaa 0x343448c80891216 0x17b435e89490036)))) (q (q (q (w 0x17ac4a440899292 0x39e32487ba816b 0x33ca02fc02f00be 0x1af468688890b32) (w 0x243a074c0891292 0xf1448c8d43126a 0x2524686852d0bba 0x6c61c4802f0d7a)) (q (w 0x5cc0ebc5ed1231 0x34341df8b75063a 0x113470281b10aaa 0x222407489491652) (w 0x289c04486bd0872 0x2ca41df840d16ea 0x222435e801b1a1a 0x230c26e41738112))) (q (q (w 0x171427985af0efa 0x18c418e83cf01a2 0x2fbc57f84751686 0x2d146a183cb06be) (w 0x343435e801b156a 0x2e6c2a541b19292 0x13cc190819706e2 0x34344858cd1063a)) (q (w 0x7d60ec802f0d7a 0x12ec11985fd1cd9 0x152c2a285b10322 0xdc437e89df0ef2) (w 0x311c18e84f30642 0x5142e2861902de 0x7d415482ad0c62 0x6c448789351c0a)))))) (q (q (q (q (q (w 0x350c296891909f6 0xf2c5a2834306be 0x18740748173156a 0x252421c801b1a1a) (w 0xe2401786bd0b0a 0x3a6044830f1112 0x10e42aa8acd03ad 0xc742268e05005e)) (q (w 0xefc5ba8a27121e 0x17ac6a1801b1112 0x1af40448b29081a 0x2ca420b8d0d1292) (w 0xbe35e8d0d0112 0x51202fc0e900be 0x343410d821f18e6 0x2c8a074c6bd1292))) (q (q (w 0xd7c074859f0c32 0x17c3e5802f0796 0x1af40448889061e 0xbe00d8d0d1292) (w 0x393401783bb13fd 0x170c4e38bca80bf 0x3a60df829a8113 0x2e0a0b9c4a11639)) (q (w 0x27fc72641b18966 0x3a143ec41d7805e 0x12cc02f8ba683eb 0xbc72681d71a1a) (w 0x17e00d87d0805f 0x13aa017c02f1c7d 0x2ac20ebc4b7026e 0xc3e1ec877509e6)))) (q (q (q (w 0xf641b6878108c9 0x23143e5433185ba 0xe4e47c8da886bf 0x261463786290b39) (w 0x289a20bc5e10c26 0x1f2a226c5770ada 0x2d6c71d445398b6 0x1534565835506ae)) (q (w 0x11ce4a4801b1a1a 0x192a26bc5ef1c09 0x30941b882e1006a 0x11fc3bf84e70712) (w 0x11ac232809d038e 0x259c38187290b6a 0x13cc2a2875f0ec6 0x11aa0e3c3210c02))) (q (q (w 0x2c7a26ec505156e 0x14b6250892109c6 0xc64068870506e1 0x203a2eec47517c6) (w 0x1eb40e385ed151e 0x307c65785550be2 0xbc30e89210a66 0x230c68684b7095e)) (q (w 0x34841ec84650e56 0x11fc1908e3f1c9a 0x32ba0e3c4e3024a 0x71c3dc89210a66) (w 0x38fc036805d0f96 0x71e68684af1c9a 0x1c5c23581190859 0x1dd437e86ff128a))))) (q (q (q (q (w 0x1ef22f9c32105ba 0x1ee41ec85f30bda 0x139c1c483c700ba 0x3934690802f038e) (w 0x2d544de41c79c7e 0xf041e3805d0f7e 0x1efa35ec4e70776 0x176c49046c98a5a)) (q (w 0x1743e586c90442 0x34340e386bd00da 0x34842d3802f0036 0x34341c98e3f1c9a) (w 0x2b2a0e3ce3f005e 0xcc46a145db938a 0x176c18e83210bd6 0xe241ae85ed1232))) (q (q (w 0x243c726801b1a1a 0x350a198c47f1c7e 0x147418e85eb1572 0x28cc2d18da11232) (w 0x3934686847f0662 0xcc671f8221121e 0x350c1ec84f309b9 0xaa448580b501ca)) (q (w 0xc7416e81450642 0x246428e85350af2 0x28cc2d185a11b42 0x2d67268e3f1a1a) (w 0xc742f983d90d41 0x17842f689bd1232 0xcc405a83891652 0x1743e580e70442)))) (q (q (q (w 0x34340e3890f00da 0x393205ace4d1c7e 0x1eda0e3c0b509ae 0x1f2a198c05d0bde) (w 0x1b42998331195e 0xcc21aec4af1242 0x71c1ae84e7078e 0x38fc0178d0d016a)) (q (w 0x314c0a240b59c9a 0x16542cc861b04c6 0x2b743e585e10af2 0xeec1e08c93130a) (w 0x71e02a84a109ce 0x16542f086791a65 0xe241e28b290d76 0xaa469243318186))) (q (q (w 0x368429a8bd7028a 0x51c16e83310b46 0x7e473689191c0a 0x17c42f685ef13aa) (w 0x174073822100aa 0x2d40e3806d0f96 0x38fc686802f1c9a 0xd7629985a28663)) (q (w 0xcc425289371652 0x1743e580e70442 0x343405a81c700da 0x2d67268e3f005e) (w 0x39e68684a111f5 0xc5a0e3c31906e9 0x4e415787d31a76 0xf9c2f882811a52))))))) (q (q (q (q (q (q (w 0x2b742ca844d0c36 0xf1c09285e10bda 0x31bc1c483bb0782 0x23ec69084e709d6) (w 0xbc00d8d0d01ce 0x6e05a8e4d1c7e 0x19fc4de87010d71 0x31bc29383890bc2)) (q (w 0x2144421880f09ce 0x17c400d80b51232 0x393471f8d0d005e 0x17c405a83ae81cf) (w 0xc8418e43179c9a 0xe2427388eb121e 0x19fc380836306ea 0xbc68682dd062e))) (q (q (w 0x38fc29a801b016a 0x17b43e980e71c9a 0x39e72685ef1c9a 0x358448784af1889) (w 0x48433f870106e2 0x168c6238d290712 0x17c429a80b50306 0x6c07385ef0bda)) (q (w 0x2d66868e3f1c9a 0xc742ce8389061d 0x350c702891908e6 0x171420b8629121e) (w 0x17b427d80b50c36 0x39c2f785350bd6 0xbc71f8e4d0036 0xe4c47d401b9a1a)))) (q (q (q (w 0xbc686801b024a 0x88c09c401b9c7e 0x39e1598138816b 0x261429980b50b45) (w 0x393425784b71242 0xbc71f88fb0726 0xf1c07340b59a1a 0x186a05ac0b509ce)) (q (w 0x60e2f180e784c6 0x186a111c595028a 0xd4c468430f95ae 0xe241b8431781ca) (w 0x11fc380831d89ce 0xc8408f892b0cfe 0xebe638861a8663 0xf162f184e704c6))) (q (q (w 0xf14490853301cd 0x38fc47d8e4d0bc6 0x5121e2cd0d005e 0x23ec1c983c5016a) (w 0xbc6868e3f0036 0x22a4586401b80be 0x17e02d811e805f 0x34f441089331009)) (q (w 0xf1602a8682816b 0x105e4138c851039 0x345c45389090535 0xb4c694898d082e) (w 0x1f4c66881ed070a 0x26d40c681450552 0x11fc25c8bdb0682 0x18c418c8abb06ae))))) (q (q (q (q (w 0x14d4309859714ca 0x27142f885eb0a66 0x1f5a20bc5ef157e 0x113609281311236) (w 0x39e2f1841701cd 0xa943e581951975 0x28f446782511bd6 0xd040028009028a)) (q (w 0x11ce2f585f10706 0x11ca26bc3d90859 0x6c694844d078a 0x2afc72c85790be2) (w 0x23ac2ce85770bde 0x39e2f680e7082e 0x1ec21e2cca715b9 0xe1402a80770a4e))) (q (q (w 0x24ec3ce820702fa 0x1f2c3d188c90e2e 0x106c2cb83cf1aba 0x9940db861b149a) (w 0x51415482630562 0x1f4c2b68ba50036 0x5f62bc85e10192 0x99400583eb0835)) (q (w 0x3240be8145082f 0xb4449b83370bc2 0xf142bc85f114ca 0x5120bec5ef14d6) (w 0x3262bc862b0192 0x106e2368cad0161 0x5f429981830191 0x17bc0738a6b078a)))) (q (q (q (w 0x22a436840c98bda 0x5f62bc822281cf 0xee446a83890e75 0x26fa0c1c01b076a) (w 0xacc56e8d1718fa 0x5144e6881f10c6 0x6c0be85eb0306 0xed41d583b10c02)) (q (w 0x6c15e417d8192 0x88e00d87a88307 0x178430d83c58502 0x23540be85351346) (w 0x5f606483b9076a 0x35743e5873b17f5 0xe2407381b3057e 0x213a073c59b076a))) (q (q (w 0x20720d9c81f0e46 0x345c016444d9a4e 0x6cc26d84c50e7e 0x39c2a683191a52) (w 0x17c42f7859515ba 0xaa42f5861b09f6 0xe2400d82630562 0xed446a83ab0762)) (q (w 0xb60a185e30772 0x5f2073c8a70899 0xb606485ed005a 0xee41da88d50445) (w 0x11fc6cb83af0502 0x2a12016c0c9005a 0x1f42064c54d06aa 0x197c31a417d805a)))))) (q (q (q (q (q (w 0x12e025833c8367 0x236219ec1870a75 0xeae31a802f0cbe 0xba1d7c71b0859) (w 0x300c525444d8412 0x11ac2658e1288db 0xb544a2848b0912 0x1dbc52589e905be)) (q (w 0x10b216ac3d90642 0x11ce235812306d6 0x11f2262c3b90b41 0x281c31a44dd866a) (w 0x165624284d88aef 0xbd22ccc5310b45 0x274431a42f5804a 0x178e4548a548bb7))) (q (q (w 0x2f722f9c5570c72 0x23041c18385065e 0x186e05782508c27 0xaf2314c3a309b5) (w 0xdec28d462b8db6 0x26d21bdc1f90b46 0xc1c17a46398356 0x5842cc81f90a36)) (q (w 0x9ac6c242f58a62 0x197e38188c8860f 0x11aa2bbc3210aed 0x20441ec86798642) (w 0x2ffa33fc80b100e 0x30c61485e70c0e 0x259c38b872b0d7e 0x189a350c3d90e4a)))) (q (q (q (w 0x4943ce46b99be6 0x76165801c8d77 0xd5e53283571579 0x26c1fe80390dbd) (w 0x1ca46028b6514f2 0x232449d811f001e 0x22b418080d7155e 0x64c4c346bd8e76)) (q (w 0x47c14d8037001e 0x1b14464893b155e 0x10fc37446c99496 0x7b41c246f38876) (w 0x1bf61748a510762 0x1bfe31d84970e75 0xb74382cd131191 0x1c662e38a528e2b))) (q (q (w 0x2a2a391c56d127d 0xafc15e820d0422 0x1c9e09482bc8e4b 0x292a13dc27b0549) (w 0x4a445b474b8036 0x176e2ed854a8ea3 0x10aa3aac1290fe5 0x20a23afc71f1c22)) (q (w 0x39441247638512 0xd44342476590aa 0x16e42f484768eeb 0x18bc51645b98bd6) (w 0x298c34445e983aa 0x1dee2e385b08bd7 0x1df609f857912b1 0x29723c0ca730f95))))) (q (q (q (q (w 0x8240f14787847a 0x1fae10f8bd883c7 0xfc42dc81090111 0x2dd40be408981ee) (w 0x179c49382bc8ffb 0x8a62b78228904f 0x377a440c1190531 0x220455786dd1ace)) (q (w 0x6c34486630462 0xce40d685528463 0x229e00d879c9103 0x22ee00d81750579) (w 0x268c49b8b571379 0xcd46d648d38762 0xf261e683c891b3 0xf366d0818711d5))) (q (q (w 0x6ac0fb817b1189 0x2ae02380aa82f7 0x2a120fbc06d06e9 0x15b46d083bf098a) (w 0x30c6918526877f 0x23e65f287a2898b 0x9247158c5903e5 0x23ee1ca896c83e7)) (q (w 0x20d44198cc51059 0x217241cc82f1072 0x23f466b46c18d82 0x32c421448fd857e) (w 0x242e3d18717115a 0x135a486c20913e9 0xd6c64e44d785ba 0x246c5d18b9886b7)))) (q (q (q (w 0x6ce0d98592921f 0x215c48ccc1d10a5 0x249e00d88c890af 0x215e2d983d910ad) (w 0x2182495cca3105d 0x235249acde919aa 0x2632045c1250116 0x6ac2a7493f855e)) (q (w 0xfd620983f49293 0x12d2209c19511a1 0x25762588137077a 0x13ac27684550785) (w 0x4dc1e1caa712ba 0x86610c87ca92bb 0x139a4b6c02b12d1 0x17c43c443098612))) (q (q (w 0x6ba4eeca61137f 0x253c0d749f5800a 0x3a340a241af8092 0x5ac73e8a6e929f) (w 0x13b45c8892082d7 0x246e1da891b1a62 0x281e23385ab19ad 0x1b144a289390532)) (q (w 0x121446880e50cf6 0x285603c8384941f 0x3422516c4a916b1 0x371c6224a338542) (w 0x12844fe8c6e947b 0x15fe156857e94a7 0x2f8a52ac44109b1 0x168a531c2cd07ce)))))))) (q (q (q (q (q (q (q (w 0x1dc4f24a6f8a6a 0x2a2e1048e52950b 0x15c2549c2cf1659 0x18ec61841a7834e) (w 0x12a62548b828ae3 0x18a2323c6471a69 0x18ec2ca46298c8a 0x76188801c8b2b)) (q (w 0x2c0a042c6410109 0xd843ad4aa98c76 0x1d6e3228d7886c3 0x1812558c0091c19) (w 0x190c6c746058012 0x10be1da842e956b 0x4ca4b1c2cb12c5 0x17d404441338252))) (q (q (w 0x209e31e88268113 0x15f20d7c043035d 0x18dc582457d8afe 0x22fe31f88be8aff) (w 0x105a047c3b9011d 0x10743af426784ce 0xbd610f82f4882f 0x23f21e4c2cd0791)) (q (w 0x6c15f475f8c92 0x162e324858a91fb 0x1ea2324c6491299 0x24dc2ee46438c86) (w 0x224436888fc8bbb 0x1804042494d8242 0x2ade31f8c80810b 0x1ae238cc6370e31)))) (q (q (q (w 0x93c044463d8c7a 0x6be00281ae8113 0xf22127c64519bd 0x137c42443c9859e) (w 0x1ae645c898c8c8b 0x170a424c1d50b01 0x1f40af45b98b72 0x170e0fe8d6c82bf)) (q (w 0x38a2529c3e714a5 0x2dd45134ab98632 0x34c458883bb081a 0x2aee68b8e788777) (w 0x1f220aec15d0f95 0x358a55ec7e30dfe 0xb740e34abf8cbe 0x2b3610387aa838f))) (q (q (w 0x23e256fc8d50f3a 0x23e642e88630d82 0x11b43bc885712a1 0x986130814490af) (w 0x3242d0897f0b39 0x20624a8cc210ade 0x19e24bfc82f01ca 0x39ec08f467981ca)) (q (w 0x22bc3eb4ae196fa 0x1c004808095c7 0x6560ca811e8103 0x1cea579cc8f10b5) (w 0x91a097c12f072e 0x22545d5424784ae 0x251e4a3886110ca 0x21f23b1c7631009))))) (q (q (q (q (w 0x1af2581c8130512 0x254456546bd890e 0x2c36127887c960b 0x47a588c2891455) (w 0x8543ce4b179b82 0x20bc242883c9657 0x2ce616e8426965b 0x11f259dc2070f71)) (q (w 0x139a5a2c479181a 0xa725a3c9fb089e 0xf6411e846b120e 0x2d56061880e920f) (w 0x2d5e20a8889173d 0x1bc2537c21f14dd 0x312c5aa46f1868e 0x2d6621484271852))) (q (q (w 0x35225adc7af0f39 0x2d9626c878d071e 0x189c52b81c30ca5 0xafe15f82bd02ea) (w 0xa6414b803b1641 0x41e18081069643 0x1262180c0f51171 0xf1c1e4449986a2)) (q (w 0x327c4fe83b7077a 0xbdc31943c9954e 0x2dbe25b8a388c67 0x26ce40889b310ed) (w 0x148c2908cb910ed 0x2df62c985910a3e 0xdc2479c8f318e9 0x345c73d4b838642)))) (q (q (q (w 0x201c54a87b09723 0x2abc46480c31276 0x2e7e0cb8b9c9737 0x1f2a5d0cbd90f95) (w 0x13d459a4ba59be2 0x2eae09687b8974f 0x1f2a5e5ce1f1015 0x87c6ba4bd7992a)) (q (w 0x1f040968dd897b3 0x2c0a5eec01b13de 0xaf600d82bd0c8e 0x1fd2323c17b0f95) (w 0x8242c84be58252 0x2a4e54989fc97d3 0x21925b3cb670a09 0x1252586c83b161a))) (q (q (w 0x2fbe26d88a1087e 0xa1c5d78d9f0ca5 0x2f411d4bff8506 0x115c2f68a748477) (w 0xd342a2445588aa 0x5c42834457868a 0xb3c1144a7582f2 0xb444d1835c8453)) (q (w 0x254657f89509807 0x303641184f31041 0x22ba60acc4d1021 0x24c44064c1d8882) (w 0x30c60cb88c6983f 0xb42625c4a916e9 0x154a5a6cb4d1bea 0x7b43e54c4d9442)))))) (q (q (q (q (q (w 0xa6e4d4829a989f 0xdd2295c7590a55 0xf3411349a98e06 0x1f43e542279b42) (w 0x316646e810898a7 0x2cc601e83451661 0x2b962b68ae51595 0x33a401d82e10dbd)) (q (w 0x115c17d83df07aa 0x27a42798c7506ea 0x274438083211706 0x2e0e46487290c6a) (w 0x1d423aec3190eb9 0x4b43e04c5b83fa 0xf6435084668f83 0x319e66381f88d43))) (q (q (w 0x11aa446c51d1119 0x3822638c3d901ca 0x98c4c04c7380fa 0x1f645de87da9303) (w 0x9fc01483870632 0x379c0c6801b0492 0x59463985fb00fa 0xa8c014827e9903)) (q (w 0x1f42fb8b45070e 0x9fa151c1651bce 0x2ef43ec4c85853e 0x33641c4859319ba) (w 0x1f744548771190a 0x6c6408145043e 0x7f46f381a3031a 0x31cc2fd807d03f2)))) (q (q (q (w 0xc643ef81650be2 0x1f40b289810546 0x28e43ce42a38bee 0xfd4089498181ea) (w 0x235451c84a308ee 0x2d1419788a7024a 0xfd62fb801b1302 0x2abc08f80611535)) (q (w 0xe2451c87ad17de 0x297c06880f50f76 0x1edc0068b4514c2 0x155454685068f5b) (w 0xc645de854503b6 0x1f0c3de84f30f5a 0xfd40fe89ef040e 0x1d3c49388f51276))) (q (q (w 0x1f2c2fd863513a2 0xfd62fb801b0546 0x4b44c0c2071bb1 0x6c34483f50f7e) (w 0x2d6a1fac2a30f96 0x23d408f805b0f5a 0x1f2c00d89271276 0x2d1407a8a3901a2)) (q (w 0x17dc15183f5066a 0x2d1427d84908547 0xfd62fb83350bf6 0x6c4558c8b15c5) (w 0x12461db83890fa6 0xecc1dc83ad15b6 0xeb61d983f5126e 0x1f7a3d6c0d51579))))) (q (q (q (q (w 0x1f6c3ee87e3039e 0x1f6400d863513a2 0xe241dc87ad0632 0x382a0e7c5f70bf6) (w 0x2fa42a387cb031a 0x218c430885f0d82 0x1eb62fd801b1386 0x27443d688ab039d)) (q (w 0x6c45487710c6a 0x17dc1c483b9076e 0x12ac526873a839f 0xeb43d681cf08fe) (w 0x22a431a877113a2 0xe241dc83b3076e 0x73e2fb83f50036 0x128c274848d08ed))) (q (q (w 0x17dc09280f51156 0xeb615181cf131a 0x1f72018c0770061 0x12363e583b398c6) (w 0xbc1408b3d04fd 0x336410e81fd09d3 0x12340b281f91bda 0x2772246c0770036)) (q (w 0xfd42fd848d150a 0x12361d682a3039e 0x351a3d6cc630f95 0x31843d681f91bda) (w 0x1de403b822f0492 0x218e00d85fb1496 0x9fc0fc821d0521 0xac01488631306)))) (q (q (q (w 0x17dc03b85f1070a 0xa4454289be8523 0xfd42fd80f5168a 0xeb415181cf0bee) (w 0x29ac09d80528523 0xc601885fb00ee 0xfd41d6879110c5 0xbb419789610bee)) (q (w 0xa8c03b81cf14be 0x9fc2f88005000e 0x4ee01482810056 0x2ef4146828b1311) (w 0x211c439887d164a 0x1021d6c87b10d6 0xeb2020c9fb150e 0x232438d81d90f5a))) (q (q (w 0x1f2c14f8de6875b 0x14c0928041075a 0x9fc124813b055e 0xac00f80290be2) (w 0x3400d82d305da 0xcbc4b083f50bee 0x1dc0e7828114be 0xe1400280070546)) (q (w 0x1dc0e78a5f0632 0x10600280070546 0x73c24682910061 0x1ea2018c007000a) (w 0xabc00d8041149a 0x4943d440538062 0x10400d80531a62 0xa8c0188007039e))))))) (q (q (q (q (q (q (w 0x2b5a018c007000a 0xbb45f38341034e 0xc465f80050596 0x17ec0c485f709f6) (w 0x1042f8853a8083 0x2f72020c5fb0312 0x6342a785550b1e 0x154353877103ca)) (q (w 0xe1454c86891152 0xbb418887cb0f5e 0x14e419e815f0596 0x13ec00d85f10a76) (w 0x1ef2029c51d0bee 0x264001413b9302 0x132c2d7842904b2 0xf64662844109e6))) (q (q (w 0x1ee43e287bb0f7e 0x4ec4c087b70f86 0x1c6c46a801b04d2 0x1de434488c90e52) (w 0x1f2c09dc01b1496 0x14f40c38c9519e2 0x17dc149800d192e 0x142fd80530be2)) (q (w 0xed409d41898062 0x1f401287cb1c0e 0x17dc149800d0312 0xc42fd80530be2) (w 0x626103879c8277 0x373c3e341cf8f6e 0x1f0c103c7b90f8a 0x1a2452587791302)))) (q (q (q (w 0x2a2409281cf839e 0x9fc1178b3d147a 0x61401080230b2e 0x6c1da8227070a) (w 0x14c0d38b270be2 0x17ec27d80310082 0x4ec63987cb0bee 0x1f2c00d8ade830b)) (q (w 0x6160c2813b18e6 0xa460028a911369 0x49404583b51511 0x61c1178291039e) (w 0xa429e82d104fe 0xbb4012802b003e 0x69c3e58051030a 0x17c409d8c73164e))) (q (q (w 0xc4002801b00a6 0x1042fb85fb09f6 0x36545d184ea803f 0x1b6c15d4025896a) (w 0x6c4f7802b8d12 0x68c19340418502 0x1f40b28de703f2 0x292a020c0410f96)) (q (w 0xa4642405190ae 0x5946f38c7312d2 0x104018800500fa 0x1ef466287be80a7) (w 0x6c6ec8bab025a 0x1de434487af0fa6 0x17ec00d80531496 0x22e2fb87df0062))))) (q (q (q (q (w 0x14010802912d1 0x9fc011896c8277 0x14045822f0276 0x1f02045c0410062) (w 0x6342a7855517d2 0x5ac5df83890f3a 0x13ec13f814702c6 0x1dc43d787cb0bee)) (q (w 0x160a09dc01b1152 0x6c548879d127e 0x14c04587af000a 0x58e2fb85fb09f6) (w 0x223a0b5c01b17d5 0xe240b5854f031a 0x4ec0108029070a 0x1a9c3b8808b02c6))) (q (q (w 0x1f2c3d786891152 0x13ec00d804100a6 0x338a020c5f70bf6 0x1eea029c8c9115e) (w 0x1a241c488af1302 0x6c02083b511aa 0x6c5fd879c8117 0x11044c087c48277)) (q (w 0x2354344808b0276 0x22e00d8041076a 0x1a2404589810f6d 0x1041da88d50036) (w 0x25f4453408b8be2 0x1f2c04585a303fa 0x2de2045c041003e 0x235453083b51236)))) (q (q (q (w 0x6c274413b824a 0x7f46f381a302c7 0xa40b281f9043e 0x1f4018800512d2) (w 0x1040458c730276 0x106248801f803e 0xe92045c8ab0765 0x228c16d834d0b92)) (q (w 0x1c7c10488bf18d6 0x1f543e987df0fba 0x249c38d80830fc2 0x134c454878b0ee2) (w 0xc43ec801f0116 0xe9209dc3650036 0x82445f8c6b069a 0x1f4c3ee8443087a))) (q (q (w 0x20c3ec813b0fc2 0x6c1b288a90ee2 0x1f2c00f808b09a6 0x2804276408b8bee) (w 0x4ee09288ab11e2 0x27dc71681370389 0x1dc53089e50632 0x1f4c01887d5003e)) (q (w 0xd2c2408e2282d7 0x1c7c45788ad05b6 0x4ec0b58c8d0fae 0x1f7c493871b0e52) (w 0xd943ea87d30fb2 0x7c03b80830036 0x10404585850062 0x58a020c5fb0bee)))))) (q (q (q (q (q (w 0x7e40fe8ded1156 0x144b480291be2 0x1040b28d010062 0x299a014c01f00ee) (w 0xedc72c8357059e 0x379c0028c970052 0x59468085fb03f2 0xc400f80770082)) (q (w 0x2ea43f1401f8be2 0xc651587e28053 0x9609280251319 0x2142020c0211331) (w 0x17dc12940839886 0x1429b408b84fe 0x1403d86648277 0x5ae5f8810882c7))) (q (q (w 0x61610483ab1715 0x1ea44568607097d 0xb4c02a84c4830f 0xaec2c38622838b) (w 0xa2c1468c5e839f 0xa4610a87be84a7 0x2e9a151c2150f55 0x195c51187470b9a)) (q (w 0x20c2176c3230642 0x1cea193c85f11e6 0x359a19ec63b090a 0x166090811d00b2) (w 0x1ce21a6c1370791 0xeb62c385891aae 0x15c21e4c1ab0b05 0x36443c743f58882)))) (q (q (q (w 0x39fa246cd7f093e 0x12b406a449191b2 0x2abc04d846a893f 0x1316464872901be) (w 0x41a113cbdb044d 0x87c1bd41078cee 0x23121bdc53102c2 0x3172013c0270042)) (q (w 0x24246dc44cb8a2e 0xe5437f44e99d12 0x14c626189bc8a2f 0x11ce1ed80bb08e5) (w 0x25a229bcaf70de5 0x1ea229cc387009a 0x14ee5b485f304ba 0x22b22b8c2890f51))) (q (q (w 0x4f46a286e7088a 0x2ad410683a1073a 0xe7645486d1080e 0x59e0b281670109) (w 0xe860fc85130709 0xcd4178807d070d 0xe861d085a28a27 0x14b2175c2eb17cd)) (q (w 0x7b41858c6f070a 0x36844da88eb1616 0x165c6ae41ed859a 0x7b42f889fa8a5b) (w 0x48a2c1c4fb0ada 0xc64517459781ca 0x74c25683cf08f2 0xc646db84788b9b))))) (q (q (q (q (w 0xf5c2da45f79462 0x1da432586e30472 0x161c2b584bb0ece 0xe400981c302ee) (w 0x32d40f48bbf05fe 0x18d43a786890d4e 0x176c1a48a4b0ef2 0x10c43e8423989e6)) (q (w 0x1d3c3a28a6c87af 0x1f44080863f0c6a 0x10c622887e10896 0x15542e386370bc5) (w 0x1f8446b89fb0fc6 0x7f40ed88828b0f 0x6fc0a382fb16fa 0x141c5368545031a))) (q (q (w 0x1d3c4e88b670bb6 0x172c2e483190ee2 0x22d421888a90c6a 0x161c3ee863f0a3e) (w 0x1f642fa87df09e6 0x1f842278439083a 0x4044fe834308a2 0x17e43ed844b0fa2)) (q (w 0x112c3e8810107ae 0x1f8c2e388b487af 0x17d43f087df16c2 0x1f64225844f0872) (w 0x15bc5a3443188a2 0x10c43ee898512c6 0x17e422589fd08a2 0x15be4ce87ca8863)))) (q (q (q (w 0x1aea2c3c5c70be5 0x191437484ed16d2 0x29b43f182d71242 0x1d3412e85c70b92) (w 0x10e43d1897b116a 0xf5c4fe8343089e 0x1f843ee851f0c7e 0x17d43ef84f308a2)) (q (w 0x10c43ed85f90fb2 0x11442fc879884bb 0x976225825d130a 0x18dc2fe8def0ce9) (w 0x97421c87e10fc6 0x9743f18a0308a2 0x32212ec4510fc2 0x11fc2b04343876a))) (q (q (w 0x37bc5158625024a 0x1b6c3ca87e10c6e 0x1f8c31b86891152 0x1f843f18a030fc2) (w 0x118c1b843d78bfa 0xf5e2f783d68863 0x27a2225c65f1849 0x25143a5444f8036)) (q (w 0x1f4458f87db146a 0x1f54490847f130a 0x12dc3e485f50942 0x178e1eb825d18de) (w 0x7f43e580d911c5 0x29440f68055031a 0x381c1c2856d0a9e 0x1f242f785e305d2))))))))) (q (q (q (q (q (q (q (q (w 0x248425084b70faa 0xe4c092898518de 0x17d427d825d07ae 0x1f2415787ce83db) (w 0x1f6c19880d901ca 0xe4c09287d51596 0x17416785f509f6 0x1f4427383c70f56)) (q (w 0xf5c0f684af13da 0xf9c2ee433184ba 0xe4c092805d0662 0x27b43e88389059a) (w 0x12bc27383c70f56 0x7b612e83d703da 0x7b2198cbd90289 0xd345b741ed8bf2))) (q (q (w 0x60c092898d09d6 0x1b6c67d85c70fc6 0x9743d18689113a 0x1f842fa87df0036) (w 0x107464385ef133e 0x7b43ee85f90fb2 0x97625b84ea83db 0x22da1ebc125131a)) (q (w 0x19c2257c215025a 0xae42c945e38482 0x9c3e545f38c1a 0x301c4f08296804f) (w 0x17d611e86bf0cc6 0x18de24084830d01 0xa5a31dcc570f95 0x18fe11e8c0703b6)))) (q (q (q (w 0x8f43c38aad08d9 0x197e46787ca8c8b 0x19963d8805d100d 0x19de3e2805d1075) (w 0x12d2320c6410f19 0x1582258c4b1130a 0xe4a25ac3931546 0xeee250891b0776)) (q (w 0x158611f82331311 0x1aee32587531b09 0x11da39cc1ed0fa5 0xed41c147458942) (w 0x1aa635487de8ed3 0x14f418583b11c0d 0xec649887388617 0xa6229ec0c30e71))) (q (q (w 0x1b42cb4739846e 0x16de2db86308b2f 0x30223ccc3591419 0x6ae0d58bb702f6) (w 0x1e723d4cb7b0fbd 0x2b023cec01b17ca 0x22a452d8a1b0f2a 0x158c6a747af8036)) (q (w 0x6c15d828b051a 0x1f2a2b1c6e916d2 0x1b40ca41098212 0x29bc3e541958036) (w 0x1f0e00d8a968f83 0x1f2a0d9c01b0365 0x337443948479922 0xf642e38b3490af))))) (q (q (q (q (w 0x39414c48638036 0x38c191846a90f7 0x11ce06f8472911f 0x2c8245fcac706e1) (w 0x23260ba823d0506 0x17aa471c21b19d9 0x6c3c3823d03c2 0xfb61f687de83c3)) (q (w 0x13f22f5c8dd0fbd 0x17043ef44fd8b4e 0x16ee2dd87de8b83 0xb022dec5bd0fbd) (w 0x6c15d42c18036 0x9462d382508577 0x13623c6c01b0f19 0x6c30744d98036))) (q (q (w 0x182e00d860a8c1f 0x1f7a306c01b0c19 0x169c1fc43e987d2 0xfc61f887de87f3) (w 0x16422dfc5bf0fbd 0x6c2c645918036 0x188600d86208b1b 0x163a313c01b0c4d)) (q (w 0x6c311458f8036 0x136e00d84da8c47 0x17fa312c01b0c49 0x6c2c945ff8b4e) (w 0x1a0e00d86828b27 0x13ea46ec9f30fbd 0x169c4e544fb8b4e 0x1c8600d872091d7)))) (q (q (q (w 0x1b72456c01b1159 0x6c3b046dd8036 0x177e2ef87de8ec3 0x17923a0c01b0e81) (w 0x6c3b745e58b4e 0x22a600d88a88edf 0x1a2233ac01b0ce9 0x6c3d146898036)) (q (w 0x18d600d86348f47 0x2972479c01b14d1 0x6c55749618036 0x26fe2d38b1c9333) (w 0x1f7a4e5c5a7161d 0x169c53b49dd96da 0x1e9e00d87a693c3 0x2d224f4c5a715d9))) (q (q (w 0x2cbc3ef49f38b4e 0x1a7e00d869e93fb 0x1f7a457c01b115d 0x169c5fb4a019822) (w 0xfde2d383f69407 0x2cd2459c01b1165 0x6c39d4a0d8036 0x13862d384e08e77)) (q (w 0x309a517c01b14b5 0x6c4c94a358036 0x292e2d38b4e9327 0x2ef252dcd510fbd) (w 0x6c5df4a5d8036 0x299e00d8bde94c3 0x1342499c01b1265 0x6c60244d18036)))))) (q (q (q (q (q (w 0x29be00d8b9c94d3 0x130253bc01b1bb5 0x6c73044c18036 0x6c63e4a878b4e) (w 0x1e1600d8784951b 0x19ba4bdc01b12f5 0x6c673466f8036 0xd862d383609523)) (q (w 0xcea254c5a70951 0x6c052433b8b4e 0x1a8e00d86a2814b 0x286a4d0c5a71341) (w 0x169c4f54a1b8036 0x6c62d381b093d7 0x376254bc01b1b69 0x6c70a4a998036))) (q (q (w 0x93612687de9537 0x5ca207c5a7081d 0x6c01741738b4e 0x53e00d814e805f) (w 0x1c9a05ac01b0169 0x6c09947278036 0x1e1e00d87868267 0x37f2364c01b0d91)) (q (w 0x6c1d54aa38036 0x1c9600d87248757 0xb5238ac01b0e29 0x6c0c542d58036) (w 0x176e00d85da8317 0x15da044c0890fbd 0x6c35e45778036 0x295600d8a548d7b)))) (q (q (q (w 0x3792485c01b1215 0x6c3824aad8036 0x18ae00d862a8e0b 0x28b241cc5a71071) (w 0x169c5844a2d8b4e 0x6c2d388f8955f 0x11b600d846c91f3 0x2fd22dcc5b90fbd)) (q (w 0x169c5a24ac18036 0x2b2e00d8b16958f 0x2e6a55fc01b157d 0x6c5954ad78036) (w 0x70600d81c095bf 0x104a18ac01b0629 0x6c5b244138036 0x2bb600d8bee95c7))) (q (q (w 0x26ca15fc01b057d 0x6c0c449b38036 0x2c2600d8b9e8313 0x1132193c01b064d) (w 0x6c5c1444d8036 0x4be00d812e9617 0x61214dc01b0535 0x6c0c341858036)) (q (w 0x169c00d8050830f 0x73e00d81ce80a3 0x2602587cc590fbd 0x6c01549818036) (w 0xbb600d82ec8057 0x14a30dc5a70c35 0x312a029c01b0b4e 0x6c2624b178b4e))))) (q (q (q (q (w 0x14ee00d853a898b 0xe722b8c01b0ae1 0x169c2c1439d8036 0x169e00d8c1c8b07) (w 0x112a11cc01b0471 0x6c2f9444b8036 0x6e00d86448be7 0x1e522dbc5b70fbd)) (q (w 0x171c30646459152 0x2c766f782228fbf 0x13640fe8e510e7d 0x37bc0174b1f8d4a) (w 0x18d42798d529657 0x2cd64198835165f 0x27442bb8d1b0a8d 0x110442c4b458c6a))) (q (q (w 0x15dc40e4b47909e 0x22cc4104b499032 0x8dc63b4b4f9046 0x32d25adc6890cc6) (w 0x392c4024b618a3e 0x340a5b2c8231042 0x93c40c4b69873e 0x1b725b6c825103e)) (q (w 0x8f418a46dd847a 0x11662598458862b 0x171c36684990c45 0x12ce38b87a28933) (w 0xe47164b6f970a 0x192c071811f16f7 0x2e2c45682fb0c6e 0x24ec5b780bb0182)))) (q (q (q (w 0x1e325bec9270e52 0x8841ae478d8e6a 0x2e0e09b8d6a86bb 0x188a5cdcc1309d5) (w 0x130a5cec6d31272 0x343c3be4b9f839a 0x2e8e69081cd0efb 0x32d4111826b0b61)) (q (w 0x1d344108823181a 0x11ea5d3c7a312ce 0x8f454685b301a2 0x11ec46a8ba688f7) (w 0x17145ed857b06aa 0x2b7428e87a312ce 0x13ec4da8c6f0a66 0xab42bc8de30392))) (q (q (w 0x289430c85e11746 0x15e40e6859f173e 0x4d41dd881e86ab 0x1f9c3b18223024a) (w 0x200c0538868826b 0x4d411e82971326 0x1f2c34486bf0cc6 0x9a427d8c3d19a2)) (q (w 0x2e8c1aa82b3055a 0xa2431f82ba814f 0x1afc36d87cb1006 0xaee11e8663052e) (w 0x2e8c34481cd0be9 0xab434482bb133e 0x1f2a15dcba306aa 0xaec09a447b9772))))))) (q (q (q (q (q (q (w 0xd5415982ad04d2 0x4d4286854e826b 0x7340e480a70b3e 0xe4c45540a78af2) (w 0x7342d24135824a 0x105422c82d10626 0x23ac51285791112 0x168209ac143026a)) (q (w 0x29342bc85df130a 0x4d609a82b3039a 0x4d409284b51155 0x35fc4a18b98826b) (w 0x4d609a88ab024a 0x10020a1c74f0c69 0x196c3c18759060e 0xaee14182870d16))) (q (q (w 0x18742c283078446 0x259c3a681350372 0x68c53943138f46 0xab4606413f827e) (w 0x13ec6fb86010626 0xd563b182228627 0xc4c3ec4401855a 0xc4e09a82690802)) (q (w 0xaea200cb8f1519 0x36c0c689b5182e 0x60c4ed82970512 0x4d40dc861d0b0a) (w 0x198c36d823d09f6 0x1e8c4b3874d0d12 0x29c15983130802 0xaec27987f281b7)))) (q (q (q (w 0x72411189b50512 0x1d344b3840101b6 0x161427d83130f46 0xacc09a81b90c3a) (w 0x24f40c140db814e 0x88c490893c8373 0x726134847f0e76 0x28942e282890c19)) (q (w 0xe2428e87e10392 0x7345ed859f15ea 0x36c09a85791bc6 0x60a06dc7a3113a) (w 0x4d6144860d0daa 0x36c69080db0ef9 0x1cd426d40db839a 0x4a406c81948393))) (q (q (w 0x9d46a682728627 0x2014209880a8803 0x7860f08aac882b 0x194c0a4820503cd) (w 0x273a0a4c1171ae2 0x24b409042058c5e 0xf4c2048a0c88b3 0xc0c16d850487a7)) (q (w 0x1acc1ec8b5e8607 0x10fc51144098c6e 0x15ee6e88864896b 0x159a2d2c2890305) (w 0x21622b3c4f50dd6 0x19143ff45b38642 0x169447b8a548bbf 0x17d62ab8b2e8bc3))))) (q (q (q (q (w 0x31e230cc3890b19 0x11042c546458946 0x8542c8468b8512 0x3941a946b38746) (w 0xedc64643539132 0x1e8c38b84291a56 0x26b409d87cb0d06 0x7c01080410fa6)) (q (w 0xf3c05b80cb0be2 0x3a02020c4350152 0x10d402080a907f2 0xedc55283f28083) (w 0x22ac4c6897d1706 0x10621a80410152 0x33d2065c3af124d 0x10605480410866))) (q (q (w 0x3321d7cdb11109 0x30da020c4350082 0x2ff2066c545037e 0x82c61843f3866e) (w 0x1eec42e881f10c2 0x1cec353880d10be 0x2c9c4a8420b8d12 0x27c38883e487f3)) (q (w 0xb7438a80cb07fa 0x1a0c4cc803500d2 0xdce45f837287cb 0x10ce25085bf08ed) (w 0x137221ac4a515b5 0x2dc020811d01a2 0xb042e18120894b 0x2e522dfc6db1186)))) (q (q (q (w 0x170e0b28d4b1482 0x1b5603180e3023d 0x60a375cb290b41 0xba388c11d1126) (w 0x10da3bec215025a 0x14142da82d3079e 0x22fe25184f09113 0x296419a87771abd)) (q (w 0xdc437d878c8eef 0x23140bd816c8f1b 0xf9c4e4416d8f96 0xee45f0417b85a2) (w 0x23de07287d491d7 0x91a496cdcb0851 0x149c13c8d33006a 0x91e46186bf0e66))) (q (q (w 0x1f2a4a1cc650f95 0x3874406421d843a 0x165439b862092a3 0x12042ec4737890a) (w 0x80c25d44838906 0xaf225dc1c30412 0x192a15ec8a90da2 0x35c2032c06b00ca)) (q (w 0x91a035c1950076 0x1a24017806703be 0x2b62123c0c30d06 0x10fc01a80df0026) (w 0x2dbc34189990196 0xbf430545d987b2 0x31b24d6c5250a0a 0x2bdc36f49c995ca)))))) (q (q (q (q (q (w 0x28d4232846b006a 0xf64221843d1446 0x290672d8abc944b 0x20ea320c4410c81) (w 0x230c3444a598b4e 0x2a966b8863694e7 0x22b449d838f0daa 0x112a56cc927115e)) (q (w 0x112e26a863705fa 0x135621f843b1445 0x168a4e4c9c91609 0x3440d54a23843e) (w 0x2b96293873300aa 0x2bd66d78703124d 0x6ec0ba8e311b71 0x88c3ce893b046e))) (q (q (w 0x249c4cc8a2f14de 0x1e765f287f5104a 0x1fd63828369115d 0x9e469b81550cad) (w 0x1e72582c0c31506 0x71450b479d985a 0x371453041c5996e 0x285e31a89251316)) (q (w 0x1cea5afc4f310e5 0x5641c582dd15ee 0x195c32c86950de6 0x1a0c07080690fea) (w 0x249c38184d11332 0x35f44848e8882b3 0x249c38183728feb 0x224c29349098712)))) (q (q (q (w 0x6243e54b8f8b4a 0x252e169894a973f 0x2b9e1908ae719d1 0x13642ca82590905) (w 0xbec44e87350c1e 0x1d84498867d1122 0x120e0618733099e 0x1c1c36a8057074d)) (q (w 0x120431b86e31ae2 0x1b8e1b3811e899f 0x222383c1051575 0x17bc22a40899a42) (w 0x12c62588d7e88ab 0x238a095c12b0d79 0xa0416044cb8996 0x10744fa8ac68d7b))) (q (q (w 0x270474083370012 0x35c53747618bf6 0x24c60fe88a691c7 0x28845fe88d917e5) (w 0xcdc00282ef02c6 0x2ff2510c07b0ec2 0x19345e0851913b2 0xcdc002807b1442)) (q (w 0x30c691873280f7 0x276606180ca8a33 0x1ec2510cb9f0f61 0x2aee409880d0c52) (w 0x25f25cfc7a110ed 0x28825d1c3f300e6 0x1d843e986830186 0x2e8c039805500f6))))) (q (q (q (q (w 0x1e3c48f89f907e6 0x82a347c3370d1e 0x8ac1bf8389155e 0xf9c02280730012) (w 0x11fc2fc84fb11b2 0x1a3c19b88dd08f2 0x1ec3e583f31746 0x27bc47e420b8ec2)) (q (w 0x1cc3e586890db6 0x1ce03d8ba307e6 0x1a9c05a81fd0f25 0xb440398aaf0d12) (w 0x13ec46c820b05d2 0x1d8400484790bf2 0x11402a807b0f96 0xf9c19b88dd07e6))) (q (q (w 0x1162022c33708fa 0x1546908d291916 0x1d843e9868f1746 0x1140048ac707e6) (w 0x11619b847d079e 0x722039c0c30d05 0x71429383891122 0xcdc6268ce0838b)) (q (w 0x12602280430092 0x1efc56788b30f79 0x25dc493893b00be 0x1da4093864d05a6) (w 0xcdc0028217070e 0x10c07980d10ec2 0x1ec3e58049008a 0x7266948998824f)))) (q (q (q (w 0x114068820b92ee 0x156419442178ec2 0x196463d85db0df2 0x20444098d1f100a) (w 0x277c06180bb182a 0x344046422b8e96 0x11407c86890cc6 0x1ec3e580490ec2)) (q (w 0x148472488b2811b 0x20845b281510cb2 0x1f6c174c315104a 0x3c115808d0172) (w 0x266449d874d023e 0xd9410b89270f46 0x1f2c068803308ba 0x3e4024812700f6))) (q (q (w 0x27d2046c761008a 0x1f3a10bc04512ee 0x1f343e980c303c2 0x1d8403d87cb01a2) (w 0x8ae02280f9042e 0xba41f3c23f04f1 0x2084411806702a2 0x1a2435f81e1155a)) (q (w 0x5220f0c7a30e9a 0x2d441182010e72 0x2e405f811705d2 0x1d34115841d03c2) (w 0x1a243d186a70cc6 0x2343e687dd042e 0xcc1b28049024e 0x34403d87cb0ec2)))))))) (q (q (q (q (q (q (q (w 0x2932024c04501f2 0x28e2046c04501e6 0xe0c079808d076e 0x23619b80450086) (w 0x1f2c68f8a6f1009 0x3ce0618998816b 0x3e4068807b016a 0x12417787d3011a)) (q (w 0x1d840228043066e 0x1ec28a88d880f7 0x1140218049070e 0x3a640054043866e) (w 0x10ec39740458086 0x1cec4508af7087e 0x22a439a86350e02 0x1ee1b4842a8093))) (q (q (w 0x33a2046c3ed08ed 0x32d205ac321019a 0xd2c6e540cd8286 0x16ac13a412785f6) (w 0x293a0a1c2890c1e 0x271c5e6414980ea 0x3fa0f0c07d000a 0x69407fc14504c2)) (q (w 0x59403e800508de 0xa8c01741a58042 0x22c140897d0fba 0x59403a81a50282) (w 0x22e0f080070042 0xc645486d10061 0x1f3c13f822f16c5 0x230c72a80310502)))) (q (q (q (w 0x22c4e4897d0d12 0x1427d846f031a 0x1f403a805502ca 0x3a0401081e10bf6) (w 0x1f440e38ac68043 0x230c08f80d10fb2 0x25f449387030d12 0x256c08f4031800e)) (q (w 0x1fa2045c37505ba 0x22e04588191b72 0x265a018c0310fa5 0x6960c182990502) (w 0x17ec2fe80310041 0x15403a807d1d02 0xc645b87e28043 0x135c16e8b251bc1))) (q (q (w 0x7e40fe8030838f 0x1f52018c1650042 0x29bc06880e51172 0xc44c681250f9e) (w 0x8446281fb031a 0x37c41d4403182ca 0x30ec453897d131a 0x7e40fe8031000a)) (q (w 0x860b28021118a 0x97a018c3251701 0xa2c2ea80b3046a 0x1a4c32782c90d0e) (w 0x18942b540b382ae 0x19d4280840318f6 0x1a0414585d50c1a 0x274325814b0ece))))) (q (q (q (q (w 0x22a43ca89931612 0xa620abc63513a2 0x26620f0c2970076 0x23f2100ca2f04da) (w 0xdc34d42179b06 0x8d607486268457 0x15da12fc47f1535 0x8e459742618aae)) (q (w 0x11cc26a876e8473 0x24ec16e87a707b2 0x9b649387290e36 0x47a14cc1471165) (w 0x26a449342a381a2 0x6b42a842c985ba 0x276c47285a485d3 0x1b545238aa485df))) (q (q (w 0x1b7a19bc93b11ea 0xd1401c83d5088e 0x29e462484d909b6 0x24ec39488f5023e) (w 0x41c4534345890e 0x2f44456873b125e 0xe41ef8a3e820f 0x20f45968a3b1436)) (q (w 0x1cea1d4c9270e52 0x1c0c1c58371068e 0x1a426443ed924e 0x10c45cb43f3823e) (w 0x47c26783f28863 0x192c31b43f39332 0xdc400982fd08b3 0x1b5406f846306da)))) (q (q (q (w 0x35c47018ad885fb 0xdc6493893b0daa 0xe2c1c7839507e5 0xfce49387291276) (w 0x118e1f780ef09b9 0x22aa237c65d0f45 0x7b43eb44c989a6 0x1a12264c4c9099f)) (q (w 0x4c442e44d5837e 0x1456098881e89b3 0x2a322a8c13110cd 0x4a43f3456b9a2e) (w 0x31e06387ca8aef 0x188a2eac0790f95 0x1c43e5460f8b8e 0x189e11087ca80e3))) (q (q (w 0x175a0e7c1cf0c19 0x335c3d7818714ae 0x29a4242833d0e26 0x22a4368874b1272) (w 0x63c13582968baf 0x53c032865317fe 0x1a9c15c82870506 0x2a4454b837080cb)) (q (w 0x9e20a7c8a90e6a 0x1a0c35f80551d22 0x2cfc4bd426b8d12 0x4c4594675915e) (w 0xb0c194468f8022 0xec01e85da8653 0x1be611e82788dbf 0x1d8605d842315f1)))))) (q (q (q (q (q (w 0x9e406e817102b1 0x1f2a0acc7330bce 0x27543e541a38346 0x1dbe57287ca8ecf) (w 0x249c341871b00f5 0x6ac3e5407b915e 0x1e4e38a87d88357 0x21dc44282d51075)) (q (w 0x330418147e790b2 0x10a2181ca7f0cb2 0x227432e87170286 0x2f445be8e248287) (w 0x228636f811e913b 0x4c01a834b1259 0x1a0c456871b05f6 0x213c49387051332))) (q (q (w 0x22ba029cb6f00a6 0xd400988ad024e 0x1c6c21489990d06 0x1c6c418842b124e) (w 0x2172093c9270e2a 0x49e093883300f6 0x1022214c0131955 0x22bc38d871f05f6)) (q (w 0x24aa204c927115a 0xf416448b996de 0x2ce40e58063023e 0x1c5c3808af7071e) (w 0x22b445780c11186 0x1c5434487a30c6a 0x31543e548c585ba 0x227e44f884e91b3)))) (q (q (q (w 0x29a47168bc3023d 0x237649387291276 0x2b2a2f3c8c90bcd 0x192c39248e581a2) (w 0x1be606186f88e4b 0xe5416e8af714f5 0x3a3c437892b986a 0x1c0c127892d8882)) (q (w 0x21aa4bdc9270e36 0x1c0c4bd892d118a 0x1bc2496c9270e36 0x30d41ca843b087e) (w 0x229a378c88705ba 0x207c40680c30bce 0x1a2435f874b0d8a 0x265e220889c92f7))) (q (q (w 0x192c65586370c51 0x271e0618e649353 0x1f4c40c881b1189 0x29a454e86f293ab) (w 0x201a4f7c4090bb2 0x4fa4fac0c3118a 0x2d542ec413f8436 0x2bdc0e5421b90a2)) (q (w 0x30d416e80690196 0x22a439a8e8f1076 0x10fc22089270e06 0x27e63418999006a) (w 0x2886419824f10d5 0x108c3b085371869 0x3a3c4fc883b072a 0x249c38188a90e6a))))) (q (q (q (q (w 0x30470744238882 0xf6453386370176 0x206c5a3889b10ee 0x14de3e9843f0882) (w 0x21423b0c89d10a9 0x27d409344098812 0xc9450e836293f3 0xe544958af7164a)) (q (w 0x28fe61a82dd110e 0x22ba533c75b0395 0x27d45104a7b873e 0x12bc3dc49f5824e) (w 0x232451544af90b6 0x1b1445486d1116e 0x2ddc4154a218e96 0x202a53fc85b102e))) (q (q (w 0x135a54ec81105aa 0x2ea45104aa58186 0x45412f84f095cb 0x49438f80cb0872) (w 0x97e1ec89270e36 0x104a278c5c70d8d 0x20145e589ef16f6 0x1b1e4938729101a)) (q (w 0x30c39985d9113d 0x1f4c493893b0d8e 0x19fe399867e8bb3 0x2052241c2890905) (w 0x1baa363c80f0f0a 0x102c3e246eb8442 0xf9441d440b9052 0x101c5d749ef90de)))) (q (q (q (w 0x7a454581e695f3 0x1f94095880a9517 0xd9c234412b900a 0x16943fc4b3f8e76) (w 0x1a2436d8b3f090e 0x2074177885896f7 0x17ec0dc812b16f6 0x251449d86db023e)) (q (w 0x29343a589270d12 0x4ac4064b7b9722 0x2dee5bd8d0e8257 0x28725bec0e50f9d) (w 0xdc433a8683088a 0x20a40178a4703fa 0x37c5e58a970ec6 0x1b5447a889f01ca))) (q (q (w 0x393a33ac9271276 0x2a6c6884a1d8566 0x15b45ec8a1d08fe 0x2b646b8844a943b) (w 0x24ec36a881510ee 0xdc43e6444b924e 0x2a5c59f844b148e 0x249c49d811f11ea)) (q (w 0x169440643719332 0x28741b881b895b3 0x1b6c3a589450cea 0xdc65bd85fb0d12) (w 0x3945e585a51051 0x205a33ac6890db6 0x2cfc2bd8485066e 0x249c49d811f1332))))))) (q (q (q (q (q (w 0x20345888866866f 0xdc433a833710ca 0x1a2436d874b128a 0x17e470843718bf6) (w 0x216440582890dba 0xdc62fd8371103a 0x183c43180e90acd 0x21b418d8a1d0aa2)) (q (w 0xf64072867908d6 0x1f4c4af85151636 0x161427f83710992 0x24e44a286c516f6) (w 0x5c51a43718e96 0x2d2419082551312 0x15542bc8823028a 0xd942d08da10b32))) (q (q (w 0x61e24281868acf 0x80c1c485671caa 0x20a454c843103fa 0x32f4468889f01be) (w 0x1c0c49d8365032a 0xdc43e5806d124e 0x36042a844318d12 0x1d2427a8863141a)) (q (w 0x30423f886d0cb2 0x165c2338679111e 0x145458d83d908e6 0x13fc21884c90fa6) (w 0x1c6c49d874b128a 0x10c61b887cb124e 0x14a42e4813502b5 0x193c3ac86e90d26)))) (q (q (q (w 0x119e10180150cb2 0x195c196801703ed 0x7a414a8d9b0dee 0x7fc233898b065b) (w 0x23f407080dd0406 0x291c1f68195197a 0x213c4af881d10b2 0xdc43e5806d0862)) (q (w 0x1c0c47a86db0d4e 0x249c34487791276 0xd942c284ff0e96 0xc84262864a86e3) (w 0x24ec36a88110d02 0x1204523814f124e 0x23d454b8b3f0896 0x24ec08f80691332))) (q (q (w 0xdc4687414f924e 0x10c629e87cc86e3 0x1f3c1b88a910bf6 0x159e4ed88148897) (w 0x131a2bcc4311521 0x251438d847f0872 0x1d2c49384ed09de 0x13243e9897d078e)) (q (w 0x343c1b8844b024a 0x8f41d843718faa 0x206c44e444b8f9a 0x1694403457b8fa6) (w 0x20ec17788068b2f 0x17622ccc81912fe 0x20f22ecc4ff0bf2 0x193e41d88071622))))) (q (q (q (w 0x1f4c3e68b770f9d 0x17ec493893b0bf2 0x1c5c6fc837e8ceb 0x2b2c33e83190712) (w 0xf6407288d1062e 0x8f41448c1e8d27 0xe12362c8090882 0x1b6c39246f7999a)) (q (w 0x19043d8873f00ae 0x15437b83890772 0x203405d80c10d26 0x39436289c71cca) (w 0x120c40b469387b2 0xebe44283af10ce 0x22aa241c6750fa9 0xdc43e881251236))) (q (w 0x227c27846758906 0x1f4c28a8b1b0aa2 0x1a82278c1310992 0x13b43f087cf08fe) (w 0x1f4c092867509e2 0x25f41dc87d50992 0x17ec3e683710fa2 0x1b8cd0f0906)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(13,66499000275189672045895722),(14,1053970420540760265),(15,963884132261617799),(16,1058469619772547207),(18,136904298848289),(19,1058448726903808046),(20,138546048786464),(21,458800),(22,1139547611097399503),(23,3758489632),(24,13355924648407215857675),(32,14161666199),(33,14698537099),(34,1058466873409659014),(36,2515258978424469531472177079255068),(37,995415378242396315),(40,70730646931578211273465906),(41,554663031952743786334015193110),(44,14352854951277199802385),(47,1288055334098911249),(50,8783060808604306422306838868664338),(53,117570950790810154263904279),(56,1085460978416574510),(57,47832447057934),(61,3579064714900919287830),(64,113259563843727),(65,69521277971263347384246304),(66,1035928528602734689),(68,986391134476591218),(69,55501070162681566685351678332211822606),(70,990912328974418034),(71,8892393606853006991505),(72,13356005721448724906026),(82,1117019163707097185),(83,1139543211574140983),(85,119860794843279),(86,109412029908202684592807978),(89,4649870083188351098767924077552176714255253510),(90,60149737269758787654810196241998233606),(99,1085481321059459118),(100,8707921672962785812686),(101,47834259308566),(102,517972787999858726),(103,13577312604388663763017),(105,224852074258438),(106,990912328102273181),(109,139104395567159),(115,10552519497145680920598),(116,1414190210337841178),(117,27202970889757340920266758),(121,47832447057946),(125,102265051635847),(126,119857237680263),(127,824253301084438678),(128,123709286916303),(129,6752310066280643477654),(131,436899743537537050),(132,1058448728715903022),(133,792727003308638254),(137,544755278406032920444406988938),(141,8670983143871089336523),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,157231907782670),(147,69521499696976107013406742),(149,8265123232007442366518),(151,53332488609809),(153,265738768240222222),(154,544999333566013472),(157,8634008573885799587975),(158,222104838832168),(159,8892366574258851537069),(161,127243907144467899847467030),(164,1085463728604979335),(165,31131758528153741401669642),(166,13208413748962376736809),(167,57494141434690265206783449856095813658),(171,34346637824825010574787089186115170762397715611654),(172,421997657215530296521655714769510531858454),(174,100616656707630),(175,932341891634372743),(177,8486434621845811880075),(179,824254950284402785),(181,76170997447705630625464474),(182,71032878246906565814698030),(185,5132029053672416166341365542256755),(189,9335038907826619105480),(190,1139547611097399374),(193,21475295264),(194,4464621025927287398432),(195,563016480385097760),(196,3154378769),(197,50029926785038),(202,43433863675930),(207,32038231518424478720802822),(209,102815948431406),(210,792376532571739135308825100314),(211,1085496717980688557),(213,1058448727105191982),(215,7896138809287613046923),(216,9335169526510873321587),(217,62129386946608),(218,2515296122368783587787465577086982),(220,11807033223039217827872),(224,563009333223620640),(226,319901816720906870535434266008458533011470),(227,56826829551951518652948248394123624463),(228,117659958247450),(229,34759827421229969580310534),(231,940948080690412007721530171448),(232,9298244509316563935374),(233,1139531116342124698),(235,1139534415279661201),(240,172627285393419),(241,1360149213027319846),(246,1843415),(248,792729753094307879),(249,72844680538322124993282214),(250,128658296430691),(251,1504245711217672239),(256,265743717787500570),(258,9335119974819337560211),(259,7505115550092362133623752429551632),(261,100063208800282),(267,4243016879571002982426),(268,97318390079534),(269,4665494005707380626330798604795936),(270,97318121644078),(273,458784),(275,9335137998013805740176),(276,9187564045424532250829),(277,32038452888361113923944463),(280,146093548989188213653976989702),(282,114859537981668596111482906),(284,307043890308155370335036063782),(285,11437373171306787553299),(290,34456378341592113233592338),(291,34457595853725325345546272),(294,842273747041992818),(295,508960090113040416),(296,819754100241612915),(297,940872213253386511607575150649),(301,12550733981),(302,1139534415279685789),(303,68009751716821545016410145),(304,4612194984015260409898),(307,66499000725603519040667782),(309,579412159893152001696259637270),(310,34760417780098970413555718),(317,842273747042099354),(327,4427475312559356477480),(328,1053921485226065969),(332,752164366870962246),(333,4612208486565657526298),(337,157240564908046),(349,503677388511116232134092336718140674596908),(350,1117024661197414432),(351,14316384944987262648352),(352,175925618933792),(356,463918595677175822),(362,4612203991214515216463),(372,1062978719373975691),(373,1085494517682487497),(374,20771520163811004558456401839370944518),(375,4464630012234143367194),(378,72846304045474638944657577),(379,75264524637605818181296335),(382,55501069833355360575853292907055546395),(384,1013430325232271517),(385,32702370422052108271164855555639993704510256136198),(387,503677388511116232134092336718140540289056),(388,1013430876397707463),(389,614091105900306089425457766568),(391,9187577554574280851624),(393,50033081049117),(394,4243233054552609906714),(395,3357676757270472687630),(398,100953607963565375965708302),(403,70730425516595134570651674),(404,12175256455500754657290),(406,83687098738811363015664052199228405635179053008321827565180068111860122107914),(408,76473450479741741410148524),(409,1139539913509396685),(411,470992671531038303019693262849356396232730),(413,581898014790542441863391010931),(414,563003285842821152),(417,72846488553454371031695569),(418,583944648542483942448531215126609510154246),(422,123709487816849),(423,224854087524358),(425,3357676757270472687638),(426,1116994974383554592),(427,579425459774628592790428836040),(429,111611974221965),(430,9187564030580252598417),(431,1058448727910498350),(432,1067473522573025395),(433,12322888959833724805134),(438,1504246261309063238),(439,12322785372643846045710),(440,1117025214242963642),(441,826971452515142071626267508750),(442,1504245711217672206),(445,8892371099300633370793),(454,13577366650333038239821),(457,1139543211977146528),(462,37783396411916696785518609),(464,72845455409661261185933454),(466,29017319088589939268976656),(468,2810190655468767205212252371668176793111748614),(469,4464621021529240895520),(470,20771641892937597656682705808196436000),(471,343045836467964948128630038488230717030426),(472,8301287064988356444186),(473,16106512416),(477,1139543211977171104),(478,123709286916241),(479,76473450479738995181224081),(481,1121520013012082833),(482,1515552),(484,9298240006267967332527),(486,1139543212648169641),(489,517967839459205205),(491,139103322177569),(497,2454453841690544221455374980022290),(498,34458186293667916167774230),(499,11437499269896189689875),(500,120410819158130),(502,436892599731879950),(504,120410684416114),(505,284755528844435374403641147418),(506,106390084357094681826557981),(507,121510196109427),(508,1085496717980836020),(512,767611684168065468537604784168),(515,1441220608355901472),(516,4665493985457393509916897540948000),(517,74960263653486749179658254),(519,579422134970316159343226077299),(521,50031738748942),(522,8043618185727237685262),(523,103371201177185291808202822),(525,579422739617679909790434885779),(529,337599989369234155050565967720413190086688),(531,1540279456911474758),(532,23576673127319215200657418),(533,1540279456911376406),(534,1540278906820018198),(535,74962293205220159091564751),(536,15100985367),(537,9335065931621728469106),(538,626472924366164547869290889416),(548,4427619445341766123592),(549,68008792486112117852995610),(550,62126165450784),(551,481935743771099215),(553,132503232192558),(554,1121525514932789455),(555,1630361895557537869),(556,29319882629919617180581894),(561,8670956121173276205203),(562,1558296054712647754),(563,11053888577627318408914102214448422146077173628938),(564,1558296054712582170),(565,1558295504352788506),(566,63779392602162),(567,311),(569,104584702257691367991533587),(573,1049465718582886446),(582,1121528813467689120),(584,8670987648569691291822),(586,1837521980522823709),(588,7707625170971705333043213890027548),(591,1139531115805499549),(594,10552596076484711604256),(596,9335169526510470668403),(597,121510733349021),(599,1135026962529394778),(600,1121528813467205789),(601,343),(602,1967619063543171568573044056276998),(604,139103053611165),(605,4575283464424284102703),(607,68727262158939),(608,3579060206902842753046),(609,1139543211708735664),(610,50032745381907),(611,856757874586225719177231654945),(612,1761313),(613,1085496718316134573),(614,12322888959833657655343),(615,1761376),(616,43433863675926),(618,33853944816841031007166504),(619,103367400792108542871592982),(620,126458870415393),(621,1585320401323032608),(622,1058466323049865370),(624,75264192573692291899990131),(626,69521536640073127620591777),(628,265739867953274894),(637,15436898419),(638,15705333875),(644,8117553795113699328138),(649,8670956121173276352647),(650,123157785034785),(651,4612194978516896579613),(652,3210102802481504583706),(659,1288077325875019790),(661,15053083657681976754216),(662,72846525437937515333279914),(664,9335151512113035042992),(667,3858418243584369864930559865679847760497156128),(668,8634058125027579355278),(669,15089999664377422553120),(670,15099944983),(680,138553498501153),(688,284758549830683712087677796358),(689,63145794518837056316774199829132279860),(691,94909827244530060749135898),(692,37480722275694266527842348),(693,981870488391737399),(695,8633913987295756763182),(696,8120623136),(699,102265050841121),(700,1013409977823879200),(701,41210611658978166363577854093708181536),(702,1080994218401956027),(703,37783396492990289057349664),(705,42041724009313784533883322457910419571),(707,563016481593237611),(709,4464621025927824343072),(710,1657386792527921232),(711,1657386792527921200),(712,1657386792527724592),(713,1657386792259289136),(714,12987070831177367224352),(715,11806844048761030295584),(716,614084153543613941602289565728),(722,175929981067296),(723,544988887064903712),(729,9150566911256583331915),(731,9335115480016474161266),(732,8338914725095779025010),(733,15235440754),(734,15235178610),(735,15975668589030485000214),(736,124808731189362),(737,71032730817071915745009831),(742,503678055741790088286143465109240276279323),(744,563016481458847816),(746,113809185431598),(747,37782510941178462122278938),(748,4685791281474455895806040036982816),(749,58830449360938),(750,626463856315559594915524771854),(751,68727060914268),(752,4464548965584940228640),(753,284752203117718200870749945862),(754,9335169523761758765171),(755,6369444173131509738296707431907350),(756,15906717917),(757,842271545871089778),(761,931042135182645058132087799841),(762,4612203994514123972650),(763,940943845723931660218104897634),(767,1117019165787865203),(769,111830102944390724457275474),(770,76473192009125538680750227),(773,1693419988130267224),(774,1693419988130267192),(775,1711436585998639212),(776,936862535436583047),(777,8523382166934332252302),(780,1657439569421631592),(781,950359589014364275),(784,1711436585663037532),(785,208915598835820),(786,208915598835804),(787,132503030603822),(788,12987016787981905428497),(789,29058596896),(790,76472638732920062094139546),(793,616566985831266862540575596744),(794,424),(795,1747449987975569480),(796,9335137998015013806255),(797,765704855117422638),(798,8389492828),(799,777520040665255826518918438959),(800,12987052816778589241376),(801,8120631328),(802,1013430326775996573),(803,1058448728111824942),(804,563016480385105952),(805,213856219643910),(806,8486466158039661658246),(807,96723363845189453090504736),(808,218254266155014),(809,213308745809960),(810,220457719136328),(811,222652312666118),(812,224851335921670),(813,224853617901608),(814,3449143),(815,8486322022506594091054),(816,114856808120269011021430838),(817,3547451),(818,927841588460568591),(821,1053957225595887754),(822,3481873),(823,1117024664419754081),(824,3173083187703512645638),(825,932341891634348167),(827,1117005966950203407),(828,12765628834200420999227),(831,57494912166266088324436146942078353434),(832,213310893555784),(833,2147663886),(834,33853944816841031007174696),(835,216057524879400),(836,432),(837,4464621025927757226016),(838,117581244339748101895807014),(839,517972787932028935),(840,3186983),(841,2765620474042233884424220511277212715085946912),(843,207996898847090930422877839366),(844,3186987),(845,32038452888361113923944458),(846,32038674240282247750041606),(847,216198623455870990),(849,463901001343385614),(850,436899747295789088),(851,3547439),(852,933974),(853,3186995),(856,3350835),(857,1657386792527863825),(858,126447528566823),(859,93469629595694),(860,1013430323420282913),(861,59485386977857125768418501220448157702),(862,175934275977248),(863,3547447),(864,8634112177563386011744),(865,3383611),(867,41210733274188887150868609200074178592),(868,32340942624701201153998866),(870,1711436585998639196),(871,175930249510960),(874,1288079526508888075),(877,3547457),(878,517946396499173398),(879,58830448975883),(880,3219787),(881,10551902445167423258650),(882,842269349062525062),(883,222656742391880),(884,224306009833544),(885,1085497266796880017),(886,25995004526041467670028294),(888,479173070185680136428511368532915827367968),(889,1837521980254511180),(892,11437499287489785290790),(893,3383631),(894,626470506329972302883050610859),(895,563003285104230429),(896,3481935),(897,3514703),(898,48384350666774),(899,119859249913883),(900,3285329),(901,96768432914478),(902,93468018196519),(903,3318099),(904,30788473274390),(905,563003285842886688),(906,463919145969901590),(907,3449175),(908,563016481593196636),(909,3514711),(911,12618090910408166268998),(912,4612172457770786373706),(913,9335137998013403193519),(915,21475295261),(916,3514715),(919,37480131907821365445066780),(921,1288077325875019802),(923,37783211994024354503131168),(924,1414193508872790042),(925,53332488618016),(926,3285347),(928,48384350666807),(929,1824024375511933004),(930,1139534415481421978),(933,416),(934,3449191),(935,3481959),(936,8389001245),(938,128653330300961),(941,15200626076826045120544),(942,1630433370859987042),(943,4612208489316584128544),(944,4868318083307778626483172544274464),(945,1116994974383554617),(946,1080983769819512859),(947,11610996782),(948,1085491219147604110),(949,33853944816845430664527916),(951,86446866914381592246206496),(953,1135030266030686301),(954,33853944816850376856010792),(955,76171182131347190535807111),(956,3416435),(957,13651153631026661310514),(958,7583760401),(960,8486322025807008301102),(962,307045703955184262902547415072),(963,517946396431958042),(964,623996742093032377856596467912),(966,29319698112943136232964110),(967,123709890977992),(968,623996742093032377856596476104),(969,1035876298645954582),(971,824258249289285766),(972,8892398120348642025670),(974,8855274910680901091346),(975,3383667),(976,68727597850716),(977,420),(978,9298244509318174744777),(979,4243215057748501389391),(980,842266599142613106),(982,11677868064),(983,4612203982968177778714),(992,1121528812326428718),(993,175929444204591),(1007,13872514559911175979064),(1011,623996741834705890030578982999),(1013,1085494515534741673),(1014,119857237147681),(1018,436881602803638294),(1019,1134986279256711183),(1022,9335174030111171772494),(1023,1711436585461702748),(1024,1585329197751664657),(1025,9150639005139001606187),(1028,9150593984536427307062),(1037,9150593984536695742522),(1043,37783174879837282938126358),(1052,7505070978810781986970028349177906),(1059,569514684466392648589430013998),(1060,138554371817676),(1067,9150666053128802877545),(1073,4612231017210795745367),(1082,129205167022126),(1085,172629432950834),(1088,1058470171138973835),(1089,96768433111086),(1091,100949475365906288218857546),(1092,61484056442545548688442607980019204146),(1093,113813011112078),(1094,1612416773058781282),(1096,3383583),(1097,2629919),(1098,9150621011627119288416),(1099,13208413754460270542886),(1100,1288079525166710806),(1101,86447346669393527331102742),(1102,36574249231378683272028192),(1103,1008926175781453851),(1104,10552019549200209526795),(1105,13872496542763753201752),(1106,1035947773545725979),(1107,393248),(1108,413),(1109,1835041),(1110,53332488683552),(1111,53332220182560),(1112,8855473062466563088465),(1113,517972787932479526),(1114,544999334170386520),(1115,8389001248),(1116,846820508149536170096974290966),(1117,175925149114400),(1118,9298244509318241452204),(1119,8302021240248908120221),(1120,116562259992721),(1121,3547423),(1122,34760417780097321146114080),(1123,11142297321521979711530),(1124,777461105199508220569635397678),(1125,3948013091778682159121),(1126,114363101986887),(1127,8486322025257252274310),(1128,1288079525166710798),(1129,9335137998014544224463),(1130,15033565217),(1131,76473708761179823164465352),(1132,1058470170803527726),(1133,124523824041332732282142752),(1134,19109802615014026643901938234648838150),(1135,1013423728900579470),(1136,1396182408629731366),(1137,3959767069),(1138,5718927560397696532494),(1139,176475576090666),(1140,4612122900030594367530),(1141,1085485721588998279),(1142,27506272503542194532073478),(1143,1139543212648317130),(1144,1085491219751624864),(1145,931043344219167655751412547668),(1146,3514721),(1147,14630215707),(1148,70730646958599258543751206),(1149,4612194984015663063088),(1150,21475229728),(1151,3394610777814538207261),(1152,120407060603014),(1153,102814874558598),(1154,3383643),(1155,284753715308100463677694885914),(1156,63169731774145141888139278),(1157,66194370657973198062354454),(1158,13577366650333239574575),(1159,1139547610023583904),(1160,12214804537),(1161,8265136760946588352608),(1162,61147003124512628533347499552801423432),(1163,3099395317540793450536),(1164,916146359274931756155043266610),(1166,132503030833198),(1167,1013431426891784399),(1168,139103322218696),(1169,1139531116141191322),(1170,3481903),(1171,428),(1172,4612231017210124369952),(1173,3925396716716939097659451161463684616784830496),(1174,32155801640393774090519982320326420701441828708384),(1175,794680),(1176,1450016),(1177,463901001410535438),(1178,1080987069696835665),(1179,139103053766856),(1180,3416445),(1181,3514655),(1182,1117015865104793657),(1183,16980074529),(1184,842273747645841542),(1185,8633913992795328397358),(1186,3416411),(1187,931005871798895180185370263648),(1188,1062978719843836079),(1189,1013423729370464327),(1190,26390426730510),(1191,70729023460508926341406892),(1192,76170591596771825752129568),(1193,1008926173768187931),(1194,842269899086766219),(1195,932347939015483531),(1196,9150670557827942449320),(1197,1035930179346415643),(1198,136904298438801),(1200,32438948806682),(1201,1117025214175879373),(1202,8892393620597305336007),(1203,3449203),(1204,8634058125027579117706),(1205,623996742093032377855052742828),(1206,70730204160208885702017159),(1207,623996742093032377854448730280),(1208,8634062630277010899082),(1209,563013731270197280),(1210,8486484158686758821927),(1211,1761394),(1212,3039543),(1213,4543720319922956357463370306535456),(1214,1179681),(1215,981897980947316763),(1216,238047421792273),(1217,8633918497494601515146),(1218,132506252378321),(1219,1918659564040838266886),(1220,32340684347767820887670790),(1221,11142315338119445266446),(1222,1277985),(1223,2039894),(1224,1117021357562339383),(1225,58827831918639),(1226,1761334),(1227,4464630033127280664608),(1228,2147696662),(1229,13651153631026661179442),(1230,8633913992245169733770),(1231,16643465271),(1232,100067571810419),(1233,132505379938511),(1234,113257751429198),(1235,13208332681418425950255),(1236,3925084978689973278402217612792876665424396294),(1237,129207784136843),(1238,113652235457531251960594505),(1239,72846488503903778604712080),(1240,129207784038539),(1241,96723216208173269390852128),(1242,1139543212648317098),(1243,111834973357709642949214290),(1244,1418681715068764186),(1245,1058448728581857422),(1246,1139544862318485724),(1247,579422437386274564424498511987),(1248,1499222),(1249,9298240005718076661856),(1250,2040035),(1252,9335137998015014060238),(1253,8117553798412569755763),(1254,16980074664),(1255,990912328639144083),(1256,3481963),(1257,139104060407989),(1258,41210611658984213390752660120760959008),(1259,932341341543014539),(1260,47834259308599),(1262,986399381619105906),(1263,3416427),(1264,8670983144970533838963),(1265,8855419053355559501905),(1266,1085481323139809415),(1267,1085497268072161425),(1268,9335169523761758806131),(1269,9298276019114752237646),(1270,1085491220020134095),(1271,5030607096387792982256306088050710),(1272,708169410360348741612343779360),(1273,623994324019996184869802205299),(1274,39881505382415720066005046353155776544),(1275,9150598488137800417440),(1276,38219848648653855873743617100272558112),(1277,9150670557827942711496),(1278,990912325082046578),(1279,136904298930380),(1280,9335038901779036323954),(1281,6899902034917157068915),(1282,2170472869535577772188658445910034),(1283,7708172341677995295244048086294579),(1284,131957302051020),(1285,9335151511563212128460),(1286,63779392733266),(1287,37783175050993310500126734),(1288,614088989948012807706455433376),(1289,123709823721632),(1290,936862535235526801),(1291,32340942624705050115883026),(1292,819734300642893839),(1293,50583642456090),(1295,563003285842837578),(1296,37783175091508114692096032),(1297,1085495067505189033),(1298,471006293541859169428238257925715126272006),(1299,8634067138824709456076),(1300,3209985700644520198158),(1301,175930249510944),(1302,9335038907277064642675),(1303,3959832602),(1304,13356005721448725102666),(1305,986391134543929499),(1306,409871001766641678),(1307,9298244509318241820880),(1308,10470162465),(1309,12765709902292852490266),(1310,8892344070006086434985),(1311,32156849903345165088018794460827794747628091670560),(1312,9297861653862831218720),(1313,1139539913509298381),(1314,13577312604388730871887),(1315,12987052816778052313120),(1316,168776242905094),(1317,8302021239149329752179),(1318,15033663521),(1319,1085463728604979342),(1320,1139543212648112304),(1321,76473450434699150415782092),(1322,12987052816778924843040),(1323,14020966716625668972576),(1324,74961001311562375147143200),(1325,990912327095312498),(1326,517972787932512298),(1327,114363102478471),(1328,26391433527334),(1329,1139531116678127770),(1330,8486466158589753508040),(1331,560804450630298467830773527373399300587526),(1332,436899196801646618),(1333,8486488679886492393677),(1334,13208413754460270772294),(1335,3959767066),(1336,11585037213481465954351),(1337,287),(1338,1612345298024603689),(1339,1441182120080048145),(1340,1558296054712582203),(1341,508960090112991264),(1342,891425031574052344718489616454),(1343,708177872841491424612241301536),(1344,1058466323049701515),(1345,1396163716999209010),(1346,1085481323139833991),(1347,114857251139413284261429334),(1348,123709354016928),(1349,91282754872004453815599118),(1350,63225878470682),(1351,10551947485560401297437),(1352,50031738748950),(1353,8892389116998886039767),(1354,1288072926284955665),(1355,12986944727088460570656),(1356,29058531360),(1357,517964540790104090),(1358,579421831557904821954267439158),(1359,15090724729618744590346),(1360,26297235985448724523532298),(1361,11807033199946923106336),(1362,103367400792108542871593015),(1363,123708816728209),(1364,4612208489316584456224),(1365,66524144861216),(1366,1745010702),(1367,6899902032168378056819),(1368,8634062628076712550547),(1369,138548935098401),(1370,1441218403963764753),(1371,544997684231733304),(1372,1504317188130594886),(1373,871582331471045670604538036256),(1374,1134992874514546720),(1375,70730646931632084994351118),(1376,1711436585663029293),(1377,76171182131347190535807123),(1378,225331384385924658206408327174),(1379,8080637785666051260531),(1380,14361747479),(1382,9664077871),(1383,8486322008206566809616),(1384,9298244509318174343337),(1385,1058466873409667279),(1386,10805797008),(1387,7600878292671192629274),(1388,11806925113554323111968),(1389,76473745650166570851860680),(1390,9335174027361318961352),(1391,7583563793),(1392,10552519497145680920590),(1393,123323420671523352985853984),(1394,37783175123059150875451424),(1395,7383693401798483610300884095459404),(1396,109412029912708484048838735),(1397,25994783138088232987738118),(1398,123323420545417065324085277),(1399,2535578531972398459317549885915176),(1400,1085497266998477000),(1401,9298212975317508284491),(1402,43985767284783),(1403,1504253408134668358),(1404,117277610981842681223045152),(1405,1378133375638200343),(1406,1085463728806281351),(1407,1085496717980950733),(1408,1630361895557636173),(1409,1117024661197946937),(1410,6287836686234260446678971253407754),(1411,76473192009122789901680778),(1412,58827831894042),(1413,34760565381073707878440974),(1414,74962256262181963698995232),(1415,71031291772857637833588850),(1416,1441220608355917856),(1417,1441220608356393001),(1418,8855473083357954695207),(1419,76473708761182572748939379),(1420,1842002485707882502),(1421,136354475212833),(1422,16644489248),(1423,433321934195562145398237954074),(1424,777458383382388615679209488424),(1425,1139544862318362829),(1426,1540294300318351379),(1427,1085496717980852429),(1428,132505379938449),(1429,136351656050720),(1430,9298140911124588765262),(1431,517973337956999210),(1432,32039854998553744164143110),(1433,17531343052985563827470346),(1434,70730646877534465519370282),(1435,1612416766616059942),(1436,12618036865563303231567),(1437,981863889644167215),(1438,842273747646120104),(1440,130306826453197),(1441,986403230916870298),(1442,69521277926230652866912298),(1443,9150593986729276547159),(1445,8486479672687237652682),(1446,1058466323519627468),(1447,70730646787462470421659686),(1448,33851841631294956146851856),(1449,921139219441970303187357958226),(1450,1035927976699158551),(1451,1085495068377948360),(1452,103371644007166285533864018),(1453,517972784979550255),(1454,986399382491603098),(1455,8855491060922825105507),(1456,108203325485551235583762470),(1457,68723436568618),(1458,7261682063565781206096727329161263),(1459,7261360160768925175141195976376392),(1460,4169401056007138213937),(1461,120409073868934),(1462,72543814246066556087255072),(1463,517963990832963606),(1464,41875732783973988844894913459260096719),(1465,1085485721589465289),(1466,1139543212648243404),(1468,9298244509318241714379),(1470,12482994203),(1471,1040445326933483655),(1473,123709554925713),(1474,12618090910408166268950),(1475,12322934001327489499150),(1476,27808651550416138681237526),(1477,544988887132012576),(1478,1117012018962530509),(1479,544983387358887950),(1480,119859250954267),(1481,168780672630856),(1482,71031291808897980798419078),(1483,544988887400448032),(1484,1139547610023592096),(1485,1013428677307007133),(1486,176480005816428),(1487,9150638971599937421404),(1488,1040428282355720238),(1490,824251650273296430),(1494,6899901992032109551670),(1495,213308745850927),(1496,222657211752454),(1497,13429788193594314203180),(1498,222104838873135),(1499,102816485294234),(1501,792729753027223687),(1505,32039412254177976394047494),(1506,896312544523829383),(1507,120960977551507),(1508,120411087610010),(1509,981886985562406939),(1510,71032730812578761746538634),(1511,1013430876330262673),(1513,932341891634348177),(1514,8597119600884155211944),(1515,128104447197230),(1516,9335137998015349252265),(1521,1139531116342476954),(1526,9150670557827942441133),(1532,70729023460506175280332935),(1534,986402131404865678),(1535,117276946601783268303298598),(1536,164380478373928),(1537,9187564032779678744752),(1539,11437499272096421175334),(1541,6509953053),(1542,8634112156672665083962),(1543,8486511180284925698087),(1546,8634112154473641828406),(1548,1049465171377447046),(1549,1035947225669755014),(1552,129207784546474),(1553,113259361722383),(1556,1540279456911474743),(1557,927843788289327131),(1559,1008892084880891931),(1561,623989789920938291659305222299),(1562,12987016787981905813536),(1563,17531121683048928624328710),(1564,101716571013289),(1566,9335169526511208620205),(1567,1139539913509036205),(1568,1080977166776803345),(1569,562999985160183840),(1570,1085495068646342832),(1571,1139543212648366256),(1575,97318255845422),(1576,544997681010171936),(1577,113809051148334),(1581,11879292957),(1582,1085496717980590253),(1585,7583686688),(1586,8633913992795529773222),(1587,74962293209700666021634190),(1588,13577348635934797389872),(1590,1139543212648267957),(1591,1085491220020134100),(1592,12765664862997775466555),(1594,12765628834750780792858),(1599,1058466322915647630),(1601,1013423729169260689),(1604,76171477306278366437310632),(1606,136354475982937),(1611,8634058125027780444298),(1612,9298280541963685331113),(1613,8855364996965891448886),(1615,1013428127618662560),(1616,927841582420713487),(1617,846820508149126327687409426454),(1618,175930249445408),(1620,1080994218401956011),(1621,23575750664013640577925126),(1624,120406858768467),(1625,1049437680969285774),(1626,13208386729564038815782),(1627,1058466322848104590),(1633,9298194954321929101383),(1634,111829881547431942942285874),(1636,4746653365566915461945481910894726),(1639,1058466873409658961),(1640,9335137998015013798062),(1641,14462490573459618586630),(1643,1711436585662947419),(1645,1058466322848489614),(1650,9298122849998177460310),(1653,981870491076845706),(1655,62871780364736984255660168),(1660,9150404784419448447030),(1662,1085463728873414798),(1663,8080516178031825715357),(1666,16322417233370934451429382),(1667,120410617364555),(1668,8080516174183870578843),(1671,1892466),(1672,1892438),(1674,8486430115490425069607),(1676,126449676312647),(1678,8265123242997524987979),(1680,2039922),(1684,14362787863),(1686,6715006686787539304462),(1687,1085495067438088337),(1689,1396163716999208998),(1692,1008919572671488015),(1696,93469830922286),(1698,1824026575072108616),(1700,1837537373954220104),(1701,1058470171944280203),(1706,37782510950181810334679046),(1708,12618554794363857715222),(1709,932345739992227975),(1710,8597218666330316988586),(1711,1058466322915647623),(1713,827014676889565655717609332750),(1714,33853944816845430664527921),(1715,213858971246598),(1719,8486515704233438339277),(1720,213858702778378),(1721,792729752825872427),(1725,1013430876934668495),(1727,1121528813467697312),(1730,891425031574052344718489354278),(1731,1085491219214500000),(1732,2029376059480614297610),(1733,2176950012070290743302),(1734,2029376062229863129098),(1737,1121520016233693344),(1740,61479310120983581885907971940762877992),(1741,8195009592078595304595239553302568),(1742,222654258888719),(1744,1139543212648169648),(1745,1085491220019675281),(1746,1085491220019650705),(1747,1085495068646301872),(1749,1842015682263474191),(1753,1625868191467806792),(1756,1288061931168702478),(1757,7261399777570449922909246547361830),(1758,33853944816841031007215656),(1759,33853944816850376856051752),(1761,10551947481162623344672),(1762,234214121812410383),(1765,28110587807869520008265734),(1766,1116992773615460380),(1768,9298276025712023183453),(1769,9298001285247925452954),(1770,96768164479022),(1771,3288653839),(1781,1121528812259319953),(1783,16644489273),(1789,1116992772810154000),(1791,200662080110598),(1792,3099395317540793491503),(1795,614091105900292572028834799814),(1800,981902378725490711),(1801,27506161791550352840015878),(1803,26296313544650701335167005),(1805,139100771680424),(1808,1139543212647948381),(1811,1085481323140030609),(1813,1085468127255675049),(1814,12765664862997775466522),(1815,13208332681419566997542),(1817,9298240005716868702286),(1818,1117005969499996217),(1819,1842003587367272488),(1820,9335169515515353694236),(1822,1135039612953886896),(1824,9150638968851158327395),(1825,132503030800430),(1826,856725236208822016331158773818),(1827,2454461274770835405505767825530886),(1829,108203104088588605979025455),(1834,86447494243346117275418638),(1835,307042983687456023622700843014),(1838,9298239962829606887517),(1839,13824811023),(1841,986402131403825167),(1845,1135026965348057115),(1848,12281905238),(1849,1058470170803527819),(1856,1499250),(1859,8855139796093801996316),(1860,172627285393437),(1861,172634801659954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536570 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x394241ca8d1029 0x19d61b887dc89e3 0x19d41ca85a71a21 0x17ec1aa87d109e2) (w 0x203417788648d43 0x17ec1aa80e50d42 0x15e43e746a18faa 0x15e63ea86a10bf6)) (q (w 0x1a8610a83a311b5 0x12dc362c137179d 0x15e41b285d88def 0x1a2c68845d98bf6) (w 0x216442a884f1016 0xdc62fd83710bb2 0x39411e8def0761 0x1b121d8c829102a))) (q (q (w 0x14645c48b9108fe 0xb4c3e983d90186 0x320c1c285f90632 0x1df43d983b700f2) (w 0x20143b18c510f96 0x17ec1b886750762 0x24441d845798af2 0x17ec2bc80e50896)) (q (w 0x2a321b8c7d506e2 0x112e3e783b181ca 0x207442c82890db9 0x17ec3e680c30896) (w 0x343c1b884c90fa6 0x2a4405d86c886e3 0xa24145828d1022 0x7f46b9444b81ca)))) (q (q (q (w 0x374233832c8af3 0x1a0c493870301c2 0x7fc10186890d4e 0xcb652383ed032a) (w 0x119e1c5849309b5 0x2f8a2ecc237051d 0x294416885310822 0xcb441e45318952)) (q (w 0x188a196c8a90e6a 0x171c20387a115de 0x23f410181ff065a 0x22a43ca86890db6) (w 0x359c57c88b6865b 0x19d60368067107a 0x101c3d087750c45 0x80c0ff88670b8e))) (q (q (w 0x1b6c33a88fd065a 0xcb645487950d12 0x14a233ac763125d 0x19d440f45299b66) (w 0x15b449889ae8ceb 0x17ec33a46c58952 0x514710812e8ceb 0xbc71a893d1bf6)) (q (w 0x1b1636283708e4b 0x119c33381bd009d 0x23d46b88297010e 0x1b6407086c30cda) (w 0x102c4a686d10dae 0x8f41cb8133194a 0x20543e28677110a 0x22dc5558816809f))))) (q (q (q (q (w 0x20ea027c04f010f 0x162027c04f010e 0x194c49d80599ae2 0x83446482830d96) (w 0x2fc0cf41338422 0x374099882711d2 0x8f4106840b01c2 0x20543e28677110a)) (q (w 0x366c4bc84008267 0x28a4688419f8d2a 0x6f640b823d0512 0x67a108c5fb0f99) (w 0x5dc18281bb1a8a 0x4d4474892912e6 0x171c108823d0512 0x13c09984ff037a))) (q (q (w 0x15042fd86750d8a 0xbbc08c8826833f 0x67c33287f70512 0x19d4362804f0266) (w 0x20f2027c5410bf6 0x150402788071442 0x13e36286750bf6 0x100c18289390931)) (q (w 0x25cc09a81338da6 0x8f458884e91252 0x203449e805d0b8e 0x219441887bb10ce) (w 0x6f60c487c4833f 0x6543a587790659 0x8440c487b48423 0x1b140cf804f037a)))) (q (q (q (w 0xdc422e84ff0cea 0x13e2fd85850a82 0x4d422381770a51 0x67e2e3892912e6) (w 0x65405383310f95 0x30fa053c83b102a 0x2f6462381450a1a 0x201c0ca87cb0442)) (q (w 0x11dc06880a705de 0xb444de8c6d0822 0x12a42b689e7126e 0xe3c16c836e814f) (w 0x1d1c32b8d4500d2 0xf3c18c85b509ea 0x150423f847708f2 0x6fc1c7876a837b))) (q (q (w 0x18940e084db080a 0xa5c23381bd0d4a 0x1bec3cf893911ea 0x34407080dd0d86) (w 0x85c36886d30db2 0x6f611e8541194a 0x205444285411441 0x1a9c0358bfe837f)) (q (w 0x1a241118b6304de 0x221411e81bf09a2 0x35520dfc83b102a 0x38406e80bf088e) (w 0xbbc413892912e6 0x1f3414487e30b8e 0x13c3e780a7037e 0x4ca0dfc3710bf6)))))) (q (q (q (q (q (w 0x24a409a897301ae 0x24f42e382ef1622 0x6fc4328867101a 0x17ec02787cf014e) (w 0xd52027c37108ba 0x232411140a78bf6 0x1a2410486630267 0x4d640a887d114e)) (q (w 0x15a452286090445 0x11141d58771041e 0x93c39d88a9088e 0x17ec09a87dd072a) (w 0x1874053804f0a82 0x2b9444241bf8fa2 0x6f20e0c81510fa 0x204c581887f033e))) (q (q (w 0x205a0cfc5410382 0x88c144860704a6 0x22a422384450f2a 0x17ec0e0819f049e) (w 0x13c1b8854109fe 0x13e3e881bf014e 0x22a436885fb15b1 0x7a2027c04f10ca)) (q (w 0x343a053c15b0076 0x119c379404f809e 0x26640348735069e 0x1ee341807b1152) (w 0x84c03180690461 0x67e4538683041e 0xcec02a838911c9 0x3444dc8566837b)))) (q (q (q (w 0x30c3fa87f916ba 0x21942fc823d0fa6 0xbac2fd8829102a 0x6fe0278371066a) (w 0x706469893715a5 0x11042bf85e1102d 0x11423f89370423 0xbac2fc87d316fe)) (q (w 0x6f423c4217866a 0x110423f8ad3008a 0x17e40e087d30422 0xcd417585fb042e) (w 0x6f60df804f06e2 0x1f4c43380c3104d 0x203449e85f90382 0xcd417581bd103e))) (q (q (w 0x6f62fd8371009e 0x11f402a83cf0389 0x1fe425580ef19b6 0x17e43e980c30fea) (w 0x2dfc005804508fe 0x219443e823d0f5a 0x10c19a8829102a 0x50e0618142837f)) (q (w 0x1f4c52a88a90e69 0x1f720e0c47f0bf2 0xe245bf87cb030a 0xcd40e08ad3008a) (w 0x209c48987ee830b 0x17e43e980c31c2e 0x31443e58b7f008a 0x2184406893d047a))))) (q (q (q (q (w 0x6f40df8185103e 0xdc402783350bf6 0x15b42f2404f9a1e 0x1fec06b82ee830b) (w 0x24e4366882b102e 0x31140fe88fd0da6 0x127425184a10a5e 0x11da0dec47f0f1e)) (q (w 0x139c20883c715aa 0xeec58b8185137a 0x2b2441387e2837f 0x1f3c0df87cd1bde) (w 0x13c2fc87e1037a 0x20a2027c5fb06e2 0x15c43e64135826a 0x17ec0278135037b))) (q (q (w 0x25f2027cd0f0a82 0x1b7209ac1251b46 0x1f3406187cf1bde 0x6fe26487d30bf6) (w 0x3a22027cd0f009e 0x20a440a87f9047a 0x7162d288168383 0x2c7210bc28d16a1)) (q (w 0x1694409426f8bf6 0xbae2478d6485b3 0x2b8a177c0c30db9 0x119c52386e9088a) (w 0xcc60c98296865b 0x2a0a19dc5a51009 0x804393436f847a 0x80645486d101ae)))) (q (q (q (w 0x242a1b8c0bf0241 0x2662200c99901a2 0x2c62202c6831b56 0x21f2205c405017e) (w 0x359c5d744ab98c6 0x184a26dc11f11fa 0x27465544e980f2 0x6fc13744f5806a)) (q (w 0x4945e7897c837f 0x6fe0df8d0e84df 0x207440c8e45103d 0xc9e193884e89ff) (w 0x217c43b83450fe5 0x3474716434590a6 0x145fc450d909e 0x2c243e5850d014a))) (q (q (w 0x2e443e980bb068a 0x2b84073800f00aa 0x249c39484ff1276 0x39e09585fd037e) (w 0x2b9c262800d1bfd 0x2a5c19086d5010a 0x207c4118805181a 0x1cd440e88191052)) (q (w 0x4ae493893b1152 0x2d1a1a2cb451669 0x249c49d81271132 0x18417d845889ff) (w 0x249c38d84130e3e 0x20ba17dc8af115a 0x1f2c17d8851118a 0x59471580fe85f7))))))) (q (q (q (q (q (q (w 0x29400281b705f6 0x1ca449d85370566 0x2ec06080b7124e 0x13ec4e487d309fe) (w 0x143442f40ff837e 0x17f43e980ff113e 0x13ec4e489270e52 0x2f2c0a740ff837e)) (q (w 0x3fc405880d100e 0x1ca44ef80e70256 0x13ec4e489270e96 0x39e2c2861d037e) (w 0x206c02e83970f19 0x59c0a485fd0f66 0x20a440f8805010a 0x24c463340ff9032))) (q (q (w 0x24ec381808b00aa 0x153418c81bf124e 0x33442fe87d30ada 0x2a045c1bf09f6) (w 0x87c1e580ef1776 0x10440a289fb03a6 0x6144de8c6d059a 0x3174254808b095a)) (q (w 0x13ec668856d05d2 0x344537408b837e 0x6144de841103a6 0x22c47187e5095a) (w 0x15340c6831901fe 0x13ec2b68cd1136a 0x2752045c0e7037e 0x207c40288210bfa)))) (q (q (q (w 0x291c0a9815681df 0x1fcc3fc81ff1316 0x35c07083ed114e 0x6fc0ca806d12b6) (w 0x1a9c454878b0e6a 0x30ac58440ff8d12 0x3fc617412b906a 0x231207fc12b032a)) (q (w 0x35c3fc812b8882 0x4ac434415792b6 0x115c379412b90ee 0x1fe44628aed09e6) (w 0x6de454873510de 0x2140b380051339 0x18c32c812b036e 0x47c06080bb00aa))) (q (q (w 0x249c49d81571332 0x277c3e885fd0fa6 0x142a095c1bf0e96 0xb744538db91bae) (w 0x1b0442e88310fde 0x1f2c2fe87d30256 0x249c49d858501fe 0x22c07787a30e9a)) (q (w 0x2d6c5d7412b837e 0x5c042864b10ee 0xc6419f81f7000a 0x38406e88a708f2) (w 0x1c0c268819501a2 0x26dc5974157924e 0x20d4419819709e6 0xf3c3d1896702ae))))) (q (q (q (q (w 0x24c44a74157944e 0x136a0dbc2b30562 0x34e45ad898b02a6 0x1f2c0ab885f10ba) (w 0x1b4409584ad036e 0x1a9c493893b1152 0x12a404580ef0d12 0x85a095c1bf01ce)) (q (w 0x1ce447181bb152a 0x3fc60580d70e4e 0x24ec45486d10fca 0x20343448663124e) (w 0x1b2207fc815100e 0x24bc597828d052a 0x8dc2e286310aaa 0xf3c2da85af0482))) (q (q (w 0x305407f84ad144e 0x203c40688151022 0x1e8c4b380ef0256 0x6fc07384a90116) (w 0x99c15a408b8b0a 0x26bc594847101f6 0x2c5c2b68da10a62 0x3be2b8882881cf)) (q (w 0x88439240fb8116 0x9a407381fd043e 0xba404580db0666 0x15b42a689c919a2) (w 0x6a073c1bf09f6 0x39c25689bd0b8a 0x26d44e4818d01f6 0x6e04581bf09f6)))) (q (q (q (w 0x249c39480e5029d 0x39c2d2885881cf 0x39e45486d104d2 0x166407385a510c9) (w 0x22a4368826901de 0x9a42d281c081cf 0x1a2433188a90da2 0x2644279886e81f7)) (q (w 0xf3c2da82230b4a 0x259c45486d1144e 0x12b407d40ff8f46 0x12a4077823d01fe) (w 0x6fc045801b01ce 0x7ac35e827e8037 0xa74633822f03fa 0x1b6c3318055016e))) (q (q (w 0xf64395831706a6 0x22e0c680e518e2 0xac423f8b91163d 0x1f457e814518da) (w 0x21644278b47010a 0x26d42fe87d30116 0xc642b68cd118ba 0x1f627d88ef066a)) (q (w 0x311a045c48711fd 0x27ec10f80ab1966 0x61463682cd028a 0x13ec4778c5d0ada) (w 0x3bc37e84b881df 0x13ec4778335136a 0x3bc34987d281df 0x2054405808b0fca)))))) (q (q (q (q (q (w 0x26d40c68cd1101a 0x13ec47783350632 0xddc4fd407d80fa 0xf3c0c28437059a) (w 0x29e423580b708fe 0x1b2c49d8729023a 0x394483829d0fa6 0x2dd418c89b5031a)) (q (w 0x13ec4778b270ada 0x239c2d2408b847a 0x1f411e808b10b2 0x23bc0c683350f9e) (w 0x6c0df84fb136a 0x29943ae89fa80fb 0x1ecc1dc88eb150a 0x21409d87cb0312))) (q (q (w 0x5ea045c8231052 0x22c19d40ef96e6 0x1a243a586db13be 0x6fc414881f181a) (w 0x6d2045c07d0036 0x3c2ed8545098a 0x112207dca910826 0x141429b8305083a)) (q (w 0x268c16988af07f6 0xc641c183870712 0x1ca43a689df01f6 0x1d2c53480551276) (w 0x104c49384f30f46 0x2164437887701ca 0x1f4a07fc585037e 0xe1c1c482f10b4e)))) (q (q (q (w 0x279446b83410706 0x2cec453412b800a 0x4ac02a807711a2 0x4ec3e589271276) (w 0x18740df80ff010a 0x1de045807d0036 0x151453c835101f5 0x2ad429286968257)) (q (w 0xfec45985051196 0xee44d182d30f76 0xc6418f8383070e 0x3c3a689df0256) (w 0x1d2c39486db00aa 0x1a242098a910f46 0x217c432885d124e 0x4ae2c286c1109e))) (q (q (w 0x2e2c282845f0c05 0xe1c1c482d3172e 0x277c07d83190706 0x1d2c534874d12ce) (w 0x305420a80550f46 0x203c4058bcb1022 0x6fc09580ff00ee 0x1f400d85850c3a)) (q (w 0x35cc3e540778116 0x18742b880fe81f7 0x22c03b807d0036 0x8c455a8caa81ff) (w 0x2e40c9819b0da2 0x1e1c18a88a90d1e 0x219442e84131522 0x3fc427889f10be))))) (q (q (q (q (w 0x6c1b281bf00ee 0x256203bc08b00fa 0x200c2aa8e2b1262 0x21dc2ed8545031a) (w 0x35c71c847881ff 0xca453e412b81a2 0xe1c3a986f505a6 0x15401c864b0ca2)) (q (w 0x266408f80c10176 0xc6407787d30256 0x24ec22e83650b0a 0x53e3d1874d124e) (w 0x3fc0c983071029 0x259c4ef814f0bb6 0x13cc3d1874b0e9a 0x18740df886f10ee))) (q (q (w 0x19c207fc4a90b0a 0x1f3420e8085001a 0x18b41c280550242 0x38406e8a631346) (w 0x53e493893b01a2 0x24020abc5e31d11 0x274c531814515fa 0x55c3f284ad0bca)) (q (w 0x66c2aa87cb17da 0x30542ed8545032e 0x47c00780550bfa 0x24ec20e814f1332) (w 0x53e3448663124e 0x109c1628a5d05cd 0x1bbc1e7849b0326 0xd3c23b872d0ca6)))) (q (q (q (w 0x117406880d71ace 0x30405d86c908fe 0x190c200828b051a 0x169c2208a550696) (w 0xd9430e814f0fa6 0x249c38d88a90e6a 0x11fc284414f8fb6 0x1f4c2d38a550712)) (q (w 0x12a40a7831901de 0x169445487350086 0x22a43a586d113be 0x22c03b80ff037e) (w 0x1fba00dc01b00fa 0x1de06880d70b9a 0x1f5a03ec1f10f95 0x15ec414401b8036))) (q (q (w 0x17f419d408b903e 0x207445486d10116 0x9b4738408b9052 0x226c40a8413001e) (w 0x24ec42c886f1076 0x22744f140ef924e 0x3fe3e985a70882 0x6fc00d80ef132a)) (q (w 0x55e2788858829f 0x1b440a782690b4a 0xb74512414f9152 0x5ee05d83d91672) (w 0x172c0dd88bb0d35 0x20344a387871556 0x1a40bd87d30bfa 0x27c42098a910daa)))))))) (q (q (q (q (q (q (q (w 0x227c432885d1062 0x1b4400d814f109e 0x1c0c49d88a90f16 0x6fc49387290e36) (w 0x5ee05d88dc829f 0x3c0bd8e710905 0x216444d80e50826 0x6161b289271276)) (q (w 0x2da46388c0b0e5d 0xe7c14585c90632 0x10242c588a314be 0x29541c4834b0ec2) (w 0x17f43e985a70882 0x22a43c58735010a 0x65e1b289270e52 0x16b42d589ad16cd))) (q (q (w 0x29e423589610902 0x22a43c58039006e 0x1e8c3a689270e52 0x19a4370832a836b) (w 0xaf4655806f098a 0x1a84007817b036a 0x147c2098a9114d2 0x203c4058bcb1026)) (q (w 0x65c2d281bf1152 0x6fc45486d1030a 0xd1c5e1406f86ca 0x3c54d8c710176) (w 0x83c109822a82f7 0x2aac3c38c510b96 0x1f4c2fe880d128e 0x21842098a9102f6)))) (q (q (q (w 0x1bc427889f10ca 0x1e2c394814f06ca 0x18740df88a9124e 0x1be04585410036) (w 0x229a045c063023d 0x1f4c2fe88150266 0x21bc41d84ab1256 0x22a439a887d1052)) (q (w 0x198c493871b0e06 0x19bc40a41338d12 0x4ac0c6878702f7 0x219409983350aa6) (w 0x11742a084fb1052 0x61649687d28267 0x203a0cbc5fd0fa2 0x22a436881b58b4a))) (q (q (w 0x291c2228914836f 0x7c61ca824f186a 0x1f740cb81b70b2e 0x4cc22e85410c3a) (w 0x1cd4368801b00de 0x65e0df88a90ee2 0x357c3e983890b4d 0x32da10fc0850bfa)) (q (w 0x1ef43c3807901a2 0x12b47434267901e 0xe2463f8ad300f2 0x87c133851f0b1a) (w 0x63447187dd0d42 0xcd42a685530aaa 0x22a43b881970922 0x1bc09984fb0f9e))))) (q (q (q (q (w 0xb220cbc1bf0036 0xf3c18c80cb0232 0x1fbc25681d308f2 0x99e16e80d101ae) (w 0x99c4cc80b70349 0x1f4c16e8897028e 0x22a4368885d0bfa 0x198c3d1874d103e)) (q (w 0x4cc0dc88310d12 0x1b4400d886100de 0x6960df81971152 0xe243f784ad15a5) (w 0x15540c6858d11c6 0x69419a854d0aa6 0x2184454851f0ee2 0x4cc0cb881f10ba))) (q (q (w 0x1bc00d81bf09f6 0x3be077882880df 0x9a407785fd01fd 0x20a2077c01b037e) (w 0x39c40940ff82ae 0x1012073c06f0036 0x1a0437480b31ae2 0xc42828b0105c2)) (q (w 0x147c279820f0426 0x6dc5b083ab088a 0x39c1ca824f186a 0x3fc5238355029e) (w 0x1cd407782bd0b32 0x277c3d1874d1152 0x39e0df801b0e96 0x3be0df801b0cdd)))) (q (q (q (w 0x66c6558a770461 0x2e418a87870326 0x20540728413017e 0x1b4442c88771136) (w 0x3fe493893b1152 0xcc18c84c51955 0xd940ec8969070e 0x112c2f1403380aa)) (q (w 0x1f2c2268a7100c2 0x29b434782d30066 0x202c60a84151522 0x1e8c3a68811101e) (w 0x1f7435086890cc6 0xd94077835501fe 0x6fc03788a901ce 0xd5407f85a50036))) (q (q (w 0x1b44073836501de 0x1a02019c06f1152 0x2c04262864b07aa 0x3474018867905ae) (w 0x249c3948831064e 0x7ea073c85f109e 0x39c63187cb0a72 0xb4c00c8055028e)) (q (w 0x2184536841316c2 0x217c40f886510ba 0xcc360884f113e 0x1d2c4ef87a30e9a) (w 0xce0df801b00de 0x1cc2073c1bf0cdd 0xc4580849b0816 0x13cc61a84030402)))))) (q (q (q (q (q (w 0x21f441d8b0d102a 0x22a439a886f10ee 0x84c00c80b281ff 0x29b40188b01041e) (w 0x291c1ca8c350366 0x20444038c1516c2 0x147c4ef88a90e6a 0x2222018c7a30e9a)) (q (w 0x2dc21c87db09e6 0x1a2c13a858b0fa6 0x147c018823d0512 0xd5407f87dd036e) (w 0x197430e80ef057a 0x277c3d189670e9a 0x6fc00d806f0e96 0x282a018c03308ba))) (q (q (w 0x17141e78475065e 0x8f425685b10b6a 0x21dc40a81c109e6 0x198c3d1896710de) (w 0x2c0437640b38d12 0x169c5cb83fb088e 0xd941c488c1115e 0x285415e87ca81df)) (q (w 0x29b4169801901de 0x20443d88c1516c2 0x22a4350874b13be 0x6fc3d1874d036e) (w 0xd5405987dd0ae2 0x6c037803101ce 0x152a018c033037e 0xdac3e585930af2)))) (q (q (q (w 0x1dc44188c6306d2 0x15ba059c0551152 0x154059804318c6 0x2d8444a811f028e) (w 0x2174430807714da 0x1b0442f881f10ca 0x259c4ef80330062 0x1e8c3a5893b0e9a)) (q (w 0x6fc00d806f124e 0x20742e38cd68037 0x22a43ca88291056 0x20ec07285d68063) (w 0x7e2019c859110a 0x1fdc3e5822102ce 0x104c6e185d700aa 0x1be493893b01ca))) (q (q (w 0xd3c537828d09a9 0xcb451584070c46 0x1bc42d85c708ce 0x1e5439a86d10b0a) (w 0x1b3441e406f9152 0x214006806f165a 0x22a43ca80310066 0x101c074821680df)) (q (w 0x2a543078a2b116e 0x219443388311b86 0x1b44427889f103e 0x249c49d88a90f2a) (w 0x1de00d86890cc6 0x249c39480e5066d 0x216c588880a8167 0x1bc019864f0166))))) (q (q (q (q (w 0x1b442c280770062 0xc600d81bf1152 0x27542fe85711009 0xce0df88291042) (w 0x17f40a38e2f0fa5 0x1ec4e0406f84fe 0x2c8203bc83b016e 0x1bc11785b10b9e)) (q (w 0x198c3d189670e9a 0x36f4311406f8d12 0x38aa059cb210b52 0x8dc0a28b63031a) (w 0x1dc03780b304aa 0x150427d81d918ba 0x1a2433187950b0a 0x1cd441d846710de))) (q (q (w 0x1b4451581750502 0x11b2037c8b71152 0x173c11b8a571962 0x6540ff80d1051e) (w 0x22dc0ba806f0f96 0x1b44442883b1456 0x1be13488a90f2a 0x22dc31282eb0c45)) (q (w 0x291c3f185c708ce 0x1e5439a85850a82 0x124c6de40779152 0x101c3128623051a) (w 0x27ac059ca2b116e 0x15040378077107a 0x22a43ca86d10b0a 0x13440358bae80df)))) (q (q (q (w 0x8f4510828316c6 0x221440a8a2b116e 0x36f2035c8a90da2 0x101c03bc623051a) (w 0x7142e384671456 0x1bc327806b010e 0x1cd436885850066 0xc400d88a90f2a)) (q (w 0x36fa018c1bf0a82 0x101c3128623051a 0xce2e38a2b116e 0xc4035c86510ce) (w 0x6c45486d10f2a 0x1eba018c5850a82 0x221442c8dd101ca 0x356c23f804480df))) (q (q (w 0x28842aa88150c7a 0x124419a81d90a9a 0x221445b81fd00de 0x712022c5411052) (w 0x216c4cb87d30bfa 0x2ca037c8a90da2 0x1e54368806f0b8e 0x183c0e240879152)) (q (w 0xcd410f854d0aaa 0x150427d8045010e 0x6fc45487950da2 0x22a4368879500d6) (w 0xc42c285410036 0x24e4503887a8063 0x1b4436986c3120a 0x1ae289800a808b))))))) (q (q (q (q (q (q (w 0x1f8a043c04308c6 0xa3434d40b38036 0x25cc01b81bb080e 0x283c3af829b008a) (w 0x310c2e380e5090a 0x111c129860c808b 0x22d43c58795088a 0x208428f85c71152)) (q (w 0x39e41488251056 0x27cc248804300d5 0x7c441e806f1586 0x21fc45487350ee2) (w 0x150427d8871110a 0x21f4572817a80d7 0x214445a885480df 0x2b9440540e99552))) (q (q (w 0x17f402280ef90aa 0x171c07484410fa6 0x2962022c1bf00de 0x17f42c487d3030a) (w 0x22dc39a87950c46 0x2143bb87dd1152 0x117403785c709f6 0x6fc073806b008a)) (q (w 0x11600d85410062 0x2c0c45a844704a5 0x88c0db8795091e 0x1142e388a90c92) (w 0x6fc073806b00de 0x1f5c01885410036 0x15741ce83a68063 0xcb445387190e76)))) (q (q (q (w 0x1abc35887091a8a 0x169412140458d5a 0x26b42d880a1008a 0x1e2c3a68967080e) (w 0x1e8c2c286db11ea 0x171c4938a0d1152 0x208460680e70d12 0x11641488231056)) (q (w 0x151a035c5d90b61 0xa3a037c1930abe 0x9a403540e78b9e 0x5d43d1896701ce) (w 0x52c50b406b84d2 0x264c07080dd046e 0x21dc3e588031612 0x22dc035822281cf))) (q (q (w 0x194c02c8b5080d7 0x20542b3828301c2 0x1bc07381d900d6 0x24ec33189df02ea) (w 0x1a243a588b70446 0x21bc43b892709e6 0xc402280b30b0a 0x1da02cc1bf0036)) (q (w 0x88c3ca84930516 0x1ae45488b70c92 0x1de0b38bed18c9 0x1dc3e58d8b1611) (w 0x188c2aa81c300d6 0x1e540fe828b051a 0x3445488b70446 0x245a03bc585010a))))) (q (q (q (q (w 0x2b0460a880f135a 0x123c144828b051a 0x1e2c3ca874d0926 0x1e8c324822300d6) (w 0x171c03b85c71152 0x1142c280b300b2 0x1160df801b0062 0x14ec2ab80cf1a91)) (q (w 0x21bc43b887d0ffe 0x16645487950ee2 0x26b2035c3ad10e5 0x161c435891709e6) (w 0x124c24781c300d6 0x171c20386490c46 0x22dc515817500b2 0x1e2c3ca874d0fc6))) (q (q (w 0x11445487a30da2 0x116018801b037e 0x5d458083ff122d 0x1e8420389ad1582) (w 0x1e543a689df0446 0x22dc50686d10f16 0x171c45487a30e96 0x217c432885d10ce)) (q (w 0x6c01880450d82 0x70c2a3401b837e 0x1742ee40318326 0x2c40c87b307d6) (w 0xf1c4c283c10192 0x160c0108389076a 0x22a436885a5100a 0x13ec4da81ad0ada)))) (q (q (q (w 0x14c41a140458726 0x29bc0fe80d11b42 0x26d40c6856d114e 0x33440d88b75008a) (w 0x1f8c00d81bf09f6 0x90436440458fc2 0x1f243ed80d71d12 0xa3414586890cc6)) (q (w 0xac44a740598446 0x1f340fe81bf187a 0x1ac56687ca80d7 0x169402c84b71b4a) (w 0x22a436887cf114e 0x1f8c02287e10036 0x238c1158db8808b 0x186202cc9271276))) (q (q (w 0x4dc4f484ed0aaa 0x1643e484b703ae 0x854104820f0f56 0x1dc43ee87d90a3e) (w 0x229c146828b1152 0x1143f085410446 0x1663e7801b037e 0x1a1c536801919a5)) (q (w 0x13cc5b080310412 0xa343ed87dd0fb2 0x88c45385a50516 0x1143f087cf00b2) (w 0x1e8c3a688a90da2 0x1f8c0df874b13be 0x115c2ac858c808b 0x1e5401987e080b3)))))) (q (q (q (q (q (w 0x161402288a90da2 0x2e740c140338a82 0x26b41e986e880d7 0x7b4279865b0fa6) (w 0x22a43c587db0fb2 0xd440e187a30e9a 0x1e540ba828b0c46 0x22a445b82230f42)) (q (w 0x6c01987e10b8e 0x1f4a019c045037e 0x7b4451813d0e86 0xd440e187dd0fb2) (w 0x1e540ba828b0c46 0x22dc11187a10f16 0x6c3f085c71152 0x6e02281bf0066))) (q (q (w 0x28bc04c82370d91 0x7f407d40339332 0xe5417e8c34808b 0xef450989f680ef) (w 0x2ce25b834d026e 0xe12064c8f70f9d 0xb4c41d80e79346 0x149c1f280cb00aa)) (q (w 0x117474088150186 0x3a6493893b10de 0x1bcc65582150eb5 0x4ec40a8c290a4e) (w 0x341a787ad03b2 0x20ec19a80430016 0xc6406e80e1110e 0x1c6c381893b1152)))) (q (q (q (w 0x3a046f740fb924e 0x219405987c50efa 0x1f4c074887d01f6 0x2344fe83cf07d2) (w 0x4ac3fc84ad03a6 0x35c068886f110a 0x2ce49e8222811b 0x6f406bc01b1d01)) (q (w 0x6c06487cf011a 0x83c118408d837e 0x3a645380630426 0x23400d8e810415) (w 0x110436388128037 0x3ee37587ca811b 0x2954320847f199d 0x4ae052886481ff))) (q (q (w 0x1da203ac0750f95 0x4ce1da81d10f12 0x22a43688def1455 0x229a00dc0d70036) (w 0x101c06bcd9d176a 0xdd209bc8a90da2 0x4ee06083631662 0x32da0a7c055023d)) (q (w 0x1ccc29380d100aa 0x135c0608a2482af 0x24ec3d382dd08e6 0x249c394871b0e06) (w 0x616455801a82f7 0x64e43784d710b1 0x10f445284d70931 0x97473581930886))))) (q (q (q (q (w 0x2e444bf8ca30872 0x4a43e98125022a 0x1c6c45487950262 0x24220c9c4c9124e) (w 0x1e9c12f8403022e 0xb7454d84d708e6 0x1f4c43788591076 0x249c394871b1276)) (q (w 0x6fc3ec41978992 0x6960bd87d48337 0x65c26487d30336 0x6fc00d81850326) (w 0x11fc13741938fa2 0x1f5426487d31536 0x61400d81930192 0x1c5422188ec8193))) (q (q (w 0xb2408b806900c6 0x64e26487d308d6 0xf4418d874311e5 0x22a43c58a1b08d2) (w 0x1e0c3a389270e52 0x117c59c41ad8e7a 0x6b457b81930e86 0x1ca438d87030e8e)) (q (w 0x13243e982dd124e 0xc8457b8192835b 0x13243e982dd18ea 0xb0c1a589148327) (w 0x23b400888968367 0x1084221841f0246 0x187c15c8c68836f 0x73a0dec8a3156e)))) (q (q (q (w 0xd8a0e0c28b0ba6 0xc8c08b80c10606 0x1ca438181930e2a 0xf6c3d1874d124e) (w 0x1f420e1c4c90fa6 0x11a418c81c31696 0x13bc23f84391436 0x4944be83c71b4a)) (q (w 0x13244938729131a 0x2adc15c8592839f 0x97427684390712 0x75e28f8125096e) (w 0x1c0c0c981ad09ed 0x330c53689270e52 0x1f7428f81d7107a 0x1dc44c684c90fa6))) (q (q (w 0x64e3d1874d1152 0x1f845be81cf0fb9 0x6c06481850336 0x6dc0e141ad837e) (w 0x13243e9838d0646 0x147c49d88a90ee2 0x11a450d87a30e9a 0x64c3e889270e52)) (q (w 0x66c3f08b7d039e 0x6fc00d80c9030a 0x7042b141b7835a 0x122c24481bd0886) (w 0x1dc436887d3036e 0x64c45487950f16 0x3240c28b7d039e 0x13240cd87e1035a))))))))) (q (q (q (q (q (q (q (q (w 0x1f8a0c9c1bf0036 0x1dc44c687dd03ae 0x1f845be81cf1152 0x6c06481850336) (w 0x1d0412241ad837e 0x8d40e082db0886 0x1f3c589887b0ba2 0x1e2c3688a1b07b6)) (q (w 0x1a2433188a90f2a 0x163430f85f2836f 0x12240de8443074a 0x4b43e981b70916) (w 0x22a43c587710262 0x1f7428f83650992 0x2df40e78193035a 0x66c0c280c90fc2))) (q (q (w 0x3263ea81bf0036 0xeec4c681d70fb9 0x1dc43f081250fb2 0x2ae423a41939152) (w 0x10b421c83cf117e 0x2ce20d6c4a30856 0x22fc23a8439079e 0xd8c16483890632)) (q (w 0x49416e81ad022e 0x1c6c38184c90fa6 0x66c3e884a3124e 0x32400d8185131a) (w 0x1f8c0de87fe8337 0x2b4c21c87db0fba 0x1f844be83b7117e 0x4d40cd87d90326)))) (q (q (q (w 0x1e540c2898d0946 0x49445487710f16 0x6e064801b037e 0x30c02940c98bda) (w 0x1cc41f6849a826b 0x67c20584030232 0x38407288af0e76 0xb020c2c7071796)) (q (w 0xdc20c9c2870426 0x17c400d419b80d2 0x17bc13687d2833f 0x207440c88050336) (w 0x6b6493893b1042 0x28ac036828309b5 0x202c42d8a210336 0x24ec45486d1105e))) (q (q (w 0x29fc4c741b7924e 0x3c53483a90bae 0x6dc548841301ca 0x13ec2a089c9035a) (w 0x263a0dbc9271276 0x20145b680770e66 0x1cd440e8819104a 0x249c381893b1152)) (q (w 0x6fe2f7801a837b 0x66c0748185023d 0x278c417880b10aa 0x3a6493893b01de) (w 0x10ec05d84b5100d 0x1f4c0618e2d13ea 0x104c07281bf001e 0x6dc0de80e91522))))) (q (q (q (q (w 0x32400d89270e52 0x6c6908541033e 0x3be0d6801a81d3 0x24ec072867f131d) (w 0x3bc00d89270e52 0x3a40cf80c90faa 0x3a63eb801b1a42 0xd3c077c6f31189)) (q (w 0xfb4341811f0182 0x1220c2c9271276 0x1e7407781050716 0x249c38d82dd164a) (w 0xe545768048835b 0xb744548735035a 0x12423380ee8093 0x61403480630cb2))) (q (q (w 0x22a439a82dd164a 0x2d4a024c9270e36 0x49c3bf83cf0876 0x30ac08c8d6703a6) (w 0x1e8c4b3881901a2 0xc415d40ef8c3a 0x2bb2018c4f30446 0x71c32c81cb0716)) (q (w 0x10fc59280cb00c6 0x30c29387330336 0x206440289f905ba 0x24ec45487351042) (w 0x5620c2c9270e36 0x249c49d823d0186 0x1f340acc7a30cba 0x5f421c89f8835b)))) (q (q (q (w 0x1f4c0c281ad1066 0x6c0cf80c90bde 0x6de5108878835b 0x3041a7808b0cb1) (w 0x119c03d86f3164a 0x203c40b89f905ba 0x24ec454873502b2 0x11203dc9270e36)) (q (w 0x2d8c02a81471a2a 0x8f429386f9116e 0x61403d8807107a 0x19740d685ef0fa6) (w 0x32449387a31276 0x301a022c19f0036 0xc4453408b97fe 0x282c5a086308063))) (q (q (w 0x16c42da85c5079e 0x203c0248806835b 0x179c2b2858e8093 0x13cc28089870de6) (w 0x3bc41988371a2a 0x44141865902b2 0x88c01a80dd02e2 0x30c29387330df2)) (q (w 0x1f4c4fa81850092 0x24ec32e8663037e 0x249c3d186890ee2 0x6c30080c91152) (w 0x1140cf80e908ba 0x3be56f8caa8093 0x4468a803501ba 0x1be42938733106e)))))) (q (q (q (q (q (w 0x1f4c0c287cd00f6 0x1e8c49d865d0bde 0x11402480c9124e 0x100203dc19f0036) (w 0x8f44c941718882 0x233a0dec7db030b 0x225a0e0c387178a 0x2fc0aa86830026)) (q (w 0x1cea0e1c7a30e9a 0x1b1a0d9c39b0366 0x345413c41cb9012 0x111c53d41cf89a2) (w 0xee403c83a083a7 0x9e4248897480f3 0x12520e7c7cb039e 0x2d3c65a862905fe))) (q (q (w 0x51c655865901d6 0x10c135899d047e 0x1d34454873508ba 0x303436f81d90f46) (w 0x208c341868f00aa 0x2baa0ebc3651042 0x7e606180bf0172 0x15820fdc5f50471)) (q (w 0x1974341827900ce 0x28140fd420b8f46 0x2d3c291823f0466 0x20840a88b6504f2) (w 0x1d3432e8823100a 0x6ec34e41fb8f46 0x46435189330076 0x6ca10bc0b9017e)))) (q (q (q (w 0x2e1a0d9c8a90ee2 0x18e031811f007a 0x87e69480550d05 0x8863e884390f25) (w 0x1e1422281b30d01 0x29043e841b383a6 0xf3c68385da83a7 0x8ae3d189670b6a)) (q (w 0x8a61da82291b25 0x18cc2738533146d 0x1f2a118c3b505ee 0x5a43e5416582ca) (w 0x1fe0ec807e82d3 0x1f2a0d4c1a90f95 0x5843e541ef83de 0x7ae0f587ca82c3))) (q (q (w 0x1f2a11ac9570f95 0x280c3e5423797a6 0x9160ec8b068483 0x1f2a129cc3d0f95) (w 0x2f343e5425d9872 0x9b667e87ca84cf 0x1f2a13accef0f95 0x275c3e5428d9a12)) (q (w 0xa560ec8490851f 0x334214dce2b0f95 0x7643cb429d83b2 0xace6a587ca8563) (w 0x260a15acb950f95 0x35743e542c183b2 0xb160ec86048587 0x1f2a164c9490f95))))) (q (q (q (q (w 0x18e43e542d7987e 0xb9e17a87ca85b7 0x1f2a174c8810f95 0x2243e542eb8e46) (w 0xbd63f587ca8113 0x1f2a0d7c1af0f95 0x26ec3e542f79466 0x7ce0f987ca85f7)) (q (w 0x1f2a0afc15f0f95 0xdec3e542fd92aa 0xc1626587ca8607 0x1f2a113c1d9044d) (w 0x2c3c3e54307949e 0x58e0b187ca862b 0x1f2a18bc3c90f95 0x19cc3e5416b82d6))) (q (q (w 0xc8e29687ca8637 0x1f2a0b3c1670f95 0x4fc3e543278dca 0xca61ae87ca827f) (w 0x1f2a195c5bf0f95 0x288c3e5432d8b86 0x9ae13587ca8667 0x1f2a0a4c1490f95)) (q (w 0x75c3e540218042 0x1e603c87ca83af 0x1f2a0e7c1d9039d 0x7043e541d9942a) (w 0xcde27487ca8383 0x1f4a043c0870f95 0x3fc3e9433b8992 0x6cc3a6868c81ff)))) (q (q (q (w 0x1920d9c51f0f46 0x2d3425e40658476 0x23c42768a8912c6 0x55427a4341876a) (w 0x1df439985271506 0x1afc4618821104a 0x1afc699836f0d12 0x26a20aac3650d12)) (q (w 0x37c1ec80cb0026 0x32dc029881d087e 0x30c068803500aa 0x207c41287330a4e) (w 0x1a2446188a90e6a 0x1aca009c7d306ca 0x362c3b286f30aca 0xd3c655889f00a6))) (q (q (w 0x37402a8011196e 0x30c37c80d1006a 0x1f4c1b287330a4e 0x55414382830026) (w 0x22a43b885ef0fa6 0x6c34486bf1186 0x376629800a8027 0x4e00d80131a41)) (q (w 0x6fc3e9804912f5 0x3484009854104d2 0x4e1d988ab0036 0x12611d80c50c95) (w 0x301a009c8ab0025 0x19658a883700ca 0x1be439980111b15 0x232445341558a4e))))))) (q (q (q (q (q (q (w 0xbbe344866305de 0x6fc3e987cf0a82 0x15cc4ff83d6837f 0xb741b683190a9a) (w 0x243c19d88211032 0xd0e0928b990712 0x27fc4be8aa71319 0x6c0df834787ae)) (q (w 0x6fe00d8d210026 0x6fa1a6cc631049 0xd0c009434f8766 0x13ec00d89270e06) (w 0x3c3254343869e 0x544499823b04f2 0xa5c0c78d990ca6 0x1f0c143828303c2))) (q (q (w 0x63e11e833b0412 0xcec1a1890f00ca 0x1504134834f024a 0x1b44009861d0c02) (w 0x1a2433186bf1152 0x6c0df87a312ce 0x1f8a009c01b1a42 0x4c2a080659442)) (q (w 0xa43ee41bf8f9e 0x22ac0dfc1bf0026 0x26341e1897c8413 0x39ac5464297824a) (w 0xf0c3d943439442 0xd3e0928577025a 0x128c24e83bd1471 0x27844ff8d9309d6)))) (q (q (q (w 0x12ba1a9c4c9024a 0x2a342b583c301ca 0x4c3ee834f06a6 0x4e092801b0412) (w 0x8ec06281e10c95 0x6fa072cbff04f2 0x55c3e940138026 0x230c10087fb010e)) (q (w 0x348400d40878d12 0x13aa009c01302af 0x35bc4ff8d93123e 0xd9452187fc837f) (w 0x2bfc3fe80868403 0x15041a18a2106ca 0x6c00984fb0402 0x1846b8808a810f))) (q (q (w 0x395442d8a9102a2 0x362413c408b90e2 0x7fc101828303c2 0x20c45b8a2b02a2) (w 0x8f404382950116 0x1a9c45486d10f9e 0x1a2433186bf1186 0x6c00984fb0402)) (q (w 0xc1a043c1570107 0x1554390408b8baa 0x55e2a9854f0632 0x21a03cc62700f1) (w 0x132411440879156 0x4c0438083024a 0x20e00d8d210036 0x26d2022c045103d))))) (q (q (q (q (w 0x56443340879d16 0x17bc3e98a21107a 0x15043448663010e 0x6c022823d09f6) (w 0x348445580130106 0x12413c41598036 0x30c0e7404997fe 0x1afc22e85ef0fa6)) (q (w 0x3a4134801b0d12 0x13ec0418045047a 0x348445581590026 0x21c03240458036) (w 0x1a2433187cf047a 0x19600984fb0a82 0x28ac0f081db0091 0x1f4c3f188b716c6))) (q (q (w 0x198c3e7823d0bde 0x1a2436886a70d7e 0x13ec032829d1152 0x6c69080130036) (w 0x12342b587ce8093 0x4c0228049024a 0x12409284b10036 0x3484009801b008a)) (q (w 0x11602780138036 0x1afc331863f0d9d 0x2dd41c940498db6 0x1ec40f404f8362) (w 0x17b402240658a2a 0x30c13540138026 0x30c0eb8732808b 0x1a244618825103e)))) (q (q (q (w 0x6c2f787d30026 0x20e166843480f7 0x8f4022c0130089 0x17bc3e9804300f6) (w 0x13435b407b8036 0x3440a38009158e 0x1ccc37c804500aa 0x19411e80c30d06)) (q (w 0x230c2f787d300f6 0x2600d86890d7e 0xca022c3b110a5 0x22a4368819311ee) (w 0x11600980450067 0x2402287651519 0x38454640098f9e 0xcec34486bf160a))) (q (q (w 0x1d2c4ef806f047a 0x13cc2da83dd0b62 0xcec11e87a312ce 0x264558008808b) (w 0x21dc41a81f110d1 0x1dc439a885f10e6 0xc4435404d9152 0x259c3a589df0e9a)) (q (w 0xbbc4c740318f46 0x2d7c43540658036 0x12840fa81ac80f7 0x2400987a312ce) (w 0x1f4a043c7cf047a 0x1bc2e781ed02aa 0x1a2435f88c30fc6 0x259c2d8874b13be)))))) (q (q (q (q (q (w 0x1b440c9823d0f46 0x1f643ee84f31152 0x21c037c1b70012 0x2b22043c7cf0026) (w 0x1943e740e18bde 0x1804019803080cb 0x21c30e80650036 0x1f3c009806f0f9e)) (q (w 0xce00987da8063 0x22a436885a50fc1 0x1be1a3801a80cb 0x1efa043c0310012) (w 0x4943aa812d0786 0x1f6402287e281d3 0x1f3c004801b01d2 0x260098031010e))) (q (q (w 0x264c0194031869a 0x240188045847a 0x21e12c8a0c8063 0x78c21289890b6a) (w 0x269c29180c5017a 0x208c41281fb02a2 0x9a44108c0d16ca 0x259c3a686890d4e)) (q (w 0x2f600480130f46 0x21cc0c782890f85 0x198c35f88a90da2 0x4c3d189670d12) (w 0xcec05e861d0012 0xcec05e81850062 0x2062018c0090062 0xdac1c480550702)))) (q (q (q (w 0x243454582d30632 0x20ac0a889a71462 0x20846068823104a 0x1a2435388a90ee2) (w 0x1d2c4ef87a30e9a 0x2f601880090026 0x24009802910e5 0x39419d40298062)) (q (w 0x21a4014804902a2 0x2f411e818510f2 0x1afc33180090062 0x2600986890d4e) (w 0x1f1a014ca2d15b5 0x494559812d0786 0x348406480088063 0x294c51340098036))) (q (q (w 0x250a024c4a10952 0x369205ec14703fa 0x7fc46340c5896e 0xcc415d40e58322) (w 0x301c05e802e82ab 0x1a2435f80db0026 0x13cc0aa40bd8012 0x8f43a686890cc6)) (q (w 0x1f640aac7a312ce 0x6c300861d0b0a 0x1f3c01980bd0012 0x6c2f6801b1a42) (w 0x11602287ce8067 0xce00d8d210066 0xca05ec0e50575 0xce019806f1156))))) (q (q (q (q (w 0x1be1658b571645 0x1a2446180571141 0x5560aa887080af 0x7f40c68c990f01) (w 0x88c0aa88b716c6 0x9a43e7823d036e 0x4c01980090b0a 0x36ea019c0650c02)) (q (w 0x3941118283050e 0x208c606882102a2 0x1a2435380090b0a 0x6f400987a30e9a) (w 0x4c03286010066 0x12343f640139156 0x6c4be887b0786 0x1a2433180130012))) (q (q (w 0x1f3c11e8033024a 0x2cdc5bc4009808a 0x268c073838305a6 0x6c0048d208027) (w 0x6e4d18b708013 0xce1e386271b0d 0x263e680c90011 0x20a014c9370051)) (q (w 0x67c0044045859e 0x20e66489688013 0xe0a064ca5d0fb1 0xc644e540e596f2) (w 0x356468c87d081cf 0x2140b3814882ab 0xce019897c82b3 0x1efc0c2c3970b4d)))) (q (q (q (w 0x12ea0c7c877106a 0x17f4207419f8516 0x249c38d88b8836f 0x21e466188b2837b) (w 0xa4c00441cf90e2 0xabc5268b1c83af 0x78600484fb062e 0x3fe4bb80ff0fc1)) (q (w 0x25dc0f886f11095 0x24f407f8e35049e 0xabc52681831606 0x1b442a0845d0c3a) (w 0x1c0445487710e6a 0x229a07fc0090c6a 0xbdc07a81fd149a 0x7c60048875054a))) (q (q (w 0x203c0fac5a510dd 0xabc07f8a4d03f7 0x2445486d103c2 0x3fc2de831681ff) (w 0x3fe00481e103e2 0xcd40e089dd01b9 0x376004887502c6 0x2cf42c8821d1269)) (q (w 0x1f7445481f10ee2 0x220c19a800903fa 0xc5c2a982d70aaa 0x21d427d82c9065a) (w 0x3fc740800901fe 0x13ec74080dc81ff 0x376004833511b2 0x786004876f100d)))))))) (q (q (q (q (q (w 0x244d080af0409 0x2c31d814483e3 0x2443a836d126a 0xb745aa811c840b) (w 0x224437d81e1040a 0x3dc0fe88fd0da2 0xa9415482f701a2 0x29342f787d303e2)) (q (w 0x154c16b82af0632 0x13ec16483170566 0x2406e80ff10ea 0x3fc2f880ff1a42) (w 0x786157800881ff 0xc644588a5d0f7d 0x18a41c4837f03b2 0x18b42f2847f0e76))) (q (q (w 0x1cd44918a630afa 0x76600485ff1152 0x21f2102c2a10011 0x1b44104c8130b4a) (w 0x16472342299152 0x1b044a381c30a0a 0x219442e885f112a 0xbe411481d9101a)) (q (w 0x8144918a6305a2 0x1e2c3b885ff083a 0x18d44e8874f1152 0x16607f818d06ca) (w 0x30d40e1ce350445 0x2cbc2aa85e508fe 0x298c0fd88a90e6a 0x8a415088a90da2)))) (q (q (q (w 0x6e20ecc009031a 0x108c43741b98da2 0x1f4c3e689f50d16 0x22a411481b903b2) (w 0x3fc02c861d009a 0x1640f08a4c80b3 0x2d842ea870c80b3 0x1a8440788110f62)) (q (w 0x60c581893d0512 0x1d3c45486d10fc2 0x34120ecca4d0c6a 0x88c2d282130516) (w 0x22a4368855b114e 0x7ec52281c283f7 0x147c5b08a6d0032 0x18d43a788a90ee2))) (q (q (w 0x1b443f081b509e6 0x1b440dc82091152 0x293430e804d1152 0xabc0ec8009055e) (w 0x6600480ff00b2 0x21e442b89910fbd 0x22a43c5881110ee 0x16626485fe809b)) (q (w 0x6d642e89c3165d 0x1b440dcc5870389 0x3fc3f0804d1152 0x82400c85ff0992) (w 0x22a436885ff0992 0x1ccc73185268033 0x29742fa8319102e 0x145c3f841c38fa6))))) (q (q (w 0x1dfa0e2c5f51066 0xf3c4cc8b531ae2 0xc6423c847501a2 0x13cc23f84030bb6) (w 0x21c41278c3500c6 0x22a439a8817107a 0x18d438086891186 0x7140ecc7a312ce)) (w 0x38b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17531416866987303042629638),(4,186),(9,7261726632733512506316498951528486),(12,614090803521236694732110716974),(13,5111783787106199810167836115632335),(14,1053970420540760265),(15,963884132261617799),(16,1058469619772219438),(18,136904298848289),(19,1058448726903808046),(20,5132066196407619976145780923236467),(21,458800),(22,1139547611097399503),(23,3758489632),(24,1135044010395533345),(25,1085491215992209441),(32,14161666199),(33,14698537099),(34,9335174029561348972757),(36,5132063720829772887313235498877043),(37,995415378242396315),(38,623996742056138889707431813226),(39,76473708761182573151125619),(40,70730646931578211273465906),(41,554663031952743786334015193110),(43,481939038346027019),(44,1117019163639832609),(47,1288055334098911249),(49,100955857984391787460165643),(50,16643448864),(53,563013732343939104),(55,9335151512112833700045),(56,1085460978416574510),(57,47832447057934),(58,79724190687278),(59,58492806847479776270408966350062223387),(60,1085481321864765486),(61,8855491124144945102947),(62,792727002435403815),(63,648596970684858415),(64,113259563843727),(65,579425459663930110096941596806),(66,1035928528602734689),(67,517967838720729139),(68,986391132597272622),(69,1085481320791023662),(70,337599989490849359727203834295085353582624),(71,8892393606853006991505),(72,13356005721448724906026),(82,1117019163707097185),(83,50184320121860138040179832348880232454),(85,119860794843279),(86,109412029908202684592807978),(89,1117015865104793632),(90,60149737269758787654810196241998233606),(94,33801217607749371673604789211028488376192558620719),(98,1139543211976663185),(99,1085481321059459118),(100,1035891143395065898),(101,47834259308566),(102,517972787999858726),(103,13577312604388663763017),(105,224852074258438),(106,990912328102273181),(107,234213021294149647),(109,139104395567159),(110,1058472370967797806),(112,16710557719),(114,76171219020335036124225678),(115,8117553798412569043019),(116,1121524965176066081),(117,27202970889757340920266758),(119,279798024629223007262074814470),(121,47832447057946),(125,1085497266796634158),(126,119857237680263),(127,8855495627751888216110),(128,123709286916303),(129,6752310066280643477654),(131,436899743537537050),(132,1058448728715903022),(133,792727003308638254),(137,544755278406032920444406988938),(141,8670983143871089336523),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,157231907782670),(147,69521499696976107013406742),(149,9150621011631817146488),(151,53332488609809),(153,623996742093032377857737351310),(154,554663031952743786334015381536),(155,4612230979822970617871),(157,454634856566628982002629350537089295466510),(158,222104838832168),(159,8892366574258851520558),(161,15532703508846179180599),(164,1085458779393286190),(165,31131758528153741401669642),(166,13208413748962376736809),(167,157239759601690),(170,103371644061222677013782550),(171,71032730596361443035799634),(172,72846266958293768692572206),(174,100616656707630),(175,932341891231440942),(176,127004935774254),(177,8486434621845811585070),(178,100616522227758),(179,824250549150687278),(180,127004801294382),(181,76170997447703980284264494),(182,71032878246906565814698030),(184,8080218893171848118294),(185,5132029053672416166341365542256755),(189,4464630036425815547983),(190,1139547611097399374),(193,21475295264),(194,4464548962835624099857),(195,563016480385097760),(196,3154378769),(197,50029926785038),(199,614088989246703207151989088288),(201,1441214006856851488),(202,43433863675930),(203,5030607102133806601611902011580442),(205,1288072927828508679),(207,37481165011053486778228783),(209,102815948431406),(210,8043325414921107857487),(211,1085496717980688557),(212,102815813951534),(213,1058448727105191982),(214,7505118023555179703296150748282930),(215,7896138809286270738478),(216,9335169526510873321587),(217,2515318406800869495211766445293600),(218,5111761502069724887965917648781354),(219,579422134675064671372443730035),(220,792357794184438939188137386016),(222,69521278336062065973321750),(223,75264118786714899563798688),(224,69520872489714884996612142),(225,3189349604407692748040218905005451882222927904),(226,23021215671781136718787689729405145608770271133728),(227,56826829551951518652948248394123624463),(228,117659958247450),(229,337598327834239416652502011215532094046240),(231,623992510446709197962950139942),(232,9298244509316563935374),(233,9298086840444423774240),(235,59),(236,23021215671781136718708461566890881271176727183392),(240,2072733),(241,1360149213027319846),(245,97318256042030),(246,1843415),(247,94019452526638),(248,9335119974817458446451),(249,72844680538322124657705006),(250,11807033226332383666208),(251,1504245711217672239),(252,2878016373708214689802),(256,9335174030111171952847),(258,1400987),(259,7505115550092362133623752429551632),(261,2332742040212813377453618920423446),(264,623976790389254157303955513376),(267,32040334510305875408936983),(268,97318390079534),(269,4665494005707380626330798604795936),(270,97318121644078),(271,117659959156768),(272,1035947225131966486),(273,458784),(275,9335137998013805494319),(276,1117024661197946912),(277,66194370739048437453832234),(280,623997044324487281515031126223),(282,932347939015188526),(283,932341891030196270),(284,307043890308155370335036063782),(288,6899902023371278147630),(290,76473192009122788559372335),(291,34457595853725325345546272),(294,842273747041992818),(296,819754100241612915),(297,9335169526511208603694),(301,12550733981),(302,101716235460654),(303,68009751716821545016410145),(304,4612194984015260409898),(307,71032730812578761746235438),(310,1085460978416599086),(311,123709823770657),(314,62871780364720491245666350),(317,842273747042099354),(326,8080516174183534911534),(327,932338592696590382),(328,1053921485226065969),(331,16711950369),(332,752164366870962246),(333,1085468126920122414),(337,157240564908046),(344,824258247678541871),(345,1058470171943985198),(346,71031291808886434852552750),(349,503677388511116232134092336718140674596908),(350,1117024661197414432),(351,14316384944987262648352),(352,8633918497493259206703),(353,8597218666330316947502),(354,76473192009125537338515503),(356,1062978719843835950),(362,4612203991214515216463),(364,11806997171148361170976),(365,9335137998015013806126),(371,72846304045474638944608302),(372,1058470171138678830),(373,9335137998013403193390),(374,20771520163811004558456401839370944518),(378,1085494515199189038),(381,1058448728581586990),(382,842269897073451054),(384,1013430325232271517),(385,8892371099300633321518),(386,1085496718316118062),(388,1013430876397707463),(389,614091105900306089425457766568),(391,9187577554574280851624),(393,50033081049117),(394,71031291678273249297186862),(395,9298240006267967332398),(397,932341891030114350),(398,100953607963565375965708302),(401,72846525437937515333238830),(403,842267148361449518),(404,9187564030580252352558),(405,15975627996160028049430),(406,71032730817071915744944174),(409,1085495067505139758),(411,8523382166934332252206),(413,704545),(414,563003285842821152),(416,5111781311226158132898731801182364),(418,579425459663894030720105799722),(419,139104932864033),(427,579425459774628592790428836040),(429,111611974221965),(431,1058448727910498350),(432,1067473522573025395),(441,826971452515142071626267508750),(457,1139543211977146528),(471,343045836467964948128630038488230717030426),(479,76473450479738995181224081),(482,1515552),(486,1139543212648169641),(497,2454453841690544221455374980022290),(499,11437499269896189689875),(500,120410819158130),(502,436892599731879950),(504,120410684416114),(505,284755528844435374403641147418),(506,106390084357094681826557981),(507,121510196109427),(508,1085496717980836020),(512,8080110801832988901398),(515,1441220608355901472),(519,579422134970316159343226077299),(523,103371201177185291808202822),(525,579422739617679909790434885779),(532,23576673127319215200657418),(534,1540278906820018198),(535,74962293205220159091564751),(536,15100985367),(537,9335065931621728469106),(551,481935743771099215),(553,132503232192558),(554,1121525514932789455),(555,1630361895557537869),(562,1558296054712647754),(563,12987070831176561827872),(564,1558296054712582170),(565,1558295504352788506),(566,63779392602162),(567,311),(569,104584702257691367991533587),(573,1049465718582886446),(582,1121528813467689120),(591,1139531115805499549),(594,10552596076484711604256),(596,9335169526510470668403),(601,343),(607,68727262158939),(608,3579060206902842753046),(609,1139543211708735664),(610,50032745381907),(611,856757874586225719177231654945),(612,1761313),(614,12322888959833657655343),(615,1761376),(616,43433863675926),(619,103367400792108542871592982),(620,126458870415393),(622,1058466323049865370),(624,75264192573692291899990131),(626,69521536640073127620591777),(637,15436898419),(638,15705333875),(652,3210102802481504583706),(659,1288077325875019790),(661,15053083657681976754216),(664,626472622171607635956560248947),(668,8634058125027579355278),(670,15099944983),(680,138553498501153),(696,8120623136),(703,37783396492990289057349664),(707,563016481593237611),(714,12987070831177367224352),(722,175929981067296),(723,544988887064903712),(729,9150566911256583331915),(731,9335115480016474161266),(732,8338914725095779025010),(733,15235440754),(734,15235178610),(736,124808731189362),(746,113809185431598),(749,58830449360938),(751,68727060914268),(754,9335169523761758765171),(756,15906717917),(757,842271545871089778),(762,4612203994514123972650),(763,940943845723931660218104897634),(767,1117019165787865203),(773,1693419988130267224),(774,1693419988130267192),(776,936862535436583047),(781,950359589014364275),(784,1711436585663037532),(785,208915598835820),(787,132503030603822),(789,29058596896),(794,424),(795,1747449987975569480),(797,765704855117422638),(802,1013430326775996573),(803,1058448728111824942),(805,213856219643910),(806,8486466158039661658246),(810,220457719136328),(811,222652312666118),(812,224851335921670),(813,224853617901608),(814,3449143),(815,8486322022506594091054),(816,114856808120269011021430838),(821,1053957225595887754),(823,1117024664419754081),(824,3173083187703512645638),(831,57494912166266088324436146942078353434),(832,213310893555784),(833,2147663886),(834,33853944816841031007174696),(836,432),(837,4464621025927757226016),(839,517972787932028935),(840,3186983),(844,3186987),(847,216198623455870990),(849,463901001343385614),(851,3547439),(852,933974),(853,3186995),(858,126447528566823),(859,93469629595694),(860,1013430323420282913),(861,59485386977857125768418501220448157702),(863,3547447),(864,8634112177563386011744),(874,1288079526508888075),(877,3547457),(879,58830448975883),(881,10551902445167423258650),(883,222656742391880),(884,224306009833544),(889,1837521980254511180),(891,1139534414675681425),(895,563003285104230429),(896,3481935),(897,3514703),(898,48384350666774),(901,96768432914478),(903,3318099),(904,30788473274390),(905,563003285842886688),(907,3449175),(908,563016481593196636),(909,3514711),(916,3514715),(921,1288077325875019802),(923,37783211994024354503131168),(925,53332488618016),(930,1139534415481421978),(933,416),(935,3481959),(936,8389001245),(947,11610996782),(951,86446866914381592246206496),(953,1135030266030686301),(957,13651153631026661310514),(967,123709890977992),(968,623996742093032377856596476104),(972,8892398120348642025670),(976,68727597850716),(977,420),(978,9298244509318174744777),(980,842266599142613106),(992,1121528812326428718),(993,175929444204591),(1011,623996741834705890030578982999),(1023,1711436585461702748),(1024,1585329197751664657),(1028,9150593984536427307062),(1052,7505070978810781986970028349177906),(1059,569514684466392648589430013998),(1060,138554371817676),(1073,4612231017210795745367),(1082,129205167022126),(1089,96768433111086),(1093,113813011112078),(1094,1612416773058781282),(1096,3383583),(1097,2629919),(1107,393248),(1108,413),(1109,1835041),(1110,53332488683552),(1113,517972787932479526),(1118,9298244509318241452204),(1121,3547423),(1123,11142297321521979711530),(1126,114363101986887),(1130,15033565217),(1135,1013423728900579470),(1136,1396182408629731366),(1143,1139543212648317130),(1146,3514721),(1148,70730646958599258543751206),(1149,4612194984015663063088),(1150,21475229728),(1153,102814874558598),(1154,3383643),(1164,916146359274931756155043266610),(1166,132503030833198),(1168,139103322218696),(1169,1139531116141191322),(1170,3481903),(1171,428),(1173,3925396716716939097659451161463684616784830496),(1175,794680),(1176,1450016),(1177,463901001410535438),(1180,3416445),(1181,3514655),(1182,1117015865104793657),(1183,16980074529),(1184,842273747645841542),(1186,3416411),(1189,1013423729370464327),(1192,76170591596771825752129568),(1193,1008926173768187931),(1198,136904298438801),(1202,8892393620597305336007),(1203,3449203),(1204,8634058125027579117706),(1205,623996742093032377855052742828),(1206,70730204160208885702017159),(1207,623996742093032377854448730280),(1208,8634062630277010899082),(1211,1761394),(1214,1179681),(1216,238047421792273),(1219,1918659564040838266886),(1220,32340684347767820887670790),(1222,1277985),(1223,2039894),(1224,1117021357562339383),(1227,4464630033127280664608),(1228,2147696662),(1229,13651153631026661179442),(1231,16643465271),(1233,132505379938511),(1234,113257751429198),(1235,13208332681418425950255),(1237,129207784136843),(1238,113652235457531251960594505),(1240,129207784038539),(1241,96723216208173269390852128),(1242,1139543212648317098),(1247,579422437386274564424498511987),(1250,2040035),(1252,9335137998015014060238),(1253,8117553798412569755763),(1254,16980074664),(1255,990912328639144083),(1256,3481963),(1260,47834259308599),(1263,3416427),(1266,1085481323139809415),(1269,9298276019114752237646),(1270,1085491220020134095),(1271,5030607096387792982256306088050710),(1274,39881505382415720066005046353155776544),(1277,9150670557827942711496),(1279,136904298930380),(1280,9335038901779036323954),(1284,131957302051020),(1286,63779392733266),(1288,614088989948012807706455433376),(1292,819734300642893839),(1295,563003285842837578),(1301,175930249510944),(1304,13356005721448725102666),(1306,409871001766641678),(1307,9298244509318241820880),(1309,12765709902292852490266),(1310,8892344070006086434985),(1311,32156849903345165088018794460827794747628091670560),(1315,12987052816778052313120),(1316,168776242905094),(1317,8302021239149329752179),(1318,15033663521),(1320,1139543212648112304),(1322,12987052816778924843040),(1323,14020966716625668972576),(1325,990912327095312498),(1326,517972787932512298),(1328,26391433527334),(1330,8486466158589753508040),(1331,560804450630298467830773527373399300587526),(1332,436899196801646618),(1333,8486488679886492393677),(1337,287),(1338,1612345298024603689),(1342,891425031574052344718489616454),(1344,1058466323049701515),(1347,114857251139413284261429334),(1351,10551947485560401297437),(1353,8892389116998886039767),(1355,12986944727088460570656),(1356,29058531360),(1358,579421831557904821954267439158),(1359,15090724729618744590346),(1360,26297235985448724523532298),(1361,11807033199946923106336),(1362,103367400792108542871593015),(1365,66524144861216),(1366,1745010702),(1367,6899902032168378056819),(1368,8634062628076712550547),(1370,1441218403963764753),(1373,871582331471045670604538036256),(1374,1134992874514546720),(1375,70730646931632084994351118),(1378,225331384385924658206408327174),(1379,8080637785666051260531),(1383,8486322008206566809616),(1384,9298244509318174343337),(1387,7600878292671192629274),(1389,76473745650166570851860680),(1390,9335174027361318961352),(1391,7583563793),(1396,109412029912708484048838735),(1400,1085497266998477000),(1401,9298212975317508284491),(1402,43985767284783),(1405,1378133375638200343),(1409,1117024661197946937),(1413,34760565381073707878440974),(1418,8855473083357954695207),(1421,136354475212833),(1422,16644489248),(1428,132505379938449),(1429,136351656050720),(1431,517973337956999210),(1433,17531343052985563827470346),(1434,70730646877534465519370282),(1438,842273747646120104),(1441,986403230916870298),(1442,69521277926230652866912298),(1443,9150593986729276547159),(1448,33851841631294956146851856),(1450,1035927976699158551),(1452,103371644007166285533864018),(1461,120409073868934),(1463,517963990832963606),(1465,1085485721589465289),(1468,9298244509318241714379),(1473,123709554925713),(1474,12618090910408166268950),(1478,1117012018962530509),(1479,544983387358887950),(1481,168780672630856),(1483,544988887400448032),(1485,1013428677307007133),(1487,9150638971599937421404),(1488,1040428282355720238),(1490,824251650273296430),(1494,6899901992032109551670),(1495,213308745850927),(1496,222657211752454),(1497,13429788193594314203180),(1498,222104838873135),(1499,102816485294234),(1507,120960977551507),(1508,120411087610010),(1511,1013430876330262673),(1514,8597119600884155211944),(1515,128104447197230),(1534,986402131404865678),(1536,164380478373928),(1537,9187564032779678744752),(1543,8486511180284925698087),(1546,8634112154473641828406),(1548,1049465171377447046),(1549,1035947225669755014),(1552,129207784546474),(1553,113259361722383),(1556,1540279456911474743),(1561,623989789920938291659305222299),(1562,12987016787981905813536),(1563,17531121683048928624328710),(1568,1080977166776803345),(1575,97318255845422),(1577,113809051148334),(1581,11879292957),(1585,7583686688),(1591,1085491220020134100),(1594,12765628834750780792858),(1604,76171477306278366437310632),(1606,136354475982937),(1611,8634058125027780444298),(1612,9298280541963685331113),(1613,8855364996965891448886),(1615,1013428127618662560),(1616,927841582420713487),(1620,1080994218401956011),(1621,23575750664013640577925126),(1627,1058466322848104590),(1633,9298194954321929101383),(1634,111829881547431942942285874),(1650,9298122849998177460310),(1653,981870491076845706),(1660,9150404784419448447030),(1663,8080516178031825715357),(1671,1892466),(1678,8265123242997524987979),(1680,2039922),(1684,14362787863),(1686,6715006686787539304462),(1687,1085495067438088337),(1689,1396163716999208998),(1696,93469830922286),(1700,1837537373954220104),(1708,12618554794363857715222),(1713,827014676889565655717609332750),(1719,8486515704233438339277),(1720,213858702778378),(1725,1013430876934668495),(1727,1121528813467697312),(1730,891425031574052344718489354278),(1732,2029376059480614297610),(1734,2029376062229863129098),(1742,222654258888719),(1747,1085495068646301872),(1762,234214121812410383),(1765,28110587807869520008265734),(1766,1116992773615460380),(1768,9298276025712023183453),(1769,9298001285247925452954),(1770,96768164479022),(1781,1121528812259319953),(1783,16644489273),(1792,3099395317540793491503),(1795,614091105900292572028834799814),(1800,981902378725490711),(1801,27506161791550352840015878),(1805,139100771680424),(1811,1085481323140030609),(1814,12765664862997775466522),(1817,9298240005716868702286),(1818,1117005969499996217),(1819,1842003587367272488),(1822,1135039612953886896),(1824,9150638968851158327395),(1825,132503030800430),(1829,108203104088588605979025455),(1835,307042983687456023622700843014),(1838,9298239962829606887517),(1839,13824811023),(1849,1058470170803527819),(1856,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536570 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa94120861b12e1 0x2aea0fdc009176e 0x11fc02a85d50a4e 0x34ca104c4791116) (w 0x34c32d80110506 0x1ccc29384010de6 0x1fc45aa85590ab6 0x230c52e8549101e)) (q (w 0x18d44e886890d7e 0x15415140118fa6 0x4418c888b0412 0x1a2446188a90e6a) (w 0x2ff2109ca4d0fa6 0x84c3ee423b8632 0xabc014818d0fb6 0x17bc154814502de))) (q (q (w 0x240d1801901fe 0x34418c82088427 0x217442f873314ba 0xa45268213101a) (w 0x1cd42f787d3055e 0x3fc34488c31152 0xa6004818d0032 0x155c02a823b0a91)) (q (w 0x70c40788710a4e 0x18d44e886891186 0x17bc3ee82138fa6 0x8ee004818d01ea) (w 0x70c0688b551331 0x230c2f787d30426 0x1f6c3ee818d0d12 0x70e014801901fe)))) (q (q (q (w 0x15420dac1b510bd 0x1f743ed84d90bea 0x63407f80290386 0x70e12480088053) (w 0x2211ec2a90011 0x21d40044249854e 0x9ae2f58008849f 0x2207cc0f90011)) (q (w 0x3d400440f781ee 0x3c6078800881eb 0x22076c0ed0011 0x75c0d04293854a) (w 0x90e0eb82428343 0x220cec1d70339 0x6a400441a38346 0x92e12580088353))) (q (q (w 0x2214ac29f0011 0xaac004429d855a 0x8d611a8008853f 0x22150cbad0011) (w 0x1ea400442a3939e 0x9061208008854b 0x30da122c2450011 0x99c00442a783ae)) (q (w 0xaa60eb8afa84cf 0x22155c35f0011 0x2a0400442ad967a 0xb5e0eb8b32855f) (w 0x22146c28d0011 0x75c07542ef94b6 0xbde5b5800881d7 0x2217cc9cd0011))))) (q (q (q (q (w 0x96c00443079206 0xad615a800884b7 0x22198cdd30011 0x35400442c18582) (w 0xd0e739800881ab 0x22126c24d0011 0x2ac400441098212 0xd3e67f8008869b)) (q (w 0x22162c2c50011 0xb6c00442c98592 0xbae175800885b7 0x22044c0890011) (w 0x9ec00443538c8e 0xbee17d800884f7 0x220f9c1f30011 0x69c0044355955e))) (q (q (w 0xbf617e8008834f 0x22180c3010011 0xc54004435d927e 0x58e0b18008862b) (w 0x22001c1d70005 0x5ac0044317862e 0x7e00f800882d7 0x22013c0270011)) (q (w 0xc9c004435f976e 0x4fe09f8008864f 0x221b1c6450011 0x2504004432d865a) (w 0x5b60b6800886d3 0x221b6c49f0011 0x75c12341ab8356 0xdbe3b78008848f)))) (q (q (q (w 0x2d2004ce1b0011 0x75c0e340b583ae 0x75e0eb8216838f 0x21a449585ef1089) (w 0x117442f8873106a 0x18d438088a90e6a 0x6407f89270e36 0xa0c01742178052)) (q (w 0x1b9c4038589027a 0x10fc21d8c350e76 0x1f4c4e589f508fe 0x8f40a2816f0bde) (w 0x176c2ac855b0632 0x22a439a84f3165e 0x39c0084371831a 0x64c61a847f0bde))) (q (q (w 0x1b441b8880f1066 0x68c0c688a90e6a 0x78407f8045042e 0x25c2008c0290032) (w 0xb74068842d079e 0x17bc3e987330186 0x44406885d1062 0x1c6c34488c30fba)) (q (w 0x6a400c80ff124e 0x11fc06a40118052 0x2cd42a48c350632 0x1cd40e281d90aae) (w 0x39e31a89d11152 0x8fc39d80eb0dc5 0x3d406a822b08fe 0x230c0cd845d020a)))))) (q (q (q (q (q (w 0x176c19283190d12 0x4bc1438b5081ab 0x397447e8a2b14ae 0x1ec597855f01aa) (w 0x204c41b886b10fe 0x22a43ca86d101ce 0x3fc10b8011036a 0xa40c680190c02)) (q (w 0xc641b685508023 0x293426c8a5d0bea 0x63400887dd0fb6 0x35040a2401181fe) (w 0x149c02a823d0053 0x204414e85ef0fa6 0x1ec206ac6891186 0x149c073c81315be))) (q (q (w 0x8f401480550baa 0x1a2446185ef0fa6 0x9c40d64105853a 0x30d41b5847f1166) (w 0x13cc2ed803901de 0x1e8c4b388a90e6a 0x1a24461811f001e 0x7ec06889990172)) (q (w 0x229a077c7cd0fb2 0x30542da412f8376 0x6b605c80990136 0x3bc01b812f054d) (w 0x230c08f800f01aa 0x3444cc81ad0d12 0x784526810503f6 0x1f5c3ee87a312ce)))) (q (q (q (w 0xde6948682801f 0xa7c01480550bde 0xa206ac0f506be 0x4161af80ef8ece) (w 0x1ccc29380d100aa 0x1f9424b8660825f 0x4bc40688171022 0x1e5406a85ef0fa6)) (q (w 0x3c34488c31152 0x35607f80190022 0x17da0dac3190381 0x13642a880f509e6) (w 0x3543ee87db149a 0x274400c8011001e 0x3fc45486350f2a 0xa440a38236801f))) (q (q (w 0x21dc43481b303fa 0x22a4368861d1366 0x64c71b862a8023 0x1a2406184010de6) (w 0x156c0e588a90da2 0x82418c85490ab2 0x248c50089770fa6 0x230c45487350c3a)) (q (w 0x6631a89d10d12 0x25dc3e987330395 0x634008801901a2 0x4634488c30c3a) (w 0x1f7200cc93d0c55 0x3c34480190022 0xfc42dc401181fe 0x1f9206ac32704d6))))) (q (q (q (q (w 0x64e40a881707ea 0x6ce43b80911109 0x30c40b80911021 0x18d44e881b302e2) (w 0x169c40a40918166 0x3441c487330032 0x24418c8bfd0706 0x2240058c530452)) (q (w 0x1a2446189770fa6 0x6a40c6800f01fe 0x460078d210022 0x1174061817113dd) (w 0x25dc3e987cd0fae 0x3c690800f0022 0x64097808c8023 0x348434488c30fc2))) (q (q (w 0x3c30e89770fa6 0x314c08240198022 0x10c0c9800b01ea 0x295423f82ef025e) (w 0x4bc40640898fc2 0x230c4bb87d30112 0x3c45486890e6a 0x3c69080190022)) (q (w 0x6602a807c8023 0x49a03ec00f12ed 0x1f843eb84410186 0x9e2044c7d30f9a) (w 0x230c06185270032 0x348404440198d7e 0x22ac007801100fa 0x462fe801e801f)))) (q (q (q (w 0x1f6007866f0fad 0xda400580f70525 0x1f2044c0430022 0x2a007c00f0be2) (w 0x390c0af407d81ee 0x390c2618478811b 0x8f42548145067e 0x16ba048c1a9049e)) (q (w 0x3fe60a881719f2 0x268c4f28a6b05a1 0x1b04115412798a6 0x3904437412f90be) (w 0x444087809282bf 0x129c0b54093856e 0x220c0bf80931652 0x2bc22981450546))) (q (q (w 0x6ac1aa835f0102 0xb0c1bc83328127 0x114c0a2802908fa 0x7ec1af8293015e) (w 0x2c72057c13f06aa 0x24c084410f9156 0x224c1b74111849e 0x7f43e987cd11fa)) (q (w 0x22ac16d8111051a 0x17bc09f824f01ba 0x43c0078d21138a 0x313c60d83848223) (w 0x2f2460181271346 0xb62f78923005a 0x51c1248abd11f1 0x2d0c28e83791baa))))))) (q (q (q (q (q (q (w 0x16842cf81450712 0x49e690813f1932 0x2ff418c80c90fb5 0xb3c2c08127189e) (w 0x634016801b059a 0x4442f7813f015e 0x6e007810f1a42 0x6c06880f30f99)) (q (w 0x235408785ef0fa6 0x26fa00dc00f00f2 0x130c2cf8bc706b2 0x8f40a28e430a6a) (w 0xb42064cd210bde 0x211c29980fb06c2 0x3240038c991c7a 0x904207897107d6))) (q (q (w 0x32609f8d210bde 0x6c087800f1262 0xa640a440f38222 0x2044403800b05ba) (w 0x2b5c4cc873316aa 0x3e407b86891186 0x17bc3e980f301a2 0x6c087800f1a42)) (q (w 0x189c06440f38222 0x3cc52688d501ea 0x3c08781110036 0x7cc27d832c8037) (w 0x3ce1278109049a 0x2c013816504fd 0xab417c82b704c6 0x3e407b828d123a)))) (q (q (q (w 0x93c14d834f01e6 0x217452e885e804f 0x1f845e380850632 0x8f40a28e430986) (w 0x68c0c68e81004e 0x442f880890016 0x30452440f38086 0x1a0c11182a900ae)) (q (w 0x1b0409787bb1082 0x1543f0808510be 0x3a04008808b1baa 0x5744b7408b8be2) (w 0x3cc04a818d0116 0x68c021800b0bfa 0x17c401380110112 0x2e92044c01b001e))) (q (q (w 0x293446a825b0baa 0x229a044c01b0112 0x2240fe862711aa 0x9ec4414089801e) (w 0x22e2f882530122 0x25bc4b5815d04fd 0x103c125834d01e7 0x9c0d181a90bfa)) (q (w 0x219a07dc08b0be2 0x59c11786c10ef6 0x3ec3f082931106 0x17c43d189670116) (w 0x22ac7408931004e 0x9e00d800f0112 0x3752044c0110015 0x42c1938165029e))))) (q (q (q (q (w 0x230c07a8a4d01a2 0x6c01380f70d12 0x390c48e80088117 0x1fba07dc00f0116) (w 0x3ec3f181d30ea2 0x293404581fd0c4e 0x3e407b808901ea 0x3e00d800f004e)) (q (w 0x6e629896d0635 0x1b6c02681b905b1 0x17d440b40278d12 0x364083404d901e) (w 0x202c3f282a10113 0x1a2436d81e10b4a 0x1fe424380888117 0x22c3f0408983c2))) (q (q (w 0x1a2c4a8880a81ef 0x314c07740f98882 0x3be152835f0016 0x326c405833d102d) (w 0x20ec2d9887681f7 0x3dc18b41078366 0x3dc013410b89f6 0x9e3f0800f0216)) (q (w 0x1aa207bc00f01ed 0x9c3ee808b01f2 0x9e09887e1001e 0x203c40580ad100d) (w 0x2b64d582668117 0x39a013c0270fad 0x1542ea86830186 0x384207cc1ab01cf)))) (q (q (q (w 0x249c4cc87291c5a 0x3e4068810b8fa6 0x13ec12785530632 0x299c42a40f98fa6) (w 0xb4c0fe80cb07b2 0x20c4b4800d0036 0x14c02a8035087e 0x230c45480c30a4e)) (q (w 0x7843f2401b8d12 0x58c00d880b01b2 0x21c00140358fa6 0x204460a83d9198a) (w 0xe470880bb0182 0x42c08e8733023e 0x1a2446187d3006a 0xd9410d87a312ce))) (q (q (w 0x2002001c0f90fa6 0x32ac32c8a690de6 0x384405d80c11026 0x474399811f0072) (w 0x1a2446187d30216 0xa01ac8a90e6a 0x99a001cd210bde 0x2714029c0ad0482)) (q (w 0x7843f440879a42 0x215451f885081f3 0x2a94409410b905e 0x36407c807710d6) (w 0x19fc21f843b0216 0x1ca42f787d313ea 0x230c39a87030e36 0x21c34488a9124e)))))) (q (q (q (q (q (w 0x3c0138d210006 0xe8c37f80ea8007 0x1a0c3dc8097017e 0x70402a85d5023e) (w 0x28c40c6803f0632 0x214c42d84f30bea 0x230c405885510a2 0xc5c31a89d10d12)) (q (w 0x1d4c53e403f89f6 0x2e4a03bcd7103f2 0x10ec12c8243063e 0x331451885af087e) (w 0x204460a881712a2 0xf6400d80df1026 0x17bc3e980350436 0x27440b18365007e))) (q (q (w 0xc5c3d189670c6a 0xc013800f09f6 0x2d200dc0271a42 0x18c0cd8035898a) (w 0x21e441e8af309e6 0xc5c43f885b10e2 0x1c0c34488c309f6 0xfe31a89d1124e)) (q (w 0x6ec34086990339 0x155c47d848f019e 0x119c61a80630bea 0x20bc42a885110a6) (w 0x1dc439a86891186 0x18e49387031152 0x10a2043ce331669 0x38c232842d06ce)))) (q (q (q (w 0xf64061852701be 0x31042f787d30cfe 0xfc031833d090a 0x3ec461871b0e52) (w 0x13ec18b8689124e 0x3c001801b1a42 0x1540d54003804e 0x6e08e812101a2)) (q (w 0xe3eb88ab0005 0x1ccc013c1e112a5 0xfe40685ef0fa6 0x51401480ab0799) (w 0xa612782eb047a 0x216c2e3828900d5 0xdf40d540639016 0x11a41e780d1086e))) (q (q (w 0x6c05b831908ca 0x1e543e988c3120a 0x188421c84410f36 0x1f8c2e384850e6e) (w 0x153c2a9855500c6 0x1f8409f802909f6 0x16541d7401b849e 0x11041b788910e6a)) (q (w 0x4fc01489770fa6 0x1f540b180ef01a2 0xc12787e10036 0x1540da4063801e) (w 0x230c482811f1476 0x1f4c52a873f0e6a 0x18c40b848512ee 0x6c07780d10faa))))) (q (q (q (q (w 0xc09f802902c6 0x6e12787e1001e 0x18dc43882e30c95 0x37c071843f090a) (w 0x38b45c2842d08ca 0x251438b87d507b2 0x30c1b7867b0cfa 0x93c4e285530632)) (q (w 0x34842f787d30f9a 0xc09f80290036 0x235200dc7d7001e 0x93c001801b018e) (w 0x16dc02581088037 0x15b417584fb0b7a 0x14a014c24f136a 0x15c4442404b89f6))) (q (q (w 0x29cc1b74053902e 0x18e02589770fa6 0x18c40a81871015 0xc00d802900a6) (w 0x12c69080b3001e 0xc52014c00f0036 0x1c41368075060e 0x12c0148a4d11aa)) (q (w 0xc007824f0036 0xe241508b968037 0x155418c8b7315e2 0x18d44e885470a96) (w 0x14e10688a68053 0xa40c1828b05ae 0x15c34486db156a 0x20544058c150f62)))) (q (q (q (w 0x17fc03c80651022 0xa6001801b001e 0x2202bc57110b1 0x1a0c02a8083011a) (w 0x22b2031c0c312ee 0x1f944058809090e 0x25dc3e981e100c6 0x4fc0b1800f0052)) (q (w 0x1f4a014c0030036 0x17bc21c87cd026a 0x18e1b2817d1a42 0x3c03180290fad) (w 0x157c16b40298006 0x202c0c3881680c7 0x3c0148065102a 0x24bc02982ba80cb))) (q (q (w 0x18d43a786010b0a 0x21e427987a312ce 0xdfa029c8710f8e 0x16842c0835917aa) (w 0x24c43e0813f117a 0x14c035c33d0712 0x19400787d500f2 0x14e001801b0052)) (q (w 0x14c405806b102d 0x6c0148065001e 0x1f5c0328d210006 0xa6001807911aa) (w 0x2d2029c0571015 0x113c0cd86d507be 0x374441d887702be 0x274434488c30ae2)))))))) (q (q (q (q (q (q (q (w 0x12fa032c0530c6a 0x14c032881719f2 0x6c014800f01ee 0xff41c78e1280a7) (w 0x1b5454b8c75089e 0x21dc389833d0336 0x15c44428dd11076 0x1cd434488c300ae)) (q (w 0x15e49387291152 0x131450f844107c5 0xc8454b8a470e26 0x20544058807102e) (w 0x22a439a80571022 0xa400780f700a6 0x1d62029c7d70036 0x13040e38a7d01a6))) (q (q (w 0x149c0cd82dd09e6 0x20bc42888531c22 0x18d43a7871b1016 0x1a2446187d30cfe) (w 0x2a7a02bc9270e52 0x2d64379865900d2 0x38c06c80f9152e 0x1cd402b83d901be)) (q (w 0x1f4c33f871b1152 0x249c39486891186 0x18042c285ef007e 0xfe69086891186) (w 0x196202bc6011349 0x1bcc36f80df0d1e 0x115c02b867f0a4e 0x20d42798713067a)))) (q (q (q (w 0x1a244618833107a 0x18d44e889270e52 0xd202bcd210faa 0x21c443c8af309e6) (w 0x230c36a863513a2 0x192c15f40658d12 0x121419e83f301be 0x15c36a819b00ca)) (q (w 0x1e5434488c30db6 0x15e3ea8d211152 0x29d42a28a5700c5 0x88c19086d5090a) (w 0x305440388170116 0x1f5402b880f1022 0x1e5434488c30db6 0x18d44e8874f1152))) (q (q (w 0xd201fc03f1a42 0x1b0436a819b1a3a 0x2034427883110be 0x18d446189d1007e) (w 0x3c0298d210d12 0x22ac00d80290006 0x6e00880a48007 0x6c13380050149)) (q (w 0x62c02a83528053 0xd627d831705f2 0x17f40ab83d91081 0xd416d88670ee6) (w 0xad41838a4d0fde 0x93c001801105d2 0xd6007884f09f6 0x99c05689b10355))))) (q (q (q (q (w 0x3c27d8029006a 0xa60018e810006 0x78402a818b0fdd 0xd642780110106) (w 0xd40d481af0525 0x17f44208cc5045e 0x213c42e87a312ce 0x157438c403590be)) (q (w 0x90c35686550916 0x16c44d683d507be 0x219c2e38407141a 0x1a2436d8269006a) (w 0x18d43a788a90f16 0x213c42e87a312ce 0x219a01ac6c110be 0xcec526886303c2))) (q (q (w 0x213c43286c1006a 0xc00780290036 0xd60c788448037 0x20bc3dc8185107d) (w 0x14e4cb882c807f 0x1ba431b83d5089d 0x291c26286590c96 0x14c1908a970daa)) (q (w 0x1a244618035007e 0x342fe88a90e6a 0x56446a808502b2 0xc007866f0fc2) (w 0x28d201ac01b0052 0x1b5405a806905c2 0x20c40bd833b098a 0x217c43286c11a3a)))) (q (q (q (w 0x274401a885d109e 0x6c34486351186 0xc740800f0052 0x3944468384801f) (w 0x17c4007401b89e6 0xa740a240038006 0xa60f68002801f 0xd6080861105a1)) (q (w 0xfe24e83e908ed 0x3546b78c530069 0x37407784f912ee 0xd6001803f0086) (w 0xfe15785bb0565 0x5ac18b85c106c5 0x8c44181cd08a6 0xd7c219803f062a))) (q (q (w 0xc12781ab0212 0xfe0d480d48047 0x139a00cc0190f99 0x17fa029c4790cd6) (w 0x15e31784e70236 0x114c031c2c31b4d 0xd7c0558057062e 0x12c0d585530592)) (q (w 0x214a035c4fb049e 0x1c6428885b0bea 0x62a03ac4311331 0x34a46ac408d80aa) (w 0x30c0aa40a58fa6 0x25bc0c08dd48167 0x1c442a40b5917a 0x33e1af814480e3)))))) (q (q (q (q (q (w 0x204a069c16301dd 0xe12026c811009a 0x204206acc5305e2 0x161c409408b8116) (w 0x3ae40a8811102e 0xbec07e86f70459 0x15a077c16d1a82 0xc5c14e80ef0156)) (q (w 0x15e27d82c90aa6 0x4341be8ceb086d 0x2a4c217865f07ee 0xc8c2ff8c9f01aa) (w 0x30841648057076a 0x58c27d80030aa6 0x34403a800280af 0x2ae09c834080eb))) (q (q (w 0x17fc01180f51319 0x1aa011cb1d0992 0x93c001804b00ae 0x26c413340578046) (w 0x6ac08480d30b7a 0x8e02b8023049e 0x34ca02bc21d12f9 0x15415581471bde)) (q (w 0x3443448aad0d7e 0x8c3e6833b0186 0xb4c4b44023963a 0x16458e406b885a) (w 0x2e6c26f8a1081a7 0x356264812504de 0x8c01a80f7931a 0xd60698003163a)))) (q (q (q (w 0xd44c680f501a9 0x8e0118b1d0006 0xca01ac2d510e1 0x1546ea4033824a) (w 0xcec1108b8281a7 0x1f3419d80c312fa 0xc58e8023131a 0xb240f883168047)) (q (w 0x12846bd40d58212 0x316c43c4045808a 0xc3410982750fe6 0x139c1ad878f0fba) (w 0x1141db895d11be 0x3542f78d6f13fe 0x1d9c5fe800309f6 0x1f6a07ac105031a))) (q (q (w 0x41407a81390476 0x249c49d812100aa 0x35bc4ff8045037e 0x17bc69484fb01aa) (w 0x1f4a022c0230006 0x3d621c845116b2 0x330c16e87ff10d1 0x17bc3e9842d0fba)) (q (w 0x11fc3a589390a7a 0x6342508087009a 0xf3c07a805303f6 0x904493871b12e2) (w 0x8c02284fb01aa 0xb405740458006 0xc01180dd0462 0x4244da8092805b))))) (q (q (q (q (w 0xb409f84fb049e 0x1384299878e8127 0x1c6c07a826318de 0x249c1e783eb028a) (w 0x3244b8840f1c86 0x12342f7802d0126 0x8c1208045027e 0x139a016c0750006)) (q (w 0x6ac022c3790c5e 0x24c02280ee8127 0x12c18b89ff0aea 0x93c2a98c210592) (w 0x11627d80030046 0x2b6c21c82cf1af5 0x325c1698921082e 0x87c2f787d312d2))) (q (q (w 0x1c6c00180230bde 0x58c0168045124e 0x30c02a806a8127 0x1c402683d9006e) (w 0x1f4c0b189270e36 0x63410f8104809b 0x8c04985ef009a 0x1f4a026c02d008a)) (q (w 0x63404585ef0166 0x1c6c3a589df0046 0x1340168045124e 0x229c0fe8018808b) (w 0xa4c11785ef0fa6 0x663448023008a 0x21c26b803510d1 0x1d400c403580e2)))) (q (q (q (w 0x185c30a806e8033 0xf1c09c404593fe 0x4e2026c4e703c2 0x12dc49084e30652) (w 0x8c0228393009a 0x8a022c0190006 0xd7c229404d8bde 0x28da031c24f00c6)) (q (w 0x2de200ec357003a 0x35fc4f684e50c2e 0x11401683b5003a 0x13400c80030046) (w 0x27b420c830e803b 0x11540318c330646 0x741278c210592 0xc01183b50f82))) (q (q (w 0x6409f802d09f6 0x4640aa4019808a 0x249c38d81c9006e 0x6401185ef0fa6) (w 0x660118d21005a 0x49400ec3011319 0x8c0128018805b 0x177c01840378006)) (q (w 0x11fc1a387dd01d2 0x12c019812509d6 0x8c00c802d006e 0x252c38240318006) (w 0x10e44ff8d29037a 0xc0118031005a 0x64264833b024a 0x9fa00cc0231a42))))))) (q (q (q (q (q (q (w 0x33ac0a2815d04ba 0x8e12781e1047a 0xa6c063825b0155 0xad40ea8023062e) (w 0x17c416482e906d2 0x8406e8e8109f6 0x8e12780190006 0x9341b484fb1361)) (q (w 0xc01081ab0212 0xbda018c24f0032 0xc400c80030042 0x2b427d8e808043) (w 0xc401180190042 0x8e1e2827e8043 0x96c1b1815d0082 0x4402183690006))) (q (q (w 0xfac2f240318032 0xc2201bc4a10e8a 0xb445fe83850836 0x9fc1f581ef0202) (w 0xc9c2fe8d6f0162 0xc02183690526 0x64008826504c6 0x11606981208083)) (q (w 0x6402080b704fa 0xdc19888a703fa 0x24ec0018d6f1952 0xa4c19385fd124e) (w 0x3a04008804306d2 0xc601080310032 0xc4020c1250d71 0xc600c80030be2)))) (q (q (q (w 0x5140ae82370f55 0xa7c45381fd042a 0x12e00c87dd0492 0x15409080b70045) (w 0x440d482950106 0xda2011c9271276 0x5740118293051e 0xa7411e81450bfa)) (q (w 0x6400880310042 0x1c404680828047 0xda4149818d0bfa 0x1f2445381fd046a) (w 0xc401080110046 0x8e02580191d02 0xc4011802501ed 0x28f2011c0210006))) (q (q (w 0x8f400783eb1c86 0x313c2d0400f8e8a 0xc9c00781331092 0xda42fe82931ade) (w 0xed400c80110086 0x313c2d1400f8006 0x6a401480831832 0xed470380190022)) (q (w 0xab414940118006 0xc2c2d1891d004b 0x6400780110536 0x62007c003076a) (w 0x84011800f0be2 0xcfc2068b8c801f 0xc250847900a6 0x460d489710052))))) (q (q (q (q (w 0x8e3c7845b00a5 0x2a1c0e787ff173d 0x8c16589bf08fe 0x88c140827f028e) (w 0x22a43ca87dd0006 0xfac1a683690052 0x640d48971064e 0xb427c803f0022)) (q (w 0x46010800f0006 0x44003840f1d01 0x3c01480190352 0x11c08240078042) (w 0xa4c1258ac7081e 0x3c0148007049a 0x112003c0190042 0xa040fe827f016e))) (q (q (w 0x249c49d8223114e 0x5140ae835d0023 0x68c00c8295047a 0x62c03486568047) (w 0x96c12a87c9027a 0x5740ba820f028a 0x1b540088223114e 0x249c49d81a30fba)) (q (w 0xb60c68071010e 0xe44579817b05d9 0x30455f846b032e 0xd41ec8117022a) (w 0x249c394871b0676 0xb4018c071010e 0xb6740818d0fba 0xc9c19d81650021)))) (q (q (q (w 0xc016809508e6 0x1c6c49d808700e2 0x3a040c689270e52 0x81c3db402d8032) (w 0x1741cc8abe806b 0x1f6c2ab8b44807f 0x8400c8e8100ca 0xcec2398030808b)) (q (w 0x1c6c49d808700e2 0xb2018c9270e52 0x3c00380230052 0x34022402d8042) (w 0x21c018802d06d2 0x8c0148e8100e2 0x3c001818d0352 0x1c00c87dd0042))) (q (q (w 0x229c0fe88828047 0xa4c156815d06ba 0xb600c8023053a 0xc610e82190559) (w 0xbf4441816506d1 0x20e401f80350062 0xb42678293045e 0x8c12687a312ce)) (q (w 0x3c00184d3000e 0x1e00c87dd0042 0x1a011c29d0049 0x42003c0190be2) (w 0x68c11e814502ba 0xc0038033052a 0x390c08140258032 0x2a412580f303d6)))))) (q (q (q (q (q (w 0x3a040148971081e 0xa60d481a30032 0x68c0ae81eb12dd 0x214c0bd8844805b) (w 0x16842aa834510d2 0x1f8441c8abf0712 0x114c05a85fd00aa 0xb4008822f0386)) (q (w 0x6340d180250052 0x3a043d189670066 0x3c00c8003000e 0x7f4644400f8042) (w 0x3c14d8023114e 0xc00380330042 0xe00c85f10032 0x53c3854007840a))) (q (q (w 0x249c49d88a703fa 0x3e003800301a2 0x514005863b12f9 0x3c40768249053e) (w 0x4a43e480030017 0x23f2001c007001e 0x1e0b08dd503fa 0x8f407585a50365)) (q (w 0x2ff418c8007028a 0x18d436d89d101ce 0x1f4c0d1818d0d12 0x3e08480030bf2) (w 0x2c6c0f085870aa1 0x1f7400787db149a 0xb4c052400f8212 0x2a3c40440118a72)))) (q (q (q (w 0x96c20b8dcd168e 0x88c29c82d3000e 0x249c38d893b01ce 0x17e43e986890db6) (w 0x20241ec89d8800f 0x1c6c3e98417168e 0x4240034019924e 0x641698538800f)) (q (w 0x3c00388d50baa 0x1e08480030bf2 0x2ff414483190365 0x18d4073822313a2) (w 0x3ac00185f90fa6 0x292c50480370212 0x1f7408480030bf2 0x1f4c0738010801f))) (q (q (w 0x249c38d80030bf2 0x634003800f0212 0x28c19b8112801f 0xc251836307d6) (w 0xc2fc8a4b131a 0x1c00780f7024a 0x14fa003c1090352 0xe1428d831117ae)) (q (w 0xc9c0b482f318a6 0x42400184fd000e 0x195a003c0031a1e 0x9843dc400f864a) (w 0x2e0c3e382910f6a 0x50c3e4802b0872 0x41c09681290512 0x27443d1818d0082))))) (q (q (q (q (w 0xd7419d81090c6a 0x2c743e688ab0fba 0xa4c0018d0f000e 0x34b2008c295000f) (w 0x8bc2fc87d31bde 0x1c00181ab00aa 0x1f4c07381048033 0x8600880030bf2)) (q (w 0x3aa011c29d019d 0x4401187e10b4a 0x6600c86890db6 0x94435b821d0101) (w 0x640a081611742 0x4400380030042 0x51414f898c800f 0x66003801106be))) (q (q (w 0x1c00c80571741 0xa003c0110006 0x1f82003c0071a1e 0x14446ea8055171e) (w 0x6612780119c7a 0x202440684970afd 0x8640a88170fca 0xe12012c9650a35)) (q (w 0x2124012859b0a1e 0x313c0f58bfd065e 0x82012c24f0006 0xc0c0a282490032) (w 0x1f4c0d1824f09fa 0x292c42485a08033 0x17e40128019076a 0xc003824f09fa)))) (q (q (q (w 0xa244a98710804b 0xa606187730422 0x1fe41ec80d90a31 0x14e4169802910b2) (w 0x9240108019189e 0x1f4c0d18303028a 0x6612784fd0bf2 0x168428787991091)) (q (w 0x392014c3b51b4e 0xa462785390a1e 0x8f40128019076a 0x13f40018303028a) (w 0x660d18007049e 0x103a012ce4315a1 0x93c0d480030bf2 0x30a4195871c8053))) (q (q (w 0x440f58def191a 0x51412480210186 0x1f4c0d1824f004a 0x1f342598c288023) (w 0x1e943c78c6f0872 0xfac1f787d30022 0x25c404883cf0052 0x6a40d180070006)) (q (w 0x512008c24f0032 0x68c11e85f905ce 0x205c54e88068043 0x942b887e6804b) (w 0x8400885f90fa6 0x1c12784fd0032 0x265c43340118006 0x9240a2401990b6))))))))) (q (q (q (q (q (q (q (w 0x293446a807905ce 0x13f400884c90066 0x1c001824f0346 0xd7c18281448023) (w 0x44001800705ea 0x114c23d8e3c8043 0x1c17a802306be 0x343c01080110006)) (q (w 0x17e40e440078006 0x4600380d10006 0x2632010c205000d 0x4401080070016) (w 0xc2f680030bf6 0x2c545818d328007 0x1a0c0eb811e800f 0x4615e80028017))) (q (q (w 0x1b440018def0f85 0x1e8c32e80071152 0xc008833b0f9a 0x1f746318002800f) (w 0x8cc14182728023 0xc6426280d68043 0x960c682928047 0x2b3c607895d0fe1)) (q (w 0x92014c00302a2 0xa413c81e3045e 0x30c0988129025a 0x18d449287cd0676) (w 0x1f7400187a30cba 0xefa003c0070022 0x1b440fe8aa30a62 0x13ec00188a9114e)))) (q (q (q (w 0x1ad40014025800e 0x238411f8d9c8053 0x22ca015c877176a 0x231c015802d8472) (w 0x8431a89250d46 0x2622015c7a30cba 0x2c0d680bf0406 0x249c49d86831266)) (q (w 0x1e8c32e802112ce 0xc40ee88a68063 0x36740f4402b8056 0x8fc5da80bf1312) (w 0x2384555816f04ee 0x21bc43481450512 0x36c01480210056 0x197431a89250c3a))) (q (q (w 0x60a014c0030f46 0x176c1a488a7033e 0x22a4368861d165e 0xd60ed8a988067) (w 0x6b400b82dd0ce1 0x7746978683100e 0x1ec43d1896703fa 0x142c40881991302)) (q (w 0x1a2401a85070a3a 0x203c31a874f182a 0xfe1dc8384806f 0x204401980371531) (w 0xa44078c15102a 0x1c01280030d12 0x229c0fe8a50804b 0xfe42b689c915ba))))) (q (q (q (q (w 0x37ac41a40298402 0xb4019c7bf028a 0x544351806d00b6 0xbc27980bc806f) (w 0x1b402d81dd0066 0x16140a880370062 0x18d43a789250c02 0x36c3ec87a312ce)) (q (w 0xd2472b402f8c3a 0x7a459785db02a6 0x1f32018c635124a 0x94014802f805e) (w 0x9600384fb0006 0x8413b80611b19 0x22141448aab0016 0x1e8c32e89271276))) (q (q (w 0x24ec005402982a2 0x8c1c1400b924e 0x8465b83b910b2 0x16c2b8883b0f8a) (w 0x544005805500da 0x197400385410006 0x22a436881f50f46 0x8e36885a48043)) (q (w 0x202c0fb84dd1c69 0x140c5d8803d0c1a 0x20540a9814b0a02 0x7a401d81a08067) (w 0x11b42d883cf0066 0x2ebc34c86ab0486 0x2a6404b81ff176a 0x1a242a08683023e)))) (q (q (q (w 0x1e2c49387031276 0x259c31a89251152 0xc6426240338f46 0x32dc1dc880b0706) (w 0xcc02a8ca1026e 0x62436887b1080e 0x205c40a8cf91152 0x1c0018021101e)) (q (w 0xa141394021804a 0x362410540338466 0x53411c81990322 0x1d3c43c84f31166) (w 0x19740a880330c6a 0x53409e40378f46 0x6640c884f30cae 0x1a8c00581ad017e))) (q (q (w 0x259c31a874f0d06 0x1e8c32e81510066 0x5dc0cc86ba8067 0x24cc35181ad017e) (w 0x141c3d189670d06 0xf631a874f02a2 0x1e8c4b381ad026d 0xee446640338066)) (q (w 0xa2401982768083 0x5443d1865d006e 0x1b401f883a8067 0xf43e282d300aa) (w 0x57c43b8189134e 0x18d43a785850066 0xcc011886e8067 0x261a011c0031152)))))) (q (q (q (q (q (w 0x176c347855f0072 0x372a019c6a3165e 0xde3d0862306a2 0xdc0a980171165) (w 0x24ec341811f0dbe 0x1d3c4d68795124e 0xde454878b0c6a 0x19644068d490f41)) (q (w 0x19c0308ca10266 0x26b4050803700aa 0x205467c88110b62 0x203c07f8817182a) (w 0x1e2c3a789670046 0x8445486350f46 0x8601280070006 0x19740a880e104f1))) (q (q (w 0x34ca01cc0030f46 0x361417f82e502f2 0x1160a889a70a0e 0x2a023c0cb131d) (w 0x8cc11f854101ae 0x843ec80030072 0x2c279803c8097 0x1efc0208046807b)) (q (w 0x1bbc02284f30b5a 0x8fc6ce86590eae 0x18042c280e10072 0x1e8c32e86350e9e) (w 0x184036806700aa 0xca01cc00300b6 0x27412b8a751312 0x1dc4cc827704f2)))) (q (q (q (w 0x13cc72588b305fe 0x18401c8835107a 0x54401e806700da 0x18d43a786010b0a) (w 0xce00187a30cba 0x84012804b0fb2 0x19642954021800e 0x79c00b82ff02ee)) (q (w 0x6a012c8b3019a 0x843e6401b8772 0x10615c89328043 0x6ec01d8c010341) (w 0x24cc351812302ea 0x12e2a0833b0186 0xb4c4be803f0fa1 0x1bbc02285ad008e))) (q (q (w 0x1846ce86590eae 0x12c02a806700da 0x8fc11980590c02 0x1d3c32e827704f2) (w 0x249c31a87a31276 0x30c2c2800302a2 0x1c010833b0f9a 0x29d46c2403f8fb2)) (q (w 0x16144c884f30512 0x36743ab87d10072 0x9e411f804100da 0x1f34061815104ee) (w 0x197431a874f0676 0xfc3ec80030f46 0xd7a003c021000e 0xbfc0fc4021831a))))) (q (q (q (q (w 0xfe0a88a608073 0x10631a892503c9 0x261c022c0b907cd 0x184453820303fe) (w 0x1c12a800b00ce 0x1e8c32e81510a82 0x11e3e680030fb2 0x9540228dc50079)) (q (w 0x5443d1865d0b0a 0x1c0118601114e 0xc3ec80470022 0x52a011c007047a) (w 0x1a0c0cc8191035a 0x18d4492804103ce 0x286201ec7a312ce 0x1d3c02a8ca10036))) (q (q (w 0x52a00dc8110c6a 0x954300802503fe 0x33e401b40418b0a 0x1b7c020881501fe) (w 0x1a0c08f803d035a 0x24ec12a88170036 0x259c31a8925124e 0x204460a880f0f46)) (q (w 0x152c01a88b28037 0xe0c1c2831905a6 0x1546508a190772 0x27443448255007a) (w 0x204460a880f0c6a 0x52c00b850a806b 0x47c0d686df0cae 0x1d3c493893b0d06)))) (q (q (q (w 0xf63d189670c6a 0x77c0ee82390a15 0xd40ff8bb5007a 0x3054408801b0c3a) (w 0x18d43a78023101e 0x9540018011008e 0x8401f401b800e 0x1c3e680030fb2)) (q (w 0x197415c8d32800f 0xc3ec81510f46 0x1c00d87cd0676 0xa409b87e0800f) (w 0x2e42a0800b01c2 0x3443ec80031332 0x26d2005c7cd000e 0x8627d801b840a))) (q (q (w 0x30c3e985ef0579 0xc00580211332 0x2e3e6800701a2 0x22cc3e2852503f1) (w 0x1e443ed83b91c96 0xb3c01981d102a2 0x54431a874f0026 0x14840fc40138006)) (q (w 0x141a010ce4b1166 0x1d3c03d89a70072 0x1f6a011c1510c6a 0x4c01181510042) (w 0x17c0ca86350e9e 0x47c03080551332 0x1f6406889271276 0x4e00180070016))))))) (q (q (q (q (q (q (w 0x20d472580391165 0x1d3c3ec81510026 0x1844cc81950c6a 0x2c493893b023e) (w 0x4e001800701a2 0x1874015823d005d 0x318c011402182a2 0x47c03087d90042)) (q (w 0x230c0688999032a 0x1c00980030d12 0x9da005c7cd0016 0x1cc3e9401383be) (w 0x8e2fc800a8043 0x1afc00940218042 0x4e4cf86891656 0xa014c98903d1))) (q (q (w 0x1f4c06185ed0026 0x1f3400580210046 0x25c07186708017 0x8614581828027) (w 0x2a011c0371419 0x76c012402b8be2 0x25c27986df0062 0xa2017c6890d4e)) (q (w 0x80c5d7869102b6 0x195c34880a68053 0xce1018bb5175e 0x7dc0f485430b61) (w 0x1aac00b80150486 0x7a2014cbaf0052 0x400a80358342 0x25c5d780330d32)))) (q (q (q (w 0x1c0c014400183fe 0x1a9c3d18967124e 0x2a00ac06d0d12 0x2744cd40298bf6) (w 0x26643418137013e 0x11b201bc7a312ce 0x1a7a01cc0990136 0x6c298818d03fa)) (q (w 0xf64e48003136a 0xfe2e585c91c01 0xc036803d0fc5 0x308c34f403d89f6) (w 0x6340fe8009044a 0x26d400d89c90a62 0x440d3803d107a 0xc01484fb0056))) (q (q (w 0x2a640ff802e8013 0x654268887710de 0x6da00dc68900da 0x3441628085000a) (w 0xb84459402f832a 0x80c018814b1312 0x2a6436f802103fe 0xbc42f885d0d82)) (q (w 0x25c344806d0db6 0x8600d84d1032a 0x144009891910a1 0x9141178a99007e) (w 0xfb45238005001a 0x249c47a8269010a 0x1b426887a312ce 0x9c0ca80d10d12))))) (q (q (q (q (w 0x1600d81950042 0x2b1c20683190639 0x1243a284a102e6 0x3143f8400d8362) (w 0x21440c483130f7a 0x2c2c2308a0c8027 0x694422883f09e6 0x20fa010c00300da)) (q (w 0x214a013c84515d2 0x5ec26680c1001e 0x196c3b68bb3004e 0x80c01085cb176a) (w 0x249c3818a9903fe 0x25c344874b13be 0x358c00184d1032a 0x1400680130bfa))) (q (q (w 0x1b44938703058a 0x161400d819501a2 0xb8433840058006 0xc40ed88b3039e) (w 0x2a6427981ff0dbe 0x25c002887110f2 0x9a403684d1032a 0x1600186890b0a)) (q (w 0x5c2d885cb1311 0x76c14988b3045e 0x7fc1018031031a 0x2a6406880970dbe) (w 0x24ec3448683023e 0x13cc3d18967124e 0x7740ef802c801b 0x20ec41a800d114e)))) (q (q (q (w 0x2c00480051066 0xa400180110b0a 0x101c00040058056 0x1a9c36d886f1532) (w 0x25c16e813a8003 0xffc34287188013 0x90c4cd83e1058e 0x2ed45d7870f0d56)) (q (w 0x101c54c81ff0406 0x9a4004800d8db6 0x1e8c4b389270e06 0x65404b868900da) (w 0x1a6401a400989a2 0x2a640ff8baf0296 0x2436a800f8d4e 0x25c00087e1080e))) (q (q (w 0x9a403684d1032a 0x1b6c493893b0b0a 0x62a080030d12 0x16c421085010c15) (w 0x340f482431336 0x2ebc071803b0d56 0x24ec08f8a99001e 0x22a43c586a7124e)) (q (w 0x1b6c20387a312ce 0x2601b80390d12 0x27ac01b8039026e 0x150400088331076) (w 0x1874001858504d2 0x16c415482228003 0x52c32b85cf0d5e 0x1b7c0ff802502a6)))))) (q (q (q (q (q (w 0x21dc437815f1532 0x1a9c03687a312ce 0x13440ca80970d12 0x21a400a8a98801b) (w 0x13440ca80970d12 0x242798022801f 0x101c00780098b8e 0x1b6c036800d0b8e)) (q (w 0xe409b400d8d12 0x27ac004800f806e 0x400688331076 0xac01480050c3a) (w 0x161400582690006 0xda416040018022 0x10c03e80030086 0x2134672800e800b))) (q (q (w 0xce41a1400d9096 0x4e00c8884801f 0x4dc08f8033114d 0x24ec01b80bb0182) (w 0x1b6c20386a7124e 0x4c42640158d12 0x299471381448027 0x193403f83b90562)) (q (w 0x69c0018335094a 0x38b2007c00f003e 0x212c42c87f901b2 0x21044a98e2c802f) (w 0x23c4fd4019909e 0x641da804f044e 0xc640f08017010a 0x7c00188ef0ada)))) (q (q (q (w 0x2200bc4fb0bfa 0xac3f04019826e 0x210c00680088037 0x2400c80148013) (w 0x1f8c2e380370072 0x17f400780170036 0x442c282690006 0x249c394893b09f6)) (q (w 0x2c000802b0052 0x362fe800a8013 0x3e432808910b1 0x7c00780850fad) (w 0x213c4318840801f 0x4c09580850d82 0x27b2007c01f001e 0x306460d859d0bd2))) (q (q (w 0x1400783b51c0e 0xa4004800d003e 0xac000800b0022 0x34435c88aa8003) (w 0x1f340618125155a 0x43e8806d0676 0xd2c23240058006 0xb7c5508ac506e6)) (q (w 0x2421e87e08013 0x37c07180cb0bda 0xf645b787030e52 0x143ea8927155a) (w 0x30c00187d100da 0x16000833b0f9a 0x1f340618e5f1559 0x1c06880030676))))) (q (q (q (w 0x162fd8001000a 0x22aa003c98d0001 0x260008125003a 0x2bd41c4825f1155) (w 0x1f4416e80090faa 0xcec00180050fb2 0x22ac00040058002 0x131c23f8bce8017)) (q (w 0x1c6c0928b9b0872 0x25f419d89270e52 0x1400580070faa 0x3484000c0090002) (w 0x1e0008976800b 0x1f32004c0011a1d 0x37bc00187d3048e 0x47408007000a))) (q (w 0x5442378d32800b 0xcec00180090fb2 0x22ac14b8def0f9a 0x8e81000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h55 h59 h61 h76 h79 h94 h95 h96 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u32 := (R (R (R Z3925 u12 12) u76 76) u96 96)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s2536570 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4031,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1186,(R u34 Z2125 34),Z3071⟩,⟨⟨(R Z348 u79 79),Z4165,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1394,Z2330,Z3465⟩,⟨(R Z668 u79 79),(R u34 Z1810 34),Z2598,Z3684⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R Z2804 u114 114),Z3845⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1218,Z2174,(R Z3198 u61 61)⟩,⟨(R u1 Z426 1),(R u94 Z1481 94),Z2358,Z3538⟩,⟨(R (R u15 Z749 15) u31 31),Z1866,Z2653,Z3733⟩,⟨(R Z1048 u17 17),Z2029,(R (R Z2909 u119 119) u128 128),Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4115,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1254,Z2229,(R u63 Z3270 63)⟩,⟨(R u15 Z530 15),(R u32 (R Z1631 u31 31) 32),(R u63 Z2388 63),Z3582⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),Z2700,Z3765⟩,⟨(R u18 Z1088 18),Z2054,Z2958,Z3914⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4137,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u94 (R u82 Z1319 82) 94),Z2283,Z3337⟩,⟨(R u15 Z632 15),Z1765,Z2474,Z3633⟩,⟨Z950,(R u98 Z1948 98),Z2767,Z3806⟩,⟨Z1141,(R Z2086 u33 33),Z3003,(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1191 32),(R u34 Z2134 34),Z3091⟩,⟨Z387,(R u32 Z1401 32),Z2335,Z3491⟩,⟨(R Z695 u30 30),(R u98 Z1827 98),(R (R Z2619 u55 55) u59 59),Z3692⟩,⟨(R u82 Z1011 82),Z2011,Z2875,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1232 u96 96),(R Z2193 u59 59),Z3220⟩,⟨(R u65 Z447 65),(R u94 Z1533 94),Z2363,Z3546⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z1874 u33 33),(R Z2670 u50 50),Z3739⟩,⟨Z1063,Z2039,Z2921,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,(R Z2247 u12 12),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2396 63),Z3594⟩,⟨Z922,(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),Z3774⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2058,Z2968,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4153,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1341,(R Z2300 u61 61),Z3384⟩,⟨Z638,Z1777,(R Z2483 u111 111),Z3641⟩,⟨Z962,Z1965,(R Z2778 u50 50),Z3813⟩,⟨(R (R Z1155 u31 31) u55 55),Z2096,(R Z3017 u114 114),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1199 32),(R u98 Z2151 98),(R Z3096 u59 59)⟩,⟨Z404,(R (R Z1446 u76 76) u96 96),Z2342,Z3498⟩,⟨(R u94 Z717 94),(R u98 Z1837 98),(R u123 Z2629 123),Z3706⟩,⟨Z1027,Z2017,(R Z2883 u55 55),Z3866⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4105,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1236,(R u123 Z2204 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z455,(R u94 Z1545 94),Z2368,Z3561⟩,⟨(R u32 (R u15 Z787 15) 32),Z1881,Z2680,Z3749⟩,⟨(R Z1070 u81 81),Z2043,(R (R Z2934 u59 59) u61 61),Z3901⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4127,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1285 u81 81),Z2255,Z3321⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u15 Z2402 15) 63),Z3614⟩,⟨Z935,(R u34 Z1922 34),(R (R Z2750 u119 119) u125 125),Z3791⟩,⟨(R u82 Z1115 82),Z2065,Z2977,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨Z329,Z4157,Z329,Z329⟩,Z1355,Z2311,Z3427⟩,⟨Z652,Z1790,(R Z2487 u128 128),Z3661⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),Z2783,Z3826⟩,⟨(R Z1176 u95 95),Z2109,(R u127 (R u123 Z3051 123) 127),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1211,(R u98 Z2160 98),Z3111⟩,⟨(R u1 Z420 1),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2351,Z3517⟩,⟨(R u15 Z735 15),Z1852,(R u123 Z2640 123),Z3721⟩,⟨Z1039,Z2021,Z2901,Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4111,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1245,Z2223,(R u63 Z3266 63)⟩,⟨(R u15 Z524 15),(R u32 Z1623 32),Z2374,Z3575⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1894,(R Z2694 u114 114),Z3760⟩,⟨Z1076,Z2047,(R u123 Z2941 123),Z3908⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4131,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u18 Z1297 18),Z2270,Z3327⟩,⟨(R u15 Z622 15),Z1753,Z2458,Z3618⟩,⟨(R Z940 u17 17),(R u98 Z1937 98),Z2756,Z3800⟩,⟨Z1129,Z2076,(R Z2990 u50 50),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨Z336,Z4161,Z336,Z336⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3460⟩,⟨Z664,Z1799,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3670⟩,⟨(R u18 Z985 18),Z1988,Z2794,Z3835⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2116 u97 97),(R u127 (R u123 Z3061 123) 127),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4032,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u32 Z1187 32),(R u34 Z2128 34),Z3085⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,(R u32 Z1395 32),Z2331,Z3467⟩,⟨(R Z670 u79 79),(R u34 Z1811 34),Z2610,Z3686⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R Z2805 u114 114),Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2179,(R (R Z3199 u30 30) u61 61)⟩,⟨(R u65 Z441 65),Z1490,Z2359,Z3540⟩,⟨(R (R u15 Z750 15) u31 31),Z1867,Z2654,Z3735⟩,⟨Z1051,Z2031,(R (R Z2910 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1256 u17 17),Z2231,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u15 Z531 15),(R u34 Z1719 34),(R u63 Z2390 63),Z3589⟩,⟨(R u82 Z910 82),Z1905,Z2719,Z3769⟩,⟨(R u18 Z1089 18),Z2055,(R Z2963 u125 125),Z3915⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4138,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u94 (R u82 Z1325 82) 94),Z2285,Z3339⟩,⟨(R u15 Z633 15),Z1766,Z2476,Z3635⟩,⟨Z951,(R u98 Z1950 98),Z2768,Z3808⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2088 u33 33),Z3004,(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4040,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1192,(R u34 Z2137 34),(R Z3092 u59 59)⟩,⟨Z400,(R u32 Z1407 32),Z2337,Z3493⟩,⟨(R u94 Z700 94),(R u98 Z1828 98),(R (R Z2620 u55 55) u59 59),Z3696⟩,⟨Z1021,Z2013,Z2878,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1233 u96 96),(R Z2195 u59 59),(R u94 Z3221 94)⟩,⟨(R u65 Z449 65),(R u94 Z1534 94),Z2364,Z3553⟩,⟨(R u15 Z781 15),(R Z1875 u33 33),(R Z2673 u50 50),Z3741⟩,⟨Z1064,Z2040,Z2922,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1273,Z2250,Z3317⟩,⟨(R (R Z560 u76 76) u79 79),(R u98 Z1735 98),(R u63 (R u15 Z2398 15) 63),Z3595⟩,⟨Z924,(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3786⟩,⟨(R u82 Z1109 82),Z2059,Z2969,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z319,Z4154,Z319,Z319⟩,Z1343,(R Z2302 u61 61),Z3385⟩,⟨Z643,Z1778,(R (R Z2484 u111 111) u128 128),Z3642⟩,⟨(R Z966 u81 81),Z1971,(R Z2779 u50 50),Z3816⟩,⟨Z1156,Z2097,(R u127 (R u123 Z3045 123) 127),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1200 32),(R u98 Z2152 98),(R u123 Z3099 123)⟩,⟨Z405,Z1447,Z2343,Z3500⟩,⟨Z719,(R u98 Z1839 98),Z2630,Z3716⟩,⟨Z1032,Z2018,(R Z2884 u55 55),Z3868⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,Z1239,Z2211,(R u63 Z3235 63)⟩,⟨Z469,(R u94 Z1546 94),Z2369,Z3564⟩,⟨(R u32 Z791 32),Z1886,Z2690,Z3756⟩,⟨(R Z1071 u81 81),Z2044,(R (R Z2935 u59 59) u61 61),Z3902⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4128,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1286 u81 81),Z2257,Z3323⟩,⟨(R u15 Z619 15),Z1746,Z2435,Z3615⟩,⟨Z936,(R u34 Z1924 34),(R (R Z2752 u119 119) u125 125),Z3793⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2067,Z2978,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨Z330,Z4158,Z330,Z330⟩,(R (R Z1363 u31 31) u59 59),Z2320,Z3445⟩,⟨Z653,Z1791,Z2499,Z3663⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),Z2787,Z3829⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),(R u127 (R u123 Z3055 123) 127),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1212,Z2166,(R Z3123 u128 128)⟩,⟨(R u1 Z421 1),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2354,Z3521⟩,⟨(R (R u15 Z745 15) u31 31),Z1854,(R Z2643 u119 119),Z3722⟩,⟨Z1043,Z2025,Z2904,Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1247,Z2224,(R u63 Z3267 63)⟩,⟨(R u15 Z525 15),(R u32 (R (R Z1628 u30 30) u31 31) 32),Z2375,Z3577⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z1898,(R Z2695 u114 114),Z3762⟩,⟨(R u18 Z1077 18),Z2051,(R u123 Z2952 123),Z3909⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4132,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u18 Z1302 18),(R Z2273 u76 76),Z3328⟩,⟨Z628,Z1754,Z2459,Z3619⟩,⟨(R Z941 u17 17),(R u98 Z1938 98),Z2757,Z3801⟩,⟨Z1130,Z2077,(R Z2991 u50 50),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨Z342,Z4162,Z342,Z342⟩,(R u123 Z1382 123),(R Z2327 u125 125),Z3462⟩,⟨(R Z665 u79 79),(R u34 Z1800 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3680⟩,⟨(R u82 Z997 82),Z1991,Z2795,Z3837⟩,⟨(R (R Z1181 u95 95) u119 119),Z2117,(R u127 (R u123 Z3062 123) 127),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1189,(R u34 Z2131 34),Z3086⟩,⟨⟨Z363,Z4167,Z363,Z363⟩,Z1398,Z2332,Z3488⟩,⟨Z671,(R u34 Z1813 34),(R (R Z2615 u55 55) u59 59),Z3688⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z2859,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,Z2185,(R (R Z3200 u30 30) u61 61)⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2361,Z3542⟩,⟨Z777,Z1868,Z2655,Z3737⟩,⟨Z1053,Z2033,(R Z2911 u128 128),Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4119,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1259 u17 17),Z2235,(R u63 Z3272 63)⟩,⟨Z532,(R u34 Z1720 34),(R u63 (R u15 Z2392 15) 63),Z3591⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3771⟩,⟨(R u18 Z1095 18),Z2056,Z2965,Z3916⟩⟩,⟨⟨⟨Z316,Z4139,Z316,Z316⟩,(R u94 (R u82 Z1331 82) 94),(R Z2297 u61 61),Z3341⟩,⟨(R u15 Z634 15),(R Z1768 u33 33),Z2479,Z3637⟩,⟨Z960,Z1958,Z2769,Z3809⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2089 u33 33),(R Z3015 u114 114),Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u32 Z1196 32),(R u98 Z2145 98),(R Z3093 u59 59)⟩,⟨Z401,(R u32 Z1412 32),Z2339,Z3495⟩,⟨Z701,(R u98 Z1829 98),(R u123 Z2622 123),Z3697⟩,⟨Z1023,Z2014,(R Z2880 u55 55),Z3860⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,(R Z1234 u96 96),(R Z2196 u59 59),(R u94 Z3222 94)⟩,⟨(R u65 Z450 65),(R u94 Z1535 94),Z2365,Z3559⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1877 u33 33),Z2678,Z3742⟩,⟨Z1065,Z2041,Z2932,Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4123,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1274,Z2252,Z3318⟩,⟨(R (R Z561 u76 76) u79 79),(R u98 Z1736 98),(R u63 Z2399 63),Z3596⟩,⟨Z926,(R u34 Z1917 34),(R (R Z2747 u119 119) u125 125),Z3787⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2060,Z2971,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4155,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1344,Z2307,Z3395⟩,⟨Z650,Z1779,(R (R Z2485 u111 111) u128 128),Z3644⟩,⟨(R Z967 u81 81),(R Z1979 u55 55),Z2781,Z3817⟩,⟨Z1158,Z2102,(R u127 (R u123 Z3049 123) 127),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1202 32),(R u98 Z2154 98),(R u123 Z3100 123)⟩,⟨Z406,Z1464,Z2344,Z3505⟩,⟨(R u15 Z725 15),(R u98 Z1840 98),(R u123 Z2634 123),Z3718⟩,⟨Z1037,Z2019,Z2897,Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1241,(R u123 Z2212 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R (R Z506 u66 66) u76 76),(R (R u94 Z1547 94) u96 96),Z2370,Z3572⟩,⟨(R u32 Z793 32),Z1892,Z2691,Z3758⟩,⟨(R Z1072 u81 81),Z2045,(R (R Z2938 u59 59) u61 61),Z3906⟩⟩,⟨⟨⟨Z300,Z4129,Z300,Z300⟩,Z1288,Z2261,Z3324⟩,⟨(R u15 Z620 15),Z1751,Z2446,Z3616⟩,⟨Z937,(R u98 Z1932 98),Z2753,Z3794⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2070,Z2981,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z332,Z4159,Z332,Z332⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3451⟩,⟨Z654,(R Z1794 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3665⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),Z2788,Z3830⟩,⟨(R Z1178 u119 119),(R Z2114 u97 97),(R u127 (R u123 Z3056 123) 127),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,Z2170,Z3177⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),Z2356,Z3524⟩,⟨(R (R u15 Z747 15) u31 31),Z1855,Z2647,Z3724⟩,⟨(R Z1044 u17 17),Z2026,(R (R Z2906 u119 119) u128 128),Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4113,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1248,Z2226,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z528,(R u32 (R (R Z1629 u30 30) u31 31) 32),Z2380,Z3578⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1900 u97 97),(R Z2697 u114 114),Z3763⟩,⟨(R u18 Z1082 18),Z2052,(R u123 Z2953 123),Z3912⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4135,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u18 Z1303 18),Z2276,Z3333⟩,⟨(R u15 Z630 15),Z1763,Z2460,Z3620⟩,⟨Z948,(R u98 Z1942 98),Z2761,Z3803⟩,⟨Z1132,Z2080,Z2992,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨Z345,Z4163,Z345,Z345⟩,(R u123 Z1387 123),(R (R Z2328 u111 111) u125 125),Z3463⟩,⟨(R Z666 u79 79),(R u34 Z1801 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3682⟩,⟨(R u82 Z998 82),Z1997,(R Z2800 u114 114),Z3841⟩,⟨Z1182,(R u34 Z2119 34),(R u127 (R u123 Z3063 123) 127),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1190 32),(R u34 Z2132 34),Z3087⟩,⟨Z377,(R u32 Z1399 32),Z2333,Z3489⟩,⟨(R Z694 u30 30),(R u98 Z1826 98),(R (R Z2616 u55 55) u59 59),Z3691⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z2872,Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1229 u96 96),(R Z2191 u59 59),(R (R Z3201 u30 30) u61 61)⟩,⟨(R u65 Z446 65),(R u94 Z1532 94),Z2362,Z3543⟩,⟨(R u15 Z779 15),Z1872,Z2656,Z3738⟩,⟨Z1058,Z2034,Z2912,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1260 u17 17),Z2240,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R Z536 u12 12),(R u34 Z1723 34),(R u63 Z2394 63),Z3593⟩,⟨Z917,(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3773⟩,⟨(R u82 Z1103 82),Z2057,Z2966,Z3917⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4140,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u94 (R u82 Z1332 82) 94),(R Z2299 u61 61),Z3372⟩,⟨Z637,(R Z1769 u33 33),(R (R Z2482 u111 111) u128 128),Z3639⟩,⟨Z961,Z1962,(R Z2776 u50 50),Z3810⟩,⟨(R (R Z1154 u31 31) u55 55),Z2091,(R Z3016 u114 114),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1197 32),(R u98 Z2148 98),(R Z3094 u59 59)⟩,⟨Z402,(R Z1418 u12 12),Z2341,Z3496⟩,⟨(R u94 Z713 94),(R u98 Z1836 98),(R u123 Z2628 123),Z3704⟩,⟨Z1025,Z2016,(R Z2881 u55 55),Z3861⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4104,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1235,Z2198,(R u94 Z3223 94)⟩,⟨(R u65 Z452 65),(R u94 Z1536 94),Z2367,Z3560⟩,⟨(R u15 Z786 15),Z1880,Z2679,Z3745⟩,⟨Z1069,Z2042,(R (R Z2933 u59 59) u61 61),Z3900⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4124,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1280,Z2254,Z3319⟩,⟨(R (R Z563 u76 76) u79 79),(R u98 Z1739 98),(R u63 (R u15 Z2401 15) 63),Z3613⟩,⟨Z934,(R u34 Z1918 34),(R (R Z2748 u119 119) u125 125),Z3789⟩,⟨(R u82 Z1114 82),Z2064,Z2972,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨Z323,Z4156,Z323,Z323⟩,Z1349,Z2309,Z3422⟩,⟨Z651,Z1789,(R (R Z2486 u111 111) u128 128),Z3651⟩,⟨Z970,Z1980,Z2782,Z3823⟩,⟨Z1167,Z2103,(R u127 (R u123 Z3050 123) 127),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1205,(R u98 Z2157 98),(R u123 Z3105 123)⟩,⟨(R u1 Z417 1),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2345,Z3506⟩,⟨(R u15 Z729 15),Z1850,(R u123 Z2635 123),Z3719⟩,⟨Z1038,Z2020,Z2898,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1242,(R Z2218 u111 111),(R u63 Z3265 63)⟩,⟨Z512,(R (R u94 Z1552 94) u96 96),Z2371,Z3574⟩,⟨Z818,Z1893,Z2692,Z3759⟩,⟨(R Z1074 u81 81),Z2046,(R u123 Z2940 123),Z3907⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4130,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u18 Z1290 18),Z2266,Z3325⟩,⟨(R u15 Z621 15),Z1752,Z2449,Z3617⟩,⟨(R Z938 u17 17),(R u98 Z1936 98),Z2755,Z3799⟩,⟨(R u82 Z1121 82),Z2074,(R Z2989 u50 50),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨Z333,Z4160,Z333,Z333⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3456⟩,⟨Z663,(R Z1796 u97 97),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3668⟩,⟨(R u18 Z983 18),Z1985,Z2793,Z3833⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2115 u97 97),(R u127 (R u123 Z3057 123) 127),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2172,Z3194⟩,⟨(R u1 Z424 1),(R u94 Z1478 94),Z2357,Z3536⟩,⟨(R (R u15 Z748 15) u31 31),Z1860,Z2652,Z3726⟩,⟨(R Z1046 u17 17),Z2028,(R (R Z2907 u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1251,Z2228,(R u63 Z3269 63)⟩,⟨(R u15 Z529 15),(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u63 Z2385 63),Z3579⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),(R Z2699 u114 114),Z3764⟩,⟨(R u18 Z1083 18),Z2053,(R u123 Z2954 123),Z3913⟩⟩,⟨⟨⟨Z310,Z4136,Z310,Z310⟩,(R Z1311 u30 30),Z2281,Z3335⟩,⟨(R u15 Z631 15),Z1764,Z2472,Z3632⟩,⟨Z949,(R u98 Z1943 98),Z2762,Z3805⟩,⟨Z1135,Z2083,Z2997,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4164,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1388 u95 95),Z2329,Z3464⟩,⟨(R Z667 u79 79),(R u34 Z1802 34),Z2594,Z3683⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R Z2802 u114 114),Z3842⟩,⟨(R u32 Z1184 32),(R u34 Z2122 34),(R u123 Z3068 123),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
