import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3309881) (lf 90119) (lf 90119)) (lf 35736342732817) (lf 106115288670369) (lf 57731273482279)) (node (node (lf 1171471) (lf 3424615) (lf 1171471) (lf 1171471)) (lf 58827831894059) (lf 13758980235) (lf 13429788193594314162220)) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (lf 62126769446953) (lf 1080978823360086160) (lf 136905641074869)) (node (node (lf 32437673615371) (lf 138551351017536) (lf 32437673615371) (lf 32437673615371)) (lf 11511308765289616048152) (lf 66526426767385) (lf 8658067521))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (lf 725166411895472272) (lf 56630151028807) (lf 1908841)) (node (node (lf 87420906365063) (lf 3375473) (lf 87420906365063) (lf 87420906365063)) (lf 1053944578930204810) (lf 14027432139) (lf 62129722499121)) (node (node (lf 954862087250813074) (lf 1277980) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607917) (lf 1089988771796639890) (lf 13872528070710125199448)) (node (node (lf 12550627475) (lf 133056342933606) (lf 12550627475) (lf 12550627475)) (lf 33539064487979) (lf 14832722075) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 3440975) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 127007486173319) (lf 136905372803241)) (node (node (lf 7600842271574581174410) (lf 3408249) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15906218125) (lf 12322848423588720590862) (lf 64329148555347)) (node (node (lf 118208171532435) (lf 131951999451166) (lf 118208171532435) (lf 118208171532435)) (lf 102816485367955) (lf 16443482325) (lf 8255266875)) (node (lf 990879889489084564) (lf 12550750362) (lf 12839492372788570325020) (lf 3244315))) (node (node (node (lf 13624254603) (lf 3178845) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 13490512009) (lf 130307900137643)) (node (node (lf 114910844690577) (lf 3408255) (lf 114910844690577) (lf 114910844690577)) (lf 96768768688294) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 101715094446217) (lf 2031736) (lf 101715094446217) (lf 101715094446217)) (lf 12416622771) (lf 14430134471) (lf 139104597410012)) (node (lf 720663361889681550) (lf 68723570810909) (lf 6241787937) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (lf 4362346521) (lf 106115221553312) (lf 1612345848116297766)) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (lf 10994736881380184383498) (lf 15772246155) (lf 139104127639757)) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (lf 91882494582086001678942224) (lf 47834460741651) (lf 2040051)) (node (node (lf 102815008792731) (lf 131955220676686) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 136903762043081) (lf 1056881))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (lf 864779649611399312) (lf 56630151012359) (lf 66527500755017)) (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (lf 4094009387) (lf 14832771277) (lf 13577380161132188794928)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 132503030800529) (lf 7852433491) (lf 16712114361)) (node (node (lf 33537051025421) (lf 133056611369066) (lf 33537051025421) (lf 33537051025421)) (lf 67624059232283) (lf 14765670554) (lf 3547567))) (node (node (node (lf 900812294652502150) (lf 3178833) (lf 900812294652502150) (lf 900812294652502150)) (lf 95668787273862) (lf 1646665) (lf 1080992019110232232)) (node (node (lf 82209907356971112272592904) (lf 3539321) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 26941189316623) (lf 114912858267791) (lf 13651140117478999998514)) (node (node (lf 963857191877664902) (lf 1425454) (lf 963857191877664902) (lf 963857191877664902)) (lf 133052988022930) (lf 48934106488855) (lf 68727732084829)) (node (lf 1302559) (lf 35738222026781) (lf 14832738461) (lf 3440927))) (node (node (node (lf 11476885643) (lf 3375457) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 15638143177) (lf 129758144315562)) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96218677297294) (lf 5436416017) (lf 68727597867093)) (node (node (lf 119309428072601) (lf 126456320278586) (lf 119309428072601) (lf 119309428072601)) (lf 16443187381) (lf 1777753) (lf 139104597410012)) (node (lf 87421510402190) (lf 4362592315) (lf 12987084340326780502048) (lf 3440943)))) (node (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (lf 106113677910173) (lf 696397) (lf 15638257863)) (node (node (lf 43432789794827) (lf 3441003) (lf 43432789794827) (lf 43432789794827)) (lf 129205167038635) (lf 6241755211) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 113259898847256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 1522279351851835410) (lf 1990871)) (node (node (lf 102814874558603) (lf 126458199326806) (lf 102814874558603) (lf 102814874558603)) (lf 864792845361676440) (lf 136903761928345) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482921) (lf 12027736550504451858438) (lf 66528037642281)) (node (node (lf 113811198697611) (lf 3391859) (lf 113811198697611) (lf 113811198697611)) (lf 7315267629) (lf 15906480269) (lf 132507057660081)) (node (node (lf 47830836371463) (lf 133051376877596) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827363070096) (lf 7852499029) (lf 136905641238713)) (node (node (lf 85837127663781805736280084) (lf 136355548954736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124558541550665770) (lf 1810525) (lf 3244303))) (node (node (node (lf 5033271307) (lf 3342675) (lf 5033271307) (lf 5033271307)) (lf 1384489) (lf 5973352521) (lf 67627280851019)) (node (node (lf 97316511015053) (lf 3375485) (lf 97316511015053) (lf 97316511015053)) (lf 11142112670088899674126) (lf 114363102478478) (lf 16443662515)) (node (node (lf 48929945346057) (lf 1523770) (lf 48929945346057) (lf 48929945346057)) (lf 4094074931) (lf 12617996333166656798742) (lf 68727329366077)) (node (lf 86441664369572614550798350) (lf 33539064438813) (lf 1135028616360984732) (lf 3178789))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (lf 15637749897) (lf 1663051) (lf 62129722712141)) (node (node (lf 1812127763) (lf 95667175669776) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 114912858316945) (lf 13724936101522781667380)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 5973401625) (lf 1056831)) (node (lf 2214846493) (lf 4228341791) (lf 194620672491619) (lf 3178801)))) (node (node (node (node (lf 4764917767) (lf 3473729) (lf 4764917767) (lf 4764917767)) (lf 88521223381137) (lf 1745101) (lf 15504007335)) (node (node (lf 81605370651179753903570950) (lf 3244397) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 129205167022219) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 86321931657363) (lf 131951596797976) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783057) (lf 14295916691) (lf 66528306077785)) (node (node (lf 10671579283) (lf 136353804124246) (lf 10671579283) (lf 10671579283)) (lf 1116998273120665752) (lf 1117012018962432152) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 3293515) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628003282983) (lf 118210990497927) (lf 136905372803303)) (node (node (lf 113811198828687) (lf 3309941) (lf 113811198828687) (lf 113811198828687)) (lf 11611234445) (lf 44535523106831) (lf 132506990543024)) (node (node (lf 118207768879251) (lf 113260301500446) (lf 118207768879251) (lf 118207768879251)) (lf 63225475784723) (lf 16443416787) (lf 8389615723)) (node (node (lf 86322065875085) (lf 138555109113976) (lf 86322065875085) (lf 86322065875085)) (lf 102816351084699) (lf 6241755165) (lf 3522833))) (node (node (node (lf 2885902347) (lf 3473751) (lf 2885902347) (lf 2885902347)) (lf 7046766631) (lf 99135754527527676485877768) (lf 13355992207901063921706)) (node (node (lf 114909770817679) (lf 3506557) (lf 114909770817679) (lf 114909770817679)) (lf 97318524510351) (lf 5436465229) (lf 16309182643)) (node (node (lf 101715094462613) (lf 1884262) (lf 101715094462613) (lf 101715094462613)) (lf 7852204085) (lf 119311441748119) (lf 114852675792889672658419772)) (node (lf 88521357615247) (lf 68723839311925) (lf 6376054863) (lf 3309861))) (node (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (lf 25841543503883) (lf 1486246156249423882) (lf 68727060930637)) (node (node (lf 5570256915) (lf 113259361976336) (lf 5570256915) (lf 5570256915)) (lf 35737416605713) (lf 132505178579089) (lf 139104664576181)) (node (node (lf 17044376608787) (lf 126456722931776) (lf 17044376608787) (lf 17044376608787)) (lf 66524816023593) (lf 66526426865689) (lf 1720445434587758654)) (node (lf 2214846481) (lf 96718788228421268288241712) (lf 16242229475) (lf 3309875))))) (node (node (node (node (node (lf 141838208024582) (lf 3326265) (lf 141838208024582) (lf 141838208024582)) (lf 2214830097) (lf 12953518256) (lf 57731273252903)) (node (node (lf 17043571204107) (lf 3457383) (lf 17043571204107) (lf 17043571204107)) (lf 58827026554891) (lf 15772278987) (lf 139104396091627)) (node (node (lf 14161191059) (lf 133050571571216) (lf 14161191059) (lf 14161191059)) (lf 62125695639569) (lf 1080978823225868432) (lf 139104664330421)) (node (node (lf 10404224881745549475850) (lf 117661569302606) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 106115288703129) (lf 103972048106303450790821912) (lf 8658034801))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (lf 864779649745649816) (lf 56630687899719) (lf 66528037642343)) (node (node (lf 96216999387271) (lf 3408241) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064422538) (lf 14832738507) (lf 62129454063665)) (node (node (lf 954862087519248530) (lf 102265050841116) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833297) (lf 1744981) (lf 13872528070710125199416)) (node (node (lf 12550627467) (lf 136354877866086) (lf 12550627467) (lf 12550627467)) (lf 33539064487963) (lf 14161633435) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 3457359) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 963883583378350214) (lf 132506789159081)) (node (node (lf 7600842271574581174406) (lf 3424633) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1433647) (lf 12322848423038629232654) (lf 64329148555315)) (node (node (lf 118208171532423) (lf 133051511095326) (lf 118208171532423) (lf 118208171532423)) (lf 133603213615283) (lf 14832803989) (lf 13946297033705831350330)) (node (lf 990879889489084556) (lf 102816283967642) (lf 16980353237) (lf 3490077))) (node (node (node (lf 10403045515) (lf 3244381) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 14564335817) (lf 129207851638955)) (node (node (lf 6493974569610265067656) (lf 3441023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 7583965261) (lf 66528306159701)) (node (node (lf 119307280490633) (lf 2064508) (lf 119307280490633) (lf 119307280490633)) (lf 12148170901) (lf 14430134423) (lf 16980541676)) (node (lf 87971601793174) (lf 68723570745373) (lf 12987084340327049003088) (lf 3309867)))) (node (node (node (node (lf 9799024774) (lf 3244349) (lf 9799024774) (lf 9799024774)) (lf 4362346513) (lf 106115221553312) (lf 1612345848116068390)) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (lf 102816082665643) (lf 1053955576194228362) (lf 139104127639725)) (node (node (lf 12013756563) (lf 86871619387416) (lf 12013756563) (lf 12013756563)) (lf 91882494649641645356941328) (lf 63227623530515) (lf 2040039)) (node (node (lf 10671595675) (lf 133054732320846) (lf 10671595675) (lf 10671595675)) (lf 136902151184553) (lf 119311441666201) (lf 8657969217))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (lf 434221) (lf 56630687883271) (lf 66527500754985)) (node (node (lf 113811198713999) (lf 3506545) (lf 113811198713999) (lf 113811198713999)) (lf 7315234859) (lf 15906513101) (lf 13577380161131920359472)) (node (node (lf 17044108140551) (lf 126454307012636) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607889) (lf 6241853525) (lf 16712016089)) (node (node (lf 51129237069837) (lf 136355146301546) (lf 51129237069837) (lf 51129237069837)) (lf 34638576115739) (lf 14765605018) (lf 3383707))) (node (node (node (lf 900812294652559497) (lf 3260753) (lf 900812294652559497) (lf 900812294652559497)) (lf 126455515512999) (lf 5436416071) (lf 1117020816129196200)) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 25841409253391) (lf 113813078204559) (lf 13651140116928103333938)) (node (node (lf 963857191810515078) (lf 105564793733166) (lf 963857191810515078) (lf 963857191810515078)) (lf 133053390676114) (lf 47834326425623) (lf 68727732084797)) (node (lf 17044242358287) (lf 68723839311931) (lf 16980353181) (lf 3473695))) (node (node (node (lf 13624369291) (lf 3408225) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 14564270217) (lf 129207784521898)) (node (node (lf 7674638256168252850312) (lf 83572547584016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 7583965201) (lf 68727597867061)) (node (node (lf 6789122479188201341064) (lf 128655343566906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443154581) (lf 5973401685) (lf 139104597410012)) (node (lf 1318945) (lf 4362592303) (lf 12987084339227268874272) (lf 3457327)))) (node (node (node (node (lf 2617368583) (lf 3375425) (lf 2617368583) (lf 2617368583)) (lf 88521357598865) (lf 178126521466952) (lf 15638257831)) (node (node (lf 25840603750407) (lf 3457387) (lf 25840603750407) (lf 25840603750407)) (lf 102816082649227) (lf 7315497035) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 14430150867) (lf 1892567)) (node (node (lf 10537361547) (lf 128657222615126) (lf 10537361547) (lf 10537361547)) (lf 1116998273120764072) (lf 1117012018962530504) (lf 3195139))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (lf 1482925) (lf 118211393167559) (lf 13282160193960348811304)) (node (node (lf 96217938911367) (lf 3424627) (lf 96217938911367) (lf 96217938911367)) (lf 7315365933) (lf 8707854109071898132620) (lf 132506789224625)) (node (node (lf 10256524826167014998022) (lf 136349911810076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1466419) (lf 102762974726248130400632852) (lf 136905641107641)) (node (node (lf 85837127663781805736280076) (lf 138554572243056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94905178124558541550665754) (lf 8389369941) (lf 3293455))) (node (node (node (lf 1812062219) (lf 3391829) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 7047094345) (lf 67627280850987)) (node (node (lf 114908697059469) (lf 3391869) (lf 114908697059469) (lf 114908697059469)) (lf 11142112670088899641358) (lf 114363102445710) (lf 134706483585203)) (node (node (lf 84628054252200188107210772) (lf 1572928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852171315) (lf 12617996332616565440534) (lf 68727329235005)) (node (lf 86441664369572614550765582) (lf 68723570860077) (lf 778327) (lf 3195173))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (lf 8560118009301034123400) (lf 58829174317131) (lf 62129722712109)) (node (node (lf 3422740499) (lf 1179664) (lf 3422740499) (lf 3422740499)) (lf 35737416622097) (lf 132505178595529) (lf 13724936103172250435636)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 66526426882073) (lf 1007711)) (node (lf 18144022437905) (lf 4228243487) (lf 194621209395299) (lf 3211569)))) (node (node (node (node (lf 4765048839) (lf 3506497) (lf 4765048839) (lf 4765048839)) (lf 106113677893785) (lf 14228750536) (lf 127008828350631)) (node (node (lf 81605370723237347941498886) (lf 3309933) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 837765199746654346) (lf 5436448781) (lf 1974385)) (node (node (lf 117108257235091) (lf 133051108442136) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607919) (lf 16309215443) (lf 66528306077753)) (node (node (lf 102815008776331) (lf 138552827412566) (lf 102815008776331) (lf 102815008776331)) (lf 1531963) (lf 1117012018828214424) (lf 3293443))) (node (node (node (lf 84122371432583) (lf 3342667) (lf 84122371432583) (lf 84122371432583)) (lf 56628003266567) (lf 127007083520135) (lf 132506789404873)) (node (node (lf 6420178585566483398790) (lf 3342709) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218155) (lf 43435743043599) (lf 132506722107568)) (node (node (lf 87421443301511) (lf 117658348077086) (lf 87421443301511) (lf 87421443301511)) (lf 63225878437907) (lf 14295916693) (lf 8389615675)) (node (lf 121506840682645) (lf 102816283967642) (lf 8389369885) (lf 3211543))) (node (node (node (lf 5033385995) (lf 3490135) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 14027399367) (lf 13355992207901063725098)) (node (node (lf 114910844559503) (lf 3539325) (lf 114910844559503) (lf 114910844559503)) (lf 97318524477583) (lf 5436465225) (lf 133605898215603)) (node (node (lf 101715631349911) (lf 1917034) (lf 101715631349911) (lf 101715631349911)) (lf 4094074901) (lf 14564384967) (lf 114852675792889672658288700)) (node (lf 88521357582479) (lf 35738221912093) (lf 6376054815) (lf 3326245))) (node (node (node (lf 112710479126669) (lf 3342691) (lf 112710479126669) (lf 112710479126669)) (lf 58827026571307) (lf 13893214411) (lf 68727060930605)) (node (node (lf 5570453523) (lf 117657408552976) (lf 5570453523) (lf 5570453523)) (lf 62126769446957) (lf 132505178546321) (lf 134706483601589)) (node (node (lf 17044376608779) (lf 128655746220096) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023577) (lf 8120901705) (lf 8658067577)) (node (lf 4362346527) (lf 96718788228421268288241696) (lf 16242262243) (lf 3326259))))) (node (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (lf 4362346525) (lf 12953518240) (lf 56631493189671)) (node (node (lf 43431850270731) (lf 3178857) (lf 43431850270731) (lf 43431850270731)) (lf 58827831861259) (lf 13893197963) (lf 132507057873101)) (node (node (lf 10403111059) (lf 136349106503696) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 1728595) (lf 1135043461982863540)) (node (node (lf 87421711769747) (lf 126457662455886) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 136903762043093) (lf 1056889))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (lf 864779649745649808) (lf 56630687948871) (lf 62129454243913)) (node (node (lf 113809185431687) (lf 3441009) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 15906480331) (lf 13577380161132188991568)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 5973385299) (lf 13872528070710125068344)) (node (node (lf 6862900449933387776138) (lf 138553901154406) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 33539064422427) (lf 14765670602) (lf 3482023))) (node (node (node (lf 756688309946753158) (lf 3490127) (lf 756688309946753158) (lf 756688309946753158)) (lf 127004935774343) (lf 1035941177416278150) (lf 136904835670185)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 26941189349415) (lf 114912858300615) (lf 13651140117479000129618)) (node (node (lf 963857191877664914) (lf 136350046027806) (lf 963857191877664914) (lf 963857191877664914)) (lf 133603213598867) (lf 9003002018649834406036) (lf 2072701)) (node (lf 990878240020267148) (lf 35738222026805) (lf 14832803997) (lf 3522845))) (node (node (node (lf 11476787339) (lf 3277149) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 15638077641) (lf 129758144512202)) (node (node (lf 7674566190327676371080) (lf 3473791) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688270) (lf 5436448785) (lf 66528306159669)) (node (node (lf 119309428007061) (lf 113262180548666) (lf 119309428007061) (lf 119309428007061)) (lf 16443154611) (lf 14430036119) (lf 16980541660)) (node (lf 87971601793166) (lf 95507501207548606221221916) (lf 12987084340327049003040) (lf 3359023)))) (node (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (lf 88521357631641) (lf 630857) (lf 1612345298024710182)) (node (node (lf 43433863553039) (lf 3359083) (lf 43433863553039) (lf 43433863553039)) (lf 129204361732267) (lf 1679437) (lf 139104396091597)) (node (node (lf 14161240211) (lf 1245208) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 63227757748243) (lf 2040023)) (node (node (lf 102814874558611) (lf 136353267253326) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 136903762043033) (lf 1056833))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (lf 160532187676712) (lf 12027664488512367419398) (lf 57731273269289)) (node (node (lf 96217938911371) (lf 3539313) (lf 96217938911371) (lf 96217938911371)) (lf 4094042157) (lf 14027432077) (lf 132507057856721)) (node (node (lf 47830836387863) (lf 128653330300956) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 7852466261) (lf 16712016057)) (node (node (lf 51131384569883) (lf 138554169589866) (lf 51131384569883) (lf 51131384569883)) (lf 32439015923739) (lf 120960373571738) (lf 3211529))) (node (node (node (lf 1138699) (lf 3162451) (lf 1138699) (lf 1138699)) (lf 126455112851590) (lf 5973286983) (lf 1117024664621220008)) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11142112670088899674150) (lf 114363102478534) (lf 16443662563)) (node (node (lf 1253401) (lf 117659421818926) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 12617996333166656897094) (lf 68727731888189)) (node (lf 86441664234464075638292494) (lf 33539064504349) (lf 139103053717661) (lf 3490079))) (node (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 15638012041) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 85771570872336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 101553901283135817486237712) (lf 66528305913909)) (node (node (lf 7969714099905612644488) (lf 131953878499386) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1098979476296319124) (lf 5973401673) (lf 1056891)) (node (lf 18144022470681) (lf 4362592287) (lf 1859683) (lf 3506479)))) (node (node (node (node (lf 4764852231) (lf 3408193) (lf 4764852231) (lf 4764852231)) (lf 106113677910169) (lf 1679561) (lf 128108608413863)) (node (node (lf 43432789794823) (lf 3506539) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 5167996941) (lf 1080994218401956012)) (node (node (lf 29139004497941) (lf 126454038577176) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 118211795902611) (lf 136355684073686)) (node (node (lf 12550643867) (lf 131955757547606) (lf 12550643867) (lf 12550643867)) (lf 1116998273120764056) (lf 977398781112287384) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3162443) (lf 22541666230281) (lf 22541666230281)) (lf 12081004712) (lf 127007486189767) (lf 13282196222757367775272)) (node (node (lf 113810124955783) (lf 3178869) (lf 113810124955783) (lf 113810124955783)) (lf 7315234829) (lf 1695823) (lf 132506990739664)) (node (node (lf 10256777027746147745798) (lf 1294366) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 32439150206995) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 85837127663781805736230924) (lf 136355683172466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178124558541550600218) (lf 6241820701) (lf 3457297))) (node (node (node (lf 2885804043) (lf 3359063) (lf 2885804043) (lf 2885804043)) (lf 3825541159) (lf 7047159881) (lf 67627146567755)) (node (node (lf 88520417992841) (lf 3416479) (lf 88520417992841) (lf 88520417992841)) (lf 11142112669538808283150) (lf 113813011087502) (lf 16309313747)) (node (node (lf 84628054252200188107210760) (lf 1687630) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094107701) (lf 119311441748167) (lf 68726792364093)) (node (lf 86441664369572064459407374) (lf 68723570860061) (lf 778319) (lf 3227941))) (node (node (node (lf 9887797121271134789642) (lf 3539297) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1400875) (lf 58829174300683) (lf 68726792478797)) (node (node (lf 5570224147) (lf 102264245534736) (lf 5570224147) (lf 5570224147)) (lf 62126769446959) (lf 114912858284177) (lf 139104933028083)) (node (node (lf 7969822190145161560200) (lf 113262583201856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 8120901717) (lf 1007679)) (node (lf 2214846489) (lf 1581121) (lf 133606435250403) (lf 3162419)))) (node (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (lf 106113677893777) (lf 1630279) (lf 15503777959)) (node (node (lf 87420906365067) (lf 3342701) (lf 87420906365067) (lf 87420906365067)) (lf 1053944579064430763) (lf 7315628109) (lf 62129722695761)) (node (node (lf 99516339658901) (lf 138548666662936) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849681) (lf 14430134419) (lf 66528305946681)) (node (node (lf 10671579275) (lf 128658296356966) (lf 10671579275) (lf 10671579275)) (lf 34638710399027) (lf 14832787659) (lf 3326211))) (node (node (node (lf 110510650499207) (lf 3457357) (lf 110510650499207) (lf 110510650499207)) (lf 1324083581899038726) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879686285) (lf 12322848423588720623686) (lf 1085497268139327664)) (node (node (lf 118208171548823) (lf 126454441230366) (lf 118208171548823) (lf 118208171548823)) (lf 1378133375302656018) (lf 14832836821) (lf 8255332459)) (node (lf 720662262378037388) (lf 12550815914) (lf 68725718556701) (lf 3326231))) (node (node (node (lf 5033517067) (lf 3539287) (lf 5033517067) (lf 5033517067)) (lf 7046832169) (lf 14564270279) (lf 13355992207350703931434)) (node (node (lf 97316510998665) (lf 3359103) (lf 97316510998665) (lf 97316510998665)) (lf 96218744414351) (lf 7583965263) (lf 1099011914909499570)) (node (node (lf 119307817394327) (lf 1966192) (lf 119307817394327) (lf 119307817394327)) (lf 7852236853) (lf 119311441649815) (lf 114852675792889672121417788)) (node (lf 87421577519247) (lf 68723839311917) (lf 6375989279) (lf 3162407))) (node (node (node (lf 918828891648401546) (lf 3359079) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831877675) (lf 129206509478091) (lf 13429734148749316948012)) (node (node (lf 10134659219) (lf 126453501706256) (lf 10134659219) (lf 10134659219)) (lf 62125695672337) (lf 941365585509941392) (lf 139104933028053)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 66524279021593) (lf 5973286937) (lf 8658067569)) (node (lf 35736342732825) (lf 96718788228421268288176160) (lf 1892455) (lf 3391797))))) (node (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (lf 2214797329) (lf 12953452704) (lf 1612345848116297798)) (node (node (lf 43431850270727) (lf 3211625) (lf 43431850270727) (lf 43431850270727)) (lf 10994520702001000833034) (lf 129206509461643) (lf 132507057873069)) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (lf 91880723694654925561987088) (lf 63227757764691) (lf 1117027414004367540)) (node (node (lf 87421711769739) (lf 128656685744206) (lf 87421711769739) (lf 87421711769739)) (lf 136901614280857) (lf 119311441764505) (lf 8658034753))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (lf 864779649745617040) (lf 47834057990151) (lf 62129454243881)) (node (node (lf 96217938927759) (lf 3457393) (lf 96217938927759) (lf 96217938927759)) (lf 3288703019) (lf 13758980237) (lf 13577380161132188991536)) (node (node (lf 17044108140563) (lf 113260167282716) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607913) (lf 6241820755) (lf 13872528070709319761976)) (node (node (lf 1286173) (lf 131957099724906) (lf 1286173) (lf 1286173)) (lf 67624059232299) (lf 120960373571738) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 3539279) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338427527) (lf 1035945575462789254) (lf 1117024664621465800)) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (lf 26941189349391) (lf 114912858300559) (lf 13651140117479000129586)) (node (node (lf 963853893275631750) (lf 138549069316126) (lf 963853893275631750) (lf 963853893275631750)) (lf 102266662445202) (lf 1761367) (lf 68727732084845)) (node (lf 990879889489035404) (lf 35738222026797) (lf 16980353229) (lf 3359007))) (node (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 14027399305) (lf 129758144512170)) (node (node (lf 7674638247921714299016) (lf 3506559) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96768768655502) (lf 7583965257) (lf 68727329415221)) (node (node (lf 101715631349897) (lf 117660227125306) (lf 101715631349897) (lf 101715631349897)) (lf 12416622741) (lf 972895731106496662) (lf 16980476124)) (node (lf 87971601760398) (lf 95509714816837451367415836) (lf 12987084340327048937504) (lf 3408175)))) (node (node (node (node (lf 2617319431) (lf 3309885) (lf 2617319431) (lf 2617319431)) (lf 88521357631633) (lf 696393) (lf 15638257891)) (node (node (lf 25840603750411) (lf 3391851) (lf 25840603750411) (lf 25840603750411)) (lf 102815948431499) (lf 5436448843) (lf 139104396091565)) (node (node (lf 14161436819) (lf 105563317338136) (lf 14161436819) (lf 14161436819)) (lf 97318524526737) (lf 1522263958689046546) (lf 1990887)) (node (node (lf 10537361555) (lf 138552290541646) (lf 10537361555) (lf 10537361555)) (lf 136901614182553) (lf 136903762026649) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (lf 1417385) (lf 12027736546106405347334) (lf 66528037642313)) (node (node (lf 113810124955787) (lf 3359091) (lf 113810124955787) (lf 113810124955787)) (lf 3288702989) (lf 15906611405) (lf 132507057856689)) (node (node (lf 47830836371475) (lf 131951865233436) (lf 47830836371475) (lf 47830836371475)) (lf 8855234388183685070992) (lf 5973385237) (lf 136905641238745)) (node (node (lf 85837127537679366701088780) (lf 133057014022256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 67623924883483) (lf 14094516378) (lf 3326221))) (node (node (node (lf 1812045835) (lf 3277139) (lf 1812045835) (lf 1812045835)) (lf 126455515504774) (lf 7047028807) (lf 1925227)) (node (node (lf 82209907429036952849055752) (lf 3244411) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11142049619144025096206) (lf 936862535504150670) (lf 16443662547)) (node (node (lf 13745439023113) (lf 131953073193006) (lf 13745439023113) (lf 13745439023113)) (lf 3825639475) (lf 12617996333166656897046) (lf 68727329366109)) (node (lf 86441664369572614550798358) (lf 68723570860085) (lf 139103053652125) (lf 3522847))) (node (node (node (lf 15944059559947) (lf 3473761) (lf 15944059559947) (lf 15944059559947)) (lf 15637881001) (lf 8560262142083443769480) (lf 68727060930667)) (node (node (lf 1204243) (lf 86871082516496) (lf 1204243) (lf 1204243)) (lf 26941189365777) (lf 132505178595533) (lf 13724918087124272185396)) (node (node (lf 7969822190145161576596) (lf 133053390143546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 8120901719) (lf 1056863)) (node (lf 35736342749213) (lf 4228341807) (lf 63229100089443) (lf 3522863)))) (node (node (node (node (lf 2617434119) (lf 3440961) (lf 2617434119) (lf 2617434119)) (lf 106113677910161) (lf 1745097) (lf 15504007367)) (node (node (lf 43433863667727) (lf 3178861) (lf 43433863667727) (lf 43433863667727)) (lf 129204361715851) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 16309199059) (lf 2039929)) (node (node (lf 102815008776339) (lf 133055269191766) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424494424216) (lf 1117012018962530456) (lf 3260675))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 113812943986823) (lf 13282196226605859799080)) (node (node (lf 113811198697607) (lf 3277173) (lf 113811198697607) (lf 113811198697607)) (lf 11879686315) (lf 44535523139655) (lf 132506990739632)) (node (node (lf 87421443301523) (lf 105563719991326) (lf 87421443301523) (lf 87421443301523)) (lf 63225878454323) (lf 14832804051) (lf 8389615731)) (node (node (lf 121506840682651) (lf 138554706460786) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124557991190806554) (lf 8389369933) (lf 3490065))) (node (node (node (lf 5033287691) (lf 3424599) (lf 5033287691) (lf 5033287691)) (lf 2751782921) (lf 5973286921) (lf 13355992207901063921738)) (node (node (lf 97317584773263) (lf 3441021) (lf 97317584773263) (lf 97317584773263)) (lf 97318524510375) (lf 1712209) (lf 16309313715)) (node (node (lf 84628054252200188107194376) (lf 1753174) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825639445) (lf 14564384979) (lf 114852675792889672658419804)) (node (lf 88521357615255) (lf 35738221977629) (lf 778271) (lf 3260709))) (node (node (node (lf 86321394720907) (lf 3228003) (lf 86321394720907) (lf 86321394720907)) (lf 32438747504683) (lf 1486230763086635018) (lf 68726792478765)) (node (node (lf 3422773267) (lf 105562780467216) (lf 3422773267) (lf 3422773267)) (lf 62125695688721) (lf 132505178595473) (lf 139104664576213)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 5973385241) (lf 778303)) (node (lf 35736342749201) (lf 35738222010417) (lf 15705358563) (lf 3277107)))) (node (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (lf 106113677861009) (lf 47834058006599) (lf 1044962122311188646)) (node (node (lf 113809185431691) (lf 3285391) (lf 113809185431691) (lf 113809185431691)) (lf 1053937981860438154) (lf 100344827939109294114947084) (lf 62129722695729)) (node (node (lf 954848893111279762) (lf 86871887822876) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766673) (lf 16309182611) (lf 66527500640313)) (node (node (lf 12550660251) (lf 131956831289446) (lf 12550660251) (lf 12550660251)) (lf 34638710399003) (lf 14832787611) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3359055) (lf 110511187370119) (lf 110511187370119)) (lf 1324114368224616454) (lf 118211393151111) (lf 136905372803273)) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 15906250925) (lf 12322848423588720623630) (lf 1990771)) (node (node (lf 118207768879239) (lf 128653464518686) (lf 118207768879239) (lf 118207768879239)) (lf 1378164161628233746) (lf 16443449557) (lf 8255332411)) (node (lf 8117288054694580748428) (lf 12550815898) (lf 68725718491165) (lf 3522841))) (node (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (lf 7046897705) (lf 15638012103) (lf 130307900334251)) (node (node (lf 114910844559501) (lf 3383707) (lf 114910844559501) (lf 114910844559501)) (lf 792729753094504590) (lf 5436465169) (lf 2007157)) (node (node (lf 119309428007063) (lf 1982578) (lf 119309428007063) (lf 119309428007063)) (lf 93091568025198314593337364) (lf 14564384919) (lf 139104664527069)) (node (lf 720663361889681550) (lf 68723839311901) (lf 6376104025) (lf 3211559))) (node (node (node (lf 918828892453707914) (lf 3408231) (lf 918828892453707914) (lf 918828892453707914)) (lf 32438747488267) (lf 15772262603) (lf 13429788191944845393964)) (node (node (lf 10403094675) (lf 128652524994576) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 1080978823360118928) (lf 139104933028021)) (node (node (lf 32437673615379) (lf 136352327729216) (lf 32437673615379) (lf 32437673615379)) (lf 11511056563710483300376) (lf 8120901657) (lf 1056893)) (node (lf 2214830105) (lf 96718788228421268019740704) (lf 57731273482311) (lf 3211577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252e17b83051295 0x252c47882f511ed 0x252e2ea84bc91e3 0x118c20d49bb89ba) (w 0x135422d84d0937b 0x270604482d0937f 0x1f1a4e1c8df10f9 0x271640987c791be)) (q (w 0x24524e3c62312b1 0x204a48ac6230afe 0x27141fe49c991be 0x26c42bf89189397) (w 0x273e03280ba939b 0x274605584f109a1 0x206a40ec7a91039 0x274e3e683ff0f4e))) (q (q (w 0x205c4eac8c51185 0x230c46288a493af 0x27662c5841a914b 0x25224edc8df0fc9) (w 0x1f1c45f49dd87d6 0x230c462886c93bf 0x1c944f1c5e913c3 0x7ec2eb85e893cb)) (q (w 0x27a6311872093cf 0x41c4f5c0250015 0x27be3e3886893db 0x27c63d588dd0ef1) (w 0x27ce3d188c30e49 0x23724fac8df10d1 0x1de443489f791be 0x22fa4fdc5e913f3)))) (q (q (q (w 0x237c40249fd9386 0x23f2500c86913ff 0x23ba501c99f09d6 0x281e4a08a0589d6) (w 0x1834441c7a51105 0x27de4fb88be9413 0x1f92505c9e90ef2 0x1944f54a0d9392)) (q (w 0x283e24185a493d7 0x134c508c4a11379 0x285646f88a09427 0x13d420d4a1791ba) (w 0x278439244f189e2 0x286e3d487ce9433 0x1f5450ec8bd1131 0x209250fc22d0cfe))) (q (q (w 0x2876209867f143a 0x22ac3dbc8730f6d 0x288e14a82e89443 0xffa512c9db1141) (w 0x239c3bc4a2785ea 0x1de43d488e891cf 0x22a43e547cf8f9e 0xf244974a298fd6)) (q (w 0x28b609d81e69457 0x28be27582070bd1 0x1352518c3e912a1 0xa041684a139426) (w 0x25c42b789fa9467 0x1c7c3554a3592ce 0x22841ff85e9146f 0x2a51cc81310d2))))) (q (q (q (q (w 0x232c3fa4a3b868a 0x8b419f87d10feb 0x117c30a864a947b 0x1bac1e78758947f) (w 0x840244a418ef6 0x21f650a887c9487 0xd1a522ca2903a1 0xaec3b14a4786c2)) (q (w 0x292e4ff88129493 0x1f5e3cc87d70459 0x1992526c6830d69 0x209c2094a4f8d06) (w 0xe0c11a47998f32 0x29461c4830d104f 0x21aa529c2930015 0x79a52ac8d311aa))) (q (q (w 0x4f44ab4a57827a 0x79252dc1e314b3 0x2b40054a5d8172 0x252405c895494bf) (w 0x297e52f894894c3 0x21c2531c3e907f9 0x299e40d8a6590e6 0x1022421c8a91085)) (q (w 0x21cc4224a69864e 0x179a535c7ed108b 0x235440a4a6d93de 0x64c0054a6f91a6) (w 0x23544034a71831e 0x6140c3800a94e7 0x104c3cf882a94eb 0x10f42664a778fb6)))) (q (q (q (w 0x29ee28e800a94f3 0x101a471c8e30ef1 0x209a53ec767057e 0x11ec2d548278712) (w 0x161c4ec4a7f8b8e 0x1fae3d287ea8b0f 0x2a4ecc81905a6 0x174c4c18a81815e)) (q (w 0x4dc09e8a838baa 0x2a1610a81e503c6 0x16ba543c4cb0acd 0x174c4bb4a7b94f6) (w 0x260c05c894c92ef 0x6740054a898ba6 0x1c92546c1991517 0x4140a54a8f93ae))) (q (q (w 0x215e46288569523 0x2a562a88a938f92 0x255242ac8df10a9 0x1ea43f74a9789aa) (w 0x2a6618684068fdf 0x258254dc5c70835 0x2a7e4ab8a9d8ade 0x234a550c85510d1)) (q (w 0x1e9c3e64aa391aa 0x1e9c43885e68f9b 0x66c05781e48f4f 0x2a9e1868234954b) (w 0x2aa64aa8aa50015 0x104a555c7370eb5 0x1e7c3ed4aad9042 0xd5c415879f845a)))))) (q (q (q (q (q (w 0x4242d443578826 0x2abe05681e48fb7 0x65c558c13703c5 0x2a9a55ac00b1567) (w 0xadc1de4aa78626 0x1f4c1164ab78806 0xefc03483bc8fa7 0x66c0cb800a9573)) (q (w 0x2ad655a89509577 0x7a255eca6707f9 0x174c4b34abf833e 0x2b0e05681e89583) (w 0xfac5304ac58336 0xa543344ac792a6 0x2b2e05c81e89593 0x17aa566c31b0805))) (q (q (w 0x27641fe4acf94aa 0x2b4e0cc81e295a3 0x20fa56ac5d30bcd 0x2b664348ad791be) (w 0x210c3e54adb8982 0x251256fc4c115bb 0x1e144b04ae18f0a 0x2b963c6895295c7)) (q (w 0x74a573c321080d 0x12142d24ae9952a 0xff44e488dc95d7 0x1cdc1ef89c98ef2) (w 0xfb44e981d295db 0x174c2eb893a93a7 0x2bbe2eb893c9277 0x2bc64a185ef127d)))) (q (q (q (w 0xb92579c3630245 0x192a57ac0b10526 0x2bde35c86b708ca 0x25a449e817d1255) (w 0x1f3e3e781d295f3 0x2bee3c487851361 0x2bf623184690d75 0x135423184a10a05)) (q (w 0x1e944534aff89a6 0x1ac33485fa9603 0x13cc31d846e9607 0x2c1e2558698960b) (w 0x2c2620b84190a05 0x2232585c02d0015 0x22943934b0d91be 0x4dc5454b0f8d4a))) (q (q (w 0x79c0f2813b1623 0x2c5622084d29627 0x2c5e1ea82810769 0xe561cc82310729) (w 0xe661178233072d 0x16ba58cc2f307fd 0xd2258dc4710a0a 0x2c761de83c10216)) (q (w 0x223258fc8c51165 0x237c4574b21942a 0x2c8e33686b691bf 0x2514592c19f077d) (w 0x1adc2558696964f 0x2cae1378b298d76 0x1054255864b0d75 0x2cac596caf70d2e))))) (q (q (q (q (w 0x2dc2694b2f8e26 0x24e40d0800b087e 0x2cc60cf85d70baa 0x188c3528b210cb1) (w 0x2bbc57889410cde 0x135c0cf8aef927e 0x1dbc034829f1662 0x1c4c13a85d70ee6)) (q (w 0x1dbc5774af18e22 0x8340f14aef8ee6 0xefa599c13d1643 0x144c2b34af195e2) (w 0x106c2c3813f087e 0x68427984ef0016 0xa7c598819f1272 0x175c2ea83bf00d2))) (q (q (w 0x2c944a34b31872a 0x175c5938b3115e2 0x8bc119839295e3 0x16bc251848a964f) (w 0x2cd605c8b318b52 0x250457780ab1409 0x2cd44a289471272 0x98c14f8b2f05ce)) (q (w 0xee41c9800904d2 0x2bc41b08349021e 0x1c4c13a85d70baa 0x1352502cb270e22) (w 0x175449c85af0ac2 0x4f40f44aef8bae 0x1a4036806515de 0xe545938a050542)))) (q (q (q (w 0x7940ad8146940b 0x14004806503d2 0x7940ad839495df 0x2c9c14f4af183d2) (w 0x2bbe5778af10172 0x1a40cf8b270541 0x281449d898315de 0x255a49dc5d50ba6)) (q (w 0x168c54b4a058ba6 0x98c126802f0ace 0x92a54bc71305d2 0x10fc0184aef84c6) (w 0x2cbe0cc800a964f 0x2a5c4aa8aef164e 0x59c389893b0baa 0xe5409e81e702d2))) (q (q (w 0x2a0b3c19d140a 0x17544aa8a97816a 0x59e0cc816700c6 0xb4414083c112cd) (w 0xffc40987ab0fca 0x2a2447d820b05e6 0x1ddc3b7899312ee 0x24ec2ea85d306de)) (q (w 0x59c57880a90102 0x16bc0b48a869277 0xe540a0851d03c6 0x2bc4057893b152e) (w 0x29bc1fd416982ce 0x24ee2dd83df1556 0x1b840f1892703d6 0xe544c5813d1666))))))) (q (q (q (q (q (q (w 0x260c4c6898f0e22 0xdbc3bb876f12ea 0x174c0b381690baa 0x5a62c3856682cf) (w 0x4e42d7847b0996 0x81449d49678a3a 0x24d249dc7770ede 0x106a0b3c5d702ce)) (q (w 0x10fc26a49778a26 0x24d2543c00b14df 0x2d45404a898bae 0x159a578ca891503) (w 0x11ec26585d10a7a 0x2cde28e85af0b52 0x2bc459cc1410332 0x6140f14b3b9512))) (q (q (w 0x2bc40a08b3b0422 0x1c9a578ca8902ce 0x2bc44ab4b3b917e 0x2bc62ea89550ba6) (w 0x2552589c2151625 0x5040054b3d8baa 0x12145a0c143167f 0x134a5a1c5af03d2)) (q (w 0x1ae45014b4589ae 0x1d5c2f5866d09ae 0x1dcc3b7892b0b76 0x135c35c8994968f) (w 0x1d5c2f5866d0cde 0x1dcc3b789290b76 0x67c1ea89509693 0x14142dd8b431556)))) (q (q (q (w 0x2d1c2f786c51242 0x1dcc3b78b490e26 0x13ac35c89a6968f 0x1d5c2f5866d09ae) (w 0x1dbc49688ff0b76 0x1ae44d74b4b8ee6 0x17ac336866f09ae 0x1c4449885bb0eae)) (q (w 0x21b45a58b49168e 0x1e843d188af11a6 0x22fc46088c30f56 0x1e8e3b9876f0e4a) (w 0x230e4ca8711135d 0x23ee481871111f5 0x1aec22f86110c95 0x134c27588c31656))) (q (q (w 0x13bc34b461189ae 0x2682481c6bb0d6e 0x265a4d0c7130e22 0x26864d089910e1e) (w 0x1dbc3378623161d 0x2bdc20a8696961f 0x240e59589030c96 0x2c3c4c987111351)) (q (w 0x26842fe89031186 0x1e8c37088fb0c22 0x1004108836f0732 0x2bc459e81eb042e) (w 0x184654485d302ce 0x135c1da8a010bd5 0x16ec0ff828107aa 0x24a456084d3129a))))) (q (q (q (q (w 0xb401582e91326 0xe6400582a10286 0x5dc0cf819d0316 0x18440f381e5020a) (w 0x2cf43bb87730ede 0x15fc54485d315e2 0x4140a18a8a8f47 0xefa461c1e703ca)) (q (w 0x2a8c46048fb86c2 0x245433787230eae 0x184448185df139a 0x246c37088c30802) (w 0x245c38987110732 0x1dcc3b787a31226 0x59c5788b3d06de 0x59c5898a890ba6))) (q (q (w 0x2aea2efcaf11512 0x18460f381e50286 0x66459c821103c5 0x2bc05a800b0282) (w 0x177e2ef89628f47 0x23060f485631685 0x245e57f85a30acd 0x75c005843f09aa)) (q (w 0x240c4608199033a 0x230c1cc82170802 0x266438987a31626 0x59c54485df131a) (w 0x255a0b3c5d30baa 0x174c0b385df8e1a 0x240e15b823482cf 0x1f4448dc8cb0f1d)))) (q (q (q (w 0xa0c4a6c22d0006 0x1b8c392499384f6 0x2bc637089449403 0x1b1a458c8d51161) (w 0x204c19987ab115e 0x16a40dd83ff0222 0x2ce410582f303c6 0x254c0cc81410a3a)) (q (w 0x1b842f788f30016 0x2bc05480b50f46 0x29844b0895912be 0x258c4aa893512b6) (w 0x1dbc38687130e22 0x175c2ea87770ee6 0x22be14082d48377 0x6ee2e981bb12ad))) (q (q (w 0x2662587c6bf0e29 0x2642589c9a30e26 0x2c4e589870b0e1a 0x265a578caf1128d) (w 0x2662595c7090e1a 0x26d659589b50e22 0x255c595c71112bd 0xdec4b3890c9673)) (q (w 0x1e8c00589530332 0x25544b080b5015e 0xff23d1c70d126a 0x255a5a1c2d1141a) (w 0x17542e985d70f46 0x1e3c00141bb8376 0x116c223478f8f22 0x1400481468f23)))))) (q (q (q (q (q (w 0x27ce4f988d68f47 0x2d1e0c5821103c9 0x2d2614f82b70805 0x2d2e3d5888d0cb1) (w 0x228a446c88d0cb5 0x1e8c0f448a39546 0x22363d5888c969b 0x2d3e017861d0499)) (q (w 0x7a25a8c02d09a5 0x2d323edc1990fb6 0x1b843644b53833a 0x13543c884d096ab) (w 0x2d5e15b82a08f23 0xb9a5acc8d50fcd 0x17425adc2e916ae 0x292c1da4b5d8a6e))) (q (q (w 0x1dbc1e583fb1497 0x24ea5afc7770ee6 0x2d7c4b789230dc2 0x2584486895306f6) (w 0x2814388870d12c6 0x9d45ab84031247 0xc6c57f493b82ce 0x24ec17280e10452)) (q (w 0x135426985a30ace 0x6640c5800b087e 0x75c0bb819d033e 0x6ec46188c103d6) (w 0x119c025493b940a 0x100a025c24b164e 0x13dc0254467864e 0x10fc26984670286)))) (q (q (q (w 0x59c0ce81990016 0x6ec49d8a050e26 0x28140dd88c08097 0x135410b891682cf) (w 0x2c0a1843f1186 0x59c0ce81990096 0x2542025ca050376 0x248c4ad89490502)) (q (w 0x67c0c588c303d6 0x24ec50281bb02ee 0x28140dd88c10096 0x11ec2d181688097) (w 0x664005843f09aa 0x12c09e81e9033a 0x16a2025ca050376 0x12c59e4167833e))) (q (q (w 0x13cc20d404b9512 0x12bc266869902d3 0x16bc2d585610a26 0x245e082800a8377) (w 0x1d6a3d4c7a91011 0x1dcc3b785bb07aa 0x120c05a8a7a9013 0x24ee24186649247)) (q (w 0x7a253dc5ed0cc9 0x2e45374b27824a 0x1a40cc829b0016 0x199415d81bb033e) (w 0x25545afc5f90906 0x12c35f89570e26 0x2d8654485d30baa 0x13cc26880b51505))))) (q (q (q (q (w 0xaec25786990836 0x147c28b86d50cca 0x12c24185af0b56 0x19b453d86069507) (w 0x17ac404875d0e32 0x7ac43488d110fe 0x201c0f387ab0f42 0x107401684d7100a)) (q (w 0xf5426a84d1076a 0x2c49480b50b76 0x1a40cc818b1582 0x120c5418177033e) (w 0x1dbc4cd8983132e 0x175402587770ee6 0x26d44d082751512 0x262a402c5d316c2))) (q (q (w 0x12c402871116be 0x26842fe8a890baa 0x2ce2402c5d316c2 0x27fc46848078ba6) (w 0x21fe2418b3c9013 0x281438985f90cd6 0x201c35f88050096 0x201605a81e68097)) (q (w 0x19aa403c5bb0ead 0x13524c5c06900d6 0xaec0dd49978906 0x17e4241866b0cca) (w 0x13f20ddc7130e22 0x268635b86b908ca 0x29ee03280670cd5 0x2a0e27582f70d55)))) (q (q (q (w 0x188c3934b5f8ede 0x2d8e341866696c3 0x206241fca15107d 0x1b7c3b047a58f4a) (w 0x2d9601782e6942b 0x229a5b3c29505c9 0x1b7c3b247a58f4a 0x2da627586aa914f)) (q (w 0x248a5b5c6830ec1 0x2a1a491c8c1015e 0x248c0ce819903b2 0x2dbe2ef896096db) (w 0x174c4ab8b6d12a9 0x2db6544887f0baa 0xa6c5b8c0b30015 0x2d040f1819f0332))) (q (q (w 0x199434588c300ca 0x1c4438985f90cd6 0x21fc0258a8912ae 0x17e243fc5d316da) (w 0x2a6a461c70b0e12 0x2db62d28a9b8b86 0x158421c8a8d0b5d 0x2dd628e85ae96e7)) (q (w 0x14fc3834b778342 0x172c53885a896f3 0x1b143368a1496f7 0x2df60d085a8942b) (w 0x2baa5bfc43f0015 0x13542b084331536 0x10cc54d4aeb890a 0x224a5c0c4d50b4a)))))))) (q (q (q (q (q (q (q (w 0xafc17248939152 0xb925c1c7670576 0xac1264b8584c2 0x2e1e17282e904c2) (w 0x2e0626a85611701 0x2d6c5c4c06905d1 0x171c5b9841a9717 0x2a2402585a50b86)) (q (w 0x12943b34b738ac2 0x21fc025848b0b42 0x6645bf8b8d80d6 0x15940f48b7300d6) (w 0x14fc3b24b739512 0x2d042b38a1116ff 0x2e34269804b1512 0x2dcc03585a10b46))) (q (q (w 0x2a244608b3c9423 0x2d0646a888e9183 0x16ba460ca111181 0x2cf2508c1e90ac6) (w 0x23065b988c109aa 0x134a5b9c5390a41 0xd941a44b8d89e6 0x2e463588694971f)) (q (w 0x2e4e09d81370015 0x1972460c8c11409 0x17bc4da4a058bde 0x19b43b349b59626) (w 0x22cc46288909627 0x22ce3d483b09123 0xb425cac63b0d69 0xdb411a4a25944a)))) (q (q (q (w 0x2d665ac888e972f 0x1ddc3b9865d05a2 0x188c4508b5e9733 0x2e643f289b50f56) (w 0x26d63bb82f705a2 0x1c4a88abb0781 0x2a0459e4b5f9512 0xf042ea8964967b)) (q (w 0x2a240058063015e 0x2d44b24b9b9182 0x23045448b9b0baa 0x2e760cf83c09737) (w 0x8a25cdca891736 0x128c24580a912ce 0x230443f85af0b52 0x255c0a081e30012))) (q (q (w 0x2d7c5cd49679512 0x2e6e336865696bf 0x256c13a828116bd 0x21fc4ad4b5f90fe) (w 0x280c33686b4973f 0x21a444785eb0cb6 0x1f943f387ab0f42 0x267a2f5c7730ede)) (q (w 0xb4417582f70d76 0x23f454d84690bd6 0x2304040804b0eee 0x1aea2f5c5690b62) (w 0x2e644ae876f85d6 0x166c2f789b508d2 0x259c5428b3911e6 0x1c4c38680810bd6))))) (q (q (q (q (w 0x2dec0f181eb16be 0x12c2e18471000e 0x132c2b384c70152 0x21fc2d484a30916) (w 0x5042d788c10012 0x2e7c4ab851d1512 0x1d9a025ca890332 0x12c59e45eb8a82)) (q (w 0x2132025c8c11512 0x1eae41087a19196 0x2a2402585d514c1 0x232c41a404b9182) (w 0x12e2e9804a8fcb 0x28b23f3c4830b5d 0xbac3544835816a 0x253c1798900909b))) (q (q (w 0x223e16182f510ff 0x1d7243fc8f110fd 0xac0f448c18cde 0x146c2d7494f816a) (w 0x26d633786a892cf 0x1352440c8c51101 0x14f420d4a2d887a 0x2a262f7860c950b)) (q (w 0xcc259ec4330999 0x9b43254b5f8466 0x106a5bdc6b50d72 0x106a5ccc53f08d6) (w 0x15cc3924b9f88ba 0x25e42f7897a9743 0x285650a86569747 0x1352512ca250d51)))) (q (q (q (w 0x246c4104ba58172 0x1012410c4130006 0x9a411a491b948e 0x10141348396948f) (w 0x2740f24ba7880e 0x29de53b822c9753 0x16925d5c53f0ec1 0x2af42f24bad8a6a)) (q (w 0x2ebe27585e8957b 0x22aa5d8c0af03cd 0x11fc2d548ab90e6 0x9c0054bb38b8e) (w 0x120c2664bb580c6 0x2ee604488f2976f 0x2a4c2a74bbb9292 0x16a25dec773039e))) (q (q (w 0x73a5dfc5af0946 0x1c925e0c5db025a 0x1b844fbc77913ee 0x27e64fc85e49787) (w 0x2f1601a837d02a9 0x2f1e38887130bf1 0x16a42d2806b0915 0xd9436987069793)) (q (w 0x1e1c54783fa9797 0x25445928934951f 0x1b2a5e6c3ef07e6 0x1ada5e7c65d075a) (w 0x2b642f14bd1864e 0x195a5e9c4dd097e 0x1aea5eac7390cde 0x2a842f44bd78c72)))))) (q (q (q (q (q (w 0x86c2024bd98aa2 0x2f761e5896297b7 0x2f7e17586210d75 0x2f861bd83ff0e4e) (w 0x17a25f1c3650779 0x137c0e88be593de 0x5f40e74be78116 0x278c3934be987e2)) (q (w 0x2fae31189e38afe 0x13425c2cb8505d1 0x19925f6c06b00c6 0x84c0f34bef8d12) (w 0x21c6455887097e3 0x189631284e70d49 0x12f2455c18b03c9 0x73a5f9c5e915b2))) (q (q (w 0x13743524be597ca 0x2a5654a81ce97eb 0x1de25fbc4db0bd1 0xaec14d4bf991c2) (w 0x2ff62dd89f897f7 0x1de446988d511c1 0x104a470c75711a7 0x23443ac482b9056)) (q (w 0x23744fa85e297ff 0x1a9443e860691bb 0x216a43ec62309ba 0x1ea4474485b90e6) (w 0xede3bc83b713eb 0x792600c8270811 0xa42664c0383d6 0x21c42f14c0589a2)))) (q (q (q (w 0x20fc3524c078d4a 0x111a604c4dd1376 0x1aa2605c4cd180a 0xd643784c0d89ba) (w 0x285e50b8778981f 0x153a608c6230c0d 0x104a609c86d10ae 0x20a42094825904a)) (q (w 0x30561588a1c9053 0x1bba60bc9e10e41 0x96431b4c199172 0x1de212cc6070c1a) (w 0x1eac20948dd91ba 0x2b6e56d85e88f57 0x1de260dc1a30b5d 0x170c3b049f593ea))) (q (q (w 0x27d64fa83b2983b 0x8d260fc3210469 0x78a610c3290646 0x10944dd4c23820e) (w 0x309e3108720984b 0x1d6a614c1070015 0x18e435a48099012 0x30b604581d09857)) (q (w 0x2b7e0458adf03a1 0x2bca132c2651485 0xfd443f4a438202 0x27a63c189e890ff) (w 0x29024f3c78d13cd 0x10d45824a418e76 0x28be3c48a2e95e7 0x2eba582c0af16a5))))) (q (q (q (q (w 0x1cec58b4b538f12 0x2ebe3c48bd2962f 0x2f625e9c7891811 0x1e3455e4bd98ba6) (w 0x2fce2ea8bf2957b 0x2f925f3c5dd17cd 0x1e2443e4be58bae 0x301e3c48c0690fb)) (q (w 0x2bb256fc5dd15bd 0x1e145f54aed8f02 0x28e63c38a3897d7 0xa3cdc79b0005) (w 0x1e4c001479d8f3a 0x1e563ca80028f27 0x8b2001c7970005 0x1f5411647978fa2))) (q (q (w 0x8b63ec822c8fa3 0x104a1afc7fd06bd 0x20cc22c44139046 0x127e41e849e88b3) (w 0x1d0a299c8530a65 0x23a43bc4743919e 0x1de647287788fab 0x14ca1afc8d506bd)) (q (w 0x231422c453391aa 0x1ed645487b488b3 0x1f0a24fc8a9093d 0x207c3dc47c390e6) (w 0x1efe40f87be8f73 0x20b23e2c81f0f89 0x232c3ee47d99196 0x1f8646587e08fbb)))) (q (q (q (w 0x1f4a3c9c8cd0f25 0x233420947d3919a 0x1ff645e88768827 0x1f423cac8bd0f29) (w 0x22f441247d1917a 0x208e44f884a903f 0x1eca001c89f0005 0x219c41c47b390ce)) (q (w 0x1e6e433879a904b 0x1eba414c8671051 0x20443de47af9022 0x1fee40887fa8f7b) (w 0x1e72401c8111005 0x99c51f479d9022 0x20b629c8bca9023 0x2c5a419c4ab1721))) (q (q (w 0x17545d7483987de 0x212e0348b02907b 0x28d2429c1f917cd 0xf241fd48679582) (w 0x21de2288a7690e7 0x227e314862b14ed 0xefa454c069053d 0x27c440948bd821a)) (q (w 0x232e40e83fc918b 0x8d2466ca170d51 0x302a467c321064e 0x1a345bd48d588f6) (w 0x23a6347823491cb 0x28d62618add03a1 0x1ad435d82bf0d2d 0x2b060c483be947f))))))) (q (q (q (q (q (q (w 0x74c098812f0f39 0x2c5e1ee879e9607 0xa7a5c8c08b097d 0x9743cf4baf80ca) (w 0x1aa445187589797 0xffc4eb87269147 0x1ad4175862117cf 0x1e744284c098d72)) (q (w 0xe241c18c1e985f 0x30c62028c1f880e 0x153a466c66f1199 0x17423b4c338a0a) (w 0x239c3e681ce80bb 0x30de1758406986b 0x1b1c25f8b1f1081 0x30ee40e83fa9873))) (q (q (w 0x30f61c2838b0469 0x213261fc8c507f5 0x19b4332484d8cda 0x310e29c87649883) (w 0x19ac622c2bb0d31 0x2a624c665188f 0x31360508c4b813a 0x222a627c8291111)) (q (w 0x229c3924c518f3a 0x315642a88bf18a7 0x226e33e88291135 0x315e3e988870c65) (w 0x79a62cc4830b55 0x30140054c5b8142 0x317e5a881e698bb 0x318633d867914ed)))) (q (q (q (w 0x1d92631c66f0d49 0x5dc2d54c658dfa 0x1d82634c47118cf 0x120c6244c6b8dfa) (w 0xffc3d286aa9893 0x31be00a843098db 0x2372638c0951041 0x97c31948dd89ba)) (q (w 0x17342e7841a8c67 0x31d63cf889c98e7 0xfea5d5c53d1755 0x19bc3ab4c778412) (w 0x19f644c867c98f3 0x1ad263dc32b080d 0x1ada63ec45f08b6 0x12f263fc6b908ca))) (q (q (w 0x1aea637c4bf18de 0x17d43324c818656 0x1c8460787269907 0x125c24884bc981f) (w 0x321e11e860c990b 0x12f402b80110f39 0x3d42884c898982 0x2142645c54d0aa2)) (q (w 0x154407a85111912 0x12942454c8d8a9a 0x1c843198724991f 0x207c43185c08c67) (w 0x1b1407d850e90c7 0x11fc3324c918d8e 0x15c23c4c938d0a 0x305264ac4c1097a))))) (q (q (q (q (w 0x188c35286ab093a 0x12742488656982b 0x222e3cf888a992f 0x32663ad8a550bc9) (w 0x326e1fd8a670bc9 0x31e264ec2610491 0x12242d54c9f8dc2 0x328e1b282349943)) (q (w 0xefa652c5a1077d 0x122a653c7650da6 0x304c2f24ca980da 0x32ae036829e9827) (w 0x2932656c195077d 0xffa657c46308d2 0x6441e04cb19026 0x2a659c2990323))) (q (q (w 0x148209cc13f0272 0x298a65ac5ab021a 0x1d6a65bc3cb118a 0x43c45e4cb98e3a) (w 0x32ee14883c0917b 0x28fa65ec6790d49 0x16aa65fc4150c76 0x122c2d54cc188e2)) (q (w 0x1484004810d1987 0x1cfc4f84cc59792 0x5d407e8122998f 0x229c4fb4cc982e6) (w 0x16ac65483c29997 0x171420d4ca9833e 0xcac2044ccd8b92 0x19ac2578c44999f)))) (q (q (q (w 0x1f945564c458cca 0x1e9c4734cd1992a 0x313e62786348f4f 0x169a669c74f0cad) (w 0x29543ae45558aaa 0x33562dd83d50bce 0x16ac28284711429 0x43c1a44a158b52)) (q (w 0x1434097855299af 0x336e31f841a99b3 0x16162c485850835 0x16262c8858f0835) (w 0x26f266ec38d0811 0x16924dec53d0952 0xe3c11a4cb5996a 0x3340a881d299bf))) (q (q (w 0x33861e583fa82a3 0x298a671c18f0b51 0x334c6484ce58796 0x334e12c8425096e) (w 0x339e3ce85271055 0x1d9a5f7c47f17dd 0x1bfc3b24ce98d16 0x33b60d0800a99d7)) (q (w 0x20ea677c07f01cd 0x24404a8cf18f3a 0x109466c84c1192a 0x238c58f86c499e7) (w 0x33de37f823499eb 0x1aea67cc6450469 0xc8c35e4cfb89ae 0x33f633687628d7b)))))) (q (q (q (q (q (w 0x169267fc70f0bed 0x2252680c4af094a 0x12a420d4d0394ca 0x319e2d88c669a0b) (w 0x11e2631c4dd18c5 0x1e40714cf199e2 0x342634787629a0f 0x342e054820f03c9)) (q (w 0x312462284191969 0x343e05481e49a1b 0x3446266845d1815 0x32d2689c535141d) (w 0x11f420d4d1588f6 0x1fce3e987f29a2f 0x27c00543098612 0x14e45074d19814a))) (q (q (w 0x319420d4d1b8a82 0x345620c8d149a3b 0x31ae54d8c6b0835 0x347e0e8817b1605) (w 0x5c2686c4831a19 0x3486223802d0046 0x179c691c8710d51 0x349e66685aa9a4b)) (q (w 0x153c2a68019085d 0x32bc5d585929a53 0x14f46894d2b8d06 0x1da641687689a27) (w 0x1792696c6e11555 0x104c41749e193c2 0xbec180879e9a5f 0x134a699c3ff1a63)))) (q (q (q (w 0x20a460c4d359a32 0x2a162518a849833 0x1014203831f104d 0xd742968c189a6f) (w 0x16ba60cc75d0eae 0x1ad269cc51f0342 0x13bc0b44d3b894a 0x13cc31f8a3e82d3)) (q (w 0x13cc59e4d3d8836 0x32bc5d5841a967b 0x9a435d4caf8d06 0x105420c85929a7f) (w 0x350e23485929a83 0x101a69dcd3b147d 0x18f45e84d458422 0x35261a283c29a8f))) (q (q (w 0x1d922e6c5cd0ec9 0x292414f4d4b8dee 0x35361df83c10da2 0x22e26a7c7f70679) (w 0x21c42f44d519052 0x17a26aac6a51aa7 0x188451f4d578ade 0x107423d86071ab3)) (q (w 0x2d126adc4d309a2 0x110426a4d5d883a 0x358628c85a89abf 0x338a6b1c2850cb9) (w 0x305c2f44d658a3e 0x359e3468766982f 0x1a526b4c3730f3d 0x1a8c1ff4d6b8832))))) (q (q (q (q (w 0x275440985e90e4e 0x239c47189f114ca 0x35be43886aa9adb 0x1aaa6b8c4eb16a6) (w 0x12140054d738c46 0x35de3708a8e9aeb 0x1d926bcca3b077d 0x1be43b14d7b8df2)) (q (w 0x35fe3d483b49afb 0x360620d84af0d69 0x14826c1c68f1879 0xcec3c74d85821e) (w 0x1d8439786b49b0f 0xafc3b1472f8d1a 0x362e1b487629b13 0x2d4a6c6c2eb0805))) (q (q (w 0x8d2691c4eb1a46 0x228a6c7c325063e 0x245a451c7750ee2 0x27cc555491797da) (w 0x1bac3748c6093e7 0x18c41be87268dd3 0x18bc3554aab8ee2 0x256a6c8c77109ce)) (q (w 0x365639c8d938906 0x258a6cbc2e71291 0x366e4908d998b76 0xd5a6cec51b12bd) (w 0x96c157849b0a5e 0x2542157c1b30362 0x126e39d8357833e 0x2432297c37b12c1)))) (q (q (q (w 0x80c4904d9f827a 0x368e14a83c29b43 0x367a6d2c18b1241 0x367e4b08a9f0afe) (w 0x36926d3c3d50eb9 0x18c46304da98b76 0xa641e14dab8c5e 0x24342b889569b5b)) (q (w 0x23026d7c1370282 0x1e944da48c18e72 0x15fc1bd8c9a8f4b 0x283650682d09937) (w 0x36c60bf81810f39 0x36ce1b983d907f5 0x36d617682f10f2d 0xf2c39d8a4b19c9))) (q (q (w 0x36de14a89489497 0x36e61e2837107f5 0x36ee17682f10459 0x24d46dec19f0b5d) (w 0x153451883ed0a0a 0x24d26dfc85513e2 0x370651883ed157e 0x2d9c18e84dd12b9)) (q (w 0x7440bb83c09b87 0x286c4a98dc103ee 0x130c4ae88470636 0x370c479808b09c2) (w 0x2e1c55f893516ce 0x1c2454f4b67852a 0x20cc3b34b8792be 0x371626f88f29b87))))))))) (q (q (q (q (q (q (q (q (w 0x24846e3c1950781 0x372e38589609b93 0x32726e6c70b12b1 0xb8216dc02705b6) (w 0x28c1734c9d8c26 0x374618e82e49b9f 0x25226e9c2950781 0x8940b54dd58156)) (q (w 0x376635982e69baf 0x7a26edc0b70015 0x37626eec199026e 0x2c426a46138c26) (w 0x377e30e82e89bb3 0x37865c2824d05d1 0x16926f1c02f05d1 0x2ba2086c5ab021a))) (q (q (w 0xc741734ae9825a 0x14f429a85a89bcb 0x37a605c84d29bcf 0x36fc04084710985) (w 0x10942a881251b82 0x111a6dfcad70ad2 0x370422e8deb805a 0xfd44aa8ac71bd2)) (q (w 0x37b61f6893513ba 0x16a40f585b10bc9 0x21a4092850503c6 0x15a46df85510a9a) (w 0x28c41f68935033e 0x37142604dbf884a 0x37be0f48081014e 0x2046a08b671951)))) (q (q (q (w 0x12f426187090db2 0x16ac08484710a42 0x37bc25a8de70b52 0x29c4794b67833e) (w 0x7ac1058ca983ca 0x21a45b385b10bca 0x36fc42c88551086 0x1ddc3ba87710ad2)) (q (w 0x24d4518819f13ba 0x10942a385fd07da 0x284c2318dea96cf 0x25545638ded1b82) (w 0x379c1fa854716ce 0xfb449a8a31033e 0x374c2454b678bfa 0x16bc0f480b9015a))) (q (q (w 0x67c2ab855f177e 0x16bc08783be8abf 0x2b5c25f84711b7f 0x15a426f85e910d2) (w 0x23cc0f58081033e 0x29840598a5f014e 0x37060cf81e903c6 0x2efc2d782950915)) (q (w 0x297c08381090786 0x67c05c80ad0166 0x7940ae85969bd7 0x25643858dc11bd6) (w 0x379c2af895716ce 0x28c43bb8771033e 0xfb449a89dd07d6 0x17dc36e871482bb))))) (q (q (q (q (w 0x2d9e1a183bc8abf 0x16626e0cad9097d 0x303a2cbc597082e 0x329c2d445999aa2) (w 0x32da6a8c5cb032a 0x41c4f54cb78e76 0x78c0f283bf0782 0x342c41a8a7493d7)) (q (w 0x8244908935121a 0x37ae0f5820503f6 0x37b619283890811 0x2a40f28b1103cd) (w 0x37be1c184049623 0x34da6f8c31f080d 0x37ae6f5895303d6 0x342e490818b1a15))) (q (q (w 0x24340fa81ff126a 0xd141df4deb9bd6 0x134c2518b9e9be7 0x6340e04b9f89a2) (w 0x37de3898a9e9beb 0x15c45b74df98e16 0x2ac1734dfb8afe 0xbd43118be69bfb)) (q (w 0x1c9c4fe860a97cf 0xb42b2814693fb 0x37fe133824c8acb 0x21b43a389d513d1) (w 0x1dcc3c485e3180e 0x17d462347478c46 0x85c20447739906 0x311e12182e0980f)))) (q (q (q (w 0x320e1e0810b0779 0x67c4aa8b911269 0x2b5c23887770906 0x16ec0ca89209723) (w 0x1dc45c888690bce 0x9c1704b918eee 0xbac17b894905ca 0x29840538dc49c03)) (q (w 0x2a44aa4e039292 0x381627584dd11e6 0x23ca703c70f12bd 0x106a704c95d09c2) (w 0x383653f8e0b886a 0x1c1a707c8c30ccd 0x2a29cc6cf0a72 0x80c48f4e1180c6))) (q (q (w 0x10fc05284d29c27 0x385e54d85a89c2b 0x2b3e2758acf1181 0x196270cc4f30999) (w 0x1f4441b4e1b8cda 0x387e1a483be9c3b 0xb92710c66d0d51 0x388e34b86b10576)) (q (w 0x3842712c7ef05a1 0x14f42d44e11804a 0x6640f44e278836 0x14dc6824e298282) (w 0xa82682c5af0b56 0x2d6c6f0824d045e 0x38b633b87589c57 0x2532569c14115a5)))))) (q (q (q (q (q (w 0xa4c1e042a98552 0x389e5df8e269c5f 0x1e9618287a519c9 0x3782718c45b1a09) (w 0x134c268843d00da 0x38d60a181e69c67 0x8061e4820114c5 0x2fee3358bfb0cc9)) (q (w 0x78a5accb590cb5 0x38c42684e378282 0x6740f24e3189aa 0x38ee241866a9c73) (w 0x38f611d82391299 0x256a71fc5ef0d89 0xbdc47a4e418502 0x10b6697842c91eb))) (q (q (w 0x1b22697c4a90a05 0x1fbc1664e439162 0x391e19084029c8b 0x392632e8b1b0d95) (w 0xff2725ca7f0835 0x16ba726c2f30796 0x4240f44e4f8a42 0x172c2d54e518332)) (q (w 0x14dc2d54e538316 0x1a5272acc1b0a42 0x395e2018763057e 0x2e3272cc5370a41) (w 0x145c70b4b8d886e 0x117c2694e5b8836 0x170c6218e169cbb 0x15fc4f94e5f882e)))) (q (q (q (w 0x2d458a49f38dc2 0x398e2f786589cc3 0x111a732c45f088d 0x1c44a64e6788ba) (w 0x17bc363406f80de 0x39ae31f86b49cd3 0x39b633384a50cd5 0x39be046809711dd)) (q (w 0x39bc49c808911f1 0x39c627086aa9cdf 0x3552739c9dd12a5 0x24d26aac78909ba) (w 0x25c3e74e7587e6 0x13746e085e89cef 0x7ec49a4dc18f12 0x249a73dc9531cf3))) (q (q (w 0x39f64b2893902fa 0x25b44a0817d125d 0x3a062dd85e49cff 0x1a92343c6870ccd) (w 0x39d44a44e838efa 0x3a1e26e84be9d0b 0x1f525fac78917e9 0x1e6c3f148b39166)) (q (w 0x16c43b34287850e 0x297a744c66d0fc7 0xb0c0f181e50276 0x4ec05981e69d17) (w 0x2a2e7458a8b1d1b 0x2a558c1991561 0x9c0318e8b9906 0xf04747c2e505c2))))) (q (q (q (q (w 0xb82749c28b1d23 0x8d25dac2e5176a 0x3a561c483831d26 0x3a5420382151d09) (w 0x3a5e1f889509d2b 0x3a5c49a8215080d 0xc344a44e959d2a 0x3a5274cc3ef104e)) (q (w 0xadc5ce4a5194a2 0x25445288e85104e 0x24d2528ce951d32 0xfb449a4e959d2e) (w 0x1c1a74dc9531d33 0x3a763b387630a82 0x2ed274fc28b0469 0x294474d4ea18622))) (q (q (w 0x3a9652889529d47 0x1c92753c0ad16e1 0x11c461c49e193c2 0x1dd433386690bda) (w 0x84c62d4c398eee 0x17ae2f587069d53 0xf02345c68b0ccd 0x9bc30f4eab8516)) (q (w 0x10942fd823512b2 0x255c14a828b05ba 0x34e4087851d0786 0x12fc20e84710b5e) (w 0x23ec04087770982 0x2a7c1458cde9d5b 0x16a4087851d0786 0x21a42f385e90b62)))) (q (q (q (w 0x297c47d8ead15ae 0x7ac0598ac71c06 0x1ddc3b881e303d2 0x27741f58ea314a2) (w 0x294675283e912a2 0xb9447d8eab148d 0x254452f800b0526 0x294409d813713ba)) (q (w 0x3a941f583e91d46 0x291e1b083bc93bb 0x2946134826305bd 0x3a941f483571d45) (w 0x17ac38249dd93ba 0x137c27589888bd7 0x1dc417b8d228e0b 0x15fc4844cdf8eee))) (q (q (w 0x137c56d4ea59266 0x2faa56dc7770ee2 0x3ab61038eab89d6 0x2b3a757ca3112a5) (w 0x248447983d51b52 0x1dc44ae895b12c6 0x2d2e5a58868959f 0xba46d4c7130499)) (q (w 0x50c005806914a2 0x25240f381e50282 0x2b5c25f4eb187de 0x3ad634186b69d67) (w 0x3ac40598ad314bd 0x2572758c3ef1292 0xb9275bc9591d56 0x98c6d44eb98166))))))) (q (q (q (q (q (q (w 0x3abc2008eb905c2 0x3ae61f789491d62 0x27ce1ea85bb13e5 0x3ad43368e6312b5) (w 0x275439386210d6e 0x1dc4434886d161a 0x20446f44e638eea 0x137c35d82e712aa)) (q (w 0x20464a484d71c06 0x17a473189f312c5 0x2564755895d1022 0x3ae413a87131672) (w 0x85c49088f30afe 0x3ac40f582110802 0x1dc41f7890d12c2 0x151c4ee836f0eee))) (q (q (w 0x38da408c70d1d5e 0x20444a849f3830a 0x38da308c6111023 0x3a9c3084e37832e) (w 0xeea308c8111c6e 0xb94200839106c2 0x75c005829314a2 0x184440889dd0286)) (q (w 0x1c341ca43919d4e 0xe4455f439593ba 0x19721c8c8111d4e 0x237c72446119a06) (w 0x1b2a528c775161a 0x11c4282865d1122 0x179c2d885ab0b52 0x1dc42f78a5110d2)))) (q (q (q (w 0x7a2448c7770eea 0x38a2528c1430166 0x2944005851d166a 0x2cd614a8293033e) (w 0x2cfc0f44d039022 0x20446818c82967f 0x2fc0f443918722 0x23ec70f4d039852)) (q (w 0x66c714c7111c3f 0x1b8459c4e499022 0x179443689d50e4a 0x3926724800a9cc7) (w 0x23cc4868eb712c1 0x1c4c14f826f1d6a 0x23ec1e08399072e 0x244ee836f0eee))) (q (q (w 0x16ec2bf8e629d63 0x2434490896112c6 0x27741b787770ee2 0x39240cb8eb103d6) (w 0x1c341c888110a8e 0x85c200821103d6 0x67c7144391872a 0xe464088391000e)) (q (w 0xe440a1819f03c5 0xd241e143959022 0x794032871111f6 0x38dc1ca800b0336) (w 0x257a1c8c8110722 0x67c47d43958dba 0x7944f683ba9023 0x27b613489028777))))) (q (q (q (q (w 0xd22714c6f50ec5 0xeec1de81050e12 0x9a41cb8235056e 0x1e8c7398811080e) (w 0x1d5a1ddc39113ba 0x22dc41586ef0cea 0xdc01a87d70f3e 0x54c0aa8115022e)) (q (w 0x21d443587bf1546 0x258c2b885bb0bca 0x243449088f312b6 0xdbc3bb87750ee2) (w 0xaec65d8e2913ba 0x39cc38b8c3d054a 0x255201ac6bf0782 0x13545ec8115884a))) (q (q (w 0x2f4435d866109ae 0x2a7c4ac8eab12ba 0x1c3c48688f312c2 0xe641cb829f04de) (w 0x51c70f802d006a 0x1dc41df83c1020e 0x4944ab836f0eee 0x23ec739840103d6)) (q (w 0x76c0eb89dd0f46 0x39cc1dd8211042e 0x43c5b940358722 0x2f342d48765194e) (w 0x16c42dd8963033e 0x1c3c4ac41539292 0x255456d8155884a 0x23cc70f800b016a)))) (q (q (q (w 0x24342b881eb042e 0xf0403280811ce6 0x7a44ee839112ae 0x17bc4ac41d7806a) (w 0x256c1cc865d0e16 0x16bc2418471053e 0x37cc0878d0312be 0x85c3ba81d7000e)) (q (w 0x54c2f28869161a 0x1dc40f582111242 0x1ddc739890d0ae2 0xf040328275077e) (w 0x7a44ee839112ae 0x10944ac4035806a 0x3ac256807e82a7 0x67c74241d781c6))) (q (q (w 0x1ddc3b88c128777 0x1bbe4f58e84895b 0x1bba408c08d11e5 0x12bc34a43bb8776) (w 0x1d943b182950ddf 0xda45e8ca47116f 0xeec746890c994f 0x243475184049c6f)) (q (w 0x38de71b8e499d36 0xb92056c0ad1569 0xeec0ef813714a6 0xe6c1dd80ad1576) (w 0xb646418a5e815b 0x2a55ac3bb0586 0x77c09b8e639c5e 0x2aec48680ad156a)))))) (q (q (q (q (q (w 0x2b67248e370776 0x67c1dd8ea703c9 0x2ad614a866a83bf 0x187a2afc70f0abd) (w 0x79271bc70f0bf6 0x2cc2724c1df032e 0x3aae0f18ea38212 0x3ac600483c3052a)) (q (w 0x392405c81df032e 0x247554e498776 0x65c6118e489d57 0xe2c20441df83be) (w 0x3ade1a2895e9c93 0x1d9275cc66f127d 0xda4377c7630dde 0x77c2028e9a9d77))) (q (q (w 0x19bc2bf8d229d7b 0x1dc4523829512b6 0xe144b080ad0eee 0x257418c88f305d6) (w 0x77c1dd8e9b0636 0x3afc5e889629d7f 0xc6418d88f303e6 0xda411980ad0776)) (q (w 0x101c0ef8e9b1d7a 0x2ca2056c1df1d36 0x25625e8c2e1052a 0x101c74d4ebd8e26) (w 0xeec0568aa703be 0x1012056c1df1d36 0x167c36e43bb994e 0x77c0568934994f)))) (q (q (q (w 0x373e1208dce83bf 0x3afe012802b05cd 0x8d2760c2bb0469 0x1d9a761c3170622) (w 0xafc7494ec59536 0xd5424b88769d27 0x1d5c35282ad04b6 0x21de3be86a70eb2)) (q (w 0x3e22b800f0071 0xe627f84150a01 0x179a27fc42504b1 0x194150450189ba) (w 0x188c3534ec785ce 0xcf2765c2f51d93 0x1e5a766c34f01e6 0x1a0c3b34ecf8fb2))) (q (q (w 0x3b4e31c86b69da3 0x100a76ac6ff0ec5 0x1cf44f84ed78716 0x3b6e34187629db3) (w 0x3a1276ec4f70441 0x106a76fc361159a 0x6542d44ee189f6 0x3b9614086589dc7)) (q (w 0x1de2773c4890015 0x91c0054ee98e76 0x3bb624184d09dd7 0x1de2777c0ab09a1) (w 0x282639e85ef1412 0x2432778cdfb1219 0x1932779c9610ae6 0x15fc4894ef588ca))))) (q (q (q (q (w 0x260a489cef31332 0x100a4c1c9110ae2 0x1941704ef7861a 0x3abc10a84049df3) (w 0x24d477889dd0736 0x2c471943f187e2 0x3bc677c82e69c67 0x3be6136826705cd)) (q (w 0x2e0c1508dc305c9 0x3bee3208b289b87 0x3bf613188fb0469 0xefc1e082931851) (w 0x3c062d885a89dff 0x2f8a627c41f189d 0x13744aa4f03852a 0x1fa783c95d1e0b))) (q (q (w 0x9d43344f0980c2 0x3c360be89209e17 0x2552787c17f1c79 0x172c4904f11812e) (w 0x3c56381841a9e27 0x20ca408c81112a9 0x2b474b4833857e 0x2b1e5638e9a815b)) (q (w 0x37b26f7c21b1bdd 0x95c0074ded843e 0x95e37b8c1c801f 0x26d260ec78119c9) (w 0x13cc73549b58efa 0x34b63bd8d2c99cb 0x3aa2460c77d1181 0x3a9c74a4e978276)))) (q (q (q (w 0x30b62ee8c2c9d4f 0x36ca66cc5db19b1 0xfa46dc4db38ef6 0x35562ea8d549b73) (w 0x3b92280c7890a01 0x1e0c7654ea98e82 0x31de3c68c769d97 0x327a5dec7751779)) (q (w 0x1e246314c9f8e7a 0x292e1f48a4a98c7 0x3932719c0051c65 0x1e2c3d24e4d87d6) (w 0x2e7e29e8b9e8f4b 0x3aaa1ddc2330775 0x8bc77d4eab8332 0x313e2128c4e9dcb))) (q (q (w 0x2f0a505c7831415 0x105446a4bc38ef6 0x23763c488dc91ab 0x326a66ac73b19a9) (w 0x1e246914c9b8f0a 0x352e2e18d4a9a47 0x32da5a1c3eb1685 0x176c57443e987d2)) (q (w 0x305e3c28c1695d3 0x2f9a581c5db1605 0x2bec4334be787d6 0x2f3e39f8bce90cf) (w 0x3152604c7871811 0x1e1c5f04c558f0e 0x285639e8a1497c3 0x30a65bc5dd19e5)))))))) (q (q (q (q (q (q (q (w 0x522060c0c1000a 0x1892061c145000e 0x175474341458f12 0x14062ea85008293) (w 0x292a312c783193d 0x17546e04a4b8f02 0x33ce3c08e4c993f 0x2f0a6e0c9bd173d)) (q (w 0x175446e4bc38e6e 0x33563bf8cd491bb 0xfa264dc2091935 0x1e2c5f343e98f02) (w 0x30563c18c1497cf 0x1d04726c3c91391 0x3bee15d86949d0f 0x109426f808d0981))) (q (q (w 0x1ec404d4f178ba6 0x1b5c2fc4f198f2a 0xe642014f1b8c32 0x1400381a49e3b) (w 0x3c860cc85ae9e3f 0x3c82791ce0712b1 0x215c2a6850508e2 0x256421284c11082)) (q (w 0x1ddc1f8895f0e1e 0x7ac2f44f219672 0x3c961f887770ee2 0x3c9e48689dd0809) (w 0x1ddc3b885e9040e 0x23cc7578f2507e2 0x3a541f78949014e 0x2482794c8690736)))) (q (q (q (w 0x17a479381ff1156 0x1dc44348f251e52 0x3a5475783f10eee 0x2ac45454f278736) (w 0xfbc4a48e951517 0x1d8c4b14f298736 0x18c439286e91e57 0xda41c289610c5e)) (q (w 0x2754355840506de 0x21bc436866d1602 0x24341038a2f1a46 0x23cc4ae82351e52) (w 0xc6418d830d0626 0xfc43bb877105d6 0xe6c1f789491d5e 0x3ca601581e68dd3))) (q (q (w 0xe6c75786e9080d 0x3cb66c584048dd3 0x2d6a797c4251b99 0x109c2604f318906) (w 0x2c9a043c777010e 0x1dc456d8bd90102 0xacc1ad8796884f 0x3caa593c1b3035e)) (q (w 0xe7c3638d2d0dbe 0x127c3368b270756 0x141c5e28aad00e6 0x17c4385895f12c2) (w 0x237c3ba864f0e1e 0x23cc10a890d03d6 0x21bc1088921042e 0x2a8c43a87c50f7e))))) (q (q (q (q (w 0x3abc3748f2510d6 0x21e44ac839b1d2a 0x1ddc79388550a9e 0x4945988f0107e2) (w 0x39440f4878f0f36 0x12d404080850976 0x247938ad7010e 0x109c212841f01de)) (q (w 0x3abc10b88f30332 0xe6c74a86e903d6 0x1b8c4b0407387e2 0x45c299870b1e42) (w 0x85448683f10b6a 0x3c9443582111242 0xe6c74a8eaf0dd2 0x3c9c56b8777097e))) (q (q (w 0x6d41ce86ca873f 0x324387814f12be 0x11cc24884950be2 0x1e3c3cd8879155a) (w 0x24340f588df0eea 0x248410b88f3042a 0x21d43e287b90422 0x3abc74a86e91e4a)) (q (w 0x1ddc25f89590736 0x6ba0dacf2715ae 0x3240a7810d0b62 0xe7c0da805b00a2) (w 0x12fc2388b1b0a9e 0x107c212895900e6 0x1ddc0778199084e 0x24340f5885507e2)))) (q (q (q (w 0x1ee41088921042a 0x21c79288750f8a 0x3abc374821711e6 0x3c9c56b839b1d2a) (w 0x1bc555896080a3 0x33c4ae834d0e16 0xcc175831b154e 0x2c123803105ce)) (q (w 0x10940f48959033a 0x15340928129083a 0x21541f887770a9e 0x248410a890d03d6) (w 0x275443a87b90422 0x23cc0438f2510da 0x2b5c75786e9042e 0x25240288ea71e4e))) (q (q (w 0x1ce1cd8e9507de 0x2a6c019843b08dd 0x1bc4b180cf0ece 0x19b43108aab1b56) (w 0x1aac4b085970a0e 0xd34385895f0d52 0x2a9c387895d0072 0x91c17382eb0636)) (q (w 0xfbc4a483f10ee2 0x23cc10a890d03d6 0x1ee41088921042e 0x27544378b0110ea) (w 0x3abc3748f2510da 0xce1cd8e950a8e 0x1994181868312b9 0x258c2fc8797019e)))))) (q (q (q (q (q (w 0x1afc1ad83d1029e 0x14440d981af19aa 0x10446428493092a 0x24340f5864f192a) (w 0x248410b88f3042a 0x21d43e287b90422 0x3abc74a86e91e4a 0x20ec25e84710736)) (q (w 0x3c9c56b8c8910a2 0x97c305406f8eee 0xf343cb815704aa 0x6bc0d88071018e) (w 0x11cc55685b5022e 0x2143c7806f12b6 0x109456d8bd9097a 0x674005803312b2))) (q (q (w 0xfc43bb877102ee 0x85448681eb1386 0x1f143df82111242 0x21c25a8f2510ea) (w 0x3abc374821711e6 0x3a9c7938ad71d2a 0xfbc4a4839b00a2 0xcc4ac406f80e6)) (q (w 0x109c0f48425028e 0x8540f583f100de 0x23cc0438547096a 0x2b5c75786e9042e) (w 0x25240288ea71e4e 0x1cc1cd8e9507de 0x1c60aa895e80df 0x1bc094850d0aa2)))) (q (q (q (w 0x21541f8877700e6 0x1ba410a890d1e4e 0x1be1cd8eaf1d2a 0x256431685ef190d) (w 0x109c0ce800b0066 0x20ec3ef8c8d192a 0x2140948c890f26 0x2b6c5ec854d08b2)) (q (w 0x10342078037083e 0x21c0288ea700de 0x25241f887770ee2 0x270c42a8ad707de) (w 0x85448681eb1e4e 0x3c94436821711e6 0xe6c7578e950dd2 0x1c4c4ab4033896a))) (q (q (w 0x2dba028c033006f 0x1aac02889590c46 0x1dc4175831b12ba 0x21bc58083ef1292) (w 0xcc75786e91e4a 0x255c1c884030736 0xe6c74a8eaf0066 0x146311895c8067)) (q (w 0x2572037c5ef0c11 0x1dc4175831b1ae6 0x2b3c7118af680e7 0x120c2d0847b1b86) (w 0x9044a78ba509a6 0x85c0f583f1005e 0x256403982e70422 0x3c944378b0112c2))))) (q (q (q (q (w 0x25244aa8eaf0dd2 0x3a541f7803314c2 0x120c71840858736 0x3265468e2b018f) (w 0x1c243878b05010a 0x3abc37482150e22 0x25541cd8e9514c2 0x2161f789490066)) (q (w 0x3abc38a83910805 0x33e1cd8e95010a 0x11c42418a0512b5 0x2c14064802f174a) (w 0xb9413a80cf0e1a 0x3c9c586877505ce 0x298475786e9042a 0xcc4aa839b1d2a))) (q (q (w 0x2144af83ef1292 0x16846e140c992b2 0x2e94269894f159e 0xb5c5a7824d0cce) (w 0x84410b81eb07e2 0x1aa4336831314c2 0x1dc4175831b12ba 0x8540198955160a)) (q (w 0x256403989610e1a 0x1ba4792886f1602 0x3a5475783ef1292 0x24ec5ad40cf8736) (w 0x1c343368b05019e 0x1cc4ae89610d52 0x17e406482eb0636 0x2c0410a877112b2)))) (q (q (q (w 0x3abc3748f2510de 0x25541cd8e9514c2 0x2141f789490066 0x1aa430b8c4080e7) (w 0xc6c241895d09aa 0x1dc41738b5b05d6 0x2984792886f1602 0x255458283ef1292)) (q (w 0x3abc37482150066 0xe6c74a80730e26 0x19cc3388a768193 0x8d46c886a9069a) (w 0xbac18d830d12ba 0x90c4378b010ee2 0x18745d2848312b6 0x23cc10a890d178a))) (q (q (w 0x1efc3858961042e 0x153c2838f2510ea 0x91c54681e9024a 0x252437481eb1d5e) (w 0x25541f78a610192 0x21541cd8e950066 0x257c1f887771e4e 0x1cc3898957010a)) (q (w 0xb9478e82a0810b 0x18745d28483010a 0x1c4c3858b050192 0x3abc374821500e6) (w 0x25541cd8e9514c2 0xce1f789490066 0xc6c47984eb12b9 0x3822039c2e70632))))))) (q (q (q (q (q (q (w 0x3aba042c3190636 0xe6c1f7894900e6 0x85c6e240738066 0x25247578085080e) (w 0xcc1cd8e9507de 0xbc30a8dfe8193 0x45e27588f2819f 0x25742038129842e)) (q (w 0x134c0678eaf0d76 0x3244aa803309ae 0x53e039839b1d2a 0x4a40f3891703c9) (w 0xbc0a7831b12ba 0x1cc064895509a6 0x25241cd8e951d5e 0x380c01984d707de))) (q (q (w 0xfbc1cd8e950066 0x263c26f89068067 0x23b426f892680e7 0x53e15d82a08193) (w 0x182a0abc66100da 0x3bc40a741af9386 0x1884594414f85c2 0x6be31081ae8363)) (q (w 0x6ce4358aa31181 0xdfa0dac06d0f21 0x7921adc7d30ffe 0x15c3cd439d830e) (w 0x1994036829a873f 0x844202429b8cce 0xf4644586348757 0x2a1f7c0b51719)))) (q (q (q (w 0x2dc5a843f18162 0x199c7368698881b 0x142438790884f 0x12562ad84cc88b3) (w 0xf0224fc2951d21 0x12ee003828b1d42 0x8842798c730389 0x1a3406c80bd00fa)) (q (w 0x40435b86bb05ce 0xe5c005826f04c6 0xf0447d83bf0526 0x11b402440bd93ba) (w 0x12f64ee8acc8093 0x279436f85cb0ec9 0x2f4426b82210afe 0x30f413789610d76))) (q (q (w 0xb9c0518acd06de 0x1ddc3b8822f0482 0x3a5405681eb0636 0x14ce49a84bd121a) (w 0x23ec305c1b70441 0x18561b48bd10eca 0x1ddc3b884df13c5 0x23cc30a86210c5b)) (q (w 0x2b40f582e70146 0xe5c4b0836f121a 0x12f418d84bb187a 0x24d474a8533159a) (w 0x18d654d87648c2b 0x1a6635d8b2909f6 0x192c356841519dd 0x1ba657b82210d32))))) (q (q (q (q (w 0x2b6c2f485ff1695 0x137c3bb87750ee2 0x23cc045862d0afe 0xa544ad86e9043a) (w 0x2bdc172866d04ea 0x91c013802112b2 0x243405681eb0c2a 0xda44b0836f000a)) (q (w 0xc6c25d8c3d072e 0x3a542998acd097a 0x17340b44615926a 0x192a2e6c6bb1652) (w 0x173476e46e9971a 0x91c14a86e90d76 0x255405b82e705ca 0x30f41cb83690c2a))) (q (q (w 0xc6c2998acd0976 0x12f474a8935015a 0x12c6258807e8977 0x12c411080ab01cd) (w 0x3b7435d86b90092 0xa4c18d84bd015a 0x24d474a828b0976 0x1240c683be8093)) (q (w 0x2c14582351dbe 0x12625d8e950526 0x9bc1c580bd1651 0x2b418d818d159a) (w 0xa4c005828b126a 0x2b32299c4bb1d2a 0x14cc76e86bb04de 0x12f4056831b0092)))) (q (q (q (w 0x68447d4049926a 0x3a54566826f046a 0x16b22e6c4bb0016 0x1d7c20d81a10a32) (w 0x12ac110869909f6 0x3a5459486b70d76 0x1adc35d84ab0916 0x12f4056831b0b9a)) (q (w 0x3a54149800b0516 0x173649a80490976 0x258405e81b10c59 0x23cc11a836f070a) (w 0x8740c68533159a 0x2c02489550b9a 0x7ac18d82930516 0x12f44868e95015a))) (q (q (w 0xf02024c4bb126a 0x3a547458e9500c6 0x12418d82e50976 0x29ec78d83c28093) (w 0xc6c17282e100c6 0x3a2c74a8049052a 0x3a5425d8049052a 0x2b608283be8093)) (q (w 0x1d9a05ec37d14ed 0x17ac68441b18d1e 0x124742437d8d1e 0x12ee1f1822c8093) (w 0x26ba25eca210199 0xf92299c9b30dc2 0x348a2e6c7d11016 0x86c479890d1bf6)))))) (q (q (q (q (q (w 0xf8c490821d0c2b 0x7ac3bb82ad0cf6 0x1244ae8e9503be 0xd341a4462d9d36) (w 0xefc087851b07ca 0x20a40ca8ee3101e 0x15dc2d885b712ae 0x28bc2f385710afa)) (q (w 0x7ac01987770ee2 0xf421f2c4eb03be 0x1b2431284490dce 0x14142d88ccd1122) (w 0x259c2d785ab12be 0x26d435284710606 0xccc4ad866f0cb6 0xf041df8275052a))) (q (q (w 0x7ac3ba8771032a 0x2032312c4eb03be 0xd742e646998fae 0x19bc4da87570606) (w 0xc0e01987750ee2 0x2e447008e211591 0x32cc64183c10016 0xc0e181895b052a)) (q (w 0x237c58686251d09 0x2a8c4378b0110d2 0x86c48683e510d6 0x24840ef821d11e6) (w 0xfd4024895d0c5a 0x256a2e6ce951d36 0x9d414a84710cb6 0x1d540ca83c10b5a)))) (q (q (q (w 0x141418187750b62 0x255c2b8812d0a9e 0x2c345808aa30b9a 0x21a4437886b10aa) (w 0x23cc48684eb07ca 0x3a143bb8771126a 0x1244ae81eb07ea 0x248410d821d0c5a)) (q (w 0xc0e74a81df1d36 0x13521f2c6d912bd 0x30e22e6c0b716ca 0x23cc4af895509c2) (w 0x1b262dd830289c3 0x3a6c02484e112b9 0x1ba6370896089c3 0x2144aa475592be))) (q (q (w 0x100a042ce9b1d0a 0x8d43abc38b0626 0x19bc564895a8f8b 0x230c33547ff8cda) (w 0x8d41458b1c9017 0x1c8a406ce851d2a 0x6846df480f8c46 0x222e05b8d5e90d7)) (q (w 0x1ffc448cd8d0d51 0x2774045814908e2 0x3a143b8822111e6 0x2b5c26e8303034e) (w 0x14044378b0110d2 0x1b2474a81df03d6 0x1ffe74d804912ba 0xc1e12e87f3060d))))) (q (q (q (q (w 0x13743b88bf50d52 0x19bc24f895a8fe7 0x1ffc06283190fe6 0x18b41fa8e751d0a) (w 0x21bc580830307c2 0x3a540ef81eb0a02 0x3a6c024895d0d92 0x19bc24f893e8fff)) (q (w 0x3a1447787f30632 0xf8431683f51cea 0x14044378b010606 0x1b2474a81df03d6) (w 0x1ffc74d804912ba 0x1b1c1a189428fe7 0x127c19985ed154e 0x24fc14a83bd0cce))) (q (q (w 0x1dd4336866f0ea2 0x140443488df1d0a 0x1b2474a81df03d6 0x1ffc74d804912ba) (w 0x31411089dd1122 0x14044378b010fe6 0x77c0f5877109ba 0x3a6c024895d1d2a)) (q (w 0x1d463648303034e 0xc6447984eb1a49 0x1fce3bb877105d6 0x69c11089dd0805) (w 0x1244ae87f30606 0x3a1474d81df03d6 0x1a923ffc6c91d2a 0xc1e3b886a9060e)))) (q (q (q (w 0x11c418384d709a1 0x9d414a895b0cb6 0x1ffc06280ab05ca 0x21a44378b0d1602) (w 0x18b41fa8e750eea 0x1b243f9830307c2 0x77c0f5804912ba 0x255474a8e851d36)) (q (w 0x1d5c6d443038ea2 0x15fc4ab89611c2a 0x87c173890d0ae2 0x135c27588f30156) (w 0x1fcc18185e50bce 0x77c0f587770ee2 0x3a6c024895d1d2a 0x3a143a889550d92))) (w 0xc1e2418ac88607 0xc0c336866f12b6 0x3a1474a875112aa 0xc0e74d804912ba))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,1188999232510689289),(25,516155),(26,56524108146006042971684927),(27,1892438),(28,131955422773392),(36,132504104452159),(37,95),(40,131949516365927),(46,1486230763086635051),(55,13208386729564038815782),(56,62678001901639),(57,1135020365459718225),(66,927838840621244479),(67,100948516031621766676881415),(86,102816283811987),(94,299606879753503323454850826265),(96,927837191354318991),(97,117658348617879),(99,129206509060238),(100,927827294809628700),(103,15637995687),(134,14765605011),(138,113256610586695),(139,9664602193),(148,869283249439776849),(156,118207768879242),(162,1657386792527913033),(164,1504264403250921486),(167,8744810635517526139046),(168,3189376806225323373304488776745499767196491790),(169,126449676312647),(170,133596501893191),(171,130305752514731),(174,14563156031),(179,120960373448863),(180,132505379938511),(200,102815746990219),(215,1860114746121437222),(216,139104395952301),(217,13023964328121953124412),(218,69521130766643865874161798),(221,1135036313143730330),(235,435806883542358030672054009992),(239,12550668351),(256,96718788228419618215272465),(278,222104838832168),(299,139104530301141),(300,891425031574052344718489616454),(306,109962371203209),(323,17531121683048928624328710),(333,8707921672960638042284),(340,18438037404183536125165574),(343,386576056749472643801173466243810168381466),(365,11879637135),(385,86869807718461),(387,1062978718568767663),(388,33851841631294956146851856),(427,10671579194),(429,2361439975203838165016),(431,126034796609696959604080660),(446,9335169527061702672557),(456,118209916428351),(458,1099002567986659442),(460,136351858401432),(462,720663362090942603),(463,1823999081979174918),(469,106115221414045),(475,316949525762822738037245820954),(477,76473413397078220452782240),(488,36271648864101102147436584),(498,14161436786),(500,4612109392530448449568),(503,1085481323139948679),(504,932341339932188806),(518,936862533691826311),(521,216059672625224),(531,9298240006267967209642),(534,25995004526041467670028294),(556,8671005660219421343883),(563,132504104665257),(586,977399330599723210),(589,87421577306235),(591,129205167063215),(598,27808540869951695685419030),(600,1067447680156934282),(605,14905532195049333653533),(606,111526358554691710335696904),(624,329432548172220427190302561934246777602062),(632,116562259992721),(639,7302553858654636807933867944697928),(640,1585329197416046624),(663,136343804387353),(665,9298249016208954138736),(668,136355885244596),(682,8117544791762399715482),(687,74962403921718345767469234),(690,109411608748178),(706,136903762043084),(707,119311441690777),(708,136903761952921),(715,136354006220952),(716,62476312257366017395436919340032163912),(742,932356185352691847),(751,2039894),(757,1117027414004564148),(773,8154186046991450177680),(776,13023950814023932002346),(777,8892380109248801398926),(778,3914903717653073875403898303676448),(786,34714790025426468508230491802327803235470045184017),(793,7627077366491404415415201427030088),(794,16980541640),(830,14610325769466728251436),(835,1085496717980573866),(837,1139539913509019818),(844,174276083023912),(862,8892393620597372199057),(884,136347831410803),(887,1139544862251368620),(898,131955220422673),(919,76473745654662473696542925),(929,14610379820359375208506),(931,309522188754919247798531194960),(938,136355683213429),(939,136902151102633),(948,9335169523761758757043),(951,132506722107441),(953,76171292834334579537576138),(956,1909596618937319486),(967,213856219643910),(968,8486466158039661658246),(969,216055242899462),(970,218254266155014),(971,213308745809960),(972,220457719136328),(973,222652312666118),(974,224851335921670),(975,224853617901608),(976,3187027),(977,117657945956491),(978,309519165923712737481087778833),(979,38690127656611066598113312),(980,3547451),(981,186372858675272),(983,3350797),(985,3318031),(986,3481873),(987,3514641),(988,3547409),(990,3350807),(991,3547417),(993,3514653),(994,1121502422168363180),(995,3383583),(998,3514655),(999,316949525762822723192563613710),(1000,218256548134952),(1001,216057524879400),(1002,1945625415956283454),(1003,220455571390504),(1004,3187015),(1005,120956950569102),(1006,3186983),(1008,3186987),(1009,16980475997),(1010,3187019),(1011,129206710821018),(1013,3481903),(1015,3547439),(1017,477898356588544125388081061920),(1018,3186995),(1021,3350835),(1022,3252579),(1025,3350841),(1026,932333094467453063),(1027,114852675792889672658419741),(1028,95207631224151948569313340),(1029,136904969896106),(1030,1089970077145743423),(1031,113643749955257346237980728),(1032,113259361722383),(1038,3547457),(1039,218258695880776),(1040,3099395317538511470598),(1041,3285329),(1042,3318091),(1043,106115288629401),(1044,222656742391880),(1045,224306009833544),(1046,136355885244595),(1049,130307833077937),(1050,932333094467477639),(1052,94905289007684416478355482),(1054,4169378540207890579470),(1055,3023183),(1057,3481935),(1058,3514703),(1061,1090000867430719627),(1062,13577871088677286715472),(1065,38688873210443563975000081),(1066,3383639),(1067,3449175),(1069,3514711),(1073,4575211411229903487004),(1075,5030631857608865335332089864077344),(1077,13557522579),(1080,3023201),(1081,792320313167227029267520159773),(1083,517290344743235863483545633632387133505593),(1086,36574175493948582075686982),(1087,1080959577744744497),(1088,3449191),(1089,3481959),(1093,1040445326933483655),(1094,15237560103419437989930),(1095,1080943079768596527),(1097,3481963),(1101,33853944816845430664527916),(1103,36573880323514957748928556),(1105,309520072839564486373655674928),(1106,3088753),(1107,16980344949),(1108,1053937981860438171),(1109,87971601817742),(1111,91277847263391892178780174),(1112,3416435),(1113,316949525762822738587605680170),(1115,76473561182699992212930731),(1118,14161502355),(1120,14020088508102268911676),(1121,2040035),(1122,1445725857318158398),(1125,130870942632534542473625632),(1126,2596457951153642103677663677235248),(1127,132504104632497),(1129,1715941834960388158),(1130,1035945575999725773),(1134,4501514511326464565310),(1135,3383667),(1136,316950433490448338457727828030),(1137,1891582220427837502),(1138,76473708761179823231574216),(1139,1927611017446801470),(1140,1139543212782157992),(1144,864786795631353905),(1146,6862837375892594237487),(1149,102816753819802),(1153,98967926169768),(1161,136353804386393),(1162,8486186887577791701081),(1165,869296994677686418),(1169,1058464123824890010),(1189,1504246261309063238),(1190,1918659564040838266886),(1191,932336942758183047),(1203,133605092835482),(1211,118211661627592),(1217,963883580156223566),(1221,129207784136843),(1225,32340684347767820887670790),(1227,129206509420686),(1232,8892393606303452627088),(1242,13577366650333239574576),(1245,1504264403250921542),(1246,14832836817),(1247,113813011112078),(1248,91276186993368266130579473),(1249,3383655),(1250,2629919),(1251,126451958292585),(1252,316949525762836250486066511904),(1253,86745150216600577596850208),(1254,1117024659184681049),(1255,6420237140058287759494),(1256,932357836364963985),(1257,2596381181641910286021285139103758),(1258,3449209),(1259,3088705),(1260,11843088944889862602766),(1261,3383599),(1262,12416393279),(1263,3088671),(1264,316949224343168706955740381216),(1266,316949224343168704756180254752),(1267,1585315452715278367),(1268,13872496542763753201752),(1269,102815075917978),(1270,101716906614955),(1271,2892063),(1272,1860057023036244030),(1273,968361891486474387),(1274,316949525762822738587605680154),(1275,316949526759190131641443401784),(1276,38690127656611067134984224),(1277,38690127656608867574857760),(1278,316949223900487379383126261798),(1279,3383611),(1280,113643749955256794804297784),(1281,1080990364070625361),(1283,1080950781651853342),(1284,316947410622438425180156444710),(1285,302093943871829718097587798078),(1286,11843088944889862635534),(1287,129207381934287),(1288,968384981230633102),(1289,977397681265098894),(1290,916185046192899905250831196258),(1291,1661898639431942206),(1292,13023977843319485694008),(1293,3547423),(1294,37480722275689318188646444),(1295,37480722275684918531293224),(1297,1058448728514674830),(1298,2596428236360241198103724942508046),(1299,792320314938127972791786790944),(1300,2482463),(1301,8855139778499468304443),(1302,1040449725315760270),(1303,12987016786332369494033),(1304,12482781247),(1305,91277847263391892245962766),(1306,1906742119637174596216205915406350),(1307,911162559004888571988586995760),(1308,8356652372349618029015633177739296),(1309,1094477525801844870),(1310,4206091864026900660242),(1311,9298244509318241714380),(1312,14020088512500382261301),(1313,116560246309013),(1314,91579599102934788543299598),(1315,102816753819818),(1316,139104596893867),(1317,37781330205425513064038426),(1318,1139543212648366288),(1319,1139543212648317130),(1320,968370137823658119),(1321,842269349062525062),(1322,3121505),(1323,968361891486441614),(1324,87421443301462),(1325,720663361889706070),(1326,932341340871843994),(1327,716152614698401838),(1329,96718788228420168709439520),(1330,3514721),(1331,2892097),(1332,1085473625417785504),(1333,2744623),(1334,10589007610744807227424),(1335,968387732895285383),(1336,10537361542),(1337,3416379),(1338,87421711769734),(1339,3099395317540793450536),(1340,1040449725382910154),(1341,129207784038539),(1342,1139531664957218976),(1343,139102114128026),(1344,113810124980367),(1345,13577380161131920089105),(1346,121510599155912),(1347,7933032307878446350474),(1348,13208386729563971436582),(1349,96218006151321),(1350,10671579270),(1351,299616551602750575809202159648),(1352,963857192078991494),(1353,2810143),(1354,1906764406486890646808698917437462),(1355,932332543839166602),(1356,106114617548960),(1357,16980353224),(1358,16643727447),(1359,16644751449),(1360,2892119),(1361,3416445),(1362,932347937941610635),(1363,106114953126063),(1364,6899802946928724983886),(1366,213310893555784),(1367,788217906391629963),(1368,87971601784979),(1369,842261101920067731),(1370,1058470170803527855),(1371,869297544769192109),(1372,12550815883),(1373,102815008776326),(1374,232760535926422353189601148960),(1375,102815008735374),(1376,102816283877533),(1377,788217356300238987),(1378,842269348257251467),(1379,105562713473087),(1380,1062978718233223343),(1381,932341340804694166),(1382,132504104665263),(1384,2596309380213084943215205592334350),(1385,118208238706835),(1386,12987084339227201765408),(1387,3383631),(1388,2892111),(1389,26599282932372098632523790),(1390,2744607),(1391,198094285153421644000561152017),(1392,136350046101534),(1393,2031745),(1394,1572993),(1395,132504104575136),(1396,217903743633626957657296543758),(1397,1139528917117419659),(1398,309519769906939643234810593309),(1399,126456253759655),(1400,9298275992726473170974),(1401,8892371093803075444872),(1402,932347939015483531),(1403,9150670557827942449320),(1404,8486340030308973068315),(1405,16644964481),(1406,132505715417264),(1407,8855414550312466382990),(1408,3481969),(1409,1012721393541556220450100592650),(1411,1135039063399211180),(1412,131955691233424),(1413,109411541598346),(1414,3383659),(1415,136354878636147),(1416,7637672709877576900742),(1417,16980344941),(1418,1040445877024571527),(1419,15089999637986056503336),(1420,792320313167227027617648738321),(1422,133053457793194),(1423,3449203),(1424,716158662750707862),(1425,132506721845357),(1426,12550815903),(1428,9298244509318241452204),(1429,1761394),(1430,623996742093032377854448730280),(1431,87421577412742),(1432,1053957775351300234),(1433,968361341596418201),(1434,968376735967305887),(1435,623986767200290637597386104975),(1436,933974),(1437,15200693644016407478328),(1438,1085485721589465289),(1439,7932816108707785031814),(1440,3416427),(1441,316932297315451575566866841614),(1442,113812742193233),(1443,106113543676046),(1444,8633945522390900760714),(1446,7895922620561037049995),(1447,13356040359),(1448,936862532081139847),(1449,12987016786332369551377),(1450,111830250549877308759097394),(1451,1053944579265749130),(1452,11179276407203336634410),(1453,8633913992245169733770),(1454,1135028616293875868),(1455,8855301946026721869968),(1456,113643749955255696299327544),(1457,1139543212648317098),(1459,133603213615274),(1460,13577380161131920097297),(1461,1139544862318485724),(1462,139102315430088),(1463,983126),(1464,788217355763310730),(1465,1103514963975757970),(1466,118211057238163),(1467,118211057508499),(1468,1117027414004408500),(1469,9150670557827942711496),(1470,120960373448851),(1471,139102986641621),(1472,1139528917117911182),(1473,1139531663749259406),(1474,96218677321870),(1475,14362230873),(1476,788221204657979531),(1477,8633913992245169840270),(1478,1085481323139809415),(1479,134706416214162),(1481,87421443301514),(1482,1085497268072218825),(1483,9002839868169776332948),(1484,134704738697353),(1485,13356510129554792923210),(1486,12550750367),(1487,995414828620832910),(1488,113643749955257344492765209),(1489,8634112159971199967296),(1491,1116998822540869784),(1492,720663361889640587),(1493,139104060383445),(1494,120960843423946),(1495,1053937981860438159),(1496,932333094467453067),(1497,139103993176218),(1498,792729753094414482),(1499,129206576603334),(1500,79167991570447),(1501,95667175546895),(1502,304559849242337851056201089046),(1503,14094540954),(1504,86441406115155582617075737),(1505,37783396492988639521259576),(1506,693282995252667918627511648273),(1507,1859799),(1508,1053963273178300620),(1509,1842029975445053484),(1510,11945893935),(1511,7505387856700126030729720984199195),(1513,4169450606598021529670),(1514,13356005721448725102666),(1515,1121528813870252208),(1516,38688873246482259215908886),(1517,106115221397657),(1518,138542827675707),(1519,132505110650929),(1520,62480206769714182103696266515259326489),(1521,134702725243050),(1522,316939249376847164780711198742),(1523,299615645461891771489036132384),(1524,86441664356061815668711446),(1525,299615645461918801333137440793),(1526,114363102093451),(1527,139103993348301),(1528,716156463458951310),(1529,38688873214956512337248288),(1530,1657386792527921231),(1531,106390194915956985806004256),(1532,1873567821918355518),(1533,8670987639222433071242),(1534,316950433490349248268661424157),(1535,124524082349806706056069180),(1536,869291496649785497),(1537,87421510336545),(1538,114363102478471),(1539,869295894964723857),(1540,4888645085047202400040100240490528),(1541,8486466158589753508040),(1542,13577380161132188786736),(1543,7627107077052457967525339046019156),(1544,13208413754460270772294),(1545,316941063208415568323806494742),(1546,61147003124512628533347499552801423432),(1547,36574286156393677350109216),(1548,517250467903362317216321232516758247145544),(1549,115462278439051),(1550,11806479192865622065184),(1551,1085473625484820633),(1552,132503232192657),(1553,806232304901111955),(1554,12322934004626561294410),(1555,13873000952519625441368),(1556,98416425255046),(1557,1121528814205984976),(1558,86441110967250403264249873),(1559,186368428949510),(1560,132504104468633),(1561,12618523257621661278230),(1562,316949525762822723192563646486),(1563,12953321521),(1565,130870942632534542473691168),(1566,136902151184556),(1567,316949525762836250486066577440),(1569,139102986608851),(1570,9298240006267967611082),(1571,1040428282691272873),(1572,9298240006267967496396),(1573,716152614832693382),(1574,87420973490319),(1575,297137346941367964621597106216),(1576,198463056855046),(1577,113648362087138734342078520),(1578,103674724075314193145274424),(1579,33853797224871843798024232),(1580,129207381909658),(1581,720663361621205127),(1582,936862535503724682),(1583,7674777867757640859783),(1584,37783101318056363772248104),(1585,13577366650333239771215),(1586,139104932823253),(1587,13556752411),(1588,14764564507),(1589,1139547610761756872),(1590,2596428235151315392007591835336736),(1591,6775131975356348764950071230414920),(1592,207997805689110650529914150922),(1593,139103053611165),(1594,200664362090536),(1595,11806208975238779568153),(1596,940873120095352198418110701660),(1597,132504104468625),(1598,132506990485703),(1599,132506990485680),(1600,1085495067505336465),(1601,12550750355),(1602,12322848430735546228806),(1604,1012735900909727103666564030482),(1605,846853145309238579751365017670),(1606,56831271426891515185405812996840218694),(1607,1067481768373346442),(1608,916177787804466874361016139860),(1609,132506923581645),(1610,827043686533885356516693344326),(1611,13355992207350704087117),(1612,2596457951153752725594211803955232),(1613,36573474445595293937795097),(1614,1049465718582927530),(1615,4169360520861242884110),(1616,129207381475467),(1617,134702188298408),(1618,121509659500722),(1619,9003105606939358675099),(1620,788217906391629840),(1621,1053953924913266859),(1622,12550815901),(1623,1139543212648243404),(1624,124524082079557739037982752),(1626,1089992070465749194),(1627,56831271429371022594837737446358745119),(1628,7707632599821125231947614924537913),(1629,129205167038618),(1630,111225898334040836526440525),(1631,9298244509318174605513),(1632,14765211723),(1633,8634067131677480796298),(1634,73148646153821141134328012),(1635,15237587128864620396603),(1636,534854176828936409132123234440),(1637,5131994362031285962788966775636024),(1638,14832697501),(1639,1085473625417711761),(1640,6774587279320842596496235353931846),(1641,1247046469598402444111371717165116898777122416786494671376996752810056),(1642,37782916783059432370339869),(1643,133055068405939),(1644,12618090908207934595091),(1645,1121528814004502732),(1646,1121502421899804825),(1647,34156139297184600427855889),(1648,792320315380849830561017430048),(1649,120960373203091),(1650,1121528814205788361),(1651,28110587807869519404285958),(1652,139103993299117),(1653,139104932823221),(1654,102814740201606),(1656,3911052058430999183366),(1657,96718677547955175890878481),(1658,316949526574718189504146587710),(1659,1139547611365474472),(1660,1121524413810245804),(1661,132506721845329),(1662,16980541549),(1663,16309371107),(1664,15906521293),(1665,510085402036187522577743298694),(1666,114912522731674),(1667,53199119357155448965939336),(1668,139104597450925),(1669,113810124972060),(1670,76171255940846431783010511),(1671,932333094467485841),(1672,8486479672687237652682),(1673,129207180632271),(1674,1089992070465708237),(1675,1058462474557808840),(1676,113809252556943),(1677,134705946730703),(1678,1139547609688015048),(1679,8296213658008971214565050306240526),(1680,569517707961641409315949715604),(1681,34156139324219942154534929),(1683,111064097464474),(1684,6937391252185562137352696987500616),(1685,9335169526511544508630),(1686,14020088512500852293692),(1687,1080985420631179408),(1688,1842034374364004401),(1689,8296297848208471331367217562812448),(1690,936862535235289233),(1691,106113610752145),(1692,133604220297363),(1693,9298244509318241714379),(1694,76171514199766512648708300),(1695,1085495067505270953),(1696,136354006221005),(1697,1117020815256895700),(1698,106114684543133),(1699,1085497268072095913),(1700,1094477525197996179),(1701,16980533461),(1702,76473524262190246962348170),(1703,1801471740275482642),(1704,139104529899677),(1705,13614273638832905256992),(1706,4169450606598625550368),(1707,106390195037557474816819232),(1708,9298244509316631068777),(1709,7261726632733512488302100442046562),(1710,113808983597127),(1712,120960574505107),(1713,109412288162616966606446603),(1714,133605428011155),(1715,139104395952333),(1716,15089981623587278520360),(1717,1080994218402029740),(1718,21270122686145944600103012691809337376),(1719,13023977838920633810992),(1720,316946806048807617726653923345),(1722,113813077770374),(1723,2535600816705830098665558319235104),(1724,1094477524124123270),(1725,139104530170037),(1726,139104530301109),(1727,130870721258093759498108954),(1728,8892375600151817486536),(1729,9335174030111305900217),(1730,1089988771796639923),(1731,14352084835742194417670),(1732,139104596926637),(1733,139104060121269),(1734,12953518129),(1735,106114953126033),(1737,13893197930),(1738,113813077598331),(1739,96768164479022),(1740,16912195613),(1741,16912711773),(1742,14430134386),(1743,136350113390681),(1744,10469253137),(1745,1058448728716075162),(1746,10671579164),(1747,940873120095352194018654511133),(1750,1058448728715903115),(1751,87421309050969),(1752,1842004685268148230),(1753,96718677800160054565314592),(1754,1747432393037717551),(1755,129205167022126),(1756,96718788228419618550841369),(1757,1819489987075645487),(1758,115462278439071),(1760,121510599188622),(1763,12550750365),(1764,12550750236),(1765,1892472),(1766,2039910),(1767,792729753027223687),(1768,1085463728873414798),(1769,129205167055002),(1770,113809185431598),(1771,3894678253593903689401101198688392),(1772,932356186829086859),(1773,932341339932188810),(1774,87421443268750),(1775,1040440927074992270),(1776,1035924132972314758),(1777,896312544523829383),(1778,1085463728604979342),(1779,14564368538),(1780,936862535235526815),(1781,13892722721),(1782,106114214731921),(1783,106115020071065),(1784,106114483224721),(1785,133603213394067),(1786,8117409653533988520083),(1787,16644890713),(1788,1892441),(1789,729113),(1790,932341891634348177),(1791,128108541042822),(1793,87420771639342),(1794,87420771901521),(1795,1892466),(1797,1040448076048335047),(1798,9335092949373081411738),(1799,136905037275306),(1800,85222285787279),(1801,711654505246343185),(1802,968388282986668167),(1803,139102315413658),(1804,1085481323207401670),(1805,13356510129554792923178),(1806,181972664418344),(1807,1089973926577258642),(1810,15975159617400802197518),(1811,119311106113690),(1812,139104933011692),(1814,940873120095352198417707663405),(1815,102816082509963),(1816,113813010727054),(1817,968388282986913931),(1818,968361891486351495),(1819,1053969871657287846),(1820,87971601694859),(1821,129207784562858),(1822,31131758528153741401669642),(1823,111830139842387969665982546),(1824,128646820257835),(1825,15385134060407697850418),(1826,15975159617400802197542),(1827,132504104665261),(1828,1121502421899878560),(1829,1139527267850453146),(1830,2596450515049154563981307109703709),(1831,8929188018557470064786),(1832,116009148244110),(1833,139101778206877),(1834,73147908202978552159813771),(1835,76473561182725832682512568),(1836,1089992620221554834),(1837,1139544310079357082),(1838,1049453076279795854),(1839,16980287642),(1840,1040445877024710791),(1841,842269347921674374),(1842,1049465171377447046),(1843,1035947225669755014),(1844,111830139842387969665982514),(1845,1121528814205796553),(1847,927828394320977935),(1848,111225898279992691517685777),(1849,12886327359),(1850,10603716655),(1851,2596450515049671072808772833632278),(1852,10603733025),(1853,12886196257),(1854,7600896314770914394139),(1855,8855274911783164182555),(1856,106390195055571873393016861),(1857,13577366650333306880080),(1858,11678236735),(1859,2596413376847976002573060135976989),(1860,16979435613),(1861,102815746834566),(1862,788217906391621767),(1863,842269899086971035),(1864,102816149790890),(1865,130304678682797),(1866,12483543103),(1867,87421443252359),(1868,10603733055),(1869,12886196287),(1870,1139547061408858292),(1871,842272098110234792),(1873,8634004052691838460042),(1874,1116978479696125980),(1876,13355929156955920621615),(1877,1053955573241077907),(1878,36574175471425633317494801),(1879,12886425663),(1880,510087820035472765319348699283),(1881,15237433987234829778958),(1882,1139543212648366256),(1883,102816350888050),(1884,8633787863964255625246),(1885,9335133493862879109292),(1886,1761382),(1887,96768768532615),(1888,130304208887976),(1889,132503232192687),(1890,16980476104),(1891,70729023428980979902275750),(1892,111225898316026438285582384),(1893,111225640025577860217970735),(1894,1378133375638200343),(1895,179773641162792),(1896,139104396075228),(1897,1121528814205984944),(1898,139104932954293),(1899,136902151110825),(1900,15237587128865493073982),(1901,139104597450987),(1904,1085484072456257681),(1905,120960373448861),(1906,9298280541963685331113),(1907,129206240559238),(1908,15643415503983788671035),(1909,1040427732398391434),(1910,129206576603278),(1911,936862535503962257),(1913,136349643120727),(1914,1117024664621293736),(1915,106115221545133),(1916,128104850071694),(1917,1080994218401956011),(1918,842274846687944858),(1919,842269347921715334),(1920,14094123101),(1921,1103511113872875695),(1922,13825351761),(1923,16107814993),(1924,918845935957803149),(1925,129758144315435),(1926,85765866643483),(1927,2089234281818527575651939109789706),(1928,113252852031503),(1929,16980353052),(1930,1139545409590984885),(1931,12322888959833657434129),(1932,23575750664013640577925126),(1933,15235178663),(1934,1116998822272540824),(1935,837756402579759239),(1937,933990),(1940,752189109372567687),(1942,1139540461050306720),(1943,136895036776519),(1944,62569401380916734968578186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba4316c2470bf1 0x2c55380b70686 0x3a541de8c831d22 0xc1a364ce851d36) (w 0x19bc4ad8e950cda 0x3a1474d804912ba 0x1d463858754860f 0x91c174808109c2)) (q (w 0x2a9c00583430bf2 0x3a44199806b0632 0xc1c1de8c830782 0x256c14a8ac90cce) (w 0x3a54742866d0cde 0xc1e74d804912ba 0x109c035862d0015 0x11c425f808105d2))) (q (q (w 0x1d544508ad71016 0x8d445186a90686 0xbac1868313010a 0x25743a287770ee2) (w 0xc1c1818e9b0092 0x320c1de89551d0a 0x3a12042ce950782 0x2160428e951d22)) (q (w 0xba4583861b099d 0x121c058884b0bf2 0xef41e086c90686 0xc341898427046a) (w 0x3a5474d80491d0a 0x3a143a280851d22 0x11c42d740859d2a 0xb9405b8e8a890f)))) (q (q (q (w 0x13867428e9515ea 0x25740f587770c29 0xc6417583070092 0x3a6c74a81df1d0a) (w 0x7ac2dd87f28c2b 0x77c183804912ba 0x24847428e9b1d2a 0x3a52270c4e10c2a)) (q (w 0x5e43ce46159b8e 0x1c344b0417982f6 0x16ec0d985008c37 0x13844aa86151242) (w 0x77c0f5808512b6 0x3a6c024895d1d2a 0x3bbc47940858606 0x11c44aa84d709d6))) (q (q (w 0x299432d85010bce 0x230446888d9161a 0x7ac3bb87750ee2 0x3a6c024895d03be) (w 0x256c13a83070606 0x3a1474a8085052a 0xc0e660865a8367 0x13863ba88d1161a)) (q (w 0x255c2d6812d1865 0x2c0432d862508e2 0xbf442a8b0d11be 0x17a4691886910de) (w 0x243427584e11bf6 0x87410d819511e6 0x6cc2d885bb1242 0x7ac3bb87750ee2))))) (q (q (q (q (w 0x3a6c024895d03be 0xa544ad8275060e 0x24d47428e95010a 0x4ae095879c810b) (w 0x306a0d9c1950b55 0x28c17442fd8912 0x1386698882a860f 0x29da30ac2331d75)) (q (w 0x35ac38346258dd6 0xda4316c6ef1d3a 0x1bae21b84ce8d93 0x3c023bbc2f711dd) (w 0x234c69647f38a0a 0x24e23ffc77b0e6e 0x1094646480b884a 0x22462418c0a9097))) (q (q (w 0xd2e1a5811f172d 0x1d041408b591465 0x11c404089511147 0x3f42d781e912b6) (w 0x6645e6836d0206 0x254401988a281fb 0x16bc4ad808108e2 0x3f4083810f03d2)) (q (w 0x25241a582350332 0x1b472740fd8a7a 0x2e740cf829f0012 0x172c29e822101fa) (w 0x1c2438685890eca 0x1a0c34686af0e6a 0x2b3420287630cda 0xc8419582eb08ce)))) (q (q (q (w 0xc842338cf70806 0x1d041da40fd8806 0x119e01989508697 0x3f2451cd8301f9) (w 0x1cc468448d3987a 0x234c19080fd0d6e 0x1cf44b540fd9146 0x39044a847318e7e)) (q (w 0x234e3c287a69147 0xb9248bc78513f5 0x24ee00280270542 0x250e486812d12ad) (w 0x29ac25f49af926a 0x11c432d49e385a2 0x39143ea4a058cda 0x298607c86ca9443))) (q (q (w 0x28d2535c4f70d75 0x1df47744a358bba 0x85c2034aab8066 0x27d601989f4959f) (w 0x78a345c2910d15 0xbd41fe4af5804a 0xbcc04489d2960b 0x223c478897c93a7)) (q (w 0x23c6519895a911f 0x101a583c66f1d51 0x29c6e84b1b8632 0x2d2e21284c0964f) (w 0x2d66341832b0d71 0x20a25b2c24105cd 0xdec63b4b918b66 0xf661ec8b16972f)))))) (q (q (q (q (q (w 0x32f258bc2951b8d 0x16cc4154ba589c6 0x12243354bcd8b6e 0x2fde2bd8bf697a3) (w 0xf425c8c5b71721 0x4c11f43d184be 0x2a009c2cd05a2 0x65462c418d831a)) (q (w 0x1e5c3ee80129837 0x1f7628286c48027 0x2c52619c51f16f9 0x29c0f24c39814a) (w 0x287624e8a1c9883 0x233262cc8930cb1 0x15ec63048cd8e72 0x3a5c0054c778aea))) (q (q (w 0x323605b8b5a990f 0x2ea2659c1691809 0x120c6024ba9830e 0x33be24284d0997b) (w 0x6043c74cf7813e 0x19f63e8867c9a4b 0x1cec3378c591555 0x357e6bf87d49557)) (q (w 0x175e2eb81fb187d 0x19a2591c6211645 0x181a61fc68508fe 0xd845664d6b896e) (w 0x35fe31e8eb49ae7 0x37fa270c4e309c1 0x14a43794d83804e 0x36a637a87649b23)))) (q (q (q (w 0x34be4df8d2f09a1 0x18da407c783101d 0x36ae304860d089e 0x1ae457e84af0835) (w 0x370e1958a6a9b7f 0x1012692c17f1a49 0xa044594dc5870a 0x364436548b38066)) (q (w 0x1b943634d918d8e 0x37fe43c822d0be2 0x3806049808f0f35 0x36fa704c6830d71) (w 0x28a41684dbf8a7a 0x29ec0348e309453 0x217c2c14e218cd6 0x1a4466d45838826))) (q (q (w 0x3b82348c6b90d76 0x1a46348885f89f2 0x2e5266dcc7f1d89 0x16c43b24e2389f6) (w 0x1c9c29686f09c57 0x31d4340452d8e46 0x31d624986808de3 0x390631d84fb0d75)) (q (w 0x1972722c471099d 0x393e2f78bf91682 0x331a736c2f507d1 0x137c4aa4cc78066) (w 0x64614981909d17 0x179c2b784df1319 0x18f45354ea18bca 0x3ad651d895e9d4f))))) (q (q (q (q (w 0x60e3ca87c10305 0x36ea3e0c73913f1 0x2dc1734ebb8f36 0x8d4320895c9dbb) (w 0x3b8632086ba9dbf 0x133a774c2f311e5 0x2ed44a44eef883a 0x3bc617f83fe976b)) (q (w 0x39a1f3c69907cd 0xf7c49346998086 0xc1e14a83069e43 0xba2191c3230d21) (w 0x15bc4824691816e 0x355a750cea10bca 0x355a792c9330192 0x3c942dd89b900e6))) (q (q (w 0x18e44ae4d579d42 0x11b40234ea192b2 0x23e426e890088db 0x2144b147058e0a) (w 0x13ac2b789b0810b 0x257a792c5e70bca 0x1ce44b14f278686 0x3cce2b8890e9e57)) (q (w 0x13dc32083290d75 0xa2c18782e49e6b 0x3c467888934861f 0x74a297c52f1219) (w 0xbd44e44f37812e 0x345e68b86649e73 0x1eea79dca170d55 0x1e7a79ec1350f26)))) (q (q (q (w 0x2ae414f4f3f87b6 0x3ba41fe4ab9877a 0x3d0e3108cfa9e83 0x323e0368661191d) (w 0x1402606c2f51819 0x1402438cc0d10e2 0x26ca6b7c4dd1ade 0x289a7a2c92f07be)) (q (w 0x225a7a3c50114ce 0x20a46dd4f498f1e 0x16e42da882a9e97 0xdcc176879f1e9b) (w 0xf6c3cb4f4f86f2 0x1d343a48a8e9ea3 0x3d4e03c81c28e93 0x3d161fd8a271e89))) (q (q (w 0x7027aac3d91799 0x1eec09a4f57823a 0x1eee3418cda826b 0x29aa753c3291d4d) (w 0x3ce27acc3290c86 0x21544254f398f16 0xd0c1df484b95ae 0x3d7602a879a9eb7)) (q (w 0x3d7e4c3866f1311 0x3932568c3eb15a1 0x2002726c78d040a 0x345a1c0c3810f36) (w 0x18da68bc41b0d12 0x141c410463798a2 0x3d8e0f889249ec3 0x1cc44b787411351))))))) (q (q (q (q (q (q (w 0x256c3a089509353 0x25c43a089aa9ecb 0x7c40fc88ec9ecf 0x3dae11986ee9ed3) (w 0x25aa3bbc7771281 0x1ce44b94f6d8e76 0x1d044ad4f6f8e82 0x25b414089a69ee3)) (q (w 0x2f6e4138bda9ee7 0x3dd649f8739128d 0x3dde1188233065d 0x23ba7bcc21f199d) (w 0x25b2709cf691c26 0x77c23348f591ea 0x3dee74282151ed3 0x3df64a8873b12c5))) (q (q (w 0x26de39f873b136d 0x26dc4b9873712dd 0x9d43368a2492df 0x2464104897c936f) (w 0x7ec0fa890e944b 0x7ec104890a9eff 0x7d40f889089f03 0x3e163418d469f07)) (q (w 0x26327c3c425133d 0x23aa7c4c9110afe 0x3e2426f89050afe 0x5427c5c5e50bce) (w 0x2b3a0a8ca1b0f72 0x15fc4dc4f8d863e 0x16ec4994f8f923a 0x249c2dd898e9f23)))) (q (q (q (w 0x26cc2dd892e9f27 0x24742b8899a9f2b 0x3e467c889b8923b 0x27327cbc21d0811) (w 0x17942f38f8909ba 0x7e4103890a939b 0x23bc0fa88ea9217 0x3d7c4c7490b9216)) (q (w 0x3e66129823e9ebf 0x3db218fc31f0815 0x8746674f6d9ede 0x3e6e10e8c7a999f) (w 0x16627cec42515d1 0x8cc1be4f9f8a62 0xa6e341829a86fb 0x31127cec0971f39))) (q (q (w 0x3e862d585af0db6 0x3db67b78f6d1359 0x3b8c1df8e5f1b09 0x27ea6c2c1950b96) (w 0x8746f84e5f89ba 0x3e8e20c859a9edf 0x169a7d2c4dd1f29 0x25c64f4fa78326)) (q (w 0x21a426f8eb29f53 0x3eae14c866a9d67 0x1bba59dc9f11675 0x188c59d4d899b12) (w 0x3ebe31e8b289f5b 0x22fc27184e71f3d 0x27c448b89f91416 0x37bc11a4f9f8c46))))) (q (q (q (q (w 0x3ece15f832e9f63 0xd6a7dac21b0815 0x285c7384fb784be 0x188c5414a1785ee) (w 0x39c63118f3a9507 0x23fc480866f1d91 0xbdc6b84f3b920e 0x24b42f78a149f73)) (q (w 0x5dc57c817d1262 0x285652282d09263 0x106423f8c451969 0x1640788182948b) (w 0x1cc2dd80c89f77 0x24642b889949f7b 0x23b4275892e9233 0x135c26987049f7f))) (q (q (w 0x24242b889289f83 0x38e604e8e389253 0x7a27e1c007017d 0xb042584fc5815e) (w 0x12c6161888e8583 0xeca447cf7b1ce5 0xcc1da43b38066 0xec601983b0876b)) (q (w 0xd2a519c0331465 0x17645a5434b8066 0x3dee07e837c9697 0x2b25d4c20f1751) (w 0x1e2c51340ad820e 0x2e963be8ba4944f 0x201a2eac5d517ed 0x1e0c76448078efe)))) (q (q (q (w 0x2c661f58b1897ef 0x369a541c7831505 0x1d044594da78e76 0x274e0fb89d29167) (w 0x27921dbc033076d 0xd474249e58f0a 0x23c601988f0806b 0x175a6b8c7891ae1)) (q (w 0x1e347a345d78f1a 0x17762ee8e769d93 0x3c926afc0331abd 0x16841e04e778ba6) (w 0x3a1e0198e869e4b 0x347a3e0c77f0f81 0x174c6ab45db8bb6 0x5460f981508ba7))) (q (q (w 0x212a0f9ceed1ab5 0x85452b45d98bb2 0x295e0248e9a9097 0x289a68fc1051c21) (w 0x1e142ea4a2787d6 0x355e3c48d6e8bab 0x77a606c78b1819 0x1df44664035806a)) (q (w 0x175e1f685d6919b 0x3b22438c78b10e1 0xfcc2ee4d6f87d6 0x29166498a448bbb) (w 0x12fa708c73d1c9d 0x137c5a54e4f89be 0x14dc20c8cc29d93 0x3c52661cb310a42)))))) (q (q (q (q (q (w 0x2a6c78ac7651ace 0x3f1e15b829e9e8f 0x265a405c80b1279 0x4b45f44fc9883a) (w 0x3dcc17b88fe9f97 0x19c2d34f738502 0x2fdc45289e89f9b 0x353e0018d4e914b)) (q (w 0x266a7e7c10d0015 0x1cdc4d9499b8ade 0x267c17b88fc9fa3 0x26b62f789ac91fb) (w 0x19a633482d909a1 0x1692630cc6110ed 0x5f41d94fd38a36 0x33f667e8bf69fab))) (q (q (w 0x25b2763cec705c1 0x15bc4ca4fd78e7e 0x7e45a949959362 0x188c5b48f3a9fb3) (w 0x3cee54681e496d3 0x2f9a7edc4dd1695 0x3e0449b4fdd86f6 0x135c7774f819efe)) (q (w 0x2ace1098ab29ddf 0x4327efc0a717e1 0x31140864fe18906 0x64c6934fe38906) (w 0x10ce2198e4a9fcb 0x304a725c18913d5 0x16bc2d585050b62 0x354e6a986aa9827)))) (q (q (q (w 0x24da7f3c48317f5 0xa5c5e84f639ec6 0x3fa610c81bc97a3 0x3d8c10281fb123d) (w 0x3fae2e585a89ec7 0x3d7611680111eb9 0x2c627f6c3c70f3d 0x386a462c3eb118a)) (q (w 0xde47784e1b84ea 0x2396472841a9de3 0x23927f7c37d0535 0x39527f8c41909de) (w 0x32627f9c0090912 0xd943b24c998dc2 0x2b0c565848a9feb 0x117423081709587))) (q (q (w 0x3fe60b484cc9fef 0x3fee4c085bb1249 0x1e4251ec2a71479 0x263a035c06b00c6) (w 0x14347b04ffd8e76 0x33de27b8cf69ec3 0x3ffe2418d05176d 0x265c5fd84410bf1)) (q (w 0x3a7a800c0050906 0x400e17382e904d2 0xf0a802c19d1f89 0x68c72a50078526) (w 0xb944a44e558012 0x35860cc8d60a013 0x402e20c84a51969 0x120624081a30b55))))) (q (q (q (q (w 0x40362428bed0b55 0x403e51382f513b1 0x3952808c51d16f9 0x43462e5013890a) (w 0x40560cf89ea98bb 0x317a62dc14318b5 0x20744394c5f816a 0x32860ce8ca0a02f)) (q (w 0x39407582bd00fd 0x40661ef88c0857b 0x256c490883912a1 0x406e337865a9073) (w 0x2d6c150822f169d 0x406680c895c969f 0x2c7280ec2931bc1 0x29ec0f2501f8e12))) (q (q (w 0x408605a81e894f7 0x11044cb50238286 0x5cc1b38122a04b 0x12ac332502782da) (w 0x40ae0a786b8a053 0x40b64aa8c2d11e5 0x40be4aa808b11e5 0x3382818c26f0469)) (q (w 0x50c6144ce18066 0x23475985e6a067 0x32e2759c04b09be 0x2fe44fc85d71546) (w 0x29b46164cb98096 0x2502536c04b09be 0xc747204eb99d72 0x40de3418c7ea06b)))) (q (q (q (w 0xfe281cc3730f2d 0x7c449a503b85ea 0x53e0a786b6a07b 0x2c6a81fcded0469) (w 0x28ac4be5041843a 0x289626e8a249457 0x263a821c3251c91 0xfac5824f219e42)) (q (w 0x3a7e1a18e9e960b 0x35e27d7c22f1f5d 0x3a7c1df50458322 0x8447254e9f8782) (w 0x6440c69044a08f 0x6462f68bfa831b 0x2fc2822c2eb1d21 0x41141ff4bf1827a))) (q (q (w 0x412613a83c0a08b 0x1ad2825c6831d89 0x2714582504d8c82 0x278602589e0a09f) (w 0x74a0e7c04b039d 0x12c2a641d38096 0x17a602585e88a9b 0x7422f2c04b0bc9)) (q (w 0x12c0e641d18096 0x75602581d4839b 0x179a517c04b145d 0x12c2f145e78096) (w 0x154602585508bc7 0x153a2a9c04b0aa5 0x12c51c454f8096 0x12fe02584be9473)))))))) (q (q (q (q (q (q (q (w 0x130a260c04b0981 0x12c3e744c38096 0x2bb60258aec8f9f 0x2af24fcc04b13f1) (w 0x12c5a94abd8096 0x2f0e0258bc296a7 0x2faa5f4c04b17d1 0x12c4f84beb8096)) (q (w 0x27de02589f693e3 0x238a3eac04b0fa9 0x12c5fc48e38096 0x239e02588e697f3) (w 0x32523bcc04b0ef1 0x12c6374c958096 0x32260258c8898df 0x322a1dbc04b076d))) (q (q (w 0x12c61a4c8b8096 0x32160258c84986b 0x334266ac04b19a9 0x12c6634cd18096) (w 0x326e0258c9a998f 0x34a2691c04b1a45 0x12c1f44d298096 0x27ee02589fa87d3)) (q (w 0x33d2504c04b1411 0x12c60b4cf58096 0x279602589e4982f 0x3b62756c04b1d59) (w 0x12c7434ed98096 0x1e9e02587a69d0f 0x278a505c04b1415 0x12c47049e38096)))) (q (q (q (w 0x1ffe02587fe91c3 0x27d26b8c04b1ae1 0x12c48b49f58096 0x234e02588d2922f) (w 0x22ca555c04b1555 0x12c46648b38096 0x39b60258e6c919b 0x38424e4c04b1391)) (q (w 0x12c3e04e118096 0x28860258a208f83 0x274a6afc04b1abd 0x12c7c549d38096) (w 0x273602589cc9f17 0x542726c04b1c99 0x12c79c41518096 0x3e7e0258f9e9e73))) (q (q (w 0x3ee250ac04b1429 0x12c7d64fb98096 0x285e0258a169f5b 0x3f2a727c04b1c9d) (w 0x12c7404fcb8096 0x2cee0258b3a9d03 0x354a5fec04b17f9 0x12c64c4d538096)) (q (w 0x231602588c49933 0x35b272fc04b1cbd 0x12c7384d6d8096 0x2a560258a949ce3) (w 0x304a79bc04b1e6d 0x12c7ec4c138096 0x12e0258cca9fb3 0x1542665c0270499))))) (q (q (q (q (w 0xc6c4a4505190b6 0x4156384895ea0a7 0x11ba82bca930aa5 0xb92237c029003a) (w 0x2c726c1c2e11b06 0x100a82cc403070a 0x416482dc28b187a 0x417604581d2a0b3)) (q (w 0x29e282fc08903a5 0x15f44154a7988f6 0x27140e845778aee 0x179c24e86a88afb) (w 0x138e27188691142 0x1302830c22301c5 0x40c0e25063812e 0x41960be81d0838b))) (q (q (w 0x1e72833c1270f39 0x179c25f8bcd00b6 0x28a651481d2a0d3 0x41ae3e388690bd1) (w 0x2082836cf3709ba 0xb32410c52701f2 0x954154506f84aa 0xb440788059002e)) (q (w 0x1fbc0e981d105a6 0x179a154c3551436 0x83c0f1507195b2 0x307433f41898312) (w 0x41bc009467f8502 0xffc15483fca0df 0x26f40ba42a9903a 0x26f40765073837e)))) (q (q (q (w 0x37c0e3507582da 0x66e0cd8daca0ef 0x3b26d6cba91725 0x58e03d81bf02c6) (w 0x1db43e489d518a5 0x3ce61f58f3898a7 0x111283cc281076d 0x2b6426044458e26)) (q (w 0x78a83dc4dd0bd2 0x11745db507d842a 0xbdc4e0446388c6 0x16aa4e0c1c91cea) (w 0x684751507f833e 0x179c56c8e4e9d47 0x420e3b8908189be 0x31aa0ead05703a9))) (q (q (w 0x26aa27cc4fb09f2 0xc5c4a450578bde 0x3d267a48680a10b 0x742843ce510a41) (w 0xb02844c8471436 0x422e26880e700c2 0xa8400280b10369 0x140da508d853a)) (q (w 0x25220dac29f175e 0x291c58e508f85c2 0x1cd43208d3ea123 0xe1c39a4d3f8c82) (w 0x42562378b8ca127 0x7160c781c50b51 0xd1a84bc2e91291 0x1b472a43479fea)))))) (q (q (q (q (q (w 0x14bc4a95099853e 0x25642f7895aa137 0x73a84fc6c5213b 0x14140bb854f1526) (w 0x42862528d010b56 0x428e34686831791 0x30b2761cec31291 0x12fa56ec4bf15ba)) (q (w 0x18fc35d5089a112 0xa7684c829ca14b 0x742658c9f11961 0x23c44a850998112) (w 0x42a657287cea14f 0x1de464187eb214d 0x2bc05a89490016 0x2b940408ac70172))) (q (q (w 0x1d7c69f4ac785d6 0x34fa855c2350fb6 0x2e3411a841b0dfa 0x134424290ab0016) (w 0x26a2855c70d11aa 0x190435d8ac7163a 0x42ac05c81b5046a 0x1a0c385870d0e12)) (q (w 0x106c54d8d608c83 0x32c479989f89ac3 0x16c456381e503d6 0x3abc4ab82a11352) (w 0xdbc1c388fb0eca 0x18fc35d873505d6 0x2b9400581991ac2 0x1c2c38688d50e12)))) (q (q (q (w 0x2b1e32086ff0d06 0x18d2677c0af19dd 0x190437f8ac707de 0x3394635464199de) (w 0x319654d8c64958f 0x339638688d50836 0x30d2677cd3f0469 0x254458f8b411262)) (q (w 0x33244718bf9135e 0x71458e82251352 0x9ac03e8e7b036a 0x2c11a8f35062e) (w 0x2b9480687650e52 0x1a0c38688d50e12 0x1aec34789351d36 0x7143af8cee838b))) (q (q (w 0x168408841c58d1e 0x26a485441118b3a 0x444268886b0102 0x2fb424285ae8223) (w 0x3e04088800b0a42 0xe1c3b289af0186 0x1bfc39a836106ce 0x105c31f9095038a)) (q (w 0x190474d893519ca 0x2354563868f0d06 0x44638587090e1a 0x5a437e84f30c69) (w 0x7164aa81118222 0x41121c3c5b10bcd 0x2c043bc4635852a 0x24c621186068c83))))) (q (q (q (q (w 0x15ce2b9812d0a9d 0x1de46588b01146d 0x28de42d85529353 0x1ae2563ce4317f1) (w 0xc6c7484bed89ee 0x30ec3ea4ce5852a 0x28c01d80ea9877 0x1ccc1b4839299df)) (q (w 0x34fe31e86ba8e67 0x2c721c119037d 0xa7c5d78b4c9e67 0xa2c1868e90975f) (w 0x42560148442a08b 0x1de2854c3850805 0x27c45ff50ab9126 0x1df639c866f0efa))) (q (q (w 0xbd451380971419 0xb9466582e0941b 0x2ffe013824e85c3 0x1344269847b1c15) (w 0x13ac2f34ccb89e2 0x424415d8e9c9c17 0x42be26e85e8a15b 0x42c6344847f1591)) (q (w 0x1aa2859c2470d21 0x3a262758e0b1d12 0x18b285ac5031bd1 0xa2c37783650f8a) (w 0x8cc37f86ee8f8b 0x1aec264861ea16f 0x2f8c3b144c985ce 0x42ee14a8b62a173)))) (q (q (q (w 0x425262bc25d18ad 0x34fc173861f08b6 0x306a84ac63d0486 0xb6c2694c1b999a) (w 0x2a426950bd8c3e 0x23ec34188a8a17f 0x1aea454cd8b148e 0x1ce44f84d8b90be)) (q (w 0x2574618890ca183 0x82c275820712a6 0x17940f58deb11e6 0x3b2c4a44c318bc6) (w 0xaec748866d12a6 0x1bbc6c487631cae 0x1c8439386df06de 0x21bc4368b0113aa))) (q (q (w 0x3c126f5c95d0c46 0x1e246f585e31862 0x2040e84deb92ba 0x222c2208e8509aa) (w 0x5dc2d0800b126a 0x395e1e08c83173a 0x25740bb8af31ffd 0x3b644e081d112b6)) (q (w 0x21d443487ef1436 0x23cc49a8e850bce 0x20468c801d016a 0x135400584d7137a) (w 0x25242d8886b099a 0x22fc6fc87209e0b 0x257c57189611db2 0x1c3c385875512b6))))))) (q (q (q (q (q (q (w 0x39cc01a8402a187 0x92430f86212186 0x17ac3b1800712c6 0x8bc15b82bb0692) (w 0xefc2fd829f0466 0x1c3c38585a10906 0x430e0fc89348bd7 0x346405a90c591e6)) (q (w 0x21ac26a8f050016 0x2b8c4af90130bd6 0x17ae13a870b0e1e 0xb4c16a8f7311e9) (w 0x3c16247847691eb 0x154008827d1299 0x1f3461a81d10696 0xcc5fc8a7311ce))) (q (q (w 0x15ac2b6882a80ab 0x29ce0458adc8697 0x25843c18b6112b1 0x204c45f8be095bb) (w 0x147428d834896c3 0x179436086108a37 0x1dc439e8571095a 0x9343a88962895b)) (q (w 0x2d6c75f822f1492 0x184636f8b570542 0x233439a8e111d41 0x1d8c4b187550efe) (w 0x387c26b82eb1066 0x41c256840d1d7e 0x2cd465289571852 0x2e4c4868dc10c22)))) (q (q (q (w 0x257c56180b9024a 0x11c40f585b10dbe 0x122c13a895b0b42 0x21a2256c4a300da) (w 0x2574705866f111a 0x2a426388f30d72 0x258c083877f03d2 0xaec15b8a490692)) (q (w 0xa8c14f83bf0466 0x7ac2d886df095a 0x256c39e85a108e2 0x1b4245827512be) (w 0x3b6443442a38946 0x794033848b1862 0x395a256c95b1ed2 0x3b6423387130bd6))) (q (q (w 0x1c3c4af84cb0172 0x179443a8a1b10d2 0x37e42d8870b15c6 0xb42f583c08c23) (w 0x1c4c2d083bf1852 0xcc4a884a30916 0xa8c613861e8bd7 0x168477f8e570056)) (q (w 0x122c38785fb12c2 0x275443a8a1b0946 0x244c57185e510da 0x16c4389870b1726) (w 0x110477f42a383d6 0xcc4a885eb0546 0x16840f484a30916 0x7ac48989f88547))))) (q (q (q (q (w 0x7a40f282a31726 0x2b8c38985a10b62 0x257c4ad873d0e16 0x244c25642a38e1e) (w 0x16842d881db1726 0x257c389870b15c6 0x1842256c4a30e1e 0xa8c25681e303d6)) (q (w 0x256c25185a10916 0x28c4717888e8547 0x8546fc895313f2 0x7a40f287a303d6) (w 0x256c39e82a300ce 0x257c38985a10b62 0xa8e3858ae30e1e 0x288c6d1802b1851))) (q (q (w 0xab61568c568947 0x12b620389ed0809 0x19846a688331d7d 0x10944aa84d309aa) (w 0x179443488550aa2 0x2b8c3b187650b62 0x1c3c38486d112b2 0x4941a184ad03d6)) (q (w 0x942b8802d0782 0xefc81989571852 0x36222f5cb93121a 0x18461198baf1ae6) (w 0x184425186831eed 0xd245c784030ec6 0xf042f590331c3e 0x1e8a2f5c3bf020e)))) (q (q (q (w 0xf042f5806d1422 0x17ae10a821703b6 0xa641998e6912b5 0x1d5439b83c1077e) (w 0x1c443868b3912b2 0x18463d185470e26 0x2ebc5988d732169 0x2552360cbbf0466)) (q (w 0x128c24189491d66 0x11c42e884170d82 0x14142d78bbf02ce 0x40cc2b289570a9e) (w 0x76c09281070692 0x184442a821711e6 0x37ec740886911be 0x16ec3bf81eb121a))) (q (q (w 0x17ac4b182111242 0x41e1e083bf042a 0x19d439085230c49 0x196c2ff85d10cee) (w 0x1dfc4ad865d02ce 0x9d4241847112c6 0x13546ca84a10782 0x141420e895509a6)) (q (w 0x15442128423178a 0x2ce44ac89610a9e 0x41c35f870f0e12 0x1efc42a8b0d13aa) (w 0x3a0443a886910da 0x4942f589630efe 0x85c47981db03d6 0x24346fd82111242)))))) (q (q (q (q (q (w 0x3f44b14107842a 0x76e3bf8ae312ba 0x17ae6fd85e5145e 0x398a2ffc1f911e5) (w 0x2b2a308c1430282 0x38c2312cabb1dfe 0x3be419846c18546 0x15c42f443318d66)) (q (w 0x17bc32e889514ca 0x255c0f5895f0e7a 0x256457284d7121a 0x1efe18b8e9e8ea3) (w 0x426c3df8ead12b9 0x25643a8870912c2 0x41c4ad83311c6e 0x11c44868acb0946))) (q (q (w 0x79407088f309aa 0x265c5ad43318172 0x1a4415b82750662 0x4ec0168ebf081a) (w 0x2e4565894f0286 0x67c7984331800a 0xac01684d50172 0x103619880050172)) (q (w 0xed42a6873f170d 0x2db44ff88550a0a 0xf2410089631026 0x255c57289531496) (w 0x1b3c36c836c8ea3 0x2c242d29087023e 0x85455384011a5e 0x38447987510636)))) (q (q (q (w 0x26fc490841d087e 0x120c0c589971dda 0x288c13a82eb12a2 0x5dc003869105ce) (w 0x10340f381eb0662 0xbc4cb46d98172 0x1e9a36cc0b90db2 0x1d9a3a8c77f0b76)) (q (w 0x2d6c5c1893b1066 0x1d444b147bf800a 0x135c0c589210f7e 0xbc26a8de90b42) (w 0x25445ad8f650066 0x79c0f58331000a 0x67c36c80b9081a 0x377c6f043318662))) (q (q (w 0x1b45a7440d8172 0x2e426984d1081a 0x2d3c0348d048db3 0x2e422d840d098a) (w 0x1b6619886250db2 0x2a343ed86c10499 0xa840058b5b045e 0x2e436c84d500da)) (q (w 0x1f6a312c3310c4a 0x3784242800b0546 0x2e436c84d50c4a 0x10344cb42a38662) (w 0x103615183310172 0xa8c2068297165d 0xa8c05c80c70662 0xa8e18b8b64852f))))) (q (q (q (q (w 0x239a198cd7d12bd 0x1896212840da0a2 0x2cc2360c73d12b5 0x1b666a482950a3e) (w 0x76e572878903b5 0x16bc2d58537210d 0x25442388081033e 0x2b5c663894b1696)) (q (w 0x1efe21285470d7e 0x368c00b8a8912b5 0x3bc08785530266 0x2cc52f88571102) (w 0x2e4c4a58abf1082 0x41fc717850508e2 0x724161819f02ce 0xa5c4aa8425121a))) (q (q (w 0x9642f78cd08267 0x239c1828881108a 0x3abc39f820111c6 0x1ef4443813312a2) (w 0x16c42dc8f4d0826 0x1efc409886915aa 0x24844a988f309be 0x109410682150426)) (q (w 0x15b42b78959121a 0x25546fc8dfb0ad6 0x4ce0f581db052e 0x254476c8dd312b5) (w 0x67c6e94259998e 0x20ac3718c168f7b 0x11d430f879d0c42 0x107420f82dd08e6)))) (q (q (q (w 0x2042a683c31c9e 0x3bc7288505021e 0x256c66185fb1662 0x38bc12c80870f7a) (w 0x1afc6638951033e 0x258442a8ad70a8e 0x21a43df89590e16 0x137c0f581330bd2)) (q (w 0x21e14b895503b6 0xcc4398cc71025 0x3a8c66142599242 0x67c55f8e2f0946) (w 0x254c84d82588787 0x38240ce82a084b3 0x135c0f48b83164e 0x258c2d8895d05d6))) (q (q (w 0x397c72689fb024a 0x25643128bfd13f2 0x3abc39f82590e16 0x254c49083c312a2) (w 0x84c10b80a7041e 0x7ac099808711e6 0x1afc0ed829712aa 0x397c4ae40878a8e)) (q (w 0x7fc75f8dfb063a 0x2e4c490800b121a 0x38e40f388ab020a 0xa5c4aa80a71882) (w 0x3cea099cf6903b6 0x9665588e8d14be 0x3da4239c1db13f5 0x1cfc09988f309be))))))))) (q (q (q (q (q (q (q (q (w 0x128e14b8955010e 0x2ac47468a5f1155 0x81c101890d1242 0x96448647bd8586) (w 0x23cc3de84a31bf6 0x1cfc04382c30266 0x128e53a81e284b3 0x78c52f8c291d61)) (q (w 0xb0c55d81e5155e 0x9644a88087052e 0x21c05983c2810f 0x25442a386bf052e) (w 0x66452f408784b2 0x296c09e8e8d03ce 0x23ca12cc9570586 0x7fc2f484df0266))) (q (q (w 0x37ec0ed829712aa 0x297a099c259121a 0x9660f281e30282 0x1cfc66388690265) (w 0x29d455d892112a2 0x255c0ed82c304b2 0x2cc71a4133810e 0x4ce04389570266)) (q (w 0x24344a983c9172d 0x9660198213042e 0x21cc17c82ff1ad1 0x243410a89530402) (w 0x27ec2f38dfb1e9a 0x175412c88f309be 0x1cfc663881310d2 0x9660f581db0066)))) (q (q (q (w 0x25542ef896106ae 0x50c0f48133052e 0x3694059808712ae 0x255c059814303d2) (w 0x17bc70d4357810e 0x256c1e087630e7a 0x331c4b189512176 0x21a436f8755161a)) (q (w 0x137c4ae85e913ca 0x426c4798dfb1d5a 0x8441078a75121a 0x2f1c35f81db041a) (w 0x1c4c4ac85df12c2 0xa5c4aa808712ae 0xf0e1ab813303d6 0x1d562d8851d02cd))) (q (q (w 0x2b5c727847116e9 0x23cc3aa85e710d2 0x7a40408e03014e 0x2aec71786110016) (w 0xf0c490825912a2 0x258409981eb06ae 0xb0c04389570bbe 0x21e0ed829712aa)) (q (w 0x257c00481970db1 0x1fa099c087052e 0x192c0738189082a 0x2c12080210056) (w 0xc7414982e70d76 0x23cc4ae830f164e 0x135c70184df09ba 0x1c3c14b89550586))))) (q (q (q (q (w 0x4cc043895f0e12 0x2b145b88abe84b3 0x1ef465441338266 0x4cc0928bd903d6) (w 0x2a7c0ed8259033e 0x256421287110e12 0xa5c4aa895f0e1e 0x2432099c0871672)) (q (w 0x2a2c12cc92103fe 0x2d2c0f580811156 0x216442181db17b2 0x1c443848a9f0aa2) (w 0x257c3878959084a 0x21c59c829712aa 0x257418e8e08861f 0x135c26f84dd11e6))) (q (q (w 0x3d9439d8963061e 0x76c14b89550c4a 0x2a7c38789591672 0x21c4af87110e12) (w 0xc3e09989510066 0x1aec5b08237035d 0xc74486895305ce 0x25740f58213042e)) (q (w 0x137c26e81e711e6 0x258416184d71c06 0x10943888709153e 0x25544af870f12b2) (w 0xcc0438b39052e 0xc3c092813312a2 0x248480b8874835f 0x83c2f489532136)))) (q (q (q (w 0x3f7c0f381eb042e 0x1c2454f81db014e 0xcc043895f0e22 0xc3c092813312a2) (w 0x322441d40a7835e 0x15342088509192a 0x1d0456b88550bb2 0x10942f489fb10d2)) (q (w 0x2cc53a43578066 0x80c0f181e71242 0x29c479835703d6 0x25441878125035e) (w 0x1c244ac8a9f0266 0x257c59c87110e1e 0xa5c4aa81db010e 0x1cdc37088e0810f))) (q (q (w 0xbe417f9038814f 0x21ba099c3fd07f6 0x6be06585e90f6a 0xa5e27284e91559) (w 0x21ca17fc5051c7d 0xc3e0e48e9903de 0xf0e5728e9b17f1 0xf02284d0ab0cb9)) (q (w 0x35446c245d98532 0x1b6636883be8c23 0x53e3108237029d 0x311a21dc43b0c3d) (w 0x368c2af4755862e 0x1ed60d0851f0db2 0x1ef620383bb1eed 0x17dc3b1865f0779)))))) (q (q (q (q (q (w 0x1b3638786cd0dae 0x8b23dfccaf0389 0x346c5b5488d878a 0x225627981691536) (w 0x1db450a83a91685 0xebc2be8a628753 0x1db404b83a9074e 0x15f62418e20875f)) (q (w 0xea40e883a7209d 0xe9e17a876d0066 0x240d088bd1661 0x24ee01f81708753) (w 0x27b6704826d1499 0x257c508c73f12a1 0x292e24189be9463 0xbd428082a910e9))) (q (q (w 0x297e04b87750eda 0xa5417282611445 0x8d47fa83bc9513 0x10141b084ac9517) (w 0x5dc13a8a149577 0x2b0e3ba83bf077a 0x30642f81690181 0x2faa561c2f51585)) (q (w 0x38483b4ac589ba 0x2b5604b84c29597 0x2c62586c1f720bd 0x1db4179808913b2) (w 0x2d742d749d98eea 0x26f46df4b198b56 0x2cd626e88cc964f 0x24e44a08c63128d)))) (q (q (q (w 0x15c44754b4f927e 0x27e43f9854e91d7 0x26d23f9c8e310ae 0x129c78449b585ea) (w 0x39c15c829e96af 0x2dc61f5895296bb 0x26025bacae511ce 0x199a5c1c9b305ea)) (q (w 0x1cec4d24667852a 0x2b6478b4b9792d2 0xbd4337897a975f 0x2b9435586a51706) (w 0x2f1622983d09707 0x311c30f865f1c6d 0x2f866a382430c7a 0x79a5f5d05b05c9))) (q (q (w 0x309e05c8a5d020a 0x25425a4cb490781 0x257a618c03310d6 0x120c6184c419a72) (w 0x254401a8b4912aa 0x25245b880090066 0x2c0838fc49693 0xcc4a88b711692)) (q (w 0x24d44a489551ed2 0x2d408381e89693 0x255401989511692 0x24d44a48b711ed2) (w 0x24d40198951033e 0x41c0438934820f 0x1ae002806a820f 0x2d261de8f251fe9))))) (q (q (q (q (w 0x30f430a8263072d 0xb5c14a840313ba 0x2d2433586ee9863 0x3a4455383651e36) (w 0x41140248c31077a 0xfc2618ce9b010a 0xfc634882e91906 0x26fc26888331d89)) (q (w 0x1d9c2528efa8d23 0xd941df86910b42 0xa5437782e7154e 0x277c0e64691a08a) (w 0x2ce44d781771742 0x18b435f87111be6 0x30f430a890d12c2 0x2c201836f13ba))) (q (q (w 0x1a4404080b705b2 0xa4c14a86ef0dbe 0x1243b88c3107e2 0x2148228f6903d6) (w 0xfcc4a481c91d36 0x41c4aa803312a2 0x135425084d28093 0xfc605584d2820f)) (q (w 0x3e72250c5050a99 0x171c68a46158eea 0x27761198b1c8ee3 0x1a524efc1710451) (w 0x41a553cefb13ba 0x3192618c0b7087e 0x15bc2f24c65882e 0x34be2b785e89953)))) (q (q (q (w 0x1dd43b680970551 0x3526360895e9a8f 0x353620b85131c2d 0x24ea6a8c4250941) (w 0xec1114d69827e 0x2e326bec0e901ce 0x2b40f44d89814a 0x74463484c29b4b)) (q (w 0x217442c8a1b1086 0x2f2242cc7750a9a 0x38e40054dbf8a0a 0x377e5588e971b83) (w 0x3d8c58d8df11571 0x32b40f590151c26 0x295c4ae4b1b9eca 0x71607e81c49be7))) (q (q (w 0x3f2a343c2910d0d 0x1dfc74041ed83da 0x38861f98f369c37 0x338271ac5c71acd) (w 0x1e2c58247818f02 0x33863c48e0a960b 0x4192586c3ed1619 0x1e248574e0b8066)) (q (w 0x2b6e56d80489c7f 0x3fca728c4af2015 0x1e242714e57833e 0x398e841804889c7) (w 0x3bc2439c03310e5 0x3a4c3334e698f0e 0x7de0fb89d89d03 0x28524ecc0331c99))))))) (q (q (q (q (q (q (w 0x1e247dc4a1587e6 0x29165f78a449c9b 0x29b26a9c7891aa5 0x1e144f04a6d83f2) (w 0x28a61f98a2893c3 0x22a23dac7110f69 0xcc1d748a98466 0x3a4e1f5900e875f)) (q (w 0x38923dfc0fd0f7d 0x1dfc5fe4e759cea 0x32663bd8c989d33 0x39c23c5c78b18d9) (w 0x1e248364c6d8f06 0x58e10c81629ce3 0x3d022f5c2070bd5 0xc5c84a4ea387d6))) (q (q (w 0xfae1f58f449d5b 0x19fa6b6c78d1ad9 0x1e3465c42ab8556 0x1e360fd8a5e8cff) (w 0xaa252fc78516d1 0x12bc85042a987da 0x1f1614a87c4895f 0x41a2025c7870095)) (q (w 0x2b941fe47878efe 0x1f1c40983fd87ea 0x223a5b4c3ed03a6 0x1cdc5aa4cb98586) (w 0x1e0e3c18fac96ab 0x29a757c78920f5 0xd143da40a78ef6 0x1ed639b8c98868b)))) (q (q (q (w 0x39c264cc7891cbd 0xfb45064e5f87e6 0x39c611990ac941b 0x7421f6c3ed0cfd) (w 0x19fe04482f31396 0x1b724e5cf2b12b5 0x2dc5b246dd8db2 0x26ac39c89b89d63)) (q (w 0x3b1654f854e9d67 0x3d92590c18b1641 0xc6c7b54ef1964a 0xadc2568ab90df2) (w 0x35247b283bd080e 0x1b346534eff9396 0x2782653c3bf0eca 0x323c2d24f098ade))) (q (q (w 0x37f40c682209e37 0x209c1318f1b1d62 0x3b0455c83130806 0x3bfc77887670576) (w 0x329c36786f9077a 0x33b20c6cd491396 0x98c173860b0146 0x8d41898403104e)) (q (w 0xef40348ef11572 0x3bfc6a48ca70df2 0x182e4e583bf031a 0xdbc6fecf0912c1) (w 0x6342d8860b156e 0x352465386df0dea 0x6367b289cb1636 0x401a305c7091a91))))) (q (q (q (q (w 0x182c4b04eff8346 0x31fc18e8fc68c17 0x171c680876698ff 0x31fc4794f1b8836) (w 0x256454f88531bd6 0x1d7c1de84150e2e 0x3c6c20a8bc90b62 0x1bdc25a87750eda)) (q (w 0x68c0bb870f1396 0x1c5c2a3855f0db2 0x24d47b28d490c16 0xbb462b4c7f9de2) (w 0x21540aa854c98af 0x15bc6548deb90d2 0x182c58d8d490eda 0x3c6e63f85b10a0a))) (q (q (w 0x216254ec7171539 0x23cc54e808b02aa 0x1ae41608d7c8117 0x252477f831d0016) (w 0x109442c8081012e 0x141442f870f12b2 0x38fa0aac5170a3e 0x32b40aa895d1bd6)) (q (w 0x3c6c77889350116 0x352458d8f650a0a 0x2a7c3058c7f031a 0x22e30587170a8e) (w 0x182a0aac18d12a5 0x22c4aa418d953a 0x3d3440e8d328583 0x3c2446483d709ce)))) (q (q (q (w 0x21663928a8f13ca 0x1e7c46483db1195 0x139c41585991a62 0x32a42f484970b6a) (w 0x275445389e88b33 0x2564311859910da 0x352435f87750eda 0xde41b987451636)) (q (w 0x272c7b28cad1242 0x634387860b12ba 0x19fa2ccc1551a92 0x1e7c0bc894907b6) (w 0x2e347a688f3016e 0x232e00684491b12 0x352437b85170abd 0x182c38b85471396))) (q (q (w 0x1d842558c048abf 0x166442c47619396 0x2c6c3ba876d12ba 0x1b7c6568921031a) (w 0x182c0aa800b0ec2 0x35247b28c330902 0x2c65982c108f6 0x30cc2af847b0902)) (q (w 0x12066a48f650582 0x314c1aa83791195 0x3d340bc85db0cfe 0xbcc15488751952) (w 0x23cc04080b71292 0x2c0068d89171a 0x1dd43b68169201a 0x1b7c42c41798892)))))) (q (q (q (q (q (w 0x5e44ae85990eca 0x2c6c3ba876d1242 0x30cc0c681550c16 0x106c7b28cad1a92) (w 0xb044e5855f0902 0x168467f86dc82f3 0x5e47b28d490b3a 0x4cc1eb8f50831b)) (q (w 0x4bc0bd8e690f1e 0x74c0e888f30262 0x26fc69c80811a32 0x21d440e8a1b031a) (w 0x25544908a9b1952 0x2c6c6a487750eda 0x554045860b1eca 0x272c0bc85cb0b62))) (q (q (w 0x255a045cef1126a 0x22e6a4808b0e22 0x2bda0aac3d31c59 0x19bc66a41798576) (w 0x1d44494418d89ba 0x27e2160c9fb123a 0x212240c9fb1f7a 0x3fd411a455f8eca)) (q (w 0x5bc10f80468b33 0x2e0c4ae45db82e2 0xa3614682e08c17 0x254a3b0cf111291) (w 0x2134201476d8812 0x1f340e8484d8ece 0x232e513895c90b3 0x27a64e68a6511cd)))) (q (q (q (w 0x2552547d06b03a1 0x3e247ee4a9d9932 0x26144c48911131a 0x2bde212854c9223) (w 0x1aac35384dd1ebd 0x16ac72c85ae9637 0x242c6f78e129707 0x34a43ec88849217)) (q (w 0x12ee1aa84ba910b 0x15e42c083750179 0xdd62428fe4817b 0x36022bccf871311) (w 0x178a2c0c53d137a 0x2562512c5e5144a 0x3ff44b24c5395ee 0x31fe4f781d092cb))) (q (q (w 0x1852659c3171dc1 0x84c0b6461583ea 0x12446684cd58076 0x28c63848a3099ff) (w 0x4562a6811512b1 0x25744ac8bf712c1 0x38fc5508af69a67 0x17a426d8bcc9a73)) (q (w 0x11441574d7d8bca 0x31cc6b3841a855f 0x2d2c41f86aa88a3 0x244c56e483f8c46) (w 0x37ae714895e9b03 0x5b2714c66f1d05 0x40c2716c17306ce 0x374c4a44e599152))))) (q (q (q (q (w 0x249c1e489749d07 0x239c3e6902c9dc3 0x3c6e1408d5e9de3 0x2522795c3271a7d) (w 0xc5c6bf4f319df2 0x3cde582895c9aff 0x3cee4a081ef125d 0x1d927a0cd4913f5)) (q (w 0x15b47a64f4586d2 0x12b27a8c5e713ce 0x3d7e1df83c10686 0x3dce6a483430115) (w 0x3e1e24784990cad 0x3e2612f82550c11 0x12ae76984ab17ad 0x3b4e20d81692149))) (q (q (w 0x115422b84bd0d55 0x33840d580ca88af 0x12f627587b714ca 0x25a23bfc77f11c1) (w 0x27ea7cec96b0bde 0x38d46574fad8ade 0x344c231841a9f73 0x3ef65e3866a9a27)) (q (w 0x130a404c8090769 0x27b41964fcb908a 0x2dc4a44fe59c12 0x3ff651d8da29fe7) (w 0x123e02d848f19e1 0x19aa678c2051579 0x11b24dbc665136e 0x4ec0f0446d84e2)))) (q (q (q (w 0x81c4fd50078142 0x2bd445549fb89be 0x333450748ab8316 0x105c06385171e3e) (w 0x190632086aa95eb 0x124c1598e1d08ed 0xbcc04482a89e3f 0x2d767e38b5ca017)) (q (w 0x403e4d283df1255 0x405e48080891281 0x26464c88d2f1345 0x1f5243fc87f1961) (w 0x34945e04d2fa016 0x40c642d854ea05b 0x354a5a8c02516a1 0x21542a6503385ea))) (q (q (w 0x42408287e6a09f 0x14058901ca0a3 0x416e0518948a03b 0x2d7a82fc2f51961) (w 0x26a448b4b5f8462 0x419617a83f516e2 0xdcc1bc871f18c1 0x289c5338e3e98c3)) (q (w 0x41a62828b5494cf 0x21a42f1869d014d 0x109a34ec73713e2 0x4f483e4e819d02) (w 0x41b610889f2a0d7 0x360a83bc46d0e69 0x31dc60b417982f2 0x2f32350c69f0d42)))))))) (q (q (q (q (q (q (q (w 0x31de4fc891709ce 0x2ea44f9c9f30015 0xa547404ba998b6 0x3a063f38d4898b7) (w 0x2ff283dc56f1c35 0x3714256477b8ef6 0x1eb63c987ac97fb 0x3f9a785c66d1e15)) (q (w 0x13e47044fe78afa 0x172c0d950838d06 0xbc41bb8cb0a12b 0x16c4660814886ef) (w 0x10942b785509983 0x16c483884bea143 0x41c62d785a908e2 0x11c443483870b49))) (q (q (w 0x5dc0e890890f8e 0x5c7dd4387a0e2 0x2b445b4867f1686 0x21d42f385bb0e9a) (w 0x19fe04482f32016 0x2a5b4c37d1fc9 0x1f0c1574fbba042 0x239c74c87511876)) (q (w 0x2d2458e42af8b76 0x287a3e1c295156a 0x323c3b34a1f8932 0x2abe0c38aae9fcb) (w 0x18f412183170991 0xac0128a228487 0x422626e87508993 0x99e11782671d8d)))) (q (q (q (w 0xd2a763c28b13b9 0x4bc2a48c89190a 0x419e8338576a14b 0xf643be83591875) (w 0x15d44fc43599a62 0x13941168b911052 0x36cc73482f909d2 0x134a17cc9f11026)) (q (w 0x11e2067c2e7019e 0x1f942188c6f0002 0x30545568cd10fb2 0x179c2ea85750b72) (w 0x2b5c5808a650bd2 0x137440988191036 0x352466b87e68003 0x10fc05b84d487b3))) (q (q (w 0x1f6c00544e58906 0x33e06786ba8fb3 0x17a23edc4351c31 0x215c43485511aba) (w 0xc1a40cc7c90f8e 0x1abc6c14307848e 0x2b9438d8c3a98df 0x11c45e74ae587ea)) (q (w 0x3fac2e585050b56 0x142c3654cd182ee 0x22643c7881f0672 0x1a7c34086f1112e) (w 0x15c00a82b104ba 0x1bc16a8a21089e 0x1de444187d50fde 0x14242498bf91162))))) (q (q (q (q (w 0x35243ea43398bde 0x207e1ea87fe8a17 0x1df244ccb5b1291 0xfdc67e477d8dc2) (w 0x34c6264894899fb 0x357645088691d11 0x2240bb904905a1 0x1c4c7564e89a132)) (q (w 0x39c41cb862d0486 0x1b243774e718bf6 0x7640598d788d93 0x3640ca82208167) (w 0xda41cb826f0d76 0x411461e8407194e 0x9be74883b90806 0x275457d8ba112c1))) (q (q (w 0x7ac1b781cd0f92 0x1b7c0bb8081080e 0x255c24f826f0dde 0x26bc2019045187a) (w 0x736388890d126a 0x2ba2137c6d10ddd 0x9bc52b8be102a6 0x255c4868c3d1de6)) (q (w 0x100c20381eb0e22 0x3b740148955126a 0x7341df8e9f1476 0xa4c24f808105ba) (w 0x329a0a9d0451d22 0x98c1dc82350df2 0x2cc0a941cd9dfa 0x3a4414981cd05ce)))) (q (q (q (w 0x2ce2038403208a 0x54e2cf86d30ec9 0x100c82288270165 0x2d9c37c88b68167) (w 0xc6c189830d046a 0x404c00540b38166 0x7362fc82952166 0x23ca131c1a31ba5)) (q (w 0x2a3c137cdf31a46 0x348c4a042dd8ad2 0x15a416e871191de 0x1c14385817115f6) (w 0x2040ec801d0442 0x2c26482471446 0x1f0c2fc81cd04c6 0x6dc1de8c8306c6))) (q (q (w 0x19b46e9829502ee 0x2cc3b187650dde 0x10040f5831905d6 0xc6c18982350776) (w 0x348c15a835a839b 0x40bc4f0825f035e 0x37cc6ab896111e6 0xfd449a8ef10092)) (q (w 0x7ac110814d153e 0x5dc2d881b7010e 0x24d41378ef084c7 0x1d9c3368087153e) (w 0xbac3828afb04c6 0xeec0f5834d0632 0x5dc04586ff0dbe 0x3c0c18d8365077e)))))) (q (q (q (q (q (w 0x1a441898235039a 0x7345f182d905ae 0x73618d8313046a 0x98e1108e411e8d) (w 0x7640cb8eeb05cd 0xda43b281b704c6 0xa4c2038e7111f6 0x424414a86c9104e)) (q (w 0x2cc0e6840320b2 0x2cc0e690590e2a 0x3a72059c0b31d8e 0xadc20182330e52) (w 0x65e4ee8a490576 0x292415b86f51e39 0x8540cf8f5e839b 0x7e448241d9832e))) (q (q (w 0x28642f14263928a 0x98c2ff8a070ade 0x2bec3b186df1bfa 0xdbc1c682bf0b62) (w 0x101c5738df114fa 0x98e0ec8957080a 0x286c137cbbb03a1 0x1c940d88a071192)) (q (w 0x1e142b785b113ca 0x16c478442b59bfa 0x255a16ec2bb0ece 0x764059888f056a) (w 0xdbc131821f03d6 0xb741e042b5871a 0x7ac4ab82b502ee 0x1c4215ac36f04c6)))) (q (q (q (w 0x21d450d826f0eee 0xf040bb8ca90ade 0x292433685b115f6 0x1b7c3b187651a12) (w 0x223c4a48957056a 0x87c0f581d90166 0xe344b0838d04c6 0x2bec73b890483b3)) (q (w 0xafc368876284c7 0x76455b826f8806 0x9bc1de41d9832e 0x7360cb81d9039a) (w 0x8bc1198709072d 0x65e0cb81d9039a 0x3b5c19285cb0441 0x2c742568197046a))) (q (q (w 0x21aa0e6c6ff0e12 0x1c2458e83490cc2 0x65c0e686ef0ec6 0xee45c141d981fa) (w 0x2d24335426f8cc2 0x1c240ec834104de 0x73437787631186 0x47a0ecc0fd032e)) (q (w 0xdb207fc54301fe 0xc94110411f870a 0x3fc08f82351dae 0xefc1de8bfd036e) (w 0x3fe0cb81cd03b2 0x2c7466b86611b79 0x47e07e86ef0ec6 0x100c20282171f65))))) (q (q (q (q (w 0x2c9408f823106c2 0x340a08fc0fd0ec6 0x1c004829f0fce 0x2c945c78cd70772) (w 0x1bfc58e84ad042e 0x65c05980ff023e 0x198465a40ff8e12 0x1bf43b380b31572)) (q (w 0x33ac3848b1d0eca 0x16b208fc19701fe 0xee4004829f0cc2 0x2c7408f8b8f19ae) (w 0x3fc3b2876719d6 0x3fe0cb80b30e12 0x424408fcf770805 0x329c38a41b7963a))) (q (q (w 0x10145d3836906c2 0x25c51441cd81fe 0x1be41a18ca683b3 0xad607f871504df) (w 0x1d9c2578a0f0d29 0x32a44aa81530b62 0x21a472f83c1163a 0x1f1c4b0895d04ea)) (q (w 0x244c0cb81d31452 0xad457d81cd03d6 0x2cc4a48935135e 0x31a0a9c95701fe) (w 0x244c40c81cf02ee 0x2044d781cd03d6 0x24d40a9809712aa 0x3fc57d80b31292)))) (q (q (q (w 0x32ac2d7415392ae 0x286c0e781770782 0x1a5215ac5e510ea 0xad42d887671a02) (w 0x244c0a986ef105a 0x65c57d81cd03d6 0x3fc0598935135e 0xad6368871482a7)) (q (w 0x257216ec0ff0eca 0x179443689d515ba 0x100c1b782dd0b62 0x7ac489815305d6) (w 0x54e07f8afb039a 0x283c4aa8e5f0af1 0x141443485e50b62 0x73c54a8bbd0f8e))) (q (q (w 0xefc55c8177186a 0x65c4d7893502a6 0x2bec0e681eb1226 0x255c07f80b31292) (w 0x120c242829e82a7 0x65c0cf8b9d1826 0x2bec0e681eb1226 0x54c4ab80ff0166)) (q (w 0x2c08787e685bb 0x2e748029021053e 0x23ca1a1c19f164a 0xdb64b089591506) (w 0x65c16e81250685 0x257216ec1530166 0xdb64378b0106da 0x85c16e87050bd2))))))) (q (q (q (q (q (q (w 0x7ac489894902a6 0x2cc07f8afb039a 0xb7678b894882a7 0x21a44798ad712b2) (w 0x25747428e3f042e 0x2cc4ab81530092 0x7340f580ff1226 0x2b6c046894882a7)) (q (w 0x256410b842511e6 0xe5e0f5804914ae 0x137c1ddc34312a9 0xeea200c0b3032e) (w 0x17a44348ad71e2e 0x2b8c4ac88f30802 0x244c4a481eb032e 0x494059895701fe))) (q (q (w 0xeee0e689af042e 0xcac6e18e590805 0x100430882208803 0x2cc0e68153032e) (w 0x255430a8624895f 0xe5c4a48935095e 0x255c48981cd02a6 0x3fc57183bb0166)) (q (w 0x2f62257c959121a 0x2e722a1c42509be 0x9bc46787bb036a 0x23cc2a189550e2a) (w 0x2b8c4ac84af042e 0x7340f581530776 0x65c05989571226 0x120c14e415381fe)))) (q (q (q (w 0x1c3c0cf8b9d1826 0x255c77981970166 0x3fc4b0878502a6 0x3cac2cc8ab8839b) (w 0x25742d884d71da2 0x21a45a985e50bd2 0x24d45dd81d30f8e 0x2cc4798207039a)) (q (w 0x255c7798153032e 0x1e144aa8049121a 0x1bba1ddc0ff12c2 0x12be55c862d06ca) (w 0x5dc68c8819039d 0x12bc2418c1310d6 0x3bcc0e689350e1e 0x1e140a9804912ae))) (q (q (w 0xeec20080ff12c2 0x736059819712aa 0x7fc49a90471241 0x73648681cd03ea) (w 0x10145d388a90f79 0x4941a189ae8777 0x2cc0cb8955039a 0x67c4358b82839b)) (q (w 0x393c38784710803 0x137c2f4886915ae 0x255c779815315c6 0x2cc4a4808d01fe) (w 0x17a22a1c1eb039a 0x393c25b85798f0a 0x1f2c3e3884310d2 0x26bc49a905d15d2))))) (q (q (q (q (w 0x3bcc0f585431d0a 0x243407f896112ae 0x7340598949011a 0x3fc05988f30776) (w 0x24d47c181d88777 0x9d40cf8611135e 0x2e9c17588fb148e 0x73407f8405080e)) (q (w 0x8d20ecc0b31292 0x100c26b88a91e56 0x2574434832b0bd2 0x24d47108e5f0f8e) (w 0x7ac10b8ae3135e 0x25240e683bb03b2 0x65c05989571de6 0x2d2207fc15301fe))) (q (q (w 0xd9465241538cc2 0x54e0a987670ec6 0x1f343bc81d115c1 0x352416987ed0fd6) (w 0x1a0c0a98664839b 0x2e3473781cd03b3 0x9bc07e8f470c32 0x8d4125832f0492)) (q (w 0x252411b82db04c2 0x7ac20182eb111e 0x209c2028215043e 0x5dc07f80b3032e) (w 0x92621d8f46839b 0x2a447fb85810bb5 0x42e4357861f0492 0x2ae41dc8ff506c6)))) (q (q (q (w 0x8d4137871503b2 0x85420180fd064e 0x65c4138405039a 0x13420ecc0ff0166) (w 0x19844e784430a06 0x12bc58e861f0d12 0x26dc4a042498e2a 0xb6e13a8661142a)) (q (w 0xb6c6418ee70cd5 0x140c26987051cde 0x25244c586890176 0xad437743bb82ee) (w 0x1c3c22383bb1572 0x33b2124cafb0492 0x92420a86951316 0x1e244a04249911e))) (q (q (w 0x1c1473782db142a 0x273c7e386610f22 0x1c2c80f827500d2 0xbac44789490492) (w 0xcbc1368f7702ee 0x16943af87348493 0x3f1c29085890cc2 0x1c2480f8c651ca2)) (q (w 0x87c197826d1eee 0x209c20180b3080a 0x1d9215ac19701fe 0x10ec54d8b6d16e6) (w 0x169216dc0070e2a 0xb6c65385390ebe 0x9b47bb83b90cc2 0x1400382b5065e)))))) (q (q (q (q (w 0x87c10a81cd0492 0x10140ec840303d6 0x3fc0598197104e 0x1b44792876484db) (w 0x9b41de8b1d0cd6 0x100c05981d91eee 0x65c4138405043e 0x1b44257426d81fe)) (q (w 0xad41368ab90dde 0x100c1248005000e 0x73410a821f03d6 0x2cc0cb8827080a) (w 0x2e3a0e6c1d901fe 0x19920ecc10b0da2 0x1d8c0ec8ab90b42 0x2cc0cb81cd0ece))) (q (q (w 0x179c50a8ae0839b 0x39bc73a84d710ea 0x54c7fc8275149a 0x16c42a08be31eee) (w 0x25243b387631d3a 0x87c0f5840305d6 0x65c4138405042a 0x6da0a9c0ff0166)) (q (w 0x185c0a986830cbe 0x17ec46185f90c1e 0x101410f81cd0d9a 0x3fc0598197104e) (w 0x276c6ae415382ee 0x252447987891382 0x24d44ae83c104ea 0x3b6c14e41b785d6)))) (q (w 0x6dc467826f06ca 0x8540a983c1077e 0x100c20281eb043e 0x2cc0cb80ff104e) (w 0x167 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53337869786344720732338763752592900125),(1,220453289410566),(7,1188999232510689289),(9,6125540258811087567217190901202984),(25,516155),(26,842274846822055999),(27,1892438),(28,131955422773392),(36,639039),(37,626464155300031761626482327608),(40,131949516365927),(42,174244844760822611489327043919103863767058),(46,1486230763086635051),(53,1035945575932190859),(55,13208386729564038815782),(56,62678001901639),(57,1135020365459718225),(66,16912728127),(67,1433759),(69,15704932475),(83,4612231017211466842174),(86,12550594707),(89,139102583791803),(94,4464512927989814886425),(96,8892285521559649763471),(97,117658348617879),(99,129206509060238),(100,927827294809628700),(103,8892267506061763010702),(126,139104932995265),(127,1139528366422450328),(131,113813212414094),(134,14765605011),(136,76473745654660274002067534),(138,12618608887587232473170),(139,9664602193),(143,8855306451275885166736),(148,869283249439776849),(149,15089576277628300705802),(153,7870367246532081400369504906903569),(154,14462634676551925514246),(156,118207768879242),(162,1657386792527913033),(164,1504264403250921486),(167,72846414545774203305271335),(168,8782503735888970096005641551355918),(170,940873120095352198417707655213),(171,130305752514731),(174,14563156031),(177,4462667441652123926058495919726737),(179,120960373448863),(180,132505379938511),(188,614091105863399060789456642216),(193,2139948428184489377798),(196,842260552030011537),(198,37783101309046414865858589),(200,8670879544034477555811),(205,1058448728715944075),(215,316939249376784114384988389388),(216,139104395952301),(217,120959836577949),(218,70730646913613844503167147),(221,1135036313143730330),(226,1139547611097399374),(231,10551816850933027127318),(232,10551816850933027127310),(233,10551816850933027094542),(234,215426352397781678270938529806),(235,435806883542358030672054009992),(237,129),(239,12550668351),(246,10551929455767118389273),(249,886441239347235504525260152930),(251,37176867282106849570316305),(256,96718788228419618215272465),(278,222104838832168),(289,8892371099300633370793),(299,139104530301141),(300,10470228001),(305,871584749912809560241613758496),(306,109962371203209),(307,8634125667475641458857),(323,17531121683048928624328710),(326,8671005639326553186472),(331,213310893596689),(333,76473450479738993033724076),(334,8929278091647650201771),(337,1085463728806281351),(340,1072094762045659914401258659854),(341,60486364449180741304786930597185806368),(342,33853797224871844402069553),(343,21270183535836127343131939228180783130),(350,515044717463179285298995609736),(352,5111697105610750441289137548410912),(366,12323208724203830894609),(368,1035924683063902376),(380,21270183535853053005605343983692939281),(382,129206710657163),(383,111833423389855238023110759),(385,109415903936137792586604586),(387,8671010148973494280327),(388,33851841631294956146851856),(391,96718788228419618752159773),(399,869295894763405457),(401,1121528812594897041),(408,139104060088434),(412,1427416493033012349263821937373253000747106342),(417,7637794315315128295574),(418,1117026310801449107),(419,1139531664487506066),(421,224306345467980),(427,21269960382295717927802901652515848215),(428,556723222466191176862194054564931034218528),(429,2361439975203838165016),(431,126034796609696959604080660),(438,13024518340703362875439),(442,113812876533899),(443,316949524692911575164417998873),(446,1139547061408899245),(448,297122838540062315287765139462),(451,519973505077922253842321498126),(456,118209916428351),(458,1099002567986659442),(459,596756619291408060982565199935),(460,136351858401432),(462,720663362090942603),(463,1823999081979174918),(467,2495016175345255454312837679366158),(468,128656686407827),(469,106115221414045),(471,304557128347483404903075020831),(472,11585104750433446281258),(473,11585104750433446281242),(474,11585104750433446215706),(475,4722915954463133220890),(481,228711304773754),(488,36271648864101102483046444),(492,8929156475766348923003),(498,14161436786),(499,37478951172067865624117276),(500,562985691509030944),(501,6490995067489639504846907622416416),(502,309521886523369747656193867807),(503,1085481323139948679),(504,936862535235526801),(510,11806208975238779502624),(512,1089988771125354655),(518,38690127629586719383732246),(521,216059672625224),(531,9298240006267967209642),(534,25995004526041467670028294),(537,9335020891779043483802),(541,8560329705973458714759),(546,968387183005720710),(552,1139543211104600221),(555,2596428230617843604473831256891406),(556,8671005660219421343883),(561,129207180583113),(563,1523775),(566,128102769434758),(567,8560262142083443318919),(569,549487538420039712),(576,5111677298569826727299560346468384),(579,14094123083),(583,3911074576429740081158),(586,977399330599723210),(589,87421577306235),(591,129205167063215),(592,1540347076943732806),(593,720663362091008134),(597,1121528813870227632),(598,106114953076896),(600,1080969473349263407),(605,14905532195049669197853),(606,1062186707632291951346557526030),(607,1504246261309063182),(608,1504246261309030414),(609,1504245711217672206),(612,1058448728514551943),(624,34155253821948813988233265),(625,1855545174051389472),(626,1058464123825021063),(632,116562259992721),(636,9335174030111238922385),(639,7302553858654636807933867944697928),(640,1585329197416046624),(644,38690127715161159886159914),(645,1945688095635537982),(653,118211661430963),(662,7627107077052457967525339045756980),(663,136349642924089),(665,9298249016208954138736),(668,136355885244596),(678,1540279456911474758),(679,1540279456911474710),(680,1540279456911376406),(681,1540278906820018198),(682,8117544791762399715482),(687,134155183833151),(690,109411608748178),(697,12618117929806504124441),(699,224306345377817),(700,1585333595194130464),(702,129207784562827),(705,36271058496239748084465688),(706,136903762043084),(707,119311441690777),(708,136903761952921),(715,136354006220952),(716,1139531664017686696),(742,932356185352691847),(745,7140032177226189398194074075979808),(746,1585333594590093344),(747,549474892694093855),(748,129205166882955),(750,38690127589032329954451478),(751,2039894),(753,1585337443753328720),(754,1585337443753328672),(755,1585337443753263136),(756,1585337443484827680),(757,1585373177880715281),(773,911200040096166707217247633455),(776,139102583742621),(777,8892380109248801398926),(778,304564382751077437900759228441),(781,1761400),(786,316949526094981240349438492694),(790,76473708765688922161709228),(793,7627077366491404415415201427030088),(794,6490952961510737668298525853024288),(795,297139463225581012236298698758),(800,38690127742186056587919408),(819,1062978719843836079),(820,71335294263840300300902575),(830,33853944816841031007174696),(831,174245343545889103906535270217361104560145),(835,1085496717980688557),(837,1139539913509134509),(840,5132043903511762050329466895646862),(844,62871559003796005113151628),(846,2596457950851484462777947105460286),(848,2535600817008984088925786398326816),(862,8892393620597372199057),(864,15704481907),(868,76473708765688922161750188),(876,134706483388570),(878,8966135548799899549850),(884,136347831410803),(885,7674777890850203615367),(887,1139544862251368620),(888,37480832969660159670714408),(898,131955220938833),(919,76473745654662473696542925),(920,128655343706227),(921,1103501218603802792),(929,14610379820359375208506),(931,309522188754919247798531194960),(932,2535605770279560540633779604488224),(936,4612235501566553227293),(938,1085494515534741673),(939,136902151102633),(944,113261375897615),(948,9335169523761758757043),(950,101166882226240),(951,132506722107441),(952,1139543760994689229),(953,76171292834334579537576138),(955,8855148803289835233310),(956,233105056022590),(957,37783433413495084424626205),(958,37783396492999086156791868),(959,4612235521360850026558),(960,11806479192865622130720),(961,36876702119275416187813944),(963,479173070429004671535811057711659683528710),(965,279805883901577742343670726688),(966,37178638331685106270724127),(967,213856219643910),(968,8486466158039661658246),(969,216055242899462),(970,218254266155014),(971,213308745809960),(972,220457719136328),(973,222652312666118),(974,224851335921670),(975,224853617901608),(976,3187027),(977,117657945956491),(978,309519165923712737481087778833),(979,4722915972607088508960),(980,3547451),(981,186372858675272),(982,145686498721798),(983,3350797),(985,3318031),(986,37783396492987540009615392),(987,3514641),(988,3547409),(989,139104396075184),(991,9335174030111171772494),(992,4612167954170957512736),(993,9335142501614641176751),(994,626470808745795557089044979883),(995,3383583),(998,3514655),(999,38690127512462889884762126),(1000,218256548134952),(1001,216057524879400),(1002,237503102533694),(1003,220455571390504),(1004,990879338726506630),(1005,1085494517682487497),(1006,13651540941144438235234),(1008,3186987),(1009,16980475997),(1010,3187019),(1011,129206710821018),(1013,3481903),(1015,3547439),(1017,381324222227526711387776876566),(1018,3186995),(1021,3350835),(1022,3252579),(1023,4612231017210392854588),(1025,3350841),(1026,932333094467453063),(1027,14020088513050675347485),(1028,2596457951153752716569418416865306),(1029,8486430102296889712670),(1030,1089970077145743423),(1031,13872496542763753201720),(1032,113259361722383),(1036,710640149700425160922054787094),(1038,3547457),(1039,37783396492987538264776733),(1040,28110587807869520008265734),(1041,3285329),(1042,3318091),(1043,106115288629401),(1044,222656742391880),(1045,224306009833544),(1046,136355885244595),(1049,130307833077937),(1050,932333094467477639),(1052,94909310753730187271462938),(1054,4169378540207890579470),(1055,2596448044912875701541385454092302),(1057,3481935),(1058,3514703),(1061,968380033428299918),(1062,911200341589567195945001427024),(1065,38688873210443563975000081),(1066,3383639),(1067,3449175),(1068,15827585656013958889486),(1069,3514711),(1071,132505379938449),(1073,4575211411229903487004),(1075,5030631857608865335332089864077344),(1077,13557522579),(1080,34156139315207796238442528),(1081,96718788228419618752167965),(1083,517290344743235863483545633632387133505593),(1086,36574175493948582075686982),(1087,4868209151536124636167417966821408),(1088,3449191),(1089,3481959),(1090,893896075285153764909821575240),(1093,1040445326933483655),(1094,14905261979072161218600),(1095,11678195775),(1096,8671005660219488985288),(1097,3481963),(1098,1139543212648177871),(1100,8633913987295756763182),(1101,33853944816845430664527916),(1103,36573880323514957748928556),(1105,128655343083563),(1106,36574286196933771584536624),(1107,16980344949),(1109,87971601817735),(1111,91277847263391892178780174),(1112,3416435),(1113,4722848401019082522671),(1118,14161502355),(1120,14020088508102268911676),(1121,2040035),(1122,38690127525986883980230673),(1125,11806997106822568337440),(1126,4612194984014522073136),(1127,132504104632497),(1129,4501550540122946519072),(1130,1035945575999725773),(1134,4501514511326464565310),(1135,3383667),(1136,38690238463189494440624190),(1137,230906032767038),(1138,76473708761179823500034248),(1139,235304079278142),(1140,1139543212782157992),(1141,684626314170916880),(1144,11142887295272188502030),(1146,6125881982250684735367682497757198),(1149,102816753819802),(1150,8855473062466562695215),(1153,98967926169768),(1157,869294244489199649),(1160,5030631862445306618660444455690272),(1161,136353804386393),(1162,8486186887577791701081),(1163,4501550537923923263520),(1164,1080981568514555993),(1165,869296994677686418),(1166,1135024764043100249),(1169,1058464123824890010),(1172,963856092365529116),(1176,13208337187768711700553),(1181,65289410679054060817121415),(1185,117657944973335),(1189,1504246261309063238),(1190,1918659564040838266886),(1191,932336942758183047),(1202,1135020368278282318),(1203,133605092835482),(1207,138554706968699),(1211,118211661627592),(1217,963883580156223566),(1221,129207784136843),(1224,871584749544189935140056203296),(1225,32340684347767820887670790),(1226,1117024663345430617),(1227,129206509420686),(1229,1135024762164027481),(1232,8892393606303452627088),(1236,21270122686145944415599543157694791712),(1238,9298212923639857995875),(1239,117658348617751),(1242,111225787599529898595065903),(1245,1504264403250921542),(1246,14832836817),(1247,113813011112078),(1248,11142342353119804121105),(1249,3383655),(1250,2629919),(1251,126451958292585),(1252,38690127525990183387660320),(1253,16913350779),(1254,871584749913088801013112733728),(1256,932357836364963985),(1257,38688024556625135568863249),(1258,3449209),(1259,3088705),(1260,549474892626919453),(1261,3383599),(1262,133053457735850),(1263,4381475898980374654106859228758152),(1265,198094285300995605387404460046),(1267,1585315452715278367),(1268,5030631855189759344550508786860064),(1269,102815075917978),(1270,1139543212648169641),(1271,2892063),(1272,227057742069822),(1273,7932820615057198104710),(1274,4722915955013493080090),(1275,38690127778221451213520952),(1276,4722915972607625379872),(1277,38690127629582320800047121),(1278,316949223900487379383126261798),(1279,3383611),(1280,113643749955256794804297784),(1281,1080990364070625361),(1282,13356510174086020554794),(1283,1080950781651853342),(1284,38689869460746876463071270),(1285,36876702132791713634910270),(1286,279798327561762288056119066655),(1287,129207381934287),(1288,12483256435),(1289,977397681265098894),(1290,14508844018487257410519054),(1291,316949526463988175018479968273),(1293,3547423),(1294,37480722275694266527842348),(1295,37480722275687667310362664),(1296,38690127512471687051690022),(1297,1058448728514674830),(1298,871582330290318933102212874319),(1299,11806425149669892284448),(1300,14508844018487257410486286),(1301,8855301932278463569979),(1302,1040449725315760270),(1303,1585329197147168785),(1304,16711630971),(1305,11142315338119512449038),(1306,195616893917576365164294520846),(1307,1932092074401251350),(1308,1020099166546521173416250572832),(1309,1094477525801844870),(1310,34456304550111119189278738),(1311,9298244509318241714380),(1312,14020088512500382261301),(1313,116560246309013),(1314,1090000317608280269),(1317,129206509445262),(1318,1139543212648366288),(1319,1139543212648317130),(1320,968370137823658119),(1321,842269349062525062),(1322,3121505),(1323,16174530623),(1324,87421443301462),(1325,720663361889706070),(1326,932341340871843994),(1327,7464550728467797449360258563366960),(1328,111830139837875020363948051),(1329,96718788228420168709439520),(1330,3514721),(1331,34155401386890355515187232),(1332,1085473625417785504),(1333,1085495067438088337),(1334,38689020784396153651413009),(1335,968387732895285383),(1336,10537361542),(1337,198094285300995596590237564945),(1338,87421711769734),(1339,3099395317540793450536),(1340,1040449725382910157),(1341,8670987616130876784779),(1342,1139531664957218976),(1343,139102114128026),(1344,113810124980367),(1346,121510599155912),(1347,7933032307878446350474),(1348,1058448728514699406),(1349,9335043396030935941288),(1350,10671579270),(1351,316939249376847164780711198734),(1353,2810143),(1354,217903743633626957657296551958),(1355,932332543839166602),(1356,106114617548960),(1357,16980353224),(1358,7600608059651187523616),(1359,16644751449),(1360,2892119),(1361,3416445),(1362,932347937941610635),(1363,8929305125893824938171),(1364,6899802946928724983886),(1365,4612194984015730008106),(1366,213310893555784),(1367,788217906391654539),(1368,87971601784979),(1369,842260551761551505),(1370,1058470170803527855),(1372,1053945129088696492),(1373,106114885968032),(1374,27808540770861508565794848),(1375,102815008735374),(1376,102816283877533),(1377,3793251339715486174726322009661454),(1378,36574175471417386980343833),(1379,38690127755702902918201394),(1380,1062978718233223343),(1381,8117508742071639507089),(1382,132504104665263),(1383,106114684543121),(1384,316932297315451575566598406158),(1385,118208238706835),(1386,12322780866295170981919),(1387,3383631),(1388,2892111),(1389,3246942243583560917006),(1390,13873068562588591915064),(1391,198094285153421644000561152017),(1394,302093943908687156555119296544),(1395,132504104575136),(1396,217903743633626957657296543758),(1397,1139528917117419659),(1398,37783174906862178767470621),(1399,126456253759655),(1400,9298275992726473170974),(1401,8892371093803075444872),(1402,601709891343842495853308788871),(1403,12618036865563303231567),(1404,8486340030308973068315),(1406,132505715417264),(1407,8855414550312466382990),(1408,3481969),(1409,1012721393541556220450100592650),(1410,11806425149670160719904),(1411,109412398870107956040917039),(1412,131955691233424),(1413,109411541598346),(1414,10551830369978246414353),(1415,136354878636147),(1416,7637672709877576900742),(1417,16980344941),(1418,1040445877024571527),(1419,129205167055005),(1420,1135019269840666778),(1421,7464550728467797728587283751043120),(1422,133053457793194),(1423,3449203),(1424,87421711753366),(1425,132502963200105),(1426,12550815903),(1427,132505983983792),(1428,9298244509318241452204),(1429,1761394),(1430,623996742093032377854448730280),(1431,87421577412742),(1432,1053957775351300234),(1433,968361341596418201),(1434,4612194984014454964272),(1435,623986767200290637597386104975),(1436,933974),(1437,38690127778214854143754296),(1438,1085485721589465289),(1439,7932816108707785031814),(1440,3416427),(1441,316932297315451575566866841614),(1442,113812742193233),(1443,106113543676046),(1445,12322888959833724805134),(1446,7895922620561037049995),(1447,911200040096166714917453103134),(1448,114363102060679),(1449,1585329197147226129),(1450,13651153631026661179442),(1451,111611974221965),(1452,9335137998013805895825),(1453,8633913992245169733770),(1454,579418808948415062281202778248),(1455,1080969475833340048),(1456,8356949506672030896337829201444889),(1457,1139543212648317098),(1458,792729753027199111),(1459,133603213615274),(1460,5132063721132262641663872142262416),(1461,1139544862318485724),(1462,139102315430088),(1463,983126),(1464,12885418031),(1465,1103514963975757970),(1466,235308374245423),(1467,118211057508499),(1468,1117027414004408500),(1469,9150670557827942711496),(1470,120960373448851),(1471,139102986641621),(1472,1139528917117911182),(1473,1089988771125084306),(1474,96218677321870),(1475,14362230873),(1476,788221204657979531),(1477,8633913992245169840270),(1478,1085481323139809415),(1479,134706416214162),(1480,222659493994568),(1481,87421443301514),(1482,1085497268072218825),(1483,1135033562417815654),(1484,134704738697353),(1485,13356510129554792923210),(1486,12550750367),(1487,995414828620832910),(1489,8634112159971199967296),(1490,1657393389933232205),(1491,1116998822540869784),(1492,968361891486474385),(1493,139104060383445),(1494,120960843423946),(1495,13023865234634620395537),(1496,932333094467453067),(1497,139103993176218),(1498,792727003308638254),(1499,129206576603334),(1500,79167991570447),(1501,95667175546895),(1503,14094540954),(1504,86441406115155582617075737),(1505,4612231017210124419128),(1506,36271648864106050285371436),(1507,1859799),(1508,1053963273178300620),(1509,1842029975445053484),(1510,224308761436232),(1511,7505387856700126030729720984199195),(1512,129207784300683),(1513,4169450606598021529670),(1514,13356005721448725102666),(1515,1121528813870252208),(1516,38688873246482259215908886),(1517,106114416091289),(1518,138542827675707),(1519,132505110650929),(1521,134702725243050),(1522,316939249376847164780711198742),(1523,299615645461891771489036132384),(1524,10551803340134145040406),(1525,9187347846251589001358),(1526,1085497266461343889),(1527,139103993348301),(1528,968361341327909006),(1529,38688873214956512337248288),(1530,1657386792527921231),(1531,13577348635934797389872),(1532,228707009511486),(1533,8670987639222433071242),(1535,126455515504783),(1536,869291496649785497),(1537,87421510336545),(1538,114363102478471),(1539,869295894964723857),(1540,4888645085047202400040100240490528),(1541,8486466158589753508040),(1542,13577312604387052888111),(1543,7627107077052457967525339046019156),(1544,13208413754460270772294),(1545,61056436064222612518338582),(1546,61147003124512628533347499552801423432),(1547,4464634540574997348384),(1548,517250467903362317216321232516758247145544),(1549,1058459725308846237),(1550,11806479192865622065184),(1551,1085473625484820633),(1552,132503232192657),(1553,806232304901111955),(1554,12322934004626561294410),(1555,932341340871843987),(1556,98416425255046),(1557,1121528814205984976),(1558,86441110967250403264249873),(1559,186368428949510),(1560,968387733096882311),(1561,133605428256915),(1562,38690127512462889884794902),(1563,12953321521),(1564,1040445877024596103),(1565,38690127525990183387725856),(1566,136902151184556),(1567,132506923409578),(1568,111063224967282),(1569,139102986608851),(1570,9298240006267967611082),(1571,1040428282691272873),(1572,9298240006267967496396),(1573,716152614832693382),(1574,87420973490319),(1575,297137346941367964621597106216),(1576,198463056855046),(1577,12618608822715979284559),(1578,103674724075314193145274424),(1579,277330306866150151540777033775),(1580,15680281961188467425322),(1581,9298240006267967332527),(1582,990906281123987594),(1583,936862532685258887),(1584,4237642504136588206037513102334913111650738233),(1585,13577366650333239771215),(1586,16980582613),(1587,13556752411),(1588,14764564507),(1589,1139547610761756872),(1590,36876702119275415650943024),(1591,8892398124748231794858),(1592,207997805689110650529914150922),(1593,139103053611165),(1594,13429788193594314154028),(1595,8275540068723372003829682765545504),(1596,940873120095352198418110701660),(1597,132504104468625),(1598,132506990485703),(1599,13023680556810107043854),(1600,1085495067505336465),(1601,12550750355),(1602,1504253408134668358),(1603,716156463190515850),(1604,123624987840968476690931730),(1605,103375628089503363965288518),(1606,70729798237268071574225031),(1607,130305953980587),(1608,916177787804466874361016139860),(1609,132506923581645),(1610,100957481266335730660638790),(1611,13355992207350704087117),(1612,4501514509126837190688),(1613,4464526432741718720537),(1614,1049465718582927530),(1615,4169360520861242884110),(1616,129207381516427),(1617,134702188298408),(1620,12987084355170455969824),(1622,12550815901),(1623,1139543212648243404),(1624,38690127525990183119224864),(1625,1121528812326477993),(1626,1089992070465749194),(1627,56831271429371022594837737446358745119),(1628,10268172335),(1629,129205167038618),(1630,129206576603271),(1631,9298244509318174605513),(1632,12323118657709244276750),(1633,73148646126795141430788234),(1634,73148646153821141134328012),(1635,227057742012475),(1636,534854176828936409132123234440),(1637,1040448076047851662),(1638,14832697501),(1639,1085473625417687185),(1640,7505387898409911558416737637982235),(1641,1247046469598402444111371717165116898777122416786494671376996752810056),(1642,65287861012938631364616327),(1643,133055068405939),(1644,12618090908207934595091),(1645,139104396083376),(1646,1121502421899804825),(1647,34156139297184600427855889),(1648,1585329197415661585),(1649,120960373203091),(1650,1085496715766096047),(1651,28110587807869519404285958),(1652,139103993299117),(1653,139104932823221),(1655,62870636662092568835793031),(1656,27808540770861508565794845),(1657,96718677547955175890878481),(1658,38690127755702903992107070),(1659,132505043869835),(1660,1121524413810245804),(1661,132506721845329),(1662,7464553205552632735953291902951481),(1663,6774587279018611141592577993146438),(1666,114912522731674),(1667,53199119357155448965939336),(1669,113810124972060),(1670,76171255940846431783010511),(1671,932333094467485841),(1672,8486479672687237652682),(1673,129207180583116),(1674,1089992070465708237),(1675,9335110971468507898056),(1676,113809252556943),(1677,134705946730703),(1678,1139547609688015048),(1679,10403111055),(1680,569517707961641409315949715604),(1681,4169450597799847788561),(1682,1751932692720738310),(1683,111064097464474),(1684,846849518089030855946956030024),(1685,9335169526511544508630),(1686,14020088512500852293692),(1687,316949524692911575163814010897),(1688,1058448726903808046),(1689,13577920662914649129008),(1690,936862535235289233),(1691,106113610752145),(1692,34155954829757059821068320),(1693,9298244509318241714379),(1694,76171514199766512648708300),(1695,1085494517749383337),(1696,136354006221005),(1697,1117020815256895700),(1698,106114684543133),(1699,1072093251404970791923085475871),(1700,16242262139),(1701,16980533461),(1702,139102651064474),(1703,2140056527769685803014),(1704,12618523262569463603279),(1705,4169432583403485921312),(1706,4169450606598625550368),(1707,4169432585602442068000),(1708,9298244509316631068777),(1709,7261726632733512488302100442046562),(1710,124528694049330979959734289),(1711,4722915955013493014554),(1712,1139522869333844115),(1713,109412288162616966606446603),(1714,133605428011155),(1715,139104395952333),(1716,65289927264466360981422215),(1717,108202698242201285848326219),(1718,302093943761036642771777552416),(1719,34155548960842945191600160),(1720,4169432583401338306577),(1721,1085473625216540847),(1722,113813077770374),(1723,2535600816705830098665558319235104),(1724,1094477524124123270),(1725,139104530170037),(1726,123323420685049545030754336),(1727,9335137998015349252265),(1728,113648177664781274600841272),(1729,1049465168827113642),(1730,1139543760994525341),(1731,14352084835742194417670),(1732,1085481323139833991),(1733,1085495067773632657),(1734,12953518129),(1735,106114953126033),(1736,7545972485668694533214476156960818),(1737,13893197930),(1738,113813077598331),(1739,96768164479022),(1740,16912195613),(1741,16912711773),(1742,14430134386),(1743,136350113390681),(1744,10469253137),(1745,1058448728716075162),(1746,842260551828660366),(1747,114852675792881974466011165),(1748,139104933011676),(1749,891425031574052344718489354278),(1750,716158662683582609),(1751,87421309050969),(1752,1842004685268148230),(1753,96718677800160054565314592),(1754,1747432393037717551),(1755,129205167022126),(1756,96718788228419618550841369),(1757,1819489987075645487),(1758,115462278439071),(1759,1053963272909848659),(1760,720663361352769670),(1761,1085495067438227601),(1762,136902151151776),(1763,12550750365),(1764,12550750236),(1765,1892472),(1766,2039910),(1767,792729753027223687),(1768,1085463728873414798),(1769,129205167055002),(1770,113809185431598),(1771,3894678253593903689401101198688392),(1772,932356186829086859),(1773,932341339932188810),(1774,87421443268750),(1775,87971601784977),(1776,1035924132972314758),(1777,896312544523829383),(1778,1085463728604979342),(1779,14564368538),(1780,936862535235526815),(1781,139104932954226),(1782,106114214731921),(1783,106115020071065),(1784,106114483224721),(1785,10604118079),(1786,8117409653533988520083),(1787,16644890713),(1788,1892441),(1789,729113),(1791,67133518580785546534603821227201364008),(1792,1823983689688825871),(1793,87420771639342),(1794,87420771901521),(1795,1892466),(1796,1139543212648169648),(1797,10551803340134145040398),(1798,9335092949373081411738),(1799,136905037275306),(1800,38689869460746876731506730),(1801,86871888756769),(1802,968388282986668167),(1803,139102315413658),(1804,1085481323207401670),(1805,1585335794216992797),(1806,181972664418344),(1807,1089973926577258642),(1808,10551893420373096783894),(1809,1085497268072161425),(1810,15975159617400802197518),(1811,119311106113690),(1812,13577366650333239771216),(1813,16980541533),(1814,7969808679346279465096),(1815,102816082509963),(1816,113813010727054),(1817,968388282986913931),(1818,16980517069),(1819,1053969871657287846),(1820,87971601719435),(1821,129207784562858),(1822,31131758528153741401669642),(1823,1585329197147611168),(1824,1085494517279621265),(1825,66496823744058005826723980),(1826,936862535235256395),(1827,132504104665261),(1828,1121502421899878560),(1829,102815075917981),(1830,4169432583401271197713),(1831,1504245711217238030),(1832,133056813514957),(1833,139101778206877),(1834,1089988771125354635),(1835,8929282595248149880971),(1837,1139544310079357082),(1838,1049453076279795854),(1839,34155401386880458299793430),(1840,1040445877024710791),(1841,3394534210571746811918),(1842,1049465171377447046),(1843,1035947225669755014),(1844,96718529974004235079254033),(1845,1121528814205796553),(1846,4612194960923368480800),(1847,927828394320977935),(1849,12886327359),(1852,10603733025),(1853,12886196257),(1854,7600896314770914394139),(1855,8855274911783164182555),(1856,1089986572437373051),(1857,129205166882862),(1858,11678236735),(1859,38689574123666322028232733),(1860,6125995858524845384996988874121233),(1861,13825089553),(1862,788217906391621767),(1863,842269899086971035),(1864,102816149790890),(1865,34154552733070276633559054),(1866,12483543103),(1867,87421443252359),(1868,4612235505964599738397),(1869,12886196287),(1870,1139547061408858292),(1871,1094477525533655194),(1872,136904834941030),(1873,96719378807960052785602592),(1874,1116978479696125980),(1875,1085494517682217105),(1876,13355929156955920621615),(1877,1053955573241077907),(1879,4169360520860974448654),(1880,932341891634372743),(1881,1135043461243691128),(1882,842271545871089778),(1883,102816350888050),(1884,8855491084563197567006),(1885,19646963250823611354791942),(1886,1761382),(1887,96768768532615),(1888,130304208887976),(1889,132503232192558),(1890,12618689956778504503318),(1892,12322888959833657188366),(1893,111225640025577860217970735),(1894,1378133375638200343),(1895,179773641162792),(1896,139104396075228),(1897,9187564032779678744752),(1898,139104932954293),(1899,136902151110825),(1900,1860057022566588478),(1901,139104597450987),(1902,932341891634348167),(1903,1121524412400894064),(1904,7600923335263932358715),(1905,120960373448861),(1906,9298280541963685331113),(1907,129206240559238),(1908,79169199677487),(1910,129206576603278),(1911,932356183070220359),(1912,510074822237998756019921215514),(1913,136349643120727),(1914,1117024664621293736),(1915,106115221545133),(1916,128104850071694),(1917,1080994218401956011),(1919,102816284008587),(1920,14094123101),(1921,1103511113872875695),(1922,1486232412488294410),(1923,16107814993),(1924,4464634533977860276256),(1925,129206173147179),(1926,85765866643483),(1927,2089234281818527575651939109789706),(1928,113260301246479),(1929,16980353052),(1930,1139543211641471157),(1931,12322888959833657434129),(1932,23575750664013640577925126),(1933,38690127715140268158476314),(1935,32946106614377654348218378),(1936,9298086840439994327101),(1937,933990),(1938,121509659500714),(1939,102816485367922),(1940,752189109372567687),(1941,1085494517749522601),(1942,1139540461050306720),(1943,136895036776519),(1944,128104447197230),(1945,544741980111323183732053065862),(1946,1121528812259319953),(1947,11806997106822836772896),(1948,4501514496481178279968),(1949,8855148809891133005857),(1950,3172948079714691530758),(1951,15089729419808786939933),(1952,73148645739420697324142624),(1953,132502963167313),(1954,139102986379445),(1955,139104395788469),(1956,307042983687456023622700843014),(1957,25390246441301327309316143),(1958,224306613780509),(1959,299609599688991978583224606749),(1960,8276094666766374762144673026007069),(1961,8117346603139205382289),(1962,4612104892779514535976),(1963,8117382631936224346265),(1964,1085481323140030609),(1965,133603213615258),(1966,15717659162145441464860687),(1968,34759827421229969580310534),(1969,105563720744993),(1970,15704998011),(1971,1117021362931589240),(1972,1310783),(1973,1139544862251368629),(1974,138554170097787),(1975,106114483200145),(1976,15704481851),(1977,128655411290235),(1978,1135035759562022942),(1979,1080963428250927248),(1980,1085473625417654417),(1981,1139543762806513837),(1982,16912957563),(1983,105563317084191),(1984,105563720712225),(1986,9335137998015349399721),(1987,13355992207350703988813),(1988,1612345298024603689),(1989,871584748658467005222938705952),(1990,106114483216529),(1991,1135043455740772441),(1992,1135043456009175133),(1993,1135020366264770638),(1994,1135039057962598493),(1995,869295894964707473),(1996,1324114368828596230),(1997,132504104444049),(1998,8634112156672665083962),(1999,21270163253443450571636224225991704608),(2000,76171292834334577591214234),(2001,1117012018358452376),(2002,9298239962828331688015),(2003,990907380299702411),(2004,34155401386895302713409567),(2005,1058470170803527819),(2006,38690127778205507758047264),(2007,9298244509318174343337),(2008,869289297358069913),(2010,869295894964707481),(2011,3874104517194728964120),(2012,139104396075225),(2013,7637668203528969142410),(2014,129207046324394),(2015,1080949682140225564),(2016,1080972771884908625),(2017,7600842265527267221642),(2018,932332544376094859),(2020,129206508961863),(2021,1932087675817869326),(2022,990907377078362251),(2023,120959836176518),(2024,1135039055748030576),(2025,133605428486346),(2026,94905178115550791935975453),(2027,1080966173405634672),(2028,1585329197147217937),(2029,12322934004626561294350),(2030,299615645461891771488432029721),(2031,788217356233130129),(2032,129207381909651),(2033,9298240006267967496339),(2034,1139531665829879979),(2035,1058470171139063982),(2036,5792971277609987088524),(2037,139102315061402),(2038,15089729419809256800296),(2039,626472622208528154501192302766),(2040,76473708761179823164465352),(2041,113809051148334),(2042,139102986346675),(2043,7416487435122425118868),(2044,1085484072322023622),(2045,1135012669683376192),(2046,73450914353572713774268550),(2047,1058459725308936346),(2048,73148682988747097684164743),(2049,6899915548466227757198),(2051,5903674260600472608903),(2052,96768432914478),(2053,130870942632526294257229841),(2054,120960239394955),(2055,9298194926832661831741),(2056,120960708993171),(2058,12550668447),(2059,8855148803294063091727),(2060,114856807863553935649808413),(2061,109412398910643651826237482),(2062,1035941726299480203),(2064,932332544376094855),(2065,968387730009702535),(2066,1058472919917772935),(2067,534854175943384603354314457224),(2068,1058470171273437386),(2069,72846414644858892733243558),(2070,7890565463819395271046019865059334),(2071,113259361591311),(2072,1932092624492707862),(2073,34155991723241357808361504),(2074,1085494517279613073),(2075,1139543212648112304),(2076,14315218372491477352488),(2077,792320314938127972792055300143),(2078,10603470877),(2079,869293695672983697),(2080,106114617417873),(2081,1121502421430042769),(2082,106115422871725),(2083,106115422740637),(2085,139104396075208),(2086,1121528814205796521),(2087,1860035030454779974),(2088,129206509035667),(2089,132504104607790),(2090,2039922),(2091,9150638968851158327395),(2093,79724190687278),(2094,86441110967250403264217105),(2095,316949526463812525286761029664),(2096,3894658446553275118810354003574920),(2097,12322785372643577421855),(2098,316949526759176613144436269088),(2099,26901403531150036876476422),(2100,13651540942794041221170),(2101,968380033428308121),(2102,968380033428332691),(2103,6125540258811272052672876463357994),(2104,63474287703447472284368910),(2105,4239479217460481894408915371786376),(2106,4482848325663525781442146834940040),(2107,75264635254997320633229446),(2108,38690127715139717798682650),(2109,12987070844371237863453),(2110,869282149592932502),(2111,120959836577951),(2112,38689020784402750788214798),(2113,9335174030111171543185),(2114,132503030800430),(2115,8929188018558074085518),(2116,37783433377461339603337245),(2117,586846450401634976841080094856),(2118,70730646913613845308473515),(2119,96768433111086),(2120,133053457834154),(2121,9187577554574280925337),(2122,139101778436253),(2123,93469629595694),(2124,86440483710397902728937489),(2125,136352327991353),(2126,128658296430691),(2127,111834272426474687020556370),(2128,12618117938602933084182),(2129,9335137999114122969294),(2130,826972057051852366034575286295),(2131,11142887365091176865806),(2132,136902151151792),(2136,1139539912099848367),(2137,1040445325121503367),(2139,1139547611030438069),(2140,1139540460647653546),(2141,9335137998015013806255),(2142,70126220951338424833982641),(2143,936862535235395729),(2144,1860057023237677118),(2145,10603470865),(2146,10604380193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c47fb8023008d 0x11c426a40478ace 0x65e20e8e4482a7 0x2ae20dbc6211b85) (w 0xcdc1d941cd9ef6 0xcac5f641d9879a 0x9b607e90b68493 0x3522137c85911cd)) (q (w 0x24003808b1476 0x28ac79d89c8856b 0xb6e0ed896d12fa 0x9ba197cda31291) (w 0x3dfa137c1db012e 0x33721ddc1eb1532 0x76c81d43cd8632 0x111e0ed86408887))) (q (q (w 0x1e6a257c2b10cf9 0x124c47044b780b6 0x1e7441d8c95190a 0x252c2608057012a) (w 0x150e0ed88e7108a 0x16062428ccd1f4d 0x169640882171e21 0x257a2d6c6fb12bd)) (q (w 0x17d44af45db8df2 0x17fe35f87068beb 0x257a2fdc6bf0bf5 0x1b544af460f8db6) (w 0x190636b895e8c33 0xfe21ffc1db07fd 0x1afc1a443f983b6 0x17a60ed85e88693)))) (q (q (q (w 0x257a2f2c1db0bc9 0x76c392465f8dee 0x1b360ed87268d5f 0x1c8a368c1db0e41) (w 0x145c4af46d583b6 0x148635f85208a2f 0x257a28fc51f12bd 0x76c35446d38da6)) (q (w 0x1a960ed86a48d53 0x1a9a36bc1db0eb9 0x76c3ac46a783b6 0x179e0ed85e68db7) (w 0x1d6a2f1c1db0bc5 0x1b3c4af46f583b6 0xfee0ed83fa8d9f 0x298a355c1db0d55))) (q (q (w 0x76c3e746f783b6 0x1bee4b3895e8df3 0x17e237ec6bf16e5 0x1afc5bc45f98d7e) (w 0x1c260ed8a008e0f 0x27e2387c1db17b1 0x76c5f9471183b6 0x1c860ed88528e2b)) (q (w 0x27c2391c1db17c9 0x76c4fb472583b6 0x18ce0ed86328e4f 0x238a3acc1db0fa9) (w 0x76c5fc475b83b6 0x1e160ed88e68ebb 0x303a3bcc1db0ef1 0x76c1db478983b6))))) (q (q (q (q (w 0x95e12b895e876f 0x30623dec1db1869 0x1afc66247cf83b6 0x214e35f8cb48fab) (w 0x343242cc1db198d 0x76c6dc48a98d7e 0x23266a5895e916f 0x2d0a470cd6512bd)) (q (w 0x1dcc4af48e383b6 0x239e72d895e8ee7 0x2822100c1db0401 0x1afc70f48ef83b6) (w 0x259e0ed8cf49297 0x3a1a4dbc1db1db1 0x1afc40649cf83b6 0x1e9e0ed87a6901b))) (q (q (w 0x14ca1bec6bf06f9 0x1afc74e45338d7e 0x18b635f862c93c3 0x22ca4f2c1db13e9) (w 0x76c4e448b383b6 0x27c66d4895e9393 0x257a296c1db0a59 0x76c70849f59866)) (q (w 0x27e60ed8a2093ef 0x357a2eec1db0bb9 0x76c4e94a0183b6 0x174e0ed85d293a7) (w 0x2732504c1db1f15 0x76c56849cd83b6 0x288635f8b1c9433 0x3e7a4fec1db13f9)))) (q (q (q (w 0x76c50b4a3b83b6 0x25be35f896e942f 0x3dea523cfa112bd 0x76c59d4a498d7e) (w 0x2a0e0ed8da694c7 0x3612522c6bf1489 0x76c4624a918d7e 0x2a6635f8fee918b)) (q (w 0x394255bc1db1825 0x1afc8004ad18d7e 0x2b8e35f8e5495c3 0x257a536c1db14d9) (w 0x3a7c4af4afb9fa6 0x2cee6bc895e963b 0xaa25a1c6bf1cad 0x1afc14e42a983b6))) (q (q (w 0x2d2635f8cc2853b 0x32c25b9c6bf2121 0x1afc8434b7983b6 0x2e3e35f8b8e9743) (w 0x152187c1db061d 0x76c439405583b6 0x2ef60ed8ea290e7 0x26a236cc6d912bd)) (q (w 0x76c09949a983b6 0x18960ed86248267 0x14220d7c1db035d 0xd144af450983b6) (w 0x18d60ed8634868b 0x43023e2c6bf0f89 0x76c1ab4bd983b6 0x2f8635f8d1486af)))))) (q (q (q (q (q (w 0x1fca5f2c1db1951 0x1afc55347f383b6 0x10360ed840c954f 0x1dc2160c1db0581) (w 0x76c24047718d7e 0x2b1e0ed8ac68903 0xfaa36ec6dd12bd 0x76c0aa43eb83b6)) (q (w 0x277635f89dc82ab 0x2a3a5c1c6bf1705 0x76c7784a8f83b6 0x27a60ed89e897e7) (w 0x257a512c1db1449 0x76c61d4bf99af6 0x20fe0ed883e97fb 0x31e2607c1db20f1))) (q (q (w 0x76c6be4c1383b6 0x1afc0ed8f409833 0x30d60ed8f509867 0x115a58dc1db1635) (w 0x76c426445783b6 0x1f0e35f87c2909b 0x34ba1bbc1db06ed 0x76c33f4c3b83b6)) (q (w 0x31e67ad895e8cff 0x3c6a5b3cb6712bd 0x76c4c84c9583b6 0x32960ed905e9323) (w 0x1a7243fc1db10fd 0x76c404469d83b6 0x329e0ed90809013 0x41925b4c6bf16d1)))) (q (q (q (w 0x3ff44af4ca983b6 0x32c60ed900a9957 0x335a65ac1db20e1 0x1afc7404cc38d7e) (w 0x27ee0ed89fa998b 0x257a157c1db055d 0x76c63b495f95ea 0xe1e0ed838695eb)) (q (w 0xbe21acc1db06b1 0x76c00042f983b6 0xf6635f83d88003 0x3eb240cc1db1031) (w 0x76c19c4c7783b6 0x1afc0ed850a8673 0x76e0ed8d5c8a17 0x1002364c6bf0d91))) (q (q (w 0x1afc0e644018d7e 0x1afe515896c839b 0x2de2515c8a512b9 0x17bc62c4cc78a5e) (w 0x26144c38c598ef2 0x188c0374cd78092 0x1aa45e286a699db 0x2d160408b44978b)) (q (w 0x1c52270c4e709c1 0x167c2b34cf589ba 0x18c569800a9a03 0x340e2b381e70052) (w 0x2844684c1ff0e21 0x24340c5819f1242 0x15a42d88f690b16 0xf543ff861a9a1b))))) (q (q (q (q (w 0x67c4b1892112a2 0x3da42d88a9b0316 0x340e2cf8d031a1a 0x23cc1958a491801) (w 0x814101895d12a6 0x165c2e8871111ba 0x14f42b485b11ed2 0x207c4b185c71242)) (q (w 0x67c49089511422 0x25547b48d030316 0x1c42681c9610b62 0x24847b4893503e2) (w 0xcac0af84089a1b 0x2574486895311e6 0x23740ff82050406 0x340c2b48f690e22))) (q (q (w 0x2844686892112aa 0x2e7a46ec5b10ad2 0x117454d4b9f83ba 0x134c05a8b2e9a07) (w 0x340c4de8b9f1762 0x258c2b48d0d11ba 0x25844908951103e 0x23767b48a110b62)) (q (w 0x7fc49a8a5b1219 0x16c446e871103e2 0x24847b485470ad2 0x342448648dd9422) (w 0x16c450888dd0b1a 0x23764908f690ad2 0x426c6b786351291 0x36346ab4a5b92a6)))) (q (q (q (w 0x256456e862306de 0x25744aa8a5b0e26 0x171c657858b08c6 0x1b0440e89d51536) (w 0x1794388887510da 0x118e4b085690b62 0x24344a98d3711e5 0x7ac0ff82050406)) (q (w 0x3a62231c46314b7 0x97c1ad8add83fe 0xf7c1f188bf0da2 0x2f0c3ff872506aa) (w 0x118c4b187370dd2 0x15a42d8870d12c2 0x223c2cd44639242 0x2142e88087082a))) (q (q (w 0x155c65a459b8a7a 0x85c47984df011a 0x21c0cf89491ce6 0x2cbe0ef81eb0092) (w 0x100c24f83990d91 0x3a1474d82210632 0x166c0ef8b2f14ae 0x171c2c3439988c6)) (q (w 0xe66231859b0732 0x254a2cdc5c70b09 0x166c059815d82ba 0x20322cdc03312a2) (w 0x20360438e9b0eae 0x19b44ae8cdf11e5 0x39cc3b380fd042e 0x33ac40689491d0a))))))) (q (q (q (q (q (q (w 0x3da40f585690b36 0x2e845718fc28b37 0x32d423885350a42 0x137c04685bb1cc6) (w 0x2524739821711e6 0x3da40f58049096a 0x21c0198951033e 0x166c4b180850e1a)) (q (w 0x2cc74d459b9242 0x223c2cb4ae3810a 0xcc4a88ae3010e 0x12fc238907e965f) (w 0x2342f4886915ae 0x39cc10b88f309be 0x25442b489491d0a 0x3da40f580490066))) (q (q (w 0xbac4528ebc973f 0x1c1c33683690806 0x3a6c2af87670dbe 0x2e7c04380851be6) (w 0x166c4b08b2f0732 0xe662b4803312a2 0x256c7b98c591d79 0x19b45f18f0304ea)) (q (w 0x157e3b287670e0e 0x16fc2de88290975 0x1cdc609877d0c5e 0x391c59444bb84be) (w 0x256c25d895d0636 0x12ee310836f12c6 0x17b436383330779 0x12ec14a8acd18b6)))) (q (q (q (w 0x22fc4688b1f0da2 0x2f0c392875b06de 0x157c4b187370dd2 0xe6423189210ad2) (w 0x1cdc74c44bb92c2 0x157e1cc89210ad2 0x38cc61890110015 0x3264239895509ae)) (q (w 0x42c4360459b8ad2 0x161c6b3895d0b36 0x157c4b1839908c6 0x2484043893503de) (w 0x25522cdc4bb12a6 0x18d44ae8d130002 0x1b0439e8fb92162 0x258c4b083990a8e))) (q (q (w 0x21c49a81ef0abe 0x254c2cd852f1242 0x166c297804b0976 0x254c0f7855f12c6) (w 0x24842b489610976 0x21c49a839908c6 0x3b0451040018e1a 0x7be3b38ceb0eae)) (q (w 0x2554479843d1a69 0x10f626b8c9909d6 0x257425dcc7b11e5 0x1dec50581eb0406) (w 0x24842b487370dd2 0x2ae2297c9610732 0x28aa2cdc6890d26 0x100c55c82eb195e))))) (q (q (q (q (w 0x19b41b4859b0466 0x1d9c36f870706ca 0x15a429789630eca 0x1b04025452f92c2) (w 0x426c7ee895d195e 0x25842b48587121a 0x1b7c67e459b92a6 0x1c945058f391142)) (q (w 0x13744aa8d170d82 0xbd43118be71aa6 0x105420c8d6712ba 0x8142af89630b36) (w 0x25642fc852f12a6 0x252438689610e26 0x24842b484630002 0x38d44ae40018732))) (q (q (w 0x11cc1b985b509c2 0x25845fe89d90e22 0xf2450883990ad2 0x118e490820512a2) (w 0x138426b872f12b9 0x2ff44ec847306e2 0x16c410283c90ad2 0x28444a883990b6a)) (q (w 0x118c2c6890d1242 0x15a410287110002 0x44908a110732 0x8145fe446392c6) (w 0xe642c285872136 0x24841e483f51422 0x3a62297c00112a2 0x28441cc8569040a)))) (q (q (q (w 0x14bc23180011242 0x14be20a8fa288c7 0x1b94782889f1ad5 0x324432b828504fa) (w 0x22044ac909d18b2 0x1de4449875b163e 0x2ab43f28799109e 0x32644ae455f8c9e)) (q (w 0x1c4c2af459b92aa 0x11242b484730a8e 0x32bc5db859a8b7b 0x135c22e85bd12b6) (w 0x106a2dec56908e6 0x19b429785bd16fe 0x16c42dc85b50ece 0x258456e871112c6))) (q (q (w 0x28444a883990ad2 0x24840ff814d0002 0x16ec40f45bd8e1a 0x23740f585e48b7f) (w 0x216443485690b62 0x2572383c00112a2 0x212c4138e051ef2 0x80c49a88f31f1a)) (q (w 0x178e2f285e303e2 0x23cc35482eb180d 0x7c410185e1126a 0x10f4273855e8bc3) (w 0x43441385e108e6 0x1a24252869312b6 0x38d44ae87670cda 0x258c38385e30b6a)))))) (q (q (q (q (q (w 0x216443488a10b7e 0x161c2c6848d12c2 0x118c4a985bd121a 0x151c00089511422) (w 0x61cc89210ad2 0x1ef221ec6950ecd 0x24d42c4817d1286 0x10f41198f8d0bfe)) (q (w 0x2f8468987650a7e 0x32645a9895511e6 0x24842d883990d36 0x2cc50889510ad2) (w 0x327435d443d8002 0x228c84e89490636 0x11c40ab865b0cae 0x118e336895b1422))) (q (q (w 0x224c2318bad10a5 0xe640598a110ef2 0x3f469587670002 0x16c4000843d12ba) (w 0x10f62b485e909ae 0x118e5e485350fa9 0x4272252c5b116fd 0x117457e8657217a)) (q (w 0x214c20d8d4308e2 0x1de44498463094a 0x19b44ad86c10bf6 0xe646a087671a56) (w 0x17a426b85b10002 0x42745cd445d8ad2 0x106c238870b1cd6 0x1b044ad8be110a6)))) (q (q (q (w 0x195c385909c894b 0x2eac5b6866d08e2 0x224c25284170a6a 0x344c4ad86c10ef2) (w 0x1296000839917c2 0x30ac4ac909d09fd 0x118c3ad8ad11102 0x44ab83990d82)) (q (w 0x13fe4aa871712ba 0x13fa29fc72f195d 0x255426d88291112 0x14fc2da85b9094a) (w 0x17a426b895d08ba 0x11762d889210ad2 0x42742388b130cad 0x347420b870b10a6))) (q (q (w 0x1de4449895b17c2 0xf6c4e444a58d82 0xde41b984e10f3e 0x1b0425289611ada) (w 0x25547a68be11a26 0x254c22e8e3f09ce 0xe642b485e9087a 0x24842da85b10002)) (q (w 0xf6c3178a1c887b 0x11761fe86ab0d52 0x1e7c757841f1e99 0xa5417283730102) (w 0xc0417d89490c6a 0x137422e82eb05ea 0x34ac689895d12aa 0x255c2b489611a82))))) (q (q (q (q (w 0x2cc4a985b50e8a 0x2045a58958883f 0x252414a82e5188e 0x1aa222ec2eb05ea) (w 0x117626e845d1626 0x214a252cbe11a25 0x2574657841908fe 0x8d4252895508ba)) (q (w 0x254c20f8ceb19d2 0x2c044a886c10166 0x2b5c42c8725136e 0x21d4434886f103a) (w 0x44ab8399087a 0x23ca20fc9210b62 0x296c20f443d9bbe 0x296c388441f9242))) (q (q (w 0x24842b480b31422 0x117620f80010732 0x329c200c4710801 0x84c040895511e6) (w 0x2ecc0f181e91a26 0x1b045a1819f1726 0x254c10287111422 0xe6420f892108ba)) (q (w 0x6ba252c5690002 0xc145368abd0352 0x25744aa8705205e 0x25248588caf1a26) (w 0x179443a88f31962 0x2a0d4c569040a 0x320c4ac81a3060e 0x2c0435586231ba6)))) (q (q (q (w 0xa542b485e510de 0x6bc175849e835f 0x258426e878d1292 0x6a4657858912ba) (w 0x81438886c11422 0x107c22e89530ad2 0x214a0d4c9210732 0x6be20c847f0b8e)) (q (w 0x26bc2cb8f2f0aa1 0x21a442a81c90352 0x6bc68989550bca 0x254c10287110d82) (w 0xe6420f892108ba 0x6a62b4800112ae 0x309428284711b79 0x165c385895918a6))) (q (q (w 0x28440d48935094a 0x1794434885515ae 0x344c4aa8caf12ba 0x81438886c1035e) (w 0x107c490845d12a6 0x15a400089570732 0x80c21e89348003 0x3a6448681eb03e2)) (q (w 0x1cdc490856915ba 0x61cc800112c6 0x1d9a0d4cae31d29 0x161c48641af95a2) (w 0x11c464f852103ea 0x6cc04b895d0206 0x255449a85350382 0x3fac2e58949195e)))))))) (q (q (q (q (q (q (q (w 0x2c5c5d98d131c96 0x1cdc360819512c6 0xa5600085691422 0x40c0908363077d) (w 0x14d400081950382 0x258484d8bc28207 0x40c77141218ad2 0x16c438841038002)) (q (w 0x15a448681f50206 0x70a081c2951ed2 0x162c2e48d27094e 0x40c00081950b0e) (w 0x148408c8df48733 0x1c442d88ee30a6a 0x414a8f690ad2 0x1a742d88ee2883f))) (q (q (w 0x2d544ae86d10a0a 0x258c1998c7b0dd2 0x254c47980b3195a 0x258420f81fb03f2) (w 0x22fc08180010ad2 0xe643ad8b1f0e4a 0x390a21ecf69052a 0x17246938521094e)) (q (w 0x16242c8858f177e 0x6540818399087a 0x37c45ed41038002 0x40e08189348733) (w 0xa547b485690e21 0xe34202443d8b62 0x7ec486895308bb 0x10f649a843d03ea)))) (q (q (q (w 0x97c1e983cf06b5 0x1ba45e187ff0da2 0x258a24fc9610ad2 0x7d40fd849f0b96) (w 0x10f43928711117e 0x3da400085690b62 0x40c4a88935052a 0xdbc4538726887b)) (q (w 0x101224fc569080a 0x127c4b18bc306de 0x3da44b0856912a6 0x149c6948036894b) (w 0x1f4c3cf882f1056 0x1a8c4ac83fd078e 0x25444ae8a0b1c7e 0x216c39288691026))) (q (q (w 0x15a438884970f0a 0x1c6c1bc837308a6 0x3fb41fe44a792c2 0x13fe27384e11056) (w 0x28041d886c319a1 0x170229fc27d078e 0x256c29f87d710ca 0x258c27f895d16d6)) (q (w 0xde436f86e30dc2 0x69c36686d106e6 0x204c4b089510002 0x1ea43ad8b1f117e) (w 0x125c3bc88930eb2 0x21a42b489e70e22 0x13fe49a81fb0e4a 0x20ac1e38bcb16f1))))) (q (q (q (q (w 0x1b8c3728ae50e36 0x259c526909c8a7f 0x18cc29389630bfa 0x1e7c443882b179a) (w 0x1c9445f85690fa6 0x1dbc37b455f8d36 0xde4253855f078e 0x114c29f872706e6)) (q (w 0x135c24b84ff0c42 0x12940fd89e70e22 0x2584392881310d2 0x24d414a8f690ad2) (w 0xa5621e810312a2 0x82449a8acf12a5 0x292c78844a583ea 0x5f454f8a8f0102))) (q (q (w 0x2a6c4908b2b03e2 0x3d947be8a110b96 0x24d426b877512a2 0x255427888f289ff) (w 0x254c43a878d1962 0x7c40598a9f0af2 0x170c2e589211656 0x14fe4b085b109ae)) (q (w 0x25643a38b2b153d 0x14fc4b189cb0ee6 0x12a42d884d712ba 0x23ec20144a992c2) (w 0x3a242b3851b05d6 0x4944a980b3077e 0x30b482e8cb102ee 0x13cc42f895511e6)))) (q (q (q (w 0x286c3f7845b0eea 0x1dd417b8e8888b7 0x100a28dca1b0fde 0xf044a58abb01c2) (w 0xe1c2cf851d077e 0x254c05984d70eea 0x2554788851d8f1a 0x14fc28d88f309e2)) (q (w 0x179c43a845b12ba 0x172c54d892103e2 0x16c449a84d70b86 0x26ba29fc4ff137a) (w 0x2cac65d8c79207e 0x25c71081d102ee 0x1cdc4e589350eea 0x21d450d853f12c6))) (q (q (w 0x13fc26b85b10bce 0x365427b84a88abf 0x13fc49a855f12aa 0x157e29f89630e6e) (w 0x38c425485170181 0x24d41618d950b5e 0x14fc4b1873709fe 0x255478b8f228183)) (q (w 0x5dc59589570182 0x1dd42af88f32132 0x14fc4b18737126a 0x21a456b88751436) (w 0x30626b85b10bce 0x36ec0788019096d 0x351c7109063097e 0x207450d8ad71b66)))))) (q (q (q (q (q (w 0x30443a886912a6 0x16c426b87750bce 0x25c29f896312c2 0x12ec4a944b7926a) (w 0x157e0f581fb03f2 0x1dd42f384b718fd 0x24d404b85b109ae 0x2cac54f883c896f)) (q (w 0x157c4ae84a908e2 0x16c449a8097096e 0x14fc4b1873709fe 0x30433f8952896f) (w 0x12a427b855f11e6 0x1cdc25b89551b2a 0x13fc1cd853f12c6 0x30649a84d70eea))) (q (q (w 0x2484486839911e5 0x7c40fa81f912a6 0x21d2254c1eb03f6 0x25742f388f30a36) (w 0x170c0e284a909e2 0x12d44de85b109ae 0x1cdc82a44b79462 0x30425b84ff92c6)) (q (w 0x13fc06044b7926a 0x257428e803889ff 0x179c82a887508b6 0x13fc2e18a9b0952) (w 0x24d426b80c11462 0x3c444aa89bd0b62 0x41544b040c1896e 0x12a643485e888b7)))) (q (q (q (w 0x3c4a25bcf6f104d 0x10120ffc90d03fe 0x23ca27fcf8d104e 0x7fc0f584ff0406) (w 0x8144a981f1126a 0x1dc5c941ff9e26 0x254a28dc1e101ca 0xe660f58e790732)) (q (w 0x2740508a751e65 0x29d2069c1e501a6 0x34e069851d9d2e 0x5ac3b282690e65) (w 0x29d40dc8b9319aa 0x3ac072851b00ee 0x128a069c0d309fe 0x34c04e80a11726))) (q (q (w 0x3d4c7ab823481a7 0x34c01d804114ea 0x7fc0f5839901a7 0x254c27f89348733) (w 0xe64490820503e2 0x81612c81f183d6 0xeac5678f451b1d 0x964104895284b3)) (q (w 0x8140f8890d03fe 0x8140fa8934840b 0x43140f8c1f1121a 0x243453e8826840b) (w 0x23cc0ff81eb040e 0x7fe10283ab03e2 0x23cc0ff820b12a5 0x7c44798da103e2))))) (q (q (q (q (w 0x7fe0f58dde83e3 0x363a102ca5b1241 0x2e4c73c89531bde 0x96610281eb02d6) (w 0x6e46c7851b1cf5 0x3ac03b8259023a 0x39610281eb01ca 0x2c4a990071cf1)) (q (w 0x7ac0dc81190816 0x1db212cc20500ee 0x5ac5c983999cf2 0x81403b81eb04b2) (w 0x26f456540df81be 0x128e10281eb02ea 0x254c73c851d1805 0x38c251811d1b1e))) (q (q (w 0x8140f580e501be 0x464626839881cb 0x7ac10280e501b6 0x41cc68f816a81b7) (w 0x8140f580df01b6 0x3fa410240db81ca 0x37c068840a81bf 0x2c0828e7912a6)) (q (w 0x7ac0b580251726 0x10f437d40df81ca 0x19c031814b037e 0x37c004809d00ee) (w 0x7ac0ba816b004a 0x39ea06fc0e5040a 0x96407641059b1e 0x36e06f80db03d6)))) (q (q (q (w 0x36c102811d0209 0x39406f8119189a 0x41d40e340db840a 0x8140f583831b1e) (w 0x3fa206fc16502be 0x79a072c165030a 0x7ac73c80e5189a 0x254c06d815f040a)) (q (w 0x321c0c281c081cb 0x8140f581650a7a 0x41457e841a820b 0xfe422182eb12ba) (w 0x3df41e587251026 0x3f7c0c4894912a2 0x39403d80771cf2 0x258c0f58f6912a6))) (q (q (w 0x57c1b7820503e2 0x1e406f40e581b6 0x36c10280e5104e 0x6e4803800a81bf) (w 0x7ac5c9816d0232 0x39e4102807701be 0x81403c882712a6 0x36b473c407781b6)) (q (w 0x347c0de40e5840a 0x7ac1c18d8f01c6 0x254a071c159040a 0x1dc06d80e301ca) (w 0x1dc0f38e7880ef 0x313473c40e383d6 0x1dc0b6811901c6 0x1de10280df03d6))))))) (q (q (q (q (q (q (w 0x1dc4a984b701b5 0x33341024077840a 0x102a021c0770086 0x7ac08e81611b1e) (w 0x37460040db840a 0x36c02181c700f2 0x1dc0ff8e7912a6 0x6f2021c20503d6)) (q (w 0x7ac0c3839d00be 0x23cc10281f9126a 0x2e4c590405f8086 0x7e449a805f00ef) (w 0x17e02188f3040a 0x23ca03bc0770409 0x254a03cc0430416 0x78c0ac8079080a))) (q (q (w 0x8140f58077030e 0x10c47990c300be 0x23cc6c784a48087 0x24341048953040e) (w 0x21c4a4405f8086 0x254c6a2893480ef 0x2434102820903ea 0x3440de40798086)) (q (w 0xeac1b3818b168e 0x1e44a988f3126a 0x7ac104820703ea 0x17c021890d040a) (w 0x17e4e587848087 0x258c7be83cb17f9 0x26ba03cc9510086 0x441cf40d18e26)))) (q (q (q (w 0x139c38e87ce81b7 0x23443d3877f0e22 0x97c7aa40dd8e4a 0x1a9c06e86a908a6) (w 0x22844e48b7909c6 0x13ec35e40dd8e4a 0x31cc0d840df8c7e 0xb8206fc68f01be)) (q (w 0x2132071c22f0516 0x1de43d38b010b62 0x41618d87ba81cb 0x1e0a08ec90b1cf5) (w 0x28c43bc415f8ade 0x21a454f904e82c3 0x1244288850120aa 0x20ec42884790822))) (q (q (w 0x26ec2608c8900ae 0x193c59589570086 0x58454f416589ba 0x2b5c42188691c7e) (w 0xcc595804302ca 0x2a4c0e8416192a2 0x1e743d080911916 0xcc4158aad1b62)) (q (w 0x175426c812f0262 0x10c4b08a9f18ee 0x1e145328b2b12ae 0x149c57b41658066) (w 0x258454f816517ca 0x216c59589570086 0x596019878514ca 0x381c4ac8f7d20aa))))) (q (q (q (q (w 0xebc4a4416b92a2 0xbac195831d12a6 0x135c26f8e0911e6 0x415454f816506ae) (w 0x2574703895902d6 0x4bc4a8804302c2 0x255c0388b2b12ae 0xdd47e740719656)) (q (w 0x172420a8161980a 0x5820b2c47b0002 0x10542e4847b09de 0x356436841618002) (w 0x15a42c289610dd2 0x1cdc3ad89d50e8a 0x1d3c3ee8ee282d7 0x11c44fb86571146))) (q (q (w 0x2c7c5a0816b1a22 0x1c443ad875d0b62 0x15a40218959213a 0x344c4ad87370002) (w 0x2224319416d82c2 0x1b442298829030b 0x11cc24b85b313aa 0x258437487110eb6)) (q (w 0x15a402185fd0e16 0x135c61941878e6e 0x584689818702da 0x5862b4804312ba) (w 0x15a402184d708e5 0x30e4671800a82db 0x11cc27588f302da 0x420d85350b02)))) (q (q (q (w 0x10c2b487110b62 0x6e639b84b50092 0x316432b828508ed 0x25440dc8959213a) (w 0x420d85351dc6 0x16c4689895b0cde 0x2ab43f2875d1682 0x1c4424b85b309ce)) (q (w 0x15a439b804308e6 0x195a0dcc4b50092 0x256484e8c5900ba 0x1f94337895b0092) (w 0x1c2c69e8aad12ba 0x25543a284170892 0x40b4556405d92b6 0x2e4211842b126a))) (q (q (w 0x3a8484e81f30c0e 0x254451f86210c72 0x25740b08ee31292 0x17420d81b90a6a) (w 0x5b400089551a26 0x220423984970b62 0x1f343ae8b410eb6 0x24342c289570f0a)) (q (w 0x1c442d987450b12 0x389a02ec0430ad2 0x256431289af0316 0x1c2c2b489570002) (w 0x16242c2841b0a6a 0xddc7aa41b980ba 0xbac4a4895307fa 0x10c5eb90351902)))))) (q (q (q (q (q (w 0x16a20dfc7251026 0x189428289af0316 0x11a40df895918a6 0x136c4ae88f30372) (w 0x402e84dd09be 0x11cc38885b102da 0x1d6c42b85690086 0x1624486858512ae)) (q (w 0x314c283886280bb 0x69c2b484db0e16 0x16144ab84970002 0x6e468989548373) (w 0x11cc3ad885700ba 0x6e602185690e22 0x6fe283853112cd 0x139c0dc909d10c6))) (q (q (w 0x1c4424b8001034e 0x255c2b4804308e6 0x6e6385805d0b0a 0x218c0e3c4531261) (w 0x2574657909d037e 0x258c38589590372 0x69c2c2895700ba 0x11cc38884970002)) (q (w 0x1d6c44085690086 0x227c0aa833c80bb 0x1b1c368834f0a1a 0x1ba45e187f912ce) (w 0x6fc0e388631052 0x40d38959213a 0x10c2398711092e 0x2c7c44089d50ad2)))) (q (q (q (w 0x25843ae8aa30eb6 0xd541bf41b992b6 0x2224319877d1eaa 0x114c12f88291002) (w 0x16cc3748bc30da2 0x71e4b084970ad2 0x257471a818712c5 0x79e2b480431932)) (q (w 0x25845c886e90309 0x79c3898462830b 0x10c38885b1096a 0x221431941e78ad2) (w 0x255c43185310a4e 0x275442b84970e26 0x1b04388875b08e6 0x17f42b48745195e))) (q (q (w 0x12400081a70086 0x27540c241f18d36 0x258c39b87110eb6 0x17f42b4869b03e2) (w 0x7c602489610086 0x1c4c0e3814d0b2d 0x25542fe8d1312b6 0x15a402184730e22)) (q (w 0x12402e875b13aa 0x14c425386d083e7 0x27540d38863083e 0x35b427384970eb6) (w 0x165c10c849f12a6 0x423984eb11e6 0x258438885b112c6 0x15a4021804912ba))))) (q (q (q (q (w 0x12402e81f30e26 0x7e668986c083eb 0x23cc7538f470469 0x7c422484e906fa) (w 0x1740f981f512c6 0x1244aa81f908e6 0x79c0f8c0430ad2 0x295c108815c83cf)) (q (w 0x6144b1415d9ed2 0x79c4ea84db195e 0x1c443ad847300ba 0x10c2fe856902ba) (w 0x79e34d81f10002 0x218a0f9c0871ce5 0x426c3848a6308a6 0x275400081a70242))) (q (q (w 0x1c4423984970eb6 0x4864b080430ad2 0x218c298852712cd 0x7c4689909d02d6) (w 0x137c274895d12aa 0x48410e88f309d6 0x40d38587052a 0x11cc24b805d02da)) (q (w 0x5ae02185690e22 0x6e20b6c05d0529 0x25540dcc1f11a26 0x5b410c88f309be) (w 0x40b589570b2e 0x1742b4804308e6 0x17425a81b882d7 0x25646a885a882db)))) (q (q (q (w 0x255464c895d03ce 0x16c42c3895702da 0x215c02185690e22 0x5ac000818b0eb6) (w 0x15647e6800a82db 0x2d1c10881e31156 0x5b42cb812120da 0x1742d8816b0316)) (q (w 0x402185690e22 0x48610881f280bb 0x172c3b38b17154d 0x3da409080851d0a) (w 0xcc4a8800102ba 0xd541f3405d80ba 0x2c1481982b304be 0x207426e8c0d144e))) (q (q (w 0x38fc4378b0110ea 0x1d948088b8e8243 0x4844a980b3195a 0x32bc58b895d1292) (w 0x7e44b189550b96 0x284439f86c10e6e 0x69c021856900ba 0x11fc693405d8002)) (q (w 0x450886c1032a 0x6ba090c05d082a 0x258c02e80010b9e 0x34c14a415d8e1a) (w 0x14bc00085cf0432 0x359c4ae40d380ba 0x17400085cf09ba 0x13ac06988f282d7))))))))) (q (q (q (q (q (q (q (q (w 0x25740ae8b9f08e6 0x15a44b185cf08a2 0x106420a80010086 0x71a069c12100ba) (w 0x3244297814d0bde 0x1b442298799109e 0x1234239896113aa 0x1c442d9875b163e)) (q (w 0x151c02185690dd2 0x576090805d1a82 0x256c2f88c9300a1 0x213c64885ed02ba) (w 0x114c5c8879910f2 0x16cc4ea8b1f0da2 0x32e4388875b08e6 0x350429786e90a8e))) (q (q (w 0x1234021856912c2 0x34c4a4812100ba 0x1740b28a9c80a3 0x15a4021847309ae) (w 0x61c84e415d8242 0x34c02e85ed1926 0x25620b2c15d12ba 0x1c5c4ad818719a6)) (q (w 0x1d6c58f888100a2 0x22240b2875d1682 0x136c3cc884f1722 0x25240ae816112aa) (w 0x15a438885b308e6 0x123406981210086 0x1a14259405180ba 0x23cc03d805108fe)))) (q (q (q (w 0x25740b0895509be 0x11cc2d884d702ba 0x402185690e22 0x34c4a4812100ba) (w 0x39cc8238e8480a3 0x146000805108ce 0x173c0f7821b0a5d 0x254404380851d36)) (q (w 0x17400080331ed2 0xc7425540d380a2 0x14bc386859482bb 0x58602e8419082a) (w 0x11cc26b88d500b9 0x4842b480d30086 0x3d5417c83fc82cb 0x25847f88e6912c6))) (q (q (w 0x25544ae81650b1a 0x204c26f84eb09d2 0x15a4388872508e6 0x48402e84150086) (w 0x254c10c88f301a6 0x59600081610436 0x5b602e87131a81 0x17242398be11d15)) (q (w 0x23cc0b2816d0b1a 0x10c2b481610432 0x34c090805d0002 0x25740ae88f282c3) (w 0x5764aa84dd09be 0x29c2081c1610205 0xc7410c816319de 0x326426f895d11e6))))) (q (q (q (q (w 0x11cc26b87110b62 0x36c20b0c5690086 0x15440e8882b0262 0x107404085b309d2) (w 0x1334268896311e6 0x255423d877113a2 0x144246800102c2 0x16540818951126a)) (q (w 0x1c4402e8419082a 0x1e143e6875b10ae 0x10c4ab847309ae 0x58e090856901a6) (w 0x57626b8a7902b9 0x5ac3ce8c1912c5 0x30c409389550122 0x29c40e881cf001a))) (q (q (w 0x14402e800102ee 0x58c2c6890d126a 0x21a42b4804308e6 0x4843c287cd0e4a) (w 0x994073416581a6 0xc7419182a105c6 0x257403d80a31926 0x25544fd8c9911e6)) (q (w 0x106420a80051862 0x10c23984d7121a 0xc74126902a80f7 0x27420b5ccb31926) (w 0x257464c895508f6 0x13320b5c04302d6 0x137c4aa847b0aaa 0x59403d816b11e6)))) (q (q (q (w 0x11cc26b815d0bf2 0x15a40b1858d0b92 0x48402e80010086 0x1ee08180d300a2) (w 0x5844aa847b0929 0x14bc6a080510002 0x1ec23984d700ba 0x4842b480d30086)) (q (w 0x8347468a7480f7 0x40e6a0852f1666 0x14403d818b14a1 0x15746f4415d8002) (w 0x135c701895503d2 0x83c479847313f6 0xb0c09080430ad2 0x40c2c6890d01a6))) (q (q (w 0x57453a805d00a2 0x27ca081c00100f6 0x40ae8103155e 0x7a2081c05100f6) (w 0x3a347018b9314ea 0x16541068473155e 0x402185690206 0x48402e8419082a)) (q (w 0x14403d80d30586 0xd8c080834880a3 0x166a02ec3bf0382 0x2a842bc407b8086) (w 0x40e1b0840281a7 0x34e2090c66f18b1 0xc14354415d8ae2 0x28dc3c2416189d6)))))) (q (q (q (q (q (w 0x23cc586893482c7 0x1e143e6812512a6 0x400c5ad41658d82 0x3b720b5c7352126) (w 0x5944a4816b0d66 0x9401580050186 0x59625a80490296 0xe3439a86b30805)) (q (w 0x1bf4061858902ca 0x148420b8503132e 0xb4012810716a2 0x19220b2c1090296) (w 0x5ae002816b1df2 0x3d8c2f383eb1ff5 0xdbc0ad838d0382 0x87c305415b8e6a))) (q (q (w 0x1884324838f02ea 0x22840b5894902b6 0x1d643928a65103a 0x59427b8d1d0f0a) (w 0x1bf436084170a76 0xac25a80490a42 0x2d4426b8997003e 0x162426a859d0b46)) (q (w 0xb401281070186 0x241a0adc1090296 0x74c0449017119a 0x3dd475c80dc82cb) (w 0x37649b8941128e 0x256c0b287cd00bd 0x39ec4a484b101ba 0x3760d6886280bf)))) (q (q (q (w 0x26e20adc15b20a9 0x188c4bf41659336 0x3c640b287a51c52 0x2644029817f132a) (w 0x22843de86f90a9e 0x219c49a885b14ca 0x1247b687850e4a 0xefa0b5ce7b12ae)) (q (w 0x17c161816b07ca 0x3428281250092 0x25fa006c1090296 0x3744e4405f98ee) (w 0x98c182856b09c6 0x265402f856f120a 0x216c53287bd0a9e 0x255c3c28725126a))) (q (q (w 0x20cc3b5405f9cf6 0x1b4c3b240dd9d7e 0x343a2805f0116 0x145c20d81690892) (w 0x141409284b50092 0x168c5a884d7020e 0xb44cb84d50b3a 0x56c084814b004a)) (q (w 0x153a006c15b161e 0x17e4d5856f01a6 0x14140928e7b001a 0x94016899712ae) (w 0x4240a58b5109ae 0x1b4c06e400d82b6 0x1e144a4808b1d66 0x24140e98089136e))))) (q (q (q (q (w 0x21542a7856f128a 0x21d44348a651436 0x13542ce84b50092 0x2d4426b815b00be) (w 0x52c012802d132e 0x49428289570212 0x224646894880bf 0x12d40248f670df2)) (q (w 0xae403e4089800a 0x3e441e0821b0386 0x24142f380890166 0x15e2044c005128a) (w 0x17c04480d38ade 0xac0618957024a 0x2d4426b8107132e 0xb426a859d0b46))) (q (q (w 0x56c084814b004a 0x564202405f801a 0x17c0f58e130382 0x16742d180c3001a) (w 0x52c012802d09aa 0x216c762400d8212 0x145c360805f8f0a 0x1240ad800d09e2)) (q (w 0x255c2828125096a 0x940168b51132e 0x17a006c1090296 0x1c2c4ab84b50092) (w 0x4940068e070d82 0x9401689970a0a 0x2522006c1090296 0x158c006405f9dba)))) (q (q (q (w 0x23cc670895c801b 0x3760b48b508113 0x12a20acc4851c61 0x2d442a784d710aa) (w 0x4240a18d7482b7 0x15c40ad416b801a 0x24340b58957028e 0x56e0848505024a)) (q (w 0x4240ad813b1ae9 0x2a04718815b801a 0x3db20b5c00d0212 0x13520b6c08b068e) (w 0x5ac00681dd02b6 0x4240b5819d1616 0x3ed2006c043001a 0x86c573831b104e))) (q (q (w 0x257416289c082b7 0xe24534416b91e6 0x6b664986c0830f 0x6be3ac88111c49) (w 0x14420dcc31b080d 0x58c29280f9185e 0x14c04a84250c4a 0x1d20b1c6f90f7a)) (q (w 0x1f3406581d10356 0x194c3c240758f6e 0x1ebc03a87ed1382 0x1aa433986711056) (w 0x1d617b84570a56 0x5c07887ad001d 0xb4c0e981d1019a 0x1fbc50d87b902a2))))))) (q (q (q (q (q (q (w 0x2d4c2f38075115a 0x194c392400f85ee 0x1fbc58089c10d52 0x3c43a886910de) (w 0x1edc065400f85ee 0x28544e0804f0fda 0x3a027c2f70506 0x3e040804f07e6)) (q (w 0x702027c7130165 0x1e1203acccd031e 0x17d47f340cb8e72 0x5462e18d1c819b) (w 0x4aa0c7c3c91fa9 0x217c35c4127824e 0x107428285668257 0xffa0d5c6070d96))) (q (q (w 0x258a0e0c1d1138a 0x40a465e41c38e6e 0x1b020e3cc490906 0xbc43cf41dd9ba6) (w 0x2840f441e785da 0x12fc56b84a883df 0x20455f8a1083e3 0x7e62418b8083eb)) (q (w 0x6962d5810d0349 0x159c64785a30781 0x120c0e184390ece 0x188c5e941ff8d82) (w 0x25c49e8941128a 0x1d9c336868312aa 0x10740178a231292 0x2040ff89770ace)))) (q (q (q (w 0x1c4c386847f08e2 0x2844808800b0386 0x7fe0fa86c10906 0x92c130840320c1) (w 0x1d92102c03115de 0x252473782051732 0x2a2454542078102 0x3b8c647807f040e)) (q (w 0x161c2ad85570ece 0x204808800b03fe 0x1a2c241847f03ea 0x1b0450887130bf2) (w 0x81473741ff8386 0x77604081dd1292 0x39bc15e85a50445 0x2a2412642058102))) (q (q (w 0x8144a482079446 0x161c4de846b03ba 0x120c0fa80810ace 0x1fc2ce8a9b0b42) (w 0x17e434581ff0b96 0x11fc0e18a110e26 0x81c3b041dd8d82 0x7fc54d81dd0872)) (q (w 0x7d404081c30e26 0x77636084831422 0x2c55a82470bf1 0x29bc78841ff9446) (w 0x2ddc0ff894903ea 0x1b040408a1103ba 0x106c2898b6c83eb 0x2ddc0fa800a83ff))))) (q (q (q (q (w 0x2a0eeca1103ba 0x7d650881dd015a 0x265c0a184c90ec1 0x7740fa8081005a) (w 0x3fd41a441dd8d82 0x7760ee8a1083eb 0x284414c81a30781 0x1d9a0eec6c103ba)) (q (w 0x15fc38842058b42 0x826117828c840f 0x2432105c3151291 0xbc437842598ae2) (w 0x21ca132c2b105ea 0x204c79b41fd83fa 0xaa2146cb710e4a 0x31b214ac759012e))) (q (q (w 0xbd44b0895909ba 0x1b4215cc95d12aa 0xb8e3148607089a 0xd218ac08714ad) (w 0xc542338a57033e 0x381c48983968647 0xc547b4888f20aa 0x1004727434792ae)) (q (w 0x21a403b8ad7011a 0x7ac02484b50ba6 0x3da410b88f30422 0xd1c4ab8a5708ce) (w 0xd3e447890c868f 0x15c41cb870b068d 0xc541a78f6912ae 0x2b6c3018c16868f)))) (q (q (q (w 0xb3c4b089630dd2 0x17a443a87ef011a 0xbac4a4804909be 0x25641e0840304ea) (w 0x7ac595870d0e26 0xc8c7b4821711e6 0x295c18a8467033e 0xc541a78dfb068e)) (q (w 0x67c2828cb4859f 0x73484e83330d96 0x11c44348a4f11be 0x25846fd81f10af2) (w 0x137c0f58775011a 0xd3c024821711e6 0x2f1c0278b2b01fa 0x3da444780ff14ae))) (q (q (w 0xc544a4831508ce 0x330c59240ff859e 0x67c024808d196a 0x1c140f584671292) (w 0x23cc07f8049096a 0x47c7428f69042e 0x3da41c88217023f 0x11a167c0ff1d0a)) (q (w 0x237c09f86c50a0a 0xdac0d0800b0442 0xefc77f8cad03b6 0x1b7c65188f3046a) (w 0x1bbc17583190626 0x7ac3ba8ef70806 0x42740288df303be 0x1c4c07f85f90f86)))))) (q (q (q (q (q (w 0x4fe1678087010a 0x1bbc36483691019 0x21407f8b730516 0x17e43e1813f010e) (w 0xb3c04380850e26 0x6a2019c03312a2 0x47a042c033010e 0x3fc0cf8085006a)) (q (w 0x6a423381df042e 0xd670380338066 0xcc0438b2b0351 0x255c282815c810b) (w 0x25240468b2b196a 0x7ac0198959033e 0x1c14479834f12ba 0x85c07f8049096a))) (q (q (w 0xd404281df1d0a 0xd659580b28067 0x8d2019c03308cd 0x7cc74d40498bb6) (w 0x137c47540338066 0x21601982c10902 0x17a207fc0330eb1 0x87c1e6411f8ae2)) (q (w 0x418c4228b74827f 0x25f435f8bfc82bb 0x3d7470541a98066 0x1f3419b82a704b6) (w 0x279450081a905b6 0x25b44a087850f7a 0x25f479d86bf125e 0x28920d4c0331fae)))) (q (q (q (w 0x39fc0d441db9232 0x77e2f789a68353 0x7ce10980a903c1 0xb42110c03305a5) (w 0xcc16642cf8066 0xb4601982d4859b 0xff2169c03307fd 0xcc0e742d58066)) (q (w 0x74e01981d2839f 0xfea0e8c03303a1 0xcc51c42db8066 0xc8e01986f8862b) (w 0x2f021a3c03315d9 0xcc388434f8066 0xdae0198bc286cf 0x1c8a1bac0330e41))) (q (q (w 0xcc39243838066 0xe3e01987268713 0x1d721c8c0330eb5 0xcc3c243978066) (w 0xe7601987788733 0x2c0a1cfc0331811 0xcc3de43af8066 0xf9e0198ade879b)) (q (w 0x326a1f5c0331859 0xcc6d943f38066 0xfee0198d7687f3 0x2ba21fec03308e5) (w 0xcc47743ff8066 0x104601989668803 0x1e9a20fc033136d 0xcc505442b8066))))) (q (q (q (q (w 0x110e01989e2887b 0x28d222bc0330ffd 0xcc48b44638066 0x11ae01988d288cf) (w 0x27da239c0331391 0xcc3e0448d8066 0x127e01989f8892b 0x4a251c0331475)) (q (w 0xcc50b40138066 0x129e0198a62894b 0x1e2a254c0331d31 0xcc64c44ab8066) (w 0x12de0198d6c8967 0x2a52260c03318d9 0xcc02544c98066 0x13ee0198a6c8097))) (q (q (w 0x417227fc03320dd 0xcc0ea450d8066 0x14460198b7883ab 0x2d8228dc03311e9) (w 0xcc053451d8066 0x148601989a8814f 0x4ca293c0331cd1 0xcc31241338066)) (q (w 0x142601985088a5f 0x2f62298c0330c69 0xcc3a845358066 0x15560198a728a7f) (w 0x10322acc0330fe5 0xcc160440d8066 0x120601984808583 0x2a3a2adc033158d)))) (q (q (q (w 0xcc5f9455d8066 0x160601989e88abf 0x30ca2c2c03317f9 0xcc1bb458d8066) (w 0x163e0198c3a86ef 0x21fa2cac0331949 0xcc84c45978066 0x111e01984468b37)) (q (w 0xaba2cec03313f5 0xcc3a442af8066 0x16f60198cf08b3f 0xe1a2e4c03315e9) (w 0xcc84443878066 0x17860198b348b9f 0xbe219cc0330671 0xcc13742f98066))) (q (q (w 0xd66019835884df 0x31da2a1c0330a85 0xcc3be45e38066 0x142e019850a8bdb) (w 0x6ba2fac033198d 0xcc2df41af8066 0x57e019815e8b7f 0x392090c0330241)) (q (w 0xcc62c40e58066 0x182e01988ae8bff 0x1e203dc03300f5 0xcc0df40798066) (w 0x58e0198162837f 0x702065c0330195 0xcc10341c18066 0xa560198294840f)))))))) (q (q (q (q (q (q (w 0x133a019c0330571 0xd12013c02f004e 0x80c25e42b9a0aa 0xd162b886148407) (w 0x3fa25ec69b14bd 0xe9416746159436 0x1fbc0e8862585aa 0x2dd407f87cd103a)) (q (w 0x18be0be8a008c53 0x146e040809f0a35 0x378231ac22f0499 0x1214516800500d2) (w 0x2c42428e310162 0x18745c48e3080d3 0x2c403487911bb2 0x1532034c485000a))) (q (q (w 0x16c404440b1953e 0x1b2a31fc5ab0c3b 0x18642be4649a13a 0x133426b842a8ca7) (w 0x1c4c2fc857d0d82 0x121437d85ab0b62 0x1dda2b0c5610086 0x2bc04f851b02d6)) (q (w 0x12142b085ae82d7 0x256c275800e8a37 0x2c2007c8f312ba 0x3fe446a841d1da6) (w 0x429c175816b02d2 0xe6407f885b0fde 0x56404080691292 0x14dc282851b12ae)))) (q (q (q (w 0x381c24285af0b56 0x121428d80091706 0x3bcc55b40b19eca 0x118482a9027135e) (w 0x255c0218e0d1cce 0x56405780050296 0x14dc28d80091706 0x16ac2e58a9b0b5e)) (q (w 0x3c49a416b890a 0x2cc112816b1ff2 0x27c03489490b96 0x146c0218159015e) (w 0x12142d785ab0a6e 0x272c1b340b18162 0x5a446a8d3d153e 0x10c0ac809f001e))) (q (q (w 0x16ac29b85b10a36 0x252424285af0162 0x245c18e0700d2 0x2bc49a84850a36) (w 0x2e0c2d7865302b2 0x3e242851b0012 0x15f422c85f91655 0x251a04fc00f00c6)) (q (w 0x23ca058c91f0a7e 0xe643e680b10b36 0x2cac289873116da 0x13443c884d702d2) (w 0x1467b8e13137e 0x18c0c98177090a 0x27c007819d0346 0x7420acc0691292))))) (q (q (q (q (w 0x1cc41cc87cd1776 0x3c595806a82d7 0x20ec338847680d7 0x25443ce8ea90a12) (w 0x42744ad895d1146 0x1cc41cb8b41025e 0x20e457589628a37 0x1ea4031819302ee)) (q (w 0x3c0d1873101fe 0x255c0348949013e 0x1f340e880110a36 0x1ac3988399079a) (w 0x25240bb804d096a 0x68c04f815900d2 0x67449a8043001e 0x1ae703804d801e))) (q (q (w 0x2db454d86fd0ec9 0x13451689bf0012 0x3c0358063090a 0x258c1ea8a00813f) (w 0x2524451892112a2 0x1a4398809f02b3 0x1ac0d1819302ee 0x185c2be4069801e)) (q (w 0x18c02684d500d2 0x2a007c485001e 0x218a026c00f1fc2 0x279c642856d0ad6) (w 0x21a41ce88430856 0x12e42a840638712 0x136c1ae82ac80d3 0xe3c25385d70a22)))) (q (q (q (w 0x16a2035c1fb0bc6 0x2340f8409f9b3a 0xbcc04682ce8327 0x1bc441839c855b) (w 0x112c24b8820890b 0x146e70c8c0a8973 0x127c45086010d4d 0xde43cb45378712)) (q (w 0xfe4239851107ba 0x3792288c3891026 0x11d46b140a38146 0x44c19a835e8ac3) (w 0x1f4c1e283730dda 0x8f43ef87930826 0x1964300852c8227 0x1e7c13288bb0bfe))) (q (q (w 0x224c1e583c507ee 0x1bd4340423d873a 0xe3c300852b1d52 0x2ab41b986ed0daa) (w 0x3dc3c78e3d112e 0xe2446888b3192a 0x13219ac39d1126 0x3ca4005435f997a)) (q (w 0x15f609285668a5b 0x2d6a19cc3390bfd 0x11ca2ebc2a10c6a 0x1002157c3df055e) (w 0x5dc0e84601846e 0x10947e583988c6b 0xd5422a83d08ca7 0x21a416a82d31c7e)))))) (q (q (q (q (q (w 0x40bc0e842d39026 0x11566398f1487a3 0x10aa339c5b10095 0x211426c84bf0922) (w 0xca469f467f8732 0x1aa415982d28653 0xd4416d42d38d56 0x8d2344c33d06e2)) (q (w 0x3e142fc469388aa 0x13c426846958536 0x145422285668d3b 0x3edc36844458282) (w 0x1a8e18e89488a2b 0x142235ec20f1751 0xaa407f46bf8bde 0x66461146c385ea))) (q (q (w 0x16c45f246e39236 0xff47a184a68ddb 0x99c0bc908c894f 0x1b041cc41799b06) (w 0x16402d850884cf 0x96c12a82cc8df3 0x4bc2a48c8884ab 0x1bee1888948859b)) (q (w 0x252237ed0451291 0x19cc1b3428b8516 0x1c1e1e384fe8ce7 0x3c22384c3570e1d) (w 0xdec2cf83f30e96 0xe3c3a9858487e7 0xe3e1bd83f306ce 0x1a21f9c8cf0d75)))) (q (q (q (w 0xff41cc832310b6 0x1c3e40e82da80d3 0x1e3a388cc570da1 0x1be40e84721850a) (w 0xd9c25c83fc8e47 0xf341918053002a 0x10341cc885b0a9e 0x14e2988948802b)) (q (w 0x136c25cc7ab1915 0x215c4218c850b66 0xe441ce836707fa 0x153e42b83908a63) (w 0x1c9600a880b0819 0x194a104c30d0411 0x3d8404881d100b6 0x210c64284db15ee))) (q (q (w 0xff40988a1b10ae 0x3fc1c8839d06ce 0x2522393c4250a5e 0x5dc2ae472f956a) (w 0x8b41e381328abb 0x74c098879b0f1e 0x21d440e8a1b0a4e 0xdd42bc817f0302)) (q (w 0x255481788f309be 0x23cc8178ec886eb 0x15e61cc884512b2 0x13742b5856d19fd) (w 0x1cc661284250a02 0x140426e8491196d 0x1c9c4aa4491984a 0x38e18880e28e67))))) (q (q (q (w 0x1ce64c284b3133d 0x336423a8c711695 0x309426e8491190a 0x1d1e4aa8501084a) (w 0x1ce23a4c4e707f9 0x2c8c24247398e66 0x1d3e13a82370bfe 0x128a3a8ca9f00f5)) (q (w 0x128c4b047538ade 0x1d664ae875792b2 0x281c215475b953e 0x1d8618e812a8ebb) (w 0x256a3b6ca9f06cd 0x6344ae476f8a12 0x25544a8892112b6 0x2a7c1ba8960831b))) (w 0xdd64ab895312a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14563901555),(1,220453289410566),(6,14161666199),(7,1695883),(9,747746613255447441372409577512),(10,4501401918583242743830),(19,936862535503896711),(25,74962256289203561597247535),(26,139101174456434),(27,1892438),(28,131955422773392),(33,33),(35,4381532852081048213366829793575056),(36,1139545407443239026),(37,76472675207523408401670200),(38,129207381909638),(39,139103724642491),(40,1777779),(41,96722736381093845670412320),(42,20272897302118196079244914038539501586),(46,8117409653533988569203),(47,932341891030114350),(49,20605508604063589800750042771244703772),(52,36875484517059763147890710),(53,20273181384611408569248523483573846047),(55,13208386729564038815782),(56,8670807446851644809239),(57,1135020365459718225),(58,900807896941625491),(59,1302574),(60,138550947881016),(61,131955220758616),(66,41875022812958481354941074736952238112),(67,1433759),(68,1585399019894177824),(69,15704932475),(79,120960708722802),(81,1085463728604979335),(83,563016481593196636),(86,12550594707),(88,76168156509477547672862750),(89,139102583791803),(94,4464512927989814886425),(96,995410427218190383),(97,117658348617879),(99,129206509060238),(100,927827294809628700),(101,28723617899),(102,8671010159969348993138),(103,8892267506061763010702),(104,127004197453847),(105,1585333595127021600),(109,1823999082314743823),(110,1085484072321605767),(111,9335174030107010637969),(113,1085493966584275117),(114,76471679362567156416512032),(126,139104932995265),(127,3539066),(129,106115020251312),(130,1139543212648046767),(131,113813212414094),(134,14765605011),(136,76473745654660274002067534),(137,4649870083188351113624715706251258299513126918),(138,12618608887587232473170),(139,9664602193),(142,99516406693921),(143,1585314902959194137),(144,37783433386487233576230954),(147,1841989291702673418),(148,869283249439776849),(149,1085497266796888209),(153,117277610963797497126060049),(154,14462634676551925514246),(156,118207768879242),(159,1121502421832638609),(162,1657386792527913033),(164,1504264403250921486),(167,72846414545774203305271335),(168,1139547609218253000),(169,113812742193227),(170,114852565098911132379734061),(171,130305752514731),(172,76170960549713332749156378),(173,1085473624813707417),(174,58032940707387591113433119),(175,4501550551669362319416),(176,1657386792527601681),(177,302091827771912939791471337494),(178,1135043459901522009),(179,120960373448863),(180,132505379938511),(181,579412159856285568130745622554),(182,1053963271567196283),(188,41210956509473238913606868997055578287),(193,2139948428184489377798),(194,7626800067015688746573870955954248),(195,1085473624411078809),(196,842260552030011537),(198,72544183180948034842239008),(199,94905178138068790072827933),(200,8670879544034477555811),(201,26599319866398691018670097),(203,936862531476611143),(205,1058448728715944075),(210,8117477221822117413002),(212,594269254159224484082668666898),(213,503677390377333134855980148529495246913586),(214,1085491768768553075),(215,7600707143788107522090),(216,139104395952301),(217,120959836577949),(218,70730646913613844503167147),(219,1085481322602963049),(220,132504104591520),(221,1135036313143730330),(223,4501523521824589799509),(224,19647110820264355939172366),(225,16912441459),(226,1139547611097399374),(227,9298240006267967496327),(230,626470506292979724547169566835),(231,1288047087694594070),(232,1288047087694594062),(233,1288047087694561294),(234,26297162157915291007500302),(235,435806883542358030672054009992),(236,94905178363248771642662938),(237,871582331102155829526009708623),(238,118205755318287),(239,8855491060922825105507),(243,1842007985212497967),(246,10551929455767118389273),(247,716157013214765191),(248,3246987288378746339342),(249,7637668203529170501777),(250,1139531664017473651),(251,37176867282106849570316305),(252,1139539912771100814),(254,11806208973589243469849),(255,1139528916916584648),(256,11806208973588706598929),(257,129661463334018364190367758),(258,139104060268699),(259,549505681166958617),(260,1058472369222705325),(261,97318121644078),(272,1360113478899384334),(278,222104838832168),(286,2304964595754370442882875466951168913727750758871679172647),(289,8892371099300633370793),(292,1085497266461483153),(298,1360118426701742121),(299,139104060350578),(300,10201276503),(305,871584749912809560241613758496),(306,37480722140570882396266543),(307,28724510835),(310,1139547610627449013),(311,4501361364196363853850),(323,17531121683048928624328710),(325,102815948431406),(326,72542633276076947644211232),(330,36875152376570203150221343),(331,213310893596689),(333,76473450479738993033724076),(334,8634040092485383184499),(337,1085463728806281351),(340,130868618266211813188427790),(341,60486364449180741304786930597185806368),(342,11142189240628413808657),(343,4612235493318202728474),(346,128655411011707),(348,102816082452594),(350,515044717463179285298995609736),(352,76170222544830298636025888),(358,1012735900725291188677219966999),(359,1360113478899417102),(360,1360112928808026126),(361,560846487607681651635434110033070532198432),(362,1441187618913386528),(365,1441187618913452064),(366,12323208724203830894609),(368,1035924683063902376),(369,113652235457531251960594505),(380,309521886523320208059554594833),(382,129206710657163),(383,111833423389855238023110759),(385,109415903936137792586604586),(387,8671010148973494280327),(388,33851841631294956146851856),(391,11806208973589243486237),(394,124523824041323385426673696),(399,869295894763405457),(401,549456748805799950),(404,1085494517749325969),(407,1058448728715903022),(408,139104060088434),(410,18882269968420259431996424453026237598398392839291116265226246),(412,2515320882982958146418694599032870),(417,7637794315315128295574),(418,37178269374285632734748697),(419,4612203968121884901405),(420,98968060182643),(421,224306345467980),(423,10551929440923711389721),(427,2312449737063961341988688030334999),(428,8295815049779761492790896289447968),(429,2361439975203838165016),(431,129207381917903),(435,67076384030752),(437,563016481593032760),(438,13024518340703362875439),(442,5030567482309192505522981127323679),(443,4501298313802184654873),(446,1139547061341233267),(448,297122838540062315287765139462),(449,3246987262537337356310),(451,7747992842361058353166),(452,3383418),(455,37783396371387599747809305),(456,3440762),(458,1099002567986659442),(459,3407994),(460,3506298),(462,3473530),(463,596758433233301074223644999712),(467,2495016175345255454312837679366158),(468,128656686407827),(469,106115221414045),(471,123623216985036756824997898),(472,11585104750433446281258),(473,11585104750433446281242),(474,11585104750433446215706),(475,549471593488007194),(477,788225052746457119),(481,228711304773754),(486,549456748805832726),(488,10552465430852086784026),(492,7637762792865307517043),(498,14161436786),(499,24181431293125797785845777),(500,562985691509030944),(501,10551893412126692425745),(502,309521886523369747656193867807),(503,1085481323139948679),(504,936862535235526801),(505,1085495067505336500),(508,11806479223652350337056),(509,309521584070535900715876286496),(510,67076115529760),(511,26599578080260235488075790),(512,517972787932479526),(518,549487538889867286),(520,549502933931933778),(521,216059672625224),(527,27716903019),(531,9298240006267967209642),(533,67076383965216),(534,25995004526041467670028294),(537,9335020891779043483802),(541,8560329705973458714759),(542,4501550553319300980824),(545,24181431311148993462222862),(546,534855084593329391959903723654),(547,549501283926147120),(552,1139543211104600221),(554,1139543210299138205),(555,563016481593065532),(556,8671005660219421343883),(557,983154),(558,136902150979737),(561,23879015370781403396653070),(563,549505680898916384),(565,549505681167351840),(566,128102769434758),(567,8560262142083443318919),(569,549474892694028320),(576,76169927396920721236754464),(578,4501523526773130453030),(579,14094123083),(582,517972787932512298),(583,3911074576429740081158),(584,479174403896110729694757221852861641785375),(586,563008783468134432),(589,87421577306235),(591,549465545972727846),(592,1540347076943732806),(593,307046006444898092689362976800),(594,4501514517922930090001),(595,72844274435201034436935712),(596,563017029536448541),(597,34155991687204313848217632),(598,106114953076896),(599,33853944816841031007215656),(600,1080969473349263407),(601,549501282852397088),(603,36876702119267168307052576),(604,846785444504077941287531642950),(605,132504104468496),(606,911200039874400415334211051568),(607,1504246261309063182),(608,4501550551669362262064),(609,1504245711217672206),(612,26599578080260235488083990),(624,4169342507561641214001),(625,1855545174051389472),(626,1058464123825021063),(632,116562259992721),(636,9335174030111238922385),(637,414374598507970577),(639,747746613439932897057971732522),(640,1585329197416046624),(644,549497984988561450),(645,28992946291),(646,10551893412126692392977),(648,117270416738143136689553440),(650,7626485627524630825473626742292504),(651,14295916658),(653,72846267097939997529555142),(654,1020135437826175646525613670425),(655,14161174642),(656,302093943761041154617943392288),(659,11806461178465904492561),(662,6161933183980342984842),(663,4501469473131100495894),(664,309521886265097328321653948448),(665,9298239943588489093232),(666,27716984939),(667,302091525724997545461501255722),(668,136355885244596),(671,563017028999577629),(673,2535603292888804274679759885295634),(678,1540279456911474758),(679,2809978),(680,1540279456911376406),(681,1540278906820018198),(682,24181431311140196295327761),(684,5682146662241431453718),(685,549502933931802674),(686,5718887023599782453262),(687,7600707143787033649178),(688,109412288162616966941990923),(690,109411608748178),(697,12618117929806504124441),(699,224306345377817),(700,69520835334984968270635039),(702,972895731106496535),(704,74962256181087483726626848),(705,36271058496239748084465688),(706,549474892694093856),(707,119311441690777),(708,136903761952921),(710,1053905540629528608),(711,4501298313801580666897),(714,4501514496480909844512),(715,72541969292400822319513632),(716,1139531664017686696),(717,10551749296938616569873),(718,549487538352627729),(719,309522188754829167557834375200),(722,927847636915314703),(726,134704470073458),(734,3394597262067920928797),(735,563016481592795165),(740,123315045836216285784637472),(742,932356185352691847),(743,4612235519709635936285),(745,871585959134056323021737222176),(746,1585333594590093344),(747,579425458483162829202853544070),(748,129205166882955),(749,139104664068210),(750,4501361364196363853846),(751,2039894),(752,563012083009577008),(753,549505680831807520),(754,193520221224992),(755,193520221159456),(756,193519952724000),(757,1585373177880715281),(758,4612231017211802509372),(762,9150269674777869680672),(764,15436898419),(765,15705333875),(767,4501523527323087593514),(768,752164366870962246),(773,11142315338119445266446),(775,124808731189362),(776,139102583742621),(777,8892380109248801398926),(778,2351226),(780,15235440754),(781,1761400),(782,1585399025061986336),(786,6491118808599484406086204083363854),(788,3894524720917927854921992234065934),(790,76473708756678420748140659),(791,4501275802401184669725),(793,931039717331005828323848421448),(794,1288114707726852110),(795,297139463225581012236298698758),(799,12987588802863103606816),(800,15235178610),(804,111834272426474686953177138),(809,4501469472580807770126),(815,139104664330354),(819,1062978719843836079),(820,71335294263840300300902575),(825,76469059641163218216747040),(830,33853944816841031007174696),(831,549482590416142350),(835,1085496717980688557),(836,792374110366181861467627921426),(837,1139539913509134509),(840,5132043903511762050329466895646862),(841,9335137978769936285853),(842,5132046387854321353888271600787571),(844,62871559003796005113151628),(846,954876934013198478),(848,2535600817008984088925786398326816),(849,132503030603822),(850,1657386792527921232),(851,1657386792527921200),(852,1657386792527724592),(853,1657386792259289136),(855,1693419988130136120),(862,118208171581585),(863,4501523526773063106602),(864,15704481907),(865,36876406755166664637276174),(868,76473708756678421083684979),(870,1693419987324829752),(871,16443400306),(872,1693419988130267224),(873,134704335839346),(874,1693419988130267192),(875,14020088513050138345532),(876,134702725021810),(877,14020088513050675347516),(878,8338874180054748971122),(881,869296994677686431),(884,136347831410803),(885,7674777890850203615367),(886,1585388572990169120),(887,1139544862251368620),(888,37480832969660159670714408),(890,14020088513050675216444),(891,11806208974139200765984),(892,549497984988176395),(893,132503030833198),(894,106115422855214),(898,131955220938833),(899,50180425807610790075323052444025741354),(900,2312449737063961341988688768753696),(903,1950094376806318112),(904,511804786775564539324742125443552307978287),(906,3246987288378746650656),(912,14352048806944638648326),(913,708138578656780365563720482827),(914,569514683580705694687202377750),(915,302092130003372351449593020447),(919,1058470170803527726),(920,7140235158587696201029661403766816),(921,510068172666289975547434106911),(924,4868347819558653410343523031711775),(929,14610379820359375208506),(931,3925396716718784801887259240753071221488484383),(932,549501282852347936),(935,596740297981154977609430163559),(936,1117024663346200698),(937,307046006444898092689362968608),(938,1085494515534741673),(939,614087777295518489641766027296),(940,614090803520786281438496096288),(941,614090803521191606505008152608),(942,72541378996590465425604638),(944,1085497266796880017),(948,9335169523761758757043),(950,1117010363520090144),(951,1053909389591265322),(952,1139528367362121843),(955,8855148803289835233310),(960,11806479192865622130720),(963,479173070429004671535811057711659683528710),(964,931043344219167655751412547668),(967,213856219643910),(968,8486466158039661658246),(969,216055242899462),(970,218254266155014),(971,213308745809960),(972,220457719136328),(973,222652312666118),(974,224851335921670),(975,224853617901608),(977,117657945956491),(980,3547451),(985,3318031),(986,37783396492987540009615392),(989,139104396075184),(991,9335174030111171772494),(994,626470202548864780849680572531),(995,3383583),(998,3514655),(1000,218256548134952),(1001,216057524879400),(1002,70730277978735121238950003),(1004,990879338726506630),(1005,1085494517682487497),(1008,3186987),(1009,16980475997),(1011,129206710821018),(1013,3481903),(1015,3547439),(1018,3186995),(1021,3350835),(1022,3252579),(1025,3350841),(1026,932333094467453063),(1027,14020088513050675347485),(1028,309521886338902304170252255258),(1031,13872496542763753201720),(1036,86748065148955690476503062),(1038,3547457),(1040,28110587807869520008265734),(1041,3285329),(1042,3318091),(1043,106115288629401),(1044,222656742391880),(1045,224306009833544),(1046,136355885244595),(1049,130307833077937),(1050,932333094467477639),(1055,299615645461887276137289482254),(1057,3481935),(1058,3514703),(1065,990909579994415219),(1066,3383639),(1067,3449175),(1068,27716902971),(1069,3514711),(1071,132505379938449),(1073,4575211411229903487004),(1077,13557522579),(1080,34156139315207796238442528),(1081,11806208973589243494429),(1083,517290344743235863483545633632387133505593),(1086,36574175493948582075686982),(1088,3449191),(1089,3481959),(1093,1040445326933483655),(1094,14905261979072161218600),(1096,8671005660219488985288),(1097,3481963),(1098,1139543212648177871),(1100,8633913987295756763182),(1101,33853944816845430664527916),(1105,128655343083563),(1107,16980344949),(1108,76171182131347190200262771),(1109,87971601817735),(1112,3416435),(1113,481918149437308975),(1115,11806208973589042167833),(1118,14161502355),(1120,14020088508102268911676),(1121,2040035),(1122,4501298318750389633041),(1124,16980287602),(1125,11806997106822568337440),(1127,132504104632497),(1130,1035945575999725773),(1135,3383667),(1136,120956816351346),(1137,19647258394225192691040270),(1138,76473708761179823500034248),(1139,1139522869333803122),(1140,1139543212782157992),(1144,11142887295272188502030),(1149,102816753819802),(1150,8855473062466562695215),(1153,98967926169768),(1160,5030631862445306618660444455690272),(1161,136353804386393),(1162,8486186887577791701081),(1166,1135024764043100249),(1169,1058464123824890010),(1172,963856092365529116),(1181,65289410679054060817121415),(1185,117657944973335),(1189,842274845479813235),(1190,1918659564040838266886),(1191,932336942758183047),(1199,581896201401813011123535929458),(1202,1135020368278282318),(1207,138550948356211),(1217,963883580156223566),(1221,129207784136843),(1225,32340684347767820887670790),(1227,129206509420686),(1232,8892393606303452627088),(1238,9298212923639857995875),(1239,117658348617751),(1242,111225787599529898595065903),(1245,1504264403250921542),(1247,113813011112078),(1248,11142342353119804121105),(1249,3383655),(1251,126451958292585),(1253,16913350779),(1254,106394622792125097779626016),(1255,3947895998188437635101),(1257,2398328957001978265617),(1258,3449209),(1259,3088705),(1260,549474892626919453),(1261,3383599),(1262,102815948423283),(1263,4381475898980374654106859228758152),(1264,1139547061005746291),(1266,549472143847866394),(1269,102815075917978),(1270,1139543212648169641),(1271,2892063),(1272,139104932823154),(1274,120958829617266),(1278,36573843430029008950460454),(1279,3383611),(1280,549472143847800858),(1281,1080990364070625361),(1282,13356510174086020554794),(1284,106394622638973023098208288),(1286,279798327561762288056119066655),(1287,129207381934287),(1288,12483256435),(1289,977397681265098894),(1290,14508844018487257410519054),(1292,19647258394225192422604814),(1293,3547423),(1294,37480722275694266527842348),(1295,37480722275687667310362664),(1296,102816418185331),(1299,11806425149669892284448),(1300,14508844018487257410486286),(1303,1585329197147168785),(1304,16711630971),(1305,11142315338119512449038),(1310,34456304550111119189278738),(1312,14020088512500382261301),(1313,116560246309013),(1314,1058470171608981619),(1315,76171182131333993711485042),(1316,1139543209829310579),(1317,129206509445262),(1318,1139543212648366288),(1319,1139543212648317130),(1321,842269349062525062),(1322,3121505),(1324,87421443301462),(1326,932341340871843994),(1328,111830139837875020363948051),(1330,3514721),(1331,34155401386890355515187232),(1333,1085495067438088337),(1336,10537361542),(1338,87421711769734),(1339,3099395317540793450536),(1341,8670987616130876784779),(1342,1139531664957218976),(1343,139102114128026),(1345,14020088505352482938909),(1346,121510599155912),(1347,7933032307878446350474),(1350,10671579270),(1352,1139528366019551347),(1353,2810143),(1355,932332543839166602),(1356,626472622171607639805522198643),(1357,16980353224),(1359,16644751449),(1361,3416445),(1362,932347937941610635),(1363,8855504637148823773299),(1364,6899802946928724983886),(1365,4612194984015730008106),(1366,213310893555784),(1368,87971601784979),(1369,842260551761551505),(1371,7453178208505624264726),(1372,1053945129088696492),(1373,106114885968032),(1375,102815008735374),(1376,102816283877533),(1377,3793251339715486174726322009661454),(1378,36574175471417386980343833),(1380,1062978718233223343),(1382,132504104665263),(1385,118208238706835),(1386,12322780866295170981919),(1387,3383631),(1388,2892111),(1392,71032029692171177501450355),(1395,132504104575136),(1400,9298275992726473170974),(1401,8892371093803075444872),(1403,12618036865563303231567),(1404,8486340030308973068315),(1405,120960709116018),(1406,132505715417264),(1407,8855414550312466382990),(1411,109412398870107956040917039),(1412,131955691233424),(1415,136354878636147),(1416,7637672709877576900742),(1418,1040445877024571527),(1420,1135019269840666778),(1421,911200040096166714914433204272),(1422,842269348861263986),(1423,3449203),(1425,132502963200105),(1426,12550815903),(1427,132505983983792),(1429,1761394),(1430,623996742093032377854448730280),(1432,1053957775351300234),(1435,623986767200290637597386104975),(1436,933974),(1437,842257801975742578),(1438,1085485721589465289),(1439,7932816108707785031814),(1440,3416427),(1442,113812741693455),(1443,106113543676046),(1444,70730056581745549841088627),(1445,12322888959833724805134),(1446,7895922620561037049995),(1447,911200040096166714917453103134),(1448,114363102060679),(1449,1585329197147226129),(1450,13651153631026661179442),(1451,111611974221965),(1452,9335137998013805895825),(1454,579418808948415062281202778248),(1455,1080969475833340048),(1457,1139543212648317098),(1458,792729753027199111),(1459,102816485294194),(1460,5132063720829809704225343093735539),(1462,139102315430088),(1463,983126),(1465,102816753729651),(1466,235308374245423),(1467,118211057508499),(1469,9150670557827942711496),(1470,120960373448851),(1473,963881381267652723),(1474,96218677321870),(1475,14362230873),(1477,8633913992245169840270),(1478,1085481323139809415),(1479,134702188085363),(1480,222659493994568),(1482,1085497268072218825),(1483,1135033562417815654),(1486,12550750367),(1489,8634112159971199967296),(1490,1657393389933232205),(1491,1116998822540869784),(1495,13023865234634620395537),(1497,139103993176218),(1498,792727003308638254),(1499,129206576603334),(1500,79167991570447),(1501,95667175546895),(1502,11806564761258609205280),(1503,14094540954),(1506,7464223873909382567510261274902572),(1507,1859799),(1508,1053963273178300620),(1510,224308761436232),(1511,7505387856700126030729720984199195),(1512,129207784300683),(1513,4169450606598021529670),(1514,13356005721448725102666),(1517,106114416091289),(1518,138542827675707),(1519,132505110650929),(1522,1585333595462623264),(1523,299615645461891771489036132384),(1524,10551803340134145040406),(1525,9187347846251589001358),(1526,1085497266461343889),(1527,139103993348301),(1528,968361341327909006),(1530,1657386792527921231),(1531,13577348635934797389872),(1532,139102986346610),(1533,8670987639222433071242),(1535,126455515504783),(1536,869291496649785497),(1538,114363102478471),(1542,13577312604387052888111),(1543,4501487471584208085018),(1544,13208413754460270772294),(1546,61147003124512628533347499552801423432),(1548,15054128499941211496480),(1549,1058459725308846237),(1550,11806479192865622065184),(1551,1085473625484820633),(1552,132503232192657),(1555,932341340871843987),(1556,98416425255046),(1560,968387733096882311),(1562,1010265460739090184216986771485),(1563,12953321521),(1564,1040445877024596103),(1566,136902151184556),(1567,132506923409578),(1568,111063224967282),(1569,139102986608851),(1570,9298240006267967611082),(1573,716152614832693382),(1574,87420973490319),(1575,297137346941367964621597106216),(1576,198463056855046),(1578,103674724075314193145274424),(1581,9298240006267967332527),(1582,990906281123987594),(1583,936862532685258887),(1584,4237642504136588206037513102334913111650738233),(1585,13577366650333239771215),(1586,16980582613),(1587,13556752411),(1588,14764564507),(1589,1139547610761756872),(1591,8892398124748231794858),(1594,13429788193594314154028),(1596,102816485163122),(1597,132504104468625),(1598,132506990485703),(1600,1085495067505336465),(1601,12550750355),(1602,1504253408134668358),(1607,130305953980587),(1608,916177787804466874361016139860),(1609,132506923581645),(1610,4501487472134567878682),(1611,13355992207350704087117),(1614,1049465718582927530),(1616,129207381516427),(1620,36876702119262770260467744),(1621,71031291772857637833588850),(1622,12550815901),(1624,15975173127648921772049),(1629,129205167038618),(1630,129206576603271),(1631,9298244509318174605513),(1632,12323118657709244276750),(1633,116010557792371),(1634,945869731537051763),(1636,534854176828936409132123234440),(1637,1040448076047851662),(1638,14832697501),(1639,1085473625417687185),(1643,579425459220793870582377201706),(1644,12618090908207934595091),(1645,139104396083376),(1646,1121502421899804825),(1648,1585329197415661585),(1650,1085496715766096047),(1651,28110587807869519404285958),(1653,139104932823221),(1654,108203325485551235583762470),(1657,96718677547955175890878481),(1658,4169360520861243195424),(1660,1121524413810245804),(1661,132506721845329),(1664,8154433776309922652310),(1666,114912522731674),(1667,53199119357155448965939336),(1669,113810124972060),(1671,932333094467485841),(1676,113809252556943),(1677,134705946730703),(1678,1139547609688015048),(1680,569517707961641409315949715604),(1681,4169450597799847788561),(1682,1751932692720738310),(1683,111064097464474),(1686,14020088512500852293692),(1688,1058448726903808046),(1689,13577920662914649129008),(1691,106113610752145),(1693,9298244509318241714379),(1694,76171514199766512648708300),(1695,1085494517749383337),(1699,1072093251404970791923085475871),(1702,139102651064474),(1703,2140056527769685803014),(1705,4169432583403485921312),(1706,4169450606598625550368),(1709,7261726632733512488302100442046562),(1712,1139522869333844115),(1715,139104395952333),(1716,65289927264466360981422215),(1719,34155548960842945191600160),(1720,4169432583401338306577),(1721,1085473625216540847),(1727,9335137998015349252265),(1728,113648177664781274600841272),(1729,1049465168827113642),(1731,14352084835742194417670),(1732,1085481323139833991),(1733,1085495067773632657),(1736,7545972485668694533214476156960818),(1737,13893197930),(1739,96768164479022),(1740,16912195613),(1741,16912711773),(1743,136350113390681),(1746,842260551828660366),(1749,891425031574052344718489354278),(1750,716158662683582609),(1751,87421309050969),(1752,1842004685268148230),(1754,1747432393037717551),(1755,129205167022126),(1757,1819489987075645487),(1758,115462278439071),(1759,1053963272909848659),(1760,720663361352769670),(1761,1085495067438227601),(1762,136902151151776),(1763,12550750365),(1764,12550750236),(1765,1892472),(1766,2039910),(1767,792729753027223687),(1768,1085463728873414798),(1770,113809185431598),(1771,3894678253593903689401101198688392),(1773,932341339932188810),(1774,87421443268750),(1776,1035924132972314758),(1777,896312544523829383),(1778,1085463728604979342),(1779,14564368538),(1781,139104932954226),(1782,106114214731921),(1784,106114483224721),(1787,16644890713),(1788,1892441),(1789,729113),(1791,67133518580785546534603821227201364008),(1792,1823983689688825871),(1794,87420771901521),(1795,1892466),(1796,1139543212648169648),(1797,10551803340134145040398),(1799,136905037275306),(1801,86871888756769),(1802,968388282986668167),(1803,139102315413658),(1805,1585335794216992797),(1806,181972664418344),(1808,10551893420373096783894),(1809,1085497268072161425),(1813,16980541533),(1814,7969808679346279465096),(1815,102816082509963),(1816,113813010727054),(1818,16980517069),(1819,1053969871657287846),(1820,87971601719435),(1821,129207784562858),(1822,31131758528153741401669642),(1823,1585329197147611168),(1824,1085494517279621265),(1826,936862535235256395),(1827,132504104665261),(1828,1121502421899878560),(1829,102815075917981),(1830,4169432583401271197713),(1833,139101778206877),(1838,1049453076279795854),(1839,34155401386880458299793430),(1840,1040445877024710791),(1842,1049465171377447046),(1843,1035947225669755014),(1846,4612194960923368480800),(1847,927828394320977935),(1853,12886196257),(1854,7600896314770914394139),(1857,129205166882862),(1863,842269899086971035),(1864,102816149790890),(1865,34154552733070276633559054),(1867,87421443252359),(1874,1116978479696125980),(1875,1085494517682217105),(1876,13355929156955920621615),(1877,1053955573241077907),(1880,932341891634372743),(1882,842271545871089778),(1883,102816350888050),(1885,19646963250823611354791942),(1887,96768768532615),(1889,132503232192558),(1893,111225640025577860217970735),(1894,1378133375638200343),(1895,179773641162792),(1896,139104396075228),(1897,9187564032779678744752),(1898,139104932954293),(1899,136902151110825),(1901,139104597450987),(1903,1121524412400894064),(1904,7600923335263932358715),(1905,120960373448861),(1906,9298280541963685331113),(1907,129206240559238),(1908,79169199677487),(1910,129206576603278),(1911,932356183070220359),(1913,136349643120727),(1914,1117024664621293736),(1917,1080994218401956011),(1920,14094123101),(1923,16107814993),(1924,4464634533977860276256),(1925,129206173147179),(1926,85765866643483),(1927,2089234281818527575651939109789706),(1928,113260301246479),(1929,16980353052),(1931,12322888959833657434129),(1932,23575750664013640577925126),(1935,32946106614377654348218378),(1936,9298086840439994327101),(1937,933990),(1938,121509659500714),(1939,102816485367922),(1941,1085494517749522601),(1942,1139540461050306720),(1944,128104447197230),(1946,1121528812259319953),(1948,4501514496481178279968),(1950,3172948079714691530758),(1951,15089729419808786939933),(1954,139102986379445),(1955,139104395788469),(1956,307042983687456023622700843014),(1957,25390246441301327309316143),(1958,224306613780509),(1959,299609599688991978583224606749),(1962,4612104892779514535976),(1964,1085481323140030609),(1968,34759827421229969580310534),(1969,105563720744993),(1970,15704998011),(1973,1139544862251368629),(1976,15704481851),(1977,128655411290235),(1979,1080963428250927248),(1980,1085473625417654417),(1982,16912957563),(1984,105563720712225),(1987,13355992207350703988813),(1988,1612345298024603689),(1991,1135043455740772441),(1992,1135043456009175133),(1993,1135020366264770638),(1994,1135039057962598493),(1995,869295894964707473),(1996,1324114368828596230),(1997,132504104444049),(1998,8634112156672665083962),(2002,9298239962828331688015),(2004,34155401386895302713409567),(2005,1058470170803527819),(2007,9298244509318174343337),(2008,869289297358069913),(2013,7637668203528969142410),(2014,129207046324394),(2015,1080949682140225564),(2016,1080972771884908625),(2018,932332544376094859),(2020,129206508961863),(2024,1135039055748030576),(2028,1585329197147217937),(2029,12322934004626561294350),(2033,9298240006267967496339),(2034,1139531665829879979),(2035,1058470171139063982),(2037,139102315061402),(2041,113809051148334),(2047,1058459725308936346),(2052,96768432914478),(2054,120960239394955),(2055,9298194926832661831741),(2056,120960708993171),(2058,12550668447),(2060,114856807863553935649808413),(2061,109412398910643651826237482),(2062,1035941726299480203),(2064,932332544376094855),(2065,968387730009702535),(2066,1058472919917772935),(2071,113259361591311),(2072,1932092624492707862),(2073,34155991723241357808361504),(2075,1139543212648112304),(2076,14315218372491477352488),(2078,10603470877),(2079,869293695672983697),(2080,106114617417873),(2081,1121502421430042769),(2083,106115422740637),(2085,139104396075208),(2086,1121528814205796521),(2088,129206509035667),(2089,132504104607790),(2090,2039922),(2091,9150638968851158327395),(2093,79724190687278),(2097,12322785372643577421855),(2099,26901403531150036876476422),(2100,13651540942794041221170),(2101,968380033428308121),(2107,75264635254997320633229446),(2109,12987070844371237863453),(2110,869282149592932502),(2111,120959836577951),(2113,9335174030111171543185),(2114,132503030800430),(2117,586846450401634976841080094856),(2119,96768433111086),(2122,139101778436253),(2123,93469629595694),(2125,136352327991353),(2126,128658296430691),(2127,111834272426474687020556370),(2128,12618117938602933084182),(2129,9335137999114122969294),(2130,826972057051852366034575286295),(2131,11142887365091176865806),(2132,136902151151792),(2137,1040445325121503367),(2139,1139547611030438069),(2140,1139540460647653546),(2141,9335137998015013806255),(2142,70126220951338424833982641),(2143,936862535235395729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dce5f28a550dad 0x14ba3bac07112a9 0x255454f89591efa 0x1854286477992ae) (w 0x268c0b1898c8a1b 0x25520b1c0150ade 0xb341a546158a62 0x1dee1fc8db4859b)) (q (w 0x8fa0fec37b03f9 0xbc400b87930fbe 0x11e400c8ad4802f 0xeb46ff88250f36) (w 0x4240a5423f85a2 0x4260ba816f0076 0x22320a5c81d05a9 0x1e6c0998527078e))) (q (q (w 0x38043fc41758f1e 0xc5c69f437b867e 0x30744eb86d0862f 0x1ae435a82eb0c42) (w 0x2f7c36844798dc2 0x235c40e89d5183a 0x11e433686db11b6 0xc5223cc6e10796)) (q (w 0xda182c30509d6 0x2a7c25b43158ade 0x25842f18b38896f 0x13fe14084fe8a4f) (w 0x6040bf8017047d 0x1fbc1918399108a 0x9bc17682f101fe 0x16dc2f340178cfe)))) (q (q (q (w 0x15dc60c423f89b2 0xdc611f83710f3e 0x19f200bc017131d 0xfe422b86db0b6e) (w 0xbb400b83cb0dc2 0x1fbc40e862505e2 0x5e1c488d101fe 0x263c692877b07d1)) (q (w 0x207400b80970126 0x17c4648401781fe 0x19f678987668c4b 0x1a4a35ac6830792) (w 0x32626b80c9172a 0x382c06487e30bcd 0x206c3e38a65205e 0x1a0c35a82d51026))) (q (q (w 0xbac4a88d7f0622 0x32671a86831342 0x3244a48e6f0c51 0x38d434189a105d6) (w 0x3264a8873f0392 0xfea16ac3e912c5 0x1c4c1ba8a9f06e6 0x25844b189510796)) (q (w 0x22c400b40c98192 0x1cfc0e4826f0786 0xc46711904a802f 0x213c31243758d06) (w 0x2e443cc856f10f2 0x8fc2ea85b3030a 0x2a8c4ea8a651a5a 0x205440b881b11be))))) (q (q (q (q (w 0x2f921fdc6e11026 0x1c4c4ab8a9f030a 0x235c53289d50baa 0xc2415886db11b2) (w 0xfe460e878104b6 0x258c1e586e107f6 0x5c39f864f0bfa 0x25441ba89610c9e)) (q (w 0x17f434d80c9018a 0x3b3c218401792aa 0x218c33f8c85012a 0x1c7c2c2830f078a) (w 0xbec1808a1d17ea 0x148440988a1108a 0xe642f1857b0aea 0x1374259842b10b2))) (q (q (w 0x193c2fe896112ba 0x1d144a8873f002e 0x31844b140c992aa 0x228446880790e3a) (w 0x12cc42c857b0aea 0x1cfc00b896112ba 0x5e4aa80c912a2 0xbb40358d252071)) (q (w 0x9bc314813105e2 0x1ae2b7809700d2 0x21a46d8823f0695 0x1a41c483cd012a) (w 0x381a064c73b0646 0x12cc0354017802e 0x135c2ae406b8ade 0xd7a1fdcae10102)))) (q (q (q (w 0x258a218c8951536 0x14865ee856f0f6a 0x222c02685b11536 0x120c3ed871312ae) (w 0x1341fd85aa8abb 0x14842b785b106be 0x1574389843112ae 0x5c24187db12a2)) (q (w 0x20452543fb92c2 0x21a442c89508a43 0x16c4389895717ca 0x2524654895c8abb) (w 0x13426b888b1422 0x2584241855d06be 0x254c703801707f6 0x13d426640178086))) (q (q (w 0x1b043b643fb886a 0x7ec2d880170e26 0xc261bc830883f7 0x1b843c083f902aa) (w 0x310c3ea455d92c6 0x1572312ce351792 0x204c03585e309be 0x254416a838911a2)) (q (w 0x18944aa895b12c2 0x17f434d871312ae 0x1ae0fd80170d82 0x1b044ae83150965) (w 0x1ac4b08955002e 0x15d460c406b8086 0x7ee11f85d51056 0x18ca035c06b12a5)))))) (q (q (q (q (q (w 0x1b7c44384550892 0x1d943e98921046a 0x1a6c1e383c906fa 0x32721bec37306f2) (w 0x1ae435d868f0542 0xc5c1be847305d6 0xe2445f800f0bfa 0x196a150c6c10096)) (q (w 0x434239847104ca 0x30e4753800b06fa 0x25244518cb111e6 0x1d1402583730542) (w 0x125c285800f0bfa 0x22fc4348be50b62 0x256c2f184d70712 0x1b0438989570ade))) (q (q (w 0x61422986d08097 0x12c4b186e10543 0x17f42f18be50ade 0xe2445f88690d36) (w 0x254438989570d82 0x7244b083c31682 0x12e03580170d82 0x218c20e85070a99)) (q (w 0x138c26b84e709a6 0x21a42f18be50ade 0xc5e1cc885b0712 0x148c2708c1d13b2) (w 0x178c1c488131996 0x2ac361894888ab 0xdcc47984550102 0xe244ae84b7060a)))) (q (q (q (w 0x1c4c4ab895112c2 0x1ac00b86c10096 0x18ec85e86ba802f 0x254c02180168097) (w 0x1a3c02440179c0e 0x1142024c7670eca 0xf243b289210cbe 0x9bc7708c9480d7)) (q (w 0x11561e4862e88a3 0x12de49085cb1da1 0x9d44a8873f08aa 0x138600b85f916c6) (w 0x175411e823b0669 0xbb417882810c16 0x19fc314892d1266 0x25c57c817d0302))) (q (q (w 0x21a400b81c904de 0x3fc3f78389117e 0x261c73e8450847b 0xc2211ec23d0392) (w 0x76422a82a707d6 0x8f44ec817d061e 0x1f341c488131242 0x1b0407f87a90732)) (q (w 0x1b1211ec96112aa 0x172c5e48505114e 0x2c7c4a8909d047a 0x38d427086c10722) (w 0x293a11ec69b002e 0x8f400b85f90906 0x7fe59e81fe8613 0x42742b38505179d))))) (q (q (q (q (w 0x2040e9812500a2 0x35340b4843309a6 0x2c7c1cc87cd02ee 0x3cf2187c6c10722) (w 0x63e0c781fd0676 0x19f219ac5cb0ecd 0x195c142866d031e 0x744008909d0a12)) (q (w 0x204c2a3830f079a 0x1ea41cc87cd0712 0x10ba0c7c6c101fe 0x9f42a6840f091a) (w 0x1e5c41885050b82 0x34946d885a910c2 0xc3e2d8817702fa 0x1bc43cb87210cb5))) (q (q (w 0x4bc1878055078e 0x541b983790262 0x15bc5f284970ce6 0x1d140c789570bc6) (w 0xe2443484b50d36 0x1b044ad839910b6 0x135c2d88c5c831f 0x7fc4ab85e317ca)) (q (w 0x3c71a818f08e2 0x2d04360838910d2 0x72436080170786 0x8f4184895112c2) (w 0x8f604881d0831f 0x22842ba857b1829 0x17542ba8c148613 0xc3e26e84b30a02)))) (q (q (q (w 0x25744ac840f92aa 0x63c4b0864f0e8a 0x1cfc42c88a110d2 0x3efa217c01712a2) (w 0x3bb41af80ab0b96 0x256431186a509ae 0x19b413a845512ba 0x3f9c24186650cd6)) (q (w 0x1cfc42c88a1085e 0x63c4b085f912a2 0x6c089442f802e 0x158464b82fb0602) (w 0x137428084471822 0x255484e8ced0baa 0x2d041c4886912b6 0x1b041c888810c46))) (q (q (w 0x25444b0895d12b2 0x72436083c30066 0x44e00b818f085e 0x10b217dc4ff1339) (w 0x11ac291857b192e 0x135c278858d0bc6 0x3c7a180c4b50d82 0x8e428483c5011e)) (q (w 0x228c14686c31d96 0x6c18083f11292 0x42746768c11083a 0x2d04450895b11e6) (w 0xc1425a81c90786 0xe4444089590712 0x25844ae80170d82 0x63c217811312a2))))))) (q (q (q (q (q (q (w 0x1b6c1bc84ae8227 0xf2c3c083f9031f 0xb544b186e1047e 0x1a6c4a8895512c2) (w 0xe2446888691026 0xb56327811312de 0x2a8c1da8c670dad 0xc06409881513fe)) (q (w 0x255a217c11312c5 0x16c46938773167a 0xed40bb85ab1632 0xf2c36d88db0f52) (w 0x19b413a89630dd2 0x324c24186650cd6 0x5c2fc896112a2 0xb5616a811312de))) (q (q (w 0x15d42bd8c610da9 0x10f445088bf11a2 0x25a431186e10712 0x25bc4b8896d12e6) (w 0x10f42bd8c60876b 0x228446885b312ba 0xe241f6858512b2 0x2a228c6e10796)) (q (w 0x3f8c0e38455801e 0x258c2288960838f 0x44c4b78017076a 0xbe427642d585aa) (w 0x1444053842b0cea 0x1fd44118b9103f6 0xcf43fb87f90ff6 0xfe417186c701f6)))) (q (q (q (w 0x299445f8881163e 0xe241c8869b103a 0x142c37080cb0822 0x25cc4b48f9d076a) (w 0xbe64b7897112d6 0x18a444b82ed0d01 0xed613780971a4a 0x114613e86770cb1)) (q (w 0x23442db8373031d 0xe241f483ed0b0a 0xb8c53b418f8796 0xde40aa909d12b2) (w 0x22042db85b306e6 0x16140c788bf11a2 0xf2c1c4839107da 0x1a6c21789610dc2))) (q (q (w 0x44c16a82f912de 0x5145e64155802e 0x26c446083590cde 0x234445089a31356) (w 0x1a844d341458712 0x29dc2f782e2831f 0xac40c785ed133e 0xfb436d85b70b66)) (q (w 0x96c0a286e107f2 0x258c1e583e90f02 0x204c45f88d11102 0xbe40aa83890722) (w 0xb54089896f002e 0x196463a85088227 0x227445d8d910742 0x2c7c1e283c70f3e))))) (q (q (q (q (w 0xac432c41458722 0x36c284415584fa 0xe8c1d083cd03a2 0x8b445d8d910676) (w 0x1f341e283c70f3e 0x36e1c88b1f0732 0x2fdc35582b3143d 0x188c1b9837907ee)) (q (w 0x3e1c33886a4831f 0x44e08989528563 0x2794079833700a9 0x41a42d442b3879a) (w 0x29c36d85b10746 0x134a053c1770dc2 0x4cc27642d582d2 0x2bdc2a683c70846))) (q (q (w 0x349428288490f2e 0x4c41b983790b52 0x156433985b1092e 0x255c2b785e317ca) (w 0x204c0bb89591656 0xe6442d838910d2 0x4ce08980170d36 0xbe6282857312ad)) (q (w 0x25444b0813312c5 0xd662b787588267 0x44c4b08b2b12ae 0x5b2099c133002e) (w 0xe8e2e588e11da2 0x21a41f6cf0701a5 0x364c2b7811510aa 0x27c282895712c2)))) (q (q (q (w 0x172c7f583a30b56 0x1d040be89211efa 0x5c0bb813312a2 0x117c5bd41338226) (w 0x5d604181748747 0xe8e34183a31499 0x45404885d519cd 0x122217cbe512aa)) (q (w 0x256c02a806b1eb2 0xdcc1bc842f1dda 0x19cc26b85b1092e 0x23cc54f85e317ca) (w 0x2cac4ab812f02ea 0x44040885b10d2 0x25841cc87cd03a2 0xf341c4881312a2))) (q (q (w 0x12600b81130266 0x255c4ac875312b9 0x44c4b080491656 0x33d2024c963002e) (w 0x2522035cd550ca2 0x42844ac442f8ec2 0x1f2442b84b50eea 0x5c0898b2b12ae)) (q (w 0x44c038445f9eca 0x258422f81cf1eca 0x2eda22fc0490266 0x3d944aa88950746) (w 0xe8e024845f002e 0x15bc8508e3f133d 0x1f1c42b886912c2 0x255c3ba81cf0f92)))))) (q (q (q (q (q (w 0x4cc00b84b51656 0x75222fc3a30226 0xe9c4a480b71f92 0x2de5078505009a) (w 0x2dc2a980811f91 0x25743768a0f0a0a 0x1f1c43487c910ae 0xd7a05bc951039e)) (q (w 0x34c0eac5b109ae 0x257c27843a797ca 0x5d4776879111e6 0x207450d81d10102) (w 0x4bc4a883a710ea 0x255424180b70262 0x117c4b08b2b12ae 0x44c0248133002e))) (q (q (w 0x3d944b183a30392 0x36ec28840178092 0xfe40478e010f1e 0x130a024c3891026) (w 0x2de0988b4b091e 0x14145e6844b0a99 0x16c40e585a9075e 0x2a7c5f285e30ab2)) (q (w 0x21a40bb818112c2 0xe241cc885b0f9a 0x254439d8b2b12ae 0x28f2099c113002e) (w 0x28041e6837301e6 0x96c099896113ca 0x1cec1e583e90b0a 0x5e089801712a2)))) (q (q (q (w 0x10c444a8c7d0a35 0x44e2418b2b0d06 0x1f9c063851f1bb5 0x5dc55b4133801e) (w 0x5c4a94175839e 0x12cc184846a802f 0xd5c1c143098712 0x15bc57b43578ade)) (q (w 0x3fac04f850512ae 0x10c00b409f8b96 0x30440558190802f 0x64626684d1083a) (w 0xe8e4b8873b1371 0x74a225c70b002d 0x6046d88127012a 0x117e0c08f0e83a7))) (q (q (w 0x16aa247c5b10b4d 0xadc3dd44af988a 0x1c9a15bcb630536 0x4c46d884e18696) (w 0x1f3433f832303a2 0x136403144ed8732 0x7240d484e1034e 0xe6442d842519b2)) (q (w 0x18a0d3c0171462 0x21a40d384dd186a 0x109400b8a310712 0x18c11f84e080c7) (w 0x13b404a80910f3a 0xe24434842519b2 0x5c518839910b6 0x69e2388ad480c7))))) (q (q (q (q (w 0x1094200814f0c0d 0x420c4ac895b213a 0xe444408579063a 0x15a4399414f9462) (w 0xed20d4c985038a 0x177433f8ea90262 0xadc788895b213a 0x25440d4814f1292)) (q (w 0x1a6c3a2870d12ae 0x112c2fc83c31682 0x53e00b8a310392 0x4c46d8823d0f39) (w 0x8fc064834b19b2 0x25644b18733084a 0x216c3e6838910d2 0x255c4a889550732))) (q (q (w 0x28c4225814f0e1a 0xb4c239414f802e 0x5a0d4c3891142 0x18c4aa423d8e1a) (w 0x8f44ab895112b2 0xb32031c14f0896 0x1ec78380c9047e 0x21a44aa895112c6)) (q (w 0x3261cc88450712 0x18e00b806320a9 0x23ca0a7c13f1219 0x3c1c26f86391902) (w 0x52166c95509ae 0x14ec08442d38ade 0x87c3ea8bc9104e 0x23cc6b38a4916b2)))) (q (q (q (w 0x135c26f85b112c6 0x178c5f2869b030a 0x255c3a88a9f135e 0x1442fe81c90e26) (w 0xe2443485d5117e 0x4264b089551422 0x252481790411241 0x4242ee832317d2)) (q (w 0x25444aa83990f9a 0x211485241099422 0x255c1cc842b07fa 0xb3450889550e26) (w 0x53c4a442cd8212 0x17742b888f3029f 0x1c4c4ab80690a1a 0x25545088109059a))) (q (q (w 0x2d141fe40699c0e 0x27bc0ba41098646 0x87c04188f282eb 0xdbc229816f1ec2) (w 0x151436f86af0da2 0x106c2a685190236 0x2c23d841d086a 0x20458a84d109a6)) (q (w 0x46e26b800f00a2 0x2c21a811900e9 0x86c0078b1509a6 0x28cc7cc860a80eb) (w 0x23cc7ec895c8233 0x4644a480ab02b6 0x24843c987df00ea 0x46c0e88e0b0302)))))))) (q (q (q (q (q (q (q (w 0x135c4ad85b1092e 0x2a7c2f183a717ca 0x494098812f01a2 0x22fc43485fd0392) (w 0x216c3e6895110b2 0x255c07f87ef0732 0x258450880690e26 0x103420e810880eb)) (q (w 0x1c4c4ab8075153e 0x381c3858a1100d2 0x2584169895680d3 0xe9c2b7817480eb) (w 0x47411a41098906 0x10241898319061a 0x341c600411983d6 0x10c034411b8076))) (q (q (w 0x228c555896280d3 0x47684e895b12ba 0x13c415e8461099d 0x170c54d85c70102) (w 0xcd449081a51c16 0x2704336847111e6 0x42744ae85ff0cba 0xe643e6828112b2)) (q (w 0xe5c5a080ff0fde 0x3c0e48069023a 0x81c0f68b6e82df 0x24840d2890d0b62) (w 0x11c44798335043e 0x17fc32e89c10cda 0xa044ac909d12ba 0x3fc3f783990f9a)))) (q (q (q (w 0x1a408e83971682 0x256c0b7800f0392 0x19b433e416f9ee2 0x256478885ff1c16) (w 0x1f340b782810392 0x3dc44ad811d0732 0x1baa0b7c04300d2 0x147c27a800b1a32)) (q (w 0x5d600785af1a4e 0xf34052811b135d 0x8740ba817714e2 0x3c340ac40a58392) (w 0x14dc23882eb014a 0x258c3378b070cb6 0x5bc59589570192 0x23cc4ac83971682))) (q (q (w 0x256c140895d1382 0x3dc407f87ef1292 0x1d4c22d40a580d2 0x257405287450237) (w 0x2cac4ab8f7112b2 0x296034894902de 0x172c19a8a050b55 0x29602180a482b3)) (q (w 0x1b2c4608505091d 0x2f541d683a508e2 0x5dc4ac909d0242 0x72c1d785c882df) (w 0x41544b08075153e 0x6040b78b2b12ae 0xe24468895d12b6 0xe4458f83990f9a))))) (q (q (q (q (w 0x1a47b883971682 0x378c6f041ed92c6 0x33744b0420789aa 0xc6410e8623121a) (w 0x634631823f20ce 0x81c4aa807b205e 0x2f5413a828508e2 0x2944ad909d0242)) (q (w 0x2284434895d12b2 0x3dc41cb8b410712 0x636008808100d2 0x172412d880306fd) (w 0x2a7c699815f1482 0x255c1a7905512c2 0xf340e8818d1656 0xfd44b1866f03da))) (q (q (w 0x22844ae895912b6 0xe643e6838911a2 0x3f620afcf7100d2 0x156c5959055153e) (w 0x14141d686df11e6 0x3fac0ac87652082 0x5dc0be89210b96 0xe5c5a0838910d2)) (q (w 0x16c41a58366831b 0x124c02b87670f3a 0x7b62ff848d0cda 0x152c1ae8c110de5) (w 0xecc36586c70a0e 0xd2c6b88f18857b 0x1214158825309c2 0xaf419b87970c4e)))) (q (q (q (w 0x9f43c7879d116a 0x228409781ed050a 0xe4458f88810712 0xe5c5a080ff0f52) (w 0x1f340e880110e8a 0xd9a0f6c3cd0732 0x1d9c79e85b120ce 0x19b424980f300ae)) (q (w 0x2d042ff83b70cba 0x1f340e88011072e 0x2532158c3cd0732 0x6ac07a835d0c4e) (w 0x22041d986cb0d8e 0x3fc3d48391163e 0x8dc17442bd824a 0xe8402a8627090a))) (q (q (w 0x9f415e80f3066e 0x255c1588275050a 0xb0c84e805103da 0x44040806912b2) (w 0xf341cc87cd03a2 0x2cac08d895680ab 0x57c3a2818d00aa 0x2564052895b1ee2)) (q (w 0x143a02ac95d00d2 0x29636586c70a52 0x2f342808ce10135 0x26e3ca879d0f62) (w 0x8d208dc49308ed 0xe341c583850776 0x15208cc1c90232 0x113404d40558086)))))) (q (q (q (q (q (w 0x1ec0a480951376 0x12bc238848312aa 0x21a4422895d12c6 0x1a42fc88590732) (w 0x6040bb80550586 0xe9c3a8409582fe 0x21a44b08b2b12ae 0x15404a90550712)) (q (w 0x255481784be812b 0x23cc238848309d6 0x24842e590410b56 0x21140be817712ba) (w 0x25602a80950732 0x4d204dca9f0ead 0x15d405e857b0826 0x188c368880f174a))) (q (q (w 0x255c38689610dd2 0x151c45480c8826b 0x280407983d3026a 0x109c4b18275076e) (w 0x22fc45085f90412 0x25744ac801110b2 0xf341cc87cd03a2 0x32602a809500d2)) (q (w 0x177c0fc840f12c1 0x4d63a2864f12ae 0x4fc52585031dd9 0x124458789af12aa) (w 0x3245f781350a8e 0x744040895912ba 0x22843e6884510b6 0x21641cc83cd10d2)))) (q (q (q (w 0x193c03481c90bf2 0x2582064c09500aa 0x2cac4ab8775074e 0x41541c483cd10d2) (w 0x25602a80950192 0x3fac064c6cf0ec9 0x5f47be89210b96 0x4d604a873f02ee)) (q (w 0xe8c850810912c9 0x283a09fca31172e 0x742064c5cb0192 0x69450d8a9b0a42) (w 0x120c1d380c910ea 0xd5a064c1c9001e 0x255c06489551e0e 0x256459589611efa))) (q (q (w 0x25439f8a31026a 0x140204ac05500d2 0x3f9c4aa8f111982 0x3264a481c902ee) (w 0x255209ac57b0e91 0x3240afc26f1fce 0x21641cc8869108a 0x257403489490bf2)) (q (w 0x120c0ba863e8193 0x25543ba85dc82eb 0x24841c4886902ea 0x25820bac17702fa) (w 0x3f9c43483a71186 0x1c44ab89550712 0x25406480719656 0x3240ba83cd00aa))))) (q (q (q (q (w 0x32604a894900aa 0x13c427a851716d9 0xe9c43489c30322 0x397a0bac00f0906) (w 0x23cc0ba89550eea 0x188c4ab8a9f1c9a 0x25747be89611656 0x32439f8a3112b2)) (q (w 0x15403480951292 0x74c2bb40558086 0x2554817867f0b3a 0x2561cc87cd11e6) (w 0x3262ff811b0a11 0x20ec42880a5075a 0xe4458f812d024e 0x1422052c17f0302))) (q (q (w 0x175c13a802f02a6 0xc8c04082e505ce 0x25425a800f014a 0x5f4490815b121a) (w 0x1a484e89590636 0x113c2a4842c805f 0x1bc1fe85230926 0x5a42ff85090802)) (q (w 0x33c13a823709ae 0x4481782e505ce 0xf340e883eb0102 0xe443e68881005e) (w 0x256484e88f30732 0x15418d895b00d2 0x41544d78074805f 0x5f44908b2b02b6)))) (q (q (q (w 0x2bec4ab40a58392 0x15542d8842508e2 0x46e27d84df07ce 0x25840bc8cfb0bc5) (w 0xc6c595895720aa 0x29408d895500d2 0x1a4017895911e6 0x1d3c6e8402f80aa)) (q (w 0x248470580811bca 0x256413387cd2082 0x33a08dc31b00d2 0x101a055c4f70156) (w 0x72459589af043e 0x46c05283cd0636 0xbe4ad8055005e 0x29619b83cf1165))) (q (q (w 0x1bc78881b71775 0x1be4a481c90c16 0x306427090671e79 0x56423b89630bba) (w 0x5fc6d889211076 0x21a40bb817d0302 0x25642ff849310b2 0x1a41cb8b410502)) (q (w 0x5ac12489548237 0x1bc11d811b04de 0x142433688810fde 0x42742ff839101fe) (w 0x1a44ac89490502 0xa5c1a583fc80df 0xd4c37a85b30b6e 0x117c69283cf1166))))))) (q (q (q (q (q (q (w 0x182c1d782ef0262 0x23cc5dd90a70646 0x23440c089591292 0x1fbc1cc87cd0712) (w 0xcfc459411b81fe 0x1fe4185822b07a6 0x34943cd82390fe2 0x72c09890a70c16)) (q (w 0x5fc0c0895907ea 0x3fc3f78b2b12ae 0xe5c5a0815912c6 0x5dc0be892100d2) (w 0x415403a41278502 0x258c08d80c5024e 0x255c1cb8b4102b2 0x5dc0be89211656))) (q (q (w 0x252414080690d36 0xdec0e8407580de 0xf343e680f306a2 0x1d41cc8c0f192a) (w 0x256c017894900de 0x7fc0dd402f80aa 0x360a037cc930906 0x1ae435d851b02ae)) (q (w 0x129c1b78cce80eb 0x1bc3868961012a 0x24346fd81770636 0x2560be892102b6) (w 0x1c9c55b848312a9 0x17e404a8957135e 0x5dc03489590392 0x24840ad890d1bf6)))) (q (q (q (w 0x4cc3bc409582fa 0x2545959055135e 0x5f4490815b020a 0xbc03481c902ee) (w 0x7ec4b1409580aa 0xedc079879d0f76 0x4404882e504ea 0x21a43e681d10102)) (q (w 0x2022062c3890732 0x258c2d886e907aa 0x293c02682751242 0x120c2728e3b14e2) (w 0xf32037c70d00de 0x25840378955018a 0xbc02a831b0e1a 0x1be03485f9012a))) (q (q (w 0x7244d788271599 0x15403783cd018b 0x254034802f0412 0x1a410480c480df) (w 0x135c03a8954818b 0x13241c1852f083a 0x2cac59c8a9f018a 0x256404a806f20aa)) (q (w 0x15401780690636 0x31c82a816280df 0xc8c040895700d2 0x2562a385de80eb) (w 0x19b400c81a70cc9 0x29e0fd80a71b62 0x2544ab83af09c1 0x177433f80a712c2))))) (q (q (q (q (w 0x6047f389551e22 0x216446888690392 0x1f342fc82b712c6 0xe4458f8399108a) (w 0x17e40af894912b2 0xe9c22d40959292 0x1d41c4877510d2 0x2540bb8b2b12ae)) (q (w 0xbc034805500de 0x1d403883cc80eb 0x1a4017806f012a 0x3df2017c04300aa) (w 0x12dc7be406f8226 0x1cfc3ba407182fa 0x1d639f806900de 0x29e017873f1655))) (q (q (w 0xc9c19083310469 0x4fc062c6830f76 0x1cfc03480a712ae 0x1d40e787c910ae) (w 0x1540178f7100e2 0x16c0a4402f8086 0x254202ac09103a2 0x2b344a4402f805e)) (q (w 0x1c64e088f280d3 0xda03ac5b10855 0xde1cc8a6517ca 0x2460cc905103c5) (w 0x201405a8565132d 0x3c048800b106a 0x309c2968b8a8123 0x429a053ca5d0172)))) (q (q (q (w 0x25240f28081186e 0x2e60078091014e 0x4161408c37093d 0x241c0b28b531365) (w 0x244371808a8237 0x1a0c63e8bb6824f 0x2e9a099c8950862 0x4fe1d58f45104e)) (q (w 0x6640868d0f0c39 0x255c26b811e82a7 0xb40a1890d099e 0x2c41a8805016a) (w 0x3c017893502a6 0x2cac82a875a82a7 0x54c2388509213a 0x256c093839914ca))) (q (q (w 0x3c05389491146 0x1d1401789350122 0x381473087d882af 0xd9c1fe85b109ae) (w 0x24d409381571bf2 0x55e4ae800f005e 0x2d0432d847102a5 0x49c1cc839714ca)) (q (w 0x3c05389491146 0x25740ab89630cde 0xbc49a809112b6 0x197423881fe82a7) (w 0x55e84e8e35161e 0x34c00584d718bd 0x55c05c8b390332 0x252445180fd12c2)))))) (q (q (q (q (q (w 0xe64532800f014e 0xe5c5a080ff0fde 0xbc49a81270122 0x15c61b88f08173) (w 0x1f4433a883708ee 0x2942ff84510cba 0x2d0407f87ef213a 0x2a0acc959072e)) (q (w 0x16c449088ab11c2 0x2ce44b08be520f6 0x2e44b1815920aa 0x228c25a89590472) (w 0x3c0538949020a 0x2441cc8a6512a2 0x29e0178935024e 0x6640f181250ab1))) (q (q (w 0x34c26b8e610016 0x25843898957153e 0x54c53280a70e16 0x49c048895b0732) (w 0x2460178935001e 0x38e4650870500e9 0x29e0ce8a7a80eb 0x2e64558c7b0ba5)) (q (w 0x1042093c081168d 0x10ac38c85b11b7e 0x6ba0a9c6c10b1a 0x172c09f415985d6) (w 0x61c7d8413f81fa 0x2b9c0c581e3028e 0x51c6e085d2828f 0x2e64ab80910172)))) (q (q (q (w 0x1c4c4ac83090c35 0x51e3a2895d0c9e 0x255c54f87311b99 0xe644228a65028e) (w 0x2574327895500f6 0x51e50880911e0e 0x62c0058daf03c5 0x173c03a89211156)) (q (w 0x258c4ae895500f6 0xbc49a8a11028e 0x2e1c38440758122 0x25445958957084a) (w 0xc244b0414792b2 0x51a0adc74520aa 0x255478380751c0e 0x3cb411a40758122))) (q (q (w 0x1a0c06280870d2a 0x51e017893515ce 0x14fc25f81271241 0x12ea093c399108a) (w 0x11c4093815f89be 0x24d404380a717f6 0x6141b34087805e 0x25842fe8df90baa)) (q (w 0x22fc04388c30bf2 0x1a6c4a8885910d2 0x1094298408792aa 0x2cac59c8959153e) (w 0x258c0438e0720aa 0x255403a81471efa 0x55411640758122 0x111c414833704a6))))) (q (q (q (q (w 0x188c09a8ced0356 0x1444b087511b3e 0xe4458f888112ba 0x2d0464b807b0a56) (w 0x21e783842b072e 0xc4c47982dd0bbd 0x9b411a8e492086 0x25544ac909d010e)) (q (w 0x29f41cc884512b6 0x21e783842b0b62 0x1c2c053c7130ea1 0x24d44a88087024f) (w 0x361a043cf65005e 0x181c55681ab0036 0x325c54f8d9f0c12 0x10ac1fe81530a56))) (q (q (w 0xe4458f888100a2 0x25841cc8a650baa 0x2d0484e856112b2 0xff46fb8955072e) (w 0x256c4aa8e3502be 0x24d44a8808701fa 0x24403a8f65005e 0x255461b85e0810f)) (q (w 0x24403a895b12ba 0x23ca0a3c08712c6 0xff41b784df199e 0x62c0f18d9f06d6) (w 0x54e4b085bf1242 0x38f419d8a61181d 0x11442b08105014a 0x6e44ac909d1292)))) (q (q (q (w 0x2d041c88b1f0e16 0x258c0a38153072e 0x24d44aa8951010e 0x1d47b2895b005e) (w 0x415429340878122 0x12e2052cf071eca 0x10945f285b50b72 0x4fc4ab8a9f1242)) (q (w 0x216c4ac8ae71656 0x381c1cc8a650baa 0x25847b2802f126a 0x4164aa80a501fa) (w 0x2cac75590550171 0x414052802f126a 0x3d941cc8a65010e 0x2a0a03ac09100ea))) (q (q (w 0x109438440878b76 0xff429f8f8e8123 0x17940ea83fc814b 0x5a205cc39914ca) (w 0x4161af8a0f0a2e 0x21624080851305 0x1b2c28284870a11 0x249a09fc391163e)) (q (w 0x24244768ea50b3a 0x3e3c2dd8a08828f 0x25220a3c481028e 0xb0c12541538632) (w 0x57e161824e82ab 0x25220b1c2471291 0xb0c05f416b8482 0x2ee16180ba817f))))))))) (q (q (q (q (q (q (q (q (w 0xcb20bcc2c3053d 0xa4c4a4417d8586 0x606189894882ff 0x25220c2c2d91291) (w 0x2e144a4418785ae 0x6465648948831b 0x25220cec6131291 0x3a444a441a59c5e)) (q (w 0x6ae75f8948834f 0x25220dbc5cd1291 0x3a3c4a441c996ca 0x74e6b989488397) (w 0xa6a0eac2c31eed 0x19a44a441ed8586 0x7fe1618a9883f3 0x2b82104c2c31fcd))) (q (q (w 0xb0c15b422b8586 0x91e5e889488483 0x6d2124cb1d1291 0xb0c14e41b58586) (w 0x93e67289488497 0x2522129c6671291 0xb844a4426da176 0xa061618bfe84fb)) (q (w 0x2522142c2b91291 0xa8c4a442938f8a 0xa6e3aa8948852f 0x252214ed0b31291) (w 0x1a444a4429f97d6 0xac661889488547 0x252215bceb11291 0x90c4a442b99b9e)))) (q (q (q (w 0xaf616185968487 0x2522166c2c316d1 0x40744a442d79956 0xb761618b5c85b3) (w 0x732170cc5b1291 0x31bc4a441cd8586 0xb9e183894885cb 0xd0a067c0cf1291)) (q (w 0xb0c55c42e98586 0xc1e529894885df 0x252216fc2df1291 0x6e44a440e381c6) (w 0x28e05189488373 0x252066c2c30199 0x2ac4a440958586 0xb0e1f889488157))) (q (q (w 0x2522103c2071291 0x8c73241198232 0x2bc22c430981d6 0x188c5088f228617) (w 0x39344ab89610bc6 0x37ec5e388c30252 0x23cc099820912ba 0x1d410a890d042e)) (q (w 0xbc49a80770086 0x348c78582ce8253 0x2340f8847105ee 0x15fc2f488750fde) (w 0x3120f8c04309be 0x21a40f8895d10b2 0x24344a8857f0bd2 0x255426f8077042a))))) (q (q (q (q (w 0x1d410b88f30252 0x31601789350086 0x9dc3d481d90f3d 0x3fc0ad85770406) (w 0xff433f8399035e 0x2574252862705ee 0x28c438580fd12b2 0x137c04680c512c2)) (q (w 0x254403b812912aa 0x85c47982111242 0x10c03a8215121a 0x3164ad802f126a) (w 0x3df40218dfb0171 0x10c26f842a8253 0x3df42dd812912aa 0x84449080c512c6))) (q (q (w 0x854486821711e6 0xbc49a804300ea 0x18841f940c592b6 0x25840ab878917f2) (w 0x257441480fd1172 0x16e42da84d709d2 0x228c2f48a2f0b62 0x248403b8dfb0bd6)) (q (w 0x243410b88f30422 0x24d40218075042a 0x22fc4348745005e 0x193c1cb8b410712) (w 0x4a64a880c50e82 0x55e0218dfb06cd 0x2c0228af31ac1 0x135c4ae8e611e56)))) (q (q (q (w 0x47c0078771145e 0x1c4c43489570ae2 0x4a4703800110b2 0x243410b88f30422) (w 0x24d40218075042a 0x55a000c951005e 0x44b180458b76 0x3143a082111242)) (q (w 0x1d410a890d12a2 0x601789350086 0x24343a08dfb0b39 0x25540628951042a) (w 0x1d410b88f30002 0x601789350086 0x231c53280431c7d 0x255a017c6230d9a))) (q (q (w 0x5d44ab4075874e 0x215425040c59656 0x265c4348b6d083a 0x15bc24183a71496) (w 0x4a611b9096823f 0x7ca0abcff30015 0x7e435c415b82ee 0x5d634284ef08fa)) (q (w 0x6de33286b1036d 0x31a055c6a30155 0x2d411541998332 0x7c610987a283b3) (w 0x21d20f9c2f50d4d 0x105c0a8414b8296 0x261c187899c82a3 0x228443489a71356)))))) (q (q (q (q (q (w 0x77c4cf41f98712 0x80e3b88d1c83bf 0x84633783dd1789 0x37ac2d8866d10e1) (w 0x40c41cc422b93e2 0x13dc18490be84ef 0x19ca17bc0a914d6 0x20c39143098ade)) (q (w 0x34f2041c0ff1436 0x24d2186c16911aa 0x1dc189c001002e 0xc6e03b89348633) (w 0x23cc6ea8c650d39 0x120c332866d02c2 0x2164450895d038e 0xc64000895312a2))) (q (q (w 0x36c23941618bf2 0x121432b86270d3e 0x22644df823708e2 0x2ab218ec3971682) (w 0x4c46928c97037e 0x375419181d10112 0x106c224831d0102 0x1c342ef877102a2)) (q (w 0x254400089530e2e 0x29943e6895b12ba 0x28c41cb8b4104ce 0x427400783190e8a) (w 0x54649a816112b2 0xf2c0b78f890565 0x24d40a8896300f2 0x256c4ae800112a6)))) (q (q (q (w 0x256442c88d1213a 0xe4458f888112a2 0x28c40b083971682 0xc6482a80770632) (w 0x58654d820282a3 0x5440b7c70b0631 0x8f449a41518086 0x6dc3c841bf8002)) (q (w 0x6fc2fc84831dda 0x1ab439a41b782a2 0x105c68d836f1122 0x19b41808ed30f02) (w 0x38ec3328275030a 0x28c40db870d0906 0x5d43df89630796 0x54449a8017096a))) (q (q (w 0x17e4000895312a2 0x24d400b905500a2 0x5d638580770002 0x40ba80170635) (w 0x11dc19b8e1c82eb 0x17fc32e83b10cea 0x9d413e41b788a2 0x96c1758ee5036e)) (q (w 0x1ea45a08c1d0796 0x20c409896300f2 0x21640e280ff072e 0x25444a98051213a) (w 0x5c4ac895b1eca 0x2ac47990550002 0x40a884b5002e 0x10c0b7831b02ea))))) (q (q (q (q (w 0x1654450818e80f3 0x25845088859051a 0x254c021895d1cda 0x23ca041c9510002) (w 0x1e40628a9f1c9a 0x2cac4b086230086 0x256473689630106 0x254c4a8804312ba)) (q (w 0x20e32780790002 0x31600781990015 0x15d402b848d0ead 0x4d4182882b0132) (w 0x8b451986710f66 0x22843f781f30f3e 0x8ec11c83c5078e 0x127c1c480ff0c46))) (q (q (w 0x256c1468e6d05ea 0x228c4b089591eca 0x254c4a8804312ba 0x1e40008017096a) (w 0x135c0cb40178106 0x23cc84d88c480af 0x29d40f0820f041a 0xc4a041c00112a6)) (q (w 0x56c4864099818a 0xf240fe8c95177a 0x44a980831242 0xe24409896112a2) (w 0x154452c408380f2 0x134c28e841d121a 0x25846cf846709ae 0x4941cc885b0712)))) (q (q (q (w 0x2644ad8083018b 0x44a98313002e 0x88413f8e3c8107 0xf141e380ef059e) (w 0x23cc5de800b05e6 0x20c04080a9015e 0xe2407f88130fde 0x254400089530626)) (q (w 0x1ba041c07912b2 0x258a037cf651422 0x2664798cf32096 0x13dc70a8a9f0171) (w 0xfbc1c488130132 0x30145028b7a8133 0x159c2d184d4815f 0x255c2b49023087e))) (q (q (w 0x258406285e307fa 0x256c05784d7016a 0x2d041f780991146 0x254403783970106) (w 0x5c03c800112a6 0xaaa00bc0430626 0x1c6c0f984470932 0x21ec44e85f10d8e)) (q (w 0x2c7c009879f0742 0xde440988a10fde 0x3fc1c883c5078e 0xbd479c85950712) (w 0x1be1e587b48027 0x16543f783c50e0d 0x20e17a80ff1e72 0x44a98a110025))))))) (q (q (q (q (q (q (w 0x193c2fe80cd12a2 0x5c4ae896100f2 0x258c2d8806e8027 0x1e40ec8133009a) (w 0xc4c4a8800112a6 0x3344b08017062a 0x4e009801700f2 0x2c0868a050ecd)) (q (w 0x398423c8963001e 0x25742d88b4109ae 0x20c01b839707fa 0x254400089530bfa) (w 0x258400b83150626 0x3d944ad8e0700f2 0x4c00b80791146 0x17e410440138086))) (q (q (w 0x4c82a801780f2 0x95201bc0130e16 0x3ce42ca80db0fde 0x256c021909d01fe) (w 0x4c518871720aa 0x25744a8800112a6 0x20a037c0791146 0x228c736806f0bfa)) (q (w 0x254c0098a31006e 0x449a804312a2 0x25201bc07912ba 0x28c403c90550e16) (w 0x1be009804312a2 0x23cc1f482eb17d9 0x714336858f12c6 0x10c25a80510bfe)))) (q (q (q (w 0x254c518905512b2 0x228c00989510002 0x1c2c037895b00f2 0xde49a80370026) (w 0x2ea037d0550025 0x13454d8a4b07f6 0x3642026c00f0906 0x23c7008d4f1172)) (q (w 0xd5410840838126 0x24842388e52812b 0x256c17a89cf0a12 0x257484e811d1146) (w 0x4c518800112a6 0x254400b8079006e 0x25747368962802f 0x5c037409992a2))) (q (q (w 0x5c3858012802f 0x83c0438920802f 0x23cc5f682f70cda 0xfa446882eb05e6) (w 0x14482a406f8712 0x2be00984b5038a 0x258c386870b00dd 0x44a98951015e)) (q (w 0x5c01b8a3100f2 0x24d2009c0430026 0x4c000895300c6 0xde2958862802f) (w 0x186a031c077002d 0x4c7838a111952 0x18c000895312ba 0xf1c2718a7680df))))) (q (q (q (q (w 0x15ac2b6835504be 0x165479c84470712 0xbd4037895700f6 0x25444ae8f071422) (w 0x4c031800112a6 0xbd465481a880df 0x1bc595407989ba 0x2641158a9e80f7)) (q (w 0x255478389590122 0x4c000895312a2 0x1ec4ab806300de 0x18c0378e0680c7) (w 0x36ea031c04312ba 0xfe41e58d2d1722 0xbb41b8406f87d2 0x5a03dc3e90f02))) (q (q (w 0x24603b80178086 0x21cc4ec837304c9 0x124c2388e531242 0x256c4518ea90cba) (w 0x1bc4b181ff213a 0x21a446888930baa 0x284442c839d1026 0x254c4a8895512c2)) (q (w 0x4c2fc80630002 0xdd404cc0170122 0x29942ea806f12c6 0x23444098a1116ea) (w 0x244009895510b2 0x25844a8800112a6 0x3d2c37b40af80c6 0xca43ea837d0a46)))) (q (q (q (w 0x135c24b85b106e6 0x2a7c2f18be50612 0x22fc04c85fd12ae 0x175403789631c6a) (w 0x204c5088b7514ca 0x4c4aa885911a2 0x254400089530122 0x1c4c057806312c2)) (q (w 0x175401b406f8132 0xfa4100846708d6 0x137c40988690cfe 0x23cc42c808d05e6) (w 0x25444aa89611422 0x1bc009800112a6 0x78a01bc0430122 0x3c5c479820d1b5a))) (q (q (w 0x256400b8a750bbe 0xdc518839d1086 0x1be048801312aa 0x1974249826508e5) (w 0x256c4518ea9028a 0x1ec4b18241213a 0x1bc4868377116e 0xe7440988691126)) (q (w 0x1c5c34d85f90712 0x44a980431462 0x2554031803712a2 0xdc38580910026) (w 0x23674b801680df 0x3c5c3858ed105f5 0xd541e389630b62 0xfa421587ef1086)))))) (q (q (q (q (q (w 0x3fc1ce88c508e6 0x23cc17984df0bbe 0x254c0218a31011a 0x18c01b89510002) (w 0x1bc048801312aa 0x7b40c58b48811b 0x258c38580df0bf2 0x204c434807b11e6)) (q (w 0x15c41c483770b3a 0x23448685df0a8e 0x25540378005000e 0x4c000895312a2) (w 0x5c03180431462 0x226a037c091006e 0x8fc043856d0ad6 0x193c12089630952))) (q (q (w 0x4c4aa80630d36 0xbb41c488d110d2 0x10c4a883c908e6 0x181a03dc00112a6) (w 0x256c45186591646 0x177c212807b213a 0x25644aa85f900c6 0xbac1ce88931106)) (q (w 0x4c4a883c908e6 0x44a980431462 0x24401b806f1242 0x1bc385803680df) (w 0x3b440b68b74806f 0x172c04f88e110b6 0x255403180010316 0x5e01b80170026)))) (q (q (q (w 0x3df44b184250c29 0x5c037c957153e 0x4c4aa80371656 0xd9a00bc9610122) (w 0xf244ec85851e9e 0xbac3f185bc80f7 0x1ec7b287bb0d06 0x2a7c212870909b6)) (q (w 0x25540318b2b12ae 0xf244b080910026 0x44a980171242 0x2cac037803712a2) (w 0x25640098955006e 0x25fc83d89808003 0x401b8e068027 0xdc82a40018086))) (q (q (w 0x5e1cd80018002 0xef408585a103e9 0x19ac01bc0010782 0x46db85f905c2) (w 0xd601a800080c7 0x1224523406f92a6 0x72c0b582d7065e 0x2d9c11a8181211e)) (q (w 0x254c0008db70dfa 0x160a037c06300de 0x113c12e871f189e 0x5342dc85b50d52) (w 0x2fd44dd84b30a02 0x255484d892109ba 0x2284421805312ba 0xe241ce881310d2))))) (q (q (q (q (w 0x522029c00107ea 0x109456b895703ba 0x188c5fa8bd31142 0x14c4ae895512c2) (w 0x19b433584710906 0x17e46e38f6304a6 0x403783f51b6e 0x1d44b0405392b2)) (q (w 0x1cc44cc40759656 0x25542598b2b061e 0x371c7b1895d00ea 0xfd46db864f0e8a) (w 0x210c1c488a110d2 0xef203ac001073a 0x256203dc0011b6e 0x1d6029806f00ea))) (q (q (w 0x1ec03a864105c1 0x55a03ac00100a6 0xb6424182071882 0x255403dc0011b6e) (w 0x21f42128b38810f 0x15bc2128714811b 0x6442388b2b12ae 0x404684dd0cda)) (q (w 0x21c4ac895d12c2 0x1d0c7b187fd0be6 0x36dc32787451b8e 0x1d4029806f07ea) (w 0xef2037c0170002 0x14c03782e10c82 0x1ea029c0011b6e 0x4241872f0bf2)))) (q (q (q (w 0x14c031905480df 0x26241f5890080a7 0xa8c49a870501ca 0x5dc0c28153030e) (w 0xa4c36483bf0806 0x402186c10516 0x1d65c786ee80c7 0x18c4ee83bd1906)) (q (w 0x1afc47f40638002 0x133416184711406 0x16c42158ce109ae 0x353455384330ece) (w 0x1b041c4886914fe 0x81203dc001161e 0x3fcc15884d5154e 0x5fc0d0800b087e))) (q (q (w 0x1ec4ae40878002 0x14c13a8b0f010e 0x20b4553876a80f7 0x32b42e58feb14fe) (w 0x26aa043c001032a 0x11c42d8848d17ca 0x4435810f16fa 0x16c42808954811b)) (q (w 0x17fc33687670123 0x1b044ac838910d2 0x1b040fc827512ba 0x323c3b440998e8a) (w 0x425465685cb1fd6 0x26204fc001032a 0x27a03dc05300f6 0x18c03d8f63010e)))))))) (q (q (q (q (w 0x14c36080ff1436 0x33b46ea812880f7 0xc144ac895b11e6 0x220c1c4895312ba) (w 0x286c0318f63073a 0x18e4b086c101fe 0x433690b91441 0x21c5fa8954810f)) (q (w 0x25641c488a10c46 0x18c360895d12c2 0x4029807b1b8e 0x13545bb815680c7) (w 0x14246088471083a 0x9d41ce88830bde 0x26e203dc00102fe 0x2562043c9a30242))) (q (q (w 0x257413a808700f6 0x1ee3608b0f12b6 0x266360812112c5 0x2be4d285cf1309) (w 0x2664ae86c10132 0x2562043c0871361 0x104205cc9630242 0x141405c81df0a66)) (q (w 0x26449081951662 0x4360895b010e 0x9d40bf807b0086 0xbac25e407b8002) (w 0x8dc84b908f1baa 0x201c6e4408799da 0x21c4d2866f0dc2 0x257400089610d82)))) (q (q (w 0x220c1c488d11142 0x2043c6c1073a 0x1be414340bb9b8e 0x2040e8832301e2) (w 0x6c17582a705be 0x30445a78b1b046e 0x22842f7862319da 0x220c07f8a1b0712)) (w 0x2bc00b86c1073a 0x6e4ae86c10132 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(1,220453289410566),(6,14161666199),(7,1695883),(9,871585959133993234688433717277),(10,4501401918583242743830),(11,59),(13,23021327195928059557959564257174433815153447534621),(19,936862535503896711),(23,4464621029226359414840),(25,74962256289203561597247535),(26,16980123762),(27,139101845405811),(28,131955422773392),(33,33),(34,68727664255001),(35,4381532852081048213366829793575056),(36,20771662187712092303682546291626336262),(37,72846304045471340477096134),(38,76473229100785262769782831),(39,139103724642491),(40,1777779),(41,1080993118621515822),(42,100955857984381888701390859),(43,932323193627697223),(46,8117409653533988569203),(47,932341891030114350),(49,76473708756676220248023086),(52,132504104665134),(53,304567405766679315418274381856),(55,129208052998190),(56,11142482000992471957535),(57,1135020365459718225),(58,76473413581721406524244083),(59,1302574),(60,36876406921817445250752544),(61,623996742056138889706693615662),(65,4125806662055319176290220834753711588182736911),(66,5111697120722470868523080412225568),(67,41875712499088505114599661570915917870),(68,1585399019894177824),(69,15704932475),(70,58491062431528047261879101137455759392),(72,1585388578694635552),(74,61147023404446352143336132103339712560),(77,614087780615941434506853883936),(79,1139547058992406685),(81,1085458779393286190),(82,76171476905396416882671645),(83,1117024664487051386),(85,132505043869742),(86,12550594707),(88,76168156509477547672862750),(89,139102583791803),(91,454634856566621551944209781992469311930382),(92,76170812687497928442208298),(93,1392797),(94,4464512927989814886425),(95,7600707155339020124207),(96,995410427218190383),(97,117658348617879),(99,129206509060238),(100,6693497261335202253766673851301898),(101,28723617899),(103,8892267506061762740270),(104,127004197453847),(105,1585333595127021600),(110,1085484072321605767),(113,1085493966584258606),(126,139104932995265),(127,3539066),(129,106115020251312),(130,1085496717578199154),(131,113813212414094),(132,71032029399389365583732758),(136,76473745654660274002067534),(137,9335137998015282405490),(138,12618608887587232473170),(139,9664602193),(140,1121502413174611999),(141,871585959134209477294905327648),(143,76473228992663135101575200),(144,37783433386487233576230954),(147,131956899168378),(149,1085497266796888209),(153,139104396075215),(156,118207768879242),(159,46548145578689995953553450),(163,7140032177226189398198473196519456),(164,1504264403250921486),(165,1589806406616612896),(167,1121502419818496024),(170,126455112851503),(172,7600855774675404709930),(174,58032940707387591113433119),(175,126455045472303),(176,9335174015265885716595),(177,127004801294382),(178,1135043459901522009),(179,120960373448863),(180,132505379938511),(181,92919940833326),(188,1053936882281431087),(190,7084346956007787855919),(191,102815813951534),(193,2139948428184489377798),(194,97318255845422),(196,842260552030011537),(198,93469830922286),(199,7464233779847732975262144062267449),(201,26599319866398691018670097),(205,1058448728715944075),(206,8892380109248801128494),(210,102814673100846),(211,102816149749806),(213,96767157788718),(214,1085491768768553075),(215,7600707143788107522090),(216,139104395952301),(217,120959836577949),(218,70730646913613844368941103),(220,132504104468526),(221,1135036313143730330),(224,19647110820264355939172366),(225,16912441459),(226,1139547611097399374),(227,1135039063265132751),(228,792726452680319022),(229,842269898751303726),(230,626470506292979724547169083439),(231,1288047087694594070),(232,1288047087694594062),(233,1085473625216540718),(234,1080963428250681391),(235,435806883542358030672054009992),(237,871582331102155829526009708623),(238,118205755318287),(243,1842007985212497967),(247,716157013214765191),(248,7895931630509003776139),(249,13577312604388730609711),(250,1139531664017473651),(251,37176867282106849570316305),(253,15054128499943426088992),(258,139104060268699),(259,8486434630091343511598),(261,97318121644078),(272,1360113478899384334),(278,222104838832168),(289,8892371099300633321518),(291,129207784005678),(292,842265499630714926),(293,8634040091385803989039),(295,1085496715766095918),(298,1360118426701742121),(299,139104060350578),(300,10201276503),(305,871584749912809560241613758496),(306,37480722140570882396266543),(310,9335137998015013806126),(311,4501361364196363853850),(315,549487538889965590),(320,126455045546031),(322,102814203133998),(325,102815948431406),(330,36875152376570203150221343),(331,1085460428459401262),(333,1085494515199189038),(334,1040445324785672238),(335,9187347846251588730926),(336,511825888452561598450033317036618943234129),(340,130868618266211813188427790),(342,11142189240628413808657),(343,4612235493318202728474),(344,968387733096554542),(346,128655411011707),(347,932341891231440942),(348,792726452881645614),(350,72540862388645871258820640),(352,76170222544830298636025888),(358,5132063720829809704225341080231983),(359,1360113478899417102),(360,1360112928808026126),(361,4501550537370945970198),(362,1085484072321990798),(363,71031291678273249297186862),(365,1441187618913452064),(366,579418808837617502599097942063),(369,113652235457531251960594505),(370,8892398124748231753774),(371,8671010148971480932398),(372,7637794314214744178735),(375,1053945129088679983),(380,12618536832744187748377),(382,129206710657163),(383,111833423389855238023110759),(385,109415903936137792586604586),(386,15200662114418351669265),(387,842267148361449518),(388,76469059641162668460933152),(389,8671005660219421483147),(390,623997044324487281514292871375),(392,9335137998565373960337),(395,281777396122783114801060286319434202873884),(399,869295894763405457),(401,549456748805799950),(412,2515320882982958146418694599032870),(418,37178269374285632734748697),(419,4612203968121884901405),(420,98968060182643),(428,5030631862442281217548010056769568),(429,2361439975203838165016),(435,67076384030752),(438,13024518340703362875439),(448,297122838540062315287765139462),(451,7747992842361058353166),(452,3383418),(455,37783396371387599747809305),(456,3440762),(458,1099002567986659442),(459,3407994),(460,3506298),(462,3473530),(463,596758433233301074223644999712),(467,12987566287611530764320),(468,128656686407827),(481,228711304773754),(486,549456748805832726),(488,10552465430852086784026),(492,7637762792865307517043),(498,14161436786),(501,10551893412126692425745),(502,12987588805059911802912),(508,11806479223652350337056),(510,67076115529760),(511,26599578080260235488075790),(512,517972787932479526),(518,549487538889867286),(527,27716903019),(533,67076383965216),(535,1085497266796634158),(541,8560329705973458714759),(542,4501550553319300980824),(545,24181431311148993462222862),(546,534855084593329391959903723654),(554,13892731014),(555,563016481593065532),(558,136902150979737),(561,23879015370781403396653070),(566,128102769434758),(567,8560262142083443318919),(576,76169927396920721236754464),(578,4501523526773130453030),(582,517972787932512298),(586,563008783468134432),(589,87421577306235),(593,307046006444898092689362976800),(596,563017029536448541),(597,34155991687204313848217632),(598,106114953076896),(599,9298240006267967455386),(600,1080969473349263407),(607,1504246261309063182),(608,4501550551669362262064),(609,1504245711217672206),(632,116562259992721),(636,9335174030111238922385),(640,1585329197416046624),(644,549497984988561450),(650,7626485627524630825473626742292504),(651,14295916658),(655,14161174642),(666,27716984939),(668,136355885244596),(673,2535603292888804274679759885295634),(678,1540279456911474758),(679,2809978),(684,5682146662241431453718),(685,549502933931802674),(687,7600707143787033649178),(702,972895731106496535),(704,74962256181087483726626848),(706,549474892694093856),(707,119311441690777),(708,136903761952921),(711,4501298313801580666897),(714,4501514496480909844512),(716,1139531664017686696),(717,10551749296938616569873),(719,309522188754829167557834375200),(722,927847636915314703),(726,134704470073458),(743,4612235519709635936285),(745,871585959134056323021737222176),(746,1585333594590093344),(748,129205166882955),(749,139104664068210),(750,4501361364196363853846),(751,2039894),(753,549505680831807520),(754,193520221224992),(755,193520221159456),(762,9150269674777869680672),(764,15436898419),(765,15705333875),(767,4501523527323087593514),(768,752164366870962246),(775,124808731189362),(776,139102583742621),(778,510069079618958643147150245920),(780,15235440754),(790,76473708756678420748140659),(794,1288114707726852110),(795,297139463225581012236298698758),(804,111834272426474686953177138),(809,4501469472580807770126),(825,76469059641163218216747040),(831,549482590416142350),(835,1085496717980688557),(836,792374110366181861467627921426),(837,1139539913509134509),(844,62871559003796005113151628),(849,132503030603822),(851,1657386792527921200),(852,1657386792527724592),(853,1657386792259289136),(862,118208171581585),(864,15704481907),(865,36876406755166664637276174),(873,134704335839346),(874,1693419988130267192),(876,134702725021810),(877,14020088513050675347516),(878,8338874180054748971122),(884,136347831410803),(886,1585388572990169120),(887,1139544862251368620),(892,549497984988176395),(893,132503030833198),(898,131955220938833),(903,1950094376806318112),(904,511804786775564539324742125443552307978287),(914,569514683580705694687202377750),(920,7140235158587696201029661403766816),(924,4868347819558653410343523031711775),(931,3925396716718784801887259240753071221488484383),(936,1117024663346200698),(942,72541378996590465425604638),(951,1053909389591265322),(952,1139528367362121843),(955,8855148803289835233310),(963,479173070429004671535811057711659683528710),(970,218254266155014),(973,222652312666118),(974,224851335921670),(975,224853617901608),(977,117657945956491),(986,37783396492987540009615392),(989,139104396075184),(991,9335174030111171772494),(995,3383583),(998,3514655),(1005,1085494517682487497),(1008,3186987),(1011,129206710821018),(1013,3481903),(1018,3186995),(1031,13872496542763753201720),(1036,86748065148955690476503062),(1038,3547457),(1040,28110587807869520008265734),(1043,106115288629401),(1049,130307833077937),(1050,932333094467477639),(1055,299615645461887276137289482254),(1057,3481935),(1058,3514703),(1065,990909579994415219),(1066,3383639),(1067,3449175),(1069,3514711),(1071,132505379938449),(1077,13557522579),(1083,517290344743235863483545633632387133505593),(1088,3449191),(1089,3481959),(1097,3481963),(1112,3416435),(1118,14161502355),(1121,2040035),(1122,4501298318750389633041),(1124,16980287602),(1125,11806997106822568337440),(1127,132504104632497),(1130,1035945575999725773),(1137,19647258394225192691040270),(1138,76473708761179823500034248),(1139,1139522869333803122),(1140,1139543212782157992),(1149,102816753819802),(1150,8855473062466562695215),(1153,98967926169768),(1160,5030631862445306618660444455690272),(1161,136353804386393),(1162,8486186887577791701081),(1166,1135024764043100249),(1169,1058464123824890010),(1172,963856092365529116),(1181,65289410679054060817121415),(1185,117657944973335),(1189,842274845479813235),(1191,932336942758183047),(1217,963883580156223566),(1221,129207784136843),(1225,32340684347767820887670790),(1232,8892393606303452627088),(1238,9298212923639857995875),(1239,117658348617751),(1242,111225787599529898595065903),(1247,113813011112078),(1248,11142342353119804121105),(1251,126451958292585),(1253,16913350779),(1254,106394622792125097779626016),(1257,2398328957001978265617),(1258,3449209),(1261,3383599),(1263,4381475898980374654106859228758152),(1264,1139547061005746291),(1269,102815075917978),(1270,1139543212648169641),(1274,120958829617266),(1278,36573843430029008950460454),(1284,106394622638973023098208288),(1286,279798327561762288056119066655),(1289,977397681265098894),(1290,14508844018487257410519054),(1292,19647258394225192422604814),(1293,3547423),(1296,102816418185331),(1299,11806425149669892284448),(1300,14508844018487257410486286),(1313,116560246309013),(1314,1058470171608981619),(1316,1139543209829310579),(1319,1139543212648317130),(1330,3514721),(1331,34155401386890355515187232),(1333,1085495067438088337),(1343,139102114128026),(1346,121510599155912),(1347,7933032307878446350474),(1350,10671579270),(1352,1139528366019551347),(1353,2810143),(1355,932332543839166602),(1359,16644751449),(1362,932347937941610635),(1363,8855504637148823773299),(1364,6899802946928724983886),(1368,87971601784979),(1369,842260551761551505),(1373,106114885968032),(1375,102815008735374),(1376,102816283877533),(1377,3793251339715486174726322009661454),(1378,36574175471417386980343833),(1385,118208238706835),(1386,12322780866295170981919),(1387,3383631),(1388,2892111),(1400,9298275992726473170974),(1406,132505715417264),(1407,8855414550312466382990),(1412,131955691233424),(1415,136354878636147),(1416,7637672709877576900742),(1418,1040445877024571527),(1420,1135019269840666778),(1423,3449203),(1426,12550815903),(1427,132505983983792),(1429,1761394),(1430,623996742093032377854448730280),(1432,1053957775351300234),(1435,623986767200290637597386104975),(1437,842257801975742578),(1439,7932816108707785031814),(1440,3416427),(1444,70730056581745549841088627),(1446,7895922620561037049995),(1448,114363102060679),(1450,13651153631026661179442),(1451,111611974221965),(1455,1080969475833340048),(1457,1139543212648317098),(1459,102816485294194),(1462,139102315430088),(1465,102816753729651),(1466,235308374245423),(1470,120960373448851),(1473,963881381267652723),(1478,1085481323139809415),(1479,134702188085363),(1480,222659493994568),(1486,12550750367),(1489,8634112159971199967296),(1495,13023865234634620395537),(1497,139103993176218),(1498,792727003308638254),(1500,79167991570447),(1502,11806564761258609205280),(1503,14094540954),(1510,224308761436232),(1514,13356005721448725102666),(1517,106114416091289),(1522,1585333595462623264),(1523,299615645461891771489036132384),(1526,1085497266461343889),(1528,968361341327909006),(1538,114363102478471),(1542,13577312604387052888111),(1544,13208413754460270772294),(1548,15054128499941211496480),(1549,1058459725308846237),(1551,1085473625484820633),(1552,132503232192657),(1556,98416425255046),(1564,1040445877024596103),(1566,136902151184556),(1567,132506923409578),(1568,111063224967282),(1573,716152614832693382),(1574,87420973490319),(1576,198463056855046),(1578,103674724075314193145274424),(1586,16980582613),(1588,14764564507),(1589,1139547610761756872),(1596,102816485163122),(1598,132506990485703),(1607,130305953980587),(1609,132506923581645),(1620,36876702119262770260467744),(1622,12550815901),(1624,15975173127648921772049),(1629,129205167038618),(1630,129206576603271),(1631,9298244509318174605513),(1633,116010557792371),(1634,945869731537051763),(1636,534854176828936409132123234440),(1638,14832697501),(1643,579425459220793870582377201706),(1645,139104396083376),(1653,139104932823221),(1654,108203325485551235583762470),(1660,1121524413810245804),(1664,8154433776309922652310),(1666,114912522731674),(1669,113810124972060),(1676,113809252556943),(1680,569517707961641409315949715604),(1688,1058448726903808046),(1691,106113610752145),(1693,9298244509318241714379),(1699,1072093251404970791923085475871),(1702,139102651064474),(1703,2140056527769685803014),(1705,4169432583403485921312),(1709,7261726632733512488302100442046562),(1712,1139522869333844115),(1716,65289927264466360981422215),(1719,34155548960842945191600160),(1728,113648177664781274600841272),(1732,1085481323139833991),(1733,1085495067773632657),(1736,7545972485668694533214476156960818),(1739,96768164479022),(1740,16912195613),(1741,16912711773),(1743,136350113390681),(1746,842260551828660366),(1749,891425031574052344718489354278),(1754,1747432393037717551),(1755,129205167022126),(1757,1819489987075645487),(1758,115462278439071),(1761,1085495067438227601),(1762,136902151151776),(1765,1892472),(1770,113809185431598),(1771,3894678253593903689401101198688392),(1774,87421443268750),(1779,14564368538),(1782,106114214731921),(1784,106114483224721),(1792,1823983689688825871),(1795,1892466),(1796,1139543212648169648),(1799,136905037275306),(1801,86871888756769),(1802,968388282986668167),(1803,139102315413658),(1805,1585335794216992797),(1808,10551893420373096783894),(1809,1085497268072161425),(1813,16980541533),(1814,7969808679346279465096),(1816,113813010727054),(1818,16980517069),(1819,1053969871657287846),(1821,129207784562858),(1822,31131758528153741401669642),(1823,1585329197147611168),(1824,1085494517279621265),(1826,936862535235256395),(1827,132504104665261),(1829,102815075917981),(1830,4169432583401271197713),(1838,1049453076279795854),(1842,1049465171377447046),(1843,1035947225669755014),(1847,927828394320977935),(1853,12886196257),(1857,129205166882862),(1865,34154552733070276633559054),(1867,87421443252359),(1875,1085494517682217105),(1882,842271545871089778),(1883,102816350888050),(1885,19646963250823611354791942),(1889,132503232192558),(1894,1378133375638200343),(1896,139104396075228),(1897,9187564032779678744752),(1898,139104932954293),(1899,136902151110825),(1901,139104597450987),(1903,1121524412400894064),(1905,120960373448861),(1906,9298280541963685331113),(1907,129206240559238),(1908,79169199677487),(1910,129206576603278),(1911,932356183070220359),(1913,136349643120727),(1914,1117024664621293736),(1917,1080994218401956011),(1920,14094123101),(1923,16107814993),(1924,4464634533977860276256),(1928,113260301246479),(1931,12322888959833657434129),(1936,9298086840439994327101),(1938,121509659500714),(1939,102816485367922),(1944,128104447197230),(1946,1121528812259319953),(1948,4501514496481178279968),(1950,3172948079714691530758),(1951,15089729419808786939933),(1954,139102986379445),(1955,139104395788469),(1956,307042983687456023622700843014),(1958,224306613780509),(1962,4612104892779514535976),(1964,1085481323140030609),(1969,105563720744993),(1973,1139544862251368629),(1977,128655411290235),(1980,1085473625417654417),(1984,105563720712225),(1992,1135043456009175133),(1993,1135020366264770638),(1994,1135039057962598493),(1995,869295894964707473),(1997,132504104444049),(2002,9298239962828331688015),(2004,34155401386895302713409567),(2005,1058470170803527819),(2007,9298244509318174343337),(2013,7637668203528969142410),(2014,129207046324394),(2016,1080972771884908625),(2018,932332544376094859),(2024,1135039055748030576),(2029,12322934004626561294350),(2034,1139531665829879979),(2037,139102315061402),(2041,113809051148334),(2047,1058459725308936346),(2052,96768432914478),(2054,120960239394955),(2055,9298194926832661831741),(2056,120960708993171),(2058,12550668447),(2060,114856807863553935649808413),(2061,109412398910643651826237482),(2064,932332544376094855),(2065,968387730009702535),(2066,1058472919917772935),(2073,34155991723241357808361504),(2075,1139543212648112304),(2078,10603470877),(2079,869293695672983697),(2081,1121502421430042769),(2083,106115422740637),(2085,139104396075208),(2086,1121528814205796521),(2088,129206509035667),(2089,132504104607790),(2090,2039922),(2091,9150638968851158327395),(2093,79724190687278),(2097,12322785372643577421855),(2101,968380033428308121),(2107,75264635254997320633229446),(2109,12987070844371237863453),(2110,869282149592932502),(2111,120959836577951),(2113,9335174030111171543185),(2114,132503030800430),(2117,586846450401634976841080094856),(2119,96768433111086),(2122,139101778436253),(2125,136352327991353),(2126,128658296430691),(2127,111834272426474687020556370),(2128,12618117938602933084182),(2129,9335137999114122969294),(2132,136902151151792),(2139,1139547611030438069),(2140,1139540460647653546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26344d88f910a01 0x2ec490903d0036 0xe24434895b010e 0x14c031807b0d82) (w 0x18e36080b88037 0x1c34059805312b6 0x1ee4ae80010036 0x16ec2b8814f0111)) (q (w 0x2ec4b189211c36 0x255c059807b04ea 0x1b041c488690e1a 0x6c49a80530232) (w 0x173c495407b8002 0x21e4b18121130a 0x22204cc3c10001 0x16ac4df85b11baa))) (q (q (w 0x2be24689588113 0x26fc04480810c69 0xe2443480af08e2 0x2267b180ff1436) (w 0x214c6ea85b10eb9 0x24f42468471137e 0x9d4360895b0112 0x18447b1816118ca)) (q (w 0x6c029870d00f6 0x2e44ae40898002 0x257413a8062815f 0x18e044805312b6) (w 0x2044c3410001 0xa4400040b99e4e 0x33614c8000818b 0x206dcdb70001)))) (q (q (q (w 0x68c00040df9d6a 0x3be0d0800081cb 0x2086c1950001 0xee4000411d833e) (w 0x4a61de80008243 0xa2209ac3bf0001 0x5c19e4145802e 0x53e1458000829b)) (q (w 0x20a8c17f0001 0xa3c00041539d6e 0x56e554800082af 0x20b0c8fb0001) (w 0x3104000416d917a 0x5d665d800082df 0x20bfcb7d0001 0x2e740004181834a))) (q (q (w 0x62e4f58000830f 0x20c8c1a70001 0x5c76641959296 0x6667718000832f) (w 0x20cfc2fd0001 0x21ac00040ad815a 0x68e0e580008343 0x60a0d2c9f50001)) (q (w 0x3c940004183802e 0x6a65488000834f 0x20dbcab30001 0x392c00041bf8492) (w 0x76682380008397 0x20efcb3b0001 0x3eac00041b38366 0x6260c4800083c3))))) (q (q (q (q (w 0x20f6cb730001 0x3a0c00041f99442 0x66e0cd800083fb 0x20b3c1670001) (w 0x405400041ffa0fe 0x80e85c80008403 0x2104cc1b0001 0x1b640004211849e)) (q (w 0x8de13680008457 0x211ec2850001 0x1764000423f8752 0x92655380008483) (w 0x2127d0110001 0x32b400042539b7a 0x97e345800084b7 0x2133c29f0001))) (q (q (w 0x2b04000426d9b4a 0x9fe343800084fb 0x2142cb250001 0x1b7400042879586) (w 0xa2e7b980008513 0x2146cc790001 0xb5c000428f96ce 0xa4e00b8d4e8523)) (q (w 0x214ccd310001 0x73400040b38166 0xa7e15a8000839b 0x2151c2e70001) (w 0xbbc00042a785d2 0xace18380008557 0x202ec05d0001 0x2a9400040e381c6)))) (q (q (q (w 0x13e0278000856b 0x2161cabf0001 0x5c3444001a12a 0x5e00b808285af) (w 0x3f92041c05312b5 0x214a16cc0010b96 0x1424238870d0122 0x9d41c488690bde)) (q (w 0x319404186c112b2 0x2574031801b00a6 0x11c42d881b28123 0x19bc66b865b0a02) (w 0xe24434808712c6 0x2574360839d1126 0x9d402980830122 0x8d2031c04300c6))) (q (q (w 0x3b540fc4083831a 0x21e38687710492 0x25642b6856b0e8d 0x210c1c488690e72) (w 0x2461cc885b073a 0x1b0407980f50c91 0x21c04885de81e7 0x257436080bb1ec6)) (q (w 0x16c467581f88123 0x2444a089390a02 0x21a405d8f63010e 0x4062043c6c10712) (w 0x258c4ad89210b76 0xe2446880bb12a6 0x1ec03180870d82 0x1daa00dc0530036)))))) (q (q (q (q (q (w 0x29fc7f58efb0da6 0x18e086825b0b96 0x25743a28b2b0135 0x3324061407b8036) (w 0x105c21b80311426 0x9a413588e7044a 0x5ac53f8b2b0416 0x8d40908ff3056e)) (q (w 0xa7c145808b0016 0x14c01a806300f6 0x18e0a8814f0036 0x25844b1907b1241) (w 0x256a043c95700f7 0xe7444989632036 0x135c2f189608123 0x2574048847109a2))) (q (q (w 0x255c11e800b1fe6 0x9d400d80531656 0x18c4e5806302a2 0x3c04215406380a6) (w 0x10dc0188fc1001a 0x26e718847b0836 0x18e00d905500c5 0x1bba061c20b0571)) (q (w 0x22c0908b310da6 0x18c595814f0ea2 0x3d6029801b02a2 0x3d44e58b2b0ea1) (w 0x4154029801b00c6 0xd644b040638036 0xafc0d3876681eb 0x3fcc10380832012)))) (q (q (q (w 0x3d4145808b01be 0x1d14595895720aa 0x3c031801b00a6 0x255c05d807a8107) (w 0x6c1c488691656 0x6c82a808300c6 0x18e02980831396 0x6c59590550ea1)) (q (w 0x6c595408380c6 0x188c212806a81eb 0x25644aa895b153e 0x41544ab895d12c2) (w 0x6c029808301ea 0xabc490401b80c6 0x6a029c96312a6 0x46449a401b8086))) (q (q (w 0x1ae84282b680c7 0x255c1c4886900f5 0x255c54f81148107 0x258c37486c481eb) (w 0x15f41e64115a13a 0x135c1fe80b10ad2 0x10fc20d84d30a26 0x21a40438ff30562)) (q (w 0x6c7f98b8d0712 0x2c68298b2c810f 0x2e3411a8f47010d 0x6c0718ff300d6) (w 0x2bf46808f44810f 0x10e482980690356 0x19b421788f680d3 0x24dc4ba865907d6))))) (q (q (q (q (w 0x36c13a8ba312f6 0x141436f909e8233 0x2bf468085670eca 0x10e41c88b1f0356) (w 0x2c06d8f47161e 0x63600d815101de 0x4e401f858b1c59 0xbac35185f5044a)) (q (w 0x4640c6813982a2 0x286c7a3841700d2 0x21c1ce889301fe 0x4340a880ef0016) (w 0x1a600d8b0f02ee 0x74449e85ff127d 0x278414b866d0102 0x6c0718069046a))) (q (q (w 0x2c07f8a1b04ea 0x36c0bb815101de 0x2bc417f893e80d3 0x15a40e88567127a) (w 0x1204040802912ae 0x30c0e481ab0ba6 0x286c1c48869210a 0xa61c88b1f01fe)) (q (w 0x1a401480b100a5 0x2c043801b01c6 0x5dc086815101de 0x36c045813501b6) (w 0x2e3446a841a8053 0x3d2034cff302d2 0x145c00580690a9e 0x6c14485050a3e)))) (q (q (q (w 0xa4595808b02a2 0xe52058c0db0bee 0x1a411a85170b5a 0x428a08ccb2b00d6) (w 0x8d48428cdb0ebe 0x30c596418d8bb6 0xe540c685d30d46 0x2cac4ab80f50a0a)) (q (w 0x216c1c48869021a 0x3bc00581190732 0x17dc01481510162 0x36c045801b01c6) (w 0x132c26280ce8053 0x268a058cb270ace 0xd9c434856f011a 0x5fc2d886c10712))) (q (q (w 0x3b0c0588957021e 0x2240d0817f1662 0x6c1598c29021e 0xa4090815104ea) (w 0x42743b7408d81b6 0x11c406d86c104ea 0x4840468ff31c62 0x416c07440b18052)) (q (w 0x10ac1118a0909ae 0x1fc2d881391276 0x38d47a385570ac6 0x8c40ca809f0b32) (w 0x2cc41a4836303a6 0x4840a880071692 0x36c360838910d2 0x30e82b89a280ff))))))) (q (q (q (q (q (q (w 0x30c37089ad1349 0x2c7c3658ba300fe 0x2cc428283910ab6 0x1c1a481d30162) (w 0x6c07186c1011a 0x484199815101b6 0xf94598407f8052 0x1fc06f81bf00d6)) (q (w 0x36c0a880290242 0x11c0a340298036 0x12041c4856910d2 0xa641b18b0f0386) (w 0xd240f686a3210a 0x3bc0d185a30016 0x19ac09481fd021a 0x6c2fc8237048e))) (q (q (w 0x782023c06f0052 0xa44773819f0c32 0x8d48478bb502d6 0x4a405c81531d86) (w 0xa400d80e3008e 0x28242b48d68808f 0x16c41c4886906ce 0x38c2cc8f47161e)) (q (w 0x2c043805306c6 0x42140f6812903f2 0x3bc0d190530d46 0x2640bb810d01ca) (w 0x11c014801b0d82 0x2e47618190808f 0x6c01480470252 0x6c1088e7a8053)))) (q (q (q (w 0xa60218028808f 0x26bc4b187370e49 0x2e3c39a85690b12 0x7f407781ed0252) (w 0x383c023823705ca 0x255c06d806f187e 0x6c82a88c30e1a 0x399c26940478052)) (q (w 0x3b4c0348169030a 0x3f453f81111bce 0xb02035c4b50e1a 0x6f4160406f8d82) (w 0x4d41b18171044e 0x99c126802b0042 0x341439684c71b2e 0x1ae435b823509ae))) (q (q (w 0x1b0438680e31dca 0x243a015d0550156 0x24742b88929068e 0x26bc11381bd081a) (w 0x8c09a836302e2 0x134c20e8e65005a 0x58438087350d66 0x414c84281851206)) (q (w 0x1a5c03e802b05d6 0xc3420b84191bce 0x255c071809900d6 0x415402386c10e1a) (w 0x6c01480ab001e 0x8940b9806e8047 0x135c395872d0042 0x1adc0d5805f04ce))))) (q (q (q (q (w 0x3fcc05590550d72 0x8482980528043 0x1a420c8c650d2e 0x1b0438680e30016) (w 0xa400d9055008e 0x3bc0868177001e 0x18c73d40218046 0x8601480210047)) (q (w 0x2d24015c10f0269 0x415438681811662 0x14e02380210052 0x2c21286010145) (w 0x157c4ac895b12aa 0x39407789350d82 0x1c344ab805302ee 0x84014801b20aa))) (q (q (w 0x6e0148023008e 0x54424581a11691 0x22431640219c6a 0xa6057895a8047) (w 0x356a023c7311c7d 0x1dc00d40538bde 0x17e16c80ba8037 0xd22031d07702e1)) (q (w 0x1b0401440698206 0x1ae07782b28053 0x2572037c55f1269 0x441e6407d9b02) (w 0x461cc87cd03a2 0x1fe07780e50015 0x187c2328f310c99 0x58c2208ff309a6)))) (q (q (q (w 0x6c3898b48810f 0x3bd471b408d82a2 0x11047f98b150462 0x6c159834902c6) (w 0x36c31640ab81b6 0x53c09a80ab0112 0x25742388090815f 0x9d4048c6c10342)) (q (w 0x4d405580af01b6 0x36c0a780748157 0x8e06d814f0046 0x8c38980911691) (w 0x9d406d81510156 0x6c703801b026a 0x67426940238132 0x58c2208ff30c3e))) (q (q (w 0x2a7c2dd87b480eb 0x2464b089631242 0x1d415980890269 0x8c00d8243046a) (w 0x2ae06d85fb029e 0x232057d0851f5d 0x1c4c010408d81b6 0x2ac06d80230036)) (q (w 0x8d4044808c8043 0x2ac09a8021015e 0x36c0a780230036 0x8600d8e070132) (w 0x8400d808700d5 0x6a011c0db0bf6 0x4840458023014e 0x1ba011c0db0042)))))) (q (q (q (q (q (w 0xacc0b180750146 0x22c0bb801b01de 0x36c2fd80210242 0x6e473d406b8046) (w 0x381c011806b03d6 0xa7403f40238036 0x1ae01180210036 0x8203ac0ef0015)) (q (w 0x2d7c0fc408780fe 0xa8c01081a3009e 0x236043801b0046 0xf443e388690ba5) (w 0x28e3898957126a 0x43404382a3011a 0x1ac01081770036 0x29c14e800a810f))) (q (q (w 0x8400d80ef01ca 0x21e04386c10046 0x28c34182030469 0x4340d186a30df6) (w 0x21c14d802102ee 0x236035801b0046 0x5dc0d186a300dd 0x1b0401180870042)) (q (w 0x381c021806b011a 0x1dc00d870b0036 0x1ddc038895c8037 0x861ce87eb035e) (w 0xaec0bc86610341 0x1c34004801b13c2 0x8e09a80b30692 0x1ae01185f9038d)))) (q (q (q (w 0x1be01182750052 0x2552038c21d0959 0x75c26b8081097e 0x1de5ab847101da) (w 0x16040528fa51f25 0x211403b821f010f 0x12bc49081c30732 0x8203bc5f90086)) (q (w 0xd2409a40218386 0x9d40388020811b 0x24840e1808680e3 0x2403b80430082) (w 0x8d400d8021064a 0x2340388275018a 0xa400d802300de 0x52020c02304ea))) (q (q (w 0x3ea2037c5dd1306 0x1cdc7e8898f123a 0x26bc257847100de 0x37b42fc870d12ae) (w 0x84821893503d6 0x6c062823500d6 0xa4020802304ea 0x18a010c2750046)) (q (w 0x840fc40238b12 0x10642b80f48043 0x18e00d803312a5 0x6843f38c8f13c1) (w 0x1ae09a83491986 0x1ac4f082bb0c59 0x71c0e1806280d7 0x9d401480210bf2))))) (q (q (q (q (w 0x844a9406380d6 0x1be78386aa80d7 0x262031c0630131 0x31c4aa407184ea) (w 0x3fc14a82a90102 0x24d400d806b05ea 0x9d407b813e80ef 0x5c0798099079a)) (q (w 0x1c5c154909d12b6 0x22c407f874500c6 0x16541aa80210786 0x6c03582f51e72) (w 0xa1a00bc93500ee 0x6c1ec80c70102 0x4c43cd40778d82 0xf6c386822d12ae))) (q (q (w 0x24841aa817b01e2 0x28344718a151452 0x1dc4aa8f1105b2 0x9d4062823504a2) (w 0x1ac17a86c100c6 0x177a03bc01b002e 0x3c446a388471fb6 0x256403b8e3b12aa)) (q (w 0xbd436080630bf2 0x24d400d801700d6 0x18e3868b82802f 0x3c4200bc01712b9) (w 0x1ae4a986c3038e 0x1de0e189350bf2 0x100404080571e21 0x1b0c4da8bd50596)))) (q (q (q (w 0x254c84e802912b6 0xf0c5a0895912c6 0x24d436083891142 0x6c00b895d00ee) (w 0x5e200bc0430042 0x233c1a487bb0012 0x8604c81351492 0x5c02bc68313c1)) (q (w 0x17fc33689e080ef 0xb2c16282a8810f 0x1fdc16b86c68147 0x264c0018f3d0dca) (w 0x25540798019084a 0xbac1638a6b0646 0xe4458f83891026 0x256c1418cb111e6))) (q (q (w 0x182431586210c1a 0x220c84e80ff0146 0x134a001c959073a 0xaa44aa808109ee) (w 0x183420e8003052a 0x32c447980870146 0x256484e896112b6 0x6c1ce888301fe)) (q (w 0x1dc4a989350007 0x1de00d80170042 0x254c14a82eb206d 0x1a0c49a87bf18d6) (w 0x3d22043c01b1926 0x17fc284823b0926 0x2961ce87eb05a2 0x10046d5842918a1)))))))) (q (q (q (q (q (q (q (w 0xbc417680a5058a 0x25c14a80f10df2 0x256c0e2826f0bba 0x1a6c4ac8051213a) (w 0xe7444187170e8a 0x1dc0438953126a 0x5c2fc801b0042 0x1de138908a8043)) (q (w 0x29ac27b8bed046a 0x135c2a140879f36 0x193c31086030d76 0x1b541b78402812f) (w 0x3c41c488bf012e 0x7440dd82d112aa 0x258c37489610646 0xe743f583990f9a))) (q (q (w 0x3c440438bb8812f 0x26413a80970102 0x8400d8959119e 0x5c58785f904fe) (w 0x1f9c4aa4087926a 0x38f4302805b15aa 0xb4402c8144812f 0x1b1c282809700b3)) (q (w 0x1f843fa814d0ab6 0xaa407882ed1b6a 0x254c327832303a2 0xe6442287cd01fe) (w 0xe4458f839d0fd6 0x2040638f10812f 0xfe404bc097014b 0x258437483891026)))) (q (q (q (w 0x256449a896312a6 0x21e010801b010e 0x115c36d849d1041 0x29e07d829306a2) (w 0x29c11d80190801 0x1f3419181d10df2 0x2c7c36388d10732 0xe7444182e30722)) (q (w 0x115a053c389117e 0xa4c3ce8351179a 0x3ec0538093011e 0x1ba44ad86c705c6) (w 0x4544b1909d12c2 0x220c58f8959126a 0xe241ce8391117e 0x21e010801b010e))) (q (q (w 0x1e1a055c8cf1dad 0x135c0ae84210032 0x3c415482eb0d76 0x1f3407f832303a2) (w 0x254c1cc8a65108a 0x23cc79a89551e22 0x3b7c05589530b1e 0x24d434d827f046a)) (q (w 0x1b1c1998134815f 0x2c7c1528e3d0dce 0xaa44a940b18722 0x8d477280ab05d6) (w 0x113c12e86368157 0x100424282210032 0x2e405880aa8173 0xc8c0e880f30df2))))) (q (q (q (q (w 0x3fc4b187170d36 0xe743f583990f9a 0x42744ac8391163e 0x13dc02940ab92b6) (w 0x14e0408f111772 0x220c057895b0156 0x256449a8963073a 0x17e400d8021010e)) (q (w 0x110a010c043002e 0x11c481b84d705d6 0x31ac13a8235209a 0x2d8c34187bf149e) (w 0x3c4402b827f0036 0x6b400d89630266 0x8436087370bf2 0x38542d24017802e))) (q (q (w 0x75420282cf01c2 0x9d4059840305d6 0x19ec05e835a8043 0x95429288770cf2) (w 0x188c5aa880f087a 0x2482043c9610dd2 0x87c10e890d008a 0x844b180871b8a)) (q (w 0x2244e0800b11e6 0x4d413a80cd0666 0xd341fa809902c2 0xe2446888bf1142) (w 0xe4458f839d0fd6 0x1884353402192ba 0x3b5437f866d0e6a 0xdbc3a2818f12c2)))) (q (q (q (w 0x254c05286c2808b 0x256449a895d0042 0x3daa010c01b002e 0x21e11982ab06ca) (w 0x21c055c0710051 0x135c7228508815f 0x304426082cb083a 0x2041ce888319da)) (q (w 0x6c01080ae8163 0x1fac1674021802e 0x2ee416740af873a 0x42a413a80bd8656) (w 0x29415440c38132 0x3fc49a80c312a6 0x30e00d839d0fd6 0x33e76984170411))) (q (q (w 0x2554386865312ad 0x16c4908c93019e 0x17e400d8e3d02f6 0x744078805912b2) (w 0xe643e6864f0646 0x29400d839d0fd6 0x254c6da82ed0fc2 0xd3406182eb2152)) (q (w 0x6c49a8021002e 0x9d405e840280b3 0x25c05ec09902c2 0xe743f58935069a) (w 0x30e4b186e90036 0x25c067c1610805 0x16437480c305d6 0x8400b834d12c6)))))) (q (q (q (q (q (w 0x16600d8959126a 0x2047888c7d05a9 0xbac38182cf2096 0x1a0c3dd8edb04ea) (w 0xe743f5805916c6 0x8400b85f90036 0x25e19590a880b3 0xa0c13d80f31c79)) (q (w 0x1fac05782210646 0x30e1c88b1f073a 0x24d41ce888300a5 0xbb471e405392b6) (w 0x1c5c85480b912a6 0x2e6175869b069a 0x258408a86e9014d 0x30c07986f90172))) (q (q (w 0x258c029832303a2 0x1fac1cc87cd069a 0x25641c88b1f073a 0x14e4ad909d126a) (w 0x107432e80a30801 0x13dc26884d308e2 0x2047888bb912a6 0x3fc1a680c3017a)) (q (w 0x25641ce88930fd6 0x28e4ad909d126a 0x1e6c71e80190c19 0xc8c0e880f30df2) (w 0xe7444183990f9a 0x1832053c391163e 0x29c16482c70672 0x33c4a982ed1b76)))) (q (q (q (w 0x14c3a280a305d6 0x256449a909d12b6 0x8402c839d1106 0x8600b834d0036) (w 0xf409280d70061 0x2c51481d50872 0x9d406684030836 0x5846a680891576)) (q (w 0x6c05981350132 0xd9409a403d9766 0x77401e40539db6 0x38f201ec6c10166) (w 0x2484078817b07b6 0x450a88e31452 0x671d848304ea 0x16676a866d1819))) (q (q (w 0x1644b0862300dd 0x3a4a02cc95d12aa 0x1640008a19008a 0x25741a682a9115a) (w 0x166052801a8003 0x6c01e800112a5 0x258c028873d0d82 0x33c4a9403d8e6e)) (q (w 0x16401e82eb05ea 0x24d44b1805312ba 0x84360873712b2 0x5c11881550bf2) (w 0x192a00bc0430036 0x370c04b84f71cba 0x166c0e888f30102 0x9bc1cc89550f9a))))) (q (q (q (q (w 0x5c0bb801b126a 0x2fb2010c1c30462 0x370c7cd84f700ee 0x8d4467895511e6) (w 0x9bc2cd81d10102 0x17e413f801702ee 0x6c1cc87cd0042 0x2552010c1c3126a)) (q (w 0x5dc2fc826f038e 0x70c00d8021002e 0x2047764021926a 0x23cc3e684f703a2) (w 0x9bc2c78b7512aa 0x5dc00d893512a6 0x257201ec021002e 0x6c01e893500d6))) (q (q (w 0x860e180210bf2 0x262c0778483150d 0x14e10f8d36807b 0x1d9420183690a71) (w 0x94680856705d6 0x77401e843f142a 0x9d40bb80b30e1a 0x3940778e3b0016)) (q (w 0x1a0c1028a4e80b3 0xf4059406b8bf2 0xe0201ec5f9002e 0x9444ab812f025a) (w 0x1144b082350e1a 0x165479c8355031e 0x23c01e895305ea 0x22840e8825f0102)))) (q (q (q (w 0xf3400889550f9a 0x17e413783990712 0x24d43a2864f02ee 0x257400d895900a2) (w 0xf600b802100d6 0xde05980371f79 0x30f44868ac512c1 0x23cc201805306de)) (q (w 0x31416789c105d6 0x1f2c3f5803704ea 0x1640ee895503a2 0x6c02881770166) (w 0x41a48286806f 0x2564028864f0bf2 0x600d895d05ea 0x13c4632811f12c1))) (q (q (w 0x3c445dc8eed12ae 0x254c000808103ba 0x257401e80ef006e 0x844ac893500d6) (w 0x600b85f90036 0x168441984d10b49 0x7d40348203080a 0x42c090834906c2)) (q (w 0x3642010c081039a 0xbd40cb83550162 0xe244098a271e72 0x1fa01bc391163e) (w 0xc2698f47086e 0xdc4ae811109ee 0x2564028909d12a6 0x25542cd88f312b6))))))) (q (q (q (q (q (q (w 0x22e43fc808104de 0x2c7c1e680f31c02 0x5c0bb81d10722 0x1b0400d80ff1436) (w 0xe3a289350002 0x21c0fc82750191 0x256484e80030042 0x1e5441b826f12b6)) (q (w 0xe4458f83cd01e6 0x3fc50d81d1011e 0x5dc00d89350022 0xe00086c1002e) (w 0x1aa42388eef0c19 0x19bc5ea82cb058e 0xe24450895d0052 0xe5c5a083911102))) (q (q (w 0x256c4ac909d0d82 0x356a008c9630102 0x204001801109ee 0x9bc0e888f312aa) (w 0x427449a89590b36 0x3fc1c88a1b1102 0x5c00081770d82 0x99418140018036)) (q (w 0x2f941b985b11326 0x255c098867f0612 0xbc419187450e26 0xe00d80ff0552) (w 0x106c5f287031c55 0x255c347868d046a 0x25543898ea717da 0x39040bb80f10006)))) (q (q (q (w 0x299447982eb03a2 0x163c1548b410f9a 0xf0c5ba80ff0646 0x1c2c027896112a6) (w 0x256c49a86c10002 0x13c4a940038036 0x1b044ae801b0d86 0xe49a80010006)) (q (w 0x4034282817f0015 0x10745f2854d0b62 0x258461c84d3153e 0x2ee4040870b09ee) (w 0x216c20f8869126a 0x3c4438989570732 0x6c4ad80010006 0x3cfc7a640118d82))) (q (q (w 0x32a45f284e7062e 0xbd43a2896106f2 0x6c2ca8f3906aa 0x21a4008895d0e16) (w 0x13c4ab8953083e 0xc0408f110e26 0x400d86c112b6 0x46812804c8007)) (q (w 0x255a00bc70b0001 0xaa443a871307da 0x13c4a9895d05ea 0x3b42010c01b12c2) (w 0x255c014cbe50b62 0xbac154887512c2 0x3c4401087130f76 0x13c4a989350036))))) (q (q (q (q (w 0x8600b80010006 0xbd41548875074d 0x13c4a989350036 0x255c00b89610006) (w 0x5e00080210e26 0xc00b813312b9 0x20400840178042 0x6c0018021002e)) (q (w 0x1540c140038002 0xe6442287cd0b9e 0x4e00989248023 0x11c42d881b31241) (w 0x211c0a485010b76 0x1cdc093401790ea 0x1754388402192c6 0x25843748a9f07f2))) (q (q (w 0x207445f87130e16 0x3fc1c4829514ca 0x258c39b85fd0732 0xde34d801b12aa) (w 0x5d43858bdb00f5 0x9bc0bb803712a6 0x250c4ab839914ca 0x1cdc4aa85dd0e26)) (q (w 0x86010801b12c6 0x44422801920c5 0x38840e880f10732 0x1cdc78380171436) (w 0x258c4ae801b12aa 0xa541fc81e68023 0x92a00bc0ff103a 0x2640ca87131c8e)))) (q (q (q (w 0x7ec00b8953047e 0x24d4137817712c2 0x2554385839914ca 0x8400889630e6e) (w 0x24d4000801b1e22 0xe9c6e540118006 0x1c4c4ab839914ca 0x258c39b80010022)) (q (w 0x3d545f240178006 0x7cc27380950c62 0xbd44da8a271e72 0x3fc40e839914ca) (w 0x6633783891142 0x3442d8821b00b9 0x1ec1698be5021a 0x299449a870b12c2))) (q (q (w 0x1cdc38989570732 0x17f400c895312c6 0x1cdc389895712ba 0x6c00b895b12c6) (w 0x3c2200bc0010006 0xf8c1f089d50a2a 0x4b443685bb07be 0x4241d389210122)) (q (w 0x25843748a9f0412 0x258c241870b0fb6 0x2f9200cc71312ae 0x1cdc54f85e30542) (w 0x22fc374896112ae 0x1c2c20f88690043 0x5c34d801912b6 0x24d44b180110e26)))))) (q (q (q (q (q (w 0x600085fd0006 0xb6a001c09f0175 0x122008c37307ae 0x2a4c85040178126) (w 0x109405b40199c42 0x10c000403781e2 0xf60ab824a8003 0x11612d8abb0175)) (q (w 0x7940f18025017d 0x13e62581e4809b 0x232028c14303dd 0x2745a64055800e) (w 0x13e027800b0426 0x47402a8001047e 0x7a202ac5470002 0x16600d80bf1852))) (q (q (w 0x2340048135000e 0x204057405d8002 0x1be6b7895480d7 0x1d8c322872904e5) (w 0x2640628c8f046a 0x22409a8cc304a6 0x78c06a80d7026a 0x2c6b080ad03d2)) (q (w 0x904385801b02be 0x23203bcbb30002 0x2645c18c8f1daa 0x177c2a38077000e) (w 0x9b413a806a80ef 0x42dc02a406b8132 0x47403b40558bbe 0x8a202ac00100aa)))) (q (q (q (w 0x2fc005827d1bba 0x6c000804d00b2 0x7a467c846e80b3 0x4ec2c48ed518d6) (w 0x2ecc5c18229191e 0x1c04c80c500be 0x6c120804d00b2 0x42dc02e40778002)) (q (w 0xe42ef854700ee 0xe6000811d00aa 0x2740f481f103c9 0xd24119817880ab) (w 0x1c02ec1350132 0x6c05f8b3e80ef 0x1aa047c0010482 0x25744a982f50386))) (q (q (w 0x3c84023900e8123 0xe6453288451e72 0x26247ca81da808f 0x70c1cc8a65008e) (w 0x7944ab820f12a6 0x2c0508e9700a2 0x6c32782410122 0x11e38580390002)) (q (w 0x1c2c02380390155 0x1cdc03881ae808f 0x11c258803912c6 0xe6000811d0036) (w 0x6d2023c2f500d5 0x2c04c824102ae 0x1c2c01c801b0e1a 0x11e023895280e3))))) (q (q (q (q (w 0x38ec82880c5054d 0x1c44ae80470d82 0x17e401c80010036 0x13d470b40478e16) (w 0x11945c7873480e3 0x2bfc281827d06de 0x6c0388229057a 0x41c0008cc503ca)) (q (w 0x83c584809a80e3 0x2d4426b80710582 0xb40f28cc512a6 0x2d409d800d003e) (w 0x1c4a790212046 0x47401c8001008e 0x904005402d8002 0xb6021802c8073))) (q (q (w 0x16c409e8a651399 0x2e0c0ff81e90732 0x90403680650d82 0xb4000800b0132) (w 0x17f403c8954808f 0x426c03740338066 0x23c2d8821312a6 0x6c11f824f15a6)) (q (w 0x299c4aa406f8002 0x3772038cef32136 0x1e600481b7017e 0x2574016807112a5) (w 0x24600d800100f2 0x2574048806f12ad 0x5c2023c02d008e 0x8a42c38a43032a)))) (q (q (q (w 0x2ecc6a68135003a 0x70c0f481e30006 0x1c000814300a2 0xc1447c401d8d82) (w 0xb3c22189db131a 0x4ec38281e90102 0x254c17a80711d2e 0x744ab8b8308e2)) (q (w 0xb44a9801b0066 0x11c003809904ea 0x331200ec95d0002 0x257417a806b0056) (w 0x400d800f0016 0x1562015c01d12a6 0x4ec4ab8cc51de6 0x40848118125001a))) (q (q (w 0xb4000801d0056 0x61a006c001023a 0x10c006401d84ea 0x2c0368062801b) (w 0x30a409a402b8132 0x262019c009005b 0x420c35c8b19191e 0x78c0c480d901ae)) (q (w 0x230c522803303d2 0x2402c8001047e 0x27b44814033801a 0x1a0c5b184f91daa) (w 0x1c340194047a106 0x367c1b3402b8056 0x7fc0f486c10b62 0x2c03680650482))))))))) (q (q (q (q (q (q (q (w 0xce01580010132 0x174420b853d0889 0x8fc704824f1926 0x36406b87130bf2) (w 0x2405f86bd15a6 0x3582031c14103d2 0x1643418bb31c46 0x166004800d0002)) (q (w 0x16c40b3810f0509 0x244c02c81c306ce 0x1e4015800d00c6 0x8fc00d80010066) (w 0x340318b0f0066 0x6c00080330056 0x11c114804c8057 0xce461801b00be))) (q (q (w 0x11e4ab82590ab1 0x4940f781591341 0x6c01981c3008e 0x230c6498275000a) (w 0x343868b830cc2 0x401580070132 0x5f4118808c8067 0x19840198e971342)) (q (w 0x31400d8b831926 0x1c3401580070132 0xce000800d1186 0x1eec02b823102f9) (w 0xbcc4a940478036 0x11c0e180af11e6 0x50c02881e90102 0x26406282750036)))) (q (q (q (w 0x91421d40478002 0xb340be86b309fa 0x6c3dd8b0f0622 0x198c23f80c5001a) (w 0x1c04c8b830cc2 0x244c0e1855880af 0x255c0f78e97024a 0x241c039819280b3)) (q (w 0x8202fc165131e 0x1cdc1cc838914ca 0x2e0c238805900be 0x17f45874021800e) (w 0x6c02380570042 0x34015869b0002 0x1400d805d0066 0x682010c02b000e))) (q (q (w 0xae01080390906 0x401580b5018d 0x50422a402b8042 0xce00080a903d2) (w 0x254c02e8ee900d5 0x6c3608001001e 0xce010802b0066 0x2a402a802d03d1)) (q (w 0xb6007802c808f 0x16440e240578042 0x1640258b0e80b3 0x94c11484f30996) (w 0x3425a81a91c2e 0x78c005816d0002 0x11c02b8fc503d2 0xcc2fd80210002))))) (q (q (q (q (w 0x8c11440478056 0x34ec2a085c50e5a 0x277a011c70b061a 0x11b45428ccd0726) (w 0x2c3c69d8cbf0c7a 0x59c5df84c70046 0x5b4044810104a6 0x3400d805d026a)) (q (w 0x3f1402380330056 0x15c0f480a903c6 0x1da006c0010042 0x6c015800d000a) (w 0x360218001023a 0x4047821715a5 0x85c0c540218072 0x40ec81c3010a))) (q (q (w 0x8400689570166 0x400d803900f2 0x21c0464021801a 0x85c62681e48047) (w 0xce00680010057 0x41ac0ec870d028d 0x1b041cc8a650002 0xcc00d800d0046)) (q (w 0x85c0ac40238042 0x2640c5806904ea 0x1b04000801b039a 0x40ec81468067) (w 0x1b04006839914ca 0xcc015870d0042 0x483580210046 0x85c05f4023801a)))) (q (q (q (w 0x240a08ad303d2 0x34000801b0046 0x26401e800a8013 0x8fc01080090036) (w 0x7541a440098042 0x14409a81950806 0x4004801b000e 0x2e3c3b14021801a)) (q (w 0x51a011c683026a 0x8c0e1839914ca 0x76402e80210e1a 0x400d906b00a2) (w 0x240038005001a 0x85c05081e4800f 0x258c39b80848043 0x1c4ab80b303b2))) (q (q (w 0x14010804d042a 0x4006801b0012 0x248c003c001023a 0x17bc47e40098002) (w 0xa9c09f806b1492 0x1b04007802d0016 0xccc04c82750036 0x40c58217026a)) (q (w 0x86006895b000e 0x7640058b3703d1 0x84811800f005a 0x481180090e26) (w 0x408e8007001a 0x3ffc30b85f88013 0x120c58c8415148a 0x4dc83e40218166)))))) (q (q (q (q (q (w 0x1c00480208047 0x86000800d03b2 0x3f1415a82150f45 0x1c004800b0057) (w 0xd9a016c001001a 0x3c044ab86c104b2 0x8c004802102da 0x1dc000800d005a)) (q (w 0x400d80210056 0x1e0048007001a 0x1a004c2151069 0x60218001023a) (w 0x1e4ac83451219 0x2caa006c00120a9 0x470340218002 0x6c00385dc8047))) (q (q (w 0x255c4d78955126a 0x1e0118f810042 0x299c255891512c1 0x8c48882f509ba) (w 0x254c00d895d0086 0x3b6a015c00d2136 0x47401580010456 0xe3c4b1402d800e)) (q (w 0xb4021890d12c2 0x84489895712a6 0x7c16e402d801a 0x154027885f0586) (w 0x8040c38229189a 0xe3c4b180031192 0x47411f890d12c2 0x255c01589530002)))) (q (q (q (w 0x10c00d800d1226 0xe0038021005a 0x232c40b89d500f9 0x6c4a9800d2136) (w 0x44c003c0210046 0x7e00080030046 0xe7c7ac828b11d1 0x274c4b088f3002a)) (q (w 0x23944a989350036 0x26bc4ab88c902d2 0x426c011801f000e 0x8448980010006) (w 0x258200acf81001a 0x26bc00189570212 0x122015c00d0042 0xf3413b809301f2))) (q (q (w 0x244c4b189cb0646 0x255c4d7802b12c2 0x254c00a801b0042 0x560218935001a) (w 0x120c063816f152d 0x408e800f0057 0x4740078fba805b 0x232406e81de8067)) (q (w 0xa7c08e800f0066 0x2cac48986730002 0x5400f8961000e 0x4001800d2136) (w 0xb400a400792a6 0x474015401f8006 0x342a015c30b0002 0x23142c288f307be))))) (q (q (q (q (w 0x1c00f89631396 0x6c006909b12a6 0xe02180150006 0xc003c0010069) (w 0x244c21283fe802b 0x3c444aa890d12b2 0x844ab800d126a 0x8d200fc01b0046)) (q (w 0x26bc084402d851e 0x44e58b2b12ae 0x344b08935003e 0x2cac17c401f802a) (w 0x12a42d889210332 0xe4442b857f06ce 0x24344b08963003e 0x400a800d126a))) (q (q (w 0x49410b81e2802b 0x7e78b90a111e6 0x258400f802b12a9 0xe244e5849b001a) (w 0x2b5c42a802312b2 0x15c42dd85e510d2 0x84059895712c6 0x764490890d0036)) (q (w 0xe0218003002a 0xbd4783883f12ad 0x25744aa89591e22 0x6c4a98b2b12c2) (w 0x5600680230002 0x188c81984d71809 0x2a7c4ae89590016 0x5bc010895312c2)))) (q (q (q (w 0x6c00a8483001e 0x5600680230002 0xbac179812b11e5 0x21d4014401f8036) (w 0x95c00f82951a8e 0x7e000801b0d06 0x3c2443a874b0e1d 0x742014c59f0bca)) (q (w 0x21a450d8ad7006e 0x9e4471402b90ea 0x1d343ce879f1b76 0x17545f28c191722) (w 0xa41bc83730056 0x4c400f89630c2a 0x3c4400c8425025e 0x258454f895512b2))) (q (q (w 0x844ab893512a6 0x8c32780010036 0x23ca00fc015001a 0x301443a84f71962) (w 0x254c4b0800b074e 0x5bc0108957126a 0x5400f8483001e 0x5600680010036)) (q (w 0x3c4417a8f07107d 0x25844ae895512b2 0x12240f0401f92a6 0x5602180148053) (w 0x10462a886d0dd9 0x38f2019c95701ea 0xbb423a88130022 0x70423189210f8e))))))) (q (q (q (q (q (q (w 0x460bb810d03a2 0x16bc03380610d31 0x308401acb311c2e 0x135c26f88f30022) (w 0xc0198505070e 0x3c4454f895b12a6 0x64097801f084a 0x2564006896112aa)) (q (w 0x2cac4ab801b0046 0x4600a828b0002 0x130c176805b1c79 0x1f2442082a903a2) (w 0x109407a804110ba 0x11d475d403392ae 0xd201bc463142a 0x23cc610803702ee))) (q (q (w 0x14141c384d709be 0x441b989930066 0x256c4a980030472 0x4c4212801f1e22) (w 0x25844aa8019025e 0x6c0118959001a 0xa2c0008b2b12ae 0x30846c54011802a)) (q (w 0x7dc4fe88f30c42 0x109454f896112a6 0x7c464895912aa 0x6c5958957001a) (w 0x5414580010046 0x1954261401f8022 0x1fb444088450c1a 0xdcc4c982d10fd2)))) (q (q (q (w 0x254c008801f06f2 0x1094788801512b6 0x255400c812f0262 0x8c4ac800d12c2) (w 0x459589570036 0x9bc2d88c688023 0x255400883670ca6 0x8c4ac801b1e22)) (q (w 0x45958a9f12ae 0x20640e74011801a 0x2d5a00fc09902ee 0x8bc07380eb0432) (w 0x6c0aa802704c2 0x48a013c0030076 0x145c2c98d210176 0x106a019c0030002))) (q (q (w 0xcc5b6847b1192 0x7c0928031086e 0x346401d82dd004e 0x39341b784d711e6) (w 0x6c3118be72066 0x255c4ac89610006 0xa7c1458b2b153e 0x3c000808b01be)) (q (w 0x6645218dd6803f 0x190c35d826907ca 0x2f942d881b1046a 0xfc4798cb110ea) (w 0x5a406e88e51b12 0x37c00f895d1192 0x8c001808b0516 0x25844a980150036))))) (q (q (q (q (w 0x45958957001a 0x2a00fc011001e 0x69446488e51b12 0x23cc26b895d0b62) (w 0x163c2f184a306ce 0x2a7c008800f003e 0x2584595895912ae 0x6c000874512a6)) (q (w 0x2e42008c00d0046 0x14146dd854d0846 0xfe400b81990552 0x204c09785b11242) (w 0x3fc24a84a910b6 0x2a7c065853505a6 0x25844b189cb12b2 0x2cac4ab895312b6))) (q (q (w 0x5400d80010022 0x10c49a800d0046 0x77c09d90208023 0x2a340274015801e) (w 0x7e10681ca802f 0xc000811d0029 0x6dc6268bf0802b 0x6dc00b80030022)) (q (w 0x5e00880031d2e 0x25842b789c71aa5 0x255c38284b1004f 0x5c00d800d0042) (w 0x7c00140318046 0xc6018895c803f 0xc1098e971621 0x45c01340338022)))) (q (q (q (w 0xcc01089570962 0xc4011801b001a 0x1d8a013c04312ba 0x44000811d0456) (w 0x2ebc00940318d06 0x4e4bc88f712ea 0x66c0cf860f0051 0xf7c0a585d28053)) (q (w 0x4c47982f31242 0x258c4ab90550036 0x5c01180310042 0x1341068001004e) (w 0x400d811d0052 0x4e00b80110006 0x137c78b8ad901a5 0x25e447b897512fe))) (q (q (w 0x94c0368186804f 0x408e83e51662 0xa6009808b0022 0xab41fb83091209) (w 0x2ef41ce87eb035e 0x7400d80ff103a 0x255c013802912aa 0x6c00b80110042)) (q (w 0x174a00ec023001a 0x21a40108957003e 0x3400e89cb0712 0x5400b80110026) (w 0x1c008c0430022 0x4410f845c800f 0xa3411a40138006 0xb200ac00101ca)))))) (q (q (q (q (w 0x37b46f8801502f2 0x4410f80010036 0x1c4e540158006 0x5cc2348646802f) (w 0x6c140802504e6 0x3e5c0eb401d8006 0x209c11a8325003a 0x4410f80050076)) (q (w 0xa3481f40058006 0x44001800102ea 0x256454f802e803b 0xdbc4aa895d12c2) (w 0x44001821f063e 0xbac7888a14803f 0x14147840b04ea 0x87c00d8001104e))) (q (q (w 0x7c03f80110006 0x4c010801d02ee 0x3de2002c9350046 0xc10f8005183e) (w 0x1600a80430022 0xc009c21b0089 0xac00c40158022 0x25544b0895900f6)) (q (w 0x147378007126a 0x844ab864f0036 0x384c00a800d0046 0x1ea00cc005002a) (w 0x258c29a8869002a 0x34595895712b6 0x6600380190002 0x640f580451c25)))) (q (q (q (w 0x42002c011000a 0x80200cc00300a6 0x140018011042a 0x37c03a8134800b) (w 0x76002800f0002 0x179a00fc0071b35 0x32f426b801f06da 0x6c011800d003a)) (q (w 0x98a00ec019000a 0x248408d8d9920f6 0x7400b839914ca 0x1c0108957001a) (w 0xc00880130032 0x4082400d8086 0x2c0608cbc8027 0x6c241801302de))) (q (q (w 0x34002800f0002 0x20a005c0071396 0x45959055000e 0x5400c8e13002a) (w 0x2ac40ad40018016 0x12d400082150012 0x88003000a 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h55 h91 h94 h95 h109 h111 h112 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u59 := (R u123 Z3018 123)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R u1 Z8 1),(R u1 Z8 1)⟩,Z791,Z1649,Z2598⟩,⟨⟨Z300,Z3787,Z300,Z300⟩,Z1038,(R u109 Z1887 109),(R Z2779 u50 50)⟩,⟨⟨(R u65 Z440 65),Z3914,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1200,(R Z2062 u112 112),Z3007⟩,⟨⟨Z632,Z4078,Z632,Z632⟩,(R Z1418 u27 27),Z2243,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z825 u112 112),Z1752,Z2647⟩,⟨⟨Z331,Z3826,Z331,Z331⟩,(R Z1074 u81 81),(R u98 Z1932 98),Z2875⟩,⟨⟨(R Z509 u66 66),(R (R Z3944 u27 27) u91 91),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1223,(R Z2114 u97 97),(R Z3092 u59 59)⟩,⟨⟨(R u109 Z663 109),Z4155,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1452,(R u109 Z2311 109),Z3331⟩⟩,⟨⟨⟨Z184,Z3683,Z184,Z184⟩,Z949,Z1791,Z2691⟩,⟨⟨Z350,Z3859,Z350,Z350⟩,(R u82 Z1121 82),(R Z1983 u55 55),Z2920⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,Z1267,(R u98 Z2160 98),(R u63 Z3139 63)⟩,⟨(R Z720 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2354 u45 45),Z3445⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3742,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R u98 Z1829 98),Z2736⟩,⟨⟨Z399,Z3882,Z399,Z399⟩,(R (R Z1177 u95 95) u119 119),Z2021,Z2966⟩,⟨⟨Z605,(R (R Z4048 u27 27) u91 91),Z605,Z605⟩,(R u82 Z1316 82),(R u123 Z2210 123),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z772 u111 111),Z1519,(R u48 Z2450 48),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u48 Z796 48),(R (R Z1657 u95 95) u128 128),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,(R Z1048 u17 17),(R u109 Z1898 109),Z2787⟩,⟨⟨(R u65 Z447 65),Z3918,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1205,Z2068,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z647,Z4110,Z647,Z647⟩,Z1437,Z2257,(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z829 u112 112),Z1765,Z2655⟩,⟨⟨Z335,Z3830,Z335,Z335⟩,(R u18 Z1081 18),(R u98 Z1942 98),(R Z2883 u55 55)⟩,⟨⟨Z516,Z3950,Z516,Z516⟩,Z1227,(R u34 Z2125 34),(R u123 Z3101 123)⟩,⟨⟨Z679,Z4159,Z679,Z679⟩,Z1457,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3339⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3689,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z964 u81 81) u91 91),Z1799,(R Z2696 u114 114)⟩,⟨⟨Z375,Z3864,Z375,Z375⟩,Z1135,Z1991,(R Z2935 u59 59)⟩,⟨⟨(R Z563 u91 91),(R (R Z4017 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,(R (R Z1285 u81 81) u91 91),Z2179,Z3183⟩,⟨Z724,Z1503,(R u109 Z2364 109),Z3463⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3758,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z403,Z3886,Z403,Z403⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2029 48),Z2977⟩,⟨⟨Z610,Z4059,Z610,Z610⟩,(R u82 Z1329 82),Z2223,(R (R Z3228 u94 94) u125 125)⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1557 63),(R u48 Z2460 48),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3613,(R u1 Z99 1),(R u1 Z99 1)⟩,Z806,(R u34 Z1723 34),(R u123 Z2628 123)⟩,⟨⟨Z315,Z3805,Z315,Z315⟩,Z1058,(R u34 Z1910 34),Z2795⟩,⟨⟨Z455,Z3928,Z455,Z455⟩,Z1212,(R (R Z2089 u33 33) u45 45),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z652,Z4118,Z652,Z652⟩,(R Z1441 u91 91),Z2269,Z3318⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,(R u82 Z907 82),(R Z1770 u33 33),Z2665⟩,⟨⟨Z342,Z3835,Z342,Z342⟩,(R u18 Z1089 18),(R u98 Z1950 98),Z2901⟩,⟨⟨Z530,Z3958,Z530,Z530⟩,Z1234,(R u34 Z2134 34),Z3112⟩,⟨⟨Z694,Z4163,Z694,Z694⟩,Z1469,Z2329,Z3385⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3706,(R u1 Z201 1),(R u1 Z201 1)⟩,Z970,(R u34 Z1810 34),Z2708⟩,⟨⟨Z382,Z3873,Z382,Z382⟩,(R Z1153 u55 55),(R (R Z2008 u111 111) u119 119),(R u123 Z2942 123)⟩,⟨⟨Z574,(R (R Z4034 u27 27) u91 91),Z574,Z574⟩,(R u18 Z1293 18),(R Z2195 u59 59),Z3195⟩,⟨Z748,Z1508,(R Z2381 u112 112),Z3488⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,(R u82 Z1012 82),Z1852,Z2756⟩,⟨⟨(R u1 Z417 1),Z3900,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1187,Z2041,(R Z2990 u50 50)⟩,⟨⟨Z615,Z4063,Z615,Z615⟩,Z1406,(R u48 Z2230 48),(R u63 Z3236 63)⟩,⟨(R u48 Z781 48),(R u63 Z1569 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3617,(R u1 Z103 1),(R u1 Z103 1)⟩,Z814,(R u98 Z1739 98),(R u123 Z2635 123)⟩,⟨⟨Z322,Z3813,Z322,Z322⟩,Z1069,(R u34 Z1917 34),(R Z2805 u114 114)⟩,⟨⟨Z486,Z3936,Z486,Z486⟩,Z1216,(R u109 Z2097 109),Z3085⟩,⟨⟨(R u109 Z657 109),Z4122,(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1445 u91 91),(R Z2274 u112 112),Z3324⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3668,(R Z165 u2 2),(R Z165 u2 2)⟩,Z924,Z1781,Z2678⟩,⟨⟨Z346,Z3848,Z346,Z346⟩,(R u82 Z1108 82),Z1965,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z542,Z3969,Z542,Z542⟩,Z1245,(R u98 Z2151 98),(R u63 Z3126 63)⟩,⟨⟨Z702,Z4167,Z702,Z702⟩,Z1490,(R u48 Z2344 48),Z3399⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3721,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z974 18),Z1824,(R Z2722 u55 55)⟩,⟨⟨Z388,Z3878,Z388,Z388⟩,Z1158,(R u48 Z2013 48),(R u123 Z2954 123)⟩,⟨⟨Z594,(R (R Z4044 u27 27) u91 91),Z594,Z594⟩,(R u18 Z1303 18),Z2200,Z3199⟩,⟨Z752,Z1513,(R u63 Z2399 63),Z3495⟩⟩,⟨⟨⟨Z287,Z3773,Z287,Z287⟩,Z1026,(R (R Z1877 u33 33) u45 45),Z2767⟩,⟨⟨(R u1 Z424 1),Z3906,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1196,Z2053,Z2998⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,Z1412,Z2239,(R u63 (R (R Z3247 u55 55) u59 59) 63)⟩,⟨(R u48 Z786 48),Z1628,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3587,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u48 Z792 48),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2604⟩,⟨⟨Z302,Z3789,Z302,Z302⟩,Z1039,(R u109 Z1892 109),Z2781⟩,⟨⟨(R u65 Z441 65),Z3915,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1201,(R Z2063 u112 112),Z3010⟩,⟨⟨(R Z643 u45 45),Z4103,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1432,Z2247,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z826 u112 112),Z1754,Z2652⟩,⟨⟨Z332,Z3827,Z332,Z332⟩,(R Z1075 u81 81),(R u98 Z1936 98),Z2878⟩,⟨⟨(R Z510 u66 66),Z3945,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1224,Z2117,(R Z3093 u59 59)⟩,⟨⟨(R u109 Z664 109),Z4156,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1453,(R u109 Z2320 109),Z3333⟩⟩,⟨⟨⟨Z185,Z3684,Z185,Z185⟩,Z950,(R Z1794 u97 97),Z2692⟩,⟨⟨Z351,Z3860,Z351,Z351⟩,Z1129,(R Z1984 u55 55),Z2921⟩,⟨⟨Z556,Z3978,Z556,Z556⟩,Z1268,(R u98 Z2161 98),(R Z3149 u45 45)⟩,⟨(R Z721 u94 94),(R (R Z1499 u95 95) u125 125),(R u109 Z2361 109),Z3456⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3745,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),(R u98 Z1836 98),Z2745⟩,⟨⟨Z400,Z3883,Z400,Z400⟩,(R Z1178 u119 119),(R u48 Z2025 48),Z2968⟩,⟨⟨Z606,(R (R Z4049 u27 27) u91 91),Z606,Z606⟩,(R u82 Z1322 82),(R u123 Z2212 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R (R Z773 u95 95) u111 111),Z1520,(R u48 Z2456 48),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3601,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u48 Z797 48),(R (R Z1658 u94 94) u128 128),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,Z1051,(R Z1901 u97 97),Z2788⟩,⟨⟨(R u65 Z449 65),Z3919,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1208,Z2074,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u109 Z648 109),Z4111,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1438,Z2258,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z894 18),Z1766,Z2656⟩,⟨⟨Z336,Z3831,Z336,Z336⟩,(R u18 Z1083 18),(R u98 Z1943 98),(R Z2884 u55 55)⟩,⟨⟨Z517,Z3955,Z517,Z517⟩,Z1228,(R u34 Z2128 34),(R u123 Z3105 123)⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,Z1459,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3341⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3692,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z965 u81 81) u91 91),(R u34 Z1800 34),(R Z2697 u114 114)⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,Z1141,Z1997,(R Z2938 u59 59)⟩,⟨⟨(R Z564 u91 91),Z4019,(R Z564 u91 91),(R Z564 u91 91)⟩,(R (R Z1287 u81 81) u91 91),Z2185,Z3184⟩,⟨Z735,Z1504,(R u109 Z2365 109),Z3464⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),(R u98 Z1840 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z404,Z3895,Z404,Z404⟩,Z1182,(R u48 Z2031 48),Z2978⟩,⟨⟨Z612,Z4060,Z612,Z612⟩,(R u82 Z1334 82),(R u48 Z2224 48),(R (R Z3229 u94 94) u128 128)⟩,⟨Z777,(R u63 Z1562 63),(R u48 Z2461 48),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3614,(R u1 Z100 1),(R u1 Z100 1)⟩,Z808,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u123 Z2629 123)⟩,⟨⟨Z317,Z3806,Z317,Z317⟩,Z1063,(R u34 Z1911 34),Z2799⟩,⟨⟨Z469,Z3929,Z469,Z469⟩,Z1213,(R u109 Z2091 109),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u109 Z653 109),Z4119,(R u109 Z653 109),(R u109 Z653 109)⟩,(R Z1442 u91 91),(R Z2270 u112 112),Z3319⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,(R u82 Z910 82),Z1777,(R Z2670 u50 50)⟩,⟨⟨Z343,Z3837,Z343,Z343⟩,(R u18 Z1094 18),Z1955,Z2904⟩,⟨⟨(R Z533 u27 27),Z3959,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1235,Z2140,Z3113⟩,⟨⟨Z695,Z4164,Z695,Z695⟩,Z1470,(R u48 Z2341 48),Z3388⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3708,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),(R u34 Z1811 34),Z2709⟩,⟨⟨Z383,Z3874,Z383,Z383⟩,(R Z1154 u55 55),(R (R Z2009 u111 111) u119 119),Z2948⟩,⟨⟨Z588,(R (R Z4035 u27 27) u91 91),Z588,Z588⟩,(R u18 Z1297 18),(R Z2196 u59 59),Z3196⟩,⟨Z749,Z1509,(R u63 (R u48 Z2388 48) 63),Z3489⟩⟩,⟨⟨⟨Z262,Z3763,Z262,Z262⟩,Z1021,Z1855,Z2757⟩,⟨⟨(R u1 Z420 1),(R (R Z3901 u27 27) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1190,Z2043,(R Z2991 u50 50)⟩,⟨⟨Z616,Z4064,Z616,Z616⟩,Z1407,Z2233,(R u63 Z3239 63)⟩,⟨Z782,(R u63 Z1573 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3618,(R u1 Z104 1),(R u1 Z104 1)⟩,Z815,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636⟩,⟨⟨Z323,Z3816,Z323,Z323⟩,(R Z1070 u81 81),(R u34 Z1918 34),Z2859⟩,⟨⟨Z489,Z3937,Z489,Z489⟩,Z1217,(R u109 Z2102 109),Z3086⟩,⟨⟨Z658,Z4123,Z658,Z658⟩,Z1447,(R Z2275 u112 112),Z3325⟩⟩,⟨⟨⟨Z172,Z3670,Z172,Z172⟩,Z936,Z1782,Z2679⟩,⟨⟨Z347,Z3849,Z347,Z347⟩,(R u82 Z1109 82),Z1971,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z543,Z3970,Z543,Z543⟩,Z1254,(R u98 Z2152 98),(R u63 Z3128 63)⟩,⟨Z710,(R (R Z1494 u94 94) u95 95),(R u48 Z2345 48),Z3424⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3722,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),(R u98 Z1826 98),(R Z2724 u55 55)⟩,⟨⟨Z389,Z3879,Z389,Z389⟩,Z1161,(R u48 Z2016 48),Z2958⟩,⟨⟨Z597,(R (R Z4045 u27 27) u91 91),Z597,Z597⟩,(R u18 Z1305 18),(R u123 Z2204 123),Z3200⟩,⟨Z755,Z1514,(R u63 Z2401 63),Z3496⟩⟩,⟨⟨⟨Z288,Z3774,Z288,Z288⟩,Z1027,(R u109 Z1880 109),Z2768⟩,⟨⟨(R u1 Z426 1),Z3907,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1197,Z2056,Z3001⟩,⟨⟨Z620,Z4074,Z620,Z620⟩,Z1413,(R u48 Z2240 48),(R u63 Z3265 63)⟩,⟨(R u48 Z787 48),Z1629,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u48 Z793 48),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2610⟩,⟨⟨Z304,Z3793,Z304,Z304⟩,Z1043,(R u109 Z1893 109),Z2782⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,Z2064,(R Z3013 u114 114)⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,Z1433,Z2252,(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z827 u112 112),Z1763,Z2653⟩,⟨⟨Z333,Z3828,Z333,Z333⟩,Z1076,(R u98 Z1937 98),(R Z2880 u55 55)⟩,⟨⟨Z512,Z3946,Z512,Z512⟩,Z1225,(R u34 Z2119 34),(R Z3094 u59 59)⟩,⟨⟨Z665,Z4157,Z665,Z665⟩,Z1455,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3335⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3686,(R Z188 u66 66),(R Z188 u66 66)⟩,Z953,(R Z1795 u97 97),Z2693⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,Z1130,Z1985,(R Z2933 u59 59)⟩,⟨⟨(R Z561 u91 91),Z3979,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1280,Z2166,Z3177⟩,⟨(R Z722 u94 94),Z1501,(R u109 Z2362 109),Z3458⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3746,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z401,Z3884,Z401,Z401⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2026 48),Z2969⟩,⟨⟨Z607,Z4053,Z607,Z607⟩,(R u82 Z1323 82),(R u123 Z2216 123),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R (R Z774 u95 95) u111 111),Z1521,(R u48 Z2458 48),Z3536⟩⟩⟩,⟨⟨⟨⟨Z88,Z3602,Z88,Z88⟩,Z804,(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z310,Z3801,Z310,Z310⟩,Z1053,Z1905,Z2793⟩,⟨⟨(R u65 Z450 65),(R (R Z3923 u27 27) u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1210,Z2080,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z650,Z4112,Z650,Z650⟩,Z1439,Z2259,(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1768 u33 33),Z2657⟩,⟨⟨Z340,Z3832,Z340,Z340⟩,(R u18 Z1087 18),(R u98 Z1944 98),Z2897⟩,⟨⟨Z519,Z3956,Z519,Z519⟩,Z1229,(R u34 Z2131 34),(R u123 Z3106 123)⟩,⟨⟨Z681,Z4161,Z681,Z681⟩,Z1464,(R (R u109 Z2327 109) u125 125),Z3352⟩⟩,⟨⟨⟨Z194,Z3697,Z194,Z194⟩,(R (R Z967 u81 81) u91 91),(R u34 Z1801 34),(R Z2699 u114 114)⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,(R Z1151 u55 55),(R (R Z2005 u111 111) u119 119),(R u123 Z2940 123)⟩,⟨⟨Z565,Z4023,Z565,Z565⟩,Z1288,(R Z2191 u59 59),Z3187⟩,⟨Z746,Z1506,Z2374,Z3465⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),(R u98 Z1841 98),Z2753⟩,⟨⟨Z405,Z3896,Z405,Z405⟩,Z1184,Z2034,Z2981⟩,⟨⟨Z613,Z4061,Z613,Z613⟩,(R Z1337 u94 94),(R u48 Z2228 48),(R u63 Z3232 63)⟩,⟨Z778,(R u63 Z1563 63),Z2488,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3615,(R u1 Z101 1),(R u1 Z101 1)⟩,Z809,(R u98 Z1735 98),Z2630⟩,⟨⟨Z318,Z3808,Z318,Z318⟩,Z1064,(R u34 Z1912 34),(R Z2802 u114 114)⟩,⟨⟨Z471,Z3934,Z471,Z471⟩,Z1214,Z2094,(R u123 (R Z3068 u91 91) 123)⟩,⟨⟨(R u109 Z654 109),Z4120,(R u109 Z654 109),(R u109 Z654 109)⟩,(R Z1443 u91 91),(R Z2271 u112 112),Z3321⟩⟩,⟨⟨⟨Z158,Z3661,Z158,Z158⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1778,(R Z2671 u50 50)⟩,⟨⟨Z344,Z3842,Z344,Z344⟩,(R u18 Z1095 18),Z1958,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z536 u27 27),(R (R Z3964 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,Z1241,(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨⟨Z697,Z4165,Z697,Z697⟩,Z1471,(R u48 Z2342 48),Z3395⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3716,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z972 18),(R u34 Z1813 34),Z2717⟩,⟨⟨Z384,Z3875,Z384,Z384⟩,(R Z1155 u55 55),(R (R Z2010 u111 111) u119 119),(R u123 Z2952 123)⟩,⟨⟨Z590,(R (R Z4038 u27 27) u91 91),Z590,Z590⟩,(R u18 Z1299 18),Z2198,Z3197⟩,⟨Z750,Z1510,(R u63 (R u48 Z2390 48) 63),Z3491⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3764,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1023,Z1868,Z2761⟩,⟨⟨(R u1 Z421 1),Z3902,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1191,Z2044,Z2992⟩,⟨⟨Z617,Z4067,Z617,Z617⟩,Z1410,(R u48 Z2235 48),(R u63 Z3240 63)⟩,⟨(R u48 Z784 48),Z1606,Z2525,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,Z817,Z1746,(R u123 Z2640 123)⟩,⟨⟨Z328,Z3817,Z328,Z328⟩,(R Z1071 u81 81),(R u34 Z1922 34),Z2871⟩,⟨⟨Z497,Z3939,Z497,Z497⟩,Z1218,(R u109 Z2103 109),Z3087⟩,⟨⟨(R u109 Z659 109),Z4153,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1448,(R u109 Z2307 109),Z3327⟩⟩,⟨⟨⟨Z174,Z3675,Z174,Z174⟩,(R (R Z938 u17 17) u27 27),Z1789,Z2680⟩,⟨⟨Z348,Z3854,Z348,Z348⟩,(R u82 Z1114 82),(R Z1979 u55 55),(R Z2911 u128 128)⟩,⟨⟨Z545,Z3975,Z545,Z545⟩,(R (R Z1256 u17 17) u27 27),(R u98 Z2154 98),(R u63 Z3135 63)⟩,⟨(R Z718 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2348,Z3430⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3724,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z983 18),(R u98 Z1827 98),(R Z2726 u55 55)⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,Z1167,(R u48 Z2019 48),(R Z2963 u125 125)⟩,⟨⟨Z598,(R (R Z4046 u27 27) u91 91),Z598,Z598⟩,(R u18 Z1306 18),Z2205,Z3201⟩,⟨Z761,Z1515,(R u63 Z2402 63),Z3498⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3784,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1032,Z1881,(R Z2776 u50 50)⟩,⟨⟨(R u65 Z434 65),Z3912,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1198,(R Z2059 u112 112),Z3003⟩,⟨⟨Z621,Z4075,Z621,Z621⟩,Z1414,(R u48 Z2241 48),(R u63 Z3266 63)⟩,⟨Z789,Z1630,Z2594,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z795 48),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z307,Z3794,Z307,Z307⟩,(R Z1044 u17 17),Z1894,Z2783⟩,⟨⟨(R u65 Z446 65),Z3917,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1203,Z2067,(R Z3015 u114 114)⟩,⟨⟨Z646,Z4109,Z646,Z646⟩,Z1436,Z2253,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z828 u112 112),Z1764,Z2654⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,(R u18 Z1077 18),(R u98 Z1938 98),(R Z2881 u55 55)⟩,⟨⟨Z513,Z3949,Z513,Z513⟩,Z1226,(R u34 Z2122 34),(R Z3096 u59 59)⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1456,(R (R u109 Z2324 109) u111 111),Z3337⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3688,(R Z190 u66 66),(R Z190 u66 66)⟩,Z962,(R Z1796 u97 97),(R Z2694 u114 114)⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,Z1132,Z1988,(R Z2934 u59 59)⟩,⟨⟨(R Z562 u91 91),Z3980,(R Z562 u91 91),(R Z562 u91 91)⟩,(R (R Z1282 u81 81) u91 91),Z2170,Z3182⟩,⟨(R Z723 u94 94),Z1502,(R u109 Z2363 109),Z3460⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z402,Z3885,Z402,Z402⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2028 48),Z2972⟩,⟨⟨Z608,Z4054,Z608,Z608⟩,(R u82 Z1328 82),(R Z2218 u111 111),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R (R Z775 u95 95) u111 111),Z1525,(R u48 Z2459 48),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3603,(R u1 Z91 1),(R u1 Z91 1)⟩,Z805,(R u34 Z1720 34),(R u123 Z2622 123)⟩,⟨⟨Z314,Z3803,Z314,Z314⟩,Z1057,(R u34 Z1906 34),Z2794⟩,⟨⟨(R u65 Z452 65),Z3925,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1211,(R (R Z2086 u33 33) u45 45),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u109 Z651 109),Z4113,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1440,Z2265,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z906 82),(R Z1769 u33 33),Z2664⟩,⟨⟨Z341,Z3833,Z341,Z341⟩,(R u18 Z1088 18),(R u98 Z1948 98),Z2898⟩,⟨⟨Z525,Z3957,Z525,Z525⟩,Z1231,(R u34 Z2132 34),Z3111⟩,⟨⟨Z693,Z4162,Z693,Z693⟩,Z1467,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3380⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3703,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z969 u81 81) u91 91),(R u34 Z1802 34),Z2700⟩,⟨⟨Z379,Z3869,Z379,Z379⟩,(R Z1152 u55 55),(R Z2007 u119 119),(R u123 Z2941 123)⟩,⟨⟨Z567,Z4030,Z567,Z567⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3194⟩,⟨Z747,Z1507,Z2375,Z3467⟩⟩,⟨⟨⟨Z249,Z3761,Z249,Z249⟩,(R u82 Z1011 82),Z1850,Z2755⟩,⟨⟨Z406,Z3897,Z406,Z406⟩,Z1185,Z2040,(R Z2989 u50 50)⟩,⟨⟨Z614,Z4062,Z614,Z614⟩,Z1394,(R u48 Z2229 48),(R u63 Z3235 63)⟩,⟨Z780,(R u63 Z1568 63),Z2499,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3616,(R u1 Z102 1),(R u1 Z102 1)⟩,Z811,(R u98 Z1736 98),(R u123 Z2634 123)⟩,⟨⟨Z320,Z3810,Z320,Z320⟩,Z1065,(R u34 Z1916 34),(R Z2804 u114 114)⟩,⟨⟨Z472,Z3935,Z472,Z472⟩,Z1215,(R u109 Z2096 109),Z3071⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,(R Z1444 u91 91),(R Z2272 u112 112),Z3323⟩⟩,⟨⟨⟨Z159,Z3665,Z159,Z159⟩,Z917,Z1779,(R Z2673 u50 50)⟩,⟨⟨Z345,Z3847,Z345,Z345⟩,(R u82 Z1103 82),Z1959,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z539,Z3966,Z539,Z539⟩,Z1242,(R u98 Z2148 98),(R u63 Z3125 63)⟩,⟨⟨Z701,Z4166,Z701,Z701⟩,Z1473,(R u48 Z2343 48),Z3397⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3719,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z973 18),(R u34 Z1814 34),(R Z2721 u55 55)⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,Z1156,Z2011,(R u123 Z2953 123)⟩,⟨⟨Z591,(R (R Z4039 u27 27) u91 91),Z591,Z591⟩,(R u18 Z1302 18),(R u123 Z2199 123),Z3198⟩,⟨Z751,Z1512,(R u63 (R u48 Z2392 48) 63),Z3493⟩⟩,⟨⟨⟨Z275,Z3769,Z275,Z275⟩,Z1025,(R (R Z1874 u33 33) u45 45),Z2762⟩,⟨⟨(R u1 Z423 1),Z3903,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1192,Z2047,Z2997⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1411,(R u48 Z2236 48),(R u63 Z3246 63)⟩,⟨Z785,Z1617,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,Z820,Z1751,(R Z2643 u119 119)⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,(R Z1072 u81 81),Z1929,Z2872⟩,⟨⟨(R Z507 u66 66),Z3940,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1222,(R u109 Z2109 109),Z3091⟩,⟨⟨(R u109 Z660 109),Z4154,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1450,(R u109 Z2309 109),Z3328⟩⟩,⟨⟨⟨Z176,Z3680,Z176,Z176⟩,(R (R Z941 u17 17) u27 27),Z1790,Z2690⟩,⟨⟨Z349,Z3858,Z349,Z349⟩,(R u82 Z1115 82),(R Z1982 u55 55),Z2912⟩,⟨⟨Z547,Z3976,Z547,Z547⟩,(R (R Z1259 u17 17) u27 27),(R u98 Z2157 98),(R u63 Z3137 63)⟩,⟨Z719,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2349,Z3439⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3726,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z985 18),(R u98 Z1828 98),Z2733⟩,⟨⟨Z395,Z3881,Z395,Z395⟩,(R Z1176 u95 95),(R u48 Z2020 48),Z2965⟩,⟨⟨Z601,(R (R Z4047 u27 27) u91 91),Z601,Z601⟩,Z1311,(R u123 Z2206 123),Z3220⟩,⟨(R Z771 u95 95),Z1516,(R u48 Z2436 48),Z3500⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3786,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1037,(R u109 Z1886 109),(R Z2778 u50 50)⟩,⟨⟨(R u65 Z437 65),Z3913,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,(R Z2061 u112 112),Z3004⟩,⟨⟨Z630,Z4077,Z630,Z630⟩,(R Z1415 u27 27),(R u48 Z2242 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u48 Z790 48),Z1631,Z2597,Z3582⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
