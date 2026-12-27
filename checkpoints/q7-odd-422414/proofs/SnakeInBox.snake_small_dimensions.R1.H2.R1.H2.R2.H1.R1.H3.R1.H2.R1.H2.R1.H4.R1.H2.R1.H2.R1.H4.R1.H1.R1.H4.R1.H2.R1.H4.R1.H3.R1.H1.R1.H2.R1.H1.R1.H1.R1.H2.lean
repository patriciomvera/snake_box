import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (lf 155655) (lf 7046897705) (lf 132505178546321) (lf 3326259)) (node (lf 87420906365067) (lf 62126769446929) (lf 136903762026649) (lf 3375485)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 127558852591782) (lf 123158187999296)) (node (lf 121506572230805) (lf 15638143177) (lf 1684412238985478230) (lf 121506572230805))) (node (node (lf 11208351879) (lf 96218878664843) (lf 133605092909203) (lf 3293509)) (node (lf 7600770206283894702214) (lf 8855301943827497320616) (lf 990912328639266970) (lf 123154966773776)) (node (lf 101715094462601) (lf 103916399665309) (lf 1117020816129196200) (lf 101715094462601)) (node (lf 1288046537603203086) (lf 14027432139) (lf 136904768684216) (lf 1288046537603203086))) (node (node (lf 10403029131) (lf 12684992653) (lf 14564368533) (lf 3539291)) (node (lf 114910844559501) (lf 12685058227) (lf 121510733389981) (lf 105563585773596)) (node (lf 50031738724379) (lf 12953551024) (lf 1657386792527724592) (lf 50031738724379)) (node (lf 53330676293663) (lf 114912858267791) (lf 3326211) (lf 53330676293663))) (node (node (lf 112710479126669) (lf 96218677297294) (lf 1777753) (lf 3285391)) (node (lf 10403111059) (lf 106115288703129) (lf 15101296848) (lf 1523770)) (node (lf 120407194820755) (lf 127007486173319) (lf 16309313747) (lf 120407194820755)) (node (lf 12081004712) (lf 53331750363153) (lf 3490079) (lf 12081004712)))) (node (node (node (lf 1204363) (lf 15637749927) (lf 8855446076609906966672) (lf 3391803)) (node (lf 113809185431687) (lf 106114751783081) (lf 136903761928345) (lf 3506557)) (node (lf 87421443301511) (lf 1548349) (lf 13282196222757367775272) (lf 131955220676686)) (node (lf 121508719730837) (lf 1663051) (lf 8121131065) (lf 121508719730837))) (node (node (lf 13356032135) (lf 95669055742090) (lf 5973385299) (lf 3162443)) (node (lf 1187857) (lf 102816485367955) (lf 6510321755) (lf 86871619387416)) (node (lf 119309428007061) (lf 864795044787683500) (lf 199018852991018) (lf 119309428007061)) (node (lf 10671571086) (lf 14832771277) (lf 208914994790492) (lf 10671571086))) (node (node (lf 11476787339) (lf 1360113478899417126) (lf 5973401683) (lf 3473761)) (node (lf 936845489248256140) (lf 12416622741) (lf 1008927827197329564) (lf 131951865233436)) (node (lf 50031738740763) (lf 1679561) (lf 132506990739664) (lf 50031738740763)) (node (lf 35736342732817) (lf 114363102478478) (lf 3547567) (lf 35736342732817))) (node (node (lf 1171471) (lf 62125695688749) (lf 103972048106303450790821912) (lf 3482023)) (node (lf 14161436819) (lf 136902151184553) (lf 194621209362531) (lf 1785946)) (node (lf 120409073868947) (lf 1035945575462789254) (lf 13724918087124272185396) (lf 120409073868947)) (node (lf 1324114368224616454) (lf 114912858316945) (lf 3260709) (lf 1324114368224616454)))) (node (node (node (lf 2617368583) (lf 15637881001) (lf 63228026216531) (lf 3375425)) (node (lf 96217938911371) (lf 132503030849681) (lf 9150593986187708924056) (lf 85771570872336)) (node (lf 118208171532423) (lf 4362575931) (lf 136904835915977) (lf 123159932829786)) (node (lf 990895282651873428) (lf 120410416455883) (lf 66528306077785) (lf 990895282651873428))) (node (node (lf 110512261177481) (lf 4094042157) (lf 7852499029) (lf 3539279)) (node (lf 82209907429036952849072136) (lf 3825639475) (lf 6241869853) (lf 113259898847256)) (node (lf 972878684850667668) (lf 1581121) (lf 7584194637) (lf 972878684850667668)) (node (lf 18144022470673) (lf 14832738445) (lf 1711431637323710524) (lf 18144022470673))) (node (node (lf 13624500363) (lf 97318524510375) (lf 119311441748167) (lf 3195235)) (node (lf 1812127763) (lf 16443154581) (lf 1585320401323098192) (lf 113260301500446)) (node (lf 87421711769739) (lf 1630279) (lf 1990771) (lf 87421711769739)) (node (lf 53328528744465) (lf 53331750412365) (lf 3522833) (lf 53328528744465))) (node (node (lf 43432789811215) (lf 35737416622097) (lf 123709622509769) (lf 3342709)) (node (lf 99516339658901) (lf 1116998273120764072) (lf 7047274567) (lf 1982578)) (node (lf 8043618171440365453450) (lf 7047028745) (lf 134706416484532) (lf 8043618171440365453450)) (node (lf 126455112851590) (lf 132506252353743) (lf 3309863) (lf 126455112851590)))) (node (node (node (lf 9597689991) (lf 3959791659) (lf 133605092925651) (lf 3522881)) (node (lf 113810124955783) (lf 106114751733905) (lf 1558295504352788506) (lf 102264245534736)) (node (lf 1253401) (lf 4362575901) (lf 136905372803241) (lf 136355683172466)) (node (lf 1302559) (lf 113263389532298) (lf 136904835801273) (lf 1302559))) (node (node (lf 1812062219) (lf 15906218155) (lf 16443416787) (lf 3359067)) (node (lf 97316511015049) (lf 7852204085) (lf 123709890978005) (lf 131951596797976)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 15906472108) (lf 32437673631771)) (node (lf 35736342749209) (lf 1504246261309063238) (lf 3227907) (lf 35736342749209))) (node (node (lf 112709673787531) (lf 96768768688294) (lf 118761685926086) (lf 3359083)) (node (lf 5570453523) (lf 66524816023605) (lf 12986944727638820388896) (lf 1425454)) (node (lf 120407060603027) (lf 118211393167559) (lf 64329148424243) (lf 120407060603027)) (node (lf 160532187676712) (lf 62127843434513) (lf 3522845) (lf 160532187676712))) (node (node (lf 25840603750407) (lf 62126769446957) (lf 119311441666201) (lf 3342711)) (node (lf 1237015) (lf 33539064422427) (lf 128108608413863) (lf 119859250413626)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 991319) (lf 85837127663781805736280084)) (node (lf 3825541159) (lf 123709085556881) (lf 3506479) (lf 3825541159))))) (node (node (node (node (lf 141838208024582) (lf 11879653543) (lf 132506252353681) (lf 3473717)) (node (lf 96216999387275) (lf 106114751783085) (lf 136904298930377) (lf 3391869)) (node (lf 10256777027746147745798) (lf 12685107371) (lf 127008761233574) (lf 131954281152576)) (node (lf 121508719730843) (lf 14564270217) (lf 2039929) (lf 121508719730843))) (node (node (lf 13355835527) (lf 102815948431499) (lf 1089990970954121427) (lf 3342661)) (node (lf 7600842263877932630150) (lf 8855234388183685070992) (lf 1810525) (lf 131951059927056)) (node (lf 119307280507017) (lf 103916399599773) (lf 1117024664621220008) (lf 119307280507017)) (node (lf 87421577519247) (lf 14832738507) (lf 1990875) (lf 87421577519247))) (node (node (lf 11476770955) (lf 15906349229) (lf 16443482325) (lf 3318163)) (node (lf 114910844559497) (lf 12148170901) (lf 123709890928797) (lf 113260167282716)) (node (lf 32437673615379) (lf 12953518256) (lf 1657386792259289136) (lf 32437673615379)) (node (lf 18143888220177) (lf 113813078204559) (lf 3350935) (lf 18143888220177))) (node (node (lf 112711552966797) (lf 1450033) (lf 66526963769429) (lf 3375473)) (node (lf 12013723795) (lf 136902151184565) (lf 15101264080) (lf 1572928)) (node (lf 102815008776331) (lf 127008023044231) (lf 1099011914909499570) (lf 102815008776331)) (node (lf 1368103) (lf 62128917192721) (lf 3522847) (lf 1368103)))) (node (node (node (lf 9799024774) (lf 12416589993) (lf 8855446076609906933904) (lf 3506491)) (node (lf 96217938927759) (lf 132503030849705) (lf 9150593986187843240136) (lf 3539325)) (node (lf 118208171548823) (lf 35738222026805) (lf 136905372803303) (lf 136353267253326)) (node (lf 121508719730829) (lf 6107553867) (lf 8121032793) (lf 121508719730829))) (node (node (lf 84122371432583) (lf 102266125508746) (lf 7852433491) (lf 3359055)) (node (lf 26939175854093) (lf 102266662445202) (lf 53332555816989) (lf 1245208)) (node (lf 119309428007049) (lf 864795044787683484) (lf 1941613) (lf 119309428007049)) (node (lf 10671538318) (lf 15906513101) (lf 208914994790460) (lf 10671538318))) (node (node (lf 13624270987) (lf 1360113478899417102) (lf 5973401623) (lf 3490145)) (node (lf 936845489248256136) (lf 16443187381) (lf 1008927827197264028) (lf 1294366)) (node (lf 50031738707987) (lf 1745097) (lf 132506990739632) (lf 50031738707987)) (node (lf 53328528777233) (lf 114363102445710) (lf 3383707) (lf 53328528777233))) (node (node (lf 17043571204107) (lf 35737416622121) (lf 123709622509781) (lf 3506545)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 1884387) (lf 1835104)) (node (lf 120409073868939) (lf 5973286983) (lf 136905641320661) (lf 120409073868939)) (node (lf 127005338443943) (lf 123709085573321) (lf 3309861) (lf 127005338443943)))) (node (node (node (lf 4764852231) (lf 15637749897) (lf 63228026183699) (lf 3408193)) (node (lf 113810124955787) (lf 106114751766673) (lf 1558296054712647754) (lf 86871082516496)) (node (lf 711652314142883974) (lf 4094124085) (lf 136904835915945) (lf 131956025983066)) (node (lf 990895282651873420) (lf 113813212455051) (lf 66527500640313) (lf 990895282651873420))) (node (node (lf 900812294115631238) (lf 7315234829) (lf 7852433429) (lf 3162451)) (node (lf 79724190736521) (lf 4094074931) (lf 6510321749) (lf 117657945423896)) (node (lf 972878684850667656) (lf 11806208974138999439392) (lf 7584194605) (lf 972878684850667656)) (node (lf 35736342749213) (lf 15906480269) (lf 3162371) (lf 35736342749213))) (node (node (lf 7453250302387237781643) (lf 97318524510351) (lf 119311441748119) (lf 3211625)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 1585320401323098144) (lf 119857371365406)) (node (lf 102815008792731) (lf 43435608825863) (lf 7852679267) (lf 102815008792731)) (node (lf 53330676293657) (lf 53331750412361) (lf 3211543) (lf 53330676293657))) (node (node (lf 43433863553039) (lf 62126769446959) (lf 136904298930391) (lf 3162487)) (node (lf 117108525703317) (lf 1116998273120764056) (lf 7047274535) (lf 2031736)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 136355885252788) (lf 8043618172539877081226)) (node (lf 126455515504774) (lf 123709085573265) (lf 3359023) (lf 126455515504774)))) (node (node (node (lf 11208302727) (lf 3959808043) (lf 118211795902611) (lf 3547567)) (node (lf 113811198697607) (lf 132504104607913) (lf 121510733439179) (lf 105562780467216)) (node (lf 84122774184073) (lf 106115557187765) (lf 136904835670185) (lf 84122774184073)) (node (lf 1288047087694594070) (lf 119860459298954) (lf 136905574121688) (lf 1288047087694594070))) (node (node (lf 2885902347) (lf 12685025453) (lf 14295916693) (lf 3391835)) (node (lf 114908697059465) (lf 7852236853) (lf 123709890977997) (lf 86871887822876)) (node (lf 50029859676187) (lf 1441187618644951072) (lf 1974385) (lf 50029859676187)) (node (lf 53328528793625) (lf 1504246261309063182) (lf 3260675) (lf 53328528793625))) (node (node (lf 95118293049483) (lf 792729753094504590) (lf 118761685926038) (lf 3391851)) (node (lf 10134659219) (lf 35737953443865) (lf 123709890961617) (lf 105564793733166)) (node (lf 102814874558603) (lf 127008023060679) (lf 7718199347) (lf 102814874558603)) (node (lf 1417385) (lf 62128917192781) (lf 3359007) (lf 1417385))) (node (node (lf 43432789794823) (lf 62125695672337) (lf 136903762043033) (lf 3375481)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 127008828350631) (lf 131953878499386)) (node (lf 85837127663781805736280076) (lf 14564335817) (lf 942183) (lf 85837127663781805736280076)) (node (lf 7046766631) (lf 132505178579089) (lf 3522863) (lf 7046766631))))) (node (node (node (node (lf 1138823) (lf 12416524455) (lf 8265082710607389065360) (lf 3211577)) (node (lf 113809185431691) (lf 97318524526737) (lf 123709622395033) (lf 3416479)) (node (lf 87421443301523) (lf 12550758555) (lf 1908841) (lf 119860592590926)) (node (lf 103914386137229) (lf 15638012041) (lf 8121131113) (lf 103914386137229))) (node (node (lf 11208417415) (lf 102816082649227) (lf 981902380739747986) (lf 3211591)) (node (lf 7600842271574581174410) (lf 1466419) (lf 53332555817045) (lf 136349106503696)) (node (lf 119309428007063) (lf 106115557138589) (lf 7315480619) (lf 119309428007063)) (node (lf 87421510402190) (lf 15906480331) (lf 1990843) (lf 87421510402190))) (node (node (lf 13624254603) (lf 8707709976289488486540) (lf 14832803989) (lf 3375457)) (node (lf 792713258540826760) (lf 16443154611) (lf 123709890863261) (lf 119857237147676)) (node (lf 32437673615371) (lf 106115490054320) (lf 132507057856689) (lf 32437673615371)) (node (lf 35736342732825) (lf 114363102478534) (lf 3482023) (lf 35736342732825))) (node (node (lf 918828891648401546) (lf 35737416622125) (lf 66526963769417) (lf 3408241)) (node (lf 14161207443) (lf 136901614280857) (lf 123709823844560) (lf 1687630)) (node (lf 120407194820747) (lf 963883583378350214) (lf 2007157) (lf 120407194820747)) (node (lf 56628003282983) (lf 123709085573325) (lf 3178789) (lf 56628003282983)))) (node (node (node (lf 1105927) (lf 11879653513) (lf 8855446076609772716176) (lf 3522875)) (node (lf 113810124972175) (lf 106114751783057) (lf 8265118743802991411352) (lf 3383707)) (node (lf 118207768879239) (lf 35738222026797) (lf 132506789404873) (lf 133055269191766)) (node (lf 846763051944411276) (lf 6107521035) (lf 8121032761) (lf 846763051944411276))) (node (node (lf 92919001391241) (lf 3288703019) (lf 6241853525) (lf 3408207)) (node (lf 44533509398541) (lf 133052988022930) (lf 6241869909) (lf 102264782405656)) (node (lf 828746454143238280) (lf 864795044787617948) (lf 925805) (lf 828746454143238280)) (node (lf 87421510402190) (lf 14027432077) (lf 208914994659388) (lf 87421510402190))) (node (node (lf 11476885643) (lf 1360113478899384334) (lf 5839151175) (lf 3514795)) (node (lf 936845489248239752) (lf 12685058197) (lf 995415378645057692) (lf 102265185058846)) (node (lf 50031738707979) (lf 1745101) (lf 132506990543024) (lf 50031738707979)) (node (lf 53330676293661) (lf 113813011087502) (lf 3195149) (lf 53330676293661))) (node (node (lf 17043571204103) (lf 26941189333009) (lf 136903762043093) (lf 3539313)) (node (lf 86321931657363) (lf 136901614182553) (lf 1982691) (lf 1884262)) (node (lf 8043618172539944263826) (lf 7047028807) (lf 136905641320629) (lf 8043618172539944263826)) (node (lf 127005338427527) (lf 132505178595529) (lf 3326245) (lf 127005338427527)))) (node (node (node (lf 2617434119) (lf 8560118009301034123400) (lf 12470512451469814947858) (lf 3473729)) (node (lf 113811198697611) (lf 132504104607917) (lf 1558296054712647706) (lf 95667175669776)) (node (lf 963853893275631750) (lf 4094124061) (lf 128108608430249) (lf 136354072559706)) (node (lf 8117414155484147122316) (lf 120410282221707) (lf 13872496542763149099064) (lf 8117414155484147122316))) (node (node (lf 900812294652502150) (lf 11879686315) (lf 14564368595) (lf 3277139)) (node (lf 97316511015053) (lf 7852171315) (lf 6510321741) (lf 119856968712216)) (node (lf 972878684850651272) (lf 1441187618913452080) (lf 132507057627309) (lf 972878684850651272)) (node (lf 53328528793629) (lf 8707854109071898132620) (lf 3187075) (lf 53328528793629))) (node (node (lf 9887797121271134789642) (lf 97318524477583) (lf 119311441649815) (lf 3309929)) (node (lf 5570224147) (lf 1515577) (lf 1585320401323032608) (lf 123155906297886)) (node (lf 120407194837147) (lf 47834057990151) (lf 7852679251) (lf 120407194837147)) (node (lf 53330676293649) (lf 62128917192783) (lf 3375389) (lf 53330676293649))) (node (node (lf 25840603750411) (lf 62125695688721) (lf 123709622509721) (lf 3211639)) (node (lf 954862087250813074) (lf 1116994424494424216) (lf 128108608643271) (lf 105565599039546)) (node (lf 1286173) (lf 14564270279) (lf 991347) (lf 1286173)) (node (lf 1384489) (lf 132505178595473) (lf 3408175) (lf 1384489)))) (node (node (node (lf 13355786375) (lf 3959775243) (lf 133605361377491) (lf 3178821)) (node (lf 113811198828687) (lf 132504104607889) (lf 121510733439131) (lf 113259361976336)) (node (lf 101715094462613) (lf 106115557187757) (lf 1117024664621465768) (lf 101715094462613)) (node (lf 1288047087694594062) (lf 1679437) (lf 136905574121656) (lf 1288047087694594062))) (node (node (lf 5033385995) (lf 11879686285) (lf 14832836821) (lf 3473755)) (node (lf 114910844559503) (lf 93091568025198314593337364) (lf 123709890977949) (lf 1277980)) (node (lf 32437539397651) (lf 106115490054320) (lf 1657386792527921232) (lf 32437539397651)) (node (lf 35736342749201) (lf 1504246261309030414) (lf 3285391) (lf 35736342749201))) (node (node (lf 112710479093899) (lf 96768768688270) (lf 118761685827734) (lf 3457387)) (node (lf 10403094675) (lf 66524816023577) (lf 123709823844560) (lf 123156980039726)) (node (lf 120407060603019) (lf 127008023109831) (lf 16443662563) (lf 120407060603019)) (node (lf 1482921) (lf 53331750395921) (lf 3408159) (lf 1482921))) (node (node (lf 43433863667727) (lf 35737416572945) (lf 136904298930389) (lf 3187075)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 127558852821190) (lf 113262583201856)) (node (lf 86322065875085) (lf 15638077641) (lf 942167) (lf 86322065875085)) (node (lf 3825606697) (lf 132506252353737) (lf 3162419) (lf 3825606697))))) (node (node (node (node (lf 1204359) (lf 11342766217) (lf 8855378520966094717072) (lf 3359035)) (node (lf 87420906365063) (lf 132503030849709) (lf 136904298930329) (lf 3473789)) (node (lf 118207768879251) (lf 846779546229620890) (lf 66528037642313) (lf 123159127523406)) (node (lf 121506572181645) (lf 8560262142083443769480) (lf 8121131097) (lf 121506572181645))) (node (node (lf 13355901063) (lf 102266259734699) (lf 1089990970819895442) (lf 3342663)) (node (lf 7600842271574581174406) (lf 1378164161628233746) (lf 53332555817037) (lf 85772107743256)) (node (lf 101715094446217) (lf 106115557073053) (lf 199018853187658) (lf 101715094446217)) (node (lf 10671571094) (lf 13758980237) (lf 1794235) (lf 10671571094))) (node (node (lf 10403045515) (lf 1433647) (lf 1761367) (lf 3408225)) (node (lf 936828446616682632) (lf 12685090997) (lf 1008927827197329612) (lf 123155772080156)) (node (lf 50029859659787) (lf 178126521466952) (lf 132506789224625) (lf 50029859659787)) (node (lf 53328528777241) (lf 936862535504150670) (lf 3514795) (lf 53328528777241))) (node (node (lf 918828892453707914) (lf 26941189365777) (lf 66526963769369) (lf 3457393)) (node (lf 14161240211) (lf 106115288604825) (lf 1859683) (lf 1753174)) (node (lf 120409073901723) (lf 1035941177416278150) (lf 8121131061) (lf 120409073901723)) (node (lf 56628003266567) (lf 132505178595533) (lf 3195173) (lf 56628003266567)))) (node (node (node (lf 1543626759) (lf 15637815465) (lf 1728595) (lf 3350935)) (node (lf 113811198713999) (lf 132504104607919) (lf 9150562459341049888920) (lf 83572547584016)) (node (lf 118208171532435) (lf 35738222026781) (lf 132506789404841) (lf 136353804124246)) (node (lf 990878240020267148) (lf 12175256455500821782538) (lf 8120901689) (lf 990878240020267148))) (node (node (lf 110511187435657) (lf 4094009387) (lf 7852466261) (lf 3457359)) (node (lf 82209907429036952849072140) (lf 1482805) (lf 6241869901) (lf 105563317338136)) (node (lf 972861642219094152) (lf 851282596235411612) (lf 892973) (lf 972861642219094152)) (node (lf 18144022470681) (lf 15906611405) (lf 208914457788476) (lf 18144022470681))) (node (node (lf 13624369291) (lf 1360112928808026126) (lf 5839151127) (lf 3539297)) (node (lf 1543675923) (lf 16443220149) (lf 1843297) (lf 105563719991326)) (node (lf 87421711769747) (lf 14228750536) (lf 132506722107568) (lf 87421711769747)) (node (lf 35736342700049) (lf 1712209) (lf 3244303) (lf 35736342700049))) (node (node (lf 25840603766799) (lf 62125695688745) (lf 119311441764505) (lf 3309941)) (node (lf 99516339626131) (lf 864792845361676440) (lf 1892455) (lf 1966192)) (node (lf 8043618172539944263818) (lf 7047159881) (lf 136905641074869) (lf 8043618172539944263818)) (node (lf 95668787273862) (lf 114912858284177) (lf 3211559) (lf 95668787273862)))) (node (node (node (lf 4764917767) (lf 1400875) (lf 120410953392339) (lf 3506497)) (node (lf 96217938911367) (lf 132503030833297) (lf 1558296054712582170) (lf 1179664)) (node (lf 963857191810515078) (lf 4362575925) (lf 136905372803273) (lf 131956428636256)) (node (lf 990895282651824268) (lf 120410416439435) (lf 136905641238745) (lf 990895282651824268))) (node (node (lf 5033271307) (lf 12684992683) (lf 14832804051) (lf 3211609)) (node (lf 114908697059469) (lf 4094107701) (lf 6510321693) (lf 123155503644696)) (node (lf 1269787) (lf 1441187618913452064) (lf 16108069036) (lf 1269787)) (node (lf 18144022437905) (lf 1695823) (lf 3195139) (lf 18144022437905))) (node (node (lf 86321394720907) (lf 96218744414351) (lf 118211661586583) (lf 3342697)) (node (lf 3422773267) (lf 35737953542169) (lf 1585320401054597152) (lf 131951999451166)) (node (lf 102814874558611) (lf 12027736550504451858438) (lf 7852679219) (lf 102814874558611)) (node (lf 434217) (lf 53331750412305) (lf 3490077) (lf 434217))) (node (node (lf 43432789794827) (lf 35737416605713) (lf 136903762043081) (lf 3252619)) (node (lf 954862087519248530) (lf 1116998273120665752) (lf 128108608643239) (lf 113262180548666)) (node (lf 85835946946058649289785356) (lf 15638012103) (lf 991335) (lf 85835946946058649289785356)) (node (lf 3288670247) (lf 132506252353741) (lf 3457327) (lf 3288670247)))) (node (node (node (lf 10134610055) (lf 102816082665643) (lf 120410953375891) (lf 3195205)) (node (lf 6420178585566483398790) (lf 7084346957107568115856) (lf 14698569931) (lf 119856431841296)) (node (lf 119307280507029) (lf 106115557187741) (lf 1080992019110232232) (lf 119307280507029)) (node (lf 1288047087694561294) (lf 6241755211) (lf 136905573990584) (lf 1288047087694561294))) (node (node (lf 9597722763) (lf 15906250925) (lf 16443449557) (lf 3490139)) (node (lf 97316510998665) (lf 12416622771) (lf 121510733455517) (lf 102265050841116)) (node (lf 32437539397643) (lf 12953551032) (lf 1657386792527921200) (lf 32437539397643)) (node (lf 53328528793617) (lf 1504245711217672206) (lf 3293443) (lf 53328528793617))) (node (node (lf 95118293082253) (lf 96768768655502) (lf 118211594469526) (lf 3506539)) (node (lf 14161191059) (lf 11511308765289616048152) (lf 15101296856) (lf 131953073193006)) (node (lf 102815008776339) (lf 118211393151111) (lf 16443662547) (lf 102815008776339)) (node (lf 1482925) (lf 62128917192777) (lf 3473695) (lf 1482925))) (node (node (lf 81605370723237347941498886) (lf 62126769446953) (lf 123709622493337) (lf 3219847)) (node (lf 47830836387863) (lf 1414163272302936090) (lf 127558852821158) (lf 119859653066816)) (node (lf 103914386186389) (lf 14027399305) (lf 843863) (lf 103914386186389)) (node (lf 7046832169) (lf 123709085524113) (lf 3309875) (lf 7046832169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7635082750db9 0x1b6e13a82810db5 0x1b6c34a82730d35 0x1b6e1ea83b88d2b) (w 0xf2238dc37b069d 0x116238ec3cd06e6 0x1a342ed471f86a2 0x1842390c6110bb7)) (q (w 0x1c8419c47238d1a 0x18662e486188e4b 0x178419d85c70c2d 0x1ca6210800a8e4f) (w 0x17ca23cc479069d 0x7c005472b8d1a 0x1cbe2ed86448e5b 0x7ba303c68d0c0d))) (q (q (w 0x1c8c2f947318042 0x1c8e10485228be7 0x1c6a399c01f0795 0x1cde1e587358742) (w 0xd3a39cc68d0cc5 0xd3a1f7c3e907de 0x17242f1473b8726 0x1cf639586628bc7)) (q (w 0x177a39fc2730675 0x6723a0c5f70cd2 0x15e437947438292 0xf323a3c6e70e8b) (w 0x15dc37647378e6e 0x92a3a5c6f30e93 0x6f4350474d8436 0x164c2a1474f8382)))) (q (q (q (w 0x1914331833b09ae 0x19f42fe45938c22 0x76415385e50bfb 0x1d4e1c983c48ea3) (w 0x15ca3aac3110669 0xc4c2d547578596 0x6c01a45678ace 0xdcc1bd845c8037)) (q (w 0x1d6e3a0819c8eb3 0x18423aec2bf0555 0x17a40ec475f8c0e 0x10d439a45bd8b7a) (w 0x1cd623d85a08bd3 0x138a3b0c2e103c1 0x8940054763890a 0x1a0c34286468ecb))) (q (q (w 0x1da61f884e28ecf 0x1b9a3b5c10b0355 0x6a23b6c1a70216 0x1934325476f813a) (w 0x13543b9c6170ee3 0x18be334862e8eeb 0x13523bbc3fd09c5 0x1a1430947798e5e)) (q (w 0x574005477b8d06 0x56c005477d82b2 0x1a3431c477f82ae 0x182a3c1c6450f03) (w 0x1a1430447858b8e 0x18fa3c4c5dd0f0f 0x1e0434047858f0a 0x53c0a8800a8f17))))) (q (q (q (q (w 0xd0c11d832e8f1b 0x170c311478f867e 0xd3a3c8c5ed068e 0xd741e2479387d6) (w 0x1e4e25d87928f2b 0x11e23cbc2e70ec1 0x107422c447988de 0x17de2e285f68f33)) (q (w 0x2a3cdc615049a 0x240b6479d8126 0xf941a7416d82de 0x1384242847f02df) (w 0x17242fd479f89be 0x1e86110825c8bf7 0x1d1a3d1c2830681 0x1a1434147a5890e))) (q (q (w 0x171e2e385e08d07 0x6a22f0c47b0b3d 0x1ea60b187a78126 0x7823d5c31d0f2d) (w 0x1eac37047ad8506 0x1ebe04e825c8f57 0x1e923d8c61d068d 0x170c2f647a588ea)) (q (w 0x2440d445c383b2 0x1ece08281a68bdb 0xa243d647b582be 0x179e2f381d88f5b) (w 0x58e0b1815f0015 0x6b23dbc7730671 0xa3c19e47b98122 0x1e6e3cd83388f77)))) (q (q (q (w 0x19143dec68d0c55 0x1f06342863a8f7f 0x177a3e1c35d0795 0x1f1e1de87c58c5e) (w 0x3da3e4c2950681 0x1f2e16684450312 0xf2c1e2804b013d 0xf141d1834e813f)) (q (w 0x1f2a3e6c3e509c2 0x60407b47cb81b6 0x63a07bc0dd088a 0xe042a741818982) (w 0xe8420647cf86f6 0x1f461e583cd06f6 0x10323e9c5c50ccd 0x19623eac34b069a))) (q (q (w 0xd841e546598d1a 0xc5410d82fe8d1b 0xbdc0ee82f28faf 0x76c0ef82f485e7) (w 0x1f661d0839a85ef 0x153c2a583ab0a71 0xbc23eec2110fb7 0xa7a3efc1db03be)) (q (w 0x1dec19b47e18416 0x1e7604c879c8fc7 0x4443f2c10f0015 0x6a408881628fcf) (w 0x8d40f047e98356 0x179433e85b28fd7 0x15323f6c1d90006 0x86c12747ef84c6)))))) (q (q (q (q (q (w 0x1fce05c812c8fe3 0x1fd612585f30671 0x16ce2da85b30005 0x16d600280090229) (w 0xf2a3fbc6830cc9 0x8d411547f9804e 0x1fee34285f4846b 0x8d412f46098c12)) (q (w 0x1d7c17f423584c2 0xa6c197833c8ffb 0xd3a197c1db03ba 0x172430647ff87da) (w 0x183630386808b93 0x18aa400c0990355 0x171430a462b8e72 0x25c00545c58cce))) (q (q (w 0x1ce6334865c8ccf 0x200e11b823b04b9 0x14a2402c20304b9 0xb0415548078436) (w 0x424082800a9013 0x1cf639e824a9017 0x18ca32dc7fb0cb5 0x18a2319c61d0cfa)) (q (w 0xd1c1c7861d0cfa 0x138c25c8792871f 0xfc426e461d89be 0x1e4e1c180cc8c53) (w 0x1b7e36f82710d45 0x1b7a3fdc24704e6 0x14b42d746df8d2a 0x11c41ac845c901b)))) (q (q (q (w 0x20462968540901f 0xd3a409c35d0799 0xc5436048158976 0x206621e834e902f) (w 0xd3a40dc3590789 0x117a40ec46b08e2 0x120c1a7481f86be 0x1fbe29587ee9043)) (q (w 0x15c2411c437069d 0x20962cd85a10596 0x166a40ac4b91029 0x20a628288278aca) (w 0x166c2cf82110a3d 0x20b610785a09057 0xf320b7c3eb02dd 0xfc41e2482f813a))) (q (q (w 0xd0c16383409063 0x7740ef82a31067 0x172c34085ae906b 0xaac160833e8b97) (w 0xb3c2b942c18eba 0x16c193818c906f 0xcfc10582f480b7 0xff41a748398682)) (q (w 0x20f604081a89077 0x20fe27183a909bd 0x21061a4834d091e 0x6a4421c0e10355) (w 0x211e1ff834e908b 0xcfa3c8c79103b1 0x137a424c3430476 0xd3a425c4e106f6))))) (q (q (q (q (w 0xdd41b240318062 0x1ede3db84d2909b 0x1326264834d0995 0x19aa265c3e309ad) (w 0x84005466b8c9a 0x1bc34b484f808e 0xa3412e48518db2 0x215639784d290a7)) (q (w 0x672342c6850bb9 0xc440de82fd0f12 0x21661fc84e090af 0x216e1be83730a01) (w 0x14e242ec319066d 0x172c31c485f875e 0xa6c2a545cb8926 0xeec3df84d08c73))) (q (q (w 0x14b4293486187aa 0x741bc803490c7 0xde6285854e803b 0x18ea432c1490335) (w 0x125c432863b8d0a 0x11fc1a746858292 0x11f44104867890a 0x20ee1fb883a9043)) (q (w 0x21a61c5813b092d 0x153c2a4823f10bd 0x1974334863c90d7 0x19a639784d68cbb) (w 0x1a9a436c1390335 0xd2437c68f0362 0x21c606680c90032 0x125a439c35d08bd)))) (q (q (q (w 0x201413048758952 0x13c02383c8900b 0x21e60e086e290ef 0x125443dc78309a5) (w 0x192e335864a90fb 0x7ba335c1550351 0x21fe27e85030412 0x220626b87bf0771)) (q (w 0x14f2441c6690335 0xf4c26b488587aa 0x222614c8342910f 0xd1a445c31f067d) (w 0x1dec2d746238c46 0x1cbe397819a911b 0x223e22c802708b5 0x22461e480230789))) (q (q (w 0x1162449c31505f9 0xda244ac88f06ce 0x1502448c3c51122 0x11cc415489787aa) (w 0x226e23984dc9133 0x168244ec78309a9 0x227e28984ff040a 0xd92450c2e503c1)) (q (w 0x228e27e84ff0052 0x1c8e27e87230a05 0x1352452c50b0b35 0x52418048a78c8a) (w 0x22ae2b285ac9153 0xd1a456c149092d 0x19bc2b446218c42 0x22be23988948cdf))))))) (q (q (q (q (q (q (w 0x1c41dd87bf09a9 0x18ce31983469163 0x138a31fc64d0c7d 0x2a459c4e1087a) (w 0xd7422c48b581c6 0x22e630685ac916f 0x67245dc50b0a91 0x1f1c0ce48bd80e2)) (q (w 0x81c00d47c780e2 0x81e19886de8037 0x1f3236fc443106d 0x16fc00147cd8692) (w 0x17062e080028b7f 0xa2dbc5b70005 0x16ec00145b98b72 0x16ee2f281d88007))) (q (q (w 0xaf20ecc5eb03b1 0x187c1a342bd8c06 0x179633a8580868f 0x16022f5c6790b01) (w 0x19342eb45818ce6 0x174630d85d08baf 0x16022ecc61b0bb1 0x19fc32845818cfa)) (q (w 0x173633f85cc8c07 0x179a2dbc67f0b6d 0x19fc1a345e78cfe 0x16e633b85b8868f) (w 0x16fa001c6610005 0x190c31045bf8c86 0x180630786008c37 0x13722e0c60f0b81)))) (q (q (q (w 0x1f04316460f8746 0x18860a088928c3f 0xcda321c02306cd 0xbe4294464d861e) (w 0x125c29285b085f3 0x1e1c3e0868305fe 0xa5414d81e08b63 0x19863e2819c8ca3)) (q (w 0x19ce03481370351 0x12c1cd4675892e 0x19e61e583c50cef 0x15242a7823f0a71) (w 0x16bc3c584968cfb 0x19fe18a84b10282 0x63a41bc56b1149 0x224e0a881a9007e))) (q (q (w 0xce245fc3270681 0x21a2460c3110b8a 0x1f4c2a048698962 0x231644683389187) (w 0x3d2463c0e50849 0x63c0c980db059a 0x131442c42cd834e 0x198633083ba9193)) (q (w 0x21aa465c07107b2 0x98c46248cd8a16 0x142c2a4854f0a56 0x233e1b1845e918b) (w 0xd02468c47d106d 0x235613188d38612 0x78246bc78b0929 0x125246cc2e305d2))))) (q (q (q (q (w 0x14ac2a648db8c76 0x16b246ec2630b5e 0x235e18a814111ae 0x16b431085590929) (w 0x237e07c845c8ab3 0x21c470c0810015 0x195630d865491c7 0x235a472c0870355)) (q (w 0xc940f048d78962 0x23a614c823b11cf 0xd0c19f823b0545 0x23b6296853c91d7) (w 0x156c2aa88b90c41 0xb1c0f0455b8962 0x23be28588a29173 0x167a478c40f08b5))) (q (q (w 0x1562479c2d50aca 0x150a2acc4b10282 0x125247ac33b0b8a 0x3d247bc13b0962) (w 0x23e60cb819301ba 0x105247dc02308bd 0x1dc426846338c66 0x23fe085845a91fb)) (q (w 0x190e22e86430355 0x1162480c52d0b51 0x240e2498351081e 0x117422c80e5084d) (w 0x241e1ad84fc920b 0x2a484c29d0a9d 0x170c32b490b81ca 0x16b43b384d28caf)))) (q (q (q (w 0xcdc3b984d2921b 0x244610181ee921f 0x244e281837709fd 0x66a48ac36308b9) (w 0x41c00549178ef2 0x20ec270410d821a 0x246e01481ee9233 0xcfc09987cb0269)) (q (w 0x246423584de8f97 0xd2c1b98904923b 0xd2c1ad8904923f 0xd24286867c9243) (w 0x248e088800a8a1b 0x19c246dc8db0335 0x12fc1a749258b86 0xa741a144bf8982))) (q (q (w 0x24a62b2859c924f 0x1a0c19b85ad05aa 0x135432786470c32 0x2452462c8c5079e) (w 0x142c462492b8222 0x195632a8508918b 0xc5426a87670b5d 0x246c27e4767896e)) (q (w 0x11dc22e491b89fe 0x3a4156492d86b6 0x24be3f2845a81d3 0xd3a498c517069d) (w 0x241a499c47708da 0xdd445145118a22 0x12041a748a389fa 0xbac1a144818912)))))) (q (q (q (q (q (w 0x241e22188248913 0x1c6a49ac50b114a 0x78238dc43d0752 0xbac2d0493785da) (w 0x24ee18883369273 0x209249ec3110671 0x13f249fc34b06fa 0x20a429e49418a0a)) (q (w 0x1a0c32487d30b52 0x23042a148298c8e 0x1ede18887b69183 0x16b23c1c783092d) (w 0xc4446247e38fc6 0x14361bd850c9287 0x23b24a2c32711cd 0x22842cf494787aa))) (q (q (w 0x156618a85589143 0x13f24a4c08d0351 0xdd4448494b86ba 0x15bc2cf4891878a) (w 0xd7c399845c929b 0x224042800a8e67 0x25463258540929f 0xf223cec1050f39)) (q (w 0x9fc2e149538092 0xac43a8427f84f2 0x25561c483c88b87 0x2062337c61b0cdd) (w 0x24942b449578746 0xaec217866e924b 0x152215dc5af0b52 0xf9c2858795074a)))) (q (q (q (w 0x19be1f387fe885f 0xd3c1f685170cf9 0xfb61f6881a8cfb 0x153a3ffc42108b5) (w 0x19dc1e5481b8416 0x122a33bc35d0f2a 0x6a24acc349069a 0x25761e6895b809e)) (q (w 0x1d824afc3a31045 0x192c26b47618526 0x258e1b083cc92c3 0x109a4b2c50b1235) (w 0x39445b4967886a 0x21ca4b4c35d08ba 0x1c8a4b5c0e701c2 0x7824b6c4fd0702))) (q (q (w 0xbb42d0496f8596 0x192c2a142ed8a26 0x25ce1f184cb12e3 0xbfa4bac3970015) (w 0xebc2a449778f0a 0x142c27e4549869e 0x25ee1f2882092f3 0x16824bec5a31049)) (q (w 0xc6c0f0497f85d2 0x260e21f85709303 0x132e1f189510995 0x254614c829303c1) (w 0x26161c0820f0a45 0x242a4c3c1410929 0x6a4365490b804a 0x97c36c49898366))))) (q (q (q (q (w 0x107620e86f09317 0x1d2a3dbc4a90f6d 0x1bca4c6c74706ba 0x1dd449e498f85ba) (w 0xa3412f49918952 0xf341f4839a9327 0x265e18a85ae932b 0xd7c22e84350e6d)) (q (w 0x223449e4999903e 0x266e2e28810911b 0xc5c19b82b90b59 0x26763fe893c862f) (w 0x130c1a7499f8622 0xb5c19b49a1898a 0x95448849a38616 0x139c4a042558042))) (q (q (w 0x2446148825c89cf 0x25060ea82711321 0x1e0e0a4878309a1 0x9724d2c08f0db1) (w 0x4240d549a7850e 0x26ae04a83cc9353 0x9824d6c4350849 0x97a4d7c80503e2)) (q (w 0x7ac27f49b18522 0x26d60a981a89367 0xeea463c435118d 0xb9c1a149b78f7e) (w 0xd024ddc2991373 0x26ec4a2833f0ec2 0xc94170833e8ec3 0x22fe14988be937b)))) (q (q (q (w 0xcfa4dfc1570321 0x83400e49c1864a 0x26fa00ec0c70192 0x8240f849bf81de) (w 0x16462c885a89387 0x27160d5802308b9 0x26024e3c1eb04b1 0x9040324981863a)) (q (w 0x1f5a4e4c18f0322 0x4ec0ce49cb8282 0x273e023800a939b 0xc543eb860d1019) (w 0x241e483859a8faf 0x274622c890b08b9 0x1cf6408821b0e79 0x8d24e7c01f139d))) (q (q (w 0x1f641e549d3804a 0x275602682348fb3 0x17a61e585e908b9 0x762117c22f0fd9) (w 0x266c49e427b84f6 0xe64250499b8502 0x2576049895c93af 0x11724ecc1110355)) (q (w 0xd7e1af881f086a 0x14a24edc35b10fd 0x43c0d3465b8cb6 0x1ace3f286b293bb) (w 0x6a24efc35d0a05 0xd6c1a749e182ca 0x27961ae887e93c7 0x7960f381e50fd9)))))))) (q (q (q (q (q (q (q (w 0x79e408864b09b1 0x21ca26cc3a90819 0x17a61ae88130bd2 0x14022f9c5f30491) (w 0xddc22e49e786ba 0x8c28149e98702 0x10f422d49eb8042 0xf3c4aa49ed8836)) (q (w 0x27be28584fe92ab 0x69a4f8c4c302dd 0x255c27049f381ba 0x27de4bd84e093eb) (w 0x27e6039807d0d25 0x27e4368806f0d39 0xf544db84d693f3 0x1b8c3a786ca936f))) (q (q (w 0x27ee0a981a68e9f 0x1bba4fec4b709a5 0x25c0d549ff84e6 0x5843d94a018212) (w 0x97442782589407 0xc1c2d282ac909f 0x127421b8426855b 0x2816143884e893b)) (q (w 0xd92333c0910ccd 0x81412c4a079226 0x27541304a098416 0x282e2d386e893ab) (w 0x28361eb83e30e11 0x1332507c83b0a9d 0x1ef41dd4a118696 0x25c10281f09427)))) (q (q (q (w 0x9ea50ac25d04b2 0xe2c1dc427b8c36 0x285e1c583ba8c37 0x65a50cc14f13b9) (w 0x286e26284e1075a 0x6b24eec15f13b9 0x199c3f44a1d8fca 0x8c0d647e993ba)) (q (w 0x16943784a1f8222 0x137c41f84cc9443 0x1fae10587ea9447 0x289618380e30559) (w 0xcfa513c0730d2d 0xec40324a298636 0x2842515c18d0322 0x28b64258a118692))) (q (q (w 0x44a517c2e90685 0x13fa518c45b111e 0x211a519c5a509da 0x8e40f0484787f2) (w 0xa2c14381e0946b 0x10241a4840a946f 0x102e1a684048813 0x8aa51cc3d509a9)) (q (w 0x76c504825f0092 0x152a504c20b040a 0x20ec26e4a3b8a16 0x28fe1c58496947b) (w 0x288a200c401069d 0xd9a520c4df0886 0xd9e2138905000e 0x166410883810a45))))) (q (q (q (q (w 0x7a40eb82a69487 0x35c2df85f10bfe 0x92c17d82ff0022 0x184439586070492) (w 0xbfa0ebc21b066a 0x1cac303824b0072 0xcd40eb86110493 0x86c12441d78436)) (q (w 0x17c628984fe8493 0x29161b280070849 0x291e1f9808f0791 0xcae19581df0659) (w 0xcb6002802913a1 0x101a524c37d0a45 0x2252525c34b069a 0x962526c45906ee))) (q (q (w 0xdfc0194a4f8092 0x293e527825e94a3 0x294e1a488670eed 0x29561f8840313f1) (w 0xcfa52bc5190fb5 0x7ec32a4a5985d6 0x1bbc1ea86e48cab 0x1384235816e94b7)) (q (w 0x297e40e84e294bb 0x298641d88470545 0x231a531c07d0dc9 0x39c24e48c788a6) (w 0x26fe19089be893b 0x247a532c10911c9 0x11dc490491f86f6 0x1f361a687cc94cf)))) (q (q (q (w 0x29a52bc1db14ad 0x156a052c0a5000a 0x173c03f40a7862a 0x7c47d407f8b72) (w 0x16e601281aa8ab7 0xc94077814f1455 0xb3c2ce45cf8012 0x23ee171833f059f)) (q (w 0x1ba4515c5a30de1 0x29ae41981e094d3 0x29b601484f91385 0x8aa537c77109a5) (w 0x29c612c8a4f0472 0x2032539c38b0cfd 0x29de3238a758d06 0x148a53cc04d109d))) (q (q (w 0x6a2291c4ff1226 0x195c2844a7b82a2 0x1a841ec87068caf 0x29fe04581aa94fb) (w 0xd2503ca070a05 0x168c3744035870a 0x2a0e262881c9503 0xcf22b8c4390ae1)) (q (w 0x258a542c2e90512 0x14b437749638136 0x2a261f18696950f 0x170253bca771471) (w 0x12dc53a4a8b81fa 0x22ac2cf4a8d8c8e 0x20343fb88109157 0xc7c0ab83068fef)))))) (q (q (q (q (q (w 0xdf41bd85a082af 0x2a464c185a0951f 0x2a4e17485130b3a 0xd0c26f820d0f95) (w 0x25a64b4800a952b 0x1ace22381110d65 0x1d0c54bc1390d89 0x196c3a64a99833a)) (q (w 0xe2c388465b8436 0x52454b4a9b8e0e 0x2a761c58684952f 0x1b82411c823111d) (w 0x104032488f8436 0x972032c1970322 0x52435d4a9f8456 0x4ec35f4aa18282))) (q (q (w 0x1aac07f86e69547 0x285c37240ff8d96 0x6dc0dd86a0954b 0x92c3a08742954f) (w 0x6fc555c06f1553 0xdec3cc4aad8436 0x9cc19c479986e6 0x13cc0fd8508955f)) (q (w 0x13ce289897e83f7 0x2400282e50225 0x63403084c68a13 0x1804338497f8322) (w 0x15a615a82a70ad2 0x2ee1bf80bb0065 0x18063fd86950e05 0xd02150c20b0541)))) (q (q (q (w 0xb9449b4671851a 0x1fee045891085cb 0x125a49bc2930681 0x1bc0ce497792ee) (w 0x86c5554ab18292 0x12d425986229557 0x221e23288869567 0x195a55aca030015)) (q (w 0xdbc26b42018402 0x134229ec3df0a7a 0xf541c745918b22 0x14f425484b50966) (w 0x1f4c3b8880d1022 0x184c30a86170d06 0x6321c7c52d0672 0x224346453d80ae))) (q (q (w 0x185e04581a88113 0x972346c4a909a9 0x189c1ab4ab7812a 0x54441e46278b82) (w 0x2aee1cb890a9573 0x1f8c344858f14dd 0x161c48747e38b5a 0x16723f1c7e30b12)) (q (w 0x121c2cf490f8a16 0x17c60f585f0957b 0x1fbe2d787ef0671 0x2afe51d82390fb5) (w 0x138a560c2630ea9 0x130c4234ac387e6 0x2b1e2718ac589be 0x125a564c8c910ce))))) (q (q (q (q (w 0x214a565c5af0a4a 0x191451c4acd842e 0xbfc3c481a0959f 0x15b4171859e95a3) (w 0x1a361f1868c95a7 0xce256ac84709c5 0x12a448b4ad784c6 0xdfc2a74ad98292)) (q (w 0x219c26f4385870a 0x2b7601089c295b7 0x2b7e48c847d09bd 0x137c270847f108d) (w 0x1c7426c83c895c3 0x2b8e2f188bc89b3 0x15343e783af069d 0x2b9e410877695cb))) (q (q (w 0x2082574c82109c5 0x2bae27084e3098a 0x2b92576c40309c1 0xbac55e4ae5887a) (w 0x2bbe3a0824a957b 0x11a2578c38b1159 0x14a2234c3470c6e 0x86c2968249071e)) (q (w 0x9cc19c86110cb2 0x14d449842498622 0x10021c7c54d0a9e 0xe3e1c783fb87f6) (w 0x170a200c21b05f5 0x35e17f82fb01ae 0x1d0a17dc5750e19 0xe2c403453580fa)))) (q (q (q (w 0x1c3641084de8c6f 0x86c3a6860905fd 0x12a442a8ab08c13 0x15e42be8718900f) (w 0x67c3a0824e8e33 0x215642786d88e83 0x21f4269844f0e5d 0x112422588da8e5f)) (q (w 0x12a42d6444b8e5e 0x21f62be86f08e5f 0x236e121823b1475 0x1bba14bc297071d) (w 0x1a8a1c7c6ed0a16 0x24c6506869d07aa 0x1bb2506c5130a01 0xa1412e4af38afe))) (q (q (w 0x298c3654285843e 0x263e4c786aa94c7 0x174a57ac07d033d 0x1bba57bc1030b6e) (w 0x230c2ef4af987aa 0x225e13988969187 0x221651c864b1109 0x25c61ea89711471)) (q (w 0x112a57dc5e31399 0xf5c4a0444b8292 0xf843c849418d2e 0x1c140a086c287c3) (w 0x2bf628585a08f23 0x2bfe002800702e5 0x63a580c1490dc1 0x3cc0c74b0380c2))))))) (q (q (q (q (q (q (w 0x1c6417d870e960b 0x10f4222812e85f7 0x1c6629687088e1f 0x4d2583c71b031d) (w 0x2bcc3734b0981e6 0x2c362b6859c9617 0x22a2587c1b50d81 0x90c2a548a98436)) (q (w 0x16a63c585a88487 0x1bc4588c57b0dd9 0x2bee57d86409627 0x2c561c5813b1195) (w 0x2ac63688ab10d39 0x1a7257dcafb10d1 0x203258bc70904ea 0x6fc4034b198d02))) (q (q (w 0x1ae40e98702900f 0x6ec0da86a69637 0x1aa40e386ba963b 0x119c3854b1d963a) (w 0x119c3474b1f8d62 0x135458f83d70d4a 0xa645174b1f89a6 0x6fc0e886a89643)) (q (w 0x1a4c0dd868e9647 0x1c642d74b239646 0x64c22280f4964b 0xa4c1a240f5831a) (w 0x25b422e4b27864e 0x2cae1d484c69653 0x26da596c34d0921 0xd7459449b780fa)))) (q (q (q (w 0x248455d87949653 0x25b43918a49116e 0x148e291835d1296 0x1c8e32283d71425) (w 0x1cda4b6c35d08b9 0x143c3ed4a1386ba 0x29260ed829b0a1f 0x1e542a683a50cf1)) (q (w 0x115442643a586ba 0xf8c408484d804e 0x25ce13a89729577 0x21b643688650d89) (w 0x1c4a3adc75b0495 0x5443d34b2f901a 0x278604089e09663 0x90e14a82430681))) (q (q (w 0xd23e4c3270f91 0x6405d40358426 0x84e12386008177 0x173a300c10b0d65) (w 0x77454945cf83be 0x2a4e1738a948d67 0x273a54ac1b11629 0xdec49f49cf81c2)) (q (w 0x24fe1eb83ba86f7 0x1b4a205c34b0815 0x16942d186cd1396 0x2cce55c800a962b) (w 0x123e27188b3091d 0x1aa259ac1b70d21 0x6bc36446a990de 0x219c271486f8dae))))) (q (q (q (q (w 0x1aa40d78b34966f 0x137c23f8918966b 0x2ce61ec873c88ff 0x1e4e271879310e1) (w 0x4d21c2c3850065 0x234a438c4e314a2 0xc9c3d148d3851a 0x21be43786b88f47)) (q (w 0x237a363c1af0d8d 0x82429148df86a2 0x148e4a589df1652 0xbf2528c2751671) (w 0x2c92594c3150272 0x177c341862f077a 0x11844784b398bba 0x29543e189f89677))) (q (q (w 0xd7441847c380d2 0x138414e8ae49063 0x29543e18b3d89c6 0xe2c4188ab08f87) (w 0x182c4bb85c70712 0xc5458a8aa10962 0x1b3435d86d30436 0x17bc00081e89063)) (q (w 0x7dc000c5e70ea2 0xbfc12782310566 0x17dc10d874d1152 0x5242ee85df0f0e) (w 0x1aec0e1869283ef 0xd0a354cb350d52 0x50451f48a98512 0x1f40fb853494ab)))) (q (q (q (w 0x2c563338a7a9563 0x1cfa2f9c5f30671 0x25842a14b358c32 0x193c2c68b3492c3) (w 0x163613984d712c2 0x163c2a185c50e7d 0x1b3a39fc2730b16 0x70435d4b0f961e)) (q (w 0x1b42587cb0f039a 0x65259ac6fd0382 0x187c30d42c38586 0x254e02889528c3f) (w 0x2cfe25483110fc5 0xbf25a0c66f0789 0xe44410475f8ebe 0xd7c213881e9687))) (q (q (w 0x12c1e5435f800e 0x1eb43d081e0903f 0x1eb62b588988f43 0x101a5a2c25d0db1) (w 0x217c2a64b4786f6 0x1bdc25889969693 0x1c6638c87050d86 0x275e00480e113ad)) (q (w 0x266a467c0f9119d 0x1b9434b86e107b2 0x29425a6c6ef1697 0xc3c3044b4f80e6) (w 0x1a5c36c86e100e6 0x1a3a5a8c6e50d7a 0x4444724b538392 0x2d5640a84dc91cb)))))) (q (q (q (q (q (w 0x1a425abc10b14fd 0x1ffa5acc1c5039e 0x2d4c35347ff821e 0x2006084880096a7) (w 0x13725adc2810fed 0xc64406449b8936 0x2d7e40686ee96bb 0x1b7e36f8757067d)) (q (w 0x10642cf875d0ac5 0x2d7437d47578ad6 0x80c52b475d8d7e 0x259428584ff16bb) (w 0x20cc17a834292cb 0x20dc20c88ae96c3 0x110c2b1483788e6 0x268426f48af886e))) (q (q (w 0x2d9611289ae96c7 0x2d9e42281150355 0x11624e2c1111389 0x8c0054b6986e6) (w 0x2db646a881096d7 0x2dbe34b899b0dc1 0x2dc608880990359 0x230637788c10dc1)) (q (w 0x288c0b8810f13d9 0x248c3ac834e93db 0xea44f684c3029e 0x1b8431086bc8eb3) (w 0xcec30886070dd2 0x20140f082d3054a 0x11c0268009140a 0x2d4419881510656)))) (q (q (q (w 0xcae2018151026e 0xe2c10d831112ed 0x9c434e869f0d32 0x1a66131825d0db2) (w 0x1a641958b5916a5 0x54409b84a30806 0xcc41798047009a 0x86c36c42f3931e)) (q (w 0x13ec34cc2610657 0xbf417f82a5115e 0x181c341875d0622 0x128c19d86110c26) (w 0x27fc36c475d8b4a 0x248e131825d100b 0x1d7e188875f0669 0x1ab635681c50d7d))) (q (q (w 0x181c27d869905fd 0xcd41528611115e 0x1d7435683110ebe 0x11644c782f31246) (w 0x1dac21b8445112a 0x11c5088a231482 0x16943ac8151009a 0x1b8a179c4e3026e)) (q (w 0x134004884f051e 0x1a5c0398608866b 0xc5435e46998dca 0x1a6620186990d5b) (w 0x1bdc30fc61f147d 0x29245b046f78df2 0x1b6434c86e304c6 0xcd60a88137066a))))) (q (q (q (q (w 0x1b0438183150fed 0x1d764278263051a 0x1d7e35e87d70ddd 0x101c3ae884f8db2) (w 0x11641a886f7066a 0x288c3b58437112a 0x54402680471422 0x128c17987590012)) (q (w 0xea41e781370b4a 0x157c22c42f389c6 0xcd61be83730b36 0x2422c84f50ead) (w 0x10dc41b87ad0b36 0x26841a78a4113da 0x138c1d482f3066a 0x10845b542f38b4a))) (q (q (w 0x1f9c22d845d035a 0x1cac3a6475785e6 0x1b8418883330c22 0x1cae30883368667) (w 0x1a9a3acc2ff0c0e 0x9c41998b590392 0x1d32199c697131e 0x1e441de86310bf6)) (q (w 0x98c37083cf0d32 0x22bc27a82430fb6 0xd4419986e30582 0x1b6441b889508b2) (w 0x101c0858069086e 0x69c0d48a230bda 0x169450884e3107e 0xbcc3ab883d0012)))) (q (q (q (w 0x1f0424a8b2e8667 0xcd43a546998d06 0xdcc22c856109fa 0x20ec203833586fa) (w 0xccc26184c509c6 0xbce1798757107a 0x8b431a81fd0b79 0x10ac20a893d062e)) (q (w 0xcce06c83370b5a 0x8e011801f08b9 0x29ca1b9c21b133d 0x1bfc37e85618a5a) (w 0x1b122dec7030d82 0xbfc18a86c3147e 0x21b42ee87870f82 0x158436b4757952e))) (q (q (w 0x1d7636986d10d76 0xbfc34c833305f9 0x184434187870622 0x2a64199c5dd0bb6) (w 0x1a5a34cc75d152e 0x1fba41bc6e500e2 0x18442ee86830622 0x86c3ab47ef8bb6)) (q (w 0x27b620185a51062 0x28411a84fb115d 0x4d245ac5a5116a 0x98c16a89c7070a) (w 0xe16188893d066e 0xa3c45784fb149d 0x18441c286e30582 0x21b43ab85db042e))))))))) (q (q (q (q (q (q (q (q (w 0x1b6445a80091462 0x208c22284a313da 0x116c07c8895107e 0x284436584030b4a) (w 0x138c511843708b2 0x6cc348438585e6 0x90c0f04691837a 0x21c427a82e1116b)) (q (w 0x1b8c1608a93115e 0xe1435481070d22 0x111417985a50d96 0x116c44a883f1046) (w 0x138c201843708b2 0x1b621c2ca231422 0xef4034807d10a6 0x1a0c31785bd0e32))) (q (q (w 0x17742ef8333042e 0x1d7454b886d0eae 0x1ac42b086b48667 0x15863ae81af10de) (w 0x1a403e89930db1 0x1c6459c81a08e33 0xb0445784fb0dca 0x6cc2de8561020e)) (q (w 0x3e419986bd062a 0x128c2a885a506a2 0x101c3ae8a97088e 0xf3c41f82f3070a) (w 0x225422c845b09c6 0x41e5118a11086e 0x1be435f813b0ded 0x11641a881070d9a)))) (q (q (q (w 0x138c51183cf086e 0x41e17985a50946 0x2682179c1490929 0x41e08384e3066a) (w 0xcce432863b05e5 0x186419ac93d0dc5 0xe2c2498641070b 0x1b361eb899089f7)) (q (w 0x153413184fb0dd1 0x103c21b84c7075e 0x13ee4668517112a 0x1e3237bc40b1655) (w 0x42c0d581a70046 0x1864560854c8e33 0x124c2e586410a56 0x19d41df45cb8622))) (q (q (w 0x1d5233ac7bd0f02 0xc44308868111ba 0x103c38f86748eaf 0xe2c4c785cb0eae) (w 0x1b9438c86e30dd2 0x41c26484a30b97 0x6ac48582348e33 0x77c14f8667162a)) (q (w 0xbbc08586428e3f 0x167c1d7854d0e3e 0x108421b855f098e 0x233428c8517149a) (w 0x41c26485a50e32 0x1b7c2b1451790d6 0x13d408782c1115e 0x169422c845b149a))))) (q (q (q (q (w 0x17ec513874c89eb 0x1ba41c584930c82 0x128c27a840f0dca 0x157c46c859e89eb) (w 0x1b6427a88cd149a 0x217c2a68263051e 0x41c26485170f92 0xa745a444f590d6)) (q (w 0x1ca452645178f92 0x2ae428b85cb119a 0x1324251886b09ea 0x24ba27ac9c5020e) (w 0x131c20584371572 0x13244e284f50752 0x240c30d440b820e 0x13d61c587bd0f02))) (q (q (w 0x2cfc3208ae30d49 0x1b8c3658149115a 0x13ec374838b0dd6 0x13ee251886b0dca) (w 0x1e041c588ad0d95 0x1ba43758b1f0c8a 0x1d3c37b84fa8a2f 0x1a7227dc1070816)) (q (w 0x1c1c3688705155a 0xcfc17185168b97 0x172c3288325137a 0x145e131828f0db2) (w 0x2c8c35b8aa70da9 0x172c4de86508b97 0x217c2a685170c87 0x132425184fb0f92)))) (q (q (q (w 0x13ee08386f70816 0x1bac18887e30de5 0xd406345178dc6 0x25fc57f8173008e) (w 0xec417782c9058e 0x10dc2af84c70b3e 0x233428c8a4d0842 0x13242d284a30a2e)) (q (w 0x21ac083840b09f6 0x1b8c59f86f2806b 0x1a9637485178dd6 0x10dc2af82971141) (w 0x1a944668519149a 0x41c27d886b006a 0x1c1c56c8704806b 0xa5c54e86e8852f))) (q (q (w 0x10dc22d80f90d96 0xd41e783a9098e 0xd6083840b0946 0x1baa14bcb350e0d) (w 0x70437f455f90f2 0x157e2af86ca8dbf 0xd6083840b006a 0x782205c1490c3d)) (q (w 0x249c41987db0422 0xd430fc29d117e 0xd608384c909f6 0x1c5c3508a7d1335) (w 0x13d445344fb8e02 0x13ee27d89310def 0x1c4c37f89311335 0x13ee27d87110d3e)))))) (q (q (q (q (q (w 0x13ec55c89c50015 0x75434e44fb8dca 0x2d6a38cc7070dfa 0x1c5c350831114fa) (w 0x2034351471f8e02 0x1a52394c31103aa 0x2c40881510bda 0x198c34087290e06)) (q (w 0x1a7c0ea86fe8d2b 0x271427a86948e53 0x1c6438f89310e52 0x1ca627a8b188d2b) (w 0x13ec4e28b330d29 0xd426484a30ffe 0x34c3a844fb820e 0xbf40fe82790562))) (q (q (w 0x172449e833710ca 0x2c9434586190bc6 0x1c1437e81490622 0x203234ac6d10e12) (w 0x1b5418888ad0f16 0x1c0438b87111536 0x1ba457c86f68fc7 0x208e3f185510d2a)) (q (w 0x70436b83d50e51 0x13c432b47298622 0x8b40ff836d0626 0x251c2948591101a) (w 0x1ce432286811022 0x18f43c0840b0fa6 0x1c0c45683d50a5a 0x7fe1c587290d9e)))) (q (q (q (w 0xa5c0ff86df0da5 0x128c27d87e31046 0x1cf20ffc107006a 0x24c436c8069162e) (w 0x54455c85ed14f6 0x102e38387090016 0x13c636c806914a1 0x2ae42f68a7b0d42)) (q (w 0x13ee38b800b02a2 0x1ba22c8cb331261 0x13ec2c886578dee 0x1b7e3ff89c50816) (w 0x14a40348acd0db1 0x1ce435087430a6a 0x190431e88cb0bc6 0x1b5429688ad0292))) (q (q (w 0x1c2638b87111536 0x1b641d8828d0191 0x1d0c29a84c700d2 0x190422d85e3086e) (w 0x1b5c54e88ad01f2 0xe2c1e783d51262 0x195a29ac4a30dee 0x128c29a871307aa)) (q (w 0x128c36f86e50e12 0x271420545358992 0xb9c3e546578ffe 0x26f445f81e1005a) (w 0x6ec0df86b10d3a 0x195e38386570da2 0x1a8c08581d10d71 0x2c0a88ab9034e))))) (q (q (q (q (w 0x1b4646a880c8d3b 0x14b433186810a82 0x17b4278869e8dbf 0x2c0a88ab914f6) (w 0x1a744e286df09ea 0x1ffc4e284fb0b22 0x29f446986d889e3 0x1a0436f8637101a)) (q (w 0x1bde31e87810e72 0x2a6c36a852d115a 0x1a8a394c7170e22 0x6ec0df86b90ec2) (w 0x13d436f46a38dae 0x1a7a27ac6a307aa 0x6ec0df86b50ec2 0x13c439484f50da6))) (q (q (w 0x132425185350cae 0xd6083803503fe 0x1b82083c5a50dc1 0x2b2a01ac5a5006a) (w 0x184430987810d06 0xb743c887591276 0xc4438586b11342 0x1bf4239847508e2)) (q (w 0x7fe25187070e0a 0x1e041dd8673147d 0x28fa278c38b0f7a 0x1af430881410f02) (w 0x98c37184f5927a 0x136c2388ae51342 0x19d229ac0350946 0x18cc31a800306a6)))) (q (q (q (w 0x5340a5842b082a 0x1a0c51f84930b5a 0x24f430886130f02 0xea41888ae504c6) (w 0x14d42638701073a 0x154425184470716 0x1ba401a81ff087a 0x1b64148869a8007)) (q (w 0x1b0436789cb117a 0x17245508263127a 0x28fc32086190bc6 0xa4434f414b9542) (w 0x1fbc1b988bd0db2 0x98c36986ff152e 0x11c457289a10296 0x24f20a5c4a309b6))) (q (q (w 0x2b9432082630c32 0x2a6c36a83a9115a 0x52c26387110e02 0x7fc21e84a30006) (w 0x17b43f34003806a 0x20120a5c137034e 0x98c5a680c90116 0x13342de83b109ea)) (q (w 0x1dec49d408b8946 0x10f44d0808a829b 0x265a045c47109b6 0x14b416e86c5029a) (w 0x1bfc38a86b51342 0x128c045814d8e26 0x1694238847508e6 0xd40ff86eb006a))))))) (q (q (q (q (q (q (w 0x248c27a408b8006 0x1a644bb8069042e 0xe2c2de8aa10622 0x128c0a684a31342) (w 0x111c239847508e2 0x22c3f180350aa2 0xd425181ff0006 0x1ac40e286c28007)) (q (w 0x1bf423a84711342 0x295435e408b8e0e 0x1d5c3c0814d8dd2 0x11c44d086e3131e) (w 0x128c26d847308ea 0xc04586eb006a 0x1a045af41ff806a 0x9cc32d42dd8f02))) (q (q (w 0x1b2436c80690a5a 0x4dc0a0814b0352 0x52c16e8a3e8297 0x1b120a5c3110716) (w 0x26840a586b5038a 0x52e23884750946 0x52c1a9c9a10b79 0x185c36c414b88e2)) (q (w 0x28fc31b813706e7 0x203434087810cb2 0x1c5c38f83110a5a 0x7fc0a587110e02) (w 0xd4001808b0946 0xe2c55089768297 0x1b4c0d986c483ff 0x1b3a0ffc31103fe)))) (q (q (q (w 0x105636086af035e 0x1b6420a821b03fd 0x2b944d086a90522 0x128c26d847508e2) (w 0x25dc148832a83ff 0xea4188814915ca 0x1c0454d86d50e9e 0x128c0ff84c70e22)) (q (w 0x1a9a045c08b087a 0x26842b0875d0372 0x1f8c23a847106a6 0x128c001814b0116) (w 0xc544bb4003806a 0x1ba4045c38b0282 0x1b64372821b0d7a 0x11c457289a1051e))) (q (q (w 0x52e01a84a309b6 0x27044de85990921 0x21ac572829b03c2 0x131c3e483490752) (w 0x10f40a584c903ff 0xb720a5c003006a 0x1b940a682dd8d5a 0x53625184711342)) (q (w 0xd4e29686f70e0d 0x69c087811109f5 0x1c5c1a98a3f026e 0x53426487110e0e) (w 0xc01a84a30296 0x2a5c195875a8297 0x148436c87c31062 0x98c14d829d051e))))) (q (q (q (q (w 0x11c44358ae51342 0xd42d284db08e6 0x19020a6c14b0006 0x22b40a486a115c6) (w 0x1c1c54d86d50c3e 0x128c0a684c90e22 0x1ba20a6c14b0006 0x1d7454b82dd147e)) (q (w 0x128c23889a10dca 0xb74384870685bb 0xc01a84a3029a 0xa74354414d8296) (w 0x11d42388ae51342 0x190c572432b89b6 0x1324263861f0752 0x1c1a195c43d0656))) (q (q (w 0x53419582dd0e52 0xd425180030296 0x134c1c2864e8007 0x1bfa0a5c4610946) (w 0x17d418887c1147e 0x199c36c874d0c12 0x69c0348137029e 0x1b8a0a6c10b0356)) (q (w 0x52c0a686ab03a6 0x1b9426784c90946 0x131c1d48ae504c6 0xc01a843d099e) (w 0x69c0a7840a8297 0x2ae4358860114ca 0x1dc4269871903a6 0x1bf41888b250d12)))) (q (q (q (w 0xf540f342dd899e 0x24920f3c7b70e06 0x16bc0fe842b0a5e 0xc4418b893b0e5e) (w 0x203429682f886a7 0x124c0f383530e06 0x193c30c8a3f0716 0x1a0c32286590f02)) (q (w 0x2cba0f3c4d30c8e 0x1b8a17cc6ff0622 0xbe423081e7167e 0x118426986470d06) (w 0x1c0c532820686a7 0x53c430869d0cce 0x5340d581a700d2 0x13c4322414d8216))) (q (q (w 0x53458d83d509a2 0x23f4344414d8716 0x1c4c17c83d5040f 0x11841a9814d05f3) (w 0x1544251814b05ba 0xd426784c908c2 0xa5c3db414b8006 0x53626787050dfa)) (q (w 0x24f437f8af10d9d 0x193c32286190f02 0x534267855f09a6 0x128c572846104c6) (w 0x10f426784c70752 0x5360a58003006a 0x1b3a14bc2970d29 0xe2c0f388ad167e)))))) (q (q (q (q (q (w 0x79e26986450f02 0x1b5c1ea82071019 0x1e0a103c3110382 0x81c38186cf07aa) (w 0xa5c17c81e70716 0x1544251814b029a 0xc267803508c2 0x132421e81fe8297)) (q (w 0xb8c4e0414d899e 0x79c59081e083cf 0x21c087859083ff 0x4dc49881a70352) (w 0x81e3c08a3f09e2 0x22fc3b081ff0921 0x2cba0ffc4cf1262 0x1914103871316da))) (q (q (w 0x191c34186490fa6 0x1b9423081ff09a2 0xd2426484a3029a 0x10f400184cf098e) (w 0x17e20a6c14b006a 0x1b644fc874d14de 0x187c5728263051e 0x132423084a30656)) (q (w 0xc26784c70752 0x5340a58035087a 0x1b2c57886e883ff 0x118426986450f02) (w 0x1b4440842078946 0x192432387d30d06 0x1a8c1ea84d1052f 0x1b9423084a3040e)))) (q (q (q (w 0x13240a5814d03fe 0x41c01a8003099e 0xd241a584c68007 0x41e39184d4806b) (w 0x22920a5c3d700e6 0xa6c517414d8ada 0x81e31d8a3e83ff 0x22aa16ec1c10dd5)) (q (w 0xb7436542f985aa 0xcae1ff84e285bb 0x149c4a3835109cd 0x1ef432c87d30c36) (w 0x14b41ea86810d0e 0x28fa1a9c38b101a 0x28fa1c2c52d0b52 0x28ba205c80d0f16))) (q (q (w 0x22b220ac2e9105a 0x28ba215c1c1113a 0x194a248c1e10512 0xb9c45444c78b9a) (w 0x136e1c5886289a3 0x139e0e0887b1159 0xd3a27acb0f0dd5 0xb642dd44fb93b6)) (q (w 0x149e3c08ace85b3 0x1b8c35e81b30d95 0x14d63bd8aae8a5f 0x22c20a5c38b0295) (w 0x76c287456187ae 0x81e103819c8a1f 0x164631e873909b5 0x140a2d4c1eb1419))))) (q (q (q (q (w 0x20322e6c36303da 0x6fc2b045358a6a 0x10dc21e88948ac3 0x17e608e818c8beb) (w 0x180635d81c90d25 0x180230bc8351071 0x17d41b346018d22 0x1bca2fac003112a)) (q (w 0x18d6378861f8aea 0x18de4d08a831241 0x18f6487850b1521 0x17d2321c1370931) (w 0xe2c29445f5902a 0x8601081f08ca7 0x78232bc2e31299 0x5044bb414d829a))) (q (q (w 0x19ce3c289868cb7 0x19d612c8add04b9 0x1a1e0cd88651545 0x1e52344c071033d) (w 0xc642d646918722 0x1a5646f83bc8d27 0x229457e82cb0ae1 0x1a7602b818e8d33)) (q (w 0xbba31bc4bd0c6d 0x2d7451942ef8596 0x1c8449d469f8a16 0x2141e546a38e86) (w 0x1aa657284e28d4f 0x112621484490c65 0x147a319c07d0779 0x4e40ce451f93d2)))) (q (q (q (w 0x1ac6577819e8d5b 0x1ad657a83d50cd1 0xec00a81f9045d 0x674126824b01a2) (w 0xadc2f185fb033e 0x22ec11f8378802b 0x8be39f858c8077 0x186419d80150671)) (q (w 0x8fe3cb8344802b 0x92e0c7871b0269 0x1636097871b0199 0x124235cc0c1032d) (w 0x269a248c7a303ce 0x3dc09740918122 0x121419540f789be 0x1b0e55c880a8d77))) (q (q (w 0x63a362c00914f1 0xef2364c05702a2 0x1b461ea84d70f7e 0x1aba041c0830509) (w 0x1f641e646af836e 0x16462c888688da7 0x41a315c62b0775 0xfc401d410787ae)) (q (w 0x8ec12080cc8daf 0x1bde31d84988483 0x1a863508aab0da9 0x1b6236ac23703c1) (w 0x263c37146fd84c2 0x1c0642384e08dff 0x1d0a1b3c3670845 0xeea211c1490dee)))))))) (q (q (q (q (q (q (q (w 0x128c31784dd079e 0xe2c0ce82070bbe 0x1c163c482fe8e07 0x1a1e43686870df1) (w 0x66a383c0050da5 0xfd42a6444f889e 0x1c2e2628b028e13 0x11fa388c14f0f65)) (q (w 0xab2389ca531342 0x12a42694715937a 0x15861c585608e33 0xb3a05bc0b7160d) (w 0xb8c58642cf858e 0x166c17785a08e3f 0x1c8e171833c85df 0x8612e802104b1))) (q (q (w 0x135a394c4a91471 0x12ac24b473987aa 0x1cfe1408aba8e7b 0x12623abc2550795) (w 0x205426f47598716 0xf161d183c48eb7 0x1d761a087eb067d 0x1b8a39ec1410e79)) (q (w 0x1e340d347618f76 0x25e04b89d88ef7 0xcdc13b827d05b1 0xdd44ab42d98672) (w 0x17d21bac3c90796 0x138a3c1c89b08e6 0x23c424a47858906 0x19360d9864c8f17)))) (q (q (q (w 0x9fa3c8c7a51585 0x171444b47bb8616 0x33401f80668b8b 0x230c0ce40678196) (w 0x15023dfc06f07c6 0x171455745418c56 0x145628a83868b8b 0x4b409883831031)) (q (w 0xa0439288bc8707 0x2684464870c8c57 0x109e21c84268e1b 0x1f0e4988a7d0e2d) (w 0x23da2b0c4a90ac1 0x1e042ed813b089e 0x1f8e30886cb089f 0x16bc11984331249))) (q (q (w 0x5ec0bc8693062e 0x4ec22785d50d02 0x12c42bc857d0d96 0x217418c833903fa) (w 0x112a0bcc7e30dc6 0xf641de42338952 0x1b940b78aea862f 0x112e2d2887c8867)) (q (w 0xa341a1444f8dc2 0x1f3c41d848c8b4b 0x243c57e8379087e 0x274421876e887f) (w 0xf341d083ca891b 0x1a4e28c854e8bab 0x2a04fc6a7013d 0x1a9e5018a6513c2))))) (q (q (q (q (w 0x1f3e14c82e70689 0x1b0436781b10d35 0xfac3c246018c02 0x24611080908d83) (w 0x1eb2045c4b10115 0x3944eb46cf8696 0x27e002809e8f0b 0xf223d6c2750f7d)) (q (w 0x18f23dfc3f3011a 0x12a41a9463d83be 0x9c4392819c86a7 0x5540d3472580de) (w 0x1ebe3d786d88fc7 0x1c6c3ca47eb84c6 0x20164de875c8fdf 0xd740028a1313a1))) (q (q (w 0x20664f289df13d6 0x200e14188030681 0x1d9a07ac03f01e9 0x208e1ea87678a5a) (w 0x1ade58e86c70d6d 0x18ee24a863b0339 0x65a363c4a90dd5 0x5b60b9816d0082)) (q (w 0x5ce0f08a090685 0x143e0f782030a1d 0x20b64d9820f138d 0x1252142c2850db1) (w 0x5243ac45278a4e 0x1c00480a08eb3 0x20d61a186e29063 0x1afa334c6690339)))) (q (q (q (w 0x642421c3110632 0xc44446416d82da 0x1efc4fa8ac290a7 0x15223dfca2d07e6) (w 0x1d3a21ec43d0e36 0xa2c349454989a2 0x135c1e98ab28d27 0x207c1f643d389a6)) (q (w 0x172a1f6c3590cde 0x111409a45498a92 0x2bac1ff870c8b97 0x16bc30682fe8e1b) (w 0x297c40e8ac48c1b 0x10f449a481f9192 0x2a5434b485d8a16 0x4ba430c6ef0d7a))) (q (q (w 0x1afa099c1330592 0x2a5c37c813b1542 0xa6401880668d7f 0x19e2438afc8063) (w 0x18aa37cc9510d2d 0x2c04374462b837a 0x21a64e686e890c7 0x25a2436c4610e31)) (q (w 0x1ccc3ca83cb0096 0x1cce2d180028097 0xde2437c2e31451 0x1932438ca3b0756) (w 0x116a326c30f0ffa 0x1c1a3fec41908de 0x27413089af0052 0x9864d084e08053)))))) (q (q (q (q (q (w 0x189a383c6bb1029 0x4c01c84110826 0x285c1dc8a3f0926 0x4e1c587bd0f02) (w 0x1b8c34b81bd0d95 0x1a6c38986ae8073 0x6f4389868e8773 0x6920dec3b90372)) (q (w 0x521dcc0870212 0x1da2037c27100de 0x104628e85210702 0x2192209c2410651) (w 0x1fe228ec93b0e42 0xebc0c94521803e 0x2582122c063048a 0x2545b243af84e6))) (q (q (w 0xec4433468f800a 0x1d6a34dc4e315c2 0x3f416f46af8d76 0x1d442df86050aea) (w 0x34c15881d90bce 0x14ac51d8af281fb 0x268c37985ab0206 0x16ec16c85d30572)) (q (w 0x98c18885b30b6e 0x1d2a0ecc27704fa 0x26642f481f114ae 0x1a040ec81010dce) (w 0x181c12d86e50c22 0xbf4034807100da 0x85c10e80fd10ae 0x3e418887250db2)))) (q (q (q (w 0x96e13b827d04c6 0x1bac37485650e5d 0x1d2c38985a30bc2 0x5dc2f486bd1626) (w 0x3ec06786e70d56 0x1b405581d90202 0x674372806900d6 0x171c3088681117a)) (q (w 0xbfc30586070bae 0xb5407c831104b6 0xa9c2be81028157 0x16dc16d85ff0ba6) (w 0x34c15880fd0b7e 0x181c0ce82fd00da 0x184410e82190bb6 0xc440558339133e))) (q (q (w 0x14ac51b854a8157 0x142c15782b50b56 0x15f43a28af3054e 0x26642f489ae81fb) (w 0x15a207ec0fd0dce 0x10c4140853f0b0a 0x14b440685ab0aae 0x16fc2ff80fd0dde)) (q (w 0x1ac036821701a6 0xbfc17e86e500d2 0x1a0c3e988bd033a 0x184c30a85db0c0e) (w 0xc4439286d90c22 0x2ac377406b81f2 0x1ac49e83370502 0x18f43ed406b8622))))) (q (q (q (q (w 0x154458886350a16 0x10fc22385e480db 0x464010858309de 0x85c2c18a5705be) (w 0x2ae16a806d0c0a 0x16ac29284991501 0x36405586f30b12 0x17f403686f1054e)) (q (w 0xb542dd85e70dde 0xac4131827d0502 0xbf449e83370432 0x1f04341861105fe) (w 0x66c2ee85db0f0e 0xc4439286d900d6 0x1b63b9893a80d7 0x2ae1e7889b0f85))) (q (q (w 0x9d42a181fb0499 0x277c2a3875681fb 0x2662080c35d1296 0x277c4f28731004a) (w 0x5de2ea834e8207 0x16820ecc47309c5 0x22520fdc5191036 0x11cc41d83fd0832)) (q (w 0x96e5b488948433 0x2c210810f10e5 0x9f650980990126 0xa9e15588090585) (w 0x6520bbc35d02ed 0x213417742ab8592 0x8dc46d8674855f 0xd7412b86d2846f)))) (q (q (q (w 0x8dc3ae42b193be 0x142c46c82e30cea 0x141c13d42378686 0xad650c800a84f7) (w 0x208215cc8e51572 0x2a4a161c4df10b2 0x2644ec42d9890e 0x294c40a847e85b7)) (q (w 0x12ec573881485bf 0x1aa427043fd95be 0x61e0c381348863 0x17b221fc9e11569) (w 0x1e24356447f82a2 0xdd427144999652 0xf3402886d286eb 0x14662858abe8a0f))) (q (q (w 0x153c12f8a6d0795 0x142c1e084fc8a7f 0x80c280454786f2 0x6dc344454f841e) (w 0x16163e28a168ad3 0x93c159826f0001 0x1e1c2fb83010e9a 0x68456885dd0bbe)) (q (w 0x50c2db40018436 0x7a400085ef028a 0x1ac43a0826f04d2 0x3d40d440018436) (w 0x153430c8ad681eb 0x50424b852b0c82 0x50e18884b10cfe 0x137451e841904b5))))))) (q (q (q (q (q (q (w 0xd2c1f641458c52 0x93e3cc88148343 0x9a618882f91275 0x1a22127c24f0005) (w 0x2d1a137c0710d2a 0x129c3d842b38752 0x52c36c42f9894a 0x1a5c37286eb0dd2)) (q (w 0x130c41d8aea8297 0x16d400f80a287db 0x1e4a24bc1a70352 0x153656a8847090e) (w 0x142c4b2871f09d9 0x16ce1f883c88b47 0x16ee42281710351 0x1b9a2dfc1ab0b6a))) (q (q (w 0xc570444b8896 0x171e23a8ac30d5e 0x1b820a6c03b0299 0x1ba444786bd0116) (w 0x175e14684888ba7 0x16122dec5bd0de9 0x23e22b4c56900e2 0xbf22c2c23d0476)) (q (w 0x1d9a17ec1490622 0x12c437445e7836a 0x1af437089e10fae 0x207c0b1800b0dde) (w 0x1a5c09b8111053a 0x1b2c0d488450356 0x2b522f6c7470dd6 0x1bc22fec4730cae)))) (q (q (q (w 0x158c378456d8ada 0x13b62a884ec8ac7 0x1bc22aec55d0de1 0x108437844198832) (w 0x15ae2b586f08843 0x24122ffc5511049 0x234437846058aa2 0xdee2a8837a8c2b)) (q (w 0x299a314c551123d 0x154448346358aa2 0x12762a8849c8c7b 0x260a32bc5510d65) (w 0x154417d46758aa2 0x148e2a8852285f7 0xd7a354c6cf0de1 0xc378435f8aa2))) (q (q (w 0x1abe3ff86f08007 0xd9a34cc5510d31 0x2b4c37843678aa2 0x15c62a885708d63) (w 0x259a359c71f0de1 0x154421346cf8aa2 0x1c7e39986f0884f 0x1bc2397c55110b9)) (q (w 0x864378427d84fa 0x1cc63fe86f08433 0x18da074c55101d1 0x51437846378aa2) (w 0x93e12786f0828b 0x1bc2159c5510565 0x53437845518b8e 0x171e3838ae0829b))))) (q (q (q (q (w 0x1f7232ec65d0a51 0xdb430d46f183b6 0x191444287bd0026 0x1ba437784d50a5a) (w 0x4e2bd86eb0dca 0x12c418a8acb05fd 0x19cc310461b8282 0x19ce49988a48c43)) (q (w 0xa3c52789c30fb5 0x3bc0ca4707800a 0x27bc128851881df 0x14dc399c61f0a33) (w 0x8e41138b1109da 0x1d364b2861e8e83 0x14dc1128b1109da 0x8a23a0c2390e82))) (q (q (w 0x14dc58884ed0e66 0x29a4399c2390e82 0x1d4620787588e83 0x1d5e3dc845f0d96) (w 0x231c24984dd0d8d 0x11842ca4493881e 0x124c2b184590aca 0xa9c32f863f0eae)) (q (w 0x22c1c586bd0a52 0x288437086e50e8e 0x29b427b80091456 0x14ac2828545149e) (w 0x14dc42f8227042e 0x28841158043009a 0x1ccc11c85390756 0x1b8a153c67b0e82)))) (q (q (q (w 0x98c14786e10eaa 0x89c30882a70fb6 0x1ccc11c85371442 0x124e32986e4854f) (w 0x85c29582a70cb2 0x1d82153c74b0e82 0x1a042d583090622 0x1b842c484930cb2)) (q (w 0x288411382170a56 0xa9c16a82390a6e 0x1ccc51586e90e66 0xb3c15542a78de6) (w 0x1b32155c50b121e 0x1bac131869703aa 0x1e0c3718a711362 0xaac38381f11616))) (q (q (w 0x85c372808b0d7a 0x10c026800510be 0x15b41a4822b0092 0x28841138693146a) (w 0x14dc15385390756 0x288437087330472 0x1ccc51586e90e66 0x8ac5888a208087)) (q (w 0x10c29c83e712a6 0xbec51042a78472 0x13b415382b10a32 0x8ac11485a71442) (w 0x8e429c83e712a6 0x10e11c85370086 0x2c42114c3d51101 0x2c11cc45f06c6)))))) (q (q (q (q (q (w 0x132424e816502c2 0xa9e239861e82c3 0xa9c0b082390f19 0x1b9a0b0c49d08b6) (w 0x5860b082398afa 0x15543c088f71415 0x12dc4fe890d0c8a 0x1adc35e84610632)) (q (w 0x1bac3f486cb08f6 0x2c42155c61f08e6 0xac618c84b7118a 0x9742d3806910d1) (w 0x21bc0f0821f0506 0x2c4432786570bc6 0x118415586e313fa 0x1b2c23d86b70d7a))) (q (q (w 0x187c23986eb0fd2 0x154c26d86e48507 0x2c4427689011032 0x168c32842ab9416) (w 0x1bbc15888710dc6 0x71c58889330506 0x11ec35584730dd6 0x196434182ab0d7a)) (q (w 0x12dc4fe86450c8e 0x11cc35586eb038e 0x1af4230847b08da 0x216434b42838506) (w 0xa0c30f42ab8386 0x191c53a86ee8507 0x12dc30f89fd0562 0x1af41878461039a)))) (q (q (q (w 0x1baa158c2830dc2 0x2cb2158c2b1054e 0x2a344fe42cf8692 0xa0c3708461062a) (w 0x1af415386eb038e 0x21c414789648507 0xa9c14186ee854f 0x1b8c30f893309da)) (q (w 0x187a141cb110562 0xa0c35582a788f6 0x1aac35386968507 0x6d40e381cb0d96) (w 0xa0e14182388563 0x15d437984730471 0xd3c1d682cc85f7 0x16d405b89c88757))) (q (q (w 0xeac1a6846b0882 0x212c27081a9034e 0x8e20aac155097a 0x173400542a7854e) (w 0xb440cb84ed00ba 0x22f43724441937e 0xe9c1d681370f2a 0x1bba0c8c1970322)) (q (w 0x644164890f0e7e 0x1a5c03786d90882 0x1be43786e30bc6 0x56c0cd88cf0015) (w 0x1bc0308193026e 0x2c4414189bf0d9e 0x19243e9864f0bc6 0x1ba430f89330e32))))) (q (q (q (q (w 0xbec37584610b4e 0x1e54055801280df 0xecc1d680611176 0xa0c03788f9074e) (w 0x11b44998b110952 0x15f437381bb0c3e 0x1bac2d386e90d56 0x2314543406f85f6)) (q (w 0xc2418f85af0dc6 0x1a0c30f8b110952 0x4a0c8c7190c8e 0x1e5437786e507aa) (w 0x1bc38d83a30e5e 0x187c49984770322 0x15f437384a91622 0x1ba415386ab0376))) (q (q (w 0x1bac14184610b4e 0x117a009c6cb05f6 0x20dc07c840f003a 0x1d0c43282f300d2) (w 0xe8c1d886e90f2a 0x1e0423d89330982 0x193c32286e70bc6 0xa0c23084d30afa)) (q (w 0x1b8436582fb0dd6 0x1be38d84a30026 0x7043558a590dc5 0x1bc58841918376) (w 0x254401680cc80df 0x1a5c0c58325128a 0x6fc0c886ab0dc6 0xa0c03781bb0382)))) (q (q (q (w 0x1c6c36582fb0dd6 0x25141a0406f8c3e 0x74c3718b210317 0xa9e45f87968383) (w 0x69406380571015 0xece4a883408747 0x29943c6444185c2 0xaac3d286aa88ef)) (q (w 0x1d1a155c6bd107e 0x1e3c244812b11fe 0x77c14989370482 0x72c34b81c70d56) (w 0x4ae35e81b50d96 0x4ac3cb87f30685 0x6ac3da80e701ba 0x2994405800b034e))) (q (q (w 0x72c34b81c70d56 0x1af437581b50d96 0x25442be86b081bb 0x31c37387470246) (w 0x1643b581ab0192 0x6d436580dd0102 0x71c35581cb0d2e 0x16635e82ab0dd6)) (q (w 0x1b640d481630ba5 0x299421f828d017a 0x2d5c0a0884e81bb 0xd0c1a087470f56) (w 0x1ba425b80dd0912 0x6d43658a65087e 0x71c35581cb0d2e 0xfa41fd86e50d7a)))))))))) (q (q (q (q (q (w 0x1bac0e5869700b2 0x16635e834d0556 0x1b8406ec1410ebd 0x1b6419f898101cf) (w 0xa4c14c828d0f2e 0x10fc37486bd053a 0x2040b8412b94ca 0x1dac23c86af0eda)) (q (w 0x187c3a387451302 0x4ac24489b90682 0x2994375843f096e 0x4ae02c86bd15c2) (w 0x137c161846b0e8d 0x1aac0e386eb0e02 0x1baa095c6bd0256 0x70c0e586ab15b6))) (q (q (w 0x16435e812b0d2e 0x1bac570869680b3 0x6bc0da81b10d56 0x16635e80590d96) (w 0x16437582b10991 0x2af43a3412b8d7a 0x30c3cb813482e3 0x23fc0b840c38526)) (q (w 0x219c1a784370886 0x1e9441f41b58d76 0x6d60958059036a 0xa3422580e70db1) (w 0xc37484a3053a 0x12ec3df883f05f6 0x39e35e812b00b2 0x21040738a2f0a99)))) (q (q (q (w 0x20fc3df82fb0006 0x1641a684bb0762 0x102a073c1b50256 0x1bbc37086e90282) (w 0x100c4c088150dca 0x2ba451783ff07e6 0x39c09580590946 0x71e35e83410612)) (q (w 0x22cc2ba824f0e8d 0x39c0958059099a 0xc20e5c1c70de6 0xc640a84b907fe) (w 0xbd401887bf0395 0xd0c41981c705ee 0x39c0da812b00b2 0x22cc05e85ec8063))) (q (q (w 0x6642678059099a 0x1b6407380a90256 0x28aa054c031051a 0x2a40e3c6f30aea) (w 0x205400285ba8153 0x21bc1ff80bd16ce 0x25440548ae90bfa 0x1640da80e70062)) (q (w 0x2ec4d440318256 0x138c3e5837f0066 0xce16c848705d6 0x1aac019876b0e8d) (w 0x4ac01886970386 0x138a054c6bd00b2 0x1a5c0e186ab0f4a 0x39e35e812b0062))))) (q (q (w 0x70c35580330e8d 0x16409580310d2e 0x3dc3b640338d7a 0xb8401984470216) (w 0x1c6c54980bb0f96 0x70c35580a901ce 0x1af402c80310d2e 0xbac30f40318256)) (q (w 0x211c22280c30686 0xce23a855109c6 0xcc423844302e1 0x6bc35581b10d2e) (w 0x1af4095805909c6 0x1aac3d280310d96 0x1af401886cb035e 0x318256)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943791104777865231832123668818935814),(1,995415378846400626),(9,119309562265715),(10,130868618266211813188427790),(13,109962371203209),(14,7674741834561635860620),(16,1035924683063902376),(17,118761685377159),(20,8486484172436359430303),(24,12953288737),(26,123160135155913),(28,105563720646689),(29,1121528813870252205),(33,1941675),(37,8523368657784785199302),(45,7121222421509420777611),(50,66498447197157976588845200),(51,9187564043226247004313),(53,2398342459554523201553),(54,1589806406549569568),(55,121510598787187),(63,23575750664013640577925126),(65,842269349196734603),(68,1040445877024596103),(69,409871000759779357),(72,1085463729074856075),(75,118209245339783),(79,7674777888649368551563),(82,927837191354318991),(83,517963990497189917),(85,75264487699076176057335889),(91,65591937160266257146192015),(93,114910240563337),(107,777460801270952862130324717608),(110,72541304975409945319432221),(116,116010557792371),(119,66497856869814173953056908),(122,465519862299957406928664150155),(126,61151790221315500427210358911792193550),(127,117658348617751),(128,8892371099301170503857),(129,8523413693780991525032),(131,29319845682389374684241934),(134,118207768879242),(153,972877035583225992),(161,596749966435813976744113995805),(162,72846267147486191104483442),(165,67707889606672561562419232),(166,75264524642104469267742834),(170,8302021240795375575192),(171,7121285483450149871763),(176,995382939226390643),(177,102815008776326),(182,544759510679549846363074363538),(183,123709286916303),(185,7121280980950436929708),(187,8523364152535823220878),(188,7084261343079210156061),(192,8080597228530393317516),(195,66801121355896757796577416),(197,106114684616861),(200,1121499667818094623),(208,1085485721589457035),(222,72846082531392026856136735),(224,75262126232069474487640089),(227,2031835),(235,282281158963813853720190779439),(236,136904298914000),(242,31131758528153741401669642),(243,136902151151773),(251,710612040699212945765163065358),(253,1121528812863619241),(255,136905372475561),(256,36271648864101102483046444),(259,27808651514359850985537550),(265,1080969473349263407),(268,616566985831266860341619441778),(276,34155733468823776722993184),(279,36574175444396339576037408),(281,3579078225698459222047),(282,837765749099577482),(283,9187564044323611082927),(284,1753203),(287,869298093988085913),(289,132506721984685),(290,61964385023750113577902234),(292,4169401045560301314080),(293,517514552801962505459857457288),(298,11879637135),(301,8486475169637500330190),(304,123709018407069),(308,940931153109909556066077073440),(311,6775032974612055878588697816588305),(317,2454451368228132777430305919533073),(318,69823472938063306794721394),(319,1842034374364004401),(321,14563901555),(322,842268247806033966),(331,1589876778917920848),(336,8855301948225745174700),(339,869296443445420177),(342,6936818043812565958802),(343,616564264862611905650470617239),(345,75264487703576477149823091),(346,968361341596287110),(348,118208171581585),(349,940870701837821535947617566792),(350,128150416794022560659816468),(352,106115355795602),(358,66498742214450520209424524),(359,1117015867454496920),(365,118211392823431),(366,123155906043937),(367,132506252435609),(370,136901614207129),(374,1121523315305160857),(375,9187523502581048737944),(377,12765561280206010277919),(380,1747449987975569480),(381,15101272179),(382,11584965141593776865311),(395,12322933991431280402446),(405,123709555286161),(406,118761685573767),(407,8892199940523017183388),(409,27808651527885493341773846),(410,1441257437834641440),(419,216059672625224),(425,8522904722144127213628),(431,8043748803866770071667),(435,569518312498392242719450267763),(441,87421510361134),(442,1013431426153570446),(444,1121528813870252208),(445,136903225057395),(449,8154379716068944035988),(450,4280153582442151272474),(455,136904834941030),(465,515031116937019153477515985032),(466,72846304009446391815987376),(469,544757698065646726459652522136),(471,279805884528870633537433624608),(473,106115490021521),(476,716157013416091783),(482,995409880751382726),(489,15054128484548048707616),(496,240185758052290522645981888529),(502,1121528813467705501),(503,116562259992721),(509,132505379938449),(510,136905372737755),(512,1414163272303001647),(516,1080987069898670224),(517,4169378541857157906458),(520,9150634525732053311656),(521,62871227020967617787732104),(522,136903694753961),(524,118211795902578),(526,120410953375858),(528,118211661160562),(529,27506087995559712257204238),(531,1103501769634365555),(533,240188176272882659873069162527),(535,9187564043225576104141),(536,132506252345520),(537,1121520016501743694),(542,1085495068377948360),(544,869298094591910033),(548,4206258514807447158802),(551,712762),(564,36271058496239748084465688),(571,716158662817816721),(572,119311441690777),(575,96217939026059),(576,136903761952921),(580,136902151110809),(582,113811198828691),(583,9150598488137800417432),(584,136902151102621),(587,64685132191654785854931088),(588,2176940998273362272270),(589,8302021240249109840075),(607,121510733349021),(611,2957581),(613,34156139337730741036646417),(616,106114617516185),(620,72543814313632103021019278),(627,240188176272918688670088126495),(630,1859699),(632,15237726727808483983439),(633,1121523315305357481),(634,1008911880251736097),(637,69823804979456633365446790),(643,981898531509198990),(644,9187311814154826997899),(646,132506655072457),(647,1085494515467608198),(648,1121523315976626377),(650,69823436013043914066174088),(651,9150593972435692249120),(652,9187564043226314039467),(654,27505460738705562454450198),(655,8855486620552029077654),(656,114363102060679),(657,74962256293718162583183475),(659,279803768724232379098615513114),(663,105563720744993),(666,4169378527562231570464),(670,6936682921528617214091),(671,8892267506061763010702),(672,34156139261164601313984526),(675,75264524642109966758838415),(676,8264929567876005888033),(679,127006882013353),(684,114860719424482289627127837),(685,118211594018951),(686,16443531378),(687,123158188507169),(688,436899196935856145),(689,1099002567986659442),(691,1711434386102509621),(692,27506014231086021923225617),(693,136905641074802),(696,134704335847539),(704,1751966233396035670),(706,66498742309037108775592088),(710,547222695745580433061920735368),(712,4169405563454921891869),(713,1020099166546597742856454406176),(721,9187564043224099496110),(722,106115221545105),(724,1121523314097250473),(728,126034796753831389603258394),(729,1085491219147604110),(730,117657945956491),(731,216055242899462),(732,91819892392071),(734,72543592885140976684990528),(735,65894353213217790045126798),(736,224851335921670),(737,4206114382025037512722),(738,279807093454649707523289243680),(739,123709756219537),(740,3547451),(741,8154433775209471484040),(742,1040455773166362759),(743,7121258451406152687760),(744,3547409),(746,113813212414094),(747,1121502421832638609),(748,3547421),(749,3383583),(752,1121530462063755417),(753,3547423),(754,1765477032278147158),(755,4169401053806638391325),(756,1040449725315334286),(757,1837534626316075094),(760,1121523315976298665),(761,19647258394225192691089440),(762,69521536658088626178605256),(763,3481903),(764,56826339524344657906688140),(765,3547439),(767,1121523865061326963),(768,864778000343892001),(769,3219811),(770,8043753311868605218931),(771,3383611),(772,2213875027614594449422),(774,3984911084076289835034),(775,1013428677374484683),(778,9187564043226247241842),(779,74962256122560483270262928),(780,3547457),(781,14021083914119762370589),(782,123709756735695),(783,2031731),(784,3394610782212584783901),(785,224306009833544),(787,30830781564451929039388678),(788,981902930294153331),(789,34155069282443883503108113),(791,3481935),(793,12322785372643577421855),(794,9187519000082476769395),(795,8523409193480435769459),(796,1085497268139204777),(797,27808651527870649867649038),(798,1121523865396904051),(801,1558330689328922698),(805,3023201),(806,19647221536763092773609498),(808,132504104632497),(810,36271648864107700828045351),(811,1121523313761656947),(813,27808651491857247890653213),(814,190772515782698),(816,24181431311140196295327758),(819,96217938935951),(820,29319698112917294823981070),(821,120407194837134),(823,132505379938511),(824,106115489980561),(825,9187577559523090161868),(826,134704738500723),(827,8523377664984039940300),(828,981899081869263046),(830,1121528812595175628),(831,486438792501616669),(833,3416445),(834,27808651491856696322809878),(835,86446239720617418101612566),(836,10551893412126692392977),(838,12987016787981838319633),(839,1035941726299480203),(840,8523382168583667310797),(842,100953275899579284265820174),(844,9187564043225643245683),(845,1013424275636494477),(846,8117274542246028517515),(847,1121528813870080169),(848,4543650983795260045979859840000032),(849,27505460738705562454450190),(850,9150593986736121405472),(852,75264487744117670493724786),(854,10551803340134145040398),(855,972895727683526770),(857,1121523863517569138),(858,279803768576604364068803043350),(860,66498631664601462463430801),(863,8043618172539943247899),(864,136904298848457),(865,716158662683582609),(866,96768768565387),(868,8117283551094550700171),(871,981904029939548275),(872,34155733468823776454246414),(873,981898531508961418),(874,103915929821352),(875,9187564043226247192749),(877,12322934001327489499206),(878,8264925050529462878257),(879,1855589156932780112),(888,132503567728809),(891,1292583126337929242),(892,106114953125904),(894,93469629595694),(895,136352327991353),(896,123709823811729),(897,557138303030343537060007329806),(898,1292566082363932698),(900,1085497266461343889),(901,8301958157414907936913),(902,136904298438801),(903,995412625906122888),(904,87421711753363),(905,132506251927705),(906,477901681577526655508297228434),(908,1585320401255989280),(909,14832836817),(910,113813011112078),(911,121510464962674),(912,2629919),(913,1121502422705283248),(914,19647258389713345988214801),(915,1292568830941724704),(916,12987016787981838704672),(917,1855518784631537696),(918,83022926962826),(920,968391028141899890),(922,1121523864993988761),(923,977397681265098894),(924,12987016787981637378080),(925,954876934080757899),(926,12765583798203610259485),(929,10551947470165694996494),(930,2031703),(931,2031830),(932,1884281),(933,2031846),(934,1085494518957326451),(935,1008911880251637793),(936,12766097208561466040351),(937,936862535705477259),(940,12765556771658379255839),(942,106115490021547),(945,123709018415257),(946,842269349062525062),(948,132506252411087),(951,113811198828698),(952,3514721),(954,1445708812874547232),(955,132506252411081),(956,1292586425543950368),(957,87421711728774),(958,120407060603014),(959,102814874558598),(960,3383643),(961,75264118786712700137881800),(962,8117553794013985955987),(963,3416379),(965,104580053358461655569883162),(966,87421711769734),(968,123708950913169),(970,1040449725382910154),(971,106115288629401),(973,19647258394225192422604814),(974,932332544308994191),(975,123709823770777),(976,7121253956603356496011),(977,106114617548957),(978,15101272217),(979,113810125045899),(980,113812004135051),(982,279807093454505574191325200401),(983,932341891298746414),(985,87421510426771),(987,29319808829428677921341472),(989,15089945594790528114737),(990,3383631),(991,8302016731698190057617),(992,3416411),(993,1080987069696835665),(995,24181431293125797785845777),(996,132504104575133),(998,123708951339206),(999,869298093518168209),(1000,72543814295617704243101838),(1001,3481969),(1002,1080987070167130256),(1004,8043712772873949134986),(1005,132506721845420),(1007,136352328261805),(1008,7084382987553988771984),(1009,120407194837142),(1010,968361341193633926),(1011,118208171532426),(1012,118210050777247),(1013,932338592024764462),(1014,1918659564040838266886),(1015,8523391176882903441610),(1016,1360119526213337102),(1018,19647258394225192691040270),(1019,508957340796944432),(1021,1085463728873529489),(1024,113810125037703),(1025,106114617548942),(1026,869298093652418713),(1027,29319808829425378581012497),(1029,87421443301514),(1030,208914793332796),(1031,1013428127551529110),(1032,202317723467824),(1033,1040449725315760270),(1034,123709890977992),(1035,864776894657568827),(1036,8523413693781327339694),(1038,123709622509772),(1039,123709487816849),(1040,136904298930380),(1041,4169401053256882585629),(1043,136904768684149),(1044,106696891032379381192032336),(1045,9187577558973267247304),(1046,1040455770481967273),(1047,932356186829086879),(1048,927828394523099279),(1049,12953493680),(1050,12349472832),(1051,113259361591311),(1052,1116998823077904536),(1053,132506252378321),(1054,87421510361227),(1055,15101264077),(1057,102265050898493),(1059,123709286916241),(1060,12953518253),(1061,15101296841),(1062,119310837670039),(1064,95667175546895),(1065,3984911086825068953632),(1066,792727003308638254),(1068,123709823754385),(1069,127007620407462),(1072,8855139796093399326751),(1073,119859249930267),(1074,10551947470165694996502),(1075,123709622419609),(1077,132506722214096),(1078,1585386372356333600),(1079,136902151200949),(1080,1121528813870227632),(1081,1040449725517127830),(1082,1558298803491651610),(1083,114363102093451),(1087,1040455772025503878),(1089,29319698112917294823981078),(1090,34156139369260889183739936),(1091,12987052816778052313120),(1092,106115221495953),(1093,106115422945437),(1095,12482633771),(1096,8486479672687237652682),(1097,990879339733221515),(1100,75264635363109005894017224),(1101,1121520017039089872),(1103,1121523315976634537),(1105,8560329705974532849870),(1106,1121530463808970968),(1113,15101239504),(1114,1085495066498597032),(1115,1040450275608510671),(1116,103916265373864),(1118,10551893412126692425745),(1120,72542411834091516509683744),(1123,119861331779735),(1126,1121528813870358736),(1131,522467590057451549),(1133,1121528813870096557),(1136,716152614832693382),(1137,87420973490319),(1138,118208171483271),(1139,869298643475431581),(1140,869298643810885777),(1141,8855306451275415355536),(1142,202317723664464),(1143,75264524642109967228846280),(1145,136903694131257),(1146,34155991687204313848217632),(1148,66498742345067553988214924),(1149,136904768495797),(1152,208914994831452),(1156,1085495067505336465),(1157,116009685147786),(1159,1121530463808970936),(1160,1085463728873414798),(1161,127008761258150),(1162,1040450275608019079),(1163,29319845686869884500394006),(1164,132506252443860),(1165,1044962122310992040),(1166,132506252443863),(1172,136904768422005),(1173,1040450275608092807),(1174,1121523315238314134),(1177,136903762043084),(1180,1121523865061171353),(1181,1441187618846343200),(1182,1441187618846277664),(1183,12322861933837510909966),(1184,43524908584347951105007663),(1185,616566985867583820107105132576),(1186,106115557032093),(1187,1657386792259428431),(1188,113810125045905),(1189,1044962122311327951),(1191,113809252556943),(1192,106114953126033),(1194,113808983597131),(1195,121510599155912),(1196,1117015867454570701),(1197,111611101692043),(1198,113812742332555),(1199,121510196502728),(1200,34155991763778153507848224),(1201,1040445326933483655),(1202,1121528813870399662),(1205,1040449725315375251),(1206,1040450275608486038),(1207,134702590951592),(1208,34155991763780352463994912),(1209,34155991763778151293124625),(1210,986402131471908998),(1212,1121528813870399686),(1213,1121520016837714127),(1214,1121523865262686420),(1218,1117024664621359281),(1220,693632412302975005),(1221,96768164479022),(1222,16644694215),(1224,29319808793399880902377504),(1226,65894168840374084862853258),(1228,968387729405624455),(1229,4169324484366635892753),(1230,19647258443765338347929626),(1232,123709890822301),(1234,113809185431598),(1235,1085463729074946190),(1237,932356186829086859),(1238,981904030141407378),(1239,1035924132972314758),(1242,102815008792718),(1243,279803768576604378913216659487),(1244,106114684625049),(1245,106114214731921),(1246,106115020071065),(1248,106115221594269),(1253,1414180314733207581),(1255,10403111055),(1256,972895730300936330),(1257,6862977008377401524359),(1258,837765749099683982),(1260,118208171458695),(1262,118210050646163),(1263,1040455773166624934),(1265,1040449725651321031),(1266,8523413693780991524998),(1267,1044962121573064870),(1269,127008760782983),(1271,1121528813870399654),(1272,1013431426220679325),(1273,87421241958547),(1275,1121520017039106255),(1277,102815008792726),(1280,96217938993287),(1283,8523413693231168536710),(1284,102266997956777),(1287,1085495068646342832),(1289,8523373161384681005198),(1290,8486335536606225973407),(1292,118208171581587),(1293,1013422628717961364),(1294,7932816108707785031814),(1295,968383331963191431),(1296,1532018),(1297,1013429777423040668),(1298,6936818043812565958807),(1301,1794162),(1302,123709689503900),(1303,136902151110825),(1308,12987016787981905813536),(1309,1121528814205984944),(1310,1085491220020134100),(1311,1558296054712623130),(1312,1103505618395398300),(1313,131957033476281),(1314,65894353330339971014918343),(1315,1013423729169260689),(1316,132506654875817),(1317,1080981022584717456),(1319,96768768655499),(1323,136905372336297),(1325,131955220553809),(1326,1013430877001801935),(1327,123709488234700),(1328,68009899714159784504950952),(1329,113260301246479),(1332,933978),(1333,106114684649640),(1337,486438792837160989),(1339,4169401060405050572832),(1341,87421711663243),(1343,96217938968721),(1345,1013431426757615773),(1346,1121502422705234089),(1348,79172421296209),(1349,15089576277628300705802),(1351,136903225057464),(1358,27808651514374694459662358),(1359,6862981525173181726858),(1362,1504315531346968590),(1364,225322920576877649162462814222),(1365,27505239328232134236430353),(1367,11806425149670160719904),(1368,282281159923130113945403392031),(1371,932341891634380939),(1374,1121530462734917785),(1379,123709554925713),(1380,123705595469969),(1386,123709555376273),(1387,1441249191900184608),(1388,29319808793396580555415574),(1392,123709823328401),(1397,136904298856605),(1398,132506252443793),(1402,10551893420373096783894),(1403,3172948079714691530758),(1405,3357663223379967320078),(1406,1121528813870317752),(1410,8117526745474831425676),(1412,7969952807728763314312),(1413,1884374),(1416,1884275),(1427,869295894763380881),(1432,113810125070475),(1435,123709018439833),(1437,118207567044691),(1438,1085491219214639249),(1440,1085484072322023622),(1441,9187491979034602627275),(1442,96768432914478),(1445,7600896307071447212064),(1447,508950192561971217),(1450,1013430327178821832),(1457,123709555277981),(1463,6862837375894070763552),(1464,968387730009702535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c25182630fed 0x138c20186ef15c2 0x71435583190f4a 0x73437581c90d2e) (w 0xce35e80310dc6 0x20406280411079 0x288c570870f1016 0x71435585c70f4a)) (q (w 0x72434b81b30d96 0xc437181cd0dd6 0x6aa019c0330d7a 0xcc01680bb0242) (w 0x71435587a509c6 0x72434b81b30d96 0xc437181cd0dd6 0x11141c140338d7a))) (q (q (w 0x4dc2054041869a 0x100c05d86ef1312 0x2b8425183191166 0x171c3df86e50dd2) (w 0x73437581b30d96 0x1aac0e48697005a 0x1af401886e3038a 0x1643d28a2280b3)) (q (w 0x1a5c0e686eb0b8e 0x1b8c0e286ab0392 0x4b202cc6bd0062 0x21c405800b13e6) (w 0x1a5c0e286ab0102 0x1b8c0d986cb0392 0x16401986bd0062 0x1c6c2e588468153)))) (q (q (q (w 0x2ec34d80c68177 0x2b8401980590152 0x72437586ab0d2e 0xc437181cd038a) (w 0x61c27240318d7a 0x26f44a8403390ce 0x202c16e86e300b3 0x157a054c031025a)) (q (w 0x3c40be89510746 0x18402b80330152 0x2a601880c70196 0x2c37183b905b9) (w 0x6140be80ed068a 0x20d205dc03100ae 0x2ec096880b05ba 0x306060803100ae))) (q (q (w 0x3044338b09108d 0x202a060c031075a 0x23a437182dd0d92 0x4d4096871b0d72) (w 0x11dc0d440c38062 0x3c44a886e305ba 0x3040628ac90186 0x2512054c0310152)) (q (w 0x1b8c061c3451376 0x2f407688e305ba 0x2f60188ac90152 0x2f412589cf0259) (w 0x2f605480310182 0x632060c70b10cd 0x32e01880cd11d2 0x1b8c06580b50185))))) (q (q (q (q (w 0x2c07080c105ba 0x4d405e80311016 0x2d6054812d003e 0x45c0c7806f0e3d) (w 0x20402b8085008e 0x4b400f80b50012 0x2d60548031026a 0x1b8c060cac905b9)) (q (w 0x2ea061c03112a2 0xc406680610066 0x30a019c0b5017a 0x238c019803101e2) (w 0xc405480b501da 0x25142c681968067 0xc417082e712a2 0xa82054c129024a))) (q (q (w 0x2d606280c707f6 0x29fc05a8a1911c5 0x2a437187df05ba 0x11bc23d847900c2) (w 0xcc092803108ea 0x2dc16384128177 0x27ec0a781a5031a 0x30405bc129024a)) (q (w 0x2f637180330062 0x65c061c20b1171 0x211c26287df019a 0x32e1a680310e1a) (w 0x2d438d823b0d71 0x29fc47180c5018e 0xd3405e80cb05ba 0xcc09481250062)))) (q (q (q (w 0x238c0d540bd8dc6 0x2f443382dd016e 0x1b8c01981250062 0x1842408746816f) (w 0x2de05d8031016e 0x2dc3cb805f0151 0x2a054c0330062 0x4bc076817d0772)) (q (w 0xc402b80a91016 0x17c3cb86e30182 0x31202bc0330062 0xca4105815b0e5a) (w 0x65c07082c703c2 0x1c3426187df031e 0x1b0c16e40b78062 0x15c0188331016e))) (q (q (w 0x63205bc033023a 0x25444a280c5139e 0x47401882e105ce 0x1f7c06180cc8177) (w 0x3843868847031a 0xc4405800b05ba 0x2ec37180b7023a 0x1c7a05ec03300ae)) (q (w 0x45c0c7870d0c3e 0x204042804705ba 0xc400f80bd0012 0x15c05d86e3023a) (w 0x8ec05a40818066 0x4243c6847f031a 0x31c42382dd1016 0x1b8c05b8081018a)))))) (q (q (q (q (q (w 0xcc018811d0176 0x6ac16e408180ae 0x3cc02b80c7108e 0xc40548081025e) (w 0xbc410580cc816b 0x238c16e870d108e 0x15c0198331016a 0x4bc07680f30266)) (q (w 0x15e01880a90102 0x15c37182a70065 0xc0c740338062 0xb744718a2b01da) (w 0xc44a285750dc6 0x2c024824480af 0x63407980ed069e 0x15c4ac40818062))) (q (q (w 0x4c40c780578706 0x238c08280ed011a 0x251437182f105ba 0x1bcc01881df0102) (w 0x41402b81308103 0x1b8c16e88e3011a 0x6340c782c7064a 0xc404081e101e2)) (q (w 0xa9c1a240578de6 0x1e3416e86e3128a 0xac017803100ae 0xcc05980b9005a) (w 0x238c3c687b280af 0x15c24486e305ba 0xcc05c802b0062 0xc202bc0311592)))) (q (q (q (w 0x1e340d440819592 0x251437182dd0153 0xcc016802b0062 0x202a016c08100ae) (w 0x1e340d2811b0a7a 0x15c019802b0062 0x48419f402b805a 0x20401582dd0dc6)) (q (w 0x4c2059c033005a 0xb74371806f054e 0xc405980810056 0x4c4020848a80df) (w 0x16406440418882 0x104001873107de 0x1b2c0c8805700de 0xb74371802d0dd6))) (q (q (w 0xc425f80810056 0xbe0598033005e 0x18402f87970705 0xb743718031005e) (w 0xbe05980810056 0x3c409389510689 0x2fc11f40418062 0x104017819700be)) (q (w 0xb401582dd0dc6 0xae01880330102 0x224c106880b0259 0x2d3c372402d9372) (w 0x1bac389879f0dde 0x1b6401686cb037e 0xcfc370894509a2 0xac34b80311116))))) (q (q (q (q (w 0x65c11e8340805b 0xc40168797064e 0x1bac3d284de805b 0x1a5c01686e303aa) (w 0xe2c2a0402d8056 0x1b64039802f8a5a 0xf3c372880b08fe 0xdfc3748281025e)) (q (w 0x1bbc242876307d6 0x1bac38989a1097a 0xc4371803903aa 0xce016802b0d2e) (w 0x1cc020c275005d 0x4d43cb87a30db2 0x101c25e837f0dd2 0xcc01886ef0812))) (q (q (w 0x1c6c1e7802b0d2e 0x15e372802d0752 0xdfc09a87c90f2d 0xc402b8713080a) (w 0xea438d80330056 0x19444dc4057805a 0x1664de87c903c2 0x1e74335405f8062)) (q (w 0xdfc01a86cb025e 0xc4375840d037e 0x1a5c38d805f0752 0xac018805713e2) (w 0x2cda02bc033005a 0x1e9c005405f898a 0x1c44037c8010f1a 0x17c37581bf0d96)))) (q (q (q (w 0xac34b802d00ae 0x2d3c37740818062 0x26e4059c6e10536 0xfc0c68945063e) (w 0x11fc0a88a7b0db2 0x20437281bf0d96 0xcc02b805f0dd6 0xac34b8031005a)) (q (w 0x584001848a807f 0x4b4097870f05d6 0x6ac3f18019006a 0xfc405800b034e) (w 0x6fc36587110102 0xcc02b805f0dd6 0xac34b8031005a 0x15e448a86e68033))) (q (q (w 0x4a437985770dda 0x3b4005833f05d6 0x202c0d3801902fe 0xc44304402d8062) (w 0x1b8401686e304e2 0x202c0d3813702a6 0x1a5c50086d900e6 0x3b400586e50056)) (q (w 0x1ba2016c0310032 0x1bbc25e83cf005e 0x1bac38984df09c6 0x1a5c03981d504e2) (w 0x47c23f86d90056 0xc40a88019034e 0xd0c0598944805f 0xbc371833f1116))))))) (q (q (q (q (q (q (w 0x54436c81a7023a 0x1a5c018802d08fe 0xb637280190056 0x1e5c3d180410db1) (w 0x62425e833f0dd2 0xf6401c883709be 0x6fc37587130dde 0x1a5c372802d0d96)) (q (w 0xbe01880190056 0x1344019cb4f0db1 0xcfc44589450dc2 0x1c4c377802f0252) (w 0x1b2c01c81bf0dd6 0xac34b86e5005a 0x1382016c0310032 0xc400c80f302de))) (q (q (w 0x3cc0b7805f005a 0xbe01680310032 0x1bac0df806f0d95 0x64076802d005e) (w 0x66018802b0d2e 0xae40f870d0e8d 0x2884370402d8062 0xc45418746805f)) (q (w 0x1b7c31c86ee806b 0x13841e785af0a56 0x24743a340398d02 0x25145178035007f) (w 0x73c37180310682 0x10600c86ab0d2e 0x23b4408856704f5 0xe425784ad0a5a)))) (q (q (q (w 0x73c37186630d02 0x7d401881550dd2 0x1b2c27083cf0de6 0xe600c86ab036e) (w 0x2a943c6806913b1 0x1d1c23589e70756 0x15dc01c86ed0f7a 0x13841e780410dde)) (q (w 0x1b8437980351096 0xc7c1028211145e 0xd041a18309128a 0x55437481cf0dc6) (w 0x1aac34b81b70d96 0x1d1a01ac0310032 0x1bcc2bb86ed13ce 0x1b8436c8b4f0dca))) (q (q (w 0x251418f82030512 0x1bbc0188839130a 0x73c37180350ca2 0x64355802d0d2e) (w 0xa2401986e08073 0xeac21981e102a6 0x2bac23e89a10b0a 0x194437780390906)) (q (w 0x73c36586e3006a 0xc40168697036e 0x2d8a016c0190d56 0xdf4413403386f6) (w 0x128c4d086831202 0xf3c40884df0cca 0x6dc37c86e2806b 0xe600c86ab0372))))) (q (q (q (q (w 0xc427182630069 0xfb43774035805a 0xb401884df006a 0xa240018496806b) (w 0x20e44a281830aea 0x12f40e783eb0dc6 0x138c37986971342 0x1b2c01a8ac709be)) (q (w 0x6435580310072 0xc3a34035805a 0x268425e83eb0aea 0x1bcc01884df09c6) (w 0x28bc4a24039805a 0x1a5c0e786e30682 0x643558031158e 0xb601680350072))) (q (q (w 0x70401ac2b90e8d 0x1b2c0e8869712a2 0x1bac0e986e30376 0xc400c86ab005a) (w 0xe61928340805b 0x1b2c01ac1e70069 0x1a5c01680310376 0x1aac0e986e303a2)) (q (w 0xb2020c6eb0032 0x6aa01ac031006a 0x199c00589b513a6 0x21aa02bc03108fe) (w 0x29843bb805f8702 0x268426180570c2e 0x286c01a85cf00ca 0xc940f389c10592)))) (q (q (q (w 0x77c0ee80190062 0x1a5a01ac041005a 0x15e37181cf0056 0x643558031006a) (w 0x15c01840358082 0xe402080190d56 0xd60168031006a 0xb8c020881f0e8d)) (q (w 0xc940db8697067e 0xd436581b90dc6 0xc401680190d56 0xb64a286708033) (w 0x297a018ca5d09bd 0xc44d084c507d6 0x12c20c816e8063 0x108c017403588b2))) (q (q (w 0x11c41f282608073 0x187c4c68035103a 0x44a01ac7470e96 0x68c1d540419062) (w 0x1062ad804104c2 0x15a436581110151 0x13841e78a2b0dd2 0x1a5c22f80f90082)) (q (w 0xd437286ab0056 0x11ac2388a8305f6 0xe2c01c40418e8e 0xac41b86e50032) (w 0x1074374840f006a 0xe63a382fb0082 0xe2c0d387c10c85 0xf3c0348aa50c5a)))))) (q (q (q (q (q (w 0xe436582610356 0x103c20e88c70dd2 0xbec01a86e50082 0xba01cc74708e2) (w 0x178c3bd86cb0e86 0xbec00c83bf0c62 0x11543a5836306a2 0x1b941c587470072)) (q (w 0x1e340d2402f806a 0x1a403886cb0083 0xbec0178a688097 0xe41b184550096) (w 0xd437287470e96 0xa017c02b0d2e 0xfac01cc7470c3e 0x137c27189a1097a))) (q (q (w 0x12c3d2802e8097 0x1b8c24886d88097 0x54c370899b169e 0x10cc37782cd0032) (w 0x11f438d83f7075a 0xac34b84871042 0x15e0258aeb079e 0xf3c48084f10d01)) (q (w 0x10cc51586e90946 0x15941f686ef0986 0x137c4d0837d0b36 0x15e025805715d6) (w 0x2bac02b82fb0065 0xbec27140338096 0x176c3de826e8097 0x1b9c31b84de80af)))) (q (q (q (w 0x19658882fb0afa 0x16aa025c3f10095 0xc44037c6130d06 0x642b2852d127a) (w 0x137c4bd8aea80e3 0x266a040c6c11342 0xac34b83d90032 0x16a400086d88153)) (q (w 0x23e2000c6ed0032 0xcfc17181e100c6 0xd441aa8001128a 0x1a242ef862f062e) (w 0x11f437380ff0afe 0x137c24384731042 0x1b8c34b80650032 0x1b2c01588370152))) (q (q (w 0x1f1a000c6e50066 0x524373863b089a 0x128c25e86e90006 0x1b9441b83d90002) (w 0x1b2c00c86ef0102 0x1a5c37080650066 0x184456b40018056 0x2c2c2ed831110e2)) (q (w 0x121c41080ff0d12 0x1b2c01586970032 0xbba015c0330dca 0x142c57e8a0f0416) (w 0xac3898b0b0c2a 0x403286e10dc6 0x283c35986508057 0xac58586150a16))))) (q (q (q (q (w 0xa015c00100ca 0x18540a24033897a 0xac2398033147a 0x6040800100ca) (w 0x11d4017402b806a 0x4032803309be 0x288400087470056 0x11cc585400180ca)) (q (w 0x88455b402b8e96 0xce00284fa805f 0x18e276874d0ddd 0x15f430f89330dcd) (w 0x2ce40c8b108153 0x2de1a680b589da 0x298a031c0631621 0x78c0f7824d11ca))) (q (q (w 0x153c4b085050a02 0xf541db86d904c6 0x6439c864f0bf6 0xedc15c8a628173) (w 0x2f64a2833e8177 0x290c28983af0dc6 0x14ec00c84610a0a 0x1b8c32b818a817f)) (q (w 0x14040f1824d04e6 0x17ec36c80b90176 0x2e600c87390c9e 0xef4034804114c5) (w 0x2e41a8884d06c6 0x1b641418409017e 0x187c2be86e71622 0x1ef41ea83b70a76)))) (q (q (q (w 0xbec37587390c8a 0x106230801900c6 0x74063801b0a01 0x95400d80cc803b) (w 0x1a436883510a02 0xd2403080bf003a 0x6e230801907aa 0xdc02a84c701f9)) (q (w 0x2c449f83710a66 0x9d42658073015e 0x10400d869712e6 0x17ec2e887bd0fa6) (w 0x1ce432786450c92 0x5d400c846107aa 0xe7417d86eb0506 0x11ec2c186d90152))) (q (q (w 0x18c30f857d0dce 0x2dc054401b9622 0x1b9200ec57d0dce 0x23b200dc01d0036) (w 0x251c1c7401d8a0a 0xa4443840378a0a 0xf5c37786970083 0x28fa02ac6e507aa)) (q (w 0x1ce432287810952 0x1b9441b80410dde 0xd3400c80691426 0x1b8411c8b110292) (w 0x1bac05486cb0026 0x10600d846105f6 0x1d0c2ed86450e31 0x1bac00c84610082)))))))) (q (q (q (q (q (q (q (w 0x4c37086cb05f6 0xf3c34880548083 0x98c147833480ab 0x6c054801910e2) (w 0x13f41a8831680c7 0x13b434b88371486 0x195c4a28671067a 0x1bbc372801b0506)) (q (w 0x141449485aa80e7 0x19243e989470a5a 0x24ec16a86470d06 0x98c03986e30622) (w 0x19143de86cb1022 0x1a4437286490fa6 0x193c30c80630dde 0x6c11c805509ae))) (q (q (w 0x1bac23080190152 0x1043748b1105f6 0x1bba009c0130dc2 0x11444bc84fd003a) (w 0x13b42e6877d0942 0x19243e982830982 0x2a400d805509ae 0xbec37584610032)) (q (w 0x2a458880130742 0x187c11c80410dd2 0x7600d80970027 0xa0c00e847f0569) (w 0x6e11c801b0026 0xa1c57e896f1149 0x210c40b401d8516 0x186434082688083)))) (q (q (q (w 0x18e049872c80ab 0x1ce0d0873b1681 0x25e04283ef078d 0x2a643281490ded) (w 0x7c013849f0799 0x1bd2057c0e5022e 0xf32020c0411086 0x7c01380050736)) (q (w 0x2bc212834d022e 0x277c58840af81ca 0x13b405bc90b0163 0x2ca05cc0af083a) (w 0x105c22b80b91356 0x2ce057841d09da 0x13b40598397016d 0x1b82059c0af083a))) (q (q (w 0x2ada05bc6e90152 0x279408080950a0e 0x152405b40b989da 0x7c434789ab0712) (w 0x27441fa80b903e6 0x2e6302834d0cf2 0x178205dc9e503e5 0x20c29181e10a12)) (q (w 0x9405d868f03d6 0x13d41468ab68107 0x1a7405d8083016e 0xf341c48051009e) (w 0x19e405c87d5010a 0x3e44e880250226 0x39421386cb081e 0x10dc21d834d09da))))) (q (q (q (q (w 0x2bc22984570c0a 0x2bc27680b10166 0x1ba2041ca2100a3 0x21620786e10666) (w 0x1a82058c0b30dd1 0x1b6425487170dba 0x2de05483891356 0x2a405b8389012d)) (q (w 0x1cc20780b10dc2 0x14404180850832 0x2bc22b80b30d96 0x1b4a028c01901f2) (w 0x115c072800b003e 0x14605780510166 0x105c0b7849b078d 0xf1c307839a80e7))) (q (q (w 0x21621b84de8107 0x1cc041809782de 0x115c22980e50e5a 0x27a039c051015e) (w 0x1440398457012e 0x137a041c0af08a6 0x26ac1e583eb12be 0x1440398083012a)) (q (w 0x146057845308ae 0x1ce0b784350109 0x138c27088151359 0x20e07281150ec6) (w 0x216039845309c5 0x1cc04285210105 0x175424f839a80e7 0x4542da8099004e)))) (q (q (q (w 0x1bca041c05101ca 0x192c3464085845e 0xe4421240979022 0x25743f34099869a) (w 0x20e041805108ae 0x2641cd809312b5 0x39402880830216 0x394041810912ea)) (q (w 0x20bc4f2408380a2 0xf3204cc11108ae 0x264373406380c6 0x28ac276857d1622) (w 0x135204cc08300a2 0x24c1e483cf1052 0x1bbc00584a90a5a 0x1d1437488a50dd6))) (q (q (w 0x10941a5843906d2 0x39422b80270dce 0x231c041807300a2 0x39403140738132) (w 0x64028808300e6 0x18e1f1809680a3 0x1bac37786e90d2e 0xc7c402871480e7)) (q (w 0x25e2fc833e8107 0x26622a846f0e6d 0x1b82054c05108b1 0x6437586e915b2) (w 0x11c26c40af8d96 0xa4c0c68197052a 0xd0408e8797047a 0x13ac2b140b1867e)))))) (q (q (q (q (q (w 0x2de1608b110167 0x4d40798573063e 0x7841a18415041a 0x26f405883270f2e) (w 0x14445b81130062 0x2c12018c005022e 0xd6405b834f0886 0x13c45b808308b2)) (q (w 0xc408980450726 0xc6002811700a2 0x20e02e824b0ea5 0x11e404180470131) (w 0x115408f81250246 0x1408981170062 0xa64473816c8063 0x2c9c06380c50752))) (q (q (w 0x56c0ae804700ba 0xed419385368107 0x102419f818302da 0x13c0ae815b0106) (w 0x13e23c805d08ea 0x6040c7847b0071 0x48c027847900ba 0x44c08b811f024a)) (q (w 0xd0a027c031000a 0x44c0908083841a 0x44c09080bd000a 0x16c3cb40b1800a) (w 0x1408980b1026a 0xcc588405b809e 0x11404b403389da 0xce02e8032808b)))) (q (q (q (w 0xcc029c22700a5 0x3cc51585a7008a 0xd1407881e10512 0x24e430f4033823a) (w 0xe1c1ad874a808b 0x24e402e8409069e 0x114001819309be 0x83c14480a50066)) (q (w 0xd1442481e10f9e 0x4740278031022e 0x16c07980f10236 0x1d2a019c0050226) (w 0x1d2a022c20f0e6a 0x7cc02282150a36 0x1452022c945000a 0x10244a2804506b6))) (q (q (w 0xe54029404589be 0x1f0c022834f015e 0xc9c07c80a509be 0xc408b84d1063e) (w 0x3cc08d811d009e 0x6244a280050226 0x222402d8033030a 0x16c08e8033128a)) (q (w 0x4d2019c0050226 0x25140bf87970106 0xe40b64045864e 0x56c0ae811d05d6) (w 0xc40278033008a 0x11419f80050226 0x14089804f0066 0xc6002811300b2))))) (q (q (q (q (w 0x25b2019c83302e5 0x24cc022c8b700a2 0x112028c42f009f 0xa2c12f405388e6) (w 0x16e436826880b3 0x1cda02ec7ef0089 0x20e1ae804508d6 0x67204bc4511489)) (q (w 0x2a2a03bc077028e 0x13b451040a581f6 0x1660f580588163 0x189a05bc8471135) (w 0x34400b836d007a 0x26dc35a86d10cd2 0xcda00bc3d500fa 0x67201ec19b0e42))) (q (q (w 0x21c0d640b98e4e 0x2fe382819a8177 0x5da060c8591039 0x204a061c04508da) (w 0x11ec29140c58fb2 0x7f406b40c7808a 0x18642e48339066e 0x12a43ba893a8193)) (q (w 0x211c0b784068197 0x138c41f8a8f0ad6 0x33624382eb157a 0xc2068c1990d7d) (w 0x6fc3d640318012 0x39e28781f281cb 0x3d2076c3f10431 0x1b3c43940f18012)))) (q (q (q (w 0x14d437d40f5808a 0x6f430040f78dea 0x76c0f840fd8e9e 0x4165888a2a8203) (w 0x25604a83971026 0x4263718b6f0ddd 0x1b8435e85e70dd5 0x1b9c2be8a2a822f)) (q (w 0x1b9a04ac0950237 0x15f44c68b110186 0x28ac1cb871d079a 0x25420b80b48187) (w 0x17458840959456 0xe5c51580950942 0x256378832e80bb 0x30a02ec05d0235))) (q (q (w 0x67a023c05d008e 0x26c4cc405d81f2 0x7f411685c28137 0x30e2dc800a816b) (w 0x1d0a08dc52d1109 0x8d208ec4a90ef2 0x802080c22b0202 0xcec39c82b706de)) (q (w 0x47e30886450672 0x66a090c8710ce5 0x2bda052c077014a 0x1dc3a1886500f6) (w 0x48e2d286d880f7 0x255c14d87950821 0x10c42388473087a 0x4961f88769123a))))))) (q (q (q (q (q (q (w 0x49e26f832b0be9 0x112060c0c109bd 0x117a04cc5e90132 0x1282094c45d0d9e) (w 0x1b62095c41f02b2 0x3cc34e412d8ff6 0x10642b580b281e7 0x203c1ac80a88167)) (q (w 0x4be14886d88153 0x1404483611329 0x107c087845a8113 0xcb401182348263) (w 0x151c12e4023800a 0x3c2099c28f0a32 0x1b62078c94502a2 0x87c36c4135850e))) (q (q (w 0x53e1868338828f 0x113a036c06d0e31 0x269c36c41518466 0x1af441186ee82a7) (w 0x7a20aac6e50dc2 0x1b820acc5b70bde 0x56e37480190a2e 0x1a5c35e84030285)) (q (w 0x1b8c03580010716 0x5760ad86e10292 0x1384271850d1341 0x57407e852f0806) (w 0x1b94374815b0332 0x56e1e2867881fb 0x21ca0aec1f70e85 0x1a4211840f021a)))) (q (q (q (w 0xb3c1c9810d8712 0x11433b87950796 0x3e428e416186ba 0x11e420c86ff10e6) (w 0x1140b083e70cde 0x1bfc13180b882c3 0x20c23a83a500d2 0x524022816107e2)) (q (w 0x3f430f86e10dc6 0x3f611986ea8173 0xb3a05cc0b90e8d 0x1e5404f83cb021a) (w 0xd7402281990cee 0x6405c86e8813f 0x150a086c6ef0173 0x188a08fc3d5023e))) (q (q (w 0x11942c9803d0f76 0x176c25284a70b1e 0x52443289171106 0x221c06a8448807b) (w 0x1f0432287590e72 0xaf206ac5dd0bb6 0x9fc36d830b0c5e 0x188c1a880d3019e)) (q (w 0x119422e88f500f6 0x162c2c3858f08ce 0x129401e80f908c2 0x1ee1ea842b094e) (w 0xd443c0875108bd 0x1ec39c82290c8a 0xe2c21584a701aa 0xf54379803d01f2))))) (q (q (q (q (w 0x1b943a387450dc2 0x187c08686e90dd6 0x1af4296867e807b 0x1b94370838b0002) (w 0xf6086803d0dd2 0x26406280090225 0x1ee04780890bd2 0x1a434b83e30cd1)) (q (w 0x11844c686ef0fa2 0xf3c04240998dd6 0x26403d86d9013e 0x263437781990dd6) (w 0x1ba40a48747008a 0x1a437f86a280f7 0x11403d80830f4a 0x2e437487470dc2))) (q (q (w 0xf600c86e3007a 0x1ee1e884b509a9 0x18440a78663023d 0x188c23183d28107) (w 0xf203dc07b110e 0xc3c32d403d838e 0x1bc19b40858956 0x28ac431406f8a56)) (q (w 0x27e33788768133 0x24ec49e80d30169 0x1e1c30882fd05fe 0x52418885dd0bb6) (w 0x2e63908aae816b 0x1c6201ec03d0e95 0x1f0432284951676 0x31625485dd0bb6)))) (q (q (q (w 0x12a456c89550d09 0x3560fd814c819f 0x67a086c2f909a5 0x1ef432785e30d2a) (w 0x8cc373411f8c8a 0x1e042308054829b 0x12a443a84e70c82 0x1b840a486e50716)) (q (w 0x156375803d0dd2 0x484499857108b5 0x54336412190e2 0x5603e82730a86) (w 0x18c422d85e300b9 0xf5436883bd08c2 0x526382819c80bb 0xb542b2806f1475))) (q (q (w 0x2bf4452801d0622 0x13b44b2406f8036 0x414370803d00de 0x15c041414f80aa) (w 0x12cc32a40838502 0x1e6c2988a3906de 0x9cc2e2811f002e 0xc44223807d002a)) (q (w 0x44c0798398802b 0x105c22d84a10f0a 0x16aa00bc4bf069e 0x1864341893b11e6) (w 0x14144a3866d0cca 0xd3429683110bfe 0x173408b877d002e 0x5436c84ed0a22)))))) (q (q (q (q (q (w 0x1bbc52d80830d2e 0x160c37286e10036 0xf4277814f00aa 0x15408282390332) (w 0x5e5158054802b 0x20dc3a380390181 0x1b9400086bd15f6 0xcac40a407d8dd2)) (q (w 0x71c03e408389be 0x12c42ab862080fb 0x116c20780c191ae 0x19435e86e905f6) (w 0x3ce370857d0dce 0x1e1c3e086830ab1 0x3cc07c86870bba 0x19437486e10d7a))) (q (q (w 0x20dc48886ee81e7 0x2bec10b840b00d2 0x1b6404583150962 0x1b8400086bd1562) (w 0x3cc37486e510c6 0x45e51580f389de 0x226c1e785250cc1 0x2fc2d685ab0946)) (q (w 0x4e424c83150aae 0xef20a7c0650d7a 0x128c34c83510156 0x3e42d6845b08ba) (w 0x126418a814f0aae 0x1a0c317857d0dce 0x20dc45e85dd0bbe 0x1af404181390d2e)))) (q (q (q (w 0x19417d86e50dc2 0x19603e80f3022e 0x1ba437584a91539 0x1aaa03ec6e10dca) (w 0x1b6405286970bae 0x17ac55880c50ac2 0x1b9437484ef088e 0x5342c186e110c6)) (q (w 0x3e437086e90dd6 0xc02052c06500fa 0x1ec10b85c101a6 0xa342e4864504ba) (w 0x19043c08069001e 0x21d410380770d2e 0x1b6425480c50ac2 0x1bcc3a38ab10716))) (q (q (w 0x13bc03e80f9014a 0x1b9437480650dd6 0x1bba03bc6e110c6 0x6c34c84a90a4e) (w 0x1b94374845b081e 0x242434b407b8036 0xf3c52d83d70a16 0x3e4057807d8dca)) (q (w 0x187c2be86e700f6 0x66403b86eb10c6 0x105c4f1407780ca 0x1a5a03dc45b08ba) (w 0x293c331828d00ae 0x14141c784f9128e 0x25f202bc4ef12fa 0x18cc3de8663006e))))) (q (q (q (q (w 0x107c00580570db2 0x117422d834d06a2 0x1b94277891500f6 0x3e411c803780fa) (w 0x1bac30f801b00ee 0x12dc48b405780ca 0xe9c0ca40a58272 0x2c06d812b0f0a)) (q (w 0x1df44a284bf0062 0x8c28880a50d7a 0x1f4370819909da 0x44a011c01b09e6) (w 0x189408c8357001a 0x11641a38469083e 0xeec1a8836b073e 0x135c317842d0c66))) (q (q (w 0x2bd408f85df09aa 0xdc01186d914c6 0x1dc2778199088e 0x1f42c1801b0dca) (w 0x15c03286eb0c3e 0x3603b8a2b0472 0x8e2011c2eb0179 0xde00d8031808a)) (q (w 0x186c35e4057801a 0xd6375803500cb 0x1b644b189ab0015 0x1084211815d0712) (w 0x21cc3748069081e 0x1d1c1ae8a2b0bd2 0x15c00684ef01f2 0x21b402240778dc2)))) (q (q (q (w 0x1f043418645006a 0x21942ee85db0f0e 0x1dc3a38a2b0dd2 0xd63708057001a) (w 0x33203bc0571455 0x3f4033c2eb00ce 0x1b9c07f80770dd2 0xd437080570332)) (q (w 0x19a44a78a8880fb 0x1a421086eb0dde 0x11842398863085e 0x28ac02785e910e6) (w 0x3407c807d008a 0x1b8203ec03500ae 0x29637486e70466 0x294375808100c9))) (q (q (w 0x17743c387c10d06 0x3403b86e910ca 0x19603e80350dc2 0x176c1ef86450219) (w 0x219437788830b02 0x1ba4431842f0dd6 0x28ac027846108e6 0x1f40328447008a)) (q (w 0x13bc37080350b06 0x2592006c057001a 0x27da01ac4ed0266 0x3202bc61d102a) (w 0x196588800d8032 0xb8c1d940779456 0x1a5c184874b067e 0x12a429680e50c1a))))))))) (q (q (q (q (q (q (q (q (w 0x1bac36c821b001a 0x1bbc03b88630dd2 0x974017810080fb 0x20dc0f082630136) (w 0x147c01686b300e6 0xc2418a8a850d7a 0x1a43a586ed0af6 0x3458580c50e86)) (q (w 0x1ba403e86eb10c6 0x26c4d7402d80ee 0x183453b82170dca 0x3143a18069005a) (w 0x12a40068b0b10c6 0x1dc374807d0dd6 0x1c62016c6ef0a5a 0xf6c34186450576))) (q (q (w 0x2bc2ee85db07be 0x14b401680f90336 0x1bbc37581990952 0x15ec03b88630dd2) (w 0x6400687490dda 0x8dc021854a805b 0x343a58a570042 0x14fa017c02d051e)) (q (w 0x262021c3f5011e 0xf741f0406580ca 0x99c13684290626 0x201c31d8149023a) (w 0x86c34b88511556 0x21d203ec4a90db2 0xf2429583890cba 0x1a453183f50e12)))) (q (q (q (w 0x3641c681e48103 0x17dc18088750fe2 0x8c418987870f82 0x18ec0a485dd0bbe) (w 0xa7404087431552 0x41437484a900fa 0x1b6410d86ed00ca 0xb40068199005e)) (q (w 0xb637080190dd6 0xb2017c4031679 0x17c24740658002 0x49430e83fd09c2) (w 0x1e2a02fc3f105be 0x17743c0868701f2 0xc5448085b10d02 0x226435e85650962))) (q (q (w 0x1b8401586e90152 0xb43a586ef1616 0x1dc03280d1001a 0xac093407d8032) (w 0x1f4006802d1616 0x1ba443086e48103 0x19403e80770102 0x1f4017802c80fb)) (q (w 0xdd41e18890805f 0x4943b484e102b6 0xac381408187e2 0xbc37486e5106e) (w 0x1f4040806501a2 0x64006802d00ee 0xa344018a9e801b 0xb1c3d0402d811e))))) (q (q (q (q (w 0x23c01686711412 0x2752016c6d90246 0x1dbc04e848d0186 0x1dbc014804d005f) (w 0x25743f2845e809b 0xd7416d827d086a 0x1645354065808a 0x16604e828f1006)) (q (w 0x1de08280371455 0xad203ec0dd0d79 0x1b64254807d1662 0x1b8458582db009a) (w 0x23e374800d0d96 0x1b1434b826300c5 0x91c3b7802f005a 0x18a016c00d0d96))) (q (q (w 0x2243c6406384ea 0x18c34b808d1292 0x12a401686d900fa 0x1bac37086ef011e) (w 0xb6374800d0d96 0x1b2c16d86af0015 0x17244e54063801a 0x286438c86bd0c9e)) (q (w 0x1b84031800b08c2 0x3436582db0dd2 0x6a4059809e80c7 0x18c00480930582) (w 0x1b645888b0b0e96 0x3436586eb009a 0xdc004c077005a 0x168c28588b480c7)))) (q (q (q (w 0x18c0328a490e8e 0x1dc016800900b2 0x782004c00d0d96 0x7fc285824311f6) (w 0xa3c50a8342805b 0x20cc36a834080b3 0xca02cc28f00b2 0x3c40054033851e)) (q (w 0x187a011c0231432 0x8a031cb11005a 0x1b9c32b81e71256 0x554588857d0c3e) (w 0x2400686cb0dd6 0x28e2011c0630036 0x28ac37484a9052e 0x1b9437586ef14b6))) (q (q (w 0xae4019814a80c7 0x1de00686cb0f92 0x152c27c846113a1 0xcc12c80910e32) (w 0x14ac36c8645051e 0x19fc10b821b0f02 0x1dc35e808b0e7a 0x1b2c370874b0e8e)) (q (w 0x12a4372838b001a 0x1af2019c6eb0dd2 0x52c44782b90116 0xb402c8b0b0db2) (w 0x1ba4254803303fe 0x1b9401180631456 0x2436586e10dd6 0x2540104009801a)))))) (q (q (q (q (q (w 0x85c10d86d9051e 0x187424180568043 0xce02f80808047 0x1b6202bc24703dd) (w 0x91c051405983da 0x18e123829e80bf 0x1b6203bc2250db1 0x27436c408184ae)) (q (w 0x23612986d88113 0xa8a047c2510db1 0x91c3f04091848e 0x26e12388ea812b) (w 0x21fa04ec2471235 0x91c4f2409f848e 0x29652386d88147 0x1b62057c24712c9))) (q (q (w 0x173436c40bd8be2 0x31612380e68187 0x40a066c82d0db1 0xa436c40d1848e) (w 0x34e12384968053 0x1b6206ec7650db1 0x146436c401d803a 0x39e3f486d881cb)) (q (w 0x1b62021c0430db1 0x13436c402f805e 0x1be03786d8809b 0x1360268047005d) (w 0x16fa004c0190011 0xbe044802f14f6 0x102a078c0031239 0x1ba40a080f38962)))) (q (q (q (w 0x3f63728a2b01f3 0x1af437083150af6 0x2437686ef0002 0x1ba4258807c81ff) (w 0x3fc011804d0203 0x1b2c00086bd0dc2 0x3fe3a58009001a 0x1b94010808b0dd1)) (q (w 0x1d2c07f803307fa 0x2400086bd0dc2 0x8403287468043 0x3436586f30aea) (w 0x15d418a80fd00cb 0x435e86e10dde 0x1d1a045c6f30012 0x15d4515806501e2))) (q (q (w 0x19600486f30116 0x22e37480a70181 0x137c271837b102a 0x29e00086bd0506) (w 0x8c0298101005d 0x29c03380010d7a 0x194010802d0dc2 0x3600686cb0012)) (q (w 0x1b945158a730dd1 0x1bbc053852d001a 0x1af40108065005a 0x2600486e10002) (w 0x16a006c2170fd5 0x181c3b886110d02 0x4bc02140218c16 0x144c451889e8047))))) (q (q (q (q (w 0xbe2548942805b 0x11ec085869908b5 0x16e00486e28087 0x13e1ae85d5009d) (w 0x1b2a032c27d0089 0x1a92033c009007a 0x187c37080a79456 0x36417940c18012)) (q (w 0x17243c0807f05fa 0x1a2c340821d001e 0x2d4406860d0e86 0x218c06784a900d6) (w 0xedc082852d0dd2 0x1b2c37586ef1622 0x2437186e10622 0xf8c4c88a68801f))) (q (q (w 0x3c4d286970502 0x1b8c37086ef0dd6 0x35a007cb110012 0x324345407f842e) (w 0x12a442985af04f2 0xa410b83110a5a 0x1bbc3758a2b0dd2 0x2c4400486e30dc2)) (q (w 0xa601b800f801e 0x2434b83e30211 0x54453440b58dde 0x2d44d2804f0dce) (w 0x30400780290dd6 0x1ebc10b80c8801f 0x214c345826304f2 0xc4429684a9101a)))) (q (q (q (w 0x3c3658a2b0dd2 0x1b8c37086ef0dd6 0x3e00c80290012 0x19fc34b83890149) (w 0x14b403581050dd2 0x1bbc00086bd0272 0x3c00486e30dc2 0x13602686ca8053)) (q (w 0x2d52014c0190052 0x1ba405283f31686 0x1b9c03581790d2e 0xf409c80530d82) (w 0x435e80290d96 0x1b8400486e3001e 0xa601b8028814b 0x12c4306800d10a5))) (q (q (w 0x28ac374852d0282 0x1af418780a50052 0x1b8c37086ef0002 0x3600c800f0012) (w 0x1a5c588809900d5 0x24371800d0046 0xdc007c04d0dc2 0xa60178a688047)) (q (w 0x3c37086e3001a 0x24365803d0046 0x18544668918809b 0x13437583f100d7) (w 0x3400486cb007a 0x145a01ec023001e 0x50a026c6e10012 0x42d986bd0712))))))) (q (q (q (q (q (q (w 0xbc026409987e2 0x28ac37480990dd6 0x3c011803d0112 0x3400486e30dc2) (w 0xdc3a5400d8032 0x3e00486e1014e 0x1b9c022846b00c9 0x19c3a585750af2)) (q (w 0x3e00c86f3001e 0x6437082490dc5 0x8e00686ef0012 0xc3c09c888f1339) (w 0x8c37580010d7a 0x1b8437186ef04e6 0x2400686cb0032 0x12a401082fe8047))) (q (q (w 0x28ac18886e910c6 0x1b8400486e31622 0x34447800f0032 0xa427680ae807b) (w 0x1b8c006803d0053 0x3c00c86e10012 0x3ec16b87ec807b 0x994135807900ea)) (q (w 0x26740a480bf0c9a 0x1a5c3c886ab111e 0x1af418781390e4a 0x8c01e86eb0002) (w 0x1b8c37080190d96 0x1bba011c00d0012 0x1b8c37086eb0492 0xf2201ec00d0012)))) (q (q (q (w 0x2cc33e866f0726 0x845888401054a 0x24c02386e90952 0x35a023c0510622) (w 0x12a40fe82650042 0x1184374806d0f6e 0x2c58886af1456 0xc4402882db008e)) (q (w 0x11c0148b0a808f 0x1b8c37086eb111e 0xf4011800d0012 0x2a444c4029801e) (w 0x9cc0388b0b0056 0x2437186e10dde 0xf60078029001a 0x11e01e804b0051))) (q (q (w 0x1ba400580930131 0xac51582db0d5e 0x2437186e11616 0x11c01e80290046) (w 0x8c02982388047 0x562015c00f0052 0x4f409f81f90022 0x26743fa85f303ae)) (q (w 0x1af4139830f111e 0x1b8c37086ef0002 0x8c277800d0012 0x27ba008c02b0052) (w 0x18c48782030aba 0x35421e8aed012a 0x142c36b83790056 0x8c360801107e2))))) (q (q (q (q (w 0x3c00680090052 0x54375400d8032 0x3400486e30d96 0x1b8c00b86ca801f) (w 0x3e007800d0012 0x3405a82b902a9 0x1bac11c800f801e 0x1ba418883528023)) (q (w 0x1b843728b0b1456 0x3c02d8011001a 0x2da007c6eb0dde 0x422008c6a90006) (w 0xc00880178156 0x3400780091616 0x463a581051622 0x1af4515830f01f1))) (q (q (w 0x1b8400086e50c3e 0x3c00680090dc6 0xfe444d40238dde 0xa6496807b102a) (w 0x44c44d83f90f09 0x22c2e38029102a 0x1b9c27680c30a22 0x8c006801b0afa)) (q (w 0x435e86e10022 0x13a42c84029801e 0x13bc22385e50c06 0xae00086bd0b06) (w 0x1ba401581790dcd 0x18ac34b80291456 0x1b2c35e830f0272 0x1b8c37080010dca)))) (q (q (q (w 0x3c011800d0012 0x2e435640298022 0x1b2c53186bd061e 0x2437186e10002) (w 0xacc26f402b801a 0x10201ec47303b2 0xac01440478012 0x5a014c6ef001e)) (q (w 0x14440b2881506e6 0x2409884ed0016 0x8c239892b001a 0x442be86e7001e) (w 0x22c37040118052 0x4401e870d0d7a 0x8c2be86e7001a 0x9cc4604011801e))) (q (q (w 0xf3c31e85050dc6 0x11cc00481d909be 0x3c011857d0dce 0x3cc35e40118022) (w 0x4dc02086e50dd2 0x3400483731456 0x120c40a8700802f 0x23d2015c08308fa)) (q (w 0x167c2cd82d50a0a 0x16f42b583cf04e6 0x340048ad509c6 0xa4015870d002e) (w 0xf600780110046 0x128c07b807d0dd1 0xf423e8701008e 0x2438680170056)))))) (q (q (q (q (q (w 0x44014800f0046 0x245a586e2801f 0x64377800f001a 0x1bac00a8a2a801f) (w 0x16c006800900aa 0x28ac00181448023 0x34376857b1616 0x19c2398011001e)) (q (w 0xe3658b0b0022 0x3c370806f00b5 0x176c16a872a802b 0x6c18786ad15fa) (w 0x1b840008a630d7a 0x3c00680090dc6 0x440018067002a 0x185441d806a802f))) (q (q (w 0x4400b8067001e 0xe00c86cb0006 0x187c00c80151621 0x216c02183648023) (w 0x78402b803b0a02 0xb2c285800d05da 0x3c00d8afd114a 0xbbc1058a56802b)) (q (w 0x2c442858afd002a 0x187c00180110012 0x2c42008c01b001e 0x15f400d86e71256) (w 0x28ac008c0110006 0x5401c803e802b 0x64060800f001a 0x9dc03f8b44802f)))) (q (q (q (w 0x2644034826303fa 0x1a5c1eb81070196 0xc4458580210572 0xc1c5802f0952) (w 0x1b8c0088017001e 0x1b9400c86e10012 0x5437486eb001a 0xc15c89408043)) (q (w 0x1b9437080090dc6 0x5437486eb001a 0xbc58540218042 0x3c00a86e90042) (w 0x1b8400486e3002e 0x1a5a010c6eb0032 0xce40bd84d5015a 0x18642ec8645025a))) (q (q (w 0x19043c08217111e 0x5041c58a3f010a 0xc3c00a86e90956 0x3c37580210d7a) (w 0x1b8400486e30006 0xe00686e50032 0x20ec30a80ed1615 0x240a186e28043)) (q (w 0x435e80190dc2 0x1b9400a86e90716 0x5c0018021001a 0x169c001c00f0022) (w 0x3615480028013 0xa007c31b0005 0x5ac00140118642 0x5e0b48002802b))))) (q (q (q (q (w 0xa010c1670005 0x57c0014023860a 0xae18f80028053 0xa017c3070005) (w 0xc0c00140399442 0xfe0a38002807b 0xa020c0770005 0x88c0014043863a)) (q (w 0x12e1918002808f 0xa026c1630005 0xab40014051944a 0x1564ee800280a7) (w 0xa02dc1570005 0x1dfc0014063850a 0x19e34f800280cb 0xa035c86f0005))) (q (q (w 0x39c001406d81ba 0x1c63d4800280df 0xe2001c0b10005 0x10c02940759622) (w 0x18a41b3825a80a7 0x1dc21c889880ef 0x1de239862904b6 0xd2c31e83770c09)) (q (w 0x11cc03b87831136 0x5c00a800a80ef 0x5e30f8038802b 0x116a021c04303c1) (w 0x20428340798026 0x2411c835d13be 0x4c022407b89da 0x30c11c404580ea)))) (q (q (q (w 0x1ee03d807480fb 0x117c2cb80df05a5 0x13f411c800d08ba 0xfc27680bd03c2) (w 0x1fe03a8017007a 0xb44451845101d5 0x1fc27c859d0b42 0x13b405e81e1001a)) (q (w 0x1fe01f8075002e 0x13f42cb86050471 0x2f40f0856f0012 0x5c01f807509da) (w 0x13e442685a08103 0x1fc06d82d30102 0x2f40f0803d001a 0x5c01f807509da))) (q (q (w 0x290c22e407f80f6 0x25c2ff408189fa 0x3ac20d808109f2 0x290c4e840818c6a) (w 0x13e4157408389fa 0x15f437380810106 0x10403f82e50592 0xf43918009001a)) (q (w 0x1d427680bd03c2 0x3603d8017007e 0x1bbc375811b0dc9 0x1c3403080ef0946) (w 0x5c27680bd03c2 0x1b9201fc03f00ea 0x1b2c37486bd15f6 0x1b9402e86ea80c3)))))))) (q (q (q (q (q (w 0xd3c365841b0dde 0x284030870d007e 0x281c282835100d2 0x13fc48985031316) (w 0x2401e807b001a 0x5c276806d0082 0x13c11c400d80ea 0x1d4006808d002e)) (q (w 0x1bac2548970807b 0x98c37786e90dca 0x1062a98384807f 0x1b942c884b10276) (w 0x1b2c027c6e90d7a 0xfc377847316c6 0x141401e8a070012 0x3404784ff1226))) (q (q (w 0x3603a801709da 0xf6276807d00e9 0x8c01e80190019 0x3d40638112801b) (w 0xf602282388047 0x8e201fc0130b3d 0xbc02880e900f2 0x13b406681e10096)) (q (w 0x18a022c00d00ea 0x1b944308afb00d2 0x1b2c0f086e90d7a 0x1d402284ed019a) (w 0x11601e8009001a 0xbc16282bf007d 0x3402280170022 0x1b2c02786ee8023)))) (q (q (q (w 0x46004803d0022 0x5411c896b0045 0x8e008807509da 0x1b9425880410b21) (w 0x1b2c37786e90d7a 0x4dc011801500ca 0xc4f540118022 0x42001c0590dfa)) (q (w 0x1d400680030032 0x38442a40038072 0x151c477812100a2 0x236c09a815306f6) (w 0x39403381e10076 0x3603a803909da 0x77c3ed80130039 0xc01c850b001a))) (q (q (w 0x8e2001c075002e 0xe01c800300de 0x1c8a006c6750b39 0x824068400f801e) (w 0x1ca2008c9df1296 0x43758a5b023e 0x15f457d86e70d7a 0x6c37780090dd2)) (q (w 0x2bc30f40138dca 0xc53184ed0026 0x6c01886cb1622 0x17a009c0191622) (w 0x560d481a7003e 0x4a200bc8e10351 0x444094401b86c6 0x84014804d06c6))))) (q (q (q (q (w 0x8e18c8534803b 0x1b8c35e86ef096e 0xc37382b90dd6 0xb402b402f8026) (w 0x111c2768003140e 0x9c281402d805e 0x13b401680bb004a 0x17c50e40258026)) (q (w 0x1ca013c0130006 0x9400182130012 0x7458840259622 0x9400ec57d0dce) (w 0x1c400540258026 0x2c4401b80248017 0xb6088835e804b 0x9630f80190049))) (q (q (w 0x2c44017c0af0005 0x8e2012c02509da 0x9430f403180aa 0x44450f8128804b) (w 0x2c42003c009000e 0xde00184ed0146 0x44401480210035 0xa6017861e8037)) (q (w 0x3e048800f03c1 0x238c0d4402f8cae 0xbe023802e8077 0x69c035804300a1) (w 0x3c0ef8052807b 0x9c30f8657005e 0x9400980030076 0x32007c4ed0052)))) (q (q (w 0x28bc20a82e9041e 0x6a40358049007a 0x1540078b10801b 0x4a007c2390026) (w 0x21c0d44007800e 0xc0078005002a 0x4c02680058026 0x1400d8b10801f)) (q (w 0x1611c800f0026 0x4c0028b71006d 0x84016804c801f 0x8e40028013001e) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1843357),(1,46),(2,1835123),(3,118207835857011),(4,219),(5,113810124980358),(6,9187347830856949522547),(8,1040455773166624815),(9,1294451),(11,716157012946329734),(12,33),(14,10671579251),(17,4169378527561359032349),(21,12953559197),(24,10671513715),(25,1085493969134674113),(26,9187564043225039118451),(28,114),(45,869292596027170963),(47,7600707155339020124207),(59,616566683599811958333995860083),(77,8855306451275012505647),(78,1044962122310942767),(79,1040455772025176111),(98,132502359425071),(105,64685132124098042531020847),(284,1753203),(455,136904834941030),(630,1859699),(743,7121258451406152687760),(767,1121523865061326963),(783,2031731),(798,1121523865396904051),(811,1121523313761656947),(942,106115490021547),(998,123708951339206),(1010,968361341193633926),(1040,136904298930380),(1045,9187577558973267247304),(1054,87421510361227),(1101,1121520017039089872),(1271,1121528813870399654),(1302,123709689503900),(1312,1103505618395398300),(1317,1080981022584717456),(1416,1884275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0xac2e7875d00b5 0x5600b8012801f 0x18f42ff8a4b1135 0x12c4011401788e6) (w 0x1b8c35e86e9071e 0x2403b84ef002e 0x2c4200bc0050006 0x13b400b80c513de)) (q (w 0x430f80150006 0x4540d34001800a 0x4c01880130002 0x13b40088b108003) (w 0x1c11c80010006 0x42c11c40018472 0x40098007834e 0x20f43f282388003))) (q (q (w 0x4c0d381a9003e 0x17c006861e8023 0x2c0d481a7003e 0x6a400f8003021e) (w 0x2e0088013034e 0x26c1e0859909c5 0x3632b809f013a 0x1f344108a411055)) (q (w 0x28b4001800d06d2 0xd4019400d800a 0x187c2768005001a 0x34c071800f0012) (w 0xc008800b022a 0x4c0d381a9003e 0x2001c013000e 0x4c00e80030032)))) (w 0x72 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h55 h59 h80 h91 h95 h117 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u53 := (R (R (R Z4045 u27 27) u91 91) u117 117)
  have u62 := (R (R (R Z4049 u27 27) u91 91) u126 126)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z985 18),Z2056,Z3561⟩,⟨Z328,Z1202,Z2265,Z3873⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z4070⟩,⟨Z704,(R u98 Z1839 98),(R u59 (R Z3042 u27 27) 59),Z704⟩⟩,⟨⟨(R u65 Z126 65),Z1052,Z2106,Z3639⟩,⟨Z348,Z1230,(R Z2324 u111 111),Z3909⟩,⟨Z599,Z1532,(R Z2697 u114 114),Z599⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),(R (R Z750 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1119 82),(R u98 Z2158 98),Z3741⟩,⟨Z395,(R u82 Z1319 82),Z2364,Z3946⟩,⟨Z628,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z628⟩,⟨Z787,Z1991,Z3327,Z787⟩⟩,⟨⟨Z288,(R (R Z1181 u95 95) u119 119),Z2223,Z3823⟩,⟨(R u65 Z443 65),Z1432,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z4034 u27 27) u91 91)⟩,⟨Z657,Z1791,(R u125 Z2955 125),Z657⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2029,Z3465,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1000 82),Z2061,Z3591⟩,⟨Z333,Z1213,Z2269,Z3878⟩,⟨Z543,Z1500,(R Z2671 u50 50),Z4110⟩,⟨Z716,Z1852,(R u59 Z3075 59),Z716⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1072 u81 81) u117 117),(R u34 Z2119 34),Z3661⟩,⟨Z353,Z1267,(R u62 Z2332 62),Z3919⟩,⟨Z607,(R Z1548 u126 126),(R (R (R u53 Z2724 53) u55 55) u61 61),Z607⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1942 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R (R Z774 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1151 u31 31) u55 55),(R u59 Z2173 59),Z3761⟩,⟨(R Z403 u80 80),(R u82 Z1328 82),(R Z2378 u126 126),Z3957⟩,⟨Z634,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z634⟩,⟨Z791,(R (R Z2008 u111 111) u119 119),Z3339,Z791⟩⟩,⟨⟨Z300,Z1186,Z2247,Z3830⟩,⟨(R u65 Z452 65),Z1438,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z4040 u27 27) u91 91)⟩,⟨Z663,(R Z1796 u97 97),(R Z2989 u50 50),Z663⟩,⟨(R (R Z941 u17 17) u27 27),Z2041,Z3493,(R (R Z941 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1011 82),Z2076,Z3614⟩,⟨Z340,Z1218,Z2275,Z3896⟩,⟨Z556,(R u62 Z1504 62),Z2681,Z4124⟩,⟨(R Z720 u80 80),Z1880,Z3085,(R Z720 u80 80)⟩⟩,⟨⟨Z186,(R u18 Z1087 18),(R u34 Z2134 34),Z3688⟩,⟨Z378,(R u18 Z1290 18),(R u62 Z2339 62),Z3928⟩,⟨(R Z614 u80 80),Z1606,(R u62 Z2767 62),(R Z614 u80 80)⟩,⟨Z779,(R u98 Z1949 98),(R u62 (R Z3202 u61 61) 62),Z779⟩⟩,⟨⟨(R u65 Z239 65),Z1156,Z2198,Z3767⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R (R Z2456 u47 47) u64 64),Z3969⟩,⟨Z646,Z1746,Z2912,Z646⟩,⟨Z795,Z2013,Z3399,Z795⟩⟩,⟨⟨Z309,Z1190,Z2254,Z3849⟩,⟨Z497,(R Z1442 u91 91),(R u59 Z2602 59),(R (R Z4047 u27 27) u91 91)⟩,⟨Z669,(R u34 Z1815 34),(R (R Z3016 u114 114) u126 126),Z669⟩,⟨(R (R Z967 u81 81) u91 91),Z2045,Z3505,(R (R Z967 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u53 Z1032 53),Z2093,Z3619⟩,⟨Z344,Z1225,(R (R Z2302 u47 47) u61 61),Z3902⟩,⟨Z565,(R u62 Z1516 62),Z2691,Z4165⟩,⟨Z724,(R (R Z1901 u97 97) u117 117),Z3117,Z724⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1109 82),(R u98 Z2151 98),Z3733⟩,⟨Z385,(R u18 Z1303 18),Z2356,Z3936⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),(R (R (R Z2804 u114 114) u117 117) u126 126),Z621⟩,⟨Z783,(R (R Z1979 u47 47) u55 55),Z3321,Z783⟩⟩,⟨⟨Z277,(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3801⟩,⟨(R u1 Z426 1),Z1407,(R Z2461 u64 64),(R (R Z4017 u27 27) u91 91)⟩,⟨Z651,Z1777,Z2922,Z651⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2021,Z3458,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z317,Z1197,Z2258,Z3857⟩,⟨Z512,Z1455,Z2630,Z4055⟩,⟨Z694,(R u98 Z1829 98),(R u63 (R u59 Z3024 59) 63),Z694⟩,⟨(R u18 Z972 18),Z2052,Z3542,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z997 82),Z2057,Z3568⟩,⟨Z329,Z1210,Z2266,Z3874⟩,⟨(R Z536 u27 27),(R u125 Z1482 125),(R (R Z2646 u119 119) u123 123),Z4075⟩,⟨Z707,(R u98 Z1840 98),Z3071,Z707⟩⟩,⟨⟨(R u65 Z127 65),Z1057,(R Z2111 u97 97),Z3641⟩,⟨Z349,Z1231,Z2329,Z3914⟩,⟨Z600,Z1534,(R Z2699 u114 114),Z600⟩,⟨Z761,(R u98 Z1936 98),(R u127 (R u125 Z3162 125) 127),Z761⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1120 82),(R u98 Z2160 98),Z3756⟩,⟨Z398,(R u82 Z1322 82),Z2368,Z3949⟩,⟨Z630,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z630⟩,⟨Z788,Z1997,Z3328,Z788⟩⟩,⟨⟨Z293,Z1182,Z2235,Z3826⟩,⟨(R u65 Z446 65),Z1433,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z4035 u27 27) u91 91)⟩,⟨Z658,Z1792,(R Z2962 u123 123),Z658⟩,⟨Z917,Z2031,Z3467,Z917⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1007 82),Z2062,Z3595⟩,⟨Z334,Z1215,Z2270,Z3879⟩,⟨Z545,Z1501,Z2678,Z4112⟩,⟨Z717,(R u53 Z1866 53),(R u59 Z3079 59),Z717⟩⟩,⟨⟨Z172,(R (R Z1074 u81 81) u117 117),(R u34 Z2125 34),Z3680⟩,⟨Z356,(R (R Z1282 u81 81) u91 91),Z2333,(R (R Z3923 u27 27) u91 91)⟩,⟨Z611,(R Z1549 u126 126),Z2753,Z611⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1943 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R (R Z775 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1153 u31 31) u55 55),(R u59 Z2180 59),Z3762⟩,⟨(R Z404 u80 80),(R u82 Z1329 82),(R Z2379 u126 126),(R (R Z3964 u27 27) u91 91)⟩,⟨Z637,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z637⟩,⟨Z792,(R (R Z2009 u111 111) u119 119),Z3341,Z792⟩⟩,⟨⟨Z302,Z1187,Z2250,Z3831⟩,⟨Z455,Z1439,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z4041 u27 27) u91 91)⟩,⟨Z664,(R u34 Z1801 34),Z2994,Z664⟩,⟨Z950,Z2042,Z3495,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1012 82),Z2083,Z3615⟩,⟨Z341,Z1222,(R (R Z2297 u47 47) u61 61),Z3897⟩,⟨(R Z559 u91 91),(R u62 Z1507 62),Z2682,Z4129⟩,⟨(R Z721 u80 80),Z1882,Z3091,(R Z721 u80 80)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1095 18),(R u34 Z2137 34),Z3697⟩,⟨Z380,(R u18 Z1293 18),(R u62 Z2341 62),Z3929⟩,⟨(R Z616 u80 80),(R Z1627 u31 31),(R u62 Z2768 62),(R Z616 u80 80)⟩,⟨Z780,(R u98 Z1950 98),Z3317,Z780⟩⟩,⟨⟨Z244,Z1158,Z2200,Z3794⟩,⟨(R u1 Z420 1),Z1337,(R (R Z2458 u47 47) u64 64),Z3971⟩,⟨Z647,Z1753,(R u59 Z2914 59),Z647⟩,⟨Z796,Z2016,Z3424,Z796⟩⟩,⟨⟨Z310,Z1191,Z2255,Z3850⟩,⟨Z498,(R Z1443 u91 91),(R u59 Z2603 59),(R (R Z4048 u27 27) u91 91)⟩,⟨Z670,(R u98 Z1826 98),(R (R Z3017 u114 114) u126 126),Z670⟩,⟨(R (R Z969 u81 81) u91 91),Z2046,Z3536,(R (R Z969 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u53 Z1038 53),Z2094,Z3620⟩,⟨Z345,Z1226,Z2307,Z3903⟩,⟨Z593,Z1527,Z2693,Z593⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1903 u97 97) u117 117),(R (R Z3118 u123 123) u128 128),(R (R Z747 u31 31) u47 47)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),(R u98 Z2152 98),Z3735⟩,⟨Z386,(R u18 Z1306 18),Z2357,Z3940⟩,⟨Z622,(R (R Z1631 u31 31) u64 64),Z2859,Z622⟩,⟨Z784,(R (R Z1982 u47 47) u55 55),Z3323,Z784⟩⟩,⟨⟨Z281,(R Z1178 u119 119),(R (R Z2219 u111 111) u123 123),Z3803⟩,⟨(R u65 Z434 65),Z1411,Z2472,Z4019⟩,⟨Z652,Z1780,(R u59 Z2928 59),Z652⟩,⟨(R u82 Z906 82),Z2025,Z3460,(R u82 Z906 82)⟩⟩,⟨⟨Z318,Z1198,Z2259,Z3858⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),Z2636,Z4061⟩,⟨Z695,(R u98 Z1836 98),(R u63 (R u59 Z3029 59) 63),Z695⟩,⟨(R u18 Z974 18),Z2053,Z3543,(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z998 82),Z2059,Z3582⟩,⟨Z330,Z1211,Z2267,Z3875⟩,⟨Z539,(R u125 Z1493 125),Z2647,Z4104⟩,⟨Z714,(R u98 Z1841 98),(R u59 Z3073 59),Z714⟩⟩,⟨⟨(R u65 Z128 65),Z1063,(R Z2112 u97 97),Z3644⟩,⟨Z350,Z1235,Z2330,Z3916⟩,⟨Z601,Z1538,(R u53 Z2710 53),Z601⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1937 98),(R u127 (R u125 Z3163 125) 127),(R (R Z772 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z227 65),Z1126,(R u98 Z2161 98),Z3758⟩,⟨(R Z400 u80 80),(R u82 Z1323 82),Z2370,Z3951⟩,⟨Z632,(R (R Z1658 u80 80) u128 128),Z2898,Z632⟩,⟨Z789,(R (R Z2005 u111 111) u119 119),Z3335,Z789⟩⟩,⟨⟨(R Z296 u66 66),Z1184,Z2240,Z3827⟩,⟨(R u65 Z447 65),Z1436,(R (R Z2487 u80 80) u128 128),(R (R Z4038 u27 27) u91 91)⟩,⟨Z659,(R Z1794 u97 97),Z2965,Z659⟩,⟨Z924,Z2039,Z3488,Z924⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1008 82),Z2063,Z3596⟩,⟨Z335,Z1216,Z2271,Z3881⟩,⟨Z547,Z1502,Z2679,Z4121⟩,⟨(R Z718 u80 80),(R u53 Z1872 53),(R u59 Z3080 59),(R Z718 u80 80)⟩⟩,⟨⟨Z184,(R u18 Z1077 18),(R u34 Z2128 34),Z3682⟩,⟨Z369,(R (R Z1285 u81 81) u91 91),(R u62 Z2335 62),Z3924⟩,⟨(R Z612 u80 80),(R Z1550 u126 126),(R u62 (R u53 Z2755 53) 62),(R Z612 u80 80)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1944 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1154 u31 31) u55 55),(R u59 Z2184 59),Z3763⟩,⟨(R Z405 u80 80),(R u82 Z1331 82),(R Z2380 u126 126),Z3965⟩,⟨Z638,(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z638⟩,⟨Z793,(R (R Z2010 u111 111) u119 119),Z3373,Z793⟩⟩,⟨⟨Z305,Z1188,Z2252,Z3832⟩,⟨Z486,Z1440,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z4044 u27 27) u91 91)⟩,⟨Z667,(R u34 Z1802 34),Z2995,Z667⟩,⟨Z962,Z2043,Z3496,Z962⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1021,(R Z2088 u33 33),Z3617⟩,⟨Z342,Z1223,(R (R Z2299 u47 47) u61 61),Z3900⟩,⟨(R Z562 u91 91),(R u62 Z1510 62),Z2683,Z4131⟩,⟨Z722,Z1887,(R Z3097 u64 64),Z722⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1103 82),(R u98 Z2145 98),Z3703⟩,⟨Z382,(R u18 Z1297 18),(R u62 Z2343 62),Z3930⟩,⟨(R Z617 u80 80),(R (R Z1628 u31 31) u64 64),Z2795,(R Z617 u80 80)⟩,⟨Z781,Z1955,Z3318,Z781⟩⟩,⟨⟨(R Z272 u2 2),Z1161,Z2205,Z3799⟩,⟨(R u1 Z421 1),Z1394,(R (R Z2459 u47 47) u64 64),Z3972⟩,⟨Z648,Z1764,(R u59 Z2915 59),Z648⟩,⟨Z797,Z2019,Z3451,Z797⟩⟩,⟨⟨Z314,Z1192,Z2256,Z3852⟩,⟨(R Z509 u66 66),(R Z1444 u91 91),Z2623,Z4050⟩,⟨Z671,(R u98 Z1827 98),(R u63 (R u59 Z3019 59) 63),Z671⟩,⟨Z970,Z2047,Z3538,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u53 Z1043 53),Z2102,Z3632⟩,⟨Z346,Z1228,Z2309,Z3906⟩,⟨Z594,Z1528,(R Z2695 u114 114),Z594⟩,⟨(R (R Z748 u31 31) u47 47),Z1905,(R (R Z3119 u123 123) u128 128),(R (R Z748 u31 31) u47 47)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1114 82),(R u98 Z2154 98),Z3738⟩,⟨Z389,Z1311,Z2359,(R (R Z3944 u27 27) u91 91)⟩,⟨Z624,(R (R Z1654 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z624⟩,⟨Z785,(R (R Z1983 u47 47) u55 55),Z3324,Z785⟩⟩,⟨⟨Z282,(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3806⟩,⟨(R u65 Z437 65),Z1413,(R (R Z2482 u111 111) u128 128),Z4025⟩,⟨Z653,Z1789,(R u125 Z2943 125),Z653⟩,⟨(R u82 Z907 82),Z2026,Z3462,(R u82 Z907 82)⟩⟩,⟨⟨Z320,Z1199,Z2261,Z3866⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z4067⟩,⟨Z702,(R u98 Z1837 98),(R u63 (R u59 Z3030 59) 63),Z702⟩,⟨(R u18 Z981 18),Z2054,Z3553,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z999 82),Z2060,Z3589⟩,⟨Z331,Z1212,Z2268,Z3877⟩,⟨Z542,(R Z1494 u95 95),Z2664,Z4105⟩,⟨Z715,Z1850,(R u59 Z3074 59),Z715⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1071 u81 81) u117 117),(R Z2115 u97 97),Z3651⟩,⟨Z351,(R (R Z1259 u17 17) u27 27),Z2331,Z3918⟩,⟨Z605,Z1540,(R (R (R u53 Z2721 53) u55 55) u61 61),Z605⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1938 98),(R u127 (R u125 Z3166 125) 127),(R (R (R Z773 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z231 65),Z1129,Z2170,Z3759⟩,⟨(R Z401 u80 80),(R u82 Z1325 82),(R Z2376 u126 126),Z3952⟩,⟨Z633,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2904,Z633⟩,⟨Z790,(R Z2006 u111 111),Z3337,Z790⟩⟩,⟨⟨(R Z298 u66 66),Z1185,Z2242,Z3829⟩,⟨(R u65 Z450 65),Z1437,Z2488,(R (R Z4039 u27 27) u91 91)⟩,⟨Z660,(R Z1795 u97 97),(R u62 Z2978 62),Z660⟩,⟨Z936,Z2040,Z3489,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1009 82),Z2064,Z3613⟩,⟨Z336,Z1217,Z2273,Z3895⟩,⟨Z551,Z1503,Z2680,Z4122⟩,⟨(R Z719 u80 80),(R Z1874 u33 33),(R u59 Z3081 59),(R Z719 u80 80)⟩⟩,⟨⟨Z185,(R u18 Z1081 18),(R u34 Z2131 34),Z3684⟩,⟨Z377,Z1288,(R u62 Z2337 62),Z3925⟩,⟨(R Z613 u80 80),(R Z1551 u126 126),(R u62 (R u53 Z2762 53) 62),(R Z613 u80 80)⟩,⟨Z778,(R u98 Z1948 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z778⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1155 u31 31) u55 55),(R u59 Z2186 59),Z3764⟩,⟨(R u1 Z408 1),(R u82 Z1332 82),Z2435,Z3966⟩,⟨Z645,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),Z645⟩,⟨Z794,Z2011,Z3385,Z794⟩⟩,⟨⟨Z308,Z1189,Z2253,Z3848⟩,⟨Z491,(R Z1441 u91 91),Z2594,(R (R Z4046 u27 27) u91 91)⟩,⟨Z668,(R u34 Z1813 34),Z3007,Z668⟩,⟨(R (R Z964 u81 81) u91 91),Z2044,Z3500,(R (R Z964 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1023,Z2091,Z3618⟩,⟨Z343,Z1224,(R (R Z2300 u47 47) u61 61),(R (R Z3901 u27 27) u91 91)⟩,⟨(R Z564 u91 91),(R u62 Z1513 62),Z2690,Z4137⟩,⟨(R Z723 u80 80),Z1893,Z3111,(R Z723 u80 80)⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1107 82),(R u98 Z2148 98),Z3726⟩,⟨Z383,(R u18 Z1299 18),(R u62 Z2345 62),Z3931⟩,⟨Z618,(R (R Z1629 u31 31) u64 64),(R (R (R Z2801 u114 114) u117 117) u126 126),Z618⟩,⟨Z782,Z1958,Z3319,Z782⟩⟩,⟨⟨Z275,Z1167,Z2211,Z3800⟩,⟨(R u1 Z423 1),Z1406,(R (R Z2460 u47 47) u64 64),Z3977⟩,⟨Z650,(R Z1770 u33 33),(R u59 Z2916 59),Z650⟩,⟨(R u18 Z891 18),Z2020,Z3456,(R u18 Z891 18)⟩⟩,⟨⟨Z315,Z1196,Z2257,Z3854⟩,⟨(R Z510 u66 66),(R Z1445 u91 91),Z2624,Z4053⟩,⟨Z692,(R u98 Z1828 98),(R u63 (R u59 Z3023 59) 63),Z692⟩,⟨(R u18 Z971 18),Z2051,Z3540,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1051,Z2103,Z3633⟩,⟨Z347,Z1229,(R u125 Z2319 125),Z3908⟩,⟨Z595,Z1529,(R Z2696 u114 114),Z595⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128),(R (R Z749 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1115 82),(R u98 Z2157 98),Z3739⟩,⟨Z391,(R u82 Z1316 82),Z2362,Z3945⟩,⟨Z626,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z626⟩,⟨Z786,(R (R Z1984 u47 47) u55 55),Z3325,Z786⟩⟩,⟨⟨Z287,(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3808⟩,⟨(R u65 Z441 65),(R Z1418 u27 27),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4030⟩,⟨Z656,Z1790,(R u125 Z2944 125),Z656⟩,⟨(R u82 Z910 82),Z2028,Z3464,(R u82 Z910 82)⟩⟩,⟨⟨Z323,Z1200,Z2262,Z3868⟩,⟨Z519,(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z4069⟩,⟨Z703,(R u98 Z1838 98),(R u63 (R u59 Z3035 59) 63),Z703⟩,⟨(R u18 Z983 18),Z2055,Z3560,(R u18 Z983 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
