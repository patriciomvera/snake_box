import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 90119) (lf 106115288719529) (lf 1693419988130267224) (lf 90119)) (node (lf 1237015) (lf 15638143177) (lf 3309875) (lf 1237015)) (node (lf 1417385) (lf 136903762026649) (lf 1277980) (lf 1417385)) (node (lf 1450033) (lf 7181262891) (lf 1450033) (lf 1450033))) (node (node (lf 11208351879) (lf 1531963) (lf 2072701) (lf 11208351879)) (node (lf 119307280507029) (lf 15906611405) (lf 3293509) (lf 119307280507029)) (node (lf 1035923583082487942) (lf 6241820701) (lf 128653061865496) (lf 1035923583082487942)) (node (lf 1080969475564880040) (lf 130307900154029) (lf 1080969475564880040) (lf 1080969475564880040))) (node (node (lf 13624270987) (lf 68723839311901) (lf 3285391) (lf 13624270987)) (node (lf 12550643867) (lf 16107839692) (lf 3473761) (lf 12550643867)) (node (lf 1400875) (lf 133606435250403) (lf 136351656640566) (lf 1400875)) (node (lf 4094107701) (lf 132506990739632) (lf 4094107701) (lf 4094107701))) (node (node (lf 3422773267) (lf 14228750536) (lf 3408159) (lf 3422773267)) (node (lf 1812127759) (lf 14564368533) (lf 3277173) (lf 1812127759)) (node (lf 11611234445) (lf 13282196222757367775272) (lf 133056342933606) (lf 11611234445)) (node (lf 101167352135846) (lf 68727597867123) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1204363) (lf 136901614297257) (lf 136905641238745) (lf 1204363)) (node (lf 3691192343) (lf 1663051) (lf 3506487) (lf 3691192343)) (node (lf 1368103) (lf 136354006106264) (lf 1572928) (lf 1368103)) (node (lf 62126769446957) (lf 129758144512202) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 13356032135) (lf 3959840795) (lf 8389369917) (lf 13356032135)) (node (lf 6789122479188201341064) (lf 183623811153990) (lf 3457359) (lf 6789122479188201341064)) (node (lf 3288670217) (lf 12839492372788570325020) (lf 138548666662936) (lf 3288670217)) (node (lf 100617462112403) (lf 139104127393965) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 112710479093899) (lf 1441187618913386528) (lf 3449251) (lf 112710479093899)) (node (lf 33537051025429) (lf 1522279351851835410) (lf 3359079) (lf 33537051025429)) (node (lf 129205167038635) (lf 1892455) (lf 128655343566906) (lf 129205167038635)) (node (lf 12148170901) (lf 7852679251) (lf 12148170901) (lf 12148170901))) (node (node (lf 12013707411) (lf 581639) (lf 3522847) (lf 12013707411)) (node (lf 1318945) (lf 188022394601542) (lf 3375481) (lf 1318945)) (node (lf 1433647) (lf 136904835915977) (lf 133056611369066) (lf 1433647)) (node (lf 1515577) (lf 136905641320629) (lf 1515577) (lf 1515577)))) (node (node (node (lf 4764803079) (lf 136901614280857) (lf 136905573990584) (lf 4764803079)) (node (lf 100615582834835) (lf 128656552321162) (lf 3375425) (lf 100615582834835)) (node (lf 96218610196615) (lf 14832787611) (lf 1982578) (lf 96218610196615)) (node (lf 106114751783081) (lf 1941613) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1812062219) (lf 12550815898) (lf 139104597410012) (lf 1812062219)) (node (lf 1946378259) (lf 1712209) (lf 3424599) (lf 1946378259)) (node (lf 11342766217) (lf 14832738461) (lf 133051376877596) (lf 11342766217)) (node (lf 102816619585683) (lf 62129722499121) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 122891) (lf 12953518240) (lf 3383707) (lf 122891)) (node (lf 121506840682651) (lf 6241820755) (lf 3342697) (lf 121506840682651)) (node (lf 129205167022219) (lf 127558852821158) (lf 138550948364346) (lf 129205167022219)) (node (lf 1499191) (lf 134706483716275) (lf 1499191) (lf 1499191))) (node (node (lf 14161436819) (lf 5436416071) (lf 3309861) (lf 14161436819)) (node (lf 270361) (lf 1777753) (lf 3539321) (lf 270361)) (node (lf 1360113478899384334) (lf 136905372803241) (lf 136355548954736) (lf 1360113478899384334)) (node (lf 66524279136281) (lf 139104933028021) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 9597689991) (lf 136901614182553) (lf 1024059) (lf 9597689991)) (node (lf 1253401) (lf 15906480331) (lf 3522881) (lf 1253401)) (node (lf 127005875364007) (lf 1663131) (lf 100065759117336) (lf 127005875364007)) (node (lf 132504104607913) (lf 132507057873101) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 11476770955) (lf 35738222026781) (lf 139104597410012) (lf 11476770955)) (node (lf 10404224881745549475850) (lf 7583965257) (lf 3293533) (lf 10404224881745549475850)) (node (lf 15637815465) (lf 193520221224992) (lf 126456051843126) (lf 15637815465)) (node (lf 1089971177462849682) (lf 1657386792527724592) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 1812111379) (lf 178126521466952) (lf 3522841) (lf 1812111379)) (node (lf 990879889489084564) (lf 14564368595) (lf 3457393) (lf 990879889489084564)) (node (lf 4094009387) (lf 1908841) (lf 136352327729216) (lf 4094009387)) (node (lf 101717107957927) (lf 134156727894194) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 99516339658901) (lf 14564270279) (lf 3457327) (lf 99516339658901)) (node (lf 106113677893785) (lf 729113) (lf 3391869) (lf 106113677893785)) (node (lf 96768768688294) (lf 1117020816129196200) (lf 138555109113976) (lf 96768768688294)) (node (lf 94300641436780481642561560) (lf 1135041812513849524) (lf 94300641436780481642561560) (lf 94300641436780481642561560))))) (node (node (node (node (lf 141838208024582) (lf 106115288719513) (lf 1693419988130267192) (lf 141838208024582)) (node (lf 1677910035) (lf 14564270217) (lf 3326259) (lf 1677910035)) (node (lf 1482921) (lf 136903761928345) (lf 1425454) (lf 1482921)) (node (lf 35737416622125) (lf 130307900334283) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13355835527) (lf 4094124083) (lf 8389566557) (lf 13355835527)) (node (lf 119307817394327) (lf 14832738445) (lf 3342661) (lf 119307817394327)) (node (lf 1035927981128999046) (lf 8389369933) (lf 131951596797976) (lf 1035927981128999046)) (node (lf 1466419) (lf 139104396091597) (lf 1466419) (lf 1466419))) (node (node (lf 11476885643) (lf 1581121) (lf 3293443) (lf 11476885643)) (node (lf 12550627475) (lf 16107839688) (lf 3490145) (lf 12550627475)) (node (lf 102816082665643) (lf 15705358563) (lf 138550679928886) (lf 102816082665643)) (node (lf 4094074901) (lf 132506990543024) (lf 4094074901) (lf 4094074901))) (node (node (lf 5570256915) (lf 1630279) (lf 3440927) (lf 5570256915)) (node (lf 157232310468630) (lf 16443482325) (lf 3309941) (lf 157232310468630)) (node (lf 15906218155) (lf 136905372803303) (lf 136354877866086) (lf 15906218155)) (node (lf 101167352135830) (lf 13724936101522781667380) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 9799024774) (lf 136901614297241) (lf 136905641238713) (lf 9799024774)) (node (lf 188435) (lf 1486246156249423882) (lf 3522871) (lf 188435)) (node (lf 56628540203047) (lf 1810643) (lf 1884262) (lf 56628540203047)) (node (lf 62126769446953) (lf 129758144512170) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 110512261243017) (lf 3959775259) (lf 68727329235005) (lf 110512261243017)) (node (lf 7969822186296669536392) (lf 183623811153934) (lf 3490127) (lf 7969822186296669536392)) (node (lf 7046897705) (lf 16980353237) (lf 100066027552796) (lf 7046897705)) (node (lf 133602945179827) (lf 1080994218401956012) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 112160656171146) (lf 1441187618644951072) (lf 3482023) (lf 112160656171146)) (node (lf 51129237069845) (lf 16309199059) (lf 3424615) (lf 51129237069845)) (node (lf 102816082649227) (lf 1612345298024710182) (lf 131953878499386) (lf 102816082649227)) (node (lf 16443154611) (lf 7852679219) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403111059) (lf 127007083520135) (lf 3178789) (lf 10403111059)) (node (lf 2214830105) (lf 188022394601494) (lf 3424633) (lf 2214830105)) (node (lf 26941189316623) (lf 136904835915945) (lf 136355146301546) (lf 26941189316623)) (node (lf 35737953558581) (lf 139104664576213) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 1543626759) (lf 106115288604825) (lf 136904768684216) (lf 1543626759)) (node (lf 100615582834823) (lf 6241787981) (lf 3440961) (lf 100615582834823)) (node (lf 127005338443943) (lf 14832722075) (lf 2031736) (lf 127005338443943)) (node (lf 132503030849705) (lf 68727060930667) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 5033287691) (lf 12550750362) (lf 16980541676) (lf 5033287691)) (node (lf 1946378251) (lf 663629) (lf 3490135) (lf 1946378251)) (node (lf 15637749927) (lf 16980353181) (lf 133052584837166) (lf 15637749927)) (node (lf 133603213631667) (lf 62129454063665) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 122887) (lf 12953452704) (lf 3375385) (lf 122887)) (node (lf 121506840682645) (lf 7852499029) (lf 3309933) (lf 121506840682645)) (node (lf 837765199746654346) (lf 1044962122311188646) (lf 126456722931776) (lf 837765199746654346)) (node (lf 1396146674501828630) (lf 134706483585203) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 29139004497941) (lf 5436416009) (lf 3326245) (lf 29139004497941)) (node (lf 532513) (lf 729173) (lf 3187075) (lf 532513)) (node (lf 1360112928808026126) (lf 136904835670185) (lf 138554572243056) (lf 1360112928808026126)) (node (lf 66524816023605) (lf 139104664330421) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 10134560903) (lf 7084382990303170461848) (lf 942187) (lf 10134560903)) (node (lf 84628054252200188107210772) (lf 13758980237) (lf 3547567) (lf 84628054252200188107210772)) (node (lf 127005338427527) (lf 120960373571738) (lf 102264782405656) (lf 127005338427527)) (node (lf 864788446912544936) (lf 132507057873069) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 13624254603) (lf 68723839311931) (lf 3162371) (lf 13624254603)) (node (lf 10537361555) (lf 925777) (lf 3318163) (lf 10537361555)) (node (lf 15637881001) (lf 193520221159456) (lf 128655075131446) (lf 15637881001)) (node (lf 1089973376486105234) (lf 1657386792259289136) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 3422724115) (lf 1679561) (lf 3244315) (lf 3422724115)) (node (lf 990879889489084556) (lf 16443416787) (lf 3482023) (lf 990879889489084556)) (node (lf 4094042157) (lf 66528037642343) (lf 138551351017536) (lf 4094042157)) (node (lf 101717107957911) (lf 134156727763122) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 117108525703317) (lf 15638012103) (lf 3506479) (lf 117108525703317)) (node (lf 10805805208) (lf 8120901657) (lf 3416479) (lf 10805805208)) (node (lf 96768768688270) (lf 1117024664621220008) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115288719541) (lf 1135043461982617780) (lf 106115288719541) (lf 106115288719541))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 1693419988130136120) (lf 1138823)) (node (lf 3691192343) (lf 15638012041) (lf 3359031) (lf 3691192343)) (node (lf 1482925) (lf 119311240331416) (lf 1490998) (lf 1482925)) (node (lf 35737416622121) (lf 130307900334251) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11208417415) (lf 4094124075) (lf 8389566525) (lf 11208417415)) (node (lf 101715631349909) (lf 15906480269) (lf 3342667) (lf 101715631349909)) (node (lf 1384489) (lf 6241755165) (lf 133051108442136) (lf 1384489)) (node (lf 11289920815357093109778) (lf 139104396091565) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 13624500363) (lf 35738222010417) (lf 3326211) (lf 13624500363)) (node (lf 12550627467) (lf 1728595) (lf 3514795) (lf 12550627467)) (node (lf 129204361732267) (lf 16242229475) (lf 105565599039546) (lf 129204361732267)) (node (lf 7852171285) (lf 132506722107568) (lf 7852171285) (lf 7852171285))) (node (node (lf 5570453523) (lf 598087) (lf 3473695) (lf 5570453523)) (node (lf 157232310468622) (lf 14832803989) (lf 3342709) (lf 157232310468622)) (node (lf 15906250925) (lf 132506789404873) (lf 138553901154406) (lf 15906250925)) (node (lf 101167352037526) (lf 139104933028083) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1006706695) (lf 106115288703129) (lf 136905574121688) (lf 1006706695)) (node (lf 188423) (lf 15772262603) (lf 3178809) (lf 188423)) (node (lf 10847144912192706764806) (lf 1810635) (lf 1917034) (lf 10847144912192706764806)) (node (lf 106114751783085) (lf 129758144315562) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 92369178402950) (lf 102816351084699) (lf 14020088509751603462204) (lf 92369178402950)) (node (lf 7969822190145161576584) (lf 183623811121166) (lf 3342675) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 14832803997) (lf 126454307012636) (lf 11879653543)) (node (lf 102816485367955) (lf 1135037413930401964) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 112161729912970) (lf 106115288670369) (lf 3514795) (lf 112161729912970)) (node (lf 51131384569883) (lf 16309182611) (lf 3211625) (lf 51131384569883)) (node (lf 129205167055019) (lf 128108608643239) (lf 133053390143546) (lf 129205167055019)) (node (lf 16443187381) (lf 64329148424243) (lf 16443187381) (lf 16443187381))) (node (node (lf 12013723795) (lf 13423403142) (lf 3195173) (lf 12013723795)) (node (lf 270365) (lf 188022394503190) (lf 3449251) (lf 270365)) (node (lf 11142049619144025096206) (lf 128108608430249) (lf 138554169589866) (lf 11142049619144025096206)) (node (lf 35737953558553) (lf 139104664576181) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 136902151184553) (lf 1024115) (lf 2617368583)) (node (lf 83573018345606) (lf 7315529805) (lf 3473729) (lf 83573018345606)) (node (lf 100616656707719) (lf 1728715) (lf 2064508) (lf 100616656707719)) (node (lf 132504104607919) (lf 13429734148749316948012) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 2885902347) (lf 102816283967642) (lf 16980541660) (lf 2885902347)) (node (lf 3959660571) (lf 7583965261) (lf 3539287) (lf 3959660571)) (node (lf 12416589993) (lf 139103053717661) (lf 102266795671606) (lf 12416589993)) (node (lf 133603213598867) (lf 1657386792527921232) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 385039) (lf 106115221553312) (lf 3424537) (lf 385039)) (node (lf 720662262378037388) (lf 6241820693) (lf 3285391) (lf 720662262378037388)) (node (lf 1053937981860438154) (lf 127558852591782) (lf 128655746220096) (lf 1053937981860438154)) (node (lf 1396146674501730326) (lf 133605898215603) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 46731190542357) (lf 7047028745) (lf 3162407) (lf 46731190542357)) (node (lf 4362346525) (lf 729161) (lf 3219847) (lf 4362346525)) (node (lf 97318524510375) (lf 1117024664621465768) (lf 136355683172466) (lf 97318524510375)) (node (lf 66524816023577) (lf 1135043461982863540) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11208302727) (lf 9150418326558640242840) (lf 942139) (lf 11208302727)) (node (lf 84628054252200188107210760) (lf 14832771277) (lf 3178821) (lf 84628054252200188107210760)) (node (lf 127005875298439) (lf 1810525) (lf 105563317338136) (lf 127005875298439)) (node (lf 1080961229026328744) (lf 139104127639757) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 10403045515) (lf 35738221977629) (lf 3187075) (lf 10403045515)) (node (lf 102814874558603) (lf 7583965261) (lf 3375457) (lf 102814874558603)) (node (lf 15637749897) (lf 193519952724000) (lf 131953610063926) (lf 15637749897)) (node (lf 1482805) (lf 132507057856689) (lf 1482805) (lf 1482805))) (node (node (lf 1812127763) (lf 1745097) (lf 3326235) (lf 1812127763)) (node (lf 990878240020267148) (lf 14832836821) (lf 3506545) (lf 990878240020267148)) (node (lf 7315267629) (lf 66528037642313) (lf 128658296356966) (lf 7315267629)) (node (lf 101717107859607) (lf 133605831098546) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 954862087250813074) (lf 14564335817) (lf 3522863) (lf 954862087250813074)) (node (lf 12886220956) (lf 8120901705) (lf 3383707) (lf 12886220956)) (node (lf 96768768655502) (lf 1925227) (lf 96768768655502) (lf 96768768655502)) (node (lf 101717107974297) (lf 2039929) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1204359) (lf 101717107875993) (lf 1693419987324829752) (lf 1204359)) (node (lf 204823) (lf 8560262142083443769480) (lf 3424567) (lf 204823)) (node (lf 12081004712) (lf 136354006204568) (lf 1523770) (lf 12081004712)) (node (lf 62126769446959) (lf 130307900137643) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13355901063) (lf 4094124059) (lf 8389500989) (lf 13355901063)) (node (lf 119307817394325) (lf 5436399631) (lf 3359055) (lf 119307817394325)) (node (lf 3825541159) (lf 8389369885) (lf 136349643374616) (lf 3825541159)) (node (lf 102816619602099) (lf 132507057627309) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 95118293049483) (lf 1441187618913452064) (lf 3350935) (lf 95118293049483)) (node (lf 1286173) (lf 5704933395) (lf 3539297) (lf 1286173)) (node (lf 102815948431499) (lf 16242262243) (lf 126456320278586) (lf 102815948431499)) (node (lf 12416622771) (lf 1990771) (lf 12416622771) (lf 12416622771))) (node (node (lf 10134659219) (lf 843847) (lf 3490079) (lf 10134659219)) (node (lf 157232310435854) (lf 16443416725) (lf 3252619) (lf 157232310435854)) (node (lf 1062946280693907596) (lf 132506789404841) (lf 131957099724906) (lf 1062946280693907596)) (node (lf 100617260679318) (lf 136905641320661) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 2617319431) (lf 136902151184565) (lf 136905574121656) (lf 2617319431)) (node (lf 450583) (lf 15772246155) (lf 3350935) (lf 450583)) (node (lf 100617059377319) (lf 1810587) (lf 1966192) (lf 100617059377319)) (node (lf 132503030849709) (lf 129207784521898) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1138699) (lf 12550815914) (lf 139104664527069) (lf 1138699)) (node (lf 1269787) (lf 183623408467982) (lf 3359063) (lf 1269787)) (node (lf 12416524455) (lf 16980353229) (lf 131951865233436) (lf 12416524455)) (node (lf 133603213615283) (lf 1135039063399170220) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1171471) (lf 12953518256) (lf 3547567) (lf 1171471)) (node (lf 88521223397525) (lf 133055135768722) (lf 3309929) (lf 88521223397525)) (node (lf 129204361715851) (lf 127558852821190) (lf 136351925076026) (lf 129204361715851)) (node (lf 1098979476296319124) (lf 7718199347) (lf 1098979476296319124) (lf 1098979476296319124))) (node (node (lf 12013756563) (lf 15436669062) (lf 3260709) (lf 12013756563)) (node (lf 4362346521) (lf 188021991850006) (lf 3506553) (lf 4362346521)) (node (lf 1360113478899417102) (lf 136905372803273) (lf 133057014022256) (lf 1360113478899417102)) (node (lf 66524816023607) (lf 139104933028053) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 4764852231) (lf 136902151184537) (lf 1024107) (lf 4764852231)) (node (lf 100065692762246) (lf 14027432139) (lf 3506497) (lf 100065692762246)) (node (lf 100617059360903) (lf 1728667) (lf 85772107743256) (lf 100617059360903)) (node (lf 132504104607917) (lf 139104396091627) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 10403029131) (lf 35738222026805) (lf 16980476124) (lf 10403029131)) (node (lf 3959644171) (lf 663625) (lf 3244381) (lf 3959644171)) (node (lf 11879653513) (lf 139103053652125) (lf 105565330604086) (lf 11879653513)) (node (lf 837769598330101906) (lf 1657386792527921200) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 9597698182) (lf 696397) (lf 3490073) (lf 9597698182)) (node (lf 8117288054694580748428) (lf 7852433429) (lf 3375473) (lf 8117288054694580748428)) (node (lf 1053944578930204810) (lf 127008761233574) (lf 131954281152576) (lf 1053944578930204810)) (node (lf 1396146124410372118) (lf 134156727894226) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 86321931657363) (lf 14027399367) (lf 3359023) (lf 86321931657363)) (node (lf 4362346521) (lf 991321) (lf 3375485) (lf 4362346521)) (node (lf 97318524477583) (lf 1080992019110232232) (lf 138554706460786) (lf 97318524477583)) (node (lf 94300641405253634983526424) (lf 1117027414004367540) (lf 94300641405253634983526424) (lf 94300641405253634983526424)))) (node (node (node (lf 10134610055) (lf 9150449853405299277976) (lf 876603) (lf 10134610055)) (node (lf 88520954929301) (lf 15906513101) (lf 3227973) (lf 88520954929301)) (node (lf 819750800968704134) (lf 8389369941) (lf 126454038577176) (lf 819750800968704134)) (node (lf 1080969475564880044) (lf 139104127639725) (lf 1080969475564880044) (lf 1080969475564880044))) (node (node (lf 11476787339) (lf 35738221912093) (lf 3227907) (lf 11476787339)) (node (lf 10537361547) (lf 14027423944) (lf 3440993) (lf 10537361547)) (node (lf 8560118009301034123400) (lf 1859683) (lf 133053121708086) (lf 8560118009301034123400)) (node (lf 7852171315) (lf 132506990739664) (lf 7852171315) (lf 7852171315))) (node (node (lf 5570224147) (lf 1745101) (lf 3359007) (lf 5570224147)) (node (lf 990879889489035404) (lf 16443449557) (lf 3539313) (lf 990879889489035404)) (node (lf 11879686315) (lf 13282160193960348811304) (lf 131956831289446) (lf 11879686315)) (node (lf 100617327796375) (lf 2007157) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 954862087519248530) (lf 15638077641) (lf 3277107) (lf 954862087519248530)) (node (lf 160532187676712) (lf 8120901657) (lf 1245208) (lf 160532187676712)) (node (lf 96218677297294) (lf 59930564976683) (lf 96218677297294) (lf 96218677297294)) (node (lf 136901614297269) (lf 66527500640313) (lf 136901614297269) (lf 136901614297269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ee28181870a11 0x13222bec27d04c1 0x13f422f44c989fa 0x12422c0c4910aff) (w 0xbfc291458389fa 0x54400545858ae2 0x126622784988b0f 0x125a2c4c2ff09fd)) (q (w 0x162e233824b089a 0x13aa2c6c0af0461 0x1646249858f89da 0x13c22c4c5890a25) (w 0x164e2348405089e 0x12fa2cac4fd08ed 0xcf4275c4eb09da 0xcf22ccc4050b2f))) (q (q (w 0x15fc25e459b81e6 0x13a22cfc0e70b3b 0x13f425e45a189fa 0x160e2c184768b47) (w 0x10122d0c5a10909 0x96c1bd45a589d6 0x16a622684ee8b4f 0x5fa2d5c44f08d1)) (q (w 0x50411945ad829a 0x3940b780af0b5f 0x1146228845f08ee 0x79222fc1b303c5) (w 0x92a23bc093022e 0x136c23245b1830e 0xffc1dd45b388f2 0x12f426b824b067a)))) (q (q (q (w 0x1041c643ff8922 0x58c21945b582f6 0x16e61cb83be8b6f 0x39a2ddc3e507b5) (w 0x41a2c0c2490b02 0x131426145bd841a 0x12a22e0c4970b7f 0x131425544a989b6)) (q (w 0x112622484868957 0x2ee05d80bf0015 0x2fe21b816504a5 0x11e2243c2130b79) (w 0x13f424244798896 0x16a62d4840489b7 0x12422e1c5910809 0x113424445c589b6))) (q (q (w 0x12c627684b08b8f 0x172e17685c988c6 0x13a4257c4fd095d 0x173e22484628b9b) (w 0x12ca227c44f08f9 0x634129447d8b52 0x174608c81e68b53 0x15022e9c32f04c1)) (q (w 0x12bc25e45d585ee 0x13e22ecc2ed0baf 0x113423344f989f6 0x119e0998106889b) (w 0x11fa27dc18d020d 0x110623781a50882 0x111e07f844708e5 0x1042239c03d02fd))))) (q (q (q (q (w 0x64427d447f87ca 0x93c0af822e89f7 0x104c1f484668bb7 0x10c11744678822) (w 0x165425e45dd8462 0x17862e082488bbf 0x5e22f1c14b0015 0x5341c645e5829a)) (q (w 0x17a60ca824e8bcf 0x12f4253c4fd094d 0xf9420644fd855a 0x17b625484648bd7) (w 0x39a2f7c4fb04a5 0x4641aa45f18b96 0x17d608c817e8be7 0x14c629882390a99))) (q (q (w 0x8ca2fbc58b01cd 0x1fa239c14b08e6 0x16cc07345f98392 0x9fc1bc45fb82e2) (w 0x8ba1bcc3c30782 0x6c40f145fd834e 0xa041e245ff8122 0x112c26c460184fa)) (q (w 0x404082821c8897 0x8cc03781b889b3 0xeb2302c22f0c07 0xa7e1e283c1053e) (w 0x8ba1d6c1b10461 0x71c11846078346 0x182e0af81068c13 0x5fc0a18135020d)))) (q (q (q (w 0x13cc21d460d82fa 0x3fc001846b0c1f 0x184e1ac84028c23 0x92230ac2e100fd) (w 0xa2c1c16f0b06 0x101a21dc43d0876 0x55a21ec1d50b42 0x185e0bf817d02be)) (q (w 0x18660f681ef0a4d 0xafa30dc1f10809 0x18761e083c304fe 0x10c230fc3df0869) (w 0xcac2e94621872e 0x91c2e281d28ba7 0x188e0e584348b8b 0x6e2312c2db059d))) (q (q (w 0xe4421b46278396 0x18ae1b283be8c53 0x143a316c2e3086d 0x15ec287462f830e) (w 0xfee1fd83d88c63 0xee2319c1f10ab1 0x13b426543938726 0x18d6080821e8997)) (q (w 0x67a31bc2fb0809 0x8d20cfc1a10202 0x4ec1bb41a18346 0x5fa31cc40d0822) (w 0x11e40b7463b829e 0xc307849c8c7b 0x4d410e449d84b2 0x79a307c25304a2)))))) (q (q (q (q (q (w 0xb7c218463f8366 0x190e13c826c8c83 0x13722f0c5e10671 0x8400544dd898a) (w 0xbe419c4645807a 0x103409d84108c8f 0xf2c22080fe8c93 0x17241754441837e)) (q (w 0x21c07145c981c6 0x19360d983dc8c97 0xd52327c1a903c5 0xf5a328c27f04ee) (w 0x173c07346538682 0x904123465583a6 0x72c1e983f68caf 0x170e2e182468cb3))) (q (q (w 0xcf232dc3630789 0x94232ec2ed0bae 0xd641e2465f81f2 0x7d412584070302) (w 0x198e02282908cc3 0xcf2332c1cb045d 0x199e072859d8b3a 0x101a334c0b501c5)) (q (w 0x165e1ad82ff0b2e 0x192c04382f90b95 0x19b61ce83888cd7 0x12ca261c4dd0985) (w 0x74a26ec1d30b8e 0x85408345c78b9e 0x19be2ce80e28b9f 0x23c2e5c5cb01c5)))) (q (q (q (w 0x19ce15b833c8ce3 0x19d608a820703c9 0xe3a251c4a304b1 0x168c2424677867e) (w 0x12ce26284b2890b 0x168e26384990cad 0x75c245c49b0915 0x19e615d83b88caf)) (q (w 0x7840f180250241 0x19f604780e28cf7 0x138a33fc209020d 0x9641f184a10976) (w 0xd44097841289c7 0x71c083468186d6 0x127e24f82588d07 0xd3c1a8802904d9))) (q (q (w 0x1a1e1b1840c8d0b 0xdda344c3e50861 0x4cc1bb468b8272 0xfa40d583da86ef) (w 0x1a3e019828a8d1b 0x100212cc4a104b1 0xdc408344a189d6 0x20423480e68d23)) (q (w 0x13f419e44698936 0x1a5604781d28d27 0xce234bc32b0861 0x65c08345a38b46) (w 0x1a6e036800a8d33 0x8d234ec363077d 0x7d42e1469f815e 0x1a8e13182ac8d43))))) (q (q (q (q (w 0x1a960f1802503c1 0x17e2353c2050821 0x90c318406980d2 0x18c604986748bf3) (w 0xa221c4430005 0x10fc0014445888a 0x10fe23580fe8007 0x3fa235c46d01fd)) (q (w 0x11c407f446d88de 0x1156276845481ff 0x116222bc4c508ad 0x13cc23a44598936) (w 0x11ae27a846a88df 0x127a001c4e70005 0x1354236447189ce 0x11d625d84b888db))) (q (q (w 0x962221c4bb0885 0x123c22e42598976 0x120e247848288bb 0x1962222c48f0889) (w 0x3c4335448f85b6 0x127e02181548937 0x120225cc199020d 0x173417544818886)) (q (w 0x65c25c44bb880a 0x135624581d2898b 0xb6e1ec82db07b9 0x1112273c3a5020d) (w 0x13b6073808d0116 0x101a279c44b0771 0x6041ac824b0b22 0x8c227ac3c3077e)))) (q (q (q (w 0x21c2e445918366 0x12ee04484ba8b9b 0xbaa2e7c20f0b9d 0x7c425d46598112) (w 0x19ae30f84048977 0x134a33ac4af09d2 0x19821cac39504b2 0x118c2bf858f0922)) (q (w 0x19861f7843089a7 0x1782354c0af0cf9 0x4ac1af46ab81ea 0x1ab614e82be8257) (w 0xcd619a833704c1 0xd3a320c2dd0c81 0x72c118436586ca 0x9ec13b83be8d5f))) (q (q (w 0xf0c13f83c08d63 0x1ad61a083888d67 0x111235bc3ed07b1 0xab415480330026) (w 0x17c16484ad0027 0xa42019c2e905da 0x4ac202405f8532 0x12dc194412b8802)) (q (w 0xa341c4429188e2 0x1a3c15444018732 0x170419c42a9855a 0xbc21d4471848e) (w 0x12de0e58106805f 0x1a3e062828f0635 0x9ee1ab827b06a1 0x1aaa35cc0c10461))))))) (q (q (q (q (q (q (w 0xa042dc42398472 0x2f411946ab84fa 0x8ca35ec1510d77 0x6cc0f046bf8292) (w 0x198e33182348d83 0xcc6198832d04c1 0x47a361c205049d 0x1b161a8834f0052)) (q (w 0x79c0f281c70375 0x1b261b782608d8f 0x1b2e1a782790d09 0x1b36181830104c1) (w 0x15f2367c21704a9 0x104a14ec2dd053a 0xa34336457d842e 0x1b461cf84368cdb))) (q (q (w 0x1972369c3f10869 0x2a36ac0f1010e 0x6c40f343ad875a 0x1b660ff84108daf) (w 0x1b6e08381a70461 0x41a36ec3f1020d 0x6c400546df86e6 0x1b8e0d381068dc3)) (q (w 0x1b62372c2b10789 0x174c34446d987d2 0xfa40d783da8d13 0xe661cc82608dcf) (w 0x18e612e83ef0c71 0xcea374c3ef04c1 0xbe432c46eb8b3e 0x174c33082608cb3)))) (q (q (q (w 0x39405984ec8cc3 0x1bb626183b889db 0x111a275c4eb0671 0x3920c4c1890316) (w 0xf340e9418b815e 0x1bbe04780e6879b 0x982378c0c50015 0x19061cb86ab0c82)) (q (w 0x130e1da84c30679 0x41a250c4a10679 0xe8c21b46ab839a 0xdac10c84128de7) (w 0x1bde12f83aa8deb 0x104237cc3c30bf1 0x21432a46fb87e2 0x1bfe1f684348dfb))) (q (q (w 0xfe2380c3a50b9d 0x1c16207870385be 0x1c1e08181050339 0xd0a14dc29b0099) (w 0x1c260a6817d0236 0x168a385c14b0465 0x7d42a045a3864e 0x1c3e0a682348e1b)) (q (w 0x11c2388c341071d 0x3fa238c2ff03ea 0x8ca07fc183030a 0xb641eb47138182) (w 0x534119471585be 0x1c561a087148e2f 0x17c22ebc5d70b35 0x44c1a845f1810e))))) (q (q (q (q (w 0x1c6e0d7822e8e33 0xc1e183825d0611 0x982184c20d04a1 0x1c54365871d8502) (w 0x44c0bc47158682 0x8cc037822e8e3f 0x1c8e25e83388e43 0xee2392c10902e1)) (q (w 0x42421e47278722 0x10f61a7835706b2 0x1ca6080818f06f1 0x1cae0a0844f02dd) (w 0x6da14bc297057d 0x6de1ee83d70396 0x792396c163020d 0xa841d7472f8232))) (q (q (w 0x75c0a081a08e63 0x1cce0cb824e8343 0x1cd6010802306ad 0x10da395c72b098d) (w 0x18041cc43a98752 0xefe1b783be8733 0xf941eb830b0869 0xe2c14c838e8e6f)) (q (w 0x130e15d84c28533 0xbaa39cc2670be1 0x2d4297473b811e 0xc9c19c473d8a96) (w 0x1d0604285f68e7f 0x14223a1c2cb04c1 0x23c32a474581e6 0x1d2615d82aa8e8f)))) (q (q (q (w 0x19160bd864502f1 0x19123a5c143020d 0x1d3e119874d8e42 0xb8c1fb47518286) (w 0x24c0f347538866 0x13ac20241e7822e 0x1d5613d826c89d7 0xd422a9c2670aa5)) (q (w 0x4bc0bc47578682 0x1d6e0838759826a 0x1d4e1cf87530da1 0x185a316c62d07ed) (w 0x1ca230bc17f028a 0xe7c1c5475d874a 0x8ca3b0c1450ebf 0x1d9608387638286))) (q (q (w 0x8ba152c2a50099 0x18b41fa4767838e 0x18b61cb83c087eb 0x8c23b4c609020d) (w 0x14423b5c6090372 0x182a1f0c51507c2 0xf94219476d826a 0x2b430a80a88edf)) (q (w 0x1dc615083aa8c2b 0x1dce21a8433029a 0x5f23bac1cd0ece 0x5341c7477789f6) (w 0x1dee0a687588ef3 0x10d23bec21504a9 0x9423b8c4330ee2 0x940be47758eea)))))) (q (q (q (q (q (w 0x1e0634d877f803e 0x41a3c1c1e503c2 0x10da3c2c193031e 0x1e260b187878ba6) (w 0xdda3a8c1650ea1 0xdde20784110502 0xb06160825b0585 0x8c2161c2f70b31)) (q (w 0x1e2e0e586650086 0x1e360b1816502f1 0x55a3c7c2bb0675 0x4043ac817d007e) (w 0xee20abc135025e 0xcf4260844b0c52 0x1e461cb84368c53 0x93a3c9c3630781))) (q (q (w 0xe5c2194795842a 0x1e66147800a8f2f 0x10da25dc2fb0975 0x814209479b863a) (w 0x1e7e17c85208f3b 0x93a3d0c2f90a49 0xfc0bc47a3831a 0x78403681ba807f)) (q (w 0x53c2da47a583ca 0xfe01f817c8b6b 0x37c21b80370549 0xb7c1cc403781b2) (w 0x37e209829f081e 0xb7e09c813302f9 0x1a6a14fc371053d 0xe6611882330296)))) (q (q (q (w 0x19923d3c21704a1 0xaec19e47a9829a 0x96c12f83048f57 0xee01d829a84bf) (w 0x1a5a14dc0f90611 0x4143a9430987d6 0x1b5617c86d48d2f 0xa7a3a9c1050ee9)) (q (w 0x3dc238429f8202 0x136626c824e88e3 0x41a1fdc2db07f5 0x7ec127477585be) (w 0x159613385648f5b 0xdda33fc1ff0cfd 0x19121bbc1e50232 0x9ec1bd46458086))) (q (q (w 0x1e8c083427b86a2 0xe2c14c83ae8f5f 0xebe3aa83568533 0x8c23aac14502f1) (w 0x127c11847b180d6 0x1ece1c283c0893f 0x8ba3dac3a5086d 0x199408347b782c6)) (q (w 0x17f40ba824e8f73 0x1eee0c8824e8bfb 0xd6c20147bd842a 0x1f060a6874e8f7f) (w 0x2c605980b10889 0x78a059c1b3045d 0x11160d986c1004a 0xfda3e1c3f50865))))) (q (q (q (q (w 0xfde3b887c30dee 0x104a37bc0fb04a1 0xfe213ec27f04fa 0x5fa1fcc1b3034e) (w 0x5943e147c5822e 0x5941c547c787ee 0x4640f047c98532 0x79405180948f97)) (q (w 0x1b8c09c812d0f3a 0x1f3611886c304a2 0x1e723e7c2b10559 0x99c01947058e0a) (w 0x103c38184128067 0x1d6e3b3875a8e07 0x1f46103810f03c9 0xf041e283a3057d))) (q (q (w 0x1f560cc824e8fa7 0x3ea3ebc1a903c1 0x15323ecc1e50126 0x1f6e286841f0836) (w 0x93c21983bd081d 0x93c0cb87d50dba 0x1f561f2840e8dbb 0x1b723eec41f0a0d)) (q (w 0x173c36e47018e02 0x10cc20583c08b9f 0x1c042e781970dba 0x173e043851a8817) (w 0x1b7604780870a31 0x158a380c5df02dd 0xaba2b1c5410216 0x7523efc26700aa)))) (q (q (q (w 0x6bc35b47e1811e 0x1d7e0a4875e8fc7 0x17ea3f2c1490165 0x120c27247e780aa) (w 0x18bc2bd85568907 0x1b8c2fe81e089cb 0x93c3d18191020e 0x8bc0ec81788af7)) (q (w 0x18be0d983da8bfb 0x1e3231ac1050c69 0xc7c12c47e98232 0x1fb6147838e8fd7) (w 0x1faa17ec2fd0ce5 0x24c0f243238646 0xb7c13d4673823a 0x1cd41d747eb86a2))) (q (q (w 0x1fc61b1840e8fdf 0x5f23f9c10903ad 0x71c2f447f5809e 0xcec1c8879a8fef) (w 0x125c22585bf0772 0xf7c3094495892a 0x1fe62bf80e48f37 0x1fee2bf822901c5)) (q (w 0xe8c1b886cd0825 0xf9421a47fd8432 0x1acc217840c8fff 0x165a400c36f0c02) (w 0xa8413045978576 0x942150c3c30c02 0xe743444803841e 0x1cda402c3030d9a)))))))) (q (q (q (q (q (q (q (w 0xb4c1f148078682 0x202e328862a9013 0xa82406c3970785 0x16cc0b742a185ba) (w 0x57c0b2838c901f 0xf141d386c89023 0x1c940f243a78786 0x160424880810b2a)) (q (w 0xfc3c046c98492 0x1c9608c872f03c2 0x1e0a3c0c1cd0865 0x1d740834783807e) (w 0x198620086608ebb 0x1a2a409c0910015 0x1a2e23f87d50502 0x1f543ff82810669))) (q (q (w 0xc7421a433588fe 0xda41818412902b 0x43c3d248178416 0x42404081e49033) (w 0x37c1e0481b81ce 0x20760f7824681bf 0x2aa240c4810349 0xa9406e481f803a)) (q (w 0x20862d7816e854b 0x1e0a2cfc59f0679 0x52c35d4823822e 0x209641186bb8016) (w 0x66c413c15f0465 0x91c21583388337 0x124425e842b880a 0x20a6231857f0b1e)))) (q (q (q (w 0x16fc24884e90855 0x8c2215c48909b6 0x19f40e980af0346 0x7bc414842b011e) (w 0x142428a80e90a0a 0x117c288442b85ee 0x16ac07384150102 0x1054288445f898e)) (q (w 0x1b6a416c6c11057 0x20b4099823302c6 0xaec28783c3078a 0x15422f833d0562) (w 0x117e41285030182 0x11de2ff84770d75 0x3040cd812d1059 0x3a407e845f08ee))) (q (q (w 0x6cc415419b8bfe 0xbdc0cd842a88ef 0x144a35dc5150a26 0x58406e442b8856) (w 0x3f406088258466 0x10ac10381fd020e 0x2e2416c6bb014a 0x1bba001c00308b6)) (q (w 0x16cc0b9445b80aa 0x424040814101ce 0x16ce0f081e3046a 0x8ca417c1630465) (w 0xadc27e415182a2 0x15aa27ec26505fa 0x106c2b648318836 0x1dd63ba85028adb))))) (q (q (q (q (w 0xb2405c845d0959 0x18400140b980c6 0x11760a685028593 0xc403180170005) (w 0x1bbc33e873b05da 0x12f42578505011e 0x140a256c2210672 0x13c084816b02fa)) (q (w 0x184240416b8302 0x16fc153833a80c3 0x75c0b58249092e 0xc411081eb00c2) (w 0xb240e94481802e 0x12bc17780170902 0xc405c808f09b6 0xf0c28740178442))) (q (q (w 0x60415883b10722 0x13dc124833b085a 0x19f400b8491097a 0x10441ef85050dde) (w 0x105425682f105e6 0x75c0298060802f 0x924123816b03d6 0x1cec25a84990916)) (q (w 0x1dd2164c031011e 0xb24178841300aa 0x19f402780310172 0x88400b831f0dde) (w 0x143200bc505082a 0xc8c07f82c988ba 0xce4176833d04e2 0x92412381eb011e)))) (q (q (q (w 0xec414a839484e3 0x576216833b02ba 0x17e414ac3710789 0xcf413882b102f2) (w 0x9c61248181082e 0x17e40bc814d0a19 0x9c4178841306e2 0x75c12481090302)) (q (w 0x11242588491097a 0x23c20b84630afe 0x5e0d18107002e 0x8cc138c1490a19) (w 0x141420b80c7002e 0xb3c18d40178462 0x374208803b0602 0x1e40d781cb035a))) (q (q (w 0xedc28740c7820a 0xbc4209835906e2 0x12f40e98339048a 0x11942bf84490896) (w 0x15416441ad88c6 0x23c0d686ee8593 0x9c408341ad8a0a 0x109c11982c9035a)) (q (w 0x105c06380170852 0x3a4063c2310346 0xb3e047850484e3 0x1c8a138c2711059) (w 0x9c2177c57f05e2 0x171c33e42718182 0x41a18fc08f0603 0xc8e11980dd02c2)))))) (q (q (q (q (q (w 0x84410c80a50182 0x29628a882d04e2 0x24c178881f03c9 0x82c2ff800b0336) (w 0x1b8a05ec0bd019e 0x29c0f28133104a 0x82c208840f0146 0x33e3188322814f)) (q (w 0x2c119803901b9 0x29c1fc807b019e 0x8c410585ff034e 0x1454052882d017a) (w 0x1ee1b880de8073 0x1784263816b0cad 0x72c20882f10672 0x91431e40a58346))) (q (q (w 0xf7c0ae40a788ca 0xbc417a82f30822 0x124425e82490672 0x2f6230857f09f2) (w 0x140a01cc03901f9 0x29c37740cf8eca 0x29e04780550caa 0x29420882ef0ddd)) (q (w 0x1972052c08f0396 0x57613282f5056e 0xd6084803502e5 0x1fca01cc0390a11) (w 0x8c321416b8892 0x99633e85048337 0x1bba0b5c16b08c5 0x18c1754271809e)))) (q (q (q (w 0x104424682f10876 0x13ec0de81cb03f2 0x424093801502fa 0x75c0e9804f0062) (w 0x90c04786ef0cfa 0x144a031c3fd0346 0x7e619c81bd85ee 0xbbe28083270a29)) (q (w 0x66403d42f383f2 0xbd615d850e80f7 0x15f417a83630a15 0xc8e19d833905e2) (w 0xc8c1cac3270a01 0x112425e81d70216 0x23c37784630afe 0xec60d180550a0a))) (q (q (w 0xbc43fb86910af9 0x10b619d833905ea 0x122c25780630a09 0x18e26384bd0b56) (w 0x1e8c03183950859 0x85c04c83b10a06 0x5043dc40638a2a 0x15f4208817306e2)) (q (w 0xc8c17a82f10216 0x11e425e833b0672 0x85c37784650afe 0x85c2ed80550a0a) (w 0xcec2f482f48647 0xb2434f4395842e 0x16ac28286ef0cfa 0xc8c2818395098e))))) (q (q (q (q (w 0x18c1778515082e 0x8ca031c0f901d2 0x1bbc33e82c9015e 0x105c282832381d2) (w 0xbcc26385ab0a2a 0x18e07c806301d2 0x41a1cac827049d 0x1a9c099800b0f16)) (q (w 0x176c05180930afa 0x14521d8c1e303c2 0x10ee031842d88ee 0x80c2ff83b10072) (w 0x8d21d8c03900c6 0x15405785030bc6 0x131c2d580e701c6 0x24c0f1808105e6))) (q (q (w 0x3a41d8842d03c6 0x18c10185ff01f2 0x50433b40398072 0x1f7c0b9834b0512) (w 0xd52031c10b04ce 0x109c0d643b186d6 0xb240d18107002e 0x105c28641ad882e)) (q (w 0x1442213c1490593 0x10540d6845d835e 0x142428a831d084e 0x3f4068823301d2) (w 0x12140e941ad8072 0x6b60d6842a884f 0x10ae07e80d10461 0x1be20d6c039035a)))) (q (q (q (w 0x604083814302c6 0x124419d824b0562 0x74c24484db0b7e 0x150a230c1a3011e) (w 0x11842824477882e 0x3f428480d10466 0x7a401c831d01d2 0x11860d682190422)) (q (w 0x1184240c30f0461 0x16fc0fc44618072 0x141404781d30912 0x7a401c831d01d2) (w 0x12040d684610346 0xb8c1fc41ad8072 0x117c2b6857685c7 0x4cc371815f0292))) (q (q (w 0x103c17880a303ca 0x6cc074820b0822 0x8cc0d682e30362 0x1692171c03901a2) (w 0x144c17b833907c2 0x7a401c831d01d2 0x6b417181b30d76 0x10ec01c842b01fa)) (q (w 0xe601c830f0462 0x6b60f680890b89 0xb74171c2810609 0x1d1a16ec411081e) (w 0x1c3428c43e180aa 0x18cc28e442b8c32 0xbe427f443b8c32 0x118602a80e688bf))))))) (q (q (q (q (q (q (w 0x8442084485810e 0xe7402644ad87e2 0x2403b815501ba 0x1ffc21b81b902c6) (w 0x1a942ee800a809b 0x1860df806089ef 0x1b4c026c04d0461 0x3f438983330182)) (q (w 0x1696187823289f3 0x171e0b185c5886a 0x176e08281630c05 0x6e400481550e41) (w 0x17762ed877107e2 0x15ba24fc49f045d 0x127a2f1c5670836 0x120421b46038f6e))) (q (q (w 0x13e627c80388c33 0x504319c7010675 0x18f621b8233063a 0x1412321c3030ba5) (w 0x19de289865783de 0xc6c022838702a9 0x8c421b848f105e 0x1c4c19980c1086a)) (q (w 0x116e22d85408d23 0x61c15d84f308c9 0x18a222dc57108b6 0x164a279c1870576) (w 0x13cc29e867d03de 0x2bc187861f05ee 0xaec24a85b089e7 0x7bc1f04495830e)))) (q (q (q (w 0xffc2ca816e87c3 0x14f402a81870576 0x8c40a081a307c2 0xe4422d84f30466) (w 0x10d4247831a87c3 0x116e34880fc87ff 0x17a247c03909f2 0x189418d8045070e)) (q (w 0x30421a87ff086e 0x19e202fc7130666 0xa3c1c644f3830e 0xe402f80fc851f) (w 0x123e247820b0bfe 0xfda27cc7fd0781 0x20bc3e145878b0e 0x164e11881070366))) (q (q (w 0x16ca312c20703fa 0x106c2ae45b380aa 0x20c42ba46298ac2 0xe4247845a8aeb) (w 0x1254161855888b7 0x58c05985e30576 0x10dc3da86d107be 0x164c083830f086a)) (q (w 0x4042c9448f83d2 0xe3e1e8838e892b 0x18ca173c2e700d1 0x18ce28182f509ca) (w 0x19e635986ad0785 0x17063c785c10b61 0x131c11985ab0315 0xbd4319833b0282))))) (q (q (q (q (w 0x13602682328c67 0x114612584510921 0x128e19283210945 0xbf234fc31d0675) (w 0x39412c857f097a 0x15411e80cd01fe 0x41a17ec321064a 0x106428a43258da2)) (q (w 0x5ba35dc5070d5b 0x201c28546f9844a 0x12a4286851100c6 0x107c20e84cb08f2) (w 0x154377846308ca 0x29a031c5070a0a 0x144c40e82250446 0x154377857f0922))) (q (q (w 0x1cec03284408447 0x6142c784b1080a 0x17dc3a384630306 0x15417b81ef0dde) (w 0x128a032c08f0a9e 0x116c2834225888e 0xce415b84a28883 0x11342df84ed0b36)) (q (w 0x10743ff85108997 0x110435680fd0666 0x1ffc321847e8883 0x154364841d0a62) (w 0x8ac3fc44ed8416 0x8ae12485830922 0xf1413384a70f9d 0x13341ac835f097a)))) (q (q (q (w 0xbf423584070672 0x13bc27e823d048a 0x60417b80550996 0xbf60c28183030e) (w 0xd7e23284790df1 0x1541af822701c9 0x154074822b8456 0xd6415884a086bf)) (q (w 0x1884316880d07be 0x1454199841f0a1a 0x17e428982f70832 0x3a407e835f0302) (w 0x116c28184410a0e 0x1106402847e86bf 0xa5a1afc35f0a11 0xe5c1c6880d0d66))) (q (q (w 0x12861b1841288b7 0x41a277c7b7020d 0x10dc298c4ef0bb6 0x6bc24f45db8ffe) (w 0x104415186cc8c87 0x84435780d901aa 0x108c2e140d580f2 0x51c11940d98852)) (q (w 0x20bc0a4838a8547 0x2a417080688853 0x9f41d342e1815a 0xc7419683310c66) (w 0x8cc0b0815f01b6 0xcb606080d5020e 0x5c356c08f0a85 0x15407984e50b02)))))) (q (q (q (q (q (w 0x31c35640178a06 0xc0c0c083310b02 0x5c1b8841301be 0x404060850300aa) (w 0x29c282401781e6 0x8cc0d18141018f 0x15419680170462 0x30406a80f30a06)) (q (w 0x1acc319401786be 0x57c06d831d0662 0x304417823302c2 0x1bbc0f7882881ab) (w 0x3cc17b85050a2a 0x5c06dc0550a26 0x1b4c02640178a06 0x13606086910666))) (q (q (w 0x15407980d5020d 0x30430482190a06 0xd7c026801701b6 0xdc42af40178a06) (w 0x424085813f06d6 0x1340d08172809b 0x11e44108181030e 0x1bbc23184650892)) (q (w 0xcb2026c0f3011e 0x2a06ac20b01e6 0x39c02e808d005e 0x11ec246844d01ca) (w 0x160c0b781c103ee 0x74402a80f308a2 0x2c35e829e805f 0x18c401781810bf2)))) (q (q (q (w 0x8cc0a080d5024a 0x17fc1fe80550132 0x17c28180c10416 0x1b6a02ec20b0bfe) (w 0x10b4118405f8182 0x17434880c101ab 0x2f200bc35f002e 0x3cc28083270482)) (q (w 0x1b4c2ed405d882e 0x39402e8515017b 0x3cc02a80af061e 0x174377850481b7) (w 0x160a02ec05501e6 0x31e02a80f3018e 0xafc083882f0785 0xc741978801014a))) (q (q (w 0x141428a80a7017a 0x50406381810bf2 0x3cc11882330346 0x140c02e80db0a06) (w 0x504272816e814b 0x6e4301822f072e 0x11e428187ff086e 0x30c07284650a2a)) (q (w 0x15407980af061e 0x1f4a053c1030a06 0xdc402684130506 0x6042fc85050a2a) (w 0x68c0a080c6809b 0x29c02682310466 0x140c02a805d014a 0x2f41208514809b))))) (q (q (q (q (w 0x15fc24882470a02 0x3cc057830f01ca 0x1d1c282405d80aa 0x17407982310346) (w 0x15402681e90432 0x127a026c0170a06 0xf841cb87b5096e 0x1762818437086a)) (q (w 0x296079881d0a25 0x8fc02e81250449 0x23c0ae80a5047a 0x7e41798491061e) (w 0x3942bf84bd0a02 0x3cc2818055015e 0x17602680170a0a 0x14042fc82fd0a25))) (q (q (w 0x11e42488821014a 0x3cc37784650afe 0x174282850300aa 0xb82026c04d002e) (w 0x24c35281e5003a 0x60414f85f880bb 0x5440838125005e 0x3cc2d981a7028e)) (q (w 0xff437882330282 0x2a052c00b0a06 0xdc427c40a78546 0x49401781810bf2) (w 0x17fc1fe85030132 0x17fc053402f8416 0x8cc0a0802e814f 0x140c2d980a70dc6)))) (q (q (q (w 0x1bc4052820b01e6 0x82c02e85ff0132 0xbe1af8017009a 0x3942bf84bd05e5) (w 0x29607980af0133 0x30c062805d0015 0x81c0fe848e814f 0x3cc1af80a5014e)) (q (w 0x354052c50300aa 0x29e00b804d005e 0xac26384690151 0xcac2e981f900d2) (w 0x55402283ff063a 0x164c3e18587072e 0x1742ff80550466 0x16cc0d384950366))) (q (q (w 0x29c31280f30a06 0x5c1af802f014a 0xae35d8017809a 0x140c01580f300c5) (w 0x1e4054402b802e 0x19ec0ef80ac805f 0xfbc1308817050a 0x82c36684130822)) (q (w 0x13619b83a8808b 0x13419a80450f49 0x11610581050202 0x104c20886df0dd1) (w 0x18e10586cd095a 0x104c23f81330f49 0xde03c803680d3 0x1f52034c069020d))))))))) (q (q (q (q (q (q (q (q (w 0x78c0f281bb0266 0x2c02480d70142 0x82c03481070c62 0x4c40544049866e) (w 0x1dc048810703ca 0x7401740498092 0x24c31881e5020e 0xdc1058048803b)) (q (w 0x114031801d0176 0xac35d83330416 0x1e9200ec01706be 0x1acc3c986890242) (w 0xbe0828101074a 0x18c01bc32f0de5 0x6042fc820b005e 0x3cc281850709da))) (q (q (w 0xac105805d0d76 0x7600b835f003a 0xae07980650a69 0xac28280f30445) (w 0x12dc21a402b8a06 0x79401a8442805f 0x39c040808d0116 0xd622785ab01ca)) (q (w 0x3cc28180550455 0xacc1698290808b 0x101440483388093 0x118c2bf858f097a) (w 0x138420e822701ca 0x8ec12282f708da 0x6140c180f3046e 0x99c095405d80aa)))) (q (q (q (w 0xca416882d305d2 0x166c19c82b30946 0x133425a84c709e2 0x11ac2238475006a) (w 0xbdc0f481f301fe 0x13f40c28183030e 0xce201ac0f300aa 0x16fc265859b0092)) (q (w 0xd412385c3092e 0x3cc02a84fd05ee 0x144c022805d0832 0x5c00e802b0a0e) (w 0x20bc37140178a06 0x154281401d8786 0xd61c082aa8057 0x11610883e90821))) (q (q (w 0xce25384af0065 0x1262b984170acd 0x20341cb827f0f0d 0x5c284405d8c5a) (w 0x18e1f4840e802f 0x10da032c2c50635 0x1512034c389061a 0x1bc31e4079883a)) (q (w 0x127c1f885dd0372 0x1812037c5030ee2 0xbd4037810502be 0x9440c080e900aa) (w 0x5c20587db049e 0x1cac119406f8a06 0x22e18e830f0672 0x127c0e584b907ed))))) (q (q (q (q (w 0x22c21b843502ca 0x3a402a857505ee 0x1f6c12782510302 0x1be281801700de) (w 0x8343ed85310f85 0x5c03782170426 0x22e20a856c80df 0x2362b484170aed)) (q (w 0x1bc046806f0115 0x22e20d850c80df 0x84c106869904a5 0x1f74286408d84a2) (w 0x152c3df854e8143 0x4b41a840a58a8e 0x107c2b540a78272 0x3b428040a98a9e))) (q (q (w 0x2f608287708177 0x121c05f815f0b49 0x1312063c25104a6 0x1ed206ac1970c86) (w 0x121c06bc3a50cf2 0x5ba06dc0d5049e 0x12f422784a7006a 0xbdc2b14035898e)) (q (w 0xbc405580810fce 0x143402a8035067a 0x1dc40ce82e7026e 0x140c07c80e9093e) (w 0x93c345818105ea 0x1bc05080c701b6 0xc3c21b4035802e 0xd406fc39502ca)))) (q (q (q (w 0xd60508017049e 0x1dc40ce83d1014d 0x93c01a80df093e 0x5c03780a101b6) (w 0xf5c18b882e806b 0x13bc30c40a78866 0x5cc161856281bf 0x8cc2638141089e)) (q (w 0x3fe18e830f0676 0x131c085c5ab01c9 0xcf43a385d48243 0x10dc41780af0242) (w 0xf7c06f81a301fe 0xbd402a8343014e 0x3fe2e38432814f 0x50419d85df02e5))) (q (q (w 0x49621b8167063a 0x13c41da84030ae1 0x20bc057810b09be 0x1402581250722) (w 0xdec084811f04b6 0xf44362827b06b2 0x29c06f80ff07be 0x84c106824d090e)) (q (w 0xbd401a81e9042e 0x3a407c805501b6 0x2840378503018e 0x10642a44035802e) (w 0xd4025c515082e 0x5c06a8252814f 0x29c01a806f0072 0x31e243865e80df)))))) (q (q (q (q (q (w 0x1bbc28a83930a75 0x130402485ab0896 0x15405d82f3098e 0x94c0c080c705ea) (w 0x140c01a806f0f4e 0x2ec04c406f802e 0x15411980af0182 0x94c3d3806f02be)) (q (w 0xd40538503002e 0xd601a80a70072 0x127a037c69f086d 0x2660cb84c5034e) (w 0x80c12740a7849e 0x5c01a8099018f 0xa8c3e640998142 0x13dc049869b018a))) (q (q (w 0x1f1a06ac2030bfe 0x17fc27b80d50366 0x62a06ac203049e 0x1b8c23d8395089a) (w 0x794084812d02e2 0x1c1c02a80d503c6 0x93c128818101d2 0x5c01a82030a06)) (q (w 0x95204cc0990142 0xe412840d58072 0x80c050809901b7 0x158a01ac017006a) (w 0xbc417b83550afa 0x5c4156833d04c6 0x15fc23c84a9097a 0x94400b409988ca)))) (q (q (q (w 0x1408f86508217 0xe341a281530c56 0x41c18685d307da 0x6640cb84370866) (w 0x1aec1cb8069049e 0x144208fc017006a 0x6f419e41258882 0x2d4072857f097a)) (q (w 0xbd420e81250a02 0x3e407480350a0e 0x42c08f850300aa 0x4e404c410b802e) (w 0xc7421b839f033a 0x12f40b8833b0212 0x3a4232857f08f2 0x60417a850300aa))) (q (q (w 0x42e08586ba8133 0x41c22d86b30f11 0x84c1cb808d049a 0x10642bb408d841a) (w 0x10542a6411f883a 0x1ad408fc11f0aa2 0xf0c3598379052e 0x83410981070736)) (q (w 0xd4085808d042e 0x42c10684c5002e 0x2d4280408d802e 0x12fc2c780a50242) (w 0xd0402a82f50676 0x10cc18e83df07ea 0x41c1cf8069086e 0xd412980e901f2))))) (q (q (q (q (w 0x140c106821303d2 0x5c0858217011a 0xc3405f40a58d76 0x9340ce88110d76) (w 0x42c109808d014a 0x116a046c017006a 0x35412784870292 0x18143888378814b)) (q (w 0x1afc0a4839b0632 0x85c109820d020e 0x72c30c40a5814a 0x65c1cb8433020e) (w 0xd404680a50332 0x5c04680db002e 0xd40528197090e 0x2042052c08d002e))) (q (q (w 0x93c0ce86bf0632 0x2940468017006a 0x204401c8252817f 0x1afc18783190da2) (w 0x5c01a80bf0b7a 0x26419140bf811a 0x10d204cc37d0a7a 0x8bc1878319071e)) (q (w 0x18f206ac2330c0a 0x3941dc80af0722 0xbd412880e90132 0x165426b847b089a) (w 0x15406a814102de 0xe412781810a06 0x2fc10982510206 0x5c01a808d014a)))) (q (q (q (w 0x78c35288128073 0x7943ec869a811b 0x11ec2df833a8133 0x18ac084816d0562) (w 0xe341a281e10282 0xc342e983ed0396 0x10dc2198107063a 0x3a4281839700d2)) (q (w 0x93c0cb818104a2 0x20408485fa80d3 0x60407481e303c2 0x140c1288055049e) (w 0x29600b80390406 0xa3c1de879d05e5 0x12f40c0816f0282 0x39c232857f08f2))) (q (q (w 0x204051805501d2 0x2fe10181e50132 0x1a9c36683450801 0x72c0d582030fe2) (w 0x16fc17940d5820e 0x36c23d817081b7 0x2fc08480d500aa 0x197c0cb8069014a)) (q (w 0x154127818101d2 0xd401c820304a2 0xaaa034c503002e 0x11ec255805505ea) (w 0x23404c810902e2 0x594408828f0512 0x154034819d02be 0x94432f824f0302))))))) (q (q (q (q (q (q (w 0xe410180350a06 0xee42874069802e 0x5bc0a0838d0722 0x39c232844b08f2) (w 0x1e6402a80bb05ea 0x4b40f280810122 0x197c12781810332 0x18c410180350a06)) (q (w 0x5e00b803900d2 0xd608283ed0ee1 0x147201cc2dd0869 0xba034c0f301e2) (w 0x3c427f402f8f6a 0x3c40768516811b 0x121415d859c8133 0x2fe20f851a814b))) (q (q (w 0x199a06ac41f0a95 0x146c02a82bb016a 0x157a06dc5170a46 0x5c37b40ed84ce) (w 0xf7c329410b82d2 0x18dc2b785670abe 0x107420f82c504ce 0x118c2e6849b0b1e)) (q (w 0x12142b8854b0e7a 0x5a400b80db014a 0x41c0cb80d681b7 0xd6c28f40d781b6) (w 0x9ec05284c30a4e 0x1b441a383910bc6 0x1b8c0d98437005e 0x164c06f830f03b2)))) (q (q (q (w 0x5c2c481e901ae 0x7ec102820102d2 0x5a400b80990216 0x26617a8598805f) (w 0x162429380a50ae1 0x5a400b85890132 0x10dc273843507be 0x65c30e40998666)) (q (w 0x262026c04d074a 0x7a40fd82050402 0x206c0b84099805e 0x1ba052c44f0b56) (w 0x136026816505ea 0x1f6a037c5890671 0x10d43c883ed014e 0x102c083806f063a))) (q (q (w 0x1340b48017033a 0x1612026c24f098e 0xc7420984370e4e 0xbd419e833b05e2) (w 0x137c02681990272 0x60402a80a5098e 0x5a400b8099049e 0x5a400b808d005e)) (q (w 0x7fc37d402f8a12 0x1be2428528809b 0x17a04cc2f50679 0x3041ca405f832e) (w 0x5c07d805f033a 0x93c12886bb02d2 0x29617c852880bf 0x30411886990039))))) (q (q (q (q (w 0x8140fd809905e6 0x5c2c4833d0562 0x17c10286bb02d2 0x3041ca86da803b) (w 0x9440b4801701f6 0x1bc20b852080bf 0x41c06086bf090a 0x7ec2d58169002e)) (q (w 0x1aec00e84c700be 0x57c0c5823280df 0x1bc07d8253020e 0x16ac0b4801700aa) (w 0x74263805f03f6 0x3042d7401d8d76 0xcf4263844f02de 0xbd40b480170b12))) (q (q (w 0x3ec360870500aa 0x6040cc812d0272 0x40c1008251049e 0x1aec0b48017003a) (w 0x14240b48017011a 0x3542b3401d805e 0x17e00f863e805f 0x1572037c0550e71)) (q (w 0x7204cc547083e 0x11c06e40a78486 0x35620a8514808f 0x35e2b984150add) (w 0x36e02a82bb0b3d 0x10da085c5d30da1 0x5940ce412181a2 0x4b6048864e824b)))) (q (q (q (w 0x139209bc2670a15 0x1b43d8414782d2 0x546189823280db 0x168a03dc40b00f5) (w 0x107428840f581ea 0x57c0aa41538a0e 0x59e0fd825082c3 0x14520b6c2670a8d)) (q (w 0x107428341718592 0x2fe05f852082e7 0x153a0c1c0870cd1 0x40c40c4185883a) (w 0x65e05385028317 0x9520ccc2f70a9d 0x1ac1cc419d8322 0x108c2f041a1812a))) (q (q (w 0x10642a241bb884a 0x7de1c8843883e7 0x6263c781890945 0x1492102c14f0fd9) (w 0x1ca2105c5210836 0x1c2c1d6420d8736 0x89604585108447 0x5b2115c41b0a21)) (q (w 0x8d20b6c5650832 0x10ec29b42358296 0x8ee0798554846f 0x67211ec1f10879) (w 0x16a4083819d8426 0x5c07cc0f90536 0x90e3fd84d4847f 0x1d2a122c4c7097a)))))) (q (q (q (q (q (w 0x9561198231035e 0x118213fc1130761 0x4e40bc4283810a 0xa460c0874e850b) (w 0x92a14bc4550925 0x4d434542918522 0x164402180b28537 0x1b8c3b381e2853f)) (q (w 0x1d640f242a3820e 0x5fa151c2a3021e 0x6c40ef800b003e 0xafe00f87c48557) (w 0x14e2161c0550be1 0x1d1c28c42e18e8e 0x48e010812285cf 0xd841db837f0515))) (q (q (w 0xab415782b9056a 0x11bc086800104d2 0x111c21f84a509a2 0x11e4254816f02b2) (w 0x119409381c10896 0x12143f385810bee 0x60c38055010e 0x62a086c5ed0e91)) (q (w 0x203c0734127826a 0xb5402c849c82b3 0x16c414b809a82df 0x1a740b2865a8383) (w 0xa2e1cd879284d3 0x20c04d805901c5 0x20e004864480b3 0x118c2c7861f0c6d)))) (q (q (q (w 0x163c335429783ea 0xaf427142ad88c6 0xd740dd82d3038a 0x101c202833d0672) (w 0x124c24b858f0b7e 0x61c0fa85b10382 0x6ee1f98430830f 0x13ca0e0c2bb0d25)) (q (w 0xcf4260844b03ee 0x120c0d241c58576 0xaac0f241a587c6 0x7de0a6810f03c2) (w 0xabe1ef82c50c5d 0x41a0fec1fd03c5 0x1d9c30242b58da6 0xaf6140840e8573))) (q (q (w 0x198211bc42b046d 0x174c21a42d3872e 0xbf63b3841085e7 0xd3a186c10f0f05) (w 0xbaa189c68504ee 0xd42191c2fb010e 0x9ee13d87ef05be 0x16ac2c680ef0c95)) (q (w 0xc9e10087ba85bf 0xf12109c2130cbd 0xecc19e432986ce 0x124425e84070496) (w 0xcae231857f0b1e 0x1d3a03fc2e500fd 0x18a172c143031a 0x8c1364063841e))))) (q (q (q (q (w 0x9b600b8304841f 0x4e402786a306a9 0xcb6089871f02fe 0x8c4198c31707b9) (w 0x48c0bc4335835e 0x1c40dc412382f6 0x5943b782b880e3 0x53414841b982be)) (q (w 0xe7414685e68523 0xae63328432851b 0x5f41a98277041d 0x83e1b381130652) (w 0x95413bc31107b5 0x942194c103035e 0x129219bc2530eda 0x95c16382a90026))) (q (q (w 0x129c257803305d2 0x99c19e84bd083e 0x56c0e186108027 0x16404d8129001a) (w 0x91c073809d0496 0x5fc01e82aa8067 0xccc07d403d83be 0x56e0c9871e8253)) (q (w 0x1e8c0c681430bf9 0x95e08784728387 0x144412b81f70115 0x8aa0fbc10f0d82) (w 0x8ae286877f0c7e 0x8ac00581a10dad 0x1d6409a814b029a 0x43e08781f7040e)))) (q (q (q (w 0x52e40681390b71 0x41a0d0c1ed0e81 0x3bc37e41f78572 0x1bb419d422b83da) (w 0xaa61ef84ea84af 0xaae1e583cf0975 0x70215cc4af0cb1 0xa7415042c780aa)) (q (w 0xafc087860a853b 0x76c37081a71046 0x99c07885f0821f 0x18a410582a180aa) (w 0x29c0cf42bf8a06 0x4fc28182bf0b72 0x4fe14082f104fa 0x944092812101f5))) (q (q (w 0x4862058395049e 0x67e0b283bf033d 0x8cc0a0805502b1 0x99c2e54141861e) (w 0x10dc41780af0c52 0x67c1d381470282 0x1d7c04681210a06 0x1c0c1a2813f020e)) (q (w 0x6cc178828106aa 0x9c00d81df0102 0x9740ed827d021e 0x6e0d386e10126) (w 0x99c2b3879f0381 0x15428886290836 0xd143af808d0a06 0xdcc1b78369020e)))))))) (q (q (q (q (q (q (q (w 0x6c208841307f2 0x9740ed810f0366 0x6e0d386e10126 0x149429987a10541) (w 0x1bc2af41218ac2 0xfbc17881c50a46 0x19b42e982610c72 0x2942b282c6827f)) (q (w 0x4fe00e813f0ae6 0x29429485650585 0x294169813e814b 0x82c3cf806e814b) (w 0x105420d80a50c52 0x6c08781210a06 0x1b841a28093011a 0x4294406f8366))) (q (q (w 0x740e880d71056 0x41c1b185030216 0xd5c1aa836b068e 0x6c046806f0692) (w 0x69c0d983fd021e 0x1b84013809303be 0x1406282228003 0x25200dc5030002)) (q (w 0x400281b1002e 0x3ea000c01b02d2 0x15ec281401b8d22 0x5341c5401d814e) (w 0x1b6036800a80df 0x8040fd81c3020d 0x1f6a00ec01d032e 0x1f2c0ba83450716)))) (q (q (q (w 0x1e043d681cb03c2 0xaa204ac43307da 0x17ba052c7af03d2 0x80c2c480a501d2) (w 0x10dc18e80950f5e 0x25600e83270866 0x41a052c30b07ad 0x24c09440a7864e)) (q (w 0x42e17a825681af 0x18ec02782f50dd5 0x43c06b800a821f 0x79404087d701d2) (w 0x17a40e580bd02ce 0x7ec0f08623063a 0x73c21782a4817b 0x78c07d806b00ce))) (q (q (w 0x19e00581a9025a 0x17a41ce80350fb5 0x74193810703f6 0xd141024035812a) (w 0x3ea035c43507da 0x10bc0e780d3013e 0x42a035c1e300d6 0xeac0358623063a)) (q (w 0x4640c080e9006a 0x2f408b85e900ce 0x41c0b381fb0f5a 0x143c04a8391064e) (w 0xc9c08381fb0bd2 0x10bc03e8046806b 0x20c3ed83d905b6 0xe7c1a181050012))))) (q (q (q (q (w 0x15c2d4818d01f6 0x45c0c6816302f6 0x1e343f4820303b2 0x7404a80350f46) (w 0x6ac0fe40358a26 0x99c2ec8338808f 0x151c28d85cf01e2 0x144419f83fa80cf)) (q (w 0x1324133841d0696 0x4142858339097a 0x1f607485a880d7 0x2560bc81450095) (w 0x4243d181d900d5 0x1f40c682f7012a 0x1ae00e80350a26 0x66403382030f45))) (q (q (w 0x15a033c01d00d6 0xd64035c3550046 0xce425f858f080e 0x1e0c0f482030b12) (w 0x19c08c8777007e 0x1f40c681050a26 0xac41e182f480cf 0x101c2c784bf067a)) (q (w 0x7a401185f306b2 0x1fa402b81190f06 0x4643bb818d007e 0x80c2c4807d020a) (w 0x8e08c818d0f06 0xa1c1d087430635 0xb404185b50082 0xc7418380570582)))) (q (q (q (w 0xc9c1068375068a 0x5140bc811704de 0x19c011818d0686 0x8e0c680c70a26) (w 0xb600e80350095 0x8140bc811700ad 0x8c0c6802d028a 0x634025814502f6)) (q (w 0x1b0a011c01d006a 0x47a011c023031a 0x72c0d58377006a 0x7ec00e81e30fee) (w 0x7401a86ba805b 0xb2c05182e2806b 0x47c34686d900c6 0x1060168035003a))) (q (q (w 0x1341f880a30071 0xb40fd80350082 0x29a016c1fb04a2 0x8e0cb802d0046) (w 0xbb2016c12f0ed1 0x10617c80358112 0x12e11781510c45 0x18fa000c00103c9)) (q (w 0x17a013c029004e 0x41430240218042 0x13617b83388053 0x454104800103c1) (w 0x17e14f806c8003 0x18e112844503c6 0xeaa033c0b30449 0x17cc21c83bd0b4e)))))) (q (q (q (q (q (w 0x5541a183290e12 0x4141f686b703fe 0x9c00280630206 0x552013c2250042) (w 0x1403181dd0c1a 0x5c401382250042 0x7431a400580ce 0x160498063000a)) (q (w 0x14000872d0edd 0x19c1128171004e 0x1932000c22500be 0x2c08e8343062e) (w 0x164431f80c50186 0x1552000c2250002 0xa002c545083e 0x89c018800d0192))) (q (q (w 0x39c02c809d0136 0x12642d58459048e 0x3bc2e482eb096a 0x4050401d810e) (w 0x28435c80ba8003 0x105c079855a8043 0x3ac0c140278476 0x19e07781a080c7)) (q (w 0x1ea036c75100dd 0x8b401e406f842a 0x1ee0c9820e807b 0x5ea03ec2ff030d) (w 0x4040374083829a 0x24e23b853a80df 0x1a54202801500c1 0x1bba00ac0310fc2)))) (q (q (q (w 0x15e2030c0030062 0x69204ac56b082e 0x74c0df82d700b6 0x2240f8861b0136) (w 0x12d4245845905f6 0xbaa02dc4af09d2 0x9dc21a409f8cea 0xbdc27540a38462)) (q (w 0x2ce27d8160814f 0x4bc09d806b0eed 0x10dc0b1872d093e 0xd0c059824f0902) (w 0xfb411782310086 0xcc40b882250146 0x10e05082250462 0x8d200ec2fb0039))) (q (q (w 0xc44118406b818a 0x5c405083e5086a 0x144a059c513044a 0x89405981710b76) (w 0x2f608680e68167 0x1412063c6630635 0x64c1e040d78002 0xe8c3da810706ce)) (q (w 0x2cc0f780d681d7 0xaec2c6866e81df 0x3ae17b80eb0aae 0x3bc29b808f002e) (w 0x8dc13083430042 0xfb41f583dd0086 0x8940b880a107b6 0x3be05983fd0002))))) (q (q (q (q (w 0x140c27885ab08c1 0x23c17b80eb080a 0x16ac35440eb8a6e 0xbdc20284f10462) (w 0x14f41d184f481e7 0x17542cc82b10576 0x3bc1fe80eb01e6 0x10c010800104c2)) (q (w 0xfac1ee834307be 0x28405983db07da 0x992075c22502e2 0x2bc0108001055a) (w 0x284075825b018e 0xd52077c0b302e2 0x118c08d858f0c26 0x17542c4867d002e))) (q (q (w 0x8400080ef07fa 0x2bc05983db07be 0x314061800b04d6 0xd0c050825b018e) (w 0x3be075822507ba 0x46c1aa836d01bd 0x9ac0778237002e 0x31c06280c30016)) (q (w 0x10c00080eb04b6 0xff41ed83ed0142 0xf741a181710166 0x31e0508481044a) (w 0x122c27480150ddd 0x172425a84af0b56 0xbdc059401585d6 0xf1c06b808f002a)))) (q (q (q (w 0x2841108021044a 0x195c06382c50166 0x10c28480010166 0x560c087f48003) (w 0x1c7a010c7c902f5 0x1a2021c7190272 0x48a059c0e90efa 0x2402b40c7828a)) (q (w 0x7bc2b840d7800e 0x1bf206fc53d0aae 0x3ae29b851d00aa 0xeea077c0fd0c29) (w 0x23c29c40f38576 0x14d420e853e81fb 0x12f40c482488217 0x60414e410d8922))) (q (q (w 0x191c26384990496 0xc0c00280bf01ee 0x102c2f581e90c82 0x96c18e81530faa) (w 0x1a0c2dd400586de 0x3de15d8556817f 0x2fa087c39f0edd 0x4561f2847f0c92)) (q (w 0x51c2e082390a5d 0xe143ac850301d6 0x19fc14d80b30ede 0xb740f480bf042a) (w 0x43c08a82f10d9a 0x294283831d0682 0x14197833307ca 0xc2c2dd81a30ba6))))))) (q (q (q (q (q (q (w 0x1635d80a102a6 0x296074819d0e89 0x1aea059c1930529 0x160a980050ffe) (w 0xbac174826701f9 0x3ae0c9830c817f 0x1e12052c0a50119 0x3f639287cb0356)) (q (w 0x10d2087c11304f5 0x6bc0004115839a 0x9cc0b74117844a 0x41c14d8794823b) (w 0x8c284411f8e36 0x4b617b86a08243 0x1faa09fc2630081 0xa620a0c7350236))) (q (q (w 0x1c6c1a2414780da 0x20c0ca84fb0042 0x5340a34083829a 0x54617b873e828f) (w 0xbb20a9c803066d 0x18120acc26705ee 0x8c0a687790096 0x9400f85ac8097)) (q (w 0x960f881d4803f 0x2e201ac2fb0069 0xd9c3d941618062 0xc4a0adc07b02b6) (w 0x56a0b3c26906c6 0x71c2e8415b8326 0x18603080e282d3 0x5be1a084010e29)))) (q (q (q (w 0x1f043a7822d0001 0xb9c37e850482eb 0x7a412980e90346 0x5d41188023049e) (w 0xfb40514175809e 0xb4097822d020e 0xb40ba817c805b 0x121c12782e50e9e)) (q (w 0x1dca016c24f05ca 0x634083871b07da 0xb601681950322 0x199a062c0c50e2d) (w 0x3ec17a80ab05e2 0x46c2d6804f0032 0xd14062800b003e 0x8bc39081c90096))) (q (q (w 0x1c5c0a680af01a2 0x3a401684350ee2 0x6440838753049a 0x1ea40004019832a) (w 0x64408380190396 0x182418781148033 0x35c060876a803f 0x41c097817d01f6)) (q (w 0x93c1298487003e 0x6601680230032 0xb400c81430051 0x52411240198046) (w 0x1362014c0230052 0x8c2db815f07ca 0x94c0dc860e805b 0x12e082802304a2))))) (q (q (q (q (w 0x10dc3ff812509b1 0x1a52062c1010046 0xbdc28284050b42 0x10cc0d183df0a26) (w 0x7a410b8165045e 0x4141288253066e 0xc7c28241158046 0x10dc18e80a682eb)) (q (w 0x68c117816382c6 0x7a408a80e902ea 0x58c119417b8046 0x454074817b015e) (w 0x2bc0ba416383d2 0x28c2db81a30466 0x8c014816307be 0x144c0f4811501d2))) (q (q (w 0x12f40fc40a3842e 0xc7401182650afe 0x8cc21b876f015e 0x28c127815f02ca) (w 0x28e014811501d2 0x314068c0d101f5 0x8cc02580190e66 0x31601480a3005a)) (q (w 0x41410e80d10ffd 0x12c06282330202 0x8c01480a3005a 0x1cdc1c2811e8053) (w 0xf943b78771100e 0xcda016c40b0052 0xb401186050252 0x93a051c3f10097)))) (q (q (q (w 0x12c08181c7024a 0x102c05184330032 0x8bc06881528097 0x3ea025c04b0462) (w 0x181419b82310182 0x12c369802d0046 0x5541c3831a8147 0x189c038822d0012)) (q (w 0x10dc36986050146 0x8c016804b086a 0x183a014c0290032 0xa40118251003e) (w 0xa400c801a803f 0x6600c8017003e 0x144200dc4db08a5 0x574251401f87ba))) (q (q (w 0xa602980e10162 0xda4083876304d9 0x14a2025c6cb06d6 0x5c038c521082e) (w 0x1224259865904aa 0x104434081e90d2a 0xb1418b82cb0096 0x1cdc04981a307ae)) (q (w 0x400281b3022e 0x3c417c80da8097 0x23c281801700e2 0x5ac37740a38126) (w 0x2c6047804f0fde 0x5fc3b1811b0de1 0x94c01340c58286 0x1fbc0bb80b101d2)))))) (q (q (q (q (w 0x59c02480a3018a 0x6d40d18681020e 0x6cc08b87370126 0x1b2a051c001000a) (w 0x12e02580a30812 0xb9402780270ddd 0x3c414140a3818a 0x28c281801700e2)) (q (w 0x98c1aa812f020e 0x122422684b305da 0x45c049808f0d2a 0x2c60f480010346) (w 0x4bc1aa827905e5 0x31620780170436 0x44c13f819b0c19 0x34407f810681a3))) (q (q (w 0x103c058802d018a 0x140d981b5022e 0xbc4000804b07a2 0x60422580f2805b) (w 0x50c051817908ca 0x3c406d40a38092 0x28c281801700e2 0xbcc0498049011e)) (q (w 0xdac1b18369020e 0xbc40168359069a 0x140d981b5022e 0xb6000804b07a2) (w 0xb54058c0cb0171 0x38c39d83390062 0x3c417c86fd0136 0x115c22684b30b7e)))) (q (q (w 0x1a5400b848900e2 0xbcc049808f0146 0xd641a68369020e 0x1a1c206864903d2) (w 0x45c1e3802d0822 0x6cc11081b50346 0x402583d1000a 0x5f40528270805b)) (q (w 0x103c140813904da 0x74c0eb81e90212 0x2fc25a85ab0916 0x192416282cb05e2) (w 0x6cc04781a307ae 0x97 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1917106),(1,2139948428184489377798),(2,2039994),(9,34458186284656867280158743),(10,96218407903247),(11,1425561),(12,16980123835),(13,2547993),(14,544980639251103769),(15,124258908258418),(16,76171182131347187582713998),(17,1581239),(18,11437526291493953937430),(19,138554170146849),(20,418852359477878799),(21,1425423),(22,136905507029223),(23,131957100331120),(25,53174921293816300060066955865673089034),(26,1540297597712261145),(27,16980517069),(28,1139547611298463896),(29,13624508557),(30,6899906540717217112215),(31,96768768655499),(32,188021186420761),(33,1040455770481967273),(34,1121529912375025817),(35,1094475326912929942),(36,138554573144176),(37,5050924179499167262915977236783159),(38,193522167414816),(44,86448526675474819022266387),(45,849264348114804430169975291929),(46,139104396075184),(47,1094477526070386822),(48,708119233924907908056098160646),(49,157234122432537),(50,120959836307539),(51,292764215570276366),(52,12886147105),(53,102816284008587),(54,1058470169796796589),(55,136905372475561),(56,138554169819160),(60,105565599457344),(61,1085494518957334697),(62,299615948062177963931875876886),(63,995394484165582994),(65,76170997641370311213834382),(69,1917043),(70,1245217),(73,138554170064950),(74,138555110015096),(76,128658297012326),(79,76472675203001666429714454),(80,1917114),(83,544999332760715296),(84,136355146842232),(88,282278439581799577845237981194),(89,1121528812326477993),(93,1277985),(94,508947441970757646),(99,71032878224385271357874344),(103,842272097640333358),(106,2064499),(107,1204367),(108,37783396393906147640672288),(109,508955139558866966),(111,9150666030035837517881),(117,1085468677548400809),(118,131956831289415),(119,475424592314818810703315615880),(122,562998336295469085),(123,131954280898624),(124,106114617417881),(126,8966203114338980913327),(133,133053390700598),(134,1020096747182181373369857081373),(135,9150666051479267565737),(139,15705006261),(142,230281330858954635311359008774),(144,1499200),(145,8486322025807343861928),(147,8929061901823307538601),(149,931039717331005828323848421448),(150,4464634519132641165337),(155,1884231),(159,188029843464217),(160,9150666051479267565703),(163,9298240006267967332527),(165,1139543212648169641),(168,1585335796431585309),(171,1053944579802652841),(172,188024609366038),(173,1085496718316134569),(174,4899209238),(176,34457485285851971472023567),(180,8523229028602338467990),(182,138553901662279),(183,1094507216374653145),(184,2064618),(185,1523827),(194,136351925076083),(197,8929061902373466005673),(214,2398346975799809409049),(219,8966135548799832473746),(221,1139540462862508213),(222,2031705),(243,824256600088977543),(249,105565599539264),(251,9335115453624973869224),(258,129207784300683),(265,106114214764697),(277,292764215704494094),(283,1116998272919207993),(286,571996609764109550677863374870),(287,12953297049),(289,130881457249631660283265046),(290,13023667059206975127574),(298,1094477525533655194),(300,222656742391880),(303,14564303000),(312,157239759790112),(317,9150666051479267565734),(318,136903225057464),(322,1049434931854647462),(325,9187564045425672847533),(326,1139539912099848367),(327,129758144053387),(328,96722736381154319414001696),(331,10589570629969407123481),(334,132505983983792),(336,56630754795545),(337,6899906538517992652950),(341,544998780521832473),(343,1094477526070108243),(346,1139547609687752872),(348,227054654513177),(350,1121530462198112440),(356,1917053),(359,1490967),(367,1950161454934532121),(368,69519949702081959495467022),(370,106115422871725),(375,16912711773),(378,1966161),(382,9187577545776241746090),(384,2066283061724913549334),(388,139104530301141),(399,252231819058216986),(401,188024609194009),(402,1139539913106423976),(405,86744892178370621763682336),(406,12323465468970580385872),(410,133605830910133),(434,1085494518957547718),(460,842269347921715334),(471,127008760971398),(486,93696068076206599713513494),(509,9298276039463032750258),(512,132506923581645),(531,1589801458478759958),(532,1058470169796780186),(533,1116992773347090489),(542,571996609764109550677930729494),(546,1094477526137757831),(548,3449143),(550,3514655),(555,3514649),(556,3547417),(558,102816485367922),(559,1245273),(560,157233317150742),(563,9187573042176412975271),(568,544986136809275417),(574,1544801200426909752),(578,157233317150745),(581,3547447),(588,3547457),(589,4697833497),(592,1121528813870317752),(595,3383631),(599,3383639),(600,3449175),(601,3514711),(603,134702188298408),(617,710650428004830577800832614425),(621,3383607),(622,1544765462205054998),(625,37481017459623294560436276),(629,4464634533977927385120),(634,596758433233301074223644999712),(637,106114953126063),(681,126456722677824),(690,138553901154375),(703,3383583),(709,1292568830941724704),(711,3449209),(712,133603213631642),(715,4464621029224211546137),(716,4464634531778367258656),(718,157785824821280),(725,3547423),(726,1058448728514674830),(735,3514721),(738,139104597008554),(741,396355252263272470),(745,16980353224),(747,188572150399041),(754,1058448728581857446),(756,132504104665263),(760,396355252263264270),(762,1040432130981970062),(768,132505715417264),(771,12550750259),(772,102816753819802),(779,6862977020473640075402),(781,13872496542762075086873),(784,1139544862318485724),(792,100616656593031),(795,1693419988129873945),(803,193520220766233),(805,157232310468633),(809,1099011915513651410),(810,2066283061724913516558),(812,188021991727129),(814,396360752371597334),(823,396360749821411350),(824,396355253806825498),(825,1040432681274515591),(826,12655605966224877092920),(827,136351656190009),(830,157233854021658),(832,1121523315976634537),(835,1121530463808970968),(838,1121529911972389045),(839,1058466872805515403),(842,170428060852274),(843,1139547061408850093),(853,134702590951592),(856,132506990485703),(860,12550815901),(861,2064570),(863,129205167038618),(867,8929061901822569136274),(869,127558852821209),(870,136903761952921),(871,1121502421899804825),(872,139103993299117),(874,5369282585),(876,1121529912375042229),(878,12215058455),(882,132506721845329),(883,1121529911972421813),(887,157233854021646),(890,1121523315305160857),(895,139104530170037),(903,1058448728716075162),(904,1094503917571096746),(907,129205167055002),(910,128107668996300),(919,1040432681274695830),(920,1135039063399309484),(923,139104933011682),(926,1080966175620202523),(927,1585335794216992797),(930,1572897),(934,842269899086971035),(938,1058442681200779430),(939,1094503917638443174),(940,101716571013289),(941,842274846889312426),(942,76473708761179821352280232),(943,1139539913509134509),(944,1139539913509036205),(956,1058470170803527855),(957,1058448729185837225),(958,1121502421899878560),(959,96768768532615),(968,139104396075228),(971,139104597450987),(972,129206240559238),(973,1693488165703065656),(980,1103511113872875695),(981,193521630511136),(990,136902151102633),(1000,824254950418882710),(1009,1139544311555645621),(1010,1094503914618151085),(1015,127008760971407),(1029,1085497268072161446),(1032,129206173704365),(1034,16980541533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x28e074877d004d 0x131c0be85ab04e1 0x23c06d87ab0a06 0xa24069831a814b) (w 0x2f405580ad01de 0x2c02787bd0efe 0x5e401f817d045a 0x29417c8071002e)) (q (w 0x102409980490146 0x409e813906e2 0xfe0478005022e 0x99c2b284170ab9) (w 0x11840598502814b 0x197415882bb0092 0x2b617684b50b56 0x28c0388191002d))) (q (q (w 0x104a051c02701e2 0xbe40388219007e 0xf4c05180ad05e2 0x24c04781b50096) (w 0xb41a18737014a 0xfe00080050366 0x14540f582410219 0x19f428485010afe)) (q (w 0x12405780c1063e 0x48c0c6818f04aa 0x1c408380170286 0x57401f81a305f2) (w 0x1cdc0d98093011e 0xd0c0008005022e 0x11840674049805a 0x19c425a80af0b56)))) (q (q (q (w 0x24c047804905da 0xd0c08b8737014a 0x400281b3005a 0x13ec367403f807e) (w 0x9c0788071002e 0xd0c39b803f01d2 0x9e0028117005a 0x13c419182af0c6d)) (q (w 0x14440d982df096a 0xfe0c78754805b 0x1442024c20701d5 0xfa4288404b8356) (w 0x24e1ec851080e3 0x1442051c3d70a21 0xd0428840a587b6 0x2e61e38346815b))) (q (q (w 0x144205ec3d10a21 0xf9428840bf87aa 0x32e1658510818b 0x1442067c2cd0a21) (w 0xf9c28840d18366 0x36e233851081a7 0x1442070c3c70689 0xc2428840e38d1a)) (q (w 0x3ae36c851081d3 0x1a5a077c3c70d8d 0xfec28840f3878e 0x3fe222851081f7) (w 0x1442082c6e70a21 0x1f94288410d836e 0x45e3f18510822b 0x144208dc7110a21))))) (q (q (q (q (w 0xf1c0c5411f8ca6 0x4961e381268247 0x1442093c3350a21 0x164428841298eae) (w 0x17e02f8510825f 0x42a099c6ff0a21 0x3f4288410b878e 0x4e60b7851081fb)) (q (w 0x1442022c0450a21 0x9c2884047808e 0x6e00d809a804f 0x167209ec0190a85) (w 0x51a0a1c48505f2 0x2bc0324147815a 0x984358836480cb 0x2b4200839701d2))) (q (q (w 0x1fbc0a280b881d3 0x464083817d02f2 0x2e403d4153840e 0x53c05c407b82b6) (w 0x1a1a05cc00b075e 0x64c0c784a10d56 0x57600c851482ab 0x920afc5d705d5)) (q (w 0x47404e40258112 0x17208ec2930136 0x58e0f7824b0302 0x45c3af8043020d) (w 0x10e0568147029a 0x16ac125801501cd 0x162c07240158932 0x79401e823281cb)))) (q (q (q (w 0x60407281e903c2 0x5342d68179009e 0x41a01ec1190242 0x56c13085d30376) (w 0xfc1cb80371016 0x8aa01bc08b0232 0x109a01fc0550c0e 0x3c427583390796)) (q (w 0x39617f81f1010a 0x1a02063c101018d 0xdc408bc0ad0d96 0x36c1428412828f) (w 0x36e080877b029a 0x24a0b2c0ad01f5 0x405681290f36 0x74c0ea81a30212))) (q (q (w 0x12049c4490b1e 0x31c40883190e2e 0x41a063c017004e 0x31c013800501b6) (w 0x1161788017008a 0x12dc0a287610041 0x2c06780a3003e 0x2b40a0820500ae)) (q (w 0x2d400985ca803f 0x141c28082f704ce 0xbd405d85130a16 0x2b4087801e8027) (w 0x54a009c0170026 0x40c00b8123024a 0x5cc00980a0803f 0x1aec07480a08027)))))) (q (q (q (q (q (w 0x11c3ae402182e6 0x2043e881730d76 0x99c33885cb0a0a 0x141c05a80210a16) (w 0x2ec28982f70a02 0x41a009c013002e 0x12840aa82110516 0x4e00280128043)) (q (w 0x282023c2f90679 0x56409583df0c42 0x19bc15b82bb0a26 0xc8412c84cf000a) (w 0x12f419c831d05de 0xadc159858f0962 0x19bc231857f05ea 0x140405a808700c6))) (q (q (w 0x4c22f84ff0a0e 0x2bc38b40638176 0x46a05dc67d016b 0x3b424d40c78632) (w 0x46406b8616819f 0x68c0e940098012 0x3a6078814281b7 0x9a081c2f90541)) (q (w 0x46400a410f8116 0x48e0f8811c8237 0x34407f805f03c5 0x7bc1e6840480bf) (w 0xbb4008806081ff 0x1134259809d00b2 0x21434a848908ae 0x16400680028023)))) (q (q (q (w 0xd2001c031013a 0xa3a006c52301da 0x2141804035829e 0x5a4397405983e2) (w 0x21615884d280c3 0x49615885bf008d 0xf7c24580db0149 0x36e19c80a7098e)) (q (w 0x138a094c4bd0e7d 0x1d403982750526 0xce439f861b080e 0x13a404d809d067a) (w 0x122426d84570b7e 0x404581a303a6 0x43a039c2ff03e2 0x182420840758da2))) (q (q (w 0x4ae0828071062e 0x3041198149021d 0x5343d482fc8183 0x11842814141820e) (w 0x131c38b85ab0287 0x51618e830f0672 0xbb41e482a70b31 0xa5c33a809f01ce)) (q (w 0x105428a808b028a 0x5cc04fc45f03ea 0x51604381210a26 0x4402c80290ca9) (w 0x42c15580e503e2 0x27c2844029883a 0x145428980290032 0x117c0a286dd082a))))) (q (q (q (q (w 0x1164019402981e2 0x131c05b84990b56 0xce2019c0470cde 0x49424b409f823a) (w 0x3961cb816309ea 0xb2078c1a30021 0x3340b0402d83ea 0x16ac32580e7044e)) (q (w 0x4b427584f105a2 0xb1408f83df080a 0x48404381f5003a 0xccc31040cd88be) (w 0xac42cc806307be 0x151a08ec39709ea 0x7d42cb82bb0066 0xccc33a4033810e))) (q (q (w 0x3b4067873d05da 0x334019808703ea 0xa428981f5023a 0xce011850908be) (w 0x3642388425014d 0x14540f980a783ea 0x144c011845f0066 0xcc01685088067)) (q (w 0xb628980230052 0x8c07e8157043d 0x3a2019c0d10096 0xcc2818485010a) (w 0x46c281403388be 0xbc3d5807d098e 0x3440fa845f0066 0x11f2017c0870002)))) (q (q (q (w 0x264051815907be 0x74162802f0686 0x7d400080d1010e 0x144c016850908be) (w 0x8c03480230052 0x10411484dc803b 0x8f423182630cfa 0x7c404480ad0126)) (q (w 0x13c412184e8805b 0xce056843c805f 0x36c25e82c50571 0x3c091404b8672) (w 0x12f404e81d50672 0x12bc05b84590916 0x10433886d5096a 0x1f609e8536801f))) (q (q (w 0x98c0d184dd0081 0x2b4019812701f6 0x1412042c1f10112 0x16c09f4089803a) (w 0xb60f8802d0066 0x26602d81590a8d 0x3e0f880ed001d 0x1e5c00782450f55)) (q (w 0x264017861b07be 0x3e21081f1005a 0x54425a84590005 0x12fc02086710be2) (w 0xcc049826308c6 0x27a001c41903e2 0x1440298459097a 0x17c436a84b5095e))))))) (q (q (q (q (q (q (w 0xc0b680410ce2 0x144c0f8800f0a2a 0x7401486dd08be 0x107c00840038112) (w 0x4039850d0346 0x22400180a903e2 0xe00e86dd08be 0x3e210802d0a25)) (q (w 0x14540b280f501e1 0x8840568127001e 0x2ec01586ee805b 0x16c072800d0656) (w 0xb428980a70a2a 0x1b74014845f0856 0x2240018221003a 0xa422f800e801b))) (q (q (w 0x3e044801d0dba 0x117c00780850a25 0x3e04480030052 0x6402d85530081) (w 0x92015c2210842 0x5e423181090892 0x960a681950176 0x12f435c81510a59)) (q (w 0x40c170857f0346 0x3b2016c055090a 0x17c425e802f8f56 0x2ec012804f0afe) (w 0x142401685030106 0x144c015851503e2 0xa422f800d001e 0x360448003003a)))) (q (q (q (w 0x74c00880c90035 0x8dc2ac81ad063e 0x25400080190346 0xb5c058400f8442) (w 0x13a404d86590c36 0x122426d84570966 0x16432a81d30062 0x7c402580010346)) (q (w 0x1b74014845f001e 0x2240018221003a 0x2ec0a14003801a 0x13fc0468002801b) (w 0x3cc0a6875a8007 0x12c407f82ea801f 0xa008c58f0892 0xc3c35f401b800a))) (q (q (w 0xbb200ec10f00ea 0x15fc25884bd005e 0x2d4281402588c6 0x191c18e82b48053) (w 0x192c24280288057 0xac0a5850e8053 0xac422f87ab003a 0xa42bf84bd008e)) (q (w 0x35400d8003021e 0x103c065871c8057 0x1c407181ff04be 0xb6001810701d6) (w 0xb4104805f0009 0x9a016c02b0006 0xc016801b022a 0x31401c401b8056))))) (q (q (q (q (w 0x182415e402d8006 0x41416c8317060a 0xbe00180710256 0x51c29c4031820e) (w 0xbb43d582670a7a 0x118c2bf84b1097a 0x21c001845f0052 0xe61b581168067)) (q (w 0x604281805500cd 0xc1413e86010166 0xdc4207841301a6 0x9401440418006) (w 0x117c0208025810e 0x3a2020c0030072 0x1dec28180250dca 0xcc02081350276))) (q (q (w 0xc401380390a12 0xac001801b000a 0x4a4295403388be 0x117c01480c10afe) (w 0xa4428140418006 0x142424881ed007e 0x9c0a480290afe 0x86c01685150082)) (q (w 0xcc013802f0202 0xac001801b000a 0x5408481d48037 0x105400e85148053) (w 0x6e034801a803b 0xae00180190009 0xbe00d802d81aa 0xc40a480c70851)))) (q (q (q (w 0x9c0028039015a 0x572017c003005e 0x1bc0124033882a 0x14013801b08be) (w 0x7a418040258006 0x8bc40881a3049e 0x1040a480af0632 0x9c01280310d7e)) (q (w 0x1b740168003000a 0xbc01585150046 0xe27f808d0036 0x19cc39780910171) (w 0x5402781e90bea 0x5608c800301ce 0xa8c05786730731 0x5c0a6803d001e))) (q (q (w 0x3e04580f30006 0x1840778009020d 0x131c2d580150102 0x3c287801f0f56) (w 0x5c0908119006e 0x2620a85150006 0x12fc0b187ab0a95 0x61403c80110926)) (q (w 0x3e20e808b0216 0x37c008c31d0f21 0x12f414887ab009a 0x3428240158922) (w 0x13400880f6801b 0x15fc25e8015067a 0x22c0078513001a 0x7da006c4150a2a)))))) (q (q (q (q (q (w 0x105428a807b072e 0x3e045810b029a 0xcb408387a90b89 0x129c007853d0576) (w 0x15040a680f3002a 0x34047810b00fa 0x2420a85150116 0x260de8003002e)) (q (w 0x3600186f50041 0xa3436686f50281 0x1420a801d0a2a 0xc00b8009021e) (w 0x1940af40098e8a 0xc6438b400f8cde 0x5c07085070ef2 0x22c004841d0006))) (q (q (w 0x4607c80028013 0x26004803302e5 0xa200ac0490005 0x56c13d401b8916) (w 0x5c0898009015a 0x4cc192401d8006 0x7e00480630666 0x142417a81bd001d)) (q (w 0x18c199800f8e8a 0x5404080910f32 0x5c00f87d10c62 0x17200ac6bb0006) (w 0x41c00180170326 0x18c19981330da2 0x1dc06e401f8012 0x3c18c87990076)))) (q (q (q (w 0x18c00a8003059e 0x4341c184368043 0x840078007062a 0xccc3688015059e) (w 0x1aec00f800900c6 0x562002c0a1000a 0x4ba003c01b096a 0x1ac0f3800b0186)) (q (w 0xc00b800901a2 0x1b409381068017 0x5c00480ad003a 0x205406d400f8006) (w 0x2fc05e85090cee 0x10f2000c0090002 0x12d400082ed04c6 0x19dc20b801b0a2a))) (q (q (w 0x1414289850d0a12 0x3c0058003002e 0x2c1678005037a 0x4e40064001800a) (w 0xc00b80090086 0x140048001004e 0x8cc18b80a48003 0x534004845d0f52)) (q (w 0x1412006c003002e 0x1a00ac0050016 0x144c28585090cee 0xc00b8015011e) (w 0x1e002800b0002 0x12c4022813705d9 0x5c00480bb08c6 0x23c00380010006))))) (q (q (q (w 0x9c002800b002a 0x63a280070012 0x18c00c800f02e1 0x400180170022) (w 0x18c0218026800b 0x4400282170bd2 0x400180170012 0x411f8002800b)) (q (w 0x2aa003c0030026 0x1a3c03f8731053a 0x25c1028035017e 0x444098870f00ae) (w 0x64406b85e50e9a 0x41c04187590426 0x8c004800d029a 0x41728019000a))) (w 0xb240038003002e 0x400380190a2a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h8 h59 h61 h72 h94 h95 h109 h111 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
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
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u39 := (R (R (R Z3906 u8 8) u72 72) u103 103)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1425,(R (R Z3092 u59 59) u64 64),(R u1 Z8 1)⟩,⟨Z512,(R u98 Z1839 98),Z3560,Z512⟩,⟨(R u82 Z906 82),Z2265,(R (R Z3896 u8 8) u72 72),(R u82 Z906 82)⟩,⟨Z1182,(R u61 Z2720 61),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z126 65),Z1447,Z3177,(R u65 Z126 65)⟩,⟨Z595,(R u98 Z1948 98),Z3639,Z595⟩,⟨(R Z966 u81 81),(R u48 Z2342 48),Z3935,(R Z966 u81 81)⟩,⟨(R Z1233 u72 72),Z2789,(R Z1233 u72 72),(R Z1233 u72 72)⟩⟩,⟨⟨(R u65 Z233 65),Z1516,Z3324,(R u65 Z233 65)⟩,⟨(R u109 Z654 109),(R (R (R Z2061 u72 72) u103 103) u112 112),Z3761,(R u109 Z654 109)⟩,⟨Z1023,Z2525,Z4048,Z1023⟩,⟨(R u18 Z1299 18),(R (R Z2907 u119 119) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3462,(R u1 Z423 1)⟩,⟨(R u15 Z735 15),(R u98 Z2158 98),Z3847,(R u15 Z735 15)⟩,⟨(R u82 Z1108 82),(R Z2671 u50 50),Z4155,(R u82 Z1108 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2966,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1429,Z3111,(R u65 Z28 65)⟩,⟨(R u43 Z522 43),Z1852,Z3578,(R u43 Z522 43)⟩,⟨Z917,(R (R Z2274 u107 107) u112 112),(R (R Z3903 u8 8) u72 72),Z917⟩,⟨Z1197,(R (R Z2747 u119 119) u125 125),Z1197,Z1197⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1466 61),(R u61 Z3187 61),(R u65 Z130 65)⟩,⟨Z612,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3684,Z612⟩,⟨(R u18 Z982 18),(R Z2354 u45 45),Z3939,(R u18 Z982 18)⟩,⟨Z1264,Z2799,Z1264,Z1264⟩⟩,⟨⟨Z282,(R (R Z1630 u31 31) u64 64),Z3333,Z282⟩,⟨Z677,(R (R Z2089 u33 33) u45 45),Z3784,Z677⟩,⟨Z1058,Z2594,Z4060,Z1058⟩,⟨(R u82 Z1322 82),(R u61 Z2918 61),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u43 (R u39 Z1764 39) 43),Z3467,(R u65 Z440 65)⟩,⟨Z777,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3858,Z777⟩,⟨Z1129,Z2681,Z4159,Z1129⟩,⟨Z1394,Z2995,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1436,(R (R Z3120 u123 123) u128 128),(R u1 Z92 1)⟩,⟨Z541,(R (R Z1901 u97 97) u103 103),Z3614,Z541⟩,⟨Z949,(R u109 Z2309 109),(R (R Z3915 u8 8) u72 72),Z949⟩,⟨Z1213,Z2753,Z1213,Z1213⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R u1 Z205 1)⟩,⟨(R u15 Z619 15),Z2011,Z3719,(R u15 Z619 15)⟩,⟨(R u82 Z999 82),(R u109 Z2364 109),Z3958,(R u82 Z999 82)⟩,⟨Z1273,Z2875,Z1273,Z1273⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3341,(R u39 (R u15 Z315 15) 39)⟩,⟨Z701,(R u34 Z2122 34),Z3800,Z701⟩,⟨Z1069,(R (R Z2642 u119 119) u123 123),Z4064,Z1069⟩,⟨Z1341,Z2947,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1800 34),Z3495,(R u65 Z452 65)⟩,⟨(R u48 (R u15 Z784 15) 48),Z2223,Z3864,(R u48 (R u15 Z784 15) 48)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2691,Z4163,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1404,Z3004,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1440,(R u63 (R u61 Z3128 61) 63),(R u65 Z115 65)⟩,⟨Z565,(R u98 Z1937 98),Z3619,Z565⟩,⟨Z961,(R u111 (R u109 Z2317 109) 111),Z3923,Z961⟩,⟨Z1226,Z2782,Z1226,Z1226⟩⟩,⟨⟨(R u65 Z226 65),Z1503,(R (R Z3228 u94 94) u125 125),(R u65 Z226 65)⟩,⟨(R Z643 u45 45),(R u39 Z2017 39),Z3747,(R Z643 u45 45)⟩,⟨(R u82 Z1009 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4044,(R u82 Z1009 82)⟩,⟨(R Z1285 u81 81),(R (R Z2883 u55 55) u64 64),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u1 Z411 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3439,(R u1 Z411 1)⟩,⟨(R Z720 u94 94),(R u98 Z2145 98),Z3829,(R Z720 u94 94)⟩,⟨(R u18 Z1081 18),Z2647,Z4077,(R u18 Z1081 18)⟩,⟨Z1369,(R (R Z2960 u123 123) u125 125),Z1369,Z1369⟩⟩,⟨⟨Z497,(R u98 Z1827 98),Z3540,Z497⟩,⟨Z815,(R u48 (R u43 Z2230 43) 48),Z3874,Z815⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2697 u114 114),Z4167,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1420,(R Z3016 u114 114),Z1420,Z1420⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1426,(R (R Z3093 u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z513 15),(R u98 Z1840 98),Z3561,(R u15 Z513 15)⟩,⟨(R u82 Z907 82),Z2269,(R (R Z3900 u8 8) u72 72),(R u82 Z907 82)⟩,⟨Z1184,Z2732,Z1184,Z1184⟩⟩,⟨⟨(R u65 Z127 65),(R u61 Z1454 61),(R u61 Z3183 61),(R u65 Z127 65)⟩,⟨Z598,(R u98 Z1949 98),Z3641,Z598⟩,⟨(R Z967 u81 81),(R u48 Z2343 48),Z3936,(R Z967 u81 81)⟩,⟨Z1235,Z2793,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1606,Z3325,(R u65 Z237 65)⟩,⟨(R u109 Z663 109),(R (R (R Z2062 u72 72) u103 103) u112 112),Z3762,(R u109 Z663 109)⟩,⟨Z1051,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4049,Z1051⟩,⟨(R u18 Z1305 18),(R (R Z2909 u119 119) u128 128),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1746,Z3463,(R u1 Z424 1)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z2160 98),Z3848,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1109 82),Z2678,Z4156,(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2990 u50 50),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1430,Z3112,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1877 u33 33) u45 45),Z3579,(R u43 (R u15 Z525 15) 43)⟩,⟨Z935,(R u111 (R u109 Z2303 109) 111),(R (R Z3912 u8 8) u72 72),Z935⟩,⟨Z1200,(R (R Z2748 u119 119) u125 125),Z1200,Z1200⟩⟩,⟨⟨Z187,(R u61 Z1467 61),Z3196,Z187⟩,⟨Z615,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3686,Z615⟩,⟨(R u18 Z985 18),(R u109 Z2361 109),Z3944,(R u18 Z985 18)⟩,⟨Z1265,(R Z2802 u114 114),Z1265,Z1265⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z1631 u31 31) u64 64),Z3335,(R (R Z295 u66 66) u72 72)⟩,⟨Z678,(R u109 Z2096 109),Z3787,Z678⟩,⟨Z1063,(R (R Z2620 u55 55) u59 59),Z4061,Z1063⟩,⟨(R u82 Z1323 82),(R u61 Z2919 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1782,Z3488,(R u65 Z443 65)⟩,⟨(R u15 Z778 15),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3860,(R u15 Z778 15)⟩,⟨Z1135,Z2682,Z4160,Z1135⟩,⟨Z1395,Z2997,Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1437,(R (R Z3122 u123 123) u128 128),(R u1 Z99 1)⟩,⟨Z546,(R u34 Z1916 34),Z3616,Z546⟩,⟨Z950,(R u109 Z2311 109),(R (R Z3916 u8 8) u72 72),Z950⟩,⟨Z1215,Z2755,Z1215,Z1215⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u1 Z207 1)⟩,⟨(R u15 Z620 15),(R u48 (R u39 Z2013 39) 48),Z3722,(R u15 Z620 15)⟩,⟨(R u82 Z1000 82),(R u109 Z2365 109),Z4031,(R u82 Z1000 82)⟩,⟨Z1274,Z2878,Z1274,Z1274⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3432,(R u39 (R u15 Z318 15) 39)⟩,⟨Z710,(R u34 Z2134 34),Z3816,Z710⟩,⟨(R Z1070 u81 81),(R Z2643 u119 119),Z4073,(R Z1070 u81 81)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2948,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z471,(R u34 Z1812 34),Z3496,Z471⟩,⟨(R u48 (R u15 Z787 15) 48),(R u48 (R u43 Z2224 43) 48),Z3866,(R u48 (R u15 Z787 15) 48)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2693,Z4164,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1407,Z3010,Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1441,(R u63 (R u61 Z3135 61) 63),(R u65 Z116 65)⟩,⟨Z588,(R u98 Z1938 98),Z3620,Z588⟩,⟨Z962,(R (R u109 Z2327 109) u125 125),Z3924,Z962⟩,⟨(R Z1229 u72 72),Z2783,(R Z1229 u72 72),(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z227 65),Z1504,Z3317,(R u65 Z227 65)⟩,⟨(R u109 Z651 109),(R u48 (R u39 Z2019 39) 48),Z3756,(R u109 Z651 109)⟩,⟨(R u82 Z1011 82),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4045,(R u82 Z1011 82)⟩,⟨(R Z1286 u81 81),(R (R Z2884 u55 55) u64 64),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1735 98),Z3445,(R u1 Z414 1)⟩,⟨(R Z721 u94 94),(R u98 Z2151 98),Z3830,(R Z721 u94 94)⟩,⟨(R u18 Z1087 18),Z2652,Z4078,(R u18 Z1087 18)⟩,⟨Z1370,(R (R Z2961 u123 123) u125 125),Z1370,Z1370⟩⟩,⟨⟨Z498,(R u98 Z1828 98),Z3542,Z498⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u43 Z2233 43),Z3875,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2699 u114 114),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1421,(R Z3017 u114 114),Z1421,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,(R (R Z3094 u59 59) u64 64),(R u65 Z24 65)⟩,⟨(R u15 Z518 15),(R u98 Z1841 98),Z3572,(R u15 Z518 15)⟩,⟨(R u82 Z910 82),(R (R Z2271 u107 107) u112 112),(R (R Z3901 u8 8) u72 72),(R u82 Z910 82)⟩,⟨Z1187,Z2733,Z1187,Z1187⟩⟩,⟨⟨(R u65 Z128 65),(R u61 Z1456 61),(R u61 Z3184 61),(R u65 Z128 65)⟩,⟨Z603,(R u98 Z1950 98),Z3670,Z603⟩,⟨Z970,(R u48 Z2344 48),Z3937,Z970⟩,⟨(R Z1260 u17 17),Z2794,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),Z1617,Z3327,(R u65 Z239 65)⟩,⟨(R u109 Z664 109),Z2064,Z3763,(R u109 Z664 109)⟩,⟨Z1053,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4050,Z1053⟩,⟨(R u18 Z1308 18),(R (R Z2910 u119 119) u128 128),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u43 (R u39 Z1751 39) 43),Z3464,(R u1 Z426 1)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z2161 98),Z3849,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),Z2679,Z4157,(R u82 Z1115 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2992,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1432,(R (R Z3118 u123 123) u128 128),(R u1 Z89 1)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u109 Z1886 109),Z3581,(R u43 (R u15 Z530 15) 43)⟩,⟨(R Z941 u17 17),(R u111 (R u109 Z2304 109) 111),(R (R Z3913 u8 8) u72 72),(R Z941 u17 17)⟩,⟨Z1210,(R (R Z2750 u119 119) u125 125),Z1210,Z1210⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),Z1490,(R Z3203 u64 64),(R (R Z188 u66 66) u72 72)⟩,⟨Z616,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3706,Z616⟩,⟨(R u82 Z997 82),(R u109 Z2362 109),Z3955,(R u82 Z997 82)⟩,⟨Z1267,(R Z2804 u114 114),Z1267,Z1267⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1649,Z3337,(R (R Z296 u66 66) u72 72)⟩,⟨Z681,(R u109 Z2109 109),Z3794,Z681⟩,⟨Z1064,Z2624,Z4062,Z1064⟩,⟨(R u82 Z1329 82),Z2922,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3489,(R u65 Z446 65)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3861,(R u48 (R u15 Z781 15) 48)⟩,⟨(R Z1150 u31 31),Z2683,Z4161,(R Z1150 u31 31)⟩,⟨Z1400,Z2998,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1438,(R u63 (R u61 Z3125 61) 63),(R u1 Z100 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1917 34),Z3617,(R (R Z560 u79 79) u107 107)⟩,⟨Z951,(R u111 (R u109 Z2313 109) 111),(R (R Z3917 u8 8) u72 72),Z951⟩,⟨Z1217,(R Z2776 u50 50),Z1217,Z1217⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1499 u95 95) u125 125),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u1 Z211 1)⟩,⟨(R u15 Z621 15),(R u39 Z2014 39),Z3724,(R u15 Z621 15)⟩,⟨(R u82 Z1007 82),Z2374,Z4034,(R u82 Z1007 82)⟩,⟨Z1280,(R (R Z2880 u55 55) u64 64),Z1280,Z1280⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1657 u95 95) u128 128),Z3434,(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z718 u94 94),(R u34 Z2135 34),Z3823,(R Z718 u94 94)⟩,⟨(R Z1072 u81 81),(R (R Z2645 u119 119) u123 123),Z4074,(R Z1072 u81 81)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2958,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z472,(R u34 Z1815 34),Z3498,Z472⟩,⟨(R u48 Z793 48),(R u48 (R u43 Z2228 43) 48),Z3868,(R u48 Z793 48)⟩,⟨Z1156,(R Z2695 u114 114),Z4165,Z1156⟩,⟨Z1413,(R Z3013 u114 114),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1444,(R u63 (R u61 Z3137 61) 63),(R u65 Z117 65)⟩,⟨Z590,(R u98 Z1942 98),Z3632,Z590⟩,⟨Z963,Z2329,Z3925,Z963⟩,⟨(R Z1231 u72 72),Z2787,(R Z1231 u72 72),(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z231 65),Z1512,Z3318,(R u65 Z231 65)⟩,⟨Z652,(R u48 Z2025 48),Z3758,Z652⟩,⟨(R u82 Z1012 82),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4046,(R u82 Z1012 82)⟩,⟨Z1288,Z2898,Z1288,Z1288⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1736 98),Z3449,(R u1 Z417 1)⟩,⟨(R Z722 u94 94),(R u98 Z2154 98),Z3831,(R Z722 u94 94)⟩,⟨(R u18 Z1089 18),Z2664,Z4153,(R u18 Z1089 18)⟩,⟨Z1375,(R (R Z2964 u123 123) u125 125),Z1375,Z1375⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1836 98),Z3543,(R Z509 u66 66)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R u48 Z2240 48),Z3881,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2700,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1423,Z3071,Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1428,(R (R Z3096 u59 59) u64 64),(R u65 Z25 65)⟩,⟨(R u43 (R u15 Z519 15) 43),Z1850,Z3575,(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2272 u107 107) u112 112),(R (R Z3902 u8 8) u72 72),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1191,Z2736,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z129 65),(R u61 Z1457 61),(R u61 Z3186 61),(R u65 Z129 65)⟩,⟨Z604,(R u39 Z1965 39),Z3680,Z604⟩,⟨(R u18 Z972 18),(R u48 Z2345 48),Z3938,(R u18 Z972 18)⟩,⟨Z1262,Z2795,Z1262,Z1262⟩⟩,⟨⟨Z281,(R (R Z1629 u31 31) u64 64),Z3328,Z281⟩,⟨Z671,(R u43 Z2068 43),Z3764,Z671⟩,⟨Z1057,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4059,Z1057⟩,⟨(R u82 Z1316 82),Z2912,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u43 (R u39 Z1763 39) 43),Z3465,(R u65 Z434 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z2163 98),Z3854,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1126 u94 94),Z2680,Z4158,(R Z1126 u94 94)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2994,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1433,(R (R Z3119 u123 123) u128 128),(R u1 Z91 1)⟩,⟨(R u43 (R u15 Z531 15) 43),(R u109 Z1898 109),Z3613,(R u43 (R u15 Z531 15) 43)⟩,⟨Z948,(R u111 (R u109 Z2306 109) 111),(R (R Z3914 u8 8) u72 72),Z948⟩,⟨Z1212,(R (R Z2752 u119 119) u125 125),Z1212,Z1212⟩⟩,⟨⟨Z194,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3220,Z194⟩,⟨Z618,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3716,Z618⟩,⟨(R u82 Z998 82),(R u109 Z2363 109),Z3957,(R u82 Z998 82)⟩,⟨Z1268,(R Z2805 u114 114),Z1268,Z1268⟩⟩,⟨⟨Z300,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3339,Z300⟩,⟨Z698,(R (R Z2114 u97 97) u107 107),Z3799,Z698⟩,⟨Z1065,(R (R Z2641 u119 119) u123 123),Z4063,Z1065⟩,⟨(R Z1337 u94 94),(R u61 Z2931 61),(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z1798 u97 97) u103 103) u107 107),Z3493,(R u65 Z449 65)⟩,⟨(R u15 Z783 15),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3863,(R u15 Z783 15)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2690,Z4162,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1401,Z3003,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1439,(R u63 (R u61 Z3126 61) 63),(R u1 Z101 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1932 98),Z3618,(R (R Z564 u79 79) u107 107)⟩,⟨Z960,(R u111 (R u109 Z2315 109) 111),Z3918,Z960⟩,⟨Z1223,Z2781,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z225 65),Z1501,(R (R (R Z3227 u94 94) u125 125) u128 128),(R u65 Z225 65)⟩,⟨(R u15 Z632 15),(R u48 (R u39 Z2016 39) 48),Z3745,(R u15 Z632 15)⟩,⟨(R u82 Z1008 82),Z2375,Z4035,(R u82 Z1008 82)⟩,⟨(R Z1282 u81 81),(R (R Z2881 u55 55) u64 64),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R u34 Z1723 34),Z3437,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z719,(R u34 Z2137 34),Z3826,Z719⟩,⟨(R Z1074 u81 81),(R (R Z2646 u119 119) u123 123),Z4075,(R Z1074 u81 81)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z486,(R u98 Z1826 98),Z3536,Z486⟩,⟨(R u48 Z796 48),(R u48 (R u43 Z2229 43) 48),Z3873,(R u48 Z796 48)⟩,⟨Z1161,(R Z2696 u114 114),Z4166,Z1161⟩,⟨Z1418,(R Z3015 u114 114),Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1446,(R u63 (R u61 Z3139 61) 63),(R u65 Z125 65)⟩,⟨Z592,(R u98 Z1943 98),Z3635,Z592⟩,⟨(R Z964 u81 81),(R u48 Z2341 48),Z3934,(R Z964 u81 81)⟩,⟨(R Z1232 u72 72),Z2788,(R Z1232 u72 72),(R Z1232 u72 72)⟩⟩,⟨⟨(R u65 Z232 65),Z1514,Z3321,(R u65 Z232 65)⟩,⟨(R u109 Z653 109),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3760,(R u109 Z653 109)⟩,⟨Z1021,Z2488,Z4047,Z1021⟩,⟨(R u18 Z1297 18),(R (R Z2906 u119 119) u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1739 98),Z3460,(R u1 Z421 1)⟩,⟨(R Z723 u94 94),(R u98 Z2157 98),Z3832,(R Z723 u94 94)⟩,⟨(R u82 Z1103 82),(R Z2670 u50 50),Z4154,(R u82 Z1103 82)⟩,⟨Z1381,Z2965,Z1381,Z1381⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1837 98),Z3559,(R Z510 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2242 48),(R (R Z3895 u8 8) u72 72),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2710,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1424,Z3091,Z1424,Z1424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
